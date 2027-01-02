module
public import ZeroExt.Rounding
public import ZeroExt.Surface
public import ZeroExt.PlanarPartition

@[expose] public section
noncomputable section
namespace ZeroExt
open Finset
open scoped Classical

/-! ### Section 3: Rounding around planarizing geodesics (`thm:paths`) and Section 4 upper bound -/

/-! #### Part 1: Zero-length edge contraction and connected-component decomposition -/

section SimplifyGraph

/-- Symmetric zero-length subgraph (does not require external symmetry hypothesis in `def`). -/
def zeroSubgraphSymm {X : Type} (H : SimpleGraph X) (len : X → X → ℝ) : SimpleGraph X where
  Adj u v := H.Adj u v ∧ len u v = 0 ∧ len v u = 0
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.2, h.2.1⟩⟩
  loopless := ⟨fun u h => H.loopless.irrefl u h.1⟩

/-- Quotient vertex set obtained by contracting all zero-length edges. -/
abbrev SimplifyVert {X : Type} (H : SimpleGraph X) (len : X → X → ℝ) : Type :=
  Quotient (zeroSubgraphSymm H len).reachableSetoid

def simplifyProj {X : Type} (H : SimpleGraph X) (len : X → X → ℝ) (x : X) :
    SimplifyVert H len :=
  Quotient.mk (zeroSubgraphSymm H len).reachableSetoid x

/-- Simple quotient graph after contracting zero-length edges and deleting loops/parallel edges. -/
def simplifyGraph {X : Type} (H : SimpleGraph X) (len : X → X → ℝ) :
    SimpleGraph (SimplifyVert H len) where
  Adj a b := a ≠ b ∧ ∃ u v : X, simplifyProj H len u = a ∧ simplifyProj H len v = b ∧ H.Adj u v
  symm := ⟨fun _ _ h => ⟨h.1.symm, by
    rcases h.2 with ⟨u, v, hu, hv, hadj⟩
    exact ⟨v, u, hv, hu, hadj.symm⟩⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- Shortest-edge length between adjacent quotient classes. -/
def simplifyLen {X : Type} [Fintype X] (H : SimpleGraph X) (len : X → X → ℝ)
    (a b : SimplifyVert H len) : ℝ :=
  let Eab : Finset (X × X) := univ.filter fun p =>
    simplifyProj H len p.1 = a ∧ simplifyProj H len p.2 = b ∧ H.Adj p.1 p.2
  if h : Eab.Nonempty then Eab.inf' h (fun p => len p.1 p.2) else 0

theorem simplifyLen_nonneg {X : Type} [Fintype X] (H : SimpleGraph X) {len : X → X → ℝ}
    (hlen_nn : ∀ u v, 0 ≤ len u v) (a b : SimplifyVert H len) :
    0 ≤ simplifyLen H len a b := by
  dsimp only [simplifyLen]
  split_ifs with h
  · obtain ⟨p, _, hp⟩ := exists_mem_eq_inf' h (fun p : X × X => len p.1 p.2)
    rw [hp]; exact hlen_nn p.1 p.2
  · exact le_rfl

theorem simplifyLen_symm {X : Type} [Fintype X] (H : SimpleGraph X) {len : X → X → ℝ}
    (hlen_symm : ∀ u v, len u v = len v u) (a b : SimplifyVert H len) :
    simplifyLen H len a b = simplifyLen H len b a := by
  unfold simplifyLen
  set Eab : Finset (X × X) := univ.filter fun p =>
    simplifyProj H len p.1 = a ∧ simplifyProj H len p.2 = b ∧ H.Adj p.1 p.2
  set Eba : Finset (X × X) := univ.filter fun p =>
    simplifyProj H len p.1 = b ∧ simplifyProj H len p.2 = a ∧ H.Adj p.1 p.2
  have hiff : Eab.Nonempty ↔ Eba.Nonempty := by
    constructor
    · rintro ⟨⟨u, v⟩, h⟩
      obtain ⟨h1, h2, h3⟩ := (mem_filter.mp h).2
      exact ⟨(v, u), mem_filter.mpr ⟨mem_univ _, h2, h1, h3.symm⟩⟩
    · rintro ⟨⟨u, v⟩, h⟩
      obtain ⟨h1, h2, h3⟩ := (mem_filter.mp h).2
      exact ⟨(v, u), mem_filter.mpr ⟨mem_univ _, h2, h1, h3.symm⟩⟩
  by_cases h : Eab.Nonempty
  · have h' : Eba.Nonempty := hiff.mp h
    simp only [h, h', dite_true]
    apply le_antisymm
    · apply Finset.le_inf' h'
      rintro ⟨u, v⟩ huv
      obtain ⟨h1, h2, h3⟩ := (mem_filter.mp huv).2
      have hmem : (v, u) ∈ Eab := mem_filter.mpr ⟨mem_univ _, h2, h1, h3.symm⟩
      exact (Finset.inf'_le (fun p : X × X => len p.1 p.2) hmem).trans_eq (hlen_symm v u)
    · apply Finset.le_inf' h
      rintro ⟨u, v⟩ huv
      obtain ⟨h1, h2, h3⟩ := (mem_filter.mp huv).2
      have hmem : (v, u) ∈ Eba := mem_filter.mpr ⟨mem_univ _, h2, h1, h3.symm⟩
      exact (Finset.inf'_le (fun p : X × X => len p.1 p.2) hmem).trans_eq (hlen_symm v u)
  · have h' : ¬ Eba.Nonempty := fun hc => h (hiff.mpr hc)
    simp only [h, h', dite_false]

theorem simplifyLen_le_of_adj {X : Type} [Fintype X] (H : SimpleGraph X) (len : X → X → ℝ)
    {u v : X} (hadj : H.Adj u v) :
    simplifyLen H len (simplifyProj H len u) (simplifyProj H len v) ≤ len u v := by
  unfold simplifyLen
  have hmem : (u, v) ∈ univ.filter (fun p : X × X =>
      simplifyProj H len p.1 = simplifyProj H len u ∧
      simplifyProj H len p.2 = simplifyProj H len v ∧ H.Adj p.1 p.2) :=
    mem_filter.mpr ⟨mem_univ _, rfl, rfl, hadj⟩
  have hne : (univ.filter fun p : X × X =>
      simplifyProj H len p.1 = simplifyProj H len u ∧
      simplifyProj H len p.2 = simplifyProj H len v ∧ H.Adj p.1 p.2).Nonempty := ⟨(u, v), hmem⟩
  simp only [hne, dite_true]
  exact Finset.inf'_le (fun p : X × X => len p.1 p.2) hmem

theorem simplifyLen_exists_edge {X : Type} [Fintype X] (H : SimpleGraph X) (len : X → X → ℝ)
    {a b : SimplifyVert H len} (hadj : (simplifyGraph H len).Adj a b) :
    ∃ u v : X, simplifyProj H len u = a ∧ simplifyProj H len v = b ∧ H.Adj u v ∧
      len u v = simplifyLen H len a b := by
  rcases hadj.2 with ⟨u₀, v₀, hu₀, hv₀, h0⟩
  unfold simplifyLen
  have hne : (univ.filter fun p : X × X =>
      simplifyProj H len p.1 = a ∧ simplifyProj H len p.2 = b ∧ H.Adj p.1 p.2).Nonempty :=
    ⟨(u₀, v₀), mem_filter.mpr ⟨mem_univ _, hu₀, hv₀, h0⟩⟩
  simp only [hne, dite_true]
  obtain ⟨⟨u, v⟩, hmem, heq⟩ := exists_mem_eq_inf' hne (fun p : X × X => len p.1 p.2)
  obtain ⟨hu, hv, huv⟩ := (mem_filter.mp hmem).2
  exact ⟨u, v, hu, hv, huv, heq.symm⟩

theorem simplifyLen_pos_of_adj {X : Type} [Fintype X] (H : SimpleGraph X) {len : X → X → ℝ}
    (hlen_nn : ∀ u v, 0 ≤ len u v) (hlen_symm : ∀ u v, len u v = len v u)
    {a b : SimplifyVert H len} (hadj : (simplifyGraph H len).Adj a b) :
    0 < simplifyLen H len a b := by
  obtain ⟨u, v, hu, hv, huv, hlen⟩ := simplifyLen_exists_edge H len hadj
  rw [← hlen]
  rcases lt_or_eq_of_le (hlen_nn u v) with hpos | hz
  · exact hpos
  · exfalso
    have hz' : len v u = 0 := by rw [hlen_symm v u]; exact hz.symm
    have h0 : (zeroSubgraphSymm H len).Adj u v := ⟨huv, hz.symm, hz'⟩
    have heq : simplifyProj H len u = simplifyProj H len v := Quotient.sound h0.reachable
    exact hadj.1 (hu.symm.trans (heq.trans hv))

/-- Simplifying `(H, len)` by contracting zero-length edges produces a minor of `H`. -/
theorem simplifyGraph_isMinor {X : Type} [Fintype X] (H : SimpleGraph X) (len : X → X → ℝ) :
    IsMinor (simplifyGraph H len) H := by
  refine ⟨⟨fun a => univ.filter fun x : X => simplifyProj H len x = a, ?_, ?_, ?_, ?_⟩⟩
  · intro a
    obtain ⟨x, hx⟩ := Quotient.exists_rep a
    exact ⟨x, mem_filter.mpr ⟨mem_univ _, hx⟩⟩
  · intro a b hab
    rw [Finset.disjoint_left]
    intro x h1 h2
    exact hab ((mem_filter.mp h1).2.symm.trans (mem_filter.mp h2).2)
  · intro a
    obtain ⟨x₀, hx₀⟩ := Quotient.exists_rep a
    have : Nonempty ((univ.filter fun x : X => simplifyProj H len x = a : Finset X) : Set X) :=
      ⟨⟨x₀, mem_filter.mpr ⟨mem_univ _, hx₀⟩⟩⟩
    refine SimpleGraph.Connected.mk fun u v => ?_
    have hu : simplifyProj H len u.1 = a := (mem_filter.mp u.2).2
    have hv : simplifyProj H len v.1 = a := (mem_filter.mp v.2).2
    have hreach : (zeroSubgraphSymm H len).Reachable u.1 v.1 := Quotient.exact (hu.trans hv.symm)
    obtain ⟨w⟩ := hreach
    have hlift : ∀ {p q : X} (wl : (zeroSubgraphSymm H len).Walk p q) (hpa : simplifyProj H len p = a),
        (H.induce ((univ.filter fun x : X => simplifyProj H len x = a : Finset X) : Set X)).Reachable
          ⟨p, mem_filter.mpr ⟨mem_univ _, hpa⟩⟩
          ⟨q, mem_filter.mpr ⟨mem_univ _, (Quotient.sound (show (zeroSubgraphSymm H len).Reachable p q from ⟨wl⟩)).symm.trans hpa⟩⟩ := by
      intro p q wl
      induction wl with
      | nil => intro _; exact SimpleGraph.Reachable.refl _
      | @cons p q r hpq rest ih =>
        intro hpa
        have hqa : simplifyProj H len q = a := (Quotient.sound hpq.reachable).symm.trans hpa
        have hadj : (H.induce ((univ.filter fun x : X => simplifyProj H len x = a : Finset X) : Set X)).Adj
            ⟨p, mem_filter.mpr ⟨mem_univ _, hpa⟩⟩ ⟨q, mem_filter.mpr ⟨mem_univ _, hqa⟩⟩ := hpq.1
        exact hadj.reachable.trans (ih hqa)
    exact hlift w hu
  · intro a b hab
    rcases hab.2 with ⟨u, v, hu, hv, huv⟩
    exact ⟨u, mem_filter.mpr ⟨mem_univ _, hu⟩, v, mem_filter.mpr ⟨mem_univ _, hv⟩, huv⟩

/-- Zero-length walk lift inside a single equivalence class has `walkLen = 0`. -/
theorem zeroWalk_lift {X : Type} (H : SimpleGraph X) (len : X → X → ℝ)
    {x y : X} (h : simplifyProj H len x = simplifyProj H len y) :
    ∃ p : H.Walk x y, walkLen len p = 0 := by
  have hreach : (zeroSubgraphSymm H len).Reachable x y := Quotient.exact h
  obtain ⟨w⟩ := hreach
  clear h
  induction w with
  | nil => exact ⟨SimpleGraph.Walk.nil, rfl⟩
  | @cons a b c hab _ ih =>
    obtain ⟨p, hp⟩ := ih
    exact ⟨SimpleGraph.Walk.cons hab.1 p, by simp [walkLen, hab.2.1, hp]⟩

/-- Simplification preserves reachability and exact shortest-path distances. -/
theorem simplifyGraph_dist {X : Type} [Fintype X] (H : SimpleGraph X) {len : X → X → ℝ}
    (hlen_nn : ∀ u v, 0 ≤ len u v) (x y : X) :
    (H.Reachable x y ↔ (simplifyGraph H len).Reachable (simplifyProj H len x) (simplifyProj H len y)) ∧
    (H.Reachable x y →
      graphDist (simplifyGraph H len) (simplifyLen H len) (simplifyProj H len x) (simplifyProj H len y) =
        graphDist H len x y) := by
  have hcast_len : ∀ {u' v' w' : SimplifyVert H len} (h : u' = v')
      (q : (simplifyGraph H len).Walk v' w'),
      walkLen (simplifyLen H len) (h.symm ▸ q) = walkLen (simplifyLen H len) q := fun h q => by
    subst h; rfl
  have hproj_walk : ∀ {u v : X} (p : H.Walk u v),
      ∃ pQ : (simplifyGraph H len).Walk (simplifyProj H len u) (simplifyProj H len v),
        walkLen (simplifyLen H len) pQ ≤ walkLen len p := by
    intro u v p
    induction p with
    | nil => exact ⟨SimpleGraph.Walk.nil, le_rfl⟩
    | @cons a b c hab _ ih =>
      obtain ⟨pQ, hpQ⟩ := ih
      by_cases heq : simplifyProj H len a = simplifyProj H len b
      · exact ⟨heq.symm ▸ pQ, by
          rw [hcast_len heq pQ, walkLen]
          linarith [hlen_nn a b]⟩
      · have hadjQ : (simplifyGraph H len).Adj (simplifyProj H len a) (simplifyProj H len b) :=
          ⟨heq, a, b, rfl, rfl, hab⟩
        exact ⟨SimpleGraph.Walk.cons hadjQ pQ, by
          simp only [walkLen]
          linarith [simplifyLen_le_of_adj H len hab]⟩
  have hlift_walk : ∀ {a b : SimplifyVert H len} (pQ : (simplifyGraph H len).Walk a b),
      ∀ u v : X, simplifyProj H len u = a → simplifyProj H len v = b →
      ∃ p : H.Walk u v, walkLen len p = walkLen (simplifyLen H len) pQ := by
    intro a b pQ
    induction pQ with
    | nil =>
      intro u v hu hv
      exact zeroWalk_lift H len (hu.trans hv.symm)
    | @cons a b c hab _ ih =>
      intro u v hu hv
      obtain ⟨u₁, v₁, hu₁, hv₁, huv₁, hlen₁⟩ := simplifyLen_exists_edge H len hab
      obtain ⟨p0, hp0⟩ := zeroWalk_lift H len (hu.trans hu₁.symm)
      obtain ⟨p2, hp2⟩ := ih v₁ v hv₁ hv
      exact ⟨p0.append (SimpleGraph.Walk.cons huv₁ p2), by
        rw [walkLen_append, hp0, walkLen, hlen₁, hp2, zero_add]; rfl⟩
  have hreach_iff : H.Reachable x y ↔
      (simplifyGraph H len).Reachable (simplifyProj H len x) (simplifyProj H len y) := by
    constructor
    · rintro ⟨p⟩; obtain ⟨pQ, _⟩ := hproj_walk p; exact ⟨pQ⟩
    · rintro ⟨pQ⟩; obtain ⟨p, _⟩ := hlift_walk pQ x y rfl rfl; exact ⟨p⟩
  refine ⟨hreach_iff, fun hxy => le_antisymm ?_ ?_⟩
  · obtain ⟨p, _, hp⟩ := exists_shortest_path H hlen_nn hxy
    obtain ⟨pQ, hpQ⟩ := hproj_walk p
    exact (graphDist_le_walkLen _ (simplifyLen_nonneg H hlen_nn) pQ).trans (hpQ.trans_eq hp)
  · obtain ⟨pQ, _, hpQ⟩ := exists_shortest_path (simplifyGraph H len)
      (simplifyLen_nonneg H hlen_nn) (hreach_iff.mp hxy)
    obtain ⟨p, hp⟩ := hlift_walk pQ x y rfl rfl
    exact (graphDist_le_walkLen H hlen_nn p).trans_eq (hp.trans hpQ)

/-- A connected component `C` of `H` induces a connected graph with identical shortest-path distances. -/
theorem component_connected_and_dist {X : Type} [Fintype X] (H : SimpleGraph X)
    {len : X → X → ℝ} (hlen_nn : ∀ u v, 0 ≤ len u v)
    (q : Quotient H.reachableSetoid) :
    let C : Set X := { x : X | Quotient.mk H.reachableSetoid x = q }
    (H.induce C).Connected ∧
    ∀ u v : C, graphDist (H.induce C) (fun a b => len a.1 b.1) u v = graphDist H len u.1 v.1 := by
  intro C
  obtain ⟨x₀, hx₀⟩ := Quotient.exists_rep q
  have : Nonempty C := ⟨⟨x₀, hx₀⟩⟩
  have hlift : ∀ {a b : X} (p : H.Walk a b) (ha : a ∈ C),
      ∃ (hb : b ∈ C) (pC : (H.induce C).Walk ⟨a, ha⟩ ⟨b, hb⟩),
        walkLen (fun u v => len u.1 v.1) pC = walkLen len p := by
    intro a b p
    induction p with
    | nil => intro ha; exact ⟨ha, SimpleGraph.Walk.nil, rfl⟩
    | @cons a b c hab _ ih =>
      intro ha
      have hb : b ∈ C := (Quotient.sound hab.reachable).symm.trans ha
      obtain ⟨hc, pC, hpC⟩ := ih hb
      exact ⟨hc, SimpleGraph.Walk.cons (show (H.induce C).Adj ⟨a, ha⟩ ⟨b, hb⟩ from hab) pC,
        by simp [walkLen, hpC]⟩
  have hproj : ∀ {u v : C} (pC : (H.induce C).Walk u v),
      ∃ p : H.Walk u.1 v.1, walkLen len p = walkLen (fun a b => len a.1 b.1) pC := by
    intro u v pC
    induction pC with
    | nil => exact ⟨SimpleGraph.Walk.nil, rfl⟩
    | @cons a b c hab _ ih =>
      obtain ⟨p, hp⟩ := ih
      exact ⟨SimpleGraph.Walk.cons hab p, by simp [walkLen, hp]⟩
  have hconn : (H.induce C).Connected := by
    refine SimpleGraph.Connected.mk fun u v => ?_
    have hreach : H.Reachable u.1 v.1 := Quotient.exact (u.2.trans v.2.symm)
    obtain ⟨p⟩ := hreach
    obtain ⟨_, pC, _⟩ := hlift p u.2
    exact ⟨pC⟩
  refine ⟨hconn, fun u v => le_antisymm ?_ ?_⟩
  · have hreach : H.Reachable u.1 v.1 := Quotient.exact (u.2.trans v.2.symm)
    obtain ⟨p, _, hp⟩ := exists_shortest_path H hlen_nn hreach
    obtain ⟨_, pC, hpC⟩ := hlift p u.2
    exact (graphDist_le_walkLen _ (fun a b => hlen_nn a.1 b.1) pC).trans_eq (hpC.trans hp)
  · obtain ⟨pC, _, hpC⟩ := exists_shortest_path (H.induce C) (fun a b => hlen_nn a.1 b.1)
      (hconn.preconnected u v)
    obtain ⟨p, hp⟩ := hproj pC
    exact (graphDist_le_walkLen H hlen_nn p).trans_eq (hp.trans hpC)

end SimplifyGraph

/-! #### Part 2: Geodesic `A`-separated net packing and near-point rounding (`band_near_choice`) -/

section NearPoints

/-- Maximal `A`-separated net on a single geodesic `p`: covers `p.support` within `A` and has at
most `⌊2 R / A⌋ + 1` points within distance `R` of any vertex `x`. -/
theorem geodesic_net_packing {X : Type} [Fintype X] {H : SimpleGraph X}
    {len : X → X → ℝ} (hlen_nn : ∀ u v, 0 ≤ len u v) (hlen_symm : ∀ u v, len u v = len v u)
    {A : ℝ} (hA : 0 < A) {a b : X} (p : H.Walk a b) (hp : IsGeodesic H len p) :
    ∃ net : Finset X,
      net ⊆ p.support.toFinset ∧
      (∀ w ∈ p.support, ∃ q ∈ net, graphDist H len w q ≤ A) ∧
      (∀ (x : X) (R : ℝ), 0 ≤ R →
        (net.filter fun q => H.Reachable x q ∧ graphDist H len x q ≤ R).card ≤
          Nat.floor (2 * R / A) + 1) := by
  let Pset : Finset X := p.support.toFinset
  let Sep : Finset (Finset X) :=
    Pset.powerset.filter fun M => ∀ q₁ ∈ M, ∀ q₂ ∈ M, q₁ ≠ q₂ → A < graphDist H len q₁ q₂
  have hempty : ∅ ∈ Sep := mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _), by simp⟩
  obtain ⟨net, hnet_mem, hnet_max⟩ := Finset.exists_max_image Sep Finset.card ⟨∅, hempty⟩
  obtain ⟨hnet_sub, hnet_sep⟩ := mem_filter.mp hnet_mem
  have hnet_P : net ⊆ Pset := mem_powerset.mp hnet_sub
  refine ⟨net, hnet_P, ?_, ?_⟩
  · intro w hw
    by_cases hwin : w ∈ net
    · exact ⟨w, hwin, by rw [graphDist_refl H hlen_nn w]; exact hA.le⟩
    · by_contra hfar; push Not at hfar
      have hins : insert w net ∈ Sep := by
        refine mem_filter.mpr ⟨mem_powerset.mpr (insert_subset (List.mem_toFinset.mpr hw) hnet_P), ?_⟩
        intro q₁ h1 q₂ h2 hne
        rcases mem_insert.mp h1 with rfl | h1' <;> rcases mem_insert.mp h2 with rfl | h2'
        · exact (hne rfl).elim
        · exact hfar q₂ h2'
        · rw [graphDist_symm H hlen_symm]; exact hfar q₁ h1'
        · exact hnet_sep q₁ h1' q₂ h2' hne
      have hle := hnet_max (insert w net) hins
      rw [card_insert_of_notMem hwin] at hle; omega
  · intro x R hR
    let S := net.filter fun q => H.Reachable x q ∧ graphDist H len x q ≤ R
    by_cases hSne : S.Nonempty
    · let t (q : X) : ℝ := graphDist H len a q
      obtain ⟨qmin, hqmin_S, hqmin⟩ := Finset.exists_min_image S t hSne
      let K : ℕ := Nat.floor (2 * R / A) + 1
      have hdiff : ∀ q ∈ S, 0 ≤ t q - t qmin ∧ t q - t qmin ≤ 2 * R := by
        intro q hqS
        have h1 : 0 ≤ t q - t qmin := sub_nonneg.mpr (hqmin q hqS)
        have hq_p : q ∈ p.support := List.mem_toFinset.mp (hnet_P (mem_filter.mp hqS).1)
        have hqm_p : qmin ∈ p.support := List.mem_toFinset.mp (hnet_P (mem_filter.mp hqmin_S).1)
        have hgeod := geodesic_dist_eq_abs_sub hlen_nn hlen_symm p hp.2 hq_p hqm_p
        have htri := graphDist_tri H hlen_nn (mem_filter.mp hqS).2.1.symm (mem_filter.mp hqmin_S).2.1
        rw [graphDist_symm H hlen_symm q x] at htri
        have hle2R : graphDist H len q qmin ≤ 2 * R := by
          linarith [(mem_filter.mp hqS).2.2, (mem_filter.mp hqmin_S).2.2]
        have habs : |t q - t qmin| ≤ 2 * R := hgeod ▸ hle2R
        exact ⟨h1, (abs_of_nonneg h1) ▸ habs⟩
      let bucket (q : X) : ℕ := Nat.floor ((t q - t qmin) / A)
      have hbucket_lt : ∀ q ∈ S, bucket q < K := by
        intro q hqS
        have hle : (t q - t qmin) / A ≤ 2 * R / A :=
          div_le_div_of_nonneg_right (hdiff q hqS).2 hA.le
        have hfl : bucket q ≤ Nat.floor (2 * R / A) := Nat.floor_mono hle
        omega
      have hbucket_inj : ∀ q₁ ∈ S, ∀ q₂ ∈ S, bucket q₁ = bucket q₂ → q₁ = q₂ := by
        intro q₁ h1 q₂ h2 hbeq
        by_contra hne
        have hq1_p : q₁ ∈ p.support := List.mem_toFinset.mp (hnet_P (mem_filter.mp h1).1)
        have hq2_p : q₂ ∈ p.support := List.mem_toFinset.mp (hnet_P (mem_filter.mp h2).1)
        have hsep := hnet_sep q₁ (mem_filter.mp h1).1 q₂ (mem_filter.mp h2).1 hne
        have hgeod := geodesic_dist_eq_abs_sub hlen_nn hlen_symm p hp.2 hq1_p hq2_p
        have habs : A < |t q₁ - t q₂| := hgeod ▸ hsep
        have hdiv : 1 < |(t q₁ - t qmin) / A - (t q₂ - t qmin) / A| := by
          have hsub : (t q₁ - t qmin) / A - (t q₂ - t qmin) / A = (t q₁ - t q₂) / A := by ring
          rw [hsub, abs_div, abs_of_pos hA]
          exact (one_lt_div hA).mpr habs
        have hnn1 : 0 ≤ (t q₁ - t qmin) / A := div_nonneg (hdiff q₁ h1).1 hA.le
        have hnn2 : 0 ≤ (t q₂ - t qmin) / A := div_nonneg (hdiff q₂ h2).1 hA.le
        have hfl1 := Nat.floor_le hnn1
        have hlt1 := Nat.lt_floor_add_one ((t q₁ - t qmin) / A)
        have hfl2 := Nat.floor_le hnn2
        have hlt2 := Nat.lt_floor_add_one ((t q₂ - t qmin) / A)
        have hcast : (bucket q₁ : ℝ) = (bucket q₂ : ℝ) := by exact_mod_cast hbeq
        dsimp only [bucket] at hcast
        have hlt_abs : |(t q₁ - t qmin) / A - (t q₂ - t qmin) / A| < 1 :=
          abs_lt.mpr ⟨by linarith, by linarith⟩
        linarith
      calc S.card
          = (S.image bucket).card :=
            (card_image_of_injOn fun q₁ h1 q₂ h2 h => hbucket_inj q₁ h1 q₂ h2 h).symm
        _ ≤ (Finset.range K).card :=
            card_le_card fun k hk => by
              rcases mem_image.mp hk with ⟨q, hq, rfl⟩
              exact mem_range.mpr (hbucket_lt q hq)
        _ = K := card_range K
    · change S.card ≤ _
      rw [Finset.not_nonempty_iff_eq_empty.mp hSne, card_empty]; exact Nat.zero_le _

/-- `Real.log 200 ≤ 6` (since `200 < e^6` as `2 < e` and `200 < 2^8`, in fact `(5/2)^6 > 244 > 200`). -/
theorem log_200_le_six : Real.log 200 ≤ 6 := by
  have he : (5 / 2 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have hpow : (200 : ℝ) < Real.exp 6 := by
    have h6 : Real.exp 6 = (Real.exp 1) ^ 6 := by
      rw [← Real.exp_nat_mul]; norm_num
    rw [h6]
    have h1 : ((5 / 2 : ℝ) ^ 6) < (Real.exp 1) ^ 6 :=
      pow_lt_pow_left₀ he (by norm_num) (by norm_num)
    have h2 : (200 : ℝ) < (5 / 2 : ℝ) ^ 6 := by norm_num
    linarith
  calc Real.log 200 ≤ Real.log (Real.exp 6) := Real.log_le_log (by norm_num) hpow.le
    _ = 6 := Real.log_exp 6

/-- Unified near-point rounding in a band `[A, 2A)` around `≤ ℓ` geodesics (`main.tex` §3). -/
theorem band_near_choice {V T X : Type} [Fintype V] [Fintype T] [Nonempty T] [Fintype X]
    (δ : Distance V) (D : Distance T) (ι : T → V)
    (H : SimpleGraph X) (hconn : H.Connected)
    (lenX : X → X → ℝ) (hlen_nn : ∀ u v, 0 ≤ lenX u v) (hlen_symm : ∀ u v, lenX u v = lenX v u)
    (mark : T → X)
    (hdom : ∀ x y, D.D x y ≤ δ.D (ι x) (ι y))
    (hagree : ∀ x y, δ.D (ι x) (ι y) = graphDist H lenX (mark x) (mark y))
    {ℓ : ℕ} {S : Finset X} (hS : IsGeodesicUnion H lenX ℓ S)
    {A : ℝ} (hA : 0 < A) (Near : Finset V)
    (hht : ∀ v ∈ Near, height δ ι v < 2 * A)
    (hnear : ∀ v ∈ Near, ∃ s ∈ S, ∃ t : T, δ.D v (ι t) ≤ 21 * A ∧ graphDist H lenX (mark t) s ≤ 23 * A) :
    ∃ (Ω : Type) (_ : Fintype Ω) (μ : Law Ω) (R : Ω → V → T),
      (∀ v ∈ Near, μ.avg (fun ω => δ.D v (ι (R ω v))) ≤ 276 * F (ℓ : ℝ) * A) ∧
      (∀ v ∈ Near, ∀ w ∈ Near, δ.D v w < A →
        μ.avg (fun ω => D.D (R ω v) (R ω w)) ≤ 276 * F (ℓ : ℝ) * δ.D v w) := by
  have hℓ0 : (0 : ℝ) ≤ (ℓ : ℝ) := by positivity
  by_cases hNear_ne : Near.Nonempty
  · rcases hS with ⟨m, hmℓ, u, v, p, hp_geod, hS_iff⟩
    have hnet_ex : ∀ r : Fin m, ∃ net : Finset X,
        net ⊆ (p r).support.toFinset ∧
        (∀ w ∈ (p r).support, ∃ q ∈ net, graphDist H lenX w q ≤ A) ∧
        (∀ (x : X) (R : ℝ), 0 ≤ R →
          (net.filter fun q => H.Reachable x q ∧ graphDist H lenX x q ≤ R).card ≤
            Nat.floor (2 * R / A) + 1) :=
      fun r => geodesic_net_packing hlen_nn hlen_symm hA (p r) (hp_geod r)
    choose Y hY_sub hY_cov hY_pack using hnet_ex
    let Yall : Finset X := univ.biUnion Y
    -- For each `y ∈ Yall` within `24 A` of `mark T`, pick a closest terminal `tOf y`!
    let closestT (y : X) : T :=
      (exists_mem_eq_inf' (univ_nonempty : (univ : Finset T).Nonempty)
        (fun t => graphDist H lenX y (mark t))).choose
    have hclosestT_le : ∀ (y : X) (t : T),
        graphDist H lenX y (mark (closestT y)) ≤ graphDist H lenX y (mark t) := by
      intro y t
      have hsp := (exists_mem_eq_inf' (univ_nonempty : (univ : Finset T).Nonempty)
        (fun t => graphDist H lenX y (mark t))).choose_spec.2
      change graphDist H lenX y (mark (closestT y)) ≤ _
      rw [← hsp]
      exact Finset.inf'_le _ (mem_univ t)
    let Ygood : Finset X := Yall.filter fun y => graphDist H lenX y (mark (closestT y)) ≤ 24 * A
    let L : Finset T := Ygood.image closestT
    -- Covering within `69 A`:
    have hcover : ∀ x ∈ Near, ∃ t ∈ L, δ.D x (ι t) ≤ 69 * A := by
      intro x hx
      obtain ⟨s, hsS, t₀, hxt₀, ht₀s⟩ := hnear x hx
      obtain ⟨r, hsr⟩ := (hS_iff s).mp hsS
      obtain ⟨y, hyY, hsy⟩ := hY_cov r s hsr
      have hy_all : y ∈ Yall := mem_biUnion.mpr ⟨r, mem_univ r, hyY⟩
      have hyt₀ : graphDist H lenX y (mark t₀) ≤ 24 * A := by
        have htri := graphDist_tri H hlen_nn (hconn.preconnected y s) (hconn.preconnected s (mark t₀))
        rw [graphDist_symm H hlen_symm y s, graphDist_symm H hlen_symm s (mark t₀)] at htri
        linarith
      have hgood : y ∈ Ygood := mem_filter.mpr ⟨hy_all, (hclosestT_le y t₀).trans hyt₀⟩
      refine ⟨closestT y, mem_image_of_mem closestT hgood, ?_⟩
      have hdist_t : graphDist H lenX (mark t₀) (mark (closestT y)) ≤ 48 * A := by
        have htri := graphDist_tri H hlen_nn (hconn.preconnected (mark t₀) y)
          (hconn.preconnected y (mark (closestT y)))
        rw [graphDist_symm H hlen_symm (mark t₀) y] at htri
        linarith [hclosestT_le y t₀]
      have htriV := δ.tri x (ι t₀) (ι (closestT y))
      rw [hagree t₀ (closestT y)] at htriV
      linarith
    have hL_ne : L.Nonempty := by
      obtain ⟨x₀, hx₀⟩ := hNear_ne
      obtain ⟨t, htL, _⟩ := hcover x₀ hx₀
      exact ⟨t, htL⟩
    -- Local list size within `(69 J + 2) A`:
    let J : ℝ := max 2 (Real.logb 2 (2 + (ℓ : ℝ)))
    have hJ2 : 2 ≤ J := le_max_left _ _
    let perPath : ℕ := Nat.floor (2 * (69 * J + 28)) + 1
    let N : ℕ := max 1 (ℓ * perPath)
    have hN1 : 1 ≤ N := le_max_left _ _
    have hlocal : ∀ x ∈ Near, (L.filter fun t => δ.D x (ι t) ≤ (69 * J + 2) * A).card ≤ N := by
      intro x hx
      obtain ⟨tx, htx⟩ := exists_nearest_terminal δ ι x
      have htx_lt : δ.D x (ι tx) < 2 * A := htx.trans_lt (hht x hx)
      let R : ℝ := (69 * J + 28) * A
      have hR0 : 0 ≤ R := by positivity
      let CandY : Finset X := Ygood.filter fun y => graphDist H lenX (mark tx) y ≤ R
      have hsub : (L.filter fun t => δ.D x (ι t) ≤ (69 * J + 2) * A) ⊆ CandY.image closestT := by
        intro t ht
        obtain ⟨htL, htd⟩ := mem_filter.mp ht
        obtain ⟨y, hygood, rfl⟩ := mem_image.mp htL
        refine mem_image_of_mem closestT (mem_filter.mpr ⟨hygood, ?_⟩)
        have hy24 : graphDist H lenX y (mark (closestT y)) ≤ 24 * A := (mem_filter.mp hygood).2
        have hd_tx_t : graphDist H lenX (mark tx) (mark (closestT y)) ≤ (69 * J + 4) * A := by
          rw [← hagree tx (closestT y)]
          have htri := δ.tri (ι tx) x (ι (closestT y))
          rw [δ.symm (ι tx) x] at htri
          linarith
        have htriX := graphDist_tri H hlen_nn (hconn.preconnected (mark tx) (mark (closestT y)))
          (hconn.preconnected (mark (closestT y)) y)
        rw [graphDist_symm H hlen_symm (mark (closestT y)) y] at htriX
        dsimp only [R]; linarith
      have hCandY_le : CandY.card ≤ m * perPath := by
        have hCand_sub : CandY ⊆ univ.biUnion fun r : Fin m =>
            (Y r).filter fun y => H.Reachable (mark tx) y ∧ graphDist H lenX (mark tx) y ≤ R := by
          intro y hy
          obtain ⟨hygood, hyR⟩ := mem_filter.mp hy
          obtain ⟨r, _, hyr⟩ := mem_biUnion.mp (mem_filter.mp hygood).1
          exact mem_biUnion.mpr ⟨r, mem_univ r, mem_filter.mpr ⟨hyr, hconn.preconnected _ _, hyR⟩⟩
        calc CandY.card
            ≤ (univ.biUnion fun r : Fin m =>
                (Y r).filter fun y => H.Reachable (mark tx) y ∧ graphDist H lenX (mark tx) y ≤ R).card :=
              card_le_card hCand_sub
          _ ≤ ∑ r : Fin m, ((Y r).filter fun y =>
                H.Reachable (mark tx) y ∧ graphDist H lenX (mark tx) y ≤ R).card :=
              card_biUnion_le
          _ ≤ ∑ _r : Fin m, perPath := by
              apply sum_le_sum; intro r _
              have hpk := hY_pack r (mark tx) R hR0
              have hdiv : 2 * R / A = 2 * (69 * J + 28) := by dsimp only [R]; field_simp [hA.ne']
              rwa [hdiv] at hpk
          _ = m * perPath := by simp [smul_eq_mul]
      calc (L.filter fun t => δ.D x (ι t) ≤ (69 * J + 2) * A).card
          ≤ (CandY.image closestT).card := card_le_card hsub
        _ ≤ CandY.card := card_image_le
        _ ≤ m * perPath := hCandY_le
        _ ≤ ℓ * perPath := Nat.mul_le_mul_right perPath hmℓ
        _ ≤ N := le_max_right _ _
    -- Apply `lem_choice` + `local_choice_coeff_bound`!
    obtain ⟨Ω, hF, μ, R, _, hmov, hpair⟩ :=
      lem_choice δ D ι hdom hA (by norm_num : (2 : ℝ) ≤ 69) hJ2 Near L hL_ne N hN1 hcover hlocal
    have hN_real : (N : ℝ) ≤ 200 * (1 + (ℓ : ℝ)) * (1 + J) := by
      have hfl : (Nat.floor (2 * (69 * J + 28)) : ℝ) ≤ 2 * (69 * J + 28) :=
        Nat.floor_le (by positivity)
      have hpp : (perPath : ℝ) ≤ 138 * J + 57 := by
        dsimp only [perPath]; push_cast; linarith
      have hprod : ((ℓ * perPath : ℕ) : ℝ) ≤ 200 * (1 + (ℓ : ℝ)) * (1 + J) := by
        push_cast
        have : (ℓ : ℝ) * (perPath : ℝ) ≤ (ℓ : ℝ) * (138 * J + 57) :=
          mul_le_mul_of_nonneg_left hpp hℓ0
        nlinarith [hJ2, hℓ0]
      have h1 : (1 : ℝ) ≤ 200 * (1 + (ℓ : ℝ)) * (1 + J) := by nlinarith [hJ2, hℓ0]
      dsimp only [N]
      rcases le_total 1 (ℓ * perPath) with h | h
      · rw [max_eq_right h]; exact hprod
      · rw [max_eq_left h]; exact_mod_cast h1
    have hcoeff := local_choice_coeff_bound hℓ0 (c := 69) (by norm_num) (C_n := 200) (by norm_num)
      hN1 hN_real
    refine ⟨Ω, hF, μ, R, ?_, ?_⟩
    · intro x hx
      have h1 := hmov x hx
      have h2 : 69 * A * (J - 1) / Real.log J = A * (69 * (J - 1) / Real.log J) := by ring
      rw [h2] at h1
      have h3 : 69 * (J - 1) / Real.log J ≤ 276 * F (ℓ : ℝ) := by
        have := hcoeff.1; dsimp only [J] at *; linarith
      nlinarith [hA]
    · intro x hx w hw hlt
      have h1 := hpair x hx w hw hlt
      have h2 : (3 * δ.D x w / Real.log J) * (1 + Real.log (2 * (N : ℝ))) =
          ((3 / Real.log J) * (1 + Real.log (2 * (N : ℝ)))) * δ.D x w := by ring
      rw [h2] at h1
      have h3 : (3 / Real.log J) * (1 + Real.log (2 * (N : ℝ))) ≤ 276 * F (ℓ : ℝ) := by
        have hc2 := hcoeff.2
        have hlog200 := log_200_le_six
        have hF0 := F_pos hℓ0
        dsimp only [J] at *
        nlinarith
      exact h1.trans (mul_le_mul_of_nonneg_right h3 (δ.pos x w))
  · -- Empty `Near` set: trivial constant assignment!
    have hE : Near = ∅ := Finset.not_nonempty_iff_eq_empty.mp hNear_ne
    let t₀ : T := Classical.arbitrary T
    refine ⟨Unit, inferInstance, Law.atom (), fun _ _ => t₀, ?_, ?_⟩
    · intro v hv; rw [hE] at hv; exact (notMem_empty _ hv).elim
    · intro v hv; rw [hE] at hv; exact (notMem_empty _ hv).elim

end NearPoints

/-! #### Part 3: Planar remainder partition and avoiding-`S` shortest paths -/

section PlanarRemainder

/-- Shortest path avoidance: if every vertex of `S` lies strictly farther than `b` from `u` and
`graphDist H len u v ≤ b`, then `u ∉ S`, `v ∉ S`, and the intrinsic distance in `H - S` equals
`graphDist H len u v`. -/
theorem dist_avoiding_S_eq {X : Type} [Fintype X] (H : SimpleGraph X)
    {len : X → X → ℝ} (hlen_nn : ∀ a b, 0 ≤ len a b)
    (S : Finset X) {u v : X} {b : ℝ}
    (hreach : H.Reachable u v) (hd : graphDist H len u v ≤ b)
    (hfar : ∀ s ∈ S, b < graphDist H len u s) :
    ∃ (hu : u ∉ S) (hv : v ∉ S),
      (H.induce { x : X | x ∉ S }).Reachable ⟨u, hu⟩ ⟨v, hv⟩ ∧
      graphDist (H.induce { x : X | x ∉ S }) (fun a b => len a.1 b.1) ⟨u, hu⟩ ⟨v, hv⟩ =
        graphDist H len u v := by
  obtain ⟨w, _, hw⟩ := exists_shortest_path H hlen_nn hreach
  have hwin : ∀ z ∈ w.support, z ∉ S := by
    intro z hz hzS
    have hsp := SimpleGraph.Walk.take_spec w hz
    have hsum : walkLen len (w.takeUntil z hz) + walkLen len (w.dropUntil z hz) = walkLen len w := by
      rw [← walkLen_append, hsp]
    have h1 := graphDist_le_walkLen H hlen_nn (w.takeUntil z hz)
    have h2 := walkLen_nonneg hlen_nn (w.dropUntil z hz)
    linarith [hfar z hzS]
  have hu : u ∉ S := hwin u (SimpleGraph.Walk.start_mem_support w)
  have hv : v ∉ S := hwin v (SimpleGraph.Walk.end_mem_support w)
  have hlift : ∀ {a c : X} (p : H.Walk a c) (ha : a ∉ S) (hc : c ∉ S),
      (∀ z ∈ p.support, z ∉ S) →
      ∃ pS : (H.induce { x : X | x ∉ S }).Walk ⟨a, ha⟩ ⟨c, hc⟩,
        walkLen (fun x y => len x.1 y.1) pS = walkLen len p := by
    intro a c p
    induction p with
    | nil => intro ha hc _; exact ⟨SimpleGraph.Walk.nil, rfl⟩
    | @cons a b c hab _ ih =>
      intro ha hc hin
      have hb : b ∉ S := hin b (by simp)
      obtain ⟨pS, hpS⟩ := ih hb hc fun z hz => hin z (List.mem_cons_of_mem _ hz)
      exact ⟨SimpleGraph.Walk.cons (show (H.induce { x : X | x ∉ S }).Adj ⟨a, ha⟩ ⟨b, hb⟩ from hab) pS,
        by simp [walkLen, hpS]⟩
  obtain ⟨wS, hwS⟩ := hlift w hu hv hwin
  refine ⟨hu, hv, ⟨wS⟩, le_antisymm
    ((graphDist_le_walkLen _ (fun a b => hlen_nn a.1 b.1) wS).trans_eq (hwS.trans hw)) ?_⟩
  obtain ⟨pS, _, hpS⟩ := exists_shortest_path (H.induce { x : X | x ∉ S })
    (fun a b => hlen_nn a.1 b.1) ⟨wS⟩
  have hproj : ∀ {a c : { x : X | x ∉ S }} (q : (H.induce { x : X | x ∉ S }).Walk a c),
      ∃ qH : H.Walk a.1 c.1, walkLen len qH = walkLen (fun x y => len x.1 y.1) q := by
    intro a c q
    induction q with
    | nil => exact ⟨SimpleGraph.Walk.nil, rfl⟩
    | @cons a b c hab _ ih =>
      obtain ⟨qH, hqH⟩ := ih
      exact ⟨SimpleGraph.Walk.cons hab qH, by simp [walkLen, hqH]⟩
  obtain ⟨pH, hpH⟩ := hproj pS
  exact (graphDist_le_walkLen H hlen_nn pH).trans_eq (hpH.trans hpS)

/-- Componentwise planar random partition of `H - S` at diameter `Dstar > 0` with `β = 24000`,
using distinct part names in different components of `H - S`. -/
theorem planar_remainder_partition {X : Type} [Fintype X] (H : SimpleGraph X)
    {len : X → X → ℝ} (hlen_pos : ∀ u v, H.Adj u v → 0 < len u v)
    (hlen_nn : ∀ u v, 0 ≤ len u v) (hlen_symm : ∀ u v, len u v = len v u)
    (S : Finset X) (hplan : IsPlanar (H.induce { x : X | x ∉ S }))
    {Dstar : ℝ} (hD : 0 < Dstar) :
    let Rem := { x : X | x ∉ S }
    let Hrem := H.induce Rem
    let lenRem : Rem → Rem → ℝ := fun a b => len a.1 b.1
    ∃ P : RandomPartition Rem,
      (∀ ω (u v : Rem), P.part ω u = P.part ω v →
        Hrem.Reachable u v ∧ graphDist Hrem lenRem u v ≤ Dstar) ∧
      (∀ (x : Rem) (b : ℝ), 0 ≤ b →
        P.law.prob (fun ω => ∃ u v : Rem,
          Hrem.Reachable x u ∧ graphDist Hrem lenRem x u ≤ b ∧
          Hrem.Reachable x v ∧ graphDist Hrem lenRem x v ≤ b ∧
          P.part ω u ≠ P.part ω v) ≤ 24000 * b / Dstar) := by
  intro Rem Hrem lenRem
  let piece : Rem → Quotient Hrem.reachableSetoid := Quotient.mk Hrem.reachableSetoid
  have hcomp : ∀ q : Quotient Hrem.reachableSetoid,
      ∃ Pq : RandomPartition { x : Rem // piece x = q },
        (∀ ω (u v : { x : Rem // piece x = q }), Pq.part ω u = Pq.part ω v →
          graphDist Hrem lenRem u.1 v.1 ≤ Dstar) ∧
        (∀ (x : { x : Rem // piece x = q }) (b : ℝ), 0 ≤ b →
          Pq.law.prob (fun ω => ∃ u v : { z : Rem // piece z = q },
            graphDist Hrem lenRem x.1 u.1 ≤ b ∧ graphDist Hrem lenRem x.1 v.1 ≤ b ∧
            Pq.part ω u ≠ Pq.part ω v) ≤ 24000 * b / Dstar) := by
    intro q
    let C : Set Rem := { x : Rem | piece x = q }
    obtain ⟨hC_conn, hC_dist⟩ := component_connected_and_dist Hrem (fun a b => hlen_nn a.1 b.1) q
    have hC_plan : IsPlanar (Hrem.induce C) :=
      hasEulerGenus_fintype_congr (hasEulerGenus_induce C hplan)
    obtain ⟨Pq, hPq_diam, hPq_cut⟩ :=
      lem_planar (Hrem.induce C) hC_conn hC_plan (fun a b => lenRem a.1 b.1)
        (fun a b hab => hlen_pos a.1.1 b.1.1 hab) (fun a b => hlen_nn a.1.1 b.1.1)
        (fun a b => hlen_symm a.1.1 b.1.1) hD
    refine ⟨Pq, ?_, ?_⟩
    · intro ω u v heq
      rw [← hC_dist u v]
      exact hPq_diam ω u v heq
    · intro x b hb0
      have hcut := hPq_cut x b hb0
      refine (Pq.law.prob_mono ?_).trans hcut
      rintro ω ⟨u, v, hu, hv, hne⟩
      exact ⟨u, v, (hC_dist x u).symm ▸ hu, (hC_dist x v).symm ▸ hv, hne⟩
  choose Pq hPq_diam hPq_cut using hcomp
  obtain ⟨P, hP_same, hP_prob⟩ := combine_disjoint_partitions piece Pq
  refine ⟨P, ?_, ?_⟩
  · intro ω u v heq
    obtain ⟨hpiece, ωk, hsame⟩ := hP_same ω u v heq
    have hreach : Hrem.Reachable u v := Quotient.exact hpiece
    exact ⟨hreach, hPq_diam (piece u) ωk ⟨u, rfl⟩ ⟨v, hpiece.symm⟩ hsame⟩
  · intro x b hb0
    let q := piece x
    let A : Finset { z : Rem // piece z = q } := univ.filter fun z => graphDist Hrem lenRem x z.1 ≤ b
    have hprob_eq := hP_prob q A
    have hcut := hPq_cut q ⟨x, rfl⟩ b hb0
    have hle1 : P.law.prob (fun ω => ∃ u v : Rem,
          Hrem.Reachable x u ∧ graphDist Hrem lenRem x u ≤ b ∧
          Hrem.Reachable x v ∧ graphDist Hrem lenRem x v ≤ b ∧
          P.part ω u ≠ P.part ω v) ≤
        P.law.prob (fun ω => ∃ u ∈ A, ∃ v ∈ A, P.part ω u.1 ≠ P.part ω v.1) := by
      apply P.law.prob_mono
      rintro ω ⟨u, v, hru, hdu, hrv, hdv, hne⟩
      exact ⟨⟨u, (Quotient.sound hru).symm⟩, mem_filter.mpr ⟨mem_univ _, hdu⟩,
             ⟨v, (Quotient.sound hrv).symm⟩, mem_filter.mpr ⟨mem_univ _, hdv⟩, hne⟩
    have hle2 : (Pq q).law.prob (fun ωq => ∃ u ∈ A, ∃ v ∈ A, (Pq q).part ωq u ≠ (Pq q).part ωq v) ≤
        (Pq q).law.prob (fun ωq => ∃ u v : { z : Rem // piece z = q },
          graphDist Hrem lenRem x u.1 ≤ b ∧ graphDist Hrem lenRem x v.1 ≤ b ∧
          (Pq q).part ωq u ≠ (Pq q).part ωq v) := by
      apply (Pq q).law.prob_mono
      rintro ωq ⟨u, hu, v, hv, hne⟩
      exact ⟨u, v, (mem_filter.mp hu).2, (mem_filter.mp hv).2, hne⟩
    exact (hle1.trans_eq hprob_eq).trans (hle2.trans hcut)

end PlanarRemainder

/-! #### Part 4: Far points in the input case (`band_far_input`) and host case (`band_far_host`) -/

section FarPoints

/-- Helper: product of finitely many finite probability laws factors the expectation of a product. -/
theorem piLaw_prod_avg {ι : Type} [Fintype ι] (Ω : ι → Type) [∀ i, Fintype (Ω i)]
    (μ : ∀ i, Law (Ω i)) (f : ∀ i, Ω i → ℝ) :
    (piLaw Ω μ).avg (fun ω => ∏ i, f i (ω i)) = ∏ i, (μ i).avg (f i) := by
  simp only [Law.avg, piLaw]
  have hterm : ∀ ω : ∀ i, Ω i, (∏ i, (μ i).w (ω i)) * (∏ i, f i (ω i)) =
      ∏ i, ((μ i).w (ω i) * f i (ω i)) := fun ω => (Finset.prod_mul_distrib).symm
  simp_rw [hterm]
  exact (Fintype.prod_sum fun i x => (μ i).w x * f i x).symm

/-- Helper: probability of a conjunction over all coordinates under `piLaw`. -/
theorem piLaw_prob_forall {ι : Type} [Fintype ι] (Ω : ι → Type) [∀ i, Fintype (Ω i)]
    (μ : ∀ i, Law (Ω i)) (P : ∀ i, Ω i → Prop) :
    (piLaw Ω μ).prob (fun ω => ∀ i, P i (ω i)) = ∏ i, (μ i).prob (P i) := by
  simp only [Law.prob]
  have hbit : ∀ ω : ∀ i, Ω i, bit (∀ i, P i (ω i)) = ∏ i, bit (P i (ω i)) := by
    intro ω
    by_cases h : ∀ i, P i (ω i)
    · calc bit (∀ i, P i (ω i)) = 1 := by simp [bit, h]
        _ = ∏ i, bit (P i (ω i)) := (Finset.prod_eq_one fun i _ => by simp [bit, h i]).symm
    · simp only [h, bit, ite_false]
      push Not at h
      obtain ⟨i₀, hi₀⟩ := h
      exact (Finset.prod_eq_zero (mem_univ i₀) (by simp [hi₀])).symm
  simp_rw [hbit]
  exact piLaw_prod_avg Ω μ (fun i x => bit (P i x))

/-- Union bound over a finite index set for `Law.prob`. -/
theorem law_prob_exists_le {Ω ι : Type} [Fintype Ω] [Fintype ι] (μ : Law Ω)
    (P : ι → Ω → Prop) :
    μ.prob (fun ω => ∃ i : ι, P i ω) ≤ ∑ i : ι, μ.prob (P i) := by
  simp only [Law.prob, ← μ.sums univ]
  apply μ.mono
  intro ω
  by_cases h : ∃ i : ι, P i ω
  · obtain ⟨i₀, hi₀⟩ := h
    have h1 : bit (∃ i : ι, P i ω) = 1 := by simp [bit, show ∃ i, P i ω from ⟨i₀, hi₀⟩]
    rw [h1]
    have hle := Finset.single_le_sum (s := (univ : Finset ι)) (f := fun i => bit (P i ω))
      (fun _ _ => bit_nonneg _) (mem_univ i₀)
    have h2 : bit (P i₀ ω) = 1 := by simp [bit, hi₀]
    linarith
  · simp only [h, bit, ite_false]
    exact sum_nonneg fun _ _ => bit_nonneg _

/-- Shortest-path pseudometric `Distance X` on a connected weighted graph `(H, len)`. -/
def graphDistance {X : Type} (H : SimpleGraph X) (hconn : H.Connected)
    {len : X → X → ℝ} (hlen_nn : ∀ u v, 0 ≤ len u v) (hlen_symm : ∀ u v, len u v = len v u) :
    Distance X where
  D := graphDist H len
  refl := fun u => graphDist_refl H hlen_nn u
  symm := fun u v => graphDist_symm H hlen_symm u v
  tri := fun u v w => graphDist_tri H hlen_nn (hconn.preconnected u v) (hconn.preconnected v w)

/-- Far points in the input graph (`main.tex` §3):
partition `H - S` componentwise at diameter `A`, pick a far representative in each part meeting `Far`,
and assign to its nearest terminal. Movement `≤ 3 A`, pair distance `≤ 168000 b` for `b < A`. -/
theorem band_far_input {X T : Type} [Fintype X] [Fintype T] [Nonempty T]
    (H : SimpleGraph X) (hconn : H.Connected)
    (len : X → X → ℝ) (hlen_pos : ∀ u v, H.Adj u v → 0 < len u v)
    (hlen_nn : ∀ u v, 0 ≤ len u v) (hlen_symm : ∀ u v, len u v = len v u)
    (D : Distance T) (ι : T → X)
    (hdom : ∀ x y, D.D x y ≤ graphDist H len (ι x) (ι y))
    (S : Finset X) (hplan : IsPlanar (H.induce { x : X | x ∉ S }))
    {A : ℝ} (hA : 0 < A) (Far : Finset X)
    (hht : ∀ v ∈ Far, height (graphDistance H hconn hlen_nn hlen_symm) ι v < 2 * A)
    (hfar : ∀ v ∈ Far, ∀ s ∈ S, 20 * A < graphDist H len v s) :
    ∃ (Ω : Type) (_ : Fintype Ω) (μ : Law Ω) (R : Ω → X → T),
      (∀ ω, ∀ v ∈ Far, graphDist H len v (ι (R ω v)) ≤ 3 * A) ∧
      (∀ v ∈ Far, ∀ w ∈ Far, graphDist H len v w < A →
        μ.avg (fun ω => D.D (R ω v) (R ω w)) ≤ 168000 * graphDist H len v w) := by
  let δ := graphDistance H hconn hlen_nn hlen_symm
  let Rem := { x : X | x ∉ S }
  let Hrem := H.induce Rem
  let lenRem : Rem → Rem → ℝ := fun a b => len a.1 b.1
  have hFar_notS : ∀ v ∈ Far, v ∉ S := fun v hv hvS => by
    have h1 := hfar v hv v hvS
    rw [graphDist_refl H hlen_nn v] at h1
    linarith
  obtain ⟨P, hP_diam, hP_cut⟩ := planar_remainder_partition H hlen_pos hlen_nn hlen_symm S hplan hA
  let t₀ : T := Classical.arbitrary T
  let nearest (v : X) : T := (exists_nearest_terminal δ ι v).choose
  have hnearest_spec : ∀ v : X, graphDist H len v (ι (nearest v)) = height δ ι v :=
    fun v => (exists_nearest_terminal δ ι v).choose_spec
  -- For each `ω` and part `c`, if some `v ∈ Far` has `P.part ω ⟨v, _⟩ = c`, pick one representative `rep ω c ∈ Far`!
  let inPart (ω : P.Ω) (c : ℕ) : Finset X :=
    Far.filter fun v => ∃ hv : v ∉ S, P.part ω ⟨v, hv⟩ = c
  let R : P.Ω → X → T := fun ω v =>
    if hv : v ∈ Far then
      let c := P.part ω ⟨v, hFar_notS v hv⟩
      have hne : (inPart ω c).Nonempty := ⟨v, mem_filter.mpr ⟨hv, hFar_notS v hv, rfl⟩⟩
      nearest hne.choose
    else t₀
  have hR_rep : ∀ ω (v : X) (hv : v ∈ Far),
      ∃ rep ∈ Far, ∃ hrep : rep ∉ S,
        P.part ω ⟨rep, hrep⟩ = P.part ω ⟨v, hFar_notS v hv⟩ ∧ R ω v = nearest rep := by
    intro ω v hv
    let c := P.part ω ⟨v, hFar_notS v hv⟩
    have hne : (inPart ω c).Nonempty := ⟨v, mem_filter.mpr ⟨hv, hFar_notS v hv, rfl⟩⟩
    have hsp := mem_filter.mp hne.choose_spec
    obtain ⟨hrepS, hrepC⟩ := hsp.2
    refine ⟨hne.choose, hsp.1, hrepS, hrepC, ?_⟩
    simp only [R, hv, dite_true]
  have hR_same : ∀ ω (v : X) (hv : v ∈ Far) (w : X) (hw : w ∈ Far),
      P.part ω ⟨v, hFar_notS v hv⟩ = P.part ω ⟨w, hFar_notS w hw⟩ → R ω v = R ω w := by
    intro ω v hv w hw heq
    simp only [R, hv, hw, dite_true, heq]
  have hrem_ge : ∀ (a b : Rem), Hrem.Reachable a b →
      graphDist H len a.1 b.1 ≤ graphDist Hrem lenRem a b := by
    intro a b hreach
    obtain ⟨p, _, hp⟩ := exists_shortest_path Hrem (fun x y => hlen_nn x.1 y.1) hreach
    have hproj : ∀ {x y : Rem} (q : Hrem.Walk x y),
        ∃ qH : H.Walk x.1 y.1, walkLen len qH = walkLen lenRem q := by
      intro x y q; induction q with
      | nil => exact ⟨SimpleGraph.Walk.nil, rfl⟩
      | @cons x y z hxy _ ih =>
        obtain ⟨qH, hqH⟩ := ih; exact ⟨SimpleGraph.Walk.cons hxy qH, by simp [walkLen, lenRem, hqH]⟩
    obtain ⟨pH, hpH⟩ := hproj p
    exact (graphDist_le_walkLen H hlen_nn pH).trans_eq (hpH.trans hp)
  have hmov : ∀ ω, ∀ v ∈ Far, graphDist H len v (ι (R ω v)) ≤ 3 * A := by
    intro ω v hv
    obtain ⟨rep, hrep_F, hrep_S, hsame, hReq⟩ := hR_rep ω v hv
    rw [hReq]
    obtain ⟨hreach_rem, hd_rem⟩ := hP_diam ω ⟨v, hFar_notS v hv⟩ ⟨rep, hrep_S⟩ hsame.symm
    have hd_v_rep : graphDist H len v rep ≤ A := (hrem_ge _ _ hreach_rem).trans hd_rem
    have hd_rep_t : graphDist H len rep (ι (nearest rep)) < 2 * A :=
      (hnearest_spec rep).trans_lt (hht rep hrep_F)
    have htri := graphDist_tri H hlen_nn (hconn.preconnected v rep) (hconn.preconnected rep (ι (nearest rep)))
    linarith
  refine ⟨P.Ω, inferInstance, P.law, R, hmov, ?_⟩
  intro v hv w hw hlt
  set b := graphDist H len v w
  have hb0 : 0 ≤ b := graphDist_nonneg H hlen_nn v w
  have havoid := dist_avoiding_S_eq H hlen_nn S (hconn.preconnected v w) le_rfl
    (fun s hs => by linarith [hfar v hv s hs])
  obtain ⟨hvS, hwS, hreach_vw, hdist_vw⟩ := havoid
  have hpt : ∀ ω : P.Ω, D.D (R ω v) (R ω w) ≤
      (7 * A) * bit (P.part ω ⟨v, hvS⟩ ≠ P.part ω ⟨w, hwS⟩) := by
    intro ω
    by_cases hsame : P.part ω ⟨v, hvS⟩ = P.part ω ⟨w, hwS⟩
    · have hReq : R ω v = R ω w := hR_same ω v hv w hw hsame
      rw [hReq, D.refl]
      exact mul_nonneg (by positivity) (bit_nonneg _)
    · simp only [hsame, ne_eq, not_false_eq_true, bit, ite_true, mul_one]
      have h1 := hdom (R ω v) (R ω w)
      have h2 := graphDist_tri H hlen_nn (hconn.preconnected (ι (R ω v)) v) (hconn.preconnected v (ι (R ω w)))
      have h3 := graphDist_tri H hlen_nn (hconn.preconnected v w) (hconn.preconnected w (ι (R ω w)))
      rw [graphDist_symm H hlen_symm (ι (R ω v)) v] at h2
      linarith [hmov ω v hv, hmov ω w hw]
  have hprob : P.law.prob (fun ω => P.part ω ⟨v, hvS⟩ ≠ P.part ω ⟨w, hwS⟩) ≤ 24000 * b / A := by
    refine (P.law.prob_mono ?_).trans (hP_cut ⟨v, hvS⟩ b hb0)
    intro ω hne
    exact ⟨⟨v, hvS⟩, ⟨w, hwS⟩, SimpleGraph.Reachable.refl _,
      (graphDist_refl Hrem (fun x y => hlen_nn x.1 y.1) _).le.trans hb0,
      hreach_vw, hdist_vw.le, hne⟩
  calc P.law.avg (fun ω => D.D (R ω v) (R ω w))
      ≤ P.law.avg (fun ω => (7 * A) * bit (P.part ω ⟨v, hvS⟩ ≠ P.part ω ⟨w, hwS⟩)) := P.law.mono hpt
    _ = (7 * A) * P.law.prob (fun ω => P.part ω ⟨v, hvS⟩ ≠ P.part ω ⟨w, hwS⟩) := by
        rw [Law.prob, P.law.mul]
    _ ≤ (7 * A) * (24000 * b / A) := mul_le_mul_of_nonneg_left hprob (by positivity)
    _ = 168000 * b := by field_simp [hA.ne']; ring

/-- Far points in the host graph (`main.tex` §3):
independent trials of `(planar partition of H - S at diameter 16 β A, uniform U ∈ [3A, 4A])`
truncated at `K` trials (with deterministic fallback `canonNearest v`, exact 0 at `δ(v, w) = 0`,
and `(3/8)^K ≤ b_min / A` for nonzero distances).
Deterministic movement `≤ (4 + 16 * 24000) * A = 384004 * A`,
expected pair distance `≤ 2304027 * b` for `b < A`. -/
theorem band_far_host {V T X : Type} [Fintype V] [Fintype T] [Nonempty T] [Fintype X]
    (δ : Distance V) (D : Distance T) (ι : T → V)
    (H : SimpleGraph X) (hconn : H.Connected)
    (lenX : X → X → ℝ) (hlen_pos : ∀ u v, H.Adj u v → 0 < lenX u v)
    (hlen_nn : ∀ u v, 0 ≤ lenX u v) (hlen_symm : ∀ u v, lenX u v = lenX v u)
    (mark : T → X)
    (hdom : ∀ x y, D.D x y ≤ δ.D (ι x) (ι y))
    (hagree : ∀ x y, δ.D (ι x) (ι y) = graphDist H lenX (mark x) (mark y))
    (S : Finset X) (hplan : IsPlanar (H.induce { x : X | x ∉ S }))
    {A : ℝ} (hA : 0 < A) (Far : Finset V)
    (hht : ∀ v ∈ Far, height δ ι v < 2 * A)
    (hfar : ∀ v ∈ Far, ∀ t : T, δ.D v (ι t) = height δ ι v →
      ∀ s ∈ S, 18 * A < graphDist H lenX (mark t) s) :
    ∃ (Ω : Type) (_ : Fintype Ω) (μ : Law Ω) (R : Ω → V → T),
      (∀ ω, ∀ v ∈ Far, δ.D v (ι (R ω v)) ≤ 384004 * A) ∧
      (∀ v ∈ Far, ∀ w ∈ Far, δ.D v w < A →
        μ.avg (fun ω => D.D (R ω v) (R ω w)) ≤ 2304027 * δ.D v w) := by
  let β : ℝ := 24000
  let Dstar : ℝ := 16 * β * A
  have hDstar : 0 < Dstar := by positivity
  let Rem := { x : X | x ∉ S }
  let Hrem := H.induce Rem
  let lenRem : Rem → Rem → ℝ := fun a b => lenX a.1 b.1
  obtain ⟨P, hP_diam, hP_cut⟩ := planar_remainder_partition H hlen_pos hlen_nn hlen_symm S hplan hDstar
  -- Canonical tie-broken nearest terminal `tOf v` (depends ONLY on `t ↦ δ.D v (ι t)`!).
  let eT : T ≃ Fin (Fintype.card T) := Fintype.equivFin T
  let minSet (v : V) : Finset T := univ.filter fun t => δ.D v (ι t) = height δ ι v
  have hminSet_ne : ∀ v : V, (minSet v).Nonempty := fun v => by
    obtain ⟨t, ht⟩ := exists_nearest_terminal δ ι v
    exact ⟨t, mem_filter.mpr ⟨mem_univ _, ht⟩⟩
  let pickMin (M : Finset T) : T :=
    if h : M.Nonempty then (Finset.exists_min_image M (fun t => (eT t).1) h).choose
    else Classical.arbitrary T
  let tOf (v : V) : T := pickMin (minSet v)
  have htOf_spec : ∀ v : V, δ.D v (ι (tOf v)) = height δ ι v := fun v => by
    have hne := hminSet_ne v
    have hmem : tOf v ∈ minSet v := by
      simp only [tOf, pickMin, hne, dite_true]
      exact (Finset.exists_min_image (minSet v) (fun t => (eT t).1) hne).choose_spec.1
    exact (mem_filter.mp hmem).2
  have htOf_zero_eq : ∀ v w : V, δ.D v w = 0 → tOf v = tOf w := by
    intro v w hvw
    have hsame_d : ∀ t : T, δ.D v (ι t) = δ.D w (ι t) := fun t => by
      have h1 := δ.tri v w (ι t)
      have h2 := δ.tri w v (ι t); rw [δ.symm w v] at h2
      linarith
    have hsame_h : height δ ι v = height δ ι w := by
      unfold height; congr 1; funext t; exact hsame_d t
    have hsame_M : minSet v = minSet w := by
      ext t; simp [minSet, hsame_d t, hsame_h]
    simp [tOf, hsame_M]
  -- Extended part name on ALL of `X`: `Sum.inr (P.part ω ⟨x, hx⟩)` for `x ∉ S`, `Sum.inl x` for `x ∈ S`.
  let extPart (ω : P.Ω) (x : X) : X ⊕ ℕ :=
    if h : x ∉ S then Sum.inr (P.part ω ⟨x, h⟩) else Sum.inl x
  -- Fixed canonical mark in each extended part containing at least one mark:
  let marksInPart (ω : P.Ω) (c : X ⊕ ℕ) : Finset T :=
    univ.filter fun t => extPart ω (mark t) = c
  let repOfPart (ω : P.Ω) (c : X ⊕ ℕ) : T := pickMin (marksInPart ω c)
  have hrepOfPart_mem : ∀ ω (t : T), extPart ω (mark (repOfPart ω (extPart ω (mark t)))) = extPart ω (mark t) := by
    intro ω t
    have hne : (marksInPart ω (extPart ω (mark t))).Nonempty :=
      ⟨t, mem_filter.mpr ⟨mem_univ _, rfl⟩⟩
    have hmem : repOfPart ω (extPart ω (mark t)) ∈ marksInPart ω (extPart ω (mark t)) := by
      simp only [repOfPart, pickMin, hne, dite_true]
      exact (Finset.exists_min_image _ (fun y => (eT y).1) hne).choose_spec.1
    exact (mem_filter.mp hmem).2
  -- Mesh for `U ∈ [3 A, 4 A]` refined by all distances `δ.D v (ι t)`:
  let ptsU : Finset ℝ := (Far ×ˢ (univ : Finset T)).image fun vt => δ.D vt.1 (ι vt.2)
  have h34 : 3 * A < 4 * A := by linarith
  let MU := IntervalMesh.build (3 * A) (4 * A) h34 ptsU
  let Ωtrial := P.Ω × Fin MU.n
  let μtrial : Law Ωtrial := P.law.prod (MU.uniformLaw h34)
  -- Success event & trial assignment for a single trial `τ = (ω, i)`:
  let Succ (τ : Ωtrial) (v : V) : Prop :=
    ∀ y : T, δ.D v (ι y) ≤ MU.midPt τ.2 → extPart τ.1 (mark y) = extPart τ.1 (mark (tOf v))
  let trialAssign (τ : Ωtrial) (v : V) : T := repOfPart τ.1 (extPart τ.1 (mark (tOf v)))
  -- Key properties of a single trial:
  have hrem_ge : ∀ (a b : Rem), Hrem.Reachable a b →
      graphDist H lenX a.1 b.1 ≤ graphDist Hrem lenRem a b := by
    intro a b hreach
    obtain ⟨p, _, hp⟩ := exists_shortest_path Hrem (fun x y => hlen_nn x.1 y.1) hreach
    have hproj : ∀ {x y : Rem} (q : Hrem.Walk x y),
        ∃ qH : H.Walk x.1 y.1, walkLen lenX qH = walkLen lenRem q := by
      intro x y q; induction q with
      | nil => exact ⟨SimpleGraph.Walk.nil, rfl⟩
      | @cons x y z hxy _ ih =>
        obtain ⟨qH, hqH⟩ := ih; exact ⟨SimpleGraph.Walk.cons hxy qH, by simp [walkLen, lenRem, hqH]⟩
    obtain ⟨pH, hpH⟩ := hproj p
    exact (graphDist_le_walkLen H hlen_nn pH).trans_eq (hpH.trans hp)
  have htv_notS : ∀ v ∈ Far, mark (tOf v) ∉ S := fun v hv hS => by
    have h1 := hfar v hv (tOf v) (htOf_spec v) (mark (tOf v)) hS
    rw [graphDist_refl H hlen_nn] at h1
    linarith
  have htrial_mov : ∀ (τ : Ωtrial), ∀ v ∈ Far, δ.D v (ι (trialAssign τ v)) ≤ 384004 * A := by
    intro τ v hv
    have hnotS := htv_notS v hv
    have hsame := hrepOfPart_mem τ.1 (tOf v)
    have hrep_notS : mark (trialAssign τ v) ∉ S := by
      by_contra hin
      have hsame' : extPart τ.1 (mark (trialAssign τ v)) = extPart τ.1 (mark (tOf v)) := hsame
      have hl : extPart τ.1 (mark (trialAssign τ v)) = Sum.inl (mark (trialAssign τ v)) := by
        dsimp only [extPart]; split_ifs; rfl
      have hr : extPart τ.1 (mark (tOf v)) = Sum.inr (P.part τ.1 ⟨mark (tOf v), hnotS⟩) := by
        dsimp only [extPart]; split_ifs; rfl
      rw [hl, hr] at hsame'
      cases hsame'
    have hsameP : P.part τ.1 ⟨mark (trialAssign τ v), hrep_notS⟩ = P.part τ.1 ⟨mark (tOf v), hnotS⟩ := by
      have hsame' : extPart τ.1 (mark (trialAssign τ v)) = extPart τ.1 (mark (tOf v)) := hsame
      have hl : extPart τ.1 (mark (trialAssign τ v)) = Sum.inr (P.part τ.1 ⟨mark (trialAssign τ v), hrep_notS⟩) := by
        dsimp only [extPart]; split_ifs; rfl
      have hr : extPart τ.1 (mark (tOf v)) = Sum.inr (P.part τ.1 ⟨mark (tOf v), hnotS⟩) := by
        dsimp only [extPart]; split_ifs; rfl
      rw [hl, hr] at hsame'
      exact Sum.inr.inj hsame'
    obtain ⟨hreach_rem, hd_rem⟩ := hP_diam τ.1 _ _ hsameP
    have hd_X : graphDist H lenX (mark (trialAssign τ v)) (mark (tOf v)) ≤ Dstar :=
      (hrem_ge _ _ hreach_rem).trans hd_rem
    have htri := δ.tri v (ι (tOf v)) (ι (trialAssign τ v))
    rw [hagree (tOf v) (trialAssign τ v), graphDist_symm H hlen_symm] at htri
    have h1 : δ.D v (ι (tOf v)) < 2 * A := (htOf_spec v).trans_lt (hht v hv)
    dsimp only [Dstar, β] at hd_X
    linarith
  have htrial_fail_le : ∀ v ∈ Far, μtrial.prob (fun τ => ¬ Succ τ v) ≤ 3 / 8 := by
    intro v hv
    have hnotS := htv_notS v hv
    have hsub : μtrial.prob (fun τ => ¬ Succ τ v) ≤
        P.law.prob (fun ω => ∃ u₁ u₂ : Rem,
          Hrem.Reachable ⟨mark (tOf v), hnotS⟩ u₁ ∧ graphDist Hrem lenRem ⟨mark (tOf v), hnotS⟩ u₁ ≤ 6 * A ∧
          Hrem.Reachable ⟨mark (tOf v), hnotS⟩ u₂ ∧ graphDist Hrem lenRem ⟨mark (tOf v), hnotS⟩ u₂ ≤ 6 * A ∧
          P.part ω u₁ ≠ P.part ω u₂) := by
      calc μtrial.prob (fun τ => ¬ Succ τ v)
          ≤ μtrial.prob (fun τ => ∃ u₁ u₂ : Rem,
              Hrem.Reachable ⟨mark (tOf v), hnotS⟩ u₁ ∧ graphDist Hrem lenRem ⟨mark (tOf v), hnotS⟩ u₁ ≤ 6 * A ∧
              Hrem.Reachable ⟨mark (tOf v), hnotS⟩ u₂ ∧ graphDist Hrem lenRem ⟨mark (tOf v), hnotS⟩ u₂ ≤ 6 * A ∧
              P.part τ.1 u₁ ≠ P.part τ.1 u₂) := by
            apply μtrial.prob_mono
            intro ⟨ω, i⟩ hns
            simp only [Succ, not_forall] at hns
            obtain ⟨y, hy_le, hne_ext⟩ := hns
            have hUi : MU.midPt i < 4 * A := (MU.midPt_lt_hi i).trans_le (MU.hi_le_b i)
            have htv_lt : δ.D v (ι (tOf v)) < 2 * A := (htOf_spec v).trans_lt (hht v hv)
            have hd_ty : graphDist H lenX (mark (tOf v)) (mark y) ≤ 6 * A := by
              rw [← hagree (tOf v) y]
              have htri := δ.tri (ι (tOf v)) v (ι y)
              rw [δ.symm (ι (tOf v)) v] at htri
              linarith
            obtain ⟨htvS, hyS, hreach_y, hdist_y⟩ :=
              dist_avoiding_S_eq H hlen_nn S (hconn.preconnected (mark (tOf v)) (mark y)) hd_ty
                (fun s hs => by linarith [hfar v hv (tOf v) (htOf_spec v) s hs])
            have hneP : P.part ω ⟨mark (tOf v), hnotS⟩ ≠ P.part ω ⟨mark y, hyS⟩ := by
              intro heq; apply hne_ext
              have hl : extPart ω (mark y) = Sum.inr (P.part ω ⟨mark y, hyS⟩) := by
                dsimp only [extPart]; split_ifs; rfl
              have hr : extPart ω (mark (tOf v)) = Sum.inr (P.part ω ⟨mark (tOf v), hnotS⟩) := by
                dsimp only [extPart]; split_ifs; rfl
              rw [hl, hr]
              exact congrArg Sum.inr heq.symm
            exact ⟨⟨mark (tOf v), hnotS⟩, ⟨mark y, hyS⟩, SimpleGraph.Reachable.refl _,
              (graphDist_refl Hrem (fun a b => hlen_nn a.1 b.1) _).le.trans (by positivity),
              hreach_y, hdist_y.le.trans hd_ty, hneP⟩
        _ = P.law.prob (fun ω => ∃ u₁ u₂ : Rem,
              Hrem.Reachable ⟨mark (tOf v), hnotS⟩ u₁ ∧ graphDist Hrem lenRem ⟨mark (tOf v), hnotS⟩ u₁ ≤ 6 * A ∧
              Hrem.Reachable ⟨mark (tOf v), hnotS⟩ u₂ ∧ graphDist Hrem lenRem ⟨mark (tOf v), hnotS⟩ u₂ ≤ 6 * A ∧
              P.part ω u₁ ≠ P.part ω u₂) := by
            unfold Law.prob; dsimp only [μtrial]; rw [Law.prod_avg]; simp_rw [Law.const]
    have hcut := hP_cut ⟨mark (tOf v), hnotS⟩ (6 * A) (by positivity)
    have hval : 24000 * (6 * A) / Dstar = 3 / 8 := by dsimp only [Dstar, β]; field_simp [hA.ne']; ring
    linarith
  -- Simultaneous agreement AND one-sided success bound `≤ b / A` for `v, w ∈ Far` with `b < A`:
  have htrial_both_agree : ∀ (τ : Ωtrial), ∀ v ∈ Far, ∀ w ∈ Far, δ.D v w < A →
      Succ τ v → Succ τ w → trialAssign τ v = trialAssign τ w := by
    intro τ v hv w hw hlt _ hSw
    have hUi : 3 * A < MU.midPt τ.2 := (MU.a_le_lo τ.2).trans_lt (MU.lo_lt_midPt τ.2)
    have hwtv : δ.D w (ι (tOf v)) ≤ MU.midPt τ.2 := by
      have htri := δ.tri w v (ι (tOf v))
      rw [δ.symm w v] at htri
      have h1 : δ.D v (ι (tOf v)) < 2 * A := (htOf_spec v).trans_lt (hht v hv)
      linarith
    have heq := hSw (tOf v) hwtv
    simp only [trialAssign, heq]
  have htrial_diff_le : ∀ v ∈ Far, ∀ w ∈ Far, δ.D v w < A →
      μtrial.prob (fun τ => Succ τ v ≠ Succ τ w) ≤ δ.D v w / A := by
    intro v hv w hw hlt
    set b := δ.D v w
    unfold Law.prob; dsimp only [μtrial]; rw [Law.prod_avg]
    have hcond : ∀ ω : P.Ω, (MU.uniformLaw h34).prob (fun i => Succ (ω, i) v ≠ Succ (ω, i) w) ≤ b / A := by
      intro ω
      let C : Finset T := univ.filter fun y => extPart ω (mark y) ≠ extPart ω (mark (tOf v))
      by_cases hCne : C.Nonempty
      · let dv : ℝ := C.inf' hCne fun y => δ.D v (ι y)
        let dw : ℝ := C.inf' hCne fun y => δ.D w (ι y)
        obtain ⟨yv, hyvC, hyv_eq⟩ := exists_mem_eq_inf' hCne fun y => δ.D v (ι y)
        obtain ⟨yw, hywC, hyw_eq⟩ := exists_mem_eq_inf' hCne fun y => δ.D w (ι y)
        have hdv_pts : dv ∈ ptsU := by
          rw [show dv = δ.D v (ι yv) from hyv_eq]
          exact mem_image.mpr ⟨(v, yv), mem_product.mpr ⟨hv, mem_univ _⟩, rfl⟩
        have hdw_pts : dw ∈ ptsU := by
          rw [show dw = δ.D w (ι yw) from hyw_eq]
          exact mem_image.mpr ⟨(w, yw), mem_product.mpr ⟨hw, mem_univ _⟩, rfl⟩
        have hiff_v : ∀ i : Fin MU.n, Succ (ω, i) v ↔ MU.midPt i < dv := by
          intro i
          have hne_dv : MU.midPt i ≠ dv := by
            rcases MU.no_pt_inside hdv_pts i with h | h
            · exact (lt_of_le_of_lt h (MU.lo_lt_midPt i)).ne'
            · exact (lt_of_lt_of_le (MU.midPt_lt_hi i) h).ne
          constructor
          · intro hSv
            by_contra hge; push Not at hge
            have hle : δ.D v (ι yv) ≤ MU.midPt i := by linarith
            exact (mem_filter.mp hyvC).2 (hSv yv hle)
          · intro hlt_dv y hy
            by_contra hne
            have hyC : y ∈ C := mem_filter.mpr ⟨mem_univ _, hne⟩
            have hdv_le : dv ≤ δ.D v (ι y) := Finset.inf'_le _ hyC
            linarith
        have hiff_w : ∀ i : Fin MU.n, Succ (ω, i) w ↔ MU.midPt i < dw := by
          intro i
          have hUi : 3 * A < MU.midPt i := (MU.a_le_lo i).trans_lt (MU.lo_lt_midPt i)
          have hwtv : δ.D w (ι (tOf v)) ≤ MU.midPt i := by
            have htri := δ.tri w v (ι (tOf v)); rw [δ.symm w v] at htri
            linarith [(htOf_spec v).trans_lt (hht v hv)]
          have hwtw : δ.D w (ι (tOf w)) ≤ MU.midPt i := by
            linarith [(htOf_spec w).trans_lt (hht w hw)]
          constructor
          · intro hSw
            have htw_eq : extPart ω (mark (tOf w)) = extPart ω (mark (tOf v)) :=
              (hSw (tOf v) hwtv).symm
            by_contra hge; push Not at hge
            have hle : δ.D w (ι yw) ≤ MU.midPt i := by linarith
            exact (mem_filter.mp hywC).2 ((hSw yw hle).trans htw_eq)
          · intro hlt_dw y hy
            have htw_eq : extPart ω (mark (tOf w)) = extPart ω (mark (tOf v)) := by
              by_contra hne
              have htwC : tOf w ∈ C := mem_filter.mpr ⟨mem_univ _, hne⟩
              have hdw_le : dw ≤ δ.D w (ι (tOf w)) := Finset.inf'_le _ htwC
              linarith
            rw [htw_eq]
            by_contra hne
            have hyC : y ∈ C := mem_filter.mpr ⟨mem_univ _, hne⟩
            have hdw_le : dw ≤ δ.D w (ι y) := Finset.inf'_le _ hyC
            linarith
        have hdiff_abs : |dv - dw| ≤ b := by
          have hb_eq : b = δ.D v w := rfl
          rw [abs_le]; constructor
          · have h1 : dw ≤ δ.D w (ι yv) := Finset.inf'_le _ hyvC
            have h2 := δ.tri w v (ι yv); rw [δ.symm w v] at h2
            linarith [hyv_eq, hb_eq]
          · have h1 : dv ≤ δ.D v (ι yw) := Finset.inf'_le _ hywC
            have h2 := δ.tri v w (ι yw)
            linarith [hyw_eq, hb_eq]
        have hmin_pts : min dv dw ∈ ptsU := by
          rcases min_choice dv dw with h | h <;> rw [h] <;> assumption
        have hmax_pts : max dv dw ∈ ptsU := by
          rcases max_choice dv dw with h | h <;> rw [h] <;> assumption
        have hprob_sub : (MU.uniformLaw h34).prob (fun i => Succ (ω, i) v ≠ Succ (ω, i) w) ≤
            (MU.uniformLaw h34).prob (fun i => min dv dw < MU.midPt i ∧ MU.midPt i < max dv dw) := by
          apply (MU.uniformLaw h34).prob_mono
          intro i hne
          have hne_dv : MU.midPt i ≠ dv := by
            rcases MU.no_pt_inside hdv_pts i with h | h
            · exact (lt_of_le_of_lt h (MU.lo_lt_midPt i)).ne'
            · exact (lt_of_lt_of_le (MU.midPt_lt_hi i) h).ne
          have hne_dw : MU.midPt i ≠ dw := by
            rcases MU.no_pt_inside hdw_pts i with h | h
            · exact (lt_of_le_of_lt h (MU.lo_lt_midPt i)).ne'
            · exact (lt_of_lt_of_le (MU.midPt_lt_hi i) h).ne
          rw [hiff_v i, hiff_w i] at hne
          by_cases h1 : MU.midPt i < dv
          · have h2 : ¬ (MU.midPt i < dw) := fun hc => hne (propext ⟨fun _ => hc, fun _ => h1⟩)
            have hdw_lt : dw < MU.midPt i := lt_of_le_of_ne (not_lt.mp h2) hne_dw.symm
            exact ⟨(min_le_right dv dw).trans_lt hdw_lt, h1.trans_le (le_max_left dv dw)⟩
          · have h2 : MU.midPt i < dw := by
              by_contra hc; exact hne (propext ⟨fun h => (h1 h).elim, fun h => (hc h).elim⟩)
            have hdv_lt : dv < MU.midPt i := lt_of_le_of_ne (not_lt.mp h1) hne_dv.symm
            exact ⟨(min_le_left dv dw).trans_lt hdv_lt, h2.trans_le (le_max_right dv dw)⟩
        have hbet := MU.uniformLaw_prob_between h34 (min_le_max (a := dv) (b := dw)) hmin_pts hmax_pts
        have hsub_le : max dv dw - min dv dw ≤ b := by
          rcases le_total dv dw with h | h
          · rw [max_eq_right h, min_eq_left h]; linarith [(abs_le.mp hdiff_abs).1]
          · rw [max_eq_left h, min_eq_right h]; linarith [(abs_le.mp hdiff_abs).2]
        have hwid : 4 * A - 3 * A = A := by ring
        rw [hwid] at hbet
        exact hprob_sub.trans (hbet.trans (div_le_div_of_nonneg_right hsub_le hA.le))
      · -- `C = ∅`: every terminal has the same `extPart`, so both `v` and `w` always succeed!
        have hall : ∀ y : T, extPart ω (mark y) = extPart ω (mark (tOf v)) := by
          intro y; by_contra hne
          have hyC : y ∈ C := mem_filter.mpr ⟨mem_univ y, hne⟩
          rw [Finset.not_nonempty_iff_eq_empty.mp hCne] at hyC
          exact notMem_empty y hyC
        have hzero : (MU.uniformLaw h34).prob (fun i => Succ (ω, i) v ≠ Succ (ω, i) w) = 0 := by
          have hfalse : ∀ i : Fin MU.n, ¬ (Succ (ω, i) v ≠ Succ (ω, i) w) := by
            intro i; push Not
            have hSv : Succ (ω, i) v := fun y _ => hall y
            have hSw : Succ (ω, i) w := fun y _ => (hall y).trans (hall (tOf w)).symm
            exact propext ⟨fun _ => hSw, fun _ => hSv⟩
          simp only [Law.prob, Law.avg]
          apply Finset.sum_eq_zero; intro i _
          simp [bit, hfalse i]
        rw [hzero]; exact div_nonneg (δ.pos v w) hA.le
    calc P.law.avg (fun ω => (MU.uniformLaw h34).avg fun i => bit (Succ (ω, i) v ≠ Succ (ω, i) w))
        ≤ P.law.avg (fun _ => b / A) := P.law.mono fun ω => hcond ω
      _ = b / A := P.law.const (b / A)
  -- Choose finite truncation depth `K ≥ 1` so `(3 / 8)^K ≤ b_min / A` for all nonzero pairs in `Far × Far`!
  let posPairs : Finset (V × V) := (Far ×ˢ Far).filter fun p => 0 < δ.D p.1 p.2
  have hex_K : ∃ K : ℕ, 1 ≤ K ∧ ∀ v ∈ Far, ∀ w ∈ Far, 0 < δ.D v w → (3 / 8 : ℝ) ^ K ≤ δ.D v w / A := by
    by_cases hne : posPairs.Nonempty
    · let bmin : ℝ := posPairs.inf' hne fun p => δ.D p.1 p.2
      obtain ⟨p₀, hp₀, hp₀_eq⟩ := exists_mem_eq_inf' hne fun p => δ.D p.1 p.2
      have hbmin_pos : 0 < bmin := by dsimp only [bmin]; rw [hp₀_eq]; exact (mem_filter.mp hp₀).2
      obtain ⟨K, hK⟩ := exists_pow_lt_of_lt_one (div_pos hbmin_pos hA) (by norm_num : (3 / 8 : ℝ) < 1)
      refine ⟨max 1 K, le_max_left _ _, fun v hv w hw hpos => ?_⟩
      have hle_pow : (3 / 8 : ℝ) ^ (max 1 K) ≤ (3 / 8 : ℝ) ^ K :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) (le_max_right 1 K)
      have hbmin_le : bmin ≤ δ.D v w := by
        have hmem : (v, w) ∈ posPairs := mem_filter.mpr ⟨mem_product.mpr ⟨hv, hw⟩, hpos⟩
        exact Finset.inf'_le (f := fun p : V × V => δ.D p.1 p.2) hmem
      exact hle_pow.trans (hK.le.trans (div_le_div_of_nonneg_right hbmin_le hA.le))
    · refine ⟨1, le_rfl, fun v hv w hw hpos => ?_⟩
      exfalso
      have hmem : (v, w) ∈ posPairs := mem_filter.mpr ⟨mem_product.mpr ⟨hv, hw⟩, hpos⟩
      rw [Finset.not_nonempty_iff_eq_empty.mp hne] at hmem
      exact notMem_empty (v, w) hmem
  obtain ⟨K, hK1, hK_bound⟩ := hex_K
  let Ω := Fin K → Ωtrial
  let μ : Law Ω := piLaw (fun _ : Fin K => Ωtrial) (fun _ => μtrial)
  let R : Ω → V → T := fun τ v =>
    if h : ∃ k : Fin K, Succ (τ k) v then
      let k₀ : Fin K := ⟨Nat.find (show ∃ n : ℕ, ∃ hn : n < K, Succ (τ ⟨n, hn⟩) v by
        rcases h with ⟨k, hk⟩; exact ⟨k.1, k.2, hk⟩),
        (Nat.find_spec (show ∃ n : ℕ, ∃ hn : n < K, Succ (τ ⟨n, hn⟩) v by
          rcases h with ⟨k, hk⟩; exact ⟨k.1, k.2, hk⟩)).1⟩
      trialAssign (τ k₀) v
    else tOf v
  have hmov : ∀ τ : Ω, ∀ v ∈ Far, δ.D v (ι (R τ v)) ≤ 384004 * A := by
    intro τ v hv
    dsimp only [R]
    split_ifs with h
    · exact htrial_mov _ v hv
    · linarith [(htOf_spec v).trans_lt (hht v hv)]
  refine ⟨Ω, inferInstance, μ, R, hmov, ?_⟩
  intro v hv w hw hlt
  set b := δ.D v w
  by_cases hb0 : b = 0
  · -- Zero distance: `R τ v = R τ w` deterministically!
    have hsame_d : ∀ t : T, δ.D v (ι t) = δ.D w (ι t) := fun t => by
      have h1 := δ.tri v w (ι t)
      have h2 := δ.tri w v (ι t); rw [δ.symm w v] at h2
      linarith
    have ht_eq : tOf v = tOf w := htOf_zero_eq v w hb0
    have hS_eq : ∀ τ0 : Ωtrial, Succ τ0 v ↔ Succ τ0 w := fun τ0 => by
      simp only [Succ, hsame_d, ht_eq]
    have hA_eq : ∀ τ0 : Ωtrial, trialAssign τ0 v = trialAssign τ0 w := fun τ0 => by
      simp only [trialAssign, ht_eq]
    have hReq : ∀ τ : Ω, R τ v = R τ w := fun τ => by
      dsimp only [R]
      have hex_iff : (∃ k : Fin K, Succ (τ k) v) ↔ (∃ k : Fin K, Succ (τ k) w) := by
        simp only [hS_eq]
      by_cases hv_ex : ∃ k : Fin K, Succ (τ k) v
      · have hw_ex : ∃ k : Fin K, Succ (τ k) w := hex_iff.mp hv_ex
        simp only [hv_ex, hw_ex, dite_true]
        have hvN : ∃ n : ℕ, ∃ hn : n < K, Succ (τ ⟨n, hn⟩) v := by
          rcases hv_ex with ⟨k, hk⟩; exact ⟨k.1, k.2, hk⟩
        have hwN : ∃ n : ℕ, ∃ hn : n < K, Succ (τ ⟨n, hn⟩) w := by
          rcases hw_ex with ⟨k, hk⟩; exact ⟨k.1, k.2, hk⟩
        have hfind_eq : Nat.find hvN = Nat.find hwN := by
          congr 1; funext n; simp only [hS_eq]
        have hk_eq : (⟨Nat.find hvN, (Nat.find_spec hvN).1⟩ : Fin K) =
            ⟨Nat.find hwN, (Nat.find_spec hwN).1⟩ := Fin.ext hfind_eq
        rw [hk_eq]; exact hA_eq _
      · have hw_ex : ¬ ∃ k : Fin K, Succ (τ k) w := fun hc => hv_ex (hex_iff.mpr hc)
        simp only [hv_ex, hw_ex, dite_false]; exact ht_eq
    have hzero : μ.avg (fun τ => D.D (R τ v) (R τ w)) = 0 := by
      simp_rw [hReq, D.refl]; exact μ.const 0
    rw [hzero, hb0, mul_zero]
  · -- Positive distance `0 < b < A`:
    have hbpos : 0 < b := lt_of_le_of_ne (δ.pos v w) (Ne.symm hb0)
    -- If `R τ v ≠ R τ w`, then either at some `k₀` both failed earlier and `Succ (τ k₀) v ≠ Succ (τ k₀) w`,
    -- OR both failed in ALL `K` trials!
    let Bad (τ : Ω) : Prop :=
      (∃ k₀ : Fin K, (∀ j : Fin K, j.1 < k₀.1 → ¬ Succ (τ j) v ∧ ¬ Succ (τ j) w) ∧
        (Succ (τ k₀) v ≠ Succ (τ k₀) w)) ∨
      (∀ k : Fin K, ¬ Succ (τ k) v ∧ ¬ Succ (τ k) w)
    have hne_imp_bad : ∀ τ : Ω, R τ v ≠ R τ w → Bad τ := by
      intro τ hne
      by_cases hany : ∃ k : Fin K, Succ (τ k) v ∨ Succ (τ k) w
      · left
        have hexN : ∃ n : ℕ, ∃ hn : n < K, Succ (τ ⟨n, hn⟩) v ∨ Succ (τ ⟨n, hn⟩) w := by
          rcases hany with ⟨k, hk⟩; exact ⟨k.1, k.2, hk⟩
        let n₀ := Nat.find hexN
        have hn₀_spec := Nat.find_spec hexN
        let k₀ : Fin K := ⟨n₀, hn₀_spec.1⟩
        have hprev : ∀ j : Fin K, j.1 < k₀.1 → ¬ Succ (τ j) v ∧ ¬ Succ (τ j) w := by
          intro j hj
          have hmin := Nat.find_min hexN hj
          push Not at hmin
          exact hmin j.2
        refine ⟨k₀, hprev, fun hsame => hne ?_⟩
        -- Both succeed at `k₀` (and neither succeeded earlier), so both pick `k₀` and agree!
        have hboth : Succ (τ k₀) v ∧ Succ (τ k₀) w := by
          rcases hn₀_spec.2 with hv0 | hw0
          · exact ⟨hv0, hsame ▸ hv0⟩
          · exact ⟨hsame.symm ▸ hw0, hw0⟩
        have hv_ex : ∃ k : Fin K, Succ (τ k) v := ⟨k₀, hboth.1⟩
        have hw_ex : ∃ k : Fin K, Succ (τ k) w := ⟨k₀, hboth.2⟩
        have hvN : ∃ n : ℕ, ∃ hn : n < K, Succ (τ ⟨n, hn⟩) v := ⟨k₀.1, k₀.2, hboth.1⟩
        have hwN : ∃ n : ℕ, ∃ hn : n < K, Succ (τ ⟨n, hn⟩) w := ⟨k₀.1, k₀.2, hboth.2⟩
        have hfv : Nat.find hvN = k₀.1 := by
          apply le_antisymm
          · exact Nat.find_min' _ ⟨k₀.2, hboth.1⟩
          · by_contra hlt'; push Not at hlt'
            have hs := Nat.find_spec hvN
            exact (hprev ⟨_, hs.1⟩ hlt').1 hs.2
        have hfw : Nat.find hwN = k₀.1 := by
          apply le_antisymm
          · exact Nat.find_min' _ ⟨k₀.2, hboth.2⟩
          · by_contra hlt'; push Not at hlt'
            have hs := Nat.find_spec hwN
            exact (hprev ⟨_, hs.1⟩ hlt').2 hs.2
        simp only [R, hv_ex, hw_ex, dite_true]
        have hkv : (⟨Nat.find hvN, (Nat.find_spec hvN).1⟩ : Fin K) = k₀ := Fin.ext hfv
        have hkw : (⟨Nat.find hwN, (Nat.find_spec hwN).1⟩ : Fin K) = k₀ := Fin.ext hfw
        rw [hkv, hkw]
        exact htrial_both_agree (τ k₀) v hv w hw hlt hboth.1 hboth.2
      · right; push Not at hany; exact hany
    have hfail_both : μtrial.prob (fun τ0 => ¬ Succ τ0 v ∧ ¬ Succ τ0 w) ≤ 3 / 8 :=
      (μtrial.prob_mono fun _ h => h.1).trans (htrial_fail_le v hv)
    have hprod_mono : ∀ (s : Finset (Fin K)) (a b : Fin K → ℝ),
        (∀ i ∈ s, 0 ≤ a i) → (∀ i ∈ s, a i ≤ b i) → ∏ i ∈ s, a i ≤ ∏ i ∈ s, b i := by
      intro s a b
      induction s using Finset.induction_on with
      | empty => intro _ _; simp
      | @insert x s hx ih =>
        intro h0 hle
        rw [prod_insert hx, prod_insert hx]
        have hax : 0 ≤ a x := h0 x (mem_insert_self x s)
        have hbx : a x ≤ b x := hle x (mem_insert_self x s)
        have hs0 : 0 ≤ ∏ i ∈ s, a i := Finset.prod_nonneg fun i hi => h0 i (mem_insert_of_mem hi)
        have hsb : ∏ i ∈ s, a i ≤ ∏ i ∈ s, b i :=
          ih (fun i hi => h0 i (mem_insert_of_mem hi)) (fun i hi => hle i (mem_insert_of_mem hi))
        exact mul_le_mul hbx hsb hs0 (hax.trans hbx)
    have hprob_all_fail : μ.prob (fun τ => ∀ k : Fin K, ¬ Succ (τ k) v ∧ ¬ Succ (τ k) w) ≤ (3 / 8 : ℝ) ^ K := by
      have heq : μ.prob (fun τ => ∀ k : Fin K, ¬ Succ (τ k) v ∧ ¬ Succ (τ k) w) =
          ∏ _k : Fin K, μtrial.prob (fun τ0 => ¬ Succ τ0 v ∧ ¬ Succ τ0 w) := by
        convert piLaw_prob_forall (fun _ : Fin K => Ωtrial) (fun _ => μtrial)
          (fun _ τ0 => ¬ Succ τ0 v ∧ ¬ Succ τ0 w)
      refine heq.trans_le ?_
      calc ∏ _k : Fin K, μtrial.prob (fun τ0 => ¬ Succ τ0 v ∧ ¬ Succ τ0 w)
          ≤ ∏ _k : Fin K, (3 / 8 : ℝ) :=
            hprod_mono univ _ _ (fun _ _ => Law.prob_nonneg _ _) (fun _ _ => hfail_both)
        _ = (3 / 8 : ℝ) ^ K := by rw [Finset.prod_const, card_univ, Fintype.card_fin]
    have hprob_step : ∀ k₀ : Fin K,
        μ.prob (fun τ => (∀ j : Fin K, j.1 < k₀.1 → ¬ Succ (τ j) v ∧ ¬ Succ (τ j) w) ∧
          (Succ (τ k₀) v ≠ Succ (τ k₀) w)) ≤ (3 / 8 : ℝ) ^ k₀.1 * (b / A) := by
      intro k₀
      let Q (j : Fin K) (τ0 : Ωtrial) : Prop :=
        if j.1 < k₀.1 then (¬ Succ τ0 v ∧ ¬ Succ τ0 w)
        else if j = k₀ then (Succ τ0 v ≠ Succ τ0 w)
        else True
      have hiff : ∀ τ : Ω,
          ((∀ j : Fin K, j.1 < k₀.1 → ¬ Succ (τ j) v ∧ ¬ Succ (τ j) w) ∧ (Succ (τ k₀) v ≠ Succ (τ k₀) w)) ↔
          (∀ j : Fin K, Q j (τ j)) := by
        intro τ; constructor
        · rintro ⟨h1, h2⟩ j
          by_cases hltj : j.1 < k₀.1
          · simp only [Q, hltj, ite_true]; exact h1 j hltj
          · by_cases heqj : j = k₀
            · subst heqj; simp only [Q, lt_irrefl, ite_false, ite_true]; exact h2
            · simp only [Q, hltj, heqj, ite_false]
        · intro hQ
          refine ⟨fun j hj => ?_, ?_⟩
          · have h0 := hQ j; dsimp only [Q] at h0; split_ifs at h0
            exact h0
          · have h0 := hQ k₀; dsimp only [Q] at h0; split_ifs at h0 with h1 h2
            · exact (lt_irrefl _ h1).elim
            · exact h0
            · exact (h2 rfl).elim
      have heq_prob : μ.prob (fun τ => (∀ j : Fin K, j.1 < k₀.1 → ¬ Succ (τ j) v ∧ ¬ Succ (τ j) w) ∧
            (Succ (τ k₀) v ≠ Succ (τ k₀) w)) = ∏ j : Fin K, μtrial.prob (Q j) := by
        have hstep1 : μ.prob (fun τ => (∀ j : Fin K, j.1 < k₀.1 → ¬ Succ (τ j) v ∧ ¬ Succ (τ j) w) ∧
              (Succ (τ k₀) v ≠ Succ (τ k₀) w)) = μ.prob (fun τ => ∀ j : Fin K, Q j (τ j)) := by
          congr 1; funext τ; exact propext (hiff τ)
        refine hstep1.trans ?_
        convert piLaw_prob_forall (fun _ : Fin K => Ωtrial) (fun _ => μtrial) Q
      rw [heq_prob]
      let f (j : Fin K) : ℝ :=
        if j.1 < k₀.1 then 3 / 8 else if j = k₀ then b / A else 1
      have hprod_le : ∏ j : Fin K, μtrial.prob (Q j) ≤ ∏ j : Fin K, f j :=
        hprod_mono univ _ _ (fun j _ => Law.prob_nonneg _ _) (fun j _ => by
          dsimp only [Q, f]
          split_ifs with h1 h2
          · exact hfail_both
          · exact htrial_diff_le v hv w hw hlt
          · exact Law.prob_le_one _ _)
      have hprod_val : ∏ j : Fin K, f j = (3 / 8 : ℝ) ^ k₀.1 * (b / A) := by
        rw [← Finset.mul_prod_erase univ f (mem_univ k₀)]
        have hfk0 : f k₀ = b / A := by simp [f]
        rw [hfk0, mul_comm]
        congr 1
        have hsplit : ∏ j ∈ univ.erase k₀, f j =
            ∏ j ∈ (univ.erase k₀).filter (fun j : Fin K => j.1 < k₀.1), (3 / 8 : ℝ) := by
          rw [← Finset.prod_filter_mul_prod_filter_not (univ.erase k₀) (fun j : Fin K => j.1 < k₀.1) f]
          have h1 : ∏ j ∈ (univ.erase k₀).filter (fun j : Fin K => j.1 < k₀.1), f j =
              ∏ j ∈ (univ.erase k₀).filter (fun j : Fin K => j.1 < k₀.1), (3 / 8 : ℝ) :=
            Finset.prod_congr rfl fun j hj => by
              have hlt' : j.1 < k₀.1 := (mem_filter.mp hj).2
              simp only [f, hlt', ite_true]
          have h2 : ∏ j ∈ (univ.erase k₀).filter (fun j : Fin K => ¬ j.1 < k₀.1), f j = 1 :=
            Finset.prod_eq_one fun j hj => by
              have hne : j ≠ k₀ := (mem_erase.mp (mem_filter.mp hj).1).1
              have hnl : ¬ j.1 < k₀.1 := (mem_filter.mp hj).2
              simp only [f, hnl, hne, ite_false]
          rw [h1, h2, mul_one]
        rw [hsplit, Finset.prod_const]
        congr 1
        have hcard : ((univ.erase k₀).filter (fun j : Fin K => j.1 < k₀.1)).card = k₀.1 := by
          have hbi : ((univ.erase k₀).filter (fun j : Fin K => j.1 < k₀.1)) =
              (Finset.range k₀.1).attach.image fun n => ⟨n.1, (mem_range.mp n.2).trans k₀.2⟩ := by
            ext j; simp only [mem_filter, mem_erase, mem_univ, and_true, mem_image, mem_attach, true_and,
              Subtype.exists, mem_range]
            constructor
            · rintro ⟨_, hltj⟩; exact ⟨j.1, hltj, Fin.ext rfl⟩
            · rintro ⟨n, hn, rfl⟩; exact ⟨fun h => (ne_of_lt hn) (congrArg Fin.val h), hn⟩
          rw [hbi, card_image_of_injective _ (fun a b h => Subtype.ext (congrArg Fin.val h)),
            card_attach, card_range]
        exact hcard
      exact hprod_le.trans_eq hprod_val
    have hgeom : ∑ k₀ : Fin K, (3 / 8 : ℝ) ^ k₀.1 ≤ 8 / 5 := by
      have h1 : ∑ k₀ : Fin K, (3 / 8 : ℝ) ^ k₀.1 = ∑ n ∈ Finset.range K, (3 / 8 : ℝ) ^ n := by
        rw [Fin.sum_univ_eq_sum_range]
      rw [h1, geom_sum_eq (by norm_num : (3 / 8 : ℝ) ≠ 1)]
      have hpow0 : 0 ≤ (3 / 8 : ℝ) ^ K := by positivity
      have hrew : ((3 / 8 : ℝ) ^ K - 1) / (3 / 8 - 1) = (8 / 5 : ℝ) * (1 - (3 / 8 : ℝ) ^ K) := by ring
      rw [hrew]; nlinarith
    have hprob_bad : μ.prob Bad ≤ 3 * b / A := by
      calc μ.prob Bad
          ≤ μ.prob (fun τ => ∃ k₀ : Fin K, (∀ j : Fin K, j.1 < k₀.1 → ¬ Succ (τ j) v ∧ ¬ Succ (τ j) w) ∧
              (Succ (τ k₀) v ≠ Succ (τ k₀) w)) +
            μ.prob (fun τ => ∀ k : Fin K, ¬ Succ (τ k) v ∧ ¬ Succ (τ k) w) := Law.prob_or_le _ _ _
        _ ≤ (∑ k₀ : Fin K, μ.prob (fun τ => (∀ j : Fin K, j.1 < k₀.1 → ¬ Succ (τ j) v ∧ ¬ Succ (τ j) w) ∧
              (Succ (τ k₀) v ≠ Succ (τ k₀) w))) + (3 / 8 : ℝ) ^ K :=
            add_le_add (law_prob_exists_le μ _) hprob_all_fail
        _ ≤ (∑ k₀ : Fin K, (3 / 8 : ℝ) ^ k₀.1 * (b / A)) + (b / A) :=
            add_le_add (sum_le_sum fun k₀ _ => hprob_step k₀) (hK_bound v hv w hw hbpos)
        _ = (∑ k₀ : Fin K, (3 / 8 : ℝ) ^ k₀.1) * (b / A) + (b / A) := by rw [← sum_mul]
        _ ≤ (8 / 5) * (b / A) + (b / A) := by
            have hba0 : 0 ≤ b / A := div_nonneg hbpos.le hA.le
            nlinarith [hgeom]
        _ ≤ 3 * b / A := by
            have hba0 : 0 ≤ b / A := div_nonneg hbpos.le hA.le
            have : (8 / 5) * (b / A) + (b / A) = (13 / 5) * (b / A) := by ring
            have : 3 * b / A = 3 * (b / A) := by ring
            linarith
    have hpt : ∀ τ : Ω, D.D (R τ v) (R τ w) ≤ (768009 * A) * bit (Bad τ) := by
      intro τ
      by_cases heq : R τ v = R τ w
      · rw [heq, D.refl]; exact mul_nonneg (by positivity) (bit_nonneg _)
      · have hB : Bad τ := hne_imp_bad τ heq
        simp only [hB, bit, ite_true, mul_one]
        have h1 := hdom (R τ v) (R τ w)
        have h2 := δ.tri (ι (R τ v)) v (ι (R τ w))
        have h3 := δ.tri v w (ι (R τ w))
        rw [δ.symm (ι (R τ v)) v] at h2
        linarith [hmov τ v hv, hmov τ w hw]
    calc μ.avg (fun τ => D.D (R τ v) (R τ w))
        ≤ μ.avg (fun τ => (768009 * A) * bit (Bad τ)) := μ.mono hpt
      _ = (768009 * A) * μ.prob Bad := by rw [Law.prob, μ.mul]
      _ ≤ (768009 * A) * (3 * b / A) := mul_le_mul_of_nonneg_left hprob_bad (by positivity)
      _ = 2304027 * b := by field_simp [hA.ne']; ring

end FarPoints

/-! #### Part 5: Combining Near/Far, Theorem 3.1 (`thm:paths`), and Upper Bound of Theorem 1.1 -/

section CombineAndMainUpper

/-- Combining near and far rules via a shared uniform threshold in `[20 A, 21 A]` (`main.tex` §3). -/
theorem band_combine_near_far {V T : Type} [Fintype V] [Fintype T] [Nonempty T]
    (δ : Distance V) (D : Distance T) (ι : T → V)
    (hdom : ∀ x y, D.D x y ≤ δ.D (ι x) (ι y))
    {A BN BF : ℝ} (hA : 0 < A) (hBN : 1 ≤ BN) (hBF : 1 ≤ BF)
    (Band : Finset V) (z : V → ℝ) (hzlip : δ.Lip z)
    (ΩN : Type) [Fintype ΩN] (μN : Law ΩN) (RN : ΩN → V → T)
    (hmovN : ∀ v ∈ Band, z v ≤ 21 * A → μN.avg (fun ω => δ.D v (ι (RN ω v))) ≤ BN * A)
    (hpairN : ∀ v ∈ Band, ∀ w ∈ Band, z v ≤ 21 * A → z w ≤ 21 * A → δ.D v w < A →
      μN.avg (fun ω => D.D (RN ω v) (RN ω w)) ≤ BN * δ.D v w)
    (ΩF : Type) [Fintype ΩF] (μF : Law ΩF) (RF : ΩF → V → T)
    (hmovF : ∀ v ∈ Band, 20 * A < z v → μF.avg (fun ω => δ.D v (ι (RF ω v))) ≤ BF * A)
    (hpairF : ∀ v ∈ Band, ∀ w ∈ Band, 20 * A < z v → 20 * A < z w → δ.D v w < A →
      μF.avg (fun ω => D.D (RF ω v) (RF ω w)) ≤ BF * δ.D v w) :
    ∃ (Ω : Type) (_ : Fintype Ω) (μ : Law Ω) (R : Ω → V → T),
      (∀ v ∈ Band, μ.avg (fun ω => δ.D v (ι (R ω v))) ≤ (max BN BF + BN + BF + 1) * A) ∧
      (∀ v ∈ Band, ∀ w ∈ Band, δ.D v w < A →
        μ.avg (fun ω => D.D (R ω v) (R ω w)) ≤ (max BN BF + BN + BF + 1) * δ.D v w) := by
  have h2021 : 20 * A < 21 * A := by linarith
  let pts : Finset ℝ := Band.image z
  let M := IntervalMesh.build (20 * A) (21 * A) h2021 pts
  let Ω := Fin M.n × (ΩN × ΩF)
  let μ : Law Ω := (M.uniformLaw h2021).prod (μN.prod μF)
  let R : Ω → V → T := fun ω v => if z v ≤ M.midPt ω.1 then RN ω.2.1 v else RF ω.2.2 v
  have hmov_i : ∀ (i : Fin M.n), ∀ v ∈ Band,
      (μN.prod μF).avg (fun ω2 => δ.D v (ι (R (i, ω2) v))) ≤ max BN BF * A := by
    intro i v hv
    by_cases hzv : z v ≤ M.midPt i
    · have hle21 : z v ≤ 21 * A := hzv.trans ((M.midPt_lt_hi i).le.trans (M.hi_le_b i))
      have heq : (μN.prod μF).avg (fun ω2 => δ.D v (ι (R (i, ω2) v))) =
          μN.avg (fun ωN => δ.D v (ι (RN ωN v))) := by
        simp only [R, hzv, ite_true, Law.prod_avg, Law.const]
      rw [heq]
      exact (hmovN v hv hle21).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hA.le)
    · push Not at hzv
      have hgt20 : 20 * A < z v := (M.a_le_lo i).trans_lt ((M.lo_lt_midPt i).trans hzv)
      have hnl : ¬ (z v ≤ M.midPt i) := not_le.mpr hzv
      have heq : (μN.prod μF).avg (fun ω2 => δ.D v (ι (R (i, ω2) v))) =
          μF.avg (fun ωF => δ.D v (ι (RF ωF v))) := by
        simp only [R, hnl, ite_false, Law.prod_avg, Law.const]
      rw [heq]
      exact (hmovF v hv hgt20).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hA.le)
  refine ⟨Ω, inferInstance, μ, R, ?_, ?_⟩
  · intro v hv
    calc μ.avg (fun ω => δ.D v (ι (R ω v)))
        = (M.uniformLaw h2021).avg (fun i => (μN.prod μF).avg fun ω2 => δ.D v (ι (R (i, ω2) v))) :=
            Law.prod_avg _ _ _
      _ ≤ (M.uniformLaw h2021).avg (fun _ => max BN BF * A) := (M.uniformLaw h2021).mono fun i => hmov_i i v hv
      _ = max BN BF * A := (M.uniformLaw h2021).const _
      _ ≤ (max BN BF + BN + BF + 1) * A := by nlinarith
  · intro v hv w hw hlt
    set b := δ.D v w
    have hcond : ∀ i : Fin M.n,
        (μN.prod μF).avg (fun ω2 => D.D (R (i, ω2) v) (R (i, ω2) w)) ≤
          max BN BF * b + (BN + BF + 1) * A *
            bit (min (z v) (z w) < M.midPt i ∧ M.midPt i < max (z v) (z w)) := by
      intro i
      by_cases hzv : z v ≤ M.midPt i <;> by_cases hzw : z w ≤ M.midPt i
      · have hv21 : z v ≤ 21 * A := hzv.trans ((M.midPt_lt_hi i).le.trans (M.hi_le_b i))
        have hw21 : z w ≤ 21 * A := hzw.trans ((M.midPt_lt_hi i).le.trans (M.hi_le_b i))
        have heq : (μN.prod μF).avg (fun ω2 => D.D (R (i, ω2) v) (R (i, ω2) w)) =
            μN.avg (fun ωN => D.D (RN ωN v) (RN ωN w)) := by
          simp only [R, hzv, hzw, ite_true, Law.prod_avg, Law.const]
        rw [heq]
        have h1 := (hpairN v hv w hw hv21 hw21 hlt).trans
          (mul_le_mul_of_nonneg_right (le_max_left BN BF) (δ.pos v w))
        have h2 : 0 ≤ (BN + BF + 1) * A * bit (min (z v) (z w) < M.midPt i ∧ M.midPt i < max (z v) (z w)) :=
          mul_nonneg (by positivity) (bit_nonneg _)
        linarith
      · -- `z v ≤ midPt i < z w`
        push Not at hzw
        have hzv_lt : z v < M.midPt i := lt_of_le_of_ne hzv (by
          rcases M.no_pt_inside (mem_image_of_mem z hv) i with h | h
          · exact (lt_of_le_of_lt h (M.lo_lt_midPt i)).ne
          · linarith [M.midPt_lt_hi i])
        have hbet : min (z v) (z w) < M.midPt i ∧ M.midPt i < max (z v) (z w) :=
          ⟨(min_le_left _ _).trans_lt hzv_lt, hzw.trans_le (le_max_right _ _)⟩
        simp only [hbet, and_self, bit, ite_true, mul_one]
        have hv21 : z v ≤ 21 * A := hzv.trans ((M.midPt_lt_hi i).le.trans (M.hi_le_b i))
        have hw20 : 20 * A < z w := (M.a_le_lo i).trans_lt ((M.lo_lt_midPt i).trans hzw)
        have htri : ∀ ω2 : ΩN × ΩF, D.D (R (i, ω2) v) (R (i, ω2) w) ≤
            δ.D v (ι (RN ω2.1 v)) + b + δ.D w (ι (RF ω2.2 w)) := fun ω2 => by
          have h1 := hdom (R (i, ω2) v) (R (i, ω2) w)
          have h2 := δ.tri (ι (R (i, ω2) v)) v (ι (R (i, ω2) w))
          have h3 := δ.tri v w (ι (R (i, ω2) w))
          rw [δ.symm (ι (R (i, ω2) v)) v] at h2
          have hnl : ¬ (z w ≤ M.midPt i) := not_le.mpr hzw
          simp only [R, hzv, hnl, ite_true, ite_false] at h1 h2 h3 ⊢
          linarith
        have havg_tri : (μN.prod μF).avg (fun ω2 => D.D (R (i, ω2) v) (R (i, ω2) w)) ≤
            μN.avg (fun ωN => δ.D v (ι (RN ωN v))) + b + μF.avg (fun ωF => δ.D w (ι (RF ωF w))) := by
          calc (μN.prod μF).avg (fun ω2 => D.D (R (i, ω2) v) (R (i, ω2) w))
              ≤ (μN.prod μF).avg (fun ω2 => (δ.D v (ι (RN ω2.1 v)) + b) + δ.D w (ι (RF ω2.2 w))) :=
                (μN.prod μF).mono htri
            _ = μN.avg (fun ωN => δ.D v (ι (RN ωN v))) + b + μF.avg (fun ωF => δ.D w (ι (RF ωF w))) := by
                simp only [Law.prod_avg, Law.add, Law.const]
        have hmb : 0 ≤ max BN BF * b := mul_nonneg (by linarith [le_max_left BN BF]) (δ.pos v w)
        linarith [hmovN v hv hv21, hmovF w hw hw20]
      · -- `z w ≤ midPt i < z v`
        push Not at hzv
        have hzw_lt : z w < M.midPt i := lt_of_le_of_ne hzw (by
          rcases M.no_pt_inside (mem_image_of_mem z hw) i with h | h
          · exact (lt_of_le_of_lt h (M.lo_lt_midPt i)).ne
          · linarith [M.midPt_lt_hi i])
        have hbet : min (z v) (z w) < M.midPt i ∧ M.midPt i < max (z v) (z w) :=
          ⟨(min_le_right _ _).trans_lt hzw_lt, hzv.trans_le (le_max_left _ _)⟩
        simp only [hbet, and_self, bit, ite_true, mul_one]
        have hw21 : z w ≤ 21 * A := hzw.trans ((M.midPt_lt_hi i).le.trans (M.hi_le_b i))
        have hv20 : 20 * A < z v := (M.a_le_lo i).trans_lt ((M.lo_lt_midPt i).trans hzv)
        have htri : ∀ ω2 : ΩN × ΩF, D.D (R (i, ω2) v) (R (i, ω2) w) ≤
            δ.D v (ι (RF ω2.2 v)) + b + δ.D w (ι (RN ω2.1 w)) := fun ω2 => by
          have h1 := hdom (R (i, ω2) v) (R (i, ω2) w)
          have h2 := δ.tri (ι (R (i, ω2) v)) v (ι (R (i, ω2) w))
          have h3 := δ.tri v w (ι (R (i, ω2) w))
          rw [δ.symm (ι (R (i, ω2) v)) v] at h2
          have hnl : ¬ (z v ≤ M.midPt i) := not_le.mpr hzv
          simp only [R, hnl, hzw, ite_true, ite_false] at h1 h2 h3 ⊢
          linarith
        have havg_tri : (μN.prod μF).avg (fun ω2 => D.D (R (i, ω2) v) (R (i, ω2) w)) ≤
            μF.avg (fun ωF => δ.D v (ι (RF ωF v))) + b + μN.avg (fun ωN => δ.D w (ι (RN ωN w))) := by
          calc (μN.prod μF).avg (fun ω2 => D.D (R (i, ω2) v) (R (i, ω2) w))
              ≤ (μN.prod μF).avg (fun ω2 => (δ.D v (ι (RF ω2.2 v)) + b) + δ.D w (ι (RN ω2.1 w))) :=
                (μN.prod μF).mono htri
            _ = μF.avg (fun ωF => δ.D v (ι (RF ωF v))) + b + μN.avg (fun ωN => δ.D w (ι (RN ωN w))) := by
                simp only [Law.prod_avg, Law.add, Law.const]
        have hmb : 0 ≤ max BN BF * b := mul_nonneg (by linarith [le_max_left BN BF]) (δ.pos v w)
        linarith [hmovF v hv hv20, hmovN w hw hw21]
      · push Not at hzv hzw
        have hv20 : 20 * A < z v := (M.a_le_lo i).trans_lt ((M.lo_lt_midPt i).trans hzv)
        have hw20 : 20 * A < z w := (M.a_le_lo i).trans_lt ((M.lo_lt_midPt i).trans hzw)
        have hnlv : ¬ (z v ≤ M.midPt i) := not_le.mpr hzv
        have hnlw : ¬ (z w ≤ M.midPt i) := not_le.mpr hzw
        have heq : (μN.prod μF).avg (fun ω2 => D.D (R (i, ω2) v) (R (i, ω2) w)) =
            μF.avg (fun ωF => D.D (RF ωF v) (RF ωF w)) := by
          simp only [R, hnlv, hnlw, ite_false, Law.prod_avg, Law.const]
        rw [heq]
        have h1 := (hpairF v hv w hw hv20 hw20 hlt).trans
          (mul_le_mul_of_nonneg_right (le_max_right BN BF) (δ.pos v w))
        have h2 : 0 ≤ (BN + BF + 1) * A * bit (min (z v) (z w) < M.midPt i ∧ M.midPt i < max (z v) (z w)) :=
          mul_nonneg (by positivity) (bit_nonneg _)
        linarith
    have hmin_pts : min (z v) (z w) ∈ pts := by
      rcases min_choice (z v) (z w) with h | h <;> rw [h]
      · exact mem_image_of_mem z hv
      · exact mem_image_of_mem z hw
    have hmax_pts : max (z v) (z w) ∈ pts := by
      rcases max_choice (z v) (z w) with h | h <;> rw [h]
      · exact mem_image_of_mem z hv
      · exact mem_image_of_mem z hw
    have hprob_bet := M.uniformLaw_prob_between h2021 (min_le_max (a := z v) (b := z w)) hmin_pts hmax_pts
    have hsub_le : max (z v) (z w) - min (z v) (z w) ≤ b := by
      have hlip := hzlip v w
      rw [abs_le] at hlip
      rcases le_total (z v) (z w) with h | h
      · rw [max_eq_right h, min_eq_left h]; linarith
      · rw [max_eq_left h, min_eq_right h]; linarith
    have hwid : 21 * A - 20 * A = A := by ring
    rw [hwid] at hprob_bet
    have hprob_le : (M.uniformLaw h2021).prob
        (fun i => min (z v) (z w) < M.midPt i ∧ M.midPt i < max (z v) (z w)) ≤ b / A :=
      hprob_bet.trans (div_le_div_of_nonneg_right hsub_le hA.le)
    calc μ.avg (fun ω => D.D (R ω v) (R ω w))
        = (M.uniformLaw h2021).avg (fun i => (μN.prod μF).avg fun ω2 => D.D (R (i, ω2) v) (R (i, ω2) w)) :=
            Law.prod_avg _ _ _
      _ ≤ (M.uniformLaw h2021).avg (fun i =>
            max BN BF * b + (BN + BF + 1) * A *
              bit (min (z v) (z w) < M.midPt i ∧ M.midPt i < max (z v) (z w))) :=
            (M.uniformLaw h2021).mono hcond
      _ = max BN BF * b + (BN + BF + 1) * A *
            (M.uniformLaw h2021).prob (fun i => min (z v) (z w) < M.midPt i ∧ M.midPt i < max (z v) (z w)) := by
            rw [Law.add, Law.const, Law.mul, Law.prob]
      _ ≤ max BN BF * b + (BN + BF + 1) * A * (b / A) := by
            nlinarith [hprob_le, show 0 ≤ (BN + BF + 1) * A by positivity]
      _ = (max BN BF + BN + BF + 1) * b := by field_simp [hA.ne']; ring

/-- Helper: packaging per-band rules `(ΩB, μB, RB)` across all shifts `θ` into `lem_band`. -/
theorem round_from_band_rules {V T : Type} [Fintype V] [Fintype T] [Nonempty T]
    (δ : Distance V) (D : Distance T) (ι : T → V)
    (hdom : ∀ x y, D.D x y ≤ δ.D (ι x) (ι y))
    (hpos : ∀ x y, x ≠ y → 0 < D.D x y)
    (B : ℝ) (hB : 1 ≤ B)
    (hband : ∀ (A : ℝ), 0 < A → ∀ (Band : Finset V),
      (∀ v ∈ Band, A ≤ height δ ι v ∧ height δ ι v < 2 * A) →
      ∃ (Ω : Type) (_ : Fintype Ω) (μ : Law Ω) (R : Ω → V → T),
        (∀ v ∈ Band, μ.avg (fun ω => δ.D v (ι (R ω v))) ≤ B * A) ∧
        (∀ v ∈ Band, ∀ w ∈ Band, δ.D v w < A →
          μ.avg (fun ω => D.D (R ω v) (R ω w)) ≤ B * δ.D v w)) :
    ∃ (Γ : Type) (_ : Fintype Γ) (μ : Law Γ) (assign : Γ → V → T),
      (∀ γ t, assign γ (ι t) = t) ∧
      (∀ v w, μ.avg (fun γ => D.D (assign γ v) (assign γ w)) ≤ 12 * B * δ.D v w) := by
  let bandSet (θ : ℝ) (j : ℤ) : Finset V :=
    univ.filter fun v => 0 < height δ ι v ∧ bandIdx (height δ ι) θ v = j
  let usedBands (θ : ℝ) : Finset ℤ :=
    (univ.filter fun v : V => 0 < height δ ι v).image (bandIdx (height δ ι) θ)
  have hshift : ∀ θ : ℝ, ∃ (Ω : Type) (_ : Fintype Ω) (μ : Law Ω) (R : Ω → V → T),
      (∀ ω v, height δ ι v = 0 → δ.D v (ι (R ω v)) = 0) ∧
      (∀ v, 0 < height δ ι v →
        μ.avg (fun ω => δ.D v (ι (R ω v))) ≤ B * bandScale (height δ ι) θ v) ∧
      (∀ v w, 0 < height δ ι v → 0 < height δ ι w →
        bandIdx (height δ ι) θ v = bandIdx (height δ ι) θ w →
        δ.D v w < bandScale (height δ ι) θ v →
        μ.avg (fun ω => D.D (R ω v) (R ω w)) ≤ B * δ.D v w) := by
    intro θ
    have hbj : ∀ j : ℤ, ∃ (Ω : Type) (_ : Fintype Ω) (μ : Law Ω) (R : Ω → V → T),
        (∀ v ∈ bandSet θ j, μ.avg (fun ω => δ.D v (ι (R ω v))) ≤ B * (2 : ℝ) ^ ((j : ℝ) + θ)) ∧
        (∀ v ∈ bandSet θ j, ∀ w ∈ bandSet θ j, δ.D v w < (2 : ℝ) ^ ((j : ℝ) + θ) →
          μ.avg (fun ω => D.D (R ω v) (R ω w)) ≤ B * δ.D v w) := fun j =>
      hband ((2 : ℝ) ^ ((j : ℝ) + θ)) (Real.rpow_pos_of_pos (by norm_num) _) (bandSet θ j)
        (fun v hv => by
          obtain ⟨hpos_v, hj_v⟩ := (mem_filter.mp hv).2
          have hb := bandScale_bounds hpos_v θ
          have hsc : bandScale (height δ ι) θ v = (2 : ℝ) ^ ((j : ℝ) + θ) := by
            simp [bandScale, hj_v]
          rwa [hsc] at hb)
    choose ΩB hFB μB RB hmovB hpairB using hbj
    let _ : ∀ j : { j : ℤ // j ∈ usedBands θ }, Fintype (ΩB j.1) := fun j => hFB j.1
    let Ωtot := ∀ j : { j : ℤ // j ∈ usedBands θ }, ΩB j.1
    let μtot : Law Ωtot := piLaw (fun j : { j : ℤ // j ∈ usedBands θ } => ΩB j.1) (fun j => μB j.1)
    let Rtot : Ωtot → V → T := fun ω v =>
      if hv : 0 < height δ ι v then
        let jv : { j : ℤ // j ∈ usedBands θ } :=
          ⟨bandIdx (height δ ι) θ v, mem_image.mpr ⟨v, mem_filter.mpr ⟨mem_univ _, hv⟩, rfl⟩⟩
        RB jv.1 (ω jv) v
      else
        (exists_nearest_terminal δ ι v).choose
    refine ⟨Ωtot, inferInstance, μtot, Rtot, ?_, ?_, ?_⟩
    · intro ω v hz
      have hnot : ¬ (0 < height δ ι v) := by linarith
      simp only [Rtot, hnot, dite_false]
      exact (exists_nearest_terminal δ ι v).choose_spec.trans hz
    · intro v hv
      let jv : { j : ℤ // j ∈ usedBands θ } :=
        ⟨bandIdx (height δ ι) θ v, mem_image.mpr ⟨v, mem_filter.mpr ⟨mem_univ _, hv⟩, rfl⟩⟩
      have hEq : μtot.avg (fun ω => δ.D v (ι (Rtot ω v))) =
          (μB jv.1).avg (fun x => δ.D v (ι (RB jv.1 x v))) := by
        have hfun : (fun ω : Ωtot => δ.D v (ι (Rtot ω v))) =
            fun ω : Ωtot => (fun x => δ.D v (ι (RB jv.1 x v))) (ω jv) := by
          funext ω; simp [Rtot, hv, jv]
        rw [hfun]; dsimp only [μtot]
        exact piLaw_marginal (fun j : { j : ℤ // j ∈ usedBands θ } => ΩB j.1)
          (fun j => μB j.1) jv (fun x => δ.D v (ι (RB jv.1 x v)))
      rw [hEq]
      exact hmovB jv.1 v (mem_filter.mpr ⟨mem_univ _, hv, rfl⟩)
    · intro v w hv hw hsame hltA
      let jv : { j : ℤ // j ∈ usedBands θ } :=
        ⟨bandIdx (height δ ι) θ v, mem_image.mpr ⟨v, mem_filter.mpr ⟨mem_univ _, hv⟩, rfl⟩⟩
      let jw : { j : ℤ // j ∈ usedBands θ } :=
        ⟨bandIdx (height δ ι) θ w, mem_image.mpr ⟨w, mem_filter.mpr ⟨mem_univ _, hw⟩, rfl⟩⟩
      have hjw_eq : jw = jv := Subtype.ext hsame.symm
      have hEq : μtot.avg (fun ω => D.D (Rtot ω v) (Rtot ω w)) =
          (μB jv.1).avg (fun x => D.D (RB jv.1 x v) (RB jv.1 x w)) := by
        have hfun : (fun ω : Ωtot => D.D (Rtot ω v) (Rtot ω w)) =
            fun ω : Ωtot => (fun x => D.D (RB jv.1 x v) (RB jv.1 x w)) (ω jv) := by
          funext ω
          have hv' : Rtot ω v = RB jv.1 (ω jv) v := by simp [Rtot, hv, jv]
          have hw' : Rtot ω w = RB jv.1 (ω jv) w := by
            have h0 : Rtot ω w = RB jw.1 (ω jw) w := by simp [Rtot, hw, jw]
            rw [h0, hjw_eq]
          rw [hv', hw']
        rw [hfun]; dsimp only [μtot]
        exact piLaw_marginal (fun j : { j : ℤ // j ∈ usedBands θ } => ΩB j.1)
          (fun j => μB j.1) jv (fun x => D.D (RB jv.1 x v) (RB jv.1 x w))
      rw [hEq]
      exact hpairB jv.1 v (mem_filter.mpr ⟨mem_univ _, hv, rfl⟩) w
        (mem_filter.mpr ⟨mem_univ _, hw, hsame.symm⟩) hltA
  choose ΩS hFS μS RS hzS hmS hpS using hshift
  let _ : ∀ θ, Fintype (ΩS θ) := hFS
  exact lem_band δ D ι hdom hpos B hB ΩS μS RS hzS hmS hpS

/-- **Theorem 3.1 (`thm:paths`, Input Case)**:
If each connected component of the simplified input graph `(inst.G, ρ.D)` admits at most `ℓ`
geodesics whose deletion leaves a planar graph, then `I ≤ 56000000 * F(ℓ) * cost(ρ)`. -/
theorem thm_paths_input (inst : ZeroExtInstance) (ρ : Distance inst.V) (hρ : inst.IsMetric ρ)
    (ℓ : ℕ)
    (hgeod : ∀ q : Quotient (simplifyGraph inst.G ρ.D).reachableSetoid,
      let C : Set (SimplifyVert inst.G ρ.D) := { a | Quotient.mk (simplifyGraph inst.G ρ.D).reachableSetoid a = q }
      ∃ S : Finset C,
        IsGeodesicUnion ((simplifyGraph inst.G ρ.D).induce C)
          (fun a b => simplifyLen inst.G ρ.D a.1 b.1) ℓ S ∧
        IsPlanar (((simplifyGraph inst.G ρ.D).induce C).induce { a : C | a ∉ S })) :
    inst.optI ≤ 56000000 * F (ℓ : ℝ) * inst.metricCost ρ := by
  let HQ := simplifyGraph inst.G ρ.D
  let lenQ := simplifyLen inst.G ρ.D
  let proj := simplifyProj inst.G ρ.D
  have hlenQ_nn : ∀ a b, 0 ≤ lenQ a b := simplifyLen_nonneg inst.G (fun u v => ρ.pos u v)
  have hlenQ_symm : ∀ a b, lenQ a b = lenQ b a := simplifyLen_symm inst.G (fun u v => ρ.symm u v)
  have hlenQ_pos : ∀ a b, HQ.Adj a b → 0 < lenQ a b :=
    fun _ _ h => simplifyLen_pos_of_adj inst.G (fun u v => ρ.pos u v) (fun u v => ρ.symm u v) h
  have hρ_le_graphDist : ∀ u v : inst.V, inst.G.Reachable u v → ρ.D u v ≤ graphDist inst.G ρ.D u v := by
    intro u v hreach
    obtain ⟨p, _, hp⟩ := exists_shortest_path inst.G (fun a b => ρ.pos a b) hreach
    rw [← hp]
    have hwalk_ge : ∀ {a b : inst.V} (w : inst.G.Walk a b), ρ.D a b ≤ walkLen ρ.D w := by
      intro a b w; induction w with
      | nil => exact (ρ.refl _).le
      | @cons a b c _ _ ih =>
        have htri := ρ.tri a b c
        simp only [walkLen]; linarith
    exact hwalk_ge p
  let B : ℝ := 4608331 * F (ℓ : ℝ)
  have hF1 : 1 ≤ F (ℓ : ℝ) := F_ge_one (by positivity)
  have hB1 : 1 ≤ B := by dsimp only [B]; linarith
  -- Solve each connected component `q` of `HQ` independently!
  have hcomp : ∀ q : Quotient HQ.reachableSetoid,
      let C : Set (SimplifyVert inst.G ρ.D) := { a | Quotient.mk HQ.reachableSetoid a = q }
      ∃ (Γ : Type) (_ : Fintype Γ) (μ : Law Γ) (assign : Γ → C → inst.T),
        (∀ γ (t : inst.T) (ht : proj (inst.ι t) ∈ C), assign γ ⟨proj (inst.ι t), ht⟩ = t) ∧
        (∀ x y : C, μ.avg (fun γ => inst.D.D (assign γ x) (assign γ y)) ≤
          12 * B * graphDist HQ lenQ x.1 y.1) := by
    intro q C
    obtain ⟨hC_conn, hC_dist⟩ := component_connected_and_dist HQ hlenQ_nn q
    let HC := HQ.induce C
    let lenC : C → C → ℝ := fun a b => lenQ a.1 b.1
    let TC := { t : inst.T // proj (inst.ι t) ∈ C }
    by_cases hTC_ne : Nonempty TC
    · let δC := graphDistance HC hC_conn (fun a b => hlenQ_nn a.1 b.1) (fun a b => hlenQ_symm a.1 b.1)
      let DC : Distance TC :=
        { D := fun x y => inst.D.D x.1 y.1
          refl := fun x => inst.D.refl x.1
          symm := fun x y => inst.D.symm x.1 y.1
          tri := fun x y z => inst.D.tri x.1 y.1 z.1 }
      let ιC : TC → C := fun t => ⟨proj (inst.ι t.1), t.2⟩
      have hdomC : ∀ x y : TC, DC.D x y ≤ δC.D (ιC x) (ιC y) := by
        intro x y
        change inst.D.D x.1 y.1 ≤ graphDist HC lenC (ιC x) (ιC y)
        rw [hC_dist]
        have hreachQ : HQ.Reachable (proj (inst.ι x.1)) (proj (inst.ι y.1)) :=
          Quotient.exact (x.2.trans y.2.symm)
        have hsd := simplifyGraph_dist inst.G (fun u v => ρ.pos u v) (inst.ι x.1) (inst.ι y.1)
        have hreachG : inst.G.Reachable (inst.ι x.1) (inst.ι y.1) := hsd.1.mpr hreachQ
        rw [hsd.2 hreachG, ← hρ x.1 y.1]
        exact hρ_le_graphDist _ _ hreachG
      have hposC : ∀ x y : TC, x ≠ y → 0 < DC.D x y :=
        fun x y hne => inst.D_pos x.1 y.1 fun h => hne (Subtype.ext h)
      obtain ⟨S, hS_geod, hS_plan⟩ := hgeod q
      have hband : ∀ (A : ℝ), 0 < A → ∀ (Band : Finset C),
          (∀ v ∈ Band, A ≤ height δC ιC v ∧ height δC ιC v < 2 * A) →
          ∃ (Ω : Type) (_ : Fintype Ω) (μ : Law Ω) (R : Ω → C → TC),
            (∀ v ∈ Band, μ.avg (fun ω => δC.D v (ιC (R ω v))) ≤ B * A) ∧
            (∀ v ∈ Band, ∀ w ∈ Band, δC.D v w < A →
              μ.avg (fun ω => DC.D (R ω v) (R ω w)) ≤ B * δC.D v w) := by
        intro A hA Band hBand
        by_cases hSne : S.Nonempty
        · let z (v : C) : ℝ := S.inf' hSne fun s => graphDist HC lenC v s
          have hzlip : δC.Lip z := by
            intro x y; rw [abs_le]; constructor
            · obtain ⟨s, hs, hxs⟩ := exists_mem_eq_inf' hSne fun s => graphDist HC lenC x s
              have hys : z y ≤ graphDist HC lenC y s := Finset.inf'_le _ hs
              have htri := graphDist_tri HC (fun a b => hlenQ_nn a.1 b.1)
                (hC_conn.preconnected y x) (hC_conn.preconnected x s)
              rw [graphDist_symm HC (fun a b => hlenQ_symm a.1 b.1) y x] at htri
              change -(graphDist HC lenC x y) ≤ z x - z y
              linarith
            · obtain ⟨s, hs, hys⟩ := exists_mem_eq_inf' hSne fun s => graphDist HC lenC y s
              have hxs : z x ≤ graphDist HC lenC x s := Finset.inf'_le _ hs
              have htri := graphDist_tri HC (fun a b => hlenQ_nn a.1 b.1)
                (hC_conn.preconnected x y) (hC_conn.preconnected y s)
              change z x - z y ≤ graphDist HC lenC x y
              linarith
          let Near := Band.filter fun v => z v ≤ 21 * A
          let Far := Band.filter fun v => 20 * A < z v
          obtain ⟨ΩN, hFN, μN, RN, hmovN, hpairN⟩ :=
            band_near_choice δC DC ιC HC hC_conn lenC (fun a b => hlenQ_nn a.1 b.1)
              (fun a b => hlenQ_symm a.1 b.1) ιC hdomC (fun _ _ => rfl) hS_geod hA Near
              (fun v hv => (hBand v (mem_filter.mp hv).1).2)
              (fun v hv => by
                obtain ⟨hvB, hzv⟩ := mem_filter.mp hv
                obtain ⟨s, hsS, hvs⟩ := exists_mem_eq_inf' hSne fun s => graphDist HC lenC v s
                obtain ⟨tv, htv⟩ := exists_nearest_terminal δC ιC v
                have htv_lt : graphDist HC lenC v (ιC tv) < 2 * A := htv.trans_lt (hBand v hvB).2
                have htri := graphDist_tri HC (fun a b => hlenQ_nn a.1 b.1)
                  (hC_conn.preconnected (ιC tv) v) (hC_conn.preconnected v s)
                rw [graphDist_symm HC (fun a b => hlenQ_symm a.1 b.1) (ιC tv) v] at htri
                have hvs_le : graphDist HC lenC v s ≤ 21 * A := by linarith
                refine ⟨s, hsS, tv, ?_, ?_⟩
                · change graphDist HC lenC v (ιC tv) ≤ 21 * A; linarith
                · linarith)
          obtain ⟨ΩF, hFF, μF, RF, hmovF, hpairF⟩ :=
            band_far_input HC hC_conn lenC (fun a b h => hlenQ_pos a.1 b.1 h)
              (fun a b => hlenQ_nn a.1 b.1) (fun a b => hlenQ_symm a.1 b.1) DC ιC hdomC
              S (hasEulerGenus_fintype_congr hS_plan) hA Far
              (fun v hv => (hBand v (mem_filter.mp hv).1).2)
              (fun v hv s hs => (mem_filter.mp hv).2.trans_le (Finset.inf'_le _ hs))
          let BN : ℝ := 276 * F (ℓ : ℝ)
          let BF : ℝ := 168000 * F (ℓ : ℝ)
          obtain ⟨Ω, hF, μ, R, hmov, hpair⟩ :=
            band_combine_near_far δC DC ιC hdomC (BN := BN) (BF := BF) hA
              (by dsimp [BN]; linarith) (by dsimp [BF]; linarith)
              Band z hzlip ΩN μN RN
              (fun v hv hzv => hmovN v (mem_filter.mpr ⟨hv, hzv⟩))
              (fun v hv w hw hzv hzw hlt => hpairN v (mem_filter.mpr ⟨hv, hzv⟩) w (mem_filter.mpr ⟨hw, hzw⟩) hlt)
              ΩF μF RF
              (fun v hv hzv => (μF.mono fun ω => hmovF ω v (mem_filter.mpr ⟨hv, hzv⟩)).trans
                (by rw [μF.const]; dsimp [BF]; nlinarith))
              (fun v hv w hw hzv hzw hlt =>
                (hpairF v (mem_filter.mpr ⟨hv, hzv⟩) w (mem_filter.mpr ⟨hw, hzw⟩) hlt).trans (by
                  change 168000 * δC.D v w ≤ BF * δC.D v w
                  dsimp [BF]; nlinarith [δC.pos v w]))
          have hcoef : max BN BF + BN + BF + 1 ≤ B := by
            have hmax : max BN BF = BF := max_eq_right (by dsimp [BN, BF]; linarith)
            rw [hmax]; dsimp [BN, BF, B]; linarith
          refine ⟨Ω, hF, μ, R, fun v hv => (hmov v hv).trans (mul_le_mul_of_nonneg_right hcoef hA.le),
            fun v hv w hw hlt => (hpair v hv w hw hlt).trans (mul_le_mul_of_nonneg_right hcoef (δC.pos v w))⟩
        · -- `S = ∅`: `HC` is already planar; use `band_far_input` on all of `Band`!
          have hS0 : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp hSne
          obtain ⟨ΩF, hFF, μF, RF, hmovF, hpairF⟩ :=
            band_far_input HC hC_conn lenC (fun a b h => hlenQ_pos a.1 b.1 h)
              (fun a b => hlenQ_nn a.1 b.1) (fun a b => hlenQ_symm a.1 b.1) DC ιC hdomC
              S (hasEulerGenus_fintype_congr hS_plan) hA Band (fun v hv => (hBand v hv).2)
              (fun _ _ s hs => (notMem_empty s (hS0 ▸ hs)).elim)
          refine ⟨ΩF, hFF, μF, RF,
            fun v hv => (μF.mono fun ω => hmovF ω v hv).trans (by rw [μF.const]; dsimp [B]; nlinarith),
            fun v hv w hw hlt => (hpairF v hv w hw hlt).trans (by
              change 168000 * δC.D v w ≤ B * δC.D v w
              dsimp [B]; nlinarith [δC.pos v w])⟩
      obtain ⟨Γ, hFΓ, μΓ, assignC, hfixC, hdistC⟩ :=
        round_from_band_rules δC DC ιC hdomC hposC B hB1 hband
      refine ⟨Γ, hFΓ, μΓ, fun γ x => (assignC γ x).1, ?_, ?_⟩
      · intro γ t ht; exact congrArg Subtype.val (hfixC γ ⟨t, ht⟩)
      · intro x y
        have h1 := hdistC x y
        change μΓ.avg (fun γ => inst.D.D (assignC γ x).1 (assignC γ y).1) ≤ 12 * B * graphDist HC lenC x y at h1
        rwa [hC_dist x y] at h1
    · -- No terminal in component `C`: assign constantly to `Classical.arbitrary inst.T`!
      let t₀ : inst.T := Classical.arbitrary inst.T
      refine ⟨Unit, inferInstance, Law.atom (), fun _ _ => t₀, ?_, ?_⟩
      · intro _ t ht; exact (hTC_ne ⟨⟨t, ht⟩⟩).elim
      · intro x y
        simp only [Law.atom_avg, inst.D.refl]
        exact mul_nonneg (by positivity) (graphDist_nonneg HQ hlenQ_nn x.1 y.1)
  choose ΓC hFC μC assignC hfixC hdistC using hcomp
  let _ : ∀ q, Fintype (ΓC q) := hFC
  let Ωtot := ∀ q : Quotient HQ.reachableSetoid, ΓC q
  let μtot : Law Ωtot := piLaw ΓC μC
  let assignTot : Ωtot → inst.V → inst.T := fun ω v =>
    let q := Quotient.mk HQ.reachableSetoid (proj v)
    assignC q (ω q) ⟨proj v, rfl⟩
  have hfixTot : ∀ ω, inst.IsIntegral (assignTot ω) := fun ω t => hfixC _ (ω _) t rfl
  have h1 := inst.optI_le_expected_edges μtot assignTot hfixTot
  have h2 : inst.edgeObj (fun u v => μtot.avg fun ω => inst.D.D (assignTot ω u) (assignTot ω v)) ≤
      inst.edgeObj (fun u v => (12 * B) * ρ.D u v) := by
    apply inst.edgeObj_mono
    intro u v huv
    let qu := Quotient.mk HQ.reachableSetoid (proj u)
    let qv := Quotient.mk HQ.reachableSetoid (proj v)
    have hreachQ : HQ.Reachable (proj u) (proj v) :=
      (simplifyGraph_dist inst.G (fun a b => ρ.pos a b) u v).1.mp huv.reachable
    have hqeq : qu = qv := Quotient.sound hreachQ
    have hmarg : μtot.avg (fun ω => inst.D.D (assignTot ω u) (assignTot ω v)) =
        (μC qu).avg (fun γ => inst.D.D (assignC qu γ ⟨proj u, rfl⟩) (assignC qu γ ⟨proj v, hqeq.symm⟩)) := by
      have hfun : (fun ω : Ωtot => inst.D.D (assignTot ω u) (assignTot ω v)) =
          fun ω : Ωtot => (fun γ => inst.D.D (assignC qu γ ⟨proj u, rfl⟩)
            (assignC qu γ ⟨proj v, hqeq.symm⟩)) (ω qu) := by
        funext ω
        dsimp only [assignTot]
        have hcast_v : ∀ {q₁ q₂ : Quotient HQ.reachableSetoid} (h : q₁ = q₂)
            (hq2 : Quotient.mk HQ.reachableSetoid (proj v) = q₂),
            assignC q₂ (ω q₂) ⟨proj v, hq2⟩ = assignC q₁ (ω q₁) ⟨proj v, hq2.trans h.symm⟩ := fun h hq2 => by
          subst h; rfl
        rw [hcast_v hqeq rfl]
      rw [hfun]
      exact piLaw_marginal ΓC μC qu (fun γ => inst.D.D (assignC qu γ ⟨proj u, rfl⟩)
        (assignC qu γ ⟨proj v, hqeq.symm⟩))
    rw [hmarg]
    have hd1 := hdistC qu ⟨proj u, rfl⟩ ⟨proj v, hqeq.symm⟩
    have hd2 : graphDist HQ lenQ (proj u) (proj v) = graphDist inst.G ρ.D u v :=
      (simplifyGraph_dist inst.G (fun a b => ρ.pos a b) u v).2 huv.reachable
    have hd3 : graphDist inst.G ρ.D u v ≤ ρ.D u v := graphDist_adj_le inst.G (fun a b => ρ.pos a b) huv
    rw [hd2] at hd1
    exact hd1.trans (mul_le_mul_of_nonneg_left hd3 (by positivity))
  have h3 : inst.edgeObj (fun u v => (12 * B) * ρ.D u v) = (12 * B) * inst.metricCost ρ := by
    simp only [ZeroExtInstance.metricCost, ZeroExtInstance.edgeObj]
    have : ∀ u v, inst.w u v * (12 * B * ρ.D u v) = 12 * B * (inst.w u v * ρ.D u v) := fun _ _ => by ring
    simp_rw [this, ← mul_sum]; ring
  have h12B : 12 * B ≤ 56000000 * F (ℓ : ℝ) := by dsimp [B]; linarith
  have hcost0 : 0 ≤ inst.metricCost ρ := inst.edgeObj_nonneg fun u v => ρ.pos u v
  nlinarith

set_option maxHeartbeats 400000 in
/-- **Theorem 3.1 (`thm:paths`, Host Case)**:
If each connected component of the simplified host graph `(host.H, host.len)` admits at most `ℓ`
geodesics whose deletion leaves a planar graph, then `I ≤ 56000000 * F(ℓ) * cost(ρ)`. -/
theorem thm_paths_host (inst : ZeroExtInstance) (ρ : Distance inst.V) (hρ : inst.IsMetric ρ)
    (host : inst.HostGraph) (ℓ : ℕ)
    (hgeod : ∀ q : Quotient (simplifyGraph host.H host.len).reachableSetoid,
      let C : Set (SimplifyVert host.H host.len) :=
        { a | Quotient.mk (simplifyGraph host.H host.len).reachableSetoid a = q }
      ∃ S : Finset C,
        IsGeodesicUnion ((simplifyGraph host.H host.len).induce C)
          (fun a b => simplifyLen host.H host.len a.1 b.1) ℓ S ∧
        IsPlanar (((simplifyGraph host.H host.len).induce C).induce { a : C | a ∉ S })) :
    inst.optI ≤ 56000000 * F (ℓ : ℝ) * inst.metricCost ρ := by
  let HQ := simplifyGraph host.H host.len
  let lenQ := simplifyLen host.H host.len
  let proj := simplifyProj host.H host.len
  have hlenQ_nn : ∀ a b, 0 ≤ lenQ a b := simplifyLen_nonneg host.H host.len_nonneg
  have hlenQ_symm : ∀ a b, lenQ a b = lenQ b a := simplifyLen_symm host.H host.len_symm
  have hlenQ_pos : ∀ a b, HQ.Adj a b → 0 < lenQ a b :=
    fun _ _ h => simplifyLen_pos_of_adj host.H host.len_nonneg host.len_symm h
  -- Keep the single connected component `C` of `HQ` containing ALL marks `proj (host.mark t)`!
  let t₀ : inst.T := Classical.arbitrary inst.T
  let q₀ : Quotient HQ.reachableSetoid := Quotient.mk HQ.reachableSetoid (proj (host.mark t₀))
  let C : Set (SimplifyVert host.H host.len) := { a | Quotient.mk HQ.reachableSetoid a = q₀ }
  have hmark_in_C : ∀ t : inst.T, proj (host.mark t) ∈ C := fun t =>
    Quotient.sound ((simplifyGraph_dist host.H host.len_nonneg (host.mark t) (host.mark t₀)).1.mp
      (host.reachable t t₀))
  obtain ⟨hC_conn, hC_dist⟩ := component_connected_and_dist HQ hlenQ_nn q₀
  let HC := HQ.induce C
  let lenC : C → C → ℝ := fun a b => lenQ a.1 b.1
  let markC : inst.T → C := fun t => ⟨proj (host.mark t), hmark_in_C t⟩
  have hagree : ∀ x y : inst.T, ρ.D (inst.ι x) (inst.ι y) = graphDist HC lenC (markC x) (markC y) := by
    intro x y
    rw [hC_dist, (simplifyGraph_dist host.H host.len_nonneg _ _).2 (host.reachable x y),
      host.realizes x y, hρ x y]
  obtain ⟨S, hS_geod, hS_plan⟩ := hgeod q₀
  let B : ℝ := 4608331 * F (ℓ : ℝ)
  have hF1 : 1 ≤ F (ℓ : ℝ) := F_ge_one (by positivity)
  have hB1 : 1 ≤ B := by dsimp only [B]; linarith
  have hband : ∀ (A : ℝ), 0 < A → ∀ (Band : Finset inst.V),
      (∀ v ∈ Band, A ≤ height ρ inst.ι v ∧ height ρ inst.ι v < 2 * A) →
      ∃ (Ω : Type) (_ : Fintype Ω) (μ : Law Ω) (R : Ω → inst.V → inst.T),
        (∀ v ∈ Band, μ.avg (fun ω => ρ.D v (inst.ι (R ω v))) ≤ B * A) ∧
        (∀ v ∈ Band, ∀ w ∈ Band, ρ.D v w < A →
          μ.avg (fun ω => inst.D.D (R ω v) (R ω w)) ≤ B * ρ.D v w) := by
    intro A hA Band hBand
    by_cases hSne : S.Nonempty
    · let dS (x : C) : ℝ := S.inf' hSne fun s => graphDist HC lenC x s
      let z (v : inst.V) : ℝ := univ.inf' univ_nonempty fun t : inst.T => ρ.D v (inst.ι t) + dS (markC t)
      have hzlip : ρ.Lip z := by
        intro u v; rw [abs_le]; constructor
        · obtain ⟨t, _, htu⟩ := exists_mem_eq_inf' (univ_nonempty : (univ : Finset inst.T).Nonempty)
            fun t => ρ.D u (inst.ι t) + dS (markC t)
          have hv_le : z v ≤ ρ.D v (inst.ι t) + dS (markC t) := Finset.inf'_le _ (mem_univ t)
          have htri := ρ.tri v u (inst.ι t); rw [ρ.symm v u] at htri
          change -(ρ.D u v) ≤ z u - z v; linarith
        · obtain ⟨t, _, htv⟩ := exists_mem_eq_inf' (univ_nonempty : (univ : Finset inst.T).Nonempty)
            fun t => ρ.D v (inst.ι t) + dS (markC t)
          have hu_le : z u ≤ ρ.D u (inst.ι t) + dS (markC t) := Finset.inf'_le _ (mem_univ t)
          have htri := ρ.tri u v (inst.ι t)
          change z u - z v ≤ ρ.D u v; linarith
      let Near := Band.filter fun v => z v ≤ 21 * A
      let Far := Band.filter fun v => 20 * A < z v
      obtain ⟨ΩN, hFN, μN, RN, hmovN, hpairN⟩ :=
        band_near_choice ρ inst.D inst.ι HC hC_conn lenC (fun a b => hlenQ_nn a.1 b.1)
          (fun a b => hlenQ_symm a.1 b.1) markC (fun x y => (hρ x y).ge) hagree hS_geod hA Near
          (fun v hv => (hBand v (mem_filter.mp hv).1).2)
          (fun v hv => by
            obtain ⟨_, hzv⟩ := mem_filter.mp hv
            obtain ⟨t, _, htv⟩ := exists_mem_eq_inf' (univ_nonempty : (univ : Finset inst.T).Nonempty)
              fun t => ρ.D v (inst.ι t) + dS (markC t)
            obtain ⟨s, hsS, hts⟩ := exists_mem_eq_inf' hSne fun s => graphDist HC lenC (markC t) s
            have h1 : 0 ≤ ρ.D v (inst.ι t) := ρ.pos _ _
            have h2 : 0 ≤ graphDist HC lenC (markC t) s := graphDist_nonneg HC (fun a b => hlenQ_nn a.1 b.1) _ _
            exact ⟨s, hsS, t, by linarith, by linarith⟩)
      obtain ⟨ΩF, hFF, μF, RF, hmovF, hpairF⟩ :=
        band_far_host ρ inst.D inst.ι HC hC_conn lenC (fun a b h => hlenQ_pos a.1 b.1 h)
          (fun a b => hlenQ_nn a.1 b.1) (fun a b => hlenQ_symm a.1 b.1) markC
          (fun x y => (hρ x y).ge) hagree S (hasEulerGenus_fintype_congr hS_plan) hA Far
          (fun v hv => (hBand v (mem_filter.mp hv).1).2)
          (fun v hv t ht s hs => by
            obtain ⟨hvB, hzv⟩ := mem_filter.mp hv
            have hle_z : z v ≤ ρ.D v (inst.ι t) + dS (markC t) := Finset.inf'_le _ (mem_univ t)
            have hle_dS : dS (markC t) ≤ graphDist HC lenC (markC t) s := Finset.inf'_le _ hs
            have hht_v : ρ.D v (inst.ι t) < 2 * A := ht.trans_lt (hBand v hvB).2
            linarith)
      let BN : ℝ := 276 * F (ℓ : ℝ)
      let BF : ℝ := 2304027 * F (ℓ : ℝ)
      obtain ⟨Ω, hF, μ, R, hmov, hpair⟩ :=
        band_combine_near_far ρ inst.D inst.ι (fun x y => (hρ x y).ge) (BN := BN) (BF := BF) hA
          (by dsimp [BN]; linarith) (by dsimp [BF]; linarith)
          Band z hzlip ΩN μN RN
          (fun v hv hzv => hmovN v (mem_filter.mpr ⟨hv, hzv⟩))
          (fun v hv w hw hzv hzw hlt => hpairN v (mem_filter.mpr ⟨hv, hzv⟩) w (mem_filter.mpr ⟨hw, hzw⟩) hlt)
          ΩF μF RF
          (fun v hv hzv => (μF.mono fun ω => hmovF ω v (mem_filter.mpr ⟨hv, hzv⟩)).trans
            (by rw [μF.const]; dsimp [BF]; nlinarith))
          (fun v hv w hw hzv hzw hlt =>
            (hpairF v (mem_filter.mpr ⟨hv, hzv⟩) w (mem_filter.mpr ⟨hw, hzw⟩) hlt).trans
              (by dsimp [BF]; nlinarith [ρ.pos v w]))
      have hcoef : max BN BF + BN + BF + 1 ≤ B := by
        have hmax : max BN BF = BF := max_eq_right (by dsimp [BN, BF]; linarith)
        rw [hmax]; dsimp [BN, BF, B]; linarith
      refine ⟨Ω, hF, μ, R, fun v hv => (hmov v hv).trans (mul_le_mul_of_nonneg_right hcoef hA.le),
        fun v hv w hw hlt => (hpair v hv w hw hlt).trans (mul_le_mul_of_nonneg_right hcoef (ρ.pos v w))⟩
    · have hS0 : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp hSne
      obtain ⟨ΩF, hFF, μF, RF, hmovF, hpairF⟩ :=
        band_far_host ρ inst.D inst.ι HC hC_conn lenC (fun a b h => hlenQ_pos a.1 b.1 h)
          (fun a b => hlenQ_nn a.1 b.1) (fun a b => hlenQ_symm a.1 b.1) markC
          (fun x y => (hρ x y).ge) hagree S (hasEulerGenus_fintype_congr hS_plan) hA Band
          (fun v hv => (hBand v hv).2)
          (fun _ _ _ _ s hs => (notMem_empty s (hS0 ▸ hs)).elim)
      refine ⟨ΩF, hFF, μF, RF,
        fun v hv => (μF.mono fun ω => hmovF ω v hv).trans (by rw [μF.const]; dsimp [B]; nlinarith),
        fun v hv w hw hlt => (hpairF v hv w hw hlt).trans (by dsimp [B]; nlinarith [ρ.pos v w])⟩
  obtain ⟨Γ, hFΓ, μΓ, assign, hfix, hdist⟩ :=
    round_from_band_rules ρ inst.D inst.ι (fun x y => (hρ x y).ge) inst.D_pos B hB1 hband
  have h1 := inst.optI_le_expected_edges μΓ assign hfix
  have h2 : inst.edgeObj (fun u v => μΓ.avg fun γ => inst.D.D (assign γ u) (assign γ v)) ≤
      inst.edgeObj (fun u v => (12 * B) * ρ.D u v) :=
    inst.edgeObj_mono fun u v _ => hdist u v
  have h3 : inst.edgeObj (fun u v => (12 * B) * ρ.D u v) = (12 * B) * inst.metricCost ρ := by
    simp only [ZeroExtInstance.metricCost, ZeroExtInstance.edgeObj]
    have : ∀ u v, inst.w u v * (12 * B * ρ.D u v) = 12 * B * (inst.w u v * ρ.D u v) := fun _ _ => by ring
    simp_rw [this, ← mul_sum]; ring
  have h12B : 12 * B ≤ 56000000 * F (ℓ : ℝ) := by dsimp [B]; linarith
  have hcost0 : 0 ≤ inst.metricCost ρ := inst.edgeObj_nonneg fun u v => ρ.pos u v
  nlinarith

/-- Helper: `F (2 * g) ≤ 2 * F g` for `g : ℕ`. -/
theorem F_two_mul_le (g : ℕ) : F ((2 * g : ℕ) : ℝ) ≤ 2 * F (g : ℝ) := by
  have h1 := F_mul_le (c := 2) (x := (g : ℝ)) (by norm_num) (by positivity)
  have hlog : Real.logb 2 2 = 1 := Real.logb_self_eq_one (by norm_num)
  rw [hlog] at h1
  push_cast; linarith

/-- Fintype-instance congruence for `HasPlanarizingSet`. -/
theorem hasPlanarizingSet_fintype_congr {V : Type} {f₁ f₂ : Fintype V} {G : SimpleGraph V} {p : ℕ}
    (h : @HasPlanarizingSet V f₁ G p) : @HasPlanarizingSet V f₂ G p := by
  obtain rfl : f₁ = f₂ := Subsingleton.elim _ _
  exact h

/-- **Section 4 Upper Bounds**:
Input genus `g`, input planarizing set `p`, host genus `g`, or host planarizing set `p` each
imply `inst.optI ≤ 112000000 * F (budget) * inst.optP`! -/
theorem upper_bound_input_genus (inst : ZeroExtInstance) {g : ℕ} (hg : HasEulerGenus inst.G g) :
    inst.optI ≤ 112000000 * F (g : ℝ) * inst.optP := by
  have hC : 0 < 112000000 * F (g : ℝ) := by linarith [F_pos (show (0 : ℝ) ≤ (g : ℝ) by positivity)]
  rw [← div_le_iff₀' hC]
  apply le_csInf inst.optP_nonempty
  rintro _ ⟨ρ, hρ, rfl⟩
  rw [div_le_iff₀' hC]
  have hHQ_g : HasEulerGenus (simplifyGraph inst.G ρ.D) g :=
    hasEulerGenus_of_minor (simplifyGraph_isMinor inst.G ρ.D) hg
  have h1 := thm_paths_input inst ρ hρ (2 * g) fun q => by
    let C : Set (SimplifyVert inst.G ρ.D) := { a | Quotient.mk (simplifyGraph inst.G ρ.D).reachableSetoid a = q }
    have hC_g : HasEulerGenus ((simplifyGraph inst.G ρ.D).induce C) g :=
      hasEulerGenus_fintype_congr (hasEulerGenus_induce C hHQ_g)
    have hC_conn := (component_connected_and_dist (simplifyGraph inst.G ρ.D)
      (simplifyLen_nonneg inst.G (fun u v => ρ.pos u v)) q).1
    obtain ⟨S, hSg, hSp⟩ := lem_surface ((simplifyGraph inst.G ρ.D).induce C) hC_conn
      (fun a b => simplifyLen inst.G ρ.D a.1 b.1)
      (fun a b h => simplifyLen_pos_of_adj inst.G (fun u v => ρ.pos u v) (fun u v => ρ.symm u v) h)
      (fun a b => simplifyLen_nonneg inst.G (fun u v => ρ.pos u v) a.1 b.1)
      (fun a b => simplifyLen_symm inst.G (fun u v => ρ.symm u v) a.1 b.1) hC_g
    exact ⟨S, hSg, hasEulerGenus_fintype_congr hSp⟩
  have hF2 := F_two_mul_le g
  have hcost0 : 0 ≤ inst.metricCost ρ := inst.edgeObj_nonneg fun u v => ρ.pos u v
  nlinarith

theorem upper_bound_input_deletion (inst : ZeroExtInstance) {p : ℕ} (hp : HasPlanarizingSet inst.G p) :
    inst.optI ≤ 112000000 * F (p : ℝ) * inst.optP := by
  have hC : 0 < 112000000 * F (p : ℝ) := by linarith [F_pos (show (0 : ℝ) ≤ (p : ℝ) by positivity)]
  rw [← div_le_iff₀' hC]
  apply le_csInf inst.optP_nonempty
  rintro _ ⟨ρ, hρ, rfl⟩
  rw [div_le_iff₀' hC]
  have hHQ_p : HasPlanarizingSet (simplifyGraph inst.G ρ.D) p :=
    hasPlanarizingSet_of_minor (simplifyGraph_isMinor inst.G ρ.D) hp
  have h1 := thm_paths_input inst ρ hρ p fun q => by
    let C : Set (SimplifyVert inst.G ρ.D) := { a | Quotient.mk (simplifyGraph inst.G ρ.D).reachableSetoid a = q }
    have hC_p : HasPlanarizingSet ((simplifyGraph inst.G ρ.D).induce C) p :=
      hasPlanarizingSet_fintype_congr (hasPlanarizingSet_induce C hHQ_p)
    rcases hC_p with ⟨S, hSc, hSp⟩
    refine ⟨S, ?_, hasEulerGenus_fintype_congr hSp⟩
    obtain ⟨m, hm, u, v, paths, hpg, hiff⟩ :=
      isGeodesicUnion_of_finset ((simplifyGraph inst.G ρ.D).induce C)
        (fun a b => simplifyLen_nonneg inst.G (fun x y => ρ.pos x y) a.1 b.1) S
    exact ⟨m, hm.trans hSc, u, v, paths, hpg, hiff⟩
  have hF0 : 0 ≤ F (p : ℝ) := (F_pos (by positivity)).le
  have hcost0 : 0 ≤ inst.metricCost ρ := inst.edgeObj_nonneg fun u v => ρ.pos u v
  nlinarith

theorem upper_bound_host_genus (inst : ZeroExtInstance) (host : inst.HostGraph) {g : ℕ}
    (hg : HasEulerGenus host.H g) :
    inst.optI ≤ 112000000 * F (g : ℝ) * inst.optP := by
  have hC : 0 < 112000000 * F (g : ℝ) := by linarith [F_pos (show (0 : ℝ) ≤ (g : ℝ) by positivity)]
  rw [← div_le_iff₀' hC]
  apply le_csInf inst.optP_nonempty
  rintro _ ⟨ρ, hρ, rfl⟩
  rw [div_le_iff₀' hC]
  have hHQ_g : HasEulerGenus (simplifyGraph host.H host.len) g :=
    hasEulerGenus_of_minor (simplifyGraph_isMinor host.H host.len) hg
  have h1 := thm_paths_host inst ρ hρ host (2 * g) fun q => by
    let C : Set (SimplifyVert host.H host.len) := { a | Quotient.mk (simplifyGraph host.H host.len).reachableSetoid a = q }
    have hC_g : HasEulerGenus ((simplifyGraph host.H host.len).induce C) g :=
      hasEulerGenus_fintype_congr (hasEulerGenus_induce C hHQ_g)
    have hC_conn := (component_connected_and_dist (simplifyGraph host.H host.len)
      (simplifyLen_nonneg host.H host.len_nonneg) q).1
    obtain ⟨S, hSg, hSp⟩ := lem_surface ((simplifyGraph host.H host.len).induce C) hC_conn
      (fun a b => simplifyLen host.H host.len a.1 b.1)
      (fun a b h => simplifyLen_pos_of_adj host.H host.len_nonneg host.len_symm h)
      (fun a b => simplifyLen_nonneg host.H host.len_nonneg a.1 b.1)
      (fun a b => simplifyLen_symm host.H host.len_symm a.1 b.1) hC_g
    exact ⟨S, hSg, hasEulerGenus_fintype_congr hSp⟩
  have hF2 := F_two_mul_le g
  have hcost0 : 0 ≤ inst.metricCost ρ := inst.edgeObj_nonneg fun u v => ρ.pos u v
  nlinarith

theorem upper_bound_host_deletion (inst : ZeroExtInstance) (host : inst.HostGraph) {p : ℕ}
    (hp : HasPlanarizingSet host.H p) :
    inst.optI ≤ 112000000 * F (p : ℝ) * inst.optP := by
  have hC : 0 < 112000000 * F (p : ℝ) := by linarith [F_pos (show (0 : ℝ) ≤ (p : ℝ) by positivity)]
  rw [← div_le_iff₀' hC]
  apply le_csInf inst.optP_nonempty
  rintro _ ⟨ρ, hρ, rfl⟩
  rw [div_le_iff₀' hC]
  have hHQ_p : HasPlanarizingSet (simplifyGraph host.H host.len) p :=
    hasPlanarizingSet_of_minor (simplifyGraph_isMinor host.H host.len) hp
  have h1 := thm_paths_host inst ρ hρ host p fun q => by
    let C : Set (SimplifyVert host.H host.len) := { a | Quotient.mk (simplifyGraph host.H host.len).reachableSetoid a = q }
    have hC_p : HasPlanarizingSet ((simplifyGraph host.H host.len).induce C) p :=
      hasPlanarizingSet_fintype_congr (hasPlanarizingSet_induce C hHQ_p)
    rcases hC_p with ⟨S, hSc, hSp⟩
    refine ⟨S, ?_, hasEulerGenus_fintype_congr hSp⟩
    obtain ⟨m, hm, u, v, paths, hpg, hiff⟩ :=
      isGeodesicUnion_of_finset ((simplifyGraph host.H host.len).induce C)
        (fun a b => simplifyLen_nonneg host.H host.len_nonneg a.1 b.1) S
    exact ⟨m, hm.trans hSc, u, v, paths, hpg, hiff⟩
  have hF0 : 0 ≤ F (p : ℝ) := (F_pos (by positivity)).le
  have hcost0 : 0 ≤ inst.metricCost ρ := inst.edgeObj_nonneg fun u v => ρ.pos u v
  nlinarith

end CombineAndMainUpper

end ZeroExt
