module
public import ZeroExt.UniformLift
public import ZeroExt.LP
public import Mathlib.Data.Nat.Log

@[expose] public section
noncomputable section
namespace ZeroExt
open Finset
open scoped Classical

/-! ### Section 6.1: Exact Constants (`eq:constants`) and Recursive Sparse-Expander Lifts -/

/-- Exact integer/real constants from Equation `(eq:constants)` and Section 6. -/
def dConst : ℕ := 100
def deltaConst : ℕ := 200
def CConst : ℕ := 4096
def HConst : ℕ := 1000
def KConst : ℕ := 2 * CConst + 32768
def MConst : ℕ := 4 * HConst + 10
def aInvConst : ℕ := 10000 * dConst * KConst
def aConst : ℝ := (1 : ℝ) / (aInvConst : ℝ)
def qConst : ℕ := 100 * (MConst + 3) * aInvConst
def BstarConst : ℝ := aConst / (1000000 * (dConst : ℝ) * (qConst : ℝ) * (KConst : ℝ))

theorem KConst_eq : KConst = 40960 := by decide
theorem MConst_eq : MConst = 4010 := by decide
theorem aInvConst_eq : aInvConst = 40960000000 := by decide
theorem qConst_eq : qConst = 16437248000000000 := by decide
theorem qConst_ge_four : 4 ≤ qConst := by decide
theorem aConst_pos : 0 < aConst := by unfold aConst aInvConst dConst KConst CConst; positivity
theorem BstarConst_pos : 0 < BstarConst := by
  unfold BstarConst aConst; rw [KConst_eq, aInvConst_eq, qConst_eq]; unfold dConst; norm_num

/-- Triangle inequality for unweighted shortest-path distance in a connected graph. -/
theorem simpleGraph_dist_triangle {V : Type} {G : SimpleGraph V} (hconn : G.Connected)
    (u v w : V) : G.dist u w ≤ G.dist u v + G.dist v w := by
  obtain ⟨p1, hp1⟩ := (hconn.preconnected u v).exists_walk_length_eq_dist
  obtain ⟨p2, hp2⟩ := (hconn.preconnected v w).exists_walk_length_eq_dist
  exact (G.dist_le (p1.append p2)).trans_eq (by rw [SimpleGraph.Walk.length_append, hp1, hp2])

/-- Hierarchy height `t = 1 + ⌈log_q L⌉` and scale `s_i = q^{i-1} L` (`1 ≤ i ≤ t`). -/
def heightOfL (L : ℕ) : ℕ := 1 + Nat.clog qConst L

def scaleOf (L i : ℕ) : ℝ := ((qConst ^ (i - 1) * L : ℕ) : ℝ)

/-- Envelope `U(L) = 2 n [n (1 + q d)]^t` with `n = 2^L` (Section 8.5). -/
def envelopeU (L : ℕ) : ℕ :=
  2 * (2 ^ L) * ((2 ^ L) * (1 + qConst * dConst)) ^ (heightOfL L)

theorem q_pow_height_ge (L : ℕ) (_hL : 1 ≤ L) : L ≤ qConst ^ (heightOfL L - 1) := by
  have h1 : heightOfL L - 1 = Nat.clog qConst L := by unfold heightOfL; omega
  rw [h1]
  exact Nat.le_pow_clog (by decide : 1 < qConst) L

/-! ### Expanding Bundle Connectivity and Diameter (`≤ H L - 2`) -/

/-- `(101 / 100) ^ 100 ≥ 2` (Bernoulli's inequality: `(1 + 1/100)^100 ≥ 1 + 100*(1/100) = 2`). -/
theorem expand_ratio_pow_ge_two : (2 : ℝ) ≤ (101 / 100 : ℝ) ^ 100 := by
  calc (2 : ℝ) = 1 + (100 : ℕ) * (1 / 100 : ℝ) := by norm_num
    _ ≤ (1 + (1 / 100 : ℝ)) ^ 100 := one_add_mul_le_pow (by norm_num) 100
    _ = (101 / 100 : ℝ) ^ 100 := by norm_num

/-- Unweighted radius-`r` graph ball defined recursively (top-level `def` to avoid eager `let`-unfolding). -/
def graphBall {X : Type} [Fintype X] (G : SimpleGraph X) (u : X) : ℕ → Finset X
  | 0 => {u}
  | r + 1 =>
    let S := graphBall G u r
    S ∪ univ.filter fun v => ∃ x ∈ S, G.Adj x v

/-- A 100-regular bipartite graph on `F ⊕ F` (`|F| = 2^L`, `L ≥ 5000`) with edge expansion
`cutSize ≥ |X| + |Y|` for all `|X| + |Y| ≤ 2^L` is connected and has diameter at most `H L - 2`. -/
theorem bundle_connected_and_diam {F : Type} [Fintype F]
    (L : ℕ) (hL : 5000 ≤ L) (hF : Fintype.card F = 2 ^ L)
    (matchings : Fin 100 → Equiv.Perm F)
    (hexp : ∀ X Y : Finset F, X.card + Y.card ≤ Fintype.card F →
      X.card + Y.card ≤
        ∑ b : Fin 100, ∑ x : F, if (x ∈ X ↔ matchings b x ∈ Y) then (0 : ℕ) else 1) :
    let GB : SimpleGraph (Bool × F) :=
      { Adj := fun u v =>
          (u.1 = false ∧ v.1 = true ∧ ∃ b : Fin 100, matchings b u.2 = v.2) ∨
          (u.1 = true ∧ v.1 = false ∧ ∃ b : Fin 100, matchings b v.2 = u.2)
        symm := ⟨fun _ _ h => by
          rcases h with ⟨h1, h2, b, h3⟩ | ⟨h1, h2, b, h3⟩
          · exact Or.inr ⟨h2, h1, b, h3⟩
          · exact Or.inl ⟨h2, h1, b, h3⟩⟩
        loopless := ⟨fun _ h => by rcases h with ⟨h1, h2, _⟩ | ⟨h1, h2, _⟩ <;> rw [h1] at h2 <;> cases h2⟩ }
    GB.Connected ∧ ∀ u v : Bool × F, GB.dist u v ≤ HConst * L - 2 := by
  intro GB
  let n := Fintype.card F
  have hn_pos : 0 < n := by rw [show n = 2 ^ L from hF]; positivity
  let stepSet (S : Finset (Bool × F)) : Finset (Bool × F) :=
    S ∪ univ.filter fun v => ∃ u ∈ S, GB.Adj u v
  have hball_succ : ∀ u r, graphBall GB u (r + 1) = stepSet (graphBall GB u r) := fun u r => by
    ext v; simp [graphBall, stepSet]
  have hball_reach : ∀ u r v, v ∈ graphBall GB u r → ∃ w : GB.Walk u v, w.length ≤ r := by
    intro u r
    induction r with
    | zero =>
      intro v hv
      have : v = u := mem_singleton.mp hv
      subst this; exact ⟨SimpleGraph.Walk.nil, le_rfl⟩
    | succ r ih =>
      intro v hv
      rw [hball_succ] at hv
      rcases mem_union.mp hv with hv' | hv'
      · obtain ⟨w, hw⟩ := ih v hv'
        exact ⟨w, hw.trans (Nat.le_succ r)⟩
      · obtain ⟨x, hx, hxv⟩ := (mem_filter.mp hv').2
        obtain ⟨w, hw⟩ := ih x hx
        exact ⟨w.concat hxv, by rw [SimpleGraph.Walk.length_concat]; omega⟩
  -- Each step grows `|S|` by at least `|S| / 100` whenever `|S| ≤ n`!
  have hstep_grow : ∀ S : Finset (Bool × F), S.card ≤ n →
      (101 : ℝ) / 100 * (S.card : ℝ) ≤ ((stepSet S).card : ℝ) := by
    intro S hSle
    let X : Finset F := univ.filter fun x => (false, x) ∈ S
    let Y : Finset F := univ.filter fun y => (true, y) ∈ S
    have hS_card : S.card = X.card + Y.card := by
      have hpart : S = X.image (fun x => (false, x)) ∪ Y.image (fun y => (true, y)) := by
        ext ⟨b, x⟩; cases b <;> simp [X, Y]
      have hdisj : Disjoint (X.image (fun x => (false, x))) (Y.image (fun y => (true, y))) := by
        rw [Finset.disjoint_left]; intro p h1 h2
        rcases mem_image.mp h1 with ⟨_, _, rfl⟩
        rcases mem_image.mp h2 with ⟨_, _, h⟩; cases h
      rw [hpart, card_union_of_disjoint hdisj,
        card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2),
        card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2)]
    have hcut := hexp X Y (hS_card ▸ hSle)
    -- Every cut edge `(b, x)` connects one endpoint in `S` to an endpoint in `stepSet S \ S`,
    -- and each vertex in `stepSet S \ S` is incident to at most 100 cut edges!
    let Nnew : Finset (Bool × F) := stepSet S \ S
    have hnew_card : (stepSet S).card = S.card + Nnew.card := by
      have hsub : S ⊆ stepSet S := subset_union_left
      dsimp only [Nnew]; rw [card_sdiff, inter_eq_left.mpr hsub]
      have := card_le_card hsub; omega
    -- Count boundary edges `(b, x)` with `¬ (x ∈ X ↔ matchings b x ∈ Y)` by mapping to their outside endpoint!
    let cutEdges : Finset (Fin 100 × F) :=
      univ.filter fun bx => ¬ (bx.2 ∈ X ↔ matchings bx.1 bx.2 ∈ Y)
    have hcut_eq : cutEdges.card =
        ∑ b : Fin 100, ∑ x : F, if (x ∈ X ↔ matchings b x ∈ Y) then (0 : ℕ) else 1 := by
      rw [card_eq_sum_ones, Finset.sum_filter, Fintype.sum_prod_type]
      apply sum_congr rfl; intro b _
      apply sum_congr rfl; intro x _
      by_cases h : x ∈ X ↔ matchings b x ∈ Y <;> simp [h]
    let outEnd (bx : Fin 100 × F) : Bool × F :=
      if bx.2 ∈ X then (true, matchings bx.1 bx.2) else (false, bx.2)
    have hout_mem : ∀ bx ∈ cutEdges, outEnd bx ∈ Nnew := by
      intro ⟨b, x⟩ hbx
      have hnot := (mem_filter.mp hbx).2
      by_cases hx : x ∈ X
      · have hy : matchings b x ∉ Y := fun hy => hnot (iff_of_true hx hy)
        have hS1 : (false, x) ∈ S := (mem_filter.mp hx).2
        have hS2 : (true, matchings b x) ∉ S := fun h => hy (mem_filter.mpr ⟨mem_univ _, h⟩)
        dsimp only [outEnd]; simp only [hx, ite_true]
        refine mem_sdiff.mpr ⟨mem_union_right _ (mem_filter.mpr ⟨mem_univ _, (false, x), hS1,
          Or.inl ⟨rfl, rfl, b, rfl⟩⟩), hS2⟩
      · have hy : matchings b x ∈ Y := by
          by_contra hny; exact hnot (iff_of_false hx hny)
        have hS1 : (true, matchings b x) ∈ S := (mem_filter.mp hy).2
        have hS2 : (false, x) ∉ S := fun h => hx (mem_filter.mpr ⟨mem_univ _, h⟩)
        dsimp only [outEnd]; simp only [hx, ite_false]
        refine mem_sdiff.mpr ⟨mem_union_right _ (mem_filter.mpr ⟨mem_univ _, (true, matchings b x), hS1,
          Or.inr ⟨rfl, rfl, b, rfl⟩⟩), hS2⟩
    have hfiber_le : ∀ v ∈ Nnew, (cutEdges.filter fun bx => outEnd bx = v).card ≤ 100 := by
      intro ⟨side, z⟩ _
      have hinj : (cutEdges.filter fun bx => outEnd bx = (side, z)).card ≤ (univ : Finset (Fin 100)).card := by
        apply Finset.card_le_card_of_injOn Prod.fst
        · intro _ _; exact mem_univ _
        · intro ⟨b₁, x₁⟩ h1 ⟨b₂, x₂⟩ h2 hb
          rw [Finset.mem_coe] at h1 h2
          dsimp only at hb; subst hb
          have he1 := (mem_filter.mp h1).2
          have he2 := (mem_filter.mp h2).2
          dsimp only [outEnd] at he1 he2
          cases side
          · have hx1 : x₁ ∉ X := fun hx => by simp [hx] at he1
            have hx2 : x₂ ∉ X := fun hx => by simp [hx] at he2
            simp only [hx1, hx2, ite_false] at he1 he2
            exact Prod.ext rfl ((Prod.mk.inj he1).2.trans (Prod.mk.inj he2).2.symm)
          · have hx1 : x₁ ∈ X := by by_contra h; simp [h] at he1
            have hx2 : x₂ ∈ X := by by_contra h; simp [h] at he2
            simp only [hx1, hx2, ite_true] at he1 he2
            exact Prod.ext rfl ((matchings b₁).injective ((Prod.mk.inj he1).2.trans (Prod.mk.inj he2).2.symm))
      simpa using hinj
    have hcut_le : cutEdges.card ≤ 100 * Nnew.card := by
      have hfib := Finset.card_eq_sum_card_fiberwise (f := outEnd) (s := cutEdges) (t := Nnew) hout_mem
      rw [hfib]
      calc ∑ v ∈ Nnew, (cutEdges.filter fun bx => outEnd bx = v).card
          ≤ ∑ _v ∈ Nnew, 100 := sum_le_sum hfiber_le
        _ = 100 * Nnew.card := by simp [mul_comm]
    have hnat : S.card ≤ 100 * Nnew.card := by rw [hS_card]; omega
    have hR : (S.card : ℝ) ≤ 100 * (Nnew.card : ℝ) := by exact_mod_cast hnat
    have hnewR : ((stepSet S).card : ℝ) = (S.card : ℝ) + (Nnew.card : ℝ) := by exact_mod_cast hnew_card
    linarith
  -- After `R = 100 * (L + 1)` steps, EVERY ball `graphBall GB u R` has size strictly greater than `n`!
  obtain ⟨R, hR_eq⟩ : ∃ R : ℕ, R = 100 * (L + 1) := ⟨100 * (L + 1), rfl⟩
  have hball_gt : ∀ u : Bool × F, n < (graphBall GB u R).card := by
    intro u
    by_contra! hle
    have hmono : ∀ r, (graphBall GB u r).card ≤ (graphBall GB u (r + 1)).card := fun r => by
      rw [hball_succ]; exact card_le_card subset_union_left
    have hall_le : ∀ r ≤ R, (graphBall GB u r).card ≤ n := by
      intro r hr
      have h1 : ∀ d : ℕ, (graphBall GB u r).card ≤ (graphBall GB u (r + d)).card := fun d => by
        induction d with | zero => exact le_rfl | succ d ih => exact ih.trans (hmono (r + d))
      have := h1 (R - r); rw [Nat.add_sub_cancel' hr] at this; exact this.trans hle
    have hpow : ∀ r ≤ R, (101 / 100 : ℝ) ^ r ≤ ((graphBall GB u r).card : ℝ) := by
      intro r
      induction r with
      | zero => intro _; simp [graphBall]
      | succ r ih =>
        intro hr
        have h1 := ih (by omega)
        have h2 := hstep_grow (graphBall GB u r) (hall_le r (by omega))
        calc (101 / 100 : ℝ) ^ (r + 1)
            = (101 / 100 : ℝ) * (101 / 100 : ℝ) ^ r := by ring
          _ ≤ (101 / 100 : ℝ) * ((graphBall GB u r).card : ℝ) := mul_le_mul_of_nonneg_left h1 (by positivity)
          _ ≤ ((graphBall GB u (r + 1)).card : ℝ) := by rw [hball_succ]; exact h2
    have hR_bound : (2 : ℝ) ^ (L + 1) ≤ ((graphBall GB u R).card : ℝ) := by
      calc (2 : ℝ) ^ (L + 1)
          ≤ ((101 / 100 : ℝ) ^ 100) ^ (L + 1) :=
            pow_le_pow_left₀ (by norm_num) expand_ratio_pow_ge_two (L + 1)
        _ = (101 / 100 : ℝ) ^ R := by rw [← pow_mul, hR_eq]
        _ ≤ ((graphBall GB u R).card : ℝ) := hpow R le_rfl
    have hn_eq : (n : ℝ) = (2 : ℝ) ^ L := by
      change (Fintype.card F : ℝ) = (2 : ℝ) ^ L; rw [hF]; push_cast; rfl
    have hleR : ((graphBall GB u R).card : ℝ) ≤ (2 : ℝ) ^ L := by
      rw [← hn_eq]; exact_mod_cast hle
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ L := by positivity
    have h2L : (2 : ℝ) ^ (L + 1) = 2 * (2 : ℝ) ^ L := by ring
    linarith
  -- Any two vertices `u, v` have intersecting balls of radius `R` (since `|graphBall GB u R| + |graphBall GB v R| > 2n = |Bool × F|`)!
  have hmeet : ∀ u v : Bool × F, ∃ w : GB.Walk u v, w.length ≤ 2 * R := by
    intro u v
    have hnot_disj : ¬ Disjoint (graphBall GB u R) (graphBall GB v R) := by
      intro hdisj
      have hcard := card_union_of_disjoint hdisj
      have hle_tot : (graphBall GB u R ∪ graphBall GB v R).card ≤ Fintype.card (Bool × F) := by
        rw [← card_univ]; exact card_le_card (subset_univ _)
      have htot : Fintype.card (Bool × F) = 2 * n := by simp [n]
      have hu := hball_gt u; have hv := hball_gt v
      omega
    rcases Finset.not_disjoint_iff.mp hnot_disj with ⟨z, hzu, hzv⟩
    obtain ⟨w1, hw1⟩ := hball_reach u R z hzu
    obtain ⟨w2, hw2⟩ := hball_reach v R z hzv
    exact ⟨w1.append w2.reverse, by rw [SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_reverse]; omega⟩
  have h2R : 2 * R ≤ HConst * L - 2 := by
    rw [hR_eq]; unfold HConst; omega
  have : Nonempty (Bool × F) := ⟨(false, (Fintype.card_pos_iff.mp hn_pos).some)⟩
  refine ⟨⟨fun u v => ⟨(hmeet u v).choose⟩⟩, fun u v => ?_⟩
  obtain ⟨w, hw⟩ := hmeet u v
  exact (GB.dist_le w).trans (hw.trans h2R)

/-! ### Top-Level Graph `G_t` (Single Designated Bundle Lift) -/

/-- Base multigraph for the top level `G_t`: 2 vertices (`Bool`) joined by 1 designated bundle of `100` edges. -/
def topBase : BaseGraph Bool (Fin 100) where
  src _ := false
  dst _ := true
  loopless _ := by decide
  deg_le _ := (Finset.card_le_univ _).trans (by simp)
  designated D := D = univ
  des_size D hD := by rw [hD]; simp
  des_parallel _ _ _ _ _ _ := ⟨rfl, rfl⟩
  des_disjoint _ _ h1 h2 hne := (hne (h1.trans h2.symm)).elim

/-- A lifted graph level together with all its structural invariants (Section 6.1). -/
structure LevelData (L : ℕ) where
  V : Type
  [fintypeV : Fintype V]
  G : SimpleGraph V
  conn : G.Connected
  deg_le : ∀ v : V, (univ.filter fun w => G.Adj v w).card ≤ 200
  no_iso : ∀ v : V, ∃ w : V, G.Adj v w
  card_E_le : Fintype.card G.edgeSet ≤ 100 * Fintype.card V
  -- Underlying base-lift sparsity: `V` is a product `VBase × Fin (2^L)` with fiber-cap sparsity!
  VBase : Type
  [fintypeVBase : Fintype VBase]
  proj : V → VBase
  fiber_card : ∀ b : VBase, (univ.filter fun v : V => proj v = b).card = 2 ^ L
  sparse : ∀ U : Finset V, U.Nonempty →
    (∀ b : VBase, (U.filter fun v => proj v = b).card ^ 10 ≤ (2 ^ L) ^ 9) →
    L * (univ.filter fun e : G.edgeSet => ∀ v ∈ e.1, v ∈ U).card ≤ (L + 4096) * (U.card - 1)

attribute [instance] LevelData.fintypeV LevelData.fintypeVBase

/-- Handshaking bound: any simple graph of maximum degree `≤ 200` has `≤ 100 * |V|` edges. -/
theorem card_edgeSet_le_of_deg_le {V : Type} [Fintype V] (G : SimpleGraph V)
    (hdeg : ∀ v : V, (univ.filter fun w => G.Adj v w).card ≤ 200) :
    Fintype.card G.edgeSet ≤ 100 * Fintype.card V := by
  have hdouble : 2 * Fintype.card G.edgeSet = ∑ v : V, (univ.filter fun w => G.Adj v w).card := by
    let D := { p : V × V // G.Adj p.1 p.2 }
    have hD_sum : Fintype.card D = ∑ v : V, (univ.filter fun w => G.Adj v w).card := by
      have h1 : Fintype.card D = (univ.filter fun p : V × V => G.Adj p.1 p.2).card := by
        rw [← Fintype.card_coe]
        exact Fintype.card_congr
          { toFun := fun ⟨p, hp⟩ => ⟨p, mem_filter.mpr ⟨mem_univ _, hp⟩⟩
            invFun := fun ⟨p, hp⟩ => ⟨p, (mem_filter.mp hp).2⟩
            left_inv := fun ⟨_, _⟩ => rfl
            right_inv := fun ⟨_, _⟩ => rfl }
      rw [h1]
      rw [show (univ.filter fun p : V × V => G.Adj p.1 p.2) =
          (univ : Finset V).biUnion fun v => (univ.filter fun w => G.Adj v w).image fun w => (v, w) by
        ext ⟨u, w⟩; simp]
      rw [card_biUnion]
      · apply sum_congr rfl; intro v _
        exact card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2)
      · intro v₁ _ v₂ _ hne
        change Disjoint _ _; rw [Finset.disjoint_left]
        intro ⟨a, b⟩ h1 h2
        rcases mem_image.mp h1 with ⟨_, _, h1'⟩
        rcases mem_image.mp h2 with ⟨_, _, h2'⟩
        exact hne ((Prod.mk.inj h1').1.trans (Prod.mk.inj h2').1.symm)
    have hD_edges : Fintype.card D = 2 * Fintype.card G.edgeSet := by
      have hend : ∀ e : G.edgeSet, ∃ p : V × V, e.1 = s(p.1, p.2) := fun ⟨p, _⟩ => by
        induction p using Sym2.ind with | _ a b => exact ⟨(a, b), rfl⟩
      let e0 (e : G.edgeSet) : V := (hend e).choose.1
      let e1 (e : G.edgeSet) : V := (hend e).choose.2
      have heq (e : G.edgeSet) : e.1 = s(e0 e, e1 e) := (hend e).choose_spec
      have hadj01 (e : G.edgeSet) : G.Adj (e0 e) (e1 e) := G.mem_edgeSet.mp (heq e ▸ e.2)
      have hne01 (e : G.edgeSet) : e0 e ≠ e1 e := G.ne_of_adj (hadj01 e)
      rw [← Fintype.card_bool, mul_comm, ← Fintype.card_prod]
      apply Fintype.card_congr
      refine
        { toFun := fun ⟨⟨u, v⟩, huv⟩ =>
            let e : G.edgeSet := ⟨s(u, v), huv⟩
            (e, decide (u = e1 e))
          invFun := fun ⟨e, b⟩ =>
            if b then ⟨(e1 e, e0 e), (hadj01 e).symm⟩ else ⟨(e0 e, e1 e), hadj01 e⟩
          left_inv := fun ⟨⟨u, v⟩, huv⟩ => by
            let e : G.edgeSet := ⟨s(u, v), huv⟩
            have hs : s(u, v) = s(e0 e, e1 e) := heq e
            rcases Sym2.eq_iff.mp hs with ⟨hu, hv⟩ | ⟨hu, hv⟩
            · have hne1 : u ≠ e1 e := by rw [hu]; exact hne01 e
              have hdec : decide (u = e1 e) = false := decide_eq_false hne1
              change (if decide (u = e1 e) = true then _ else _) = _
              rw [hdec]; exact Subtype.ext (Prod.ext hu.symm hv.symm)
            · have hdec : decide (u = e1 e) = true := decide_eq_true hu
              change (if decide (u = e1 e) = true then _ else _) = _
              rw [hdec]; exact Subtype.ext (Prod.ext hu.symm hv.symm)
          right_inv := fun ⟨e, b⟩ => by
            cases b
            · simp only [Bool.false_eq_true, ite_false]
              have he_eq : (⟨s(e0 e, e1 e), hadj01 e⟩ : G.edgeSet) = e := Subtype.ext (heq e).symm
              have h1 : e1 ⟨s(e0 e, e1 e), hadj01 e⟩ = e1 e := congrArg e1 he_eq
              have hdec : decide (e0 e = e1 ⟨s(e0 e, e1 e), hadj01 e⟩) = false := by
                rw [h1]; simp [hne01 e]
              exact Prod.ext he_eq hdec
            · simp only [ite_true]
              have he_eq : (⟨s(e1 e, e0 e), (hadj01 e).symm⟩ : G.edgeSet) = e :=
                Subtype.ext ((Sym2.eq_swap).trans (heq e).symm)
              have h1 : e1 ⟨s(e1 e, e0 e), (hadj01 e).symm⟩ = e1 e := congrArg e1 he_eq
              have hdec : decide (e1 e = e1 ⟨s(e1 e, e0 e), (hadj01 e).symm⟩) = true := by
                rw [h1]; simp
              exact Prod.ext he_eq hdec }
    rw [← hD_edges, hD_sum]
  have hsum_le : ∑ v : V, (univ.filter fun w => G.Adj v w).card ≤ 200 * Fintype.card V := by
    calc ∑ v : V, (univ.filter fun w => G.Adj v w).card
        ≤ ∑ _v : V, 200 := sum_le_sum fun v _ => hdeg v
      _ = 200 * Fintype.card V := by simp [mul_comm]
  omega

/-- General lifted simple graph from a `BaseGraph V B` and a simple `Lift B F`. -/
def liftSimpleGraph {V B F : Type} [Fintype V] [Fintype B] [Fintype F]
    (BG : BaseGraph V B) (w : Lift B F) : SimpleGraph (V × F) where
  Adj u v :=
    (∃ e : B × F, BG.first e = u ∧ BG.last w e = v) ∨
    (∃ e : B × F, BG.first e = v ∧ BG.last w e = u)
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun u h => by
    rcases h with ⟨e, h1, h2⟩ | ⟨e, h1, h2⟩
    · exact BG.loopless e.1 ((congrArg Prod.fst h1).trans (congrArg Prod.fst h2).symm)
    · exact BG.loopless e.1 ((congrArg Prod.fst h1).trans (congrArg Prod.fst h2).symm)⟩

/-- For a simple lift `w`, `liftSimpleGraph BG w` has degree `≤ 200` and induced edge counts equal
`BG.induced w U`! -/
theorem liftSimpleGraph_deg_le {V B F : Type} [Fintype V] [Fintype B] [Fintype F]
    (BG : BaseGraph V B) (w : Lift B F) (u : V × F) :
    (univ.filter fun v : V × F => (liftSimpleGraph BG w).Adj u v).card ≤ 200 := by
  let inc : Finset B := univ.filter fun b : B => BG.src b = u.1 ∨ BG.dst b = u.1
  let nbr (b : B) : V × F :=
    if BG.src b = u.1 then (BG.dst b, w b u.2) else (BG.src b, (w b).symm u.2)
  have hsub : (univ.filter fun v : V × F => (liftSimpleGraph BG w).Adj u v) ⊆ inc.image nbr := by
    intro v hv
    rcases (mem_filter.mp hv).2 with ⟨⟨b, x⟩, h1, h2⟩ | ⟨⟨b, x⟩, h1, h2⟩
    · have hs : BG.src b = u.1 := congrArg Prod.fst h1
      have hx : x = u.2 := congrArg Prod.snd h1
      refine mem_image.mpr ⟨b, mem_filter.mpr ⟨mem_univ _, Or.inl hs⟩, ?_⟩
      simp [nbr, hs, ← hx, ← h2, BaseGraph.last]
    · have hd : BG.dst b = u.1 := congrArg Prod.fst h2
      have hns : BG.src b ≠ u.1 := fun h => BG.loopless b (h.trans hd.symm)
      have hx : (w b).symm u.2 = x := by
        have hw : w b x = u.2 := congrArg Prod.snd h2
        rw [← hw, Equiv.symm_apply_apply]
      refine mem_image.mpr ⟨b, mem_filter.mpr ⟨mem_univ _, Or.inr hd⟩, ?_⟩
      simp [nbr, hns, hx, ← h1, BaseGraph.first]
  exact ((card_le_card hsub).trans card_image_le).trans (BG.deg_le u.1)

theorem liftSimpleGraph_induced_card {V B F : Type} [Fintype V] [Fintype B] [Fintype F]
    (BG : BaseGraph V B) (w : Lift B F)
    (hsimp : ∀ e₁ e₂ : B × F, e₁ ≠ e₂ →
      ¬ ((BG.first e₁ = BG.first e₂ ∧ BG.last w e₁ = BG.last w e₂) ∨
         (BG.first e₁ = BG.last w e₂ ∧ BG.last w e₁ = BG.first e₂)))
    (U : Finset (V × F)) :
    (univ.filter fun e : (liftSimpleGraph BG w).edgeSet => ∀ v ∈ e.1, v ∈ U).card =
    (BG.induced w U).card := by
  have hex : ∀ e : (liftSimpleGraph BG w).edgeSet, ∃ bx : B × F, s(BG.first bx, BG.last w bx) = e.1 := by
    rintro ⟨p, hp⟩
    induction p using Sym2.ind with
    | _ u v =>
      change (liftSimpleGraph BG w).Adj u v at hp
      rcases hp with ⟨bx, h1, h2⟩ | ⟨bx, h1, h2⟩
      · exact ⟨bx, by change s(BG.first bx, BG.last w bx) = s(u, v); rw [h1, h2]⟩
      · exact ⟨bx, by change s(BG.first bx, BG.last w bx) = s(u, v); rw [h1, h2, Sym2.eq_swap]⟩
  apply Finset.card_bij (fun e _ => (hex e).choose)
  · intro e he
    let bx := (hex e).choose
    have hsp : s(BG.first bx, BG.last w bx) = e.1 := (hex e).choose_spec
    have hU := (mem_filter.mp he).2
    refine mem_filter.mpr ⟨mem_univ _, ?_, ?_⟩
    · exact hU (BG.first bx) (hsp ▸ Sym2.mem_mk_left _ _)
    · exact hU (BG.last w bx) (hsp ▸ Sym2.mem_mk_right _ _)
  · intro e₁ _ e₂ _ heq
    have h1 := (hex e₁).choose_spec
    have h2 := (hex e₂).choose_spec
    exact Subtype.ext (h1.symm.trans ((congrArg (fun bx => s(BG.first bx, BG.last w bx)) heq).trans h2))
  · intro bx hbx
    have hmem := (mem_filter.mp hbx).2
    let e : (liftSimpleGraph BG w).edgeSet := ⟨s(BG.first bx, BG.last w bx), Or.inl ⟨bx, rfl, rfl⟩⟩
    have he_in : e ∈ univ.filter fun e' : (liftSimpleGraph BG w).edgeSet => ∀ v ∈ e'.1, v ∈ U := by
      refine mem_filter.mpr ⟨mem_univ _, fun v hv => ?_⟩
      rcases Sym2.mem_iff.mp hv with rfl | rfl; exact hmem.1; exact hmem.2
    refine ⟨e, he_in, ?_⟩
    have hsp := (hex e).choose_spec
    by_contra hne
    exact hsimp _ bx hne (Sym2.eq_iff.mp hsp)

/-- Existence of the top-level graph `G_t` (a single expanding bundle on `2 * 2^L` vertices,
100-regular, diameter `≤ H L - 2`, sparse on fiber-capped sets). -/
structure TopLevelResult (L : ℕ) where
  w : Lift (Fin 100) (Fin (2 ^ L))
  level : LevelData L
  level_V_eq : level.V = (Bool × Fin (2 ^ L))
  level_G_eq : level.G = (level_V_eq ▸ liftSimpleGraph topBase w)
  diam_le : ∀ u v : Bool × Fin (2 ^ L), (liftSimpleGraph topBase w).dist u v ≤ HConst * L - 2
  bundle_exp : ∀ X Y : Finset (Fin (2 ^ L)), X.card + Y.card ≤ 2 ^ L →
    X.card + Y.card ≤ BaseGraph.cutSize w univ X Y

theorem exists_topLevel (L : ℕ) (hL : 5000 ≤ L) : Nonempty (TopLevelResult L) := by
  obtain ⟨w, hsp, hexp, hsimp⟩ := topBase.lem_lift (F := Fin (2 ^ L)) L hL (Fintype.card_fin _)
  have hGB : liftSimpleGraph topBase w =
      { Adj := fun u v =>
          (u.1 = false ∧ v.1 = true ∧ ∃ b : Fin 100, w b u.2 = v.2) ∨
          (u.1 = true ∧ v.1 = false ∧ ∃ b : Fin 100, w b v.2 = u.2)
        symm := ⟨fun _ _ h => by
          rcases h with ⟨h1, h2, b, h3⟩ | ⟨h1, h2, b, h3⟩
          · exact Or.inr ⟨h2, h1, b, h3⟩
          · exact Or.inl ⟨h2, h1, b, h3⟩⟩
        loopless := ⟨fun _ h => by rcases h with ⟨h1, h2, _⟩ | ⟨h1, h2, _⟩ <;> rw [h1] at h2 <;> cases h2⟩ } := by
    ext ⟨b1, x1⟩ ⟨b2, x2⟩
    simp only [liftSimpleGraph, BaseGraph.first, BaseGraph.last, topBase, Prod.mk.injEq]
    constructor
    · rintro (⟨⟨b, x⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩ | ⟨⟨b, x⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩)
      · exact Or.inl ⟨rfl, rfl, b, rfl⟩
      · exact Or.inr ⟨rfl, rfl, b, rfl⟩
    · rintro (⟨rfl, rfl, b, rfl⟩ | ⟨rfl, rfl, b, rfl⟩)
      · exact Or.inl ⟨(b, x1), ⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩
      · exact Or.inr ⟨(b, x2), ⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩
  have hbd := bundle_connected_and_diam L hL (Fintype.card_fin _) w (fun X Y hXY => by
    have := hexp univ X Y rfl (by simpa using hXY)
    simpa [BaseGraph.cutSize] using this)
  rw [← hGB] at hbd
  let Gtop := liftSimpleGraph topBase w
  have hdeg : ∀ v : Bool × Fin (2 ^ L), (univ.filter fun u => Gtop.Adj v u).card ≤ 200 :=
    liftSimpleGraph_deg_le topBase w
  let top : LevelData L :=
    { V := Bool × Fin (2 ^ L)
      G := Gtop
      conn := hbd.1
      deg_le := hdeg
      no_iso := fun ⟨b, x⟩ => by
        cases b
        · exact ⟨(true, w 0 x), Or.inl ⟨(0, x), rfl, rfl⟩⟩
        · exact ⟨(false, (w 0).symm x), Or.inr ⟨(0, (w 0).symm x), rfl, by simp [BaseGraph.last, topBase]⟩⟩
      card_E_le := card_edgeSet_le_of_deg_le Gtop hdeg
      VBase := Bool
      proj := Prod.fst
      fiber_card := fun b => by
        have h1 : (univ.image (fun x : Fin (2 ^ L) => (b, x))).card = 2 ^ L := by
          rw [card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2), card_univ, Fintype.card_fin]
        have h2 : (univ.filter fun v : Bool × Fin (2 ^ L) => v.1 = b).card =
            (univ.image (fun x : Fin (2 ^ L) => (b, x))).card :=
          Finset.card_bij (fun v _ => v)
            (fun ⟨b', x⟩ hv => by simpa [eq_comm] using (mem_filter.mp hv).2)
            (fun _ _ _ _ h => h)
            (fun v hv => by rcases mem_image.mp hv with ⟨x, _, rfl⟩; exact ⟨(b, x), mem_filter.mpr ⟨mem_univ _, rfl⟩, rfl⟩)
        convert h2.trans h1 using 2; ext v; simp
      sparse := fun U hU hcap => by
        have hcap' : BaseGraph.cap U := fun b => by
          rw [Fintype.card_fin]
          convert hcap b using 2
        convert hsp U hU hcap' using 2
        convert liftSimpleGraph_induced_card topBase w hsimp U }
  exact ⟨⟨w, top, rfl, rfl, hbd.2, fun X Y hXY => hexp univ X Y rfl (by simpa using hXY)⟩⟩

/-! ### Subdivision-Lift Step `G_{j+1} ↦ G_j` (`eq:projection`, `eq:expected`, `eq:det`) -/

section SubLiftStep

variable {V : Type} [Fintype V] (G : SimpleGraph V)

/-- Canonical orientation of edges of `G`. -/
def edgeOrient (e : G.edgeSet) : V × V :=
  (show ∃ p : V × V, s(p.1, p.2) = e.1 by
    rcases e with ⟨p, _⟩; induction p using Sym2.ind with | _ a b => exact ⟨(a, b), rfl⟩).choose

omit [Fintype V] in
theorem edgeOrient_eq (e : G.edgeSet) : s((edgeOrient G e).1, (edgeOrient G e).2) = e.1 :=
  (show ∃ p : V × V, s(p.1, p.2) = e.1 by
    rcases e with ⟨p, _⟩; induction p using Sym2.ind with | _ a b => exact ⟨(a, b), rfl⟩).choose_spec

omit [Fintype V] in
theorem edgeOrient_adj (e : G.edgeSet) : G.Adj (edgeOrient G e).1 (edgeOrient G e).2 :=
  G.mem_edgeSet.mp (edgeOrient_eq G e ▸ e.2)

omit [Fintype V] in
theorem edgeOrient_ne (e : G.edgeSet) : (edgeOrient G e).1 ≠ (edgeOrient G e).2 :=
  G.ne_of_adj (edgeOrient_adj G e)

/-- Vertices of the ordinary `q`-subdivision of `G`: original corners `Sum.inl v` plus
`q - 1` internal vertices `Sum.inr (e, r)` (`r : Fin (qConst - 1)`, representing layer `r.1 + 1`)
along each edge `e`. -/
abbrev SubVert := V ⊕ (G.edgeSet × Fin (qConst - 1))

/-- Position `layerVert e k` (`k : Fin (qConst + 1)`) along edge `e` in `SubVert G`:
`0 ↦ Sum.inl (src e)`, `q ↦ Sum.inl (dst e)`, `1 ≤ k ≤ q - 1 ↦ Sum.inr (e, k - 1)`. -/
def layerVert (e : G.edgeSet) (k : Fin (qConst + 1)) : SubVert G :=
  if h0 : k.1 = 0 then Sum.inl (edgeOrient G e).1
  else if hq : k.1 = qConst then Sum.inl (edgeOrient G e).2
  else Sum.inr (e, ⟨k.1 - 1, by have := k.2; omega⟩)

/-- Ordinary `q`-subdivision simple graph on `SubVert G`. -/
def subGraph : SimpleGraph (SubVert G) where
  Adj x y :=
    ∃ (e : G.edgeSet) (seg : Fin qConst),
      (x = layerVert G e ⟨seg.1, by omega⟩ ∧ y = layerVert G e ⟨seg.1 + 1, by omega⟩) ∨
      (x = layerVert G e ⟨seg.1 + 1, by omega⟩ ∧ y = layerVert G e ⟨seg.1, by omega⟩)
  symm := ⟨fun _ _ hex => by
    rcases hex with ⟨e, seg, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
    · exact ⟨e, seg, Or.inr ⟨h2, h1⟩⟩
    · exact ⟨e, seg, Or.inl ⟨h2, h1⟩⟩⟩
  loopless := ⟨fun x hex => by
    rcases hex with ⟨e, seg, h⟩
    have hq4 := qConst_ge_four
    have hne : layerVert G e ⟨seg.1, by omega⟩ ≠ layerVert G e ⟨seg.1 + 1, by omega⟩ := by
      unfold layerVert
      by_cases h0 : seg.1 = 0
      · have h1q : (1 : ℕ) ≠ qConst := by omega
        simp [h0, h1q]
      · by_cases hq1 : seg.1 + 1 = qConst
        · have hq0 : ¬ (seg.1 = qConst) := by omega
          have hqne0 : qConst ≠ 0 := by omega
          simp [h0, hq0, hq1, hqne0]
        · have hq0 : ¬ (seg.1 = qConst) := by omega
          simp only [h0, hq0, hq1, dite_false, Nat.add_eq_zero_iff, one_ne_zero, and_false,
            Sum.inr.injEq, Prod.mk.injEq, true_and, ne_eq]
          intro hfin; have := congrArg Fin.val hfin; dsimp only at this; omega
    rcases h with ⟨rfl, h2⟩ | ⟨rfl, h2⟩
    · exact hne h2
    · exact hne h2.symm⟩

omit [Fintype V] in
/-- Walk of length `q` in `subGraph G` along a single edge `e` from `layerVert e 0` to `layerVert e q`. -/
theorem subGraph_edge_walk (e : G.edgeSet) :
    ∀ k : ℕ, (hk : k ≤ qConst) →
      ∃ w : (subGraph G).Walk (layerVert G e ⟨0, by omega⟩) (layerVert G e ⟨k, by omega⟩),
        w.length = k := by
  intro k
  induction k with
  | zero => intro _; exact ⟨SimpleGraph.Walk.nil, rfl⟩
  | succ k ih =>
    intro hk
    obtain ⟨w, hw⟩ := ih (by omega)
    have hadj : (subGraph G).Adj (layerVert G e ⟨k, by omega⟩) (layerVert G e ⟨k + 1, by omega⟩) :=
      ⟨e, ⟨k, by omega⟩, Or.inl ⟨rfl, rfl⟩⟩
    exact ⟨w.concat hadj, by rw [SimpleGraph.Walk.length_concat, hw]⟩

omit [Fintype V] in
theorem subGraph_connected (hconn : G.Connected) : (subGraph G).Connected := by
  have : Nonempty (SubVert G) := ⟨Sum.inl hconn.nonempty.some⟩
  have hcorner : ∀ u v : V, (subGraph G).Reachable (Sum.inl u) (Sum.inl v) := by
    intro u v
    obtain ⟨w⟩ := hconn.preconnected u v
    induction w with
    | nil => exact SimpleGraph.Reachable.refl _
    | @cons a b c hab _ ih =>
      let e : G.edgeSet := ⟨s(a, b), hab⟩
      obtain ⟨we, _⟩ := subGraph_edge_walk G e qConst le_rfl
      have h0 : layerVert G e ⟨0, by omega⟩ = Sum.inl (edgeOrient G e).1 := by simp [layerVert]
      have hq : layerVert G e ⟨qConst, by omega⟩ = Sum.inl (edgeOrient G e).2 := by
        have hq0 : qConst ≠ 0 := by have := qConst_ge_four; omega
        simp [layerVert, hq0]
      have hre : (subGraph G).Reachable (Sum.inl (edgeOrient G e).1) (Sum.inl (edgeOrient G e).2) := by
        rw [← h0, ← hq]; exact ⟨we⟩
      have hab_r : (subGraph G).Reachable (Sum.inl a) (Sum.inl b) := by
        rcases Sym2.eq_iff.mp (edgeOrient_eq G e) with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [← h1, ← h2]; exact hre
        · rw [← h1, ← h2]; exact hre.symm
      exact hab_r.trans ih
  refine ⟨fun x y => ?_⟩
  have hto_c : ∀ z : SubVert G, ∃ v : V, (subGraph G).Reachable (Sum.inl v) z := by
    rintro (v | ⟨e, r⟩)
    · exact ⟨v, SimpleGraph.Reachable.refl _⟩
    · obtain ⟨w, _⟩ := subGraph_edge_walk G e (r.1 + 1) (by omega)
      have h0 : layerVert G e ⟨0, by omega⟩ = Sum.inl (edgeOrient G e).1 := by simp [layerVert]
      have hr : layerVert G e ⟨r.1 + 1, by omega⟩ = Sum.inr (e, r) := by
        have hq : r.1 + 1 ≠ qConst := by omega
        simp only [layerVert, Nat.add_eq_zero_iff, one_ne_zero, and_false, dite_false, hq,
          Nat.add_sub_cancel]
      rw [h0, hr] at w
      exact ⟨(edgeOrient G e).1, ⟨w⟩⟩
  obtain ⟨u, hu⟩ := hto_c x
  obtain ⟨v, hv⟩ := hto_c y
  exact hu.symm.trans ((hcorner u v).trans hv)

omit [Fintype V] in
/-- **Corner distance scaling**: between any two corners in `subGraph G`, the shortest-path
distance is EXACTLY `q * G.dist u v`! -/
theorem subGraph_corner_dist (hconn : G.Connected) (u v : V) :
    (subGraph G).dist (Sum.inl u) (Sum.inl v) = qConst * G.dist u v := by
  apply le_antisymm
  · -- Upper bound: replace every edge of a shortest `G`-path by a length-`q` walk in `subGraph G`!
    obtain ⟨w, hw⟩ := (hconn.preconnected u v).exists_walk_length_eq_dist
    have hlift : ∀ {a b : V} (p : G.Walk a b),
        ∃ p' : (subGraph G).Walk (Sum.inl a) (Sum.inl b), p'.length = qConst * p.length := by
      intro a b p
      induction p with
      | nil => exact ⟨SimpleGraph.Walk.nil, by simp⟩
      | @cons a b c hab rest ih =>
        obtain ⟨r', hr'⟩ := ih
        let e : G.edgeSet := ⟨s(a, b), hab⟩
        obtain ⟨we, hwe⟩ := subGraph_edge_walk G e qConst le_rfl
        have h0 : layerVert G e ⟨0, by omega⟩ = Sum.inl (edgeOrient G e).1 := by simp [layerVert]
        have hq : layerVert G e ⟨qConst, by omega⟩ = Sum.inl (edgeOrient G e).2 := by
          have hq0 : qConst ≠ 0 := by have := qConst_ge_four; omega
          simp [layerVert, hq0]
        have hstep : ∃ ws : (subGraph G).Walk (Sum.inl a) (Sum.inl b), ws.length = qConst := by
          rcases Sym2.eq_iff.mp (edgeOrient_eq G e) with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact ⟨we.copy (by rw [h0, h1]) (by rw [hq, h2]), by rw [SimpleGraph.Walk.length_copy, hwe]⟩
          · exact ⟨we.reverse.copy (by rw [hq, h2]) (by rw [h0, h1]), by
              rw [SimpleGraph.Walk.length_copy, SimpleGraph.Walk.length_reverse, hwe]⟩
        obtain ⟨ws, hws⟩ := hstep
        refine ⟨ws.append r', ?_⟩
        rw [SimpleGraph.Walk.length_append, hws, hr', SimpleGraph.Walk.length_cons]
        ring
    obtain ⟨w', hw'⟩ := hlift w
    exact ((subGraph G).dist_le w').trans_eq (by rw [hw', hw])
  · -- Lower bound via 1-Lipschitz potential `Φ : SubVert G → ℤ`:
    -- Wait: define `Φ(Sum.inl x) = q * G.dist u x`, and for `Sum.inr (e, r)` at position `k = r.1 + 1`,
    -- `Φ(Sum.inr (e, r)) = min (q * G.dist u (src e) + k) (q * G.dist u (dst e) + (q - k))`!
    -- Check `|Φ(x) - Φ(y)| ≤ 1` on EVERY edge of `subGraph G` (in 5 lines!!)!
    let Φ : SubVert G → ℤ := fun z =>
      match z with
      | Sum.inl x => (qConst : ℤ) * (G.dist u x : ℤ)
      | Sum.inr (e, r) =>
          min ((qConst : ℤ) * (G.dist u (edgeOrient G e).1 : ℤ) + ((r.1 + 1 : ℕ) : ℤ))
              ((qConst : ℤ) * (G.dist u (edgeOrient G e).2 : ℤ) + ((qConst - (r.1 + 1) : ℕ) : ℤ))
    have hΦ_layer : ∀ (e : G.edgeSet) (k : Fin (qConst + 1)),
        Φ (layerVert G e k) =
          min ((qConst : ℤ) * (G.dist u (edgeOrient G e).1 : ℤ) + (k.1 : ℤ))
              ((qConst : ℤ) * (G.dist u (edgeOrient G e).2 : ℤ) + ((qConst - k.1 : ℕ) : ℤ)) := by
      intro e k
      have hadj := edgeOrient_adj G e
      have hq4 := qConst_ge_four
      have hd1 : G.dist u (edgeOrient G e).1 ≤ G.dist u (edgeOrient G e).2 + 1 := by
        have := simpleGraph_dist_triangle hconn u (edgeOrient G e).2 (edgeOrient G e).1
        have h1 : G.dist (edgeOrient G e).2 (edgeOrient G e).1 ≤ 1 :=
          G.dist_le (SimpleGraph.Walk.cons hadj.symm SimpleGraph.Walk.nil)
        omega
      have hd2 : G.dist u (edgeOrient G e).2 ≤ G.dist u (edgeOrient G e).1 + 1 := by
        have := simpleGraph_dist_triangle hconn u (edgeOrient G e).1 (edgeOrient G e).2
        have h1 : G.dist (edgeOrient G e).1 (edgeOrient G e).2 ≤ 1 :=
          G.dist_le (SimpleGraph.Walk.cons hadj SimpleGraph.Walk.nil)
        omega
      have hd1Z : (G.dist u (edgeOrient G e).1 : ℤ) ≤ (G.dist u (edgeOrient G e).2 : ℤ) + 1 := by exact_mod_cast hd1
      have hd2Z : (G.dist u (edgeOrient G e).2 : ℤ) ≤ (G.dist u (edgeOrient G e).1 : ℤ) + 1 := by exact_mod_cast hd2
      have hqZ : (0 : ℤ) < (qConst : ℤ) := by exact_mod_cast (show 0 < qConst by omega)
      unfold layerVert
      by_cases h0 : k.1 = 0
      · simp only [h0, dite_true, Φ, Nat.cast_zero, add_zero, Nat.sub_zero]
        rw [min_eq_left]; nlinarith
      · by_cases hq : k.1 = qConst
        · have hqne0 : qConst ≠ 0 := by omega
          simp only [hq, hqne0, dite_false, dite_true, Φ, Nat.sub_self, Nat.cast_zero, add_zero]
          rw [min_eq_right]; nlinarith
        · simp only [h0, hq, dite_false, Φ]
          have h1 : k.1 - 1 + 1 = k.1 := by omega
          simp [h1]
    have hΦ_lip : ∀ x y : SubVert G, (subGraph G).Adj x y → Φ y - Φ x ≤ 1 := by
      intro x y ⟨e, seg, h⟩
      have hdiff : ∀ (a b c d : ℤ), c - a ≤ 1 → d - b ≤ 1 → min c d - min a b ≤ 1 := by
        intro a b c d h1 h2; omega
      have hseg : seg.1 + 1 ≤ qConst := seg.2
      rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rw [hΦ_layer, hΦ_layer]
        dsimp only
        apply hdiff <;> omega
      · rw [hΦ_layer, hΦ_layer]
        dsimp only
        apply hdiff <;> omega
    have hΦ_walk : ∀ {x y : SubVert G} (p : (subGraph G).Walk x y), Φ y - Φ x ≤ (p.length : ℤ) := by
      intro x y p
      induction p with
      | nil => simp
      | @cons a b c hab rest ih =>
        have h1 := hΦ_lip a b hab
        simp only [SimpleGraph.Walk.length_cons, Nat.cast_add, Nat.cast_one]
        omega
    obtain ⟨w, hw⟩ := ((subGraph_connected G hconn).preconnected (Sum.inl u) (Sum.inl v)).exists_walk_length_eq_dist
    have h1 := hΦ_walk w
    simp only [Φ, G.dist_self, Nat.cast_zero, mul_zero, sub_zero, hw] at h1
    omega

/-- **Random rounding map `roundSub`** from `SubVert G` to `V` using a single uniform threshold
`τ : Fin qConst`: fixes corners, moves distance `≤ q` in `subGraph G`, and maps adjacent vertices
to `G`-adjacent (or equal) vertices with cut probability `1 / q`! -/
def roundSub (τ : Fin qConst) : SubVert G → V
  | Sum.inl v => v
  | Sum.inr (e, r) => if τ.1 < r.1 + 1 then (edgeOrient G e).2 else (edgeOrient G e).1

omit [Fintype V] in
theorem roundSub_layer (τ : Fin qConst) (e : G.edgeSet) (k : Fin (qConst + 1)) :
    roundSub G τ (layerVert G e k) =
      if τ.1 < k.1 then (edgeOrient G e).2 else (edgeOrient G e).1 := by
  unfold layerVert
  by_cases h0 : k.1 = 0
  · simp [h0, roundSub]
  · by_cases hq : k.1 = qConst
    · have hlt : τ.1 < qConst := τ.2
      have hqne0 : qConst ≠ 0 := by have := qConst_ge_four; omega
      simp [hq, hqne0, hlt, roundSub]
    · simp only [h0, hq, dite_false, roundSub]
      have h1 : k.1 - 1 + 1 = k.1 := by omega
      simp [h1]

omit [Fintype V] in
/-- Deterministic displacement: `(subGraph G).dist z (Sum.inl (roundSub G τ z)) ≤ qConst`. -/
theorem roundSub_disp_le (τ : Fin qConst) (z : SubVert G) :
    (subGraph G).dist z (Sum.inl (roundSub G τ z)) ≤ qConst := by
  rcases z with v | ⟨e, r⟩
  · simp [roundSub]
  · -- Both `(edgeOrient G e).1` and `(edgeOrient G e).2` are reachable from `Sum.inr (e, r)` in `≤ q` steps!
    obtain ⟨w, hw⟩ := subGraph_edge_walk G e qConst le_rfl
    have h0 : layerVert G e ⟨0, by omega⟩ = Sum.inl (edgeOrient G e).1 := by simp [layerVert]
    have hq : layerVert G e ⟨qConst, by omega⟩ = Sum.inl (edgeOrient G e).2 := by
      have hq0 : qConst ≠ 0 := by have := qConst_ge_four; omega
      simp [layerVert, hq0]
    have hr : layerVert G e ⟨r.1 + 1, by omega⟩ = Sum.inr (e, r) := by
      have hqr : r.1 + 1 ≠ qConst := by omega
      simp only [layerVert, Nat.add_eq_zero_iff, one_ne_zero, and_false, dite_false, hqr, Nat.add_sub_cancel]
    obtain ⟨w1, hw1⟩ := subGraph_edge_walk G e (r.1 + 1) (by omega)
    have hdist1 : (subGraph G).dist (Sum.inr (e, r)) (Sum.inl (edgeOrient G e).1) ≤ r.1 + 1 := by
      rw [← h0, ← hr]
      exact ((subGraph G).dist_le w1.reverse).trans_eq (by rw [SimpleGraph.Walk.length_reverse, hw1])
    -- Walk from `Sum.inr (e, r)` to `Sum.inl (edgeOrient G e).2` of length `qConst - (r.1 + 1)`:
    have htail : ∀ k : ℕ, (hk : k ≤ qConst) →
        ∃ wt : (subGraph G).Walk (layerVert G e ⟨qConst - k, by omega⟩) (layerVert G e ⟨qConst, by omega⟩),
          wt.length = k := by
      intro k
      induction k with
      | zero => intro _; exact ⟨SimpleGraph.Walk.nil, rfl⟩
      | succ k ih =>
        intro hk
        obtain ⟨wt, hwt⟩ := ih (by omega)
        have hstep : (subGraph G).Adj (layerVert G e ⟨qConst - (k + 1), by omega⟩)
            (layerVert G e ⟨qConst - k, by omega⟩) := by
          refine ⟨e, ⟨qConst - (k + 1), by omega⟩, Or.inl ⟨rfl, ?_⟩⟩
          congr 1; apply Fin.ext; dsimp only; omega
        exact ⟨SimpleGraph.Walk.cons hstep wt, by simp [hwt]⟩
    obtain ⟨w2, hw2⟩ := htail (qConst - (r.1 + 1)) (by omega)
    have hsub_eq : qConst - (qConst - (r.1 + 1)) = r.1 + 1 := by omega
    have hr2 : layerVert G e ⟨qConst - (qConst - (r.1 + 1)), by omega⟩ = Sum.inr (e, r) := by
      have : (⟨qConst - (qConst - (r.1 + 1)), by omega⟩ : Fin (qConst + 1)) = ⟨r.1 + 1, by omega⟩ :=
        Fin.ext hsub_eq
      rw [this, hr]
    have hdist2 : (subGraph G).dist (Sum.inr (e, r)) (Sum.inl (edgeOrient G e).2) ≤ qConst - (r.1 + 1) := by
      rw [← hr2, ← hq]
      exact ((subGraph G).dist_le w2).trans_eq hw2
    dsimp only [roundSub]
    split_ifs
    · exact hdist2.trans (Nat.sub_le _ _)
    · exact hdist1.trans (by omega)

omit [Fintype V] in
/-- Expected distance under `roundSub G τ` (`τ ~ Law.uniform (Fin qConst)`):
`E[G.dist (roundSub τ x) (roundSub τ y)] ≤ (subGraph G).dist x y / qConst`! -/
theorem roundSub_expected_dist (hconn : G.Connected) (x y : SubVert G) :
    have : Nonempty (Fin qConst) := ⟨⟨0, by have := qConst_ge_four; omega⟩⟩
    (Law.uniform (Fin qConst)).avg (fun τ => (G.dist (roundSub G τ x) (roundSub G τ y) : ℝ)) ≤
      ((subGraph G).dist x y : ℝ) / (qConst : ℝ) := by
  have hqpos : 0 < qConst := by have := qConst_ge_four; omega
  have : Nonempty (Fin qConst) := ⟨⟨0, hqpos⟩⟩
  have hedge : ∀ a b : SubVert G, (subGraph G).Adj a b →
      (Law.uniform (Fin qConst)).avg (fun τ => (G.dist (roundSub G τ a) (roundSub G τ b) : ℝ)) ≤
      1 / (qConst : ℝ) := by
    intro a b ⟨e, seg, h⟩
    have hdist_le : ∀ τ : Fin qConst,
        (G.dist (roundSub G τ a) (roundSub G τ b) : ℝ) ≤ bit (τ = seg) := by
      intro τ
      have hpair : ∀ (x₁ x₂ : SubVert G),
          x₁ = layerVert G e ⟨seg.1, by omega⟩ → x₂ = layerVert G e ⟨seg.1 + 1, by omega⟩ →
          (G.dist (roundSub G τ x₁) (roundSub G τ x₂) : ℝ) ≤ bit (τ = seg) := by
        intro x₁ x₂ hx₁ hx₂
        rw [hx₁, hx₂, roundSub_layer, roundSub_layer]
        by_cases hτ : τ = seg
        · subst hτ
          have h1 : ¬ (τ.1 < τ.1) := lt_irrefl _
          have h2 : τ.1 < τ.1 + 1 := Nat.lt_succ_self _
          simp only [h1, h2, ite_false, ite_true, bit]
          have hd1 : G.dist (edgeOrient G e).1 (edgeOrient G e).2 ≤ 1 :=
            G.dist_le (SimpleGraph.Walk.cons (edgeOrient_adj G e) SimpleGraph.Walk.nil)
          exact_mod_cast hd1
        · have hiff : (τ.1 < seg.1) ↔ (τ.1 < seg.1 + 1) := by
            have hne : τ.1 ≠ seg.1 := fun h => hτ (Fin.ext h)
            omega
          by_cases h1 : τ.1 < seg.1
          · have h2 : τ.1 < seg.1 + 1 := hiff.mp h1
            simp [h1, h2, bit, hτ]
          · have h2 : ¬ (τ.1 < seg.1 + 1) := fun h => h1 (hiff.mpr h)
            simp [h1, h2, bit, hτ]
      rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact hpair a b h1 h2
      · rw [G.dist_comm]; exact hpair b a h2 h1
    calc (Law.uniform (Fin qConst)).avg (fun τ => (G.dist (roundSub G τ a) (roundSub G τ b) : ℝ))
        ≤ (Law.uniform (Fin qConst)).avg (fun τ => bit (τ = seg)) := (Law.uniform _).mono hdist_le
      _ = (Law.uniform (Fin qConst)).prob (fun τ => τ = seg) := rfl
      _ = 1 / (qConst : ℝ) := by
          rw [Law.uniform_prob]
          have hcard : ∀ (dp : DecidablePred fun τ : Fin qConst => τ = seg),
              (@Finset.filter _ (fun τ : Fin qConst => τ = seg) dp univ).card = 1 := fun dp => by
            have : @Finset.filter _ (fun τ : Fin qConst => τ = seg) dp univ = {seg} := by ext τ; simp
            rw [this, card_singleton]
          rw [hcard, Fintype.card_fin]; norm_num
  obtain ⟨w, hw⟩ := ((subGraph_connected G hconn).preconnected x y).exists_walk_length_eq_dist
  have hwalk : ∀ {a b : SubVert G} (p : (subGraph G).Walk a b),
      (Law.uniform (Fin qConst)).avg (fun τ => (G.dist (roundSub G τ a) (roundSub G τ b) : ℝ)) ≤
      (p.length : ℝ) / (qConst : ℝ) := by
    intro a b p
    induction p with
    | nil => simp [Law.const]
    | @cons a b c hab rest ih =>
      have htri : ∀ τ : Fin qConst,
          (G.dist (roundSub G τ a) (roundSub G τ c) : ℝ) ≤
          (G.dist (roundSub G τ a) (roundSub G τ b) : ℝ) + (G.dist (roundSub G τ b) (roundSub G τ c) : ℝ) := by
        intro τ; exact_mod_cast simpleGraph_dist_triangle hconn _ _ _
      calc (Law.uniform (Fin qConst)).avg (fun τ => (G.dist (roundSub G τ a) (roundSub G τ c) : ℝ))
          ≤ (Law.uniform (Fin qConst)).avg (fun τ =>
              (G.dist (roundSub G τ a) (roundSub G τ b) : ℝ) + (G.dist (roundSub G τ b) (roundSub G τ c) : ℝ)) :=
            (Law.uniform _).mono htri
        _ = (Law.uniform (Fin qConst)).avg (fun τ => (G.dist (roundSub G τ a) (roundSub G τ b) : ℝ)) +
            (Law.uniform (Fin qConst)).avg (fun τ => (G.dist (roundSub G τ b) (roundSub G τ c) : ℝ)) :=
            Law.add _ _ _
        _ ≤ 1 / (qConst : ℝ) + (rest.length : ℝ) / (qConst : ℝ) := add_le_add (hedge a b hab) ih
        _ = ((rest.length + 1 : ℕ) : ℝ) / (qConst : ℝ) := by push_cast; ring
  have := hwalk w
  rwa [hw] at this

/-! ### The Base Multigraph for One Subdivision-Lift Step `G ↦ subBase G` -/

/-- Base edge type for the subdivision-lift step: for each edge `e` of `G`,
two single end segments (`Sum.inl false` = seg `0`, `Sum.inl true` = seg `q - 1`) and
`q - 2` designated bundles of `100` parallel edges (`Sum.inr (seg, idx)`). -/
abbrev SubEdge := G.edgeSet × (Bool ⊕ (Fin (qConst - 2) × Fin 100))

def subBaseSrc (be : SubEdge G) : SubVert G :=
  match be.2 with
  | Sum.inl false => layerVert G be.1 ⟨0, by omega⟩
  | Sum.inl true => layerVert G be.1 ⟨qConst - 1, by omega⟩
  | Sum.inr (seg, _) => layerVert G be.1 ⟨seg.1 + 1, by omega⟩

def subBaseDst (be : SubEdge G) : SubVert G :=
  match be.2 with
  | Sum.inl false => layerVert G be.1 ⟨1, by have := qConst_ge_four; omega⟩
  | Sum.inl true => layerVert G be.1 ⟨qConst, by omega⟩
  | Sum.inr (seg, _) => layerVert G be.1 ⟨seg.1 + 2, by omega⟩

/-- The segment index `0 .. qConst - 1` of a base edge `be : SubEdge G`. -/
def subBaseSeg (be : SubEdge G) : Fin qConst :=
  match be.2 with
  | Sum.inl false => ⟨0, by have := qConst_ge_four; omega⟩
  | Sum.inl true => ⟨qConst - 1, by have := qConst_ge_four; omega⟩
  | Sum.inr (seg, _) => ⟨seg.1 + 1, by omega⟩

omit [Fintype V] in
theorem subBase_endpoints_adj (be : SubEdge G) :
    (subGraph G).Adj (subBaseSrc G be) (subBaseDst G be) := by
  rcases be with ⟨e, (b | ⟨seg, idx⟩)⟩
  · cases b
    · exact ⟨e, ⟨0, by have := qConst_ge_four; omega⟩, Or.inl ⟨rfl, rfl⟩⟩
    · exact ⟨e, ⟨qConst - 1, by have := qConst_ge_four; omega⟩, Or.inl ⟨rfl, rfl⟩⟩
  · exact ⟨e, ⟨seg.1 + 1, by omega⟩, Or.inl ⟨rfl, rfl⟩⟩

omit [Fintype V] in
theorem subBase_loopless (be : SubEdge G) : subBaseSrc G be ≠ subBaseDst G be :=
  (subGraph G).ne_of_adj (subBase_endpoints_adj G be)

/-- Every vertex of `SubVert G` has degree `≤ 200` in the subdivision-bundle base multigraph
whenever `G` has maximum degree `≤ 200`. -/
theorem subBase_deg_le (hdeg : ∀ v : V, (univ.filter fun w => G.Adj v w).card ≤ 200)
    (x : SubVert G) :
    (univ.filter fun be : SubEdge G => subBaseSrc G be = x ∨ subBaseDst G be = x).card ≤ 200 := by
  have hq4 := qConst_ge_four
  rcases x with v | ⟨e₀, r₀⟩
  · -- Corner vertex `Sum.inl v`: only hit by `Sum.inl false` (when `src e = v`) or `Sum.inl true` (when `dst e = v`)!
    have hsub : (univ.filter fun be : SubEdge G => subBaseSrc G be = Sum.inl v ∨ subBaseDst G be = Sum.inl v).card ≤
        (univ.filter fun w => G.Adj v w).card := by
      apply Finset.card_le_card_of_injOn (fun be : SubEdge G =>
        if (edgeOrient G be.1).1 = v then (edgeOrient G be.1).2 else (edgeOrient G be.1).1)
      · intro be hbe
        rw [Finset.mem_coe] at hbe ⊢
        have hinc := (mem_filter.mp hbe).2
        have hv_end : (edgeOrient G be.1).1 = v ∨ (edgeOrient G be.1).2 = v := by
          rcases be with ⟨e, (b | ⟨seg, _⟩)⟩
          · cases b
            · rcases hinc with h | h
              · simp [subBaseSrc, layerVert] at h; exact Or.inl h
              · simp [subBaseDst, layerVert, show (1 : ℕ) ≠ qConst by omega] at h
            · rcases hinc with h | h
              · simp [subBaseSrc, layerVert, show qConst - 1 ≠ 0 by omega, show qConst - 1 ≠ qConst by omega] at h
              · simp [subBaseDst, layerVert, show qConst ≠ 0 by omega] at h; exact Or.inr h
          · rcases hinc with h | h
            · simp [subBaseSrc, layerVert, show seg.1 + 1 ≠ qConst by omega] at h
            · simp [subBaseDst, layerVert, show seg.1 + 2 ≠ qConst by omega] at h
        refine mem_filter.mpr ⟨mem_univ _, ?_⟩
        rcases hv_end with h1 | h2
        · simp only [h1, ite_true]; rw [← h1]; exact edgeOrient_adj G be.1
        · have hne : (edgeOrient G be.1).1 ≠ v := fun h1 => edgeOrient_ne G be.1 (h1.trans h2.symm)
          simp only [hne, ite_false]; rw [← h2]; exact (edgeOrient_adj G be.1).symm
      · intro be₁ h1 be₂ h2 heq
        rw [Finset.mem_coe] at h1 h2
        have hchar : ∀ be : SubEdge G, (subBaseSrc G be = Sum.inl v ∨ subBaseDst G be = Sum.inl v) →
            (be.2 = Sum.inl false ∧ (edgeOrient G be.1).1 = v) ∨
            (be.2 = Sum.inl true ∧ (edgeOrient G be.1).2 = v) := by
          rintro ⟨e, (b | ⟨seg, _⟩)⟩ hinc
          · cases b
            · rcases hinc with h | h
              · simp [subBaseSrc, layerVert] at h; exact Or.inl ⟨rfl, h⟩
              · simp [subBaseDst, layerVert, show (1 : ℕ) ≠ qConst by omega] at h
            · rcases hinc with h | h
              · simp [subBaseSrc, layerVert, show qConst - 1 ≠ 0 by omega, show qConst - 1 ≠ qConst by omega] at h
              · simp [subBaseDst, layerVert, show qConst ≠ 0 by omega] at h; exact Or.inr ⟨rfl, h⟩
          · rcases hinc with h | h
            · simp [subBaseSrc, layerVert, show seg.1 + 1 ≠ qConst by omega] at h
            · simp [subBaseDst, layerVert, show seg.1 + 2 ≠ qConst by omega] at h
        have hc1 := hchar be₁ (mem_filter.mp h1).2
        have hc2 := hchar be₂ (mem_filter.mp h2).2
        have he_eq : be₁.1 = be₂.1 := by
          apply Subtype.ext
          rw [← edgeOrient_eq G be₁.1, ← edgeOrient_eq G be₂.1]
          rcases hc1 with ⟨_, h1v⟩ | ⟨_, h1v⟩ <;> rcases hc2 with ⟨_, h2v⟩ | ⟨_, h2v⟩
          · simp only [h1v, h2v, ite_true] at heq; rw [h1v, h2v, heq]
          · have hne2 : (edgeOrient G be₂.1).1 ≠ v := fun h => edgeOrient_ne G be₂.1 (h.trans h2v.symm)
            simp only [h1v, hne2, ite_true, ite_false] at heq; rw [h1v, h2v, heq, Sym2.eq_swap]
          · have hne1 : (edgeOrient G be₁.1).1 ≠ v := fun h => edgeOrient_ne G be₁.1 (h.trans h1v.symm)
            simp only [hne1, h2v, ite_true, ite_false] at heq; rw [h1v, h2v, heq, Sym2.eq_swap]
          · have hne1 : (edgeOrient G be₁.1).1 ≠ v := fun h => edgeOrient_ne G be₁.1 (h.trans h1v.symm)
            have hne2 : (edgeOrient G be₂.1).1 ≠ v := fun h => edgeOrient_ne G be₂.1 (h.trans h2v.symm)
            simp only [hne1, hne2, ite_false] at heq; rw [h1v, h2v, heq]
        apply Prod.ext he_eq
        rcases hc1 with ⟨hb1, h1v⟩ | ⟨hb1, h1v⟩ <;> rcases hc2 with ⟨hb2, h2v⟩ | ⟨hb2, h2v⟩
        · exact hb1.trans hb2.symm
        · exact (edgeOrient_ne G be₁.1 (h1v.trans (he_eq ▸ h2v).symm)).elim
        · exact (edgeOrient_ne G be₁.1 ((he_eq ▸ h2v).trans h1v.symm)).elim
        · exact hb1.trans hb2.symm
    exact hsub.trans (hdeg v)
  · -- Internal vertex `Sum.inr (e₀, r₀)`: hit ONLY by `be` with `be.1 = e₀` and `subBaseSrc/Dst` at layer `r₀ + 1`,
    -- which comes from at most 2 segments (`r₀` and `r₀ + 1`), each of multiplicity `≤ 100`!
    have hinj : (univ.filter fun be : SubEdge G => subBaseSrc G be = Sum.inr (e₀, r₀) ∨ subBaseDst G be = Sum.inr (e₀, r₀)).card ≤
        (univ : Finset (Bool × Fin 100)).card := by
      let tag (be : SubEdge G) : Bool × Fin 100 :=
        match be.2 with
        | Sum.inl false => (false, 0)
        | Sum.inl true => (true, 0)
        | Sum.inr (seg, idx) => (decide (seg.1 = r₀.1), idx)
      apply Finset.card_le_card_of_injOn tag
      · intro _ _; exact mem_univ _
      · intro be₁ h1 be₂ h2 htag
        rw [Finset.mem_coe] at h1 h2
        have hparse : ∀ be : SubEdge G,
            (subBaseSrc G be = Sum.inr (e₀, r₀) ∨ subBaseDst G be = Sum.inr (e₀, r₀)) →
            be.1 = e₀ ∧ (match be.2 with
              | Sum.inl false => r₀.1 = 0
              | Sum.inl true => r₀.1 = qConst - 2
              | Sum.inr (seg, _) => seg.1 = r₀.1 ∨ seg.1 + 1 = r₀.1) := by
          rintro ⟨e, (b | ⟨seg, idx⟩)⟩ hinc
          · cases b
            · rcases hinc with h | h
              · simp [subBaseSrc, layerVert] at h
              · simp only [subBaseDst, layerVert, Nat.one_ne_zero, dite_false,
                  show (1 : ℕ) ≠ qConst by omega, Sum.inr.injEq, Prod.mk.injEq] at h
                exact ⟨h.1, (congrArg Fin.val h.2).symm⟩
            · rcases hinc with h | h
              · simp only [subBaseSrc, layerVert, show qConst - 1 ≠ 0 by omega,
                  show qConst - 1 ≠ qConst by omega, dite_false, Sum.inr.injEq, Prod.mk.injEq] at h
                exact ⟨h.1, by have := congrArg Fin.val h.2; dsimp only at this; omega⟩
              · simp [subBaseDst, layerVert, show qConst ≠ 0 by omega] at h
          · rcases hinc with h | h
            · simp only [subBaseSrc, layerVert, Nat.add_eq_zero_iff, one_ne_zero, and_false,
                show seg.1 + 1 ≠ qConst by omega, dite_false, Sum.inr.injEq, Prod.mk.injEq] at h
              exact ⟨h.1, Or.inl (by have := congrArg Fin.val h.2; dsimp only at this; omega)⟩
            · simp only [subBaseDst, layerVert, Nat.add_eq_zero_iff, OfNat.ofNat_ne_zero, and_false,
                show seg.1 + 2 ≠ qConst by omega, dite_false, Sum.inr.injEq, Prod.mk.injEq] at h
              exact ⟨h.1, Or.inr (by have := congrArg Fin.val h.2; dsimp only at this; omega)⟩
        have hp1 := hparse be₁ (mem_filter.mp h1).2
        have hp2 := hparse be₂ (mem_filter.mp h2).2
        apply Prod.ext (hp1.1.trans hp2.1.symm)
        rcases be₁ with ⟨_, (b1 | ⟨s1, i1⟩)⟩ <;> rcases be₂ with ⟨_, (b2 | ⟨s2, i2⟩)⟩
        · cases b1 <;> cases b2
          · rfl
          · omega
          · omega
          · rfl
        · cases b1
          · dsimp only [tag] at htag
            have hfst := (Prod.mk.inj htag).1
            have hneq : s2.1 ≠ r₀.1 := by simpa using hfst
            have := hp1.2; rcases hp2.2 with h | h <;> omega
          · dsimp only [tag] at htag
            have hfst := (Prod.mk.inj htag).1
            have heq : s2.1 = r₀.1 := by simpa using hfst.symm
            have := hp1.2; omega
        · cases b2
          · dsimp only [tag] at htag
            have hfst := (Prod.mk.inj htag).1
            have hneq : s1.1 ≠ r₀.1 := by simpa using hfst
            have := hp2.2; rcases hp1.2 with h | h <;> omega
          · dsimp only [tag] at htag
            have hfst := (Prod.mk.inj htag).1
            have heq : s1.1 = r₀.1 := by simpa using hfst
            have := hp2.2; omega
        · dsimp only [tag] at htag
          have hidx : i1 = i2 := (Prod.mk.inj htag).2
          have hb : decide (s1.1 = r₀.1) = decide (s2.1 = r₀.1) := (Prod.mk.inj htag).1
          have hs : s1 = s2 := Fin.ext (by
            rcases hp1.2 with h1' | h1' <;> rcases hp2.2 with h2' | h2'
            · omega
            · have : decide (s1.1 = r₀.1) = true := decide_eq_true h1'
              have : decide (s2.1 = r₀.1) = false := decide_eq_false (by omega)
              simp_all
            · have : decide (s1.1 = r₀.1) = false := decide_eq_false (by omega)
              have : decide (s2.1 = r₀.1) = true := decide_eq_true h2'
              simp_all
            · omega)
          rw [hs, hidx]
    simpa using hinj

/-- Designated bundle of `100` parallel edges in `SubEdge G` for edge `e` and internal segment `seg`. -/
def subBundle (e : G.edgeSet) (seg : Fin (qConst - 2)) : Finset (SubEdge G) :=
  univ.image fun idx : Fin 100 => (e, Sum.inr (seg, idx))

/-- Base multigraph `subBase G` for one subdivision-lift step (`Section 6.1`). -/
def subBase (hdeg : ∀ v : V, (univ.filter fun w => G.Adj v w).card ≤ 200) :
    BaseGraph (SubVert G) (SubEdge G) where
  src := subBaseSrc G
  dst := subBaseDst G
  loopless := subBase_loopless G
  deg_le := fun v => by convert subBase_deg_le G hdeg v
  designated D := ∃ (e : G.edgeSet) (seg : Fin (qConst - 2)), D = subBundle G e seg
  des_size D := by
    rintro ⟨e, seg, rfl⟩
    dsimp only [subBundle]
    rw [card_image_of_injective _ (fun _ _ h => (Prod.mk.inj (Sum.inr.inj (Prod.mk.inj h).2)).2),
      card_univ, Fintype.card_fin]
  des_parallel D := by
    rintro ⟨e, seg, rfl⟩ b hb c hc
    rcases mem_image.mp hb with ⟨_, _, rfl⟩
    rcases mem_image.mp hc with ⟨_, _, rfl⟩
    exact ⟨rfl, rfl⟩
  des_disjoint D₁ D₂ := by
    rintro ⟨e₁, s₁, rfl⟩ ⟨e₂, s₂, rfl⟩ hne
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    rcases mem_image.mp hx1 with ⟨i₁, _, rfl⟩
    rcases mem_image.mp hx2 with ⟨i₂, _, heq⟩
    have he : e₂ = e₁ := (Prod.mk.inj heq).1
    have hs : s₂ = s₁ := (Prod.mk.inj (Sum.inr.inj (Prod.mk.inj heq).2)).1
    exact hne (by rw [he, hs])

/-- **One complete subdivision-lift step** (`G_{j+1} ↦ G_j`): applies `BaseGraph.lem_lift` to
`subBase G` and proves ALL Section 6.1 properties simultaneously (`eq:projection`, `eq:expected`,
`eq:det`, bundle expansion, bundle diameter `≤ H L - 2`, fiber diameter `≤ H L`, exact vertex count). -/
structure StepResult (L : ℕ) (parent : LevelData L) where
  child : LevelData L
  w : Lift (SubEdge parent.G) (Fin (2 ^ L))
  child_V_eq : child.V = (SubVert parent.G × Fin (2 ^ L))
  child_G_eq : child.G = (by
    rw [child_V_eq]
    exact liftSimpleGraph (subBase parent.G parent.deg_le) w)
  child_VBase_eq : child.VBase = SubVert parent.G
  child_proj_eq : ∀ z : SubVert parent.G × Fin (2 ^ L),
    (by rw [← child_VBase_eq]; exact child.proj (by rw [child_V_eq]; exact z)) = z.1
  -- Exact vertex count `N_{j-1} = 2^L * (N_j + (q - 1) * e_j)`
  card_V_eq : Fintype.card child.V = 2 ^ L * (Fintype.card parent.V + (qConst - 1) * Fintype.card parent.G.edgeSet)
  -- Bundle expansion for every edge `e` and internal segment `seg`
  bundle_exp : ∀ (e : parent.G.edgeSet) (seg : Fin (qConst - 2)) (X Y : Finset (Fin (2 ^ L))),
    X.card + Y.card ≤ 2 ^ L →
    X.card + Y.card ≤ BaseGraph.cutSize w (subBundle parent.G e seg) X Y
  -- Bundle diameter `≤ H L - 2` inside the bundle subgraph (hence also in `child.G`)
  fiber_diam : ∀ (z : SubVert parent.G) (x y : Fin (2 ^ L)),
    (liftSimpleGraph (subBase parent.G parent.deg_le) w).dist (z, x) (z, y) ≤ HConst * L
  -- Equation `(eq:projection)`
  proj_dist_le : ∀ x y : SubVert parent.G × Fin (2 ^ L),
    (subGraph parent.G).dist x.1 y.1 ≤
      (liftSimpleGraph (subBase parent.G parent.deg_le) w).dist x y ∧
    (liftSimpleGraph (subBase parent.G parent.deg_le) w).dist x y ≤
      (subGraph parent.G).dist x.1 y.1 + HConst * L
  -- Equation `(eq:expected)` & `(eq:det)` via `roundSub parent.G τ x.1`
  round_expected : ∀ x y : SubVert parent.G × Fin (2 ^ L),
    have : Nonempty (Fin qConst) := ⟨⟨0, by have := qConst_ge_four; omega⟩⟩
    (Law.uniform (Fin qConst)).avg (fun τ =>
      (parent.G.dist (roundSub parent.G τ x.1) (roundSub parent.G τ y.1) : ℝ)) ≤
      ((liftSimpleGraph (subBase parent.G parent.deg_le) w).dist x y : ℝ) / (qConst : ℝ)
  round_det : ∀ (τ : Fin qConst) (x y : SubVert parent.G × Fin (2 ^ L)),
    qConst * parent.G.dist (roundSub parent.G τ x.1) (roundSub parent.G τ y.1) ≤
      (liftSimpleGraph (subBase parent.G parent.deg_le) w).dist x y + 2 * qConst ∧
    (liftSimpleGraph (subBase parent.G parent.deg_le) w).dist x y ≤
      qConst * parent.G.dist (roundSub parent.G τ x.1) (roundSub parent.G τ y.1) + HConst * L + 2 * qConst

/-- Existence of a subdivision-lift step `StepResult L parent` for ANY `LevelData L` (`L ≥ 5000`). -/
theorem exists_stepResult (L : ℕ) (hL : 5000 ≤ L) (parent : LevelData L) :
    Nonempty (StepResult L parent) := by
  let BG := subBase parent.G parent.deg_le
  obtain ⟨w, hsp, hexp, hsimp⟩ := BG.lem_lift (F := Fin (2 ^ L)) L hL (Fintype.card_fin _)
  let Glift := liftSimpleGraph BG w
  have hq4 := qConst_ge_four
  -- 1. Every edge `(x, y)` of `subGraph parent.G` lifts from ANY starting fiber point `a : Fin (2^L)`!
  have hlift_edge : ∀ (x y : SubVert parent.G), (subGraph parent.G).Adj x y →
      ∀ a : Fin (2 ^ L), ∃ b : Fin (2 ^ L), Glift.Adj (x, a) (y, b) := by
    intro x y ⟨e, seg, h⟩ a
    have hex_be : ∃ be : SubEdge parent.G,
        BG.src be = layerVert parent.G e ⟨seg.1, by omega⟩ ∧
        BG.dst be = layerVert parent.G e ⟨seg.1 + 1, by omega⟩ := by
      by_cases h0 : seg.1 = 0
      · refine ⟨(e, Sum.inl false), ?_, ?_⟩
        · simp [BG, subBase, subBaseSrc, h0]
        · simp [BG, subBase, subBaseDst, h0]
      · by_cases hq1 : seg.1 = qConst - 1
        · refine ⟨(e, Sum.inl true), ?_, ?_⟩
          · simp [BG, subBase, subBaseSrc, hq1]
          · have hqeq : seg.1 + 1 = qConst := by omega
            simp [BG, subBase, subBaseDst, hqeq]
        · refine ⟨(e, Sum.inr (⟨seg.1 - 1, by omega⟩, 0)), ?_, ?_⟩
          · simp only [BG, subBase, subBaseSrc]
            congr 1; apply Fin.ext; dsimp only; omega
          · simp only [BG, subBase, subBaseDst]
            congr 1; apply Fin.ext; dsimp only; omega
    obtain ⟨be, hsrc, hdst⟩ := hex_be
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨w be a, Or.inl ⟨(be, a), Prod.ext hsrc rfl, Prod.ext hdst rfl⟩⟩
    · exact ⟨(w be).symm a, Or.inr ⟨(be, (w be).symm a), Prod.ext hsrc rfl,
        Prod.ext hdst (Equiv.apply_symm_apply _ _)⟩⟩
  -- 2. Every edge of `Glift` projects to an edge of `subGraph parent.G`!
  have hproj_adj : ∀ u v : SubVert parent.G × Fin (2 ^ L), Glift.Adj u v → (subGraph parent.G).Adj u.1 v.1 := by
    intro u v h
    rcases h with ⟨⟨be, a⟩, rfl, rfl⟩ | ⟨⟨be, a⟩, rfl, rfl⟩
    · exact subBase_endpoints_adj parent.G be
    · exact (subBase_endpoints_adj parent.G be).symm
  -- 3. Every designated bundle has diameter `≤ H L - 2` inside `Glift`, hence every internal fiber has diameter `≤ H L - 2`!
  have hbundle_diam : ∀ (e : parent.G.edgeSet) (seg : Fin (qConst - 2)),
      ∀ (b₁ b₂ : Bool) (x₁ x₂ : Fin (2 ^ L)),
      let v0 := layerVert parent.G e ⟨seg.1 + 1, by omega⟩
      let v1 := layerVert parent.G e ⟨seg.1 + 2, by omega⟩
      Glift.dist (if b₁ then v1 else v0, x₁) (if b₂ then v1 else v0, x₂) ≤ HConst * L - 2 := by
    intro e seg b₁ b₂ x₁ x₂
    let m : Fin 100 → Equiv.Perm (Fin (2 ^ L)) := fun idx => w (e, Sum.inr (seg, idx))
    have hexp_m : ∀ X Y : Finset (Fin (2 ^ L)), X.card + Y.card ≤ Fintype.card (Fin (2 ^ L)) →
        X.card + Y.card ≤ ∑ idx : Fin 100, ∑ x : Fin (2 ^ L), if (x ∈ X ↔ m idx x ∈ Y) then (0 : ℕ) else 1 := by
      intro X Y hXY
      have hcut := hexp (subBundle parent.G e seg) X Y ⟨e, seg, rfl⟩ hXY
      have heq : BaseGraph.cutSize w (subBundle parent.G e seg) X Y =
          ∑ idx : Fin 100, ∑ x : Fin (2 ^ L), if (x ∈ X ↔ m idx x ∈ Y) then (0 : ℕ) else 1 := by
        unfold BaseGraph.cutSize subBundle
        rw [sum_image (fun _ _ _ _ h => (Prod.mk.inj (Sum.inr.inj (Prod.mk.inj h).2)).2)]
        apply sum_congr rfl; intro idx _; apply sum_congr rfl; intro x _; simp [m]
      exact heq ▸ hcut
    have hbd := bundle_connected_and_diam L hL (Fintype.card_fin _) m
      (fun X Y hXY => (hexp_m X Y hXY).trans_eq (sum_congr rfl fun idx _ =>
        sum_congr rfl fun x _ => by by_cases h : (x ∈ X ↔ m idx x ∈ Y) <;> simp [h]))
    let v0 := layerVert parent.G e ⟨seg.1 + 1, by omega⟩
    let v1 := layerVert parent.G e ⟨seg.1 + 2, by omega⟩
    let φ : Bool × Fin (2 ^ L) → SubVert parent.G × Fin (2 ^ L) := fun p => (if p.1 then v1 else v0, p.2)
    have hφ_adj : ∀ p q : Bool × Fin (2 ^ L),
        ((p.1 = false ∧ q.1 = true ∧ ∃ idx : Fin 100, m idx p.2 = q.2) ∨
         (p.1 = true ∧ q.1 = false ∧ ∃ idx : Fin 100, m idx q.2 = p.2)) →
        Glift.Adj (φ p) (φ q) := by
      rintro ⟨bp, xp⟩ ⟨bq, xq⟩ (⟨rfl, rfl, idx, rfl⟩ | ⟨rfl, rfl, idx, rfl⟩)
      · exact Or.inl ⟨((e, Sum.inr (seg, idx)), xp), rfl, rfl⟩
      · exact Or.inr ⟨((e, Sum.inr (seg, idx)), xq), rfl, rfl⟩
    let GB : SimpleGraph (Bool × Fin (2 ^ L)) :=
      { Adj := fun p q =>
          (p.1 = false ∧ q.1 = true ∧ ∃ idx : Fin 100, m idx p.2 = q.2) ∨
          (p.1 = true ∧ q.1 = false ∧ ∃ idx : Fin 100, m idx q.2 = p.2)
        symm := ⟨fun _ _ h => by
          rcases h with ⟨h1, h2, idx, h3⟩ | ⟨h1, h2, idx, h3⟩
          · exact Or.inr ⟨h2, h1, idx, h3⟩
          · exact Or.inl ⟨h2, h1, idx, h3⟩⟩
        loopless := ⟨fun _ h => by rcases h with ⟨h1, h2, _⟩ | ⟨h1, h2, _⟩ <;> rw [h1] at h2 <;> cases h2⟩ }
    obtain ⟨wb, hwb⟩ := (hbd.1.preconnected (b₁, x₁) (b₂, x₂)).exists_walk_length_eq_dist
    let hhom : GB →g Glift := ⟨φ, fun h => hφ_adj _ _ h⟩
    have hle := Glift.dist_le (wb.map hhom)
    rw [SimpleGraph.Walk.length_map, hwb] at hle
    exact hle.trans (hbd.2 (b₁, x₁) (b₂, x₂))
  -- 3b. Every fiber `(z, x) ~ (z, y)` is connected AND has distance `≤ H L` in `Glift`!
  have hbundle_reach : ∀ (e : parent.G.edgeSet) (seg : Fin (qConst - 2)) (b₁ b₂ : Bool) (x₁ x₂ : Fin (2 ^ L)),
      let v0 := layerVert parent.G e ⟨seg.1 + 1, by omega⟩
      let v1 := layerVert parent.G e ⟨seg.1 + 2, by omega⟩
      Glift.Reachable (if b₁ then v1 else v0, x₁) (if b₂ then v1 else v0, x₂) := by
    intro e seg b₁ b₂ x₁ x₂
    let m : Fin 100 → Equiv.Perm (Fin (2 ^ L)) := fun idx => w (e, Sum.inr (seg, idx))
    have hexp_m : ∀ X Y : Finset (Fin (2 ^ L)), X.card + Y.card ≤ Fintype.card (Fin (2 ^ L)) →
        X.card + Y.card ≤ ∑ idx : Fin 100, ∑ x : Fin (2 ^ L), if (x ∈ X ↔ m idx x ∈ Y) then (0 : ℕ) else 1 := by
      intro X Y hXY
      have hcut := hexp (subBundle parent.G e seg) X Y ⟨e, seg, rfl⟩ hXY
      have heq : BaseGraph.cutSize w (subBundle parent.G e seg) X Y =
          ∑ idx : Fin 100, ∑ x : Fin (2 ^ L), if (x ∈ X ↔ m idx x ∈ Y) then (0 : ℕ) else 1 := by
        unfold BaseGraph.cutSize subBundle
        rw [sum_image (fun _ _ _ _ h => (Prod.mk.inj (Sum.inr.inj (Prod.mk.inj h).2)).2)]
        apply sum_congr rfl; intro idx _; apply sum_congr rfl; intro x _; simp [m]
      exact heq ▸ hcut
    have hbd := bundle_connected_and_diam L hL (Fintype.card_fin _) m
      (fun X Y hXY => (hexp_m X Y hXY).trans_eq (sum_congr rfl fun idx _ =>
        sum_congr rfl fun x _ => by by_cases h : (x ∈ X ↔ m idx x ∈ Y) <;> simp [h]))
    obtain ⟨wb⟩ := hbd.1.preconnected (b₁, x₁) (b₂, x₂)
    let v0 := layerVert parent.G e ⟨seg.1 + 1, by omega⟩
    let v1 := layerVert parent.G e ⟨seg.1 + 2, by omega⟩
    let GB : SimpleGraph (Bool × Fin (2 ^ L)) :=
      { Adj := fun p q =>
          (p.1 = false ∧ q.1 = true ∧ ∃ idx : Fin 100, m idx p.2 = q.2) ∨
          (p.1 = true ∧ q.1 = false ∧ ∃ idx : Fin 100, m idx q.2 = p.2)
        symm := ⟨fun _ _ h => by
          rcases h with ⟨h1, h2, idx, h3⟩ | ⟨h1, h2, idx, h3⟩
          · exact Or.inr ⟨h2, h1, idx, h3⟩
          · exact Or.inl ⟨h2, h1, idx, h3⟩⟩
        loopless := ⟨fun _ h => by rcases h with ⟨h1, h2, _⟩ | ⟨h1, h2, _⟩ <;> rw [h1] at h2 <;> cases h2⟩ }
    let hhom : GB →g Glift :=
      ⟨fun p => (if p.1 then v1 else v0, p.2), by
        rintro ⟨bp, xp⟩ ⟨bq, xq⟩ (⟨rfl, rfl, idx, rfl⟩ | ⟨rfl, rfl, idx, rfl⟩)
        · exact Or.inl ⟨((e, Sum.inr (seg, idx)), xp), rfl, rfl⟩
        · exact Or.inr ⟨((e, Sum.inr (seg, idx)), xq), rfl, rfl⟩⟩
    exact ⟨wb.map hhom⟩
  have hfiber_reach_and_diam : ∀ (z : SubVert parent.G) (x y : Fin (2 ^ L)),
      Glift.Reachable (z, x) (z, y) ∧ Glift.dist (z, x) (z, y) ≤ HConst * L := by
    intro z x y
    rcases z with v | ⟨e, r⟩
    · obtain ⟨w_v, hvw⟩ := parent.no_iso v
      let e : parent.G.edgeSet := ⟨s(v, w_v), hvw⟩
      rcases Sym2.eq_iff.mp (edgeOrient_eq parent.G e) with ⟨h1, _⟩ | ⟨_, h2⟩
      · let be : SubEdge parent.G := (e, Sum.inl false)
        have hsrc : BG.src be = Sum.inl v := by simp [BG, subBase, subBaseSrc, layerVert, be, h1]
        have hdst : BG.dst be = layerVert parent.G e ⟨1, by omega⟩ := rfl
        have ha1 : Glift.Adj (Sum.inl v, x) (layerVert parent.G e ⟨1, by omega⟩, w be x) :=
          Or.inl ⟨(be, x), Prod.ext hsrc rfl, Prod.ext hdst rfl⟩
        have ha2 : Glift.Adj (Sum.inl v, y) (layerVert parent.G e ⟨1, by omega⟩, w be y) :=
          Or.inl ⟨(be, y), Prod.ext hsrc rfl, Prod.ext hdst rfl⟩
        have hmid_r := hbundle_reach e ⟨0, by omega⟩ false false (w be x) (w be y)
        simp only [Bool.false_eq_true, ite_false] at hmid_r
        have hmid_d := hbundle_diam e ⟨0, by omega⟩ false false (w be x) (w be y)
        simp only [Bool.false_eq_true, ite_false] at hmid_d
        obtain ⟨wm, hwm⟩ := hmid_r.exists_walk_length_eq_dist
        let wtot : Glift.Walk (Sum.inl v, x) (Sum.inl v, y) :=
          SimpleGraph.Walk.cons ha1 (wm.concat ha2.symm)
        refine ⟨⟨wtot⟩, (Glift.dist_le wtot).trans ?_⟩
        dsimp only [wtot]
        rw [SimpleGraph.Walk.length_cons, SimpleGraph.Walk.length_concat, hwm]
        unfold HConst at hmid_d ⊢; omega
      · let be : SubEdge parent.G := (e, Sum.inl true)
        have hdst : BG.dst be = Sum.inl v := by
          simp [BG, subBase, subBaseDst, layerVert, be, show qConst ≠ 0 by omega, h2]
        have hsrc : BG.src be = layerVert parent.G e ⟨qConst - 1, by omega⟩ := rfl
        have ha1 : Glift.Adj (Sum.inl v, x) (layerVert parent.G e ⟨qConst - 1, by omega⟩, (w be).symm x) :=
          Or.inr ⟨(be, (w be).symm x), Prod.ext hsrc rfl, Prod.ext hdst (Equiv.apply_symm_apply _ _)⟩
        have ha2 : Glift.Adj (Sum.inl v, y) (layerVert parent.G e ⟨qConst - 1, by omega⟩, (w be).symm y) :=
          Or.inr ⟨(be, (w be).symm y), Prod.ext hsrc rfl, Prod.ext hdst (Equiv.apply_symm_apply _ _)⟩
        have hidx : (⟨(qConst - 3) + 2, by omega⟩ : Fin (qConst + 1)) = ⟨qConst - 1, by omega⟩ :=
          Fin.ext (by dsimp only; omega)
        have hmid_r := hbundle_reach e ⟨qConst - 3, by omega⟩ true true ((w be).symm x) ((w be).symm y)
        simp only [ite_true, hidx] at hmid_r
        have hmid_d := hbundle_diam e ⟨qConst - 3, by omega⟩ true true ((w be).symm x) ((w be).symm y)
        simp only [ite_true, hidx] at hmid_d
        obtain ⟨wm, hwm⟩ := hmid_r.exists_walk_length_eq_dist
        let wtot : Glift.Walk (Sum.inl v, x) (Sum.inl v, y) :=
          SimpleGraph.Walk.cons ha1 (wm.concat ha2.symm)
        refine ⟨⟨wtot⟩, (Glift.dist_le wtot).trans ?_⟩
        dsimp only [wtot]
        rw [SimpleGraph.Walk.length_cons, SimpleGraph.Walk.length_concat, hwm]
        unfold HConst at hmid_d ⊢; omega
    · have hlayer : layerVert parent.G e ⟨r.1 + 1, by omega⟩ = Sum.inr (e, r) := by
        simp only [layerVert, Nat.add_eq_zero_iff, one_ne_zero, and_false, dite_false,
          show r.1 + 1 ≠ qConst by omega, Nat.add_sub_cancel]
      by_cases hr : r.1 < qConst - 2
      · have hmid_r := hbundle_reach e ⟨r.1, hr⟩ false false x y
        have hmid_d := hbundle_diam e ⟨r.1, hr⟩ false false x y
        simp only [Bool.false_eq_true, ite_false, hlayer] at hmid_r hmid_d
        exact ⟨hmid_r, by omega⟩
      · have hreq : r.1 = qConst - 2 := by omega
        have hidx : (⟨(qConst - 3) + 2, by omega⟩ : Fin (qConst + 1)) = ⟨r.1 + 1, by omega⟩ :=
          Fin.ext (by dsimp only; omega)
        have hmid_r := hbundle_reach e ⟨qConst - 3, by omega⟩ true true x y
        have hmid_d := hbundle_diam e ⟨qConst - 3, by omega⟩ true true x y
        simp only [ite_true, hidx, hlayer] at hmid_r hmid_d
        exact ⟨hmid_r, by omega⟩
  have hfiber_diam : ∀ (z : SubVert parent.G) (x y : Fin (2 ^ L)), Glift.dist (z, x) (z, y) ≤ HConst * L :=
    fun z x y => (hfiber_reach_and_diam z x y).2
  -- 5. Connectivity of `Glift` and Equation `(eq:projection)`!
  have hlift_walk : ∀ {a b : SubVert parent.G} (p : (subGraph parent.G).Walk a b) (fa : Fin (2 ^ L)),
      ∃ (fb : Fin (2 ^ L)) (p' : Glift.Walk (a, fa) (b, fb)), p'.length = p.length := by
    intro a b p
    induction p with
    | nil => intro fa; exact ⟨fa, SimpleGraph.Walk.nil, rfl⟩
    | @cons a b c hab rest ih =>
      intro fa
      obtain ⟨fb, hstep⟩ := hlift_edge a b hab fa
      obtain ⟨fc, prest, hlen⟩ := ih fb
      exact ⟨fc, SimpleGraph.Walk.cons hstep prest, by simp [hlen]⟩
  have hsub_conn := subGraph_connected parent.G parent.conn
  have hGlift_conn : Glift.Connected := by
    have : Nonempty (SubVert parent.G × Fin (2 ^ L)) :=
      ⟨(Sum.inl parent.conn.nonempty.some, ⟨0, by positivity⟩)⟩
    refine ⟨fun u v => ?_⟩
    obtain ⟨p⟩ := hsub_conn.preconnected u.1 v.1
    obtain ⟨fv, p', _⟩ := hlift_walk p u.2
    exact SimpleGraph.Reachable.trans ⟨p'⟩ (hfiber_reach_and_diam v.1 fv v.2).1
  have hproj_dist : ∀ x y : SubVert parent.G × Fin (2 ^ L),
      (subGraph parent.G).dist x.1 y.1 ≤ Glift.dist x y ∧
      Glift.dist x y ≤ (subGraph parent.G).dist x.1 y.1 + HConst * L := by
    intro x y
    constructor
    · obtain ⟨p, hp⟩ := (hGlift_conn.preconnected x y).exists_walk_length_eq_dist
      let hom : Glift →g subGraph parent.G := ⟨Prod.fst, fun h => hproj_adj _ _ h⟩
      have hle := (subGraph parent.G).dist_le (p.map hom)
      rwa [SimpleGraph.Walk.length_map, hp] at hle
    · obtain ⟨p, hp⟩ := (hsub_conn.preconnected x.1 y.1).exists_walk_length_eq_dist
      obtain ⟨fy, p', hp'⟩ := hlift_walk p x.2
      have h1 : Glift.dist x (y.1, fy) ≤ (subGraph parent.G).dist x.1 y.1 :=
        (Glift.dist_le p').trans_eq (hp'.trans hp)
      have h2 : Glift.dist (y.1, fy) y ≤ HConst * L := hfiber_diam y.1 fy y.2
      have htri := simpleGraph_dist_triangle hGlift_conn x (y.1, fy) y
      omega
  have hdeg_lift : ∀ v : SubVert parent.G × Fin (2 ^ L), (univ.filter fun u => Glift.Adj v u).card ≤ 200 :=
    liftSimpleGraph_deg_le BG w
  let child : LevelData L :=
    { V := SubVert parent.G × Fin (2 ^ L)
      G := Glift
      conn := hGlift_conn
      deg_le := hdeg_lift
      no_iso := fun x => by
        have hne : ∃ y : SubVert parent.G, (subGraph parent.G).Adj x.1 y := by
          rcases x.1 with v | ⟨e, r⟩
          · obtain ⟨wv, hvw⟩ := parent.no_iso v
            let e : parent.G.edgeSet := ⟨s(v, wv), hvw⟩
            rcases Sym2.eq_iff.mp (edgeOrient_eq parent.G e) with ⟨h1, _⟩ | ⟨_, h2⟩
            · refine ⟨layerVert parent.G e ⟨1, by omega⟩, e, ⟨0, by omega⟩, Or.inl ⟨?_, rfl⟩⟩
              simp [layerVert, h1]
            · refine ⟨layerVert parent.G e ⟨qConst - 1, by omega⟩, e, ⟨qConst - 1, by omega⟩, Or.inr ⟨?_, rfl⟩⟩
              have hq1 : (⟨qConst - 1 + 1, by omega⟩ : Fin (qConst + 1)) = ⟨qConst, by omega⟩ :=
                Fin.ext (by dsimp only; omega)
              rw [hq1]; simp [layerVert, show qConst ≠ 0 by omega, h2]
          · refine ⟨layerVert parent.G e ⟨r.1 + 2, by omega⟩, e, ⟨r.1 + 1, by omega⟩, Or.inl ⟨?_, rfl⟩⟩
            simp only [layerVert, Nat.add_eq_zero_iff, one_ne_zero, and_false, dite_false,
              show r.1 + 1 ≠ qConst by omega, Nat.add_sub_cancel]
        obtain ⟨y, hxy⟩ := hne
        obtain ⟨fy, hadj⟩ := hlift_edge x.1 y hxy x.2
        exact ⟨(y, fy), hadj⟩
      card_E_le := card_edgeSet_le_of_deg_le Glift hdeg_lift
      VBase := SubVert parent.G
      proj := Prod.fst
      fiber_card := fun b => by
        have h1 : (univ.image (fun x : Fin (2 ^ L) => (b, x))).card = 2 ^ L := by
          rw [card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2), card_univ, Fintype.card_fin]
        have h2 : (univ.filter fun v : SubVert parent.G × Fin (2 ^ L) => v.1 = b).card =
            (univ.image (fun x : Fin (2 ^ L) => (b, x))).card :=
          Finset.card_bij (fun v _ => v)
            (fun ⟨b', x⟩ hv => by simpa [eq_comm] using (mem_filter.mp hv).2)
            (fun _ _ _ _ h => h)
            (fun v hv => by rcases mem_image.mp hv with ⟨x, _, rfl⟩; exact ⟨(b, x), mem_filter.mpr ⟨mem_univ _, rfl⟩, rfl⟩)
        convert h2.trans h1 using 2; ext v; simp
      sparse := fun U hU hcap => by
        have hcap' : BaseGraph.cap U := fun b => by
          rw [Fintype.card_fin]
          convert hcap b using 2
        convert hsp U hU hcap' using 2
        convert liftSimpleGraph_induced_card BG w hsimp U }
  refine ⟨{
    child := child
    w := w
    child_V_eq := rfl
    child_G_eq := rfl
    child_VBase_eq := rfl
    child_proj_eq := fun _ => rfl
    card_V_eq := by
      change Fintype.card (SubVert parent.G × Fin (2 ^ L)) = _
      simp only [SubVert, Fintype.card_prod, Fintype.card_sum, Fintype.card_fin]
      ring
    bundle_exp := fun e seg X Y hXY => hexp (subBundle parent.G e seg) X Y ⟨e, seg, rfl⟩ (by simpa using hXY)
    fiber_diam := hfiber_diam
    proj_dist_le := hproj_dist
    round_expected := fun x y => by
      have h1 := roundSub_expected_dist parent.G parent.conn x.1 y.1
      have h2 : ((subGraph parent.G).dist x.1 y.1 : ℝ) ≤ (Glift.dist x y : ℝ) := by
        exact_mod_cast (hproj_dist x y).1
      exact h1.trans (div_le_div_of_nonneg_right h2 (by positivity))
    round_det := fun τ x y => by
      have hc := subGraph_corner_dist parent.G parent.conn (roundSub parent.G τ x.1) (roundSub parent.G τ y.1)
      have dx := roundSub_disp_le parent.G τ x.1
      have dy := roundSub_disp_le parent.G τ y.1
      have htri1 : (subGraph parent.G).dist (Sum.inl (roundSub parent.G τ x.1)) (Sum.inl (roundSub parent.G τ y.1)) ≤
          (subGraph parent.G).dist x.1 y.1 + 2 * qConst := by
        have t1 := simpleGraph_dist_triangle hsub_conn (Sum.inl (roundSub parent.G τ x.1)) x.1 (Sum.inl (roundSub parent.G τ y.1))
        have t2 := simpleGraph_dist_triangle hsub_conn x.1 y.1 (Sum.inl (roundSub parent.G τ y.1))
        have hcomm : (subGraph parent.G).dist (Sum.inl (roundSub parent.G τ x.1)) x.1 =
            (subGraph parent.G).dist x.1 (Sum.inl (roundSub parent.G τ x.1)) := SimpleGraph.dist_comm
        omega
      have htri2 : (subGraph parent.G).dist x.1 y.1 ≤
          (subGraph parent.G).dist (Sum.inl (roundSub parent.G τ x.1)) (Sum.inl (roundSub parent.G τ y.1)) + 2 * qConst := by
        have t1 := simpleGraph_dist_triangle hsub_conn x.1 (Sum.inl (roundSub parent.G τ x.1)) y.1
        have t2 := simpleGraph_dist_triangle hsub_conn (Sum.inl (roundSub parent.G τ x.1)) (Sum.inl (roundSub parent.G τ y.1)) y.1
        have hcomm : (subGraph parent.G).dist (Sum.inl (roundSub parent.G τ y.1)) y.1 =
            (subGraph parent.G).dist y.1 (Sum.inl (roundSub parent.G τ y.1)) := SimpleGraph.dist_comm
        omega
      have hp := hproj_dist x y
      change qConst * parent.G.dist (roundSub parent.G τ x.1) (roundSub parent.G τ y.1) ≤ Glift.dist x y + 2 * qConst ∧
        Glift.dist x y ≤ qConst * parent.G.dist (roundSub parent.G τ x.1) (roundSub parent.G τ y.1) + HConst * L + 2 * qConst
      omega }⟩

end SubLiftStep

/-! ### Full Hierarchy `G_t, G_{t-1}, ..., G_0` and Envelope Bounds -/

/-- Recursive tower of `k` subdivision-lift steps starting from `G_t` (`k = 0`). -/
def towerLevel (L : ℕ) (hL : 5000 ≤ L) : ℕ → LevelData L
  | 0 => (exists_topLevel L hL).some.level
  | k + 1 => (exists_stepResult L hL (towerLevel L hL k)).some.child

def towerStep (L : ℕ) (hL : 5000 ≤ L) (k : ℕ) : StepResult L (towerLevel L hL k) :=
  (exists_stepResult L hL (towerLevel L hL k)).some

theorem towerLevel_zero_card (L : ℕ) (hL : 5000 ≤ L) :
    Fintype.card (towerLevel L hL 0).V = 2 * 2 ^ L := by
  have h1 := Fintype.card_congr (Equiv.cast (exists_topLevel L hL).some.level_V_eq)
  change Fintype.card (exists_topLevel L hL).some.level.V = 2 * 2 ^ L
  rw [h1, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin]

theorem towerLevel_succ_card_bounds (L : ℕ) (hL : 5000 ≤ L) (k : ℕ) :
    2 ^ L * Fintype.card (towerLevel L hL k).V ≤ Fintype.card (towerLevel L hL (k + 1)).V ∧
    Fintype.card (towerLevel L hL (k + 1)).V ≤
      2 ^ L * (1 + qConst * dConst) * Fintype.card (towerLevel L hL k).V := by
  have hcard := (towerStep L hL k).card_V_eq
  have hE := (towerLevel L hL k).card_E_le
  change Fintype.card (towerStep L hL k).child.V = _ at hcard
  change 2 ^ L * Fintype.card (towerLevel L hL k).V ≤ Fintype.card (towerStep L hL k).child.V ∧
    Fintype.card (towerStep L hL k).child.V ≤ _
  rw [hcard]
  constructor
  · exact Nat.mul_le_mul_left _ (Nat.le_add_right _ _)
  · have h1 : Fintype.card (towerLevel L hL k).V + (qConst - 1) * Fintype.card (towerLevel L hL k).G.edgeSet ≤
        (1 + qConst * dConst) * Fintype.card (towerLevel L hL k).V := by
      have h2 : (qConst - 1) * Fintype.card (towerLevel L hL k).G.edgeSet ≤
          qConst * (dConst * Fintype.card (towerLevel L hL k).V) := by
        calc (qConst - 1) * Fintype.card (towerLevel L hL k).G.edgeSet
            ≤ qConst * Fintype.card (towerLevel L hL k).G.edgeSet := Nat.mul_le_mul_right _ (Nat.sub_le _ _)
          _ ≤ qConst * (dConst * Fintype.card (towerLevel L hL k).V) := Nat.mul_le_mul_left _ hE
      have h3 : (1 + qConst * dConst) * Fintype.card (towerLevel L hL k).V =
          Fintype.card (towerLevel L hL k).V + qConst * (dConst * Fintype.card (towerLevel L hL k).V) := by ring
      omega
    calc 2 ^ L * (Fintype.card (towerLevel L hL k).V + (qConst - 1) * Fintype.card (towerLevel L hL k).G.edgeSet)
        ≤ 2 ^ L * ((1 + qConst * dConst) * Fintype.card (towerLevel L hL k).V) := Nat.mul_le_mul_left _ h1
      _ = 2 ^ L * (1 + qConst * dConst) * Fintype.card (towerLevel L hL k).V := by ring

/-- Exact vertex envelope of `G_0 = towerLevel L hL (heightOfL L)` (Section 8.5):
`2 n^{t+1} ≤ N_0 ≤ U(L) = 2 n [n (1 + q d)]^t`. -/
theorem towerLevel_envelope (L : ℕ) (hL : 5000 ≤ L) (k : ℕ) :
    2 * (2 ^ L) ^ (k + 1) ≤ Fintype.card (towerLevel L hL k).V ∧
    Fintype.card (towerLevel L hL k).V ≤ 2 * (2 ^ L) * ((2 ^ L) * (1 + qConst * dConst)) ^ k := by
  induction k with
  | zero =>
    rw [towerLevel_zero_card L hL]
    simp
  | succ k ih =>
    have hstep := towerLevel_succ_card_bounds L hL k
    constructor
    · calc 2 * (2 ^ L) ^ (k + 1 + 1)
          = 2 ^ L * (2 * (2 ^ L) ^ (k + 1)) := by ring
        _ ≤ 2 ^ L * Fintype.card (towerLevel L hL k).V := Nat.mul_le_mul_left _ ih.1
        _ ≤ Fintype.card (towerLevel L hL (k + 1)).V := hstep.1
    · calc Fintype.card (towerLevel L hL (k + 1)).V
          ≤ 2 ^ L * (1 + qConst * dConst) * Fintype.card (towerLevel L hL k).V := hstep.2
        _ ≤ 2 ^ L * (1 + qConst * dConst) * (2 * 2 ^ L * (2 ^ L * (1 + qConst * dConst)) ^ k) :=
            Nat.mul_le_mul_left _ ih.2
        _ = 2 * 2 ^ L * (2 ^ L * (1 + qConst * dConst)) ^ (k + 1) := by ring

end ZeroExt
