module
public import ZeroExt.Law
public import ZeroExt.LP
public import Mathlib.Analysis.Convex.Caratheodory
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Topology.Algebra.Module.FiniteDimension

@[expose] public section
noncomputable section
namespace ZeroExt
open Finset
open scoped Classical

/-! ### Part 1: Finite Random Partitions -/

/-- A finite random partition of a finite vertex set `V` represented by integer part labels. -/
structure RandomPartition (V : Type) where
  Ω : Type
  [fintypeΩ : Fintype Ω]
  law : Law Ω
  part : Ω → V → ℕ

attribute [instance] RandomPartition.fintypeΩ

namespace RandomPartition

/-- Separation probability of two vertices under a random partition. -/
def sepProb {V : Type} (P : RandomPartition V) (x y : V) : ℝ :=
  P.law.prob fun ω => P.part ω x ≠ P.part ω y

theorem sepProb_nonneg {V : Type} (P : RandomPartition V) (x y : V) : 0 ≤ P.sepProb x y :=
  P.law.prob_nonneg _

theorem sepProb_le_one {V : Type} (P : RandomPartition V) (x y : V) : P.sepProb x y ≤ 1 :=
  P.law.prob_le_one _

theorem sepProb_refl {V : Type} (P : RandomPartition V) (x : V) : P.sepProb x x = 0 := by
  simp [sepProb, Law.prob, bit]

theorem sepProb_symm {V : Type} (P : RandomPartition V) (x y : V) : P.sepProb x y = P.sepProb y x := by
  unfold sepProb Law.prob; congr 1; funext ω; simp [ne_comm]

theorem sepProb_tri {V : Type} (P : RandomPartition V) (x y z : V) :
    P.sepProb x z ≤ P.sepProb x y + P.sepProb y z := by
  calc P.sepProb x z
      ≤ P.law.prob (fun ω => P.part ω x ≠ P.part ω y ∨ P.part ω y ≠ P.part ω z) :=
        P.law.prob_mono fun ω h => by by_contra hc; push Not at hc; exact h (hc.1.trans hc.2)
    _ ≤ P.sepProb x y + P.sepProb y z := P.law.prob_or_le _ _

/-- Separation probability along a walk is at most the sum of edge separation probabilities. -/
theorem sepProb_walk_le {V : Type} (P : RandomPartition V) {G : SimpleGraph V}
    {c : ℝ} (hc : 0 ≤ c) (hedge : ∀ u v, G.Adj u v → P.sepProb u v ≤ c) :
    ∀ {u v : V} (w : G.Walk u v), P.sepProb u v ≤ c * (w.length : ℝ)
  | u, _, .nil => by simp [sepProb_refl]
  | u, v, .cons (v := w) huw q => by
    have h1 := P.sepProb_tri u w v
    have h2 := hedge u w huw
    have h3 := P.sepProb_walk_le hc hedge q
    simp only [SimpleGraph.Walk.length_cons, Nat.cast_add, Nat.cast_one]
    linarith

/-- Pullback of a random partition along a deterministic map `f : U → V`. -/
def comap {U V : Type} (P : RandomPartition V) (f : U → V) : RandomPartition U where
  Ω := P.Ω
  law := P.law
  part ω u := P.part ω (f u)

/-- Indicator-sum identity for Section 8.2 (`eq:cuts`): for any fixed realization, the separation
indicator is half the sum over all realized part IDs of `|1_{part x = c} - 1_{part y = c}|`. -/
theorem sep_eq_half_sum_indicators {V : Type} [Fintype V] (part : V → ℕ) (x y : V) :
    bit (part x ≠ part y) =
      (1 / 2 : ℝ) * ∑ c ∈ (univ : Finset V).image part, |bit (part x = c) - bit (part y = c)| := by
  let Im := (univ : Finset V).image part
  have hx : part x ∈ Im := mem_image_of_mem part (mem_univ x)
  have hy : part y ∈ Im := mem_image_of_mem part (mem_univ y)
  by_cases hxy : part x = part y
  · rw [hxy]
    have hsum : ∑ c ∈ Im, |bit (part y = c) - bit (part y = c)| = 0 :=
      sum_eq_zero fun c _ => by simp
    rw [hsum]; simp [bit]
  · have hzero : ∀ c ∈ Im, c ≠ part x → c ≠ part y → |bit (part x = c) - bit (part y = c)| = 0 := by
      intro c _ h1 h2; simp [bit, Ne.symm h1, Ne.symm h2]
    have hsum : ∑ c ∈ Im, |bit (part x = c) - bit (part y = c)| = 2 := by
      rw [← add_sum_erase Im _ hx]
      have hy_er : part y ∈ Im.erase (part x) := mem_erase.mpr ⟨Ne.symm hxy, hy⟩
      rw [← add_sum_erase (Im.erase (part x)) _ hy_er]
      have hrest : ∑ c ∈ (Im.erase (part x)).erase (part y), |bit (part x = c) - bit (part y = c)| = 0 :=
        sum_eq_zero fun c hc => hzero c (mem_of_mem_erase (mem_of_mem_erase hc))
          (mem_erase.mp (mem_of_mem_erase hc)).1 (mem_erase.mp hc).1
      rw [hrest, add_zero]
      simp [bit, hxy, Ne.symm hxy]
      norm_num
    rw [hsum]; simp [bit, hxy]

end RandomPartition

/-! ### Part 2: Sparsity, Subgraphs from Edge Sets, and Kruskal's Greedy Forest -/

section ForestsFromSparsity

variable {V : Type} [Fintype V]

/-- Subgraph of `G` with edge set `F : Finset G.edgeSet`. -/
def edgeSubgraph (G : SimpleGraph V) (F : Finset G.edgeSet) : SimpleGraph V where
  Adj u v := ∃ h : G.Adj u v, (⟨s(u, v), G.mem_edgeSet.mpr h⟩ : G.edgeSet) ∈ F
  symm := ⟨fun _ _ ⟨h, hm⟩ => ⟨h.symm, by simpa [Sym2.eq_swap] using hm⟩⟩
  loopless := ⟨fun _ ⟨h, _⟩ => G.loopless.irrefl _ h⟩

omit [Fintype V] in
theorem edgeSubgraph_le (G : SimpleGraph V) (F : Finset G.edgeSet) :
    edgeSubgraph G F ≤ G := fun _ _ ⟨h, _⟩ => h

omit [Fintype V] in
theorem edgeSubgraph_mono (G : SimpleGraph V) {F₁ F₂ : Finset G.edgeSet} (hsub : F₁ ⊆ F₂) :
    edgeSubgraph G F₁ ≤ edgeSubgraph G F₂ := fun _ _ ⟨h, hm⟩ => ⟨h, hsub hm⟩

/-- The edges of `G` with both endpoints inside a vertex subset `U : Finset V`. -/
def spanEdges (G : SimpleGraph V) (U : Finset V) : Finset G.edgeSet :=
  univ.filter fun e : G.edgeSet => ∀ v ∈ e.1, v ∈ U

/-- Sparsity condition of Section 7.1: every nonempty vertex set `U` spans at most `α (|U| - 1)` edges. -/
def IsSparse (G : SimpleGraph V) (α : ℝ) : Prop :=
  ∀ U : Finset V, U.Nonempty → ((spanEdges G U).card : ℝ) ≤ α * ((U.card : ℝ) - 1)

/-- Number of connected components of a simple graph on a finite vertex type. -/
def numGraphComps (H : SimpleGraph V) : ℕ :=
  Fintype.card (Quotient H.reachableSetoid)

/-- Adding an edge between two vertices in DIFFERENT components of `H` preserves acyclicity
and decreases `numGraphComps` by exactly `1`. -/
private theorem add_bridge_acyclic_and_comps (G : SimpleGraph V) (F : Finset G.edgeSet)
    (e : G.edgeSet) (_heF : e ∉ F) {a b : V} (he : e.1 = s(a, b))
    (hacyc : (edgeSubgraph G F).IsAcyclic)
    (hdisc : ¬ (edgeSubgraph G F).Reachable a b) :
    (edgeSubgraph G (insert e F)).IsAcyclic ∧
    numGraphComps (edgeSubgraph G (insert e F)) + 1 = numGraphComps (edgeSubgraph G F) := by
  let H := edgeSubgraph G F
  let H' := edgeSubgraph G (insert e F)
  have hle : H ≤ H' := edgeSubgraph_mono G (subset_insert e F)
  have hab : a ≠ b := G.ne_of_adj (G.mem_edgeSet.mp (he ▸ e.2))
  have hadj_e : H'.Adj a b := by
    have hG : G.Adj a b := G.mem_edgeSet.mp (he ▸ e.2)
    refine ⟨hG, mem_insert.mpr (Or.inl ?_)⟩
    exact Subtype.ext he.symm
  have hadj_iff : ∀ u v : V, H'.Adj u v ↔ H.Adj u v ∨ s(u, v) = s(a, b) := by
    intro u v
    constructor
    · rintro ⟨hG, hm⟩
      rcases mem_insert.mp hm with hEq | hIn
      · exact Or.inr ((congrArg Subtype.val hEq).trans he)
      · exact Or.inl ⟨hG, hIn⟩
    · rintro (h | hEq)
      · exact hle h
      · have hG : G.Adj u v := G.mem_edgeSet.mp (hEq ▸ he ▸ e.2)
        exact ⟨hG, mem_insert.mpr (Or.inl (Subtype.ext (hEq.trans he.symm)))⟩
  -- 1. Acyclicity: any cycle in `H'` avoiding `s(a, b)` is a cycle in `H` (impossible);
  --    any cycle using `s(a, b)` gives a walk in `H` between `a` and `b` (impossible)!
  have hacyc' : H'.IsAcyclic := by
    intro v c hc
    by_cases hmem : s(a, b) ∈ c.edges
    · -- Walk `c` uses `s(a, b)` exactly once (since `c.IsCycle` implies `c.edges.Nodup`),
      -- so deleting that edge from `c` leaves a walk in `H` between `a` and `b`!
      -- Rotate `c` so it starts with edge `s(a, b)`!
      have htrail := hc.isTrail
      -- Walk induction: any trail `p` containing `s(a, b)` splits into `p₁` (avoiding `s(a,b)`) + edge + `p₂` (avoiding `s(a,b)`)!
      have hsplit : ∀ {x y : V} (p : H'.Walk x y), p.edges.Nodup → s(a, b) ∈ p.edges →
          (H.Reachable x a ∧ H.Reachable b y) ∨ (H.Reachable x b ∧ H.Reachable a y) := by
        intro x y p
        induction p with
        | nil => intro _ hm; simp at hm
        | @cons x y z hxy q ih =>
          intro hnd hm
          rw [SimpleGraph.Walk.edges_cons, List.nodup_cons] at hnd
          rw [SimpleGraph.Walk.edges_cons, List.mem_cons] at hm
          rcases hm with hEq | hIn
          · -- First edge IS `s(a, b)`, so `q` has NO `s(a, b)` edge hence lives in `H`!
            have hqH : H.Reachable y z := by
              have hno : ∀ {u w : V} (wl : H'.Walk u w), s(a, b) ∉ wl.edges → H.Reachable u w := by
                intro u w wl
                induction wl with
                | nil => intro _; exact SimpleGraph.Reachable.refl _
                | @cons u w t huw rest ihr =>
                  intro hnot
                  rw [SimpleGraph.Walk.edges_cons, List.mem_cons, not_or] at hnot
                  have huwH : H.Adj u w := ((hadj_iff u w).mp huw).resolve_right (Ne.symm hnot.1)
                  exact huwH.reachable.trans (ihr hnot.2)
              exact hno q (hEq ▸ hnd.1)
            rcases Sym2.eq_iff.mp hEq.symm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact Or.inl ⟨SimpleGraph.Reachable.refl _, hqH⟩
            · exact Or.inr ⟨SimpleGraph.Reachable.refl _, hqH⟩
          · have hne : s(x, y) ≠ s(a, b) := fun h => hnd.1 (h ▸ hIn)
            have hxyH : H.Adj x y := ((hadj_iff x y).mp hxy).resolve_right hne
            rcases ih hnd.2 hIn with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · exact Or.inl ⟨hxyH.reachable.trans h1, h2⟩
            · exact Or.inr ⟨hxyH.reachable.trans h1, h2⟩
      rcases hsplit c htrail.edges_nodup hmem with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact hdisc (h1.symm.trans h2.symm)
      · exact hdisc (h2.trans h1)
    · -- No edge of `c` is `s(a, b)`, so `c` lifts to a cycle in `H`!
      have hlift : ∀ {x y : V} (p : H'.Walk x y), s(a, b) ∉ p.edges →
          ∃ q : H.Walk x y, q.map (SimpleGraph.Hom.ofLE hle) = p := by
        intro x y p
        induction p with
        | nil => intro _; exact ⟨SimpleGraph.Walk.nil, rfl⟩
        | @cons x y z hxy rest ih =>
          intro hnot
          rw [SimpleGraph.Walk.edges_cons, List.mem_cons, not_or] at hnot
          have hxyH : H.Adj x y := ((hadj_iff x y).mp hxy).resolve_right (Ne.symm hnot.1)
          obtain ⟨q, hq⟩ := ih hnot.2
          exact ⟨SimpleGraph.Walk.cons hxyH q, by simp [hq]⟩
      obtain ⟨q, hq⟩ := hlift c hmem
      have hq_cyc : q.IsCycle := by
        have hmap_id : (⇑(SimpleGraph.Hom.ofLE hle) : V → V) = id := rfl
        have hsupp : q.support = c.support := by
          rw [← hq, SimpleGraph.Walk.support_map, hmap_id, List.map_id]
        have hedges : q.edges = c.edges := by
          rw [← hq, SimpleGraph.Walk.edges_map, hmap_id, Sym2.map_id, List.map_id]
        have htail : q.support.tail = c.support.tail := congrArg List.tail hsupp
        refine ⟨⟨⟨by rw [hedges]; exact hc.edges_nodup⟩,
          by intro h; subst h; exact hc.ne_nil hq.symm⟩, ?_⟩
        rw [htail]; exact hc.support_nodup
      exact hacyc q hq_cyc
  -- 2. Connected components drop by exactly 1 (components of `a` and `b` merge)!
  have hreach' : ∀ x y : V, H'.Reachable x y ↔
      H.Reachable x y ∨ (H.Reachable x a ∧ H.Reachable b y) ∨ (H.Reachable x b ∧ H.Reachable a y) := by
    intro x y
    constructor
    · rintro ⟨w⟩
      induction w with
      | nil => exact Or.inl (SimpleGraph.Reachable.refl _)
      | @cons u v z huv _ ih =>
        rcases (hadj_iff u v).mp huv with huvH | hEq
        · rcases ih with h | ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact Or.inl (huvH.reachable.trans h)
          · exact Or.inr (Or.inl ⟨huvH.reachable.trans h1, h2⟩)
          · exact Or.inr (Or.inr ⟨huvH.reachable.trans h1, h2⟩)
        · rcases Sym2.eq_iff.mp hEq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · rcases ih with h | ⟨_, h2⟩ | ⟨_, h2⟩
            · exact Or.inr (Or.inl ⟨SimpleGraph.Reachable.refl _, h⟩)
            · exact Or.inr (Or.inl ⟨SimpleGraph.Reachable.refl _, h2⟩)
            · exact Or.inl h2
          · rcases ih with h | ⟨_, h2⟩ | ⟨_, h2⟩
            · exact Or.inr (Or.inr ⟨SimpleGraph.Reachable.refl _, h⟩)
            · exact Or.inl h2
            · exact Or.inr (Or.inr ⟨SimpleGraph.Reachable.refl _, h2⟩)
    · rintro (h | ⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact h.mono hle
      · exact (h1.mono hle).trans (hadj_e.reachable.trans (h2.mono hle))
      · exact (h1.mono hle).trans (hadj_e.symm.reachable.trans (h2.mono hle))
  let qa : Quotient H.reachableSetoid := Quotient.mk _ a
  let qb : Quotient H.reachableSetoid := Quotient.mk _ b
  have hqab : qa ≠ qb := fun h => hdisc (Quotient.exact h)
  have hc : numGraphComps H' + 1 = numGraphComps H := by
    unfold numGraphComps
    have hbij : Fintype.card (Quotient H'.reachableSetoid) =
        Fintype.card { q : Quotient H.reachableSetoid // q ≠ qb } := by
      apply Fintype.card_congr
      refine
        { toFun := Quotient.lift (fun v =>
            if h : Quotient.mk H.reachableSetoid v = qb then ⟨qa, hqab⟩
            else ⟨Quotient.mk H.reachableSetoid v, h⟩)
            (fun u v huv => by
              have hru := (hreach' u v).mp huv
              by_cases hu : Quotient.mk H.reachableSetoid u = qb
              · have hub : H.Reachable u b := Quotient.exact hu
                have hv_ab : Quotient.mk H.reachableSetoid v = qa ∨ Quotient.mk H.reachableSetoid v = qb := by
                  rcases hru with h | ⟨h1, _⟩ | ⟨_, h2⟩
                  · exact Or.inr (Quotient.sound (h.symm.trans hub))
                  · exact (hdisc (h1.symm.trans hub)).elim
                  · exact Or.inl (Quotient.sound h2.symm)
                rcases hv_ab with hv | hv
                · simp only [hu, hv, dite_true, hqab, dite_false]
                · simp [hu, hv]
              · by_cases hv : Quotient.mk H.reachableSetoid v = qb
                · have hvb : H.Reachable v b := Quotient.exact hv
                  have hu_eq : Quotient.mk H.reachableSetoid u = qa := by
                    rcases hru with h | ⟨h1, _⟩ | ⟨_, h2⟩
                    · exact (hu (Quotient.sound (h.trans hvb))).elim
                    · exact Quotient.sound h1
                    · exact (hdisc (h2.trans hvb)).elim
                  simp [hv, hu_eq]
                · have huvH : H.Reachable u v := by
                    rcases hru with h | ⟨_, h2⟩ | ⟨h1, _⟩
                    · exact h
                    · exact (hv (Quotient.sound h2.symm)).elim
                    · exact (hu (Quotient.sound h1)).elim
                  simp only [hu, hv, dite_false]; exact Subtype.ext (Quotient.sound huvH))
          invFun := fun q => Quotient.liftOn q.1 (fun v => Quotient.mk H'.reachableSetoid v)
            (fun _ _ h => Quotient.sound (h.mono hle))
          left_inv := fun q => Quotient.inductionOn q fun v => by
            by_cases hv : Quotient.mk H.reachableSetoid v = qb
            · simp only [Quotient.lift_mk, hv, dite_true, qa]
              exact Quotient.sound (hadj_e.reachable.trans ((Quotient.exact hv).symm.mono hle))
            · simp [hv]
          right_inv := fun ⟨q, hq⟩ => by
            refine Quotient.inductionOn q (fun v hv => ?_) hq
            simp [hv] }
    have hcomp := Fintype.card_subtype_compl (fun q : Quotient H.reachableSetoid => q = qb)
    have h1 : Fintype.card { q : Quotient H.reachableSetoid // q = qb } = 1 := Fintype.card_unique
    have hpos : 1 ≤ Fintype.card (Quotient H.reachableSetoid) := Fintype.card_pos_iff.mpr ⟨qb⟩
    rw [hbij]
    change Fintype.card { q : Quotient H.reachableSetoid // ¬ q = qb } + 1 = Fintype.card (Quotient H.reachableSetoid)
    rw [h1] at hcomp; omega
  exact ⟨hacyc', hc⟩

/-- **Kruskal greedy forest lemma** (Section 7.1):
In any `α`-sparse graph (`α > 0`), for any nonnegative edge weights `w`, there exists an acyclic
edge subset `F` whose weight is at least `(1 / α)` of the total edge weight. -/
theorem kruskal_weighted_forest (G : SimpleGraph V) {α : ℝ} (hα : 0 < α)
    (hsp : IsSparse G α) (w : G.edgeSet → ℝ) (hw : ∀ e, 0 ≤ w e) :
    ∃ F : Finset G.edgeSet, (edgeSubgraph G F).IsAcyclic ∧
      (1 / α) * ∑ e : G.edgeSet, w e ≤ ∑ e ∈ F, w e := by
  let eE := Fintype.equivFin G.edgeSet
  let r (e₁ e₂ : G.edgeSet) : Prop := w e₂ < w e₁ ∨ (w e₁ = w e₂ ∧ (eE e₁).1 ≤ (eE e₂).1)
  have : IsTrans G.edgeSet r := ⟨fun x y z h1 h2 => by
    rcases h1 with h1 | ⟨e1, h1⟩ <;> rcases h2 with h2 | ⟨e2, h2⟩
    · exact Or.inl (h2.trans h1)
    · exact Or.inl (e2 ▸ h1)
    · exact Or.inl (e1 ▸ h2)
    · exact Or.inr ⟨e1.trans e2, h1.trans h2⟩⟩
  have : Std.Antisymm r := ⟨fun x y h1 h2 => by
    rcases h1 with h1 | ⟨e1, h1⟩
    · rcases h2 with h2 | ⟨e2, _⟩
      · exact (lt_asymm h1 h2).elim
      · exact (h1.ne e2).elim
    · rcases h2 with h2 | ⟨_, h2⟩
      · exact (h2.ne e1).elim
      · exact eE.injective (Fin.ext (le_antisymm h1 h2))⟩
  have : Std.Total r := ⟨fun x y => by
    rcases lt_trichotomy (w x) (w y) with h | h | h
    · exact Or.inr (Or.inl h)
    · rcases le_total (eE x).1 (eE y).1 with hle | hle
      · exact Or.inl (Or.inr ⟨h, hle⟩)
      · exact Or.inr (Or.inr ⟨h.symm, hle⟩)
    · exact Or.inl (Or.inl h)⟩
  let L : List G.edgeSet := (univ : Finset G.edgeSet).sort r
  let m : ℕ := L.length
  have hL_nd : L.Nodup := Finset.sort_nodup univ r
  have hL_mem : ∀ e : G.edgeSet, e ∈ L := fun e => (Finset.mem_sort r).mpr (mem_univ e)
  have hL_pw : L.Pairwise fun x y => w y ≤ w x :=
    (Finset.pairwise_sort univ r).imp fun {x y} h => by rcases h with h | ⟨h, _⟩; exact h.le; exact h.ge
  -- Pick canonical endpoints for each edge in `G.edgeSet`
  have hend : ∀ e : G.edgeSet, ∃ p : V × V, e.1 = s(p.1, p.2) := fun ⟨p, _⟩ => by
    induction p using Sym2.ind with | _ a b => exact ⟨(a, b), rfl⟩
  let fstV (e : G.edgeSet) : V := (hend e).choose.1
  let sndV (e : G.edgeSet) : V := (hend e).choose.2
  have hend_eq (e : G.edgeSet) : e.1 = s(fstV e, sndV e) := (hend e).choose_spec
  -- Greedy Kruskal recursion building `Fseq k` for `0 ≤ k ≤ m`
  let step (F : Finset G.edgeSet) (e : G.edgeSet) : Finset G.edgeSet :=
    if (edgeSubgraph G F).Reachable (fstV e) (sndV e) then F else insert e F
  let Fseq : ℕ → Finset G.edgeSet := fun k =>
    Nat.rec ∅ (fun j acc => if hj : j < m then step acc L[j] else acc) k
  have hFseq_succ : ∀ k (hk : k < m), Fseq (k + 1) = step (Fseq k) L[k] := fun k hk => by
    change (if h : k < m then step (Fseq k) L[k] else Fseq k) = step (Fseq k) L[k]
    simp only [hk, dite_true]
  -- Inductive invariants on `Fseq k` for `k ≤ m`:
  have hinv : ∀ k ≤ m,
      (edgeSubgraph G (Fseq k)).IsAcyclic ∧
      (Fseq k).card + numGraphComps (edgeSubgraph G (Fseq k)) = Fintype.card V ∧
      (∀ e ∈ Fseq k, ∃ j < k, ∃ hj : j < m, L[j] = e) ∧
      (∀ j < k, ∀ hj : j < m, (edgeSubgraph G (Fseq k)).Reachable (fstV L[j]) (sndV L[j])) := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨?_, ?_, fun _ h => (notMem_empty _ h).elim, fun _ h => by omega⟩
      · intro v c hc
        cases c with
        | nil => exact hc.ne_nil rfl
        | cons hadj _ => exact (notMem_empty _ hadj.2).elim
      · change (∅ : Finset G.edgeSet).card + numGraphComps (edgeSubgraph G ∅) = Fintype.card V
        rw [card_empty, zero_add]
        unfold numGraphComps
        apply Fintype.card_congr
        refine
          { toFun := Quotient.lift id fun a b ⟨w⟩ => by
              cases w with
              | nil => rfl
              | cons hadj _ => exact (notMem_empty _ hadj.2).elim
            invFun := fun v => Quotient.mk _ v
            left_inv := fun q => Quotient.inductionOn q fun _ => rfl
            right_inv := fun _ => rfl }
    | succ k ih =>
      intro hkm
      have hklt : k < m := by omega
      obtain ⟨hacyc, hcard, hsub, hreach⟩ := ih (by omega)
      rw [hFseq_succ k hklt]
      dsimp only [step]
      split_ifs with hr
      · refine ⟨hacyc, hcard, fun e he => ?_, fun j hj hjm => ?_⟩
        · obtain ⟨j, hjk, hjm, rfl⟩ := hsub e he
          exact ⟨j, by omega, hjm, rfl⟩
        · by_cases hjk : j < k
          · exact hreach j hjk hjm
          · have hjeq : j = k := by omega
            subst hjeq; exact hr
      · have hnot_in : L[k] ∉ Fseq k := fun hin => by
          obtain ⟨j, hjk, hjm, hjEq⟩ := hsub L[k] hin
          have := (List.Nodup.getElem_inj_iff hL_nd).mp hjEq
          omega
        obtain ⟨hacyc', hcomps'⟩ :=
          add_bridge_acyclic_and_comps G (Fseq k) L[k] hnot_in (hend_eq L[k]) hacyc hr
        have hle : edgeSubgraph G (Fseq k) ≤ edgeSubgraph G (insert L[k] (Fseq k)) :=
          edgeSubgraph_mono G (subset_insert _ _)
        refine ⟨hacyc', ?_, fun e he => ?_, fun j hj hjm => ?_⟩
        · rw [card_insert_of_notMem hnot_in]; omega
        · rcases mem_insert.mp he with rfl | he'
          · exact ⟨k, by omega, hklt, rfl⟩
          · obtain ⟨j, hjk, hjm, rfl⟩ := hsub e he'
            exact ⟨j, by omega, hjm, rfl⟩
        · by_cases hjk : j < k
          · exact (hreach j hjk hjm).mono hle
          · have hjeq : j = k := by omega
            subst hjeq
            have hG : G.Adj (fstV L[j]) (sndV L[j]) := G.mem_edgeSet.mp (hend_eq L[j] ▸ L[j].2)
            exact SimpleGraph.Adj.reachable ⟨hG, mem_insert.mpr (Or.inl (Subtype.ext (hend_eq L[j]).symm))⟩
  -- Key prefix bound: `(k : ℝ) ≤ α * (Fseq k).card` for EVERY `k ≤ m`!
  have hprefix : ∀ k ≤ m, (k : ℝ) ≤ α * ((Fseq k).card : ℝ) := by
    intro k hkm
    obtain ⟨_, hcard, _, hreach⟩ := hinv k hkm
    let Hk := edgeSubgraph G (Fseq k)
    let comp (q : Quotient Hk.reachableSetoid) : Finset V :=
      univ.filter fun v => Quotient.mk Hk.reachableSetoid v = q
    have hcomp_ne : ∀ q, (comp q).Nonempty := fun q => by
      obtain ⟨v, rfl⟩ := Quotient.exists_rep q
      exact ⟨v, mem_filter.mpr ⟨mem_univ _, rfl⟩⟩
    have hsum_V : ∑ q : Quotient Hk.reachableSetoid, (comp q).card = Fintype.card V := by
      rw [← card_biUnion]
      · have hunion : (univ : Finset (Quotient Hk.reachableSetoid)).biUnion comp = univ := by
          ext v; simp [comp]
        rw [hunion, card_univ]
      · intro q₁ _ q₂ _ hne
        change Disjoint _ _; rw [Finset.disjoint_left]
        intro v h1 h2; exact hne ((mem_filter.mp h1).2.symm.trans (mem_filter.mp h2).2)
    -- Every prefix edge `L[j]` (`j < k`) lies in `spanEdges G (comp (mk (fstV L[j])))`!
    let pref : Finset G.edgeSet := (Finset.range k).attach.image fun j =>
      L.get ⟨j.1, lt_of_lt_of_le (mem_range.mp j.2) hkm⟩
    have hpref_card : pref.card = k := by
      rw [card_image_of_injective _ (fun a b h => Subtype.ext (Fin.val_eq_of_eq ((List.Nodup.get_inj_iff hL_nd).mp h))),
        card_attach, card_range]
    have hpref_sub : pref ⊆ univ.biUnion (fun q : Quotient Hk.reachableSetoid => spanEdges G (comp q)) := by
      intro e he
      rcases mem_image.mp he with ⟨⟨j, hj⟩, _, rfl⟩
      have hjk : j < k := mem_range.mp hj
      have hjm : j < m := lt_of_lt_of_le hjk hkm
      let q := Quotient.mk Hk.reachableSetoid (fstV L[j])
      refine mem_biUnion.mpr ⟨q, mem_univ q, mem_filter.mpr ⟨mem_univ _, fun v hv => ?_⟩⟩
      change v ∈ (L[j]'hjm).1 at hv
      rw [hend_eq L[j], Sym2.mem_iff] at hv
      refine mem_filter.mpr ⟨mem_univ _, ?_⟩
      rcases hv with rfl | rfl
      · rfl
      · exact Quotient.sound (hreach j hjk hjm).symm
    have hcard_le : (k : ℝ) ≤ ∑ q : Quotient Hk.reachableSetoid, ((spanEdges G (comp q)).card : ℝ) := by
      have hnat : k ≤ ∑ q : Quotient Hk.reachableSetoid, (spanEdges G (comp q)).card := by
        rw [← hpref_card]
        exact (card_le_card hpref_sub).trans card_biUnion_le
      exact_mod_cast hnat
    have hsum_sp : ∑ q : Quotient Hk.reachableSetoid, ((spanEdges G (comp q)).card : ℝ) ≤
        α * ((Fseq k).card : ℝ) := by
      calc ∑ q : Quotient Hk.reachableSetoid, ((spanEdges G (comp q)).card : ℝ)
          ≤ ∑ q : Quotient Hk.reachableSetoid, α * (((comp q).card : ℝ) - 1) :=
            sum_le_sum fun q _ => hsp (comp q) (hcomp_ne q)
        _ = α * ∑ q : Quotient Hk.reachableSetoid, (((comp q).card : ℝ) - 1) := by rw [← mul_sum]
        _ = α * ((Fintype.card V : ℝ) - (numGraphComps Hk : ℝ)) := by
            rw [sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, mul_one]
            have hVcast : (∑ q : Quotient Hk.reachableSetoid, ((comp q).card : ℝ)) = (Fintype.card V : ℝ) := by
              exact_mod_cast hsum_V
            rw [hVcast]; rfl
        _ = α * ((Fseq k).card : ℝ) := by
            have hEq : ((Fseq k).card : ℝ) + (numGraphComps Hk : ℝ) = (Fintype.card V : ℝ) := by
              exact_mod_cast hcard
            nlinarith
    exact hcard_le.trans hsum_sp
  -- Summation by parts (Abel summation) to convert prefix cardinality bounds into weighted bound!
  refine ⟨Fseq m, (hinv m le_rfl).1, ?_⟩
  let wk (k : ℕ) : ℝ := if h : k < m then w L[k] else 0
  have hwk_anti : ∀ k < m, wk (k + 1) ≤ wk k := by
    intro k hk
    dsimp only [wk]
    simp only [hk, dite_true]
    by_cases hk1 : k + 1 < m
    · simp only [hk1, dite_true]
      exact List.pairwise_iff_getElem.mp hL_pw k (k + 1) hk hk1 (by omega)
    · simp only [hk1, dite_false]
      exact hw L[k]
  have hsum_all : ∑ e : G.edgeSet, w e = ∑ k ∈ Finset.range m, wk k := by
    have hbij : (univ : Finset G.edgeSet) = (Finset.range m).attach.image fun j => L[j.1]'(mem_range.mp j.2) := by
      ext e; simp only [mem_univ, mem_image, mem_attach, true_and, Subtype.exists, mem_range, true_iff]
      exact List.mem_iff_getElem.mp (hL_mem e)
    rw [hbij, sum_image (fun a _ b _ h => Subtype.ext ((List.Nodup.getElem_inj_iff hL_nd).mp h))]
    rw [← Finset.sum_attach (Finset.range m) wk]
    apply sum_congr rfl; intro ⟨k, hk⟩ _
    simp [wk, mem_range.mp hk]
  have hsum_F : ∑ e ∈ Fseq m, w e =
      ∑ k ∈ Finset.range m, (((Fseq (k + 1)).card : ℝ) - ((Fseq k).card : ℝ)) * wk k := by
    -- By induction on `j ≤ m`, `∑ e ∈ Fseq j, w e = ∑ k ∈ range j, (|Fseq (k+1)| - |Fseq k|) * wk k`!
    suffices h : ∀ j ≤ m, ∑ e ∈ Fseq j, w e =
        ∑ k ∈ Finset.range j, (((Fseq (k + 1)).card : ℝ) - ((Fseq k).card : ℝ)) * wk k from h m le_rfl
    intro j
    induction j with
    | zero => intro _; simp [Fseq]
    | succ j ih =>
      intro hjm
      have hjlt : j < m := by omega
      rw [Finset.sum_range_succ, ← ih (by omega), hFseq_succ j hjlt]
      dsimp only [step]
      split_ifs with hr
      · ring
      · have hnot_in : L[j] ∉ Fseq j := fun hin => by
          obtain ⟨i, hij, him, hiEq⟩ := (hinv j (by omega)).2.2.1 L[j] hin
          have := (List.Nodup.getElem_inj_iff hL_nd).mp hiEq
          omega
        rw [sum_insert hnot_in, card_insert_of_notMem hnot_in]
        simp only [Nat.cast_add, Nat.cast_one, wk, hjlt, dite_true]
        ring
  -- Abel summation identity for any sequence `f : ℕ → ℝ` with `f 0 = 0`:
  have habel : ∀ (f : ℕ → ℝ), f 0 = 0 →
      ∑ k ∈ Finset.range m, (f (k + 1) - f k) * wk k =
      ∑ k ∈ Finset.range m, f (k + 1) * (wk k - wk (k + 1)) := by
    intro f hf0
    have hsplit : ∀ k ∈ Finset.range m,
        (f (k + 1) - f k) * wk k - f (k + 1) * (wk k - wk (k + 1)) =
        f (k + 1) * wk (k + 1) - f k * wk k := fun k _ => by ring
    have hsub : ∑ k ∈ Finset.range m, ((f (k + 1) - f k) * wk k - f (k + 1) * (wk k - wk (k + 1))) =
        f m * wk m - f 0 * wk 0 := by
      rw [sum_congr rfl hsplit, Finset.sum_range_sub (fun k => f k * wk k) m]
    rw [sum_sub_distrib] at hsub
    have hwm : wk m = 0 := by simp [wk]
    rw [hwm, hf0, mul_zero, zero_mul, sub_zero] at hsub
    linarith
  have hF0 : ((Fseq 0).card : ℝ) = 0 := by simp [Fseq]
  rw [hsum_all, hsum_F, habel (fun k => ((Fseq k).card : ℝ)) hF0]
  have hnat_abel : ∑ k ∈ Finset.range m, wk k =
      ∑ k ∈ Finset.range m, ((k + 1 : ℕ) : ℝ) * (wk k - wk (k + 1)) := by
    have h1 := habel (fun k => (k : ℝ)) (by simp)
    have h2 : ∑ k ∈ Finset.range m, (((k + 1 : ℕ) : ℝ) - (k : ℝ)) * wk k = ∑ k ∈ Finset.range m, wk k :=
      sum_congr rfl fun k _ => by push_cast; ring
    simpa [h2] using h1
  rw [hnat_abel, mul_sum]
  apply sum_le_sum; intro k hk
  have hklt : k < m := mem_range.mp hk
  have hdiff : 0 ≤ wk k - wk (k + 1) := sub_nonneg.mpr (hwk_anti k hklt)
  have hpk : ((k + 1 : ℕ) : ℝ) ≤ α * ((Fseq (k + 1)).card : ℝ) := hprefix (k + 1) (by omega)
  have hdiv : (1 / α) * ((k + 1 : ℕ) : ℝ) ≤ ((Fseq (k + 1)).card : ℝ) := by
    rw [one_div, inv_mul_le_iff₀ hα]; exact hpk
  calc (1 / α) * (((k + 1 : ℕ) : ℝ) * (wk k - wk (k + 1)))
      = ((1 / α) * ((k + 1 : ℕ) : ℝ)) * (wk k - wk (k + 1)) := by ring
    _ ≤ ((Fseq (k + 1)).card : ℝ) * (wk k - wk (k + 1)) := mul_le_mul_of_nonneg_right hdiv hdiff

/-- Indicator vector of an edge set `F : Finset G.edgeSet`. -/
def edgeInd (G : SimpleGraph V) (F : Finset G.edgeSet) : G.edgeSet → ℝ :=
  fun e => if e ∈ F then 1 else 0

/-- **Random Forest Existence Theorem** (Section 7.1):
Every `α`-sparse finite graph (`α ≥ 1`) admits a finite probability law over its acyclic
edge subsets (forests) containing every edge with probability at least `1 / α`. -/
theorem exists_forest_law (G : SimpleGraph V) {α : ℝ} (hα : 1 ≤ α) (hsp : IsSparse G α) :
    ∃ (Forest : Type) (_ : Fintype Forest) (law : Law Forest) (F : Forest → Finset G.edgeSet),
      (∀ ω, (edgeSubgraph G (F ω)).IsAcyclic) ∧
      (∀ e : G.edgeSet, 1 / α ≤ law.prob fun ω => e ∈ F ω) := by
  have hα_pos : 0 < α := by linarith
  let Forests : Finset (Finset G.edgeSet) := univ.filter fun F => (edgeSubgraph G F).IsAcyclic
  have hempty_mem : ∅ ∈ Forests := by
    refine mem_filter.mpr ⟨mem_univ _, fun v c hc => ?_⟩
    cases c with
    | nil => exact hc.ne_nil rfl
    | cons hadj _ => exact (notMem_empty _ hadj.2).elim
  let S : Set (G.edgeSet → ℝ) := (Forests.image (edgeInd G) : Set (G.edgeSet → ℝ))
  let K₀ : Set (G.edgeSet → ℝ) := convexHull ℝ S
  have hS_fin : S.Finite := Finset.finite_toSet _
  have hK₀_comp : IsCompact K₀ := hS_fin.isCompact_convexHull (𝕜 := ℝ)
  have hK₀_conv : Convex ℝ K₀ := convex_convexHull ℝ S
  have hK₀_ne : K₀.Nonempty := ⟨edgeInd G ∅, subset_convexHull ℝ S (mem_coe.mpr (mem_image_of_mem _ hempty_mem))⟩
  -- Every point of `K₀` is coordinatewise nonnegative
  have hK₀_nonneg : ∀ y ∈ K₀, ∀ e : G.edgeSet, 0 ≤ y e := by
    intro y hy e
    have hsub : S ⊆ { z : G.edgeSet → ℝ | 0 ≤ z e } := by
      intro z hz
      rcases mem_image.mp (mem_coe.mp hz) with ⟨F, _, rfl⟩
      show 0 ≤ edgeInd G F e
      unfold edgeInd; split_ifs <;> norm_num
    have hconv : Convex ℝ { z : G.edgeSet → ℝ | 0 ≤ z e } := by
      intro x hx y hy a b ha hb _
      show 0 ≤ a * x e + b * y e
      exact add_nonneg (mul_nonneg ha hx) (mul_nonneg hb hy)
    exact (convexHull_min hsub hconv) hy
  -- Deleting one edge preserves membership in `Forests`, hence thinning one coordinate preserves `K₀`!
  have hthin_one : ∀ (e₀ : G.edgeSet) (t : ℝ), 0 ≤ t → t ≤ 1 →
      ∀ y ∈ K₀, (fun e => if e = e₀ then t * y e else y e) ∈ K₀ := by
    intro e₀ t ht0 ht1
    let T : (G.edgeSet → ℝ) →ₗ[ℝ] (G.edgeSet → ℝ) :=
      { toFun := fun z e => if e = e₀ then t * z e else z e
        map_add' := fun x y => by funext e; by_cases h : e = e₀ <;> simp [h, mul_add]
        map_smul' := fun r x => by funext e; by_cases h : e = e₀ <;> [simp [h]; simp [h]]; ring }
    have hTS : ∀ z ∈ S, T z ∈ K₀ := by
      intro z hz
      rcases mem_image.mp (mem_coe.mp hz) with ⟨F, hF, rfl⟩
      have hF' : F.erase e₀ ∈ Forests := by
        refine mem_filter.mpr ⟨mem_univ _, ?_⟩
        have hacyc := (mem_filter.mp hF).2
        have hle : edgeSubgraph G (F.erase e₀) ≤ edgeSubgraph G F := edgeSubgraph_mono G (erase_subset e₀ F)
        intro v c hc
        exact hacyc (c.map (SimpleGraph.Hom.ofLE hle)) (hc.map Function.injective_id)
      have hcomb : T (edgeInd G F) = t • edgeInd G F + (1 - t) • edgeInd G (F.erase e₀) := by
        funext e
        simp only [T, LinearMap.coe_mk, AddHom.coe_mk, Pi.add_apply, Pi.smul_apply, smul_eq_mul, edgeInd]
        by_cases he : e = e₀
        · subst he; simp
        · simp only [he, ite_false, mem_erase, ne_eq, not_false_eq_true, true_and]
          split_ifs <;> ring
      rw [hcomb]
      exact hK₀_conv (subset_convexHull ℝ S (mem_coe.mpr (mem_image_of_mem _ hF)))
        (subset_convexHull ℝ S (mem_coe.mpr (mem_image_of_mem _ hF'))) ht0 (by linarith) (by ring)
    intro y hy
    have hpre : K₀ ⊆ T ⁻¹' K₀ := convexHull_min hTS (hK₀_conv.linear_preimage T)
    exact hpre hy
  -- Downward closure of `K₀` on nonnegative vectors (by induction on coordinates where `z e < y e`)!
  have hdown : ∀ y ∈ K₀, ∀ z : G.edgeSet → ℝ, (∀ e, 0 ≤ z e) → (∀ e, z e ≤ y e) → z ∈ K₀ := by
    suffices h : ∀ n : ℕ, ∀ y ∈ K₀, ∀ z : G.edgeSet → ℝ,
        (∀ e, 0 ≤ z e) → (∀ e, z e ≤ y e) → (univ.filter fun e => z e ≠ y e).card = n → z ∈ K₀ from
      fun y hy z hz0 hzy => h _ y hy z hz0 hzy rfl
    intro n
    induction n with
    | zero =>
      intro y hy z _ _ h0
      have heq : z = y := by
        funext e; by_contra hne
        have : e ∈ univ.filter fun e => z e ≠ y e := mem_filter.mpr ⟨mem_univ _, hne⟩
        have := card_pos.mpr ⟨e, this⟩; omega
      rwa [heq]
    | succ n ih =>
      intro y hy z hz0 hzy hcard
      obtain ⟨e₀, he₀⟩ := card_pos.mp (by omega : 0 < (univ.filter fun e => z e ≠ y e).card)
      have hne0 : z e₀ ≠ y e₀ := (mem_filter.mp he₀).2
      have hlt0 : z e₀ < y e₀ := lt_of_le_of_ne (hzy e₀) hne0
      have hy0_pos : 0 < y e₀ := lt_of_le_of_lt (hz0 e₀) hlt0
      let t : ℝ := z e₀ / y e₀
      have ht0 : 0 ≤ t := div_nonneg (hz0 e₀) hy0_pos.le
      have ht1 : t ≤ 1 := (div_le_one hy0_pos).mpr (hzy e₀)
      let y' : G.edgeSet → ℝ := fun e => if e = e₀ then t * y e else y e
      have hy'_mem : y' ∈ K₀ := hthin_one e₀ t ht0 ht1 y hy
      have hy'_e0 : y' e₀ = z e₀ := by simp [y', t, div_mul_cancel₀ _ hy0_pos.ne']
      have hz_le' : ∀ e, z e ≤ y' e := fun e => by
        by_cases he : e = e₀
        · subst he; rw [hy'_e0]
        · simp [y', he, hzy e]
      have hfilt : (univ.filter fun e => z e ≠ y' e) = (univ.filter fun e => z e ≠ y e).erase e₀ := by
        ext e
        simp only [mem_filter, mem_univ, true_and, mem_erase]
        by_cases he : e = e₀
        · subst he; simp [hy'_e0]
        · simp [y', he]
      have hcard' : (univ.filter fun e => z e ≠ y' e).card = n := by
        rw [hfilt, card_erase_of_mem he₀]; omega
      exact ih y' hy'_mem z hz0 hz_le' hcard'
  -- Prove `x := fun _ => 1 / α` lies in `K₀` by nearest-point separation!
  let x : G.edgeSet → ℝ := fun _ => 1 / α
  have hx_mem : x ∈ K₀ := by
    by_contra hx_not
    let φ : (G.edgeSet → ℝ) → ℝ := fun y => ∑ e : G.edgeSet, (x e - y e) ^ 2
    have hcont : ContinuousOn φ K₀ :=
      (continuous_finsetSum univ fun e _ => ((continuous_const.sub (continuous_apply e)).pow 2)).continuousOn
    obtain ⟨y₀, hy₀_mem, hy₀_min⟩ := hK₀_comp.exists_isMinOn hK₀_ne hcont
    have hy₀_ne : y₀ ≠ x := fun h => hx_not (h ▸ hy₀_mem)
    have hφ_pos : 0 < φ y₀ := by
      have hex : ∃ e : G.edgeSet, y₀ e ≠ x e := by
        by_contra hall; push Not at hall; exact hy₀_ne (funext hall)
      obtain ⟨e₀, he₀⟩ := hex
      have hterm : 0 < (x e₀ - y₀ e₀) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr he₀.symm)
      have hle := Finset.single_le_sum (f := fun e : G.edgeSet => (x e - y₀ e) ^ 2)
        (fun e _ => sq_nonneg _) (mem_univ e₀)
      linarith
    -- Show `y₀ e ≤ x e` for all `e` using downward closure!
    have hy₀_le : ∀ e : G.edgeSet, y₀ e ≤ x e := by
      intro e₀
      by_contra! hgt
      let y' : G.edgeSet → ℝ := fun e => min (y₀ e) (x e)
      have hy'_mem : y' ∈ K₀ := hdown y₀ hy₀_mem y'
        (fun e => le_min (hK₀_nonneg y₀ hy₀_mem e) (by dsimp [x]; positivity))
        (fun e => min_le_left _ _)
      have hlt_φ : φ y' < φ y₀ := by
        apply Finset.sum_lt_sum
        · intro e _
          by_cases hle : y₀ e ≤ x e
          · simp [y', min_eq_left hle]
          · push Not at hle
            simp only [y', min_eq_right hle.le, sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
            exact sq_nonneg _
        · refine ⟨e₀, mem_univ e₀, ?_⟩
          simp only [y', min_eq_right hgt.le, sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
          exact sq_pos_of_ne_zero (by linarith)
      exact not_lt_of_ge (hy₀_min hy'_mem) hlt_φ
    -- First-order optimality along segments `(1 - t) y₀ + t z ∈ K₀`:
    let w : G.edgeSet → ℝ := fun e => x e - y₀ e
    have hw_nonneg : ∀ e, 0 ≤ w e := fun e => sub_nonneg.mpr (hy₀_le e)
    have hsep : ∀ z ∈ K₀, ∑ e : G.edgeSet, w e * z e ≤ ∑ e : G.edgeSet, w e * y₀ e := by
      intro z hz
      by_contra! hgt
      let d : ℝ := ∑ e : G.edgeSet, w e * (z e - y₀ e)
      have hd_pos : 0 < d := by
        have : d = (∑ e, w e * z e) - ∑ e, w e * y₀ e := by
          dsimp only [d]; simp_rw [mul_sub, sum_sub_distrib]
        linarith
      let q : ℝ := ∑ e : G.edgeSet, (z e - y₀ e) ^ 2
      have hq_nonneg : 0 ≤ q := sum_nonneg fun e _ => sq_nonneg _
      let t : ℝ := min 1 (d / (q + 1))
      have ht0 : 0 < t := lt_min zero_lt_one (div_pos hd_pos (by linarith))
      have ht1 : t ≤ 1 := min_le_left _ _
      let yt : G.edgeSet → ℝ := (1 - t) • y₀ + t • z
      have hyt_mem : yt ∈ K₀ := hK₀_conv hy₀_mem hz (by linarith) ht0.le (by ring)
      have hdiff : φ yt - φ y₀ = -2 * t * d + t ^ 2 * q := by
        change (∑ e : G.edgeSet, (x e - ((1 - t) * y₀ e + t * z e)) ^ 2) -
          (∑ e : G.edgeSet, (x e - y₀ e) ^ 2) =
          -2 * t * (∑ e : G.edgeSet, (x e - y₀ e) * (z e - y₀ e)) +
          t ^ 2 * (∑ e : G.edgeSet, (z e - y₀ e) ^ 2)
        rw [← sum_sub_distrib, mul_sum, mul_sum, ← sum_add_distrib]
        apply sum_congr rfl; intro e _; ring
      have hlt_zero : φ yt - φ y₀ < 0 := by
        rw [hdiff]
        have ht_le : t ≤ d / (q + 1) := min_le_right _ _
        have htq : t * q ≤ d := by
          have h1 : t * (q + 1) ≤ d := (le_div_iff₀ (by linarith : (0 : ℝ) < q + 1)).mp ht_le
          nlinarith
        nlinarith
      exact not_lt_of_ge (hy₀_min hyt_mem) (by linarith)
    -- Apply Kruskal to `w ≥ 0`:
    obtain ⟨F, hFacyc, hFw⟩ := kruskal_weighted_forest G hα_pos hsp w hw_nonneg
    have hF_in_K₀ : edgeInd G F ∈ K₀ :=
      subset_convexHull ℝ S (mem_coe.mpr (mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ _, hFacyc⟩)))
    have h1 := hsep (edgeInd G F) hF_in_K₀
    have h2 : ∑ e : G.edgeSet, w e * edgeInd G F e = ∑ e ∈ F, w e := by
      simp only [edgeInd, mul_ite, mul_one, mul_zero]
      rw [Finset.sum_ite_mem, Finset.univ_inter]
    have h3 : ∑ e : G.edgeSet, w e * x e = (1 / α) * ∑ e : G.edgeSet, w e := by
      dsimp only [x]; rw [mul_sum]; apply sum_congr rfl; intro e _; ring
    have h4 : ∑ e : G.edgeSet, w e * x e - ∑ e : G.edgeSet, w e * y₀ e = φ y₀ := by
      rw [← sum_sub_distrib]
      apply sum_congr rfl; intro e _; dsimp only [w]; ring
    linarith
  -- Extract the finite convex combination of forests giving `x`!
  dsimp only [K₀] at hx_mem
  rw [_root_.convexHull_eq] at hx_mem
  rcases hx_mem with ⟨ι, s, c, z, hc0, hcsum, hzS, hx_eq⟩
  have hpick : ∀ i : { i : ι // i ∈ s }, ∃ F : Finset G.edgeSet, F ∈ Forests ∧ edgeInd G F = z i.1 := by
    intro ⟨i, hi⟩
    have := hzS i hi
    rcases mem_image.mp (mem_coe.mp this) with ⟨F, hF, hFeq⟩
    exact ⟨F, hF, hFeq⟩
  let Forest := { i : ι // i ∈ s }
  let law : Law Forest :=
    { w := fun i => c i.1
      pos := fun i => hc0 i.1 i.2
      total := by rw [Finset.sum_coe_sort s c]; exact hcsum }
  let Fmap : Forest → Finset G.edgeSet := fun i => (hpick i).choose
  refine ⟨Forest, inferInstance, law, Fmap, fun i => (mem_filter.mp (hpick i).choose_spec.1).2, fun e => ?_⟩
  have hprob : law.prob (fun i => e ∈ Fmap i) = x e := by
    have hval := congrFun hx_eq e
    simp only [Finset.centerMass_eq_of_sum_1 _ _ hcsum, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hval
    rw [← hval]
    unfold Law.prob Law.avg
    rw [← Finset.sum_coe_sort s (fun i => c i * z i e)]
    apply sum_congr rfl; intro i _
    dsimp only [law, Fmap]
    have hze : z i.1 e = edgeInd G (hpick i).choose e := congrFun (hpick i).choose_spec.2.symm e
    rw [hze]
    dsimp only [edgeInd, bit]
    split_ifs <;> rfl
  rw [hprob]

/-! ### Part 3: Depth-mod-`r₀` Cutting of Forests into Bounded-Diameter Random Partitions -/

omit [Fintype V] in
/-- In an acyclic graph `H`, there is at most one simple path between any two vertices. -/
private theorem acyclic_unique_path {H : SimpleGraph V} (hacyc : H.IsAcyclic)
    {u v : V} (p q : H.Walk u v) (hp : p.IsPath) (hq : q.IsPath) : p = q :=
  congrArg Subtype.val ((hacyc.subsingleton_path u v).elim ⟨p, hp⟩ ⟨q, hq⟩)

omit [Fintype V] in
private theorem acyclic_adj_dist_diff {H : SimpleGraph V} (hacyc : H.IsAcyclic)
    {r u v : V} (hru : H.Reachable r u) (huv : H.Adj u v) :
    H.dist r v = H.dist r u + 1 ∨ H.dist r u = H.dist r v + 1 := by
  obtain ⟨p0, hp0_len⟩ := hru.exists_walk_length_eq_dist
  let p := p0.bypass
  have hp_path : p.IsPath := p0.bypass_isPath
  have hp_len : p.length = H.dist r u :=
    le_antisymm ((SimpleGraph.Walk.length_bypass_le_length p0).trans_eq hp0_len) (H.dist_le p)
  obtain ⟨q0, hq0_len⟩ := (hru.trans huv.reachable).exists_walk_length_eq_dist
  let q := q0.bypass
  have hq_path : q.IsPath := q0.bypass_isPath
  have hq_len : q.length = H.dist r v :=
    le_antisymm ((SimpleGraph.Walk.length_bypass_le_length q0).trans_eq hq0_len) (H.dist_le q)
  by_cases hv : v ∈ p.support
  · -- `p` already passes through `v`; split `p` at `v` into `p₁ : r → v` and `p₂ : v → u`
    let p₁ := p.takeUntil v hv
    let p₂ := p.dropUntil v hv
    have hp₁_path : p₁.IsPath := hp_path.takeUntil hv
    have hp₂_path : p₂.IsPath := hp_path.dropUntil hv
    have hp_eq : p₁.append p₂ = p := SimpleGraph.Walk.take_spec p hv
    have hq_eq : q = p₁ := acyclic_unique_path hacyc q p₁ hq_path hp₁_path
    have hp₂_eq : p₂ = SimpleGraph.Walk.cons huv.symm SimpleGraph.Walk.nil :=
      acyclic_unique_path hacyc p₂ (SimpleGraph.Walk.cons huv.symm SimpleGraph.Walk.nil)
        hp₂_path (SimpleGraph.Walk.IsPath.cons SimpleGraph.Walk.IsPath.nil (by simp [H.ne_of_adj huv.symm]))
    have hlen : p.length = p₁.length + p₂.length := by rw [← hp_eq, SimpleGraph.Walk.length_append]
    rw [hp_len, ← hq_eq, hq_len, hp₂_eq] at hlen
    exact Or.inr hlen
  · -- `v ∉ p.support`, so `p.concat huv` is a path `r → v`, hence equals `q`!
    have hpc_path : (p.concat huv).IsPath := by
      rw [SimpleGraph.Walk.isPath_def, SimpleGraph.Walk.support_concat, ← List.concat_eq_append]
      exact hp_path.support_nodup.concat hv
    have hq_eq : q = p.concat huv := acyclic_unique_path hacyc q (p.concat huv) hq_path hpc_path
    rw [← hq_len, hq_eq, SimpleGraph.Walk.length_concat, hp_len]
    exact Or.inl rfl

/-- Depth-mod-`r₀` cutting of a single forest `F`: for any `r₀ ≥ 1`, produces a uniform random
partition over `Fin r₀` where every part has `G`-distance diameter `≤ 2 * r₀` and every edge
`e ∈ F` is cut with probability `1 / r₀`. -/
theorem forest_cut_partition (G : SimpleGraph V) (F : Finset G.edgeSet)
    (hacyc : (edgeSubgraph G F).IsAcyclic) {r₀ : ℕ} (hr₀ : 1 ≤ r₀) :
    ∃ P : RandomPartition V,
      (∀ ω x y, P.part ω x = P.part ω y → (edgeSubgraph G F).Reachable x y ∧ G.dist x y ≤ 2 * r₀) ∧
      (∀ u v, (edgeSubgraph G F).Adj u v → P.sepProb u v ≤ 1 / (r₀ : ℝ)) := by
  let H := edgeSubgraph G F
  have hle : H ≤ G := edgeSubgraph_le G F
  -- Pick a canonical root in every connected component of `H`!
  let root (v : V) : V :=
    Quotient.liftOn (Quotient.mk H.reachableSetoid v)
      (fun x => (Quotient.exists_rep (Quotient.mk H.reachableSetoid x)).choose)
      (fun a b hab => by
        have heq : Quotient.mk H.reachableSetoid a = Quotient.mk H.reachableSetoid b := Quotient.sound hab
        simp [heq])
  have hroot_reach : ∀ v : V, H.Reachable (root v) v := fun v => by
    have hrep := (Quotient.exists_rep (Quotient.mk H.reachableSetoid v)).choose_spec
    exact Quotient.exact hrep
  have hroot_eq : ∀ u v : V, H.Reachable u v → root u = root v := fun u v huv => by
    have heq : Quotient.mk H.reachableSetoid u = Quotient.mk H.reachableSetoid v := Quotient.sound huv
    dsimp only [root]; rw [heq]
  let dep (v : V) : ℕ := H.dist (root v) v
  -- For any `H`-edge `u ~ v`, `dep u` and `dep v` differ by 1!
  have hdep_adj : ∀ u v : V, H.Adj u v → dep v = dep u + 1 ∨ dep u = dep v + 1 := fun u v huv => by
    have hreq : root u = root v := hroot_eq u v huv.reachable
    dsimp only [dep]; rw [← hreq]
    exact acyclic_adj_dist_diff hacyc (hroot_reach u) huv
  -- For shift `s : Fin r₀`, keep all `H`-edges whose deeper endpoint has depth `≢ s (mod r₀)`!
  let Hs (s : Fin r₀) : SimpleGraph V :=
    { Adj := fun u v => H.Adj u v ∧ max (dep u) (dep v) % r₀ ≠ s.1
      symm := ⟨fun _ _ ⟨h1, h2⟩ => ⟨h1.symm, by rwa [max_comm]⟩⟩
      loopless := ⟨fun _ ⟨h, _⟩ => H.loopless.irrefl _ h⟩ }
  have hHs_le : ∀ s, Hs s ≤ H := fun _ _ _ h => h.1
  let partFn (s : Fin r₀) (v : V) : ℕ :=
    (Fintype.equivFin (Quotient (Hs s).reachableSetoid) (Quotient.mk _ v)).1
  have : Nonempty (Fin r₀) := ⟨⟨0, hr₀⟩⟩
  let P : RandomPartition V := ⟨Fin r₀, Law.uniform (Fin r₀), partFn⟩
  refine ⟨P, ?_, ?_⟩
  · -- Diameter bound `≤ 2 * r₀`!
    intro s x y hxy
    have hq_eq : Quotient.mk (Hs s).reachableSetoid x = Quotient.mk (Hs s).reachableSetoid y :=
      (Fintype.equivFin _).injective (Fin.ext hxy)
    have hr_s : (Hs s).Reachable x y := Quotient.exact hq_eq
    have hr_H : H.Reachable x y := hr_s.mono (hHs_le s)
    refine ⟨hr_H, ?_⟩
    -- Take the unique simple path `p` in `Hs s` from `x` to `y`!
    obtain ⟨p_s⟩ := hr_s
    let p := p_s.bypass
    have hp_path : p.IsPath := p_s.bypass_isPath
    -- Every vertex `z ∈ p.support` has `dep z` strictly varying by `±1` per step,
    -- AND along any `Hs s`-edge `{a, b}`, `max (dep a) (dep b) % r₀ ≠ s.1`!
    -- Even better: pick `m₀ ∈ p.support` minimizing `dep`!
    -- In an acyclic graph `H`, for ANY path `p` from `x` to `y`, splitting `p` at `m₀` gives two paths
    -- `p₁ : m₀ → x` and `p₂ : m₀ → y` whose depths are STRICTLY INCREASING at every step!
    -- Why? If some step on `m₀ → x` decreased `dep`, there would be a local maximum `b` on `p` with
    -- TWO distinct neighbors `a, c` in `H` having `dep a = dep b - 1` and `dep c = dep b - 1`!
    -- IMPOSSIBLE in an acyclic graph (both `a` and `c` are the unique predecessor of `b` on the unique path `root b → b`)!
    have huniq_pred : ∀ b a c : V, H.Adj b a → H.Adj b c → dep b = dep a + 1 → dep b = dep c + 1 → a = c := by
      intro b a c hba hbc hda hdc
      have hra : H.Reachable (root b) a := (hroot_reach b).trans hba.reachable
      have hrc : H.Reachable (root b) c := (hroot_reach b).trans hbc.reachable
      have hreq_a : root a = root b := hroot_eq a b hba.symm.reachable
      have hreq_c : root c = root b := hroot_eq c b hbc.symm.reachable
      obtain ⟨pa0, hpa0_len⟩ := hra.exists_walk_length_eq_dist
      let pa := pa0.bypass
      have hpa_path : pa.IsPath := pa0.bypass_isPath
      have hpa_len : pa.length = H.dist (root b) a :=
        le_antisymm ((SimpleGraph.Walk.length_bypass_le_length pa0).trans_eq hpa0_len) (H.dist_le pa)
      obtain ⟨pc0, hpc0_len⟩ := hrc.exists_walk_length_eq_dist
      let pc := pc0.bypass
      have hpc_path : pc.IsPath := pc0.bypass_isPath
      have hpc_len : pc.length = H.dist (root b) c :=
        le_antisymm ((SimpleGraph.Walk.length_bypass_le_length pc0).trans_eq hpc0_len) (H.dist_le pc)
      have hb_not_a : b ∉ pa.support := fun hmem => by
        have hle1 : H.dist (root b) b ≤ (pa.takeUntil b hmem).length := H.dist_le _
        have hle2 : (pa.takeUntil b hmem).length ≤ pa.length := by
          have := SimpleGraph.Walk.take_spec pa hmem
          have hadd := congrArg SimpleGraph.Walk.length this
          rw [SimpleGraph.Walk.length_append] at hadd; omega
        dsimp only [dep] at hda; rw [hreq_a] at hda; omega
      have hb_not_c : b ∉ pc.support := fun hmem => by
        have hle1 : H.dist (root b) b ≤ (pc.takeUntil b hmem).length := H.dist_le _
        have hle2 : (pc.takeUntil b hmem).length ≤ pc.length := by
          have := SimpleGraph.Walk.take_spec pc hmem
          have hadd := congrArg SimpleGraph.Walk.length this
          rw [SimpleGraph.Walk.length_append] at hadd; omega
        dsimp only [dep] at hdc; rw [hreq_c] at hdc; omega
      have h1 : (pa.concat hba.symm).IsPath := by
        rw [SimpleGraph.Walk.isPath_def, SimpleGraph.Walk.support_concat, ← List.concat_eq_append]
        exact hpa_path.support_nodup.concat hb_not_a
      have h2 : (pc.concat hbc.symm).IsPath := by
        rw [SimpleGraph.Walk.isPath_def, SimpleGraph.Walk.support_concat, ← List.concat_eq_append]
        exact hpc_path.support_nodup.concat hb_not_c
      have heq_w : pa.concat hba.symm = pc.concat hbc.symm := acyclic_unique_path hacyc _ _ h1 h2
      have hpen : (pa.concat hba.symm).penultimate = a := SimpleGraph.Walk.penultimate_concat pa hba.symm
      have hpen' : (pc.concat hbc.symm).penultimate = c := SimpleGraph.Walk.penultimate_concat pc hbc.symm
      rw [← hpen, heq_w, hpen']
    -- Any simple path `q` in `Hs s` that starts by going UP (`dep` increasing by 1) MUST keep going UP
    -- at every step, and hence has length `< r₀` (because its depths avoid `s.1 mod r₀`)!
    have hup_len : ∀ {u v : V} (q : (Hs s).Walk u v), q.IsPath →
        (∀ w, q.support[1]? = some w → dep w = dep u + 1) → q.length < r₀ := by
      intro u v q hq hfirst
      -- Prove by induction on `q` that `∀ k < q.length, dep q[k+1] = dep q[k] + 1` and `dep q[k+1] % r₀ ≠ s.1`!
      have hmon : ∀ {a b : V} (wl : (Hs s).Walk a b), wl.IsPath →
          (∀ w, wl.support[1]? = some w → dep w = dep a + 1) →
          (∀ k (hk : k < wl.length),
            dep (wl.getVert (k + 1)) = dep a + (k + 1) ∧ dep (wl.getVert (k + 1)) % r₀ ≠ s.1) := by
        intro a b wl
        induction wl with
        | nil => intro _ _ k hk; simp at hk
        | @cons a b c hab rest ih =>
          intro hpath hf
          have hdb : dep b = dep a + 1 := hf b (by simp)
          have hmod_b : dep b % r₀ ≠ s.1 := by
            have := hab.2; rw [hdb, max_eq_right (by omega)] at this; rwa [hdb]
          have hrest_up : ∀ w, rest.support[1]? = some w → dep w = dep b + 1 := by
            intro w hw
            cases rest with
            | nil => simp at hw
            | @cons _ w' _ hbw' rest' =>
              have hweq : w' = w := Option.some.inj (by simpa using hw)
              subst hweq
              rcases hdep_adj b w' hbw'.1 with hup | hdn
              · exact hup
              · have hwa : a = w' := huniq_pred b a w' hab.1.symm hbw'.1 hdb hdn
                subst hwa
                have hnd := hpath.support_nodup
                simp only [SimpleGraph.Walk.support_cons, List.nodup_cons, List.mem_cons, not_or] at hnd
                exact (hnd.1.2 (SimpleGraph.Walk.start_mem_support rest')).elim
          intro k hk
          cases k with
          | zero =>
            simp only [SimpleGraph.Walk.getVert_cons_succ, SimpleGraph.Walk.getVert_zero, zero_add]
            exact ⟨hdb, hmod_b⟩
          | succ k =>
            have hrec := ih hpath.of_cons hrest_up k (by simpa using hk)
            simp only [SimpleGraph.Walk.getVert_cons_succ]
            exact ⟨by rw [hrec.1, hdb]; omega, hrec.2⟩
      by_contra! hge
      -- Look at `dep (q.getVert (k + 1)) = dep u + k + 1` for `k = 0, ..., r₀ - 1`:
      -- one of these `r₀` consecutive integers is `≡ s.1 (mod r₀)`!
      let k₀ : ℕ := (s.1 + r₀ - (dep u + 1) % r₀) % r₀
      have hk₀_lt : k₀ < r₀ := Nat.mod_lt _ hr₀
      have hk₀_len : k₀ < q.length := lt_of_lt_of_le hk₀_lt hge
      have hspec := hmon q hq hfirst k₀ hk₀_len
      have hmod : (dep u + (k₀ + 1)) % r₀ = s.1 := by
        have h1 : (dep u + (k₀ + 1)) % r₀ = ((dep u + 1) % r₀ + k₀) % r₀ := by
          rw [show dep u + (k₀ + 1) = (dep u + 1) + k₀ by omega, Nat.mod_add_mod]
        rw [h1]
        have h2 : ((dep u + 1) % r₀ + k₀) % r₀ = ((dep u + 1) % r₀ + (s.1 + r₀ - (dep u + 1) % r₀)) % r₀ := by
          dsimp only [k₀]; rw [Nat.add_mod_mod]
        rw [h2]
        have hlt_m : (dep u + 1) % r₀ < r₀ := Nat.mod_lt _ hr₀
        have hadd : (dep u + 1) % r₀ + (s.1 + r₀ - (dep u + 1) % r₀) = s.1 + r₀ := by omega
        rw [hadd, Nat.add_mod_right, Nat.mod_eq_of_lt s.2]
      exact hspec.2 (by rw [hspec.1, hmod])
    -- Now split `p` at a minimum-depth vertex `m₀ ∈ p.support`!
    have hsupp_ne : p.support.toFinset.Nonempty := ⟨x, List.mem_toFinset.mpr (SimpleGraph.Walk.start_mem_support p)⟩
    obtain ⟨m₀, hm₀_fin, hm₀_min⟩ := Finset.exists_min_image p.support.toFinset dep hsupp_ne
    have hm₀ : m₀ ∈ p.support := List.mem_toFinset.mp hm₀_fin
    let p₁ := (p.takeUntil m₀ hm₀).reverse
    let p₂ := p.dropUntil m₀ hm₀
    have hp₁_path : p₁.IsPath := (hp_path.takeUntil hm₀).reverse
    have hp₂_path : p₂.IsPath := hp_path.dropUntil hm₀
    have hp₁_up : ∀ w, p₁.support[1]? = some w → dep w = dep m₀ + 1 := by
      intro w hw
      cases hp1 : p₁ with
      | nil => simp [hp1] at hw
      | @cons _ w' _ hmw' rest =>
        have hweq : w' = w := Option.some.inj (by simpa [hp1] using hw)
        subst hweq
        have hw_in : w' ∈ p.support := by
          have : w' ∈ (p.takeUntil m₀ hm₀).support := by
            rw [← List.mem_reverse, ← SimpleGraph.Walk.support_reverse]
            change w' ∈ p₁.support; rw [hp1]; simp
          exact SimpleGraph.Walk.support_takeUntil_subset_support p hm₀ this
        have hle_m : dep m₀ ≤ dep w' := hm₀_min w' (List.mem_toFinset.mpr hw_in)
        rcases hdep_adj m₀ w' hmw'.1 with hup | hdn
        · exact hup
        · omega
    have hp₂_up : ∀ w, p₂.support[1]? = some w → dep w = dep m₀ + 1 := by
      intro w hw
      cases hp2 : p₂ with
      | nil => simp [hp2] at hw
      | @cons _ w' _ hmw' rest =>
        have hweq : w' = w := Option.some.inj (by simpa [hp2] using hw)
        subst hweq
        have hw_in : w' ∈ p.support :=
          SimpleGraph.Walk.support_dropUntil_subset_support p hm₀ (by change w' ∈ p₂.support; rw [hp2]; simp)
        have hle_m : dep m₀ ≤ dep w' := hm₀_min w' (List.mem_toFinset.mpr hw_in)
        rcases hdep_adj m₀ w' hmw'.1 with hup | hdn
        · exact hup
        · omega
    have hl1 : p₁.length < r₀ := hup_len p₁ hp₁_path hp₁_up
    have hl2 : p₂.length < r₀ := hup_len p₂ hp₂_path hp₂_up
    have hplen : p.length = p₁.length + p₂.length := by
      have hsp := SimpleGraph.Walk.take_spec p hm₀
      have hlen := congrArg SimpleGraph.Walk.length hsp
      rw [SimpleGraph.Walk.length_append] at hlen
      rw [← hlen, show p₁.length = (p.takeUntil m₀ hm₀).length from SimpleGraph.Walk.length_reverse _]
    have hG_dist : G.dist x y ≤ p.length := by
      have hle_tot : Hs s ≤ G := (hHs_le s).trans hle
      have := G.dist_le (p.map (SimpleGraph.Hom.ofLE hle_tot))
      rwa [SimpleGraph.Walk.length_map] at this
    omega
  · -- Edge separation probability `≤ 1 / r₀` for every `H`-edge!
    intro u v huv
    let bad : Fin r₀ := ⟨max (dep u) (dep v) % r₀, Nat.mod_lt _ hr₀⟩
    have hsub : ∀ s : Fin r₀, P.part s u ≠ P.part s v → s = bad := by
      intro s hsep
      by_contra hne
      have hne_val : max (dep u) (dep v) % r₀ ≠ s.1 := fun h => hne (Fin.ext h.symm)
      have hadj_s : (Hs s).Adj u v := ⟨huv, hne_val⟩
      have hq : Quotient.mk (Hs s).reachableSetoid u = Quotient.mk (Hs s).reachableSetoid v :=
        Quotient.sound hadj_s.reachable
      exact hsep (by simp [P, partFn, hq])
    calc P.sepProb u v
        ≤ (Law.uniform (Fin r₀)).prob (fun s => s = bad) := P.law.prob_mono hsub
      _ = 1 / (r₀ : ℝ) := by
          rw [Law.uniform_prob]
          have hcard : ∀ (dp : DecidablePred fun s : Fin r₀ => s = bad),
              (@Finset.filter _ (fun s : Fin r₀ => s = bad) dp univ).card = 1 := fun dp => by
            have : @Finset.filter _ (fun s : Fin r₀ => s = bad) dp univ = {bad} := by ext s; simp
            rw [this, card_singleton]
          rw [hcard, Fintype.card_fin]; norm_num

/-- **Master Sparse-Graph Random Partition Theorem** (Section 7.1):
In any `(1 + ε)`-sparse graph (`ε ≥ 0`), for any `r₀ ≥ 1`, there is a finite random partition
of `G`-distance diameter `≤ 2 * r₀` separating every reachable pair `(x, y)` with probability
at most `(ε + 1 / r₀) * G.dist x y`. -/
theorem sparse_random_partition (G : SimpleGraph V) {ε : ℝ} (hε : 0 ≤ ε)
    (hsp : IsSparse G (1 + ε)) {r₀ : ℕ} (hr₀ : 1 ≤ r₀) :
    ∃ P : RandomPartition V,
      (∀ ω x y, P.part ω x = P.part ω y → G.Reachable x y ∧ G.dist x y ≤ 2 * r₀) ∧
      (∀ u v, G.Adj u v → P.sepProb u v ≤ ε + 1 / (r₀ : ℝ)) ∧
      (∀ x y, G.Reachable x y → P.sepProb x y ≤ (ε + 1 / (r₀ : ℝ)) * (G.dist x y : ℝ)) := by
  have hα1 : 1 ≤ 1 + ε := by linarith
  obtain ⟨Forest, hFF, lawF, Fmap, hacyc, hcov⟩ := exists_forest_law G hα1 hsp
  have hcut : ∀ ω : Forest, ∃ P : RandomPartition V,
      (∀ s x y, P.part s x = P.part s y → (edgeSubgraph G (Fmap ω)).Reachable x y ∧ G.dist x y ≤ 2 * r₀) ∧
      (∀ u v, (edgeSubgraph G (Fmap ω)).Adj u v → P.sepProb u v ≤ 1 / (r₀ : ℝ)) :=
    fun ω => forest_cut_partition G (Fmap ω) (hacyc ω) hr₀
  choose Pc hdiam hsep using hcut
  let Ωtot := Σ ω : Forest, (Pc ω).Ω
  let lawTot : Law Ωtot :=
    { w := fun p => lawF.w p.1 * (Pc p.1).law.w p.2
      pos := fun p => mul_nonneg (lawF.pos p.1) ((Pc p.1).law.pos p.2)
      total := by
        rw [Fintype.sum_sigma]
        have hinner : ∀ ω : Forest, ∑ s : (Pc ω).Ω, lawF.w ω * (Pc ω).law.w s = lawF.w ω := fun ω => by
          rw [← mul_sum, (Pc ω).law.total, mul_one]
        simp_rw [hinner]; exact lawF.total }
  let Ptot : RandomPartition V := ⟨Ωtot, lawTot, fun p v => (Pc p.1).part p.2 v⟩
  have hedge : ∀ u v, G.Adj u v → Ptot.sepProb u v ≤ ε + 1 / (r₀ : ℝ) := by
    intro u v huv
    let e : G.edgeSet := ⟨s(u, v), G.mem_edgeSet.mpr huv⟩
    have havg : Ptot.sepProb u v = lawF.avg fun ω => (Pc ω).sepProb u v := by
      unfold RandomPartition.sepProb Law.prob Law.avg
      change ∑ p : Ωtot, lawF.w p.1 * (Pc p.1).law.w p.2 * bit ((Pc p.1).part p.2 u ≠ (Pc p.1).part p.2 v) =
          ∑ ω : Forest, lawF.w ω * ∑ s : (Pc ω).Ω, (Pc ω).law.w s * bit ((Pc ω).part s u ≠ (Pc ω).part s v)
      rw [Fintype.sum_sigma]
      simp only [mul_sum, mul_assoc]
    rw [havg]
    have hpt : ∀ ω : Forest, (Pc ω).sepProb u v ≤ bit (e ∉ Fmap ω) + 1 / (r₀ : ℝ) := by
      intro ω
      by_cases he : e ∈ Fmap ω
      · simp only [he, not_true_eq_false, bit, ite_false, zero_add]
        exact hsep ω u v ⟨huv, he⟩
      · simp only [he, not_false_eq_true, bit, ite_true]
        linarith [(Pc ω).sepProb_le_one u v, (by positivity : (0 : ℝ) ≤ 1 / (r₀ : ℝ))]
    have hnot : lawF.prob (fun ω => e ∉ Fmap ω) ≤ ε := by
      have hcomp : lawF.prob (fun ω => e ∉ Fmap ω) = 1 - lawF.prob (fun ω => e ∈ Fmap ω) := by
        have hsum : lawF.prob (fun ω => e ∈ Fmap ω) + lawF.prob (fun ω => e ∉ Fmap ω) = 1 := by
          unfold Law.prob
          rw [← Law.add]
          have : (fun ω : Forest => bit (e ∈ Fmap ω) + bit (e ∉ Fmap ω)) = fun _ => 1 := by
            funext ω; by_cases h : e ∈ Fmap ω <;> simp [bit, h]
          rw [this, Law.const]
        linarith
      rw [hcomp]
      have h1 := hcov e
      have h2 : 1 - 1 / (1 + ε) ≤ ε := by
        have hpos : 0 < 1 + ε := by linarith
        rw [sub_le_iff_le_add, one_div, ← sub_le_iff_le_add']
        have : 1 - ε ≤ (1 + ε)⁻¹ ↔ (1 - ε) * (1 + ε) ≤ 1 := by
          rw [← le_div_iff₀ hpos, one_div]
        rw [this]; nlinarith
      linarith
    calc lawF.avg (fun ω => (Pc ω).sepProb u v)
        ≤ lawF.avg (fun ω => bit (e ∉ Fmap ω) + 1 / (r₀ : ℝ)) := lawF.mono hpt
      _ = lawF.prob (fun ω => e ∉ Fmap ω) + 1 / (r₀ : ℝ) := by rw [Law.add, Law.const]; rfl
      _ ≤ ε + 1 / (r₀ : ℝ) := by linarith
  refine ⟨Ptot, fun p x y hxy => ?_, hedge, fun x y hxy => ?_⟩
  · have h := hdiam p.1 p.2 x y hxy
    exact ⟨h.1.mono (edgeSubgraph_le G (Fmap p.1)), h.2⟩
  · obtain ⟨w, hw⟩ := hxy.exists_walk_length_eq_dist
    have h := Ptot.sepProb_walk_le (by positivity) hedge w
    rwa [hw] at h

end ForestsFromSparsity

end ZeroExt
