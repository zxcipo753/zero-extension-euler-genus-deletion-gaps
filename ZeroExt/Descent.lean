module
public import ZeroExt.BundleSpread

@[expose] public section
noncomputable section
namespace ZeroExt
open Finset
open scoped Classical

/-! ### Section 8: Weighted Instance, Transport, Scalar Variation, Dichotomy, Stopped Descent, and Proposition 5.1 -/

/-! #### Part 1: Tower Accessors, Corner Fibers, Child Edges, and Edge/Corner Experiments -/

section DescentSetup

abbrev ChildTag (L : ℕ) : Type := Fin qConst × Fin dConst × Fin (2 ^ L)

instance : NeZero qConst := ⟨by have := qConst_ge_four; omega⟩

instance : NeZero dConst := ⟨by unfold dConst; omega⟩

instance (L : ℕ) : NeZero (2 ^ L) := ⟨by positivity⟩

private theorem Law.uniform_w_pos {α : Type} [Fintype α] [Nonempty α] (a : α) :
    0 < (Law.uniform α).w a := by
  have hc : (0 : ℝ) < (Fintype.card α : ℝ) := by exact_mod_cast Fintype.card_pos
  unfold Law.uniform; exact div_pos zero_lt_one hc

private theorem Law.map_w_pos_iff {α β : Type} [Fintype α] [Fintype β]
    (μ : Law α) (f : α → β) (b : β) :
    0 < (μ.map f).w b ↔ ∃ a : α, f a = b ∧ 0 < μ.w a := by
  unfold Law.map; dsimp only
  constructor
  · intro hpos
    by_contra hall; push Not at hall
    have h0 : ∑ a ∈ univ.filter (fun a : α => f a = b), μ.w a = 0 :=
      sum_eq_zero fun a ha => le_antisymm (hall a (mem_filter.mp ha).2) (μ.pos a)
    linarith
  · rintro ⟨a, hab, ha⟩
    exact lt_of_lt_of_le ha (single_le_sum (fun x _ => μ.pos x) (mem_filter.mpr ⟨mem_univ _, hab⟩))

private theorem Law.mid_comm {α : Type} [Fintype α] (μ ν : Law α) : μ.mid ν = ν.mid μ := by
  rcases μ with ⟨pw, _, _⟩; rcases ν with ⟨qw, _, _⟩
  simp only [Law.mid, Law.mk.injEq]; funext z; ring

private theorem Law.avg_comm {α β : Type} [Fintype α] [Fintype β]
    (p : Law α) (q : Law β) (f : α → β → ℝ) :
    p.avg (fun a => q.avg (fun b => f a b)) = q.avg (fun b => p.avg (fun a => f a b)) := by
  unfold Law.avg
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply sum_congr rfl; intro b _
  apply sum_congr rfl; intro a _; ring

private theorem uniform_childTag_sum (L : ℕ) (f : ChildTag L → ℝ) :
    ∑ seg : Fin qConst,
        (Law.uniform (Fin dConst × Fin (2 ^ L))).avg (fun bx => f (seg, bx.1, bx.2)) =
      (qConst : ℝ) * (Law.uniform (ChildTag L)).avg f := by
  have hq : (0 : ℝ) < (qConst : ℝ) := by have := qConst_ge_four; positivity
  have hd : (0 : ℝ) < (dConst : ℝ) := by unfold dConst; positivity
  have hn : (0 : ℝ) < (2 ^ L : ℝ) := by positivity
  have hc1 : (Fintype.card (Fin dConst × Fin (2 ^ L)) : ℝ) = (dConst : ℝ) * (2 ^ L : ℝ) := by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]; push_cast; rfl
  have hc2 : (Fintype.card (ChildTag L) : ℝ) = (qConst : ℝ) * ((dConst : ℝ) * (2 ^ L : ℝ)) := by
    rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin]
    push_cast; rfl
  rw [Law.uniform_avg, hc2]
  simp_rw [Law.uniform_avg, hc1, ← sum_div]
  have hsum : ∑ seg : Fin qConst, ∑ bx : Fin dConst × Fin (2 ^ L), f (seg, bx.1, bx.2) =
      ∑ tag : ChildTag L, f tag :=
    (Fintype.sum_prod_type f).symm
  rw [hsum]
  field_simp [hq.ne', hd.ne', hn.ne']

private theorem uniform_childTag_prob (L : ℕ) (P : ChildTag L → Prop) :
    (Law.uniform (ChildTag L)).prob P =
      (∑ seg : Fin qConst, (Law.uniform (Fin dConst × Fin (2 ^ L))).prob fun bx => P (seg, bx.1, bx.2)) /
        (qConst : ℝ) := by
  have hq : (0 : ℝ) < (qConst : ℝ) := by have := qConst_ge_four; positivity
  have h := uniform_childTag_sum L (fun tag => bit (P tag))
  unfold Law.prob
  rw [h, mul_div_cancel_left₀ _ hq.ne']

private theorem uniform_bundle_prob_le (L : ℕ) (P : Fin dConst × Fin (2 ^ L) → Prop) (M : ℝ)
    (h : ((univ.filter P).card : ℝ) ≤ (dConst : ℝ) * (2 ^ L : ℝ) * M) :
    (Law.uniform (Fin dConst × Fin (2 ^ L))).prob P ≤ M := by
  have hd : (0 : ℝ) < (dConst : ℝ) := by unfold dConst; positivity
  have hn : (0 : ℝ) < (2 ^ L : ℝ) := by positivity
  have hc : (Fintype.card (Fin dConst × Fin (2 ^ L)) : ℝ) = (dConst : ℝ) * (2 ^ L : ℝ) := by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]; push_cast; rfl
  rw [Law.uniform_prob, hc, div_le_iff₀ (mul_pos hd hn)]
  linarith

theorem hL_of_q {L : ℕ} (hLq : qConst ≤ L) : 5000 ≤ L := by
  have := qConst_eq; omega

theorem two_le_heightOfL {L : ℕ} (hLq : qConst ≤ L) : 2 ≤ heightOfL L := by
  unfold heightOfL
  have h1 : 1 ≤ Nat.clog qConst L := by
    by_contra h0; push Not at h0
    have hclog0 : Nat.clog qConst L = 0 := by omega
    have hle := Nat.le_pow_clog (by have := qConst_ge_four; omega : 1 < qConst) L
    rw [hclog0, pow_zero] at hle
    have := qConst_ge_four; omega
  omega

/-- Cast between `(towerLevel L hL 0).V` and `Bool × Fin (2 ^ L)`. -/
def topToProd (L : ℕ) (hL : 5000 ≤ L) :
    (towerLevel L hL 0).V ≃ Bool × Fin (2 ^ L) :=
  Equiv.cast (exists_topLevel L hL).some.level_V_eq

def topFromProd (L : ℕ) (hL : 5000 ≤ L) :
    Bool × Fin (2 ^ L) ≃ (towerLevel L hL 0).V :=
  (topToProd L hL).symm

private theorem topResult_adj_eq {L : ℕ} (res : TopLevelResult L) (u v : res.level.V) :
    res.level.G.Adj u v ↔
      (liftSimpleGraph topBase res.w).Adj
        (Equiv.cast res.level_V_eq u) (Equiv.cast res.level_V_eq v) := by
  cases res with
  | mk w level hVeq hGeq _ _ =>
    cases level with
    | mk V' G' _ _ _ _ _ _ _ _ =>
      dsimp only at hVeq hGeq u v ⊢
      subst hVeq
      have hG' : G' = liftSimpleGraph topBase w := hGeq
      exact iff_of_eq (congrArg (fun H : SimpleGraph (Bool × Fin (2 ^ L)) => H.Adj u v) hG')

private theorem topResult_dist_eq {L : ℕ} (res : TopLevelResult L) (u v : res.level.V) :
    res.level.G.dist u v =
      (liftSimpleGraph topBase res.w).dist
        (Equiv.cast res.level_V_eq u) (Equiv.cast res.level_V_eq v) := by
  cases res with
  | mk w level hVeq hGeq _ _ =>
    cases level with
    | mk V' G' _ _ _ _ _ _ _ _ =>
      dsimp only at hVeq hGeq u v ⊢
      subst hVeq
      have hG' : G' = liftSimpleGraph topBase w := hGeq
      exact congrArg (fun H : SimpleGraph (Bool × Fin (2 ^ L)) => H.dist u v) hG'

theorem topLevel_adj_eq (L : ℕ) (hL : 5000 ≤ L) (u v : (towerLevel L hL 0).V) :
    (towerLevel L hL 0).G.Adj u v ↔
      (liftSimpleGraph topBase (exists_topLevel L hL).some.w).Adj
        (topToProd L hL u) (topToProd L hL v) :=
  topResult_adj_eq (exists_topLevel L hL).some u v

theorem topLevel_dist_eq (L : ℕ) (hL : 5000 ≤ L) (u v : (towerLevel L hL 0).V) :
    (towerLevel L hL 0).G.dist u v =
      (liftSimpleGraph topBase (exists_topLevel L hL).some.w).dist
        (topToProd L hL u) (topToProd L hL v) :=
  topResult_dist_eq (exists_topLevel L hL).some u v

/-- The top-level edge indexed by `(b, x) ∈ Fin dConst × Fin (2 ^ L)`. -/
def topEdge (L : ℕ) (hL : 5000 ≤ L) (b : Fin dConst) (x : Fin (2 ^ L)) :
    (towerLevel L hL 0).G.edgeSet :=
  ⟨s(topFromProd L hL (false, x), topFromProd L hL (true, (exists_topLevel L hL).some.w b x)), by
    rw [SimpleGraph.mem_edgeSet, topLevel_adj_eq L hL]
    simp only [topToProd, topFromProd, Equiv.apply_symm_apply]
    exact Or.inl ⟨(b, x), rfl, rfl⟩⟩

theorem topEdge_surj (L : ℕ) (hL : 5000 ≤ L) (e : (towerLevel L hL 0).G.edgeSet) :
    ∃ (b : Fin dConst) (x : Fin (2 ^ L)), topEdge L hL b x = e := by
  rcases e with ⟨p, hp⟩
  induction p using Sym2.ind with
  | _ u v =>
    have hadj := (topLevel_adj_eq L hL u v).mp hp
    rcases hadj with ⟨⟨b, x⟩, h1, h2⟩ | ⟨⟨b, x⟩, h1, h2⟩
    · refine ⟨b, x, Subtype.ext ?_⟩
      change s(topFromProd L hL (false, x), topFromProd L hL (true, (exists_topLevel L hL).some.w b x)) = s(u, v)
      change (false, x) = topToProd L hL u at h1
      change (true, (exists_topLevel L hL).some.w b x) = topToProd L hL v at h2
      have hu : topFromProd L hL (false, x) = u :=
        (topToProd L hL).injective ((Equiv.apply_symm_apply (topToProd L hL) (false, x)).trans h1)
      have hv : topFromProd L hL (true, (exists_topLevel L hL).some.w b x) = v :=
        (topToProd L hL).injective ((Equiv.apply_symm_apply (topToProd L hL) _).trans h2)
      rw [hu, hv]
    · refine ⟨b, x, Subtype.ext ?_⟩
      change s(topFromProd L hL (false, x), topFromProd L hL (true, (exists_topLevel L hL).some.w b x)) = s(u, v)
      change (false, x) = topToProd L hL v at h1
      change (true, (exists_topLevel L hL).some.w b x) = topToProd L hL u at h2
      have hv : topFromProd L hL (false, x) = v :=
        (topToProd L hL).injective ((Equiv.apply_symm_apply (topToProd L hL) (false, x)).trans h1)
      have hu : topFromProd L hL (true, (exists_topLevel L hL).some.w b x) = u :=
        (topToProd L hL).injective ((Equiv.apply_symm_apply (topToProd L hL) _).trans h2)
      rw [hv, hu, Sym2.eq_swap]

/-- Cast between `(towerLevel L hL (k + 1)).V` and `SubVert (towerLevel L hL k).G × Fin (2 ^ L)`. -/
def stepToProd (L : ℕ) (hL : 5000 ≤ L) (k : ℕ) :
    (towerLevel L hL (k + 1)).V ≃ SubVert (towerLevel L hL k).G × Fin (2 ^ L) :=
  Equiv.cast (towerStep L hL k).child_V_eq

def stepFromProd (L : ℕ) (hL : 5000 ≤ L) (k : ℕ) :
    SubVert (towerLevel L hL k).G × Fin (2 ^ L) ≃ (towerLevel L hL (k + 1)).V :=
  (stepToProd L hL k).symm

/-- Corner fiber child of `v : (towerLevel L hL k).V` at fiber index `x : Fin (2 ^ L)`. -/
def cornerChild (L : ℕ) (hL : 5000 ≤ L) (k : ℕ) (v : (towerLevel L hL k).V) (x : Fin (2 ^ L)) :
    (towerLevel L hL (k + 1)).V :=
  stepFromProd L hL k (Sum.inl v, x)

theorem cornerChild_inj (L : ℕ) (hL : 5000 ≤ L) (k : ℕ) :
    Function.Injective (fun vx : (towerLevel L hL k).V × Fin (2 ^ L) => cornerChild L hL k vx.1 vx.2) := by
  rintro ⟨v₁, x₁⟩ ⟨v₂, x₂⟩ heq
  have h1 := (stepFromProd L hL k).injective heq
  exact Prod.ext (Sum.inl.inj (Prod.mk.inj h1).1) (Prod.mk.inj h1).2

theorem cornerChild_fiber_diam (L : ℕ) (hL : 5000 ≤ L) (k : ℕ)
    (v : (towerLevel L hL k).V) (x y : Fin (2 ^ L)) :
    (towerLevel L hL (k + 1)).G.dist (cornerChild L hL k v x) (cornerChild L hL k v y) ≤ HConst * L := by
  have h1 := stepResult_dist_eq (towerStep L hL k) (cornerChild L hL k v x) (cornerChild L hL k v y)
  have hx : Equiv.cast (towerStep L hL k).child_V_eq (cornerChild L hL k v x) = (Sum.inl v, x) :=
    Equiv.apply_symm_apply (stepToProd L hL k) (Sum.inl v, x)
  have hy : Equiv.cast (towerStep L hL k).child_V_eq (cornerChild L hL k v y) = (Sum.inl v, y) :=
    Equiv.apply_symm_apply (stepToProd L hL k) (Sum.inl v, y)
  change (towerStep L hL k).child.G.dist (cornerChild L hL k v x) (cornerChild L hL k v y) ≤ HConst * L
  rw [h1, hx, hy]
  exact (towerStep L hL k).fiber_diam (Sum.inl v) x y

theorem cornerChild_dist_ge (L : ℕ) (hL : 5000 ≤ L) (k : ℕ)
    (u v : (towerLevel L hL k).V) (x y : Fin (2 ^ L)) :
    qConst * (towerLevel L hL k).G.dist u v ≤
      (towerLevel L hL (k + 1)).G.dist (cornerChild L hL k u x) (cornerChild L hL k v y) := by
  have h1 := stepResult_dist_eq (towerStep L hL k) (cornerChild L hL k u x) (cornerChild L hL k v y)
  have hx : Equiv.cast (towerStep L hL k).child_V_eq (cornerChild L hL k u x) = (Sum.inl u, x) :=
    Equiv.apply_symm_apply (stepToProd L hL k) (Sum.inl u, x)
  have hy : Equiv.cast (towerStep L hL k).child_V_eq (cornerChild L hL k v y) = (Sum.inl v, y) :=
    Equiv.apply_symm_apply (stepToProd L hL k) (Sum.inl v, y)
  change qConst * (towerLevel L hL k).G.dist u v ≤
    (towerStep L hL k).child.G.dist (cornerChild L hL k u x) (cornerChild L hL k v y)
  rw [h1, hx, hy]
  have hproj := ((towerStep L hL k).proj_dist_le (Sum.inl u, x) (Sum.inl v, y)).1
  have hsub := subGraph_corner_dist (towerLevel L hL k).G (towerLevel L hL k).conn u v
  dsimp only at hproj
  omega

/-- Vertex at layer `r : Fin (qConst + 1)` along edge `e` of `towerLevel L hL k`, at fiber `x`. -/
def layerChild (L : ℕ) (hL : 5000 ≤ L) (k : ℕ)
    (e : (towerLevel L hL k).G.edgeSet) (r : Fin (qConst + 1)) (x : Fin (2 ^ L)) :
    (towerLevel L hL (k + 1)).V :=
  stepFromProd L hL k (layerVert (towerLevel L hL k).G e r, x)

theorem layerChild_zero (L : ℕ) (hL : 5000 ≤ L) (k : ℕ)
    (e : (towerLevel L hL k).G.edgeSet) (x : Fin (2 ^ L)) :
    layerChild L hL k e ⟨0, by have := qConst_ge_four; omega⟩ x =
      cornerChild L hL k (edgeOrient (towerLevel L hL k).G e).1 x := by
  simp [layerChild, cornerChild, layerVert]

theorem layerChild_last (L : ℕ) (hL : 5000 ≤ L) (k : ℕ)
    (e : (towerLevel L hL k).G.edgeSet) (x : Fin (2 ^ L)) :
    layerChild L hL k e ⟨qConst, Nat.lt_succ_self _⟩ x =
      cornerChild L hL k (edgeOrient (towerLevel L hL k).G e).2 x := by
  have hq0 : qConst ≠ 0 := by have := qConst_ge_four; omega
  simp [layerChild, cornerChild, layerVert, hq0]

/-- Underlying base multigraph edge of `subBase (towerLevel L hL k).G` for `(e, seg, b)`. -/
def childSubEdge (L : ℕ) (hL : 5000 ≤ L) (k : ℕ)
    (e : (towerLevel L hL k).G.edgeSet) (seg : Fin qConst) (b : Fin dConst) :
    SubEdge (towerLevel L hL k).G :=
  if h0 : seg.1 = 0 then (e, Sum.inl false)
  else if hq1 : seg.1 = qConst - 1 then (e, Sum.inl true)
  else (e, Sum.inr (⟨seg.1 - 1, by have := qConst_ge_four; omega⟩, b))

theorem childSubEdge_src (L : ℕ) (hL : 5000 ≤ L) (k : ℕ)
    (e : (towerLevel L hL k).G.edgeSet) (seg : Fin qConst) (b : Fin dConst) :
    (subBase (towerLevel L hL k).G (towerLevel L hL k).deg_le).src (childSubEdge L hL k e seg b) =
      layerVert (towerLevel L hL k).G e ⟨seg.1, by omega⟩ := by
  have hq4 := qConst_ge_four
  unfold childSubEdge
  split_ifs with h0 hq1
  · simp [subBase, subBaseSrc, h0]
  · simp [subBase, subBaseSrc, hq1]
  · simp only [subBase, subBaseSrc]; congr 1; exact Fin.ext (by dsimp only; omega)

theorem childSubEdge_dst (L : ℕ) (hL : 5000 ≤ L) (k : ℕ)
    (e : (towerLevel L hL k).G.edgeSet) (seg : Fin qConst) (b : Fin dConst) :
    (subBase (towerLevel L hL k).G (towerLevel L hL k).deg_le).dst (childSubEdge L hL k e seg b) =
      layerVert (towerLevel L hL k).G e ⟨seg.1 + 1, by omega⟩ := by
  have hq4 := qConst_ge_four
  unfold childSubEdge
  split_ifs with h0 hq1
  · simp [subBase, subBaseDst, h0]
  · simp only [subBase, subBaseDst]; congr 1; exact Fin.ext (by dsimp only; omega)
  · simp only [subBase, subBaseDst]; congr 1; exact Fin.ext (by dsimp only; omega)

/-- Segment matching permutation for `(e, seg, b)`. -/
def segPerm (L : ℕ) (hL : 5000 ≤ L) (k : ℕ)
    (e : (towerLevel L hL k).G.edgeSet) (seg : Fin qConst) (b : Fin dConst) :
    Equiv.Perm (Fin (2 ^ L)) :=
  (towerStep L hL k).w (childSubEdge L hL k e seg b)

theorem layerChild_adj_segPerm (L : ℕ) (hL : 5000 ≤ L) (k : ℕ)
    (e : (towerLevel L hL k).G.edgeSet) (seg : Fin qConst) (b : Fin dConst) (x : Fin (2 ^ L)) :
    (towerLevel L hL (k + 1)).G.Adj
      (layerChild L hL k e ⟨seg.1, by omega⟩ x)
      (layerChild L hL k e ⟨seg.1 + 1, by omega⟩ (segPerm L hL k e seg b x)) := by
  refine (stepResult_adj_eq (towerStep L hL k) _ _).mpr ?_
  have hx : Equiv.cast (towerStep L hL k).child_V_eq (layerChild L hL k e ⟨seg.1, by omega⟩ x) =
      (layerVert (towerLevel L hL k).G e ⟨seg.1, by omega⟩, x) :=
    Equiv.apply_symm_apply (stepToProd L hL k) _
  have hy : Equiv.cast (towerStep L hL k).child_V_eq
      (layerChild L hL k e ⟨seg.1 + 1, by omega⟩ (segPerm L hL k e seg b x)) =
      (layerVert (towerLevel L hL k).G e ⟨seg.1 + 1, by omega⟩, segPerm L hL k e seg b x) :=
    Equiv.apply_symm_apply (stepToProd L hL k) _
  rw [hx, hy]
  refine Or.inl ⟨(childSubEdge L hL k e seg b, x), ?_, ?_⟩
  · exact Prod.ext (childSubEdge_src L hL k e seg b) rfl
  · exact Prod.ext (childSubEdge_dst L hL k e seg b) rfl

/-- The child edge of `e : (towerLevel L hL k).G.edgeSet` indexed by `tag : ChildTag L`. -/
def childEdge (L : ℕ) (hL : 5000 ≤ L) (k : ℕ)
    (e : (towerLevel L hL k).G.edgeSet) (tag : ChildTag L) :
    (towerLevel L hL (k + 1)).G.edgeSet :=
  ⟨s(layerChild L hL k e ⟨tag.1.1, by omega⟩ tag.2.2,
     layerChild L hL k e ⟨tag.1.1 + 1, by omega⟩ (segPerm L hL k e tag.1 tag.2.1 tag.2.2)),
    layerChild_adj_segPerm L hL k e tag.1 tag.2.1 tag.2.2⟩

theorem childSubEdge_interior (L : ℕ) (hL : 5000 ≤ L) (k : ℕ)
    (e : (towerLevel L hL k).G.edgeSet) (s : Fin (qConst - 2)) (b : Fin dConst) :
    childSubEdge L hL k e ⟨s.1 + 1, by have := qConst_ge_four; omega⟩ b = (e, Sum.inr (s, b)) := by
  have hq4 := qConst_ge_four
  have hs := s.isLt
  have h0 : ¬ (⟨s.1 + 1, by omega⟩ : Fin qConst).1 = 0 := by dsimp only; omega
  have hq1 : ¬ (⟨s.1 + 1, by omega⟩ : Fin qConst).1 = qConst - 1 := by dsimp only; omega
  unfold childSubEdge
  simp only [h0, hq1, dite_false]
  exact congrArg (fun x => (e, Sum.inr (x, b))) (Fin.ext (by dsimp only; omega))

theorem childEdge_surj (L : ℕ) (hL : 5000 ≤ L) (k : ℕ)
    (c : (towerLevel L hL (k + 1)).G.edgeSet) :
    ∃ (e : (towerLevel L hL k).G.edgeSet) (tag : ChildTag L), childEdge L hL k e tag = c := by
  have hq4 := qConst_ge_four
  rcases c with ⟨p, hp⟩
  induction p using Sym2.ind with
  | _ u v =>
    have hadj := (stepResult_adj_eq (towerStep L hL k) u v).mp hp
    have hex_be : ∀ be : SubEdge (towerLevel L hL k).G,
        ∃ (e : (towerLevel L hL k).G.edgeSet) (seg : Fin qConst) (b : Fin dConst),
          childSubEdge L hL k e seg b = be := by
      rintro ⟨e, (endFlag | ⟨s, b⟩)⟩
      · cases endFlag
        · exact ⟨e, ⟨0, by omega⟩, ⟨0, by unfold dConst; omega⟩, by simp [childSubEdge]⟩
        · exact ⟨e, ⟨qConst - 1, by omega⟩, ⟨0, by unfold dConst; omega⟩, by
            simp [childSubEdge, show qConst - 1 ≠ 0 by omega]⟩
      · exact ⟨e, ⟨s.1 + 1, by omega⟩, b, childSubEdge_interior L hL k e s b⟩
    rcases hadj with ⟨⟨be, x⟩, h1, h2⟩ | ⟨⟨be, x⟩, h1, h2⟩
    · obtain ⟨e, seg, b, hbe⟩ := hex_be be
      refine ⟨e, (seg, b, x), Subtype.ext ?_⟩
      change s(layerChild L hL k e ⟨seg.1, by omega⟩ x,
        layerChild L hL k e ⟨seg.1 + 1, by omega⟩ (segPerm L hL k e seg b x)) = s(u, v)
      have hu : layerChild L hL k e ⟨seg.1, by omega⟩ x = u :=
        (stepToProd L hL k).injective (by
          simp only [layerChild, stepFromProd, Equiv.apply_symm_apply, ← childSubEdge_src L hL k e seg b, hbe]
          exact h1)
      have hv : layerChild L hL k e ⟨seg.1 + 1, by omega⟩ (segPerm L hL k e seg b x) = v :=
        (stepToProd L hL k).injective (by
          simp only [layerChild, stepFromProd, Equiv.apply_symm_apply, ← childSubEdge_dst L hL k e seg b,
            segPerm, hbe]
          exact h2)
      rw [hu, hv]
    · obtain ⟨e, seg, b, hbe⟩ := hex_be be
      refine ⟨e, (seg, b, x), Subtype.ext ?_⟩
      change s(layerChild L hL k e ⟨seg.1, by omega⟩ x,
        layerChild L hL k e ⟨seg.1 + 1, by omega⟩ (segPerm L hL k e seg b x)) = s(u, v)
      have hv : layerChild L hL k e ⟨seg.1, by omega⟩ x = v :=
        (stepToProd L hL k).injective (by
          simp only [layerChild, stepFromProd, Equiv.apply_symm_apply, ← childSubEdge_src L hL k e seg b, hbe]
          exact h1)
      have hu : layerChild L hL k e ⟨seg.1 + 1, by omega⟩ (segPerm L hL k e seg b x) = u :=
        (stepToProd L hL k).injective (by
          simp only [layerChild, stepFromProd, Equiv.apply_symm_apply, ← childSubEdge_dst L hL k e seg b,
            segPerm, hbe]
          exact h2)
      rw [hv, hu, Sym2.eq_swap]

/-- Edge experiment distribution `Y_{t - k}` on `(towerLevel L hL k).G.edgeSet` (Section 8). -/
def edgeLaw (L : ℕ) (hL : 5000 ≤ L) : ∀ k : ℕ, Law (towerLevel L hL k).G.edgeSet
  | 0 => (Law.uniform (Fin dConst × Fin (2 ^ L))).map fun bx => topEdge L hL bx.1 bx.2
  | k + 1 => (edgeLaw L hL k).bind fun e =>
      (Law.uniform (ChildTag L)).map (childEdge L hL k e)

theorem edgeLaw_w_pos (L : ℕ) (hL : 5000 ≤ L) :
    ∀ (k : ℕ) (e : (towerLevel L hL k).G.edgeSet), 0 < (edgeLaw L hL k).w e
  | 0, e => by
    obtain ⟨b, x, hbx⟩ := topEdge_surj L hL e
    exact (Law.map_w_pos_iff _ _ e).mpr ⟨(b, x), hbx, Law.uniform_w_pos (b, x)⟩
  | k + 1, c => by
    obtain ⟨e, tag, htag⟩ := childEdge_surj L hL k c
    change 0 < (edgeLaw L hL k).avg fun e' => ((Law.uniform (ChildTag L)).map (childEdge L hL k e')).w c
    unfold Law.avg
    have he_pos : 0 < (edgeLaw L hL k).w e := edgeLaw_w_pos L hL k e
    have htag_pos : 0 < ((Law.uniform (ChildTag L)).map (childEdge L hL k e)).w c :=
      (Law.map_w_pos_iff _ _ c).mpr ⟨tag, htag, Law.uniform_w_pos tag⟩
    exact lt_of_lt_of_le (mul_pos he_pos htag_pos)
      (single_le_sum (f := fun e' => (edgeLaw L hL k).w e' * ((Law.uniform (ChildTag L)).map (childEdge L hL k e')).w c)
        (fun e' _ => mul_nonneg ((edgeLaw L hL k).pos e') (Law.pos _ c)) (mem_univ e))

/-- Corner experiment distribution `X_{t - k}` on `(towerLevel L hL k).V` (Section 8). -/
def cornerLaw (L : ℕ) (hL : 5000 ≤ L) : ∀ k : ℕ, Law (towerLevel L hL k).V
  | 0 =>
    haveI : Nonempty (towerLevel L hL 0).V := (towerLevel L hL 0).conn.nonempty
    Law.uniform (towerLevel L hL 0).V
  | k + 1 => (cornerLaw L hL k).bind fun v =>
      (Law.uniform (Fin (2 ^ L))).map (cornerChild L hL k v)

/-- Joint law of `(X_{t - k}, X_{t - k - 1})` in the corner experiment. -/
def pairLaw (L : ℕ) (hL : 5000 ≤ L) (k : ℕ) :
    Law ((towerLevel L hL k).V × (towerLevel L hL (k + 1)).V) :=
  (cornerLaw L hL k).bind fun v =>
    (Law.uniform (Fin (2 ^ L))).map fun x => (v, cornerChild L hL k v x)

theorem pairLaw_avg (L : ℕ) (hL : 5000 ≤ L) (k : ℕ)
    (g : (towerLevel L hL k).V × (towerLevel L hL (k + 1)).V → ℝ) :
    (pairLaw L hL k).avg g =
      (cornerLaw L hL k).avg fun v =>
        (Law.uniform (Fin (2 ^ L))).avg fun x => g (v, cornerChild L hL k v x) := by
  simp [pairLaw]

theorem pairLaw_fst_avg (L : ℕ) (hL : 5000 ≤ L) (k : ℕ) (g : (towerLevel L hL k).V → ℝ) :
    (pairLaw L hL k).avg (fun vx => g vx.1) = (cornerLaw L hL k).avg g := by
  simp [pairLaw_avg]

theorem pairLaw_snd_avg (L : ℕ) (hL : 5000 ≤ L) (k : ℕ) (g : (towerLevel L hL (k + 1)).V → ℝ) :
    (pairLaw L hL k).avg (fun vx => g vx.2) = (cornerLaw L hL (k + 1)).avg g := by
  simp [pairLaw_avg, cornerLaw]

theorem pairLaw_w_pos_iff (L : ℕ) (hL : 5000 ≤ L) (k : ℕ)
    (v : (towerLevel L hL k).V) (z : (towerLevel L hL (k + 1)).V) :
    0 < (pairLaw L hL k).w (v, z) ↔
      0 < (cornerLaw L hL k).w v ∧ ∃ x : Fin (2 ^ L), cornerChild L hL k v x = z := by
  have hw_eq : (pairLaw L hL k).w (v, z) =
      (cornerLaw L hL k).w v *
        ∑ x ∈ univ.filter (fun x : Fin (2 ^ L) => cornerChild L hL k v x = z),
          (Law.uniform (Fin (2 ^ L))).w x := by
    unfold pairLaw Law.bind Law.map Law.avg; dsimp only
    rw [sum_eq_single v]
    · congr 1; apply sum_congr _ (fun _ _ => rfl); ext x; simp
    · intro v' _ hne
      apply mul_eq_zero_of_right
      apply sum_eq_zero; intro x hx
      simp only [mem_filter] at hx
      exfalso; exact hne (congrArg Prod.fst hx.2)
    · intro h; exact (h (mem_univ v)).elim
  rw [hw_eq]
  constructor
  · intro hpos
    have hv_pos : 0 < (cornerLaw L hL k).w v := by
      by_contra hle; push Not at hle
      have hv0 : (cornerLaw L hL k).w v = 0 := le_antisymm hle ((cornerLaw L hL k).pos v)
      rw [hv0, zero_mul] at hpos; exact lt_irrefl 0 hpos
    have hsum_pos : 0 < ∑ x ∈ univ.filter (fun x : Fin (2 ^ L) => cornerChild L hL k v x = z),
        (Law.uniform (Fin (2 ^ L))).w x := by
      by_contra hle; push Not at hle
      have hle0 : (cornerLaw L hL k).w v * ∑ x ∈ univ.filter (fun x : Fin (2 ^ L) => cornerChild L hL k v x = z),
          (Law.uniform (Fin (2 ^ L))).w x ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hv_pos.le hle
      linarith
    have hne : (univ.filter fun x : Fin (2 ^ L) => cornerChild L hL k v x = z).Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty.mp hempty, sum_empty] at hsum_pos
      exact lt_irrefl 0 hsum_pos
    obtain ⟨x, hx⟩ := hne
    exact ⟨hv_pos, x, (mem_filter.mp hx).2⟩
  · rintro ⟨hv_pos, x, hx⟩
    apply mul_pos hv_pos
    have hmem : x ∈ univ.filter (fun x' : Fin (2 ^ L) => cornerChild L hL k v x' = z) :=
      mem_filter.mpr ⟨mem_univ _, hx⟩
    have hupos : 0 < (Law.uniform (Fin (2 ^ L))).w x := by unfold Law.uniform; positivity
    exact lt_of_lt_of_le hupos (single_le_sum (fun x' _ => (Law.uniform _).pos x') hmem)

/-- Descending corner trajectory from `u : (towerLevel L hL 0).V` taking fiber `0` at every step. -/
def cornerPath (L : ℕ) (hL : 5000 ≤ L) (u : (towerLevel L hL 0).V) :
    ∀ k : ℕ, (towerLevel L hL k).V
  | 0 => u
  | k + 1 => cornerChild L hL k (cornerPath L hL u k) ⟨0, by positivity⟩

theorem cornerPath_inj (L : ℕ) (hL : 5000 ≤ L) :
    ∀ k : ℕ, Function.Injective (fun u => cornerPath L hL u k)
  | 0 => fun _ _ h => h
  | k + 1 => fun _ _ h =>
      cornerPath_inj L hL k (Prod.mk.inj (cornerChild_inj L hL k h)).1

theorem cornerLaw_w_pos_cornerPath (L : ℕ) (hL : 5000 ≤ L) (u : (towerLevel L hL 0).V) :
    ∀ k : ℕ, 0 < (cornerLaw L hL k).w (cornerPath L hL u k)
  | 0 => by
    have : Nonempty (towerLevel L hL 0).V := (towerLevel L hL 0).conn.nonempty
    have hc : (0 : ℝ) < (Fintype.card (towerLevel L hL 0).V : ℝ) := by exact_mod_cast Fintype.card_pos
    unfold cornerLaw Law.uniform; exact div_pos zero_lt_one hc
  | k + 1 => by
    change 0 < (cornerLaw L hL k).avg fun v =>
      ((Law.uniform (Fin (2 ^ L))).map (cornerChild L hL k v)).w
        (cornerChild L hL k (cornerPath L hL u k) ⟨0, by positivity⟩)
    unfold Law.avg
    have h1 := cornerLaw_w_pos_cornerPath L hL u k
    have h2 : 0 < ((Law.uniform (Fin (2 ^ L))).map (cornerChild L hL k (cornerPath L hL u k))).w
        (cornerChild L hL k (cornerPath L hL u k) ⟨0, by positivity⟩) := by
      unfold Law.map
      have hmem : (⟨0, by positivity⟩ : Fin (2 ^ L)) ∈
          univ.filter (fun x : Fin (2 ^ L) =>
            cornerChild L hL k (cornerPath L hL u k) x =
              cornerChild L hL k (cornerPath L hL u k) ⟨0, by positivity⟩) :=
        mem_filter.mpr ⟨mem_univ _, rfl⟩
      have hp : 0 < (Law.uniform (Fin (2 ^ L))).w ⟨0, by positivity⟩ := by
        have hc : (0 : ℝ) < (Fintype.card (Fin (2 ^ L)) : ℝ) := by exact_mod_cast Fintype.card_pos
        unfold Law.uniform; exact div_pos zero_lt_one hc
      exact lt_of_lt_of_le hp (single_le_sum (fun x _ => (Law.uniform _).pos x) hmem)
    exact lt_of_lt_of_le (mul_pos h1 h2)
      (single_le_sum (f := fun v => (cornerLaw L hL k).w v *
          ((Law.uniform (Fin (2 ^ L))).map (cornerChild L hL k v)).w
            (cornerChild L hL k (cornerPath L hL u k) ⟨0, by positivity⟩))
        (fun v _ => mul_nonneg ((cornerLaw L hL k).pos v) (Law.pos _ _))
        (mem_univ (cornerPath L hL u k)))

end DescentSetup

/-! #### Part 2: The Weighted 0-Extension Instance (`descentInst`) and Fractional Cost (`eq:frac`) -/

section WeightedInstance

/-- Nonterminal/terminal 0-Extension instance constructed from `(G_1, G_0)` at parameter `L ≥ qConst`. -/
def descentInst (L : ℕ) (hLq : qConst ≤ L) : ZeroExtInstance :=
  let hL : 5000 ≤ L := hL_of_q hLq
  let t : ℕ := heightOfL L
  let G1 := towerLevel L hL (t - 1)
  let G0 := towerLevel L hL t
  let htm : (t - 1) + 1 = t := by have := two_le_heightOfL hLq; omega
  let eG0 : (towerLevel L hL ((t - 1) + 1)).V ≃ G0.V :=
    Equiv.cast (congrArg (fun j => (towerLevel L hL j).V) htm)
  let pLaw : Law (G1.V × G0.V) := (pairLaw L hL (t - 1)).map (fun vx => (vx.1, eG0 vx.2))
  let eLaw : Law G1.G.edgeSet := edgeLaw L hL (t - 1)
  { V := G1.V ⊕ G0.V
    fintypeV := inferInstance
    G :=
      { Adj := fun a b =>
          match a, b with
          | Sum.inl u, Sum.inl v => G1.G.Adj u v
          | Sum.inl v, Sum.inr z => 0 < pLaw.w (v, z)
          | Sum.inr z, Sum.inl v => 0 < pLaw.w (v, z)
          | Sum.inr _, Sum.inr _ => False
        symm := ⟨fun a b h => by
          cases a <;> cases b <;> first | exact h.symm | exact h⟩
        loopless := ⟨fun a h => by
          cases a with
          | inl u => exact G1.G.loopless.irrefl u h
          | inr z => exact h⟩ }
    w := fun a b =>
      match a, b with
      | Sum.inl u, Sum.inl v => if h : G1.G.Adj u v then eLaw.w ⟨s(u, v), h⟩ else 0
      | Sum.inl v, Sum.inr z => pLaw.w (v, z) / (L : ℝ)
      | Sum.inr z, Sum.inl v => pLaw.w (v, z) / (L : ℝ)
      | Sum.inr _, Sum.inr _ => 0
    w_nonneg := fun a b => by
      cases a <;> cases b
      · dsimp only; split_ifs; exact eLaw.pos _; exact le_rfl
      · exact div_nonneg (pLaw.pos _) (by positivity)
      · exact div_nonneg (pLaw.pos _) (by positivity)
      · exact le_rfl
    w_symm := by
      rintro (u | z) (v | z')
      · dsimp only
        by_cases h : G1.G.Adj u v
        · have h' : G1.G.Adj v u := h.symm
          simp only [h, h', dite_true]; congr 1; exact Subtype.ext Sym2.eq_swap
        · have h' : ¬ G1.G.Adj v u := fun hs => h hs.symm
          simp only [h, h', dite_false]
      · rfl
      · rfl
      · rfl
    w_support := by
      rintro (u | z) (v | z') hn
      · dsimp only; split_ifs with h; exact (hn h).elim; rfl
      · dsimp only
        have hle : pLaw.w (u, z') ≤ 0 := not_lt.mp hn
        have h0 : pLaw.w (u, z') = 0 := le_antisymm hle (pLaw.pos _)
        rw [h0, zero_div]
      · dsimp only
        have hle : pLaw.w (v, z) ≤ 0 := not_lt.mp hn
        have h0 : pLaw.w (v, z) = 0 := le_antisymm hle (pLaw.pos _)
        rw [h0, zero_div]
      · rfl
    T := G0.V
    fintypeT := inferInstance
    nonemptyT := G0.conn.nonempty
    ι := Sum.inr
    ι_inj := Sum.inr_injective
    D := simpleGraphDist G0.G G0.conn
    D_pos := fun x y hne => by
      change (0 : ℝ) < (G0.G.dist x y : ℝ)
      have hpos : 0 < G0.G.dist x y := by
        by_contra h0; push Not at h0
        exact hne ((G0.G.dist_eq_zero_iff_eq_or_not_reachable.mp (Nat.eq_zero_of_le_zero h0)).resolve_right
          (not_not.mpr (G0.conn.preconnected x y)))
      exact_mod_cast hpos }

/-- Connected unweighted host graph `G_0` realizing the terminal metric of `descentInst L hLq`. -/
def descentHost (L : ℕ) (hLq : qConst ≤ L) : (descentInst L hLq).HostGraph :=
  let hL : 5000 ≤ L := hL_of_q hLq
  let G0 := towerLevel L hL (heightOfL L)
  { X := G0.V
    fintypeX := inferInstance
    H := G0.G
    len := fun _ _ => 1
    len_nonneg := fun _ _ => zero_le_one
    len_symm := fun _ _ => rfl
    mark := id
    mark_inj := Function.injective_id
    reachable := fun x y => G0.conn.preconnected x y
    realizes := fun x y => graphDist_unit_eq_dist G0.G (G0.conn.preconnected x y) }

/-- Helper: decomposing `edgeObj` of `descentInst L hLq` into its nonterminal edge expectation
plus terminal edge expectation divided by `L`. -/
theorem descentInst_edgeObj_eq (L : ℕ) (hLq : qConst ≤ L)
    (d : (descentInst L hLq).V → (descentInst L hLq).V → ℝ)
    (hd_symm : ∀ a b, d a b = d b a) :
    let hL : 5000 ≤ L := hL_of_q hLq
    let t := heightOfL L
    let htm : (t - 1) + 1 = t := by have := two_le_heightOfL hLq; omega
    let eG0 : (towerLevel L hL ((t - 1) + 1)).V ≃ (towerLevel L hL t).V :=
      Equiv.cast (congrArg (fun j => (towerLevel L hL j).V) htm)
    (descentInst L hLq).edgeObj d =
      (edgeLaw L hL (t - 1)).avg (fun e =>
        d (Sum.inl (edgeOrient (towerLevel L hL (t - 1)).G e).1)
          (Sum.inl (edgeOrient (towerLevel L hL (t - 1)).G e).2)) +
      ((pairLaw L hL (t - 1)).avg fun vx =>
        d (Sum.inl vx.1) (Sum.inr (eG0 vx.2))) / (L : ℝ) := by
  intro hL t htm eG0
  let G1 := towerLevel L hL (t - 1)
  let G0 := towerLevel L hL t
  let pLaw : Law (G1.V × G0.V) := (pairLaw L hL (t - 1)).map (fun vx => (vx.1, eG0 vx.2))
  let eLaw : Law G1.G.edgeSet := edgeLaw L hL (t - 1)
  unfold ZeroExtInstance.edgeObj
  change (1 / 2 : ℝ) * ∑ a : G1.V ⊕ G0.V, ∑ b : G1.V ⊕ G0.V, (descentInst L hLq).w a b * d a b = _
  rw [Fintype.sum_sum_type]
  simp_rw [Fintype.sum_sum_type]
  -- Simplify the four quadrants `(inl, inl)`, `(inl, inr)`, `(inr, inl)`, `(inr, inr)`:
  have h4 : ∑ z₁ : G0.V, ∑ z₂ : G0.V, (descentInst L hLq).w (Sum.inr z₁) (Sum.inr z₂) *
      d (Sum.inr z₁) (Sum.inr z₂) = 0 := by
    apply sum_eq_zero; intro z₁ _; apply sum_eq_zero; intro z₂ _
    change (0 : ℝ) * _ = 0; ring
  have h23 : ∑ z : G0.V, ∑ v : G1.V, (descentInst L hLq).w (Sum.inr z) (Sum.inl v) *
        d (Sum.inr z) (Sum.inl v) =
      ∑ v : G1.V, ∑ z : G0.V, (descentInst L hLq).w (Sum.inl v) (Sum.inr z) *
        d (Sum.inl v) (Sum.inr z) := by
    rw [sum_comm]
    apply sum_congr rfl; intro v _; apply sum_congr rfl; intro z _
    have hw : (descentInst L hLq).w (Sum.inr z) (Sum.inl v) = (descentInst L hLq).w (Sum.inl v) (Sum.inr z) :=
      (descentInst L hLq).w_symm _ _
    rw [hw]; congr 1; exact hd_symm (Sum.inr z) (Sum.inl v)
  have h2_eq : ∑ v : G1.V, ∑ z : G0.V, (descentInst L hLq).w (Sum.inl v) (Sum.inr z) *
        d (Sum.inl v) (Sum.inr z) =
      ((pairLaw L hL (t - 1)).avg fun vx => d (Sum.inl vx.1) (Sum.inr (eG0 vx.2))) / (L : ℝ) := by
    have hmap := Law.map_avg (pairLaw L hL (t - 1)) (fun vx => (vx.1, eG0 vx.2))
      (fun vz => d (Sum.inl vz.1) (Sum.inr vz.2))
    rw [← hmap]
    change ∑ v : G1.V, ∑ z : G0.V, (pLaw.w (v, z) / (L : ℝ)) * d (Sum.inl v) (Sum.inr z) =
      (∑ p : G1.V × G0.V, pLaw.w p * d (Sum.inl p.1) (Sum.inr p.2)) / (L : ℝ)
    rw [Fintype.sum_prod_type, sum_div]
    apply sum_congr rfl; intro v _; rw [sum_div]
    apply sum_congr rfl; intro z _; ring
  -- Nonterminal quadrant: `(1/2) ∑ u, ∑ v, w(u, v) * d(u, v) = ∑ e, eLaw.w e * d(e0, e1)`:
  have h1_eq : (1 / 2 : ℝ) * ∑ u : G1.V, ∑ v : G1.V,
        (descentInst L hLq).w (Sum.inl u) (Sum.inl v) * d (Sum.inl u) (Sum.inl v) =
      eLaw.avg (fun e => d (Sum.inl (edgeOrient G1.G e).1) (Sum.inl (edgeOrient G1.G e).2)) := by
    -- Bijection between `{ (u, v) // G1.G.Adj u v }` and `G1.G.edgeSet × Bool`:
    let Dpairs : Finset (G1.V × G1.V) := univ.filter fun p => G1.G.Adj p.1 p.2
    have hsum_D : ∑ u : G1.V, ∑ v : G1.V,
        (descentInst L hLq).w (Sum.inl u) (Sum.inl v) * d (Sum.inl u) (Sum.inl v) =
        ∑ p ∈ Dpairs, (if h : G1.G.Adj p.1 p.2 then eLaw.w ⟨s(p.1, p.2), h⟩ else 0) *
          d (Sum.inl p.1) (Sum.inl p.2) := by
      have hpr : (∑ u : G1.V, ∑ v : G1.V, (descentInst L hLq).w (Sum.inl u) (Sum.inl v) * d (Sum.inl u) (Sum.inl v)) =
          ∑ p : G1.V × G1.V, (descentInst L hLq).w (Sum.inl p.1) (Sum.inl p.2) * d (Sum.inl p.1) (Sum.inl p.2) :=
        (Fintype.sum_prod_type (fun p : G1.V × G1.V =>
          (descentInst L hLq).w (Sum.inl p.1) (Sum.inl p.2) * d (Sum.inl p.1) (Sum.inl p.2))).symm
      rw [hpr, Finset.sum_filter]
      apply sum_congr rfl; rintro ⟨u, v⟩ _
      change (if h : G1.G.Adj u v then eLaw.w ⟨s(u, v), h⟩ else 0) * d (Sum.inl u) (Sum.inl v) = _
      by_cases h : G1.G.Adj u v <;> simp [h]
    have hsum_EB : ∑ p ∈ Dpairs, (if h : G1.G.Adj p.1 p.2 then eLaw.w ⟨s(p.1, p.2), h⟩ else 0) *
          d (Sum.inl p.1) (Sum.inl p.2) =
        ∑ eb : G1.G.edgeSet × Bool,
          eLaw.w eb.1 * d (Sum.inl (edgeOrient G1.G eb.1).1) (Sum.inl (edgeOrient G1.G eb.1).2) := by
      let fwd (p : G1.V × G1.V) (hp : p ∈ Dpairs) : G1.G.edgeSet × Bool :=
        let e : G1.G.edgeSet := ⟨s(p.1, p.2), (mem_filter.mp hp).2⟩
        (e, decide (p.1 = (edgeOrient G1.G e).2))
      apply Finset.sum_bij fwd
      · intro _ _; exact mem_univ _
      · intro ⟨u₁, v₁⟩ h1 ⟨u₂, v₂⟩ h2 heq
        have hadj1 : G1.G.Adj u₁ v₁ := (mem_filter.mp h1).2
        have hadj2 : G1.G.Adj u₂ v₂ := (mem_filter.mp h2).2
        have he_eq : (⟨s(u₁, v₁), hadj1⟩ : G1.G.edgeSet) = ⟨s(u₂, v₂), hadj2⟩ := (Prod.mk.inj heq).1
        have hdec : decide (u₁ = (edgeOrient G1.G ⟨s(u₁, v₁), hadj1⟩).2) =
            decide (u₂ = (edgeOrient G1.G ⟨s(u₂, v₂), hadj2⟩).2) := (Prod.mk.inj heq).2
        rw [he_eq] at hdec
        have hsym : s(u₁, v₁) = s(u₂, v₂) := congrArg Subtype.val he_eq
        rcases Sym2.eq_iff.mp hsym with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rfl
        · exfalso
          set e0 := (⟨s(u₁, v₁), hadj1⟩ : G1.G.edgeSet)
          have h12 := edgeOrient_eq G1.G e0
          have hne := edgeOrient_ne G1.G e0
          rcases Sym2.eq_iff.mp h12 with ⟨ha, hb⟩ | ⟨ha, hb⟩
          · have : decide (v₁ = (edgeOrient G1.G e0).2) = true := decide_eq_true hb.symm
            have : decide (u₁ = (edgeOrient G1.G e0).2) = false := decide_eq_false (by rw [← ha]; exact hne)
            simp_all
          · have : decide (u₁ = (edgeOrient G1.G e0).2) = true := decide_eq_true hb.symm
            have : decide (v₁ = (edgeOrient G1.G e0).2) = false := decide_eq_false (by rw [← ha]; exact hne)
            simp_all
      · rintro ⟨e, b⟩ _
        cases b
        · refine ⟨((edgeOrient G1.G e).1, (edgeOrient G1.G e).2),
            mem_filter.mpr ⟨mem_univ _, edgeOrient_adj G1.G e⟩, ?_⟩
          have heq : (⟨s((edgeOrient G1.G e).1, (edgeOrient G1.G e).2), edgeOrient_adj G1.G e⟩ : G1.G.edgeSet) = e :=
            Subtype.ext (edgeOrient_eq G1.G e)
          refine Prod.ext heq ?_
          dsimp only [fwd]; rw [heq]; exact decide_eq_false (edgeOrient_ne G1.G e)
        · refine ⟨((edgeOrient G1.G e).2, (edgeOrient G1.G e).1),
            mem_filter.mpr ⟨mem_univ _, (edgeOrient_adj G1.G e).symm⟩, ?_⟩
          have heq : (⟨s((edgeOrient G1.G e).2, (edgeOrient G1.G e).1), (edgeOrient_adj G1.G e).symm⟩ : G1.G.edgeSet) = e :=
            Subtype.ext (Sym2.eq_swap.trans (edgeOrient_eq G1.G e))
          refine Prod.ext heq ?_
          dsimp only [fwd]; rw [heq]; exact decide_eq_true rfl
      · rintro ⟨u, v⟩ hp
        have hadj : G1.G.Adj u v := (mem_filter.mp hp).2
        simp only [hadj, dite_true, fwd]
        set e : G1.G.edgeSet := ⟨s(u, v), hadj⟩
        have hor := edgeOrient_eq G1.G e
        rcases Sym2.eq_iff.mp hor with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [h1, h2]
        · rw [h1, h2]; congr 1; exact hd_symm (Sum.inl u) (Sum.inl v)
    rw [hsum_D, hsum_EB, Fintype.sum_prod_type]
    simp only [Fintype.sum_bool, Law.avg]
    rw [sum_add_distrib]; ring
  have hsum_total :
      (1 / 2 : ℝ) *
        ((∑ u : G1.V, ∑ v : G1.V, (descentInst L hLq).w (Sum.inl u) (Sum.inl v) * d (Sum.inl u) (Sum.inl v) +
          ∑ u : G1.V, ∑ z : G0.V, (descentInst L hLq).w (Sum.inl u) (Sum.inr z) * d (Sum.inl u) (Sum.inr z)) +
         (∑ z : G0.V, ∑ u : G1.V, (descentInst L hLq).w (Sum.inr z) (Sum.inl u) * d (Sum.inr z) (Sum.inl u) +
          ∑ z₁ : G0.V, ∑ z₂ : G0.V, (descentInst L hLq).w (Sum.inr z₁) (Sum.inr z₂) * d (Sum.inr z₁) (Sum.inr z₂))) =
      eLaw.avg (fun e => d (Sum.inl (edgeOrient G1.G e).1) (Sum.inl (edgeOrient G1.G e).2)) +
      ((pairLaw L hL (t - 1)).avg fun vx => d (Sum.inl vx.1) (Sum.inr (eG0 vx.2))) / (L : ℝ) := by
    rw [h4, add_zero, h23, h2_eq]; linarith [h1_eq]
  simp_rw [sum_add_distrib]
  exact hsum_total

private def segCompPerm (L : ℕ) (hL : 5000 ≤ L) (k : ℕ)
    (e : (towerLevel L hL k).G.edgeSet) (b0 : Fin dConst) :
    ∀ m : ℕ, m ≤ qConst → Equiv.Perm (Fin (2 ^ L))
  | 0, _ => Equiv.refl _
  | m + 1, hm => (segCompPerm L hL k e b0 m (by omega)).trans (segPerm L hL k e ⟨m, by omega⟩ b0)

/-- **Equation `(eq:frac)`**: the earthmover relaxation optimum of `descentInst L hLq` is at most `q + H`. -/
theorem descentInst_optE_le (L : ℕ) (hLq : qConst ≤ L) :
    (descentInst L hLq).optE ≤ (qConst : ℝ) + (HConst : ℝ) := by
  let hL : 5000 ≤ L := hL_of_q hLq
  let t := heightOfL L
  have htm : (t - 1) + 1 = t := by have := two_le_heightOfL hLq; omega
  let eG0 : (towerLevel L hL ((t - 1) + 1)).V ≃ (towerLevel L hL t).V :=
    Equiv.cast (congrArg (fun j => (towerLevel L hL j).V) htm)
  let G1 := towerLevel L hL (t - 1)
  let G0 := towerLevel L hL t
  let D := (descentInst L hLq).D
  have heG0_dist : ∀ a b : (towerLevel L hL ((t - 1) + 1)).V,
      D.D (eG0 a) (eG0 b) = ((towerLevel L hL ((t - 1) + 1)).G.dist a b : ℝ) := fun a b => by
    change (G0.G.dist (eG0 a) (eG0 b) : ℝ) = _
    rw [towerLevel_dist_congr L hL htm a b]
  -- Assign each nonterminal `v ∈ V(G_1)` the uniform law on its corner fiber in `G_0`!
  let μ : (descentInst L hLq).V → Law (descentInst L hLq).T
    | Sum.inl v => (Law.uniform (Fin (2 ^ L))).map (fun x => eG0 (cornerChild L hL (t - 1) v x))
    | Sum.inr z => Law.atom z
  have hμ : (descentInst L hLq).IsEarthmover μ := fun _ => rfl
  have hle := (descentInst L hLq).optE_le hμ
  rw [ZeroExtInstance.earthmoverCost,
    descentInst_edgeObj_eq L hLq (fun a b => W D (μ a) (μ b)) (fun a b => W_symm D (μ a) (μ b))] at hle
  -- 1. Nonterminal edge coupling cost `≤ qConst` by composing one matching per segment!
  have hnonterm : ∀ e : G1.G.edgeSet,
      W D (μ (Sum.inl (edgeOrient G1.G e).1)) (μ (Sum.inl (edgeOrient G1.G e).2)) ≤ (qConst : ℝ) := by
    intro e
    -- Compose `segPerm L hL (t - 1) e seg 0` for `seg = 0, 1, ..., qConst - 1`!
    let b0 : Fin dConst := ⟨0, by unfold dConst; omega⟩
    have hwalk : ∀ (m : ℕ) (hm : m ≤ qConst) (x : Fin (2 ^ L)),
        (towerLevel L hL ((t - 1) + 1)).G.dist
          (layerChild L hL (t - 1) e ⟨0, by have := qConst_ge_four; omega⟩ x)
          (layerChild L hL (t - 1) e ⟨m, by omega⟩ (segCompPerm L hL (t - 1) e b0 m hm x)) ≤ m := by
      intro m
      induction m with
      | zero =>
        intro _ x
        simp [segCompPerm]
      | succ m ih =>
        intro hm x
        have h1 := ih (by omega) x
        have hadj := layerChild_adj_segPerm L hL (t - 1) e ⟨m, by omega⟩ b0
          (segCompPerm L hL (t - 1) e b0 m (by omega) x)
        have hc : segCompPerm L hL (t - 1) e b0 (m + 1) hm x =
            segPerm L hL (t - 1) e ⟨m, by omega⟩ b0 (segCompPerm L hL (t - 1) e b0 m (by omega) x) := rfl
        have hstep : (towerLevel L hL ((t - 1) + 1)).G.dist
            (layerChild L hL (t - 1) e ⟨m, by omega⟩ (segCompPerm L hL (t - 1) e b0 m (by omega) x))
            (layerChild L hL (t - 1) e ⟨m + 1, by omega⟩ (segCompPerm L hL (t - 1) e b0 (m + 1) hm x)) ≤ 1 := by
          rw [hc]
          exact ((towerLevel L hL ((t - 1) + 1)).G.dist_le (SimpleGraph.Walk.cons hadj SimpleGraph.Walk.nil))
        have htri := simpleGraph_dist_triangle (towerLevel L hL ((t - 1) + 1)).conn
          (layerChild L hL (t - 1) e ⟨0, by have := qConst_ge_four; omega⟩ x)
          (layerChild L hL (t - 1) e ⟨m, by omega⟩ (segCompPerm L hL (t - 1) e b0 m (by omega) x))
          (layerChild L hL (t - 1) e ⟨m + 1, by omega⟩ (segCompPerm L hL (t - 1) e b0 (m + 1) hm x))
        omega
    let φ : Equiv.Perm (Fin (2 ^ L)) := segCompPerm L hL (t - 1) e b0 qConst le_rfl
    -- Build the bijection coupling plan `π`!
    let f1 : Fin (2 ^ L) → G0.V := fun x => eG0 (cornerChild L hL (t - 1) (edgeOrient G1.G e).1 x)
    let f2 : Fin (2 ^ L) → G0.V := fun x => eG0 (cornerChild L hL (t - 1) (edgeOrient G1.G e).2 x)
    let π : Plan (μ (Sum.inl (edgeOrient G1.G e).1)) (μ (Sum.inl (edgeOrient G1.G e).2)) :=
      { law := (Law.uniform (Fin (2 ^ L))).map fun x => (f1 x, f2 (φ x))
        fst := fun a => by
          dsimp only [μ]; unfold Law.map; dsimp only
          have hfib := Finset.sum_fiberwise_of_maps_to
            (s := univ.filter (fun x : Fin (2 ^ L) => f1 x = a)) (t := (univ : Finset G0.V))
            (g := fun x => f2 (φ x)) (f := (Law.uniform (Fin (2 ^ L))).w) (fun _ _ => mem_univ _)
          refine Eq.trans ?_ (hfib.trans (sum_congr (by ext x; simp only [mem_filter, mem_univ, true_and, f1]; rfl) fun _ _ => rfl))
          apply sum_congr rfl; intro b _
          apply sum_congr _ (fun _ _ => rfl)
          ext x; simp only [mem_filter, mem_univ, true_and]; exact Prod.ext_iff
        snd := fun b => by
          dsimp only [μ]; unfold Law.map; dsimp only
          have hfib := Finset.sum_fiberwise_of_maps_to
            (s := univ.filter (fun x : Fin (2 ^ L) => f2 (φ x) = b)) (t := (univ : Finset G0.V))
            (g := f1) (f := (Law.uniform (Fin (2 ^ L))).w) (fun _ _ => mem_univ _)
          have h1 : ∑ a : G0.V, ∑ x ∈ univ.filter (fun x : Fin (2 ^ L) => (f1 x, f2 (φ x)) = (a, b)),
              (Law.uniform (Fin (2 ^ L))).w x =
              ∑ x ∈ univ.filter (fun x : Fin (2 ^ L) => f2 (φ x) = b), (Law.uniform (Fin (2 ^ L))).w x := by
            refine Eq.trans ?_ hfib
            apply sum_congr rfl; intro a _
            apply sum_congr _ (fun _ _ => rfl)
            ext x; simp only [mem_filter, mem_univ, true_and]; exact Prod.ext_iff.trans and_comm
          have h2 : ∑ x ∈ univ.filter (fun x : Fin (2 ^ L) => f2 (φ x) = b), (Law.uniform (Fin (2 ^ L))).w x =
              ∑ x ∈ univ.filter (fun x : Fin (2 ^ L) => f2 x = b), (Law.uniform (Fin (2 ^ L))).w x := by
            apply Finset.sum_bij (fun x _ => φ x)
            · intro x hx; exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hx).2⟩
            · intro x₁ _ x₂ _ h; exact φ.injective h
            · intro y hy; exact ⟨φ.symm y, mem_filter.mpr ⟨mem_univ _, by simpa [f2] using (mem_filter.mp hy).2⟩, by simp⟩
            · intro _ _; rfl
          exact h1.trans (h2.trans (sum_congr (by ext x; simp only [mem_filter, mem_univ, true_and, f2]; rfl) fun _ _ => rfl)) }
    have hcost : π.cost D ≤ (qConst : ℝ) := by
      simp only [Plan.cost, π, Law.map_avg]
      apply (Law.uniform _).upper; intro x
      dsimp only [f1, f2]
      rw [heG0_dist, ← layerChild_zero L hL (t - 1) e x, ← layerChild_last L hL (t - 1) e (φ x)]
      exact_mod_cast hwalk qConst le_rfl x
    exact (W_le_cost D π).trans hcost
  -- 2. Terminal edge coupling cost `≤ HConst * L` by fiber diameter!
  have hterm : (pairLaw L hL (t - 1)).avg (fun vx => W D (μ (Sum.inl vx.1)) (μ (Sum.inr (eG0 vx.2)))) ≤
      (HConst : ℝ) * (L : ℝ) := by
    rw [pairLaw_avg]
    apply (cornerLaw L hL (t - 1)).upper; intro v
    apply (Law.uniform (Fin (2 ^ L))).upper; intro x
    have h1 := W_le_cost D (Plan.prod (μ (Sum.inl v)) (μ (Sum.inr (eG0 (cornerChild L hL (t - 1) v x)))))
    have hprod : (Plan.prod (μ (Sum.inl v)) (Law.atom (eG0 (cornerChild L hL (t - 1) v x)))).cost D =
        (Law.uniform (Fin (2 ^ L))).avg fun y =>
          D.D (eG0 (cornerChild L hL (t - 1) v y)) (eG0 (cornerChild L hL (t - 1) v x)) := by
      calc (Plan.prod (μ (Sum.inl v)) (Law.atom (eG0 (cornerChild L hL (t - 1) v x)))).cost D
          = (μ (Sum.inl v)).avg (fun a => (Law.atom (eG0 (cornerChild L hL (t - 1) v x))).avg (fun b => D.D a b)) :=
            Law.prod_avg _ _ (fun p => D.D p.1 p.2)
        _ = (μ (Sum.inl v)).avg (fun a => D.D a (eG0 (cornerChild L hL (t - 1) v x))) := by
            congr 1; funext a; exact Law.atom_avg _ _
        _ = (Law.uniform (Fin (2 ^ L))).avg fun y =>
              D.D (eG0 (cornerChild L hL (t - 1) v y)) (eG0 (cornerChild L hL (t - 1) v x)) :=
            Law.map_avg (Law.uniform (Fin (2 ^ L))) (fun y => eG0 (cornerChild L hL (t - 1) v y))
              (fun a => D.D a (eG0 (cornerChild L hL (t - 1) v x)))
    refine h1.trans (hprod.le.trans ?_)
    apply (Law.uniform (Fin (2 ^ L))).upper; intro y
    rw [heG0_dist]
    have hdiam := cornerChild_fiber_diam L hL (t - 1) v y x
    have hcast : ((HConst * L : ℕ) : ℝ) = (HConst : ℝ) * (L : ℝ) := by push_cast; rfl
    rw [← hcast]; exact_mod_cast hdiam
  have hLpos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (by omega : 0 < L)
  have h1 : (edgeLaw L hL (t - 1)).avg (fun e =>
      W D (μ (Sum.inl (edgeOrient G1.G e).1)) (μ (Sum.inl (edgeOrient G1.G e).2))) ≤ (qConst : ℝ) :=
    (edgeLaw L hL (t - 1)).upper hnonterm
  have h2 : ((pairLaw L hL (t - 1)).avg fun vx => W D (μ (Sum.inl vx.1)) (μ (Sum.inr (eG0 vx.2)))) / (L : ℝ) ≤
      (HConst : ℝ) := by
    rw [div_le_iff₀ hLpos]; exact hterm
  linarith

/-- The metric relaxation optimum `P` of `descentInst L hLq` is strictly positive! -/
theorem descentInst_optP_pos (L : ℕ) (hLq : qConst ≤ L) :
    0 < (descentInst L hLq).optP := by
  let hL : 5000 ≤ L := hL_of_q hLq
  let t := heightOfL L
  have htm : (t - 1) + 1 = t := by have := two_le_heightOfL hLq; omega
  let eG0 : (towerLevel L hL ((t - 1) + 1)).V ≃ (towerLevel L hL t).V :=
    Equiv.cast (congrArg (fun j => (towerLevel L hL j).V) htm)
  -- Pick two distinct top vertices `u₁ ≠ u₂` and descend to distinct charged terminals `z₁ ≠ z₂`!
  let u₁ : (towerLevel L hL 0).V := topFromProd L hL (false, ⟨0, by positivity⟩)
  let u₂ : (towerLevel L hL 0).V := topFromProd L hL (true, ⟨0, by positivity⟩)
  have hu12 : u₁ ≠ u₂ := fun h => by
    have := (topFromProd L hL).injective h; cases this
  let v₁ := cornerPath L hL u₁ (t - 1)
  let v₂ := cornerPath L hL u₂ (t - 1)
  let z₁ : (towerLevel L hL t).V := eG0 (cornerChild L hL (t - 1) v₁ ⟨0, by positivity⟩)
  let z₂ : (towerLevel L hL t).V := eG0 (cornerChild L hL (t - 1) v₂ ⟨0, by positivity⟩)
  have hz12 : z₁ ≠ z₂ := fun h => by
    have h1 := eG0.injective h
    have h2 := (Prod.mk.inj (cornerChild_inj L hL (t - 1) h1)).1
    exact hu12 (cornerPath_inj L hL (t - 1) h2)
  have hw_t1 : 0 < (descentInst L hLq).w (Sum.inl v₁) (Sum.inr z₁) := by
    have hp := (pairLaw_w_pos_iff L hL (t - 1) v₁ (cornerChild L hL (t - 1) v₁ ⟨0, by positivity⟩)).mpr
      ⟨cornerLaw_w_pos_cornerPath L hL u₁ (t - 1), ⟨0, by positivity⟩, rfl⟩
    have hLpos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (by omega : 0 < L)
    exact div_pos ((Law.map_w_pos_iff _ _ (v₁, z₁)).mpr ⟨(v₁, cornerChild L hL (t - 1) v₁ ⟨0, by positivity⟩), rfl, hp⟩) hLpos
  have hw_t2 : 0 < (descentInst L hLq).w (Sum.inl v₂) (Sum.inr z₂) := by
    have hp := (pairLaw_w_pos_iff L hL (t - 1) v₂ (cornerChild L hL (t - 1) v₂ ⟨0, by positivity⟩)).mpr
      ⟨cornerLaw_w_pos_cornerPath L hL u₂ (t - 1), ⟨0, by positivity⟩, rfl⟩
    have hLpos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (by omega : 0 < L)
    exact div_pos ((Law.map_w_pos_iff _ _ (v₂, z₂)).mpr ⟨(v₂, cornerChild L hL (t - 1) v₂ ⟨0, by positivity⟩), rfl, hp⟩) hLpos
  -- Build a simple path in `G1` from `v₁` to `v₂` and extend to `(Sum.inr z₁) → ... → (Sum.inr z₂)`!
  obtain ⟨p1⟩ := (towerLevel L hL (t - 1)).conn.preconnected v₁ v₂
  let pG1 : (descentInst L hLq).G.Walk (Sum.inl v₁) (Sum.inl v₂) :=
    p1.toPath.1.map ⟨Sum.inl, fun h => h⟩
  have h1adj : (descentInst L hLq).G.Adj (Sum.inr z₁) (Sum.inl v₁) := by
    by_contra hn
    have h0 := (descentInst L hLq).w_support (Sum.inr z₁) (Sum.inl v₁) hn
    have hsym := (descentInst L hLq).w_symm (Sum.inr z₁) (Sum.inl v₁)
    linarith
  have h2adj : (descentInst L hLq).G.Adj (Sum.inl v₂) (Sum.inr z₂) := by
    by_contra hn
    have := (descentInst L hLq).w_support _ _ hn; linarith
  let pFull : (descentInst L hLq).G.Walk (Sum.inr z₁) (Sum.inr z₂) :=
    (SimpleGraph.Walk.cons h1adj (pG1.concat h2adj)).bypass
  have hpFull_path : pFull.IsPath := SimpleGraph.Walk.bypass_isPath _
  -- Positive minimum edge weight across ALL edges of `descentInst.G`:
  have hall_w_pos : ∀ a b : (descentInst L hLq).V, (descentInst L hLq).G.Adj a b →
      0 < (descentInst L hLq).w a b := by
    rintro (u | z) (v | z') hadj
    · change (towerLevel L hL (t - 1)).G.Adj u v at hadj
      change 0 < if h : (towerLevel L hL (t - 1)).G.Adj u v then (edgeLaw L hL (t - 1)).w ⟨s(u, v), h⟩ else 0
      simp only [hadj, dite_true]; exact edgeLaw_w_pos L hL (t - 1) _
    · exact div_pos hadj (by exact_mod_cast (by omega : 0 < L))
    · exact div_pos hadj (by exact_mod_cast (by omega : 0 < L))
    · exact hadj.elim
  let Eall : Finset ((descentInst L hLq).V × (descentInst L hLq).V) :=
    univ.filter fun ab => (descentInst L hLq).G.Adj ab.1 ab.2
  have hEne : Eall.Nonempty := ⟨(Sum.inr z₁, Sum.inl v₁), mem_filter.mpr ⟨mem_univ _, h1adj⟩⟩
  let wMin : ℝ := Eall.inf' hEne fun ab => (descentInst L hLq).w ab.1 ab.2
  have hwMin_pos : 0 < wMin := by
    obtain ⟨ab, hab, heq⟩ := exists_mem_eq_inf' hEne fun ab => (descentInst L hLq).w ab.1 ab.2
    rw [show wMin = (descentInst L hLq).w ab.1 ab.2 from heq]
    exact hall_w_pos ab.1 ab.2 (mem_filter.mp hab).2
  have hDpos : 0 < (descentInst L hLq).D.D z₁ z₂ := (descentInst L hLq).D_pos z₁ z₂ hz12
  have hlb : 0 < (wMin / 2) * (descentInst L hLq).D.D z₁ z₂ := by positivity
  refine lt_of_lt_of_le hlb (le_csInf (descentInst L hLq).optP_nonempty ?_)
  rintro _ ⟨ρ, hρ, rfl⟩
  -- Along the simple path `pFull`, edges are distinct so `∑_{e ∈ pFull} ρ(e) ≤ (1/wMin) * ∑_{a, b} w(a, b) ρ(a, b)`!
  have hwalk_le : ∀ {a b : (descentInst L hLq).V} (q : (descentInst L hLq).G.Walk a b),
      q.IsPath → wMin * ρ.D a b ≤ ∑ e ∈ q.edges.toFinset,
        ∑ p ∈ (univ : Finset ((descentInst L hLq).V × (descentInst L hLq).V)).filter
          (fun p => s(p.1, p.2) = e), (descentInst L hLq).w p.1 p.2 * ρ.D p.1 p.2 := by
    intro a b q
    induction q with
    | nil => intro _; simp [ρ.refl]
    | @cons a b c hab rest ih =>
      intro hpath
      have hnot_mem : s(a, b) ∉ rest.edges := by
        intro hm
        have ha_in : a ∈ rest.support := SimpleGraph.Walk.fst_mem_support_of_mem_edges rest hm
        have hnd := hpath.support_nodup
        simp only [SimpleGraph.Walk.support_cons, List.nodup_cons] at hnd
        exact hnd.1 ha_in
      have hrest_path : rest.IsPath := hpath.of_cons
      have h1 := ih hrest_path
      have hnot_fin : s(a, b) ∉ rest.edges.toFinset := by simpa using hnot_mem
      have hins : (SimpleGraph.Walk.cons hab rest).edges.toFinset = insert s(a, b) rest.edges.toFinset := by
        simp [SimpleGraph.Walk.edges_cons]
      rw [hins, sum_insert hnot_fin]
      have hstep : wMin * ρ.D a b ≤ ∑ p ∈ (univ : Finset _).filter (fun p : (descentInst L hLq).V × (descentInst L hLq).V =>
            s(p.1, p.2) = s(a, b)), (descentInst L hLq).w p.1 p.2 * ρ.D p.1 p.2 := by
        have hmem : (a, b) ∈ (univ : Finset _).filter (fun p : (descentInst L hLq).V × (descentInst L hLq).V =>
            s(p.1, p.2) = s(a, b)) := mem_filter.mpr ⟨mem_univ _, rfl⟩
        have hwle : wMin ≤ (descentInst L hLq).w a b :=
          Finset.inf'_le (f := fun ab : (descentInst L hLq).V × (descentInst L hLq).V =>
            (descentInst L hLq).w ab.1 ab.2) (show (a, b) ∈ Eall from mem_filter.mpr ⟨mem_univ _, hab⟩)
        exact (mul_le_mul_of_nonneg_right hwle (ρ.pos a b)).trans
          (single_le_sum (fun p _ => mul_nonneg ((descentInst L hLq).w_nonneg p.1 p.2) (ρ.pos p.1 p.2)) hmem)
      have htri := mul_le_mul_of_nonneg_left (ρ.tri a b c) hwMin_pos.le
      linarith
  have h1 := hwalk_le pFull hpFull_path
  have hsum_le : ∑ e ∈ pFull.edges.toFinset,
      ∑ p ∈ (univ : Finset ((descentInst L hLq).V × (descentInst L hLq).V)).filter
        (fun p => s(p.1, p.2) = e), (descentInst L hLq).w p.1 p.2 * ρ.D p.1 p.2 ≤
      ∑ a : (descentInst L hLq).V, ∑ b : (descentInst L hLq).V, (descentInst L hLq).w a b * ρ.D a b := by
    have hpr : (∑ a : (descentInst L hLq).V, ∑ b : (descentInst L hLq).V, (descentInst L hLq).w a b * ρ.D a b) =
        ∑ p : (descentInst L hLq).V × (descentInst L hLq).V, (descentInst L hLq).w p.1 p.2 * ρ.D p.1 p.2 :=
      (Fintype.sum_prod_type (fun p : (descentInst L hLq).V × (descentInst L hLq).V =>
        (descentInst L hLq).w p.1 p.2 * ρ.D p.1 p.2)).symm
    rw [hpr]
    have hfib := Finset.sum_fiberwise_of_maps_to
      (s := (univ : Finset ((descentInst L hLq).V × (descentInst L hLq).V)))
      (t := (univ : Finset (Sym2 (descentInst L hLq).V)))
      (g := fun p => s(p.1, p.2))
      (f := fun p => (descentInst L hLq).w p.1 p.2 * ρ.D p.1 p.2) (fun _ _ => mem_univ _)
    rw [← hfib]
    exact Finset.sum_le_sum_of_subset_of_nonneg (subset_univ _) fun e _ _ =>
      sum_nonneg fun p _ => mul_nonneg ((descentInst L hLq).w_nonneg p.1 p.2) (ρ.pos p.1 p.2)
  have hρ_eq : ρ.D (Sum.inr z₁) (Sum.inr z₂) = (descentInst L hLq).D.D z₁ z₂ := hρ z₁ z₂
  rw [hρ_eq] at h1
  unfold ZeroExtInstance.metricCost ZeroExtInstance.edgeObj
  linarith

/-- Vertex counts, edge counts, and single-nontrivial-component structure of `descentInst` and `descentHost`. -/
theorem descentInst_structure (L : ℕ) (hLq : qConst ≤ L) :
    let inst := descentInst L hLq
    let host := descentHost L hLq
    2 ≤ Fintype.card inst.T ∧
    Fintype.card inst.T ≤ envelopeU L ∧
    Fintype.card inst.V ≤ 2 * Fintype.card inst.T ∧
    Fintype.card inst.G.edgeSet ≤ 101 * Fintype.card inst.T ∧
    Fintype.card host.X = Fintype.card inst.T ∧
    Fintype.card host.H.edgeSet ≤ 101 * Fintype.card inst.T ∧
    host.H.Connected ∧
    ∃ root : inst.V, ∀ v : inst.V, (∃ w, inst.G.Adj v w) → inst.G.Reachable root v := by
  intro inst host
  let hL : 5000 ≤ L := hL_of_q hLq
  let t := heightOfL L
  have ht2 := two_le_heightOfL hLq
  have htm : (t - 1) + 1 = t := by omega
  let G1 := towerLevel L hL (t - 1)
  let G0 := towerLevel L hL t
  have henv := towerLevel_envelope L hL t
  have hT_ge2 : 2 ≤ Fintype.card inst.T := by
    change 2 ≤ Fintype.card G0.V
    have hpow : 1 ≤ (2 ^ L) ^ (t + 1) := Nat.one_le_pow _ _ (Nat.one_le_pow _ _ (by decide))
    have h2 : 2 ≤ 2 * (2 ^ L) ^ (t + 1) := Nat.mul_le_mul_left 2 hpow
    exact h2.trans henv.1
  have hT_le_U : Fintype.card inst.T ≤ envelopeU L := henv.2
  have hN1_le_N0 : Fintype.card G1.V ≤ Fintype.card G0.V := by
    have hstep := (towerLevel_succ_card_bounds L hL (t - 1)).1
    have hcast : Fintype.card (towerLevel L hL ((t - 1) + 1)).V = Fintype.card G0.V :=
      Fintype.card_congr (Equiv.cast (congrArg (fun j => (towerLevel L hL j).V) htm))
    have h2pos : 1 ≤ 2 ^ L := Nat.one_le_pow _ _ (by decide)
    calc Fintype.card G1.V = 1 * Fintype.card G1.V := (one_mul _).symm
      _ ≤ 2 ^ L * Fintype.card G1.V := Nat.mul_le_mul_right _ h2pos
      _ ≤ Fintype.card (towerLevel L hL ((t - 1) + 1)).V := hstep
      _ = Fintype.card G0.V := hcast
  have hV_le : Fintype.card inst.V ≤ 2 * Fintype.card inst.T := by
    change Fintype.card (G1.V ⊕ G0.V) ≤ 2 * Fintype.card G0.V
    rw [Fintype.card_sum]; omega
  have hE0_le : Fintype.card host.H.edgeSet ≤ 101 * Fintype.card inst.T := by
    change Fintype.card G0.G.edgeSet ≤ 101 * Fintype.card G0.V
    have := G0.card_E_le; omega
  -- Input edge count `≤ |E(G_1)| + |V(G_0)| ≤ 100 N_1 + N_0 ≤ 101 N_0` (each terminal has at most 1 neighbor!)
  have hE_inst_le : Fintype.card inst.G.edgeSet ≤ 101 * Fintype.card inst.T := by
    let eG0 : (towerLevel L hL ((t - 1) + 1)).V ≃ G0.V :=
      Equiv.cast (congrArg (fun j => (towerLevel L hL j).V) htm)
    let pLaw : Law (G1.V × G0.V) := (pairLaw L hL (t - 1)).map (fun vx => (vx.1, eG0 vx.2))
    -- Every terminal `z : G0.V` has at most ONE `v : G1.V` with `0 < pLaw.w (v, z)`!
    have huniq_parent : ∀ (v₁ v₂ : G1.V) (z : G0.V),
        0 < pLaw.w (v₁, z) → 0 < pLaw.w (v₂, z) → v₁ = v₂ := by
      intro v₁ v₂ z h1 h2
      have hget : ∀ v, 0 < pLaw.w (v, z) → ∃ x : Fin (2 ^ L), eG0 (cornerChild L hL (t - 1) v x) = z := by
        intro v hv
        obtain ⟨⟨v', z'⟩, heqv, hpos⟩ := (Law.map_w_pos_iff _ _ (v, z)).mp hv
        have hv' : v' = v := (Prod.mk.inj heqv).1
        have hz' : eG0 z' = z := (Prod.mk.inj heqv).2
        subst hv'
        obtain ⟨_, x, hx⟩ := (pairLaw_w_pos_iff L hL (t - 1) v' z').mp hpos
        exact ⟨x, by rw [hx, hz']⟩
      obtain ⟨x₁, hx₁⟩ := hget v₁ h1
      obtain ⟨x₂, hx₂⟩ := hget v₂ h2
      have hc := eG0.injective (hx₁.trans hx₂.symm)
      exact (Prod.mk.inj (cornerChild_inj L hL (t - 1) hc)).1
    -- Inject `inst.G.edgeSet` into `G1.G.edgeSet ⊕ G0.V`!
    have hcard_inj : Fintype.card inst.G.edgeSet ≤ Fintype.card (G1.G.edgeSet ⊕ G0.V) := by
      have hchoose : ∀ e : inst.G.edgeSet, ∃ p : inst.V × inst.V, s(p.1, p.2) = e.1 := fun ⟨p, _⟩ => by
        induction p using Sym2.ind with | _ a b => exact ⟨(a, b), rfl⟩
      let encPair : (a b : inst.V) → inst.G.Adj a b → G1.G.edgeSet ⊕ G0.V
        | Sum.inl u, Sum.inl v, h => Sum.inl ⟨s(u, v), h⟩
        | Sum.inl _, Sum.inr z, _ => Sum.inr z
        | Sum.inr z, Sum.inl _, _ => Sum.inr z
        | Sum.inr _, Sum.inr _, h => False.elim h
      have hencPair_inj : ∀ (a₁ b₁ a₂ b₂ : inst.V) (h₁ : inst.G.Adj a₁ b₁) (h₂ : inst.G.Adj a₂ b₂),
          encPair a₁ b₁ h₁ = encPair a₂ b₂ h₂ → s(a₁, b₁) = s(a₂, b₂) := by
        rintro (u₁ | z₁) (v₁ | w₁) (u₂ | z₂) (v₂ | w₂) h₁ h₂ heq
        · exact congrArg (Sym2.map Sum.inl) (congrArg Subtype.val (Sum.inl.inj heq))
        · cases heq
        · cases heq
        · exact h₂.elim
        · cases heq
        · have hz : w₁ = w₂ := Sum.inr.inj heq; subst hz
          have hv := huniq_parent u₁ u₂ w₁ h₁ h₂; subst hv; rfl
        · have hz : w₁ = z₂ := Sum.inr.inj heq; subst hz
          have hv := huniq_parent u₁ v₂ w₁ h₁ h₂; subst hv; exact Sym2.eq_swap
        · exact h₂.elim
        · cases heq
        · have hz : z₁ = w₂ := Sum.inr.inj heq; subst hz
          have hv := huniq_parent v₁ u₂ z₁ h₁ h₂; subst hv; exact Sym2.eq_swap
        · have hz : z₁ = z₂ := Sum.inr.inj heq; subst hz
          have hv := huniq_parent v₁ v₂ z₁ h₁ h₂; subst hv; rfl
        · exact h₂.elim
        · exact h₁.elim
        · exact h₁.elim
        · exact h₁.elim
        · exact h₁.elim
      let enc (e : inst.G.edgeSet) : G1.G.edgeSet ⊕ G0.V :=
        let p := (hchoose e).choose
        encPair p.1 p.2 (inst.G.mem_edgeSet.mp ((hchoose e).choose_spec ▸ e.2))
      apply Fintype.card_le_of_injective enc
      intro e₁ e₂ heq
      apply Subtype.ext
      rw [← (hchoose e₁).choose_spec, ← (hchoose e₂).choose_spec]
      exact hencPair_inj _ _ _ _ _ _ heq
    rw [Fintype.card_sum] at hcard_inj
    have hE1 := G1.card_E_le
    change Fintype.card inst.G.edgeSet ≤ 101 * Fintype.card G0.V
    omega
  refine ⟨hT_ge2, hT_le_U, hV_le, hE_inst_le, rfl, hE0_le, G0.conn, ?_⟩
  -- Every non-isolated vertex is reachable from `Sum.inl root1` (`root1 ∈ G1.V`)!
  let root1 : G1.V := G1.conn.nonempty.some
  refine ⟨Sum.inl root1, fun v hv => ?_⟩
  rcases v with u | z
  · obtain ⟨w⟩ := G1.conn.preconnected root1 u
    exact ⟨w.map ⟨Sum.inl, fun h => h⟩⟩
  · obtain ⟨w, hzw⟩ := hv
    rcases w with u | z'
    · obtain ⟨p⟩ := G1.conn.preconnected root1 u
      exact ⟨(p.map ⟨Sum.inl, fun h => h⟩).concat hzw.symm⟩
    · exact hzw.elim

end WeightedInstance

/-! #### Part 3: Conditional Laws, Transport (`eq:transport`, `eq:layers`), Scalar Variation (`lem:variation`), and `eq:cuts` -/

section TransportAndVariation

variable (L : ℕ) (hLq : qConst ≤ L)

/-- Helper: level index `lvlIdx L r = (heightOfL L - 1) - r` (`0 ≤ r ≤ heightOfL L - 1`),
so `r = 0` corresponds to `G_1`, `r = heightOfL L - 1` corresponds to `G_t`, and `i = r + 1`. -/
def lvlIdx (r : ℕ) : ℕ := (heightOfL L - 1) - r

/-- Cast vertex of `towerLevel L hL ((lvlIdx L (r + 1)) + 1)` to `towerLevel L hL (lvlIdx L r)`
when `r + 1 ≤ heightOfL L - 1`. -/
def stepDownVert (r : ℕ) (hr : r + 1 ≤ heightOfL L - 1) :
    (towerLevel L (hL_of_q hLq) (lvlIdx L (r + 1) + 1)).V ≃
      (towerLevel L (hL_of_q hLq) (lvlIdx L r)).V :=
  Equiv.cast (congrArg (fun j => (towerLevel L (hL_of_q hLq) j).V) (by unfold lvlIdx; omega))

def stepDownEdge (r : ℕ) (hr : r + 1 ≤ heightOfL L - 1) :
    (towerLevel L (hL_of_q hLq) (lvlIdx L (r + 1) + 1)).G.edgeSet ≃
      (towerLevel L (hL_of_q hLq) (lvlIdx L r)).G.edgeSet :=
  Equiv.cast (congrArg (fun j => ((towerLevel L (hL_of_q hLq) j).G.edgeSet : Type)) (by unfold lvlIdx; omega))

private theorem cast_edgeOrient_eq (a b : ℕ) (hab : a = b)
    (c : (towerLevel L (hL_of_q hLq) a).G.edgeSet) :
    (edgeOrient (towerLevel L (hL_of_q hLq) b).G
        (Equiv.cast (congrArg (fun j => ((towerLevel L (hL_of_q hLq) j).G.edgeSet : Type)) hab) c)).1 =
      Equiv.cast (congrArg (fun j => (towerLevel L (hL_of_q hLq) j).V) hab)
        (edgeOrient (towerLevel L (hL_of_q hLq) a).G c).1 ∧
    (edgeOrient (towerLevel L (hL_of_q hLq) b).G
        (Equiv.cast (congrArg (fun j => ((towerLevel L (hL_of_q hLq) j).G.edgeSet : Type)) hab) c)).2 =
      Equiv.cast (congrArg (fun j => (towerLevel L (hL_of_q hLq) j).V) hab)
        (edgeOrient (towerLevel L (hL_of_q hLq) a).G c).2 := by
  subst hab; exact ⟨rfl, rfl⟩

theorem stepDown_orient (r : ℕ) (hr : r + 1 ≤ heightOfL L - 1)
    (c : (towerLevel L (hL_of_q hLq) (lvlIdx L (r + 1) + 1)).G.edgeSet) :
    (edgeOrient (towerLevel L (hL_of_q hLq) (lvlIdx L r)).G (stepDownEdge L hLq r hr c)).1 =
      stepDownVert L hLq r hr (edgeOrient (towerLevel L (hL_of_q hLq) (lvlIdx L (r + 1) + 1)).G c).1 ∧
    (edgeOrient (towerLevel L (hL_of_q hLq) (lvlIdx L r)).G (stepDownEdge L hLq r hr c)).2 =
      stepDownVert L hLq r hr (edgeOrient (towerLevel L (hL_of_q hLq) (lvlIdx L (r + 1) + 1)).G c).2 :=
  cast_edgeOrient_eq L hLq (lvlIdx L (r + 1) + 1) (lvlIdx L r) (by unfold lvlIdx; omega) c

/-- Conditional vertex law `ν_v` at height `r` (`0 ≤ r ≤ heightOfL L - 1`) for an integral labeling
`f₁ : (towerLevel L hL (heightOfL L - 1)).V → (towerLevel L hL (heightOfL L)).V`. -/
def vertLaw (f₁ : (towerLevel L (hL_of_q hLq) (heightOfL L - 1)).V →
    (towerLevel L (hL_of_q hLq) (heightOfL L)).V) :
    ∀ r : ℕ, r ≤ heightOfL L - 1 →
      (towerLevel L (hL_of_q hLq) (lvlIdx L r)).V →
        Law (towerLevel L (hL_of_q hLq) (heightOfL L)).V
  | 0, _, v => Law.atom (f₁ v)
  | r + 1, hr, v =>
      (Law.uniform (Fin (2 ^ L))).bind fun x =>
        vertLaw f₁ r (by omega) (stepDownVert L hLq r hr (cornerChild L (hL_of_q hLq) (lvlIdx L (r + 1)) v x))

/-- Edge midpoint law `ν_e = (ν_u + ν_v) / 2` for `e = uv` at height `r`. -/
def edgeMidLaw (f₁ : (towerLevel L (hL_of_q hLq) (heightOfL L - 1)).V →
    (towerLevel L (hL_of_q hLq) (heightOfL L)).V)
    (r : ℕ) (hr : r ≤ heightOfL L - 1)
    (e : (towerLevel L (hL_of_q hLq) (lvlIdx L r)).G.edgeSet) :
    Law (towerLevel L (hL_of_q hLq) (heightOfL L)).V :=
  (vertLaw L hLq f₁ r hr (edgeOrient _ e).1).mid (vertLaw L hLq f₁ r hr (edgeOrient _ e).2)

/-- Conditional edge expectation `E[g(Y_1) | Y_{r+1} = e]` defined recursively from `r = 0` up to `t - 1`. -/
def condEdgeVal (g : (towerLevel L (hL_of_q hLq) (heightOfL L - 1)).G.edgeSet → ℝ) :
    ∀ r : ℕ, r ≤ heightOfL L - 1 →
      (towerLevel L (hL_of_q hLq) (lvlIdx L r)).G.edgeSet → ℝ
  | 0, _, e => g e
  | r + 1, hr, e =>
      (Law.uniform (ChildTag L)).avg fun tag =>
        condEdgeVal g r (by omega)
          (stepDownEdge L hLq r hr (childEdge L (hL_of_q hLq) (lvlIdx L (r + 1)) e tag))

theorem condEdgeVal_nonneg {g : (towerLevel L (hL_of_q hLq) (heightOfL L - 1)).G.edgeSet → ℝ}
    (hg : ∀ e, 0 ≤ g e) :
    ∀ (r : ℕ) (hr : r ≤ heightOfL L - 1) (e : (towerLevel L (hL_of_q hLq) (lvlIdx L r)).G.edgeSet),
      0 ≤ condEdgeVal L hLq g r hr e
  | 0, _, e => hg e
  | r + 1, hr, e =>
      (Law.uniform _).lower fun tag => condEdgeVal_nonneg hg r (by omega) _

theorem condEdgeVal_mono {g₁ g₂ : (towerLevel L (hL_of_q hLq) (heightOfL L - 1)).G.edgeSet → ℝ}
    (hle : ∀ e, g₁ e ≤ g₂ e) :
    ∀ (r : ℕ) (hr : r ≤ heightOfL L - 1) (e : (towerLevel L (hL_of_q hLq) (lvlIdx L r)).G.edgeSet),
      condEdgeVal L hLq g₁ r hr e ≤ condEdgeVal L hLq g₂ r hr e
  | 0, _, e => hle e
  | r + 1, hr, e =>
      (Law.uniform _).mono fun tag => condEdgeVal_mono hle r (by omega) _

theorem condEdgeVal_mul (c : ℝ) (g : (towerLevel L (hL_of_q hLq) (heightOfL L - 1)).G.edgeSet → ℝ) :
    ∀ (r : ℕ) (hr : r ≤ heightOfL L - 1) (e : (towerLevel L (hL_of_q hLq) (lvlIdx L r)).G.edgeSet),
      condEdgeVal L hLq (fun e' => c * g e') r hr e = c * condEdgeVal L hLq g r hr e
  | 0, _, _ => rfl
  | r + 1, hr, e => by
      simp only [condEdgeVal, condEdgeVal_mul c g r (by omega), Law.mul]

theorem condEdgeVal_sums {ι : Type} (s : Finset ι)
    (g : ι → (towerLevel L (hL_of_q hLq) (heightOfL L - 1)).G.edgeSet → ℝ) :
    ∀ (r : ℕ) (hr : r ≤ heightOfL L - 1) (e : (towerLevel L (hL_of_q hLq) (lvlIdx L r)).G.edgeSet),
      condEdgeVal L hLq (fun e' => ∑ i ∈ s, g i e') r hr e =
        ∑ i ∈ s, condEdgeVal L hLq (g i) r hr e
  | 0, _, _ => rfl
  | r + 1, hr, e => by
      simp only [condEdgeVal, condEdgeVal_sums s g r (by omega), Law.sums]

/-- Exact tower property: averaging `condEdgeVal g r` against `edgeLaw (lvlIdx L r)` equals
averaging `g` against `edgeLaw (heightOfL L - 1)`. -/
theorem edgeLaw_avg_condEdgeVal (g : (towerLevel L (hL_of_q hLq) (heightOfL L - 1)).G.edgeSet → ℝ) :
    ∀ (r : ℕ) (hr : r ≤ heightOfL L - 1),
      (edgeLaw L (hL_of_q hLq) (lvlIdx L r)).avg (condEdgeVal L hLq g r hr) =
        (edgeLaw L (hL_of_q hLq) (heightOfL L - 1)).avg g
  | 0, _ => rfl
  | r + 1, hr => by
      rw [← edgeLaw_avg_condEdgeVal g r (by omega)]
      have heq : lvlIdx L (r + 1) + 1 = lvlIdx L r := by unfold lvlIdx; omega
      have hcast_avg : ∀ (a b : ℕ) (hab : a = b) (φ : (towerLevel L (hL_of_q hLq) b).G.edgeSet → ℝ),
          (edgeLaw L (hL_of_q hLq) b).avg φ =
            (edgeLaw L (hL_of_q hLq) a).avg (fun e => φ (Equiv.cast (congrArg (fun j =>
              ((towerLevel L (hL_of_q hLq) j).G.edgeSet : Type)) hab) e)) := by
        intro a b hab φ; subst hab; rfl
      rw [hcast_avg (lvlIdx L (r + 1) + 1) (lvlIdx L r) heq (condEdgeVal L hLq g r (by omega))]
      simp only [edgeLaw, Law.bind_avg, Law.map_avg, condEdgeVal, stepDownEdge]

/-- Exact corner tower property: averaging `vertLaw f₁ r` against `cornerLaw (lvlIdx L r)` equals
the law `(cornerLaw (heightOfL L - 1)).map f₁`! -/
theorem cornerLaw_bind_vertLaw
    (f₁ : (towerLevel L (hL_of_q hLq) (heightOfL L - 1)).V →
      (towerLevel L (hL_of_q hLq) (heightOfL L)).V) :
    ∀ (r : ℕ) (hr : r ≤ heightOfL L - 1),
      (cornerLaw L (hL_of_q hLq) (lvlIdx L r)).bind (vertLaw L hLq f₁ r hr) =
        (cornerLaw L (hL_of_q hLq) (heightOfL L - 1)).map f₁
  | 0, _ => by
      have hlaw_ext : ∀ (p q : Law (towerLevel L (hL_of_q hLq) (heightOfL L)).V),
          (∀ h : (towerLevel L (hL_of_q hLq) (heightOfL L)).V → ℝ, p.avg h = q.avg h) → p = q := by
        intro p q hall
        rcases p with ⟨pw, _, _⟩; rcases q with ⟨qw, _, _⟩
        simp only [Law.mk.injEq]; funext y
        simpa [Law.avg] using hall (fun z => if z = y then 1 else 0)
      apply hlaw_ext; intro h
      change ((cornerLaw L (hL_of_q hLq) (heightOfL L - 1)).bind fun x => Law.atom (f₁ x)).avg h =
        ((cornerLaw L (hL_of_q hLq) (heightOfL L - 1)).map f₁).avg h
      rw [Law.bind_avg, Law.map_avg]
      simp_rw [Law.atom_avg]
  | r + 1, hr => by
      rw [← cornerLaw_bind_vertLaw f₁ r (by omega)]
      have heq : lvlIdx L (r + 1) + 1 = lvlIdx L r := by unfold lvlIdx; omega
      have hcast_bind : ∀ (a b : ℕ) (hab : a = b)
          (φ : (towerLevel L (hL_of_q hLq) b).V → Law (towerLevel L (hL_of_q hLq) (heightOfL L)).V),
          (cornerLaw L (hL_of_q hLq) b).bind φ =
            (cornerLaw L (hL_of_q hLq) a).bind (fun v => φ (Equiv.cast (congrArg (fun j =>
              (towerLevel L (hL_of_q hLq) j).V) hab) v)) := by
        intro a b hab φ; subst hab; rfl
      rw [hcast_bind (lvlIdx L (r + 1) + 1) (lvlIdx L r) heq (vertLaw L hLq f₁ r (by omega))]
      have hlaw_ext : ∀ (p q : Law (towerLevel L (hL_of_q hLq) (heightOfL L)).V),
          (∀ h : (towerLevel L (hL_of_q hLq) (heightOfL L)).V → ℝ, p.avg h = q.avg h) → p = q := by
        intro p q hall
        rcases p with ⟨pw, _, _⟩; rcases q with ⟨qw, _, _⟩
        simp only [Law.mk.injEq]; funext y
        have h := hall (fun z => if z = y then 1 else 0)
        simpa [Law.avg] using h
      apply hlaw_ext; intro h
      simp only [cornerLaw, vertLaw, Law.bind_avg, Law.map_avg, stepDownVert]

/-- For ANY pseudometric `d : Distance T` on `T = V(G_0)`, define the conditional edge cost
`edgeMetricVal d f₁ r e = E[d(f₁(x), f₁(y)) / L | Y_{r+1} = e]`. -/
def edgeMetricVal (d : Distance (towerLevel L (hL_of_q hLq) (heightOfL L)).V)
    (f₁ : (towerLevel L (hL_of_q hLq) (heightOfL L - 1)).V →
      (towerLevel L (hL_of_q hLq) (heightOfL L)).V)
    (r : ℕ) (hr : r ≤ heightOfL L - 1)
    (e : (towerLevel L (hL_of_q hLq) (lvlIdx L r)).G.edgeSet) : ℝ :=
  condEdgeVal L hLq (fun c => d.D (f₁ (edgeOrient _ c).1) (f₁ (edgeOrient _ c).2) / (L : ℝ)) r hr e

theorem edgeMetricVal_succ (d : Distance (towerLevel L (hL_of_q hLq) (heightOfL L)).V)
    (f₁ : (towerLevel L (hL_of_q hLq) (heightOfL L - 1)).V →
      (towerLevel L (hL_of_q hLq) (heightOfL L)).V)
    (r : ℕ) (hr : r + 1 ≤ heightOfL L - 1)
    (e : (towerLevel L (hL_of_q hLq) (lvlIdx L (r + 1))).G.edgeSet) :
    edgeMetricVal L hLq d f₁ (r + 1) hr e =
      (Law.uniform (ChildTag L)).avg fun tag =>
        edgeMetricVal L hLq d f₁ r (by omega)
          (stepDownEdge L hLq r hr (childEdge L (hL_of_q hLq) (lvlIdx L (r + 1)) e tag)) := rfl

theorem edgeMetricVal_nonneg (d : Distance (towerLevel L (hL_of_q hLq) (heightOfL L)).V)
    (f₁ : (towerLevel L (hL_of_q hLq) (heightOfL L - 1)).V →
      (towerLevel L (hL_of_q hLq) (heightOfL L)).V)
    (r : ℕ) (hr : r ≤ heightOfL L - 1)
    (e : (towerLevel L (hL_of_q hLq) (lvlIdx L r)).G.edgeSet) :
    0 ≤ edgeMetricVal L hLq d f₁ r hr e :=
  condEdgeVal_nonneg L hLq (fun c => div_nonneg (d.pos _ _) (by positivity)) r hr e

/-- Layer average law `λ_j` (`j : Fin (qConst + 1)`) along parent edge `e` at height `r + 1`. -/
def layerLaw (f₁ : (towerLevel L (hL_of_q hLq) (heightOfL L - 1)).V →
    (towerLevel L (hL_of_q hLq) (heightOfL L)).V)
    (r : ℕ) (hr : r + 1 ≤ heightOfL L - 1)
    (e : (towerLevel L (hL_of_q hLq) (lvlIdx L (r + 1))).G.edgeSet)
    (j : Fin (qConst + 1)) : Law (towerLevel L (hL_of_q hLq) (heightOfL L)).V :=
  (Law.uniform (Fin (2 ^ L))).bind fun x =>
    vertLaw L hLq f₁ r (by omega)
      (stepDownVert L hLq r hr (layerChild L (hL_of_q hLq) (lvlIdx L (r + 1)) e j x))

theorem layerLaw_zero (f₁ : (towerLevel L (hL_of_q hLq) (heightOfL L - 1)).V →
    (towerLevel L (hL_of_q hLq) (heightOfL L)).V)
    (r : ℕ) (hr : r + 1 ≤ heightOfL L - 1)
    (e : (towerLevel L (hL_of_q hLq) (lvlIdx L (r + 1))).G.edgeSet) :
    layerLaw L hLq f₁ r hr e ⟨0, by have := qConst_ge_four; omega⟩ =
      vertLaw L hLq f₁ (r + 1) hr (edgeOrient _ e).1 := by
  simp only [layerLaw, vertLaw, layerChild_zero]

theorem layerLaw_last (f₁ : (towerLevel L (hL_of_q hLq) (heightOfL L - 1)).V →
    (towerLevel L (hL_of_q hLq) (heightOfL L)).V)
    (r : ℕ) (hr : r + 1 ≤ heightOfL L - 1)
    (e : (towerLevel L (hL_of_q hLq) (lvlIdx L (r + 1))).G.edgeSet) :
    layerLaw L hLq f₁ r hr e ⟨qConst, Nat.lt_succ_self _⟩ =
      vertLaw L hLq f₁ (r + 1) hr (edgeOrient _ e).2 := by
  simp only [layerLaw, vertLaw, layerChild_last]

/-- **Equations `(eq:transport)` and `(eq:layers)`** for ANY pseudometric `d : Distance T`:
`W d (ν_u) (ν_v) ≤ s_{r+1} * edgeMetricVal d f₁ r e` for every edge `e = uv` at height `r`,
AND along any parent edge `e` at height `r + 1`,
`∑_{j : Fin qConst} W d (λ_j) (λ_{j+1}) ≤ s_{r+2} * edgeMetricVal d f₁ (r + 1) e`. -/
theorem eq_transport (d : Distance (towerLevel L (hL_of_q hLq) (heightOfL L)).V)
    (f₁ : (towerLevel L (hL_of_q hLq) (heightOfL L - 1)).V →
      (towerLevel L (hL_of_q hLq) (heightOfL L)).V) :
    ∀ (r : ℕ) (hr : r ≤ heightOfL L - 1)
      (e : (towerLevel L (hL_of_q hLq) (lvlIdx L r)).G.edgeSet),
      W d (vertLaw L hLq f₁ r hr (edgeOrient _ e).1)
          (vertLaw L hLq f₁ r hr (edgeOrient _ e).2) ≤
        scaleOf L (r + 1) * edgeMetricVal L hLq d f₁ r hr e := by
  intro r
  induction r with
  | zero =>
    intro hr e
    have hLpos : (0 : ℝ) < (L : ℝ) := by have := hL_of_q hLq; exact_mod_cast (by omega : 0 < L)
    simp only [vertLaw, edgeMetricVal, condEdgeVal, W_atom, scaleOf, Nat.add_sub_cancel, pow_zero, one_mul]
    field_simp [hLpos.ne']; exact le_rfl
  | succ r ih =>
    intro hr e
    -- Bound each segment `seg : Fin qConst`: `W d (λ_seg) (λ_{seg+1}) ≤ s_{r+1} * E_{b,x}[val(child)]`:
    have hseg : ∀ seg : Fin qConst,
        W d (layerLaw L hLq f₁ r hr e ⟨seg.1, by omega⟩)
            (layerLaw L hLq f₁ r hr e ⟨seg.1 + 1, by omega⟩) ≤
          scaleOf L (r + 1) * (Law.uniform (Fin dConst × Fin (2 ^ L))).avg fun bx =>
            edgeMetricVal L hLq d f₁ r (by omega)
              (stepDownEdge L hLq r hr (childEdge L (hL_of_q hLq) (lvlIdx L (r + 1)) e (seg, bx.1, bx.2))) := by
      intro seg
      -- Rewrite `layerLaw` as a `bind` over `Fin dConst × Fin (2 ^ L)` (since `segPerm` is a bijection for each `b`)!
      have hL1 : layerLaw L hLq f₁ r hr e ⟨seg.1, by omega⟩ =
          (Law.uniform (Fin dConst × Fin (2 ^ L))).bind fun bx =>
            vertLaw L hLq f₁ r (by omega)
              (stepDownVert L hLq r hr (layerChild L (hL_of_q hLq) (lvlIdx L (r + 1)) e ⟨seg.1, by omega⟩ bx.2)) := by
        have hlaw_ext : ∀ (p q : Law (towerLevel L (hL_of_q hLq) (heightOfL L)).V),
            (∀ h, p.avg h = q.avg h) → p = q := by
          intro p q hall; rcases p with ⟨pw, _, _⟩; rcases q with ⟨qw, _, _⟩
          simp only [Law.mk.injEq]; funext y; simpa [Law.avg] using hall (fun z => if z = y then 1 else 0)
        apply hlaw_ext; intro h
        simp only [layerLaw, Law.bind_avg, Law.uniform_avg, Fintype.sum_prod_type, Fintype.card_prod]
        rw [sum_const, card_univ, nsmul_eq_mul]
        have hdpos : (0 : ℝ) < (Fintype.card (Fin dConst) : ℝ) := by positivity
        push_cast; field_simp [hdpos.ne']
      have hL2 : layerLaw L hLq f₁ r hr e ⟨seg.1 + 1, by omega⟩ =
          (Law.uniform (Fin dConst × Fin (2 ^ L))).bind fun bx =>
            vertLaw L hLq f₁ r (by omega)
              (stepDownVert L hLq r hr (layerChild L (hL_of_q hLq) (lvlIdx L (r + 1)) e ⟨seg.1 + 1, by omega⟩
                (segPerm L (hL_of_q hLq) (lvlIdx L (r + 1)) e seg bx.1 bx.2))) := by
        have hlaw_ext : ∀ (p q : Law (towerLevel L (hL_of_q hLq) (heightOfL L)).V),
            (∀ h, p.avg h = q.avg h) → p = q := by
          intro p q hall; rcases p with ⟨pw, _, _⟩; rcases q with ⟨qw, _, _⟩
          simp only [Law.mk.injEq]; funext y; simpa [Law.avg] using hall (fun z => if z = y then 1 else 0)
        apply hlaw_ext; intro h
        simp only [layerLaw, Law.bind_avg, Law.uniform_avg, Fintype.sum_prod_type, Fintype.card_prod]
        have hperm : ∀ b : Fin dConst,
            ∑ x : Fin (2 ^ L), (vertLaw L hLq f₁ r (by omega)
              (stepDownVert L hLq r hr (layerChild L (hL_of_q hLq) (lvlIdx L (r + 1)) e ⟨seg.1 + 1, by omega⟩
                (segPerm L (hL_of_q hLq) (lvlIdx L (r + 1)) e seg b x)))).avg h =
            ∑ y : Fin (2 ^ L), (vertLaw L hLq f₁ r (by omega)
              (stepDownVert L hLq r hr (layerChild L (hL_of_q hLq) (lvlIdx L (r + 1)) e ⟨seg.1 + 1, by omega⟩ y))).avg h :=
          fun b => Equiv.sum_comp (segPerm L (hL_of_q hLq) (lvlIdx L (r + 1)) e seg b)
            (fun y => (vertLaw L hLq f₁ r (by omega)
              (stepDownVert L hLq r hr (layerChild L (hL_of_q hLq) (lvlIdx L (r + 1)) e ⟨seg.1 + 1, by omega⟩ y))).avg h)
        simp_rw [hperm, sum_const, card_univ, nsmul_eq_mul]
        have hdpos : (0 : ℝ) < (Fintype.card (Fin dConst) : ℝ) := by positivity
        push_cast; field_simp [hdpos.ne']
      rw [hL1, hL2]
      refine (W_mix_le d _ _ _).trans ?_
      rw [← Law.mul]
      apply (Law.uniform _).mono; rintro ⟨b, x⟩
      let c := childEdge L (hL_of_q hLq) (lvlIdx L (r + 1)) e (seg, b, x)
      have hc_eq := edgeOrient_eq (towerLevel L (hL_of_q hLq) (lvlIdx L (r + 1) + 1)).G c
      have hor := stepDown_orient L hLq r hr c
      have hih := ih (by omega) (stepDownEdge L hLq r hr c)
      rw [hor.1, hor.2] at hih
      rcases Sym2.eq_iff.mp hc_eq with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rwa [h1, h2] at hih
      · rw [h1, h2, W_symm] at hih; exact hih
    -- Telescope `W d (λ_0) (λ_q) ≤ ∑_{seg : Fin qConst} W d (λ_seg) (λ_{seg+1})`:
    have htele : ∀ m (hm : m ≤ qConst),
        W d (layerLaw L hLq f₁ r hr e ⟨0, by have := qConst_ge_four; omega⟩)
            (layerLaw L hLq f₁ r hr e ⟨m, by omega⟩) ≤
          ∑ j : Fin m, W d (layerLaw L hLq f₁ r hr e ⟨j.1, by omega⟩)
            (layerLaw L hLq f₁ r hr e ⟨j.1 + 1, by omega⟩) := by
      intro m
      induction m with
      | zero => intro _; simp [W_refl]
      | succ m ihm =>
        intro hm
        rw [Fin.sum_univ_castSucc]
        exact (W_tri d _ (layerLaw L hLq f₁ r hr e ⟨m, by omega⟩) _).trans
          (add_le_add (ihm (by omega)) le_rfl)
    have hsum_seg : ∑ seg : Fin qConst,
          (Law.uniform (Fin dConst × Fin (2 ^ L))).avg (fun bx =>
            edgeMetricVal L hLq d f₁ r (by omega)
              (stepDownEdge L hLq r hr (childEdge L (hL_of_q hLq) (lvlIdx L (r + 1)) e (seg, bx.1, bx.2)))) =
        (qConst : ℝ) * edgeMetricVal L hLq d f₁ (r + 1) hr e := by
      rw [edgeMetricVal_succ]
      exact uniform_childTag_sum L (fun tag =>
        edgeMetricVal L hLq d f₁ r (by omega)
          (stepDownEdge L hLq r hr (childEdge L (hL_of_q hLq) (lvlIdx L (r + 1)) e tag)))
    have hscale_succ : scaleOf L (r + 1) * (qConst : ℝ) = scaleOf L (r + 1 + 1) := by
      unfold scaleOf; simp only [Nat.add_sub_cancel]; rw [pow_succ]; push_cast; ring
    rw [← layerLaw_zero L hLq f₁ r hr e, ← layerLaw_last L hLq f₁ r hr e]
    calc W d (layerLaw L hLq f₁ r hr e ⟨0, by have := qConst_ge_four; omega⟩)
            (layerLaw L hLq f₁ r hr e ⟨qConst, Nat.lt_succ_self _⟩)
        ≤ ∑ seg : Fin qConst, W d (layerLaw L hLq f₁ r hr e ⟨seg.1, by omega⟩)
            (layerLaw L hLq f₁ r hr e ⟨seg.1 + 1, by omega⟩) := htele qConst le_rfl
      _ ≤ ∑ seg : Fin qConst, scaleOf L (r + 1) * (Law.uniform (Fin dConst × Fin (2 ^ L))).avg (fun bx =>
            edgeMetricVal L hLq d f₁ r (by omega)
              (stepDownEdge L hLq r hr (childEdge L (hL_of_q hLq) (lvlIdx L (r + 1)) e (seg, bx.1, bx.2)))) :=
            sum_le_sum fun seg _ => hseg seg
      _ = scaleOf L (r + 1) * ((qConst : ℝ) * edgeMetricVal L hLq d f₁ (r + 1) hr e) := by
            rw [← mul_sum, hsum_seg]
      _ = scaleOf L (r + 1 + 1) * edgeMetricVal L hLq d f₁ (r + 1) hr e := by
            rw [← mul_assoc, hscale_succ]

/-- **Equation `(eq:layers)`** and bundle-to-parent transport bound for ANY internal segment `seg`:
`∑_{j : Fin qConst} W d (λ_j) (λ_{j+1}) ≤ s_{r+2} * edgeMetricVal d f₁ (r + 1) e`,
and hence `W d ((λ_j).mid (λ_{j+1})) (ν_e) ≤ s_{r+2} * edgeMetricVal d f₁ (r + 1) e`! -/
theorem eq_layers_and_bundle_W (d : Distance (towerLevel L (hL_of_q hLq) (heightOfL L)).V)
    (f₁ : (towerLevel L (hL_of_q hLq) (heightOfL L - 1)).V →
      (towerLevel L (hL_of_q hLq) (heightOfL L)).V)
    (r : ℕ) (hr : r + 1 ≤ heightOfL L - 1)
    (e : (towerLevel L (hL_of_q hLq) (lvlIdx L (r + 1))).G.edgeSet) :
    (∑ seg : Fin qConst, W d (layerLaw L hLq f₁ r hr e ⟨seg.1, by omega⟩)
        (layerLaw L hLq f₁ r hr e ⟨seg.1 + 1, by omega⟩) ≤
      scaleOf L (r + 2) * edgeMetricVal L hLq d f₁ (r + 1) hr e) ∧
    (∀ seg : Fin qConst,
      W d ((layerLaw L hLq f₁ r hr e ⟨seg.1, by omega⟩).mid
            (layerLaw L hLq f₁ r hr e ⟨seg.1 + 1, by omega⟩))
          (edgeMidLaw L hLq f₁ (r + 1) hr e) ≤
        scaleOf L (r + 2) * edgeMetricVal L hLq d f₁ (r + 1) hr e) := by
  have hsum_le : ∑ seg : Fin qConst, W d (layerLaw L hLq f₁ r hr e ⟨seg.1, by omega⟩)
        (layerLaw L hLq f₁ r hr e ⟨seg.1 + 1, by omega⟩) ≤
      scaleOf L (r + 2) * edgeMetricVal L hLq d f₁ (r + 1) hr e := by
    have hseg : ∀ seg : Fin qConst,
        W d (layerLaw L hLq f₁ r hr e ⟨seg.1, by omega⟩)
            (layerLaw L hLq f₁ r hr e ⟨seg.1 + 1, by omega⟩) ≤
          scaleOf L (r + 1) * (Law.uniform (Fin dConst × Fin (2 ^ L))).avg fun bx =>
            edgeMetricVal L hLq d f₁ r (by omega)
              (stepDownEdge L hLq r hr (childEdge L (hL_of_q hLq) (lvlIdx L (r + 1)) e (seg, bx.1, bx.2))) := by
      intro seg
      have hL1 : layerLaw L hLq f₁ r hr e ⟨seg.1, by omega⟩ =
          (Law.uniform (Fin dConst × Fin (2 ^ L))).bind fun bx =>
            vertLaw L hLq f₁ r (by omega)
              (stepDownVert L hLq r hr (layerChild L (hL_of_q hLq) (lvlIdx L (r + 1)) e ⟨seg.1, by omega⟩ bx.2)) := by
        have hlaw_ext : ∀ (p q : Law (towerLevel L (hL_of_q hLq) (heightOfL L)).V),
            (∀ h, p.avg h = q.avg h) → p = q := by
          intro p q hall; rcases p with ⟨pw, _, _⟩; rcases q with ⟨qw, _, _⟩
          simp only [Law.mk.injEq]; funext y; simpa [Law.avg] using hall (fun z => if z = y then 1 else 0)
        apply hlaw_ext; intro h
        simp only [layerLaw, Law.bind_avg, Law.uniform_avg, Fintype.sum_prod_type, Fintype.card_prod]
        rw [sum_const, card_univ, nsmul_eq_mul]
        have hdpos : (0 : ℝ) < (Fintype.card (Fin dConst) : ℝ) := by positivity
        push_cast; field_simp [hdpos.ne']
      have hL2 : layerLaw L hLq f₁ r hr e ⟨seg.1 + 1, by omega⟩ =
          (Law.uniform (Fin dConst × Fin (2 ^ L))).bind fun bx =>
            vertLaw L hLq f₁ r (by omega)
              (stepDownVert L hLq r hr (layerChild L (hL_of_q hLq) (lvlIdx L (r + 1)) e ⟨seg.1 + 1, by omega⟩
                (segPerm L (hL_of_q hLq) (lvlIdx L (r + 1)) e seg bx.1 bx.2))) := by
        have hlaw_ext : ∀ (p q : Law (towerLevel L (hL_of_q hLq) (heightOfL L)).V),
            (∀ h, p.avg h = q.avg h) → p = q := by
          intro p q hall; rcases p with ⟨pw, _, _⟩; rcases q with ⟨qw, _, _⟩
          simp only [Law.mk.injEq]; funext y; simpa [Law.avg] using hall (fun z => if z = y then 1 else 0)
        apply hlaw_ext; intro h
        simp only [layerLaw, Law.bind_avg, Law.uniform_avg, Fintype.sum_prod_type, Fintype.card_prod]
        have hperm : ∀ b : Fin dConst,
            ∑ x : Fin (2 ^ L), (vertLaw L hLq f₁ r (by omega)
              (stepDownVert L hLq r hr (layerChild L (hL_of_q hLq) (lvlIdx L (r + 1)) e ⟨seg.1 + 1, by omega⟩
                (segPerm L (hL_of_q hLq) (lvlIdx L (r + 1)) e seg b x)))).avg h =
            ∑ y : Fin (2 ^ L), (vertLaw L hLq f₁ r (by omega)
              (stepDownVert L hLq r hr (layerChild L (hL_of_q hLq) (lvlIdx L (r + 1)) e ⟨seg.1 + 1, by omega⟩ y))).avg h :=
          fun b => Equiv.sum_comp (segPerm L (hL_of_q hLq) (lvlIdx L (r + 1)) e seg b)
            (fun y => (vertLaw L hLq f₁ r (by omega)
              (stepDownVert L hLq r hr (layerChild L (hL_of_q hLq) (lvlIdx L (r + 1)) e ⟨seg.1 + 1, by omega⟩ y))).avg h)
        simp_rw [hperm, sum_const, card_univ, nsmul_eq_mul]
        have hdpos : (0 : ℝ) < (Fintype.card (Fin dConst) : ℝ) := by positivity
        push_cast; field_simp [hdpos.ne']
      rw [hL1, hL2]
      refine (W_mix_le d _ _ _).trans ?_
      rw [← Law.mul]
      apply (Law.uniform _).mono; rintro ⟨b, x⟩
      let c := childEdge L (hL_of_q hLq) (lvlIdx L (r + 1)) e (seg, b, x)
      have hc_eq := edgeOrient_eq (towerLevel L (hL_of_q hLq) (lvlIdx L (r + 1) + 1)).G c
      have hor := stepDown_orient L hLq r hr c
      have hih := eq_transport L hLq d f₁ r (by omega) (stepDownEdge L hLq r hr c)
      rw [hor.1, hor.2] at hih
      rcases Sym2.eq_iff.mp hc_eq with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rwa [h1, h2] at hih
      · rw [h1, h2, W_symm] at hih; exact hih
    have hsum_seg : ∑ seg : Fin qConst,
          (Law.uniform (Fin dConst × Fin (2 ^ L))).avg (fun bx =>
            edgeMetricVal L hLq d f₁ r (by omega)
              (stepDownEdge L hLq r hr (childEdge L (hL_of_q hLq) (lvlIdx L (r + 1)) e (seg, bx.1, bx.2)))) =
        (qConst : ℝ) * edgeMetricVal L hLq d f₁ (r + 1) hr e := by
      rw [edgeMetricVal_succ]
      exact uniform_childTag_sum L (fun tag =>
        edgeMetricVal L hLq d f₁ r (by omega)
          (stepDownEdge L hLq r hr (childEdge L (hL_of_q hLq) (lvlIdx L (r + 1)) e tag)))
    have hscale_succ : scaleOf L (r + 1) * (qConst : ℝ) = scaleOf L (r + 2) := by
      unfold scaleOf; simp only [Nat.add_sub_cancel]; rw [show r + 2 - 1 = r + 1 by omega, pow_succ]; push_cast; ring
    calc ∑ seg : Fin qConst, W d (layerLaw L hLq f₁ r hr e ⟨seg.1, by omega⟩)
            (layerLaw L hLq f₁ r hr e ⟨seg.1 + 1, by omega⟩)
        ≤ ∑ seg : Fin qConst, scaleOf L (r + 1) * (Law.uniform (Fin dConst × Fin (2 ^ L))).avg (fun bx =>
            edgeMetricVal L hLq d f₁ r (by omega)
              (stepDownEdge L hLq r hr (childEdge L (hL_of_q hLq) (lvlIdx L (r + 1)) e (seg, bx.1, bx.2)))) :=
            sum_le_sum fun seg _ => hseg seg
      _ = scaleOf L (r + 1) * ((qConst : ℝ) * edgeMetricVal L hLq d f₁ (r + 1) hr e) := by
            rw [← mul_sum, hsum_seg]
      _ = scaleOf L (r + 2) * edgeMetricVal L hLq d f₁ (r + 1) hr e := by
            rw [← mul_assoc, hscale_succ]
  refine ⟨hsum_le, fun seg => ?_⟩
  -- Chain distance `W(λ_a, λ_b) ≤ ∑_{a ≤ j < b} W(λ_j, λ_{j+1})`:
  have hchain : ∀ (a b : ℕ) (hab : a ≤ b) (hb : b ≤ qConst),
      W d (layerLaw L hLq f₁ r hr e ⟨a, by omega⟩) (layerLaw L hLq f₁ r hr e ⟨b, by omega⟩) ≤
        ∑ j ∈ univ.filter (fun j : Fin qConst => a ≤ j.1 ∧ j.1 < b),
          W d (layerLaw L hLq f₁ r hr e ⟨j.1, by omega⟩) (layerLaw L hLq f₁ r hr e ⟨j.1 + 1, by omega⟩) := by
    intro a b hab
    induction b with
    | zero =>
      intro _
      have ha0 : a = 0 := by omega
      subst ha0; simp [W_refl]
    | succ b ihb =>
      intro hb
      by_cases hab' : a ≤ b
      · have h1 := W_tri d (layerLaw L hLq f₁ r hr e ⟨a, by omega⟩)
            (layerLaw L hLq f₁ r hr e ⟨b, by omega⟩)
            (layerLaw L hLq f₁ r hr e ⟨b + 1, by omega⟩)
        have h2 := ihb hab' (by omega)
        have hfilt : (univ.filter fun j : Fin qConst => a ≤ j.1 ∧ j.1 < b + 1) =
            insert ⟨b, by omega⟩ (univ.filter fun j : Fin qConst => a ≤ j.1 ∧ j.1 < b) := by
          ext j; simp only [mem_filter, mem_univ, true_and, mem_insert, Fin.ext_iff]; omega
        have hnot : (⟨b, by omega⟩ : Fin qConst) ∉ univ.filter (fun j : Fin qConst => a ≤ j.1 ∧ j.1 < b) := by
          simp
        rw [hfilt, sum_insert hnot]; linarith
      · have hab_eq : a = b + 1 := by omega
        subst hab_eq
        rw [W_refl]
        exact sum_nonneg fun _ _ => W_nonneg d _ _
  have hleft : W d (layerLaw L hLq f₁ r hr e ⟨seg.1, by omega⟩)
        (layerLaw L hLq f₁ r hr e ⟨0, by have := qConst_ge_four; omega⟩) ≤
      ∑ j ∈ univ.filter (fun j : Fin qConst => j.1 < seg.1),
        W d (layerLaw L hLq f₁ r hr e ⟨j.1, by omega⟩) (layerLaw L hLq f₁ r hr e ⟨j.1 + 1, by omega⟩) := by
    rw [W_symm]
    simpa using hchain 0 seg.1 (Nat.zero_le _) (by omega)
  have hright : W d (layerLaw L hLq f₁ r hr e ⟨seg.1 + 1, by omega⟩)
        (layerLaw L hLq f₁ r hr e ⟨qConst, Nat.lt_succ_self _⟩) ≤
      ∑ j ∈ univ.filter (fun j : Fin qConst => seg.1 + 1 ≤ j.1),
        W d (layerLaw L hLq f₁ r hr e ⟨j.1, by omega⟩) (layerLaw L hLq f₁ r hr e ⟨j.1 + 1, by omega⟩) := by
    simpa [show ∀ j : Fin qConst, j.1 < qConst from fun j => j.2] using
      hchain (seg.1 + 1) qConst (by omega) le_rfl
  have hdisj : Disjoint (univ.filter fun j : Fin qConst => j.1 < seg.1)
      (univ.filter fun j : Fin qConst => seg.1 + 1 ≤ j.1) := by
    rw [Finset.disjoint_left]; intro j h1 h2
    have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega
  have hsum_lr : (∑ j ∈ univ.filter (fun j : Fin qConst => j.1 < seg.1),
        W d (layerLaw L hLq f₁ r hr e ⟨j.1, by omega⟩) (layerLaw L hLq f₁ r hr e ⟨j.1 + 1, by omega⟩)) +
      (∑ j ∈ univ.filter (fun j : Fin qConst => seg.1 + 1 ≤ j.1),
        W d (layerLaw L hLq f₁ r hr e ⟨j.1, by omega⟩) (layerLaw L hLq f₁ r hr e ⟨j.1 + 1, by omega⟩)) ≤
      ∑ j : Fin qConst,
        W d (layerLaw L hLq f₁ r hr e ⟨j.1, by omega⟩) (layerLaw L hLq f₁ r hr e ⟨j.1 + 1, by omega⟩) := by
    rw [← sum_union hdisj]
    exact Finset.sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => W_nonneg d _ _
  have hmid := W_mid_le d (layerLaw L hLq f₁ r hr e ⟨seg.1, by omega⟩)
    (layerLaw L hLq f₁ r hr e ⟨seg.1 + 1, by omega⟩)
    (layerLaw L hLq f₁ r hr e ⟨0, by have := qConst_ge_four; omega⟩)
    (layerLaw L hLq f₁ r hr e ⟨qConst, Nat.lt_succ_self _⟩)
  rw [layerLaw_zero, layerLaw_last] at hmid
  rw [layerLaw_zero] at hleft
  rw [layerLaw_last] at hright
  have hnn : 0 ≤ scaleOf L (r + 2) * edgeMetricVal L hLq d f₁ (r + 1) hr e :=
    mul_nonneg (by unfold scaleOf; positivity) (edgeMetricVal_nonneg L hLq d f₁ (r + 1) hr e)
  change W d _ ((vertLaw L hLq f₁ (r + 1) hr (edgeOrient _ e).1).mid
    (vertLaw L hLq f₁ (r + 1) hr (edgeOrient _ e).2)) ≤ _
  linarith

/-- Scalar pseudometric `|h x - h y|` on `T`. -/
def scalarDist {T : Type} (h : T → ℝ) : Distance T where
  D x y := |h x - h y|
  refl x := by simp
  symm x y := abs_sub_comm _ _
  tri x y z := abs_sub_le _ _ _

/-- Scalar variation `V_h(ν) = E_{X, Y ~ ν} |h(X) - h(Y)|` (Section 8.2). -/
def scalarVar {T : Type} [Fintype T] (h : T → ℝ) (ν : Law T) : ℝ :=
  (ν.prod ν).avg fun xy => |h xy.1 - h xy.2|

theorem scalarVar_nonneg {T : Type} [Fintype T] (h : T → ℝ) (ν : Law T) :
    0 ≤ scalarVar h ν :=
  (ν.prod ν).lower fun _ => abs_nonneg _

/-- Equation `(eq:variation-mix)`: `V_h(μ) ≤ 2 W_h(μ, ρ) + V_h(ρ)`. -/
theorem scalarVar_le_two_W_add {T : Type} [Fintype T] (h : T → ℝ) (μ ρ : Law T) :
    scalarVar h μ ≤ 2 * W (scalarDist h) μ ρ + scalarVar h ρ := by
  have hplan : ∀ π : Plan μ ρ, scalarVar h μ ≤ 2 * π.cost (scalarDist h) + scalarVar h ρ := by
    intro π
    have hμ : scalarVar h μ = (π.law.prod π.law).avg fun p => |h p.1.1 - h p.2.1| := by
      unfold scalarVar; rw [Law.prod_avg, Law.prod_avg]
      simp only [Law.avg, Fintype.sum_prod_type]
      calc ∑ x₁ : T, μ.w x₁ * ∑ x₂ : T, μ.w x₂ * |h x₁ - h x₂|
          = ∑ x₁ : T, (∑ y₁ : T, π.law.w (x₁, y₁)) *
              ∑ x₂ : T, (∑ y₂ : T, π.law.w (x₂, y₂)) * |h x₁ - h x₂| := by
              simp_rw [π.fst]
        _ = ∑ x₁ : T, ∑ y₁ : T, π.law.w (x₁, y₁) *
              ∑ x₂ : T, ∑ y₂ : T, π.law.w (x₂, y₂) * |h x₁ - h x₂| := by
              simp_rw [sum_mul]
    have hρ : scalarVar h ρ = (π.law.prod π.law).avg fun p => |h p.1.2 - h p.2.2| := by
      unfold scalarVar; rw [Law.prod_avg, Law.prod_avg]
      simp only [Law.avg, Fintype.sum_prod_type]
      calc ∑ y₁ : T, ρ.w y₁ * ∑ y₂ : T, ρ.w y₂ * |h y₁ - h y₂|
          = ∑ y₁ : T, (∑ x₁ : T, π.law.w (x₁, y₁)) *
              ∑ y₂ : T, (∑ x₂ : T, π.law.w (x₂, y₂)) * |h y₁ - h y₂| := by
              simp_rw [π.snd]
        _ = ∑ y₁ : T, ∑ x₁ : T, π.law.w (x₁, y₁) *
              ∑ y₂ : T, ∑ x₂ : T, π.law.w (x₂, y₂) * |h y₁ - h y₂| := by
              simp_rw [sum_mul]
        _ = ∑ x₁ : T, ∑ y₁ : T, π.law.w (x₁, y₁) *
              ∑ x₂ : T, ∑ y₂ : T, π.law.w (x₂, y₂) * |h y₁ - h y₂| := by
              rw [sum_comm]; apply sum_congr rfl; intro x₁ _; apply sum_congr rfl; intro y₁ _
              congr 1; exact sum_comm
    have hc1 : π.cost (scalarDist h) = (π.law.prod π.law).avg fun p => |h p.1.1 - h p.1.2| := by
      simp [Plan.cost, scalarDist, Law.prod_avg]
    have hc2 : π.cost (scalarDist h) = (π.law.prod π.law).avg fun p => |h p.2.1 - h p.2.2| := by
      simp [Plan.cost, scalarDist, Law.prod_avg]
    have hrhs : 2 * π.cost (scalarDist h) + scalarVar h ρ =
        (π.law.prod π.law).avg (fun p => |h p.1.1 - h p.1.2| + |h p.2.1 - h p.2.2| + |h p.1.2 - h p.2.2|) := by
      rw [Law.add, Law.add, ← hc1, ← hc2, ← hρ]; ring
    rw [hμ, hrhs]
    apply (π.law.prod π.law).mono; rintro ⟨⟨x₁, y₁⟩, ⟨x₂, y₂⟩⟩
    have h1 := abs_sub_le (h x₁) (h y₁) (h x₂)
    have h2 := abs_sub_le (h y₁) (h y₂) (h x₂)
    rw [abs_sub_comm (h y₂) (h x₂)] at h2
    linarith
  have hle : (scalarVar h μ - scalarVar h ρ) / 2 ≤ W (scalarDist h) μ ρ :=
    le_csInf (W_nonempty (scalarDist h) μ ρ) (by rintro _ ⟨π, rfl⟩; linarith [hplan π])
  linarith

theorem scalarVar_mid_ge {T : Type} [Fintype T] (h : T → ℝ) (μ ν : Law T) :
    (scalarVar h μ + scalarVar h ν) / 4 ≤ scalarVar h (μ.mid ν) := by
  have hexp : scalarVar h (μ.mid ν) =
      (scalarVar h μ + scalarVar h ν + 2 * (μ.prod ν).avg fun xy => |h xy.1 - h xy.2|) / 4 := by
    unfold scalarVar
    simp only [Law.prod_avg, Law.mid_avg]
    have hsym : ν.avg (fun x => μ.avg fun y => |h x - h y|) =
        μ.avg (fun x => ν.avg fun y => |h x - h y|) := by
      rw [Law.commute]
      congr 1; funext x; congr 1; funext y; exact abs_sub_comm _ _
    simp only [Law.add, Law.div, hsym]; ring
  have hnn : 0 ≤ (μ.prod ν).avg fun xy => |h xy.1 - h xy.2| :=
    (μ.prod ν).lower fun _ => abs_nonneg _
  linarith

theorem avg_abs_sub_mean_le_scalarVar {T : Type} [Fintype T] (h : T → ℝ) (ν : Law T) :
    ν.avg (fun x => |h x - ν.avg h|) ≤ scalarVar h ν := by
  unfold scalarVar; rw [Law.prod_avg]
  apply ν.mono; intro x
  have h1 : h x - ν.avg h = ν.avg (fun y => h x - h y) := by rw [Law.sub, Law.const]
  rw [h1]; exact ν.absAvg _

/-- **Lemma 8.1 (`lem:variation`, Eq. `(eq:scalar)`)**:
For every height `r` (`0 ≤ r ≤ heightOfL L - 1`), every edge `e` of `G_{r+1}`, and every scalar
test `h : T → ℝ`, `V_h(ν_e) ≤ 4 s_{r+1} b_e(h)`. -/
theorem lem_variation
    (f₁ : (towerLevel L (hL_of_q hLq) (heightOfL L - 1)).V →
      (towerLevel L (hL_of_q hLq) (heightOfL L)).V)
    (h : (towerLevel L (hL_of_q hLq) (heightOfL L)).V → ℝ) :
    ∀ (r : ℕ) (hr : r ≤ heightOfL L - 1)
      (e : (towerLevel L (hL_of_q hLq) (lvlIdx L r)).G.edgeSet),
      scalarVar h (edgeMidLaw L hLq f₁ r hr e) ≤
        4 * scaleOf L (r + 1) * edgeMetricVal L hLq (scalarDist h) f₁ r hr e := by
  intro r
  induction r with
  | zero =>
    intro hr e
    have hLpos : (0 : ℝ) < (L : ℝ) := by have := hL_of_q hLq; exact_mod_cast (by omega : 0 < L)
    have hvar : scalarVar h (edgeMidLaw L hLq f₁ 0 hr e) =
        |h (f₁ (edgeOrient _ e).1) - h (f₁ (edgeOrient _ e).2)| / 2 := by
      simp only [scalarVar, edgeMidLaw, vertLaw, Law.prod_avg, Law.mid_avg, Law.atom_avg,
        sub_self, abs_zero, abs_sub_comm (h (f₁ (edgeOrient _ e).2))]
      ring
    rw [hvar]
    have hsc0 : scaleOf L (0 + 1) = (L : ℝ) := by unfold scaleOf; simp
    rw [hsc0]
    have hem : edgeMetricVal L hLq (scalarDist h) f₁ 0 hr e =
        |h (f₁ (edgeOrient _ e).1) - h (f₁ (edgeOrient _ e).2)| / (L : ℝ) := rfl
    rw [hem]
    have hnn : 0 ≤ |h (f₁ (edgeOrient _ e).1) - h (f₁ (edgeOrient _ e).2)| := abs_nonneg _
    have hrew : 4 * (L : ℝ) * (|h (f₁ (edgeOrient _ e).1) - h (f₁ (edgeOrient _ e).2)| / (L : ℝ)) =
        4 * |h (f₁ (edgeOrient _ e).1) - h (f₁ (edgeOrient _ e).2)| := by field_simp [hLpos.ne']
    rw [hrew]; linarith
  | succ r ih =>
    intro hr e
    have hq4 := qConst_ge_four
    set s_child := scaleOf L (r + 1)
    set s_par := scaleOf L (r + 2)
    have hs_rel : s_par = (qConst : ℝ) * s_child := by
      dsimp only [s_par, s_child, scaleOf]
      rw [show r + 2 - 1 = r + 1 by omega, show r + 1 - 1 = r by omega, pow_succ']; push_cast; ring
    -- Mean of `b_c(h)` on each internal segment `seg : Fin (qConst - 2)`:
    let segOf (j : Fin (qConst - 2)) : Fin qConst := ⟨j.1 + 1, by omega⟩
    let bSeg (j : Fin (qConst - 2)) : ℝ :=
      (Law.uniform (Fin dConst × Fin (2 ^ L))).avg fun bx =>
        edgeMetricVal L hLq (scalarDist h) f₁ r (by omega)
          (stepDownEdge L hLq r hr (childEdge L (hL_of_q hLq) (lvlIdx L (r + 1)) e (segOf j, bx.1, bx.2)))
    have hJne : (univ : Finset (Fin (qConst - 2))).Nonempty := ⟨⟨0, by omega⟩, mem_univ _⟩
    obtain ⟨j₀, _, hj₀_min⟩ := Finset.exists_min_image univ bSeg hJne
    set b' := bSeg j₀
    -- `b' ≤ 2 * b_e(h)` by equal segment probabilities!
    have hb'_le : b' ≤ 2 * edgeMetricVal L hLq (scalarDist h) f₁ (r + 1) hr e := by
      have hall_sum : ∑ seg : Fin qConst,
            (Law.uniform (Fin dConst × Fin (2 ^ L))).avg (fun bx =>
              edgeMetricVal L hLq (scalarDist h) f₁ r (by omega)
                (stepDownEdge L hLq r hr (childEdge L (hL_of_q hLq) (lvlIdx L (r + 1)) e (seg, bx.1, bx.2)))) =
          (qConst : ℝ) * edgeMetricVal L hLq (scalarDist h) f₁ (r + 1) hr e := by
        rw [edgeMetricVal_succ]
        exact uniform_childTag_sum L (fun tag =>
          edgeMetricVal L hLq (scalarDist h) f₁ r (by omega)
            (stepDownEdge L hLq r hr (childEdge L (hL_of_q hLq) (lvlIdx L (r + 1)) e tag)))
      have hint_le : ∑ j : Fin (qConst - 2), bSeg j ≤
          ∑ seg : Fin qConst,
            (Law.uniform (Fin dConst × Fin (2 ^ L))).avg (fun bx =>
              edgeMetricVal L hLq (scalarDist h) f₁ r (by omega)
                (stepDownEdge L hLq r hr (childEdge L (hL_of_q hLq) (lvlIdx L (r + 1)) e (seg, bx.1, bx.2)))) := by
        have hinj : Function.Injective segOf := fun a b hab => Fin.ext (by
          have := congrArg Fin.val hab; dsimp only [segOf] at this; omega)
        rw [← Finset.sum_image (f := fun seg => (Law.uniform (Fin dConst × Fin (2 ^ L))).avg fun bx =>
              edgeMetricVal L hLq (scalarDist h) f₁ r (by omega)
                (stepDownEdge L hLq r hr (childEdge L (hL_of_q hLq) (lvlIdx L (r + 1)) e (seg, bx.1, bx.2))))
            (fun a _ b _ h => hinj h)]
        exact Finset.sum_le_sum_of_subset_of_nonneg (subset_univ _) fun seg _ _ =>
          (Law.uniform _).lower fun _ => edgeMetricVal_nonneg L hLq (scalarDist h) f₁ r (by omega) _
      have hmin_sum : ((qConst - 2 : ℕ) : ℝ) * b' ≤ ∑ j : Fin (qConst - 2), bSeg j := by
        calc ((qConst - 2 : ℕ) : ℝ) * b' = ∑ _j : Fin (qConst - 2), b' := by simp [nsmul_eq_mul]
          _ ≤ ∑ j : Fin (qConst - 2), bSeg j := sum_le_sum fun j _ => hj₀_min j (mem_univ j)
      have hq2 : (qConst : ℝ) ≤ 2 * ((qConst - 2 : ℕ) : ℝ) := by
        have : qConst ≤ 2 * (qConst - 2) := by omega
        exact_mod_cast this
      have hqpos : (0 : ℝ) < (qConst : ℝ) := by positivity
      have hb'0 : 0 ≤ b' := (Law.uniform _).lower fun _ => edgeMetricVal_nonneg L hLq (scalarDist h) f₁ r (by omega) _
      have hbe0 : 0 ≤ edgeMetricVal L hLq (scalarDist h) f₁ (r + 1) hr e :=
        edgeMetricVal_nonneg L hLq (scalarDist h) f₁ (r + 1) hr e
      have hqb' : (qConst : ℝ) * b' ≤ 2 * (qConst : ℝ) * edgeMetricVal L hLq (scalarDist h) f₁ (r + 1) hr e := by
        nlinarith
      nlinarith
    -- Bundle vertex laws `ν_v` (`v : Bool × Fin (2 ^ L)`) and bundle matchings `m b` on internal segment `j₀`!
    let νv : Bool × Fin (2 ^ L) → Law (towerLevel L (hL_of_q hLq) (heightOfL L)).V := fun v =>
      vertLaw L hLq f₁ r (by omega)
        (stepDownVert L hLq r hr (layerChild L (hL_of_q hLq) (lvlIdx L (r + 1)) e
          (if v.1 then ⟨(segOf j₀).1 + 1, by omega⟩ else ⟨(segOf j₀).1, by omega⟩) v.2))
    let m : Fin dConst → Equiv.Perm (Fin (2 ^ L)) := fun b =>
      segPerm L (hL_of_q hLq) (lvlIdx L (r + 1)) e (segOf j₀) b
    let νbar : Law (towerLevel L (hL_of_q hLq) (heightOfL L)).V :=
      (Law.uniform (Bool × Fin (2 ^ L))).bind νv
    have hνbar_eq : νbar =
        (layerLaw L hLq f₁ r hr e ⟨(segOf j₀).1, by omega⟩).mid
          (layerLaw L hLq f₁ r hr e ⟨(segOf j₀).1 + 1, by omega⟩) := by
      have hlaw_ext : ∀ (p q : Law (towerLevel L (hL_of_q hLq) (heightOfL L)).V),
          (∀ φ, p.avg φ = q.avg φ) → p = q := by
        intro p q hall; rcases p with ⟨pw, _, _⟩; rcases q with ⟨qw, _, _⟩
        simp only [Law.mk.injEq]; funext y; simpa [Law.avg] using hall (fun z => if z = y then 1 else 0)
      apply hlaw_ext; intro φ
      simp only [νbar, layerLaw, Law.bind_avg, Law.mid_avg, Law.uniform_avg,
        Fintype.sum_prod_type, Fintype.sum_bool, Fintype.card_prod, Fintype.card_bool, νv]
      push_cast; ring
    -- Step 1: Coupling bound `V_h(ν_e) ≤ 2 s_par b_e(h) + V_h(νbar)`:
    have hmix : scalarVar h (edgeMidLaw L hLq f₁ (r + 1) hr e) ≤
        2 * (s_par * edgeMetricVal L hLq (scalarDist h) f₁ (r + 1) hr e) + scalarVar h νbar := by
      have h1 := scalarVar_le_two_W_add h (edgeMidLaw L hLq f₁ (r + 1) hr e) νbar
      have hW := (eq_layers_and_bundle_W L hLq (scalarDist h) f₁ r hr e).2 (segOf j₀)
      rw [← hνbar_eq, W_symm] at hW
      linarith
    -- Step 2: Bundle expansion for `m` from `(towerStep L hL (lvlIdx L (r + 1))).bundle_exp`!
    have hm_exp : ∀ X Y : Finset (Fin (2 ^ L)), X.card + Y.card ≤ Fintype.card (Fin (2 ^ L)) →
        ((X.card + Y.card : ℕ) : ℝ) ≤
          ∑ b : Fin dConst, ∑ x : Fin (2 ^ L), bit (¬ (x ∈ X ↔ m b x ∈ Y)) := by
      intro X Y hXY
      have hcut := (towerStep L (hL_of_q hLq) (lvlIdx L (r + 1))).bundle_exp e j₀ X Y (by simpa using hXY)
      have heq_cut : BaseGraph.cutSize (towerStep L (hL_of_q hLq) (lvlIdx L (r + 1))).w
          (subBundle (towerLevel L (hL_of_q hLq) (lvlIdx L (r + 1))).G e j₀) X Y =
          ∑ b : Fin dConst, ∑ x : Fin (2 ^ L), if (x ∈ X ↔ m b x ∈ Y) then (0 : ℕ) else 1 := by
        unfold BaseGraph.cutSize subBundle
        rw [sum_image (fun _ _ _ _ h => (Prod.mk.inj (Sum.inr.inj (Prod.mk.inj h).2)).2)]
        apply sum_congr rfl; intro b _; apply sum_congr rfl; intro x _
        have hsub_eq : childSubEdge L (hL_of_q hLq) (lvlIdx L (r + 1)) e (segOf j₀) b =
            (e, Sum.inr (j₀, b)) :=
          childSubEdge_interior L (hL_of_q hLq) (lvlIdx L (r + 1)) e j₀ b
        have hmeq : m b = (towerStep L (hL_of_q hLq) (lvlIdx L (r + 1))).w (e, Sum.inr (j₀, b)) := by
          dsimp only [m, segPerm]; rw [hsub_eq]
        rw [hmeq]
        by_cases hc : x ∈ X ↔ (towerStep L (hL_of_q hLq) (lvlIdx L (r + 1))).w (e, Sum.inr (j₀, b)) x ∈ Y <;>
          simp [hc]
      have hnat : X.card + Y.card ≤ ∑ b : Fin dConst, ∑ x : Fin (2 ^ L),
          if (x ∈ X ↔ m b x ∈ Y) then (0 : ℕ) else 1 := heq_cut ▸ hcut
      have hR : ((X.card + Y.card : ℕ) : ℝ) ≤
          ((∑ b : Fin dConst, ∑ x : Fin (2 ^ L), if (x ∈ X ↔ m b x ∈ Y) then (0 : ℕ) else 1 : ℕ) : ℝ) := by
        exact_mod_cast hnat
      refine hR.trans_eq ?_
      push_cast; apply sum_congr rfl; intro b _; apply sum_congr rfl; intro x _
      unfold bit; by_cases hc : x ∈ X ↔ m b x ∈ Y <;> simp [hc]
    -- Step 3: Bound `V_h(νbar) ≤ (d + 16) s_child b'`!
    let mv (v : Bool × Fin (2 ^ L)) : ℝ := (νv v).avg h
    have hVbar_split : scalarVar h νbar ≤
        ((Law.uniform (Bool × Fin (2 ^ L))).prod (Law.uniform (Bool × Fin (2 ^ L)))).avg
          (fun uv => |mv uv.1 - mv uv.2|) +
        2 * (Law.uniform (Bool × Fin (2 ^ L))).avg (fun v => scalarVar h (νv v)) := by
      have h1 : scalarVar h νbar =
          (Law.uniform (Bool × Fin (2 ^ L))).avg fun u =>
            (Law.uniform (Bool × Fin (2 ^ L))).avg fun v =>
              ((νv u).prod (νv v)).avg fun xy => |h xy.1 - h xy.2| := by
        simp only [scalarVar, νbar, Law.prod_avg, Law.bind_avg]
        congr 1; funext u
        exact Law.avg_comm (νv u) (Law.uniform (Bool × Fin (2 ^ L)))
          (fun x v => (νv v).avg fun y => |h x - h y|)
      have hpt : ∀ u v : Bool × Fin (2 ^ L),
          ((νv u).prod (νv v)).avg (fun xy => |h xy.1 - h xy.2|) ≤
            |mv u - mv v| + scalarVar h (νv u) + scalarVar h (νv v) := by
        intro u v
        have htri : ((νv u).prod (νv v)).avg (fun xy => |h xy.1 - h xy.2|) ≤
            ((νv u).prod (νv v)).avg (fun xy => |h xy.1 - mv u| + |mv u - mv v| + |h xy.2 - mv v|) :=
          ((νv u).prod (νv v)).mono fun xy => by
            have t1 := abs_sub_le (h xy.1) (mv u) (h xy.2)
            have t2 := abs_sub_le (mv u) (mv v) (h xy.2)
            rw [abs_sub_comm (mv v) (h xy.2)] at t2
            linarith
        have hrew : ((νv u).prod (νv v)).avg (fun xy => |h xy.1 - mv u| + |mv u - mv v| + |h xy.2 - mv v|) =
            (νv u).avg (fun x => |h x - mv u|) + |mv u - mv v| + (νv v).avg (fun y => |h y - mv v|) := by
          simp [Law.prod_avg, Law.add, Law.const]
        linarith [avg_abs_sub_mean_le_scalarVar h (νv u), avg_abs_sub_mean_le_scalarVar h (νv v)]
      rw [h1]
      have h2 := (Law.uniform (Bool × Fin (2 ^ L))).mono fun u =>
        (Law.uniform (Bool × Fin (2 ^ L))).mono fun v => hpt u v
      have h3 : (Law.uniform (Bool × Fin (2 ^ L))).avg (fun u =>
            (Law.uniform (Bool × Fin (2 ^ L))).avg fun v =>
              |mv u - mv v| + scalarVar h (νv u) + scalarVar h (νv v)) =
          ((Law.uniform (Bool × Fin (2 ^ L))).prod (Law.uniform (Bool × Fin (2 ^ L)))).avg
            (fun uv => |mv uv.1 - mv uv.2|) +
          2 * (Law.uniform (Bool × Fin (2 ^ L))).avg (fun v => scalarVar h (νv v)) := by
        simp_rw [Law.add, Law.const, Law.prod_avg]; ring
      linarith
    -- Step 3a: `E_{u,v} |m_u - m_v| ≤ d s_child b'` via `eq_median`!
    have hm_diff_le : ((Law.uniform (Bool × Fin (2 ^ L))).prod (Law.uniform (Bool × Fin (2 ^ L)))).avg
          (fun uv => |mv uv.1 - mv uv.2|) ≤ (dConst : ℝ) * s_child * b' := by
      let n : ℕ := 2 ^ L
      have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
      have hmed := eq_median m hm_exp mv
      have hedge_m : ∀ (b : Fin dConst) (x : Fin (2 ^ L)),
          |mv (false, x) - mv (true, m b x)| ≤
            s_child * edgeMetricVal L hLq (scalarDist h) f₁ r (by omega)
              (stepDownEdge L hLq r hr (childEdge L (hL_of_q hLq) (lvlIdx L (r + 1)) e (segOf j₀, b, x))) := by
        intro b x
        have hlip : (scalarDist h).Lip h := fun _ _ => le_rfl
        have hWtest := W_test (scalarDist h) (νv (false, x)) (νv (true, m b x)) h hlip
        let c := childEdge L (hL_of_q hLq) (lvlIdx L (r + 1)) e (segOf j₀, b, x)
        have hc_eq := edgeOrient_eq (towerLevel L (hL_of_q hLq) (lvlIdx L (r + 1) + 1)).G c
        have hor := stepDown_orient L hLq r hr c
        have htr := eq_transport L hLq (scalarDist h) f₁ r (by omega) (stepDownEdge L hLq r hr c)
        rw [hor.1, hor.2] at htr
        have hWle : W (scalarDist h) (νv (false, x)) (νv (true, m b x)) ≤
            s_child * edgeMetricVal L hLq (scalarDist h) f₁ r (by omega) (stepDownEdge L hLq r hr c) := by
          rcases Sym2.eq_iff.mp hc_eq with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · simpa [νv, m, c, h1, h2] using htr
          · rw [W_symm] at htr; simpa [νv, m, c, h1, h2] using htr
        exact hWtest.trans hWle
      have htri_med : ((Law.uniform (Bool × Fin (2 ^ L))).prod (Law.uniform (Bool × Fin (2 ^ L)))).avg
            (fun uv => |mv uv.1 - mv uv.2|) ≤
          2 * (Law.uniform (Bool × Fin (2 ^ L))).avg (fun v => |mv v - lowerMedian mv|) := by
        have h1 : ((Law.uniform (Bool × Fin (2 ^ L))).prod (Law.uniform (Bool × Fin (2 ^ L)))).avg
              (fun uv => |mv uv.1 - mv uv.2|) ≤
            ((Law.uniform (Bool × Fin (2 ^ L))).prod (Law.uniform (Bool × Fin (2 ^ L)))).avg
              (fun uv => |mv uv.1 - lowerMedian mv| + |mv uv.2 - lowerMedian mv|) :=
          ((Law.uniform _).prod _).mono fun uv => by
            have := abs_sub_le (mv uv.1) (lowerMedian mv) (mv uv.2)
            rw [abs_sub_comm (lowerMedian mv) (mv uv.2)] at this; exact this
        have h2 : ((Law.uniform (Bool × Fin (2 ^ L))).prod (Law.uniform (Bool × Fin (2 ^ L)))).avg
              (fun uv => |mv uv.1 - lowerMedian mv| + |mv uv.2 - lowerMedian mv|) =
            2 * (Law.uniform (Bool × Fin (2 ^ L))).avg (fun v => |mv v - lowerMedian mv|) := by
          rw [Law.prod_avg]; simp_rw [Law.add, Law.const]; ring
        linarith
      have havg_med : 2 * (Law.uniform (Bool × Fin (2 ^ L))).avg (fun v => |mv v - lowerMedian mv|) =
          (∑ v : Bool × Fin (2 ^ L), |mv v - lowerMedian mv|) / (n : ℝ) := by
        rw [Law.uniform_avg, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin]
        dsimp only [n]; push_cast; field_simp [hn_pos.ne']
      have hsum_b' : (∑ b : Fin dConst, ∑ x : Fin (2 ^ L),
            s_child * edgeMetricVal L hLq (scalarDist h) f₁ r (by omega)
              (stepDownEdge L hLq r hr (childEdge L (hL_of_q hLq) (lvlIdx L (r + 1)) e (segOf j₀, b, x)))) / (n : ℝ) =
          (dConst : ℝ) * s_child * b' := by
        dsimp only [b', bSeg]
        rw [Law.uniform_avg, Fintype.sum_prod_type, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
        simp_rw [← mul_sum]
        have hdpos : (0 : ℝ) < (dConst : ℝ) := by unfold dConst; positivity
        dsimp only [n]; push_cast; field_simp [hdpos.ne', hn_pos.ne']
      calc _ ≤ (∑ v : Bool × Fin (2 ^ L), |mv v - lowerMedian mv|) / (n : ℝ) := by linarith
        _ ≤ (∑ b : Fin dConst, ∑ x : Fin (2 ^ L), |mv (false, x) - mv (true, m b x)|) / (n : ℝ) :=
              div_le_div_of_nonneg_right hmed hn_pos.le
        _ ≤ (∑ b : Fin dConst, ∑ x : Fin (2 ^ L),
              s_child * edgeMetricVal L hLq (scalarDist h) f₁ r (by omega)
                (stepDownEdge L hLq r hr (childEdge L (hL_of_q hLq) (lvlIdx L (r + 1)) e (segOf j₀, b, x)))) / (n : ℝ) :=
              div_le_div_of_nonneg_right (sum_le_sum fun b _ => sum_le_sum fun x _ => hedge_m b x) hn_pos.le
        _ = (dConst : ℝ) * s_child * b' := hsum_b'
    -- Step 3b: `2 E_v V_h(ν_v) ≤ 4 E_c V_h(ν_c) ≤ 16 s_child b'` via `scalarVar_mid_ge` and IH!
    have hV_reg : 2 * (Law.uniform (Bool × Fin (2 ^ L))).avg (fun v => scalarVar h (νv v)) ≤
        16 * s_child * b' := by
      have hreg_eq : 2 * (Law.uniform (Bool × Fin (2 ^ L))).avg (fun v => scalarVar h (νv v)) =
          (Law.uniform (Fin dConst × Fin (2 ^ L))).avg
            (fun bx => scalarVar h (νv (false, bx.2)) + scalarVar h (νv (true, m bx.1 bx.2))) := by
        simp only [Law.uniform_avg, Fintype.sum_prod_type, Fintype.sum_bool, Fintype.card_prod,
          Fintype.card_bool, Fintype.card_fin]
        have hinner : ∀ b : Fin dConst,
            ∑ x : Fin (2 ^ L), (scalarVar h (νv (false, x)) + scalarVar h (νv (true, m b x))) =
              (∑ x : Fin (2 ^ L), scalarVar h (νv (true, x))) +
              (∑ x : Fin (2 ^ L), scalarVar h (νv (false, x))) := fun b => by
          rw [sum_add_distrib, Equiv.sum_comp (m b) (fun y => scalarVar h (νv (true, y))), add_comm]
        simp_rw [hinner, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
        have hdpos : (0 : ℝ) < (dConst : ℝ) := by unfold dConst; positivity
        have hnpos : (0 : ℝ) < ((2 ^ L : ℕ) : ℝ) := by positivity
        push_cast; field_simp [hdpos.ne', hnpos.ne']
      rw [hreg_eq]
      have hpt_c : ∀ bx : Fin dConst × Fin (2 ^ L),
          scalarVar h (νv (false, bx.2)) + scalarVar h (νv (true, m bx.1 bx.2)) ≤
            16 * s_child * edgeMetricVal L hLq (scalarDist h) f₁ r (by omega)
              (stepDownEdge L hLq r hr (childEdge L (hL_of_q hLq) (lvlIdx L (r + 1)) e (segOf j₀, bx.1, bx.2))) := by
        rintro ⟨b, x⟩
        let c := childEdge L (hL_of_q hLq) (lvlIdx L (r + 1)) e (segOf j₀, b, x)
        have hmid_ge := scalarVar_mid_ge h (νv (false, x)) (νv (true, m b x))
        have hih := ih (by omega) (stepDownEdge L hLq r hr c)
        have hc_eq := edgeOrient_eq (towerLevel L (hL_of_q hLq) (lvlIdx L (r + 1) + 1)).G c
        have hor := stepDown_orient L hLq r hr c
        have hmid_eq : (νv (false, x)).mid (νv (true, m b x)) =
            edgeMidLaw L hLq f₁ r (by omega) (stepDownEdge L hLq r hr c) := by
          unfold edgeMidLaw; rw [hor.1, hor.2]
          rcases Sym2.eq_iff.mp hc_eq with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · simp [νv, m, c, h1, h2]
          · simp only [νv, m, c, h1, h2]; exact Law.mid_comm _ _
        rw [hmid_eq] at hmid_ge
        linarith
      calc (Law.uniform (Fin dConst × Fin (2 ^ L))).avg
            (fun bx => scalarVar h (νv (false, bx.2)) + scalarVar h (νv (true, m bx.1 bx.2)))
          ≤ (Law.uniform (Fin dConst × Fin (2 ^ L))).avg (fun bx =>
              16 * s_child * edgeMetricVal L hLq (scalarDist h) f₁ r (by omega)
                (stepDownEdge L hLq r hr (childEdge L (hL_of_q hLq) (lvlIdx L (r + 1)) e (segOf j₀, bx.1, bx.2)))) :=
            (Law.uniform _).mono hpt_c
        _ = 16 * s_child * b' := by rw [Law.mul]
    -- Combine: `(d + 16) s_child * 2 b_e(h) = (2 (d + 16) / q) s_par b_e(h) ≤ 2 s_par b_e(h)`!
    have hcoef : ((dConst : ℝ) + 16) * 2 ≤ 2 * (qConst : ℝ) := by
      unfold dConst; rw [qConst_eq]; norm_num
    have hs_child_nn : 0 ≤ s_child := by dsimp only [s_child, scaleOf]; positivity
    have hbe_nn : 0 ≤ edgeMetricVal L hLq (scalarDist h) f₁ (r + 1) hr e :=
      edgeMetricVal_nonneg L hLq (scalarDist h) f₁ (r + 1) hr e
    have hstep_comb : ((dConst : ℝ) + 16) * s_child * b' ≤
        2 * (s_par * edgeMetricVal L hLq (scalarDist h) f₁ (r + 1) hr e) := by
      have h1 : ((dConst : ℝ) + 16) * s_child * b' ≤
          ((dConst : ℝ) + 16) * s_child * (2 * edgeMetricVal L hLq (scalarDist h) f₁ (r + 1) hr e) :=
        mul_le_mul_of_nonneg_left hb'_le (by positivity)
      have h2 : ((dConst : ℝ) + 16) * 2 * (s_child * edgeMetricVal L hLq (scalarDist h) f₁ (r + 1) hr e) ≤
          2 * (qConst : ℝ) * (s_child * edgeMetricVal L hLq (scalarDist h) f₁ (r + 1) hr e) :=
        mul_le_mul_of_nonneg_right hcoef (mul_nonneg hs_child_nn hbe_nn)
      rw [hs_rel]
      linarith
    linarith

/-- **Equation `(eq:cuts)`**: for any random partition `P` of `T = V(G_0)` with global separation
bound `P.sepProb x y ≤ J * D(x, y) / s_{r+1}`, independent `X, Y ~ ν_e` satisfy
`E[P.sepProb X Y] ≤ 4 * J * A_e`. -/
theorem eq_cuts
    (f₁ : (towerLevel L (hL_of_q hLq) (heightOfL L - 1)).V →
      (towerLevel L (hL_of_q hLq) (heightOfL L)).V)
    (r : ℕ) (hr : r ≤ heightOfL L - 1)
    (e : (towerLevel L (hL_of_q hLq) (lvlIdx L r)).G.edgeSet)
    (P : RandomPartition (towerLevel L (hL_of_q hLq) (heightOfL L)).V)
    {J : ℝ} (hJ : ∀ x y, P.sepProb x y ≤
      J * (simpleGraphDist (towerLevel L (hL_of_q hLq) (heightOfL L)).G
            (towerLevel L (hL_of_q hLq) (heightOfL L)).conn).D x y / scaleOf L (r + 1)) :
    let νe := edgeMidLaw L hLq f₁ r hr e
    let D := simpleGraphDist (towerLevel L (hL_of_q hLq) (heightOfL L)).G
      (towerLevel L (hL_of_q hLq) (heightOfL L)).conn
    (νe.prod νe).avg (fun xy => P.sepProb xy.1 xy.2) ≤
      4 * J * edgeMetricVal L hLq D f₁ r hr e := by
  intro νe D
  have hs_pos : 0 < scaleOf L (r + 1) := by
    unfold scaleOf
    have hq : 0 < qConst := by have := qConst_ge_four; omega
    have hL : 0 < L := by have := hL_of_q hLq; omega
    positivity
  have hLpos : (0 : ℝ) < (L : ℝ) := by have := hL_of_q hLq; exact_mod_cast (by omega : 0 < L)
  -- For each realization `ω : P.Ω`, apply `lem_variation` to each part indicator via `sep_eq_half_sum_indicators`!
  have hfixed : ∀ ω : P.Ω,
      (νe.prod νe).avg (fun xy => bit (P.part ω xy.1 ≠ P.part ω xy.2)) ≤
        (4 * scaleOf L (r + 1) / (L : ℝ)) *
          condEdgeVal L hLq (fun c => bit (P.part ω (f₁ (edgeOrient _ c).1) ≠ P.part ω (f₁ (edgeOrient _ c).2))) r hr e := by
    intro ω
    let Im := (univ : Finset (towerLevel L (hL_of_q hLq) (heightOfL L)).V).image (P.part ω)
    have h1 : (νe.prod νe).avg (fun xy => bit (P.part ω xy.1 ≠ P.part ω xy.2)) =
        (1 / 2 : ℝ) * ∑ c ∈ Im, scalarVar (fun x => bit (P.part ω x = c)) νe := by
      simp_rw [RandomPartition.sep_eq_half_sum_indicators (P.part ω)]
      rw [Law.mul, Law.sums]; rfl
    have h2 : ∑ c ∈ Im, scalarVar (fun x => bit (P.part ω x = c)) νe ≤
        ∑ c ∈ Im, 4 * scaleOf L (r + 1) *
          edgeMetricVal L hLq (scalarDist (fun x => bit (P.part ω x = c))) f₁ r hr e :=
      sum_le_sum fun c _ => lem_variation L hLq f₁ (fun x => bit (P.part ω x = c)) r hr e
    have h3 : (1 / 2 : ℝ) * ∑ c ∈ Im, 4 * scaleOf L (r + 1) *
          edgeMetricVal L hLq (scalarDist (fun x => bit (P.part ω x = c))) f₁ r hr e =
        (4 * scaleOf L (r + 1) / (L : ℝ)) *
          condEdgeVal L hLq (fun c => bit (P.part ω (f₁ (edgeOrient _ c).1) ≠ P.part ω (f₁ (edgeOrient _ c).2))) r hr e := by
      rw [← mul_sum, ← mul_assoc]
      have hsum_eq : ∑ c ∈ Im, edgeMetricVal L hLq (scalarDist (fun x => bit (P.part ω x = c))) f₁ r hr e =
          condEdgeVal L hLq (fun c' => (2 / (L : ℝ)) *
            bit (P.part ω (f₁ (edgeOrient _ c').1) ≠ P.part ω (f₁ (edgeOrient _ c').2))) r hr e := by
        unfold edgeMetricVal scalarDist
        rw [← condEdgeVal_sums L hLq Im]
        congr 1; funext c'
        rw [← sum_div, RandomPartition.sep_eq_half_sum_indicators (P.part ω)]
        ring
      rw [hsum_eq, condEdgeVal_mul]
      ring
    linarith
  -- Commute `P.law.avg` and `condEdgeVal`!
  have hcomm_cond : ∀ (k' : ℕ) (hk' : k' ≤ heightOfL L - 1)
      (e' : (towerLevel L (hL_of_q hLq) (lvlIdx L k')).G.edgeSet),
      P.law.avg (fun ω => condEdgeVal L hLq
        (fun c => bit (P.part ω (f₁ (edgeOrient _ c).1) ≠ P.part ω (f₁ (edgeOrient _ c).2))) k' hk' e') =
      condEdgeVal L hLq (fun c => P.sepProb (f₁ (edgeOrient _ c).1) (f₁ (edgeOrient _ c).2)) k' hk' e' := by
    intro k'
    induction k' with
    | zero => intro _ _; rfl
    | succ k' ihk =>
      intro hk' e'
      simp only [condEdgeVal]
      rw [Law.commute]
      congr 1; funext tag
      exact ihk (by omega) _
  have havg_comm : (νe.prod νe).avg (fun xy => P.sepProb xy.1 xy.2) =
      P.law.avg (fun ω => (νe.prod νe).avg fun xy => bit (P.part ω xy.1 ≠ P.part ω xy.2)) :=
    Law.commute _ _ _
  rw [havg_comm]
  calc P.law.avg (fun ω => (νe.prod νe).avg fun xy => bit (P.part ω xy.1 ≠ P.part ω xy.2))
      ≤ P.law.avg (fun ω => (4 * scaleOf L (r + 1) / (L : ℝ)) *
          condEdgeVal L hLq (fun c => bit (P.part ω (f₁ (edgeOrient _ c).1) ≠
            P.part ω (f₁ (edgeOrient _ c).2))) r hr e) := P.law.mono hfixed
    _ = (4 * scaleOf L (r + 1) / (L : ℝ)) *
          condEdgeVal L hLq (fun c => P.sepProb (f₁ (edgeOrient _ c).1) (f₁ (edgeOrient _ c).2)) r hr e := by
          rw [Law.mul, hcomm_cond r hr e]
    _ ≤ (4 * scaleOf L (r + 1) / (L : ℝ)) *
          condEdgeVal L hLq (fun c => (J * (L : ℝ) / scaleOf L (r + 1)) *
            (D.D (f₁ (edgeOrient _ c).1) (f₁ (edgeOrient _ c).2) / (L : ℝ))) r hr e := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          apply condEdgeVal_mono; intro c
          have h := hJ (f₁ (edgeOrient _ c).1) (f₁ (edgeOrient _ c).2)
          have hrew : J * D.D (f₁ (edgeOrient _ c).1) (f₁ (edgeOrient _ c).2) / scaleOf L (r + 1) =
              (J * (L : ℝ) / scaleOf L (r + 1)) * (D.D (f₁ (edgeOrient _ c).1) (f₁ (edgeOrient _ c).2) / (L : ℝ)) := by
            field_simp [hLpos.ne', hs_pos.ne']
          exact h.trans_eq hrew
    _ = 4 * J * edgeMetricVal L hLq D f₁ r hr e := by
          rw [condEdgeVal_mul]; unfold edgeMetricVal
          field_simp [hLpos.ne', hs_pos.ne']

end TransportAndVariation

/-! #### Part 4: Dichotomy (Lemma 8.2 `lem_dichotomy`) & Propagation (Lemma 8.3 `lem_propagate`) -/

section DichotomyAndPropagation

variable (L : ℕ) (hLq : qConst ≤ L)

/-- **Lemma 8.2 (`lem:dichotomy`)**: On every cheap edge `e` (`A_e ≤ B_*`) at height `r`,
either `spread(ν_e) < a s_{r+1}` or `spread(ν_e) > 4 a s_{r+1}`. -/
theorem lem_dichotomy
    (f₁ : (towerLevel L (hL_of_q hLq) (heightOfL L - 1)).V →
      (towerLevel L (hL_of_q hLq) (heightOfL L)).V)
    (r : ℕ) (hr : r ≤ heightOfL L - 1)
    (e : (towerLevel L (hL_of_q hLq) (lvlIdx L r)).G.edgeSet) :
    let hL : 5000 ≤ L := hL_of_q hLq
    let G0 := towerLevel L hL (heightOfL L)
    let D := simpleGraphDist G0.G G0.conn
    let s := scaleOf L (r + 1)
    let νe := edgeMidLaw L hLq f₁ r hr e
    have : Nonempty G0.V := G0.conn.nonempty
    edgeMetricVal L hLq D f₁ r hr e ≤ BstarConst →
    D.spread νe < aConst * s ∨ 4 * aConst * s < D.spread νe := by
  intro hL G0 D s νe _ hcheap
  have : Nonempty G0.V := G0.conn.nonempty
  have hs_pos : 0 < s := by
    dsimp only [s, scaleOf]
    have hq : 0 < qConst := by have := qConst_ge_four; omega
    have hLp : 0 < L := by omega
    positivity
  have ha_pos : 0 < aConst := aConst_pos
  have hB_pos : 0 < BstarConst := BstarConst_pos
  by_contra hmid; push Not at hmid
  obtain ⟨hlo, hhi⟩ := hmid
  obtain ⟨z, hz⟩ := D.spread_center νe
  let h : G0.V → ℝ := fun x => D.D x z
  set m₀ : ℝ := D.spread νe
  -- 1. Since `h` is 1-Lipschitz, `b_e(h) ≤ A_e ≤ B_*`, so `E |h(X) - m₀| ≤ V_h(ν_e) ≤ 4 s B_*`:
  have hbh : edgeMetricVal L hLq (scalarDist h) f₁ r hr e ≤ BstarConst :=
    (condEdgeVal_mono L hLq (fun c => div_le_div_of_nonneg_right (D.radial z _ _) (by positivity)) r hr e).trans hcheap
  have hdev : νe.avg (fun x => |h x - m₀|) ≤ 4 * s * BstarConst := by
    have h1 : νe.avg (fun x => |h x - m₀|) ≤ scalarVar h νe := by
      have hm0 : m₀ = νe.avg h := hz
      rw [hm0]; exact avg_abs_sub_mean_le_scalarVar h νe
    have h2 := lem_variation L hLq f₁ h r hr e
    have h3 : 4 * s * edgeMetricVal L hLq (scalarDist h) f₁ r hr e ≤ 4 * s * BstarConst :=
      mul_le_mul_of_nonneg_left hbh (by positivity)
    linarith
  -- 2. Tail estimates `(eq:tail)` on `U = {x | h x > 16 a s}`:
  let U : Finset G0.V := univ.filter fun x => 16 * aConst * s < h x
  have hU_prob : νe.prob (fun x => x ∈ U) ≤ BstarConst / (3 * aConst) := by
    have h12 : (12 * aConst * s) * νe.prob (fun x => x ∈ U) ≤ νe.avg (fun x => |h x - m₀|) := by
      rw [Law.prob, ← Law.mul]
      apply νe.mono; intro x
      by_cases hx : x ∈ U
      · have hgt : 16 * aConst * s < h x := (mem_filter.mp hx).2
        have hbit1 : bit (x ∈ U) = 1 := by simp [bit, hx]
        rw [hbit1, mul_one]
        have hm0_le : m₀ ≤ 4 * aConst * s := hhi
        exact (by linarith : 12 * aConst * s ≤ h x - m₀).trans (le_abs_self _)
      · have hbit0 : bit (x ∈ U) = 0 := by simp [bit, hx]
        rw [hbit0, mul_zero]; exact abs_nonneg _
    rw [le_div_iff₀ (by positivity)]
    have hrew : (12 * aConst * s) * νe.prob (fun x => x ∈ U) =
        (4 * s) * (νe.prob (fun x => x ∈ U) * (3 * aConst)) := by ring
    have h4s : 0 < 4 * s := by positivity
    nlinarith
  have hU_mom : νe.avg (fun x => h x * bit (x ∈ U)) ≤ 6 * s * BstarConst := by
    have hpt : ∀ x : G0.V, h x * bit (x ∈ U) ≤ |h x - m₀| + m₀ * bit (x ∈ U) := fun x => by
      by_cases hx : x ∈ U
      · have hbit1 : bit (x ∈ U) = 1 := by simp [bit, hx]
        rw [hbit1, mul_one, mul_one]; linarith [le_abs_self (h x - m₀)]
      · have hbit0 : bit (x ∈ U) = 0 := by simp [bit, hx]
        rw [hbit0, mul_zero, mul_zero, add_zero]; exact abs_nonneg _
    have h1 := (νe.mono hpt).trans_eq (by rw [Law.add, Law.mul])
    have h2 : m₀ * νe.prob (fun x => x ∈ U) ≤ 2 * s * BstarConst := by
      have hm_le : m₀ * νe.prob (fun x => x ∈ U) ≤ (4 * aConst * s) * (BstarConst / (3 * aConst)) :=
        mul_le_mul hhi hU_prob (νe.prob_nonneg _) (by positivity)
      have hsimp : (4 * aConst * s) * (BstarConst / (3 * aConst)) = (4 / 3 : ℝ) * s * BstarConst := by
        field_simp [ha_pos.ne']
      nlinarith
    unfold Law.prob at h2
    linarith
  -- 3. Apply Lemma 7.2 (`lem_balls`) on `B_D(z, 32 a s)` and cut at uniform radius in `[16 a s, 32 a s]`!
  have hit : r + 1 ≤ heightOfL L := by have := two_le_heightOfL hLq; omega
  obtain ⟨Pball, hPball_diam, hPball_sep⟩ := lem_balls L hLq (r + 1) (by omega) hit z
  let Ball : Finset G0.V := univ.filter fun x => (G0.G.dist z x : ℝ) ≤ 32 * aConst * s
  have h1632 : 16 * aConst * s < 32 * aConst * s := by nlinarith
  let pts : Finset ℝ := (univ : Finset G0.V).image h
  let M := IntervalMesh.build (16 * aConst * s) (32 * aConst * s) h1632 pts
  have hin_Ball : ∀ (j : Fin M.n) (x : G0.V), h x ≤ M.midPt j → x ∈ Ball := fun j x hx => by
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    have hle : h x ≤ 32 * aConst * s := hx.trans ((M.midPt_lt_hi j).le.trans (M.hi_le_b j))
    simpa [h, D, simpleGraphDist, SimpleGraph.dist_comm] using hle
  let Pglob : RandomPartition G0.V :=
    { Ω := Fin M.n × Pball.Ω
      fintypeΩ := inferInstance
      law := (M.uniformLaw h1632).prod Pball.law
      part := fun p x => if hx : h x ≤ M.midPt p.1 then 1 + Pball.part p.2 ⟨x, hin_Ball p.1 x hx⟩ else 0 }
  -- Global separation bound `Pglob.sepProb x y ≤ (2 K / a) D(x, y) / s`:
  have hPglob_sep : ∀ x y : G0.V, Pglob.sepProb x y ≤ (2 * (KConst : ℝ) / aConst) * D.D x y / s := by
    intro x y
    have hcond : ∀ j : Fin M.n,
        Pball.law.prob (fun ω => Pglob.part (j, ω) x ≠ Pglob.part (j, ω) y) ≤
          bit (min (h x) (h y) < M.midPt j ∧ M.midPt j < max (h x) (h y)) +
            ((KConst : ℝ) / aConst) * D.D x y / s := by
      intro j
      by_cases hx : h x ≤ M.midPt j <;> by_cases hy : h y ≤ M.midPt j
      · have heq : Pball.law.prob (fun ω => Pglob.part (j, ω) x ≠ Pglob.part (j, ω) y) =
            Pball.sepProb ⟨x, hin_Ball j x hx⟩ ⟨y, hin_Ball j y hy⟩ := by
          unfold Law.prob RandomPartition.sepProb
          congr 1; funext ω; apply congrArg bit; apply propext
          simp only [Pglob, hx, hy, dite_true]
          exact ⟨fun h1 h2 => h1 (by rw [h2]), fun h1 h2 => h1 (by omega)⟩
        rw [heq]
        have hsep : Pball.sepProb ⟨x, hin_Ball j x hx⟩ ⟨y, hin_Ball j y hy⟩ ≤
            ((KConst : ℝ) / aConst) * D.D x y / s := hPball_sep ⟨x, hin_Ball j x hx⟩ ⟨y, hin_Ball j y hy⟩
        linarith [hsep, bit_nonneg (min (h x) (h y) < M.midPt j ∧ M.midPt j < max (h x) (h y))]
      · push Not at hy
        have hx_lt : h x < M.midPt j := lt_of_le_of_ne hx (by
          rcases M.no_pt_inside (mem_image_of_mem h (mem_univ x)) j with h1 | h1
          · exact (lt_of_le_of_lt h1 (M.lo_lt_midPt j)).ne
          · linarith [M.midPt_lt_hi j])
        have hbet : min (h x) (h y) < M.midPt j ∧ M.midPt j < max (h x) (h y) :=
          ⟨(min_le_left _ _).trans_lt hx_lt, hy.trans_le (le_max_right _ _)⟩
        have hb1 : bit (min (h x) (h y) < M.midPt j ∧ M.midPt j < max (h x) (h y)) = 1 := by
          simp [bit, hbet]
        rw [hb1]
        have hKnn : 0 ≤ ((KConst : ℝ) / aConst) * D.D x y / s := by
          have := D.pos x y; positivity
        linarith [Pball.law.prob_le_one (fun ω => Pglob.part (j, ω) x ≠ Pglob.part (j, ω) y)]
      · push Not at hx
        have hy_lt : h y < M.midPt j := lt_of_le_of_ne hy (by
          rcases M.no_pt_inside (mem_image_of_mem h (mem_univ y)) j with h1 | h1
          · exact (lt_of_le_of_lt h1 (M.lo_lt_midPt j)).ne
          · linarith [M.midPt_lt_hi j])
        have hbet : min (h x) (h y) < M.midPt j ∧ M.midPt j < max (h x) (h y) :=
          ⟨(min_le_right _ _).trans_lt hy_lt, hx.trans_le (le_max_left _ _)⟩
        have hb1 : bit (min (h x) (h y) < M.midPt j ∧ M.midPt j < max (h x) (h y)) = 1 := by
          simp [bit, hbet]
        rw [hb1]
        have hKnn : 0 ≤ ((KConst : ℝ) / aConst) * D.D x y / s := by
          have := D.pos x y; positivity
        linarith [Pball.law.prob_le_one (fun ω => Pglob.part (j, ω) x ≠ Pglob.part (j, ω) y)]
      · have h0 : Pball.law.prob (fun ω => Pglob.part (j, ω) x ≠ Pglob.part (j, ω) y) = 0 := by
          simp [Law.prob, Pglob, hx, hy, bit]
        rw [h0]
        have hKnn : 0 ≤ ((KConst : ℝ) / aConst) * D.D x y / s := by
          have := D.pos x y; positivity
        linarith [bit_nonneg (min (h x) (h y) < M.midPt j ∧ M.midPt j < max (h x) (h y))]
    have hmin_pts : min (h x) (h y) ∈ pts := by
      rcases min_choice (h x) (h y) with h1 | h1 <;> rw [h1] <;> exact mem_image_of_mem h (mem_univ _)
    have hmax_pts : max (h x) (h y) ∈ pts := by
      rcases max_choice (h x) (h y) with h1 | h1 <;> rw [h1] <;> exact mem_image_of_mem h (mem_univ _)
    have hbet := M.uniformLaw_prob_between h1632 (min_le_max (a := h x) (b := h y)) hmin_pts hmax_pts
    have hdiff : max (h x) (h y) - min (h x) (h y) ≤ D.D x y := by
      have hlip := D.radial z x y
      rcases le_total (h x) (h y) with h1 | h1
      · rw [max_eq_right h1, min_eq_left h1]; linarith [abs_le.mp hlip]
      · rw [max_eq_left h1, min_eq_right h1]; linarith [abs_le.mp hlip]
    have hwid : 32 * aConst * s - 16 * aConst * s = 16 * aConst * s := by ring
    rw [hwid] at hbet
    have havg : Pglob.sepProb x y = (M.uniformLaw h1632).avg fun j =>
        Pball.law.prob (fun ω => Pglob.part (j, ω) x ≠ Pglob.part (j, ω) y) := by
      simp only [RandomPartition.sepProb, Law.prob, Pglob]; exact Law.prod_avg _ _ _
    rw [havg]
    have h1 := ((M.uniformLaw h1632).mono hcond).trans_eq (by rw [Law.add, Law.const])
    have h2 : (max (h x) (h y) - min (h x) (h y)) / (16 * aConst * s) ≤
        ((KConst : ℝ) / aConst) * D.D x y / s := by
      calc (max (h x) (h y) - min (h x) (h y)) / (16 * aConst * s)
          ≤ D.D x y / (16 * aConst * s) := div_le_div_of_nonneg_right hdiff (by positivity)
        _ = (1 / (16 * aConst)) * D.D x y / s := by ring
        _ ≤ ((KConst : ℝ) / aConst) * D.D x y / s := by
            apply div_le_div_of_nonneg_right _ hs_pos.le
            apply mul_le_mul_of_nonneg_right _ (D.pos x y)
            have hK1 : (1 : ℝ) ≤ 16 * (KConst : ℝ) := by rw [KConst_eq]; norm_num
            rw [div_le_div_iff₀ (by positivity) ha_pos]; nlinarith
    have hrew : ((KConst : ℝ) / aConst) * D.D x y / s + ((KConst : ℝ) / aConst) * D.D x y / s =
        (2 * (KConst : ℝ) / aConst) * D.D x y / s := by ring
    unfold Law.prob at hbet
    linarith
  -- 4. Apply `eq_cuts` to `Pglob`!
  have hcuts : (νe.prod νe).avg (fun xy => Pglob.sepProb xy.1 xy.2) ≤
      8 * (KConst : ℝ) * BstarConst / aConst := by
    have h1 : (νe.prod νe).avg (fun xy => Pglob.sepProb xy.1 xy.2) ≤
        4 * (2 * (KConst : ℝ) / aConst) * edgeMetricVal L hLq D f₁ r hr e :=
      eq_cuts L hLq f₁ r hr e Pglob hPglob_sep
    have h2 : 4 * (2 * (KConst : ℝ) / aConst) * edgeMetricVal L hLq D f₁ r hr e ≤
        4 * (2 * (KConst : ℝ) / aConst) * BstarConst :=
      mul_le_mul_of_nonneg_left hcheap (by positivity)
    have h3 : 4 * (2 * (KConst : ℝ) / aConst) * BstarConst = 8 * (KConst : ℝ) * BstarConst / aConst := by ring
    linarith
  -- 5. Pointwise bound on `D.D x y` separating `x, y ∉ U` vs `x ∈ U ∨ y ∈ U`!
  have hD_pw : ∀ xy : G0.V × G0.V,
      D.D xy.1 xy.2 ≤
        aConst * s / 4 + 32 * aConst * s * Pglob.sepProb xy.1 xy.2 +
        (h xy.1 * bit (xy.1 ∈ U) + h xy.2 * bit (xy.1 ∈ U) +
         h xy.1 * bit (xy.2 ∈ U) + h xy.2 * bit (xy.2 ∈ U)) := by
    rintro ⟨x, y⟩
    have htail_nn : 0 ≤ h x * bit (x ∈ U) + h y * bit (x ∈ U) + h x * bit (y ∈ U) + h y * bit (y ∈ U) := by
      have hx0 : 0 ≤ h x := D.pos x z; have hy0 : 0 ≤ h y := D.pos y z
      have b1 := bit_nonneg (x ∈ U); have b2 := bit_nonneg (y ∈ U)
      nlinarith
    by_cases hxU : x ∈ U
    · have hb1 : bit (x ∈ U) = 1 := by simp [bit, hxU]
      have htri : D.D x y ≤ h x + h y := by
        have := D.tri x z y; rw [D.symm z y] at this; exact this
      have hnn1 : 0 ≤ aConst * s / 4 := by positivity
      have hnn2 : 0 ≤ 32 * aConst * s * Pglob.sepProb x y :=
        mul_nonneg (by positivity) (Pglob.sepProb_nonneg x y)
      have hnn3 : 0 ≤ h x * bit (y ∈ U) + h y * bit (y ∈ U) :=
        add_nonneg (mul_nonneg (D.pos x z) (bit_nonneg _)) (mul_nonneg (D.pos y z) (bit_nonneg _))
      rw [hb1, mul_one, mul_one]; linarith
    · by_cases hyU : y ∈ U
      · have hb1 : bit (y ∈ U) = 1 := by simp [bit, hyU]
        have htri : D.D x y ≤ h x + h y := by
          have := D.tri x z y; rw [D.symm z y] at this; exact this
        have hnn1 : 0 ≤ aConst * s / 4 := by positivity
        have hnn2 : 0 ≤ 32 * aConst * s * Pglob.sepProb x y :=
          mul_nonneg (by positivity) (Pglob.sepProb_nonneg x y)
        have hnn3 : 0 ≤ h x * bit (x ∈ U) + h y * bit (x ∈ U) :=
          add_nonneg (mul_nonneg (D.pos x z) (bit_nonneg _)) (mul_nonneg (D.pos y z) (bit_nonneg _))
        rw [hb1, mul_one, mul_one]; linarith
      · -- Both `x, y ∉ U`, so `h x ≤ 16 a s` and `h y ≤ 16 a s`!
        have hxle : h x ≤ 16 * aConst * s := by
          by_contra hgt; push Not at hgt; exact hxU (mem_filter.mpr ⟨mem_univ _, hgt⟩)
        have hyle : h y ≤ 16 * aConst * s := by
          by_contra hgt; push Not at hgt; exact hyU (mem_filter.mpr ⟨mem_univ _, hgt⟩)
        have htri32 : D.D x y ≤ 32 * aConst * s := by
          have := D.tri x z y; rw [D.symm z y] at this; linarith
        have hpt_ω : ∀ p : Pglob.Ω, D.D x y ≤ aConst * s / 4 + 32 * aConst * s * bit (Pglob.part p x ≠ Pglob.part p y) := by
          rintro ⟨j, ω⟩
          by_cases hsame : Pglob.part (j, ω) x = Pglob.part (j, ω) y
          · have hxj : h x ≤ M.midPt j := hxle.trans ((M.a_le_lo j).trans (M.lo_lt_midPt j).le)
            have hyj : h y ≤ M.midPt j := hyle.trans ((M.a_le_lo j).trans (M.lo_lt_midPt j).le)
            simp only [Pglob, hxj, hyj, dite_true] at hsame
            have hp_eq : Pball.part ω ⟨x, hin_Ball j x hxj⟩ = Pball.part ω ⟨y, hin_Ball j y hyj⟩ := by omega
            have hdiam := hPball_diam ω ⟨x, hin_Ball j x hxj⟩ ⟨y, hin_Ball j y hyj⟩ hp_eq
            have hnn : 0 ≤ 32 * aConst * s * bit (Pglob.part (j, ω) x ≠ Pglob.part (j, ω) y) :=
              mul_nonneg (by positivity) (bit_nonneg _)
            change (G0.G.dist x y : ℝ) ≤ _
            linarith
          · have hb1 : bit (Pglob.part (j, ω) x ≠ Pglob.part (j, ω) y) = 1 := by simp [bit, hsame]
            rw [hb1, mul_one]; linarith [show 0 ≤ aConst * s / 4 by positivity]
        have havg_ω := Pglob.law.mono hpt_ω
        rw [Law.const, Law.add, Law.const, Law.mul] at havg_ω
        change D.D x y ≤ aConst * s / 4 + 32 * aConst * s * Pglob.sepProb x y at havg_ω
        linarith [havg_ω, htail_nn]
  -- 6. Average over `(νe.prod νe)` and contradict `a s ≤ D.spread νe`!
  have hsp_le_avg : m₀ ≤ (νe.prod νe).avg fun xy => D.D xy.1 xy.2 := by
    rw [Law.prod_avg]
    exact νe.lower fun y => by
      have := D.spread_le νe y
      simpa [m₀, D.symm] using this
  have havg_D := (νe.prod νe).mono hD_pw
  have htail_avg : (νe.prod νe).avg (fun xy =>
        h xy.1 * bit (xy.1 ∈ U) + h xy.2 * bit (xy.1 ∈ U) +
        h xy.1 * bit (xy.2 ∈ U) + h xy.2 * bit (xy.2 ∈ U)) ≤ 16 * s * BstarConst := by
    have hsplit : (νe.prod νe).avg (fun xy =>
          h xy.1 * bit (xy.1 ∈ U) + h xy.2 * bit (xy.1 ∈ U) +
          h xy.1 * bit (xy.2 ∈ U) + h xy.2 * bit (xy.2 ∈ U)) =
        2 * νe.avg (fun x => h x * bit (x ∈ U)) + 2 * (νe.avg h * νe.prob (fun x => x ∈ U)) := by
      simp only [Law.prod_avg, Law.add, Law.const, Law.prob]
      have h1 : νe.avg (fun x => νe.avg fun y => h y * bit (x ∈ U)) =
          νe.avg h * νe.avg (fun x => bit (x ∈ U)) := by
        have hin : ∀ x, νe.avg (fun y => h y * bit (x ∈ U)) = bit (x ∈ U) * νe.avg h := fun x => by
          simp_rw [mul_comm (h _) (bit (x ∈ U))]; exact Law.mul _ _ _
        simp_rw [hin, mul_comm (bit _) (νe.avg h)]; exact Law.mul _ _ _
      have h2 : νe.avg (fun x => νe.avg fun y => h x * bit (y ∈ U)) =
          νe.avg h * νe.avg (fun y => bit (y ∈ U)) := by
        have hin : ∀ x, νe.avg (fun y => h x * bit (y ∈ U)) = h x * νe.avg (fun y => bit (y ∈ U)) :=
          fun x => Law.mul _ _ _
        simp_rw [hin, mul_comm (h _) (νe.avg _)]; rw [Law.mul, mul_comm]
      rw [h1, h2]; ring
    rw [hsplit]
    have hm_eq : νe.avg h = m₀ := hz.symm
    have hprod_le : m₀ * νe.prob (fun x => x ∈ U) ≤ 2 * s * BstarConst := by
      have hm_le : m₀ * νe.prob (fun x => x ∈ U) ≤ (4 * aConst * s) * (BstarConst / (3 * aConst)) :=
        mul_le_mul hhi hU_prob (νe.prob_nonneg _) (by positivity)
      have hsimp : (4 * aConst * s) * (BstarConst / (3 * aConst)) = (4 / 3 : ℝ) * s * BstarConst := by
        field_simp [ha_pos.ne']
      nlinarith
    rw [hm_eq]; linarith
  have havg_rhs : (νe.prod νe).avg (fun xy =>
        aConst * s / 4 + 32 * aConst * s * Pglob.sepProb xy.1 xy.2 +
        (h xy.1 * bit (xy.1 ∈ U) + h xy.2 * bit (xy.1 ∈ U) +
         h xy.1 * bit (xy.2 ∈ U) + h xy.2 * bit (xy.2 ∈ U))) =
      aConst * s / 4 + 32 * aConst * s * (νe.prod νe).avg (fun xy => Pglob.sepProb xy.1 xy.2) +
        (νe.prod νe).avg (fun xy =>
          h xy.1 * bit (xy.1 ∈ U) + h xy.2 * bit (xy.1 ∈ U) +
          h xy.1 * bit (xy.2 ∈ U) + h xy.2 * bit (xy.2 ∈ U)) := by
    rw [Law.add, Law.add, Law.const, Law.mul]
  rw [havg_rhs] at havg_D
  have hcut_mul : 32 * aConst * s * (νe.prod νe).avg (fun xy => Pglob.sepProb xy.1 xy.2) ≤
      256 * (KConst : ℝ) * s * BstarConst := by
    have h1 := mul_le_mul_of_nonneg_left hcuts (show 0 ≤ 32 * aConst * s by positivity)
    have h2 : 32 * aConst * s * (8 * (KConst : ℝ) * BstarConst / aConst) =
        256 * (KConst : ℝ) * s * BstarConst := by field_simp [ha_pos.ne']; ring
    linarith
  have hsmall : (256 * (KConst : ℝ) + 16) * BstarConst < (3 / 4 : ℝ) * aConst := by
    unfold BstarConst aConst
    rw [KConst_eq, aInvConst_eq, qConst_eq]; unfold dConst; norm_num
  have hfinal : (256 * (KConst : ℝ) + 16) * s * BstarConst < (3 / 4 : ℝ) * aConst * s := by
    have := mul_lt_mul_of_pos_right hsmall hs_pos; linarith
  linarith

set_option maxRecDepth 1500 in
/-- Reusable bundle-level propagation helper for Lemma 8.3 (`lem:propagate`):
given an expanding bundle `(matchings, hexp)` at scale `s = scaleOf L (r + 1)` carrying laws `ν_v`
and edge values `A(b, x)` with transport, dichotomy on cheap edges, mean `A ≤ q B_*`, and
`spread(νbar) > (M + 1) s`, we get:
1. `|{v | spread(ν_v) ≤ 2 a s}| ≤ d n * p_exp`, where `p_exp` is the fraction of edges with `B_* < A(b, x)`.
2. Every non-diffuse bundle edge has BOTH endpoints in `S = {v | spread(ν_v) ≤ 2 a s}`, so the
   non-diffuse edge fraction in the bundle is at most `d * p_exp`. -/
theorem bundle_propagate_core
    (r : ℕ) (hr1 : 1 ≤ r + 1) (hrt : r + 1 ≤ heightOfL L)
    (matchings : Fin dConst → Equiv.Perm (Fin (2 ^ L)))
    (hexp : ∀ X Y : Finset (Fin (2 ^ L)), X.card + Y.card ≤ 2 ^ L →
      X.card + Y.card ≤
        ∑ b : Fin dConst, ∑ x : Fin (2 ^ L), if (x ∈ X ↔ matchings b x ∈ Y) then (0 : ℕ) else 1)
    (ν : Bool × Fin (2 ^ L) → Law (towerLevel L (hL_of_q hLq) (heightOfL L)).V)
    (A : Fin dConst × Fin (2 ^ L) → ℝ) :
    let hL : 5000 ≤ L := hL_of_q hLq
    let G0 := towerLevel L hL (heightOfL L)
    let D := simpleGraphDist G0.G G0.conn
    let s := scaleOf L (r + 1)
    have : Nonempty G0.V := G0.conn.nonempty
    let νbar : Law G0.V := (Law.uniform (Bool × Fin (2 ^ L))).bind ν
    (∀ bx, W D (ν (false, bx.2)) (ν (true, matchings bx.1 bx.2)) ≤ s * A bx) →
    (∀ bx, A bx ≤ BstarConst →
      D.spread ((ν (false, bx.2)).mid (ν (true, matchings bx.1 bx.2))) < aConst * s ∨
      4 * aConst * s < D.spread ((ν (false, bx.2)).mid (ν (true, matchings bx.1 bx.2)))) →
    (Law.uniform (Fin dConst × Fin (2 ^ L))).avg A ≤ (qConst : ℝ) * BstarConst →
    ((MConst : ℝ) + 1) * s < D.spread νbar →
    let S : Finset (Bool × Fin (2 ^ L)) := univ.filter fun v => D.spread (ν v) ≤ 2 * aConst * s
    let pExp : ℝ := (Law.uniform (Fin dConst × Fin (2 ^ L))).prob fun bx => BstarConst < A bx
    (S.card : ℝ) ≤ (dConst : ℝ) * (2 ^ L : ℝ) * pExp ∧
    (Law.uniform (Fin dConst × Fin (2 ^ L))).prob
      (fun bx => D.spread ((ν (false, bx.2)).mid (ν (true, matchings bx.1 bx.2))) < aConst * s) ≤
      (dConst : ℝ) * pExp := by
  intro hL G0 D s _ νbar hW hdic hAmean hsp_bar S pExp
  have : Nonempty G0.V := G0.conn.nonempty
  have hn_pos : (0 : ℝ) < (2 ^ L : ℝ) := by positivity
  have hd_pos : (0 : ℝ) < (dConst : ℝ) := by unfold dConst; positivity
  have hs_pos : 0 < s := by
    dsimp only [s, scaleOf]
    have hq : 0 < qConst := by have := qConst_ge_four; omega
    have hLp : 0 < L := by omega
    positivity
  -- 1. Check `lem_bundle` hypothesis: `(1 / (d n)) ∑_{b, x} W ≤ (a / d) s`!
  have hqB : (qConst : ℝ) * BstarConst ≤ aConst / (dConst : ℝ) := by
    unfold BstarConst aConst; rw [KConst_eq, aInvConst_eq, qConst_eq]; unfold dConst; norm_num
  have hWmean : (1 / ((dConst : ℝ) * (2 ^ L : ℝ))) *
      ∑ b : Fin dConst, ∑ x : Fin (2 ^ L), W D (ν (false, x)) (ν (true, matchings b x)) ≤
      (aConst / (dConst : ℝ)) * s := by
    have h1 : (Law.uniform (Fin dConst × Fin (2 ^ L))).avg (fun bx => W D (ν (false, bx.2)) (ν (true, matchings bx.1 bx.2))) ≤
        s * (Law.uniform (Fin dConst × Fin (2 ^ L))).avg A := by
      rw [← Law.mul]; exact (Law.uniform _).mono hW
    have h2 : (1 / ((dConst : ℝ) * (2 ^ L : ℝ))) *
        ∑ b : Fin dConst, ∑ x : Fin (2 ^ L), W D (ν (false, x)) (ν (true, matchings b x)) =
        (Law.uniform (Fin dConst × Fin (2 ^ L))).avg (fun bx => W D (ν (false, bx.2)) (ν (true, matchings bx.1 bx.2))) := by
      rw [Law.uniform_avg, Fintype.sum_prod_type, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
      push_cast; ring
    rw [h2]
    have h3 : s * (Law.uniform (Fin dConst × Fin (2 ^ L))).avg A ≤ s * ((qConst : ℝ) * BstarConst) :=
      mul_le_mul_of_nonneg_left hAmean hs_pos.le
    have h4 : s * ((qConst : ℝ) * BstarConst) ≤ s * (aConst / (dConst : ℝ)) :=
      mul_le_mul_of_nonneg_left hqB hs_pos.le
    linarith
  have hS_lt : S.card < 2 ^ L := by
    have h4 : (univ.filter fun v : Bool × Fin (2 ^ L) => D.spread (ν v) ≤ 4 * aConst * s).card < 2 ^ L :=
      lem_bundle L hLq (r + 1) hr1 hrt matchings hexp ν hWmean hsp_bar
    have hsub : S ⊆ univ.filter fun v : Bool × Fin (2 ^ L) => D.spread (ν v) ≤ 4 * aConst * s := fun v hv => by
      refine mem_filter.mpr ⟨mem_univ _, ?_⟩
      have := (mem_filter.mp hv).2
      have ha0 : 0 < aConst := aConst_pos
      nlinarith
    exact (card_le_card hsub).trans_lt h4
  -- 2. Every boundary edge of `S` is expensive (`B_* < A bx`)!
  have hbdry_exp : ∀ (b : Fin dConst) (x : Fin (2 ^ L)),
      ¬ ((false, x) ∈ S ↔ (true, matchings b x) ∈ S) → BstarConst < A (b, x) := by
    intro b x hcross
    by_contra hle; push Not at hle
    let μu := ν (false, x)
    let μv := ν (true, matchings b x)
    let μc := μu.mid μv
    have hWu : W D μu μc ≤ BstarConst * s / 2 := by
      have hmid_u : μu = μu.mid μu := by
        rcases μu with ⟨w, _, _⟩; simp only [Law.mid, Law.mk.injEq]; funext z; ring
      have h1 : W D μu μc ≤ (W D μu μu + W D μu μv) / 2 := by
        conv_lhs => rw [hmid_u]
        exact W_mid_le D μu μu μu μv
      rw [W_refl, zero_add] at h1
      have h2 := hW (b, x)
      have h3 : s * A (b, x) ≤ s * BstarConst := mul_le_mul_of_nonneg_left hle hs_pos.le
      linarith
    have hWv : W D μv μc ≤ BstarConst * s / 2 := by
      have hmid_v : μv = μv.mid μv := by
        rcases μv with ⟨w, _, _⟩; simp only [Law.mid, Law.mk.injEq]; funext z; ring
      have h1 : W D μv μc ≤ (W D μv μu + W D μv μv) / 2 := by
        conv_lhs => rw [hmid_v]
        exact W_mid_le D μv μv μu μv
      rw [W_refl, add_zero, W_symm D μv μu] at h1
      have h2 := hW (b, x)
      have h3 : s * A (b, x) ≤ s * BstarConst := mul_le_mul_of_nonneg_left hle hs_pos.le
      linarith
    have hB_lt_a : BstarConst / 2 < aConst := by
      unfold BstarConst aConst; rw [KConst_eq, aInvConst_eq, qConst_eq]; unfold dConst; norm_num
    have hBs : BstarConst * s / 2 < aConst * s := by nlinarith
    have hlu := abs_le.mp (W_spread_lip D μu μc)
    have hlv := abs_le.mp (W_spread_lip D μv μc)
    rcases hdic (b, x) hle with hsmall | hbig
    · have hu_in : (false, x) ∈ S := mem_filter.mpr ⟨mem_univ _, by linarith⟩
      have hv_in : (true, matchings b x) ∈ S := mem_filter.mpr ⟨mem_univ _, by linarith⟩
      exact hcross (iff_of_true hu_in hv_in)
    · have hu_out : (false, x) ∉ S := fun h => by linarith [(mem_filter.mp h).2]
      have hv_out : (true, matchings b x) ∉ S := fun h => by linarith [(mem_filter.mp h).2]
      exact hcross (iff_of_false hu_out hv_out)
  -- 3. Apply expansion `hexp` to `S`: `|S| ≤ cut(S) ≤ #{bx | B_* < A bx} = d n pExp`!
  let X : Finset (Fin (2 ^ L)) := univ.filter fun x => (false, x) ∈ S
  let Y : Finset (Fin (2 ^ L)) := univ.filter fun y => (true, y) ∈ S
  have hScard : S.card = X.card + Y.card := by
    have hpart : S = X.image (fun x => (false, x)) ∪ Y.image (fun y => (true, y)) := by
      ext ⟨b, x⟩; cases b <;> simp [X, Y]
    have hdisj : Disjoint (X.image (fun x => (false, x))) (Y.image (fun y => (true, y))) := by
      rw [Finset.disjoint_left]; intro p h1 h2
      rcases mem_image.mp h1 with ⟨_, _, rfl⟩; rcases mem_image.mp h2 with ⟨_, _, heq⟩; cases heq
    rw [hpart, card_union_of_disjoint hdisj,
      card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2),
      card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2)]
  have hS_nat : S.card ≤ (univ.filter fun bx : Fin dConst × Fin (2 ^ L) => BstarConst < A bx).card := by
    calc S.card = X.card + Y.card := hScard
      _ ≤ _ := hexp X Y (by omega)
      _ ≤ (univ.filter fun bx : Fin dConst × Fin (2 ^ L) => BstarConst < A bx).card := by
          rw [card_eq_sum_ones, Finset.sum_filter, Fintype.sum_prod_type]
          apply sum_le_sum; intro b _; apply sum_le_sum; intro x _
          by_cases hc : x ∈ X ↔ matchings b x ∈ Y
          · simp [hc]
          · have hcross : ¬ ((false, x) ∈ S ↔ (true, matchings b x) ∈ S) := fun h => hc (by simpa [X, Y] using h)
            have hexp_bx := hbdry_exp b x hcross
            simp [hc, hexp_bx]
  have hpExp_eq : (dConst : ℝ) * (2 ^ L : ℝ) * pExp =
      ((univ.filter fun bx : Fin dConst × Fin (2 ^ L) => BstarConst < A bx).card : ℝ) := by
    dsimp only [pExp]
    have hc : (Fintype.card (Fin dConst × Fin (2 ^ L)) : ℝ) = (dConst : ℝ) * (2 ^ L : ℝ) := by
      rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]; push_cast; rfl
    rw [Law.uniform_prob, hc]
    exact mul_div_cancel₀ _ (mul_pos hd_pos hn_pos).ne'
  have hS_le : (S.card : ℝ) ≤ (dConst : ℝ) * (2 ^ L : ℝ) * pExp := by
    rw [hpExp_eq]; exact_mod_cast hS_nat
  refine ⟨hS_le, ?_⟩
  -- 4. Every non-diffuse edge has `(false, x) ∈ S` (so `x ∈ X`), hence `≤ d * |X| ≤ d * |S| ≤ d * (d n pExp)`!
  have hbad_le : (univ.filter fun bx : Fin dConst × Fin (2 ^ L) =>
        D.spread ((ν (false, bx.2)).mid (ν (true, matchings bx.1 bx.2))) < aConst * s).card ≤
      dConst * S.card := by
    have hsub : (univ.filter fun bx : Fin dConst × Fin (2 ^ L) =>
          D.spread ((ν (false, bx.2)).mid (ν (true, matchings bx.1 bx.2))) < aConst * s) ⊆
        (univ : Finset (Fin dConst)) ×ˢ X := by
      rintro ⟨b, x⟩ hbx
      have hlt := (mem_filter.mp hbx).2
      have hmid := D.spread_mid_ge (ν (false, x)) (ν (true, matchings b x))
      have hnn := D.spread_nonneg (ν (true, matchings b x))
      exact mem_product.mpr ⟨mem_univ _, mem_filter.mpr ⟨mem_univ _, mem_filter.mpr ⟨mem_univ _, by linarith⟩⟩⟩
    calc _ ≤ ((univ : Finset (Fin dConst)) ×ˢ X).card := card_le_card hsub
      _ = dConst * X.card := by rw [card_product, card_univ, Fintype.card_fin]
      _ ≤ dConst * S.card := Nat.mul_le_mul_left dConst (by omega)
  apply uniform_bundle_prob_le L _ ((dConst : ℝ) * pExp)
  have h1 : ((univ.filter fun bx : Fin dConst × Fin (2 ^ L) =>
        D.spread ((ν (false, bx.2)).mid (ν (true, matchings bx.1 bx.2))) < aConst * s).card : ℝ) ≤
      (dConst : ℝ) * (S.card : ℝ) := by exact_mod_cast hbad_le
  nlinarith

/-- Internal-segment propagation helper for `lem_propagate_edge`. -/
private theorem lem_propagate_edge_int
    (f₁ : (towerLevel L (hL_of_q hLq) (heightOfL L - 1)).V →
      (towerLevel L (hL_of_q hLq) (heightOfL L)).V)
    (r : ℕ) (hr : r + 1 ≤ heightOfL L - 1)
    (e : (towerLevel L (hL_of_q hLq) (lvlIdx L (r + 1))).G.edgeSet)
    (j : Fin (qConst - 2)) :
    let hL : 5000 ≤ L := hL_of_q hLq
    let G0 := towerLevel L hL (heightOfL L)
    let D := simpleGraphDist G0.G G0.conn
    have : Nonempty G0.V := G0.conn.nonempty
    let s := scaleOf L (r + 1)
    let seg : Fin qConst := ⟨j.1 + 1, by have := qConst_ge_four; omega⟩
    let S_j : Finset (Bool × Fin (2 ^ L)) := univ.filter fun v =>
      D.spread (vertLaw L hLq f₁ r (by omega) (stepDownVert L hLq r hr
        (layerChild L hL (lvlIdx L (r + 1)) e (if v.1 then ⟨j.1 + 2, by have := qConst_ge_four; omega⟩
          else ⟨j.1 + 1, by have := qConst_ge_four; omega⟩) v.2))) ≤ 2 * aConst * s
    let pExp_j : ℝ := (Law.uniform (Fin dConst × Fin (2 ^ L))).prob fun bx =>
      BstarConst < edgeMetricVal L hLq D f₁ r (by omega)
        (stepDownEdge L hLq r hr (childEdge L hL (lvlIdx L (r + 1)) e (seg, bx.1, bx.2)))
    edgeMetricVal L hLq D f₁ (r + 1) hr e ≤ BstarConst →
    aConst * scaleOf L (r + 2) ≤ D.spread (edgeMidLaw L hLq f₁ (r + 1) hr e) →
    (S_j.card : ℝ) ≤ (dConst : ℝ) * (2 ^ L : ℝ) * pExp_j ∧
    (Law.uniform (Fin dConst × Fin (2 ^ L))).prob (fun bx =>
        D.spread (edgeMidLaw L hLq f₁ r (by omega)
          (stepDownEdge L hLq r hr (childEdge L hL (lvlIdx L (r + 1)) e (seg, bx.1, bx.2)))) < aConst * s) ≤
      (dConst : ℝ) * pExp_j := by
  intro hL G0 D _ s seg S_j pExp_j hcheap hdiff
  have : Nonempty G0.V := G0.conn.nonempty
  have hq4 := qConst_ge_four
  have hs_pos : 0 < s := by
    dsimp only [s, scaleOf]; have hq : 0 < qConst := by omega
    have hLp : 0 < L := by omega
    positivity
  have hs_par : scaleOf L (r + 2) = (qConst : ℝ) * s := by
    dsimp only [s, scaleOf]; rw [show r + 2 - 1 = r + 1 by omega, show r + 1 - 1 = r by omega, pow_succ']
    push_cast; ring
  let νv : Bool × Fin (2 ^ L) → Law G0.V := fun v =>
    vertLaw L hLq f₁ r (by omega) (stepDownVert L hLq r hr
      (layerChild L hL (lvlIdx L (r + 1)) e (if v.1 then ⟨j.1 + 2, by omega⟩ else ⟨j.1 + 1, by omega⟩) v.2))
  let m : Fin dConst → Equiv.Perm (Fin (2 ^ L)) := fun b =>
    segPerm L hL (lvlIdx L (r + 1)) e seg b
  let A : Fin dConst × Fin (2 ^ L) → ℝ := fun bx =>
    edgeMetricVal L hLq D f₁ r (by omega)
      (stepDownEdge L hLq r hr (childEdge L hL (lvlIdx L (r + 1)) e (seg, bx.1, bx.2)))
  have hmid_eq : ∀ bx : Fin dConst × Fin (2 ^ L),
      (νv (false, bx.2)).mid (νv (true, m bx.1 bx.2)) =
        edgeMidLaw L hLq f₁ r (by omega)
          (stepDownEdge L hLq r hr (childEdge L hL (lvlIdx L (r + 1)) e (seg, bx.1, bx.2))) := by
    rintro ⟨b, x⟩
    let c := childEdge L hL (lvlIdx L (r + 1)) e (seg, b, x)
    have hc_eq := edgeOrient_eq (towerLevel L hL (lvlIdx L (r + 1) + 1)).G c
    have hor := stepDown_orient L hLq r hr c
    unfold edgeMidLaw; rw [hor.1, hor.2]
    rcases Sym2.eq_iff.mp hc_eq with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · simp [νv, m, c, seg, h1, h2]
    · simp only [νv, m, c, seg, h1, h2]; exact Law.mid_comm _ _
  have hm_exp : ∀ X Y : Finset (Fin (2 ^ L)), X.card + Y.card ≤ 2 ^ L →
      X.card + Y.card ≤
        ∑ b : Fin dConst, ∑ x : Fin (2 ^ L), if (x ∈ X ↔ m b x ∈ Y) then (0 : ℕ) else 1 := by
    intro X Y hXY
    have hcut := (towerStep L hL (lvlIdx L (r + 1))).bundle_exp e j X Y hXY
    have heq_cut : BaseGraph.cutSize (towerStep L hL (lvlIdx L (r + 1))).w
        (subBundle (towerLevel L hL (lvlIdx L (r + 1))).G e j) X Y =
        ∑ b : Fin dConst, ∑ x : Fin (2 ^ L), if (x ∈ X ↔ m b x ∈ Y) then (0 : ℕ) else 1 := by
      unfold BaseGraph.cutSize subBundle
      rw [sum_image (fun _ _ _ _ h => (Prod.mk.inj (Sum.inr.inj (Prod.mk.inj h).2)).2)]
      apply sum_congr rfl; intro b _; apply sum_congr rfl; intro x _
      have hsub_eq : childSubEdge L hL (lvlIdx L (r + 1)) e seg b = (e, Sum.inr (j, b)) :=
        childSubEdge_interior L hL (lvlIdx L (r + 1)) e j b
      have hmeq : m b = (towerStep L hL (lvlIdx L (r + 1))).w (e, Sum.inr (j, b)) := by
        dsimp only [m, segPerm]; rw [hsub_eq]
      rw [hmeq]
      by_cases hc : x ∈ X ↔ (towerStep L hL (lvlIdx L (r + 1))).w (e, Sum.inr (j, b)) x ∈ Y <;>
        simp [hc]
    exact heq_cut ▸ hcut
  have hW_bx : ∀ bx, W D (νv (false, bx.2)) (νv (true, m bx.1 bx.2)) ≤ s * A bx := by
    rintro ⟨b, x⟩
    let c := childEdge L hL (lvlIdx L (r + 1)) e (seg, b, x)
    have hc_eq := edgeOrient_eq (towerLevel L hL (lvlIdx L (r + 1) + 1)).G c
    have hor := stepDown_orient L hLq r hr c
    have htr := eq_transport L hLq D f₁ r (by omega) (stepDownEdge L hLq r hr c)
    rw [hor.1, hor.2] at htr
    rcases Sym2.eq_iff.mp hc_eq with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · simpa [νv, m, A, c, seg, s, h1, h2] using htr
    · rw [W_symm] at htr; simpa [νv, m, A, c, seg, s, h1, h2] using htr
  have hdic_bx : ∀ bx, A bx ≤ BstarConst →
      D.spread ((νv (false, bx.2)).mid (νv (true, m bx.1 bx.2))) < aConst * s ∨
      4 * aConst * s < D.spread ((νv (false, bx.2)).mid (νv (true, m bx.1 bx.2))) := fun bx hch => by
    rw [hmid_eq bx]
    exact lem_dichotomy L hLq f₁ r (by omega) _ hch
  have hA_mean : (Law.uniform (Fin dConst × Fin (2 ^ L))).avg A ≤ (qConst : ℝ) * BstarConst := by
    let segAvg (sg : Fin qConst) : ℝ :=
      (Law.uniform (Fin dConst × Fin (2 ^ L))).avg fun bx =>
        edgeMetricVal L hLq D f₁ r (by omega)
          (stepDownEdge L hLq r hr (childEdge L hL (lvlIdx L (r + 1)) e (sg, bx.1, bx.2)))
    have hsum_all : ∑ sg : Fin qConst, segAvg sg = (qConst : ℝ) * edgeMetricVal L hLq D f₁ (r + 1) hr e := by
      rw [edgeMetricVal_succ]
      exact uniform_childTag_sum L (fun tag =>
        edgeMetricVal L hLq D f₁ r (by omega)
          (stepDownEdge L hLq r hr (childEdge L hL (lvlIdx L (r + 1)) e tag)))
    have hle_sum : segAvg seg ≤ ∑ sg : Fin qConst, segAvg sg :=
      single_le_sum (f := segAvg) (fun sg _ => (Law.uniform (Fin dConst × Fin (2 ^ L))).lower fun _ =>
        edgeMetricVal_nonneg L hLq D f₁ r (by omega) _) (mem_univ seg)
    have hqB : (qConst : ℝ) * edgeMetricVal L hLq D f₁ (r + 1) hr e ≤ (qConst : ℝ) * BstarConst :=
      mul_le_mul_of_nonneg_left hcheap (by positivity)
    exact hle_sum.trans (hsum_all.le.trans hqB)
  have hνbar_eq : (Law.uniform (Bool × Fin (2 ^ L))).bind νv =
      (layerLaw L hLq f₁ r hr e ⟨seg.1, by omega⟩).mid
        (layerLaw L hLq f₁ r hr e ⟨seg.1 + 1, by omega⟩) := by
    have hlaw_ext : ∀ (p q : Law G0.V), (∀ φ, p.avg φ = q.avg φ) → p = q := by
      intro p q hall; rcases p with ⟨pw, _, _⟩; rcases q with ⟨qw, _, _⟩
      simp only [Law.mk.injEq]; funext y; simpa [Law.avg] using hall (fun z => if z = y then 1 else 0)
    apply hlaw_ext; intro φ
    simp only [layerLaw, Law.bind_avg, Law.mid_avg, Law.uniform_avg,
      Fintype.sum_prod_type, Fintype.sum_bool, Fintype.card_prod, Fintype.card_bool, νv, seg]
    push_cast; ring
  have hsp_bar : ((MConst : ℝ) + 1) * s < D.spread ((Law.uniform (Bool × Fin (2 ^ L))).bind νv) := by
    have hWbar := (eq_layers_and_bundle_W L hLq D f₁ r hr e).2 seg
    rw [← hνbar_eq] at hWbar
    have hlip := abs_le.mp (W_spread_lip D ((Law.uniform (Bool × Fin (2 ^ L))).bind νv)
      (edgeMidLaw L hLq f₁ (r + 1) hr e))
    have hW_le : W D ((Law.uniform (Bool × Fin (2 ^ L))).bind νv) (edgeMidLaw L hLq f₁ (r + 1) hr e) ≤
        (qConst : ℝ) * BstarConst * s := by
      have h1 : scaleOf L (r + 2) * edgeMetricVal L hLq D f₁ (r + 1) hr e ≤ scaleOf L (r + 2) * BstarConst :=
        mul_le_mul_of_nonneg_left hcheap (by unfold scaleOf; positivity)
      rw [hs_par] at hWbar h1; linarith
    have hq_gap : ((MConst : ℝ) + 1) < (qConst : ℝ) * (aConst - BstarConst) := by
      unfold BstarConst aConst; rw [MConst_eq, KConst_eq, aInvConst_eq, qConst_eq]; unfold dConst; norm_num
    have hmul_s : ((MConst : ℝ) + 1) * s < (qConst : ℝ) * (aConst - BstarConst) * s :=
      mul_lt_mul_of_pos_right hq_gap hs_pos
    have hexp_s : (qConst : ℝ) * (aConst - BstarConst) * s =
        aConst * ((qConst : ℝ) * s) - (qConst : ℝ) * BstarConst * s := by ring
    rw [hs_par] at hdiff
    linarith
  have hcore := bundle_propagate_core L hLq r (by omega) (by have := two_le_heightOfL hLq; omega)
    m hm_exp νv A hW_bx hdic_bx hA_mean hsp_bar
  simpa only [hmid_eq] using hcore

set_option maxRecDepth 1500 in
/-- End-segment propagation helper (`seg = 0` and `seg = q - 1`) for `lem_propagate_edge`. -/
private theorem lem_propagate_edge_ends
    (f₁ : (towerLevel L (hL_of_q hLq) (heightOfL L - 1)).V →
      (towerLevel L (hL_of_q hLq) (heightOfL L)).V)
    (r : ℕ) (hr : r + 1 ≤ heightOfL L - 1)
    (e : (towerLevel L (hL_of_q hLq) (lvlIdx L (r + 1))).G.edgeSet) :
    let hL : 5000 ≤ L := hL_of_q hLq
    let G0 := towerLevel L hL (heightOfL L)
    let D := simpleGraphDist G0.G G0.conn
    have : Nonempty G0.V := G0.conn.nonempty
    let s := scaleOf L (r + 1)
    let pBad (seg : Fin qConst) : ℝ :=
      (Law.uniform (Fin dConst × Fin (2 ^ L))).prob fun bx =>
        D.spread (edgeMidLaw L hLq f₁ r (by omega)
          (stepDownEdge L hLq r hr (childEdge L hL (lvlIdx L (r + 1)) e (seg, bx.1, bx.2)))) < aConst * s
    let pExp (seg : Fin qConst) : ℝ :=
      (Law.uniform (Fin dConst × Fin (2 ^ L))).prob fun bx =>
        BstarConst < edgeMetricVal L hLq D f₁ r (by omega)
          (stepDownEdge L hLq r hr (childEdge L hL (lvlIdx L (r + 1)) e (seg, bx.1, bx.2)))
    edgeMetricVal L hLq D f₁ (r + 1) hr e ≤ BstarConst →
    aConst * scaleOf L (r + 2) ≤ D.spread (edgeMidLaw L hLq f₁ (r + 1) hr e) →
    pBad ⟨0, by have := qConst_ge_four; omega⟩ ≤
        (dConst : ℝ) * pExp ⟨1, by have := qConst_ge_four; omega⟩ ∧
    pBad ⟨qConst - 1, by have := qConst_ge_four; omega⟩ ≤
        (dConst : ℝ) * pExp ⟨qConst - 2, by have := qConst_ge_four; omega⟩ := by
  intro hL G0 D _ s pBad pExp hcheap hdiff
  have : Nonempty G0.V := G0.conn.nonempty
  have hq4 := qConst_ge_four
  have hd_pos : (0 : ℝ) < (dConst : ℝ) := by unfold dConst; positivity
  constructor
  · have h0 := (lem_propagate_edge_int L hLq f₁ r hr e ⟨0, by omega⟩ hcheap hdiff).1
    let S0 : Finset (Bool × Fin (2 ^ L)) := univ.filter fun v =>
      D.spread (vertLaw L hLq f₁ r (by omega) (stepDownVert L hLq r hr
        (layerChild L hL (lvlIdx L (r + 1)) e (if v.1 then ⟨2, by omega⟩ else ⟨1, by omega⟩) v.2))) ≤ 2 * aConst * s
    have hsub : (univ.filter fun bx : Fin dConst × Fin (2 ^ L) =>
          D.spread (edgeMidLaw L hLq f₁ r (by omega)
            (stepDownEdge L hLq r hr (childEdge L hL (lvlIdx L (r + 1)) e (⟨0, by omega⟩, bx.1, bx.2)))) < aConst * s) ⊆
        (univ.filter fun bx : Fin dConst × Fin (2 ^ L) =>
          (false, segPerm L hL (lvlIdx L (r + 1)) e ⟨0, by omega⟩ bx.1 bx.2) ∈ S0) := by
      rintro ⟨b, x⟩ hbx
      have hlt : D.spread (edgeMidLaw L hLq f₁ r (by omega)
          (stepDownEdge L hLq r hr (childEdge L hL (lvlIdx L (r + 1)) e (⟨0, by omega⟩, b, x)))) < aConst * s :=
        (mem_filter.mp hbx).2
      let c := childEdge L hL (lvlIdx L (r + 1)) e (⟨0, by omega⟩, b, x)
      have hc_eq := edgeOrient_eq (towerLevel L hL (lvlIdx L (r + 1) + 1)).G c
      have hor := stepDown_orient L hLq r hr c
      have hmid_ge := D.spread_mid_ge (vertLaw L hLq f₁ r (by omega) (edgeOrient _ (stepDownEdge L hLq r hr c)).1)
        (vertLaw L hLq f₁ r (by omega) (edgeOrient _ (stepDownEdge L hLq r hr c)).2)
      have hnn1 := D.spread_nonneg (vertLaw L hLq f₁ r (by omega) (edgeOrient _ (stepDownEdge L hLq r hr c)).1)
      have hnn2 := D.spread_nonneg (vertLaw L hLq f₁ r (by omega) (edgeOrient _ (stepDownEdge L hLq r hr c)).2)
      have hsp2 : D.spread (vertLaw L hLq f₁ r (by omega) (stepDownVert L hLq r hr
          (layerChild L hL (lvlIdx L (r + 1)) e ⟨1, by omega⟩ (segPerm L hL (lvlIdx L (r + 1)) e ⟨0, by omega⟩ b x)))) ≤
          2 * aConst * s := by
        change D.spread ((vertLaw L hLq f₁ r (by omega) (edgeOrient _ (stepDownEdge L hLq r hr c)).1).mid
          (vertLaw L hLq f₁ r (by omega) (edgeOrient _ (stepDownEdge L hLq r hr c)).2)) < aConst * s at hlt
        rw [hor.1, hor.2] at hmid_ge hlt
        rw [hor.1] at hnn1; rw [hor.2] at hnn2
        rcases Sym2.eq_iff.mp hc_eq with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [h2] at hmid_ge hlt; linarith
        · rw [h1] at hmid_ge hlt; linarith
      exact mem_filter.mpr ⟨mem_univ _, mem_filter.mpr ⟨mem_univ _, hsp2⟩⟩
    have hcard_le : (univ.filter fun bx : Fin dConst × Fin (2 ^ L) =>
          (false, segPerm L hL (lvlIdx L (r + 1)) e ⟨0, by omega⟩ bx.1 bx.2) ∈ S0).card ≤ dConst * S0.card := by
      have hfib : (univ.filter fun bx : Fin dConst × Fin (2 ^ L) =>
            (false, segPerm L hL (lvlIdx L (r + 1)) e ⟨0, by omega⟩ bx.1 bx.2) ∈ S0).card =
          ∑ b : Fin dConst, (univ.filter fun x : Fin (2 ^ L) =>
            (false, segPerm L hL (lvlIdx L (r + 1)) e ⟨0, by omega⟩ b x) ∈ S0).card := by
        rw [card_eq_sum_ones, Finset.sum_filter, Fintype.sum_prod_type]
        apply sum_congr rfl; intro b _; rw [card_eq_sum_ones, Finset.sum_filter]
      rw [hfib]
      calc ∑ b : Fin dConst, (univ.filter fun x : Fin (2 ^ L) =>
              (false, segPerm L hL (lvlIdx L (r + 1)) e ⟨0, by omega⟩ b x) ∈ S0).card
          ≤ ∑ _b : Fin dConst, S0.card := sum_le_sum fun b _ => by
              apply Finset.card_le_card_of_injOn (fun x => (false, segPerm L hL (lvlIdx L (r + 1)) e ⟨0, by omega⟩ b x))
              · intro x hx; exact (mem_filter.mp hx).2
              · intro x₁ _ x₂ _ heq; exact (segPerm _ _ _ _ _ _).injective (Prod.mk.inj heq).2
        _ = dConst * S0.card := by simp
    apply uniform_bundle_prob_le L _ ((dConst : ℝ) * pExp ⟨1, by omega⟩)
    have hR : ((univ.filter fun bx : Fin dConst × Fin (2 ^ L) =>
          D.spread (edgeMidLaw L hLq f₁ r (by omega)
            (stepDownEdge L hLq r hr (childEdge L hL (lvlIdx L (r + 1)) e (⟨0, by omega⟩, bx.1, bx.2)))) < aConst * s).card : ℝ) ≤
        (dConst : ℝ) * (S0.card : ℝ) := by exact_mod_cast (card_le_card hsub).trans hcard_le
    have hS0_le : (S0.card : ℝ) ≤ (dConst : ℝ) * (2 ^ L : ℝ) * pExp ⟨1, by omega⟩ := h0
    calc _ ≤ (dConst : ℝ) * (S0.card : ℝ) := hR
      _ ≤ (dConst : ℝ) * ((dConst : ℝ) * (2 ^ L : ℝ) * pExp ⟨1, by omega⟩) := mul_le_mul_of_nonneg_left hS0_le hd_pos.le
      _ = (dConst : ℝ) * (2 ^ L : ℝ) * ((dConst : ℝ) * pExp ⟨1, by omega⟩) := by ring
  · have hq := (lem_propagate_edge_int L hLq f₁ r hr e ⟨qConst - 3, by omega⟩ hcheap hdiff).1
    have hseg_eq : (⟨qConst - 3 + 1, by omega⟩ : Fin qConst) = ⟨qConst - 2, by omega⟩ := Fin.ext (by dsimp only; omega)
    let Sq : Finset (Bool × Fin (2 ^ L)) := univ.filter fun v =>
      D.spread (vertLaw L hLq f₁ r (by omega) (stepDownVert L hLq r hr
        (layerChild L hL (lvlIdx L (r + 1)) e
          (if v.1 then ⟨qConst - 3 + 2, by omega⟩ else ⟨qConst - 3 + 1, by omega⟩) v.2))) ≤ 2 * aConst * s
    have hidx : (⟨qConst - 3 + 2, by omega⟩ : Fin (qConst + 1)) = ⟨qConst - 1, by omega⟩ :=
      Fin.ext (by dsimp only; omega)
    have hsub : (univ.filter fun bx : Fin dConst × Fin (2 ^ L) =>
          D.spread (edgeMidLaw L hLq f₁ r (by omega)
            (stepDownEdge L hLq r hr (childEdge L hL (lvlIdx L (r + 1)) e (⟨qConst - 1, by omega⟩, bx.1, bx.2)))) < aConst * s) ⊆
        (univ.filter fun bx : Fin dConst × Fin (2 ^ L) => (true, bx.2) ∈ Sq) := by
      rintro ⟨b, x⟩ hbx
      have hlt : D.spread (edgeMidLaw L hLq f₁ r (by omega)
          (stepDownEdge L hLq r hr (childEdge L hL (lvlIdx L (r + 1)) e (⟨qConst - 1, by omega⟩, b, x)))) < aConst * s :=
        (mem_filter.mp hbx).2
      let c := childEdge L hL (lvlIdx L (r + 1)) e (⟨qConst - 1, by omega⟩, b, x)
      have hc_eq := edgeOrient_eq (towerLevel L hL (lvlIdx L (r + 1) + 1)).G c
      have hor := stepDown_orient L hLq r hr c
      have hmid_ge := D.spread_mid_ge (vertLaw L hLq f₁ r (by omega) (edgeOrient _ (stepDownEdge L hLq r hr c)).1)
        (vertLaw L hLq f₁ r (by omega) (edgeOrient _ (stepDownEdge L hLq r hr c)).2)
      have hnn1 := D.spread_nonneg (vertLaw L hLq f₁ r (by omega) (edgeOrient _ (stepDownEdge L hLq r hr c)).1)
      have hnn2 := D.spread_nonneg (vertLaw L hLq f₁ r (by omega) (edgeOrient _ (stepDownEdge L hLq r hr c)).2)
      have hsp1 : D.spread (vertLaw L hLq f₁ r (by omega) (stepDownVert L hLq r hr
          (layerChild L hL (lvlIdx L (r + 1)) e ⟨qConst - 1, by omega⟩ x))) ≤ 2 * aConst * s := by
        change D.spread ((vertLaw L hLq f₁ r (by omega) (edgeOrient _ (stepDownEdge L hLq r hr c)).1).mid
          (vertLaw L hLq f₁ r (by omega) (edgeOrient _ (stepDownEdge L hLq r hr c)).2)) < aConst * s at hlt
        rw [hor.1, hor.2] at hmid_ge hlt
        rw [hor.1] at hnn1; rw [hor.2] at hnn2
        rcases Sym2.eq_iff.mp hc_eq with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [h1] at hmid_ge hlt; linarith
        · rw [h2] at hmid_ge hlt; linarith
      refine mem_filter.mpr ⟨mem_univ _, mem_filter.mpr ⟨mem_univ _, ?_⟩⟩
      simpa only [ite_true, hidx] using hsp1
    have hcard_le : (univ.filter fun bx : Fin dConst × Fin (2 ^ L) => (true, bx.2) ∈ Sq).card ≤ dConst * Sq.card := by
      have hfib : (univ.filter fun bx : Fin dConst × Fin (2 ^ L) => (true, bx.2) ∈ Sq).card =
          ∑ _b : Fin dConst, (univ.filter fun x : Fin (2 ^ L) => (true, x) ∈ Sq).card := by
        rw [card_eq_sum_ones, Finset.sum_filter, Fintype.sum_prod_type]
        apply sum_congr rfl; intro b _; rw [card_eq_sum_ones, Finset.sum_filter]
      rw [hfib, sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
      apply Nat.mul_le_mul_left dConst
      apply Finset.card_le_card_of_injOn (fun x => (true, x))
      · intro x hx; exact (mem_filter.mp hx).2
      · intro x₁ _ x₂ _ heq; exact (Prod.mk.inj heq).2
    apply uniform_bundle_prob_le L _ ((dConst : ℝ) * pExp ⟨qConst - 2, by omega⟩)
    have hR : ((univ.filter fun bx : Fin dConst × Fin (2 ^ L) =>
          D.spread (edgeMidLaw L hLq f₁ r (by omega)
            (stepDownEdge L hLq r hr (childEdge L hL (lvlIdx L (r + 1)) e (⟨qConst - 1, by omega⟩, bx.1, bx.2)))) < aConst * s).card : ℝ) ≤
        (dConst : ℝ) * (Sq.card : ℝ) := by exact_mod_cast (card_le_card hsub).trans hcard_le
    have hSq_le : (Sq.card : ℝ) ≤ (dConst : ℝ) * (2 ^ L : ℝ) * pExp ⟨qConst - 2, by omega⟩ := by
      simpa only [pExp, hseg_eq] using hq
    calc _ ≤ (dConst : ℝ) * (Sq.card : ℝ) := hR
      _ ≤ (dConst : ℝ) * ((dConst : ℝ) * (2 ^ L : ℝ) * pExp ⟨qConst - 2, by omega⟩) :=
            mul_le_mul_of_nonneg_left hSq_le hd_pos.le
      _ = (dConst : ℝ) * (2 ^ L : ℝ) * ((dConst : ℝ) * pExp ⟨qConst - 2, by omega⟩) := by ring

/-- **Lemma 8.3 (`lem:propagate`, Eq. `(eq:stop)` — ordinary parent edge)**:
At any cheap diffuse edge `e` at height `r + 1`,
`Pr(child not diffuse | e) ≤ 6 d * Pr(child expensive | e)`. -/
theorem lem_propagate_edge
    (f₁ : (towerLevel L (hL_of_q hLq) (heightOfL L - 1)).V →
      (towerLevel L (hL_of_q hLq) (heightOfL L)).V)
    (r : ℕ) (hr : r + 1 ≤ heightOfL L - 1)
    (e : (towerLevel L (hL_of_q hLq) (lvlIdx L (r + 1))).G.edgeSet) :
    let hL : 5000 ≤ L := hL_of_q hLq
    let G0 := towerLevel L hL (heightOfL L)
    let D := simpleGraphDist G0.G G0.conn
    have : Nonempty G0.V := G0.conn.nonempty
    edgeMetricVal L hLq D f₁ (r + 1) hr e ≤ BstarConst →
    aConst * scaleOf L (r + 2) ≤ D.spread (edgeMidLaw L hLq f₁ (r + 1) hr e) →
    (Law.uniform (ChildTag L)).prob (fun tag =>
        D.spread (edgeMidLaw L hLq f₁ r (by omega)
          (stepDownEdge L hLq r hr (childEdge L hL (lvlIdx L (r + 1)) e tag))) < aConst * scaleOf L (r + 1)) ≤
      6 * (dConst : ℝ) * (Law.uniform (ChildTag L)).prob (fun tag =>
        BstarConst < edgeMetricVal L hLq D f₁ r (by omega)
          (stepDownEdge L hLq r hr (childEdge L hL (lvlIdx L (r + 1)) e tag))) := by
  intro hL G0 D _ hcheap hdiff
  have hq4 := qConst_ge_four
  let pBad (seg : Fin qConst) : ℝ :=
    (Law.uniform (Fin dConst × Fin (2 ^ L))).prob fun bx =>
      D.spread (edgeMidLaw L hLq f₁ r (by omega)
        (stepDownEdge L hLq r hr (childEdge L hL (lvlIdx L (r + 1)) e (seg, bx.1, bx.2)))) < aConst * scaleOf L (r + 1)
  let pExp (seg : Fin qConst) : ℝ :=
    (Law.uniform (Fin dConst × Fin (2 ^ L))).prob fun bx =>
      BstarConst < edgeMetricVal L hLq D f₁ r (by omega)
        (stepDownEdge L hLq r hr (childEdge L hL (lvlIdx L (r + 1)) e (seg, bx.1, bx.2)))
  let segOf (j : Fin (qConst - 2)) : Fin qConst := ⟨j.1 + 1, by omega⟩
  have hends := lem_propagate_edge_ends L hLq f₁ r hr e hcheap hdiff
  have hend0 : pBad ⟨0, by omega⟩ ≤ (dConst : ℝ) * pExp ⟨1, by omega⟩ := hends.1
  have hendq : pBad ⟨qConst - 1, by omega⟩ ≤ (dConst : ℝ) * pExp ⟨qConst - 2, by omega⟩ := hends.2
  have hint : ∀ j : Fin (qConst - 2), pBad (segOf j) ≤ (dConst : ℝ) * pExp (segOf j) :=
    fun j => (lem_propagate_edge_int L hLq f₁ r hr e j hcheap hdiff).2
  rw [uniform_childTag_prob, uniform_childTag_prob, mul_div_assoc']
  apply div_le_div_of_nonneg_right _ (by positivity)
  change ∑ seg : Fin qConst, pBad seg ≤ 6 * (dConst : ℝ) * ∑ seg : Fin qConst, pExp seg
  have hinj : Function.Injective segOf := fun a b hab => Fin.ext (by
    have := congrArg Fin.val hab; dsimp [segOf] at this; omega)
  have hsum_all_bad : ∑ seg : Fin qConst, pBad seg ≤
      pBad ⟨0, by omega⟩ + pBad ⟨qConst - 1, by omega⟩ + ∑ j : Fin (qConst - 2), pBad (segOf j) := by
    let s0 : Fin qConst := ⟨0, by omega⟩
    let sq : Fin qConst := ⟨qConst - 1, by omega⟩
    have hs0q : s0 ≠ sq := fun h => by have := congrArg Fin.val h; dsimp [s0, sq] at this; omega
    have hsplit : (univ : Finset (Fin qConst)) = insert s0 (insert sq (univ.image segOf)) := by
      ext seg; simp only [mem_univ, mem_insert, mem_image, true_and, true_iff]
      by_cases h0 : seg.1 = 0
      · left; exact Fin.ext h0
      · by_cases hq1 : seg.1 = qConst - 1
        · right; left; exact Fin.ext hq1
        · right; right; exact ⟨⟨seg.1 - 1, by omega⟩, Fin.ext (by dsimp [segOf]; omega)⟩
    have hs0_not : s0 ∉ insert sq (univ.image segOf) := by
      simp only [mem_insert, mem_image, mem_univ, true_and, not_or, not_exists]
      refine ⟨hs0q, fun j h => ?_⟩
      have := congrArg Fin.val h; dsimp [s0, segOf] at this; omega
    have hsq_not : sq ∉ univ.image segOf := by
      simp only [mem_image, mem_univ, true_and, not_exists]
      intro j h; have := congrArg Fin.val h; dsimp [sq, segOf] at this; omega
    rw [hsplit, sum_insert hs0_not, sum_insert hsq_not, sum_image (fun a _ b _ h => hinj h)]
    linarith
  have hsum_int_exp : ∑ j : Fin (qConst - 2), pExp (segOf j) ≤ ∑ seg : Fin qConst, pExp seg := by
    rw [← sum_image (fun a _ b _ h => hinj h)]
    exact Finset.sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ =>
      (Law.uniform (Fin dConst × Fin (2 ^ L))).prob_nonneg _
  have hsingle0 : pExp ⟨1, by omega⟩ ≤ ∑ seg : Fin qConst, pExp seg :=
    single_le_sum (f := pExp) (fun _ _ => (Law.uniform (Fin dConst × Fin (2 ^ L))).prob_nonneg _)
      (mem_univ (⟨1, by omega⟩ : Fin qConst))
  have hsingleq : pExp ⟨qConst - 2, by omega⟩ ≤ ∑ seg : Fin qConst, pExp seg :=
    single_le_sum (f := pExp) (fun _ _ => (Law.uniform (Fin dConst × Fin (2 ^ L))).prob_nonneg _)
      (mem_univ (⟨qConst - 2, by omega⟩ : Fin qConst))
  have hsum_int_bad : ∑ j : Fin (qConst - 2), pBad (segOf j) ≤
      (dConst : ℝ) * ∑ j : Fin (qConst - 2), pExp (segOf j) := by
    rw [mul_sum]; exact sum_le_sum fun j _ => hint j
  have hp_nn : 0 ≤ ∑ seg : Fin qConst, pExp seg :=
    sum_nonneg fun _ _ => (Law.uniform (Fin dConst × Fin (2 ^ L))).prob_nonneg _
  have hd_nn : (0 : ℝ) ≤ (dConst : ℝ) := by positivity
  nlinarith

/-- **Lemma 8.3 (`lem:propagate`, Eq. `(eq:stop)` — formal root `G_t`)**:
If the formal root is cheap (`A_* ≤ B_*`) and diffuse (`a q s_t ≤ spread(ν_*)`), then
`Pr(top child not diffuse) ≤ 6 d * Pr(top child expensive)`. -/
theorem lem_propagate_root
    (f₁ : (towerLevel L (hL_of_q hLq) (heightOfL L - 1)).V →
      (towerLevel L (hL_of_q hLq) (heightOfL L)).V) :
    let hL : 5000 ≤ L := hL_of_q hLq
    let t := heightOfL L
    let G0 := towerLevel L hL t
    let D := simpleGraphDist G0.G G0.conn
    have : Nonempty G0.V := G0.conn.nonempty
    let e0 : (towerLevel L hL 0).G.edgeSet ≃ (towerLevel L hL (lvlIdx L (t - 1))).G.edgeSet :=
      Equiv.cast (congrArg (fun j => ((towerLevel L hL j).G.edgeSet : Type)) (by unfold lvlIdx; omega))
    let νstar : Law G0.V := (cornerLaw L hL (t - 1)).map f₁
    let Astar : ℝ := (edgeLaw L hL 0).avg fun e => edgeMetricVal L hLq D f₁ (t - 1) le_rfl (e0 e)
    Astar ≤ BstarConst →
    aConst * (qConst : ℝ) * scaleOf L t ≤ D.spread νstar →
    (Law.uniform (Fin dConst × Fin (2 ^ L))).prob (fun bx =>
        D.spread (edgeMidLaw L hLq f₁ (t - 1) le_rfl (e0 (topEdge L hL bx.1 bx.2))) < aConst * scaleOf L t) ≤
      6 * (dConst : ℝ) * (Law.uniform (Fin dConst × Fin (2 ^ L))).prob (fun bx =>
        BstarConst < edgeMetricVal L hLq D f₁ (t - 1) le_rfl (e0 (topEdge L hL bx.1 bx.2))) := by
  intro hL t G0 D _ e0 νstar Astar hcheap hdiff
  have : Nonempty G0.V := G0.conn.nonempty
  have ht2 := two_le_heightOfL hLq
  have ht0 : lvlIdx L (t - 1) = 0 := by unfold lvlIdx; omega
  let v0 : (towerLevel L hL 0).V ≃ (towerLevel L hL (lvlIdx L (t - 1))).V :=
    Equiv.cast (congrArg (fun j => (towerLevel L hL j).V) ht0.symm)
  let ν : Bool × Fin (2 ^ L) → Law G0.V := fun v =>
    vertLaw L hLq f₁ (t - 1) le_rfl (v0 (topFromProd L hL v))
  let m : Fin dConst → Equiv.Perm (Fin (2 ^ L)) := (exists_topLevel L hL).some.w
  let A : Fin dConst × Fin (2 ^ L) → ℝ := fun bx =>
    edgeMetricVal L hLq D f₁ (t - 1) le_rfl (e0 (topEdge L hL bx.1 bx.2))
  have he0_orient : ∀ e : (towerLevel L hL 0).G.edgeSet,
      (edgeOrient _ (e0 e)).1 = v0 (edgeOrient _ e).1 ∧ (edgeOrient _ (e0 e)).2 = v0 (edgeOrient _ e).2 :=
    cast_edgeOrient_eq L hLq 0 (lvlIdx L (t - 1)) ht0.symm
  have hmid_eq : ∀ bx : Fin dConst × Fin (2 ^ L),
      (ν (false, bx.2)).mid (ν (true, m bx.1 bx.2)) =
        edgeMidLaw L hLq f₁ (t - 1) le_rfl (e0 (topEdge L hL bx.1 bx.2)) := by
    rintro ⟨b, x⟩
    have hc_eq := edgeOrient_eq (towerLevel L hL 0).G (topEdge L hL b x)
    have hor := he0_orient (topEdge L hL b x)
    unfold edgeMidLaw; rw [hor.1, hor.2]
    rcases Sym2.eq_iff.mp hc_eq with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1, h2]
    · rw [h1, h2]; exact Law.mid_comm _ _
  have hνbar_eq : (Law.uniform (Bool × Fin (2 ^ L))).bind ν = νstar := by
    have hcb := cornerLaw_bind_vertLaw L hLq f₁ (t - 1) le_rfl
    have hlaw_ext : ∀ (p q : Law G0.V), (∀ φ, p.avg φ = q.avg φ) → p = q := by
      intro p q hall; rcases p with ⟨pw, _, _⟩; rcases q with ⟨qw, _, _⟩
      simp only [Law.mk.injEq]; funext y; simpa [Law.avg] using hall (fun z => if z = y then 1 else 0)
    dsimp only [νstar]; rw [← hcb]
    have hcast_bind : ∀ (a b : ℕ) (hab : a = b) (φ : (towerLevel L hL b).V → Law G0.V),
        (cornerLaw L hL b).bind φ =
          (cornerLaw L hL a).bind (fun u => φ (Equiv.cast (congrArg (fun j => (towerLevel L hL j).V) hab) u)) := by
      intro a b hab φ; subst hab; rfl
    have hbind0 := hcast_bind 0 (lvlIdx L (t - 1)) ht0.symm (vertLaw L hLq f₁ (t - 1) le_rfl)
    rw [hbind0]
    apply hlaw_ext; intro φ
    simp only [Law.bind_avg, cornerLaw, Law.uniform_avg, ν]
    have hcard : Fintype.card (Bool × Fin (2 ^ L)) = Fintype.card (towerLevel L hL 0).V :=
      Fintype.card_congr (topFromProd L hL)
    rw [hcard]
    congr 1
    exact Equiv.sum_comp (topFromProd L hL) (fun u => (vertLaw L hLq f₁ (t - 1) le_rfl (v0 u)).avg φ)
  have hm_exp : ∀ X Y : Finset (Fin (2 ^ L)), X.card + Y.card ≤ 2 ^ L →
      X.card + Y.card ≤
        ∑ b : Fin dConst, ∑ x : Fin (2 ^ L), if (x ∈ X ↔ m b x ∈ Y) then (0 : ℕ) else 1 := fun X Y hXY => by
    have h := (exists_topLevel L hL).some.bundle_exp X Y hXY
    unfold BaseGraph.cutSize at h
    exact h.trans_eq (sum_congr rfl fun b _ => sum_congr rfl fun x _ => by
      by_cases hc : x ∈ X ↔ m b x ∈ Y <;> simp [hc, m])
  have hW_bx : ∀ bx, W D (ν (false, bx.2)) (ν (true, m bx.1 bx.2)) ≤ scaleOf L t * A bx := by
    rintro ⟨b, x⟩
    have hc_eq := edgeOrient_eq (towerLevel L hL 0).G (topEdge L hL b x)
    have hor := he0_orient (topEdge L hL b x)
    have htr := eq_transport L hLq D f₁ (t - 1) le_rfl (e0 (topEdge L hL b x))
    rw [hor.1, hor.2, show (t - 1) + 1 = t by omega] at htr
    rcases Sym2.eq_iff.mp hc_eq with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1, h2] at htr; exact htr
    · rw [h1, h2, W_symm] at htr; exact htr
  have hdic_bx : ∀ bx, A bx ≤ BstarConst →
      D.spread ((ν (false, bx.2)).mid (ν (true, m bx.1 bx.2))) < aConst * scaleOf L t ∨
      4 * aConst * scaleOf L t < D.spread ((ν (false, bx.2)).mid (ν (true, m bx.1 bx.2))) := fun bx hch => by
    rw [hmid_eq bx]
    have h := lem_dichotomy L hLq f₁ (t - 1) le_rfl (e0 (topEdge L hL bx.1 bx.2)) hch
    rwa [show (t - 1) + 1 = t by omega] at h
  have hA_mean : (Law.uniform (Fin dConst × Fin (2 ^ L))).avg A ≤ (qConst : ℝ) * BstarConst := by
    have hAeq : (Law.uniform (Fin dConst × Fin (2 ^ L))).avg A = Astar := by
      simp [Astar, edgeLaw, A]
    rw [hAeq]
    have hq1 : (1 : ℝ) ≤ (qConst : ℝ) := by have := qConst_ge_four; exact_mod_cast (by omega : 1 ≤ qConst)
    have hB0 : 0 ≤ BstarConst := BstarConst_pos.le
    nlinarith
  have hsp_bar : ((MConst : ℝ) + 1) * scaleOf L t < D.spread ((Law.uniform (Bool × Fin (2 ^ L))).bind ν) := by
    rw [hνbar_eq]
    have hst_pos : 0 < scaleOf L t := by
      unfold scaleOf
      have hq : 0 < qConst := by have := qConst_ge_four; omega
      have hLp : 0 < L := by omega
      positivity
    have hcoef : ((MConst : ℝ) + 1) < aConst * (qConst : ℝ) := by
      unfold aConst; rw [MConst_eq, aInvConst_eq, qConst_eq]; norm_num
    nlinarith
  have hcore := (bundle_propagate_core L hLq (t - 1) (by omega) (by omega)
    m hm_exp ν A (by rwa [show (t - 1) + 1 = t by omega])
    (by rwa [show (t - 1) + 1 = t by omega]) hA_mean
    (by rwa [show (t - 1) + 1 = t by omega])).2
  rw [show (t - 1) + 1 = t by omega] at hcore
  simp only [hmid_eq] at hcore
  have hnn : 0 ≤ (Law.uniform (Fin dConst × Fin (2 ^ L))).prob (fun bx => BstarConst < A bx) :=
    (Law.uniform _).prob_nonneg _
  have hd_nn : (0 : ℝ) ≤ (dConst : ℝ) := by positivity
  dsimp only [A] at hcore hnn
  nlinarith

end DichotomyAndPropagation

/-! #### Part 5: Stopped Descent, Root Spread Forcing (`eq:integral`), and Proposition 5.1 (`prop:sparse`) -/

section StoppedDescentAndPropSparse

/-- **Stopped-descent induction**: for any height `r ≤ t - 1` and any cheap diffuse edge `e`
at height `r`, `1 ≤ (6 d + 1) * (A_e / B_*)`. -/
theorem stopped_descent_edge (L : ℕ) (hLq : qConst ≤ L)
    (f₁ : (towerLevel L (hL_of_q hLq) (heightOfL L - 1)).V →
      (towerLevel L (hL_of_q hLq) (heightOfL L)).V) :
    let hL : 5000 ≤ L := hL_of_q hLq
    let G0 := towerLevel L hL (heightOfL L)
    let D := simpleGraphDist G0.G G0.conn
    have : Nonempty G0.V := G0.conn.nonempty
    ∀ (r : ℕ) (hr : r ≤ heightOfL L - 1)
      (e : (towerLevel L hL (lvlIdx L r)).G.edgeSet),
      edgeMetricVal L hLq D f₁ r hr e ≤ BstarConst →
      aConst * scaleOf L (r + 1) ≤ D.spread (edgeMidLaw L hLq f₁ r hr e) →
      1 ≤ (6 * (dConst : ℝ) + 1) * (edgeMetricVal L hLq D f₁ r hr e / BstarConst) := by
  intro hL G0 D _ r
  have : Nonempty G0.V := G0.conn.nonempty
  have hB_pos : 0 < BstarConst := BstarConst_pos
  have hLpos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (by omega : 0 < L)
  induction r with
  | zero =>
    intro hr e hcheap hdiff
    -- Bottom edge `e` in `G_1`: `spread(ν_e) ≤ D(f₁ u, f₁ v) / 2 = L A_e / 2 ≤ L B_* / 2 < a L`, contradiction!
    exfalso
    let u := (edgeOrient _ e).1
    let v := (edgeOrient _ e).2
    have hsp_le : D.spread (edgeMidLaw L hLq f₁ 0 hr e) ≤ D.D (f₁ u) (f₁ v) / 2 := by
      calc D.spread (edgeMidLaw L hLq f₁ 0 hr e)
          ≤ (edgeMidLaw L hLq f₁ 0 hr e).avg (fun x => D.D x (f₁ u)) := D.spread_le _ (f₁ u)
        _ = (D.D (f₁ u) (f₁ u) + D.D (f₁ v) (f₁ u)) / 2 := by
              simp [edgeMidLaw, vertLaw, u, v]
        _ = D.D (f₁ u) (f₁ v) / 2 := by rw [D.refl, D.symm, zero_add]
    have hA_eq : edgeMetricVal L hLq D f₁ 0 hr e = D.D (f₁ u) (f₁ v) / (L : ℝ) := rfl
    have hscale : scaleOf L 1 = (L : ℝ) := by unfold scaleOf; simp
    have hB_lt : BstarConst / 2 < aConst := by
      unfold BstarConst aConst; rw [KConst_eq, aInvConst_eq, qConst_eq]; unfold dConst; norm_num
    have hD_le : D.D (f₁ u) (f₁ v) ≤ (L : ℝ) * BstarConst := by
      have := (div_le_iff₀ hLpos).mp (hA_eq ▸ hcheap); linarith
    rw [hscale] at hdiff
    nlinarith
  | succ r ih =>
    intro hr e hcheap hdiff
    let childOf (tag : ChildTag L) :=
      stepDownEdge L hLq r hr (childEdge L hL (lvlIdx L (r + 1)) e tag)
    -- Pointwise bound on every child `tag : ChildTag L`:
    have hpw : ∀ tag : ChildTag L,
        1 ≤ bit (D.spread (edgeMidLaw L hLq f₁ r (by omega) (childOf tag)) < aConst * scaleOf L (r + 1)) +
            bit (BstarConst < edgeMetricVal L hLq D f₁ r (by omega) (childOf tag)) +
            (6 * (dConst : ℝ) + 1) * ((edgeMetricVal L hLq D f₁ r (by omega) (childOf tag) / BstarConst) *
              bit (edgeMetricVal L hLq D f₁ r (by omega) (childOf tag) ≤ BstarConst ∧
                aConst * scaleOf L (r + 1) ≤ D.spread (edgeMidLaw L hLq f₁ r (by omega) (childOf tag)))) := by
      intro tag
      have hAnn : 0 ≤ edgeMetricVal L hLq D f₁ r (by omega) (childOf tag) :=
        edgeMetricVal_nonneg L hLq D f₁ r (by omega) _
      have hterm3_nn : 0 ≤ (6 * (dConst : ℝ) + 1) *
          ((edgeMetricVal L hLq D f₁ r (by omega) (childOf tag) / BstarConst) *
          bit (edgeMetricVal L hLq D f₁ r (by omega) (childOf tag) ≤ BstarConst ∧
            aConst * scaleOf L (r + 1) ≤ D.spread (edgeMidLaw L hLq f₁ r (by omega) (childOf tag)))) := by
        have := bit_nonneg (edgeMetricVal L hLq D f₁ r (by omega) (childOf tag) ≤ BstarConst ∧
          aConst * scaleOf L (r + 1) ≤ D.spread (edgeMidLaw L hLq f₁ r (by omega) (childOf tag)))
        positivity
      by_cases hexp : BstarConst < edgeMetricVal L hLq D f₁ r (by omega) (childOf tag)
      · have hb1 : bit (BstarConst < edgeMetricVal L hLq D f₁ r (by omega) (childOf tag)) = 1 := by
          simp [bit, hexp]
        rw [hb1]; linarith [bit_nonneg (D.spread (edgeMidLaw L hLq f₁ r (by omega) (childOf tag)) < aConst * scaleOf L (r + 1))]
      · push Not at hexp
        by_cases hnd : D.spread (edgeMidLaw L hLq f₁ r (by omega) (childOf tag)) < aConst * scaleOf L (r + 1)
        · have hb1 : bit (D.spread (edgeMidLaw L hLq f₁ r (by omega) (childOf tag)) < aConst * scaleOf L (r + 1)) = 1 := by
            simp [bit, hnd]
          rw [hb1]; linarith [bit_nonneg (BstarConst < edgeMetricVal L hLq D f₁ r (by omega) (childOf tag))]
        · push Not at hnd
          have hih := ih (by omega) (childOf tag) hexp hnd
          have hb1 : bit (edgeMetricVal L hLq D f₁ r (by omega) (childOf tag) ≤ BstarConst ∧
              aConst * scaleOf L (r + 1) ≤ D.spread (edgeMidLaw L hLq f₁ r (by omega) (childOf tag))) = 1 := by
            simp [bit, hexp, hnd]
          rw [hb1, mul_one]
          linarith [bit_nonneg (D.spread (edgeMidLaw L hLq f₁ r (by omega) (childOf tag)) < aConst * scaleOf L (r + 1)),
            bit_nonneg (BstarConst < edgeMetricVal L hLq D f₁ r (by omega) (childOf tag))]
    have havg := (Law.uniform (ChildTag L)).mono hpw
    rw [Law.const, Law.add, Law.add, Law.mul] at havg
    have hprop := lem_propagate_edge L hLq f₁ r hr e hcheap hdiff
    -- Combine `6 d * prob(exp) + prob(exp) + (6 d + 1) * avg(A/B * 1_{cheap&diff}) ≤ (6 d + 1) * avg(A/B)`!
    have hcharge : ∀ tag : ChildTag L,
        bit (BstarConst < edgeMetricVal L hLq D f₁ r (by omega) (childOf tag)) +
        (edgeMetricVal L hLq D f₁ r (by omega) (childOf tag) / BstarConst) *
          bit (edgeMetricVal L hLq D f₁ r (by omega) (childOf tag) ≤ BstarConst ∧
            aConst * scaleOf L (r + 1) ≤ D.spread (edgeMidLaw L hLq f₁ r (by omega) (childOf tag))) ≤
        edgeMetricVal L hLq D f₁ r (by omega) (childOf tag) / BstarConst := by
      intro tag
      have hAnn : 0 ≤ edgeMetricVal L hLq D f₁ r (by omega) (childOf tag) :=
        edgeMetricVal_nonneg L hLq D f₁ r (by omega) _
      by_cases hexp : BstarConst < edgeMetricVal L hLq D f₁ r (by omega) (childOf tag)
      · have hb1 : bit (BstarConst < edgeMetricVal L hLq D f₁ r (by omega) (childOf tag)) = 1 := by
          simp [bit, hexp]
        have hb0 : bit (edgeMetricVal L hLq D f₁ r (by omega) (childOf tag) ≤ BstarConst ∧
            aConst * scaleOf L (r + 1) ≤ D.spread (edgeMidLaw L hLq f₁ r (by omega) (childOf tag))) = 0 := by
          have hnot : ¬ (edgeMetricVal L hLq D f₁ r (by omega) (childOf tag) ≤ BstarConst ∧
              aConst * scaleOf L (r + 1) ≤ D.spread (edgeMidLaw L hLq f₁ r (by omega) (childOf tag))) :=
            fun hc => by linarith [hc.1]
          simp [bit, hnot]
        rw [hb1, hb0, mul_zero, add_zero, one_le_div hB_pos]; exact hexp.le
      · have hb0 : bit (BstarConst < edgeMetricVal L hLq D f₁ r (by omega) (childOf tag)) = 0 := by
          simp [bit, hexp]
        rw [hb0, zero_add]
        have hle1 : bit (edgeMetricVal L hLq D f₁ r (by omega) (childOf tag) ≤ BstarConst ∧
            aConst * scaleOf L (r + 1) ≤ D.spread (edgeMidLaw L hLq f₁ r (by omega) (childOf tag))) ≤ 1 := bit_le_one _
        calc _ ≤ (edgeMetricVal L hLq D f₁ r (by omega) (childOf tag) / BstarConst) * 1 :=
              mul_le_mul_of_nonneg_left hle1 (div_nonneg hAnn hB_pos.le)
          _ = _ := mul_one _
    have hch_avg := (Law.uniform (ChildTag L)).mono hcharge
    rw [Law.add, Law.div] at hch_avg
    have hA_rec : (Law.uniform (ChildTag L)).avg (fun tag => edgeMetricVal L hLq D f₁ r (by omega) (childOf tag)) =
        edgeMetricVal L hLq D f₁ (r + 1) hr e := rfl
    rw [hA_rec] at hch_avg
    have h6d : 0 ≤ 6 * (dConst : ℝ) + 1 := by positivity
    have hmul_ch := mul_le_mul_of_nonneg_left hch_avg h6d
    change 1 ≤ (Law.uniform (ChildTag L)).prob (fun tag =>
        D.spread (edgeMidLaw L hLq f₁ r (by omega) (childOf tag)) < aConst * scaleOf L (r + 1)) +
      (Law.uniform (ChildTag L)).prob (fun tag => BstarConst < edgeMetricVal L hLq D f₁ r (by omega) (childOf tag)) +
      (6 * (dConst : ℝ) + 1) * (Law.uniform (ChildTag L)).avg (fun tag =>
        (edgeMetricVal L hLq D f₁ r (by omega) (childOf tag) / BstarConst) *
          bit (edgeMetricVal L hLq D f₁ r (by omega) (childOf tag) ≤ BstarConst ∧
            aConst * scaleOf L (r + 1) ≤ D.spread (edgeMidLaw L hLq f₁ r (by omega) (childOf tag)))) at havg
    change (Law.uniform (ChildTag L)).prob (fun tag => BstarConst < edgeMetricVal L hLq D f₁ r (by omega) (childOf tag)) +
      (Law.uniform (ChildTag L)).avg (fun tag =>
        (edgeMetricVal L hLq D f₁ r (by omega) (childOf tag) / BstarConst) *
          bit (edgeMetricVal L hLq D f₁ r (by omega) (childOf tag) ≤ BstarConst ∧
            aConst * scaleOf L (r + 1) ≤ D.spread (edgeMidLaw L hLq f₁ r (by omega) (childOf tag)))) ≤
      edgeMetricVal L hLq D f₁ (r + 1) hr e / BstarConst at hch_avg
    nlinarith

/-- **Root stopped-descent bound**: whenever the root law `ν_*` is diffuse (`a q s_t ≤ spread(ν_*)`),
`B_* / (48 d) ≤ A_*`. -/
theorem stopped_descent_root (L : ℕ) (hLq : qConst ≤ L)
    (f₁ : (towerLevel L (hL_of_q hLq) (heightOfL L - 1)).V →
      (towerLevel L (hL_of_q hLq) (heightOfL L)).V) :
    let hL : 5000 ≤ L := hL_of_q hLq
    let t := heightOfL L
    let G0 := towerLevel L hL t
    let D := simpleGraphDist G0.G G0.conn
    have : Nonempty G0.V := G0.conn.nonempty
    let νstar : Law G0.V := (cornerLaw L hL (t - 1)).map f₁
    let Astar : ℝ := (edgeLaw L hL (t - 1)).avg fun c =>
      D.D (f₁ (edgeOrient _ c).1) (f₁ (edgeOrient _ c).2) / (L : ℝ)
    aConst * (qConst : ℝ) * scaleOf L t ≤ D.spread νstar →
    BstarConst / (48 * (dConst : ℝ)) ≤ Astar := by
  intro hL t G0 D _ νstar Astar hdiff
  have : Nonempty G0.V := G0.conn.nonempty
  have ht2 := two_le_heightOfL hLq
  have hB_pos : 0 < BstarConst := BstarConst_pos
  have hd_pos : (0 : ℝ) < (dConst : ℝ) := by unfold dConst; positivity
  let e0 : (towerLevel L hL 0).G.edgeSet ≃ (towerLevel L hL (lvlIdx L (t - 1))).G.edgeSet :=
    Equiv.cast (congrArg (fun j => ((towerLevel L hL j).G.edgeSet : Type)) (by unfold lvlIdx; omega))
  have hAstar_eq : Astar = (edgeLaw L hL 0).avg fun e => edgeMetricVal L hLq D f₁ (t - 1) le_rfl (e0 e) := by
    have ht0 : lvlIdx L (t - 1) = 0 := by unfold lvlIdx; omega
    have htow := edgeLaw_avg_condEdgeVal L hLq
      (fun c => D.D (f₁ (edgeOrient _ c).1) (f₁ (edgeOrient _ c).2) / (L : ℝ)) (t - 1) le_rfl
    have hcast_avg : ∀ (a b : ℕ) (hab : a = b) (φ : (towerLevel L hL b).G.edgeSet → ℝ),
        (edgeLaw L hL b).avg φ =
          (edgeLaw L hL a).avg (fun e => φ (Equiv.cast (congrArg (fun j =>
            ((towerLevel L hL j).G.edgeSet : Type)) hab) e)) := by
      intro a b hab φ; subst hab; rfl
    dsimp only [Astar]
    rw [← htow]
    exact hcast_avg 0 (lvlIdx L (t - 1)) ht0.symm (edgeMetricVal L hLq D f₁ (t - 1) le_rfl)
  by_cases hcheap : Astar ≤ BstarConst
  · -- Apply the exact same 5-line stopping inequality at the formal root!
    let childOf (bx : Fin dConst × Fin (2 ^ L)) := e0 (topEdge L hL bx.1 bx.2)
    have hpw : ∀ bx : Fin dConst × Fin (2 ^ L),
        1 ≤ bit (D.spread (edgeMidLaw L hLq f₁ (t - 1) le_rfl (childOf bx)) < aConst * scaleOf L t) +
            bit (BstarConst < edgeMetricVal L hLq D f₁ (t - 1) le_rfl (childOf bx)) +
            (6 * (dConst : ℝ) + 1) * ((edgeMetricVal L hLq D f₁ (t - 1) le_rfl (childOf bx) / BstarConst) *
              bit (edgeMetricVal L hLq D f₁ (t - 1) le_rfl (childOf bx) ≤ BstarConst ∧
                aConst * scaleOf L t ≤ D.spread (edgeMidLaw L hLq f₁ (t - 1) le_rfl (childOf bx)))) := by
      intro bx
      have hAnn : 0 ≤ edgeMetricVal L hLq D f₁ (t - 1) le_rfl (childOf bx) :=
        edgeMetricVal_nonneg L hLq D f₁ (t - 1) le_rfl _
      have hterm3_nn : 0 ≤ (6 * (dConst : ℝ) + 1) *
          ((edgeMetricVal L hLq D f₁ (t - 1) le_rfl (childOf bx) / BstarConst) *
          bit (edgeMetricVal L hLq D f₁ (t - 1) le_rfl (childOf bx) ≤ BstarConst ∧
            aConst * scaleOf L t ≤ D.spread (edgeMidLaw L hLq f₁ (t - 1) le_rfl (childOf bx)))) := by
        have := bit_nonneg (edgeMetricVal L hLq D f₁ (t - 1) le_rfl (childOf bx) ≤ BstarConst ∧
          aConst * scaleOf L t ≤ D.spread (edgeMidLaw L hLq f₁ (t - 1) le_rfl (childOf bx)))
        positivity
      by_cases hexp : BstarConst < edgeMetricVal L hLq D f₁ (t - 1) le_rfl (childOf bx)
      · have hb1 : bit (BstarConst < edgeMetricVal L hLq D f₁ (t - 1) le_rfl (childOf bx)) = 1 := by
          simp [bit, hexp]
        rw [hb1]; linarith [bit_nonneg (D.spread (edgeMidLaw L hLq f₁ (t - 1) le_rfl (childOf bx)) < aConst * scaleOf L t)]
      · push Not at hexp
        by_cases hnd : D.spread (edgeMidLaw L hLq f₁ (t - 1) le_rfl (childOf bx)) < aConst * scaleOf L t
        · have hb1 : bit (D.spread (edgeMidLaw L hLq f₁ (t - 1) le_rfl (childOf bx)) < aConst * scaleOf L t) = 1 := by
            simp [bit, hnd]
          rw [hb1]; linarith [bit_nonneg (BstarConst < edgeMetricVal L hLq D f₁ (t - 1) le_rfl (childOf bx))]
        · push Not at hnd
          have hih := stopped_descent_edge L hLq f₁ (t - 1) le_rfl (childOf bx) hexp
            (by rwa [show (t - 1) + 1 = t by omega])
          have hb1 : bit (edgeMetricVal L hLq D f₁ (t - 1) le_rfl (childOf bx) ≤ BstarConst ∧
              aConst * scaleOf L t ≤ D.spread (edgeMidLaw L hLq f₁ (t - 1) le_rfl (childOf bx))) = 1 := by
            simp [bit, hexp, hnd]
          rw [hb1, mul_one]
          linarith [bit_nonneg (D.spread (edgeMidLaw L hLq f₁ (t - 1) le_rfl (childOf bx)) < aConst * scaleOf L t),
            bit_nonneg (BstarConst < edgeMetricVal L hLq D f₁ (t - 1) le_rfl (childOf bx))]
    have havg := (Law.uniform (Fin dConst × Fin (2 ^ L))).mono hpw
    rw [Law.const, Law.add, Law.add, Law.mul] at havg
    have hprop := lem_propagate_root L hLq f₁ (hAstar_eq ▸ hcheap) hdiff
    have hcharge : ∀ bx : Fin dConst × Fin (2 ^ L),
        bit (BstarConst < edgeMetricVal L hLq D f₁ (t - 1) le_rfl (childOf bx)) +
        (edgeMetricVal L hLq D f₁ (t - 1) le_rfl (childOf bx) / BstarConst) *
          bit (edgeMetricVal L hLq D f₁ (t - 1) le_rfl (childOf bx) ≤ BstarConst ∧
            aConst * scaleOf L t ≤ D.spread (edgeMidLaw L hLq f₁ (t - 1) le_rfl (childOf bx))) ≤
        edgeMetricVal L hLq D f₁ (t - 1) le_rfl (childOf bx) / BstarConst := by
      intro bx
      have hAnn : 0 ≤ edgeMetricVal L hLq D f₁ (t - 1) le_rfl (childOf bx) :=
        edgeMetricVal_nonneg L hLq D f₁ (t - 1) le_rfl _
      by_cases hexp : BstarConst < edgeMetricVal L hLq D f₁ (t - 1) le_rfl (childOf bx)
      · have hb1 : bit (BstarConst < edgeMetricVal L hLq D f₁ (t - 1) le_rfl (childOf bx)) = 1 := by
          simp [bit, hexp]
        have hb0 : bit (edgeMetricVal L hLq D f₁ (t - 1) le_rfl (childOf bx) ≤ BstarConst ∧
            aConst * scaleOf L t ≤ D.spread (edgeMidLaw L hLq f₁ (t - 1) le_rfl (childOf bx))) = 0 := by
          have hnot : ¬ (edgeMetricVal L hLq D f₁ (t - 1) le_rfl (childOf bx) ≤ BstarConst ∧
              aConst * scaleOf L t ≤ D.spread (edgeMidLaw L hLq f₁ (t - 1) le_rfl (childOf bx))) :=
            fun hc => by linarith [hc.1]
          simp [bit, hnot]
        rw [hb1, hb0, mul_zero, add_zero, one_le_div hB_pos]; exact hexp.le
      · have hb0 : bit (BstarConst < edgeMetricVal L hLq D f₁ (t - 1) le_rfl (childOf bx)) = 0 := by
          simp [bit, hexp]
        rw [hb0, zero_add]
        exact (mul_le_mul_of_nonneg_left (bit_le_one _) (div_nonneg hAnn hB_pos.le)).trans_eq (mul_one _)
    have hch_avg := (Law.uniform (Fin dConst × Fin (2 ^ L))).mono hcharge
    rw [Law.add, Law.div] at hch_avg
    have hA_unif : (Law.uniform (Fin dConst × Fin (2 ^ L))).avg
        (fun bx => edgeMetricVal L hLq D f₁ (t - 1) le_rfl (childOf bx)) = Astar := by
      rw [hAstar_eq]; simp [edgeLaw, childOf]
    rw [hA_unif] at hch_avg
    have h1_le : 1 ≤ (6 * (dConst : ℝ) + 1) * (Astar / BstarConst) := by
      have h6d : 0 ≤ 6 * (dConst : ℝ) + 1 := by positivity
      have hmul_ch := mul_le_mul_of_nonneg_left hch_avg h6d
      change 1 ≤ (Law.uniform (Fin dConst × Fin (2 ^ L))).prob (fun bx =>
          D.spread (edgeMidLaw L hLq f₁ (t - 1) le_rfl (childOf bx)) < aConst * scaleOf L t) +
        (Law.uniform (Fin dConst × Fin (2 ^ L))).prob (fun bx => BstarConst < edgeMetricVal L hLq D f₁ (t - 1) le_rfl (childOf bx)) +
        (6 * (dConst : ℝ) + 1) * (Law.uniform (Fin dConst × Fin (2 ^ L))).avg (fun bx =>
          (edgeMetricVal L hLq D f₁ (t - 1) le_rfl (childOf bx) / BstarConst) *
            bit (edgeMetricVal L hLq D f₁ (t - 1) le_rfl (childOf bx) ≤ BstarConst ∧
              aConst * scaleOf L t ≤ D.spread (edgeMidLaw L hLq f₁ (t - 1) le_rfl (childOf bx)))) at havg
      change (Law.uniform (Fin dConst × Fin (2 ^ L))).prob (fun bx => BstarConst < edgeMetricVal L hLq D f₁ (t - 1) le_rfl (childOf bx)) +
        (Law.uniform (Fin dConst × Fin (2 ^ L))).avg (fun bx =>
          (edgeMetricVal L hLq D f₁ (t - 1) le_rfl (childOf bx) / BstarConst) *
            bit (edgeMetricVal L hLq D f₁ (t - 1) le_rfl (childOf bx) ≤ BstarConst ∧
              aConst * scaleOf L t ≤ D.spread (edgeMidLaw L hLq f₁ (t - 1) le_rfl (childOf bx)))) ≤
        Astar / BstarConst at hch_avg
      nlinarith
    have h6_le_48 : 6 * (dConst : ℝ) + 1 ≤ 48 * (dConst : ℝ) := by unfold dConst; norm_num
    have hA_nn : 0 ≤ Astar := by
      rw [hAstar_eq]; exact (edgeLaw L hL 0).lower fun e => edgeMetricVal_nonneg L hLq D f₁ (t - 1) le_rfl (e0 e)
    have h48 : 1 ≤ 48 * (dConst : ℝ) * (Astar / BstarConst) := by
      have : 0 ≤ Astar / BstarConst := div_nonneg hA_nn hB_pos.le
      nlinarith
    rw [div_le_iff₀ (by positivity)]
    have hdiv : 1 / (48 * (dConst : ℝ)) ≤ Astar / BstarConst := by
      rw [div_le_iff₀ (by positivity)]
      have hrew : Astar / BstarConst * (48 * (dConst : ℝ)) = 48 * (dConst : ℝ) * (Astar / BstarConst) := by ring
      linarith
    have := (le_div_iff₀ hB_pos).mp hdiv
    rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity)] at this
    linarith
  · push Not at hcheap
    have h48 : (1 : ℝ) ≤ 48 * (dConst : ℝ) := by unfold dConst; norm_num
    have : BstarConst / (48 * (dConst : ℝ)) ≤ BstarConst := div_le_self hB_pos.le h48
    linarith

/-- **Equation `(eq:integral)`**: every integral labeling of `descentInst L hLq` has cost at least
`L * B_* / (48 d)`, hence `optI ≥ L * B_* / (48 d)`. -/
theorem descentInst_optI_ge (L : ℕ) (hLq : qConst ≤ L) :
    (L : ℝ) * BstarConst / (48 * (dConst : ℝ)) ≤ (descentInst L hLq).optI := by
  let hL : 5000 ≤ L := hL_of_q hLq
  let t := heightOfL L
  have ht2 := two_le_heightOfL hLq
  have htm : (t - 1) + 1 = t := by omega
  let G0 := towerLevel L hL t
  let D := simpleGraphDist G0.G G0.conn
  have : Nonempty G0.V := G0.conn.nonempty
  have hLpos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (by omega : 0 < L)
  have hq4 := qConst_ge_four
  -- Step 1: Independent corner experiment distance lower bound `E[D(X_0, X'_0)] ≥ q^t * L / 32`!
  have hstep_dist : ∀ k : ℕ,
      (qConst : ℝ) ^ k * ((cornerLaw L hL 0).prod (cornerLaw L hL 0)).avg
        (fun uv => ((towerLevel L hL 0).G.dist uv.1 uv.2 : ℝ)) ≤
      ((cornerLaw L hL k).prod (cornerLaw L hL k)).avg
        (fun uv => ((towerLevel L hL k).G.dist uv.1 uv.2 : ℝ)) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have hbind : ((cornerLaw L hL (k + 1)).prod (cornerLaw L hL (k + 1))).avg
            (fun uv => ((towerLevel L hL (k + 1)).G.dist uv.1 uv.2 : ℝ)) =
          ((cornerLaw L hL k).prod (cornerLaw L hL k)).avg fun uv =>
            ((Law.uniform (Fin (2 ^ L))).prod (Law.uniform (Fin (2 ^ L)))).avg fun xy =>
              ((towerLevel L hL (k + 1)).G.dist (cornerChild L hL k uv.1 xy.1) (cornerChild L hL k uv.2 xy.2) : ℝ) := by
        simp only [cornerLaw, Law.prod_avg, Law.bind_avg, Law.map_avg]
        congr 1; funext u
        exact Law.avg_comm (Law.uniform (Fin (2 ^ L))) (cornerLaw L hL k)
          (fun x v => (Law.uniform (Fin (2 ^ L))).avg fun y =>
            ((towerLevel L hL (k + 1)).G.dist (cornerChild L hL k u x) (cornerChild L hL k v y) : ℝ))
      rw [hbind]
      have hlb : ∀ uv : (towerLevel L hL k).V × (towerLevel L hL k).V,
          (qConst : ℝ) * ((towerLevel L hL k).G.dist uv.1 uv.2 : ℝ) ≤
            ((Law.uniform (Fin (2 ^ L))).prod (Law.uniform (Fin (2 ^ L)))).avg fun xy =>
              ((towerLevel L hL (k + 1)).G.dist (cornerChild L hL k uv.1 xy.1) (cornerChild L hL k uv.2 xy.2) : ℝ) := by
        intro uv
        apply ((Law.uniform _).prod _).lower; intro xy
        exact_mod_cast cornerChild_dist_ge L hL k uv.1 uv.2 xy.1 xy.2
      calc (qConst : ℝ) ^ (k + 1) * ((cornerLaw L hL 0).prod (cornerLaw L hL 0)).avg
              (fun uv => ((towerLevel L hL 0).G.dist uv.1 uv.2 : ℝ))
          = (qConst : ℝ) * ((qConst : ℝ) ^ k * ((cornerLaw L hL 0).prod (cornerLaw L hL 0)).avg
              (fun uv => ((towerLevel L hL 0).G.dist uv.1 uv.2 : ℝ))) := by rw [pow_succ']; ring
        _ ≤ (qConst : ℝ) * ((cornerLaw L hL k).prod (cornerLaw L hL k)).avg
              (fun uv => ((towerLevel L hL k).G.dist uv.1 uv.2 : ℝ)) :=
              mul_le_mul_of_nonneg_left ih (by positivity)
        _ = ((cornerLaw L hL k).prod (cornerLaw L hL k)).avg
              (fun uv => (qConst : ℝ) * ((towerLevel L hL k).G.dist uv.1 uv.2 : ℝ)) := (Law.mul _ _ _).symm
        _ ≤ _ := ((cornerLaw L hL k).prod _).mono hlb
  -- In `G_t` (`2 n` vertices, deg `≤ 200`), any ball of radius `R = L / 16` has `≤ 201^(L/16) ≤ 2^(L/2) ≤ n` vertices!
  have htop_avg : (L : ℝ) / 32 ≤ ((cornerLaw L hL 0).prod (cornerLaw L hL 0)).avg
      (fun uv => ((towerLevel L hL 0).G.dist uv.1 uv.2 : ℝ)) := by
    let R : ℕ := L / 16
    have hball_le : ∀ u : (towerLevel L hL 0).V,
        (univ.filter fun v : (towerLevel L hL 0).V => (towerLevel L hL 0).G.dist u v ≤ R).card ≤ 2 ^ L := by
      intro u
      have h1 := card_closedBall_le_pow (towerLevel L hL 0).G (towerLevel L hL 0).deg_le u R
      have heq : (univ.filter fun v : (towerLevel L hL 0).V => (towerLevel L hL 0).G.dist u v ≤ R) =
          (univ.filter fun v : (towerLevel L hL 0).V => (towerLevel L hL 0).G.Reachable u v ∧
            (towerLevel L hL 0).G.dist u v ≤ R) := by
        ext v; simp [(towerLevel L hL 0).conn.preconnected u v]
      rw [heq]
      calc _ ≤ 201 ^ R := h1
        _ ≤ 2 ^ (8 * R) := pow_201_le_pow_two R
        _ ≤ 2 ^ L := Nat.pow_le_pow_right (by decide) (by dsimp [R]; omega)
    have hfar_ge : ∀ u : (towerLevel L hL 0).V,
        (2 ^ L : ℕ) ≤ (univ.filter fun v : (towerLevel L hL 0).V => R < (towerLevel L hL 0).G.dist u v).card := by
      intro u
      have htot := towerLevel_zero_card L hL
      have hdisj : Disjoint (univ.filter fun v : (towerLevel L hL 0).V => (towerLevel L hL 0).G.dist u v ≤ R)
          (univ.filter fun v : (towerLevel L hL 0).V => R < (towerLevel L hL 0).G.dist u v) := by
        rw [Finset.disjoint_left]; intro v h1 h2
        have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega
      have hunion : (univ.filter fun v : (towerLevel L hL 0).V => (towerLevel L hL 0).G.dist u v ≤ R) ∪
          (univ.filter fun v : (towerLevel L hL 0).V => R < (towerLevel L hL 0).G.dist u v) = univ := by
        ext v; simp only [mem_union, mem_filter, mem_univ, true_and, iff_true]; omega
      have hcomp : (univ.filter fun v : (towerLevel L hL 0).V => (towerLevel L hL 0).G.dist u v ≤ R).card +
          (univ.filter fun v : (towerLevel L hL 0).V => R < (towerLevel L hL 0).G.dist u v).card = 2 * 2 ^ L := by
        rw [← card_union_of_disjoint hdisj, hunion, card_univ, htot]
      have := hball_le u; omega
    have hR1 : (L : ℝ) / 16 ≤ ((R + 1 : ℕ) : ℝ) := by
      have : L ≤ 16 * (R + 1) := by dsimp [R]; omega
      have hR' : (L : ℝ) ≤ 16 * ((R + 1 : ℕ) : ℝ) := by exact_mod_cast this
      linarith
    rw [Law.prod_avg]
    apply (cornerLaw L hL 0).lower; intro u
    have hpt : ∀ v : (towerLevel L hL 0).V,
        ((R + 1 : ℕ) : ℝ) * bit (R < (towerLevel L hL 0).G.dist u v) ≤ ((towerLevel L hL 0).G.dist u v : ℝ) := by
      intro v
      by_cases hv : R < (towerLevel L hL 0).G.dist u v
      · have hb1 : bit (R < (towerLevel L hL 0).G.dist u v) = 1 := by simp [bit, hv]
        rw [hb1, mul_one]; exact_mod_cast hv
      · have hb0 : bit (R < (towerLevel L hL 0).G.dist u v) = 0 := by simp [bit, hv]
        rw [hb0, mul_zero]; positivity
    have hprob_half : (1 / 2 : ℝ) ≤ (cornerLaw L hL 0).prob (fun v => R < (towerLevel L hL 0).G.dist u v) := by
      have : Nonempty (towerLevel L hL 0).V := (towerLevel L hL 0).conn.nonempty
      dsimp only [cornerLaw]
      rw [Law.uniform_prob, towerLevel_zero_card L hL]
      have h2n : (0 : ℝ) < ((2 * 2 ^ L : ℕ) : ℝ) := by positivity
      rw [div_le_div_iff₀ (by norm_num) h2n]
      have hgeR : (2 : ℝ) ^ L ≤ ((univ.filter fun v : (towerLevel L hL 0).V =>
          R < (towerLevel L hL 0).G.dist u v).card : ℝ) := by exact_mod_cast hfar_ge u
      rw [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow, Nat.cast_ofNat]
      convert (show 1 * (2 * (2 : ℝ) ^ L) ≤
          ((univ.filter fun v : (towerLevel L hL 0).V => R < (towerLevel L hL 0).G.dist u v).card : ℝ) * 2 by
        linarith) using 2
      congr 1; exact congrArg Finset.card (by ext v; simp)
    calc (L : ℝ) / 32 = ((L : ℝ) / 16) * (1 / 2) := by ring
      _ ≤ ((R + 1 : ℕ) : ℝ) * (cornerLaw L hL 0).prob (fun v => R < (towerLevel L hL 0).G.dist u v) :=
            mul_le_mul hR1 hprob_half (by norm_num) (by positivity)
      _ = (cornerLaw L hL 0).avg (fun v => ((R + 1 : ℕ) : ℝ) * bit (R < (towerLevel L hL 0).G.dist u v)) :=
            (Law.mul _ _ _).symm
      _ ≤ _ := (cornerLaw L hL 0).mono hpt
  -- Hence for EVERY center `z : G0.V`, `E_{X_0}[D(X_0, z)] ≥ q^t * L / 64`!
  have hX0_spread : ∀ z : G0.V, (qConst : ℝ) ^ t * (L : ℝ) / 64 ≤ (cornerLaw L hL t).avg fun x => D.D x z := by
    intro z
    have h1 := hstep_dist t
    have h2 : (qConst : ℝ) ^ t * ((L : ℝ) / 32) ≤
        ((cornerLaw L hL t).prod (cornerLaw L hL t)).avg fun xy => D.D xy.1 xy.2 :=
      (mul_le_mul_of_nonneg_left htop_avg (by positivity)).trans h1
    have htri : ((cornerLaw L hL t).prod (cornerLaw L hL t)).avg (fun xy => D.D xy.1 xy.2) ≤
        2 * (cornerLaw L hL t).avg (fun x => D.D x z) := by
      have hle : ((cornerLaw L hL t).prod (cornerLaw L hL t)).avg (fun xy => D.D xy.1 xy.2) ≤
          ((cornerLaw L hL t).prod (cornerLaw L hL t)).avg (fun xy => D.D xy.1 z + D.D xy.2 z) :=
        ((cornerLaw L hL t).prod _).mono fun xy => by
          have := D.tri xy.1 z xy.2; rw [D.symm z xy.2] at this; exact this
      have hrhs : ((cornerLaw L hL t).prod (cornerLaw L hL t)).avg (fun xy => D.D xy.1 z + D.D xy.2 z) =
          2 * (cornerLaw L hL t).avg (fun x => D.D x z) := by
        simp only [Law.prod_avg, Law.add, Law.const]; ring
      linarith
    linarith
  -- Step 2: Apply `le_csInf` over all integral labelings `f` of `descentInst L hLq`!
  apply le_csInf (descentInst L hLq).optI_nonempty
  rintro _ ⟨f, hf, rfl⟩
  let f₁ : (towerLevel L hL (t - 1)).V → G0.V := fun v => f (Sum.inl v)
  let eG0 : (towerLevel L hL ((t - 1) + 1)).V ≃ G0.V :=
    Equiv.cast (congrArg (fun j => (towerLevel L hL j).V) htm)
  have hcost_eq : (descentInst L hLq).integralCost f =
      (L : ℝ) * ((edgeLaw L hL (t - 1)).avg fun c => D.D (f₁ (edgeOrient _ c).1) (f₁ (edgeOrient _ c).2) / (L : ℝ)) +
      ((pairLaw L hL (t - 1)).avg fun vx => D.D (f₁ vx.1) (eG0 vx.2)) / (L : ℝ) := by
    unfold ZeroExtInstance.integralCost
    change (descentInst L hLq).edgeObj (fun a b => D.D (f a) (f b)) = _
    rw [descentInst_edgeObj_eq L hLq (fun a b => D.D (f a) (f b)) (fun a b => D.symm _ _)]
    have h1 : (edgeLaw L hL (t - 1)).avg (fun c => D.D (f₁ (edgeOrient _ c).1) (f₁ (edgeOrient _ c).2)) =
        (L : ℝ) * ((edgeLaw L hL (t - 1)).avg fun c => D.D (f₁ (edgeOrient _ c).1) (f₁ (edgeOrient _ c).2) / (L : ℝ)) := by
      rw [← Law.mul]; congr 1; funext c; field_simp [hLpos.ne']
    have h2 : ∀ vx : (towerLevel L hL (t - 1)).V × (towerLevel L hL ((t - 1) + 1)).V,
        D.D (f (Sum.inl vx.1)) (f (Sum.inr (eG0 vx.2))) = D.D (f₁ vx.1) (eG0 vx.2) := fun vx =>
      congrArg (D.D (f₁ vx.1)) (hf (eG0 vx.2))
    exact congrArg₂ (· + ·) h1
      (congrArg (· / (L : ℝ)) (congrArg ((pairLaw L hL (t - 1)).avg) (funext h2)))
  set Astar := (edgeLaw L hL (t - 1)).avg fun c => D.D (f₁ (edgeOrient _ c).1) (f₁ (edgeOrient _ c).2) / (L : ℝ)
  set termCost := ((pairLaw L hL (t - 1)).avg fun vx => D.D (f₁ vx.1) (eG0 vx.2)) / (L : ℝ)
  have hAstar_nn : 0 ≤ Astar := (edgeLaw L hL (t - 1)).lower fun c => div_nonneg (D.pos _ _) hLpos.le
  have hterm_nn : 0 ≤ termCost := div_nonneg ((pairLaw L hL (t - 1)).lower fun _ => D.pos _ _) hLpos.le
  rw [hcost_eq]
  by_cases hterm_small : termCost < (qConst : ℝ) ^ t / 128
  · -- Terminal cost is small ⇒ `ν_*` is diffuse ⇒ stopped descent forces `A_* ≥ B_* / (48 d)`!
    let νstar : Law G0.V := (cornerLaw L hL (t - 1)).map f₁
    have hsp_star : aConst * (qConst : ℝ) * scaleOf L t ≤ D.spread νstar := by
      obtain ⟨z, hz⟩ := D.spread_center νstar
      rw [hz]
      have hX0_eq : (cornerLaw L hL t).avg (fun x => D.D x z) =
          (pairLaw L hL (t - 1)).avg (fun vx => D.D (eG0 vx.2) z) := by
        rw [pairLaw_snd_avg L hL (t - 1) (fun y => D.D (eG0 y) z)]
        have hcast_avg : ∀ (a b : ℕ) (hab : a = b) (φ : (towerLevel L hL b).V → ℝ),
            (cornerLaw L hL b).avg φ =
              (cornerLaw L hL a).avg (fun x => φ (Equiv.cast (congrArg (fun j => (towerLevel L hL j).V) hab) x)) := by
          intro a b hab φ; subst hab; rfl
        exact hcast_avg ((t - 1) + 1) t htm (fun x => D.D x z)
      have hν_eq : νstar.avg (fun x => D.D x z) = (pairLaw L hL (t - 1)).avg (fun vx => D.D (f₁ vx.1) z) := by
        dsimp only [νstar]
        rw [Law.map_avg, ← pairLaw_fst_avg L hL (t - 1) (fun x => D.D (f₁ x) z)]
      have hdiff_le : (cornerLaw L hL t).avg (fun x => D.D x z) - νstar.avg (fun x => D.D x z) ≤
          (L : ℝ) * termCost := by
        rw [hX0_eq, hν_eq, ← Law.sub]
        have htri : (pairLaw L hL (t - 1)).avg (fun vx => D.D (eG0 vx.2) z - D.D (f₁ vx.1) z) ≤
            (pairLaw L hL (t - 1)).avg (fun vx => D.D (f₁ vx.1) (eG0 vx.2)) :=
          (pairLaw L hL (t - 1)).mono fun vx => by
            have := D.tri (eG0 vx.2) (f₁ vx.1) z; rw [D.symm (eG0 vx.2) (f₁ vx.1)] at this; linarith
        have hLterm : (L : ℝ) * termCost = (pairLaw L hL (t - 1)).avg fun vx => D.D (f₁ vx.1) (eG0 vx.2) := by
          dsimp only [termCost]; field_simp [hLpos.ne']
        linarith
      have hqt_eq : (qConst : ℝ) * scaleOf L t = (qConst : ℝ) ^ t * (L : ℝ) := by
        unfold scaleOf
        have ht1 : t = (t - 1) + 1 := by omega
        calc (qConst : ℝ) * ((qConst ^ (t - 1) * L : ℕ) : ℝ)
            = ((qConst * qConst ^ (t - 1) * L : ℕ) : ℝ) := by push_cast; ring
          _ = ((qConst ^ t * L : ℕ) : ℝ) := by rw [← pow_succ', ← ht1]
          _ = (qConst : ℝ) ^ t * (L : ℝ) := by push_cast; rfl
      have ha_lt : aConst ≤ 1 / 128 := by unfold aConst; rw [aInvConst_eq]; norm_num
      have h1 := hX0_spread z
      have h2 : (L : ℝ) * termCost < (qConst : ℝ) ^ t * (L : ℝ) / 128 := by
        have := mul_lt_mul_of_pos_left hterm_small hLpos; linarith
      have h3 : aConst * ((qConst : ℝ) ^ t * (L : ℝ)) ≤ (qConst : ℝ) ^ t * (L : ℝ) / 128 := by
        have hpos : 0 ≤ (qConst : ℝ) ^ t * (L : ℝ) := by positivity
        nlinarith
      rw [mul_assoc, hqt_eq]; linarith
    have hsd := stopped_descent_root L hLq f₁ hsp_star
    have hmul := mul_le_mul_of_nonneg_left hsd hLpos.le
    rw [mul_div_assoc'] at hmul
    linarith
  · -- Terminal cost itself is already `≥ q^t / 128 ≥ L * B_* / (48 d)`!
    push Not at hterm_small
    have hqt_ge : (L : ℝ) ≤ (qConst : ℝ) ^ (t - 1) := by
      exact_mod_cast q_pow_height_ge L (by omega)
    have hq_pow : (qConst : ℝ) ^ t = (qConst : ℝ) * (qConst : ℝ) ^ (t - 1) := by
      have ht1 : t = (t - 1) + 1 := by omega
      conv_lhs => rw [ht1, pow_succ']
    have hcoef : BstarConst / (48 * (dConst : ℝ)) ≤ (qConst : ℝ) / 128 := by
      unfold BstarConst aConst; rw [KConst_eq, aInvConst_eq, qConst_eq]; unfold dConst; norm_num
    have h1 : (L : ℝ) * (BstarConst / (48 * (dConst : ℝ))) ≤ (qConst : ℝ) ^ (t - 1) * ((qConst : ℝ) / 128) :=
      mul_le_mul hqt_ge hcoef (div_nonneg BstarConst_pos.le (by positivity)) (by positivity)
    have hrew1 : (L : ℝ) * (BstarConst / (48 * (dConst : ℝ))) = (L : ℝ) * BstarConst / (48 * (dConst : ℝ)) := by ring
    have hrew2 : (qConst : ℝ) ^ (t - 1) * ((qConst : ℝ) / 128) = (qConst : ℝ) ^ t / 128 := by rw [hq_pow]; ring
    nlinarith

/-- Envelope sandwich bound: if `qConst ≤ L` and `envelopeU L ≤ b < envelopeU (L + 1)`, then
`F (b : ℝ) ≤ 17 * (L : ℝ)`. -/
theorem F_le_seventeen_L_of_envelope {L b : ℕ} (hLq : qConst ≤ L)
    (hlo : envelopeU L ≤ b) (hhi : b < envelopeU (L + 1)) :
    F (b : ℝ) ≤ 17 * (L : ℝ) := by
  have hL_ge64 : 64 ≤ L := by have := qConst_eq; omega
  have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (by omega : 0 < L)
  have hlogL_ge : (6 : ℝ) ≤ Real.logb 2 (L : ℝ) := by
    have h64 : (2 : ℝ) ^ (6 : ℕ) ≤ (L : ℝ) := by norm_num; exact_mod_cast hL_ge64
    calc (6 : ℝ) = Real.logb 2 ((2 : ℝ) ^ (6 : ℕ)) := by rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num)]; ring
      _ ≤ Real.logb 2 (L : ℝ) := Real.logb_le_logb_of_le (by norm_num) (by positivity) h64
  -- 1. Lower bound on denominator: `2 + b ≥ 2 ^ L ⇒ log₂(2 + b) ≥ L ⇒ log₂(2 + log₂(2 + b)) ≥ log₂ L`:
  have hb_ge_pow : 2 ^ L ≤ b := by
    have hU : 2 ^ L ≤ envelopeU L := by
      unfold envelopeU
      have hpos : 1 ≤ ((2 ^ L) * (1 + qConst * dConst)) ^ heightOfL L :=
        Nat.one_le_pow _ _ (Nat.mul_pos (Nat.pow_pos (by decide)) (by positivity))
      calc 2 ^ L ≤ 2 * 2 ^ L := by omega
        _ = 2 * 2 ^ L * 1 := (mul_one _).symm
        _ ≤ 2 * 2 ^ L * ((2 ^ L) * (1 + qConst * dConst)) ^ heightOfL L := Nat.mul_le_mul_left _ hpos
    exact hU.trans hlo
  have hlog_ge_L : (L : ℝ) ≤ Real.logb 2 (2 + (b : ℝ)) := by
    have h1 : (2 : ℝ) ^ L ≤ 2 + (b : ℝ) := by
      have : ((2 ^ L : ℕ) : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb_ge_pow
      push_cast at this; linarith
    calc (L : ℝ) = Real.logb 2 ((2 : ℝ) ^ L) := by
          rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]
      _ ≤ Real.logb 2 (2 + (b : ℝ)) := Real.logb_le_logb_of_le (by norm_num) (by positivity) h1
  have hden_ge : Real.logb 2 (L : ℝ) ≤ Real.logb 2 (2 + Real.logb 2 (2 + (b : ℝ))) :=
    Real.logb_le_logb_of_le (by norm_num) hL_pos (by linarith)
  -- 2. Upper bound on numerator: `2 + b ≤ 2^(16 L log₂ L) ⇒ log₂(2 + b) ≤ 16 L log₂ L`:
  have h1qd : 1 + qConst * dConst ≤ 2 ^ 64 := by rw [qConst_eq]; unfold dConst; norm_num
  have h1qd_L : 1 + qConst * dConst ≤ 2 ^ L := h1qd.trans (Nat.pow_le_pow_right (by decide) hL_ge64)
  have h2b_le_pow : 2 + b ≤ 2 ^ (L + 3 + (2 * L + 1) * heightOfL (L + 1)) := by
    have hU_le : envelopeU (L + 1) ≤ 2 ^ (L + 2 + (2 * L + 1) * heightOfL (L + 1)) := by
      unfold envelopeU
      have hbase : 2 ^ (L + 1) * (1 + qConst * dConst) ≤ 2 ^ (2 * L + 1) := by
        calc 2 ^ (L + 1) * (1 + qConst * dConst)
            ≤ 2 ^ (L + 1) * 2 ^ L := Nat.mul_le_mul_left _ h1qd_L
          _ = 2 ^ (2 * L + 1) := by rw [← pow_add]; congr 1; omega
      have hpow : (2 ^ (L + 1) * (1 + qConst * dConst)) ^ heightOfL (L + 1) ≤
          2 ^ ((2 * L + 1) * heightOfL (L + 1)) := by
        calc _ ≤ (2 ^ (2 * L + 1)) ^ heightOfL (L + 1) := Nat.pow_le_pow_left hbase _
          _ = 2 ^ ((2 * L + 1) * heightOfL (L + 1)) := (Nat.pow_mul 2 _ _).symm
      calc 2 * 2 ^ (L + 1) * (2 ^ (L + 1) * (1 + qConst * dConst)) ^ heightOfL (L + 1)
          = 2 ^ (L + 2) * (2 ^ (L + 1) * (1 + qConst * dConst)) ^ heightOfL (L + 1) := by ring
        _ ≤ 2 ^ (L + 2) * 2 ^ ((2 * L + 1) * heightOfL (L + 1)) := Nat.mul_le_mul_left _ hpow
        _ = 2 ^ (L + 2 + (2 * L + 1) * heightOfL (L + 1)) := (pow_add 2 _ _).symm
    have h2b : 2 + b ≤ 2 * envelopeU (L + 1) := by
      have : 1 ≤ envelopeU (L + 1) := by
        unfold envelopeU
        exact Nat.mul_pos (Nat.mul_pos (by decide) (Nat.pow_pos (by decide)))
          (Nat.pow_pos (Nat.mul_pos (Nat.pow_pos (by decide)) (by positivity)))
      omega
    calc 2 + b ≤ 2 * envelopeU (L + 1) := h2b
      _ ≤ 2 * 2 ^ (L + 2 + (2 * L + 1) * heightOfL (L + 1)) := Nat.mul_le_mul_left 2 hU_le
      _ = 2 ^ (L + 3 + (2 * L + 1) * heightOfL (L + 1)) := by
            rw [show L + 3 + (2 * L + 1) * heightOfL (L + 1) = (L + 2 + (2 * L + 1) * heightOfL (L + 1)) + 1 by omega,
              pow_succ']
  -- Bound `heightOfL (L + 1) = 1 + Nat.clog qConst (L + 1) ≤ 3 + Real.logb 2 L`:
  have ht_ub : (heightOfL (L + 1) : ℝ) ≤ 3 + Real.logb 2 (L : ℝ) := by
    have hclog_le : Nat.clog qConst (L + 1) ≤ Nat.clog 2 (L + 1) := by
      rw [Nat.clog_le_iff_le_pow (by have := qConst_ge_four; omega : 1 < qConst)]
      calc L + 1 ≤ 2 ^ Nat.clog 2 (L + 1) := Nat.le_pow_clog (by decide) (L + 1)
        _ ≤ qConst ^ Nat.clog 2 (L + 1) := Nat.pow_le_pow_left (by have := qConst_ge_four; omega) _
    have hc2_pos : 1 ≤ Nat.clog 2 (L + 1) := by
      by_contra h0; push Not at h0
      have hle := Nat.le_pow_clog (by decide : 1 < 2) (L + 1)
      have hc0 : Nat.clog 2 (L + 1) = 0 := by omega
      rw [hc0, pow_zero] at hle; omega
    have hpow_lt : 2 ^ (Nat.clog 2 (L + 1) - 1) < L + 1 :=
      Nat.pow_pred_clog_lt_self (by decide) (by omega : 1 < L + 1)
    have hpow_le : (2 : ℝ) ^ (Nat.clog 2 (L + 1) - 1) ≤ 2 * (L : ℝ) := by
      have h1 : 2 ^ (Nat.clog 2 (L + 1) - 1) ≤ 2 * L := by omega
      exact_mod_cast h1
    have hlog_le : ((Nat.clog 2 (L + 1) - 1 : ℕ) : ℝ) ≤ 1 + Real.logb 2 (L : ℝ) := by
      calc ((Nat.clog 2 (L + 1) - 1 : ℕ) : ℝ)
          = Real.logb 2 ((2 : ℝ) ^ (Nat.clog 2 (L + 1) - 1)) := by
              rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]
        _ ≤ Real.logb 2 (2 * (L : ℝ)) := Real.logb_le_logb_of_le (by norm_num) (by positivity) hpow_le
        _ = 1 + Real.logb 2 (L : ℝ) := by
              rw [Real.logb_mul (by norm_num) hL_pos.ne', Real.logb_self_eq_one (by norm_num)]
    have hc2_R : (Nat.clog 2 (L + 1) : ℝ) ≤ 2 + Real.logb 2 (L : ℝ) := by
      rw [Nat.cast_sub hc2_pos, Nat.cast_one] at hlog_le; linarith
    have hclog_R : (Nat.clog qConst (L + 1) : ℝ) ≤ (Nat.clog 2 (L + 1) : ℝ) := by exact_mod_cast hclog_le
    unfold heightOfL; push_cast; linarith
  have hlog_ub : Real.logb 2 (2 + (b : ℝ)) ≤ 16 * (L : ℝ) * Real.logb 2 (L : ℝ) := by
    have hcast : 2 + (b : ℝ) ≤ (2 : ℝ) ^ (L + 3 + (2 * L + 1) * heightOfL (L + 1)) := by
      have h1 : ((2 + b : ℕ) : ℝ) ≤ ((2 ^ (L + 3 + (2 * L + 1) * heightOfL (L + 1)) : ℕ) : ℝ) := by
        exact_mod_cast h2b_le_pow
      push_cast at h1; exact h1
    have hlog1 : Real.logb 2 (2 + (b : ℝ)) ≤ ((L + 3 + (2 * L + 1) * heightOfL (L + 1) : ℕ) : ℝ) := by
      calc Real.logb 2 (2 + (b : ℝ))
          ≤ Real.logb 2 ((2 : ℝ) ^ (L + 3 + (2 * L + 1) * heightOfL (L + 1))) :=
            Real.logb_le_logb_of_le (by norm_num) (by positivity) hcast
        _ = ((L + 3 + (2 * L + 1) * heightOfL (L + 1) : ℕ) : ℝ) := by
            rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]
    have hht_2 : (heightOfL (L + 1) : ℝ) ≤ 2 * Real.logb 2 (L : ℝ) := by linarith
    have hL1 : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast (by omega : 1 ≤ L)
    push_cast at hlog1
    nlinarith
  -- 3. Divide numerator by denominator: `F(b) ≤ 1 + 16 L ≤ 17 L`!
  unfold F
  have hdiv : Real.logb 2 (2 + (b : ℝ)) / Real.logb 2 (2 + Real.logb 2 (2 + (b : ℝ))) ≤ 16 * (L : ℝ) := by
    calc Real.logb 2 (2 + (b : ℝ)) / Real.logb 2 (2 + Real.logb 2 (2 + (b : ℝ)))
        ≤ Real.logb 2 (2 + (b : ℝ)) / Real.logb 2 (L : ℝ) :=
          div_le_div_of_nonneg_left (by linarith) (by linarith) hden_ge
      _ ≤ (16 * (L : ℝ) * Real.logb 2 (L : ℝ)) / Real.logb 2 (L : ℝ) :=
          div_le_div_of_nonneg_right hlog_ub (by linarith)
      _ = 16 * (L : ℝ) := mul_div_cancel_right₀ _ (by linarith)
  have hL1 : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast (by omega : 1 ≤ L)
  linarith

/-- Explicit positive constant `c₁` for Proposition 5.1 (`prop:sparse`). -/
def c1Const : ℝ := BstarConst / (816 * (dConst : ℝ) * ((qConst : ℝ) + (HConst : ℝ)))

theorem c1Const_pos : 0 < c1Const := by
  unfold c1Const
  have hB := BstarConst_pos
  have hd : (0 : ℝ) < (dConst : ℝ) := by unfold dConst; positivity
  have hq : (0 : ℝ) < (qConst : ℝ) := by have := qConst_ge_four; positivity
  have hH : (0 : ℝ) < (HConst : ℝ) := by unfold HConst; positivity
  positivity

/-- **Proposition 5.1 (`prop:sparse`, Sparse examples)**:
For every integer `b ≥ envelopeU qConst`, there exists a 0-Extension instance `inst` and a
connected host graph `host` with `2 ≤ |T| ≤ b`, `P > 0`, `I / E ≥ c₁ F(b)`, one nontrivial
component in `inst.G`, and both `inst.G` and `host.H` having at most `2 b` vertices and at most
`101 b` edges each! -/
theorem prop_sparse (b : ℕ) (hb : envelopeU qConst ≤ b) :
    ∃ (inst : ZeroExtInstance) (host : inst.HostGraph),
      2 ≤ Fintype.card inst.T ∧
      Fintype.card inst.T ≤ b ∧
      0 < inst.optP ∧
      c1Const * F (b : ℝ) ≤ inst.optI / inst.optE ∧
      Fintype.card inst.V ≤ 2 * b ∧
      Fintype.card inst.G.edgeSet ≤ 101 * b ∧
      Fintype.card host.X ≤ 2 * b ∧
      Fintype.card host.H.edgeSet ≤ 101 * b ∧
      host.H.Connected ∧
      ∃ root : inst.V, ∀ v : inst.V, (∃ w, inst.G.Adj v w) → inst.G.Reachable root v := by
  -- Choose the largest integer `L` with `envelopeU L ≤ b`!
  have hex_gt : ∃ L' : ℕ, b < envelopeU L' := by
    refine ⟨b + 1, ?_⟩
    have hpow : b + 1 < 2 ^ (b + 1) := Nat.lt_two_pow_self
    have hU : 2 ^ (b + 1) ≤ envelopeU (b + 1) := by
      unfold envelopeU
      have hpos : 1 ≤ ((2 ^ (b + 1)) * (1 + qConst * dConst)) ^ heightOfL (b + 1) :=
        Nat.one_le_pow _ _ (Nat.mul_pos (Nat.pow_pos (by decide)) (by positivity))
      calc 2 ^ (b + 1) ≤ 2 * 2 ^ (b + 1) := by omega
        _ = 2 * 2 ^ (b + 1) * 1 := (mul_one _).symm
        _ ≤ 2 * 2 ^ (b + 1) * ((2 ^ (b + 1)) * (1 + qConst * dConst)) ^ heightOfL (b + 1) :=
            Nat.mul_le_mul_left _ hpos
    omega
  let L1 := Nat.find hex_gt
  have hL1_gt : b < envelopeU L1 := Nat.find_spec hex_gt
  have hL1_ge : qConst < L1 := by
    by_contra hle; push Not at hle
    -- `envelopeU` is monotone in `L`:
    have hmono_U : ∀ a c : ℕ, a ≤ c → envelopeU a ≤ envelopeU c := by
      intro a c hac
      unfold envelopeU heightOfL
      have hclog : Nat.clog qConst a ≤ Nat.clog qConst c := Nat.clog_mono_right qConst hac
      have h2 : 2 ^ a ≤ 2 ^ c := Nat.pow_le_pow_right (by decide) hac
      have hbase1 : 1 ≤ 2 ^ c * (1 + qConst * dConst) :=
        Nat.mul_pos (Nat.pow_pos (by decide)) (by positivity)
      have hbase : 2 ^ a * (1 + qConst * dConst) ≤ 2 ^ c * (1 + qConst * dConst) :=
        Nat.mul_le_mul_right _ h2
      have hpow : (2 ^ a * (1 + qConst * dConst)) ^ (1 + Nat.clog qConst a) ≤
          (2 ^ c * (1 + qConst * dConst)) ^ (1 + Nat.clog qConst c) :=
        (Nat.pow_le_pow_left hbase _).trans (Nat.pow_le_pow_right hbase1 (by omega))
      exact Nat.mul_le_mul (Nat.mul_le_mul_left 2 h2) hpow
    have := hmono_U L1 qConst hle; omega
  let L := L1 - 1
  have hLq : qConst ≤ L := by omega
  have hL_lo : envelopeU L ≤ b := by
    have hnot := Nat.find_min hex_gt (show L < L1 by omega)
    omega
  have hL_hi : b < envelopeU (L + 1) := by
    rw [show L + 1 = L1 by omega]; exact hL1_gt
  let inst := descentInst L hLq
  let host := descentHost L hLq
  obtain ⟨hT2, hTU, hV, hE, hX, hEH, hconn, hcomp⟩ := descentInst_structure L hLq
  have hPpos := descentInst_optP_pos L hLq
  have hEpos : 0 < inst.optE := lt_of_lt_of_le hPpos inst.eq_order.1
  have hE_le := descentInst_optE_le L hLq
  have hI_ge := descentInst_optI_ge L hLq
  have hF_le := F_le_seventeen_L_of_envelope hLq hL_lo hL_hi
  have hTb : Fintype.card inst.T ≤ b := hTU.trans hL_lo
  have hgap : c1Const * F (b : ℝ) ≤ inst.optI / inst.optE := by
    rw [le_div_iff₀ hEpos]
    have hqH_pos : (0 : ℝ) < (qConst : ℝ) + (HConst : ℝ) := by
      have := qConst_ge_four; unfold HConst; positivity
    have hd_pos : (0 : ℝ) < (dConst : ℝ) := by unfold dConst; positivity
    calc c1Const * F (b : ℝ) * inst.optE
        ≤ c1Const * (17 * (L : ℝ)) * ((qConst : ℝ) + (HConst : ℝ)) := by
          have h1 : c1Const * F (b : ℝ) ≤ c1Const * (17 * (L : ℝ)) :=
            mul_le_mul_of_nonneg_left hF_le c1Const_pos.le
          exact mul_le_mul h1 hE_le hEpos.le (mul_nonneg c1Const_pos.le (by positivity))
      _ = (L : ℝ) * BstarConst / (48 * (dConst : ℝ)) := by
          unfold c1Const; field_simp [hd_pos.ne', hqH_pos.ne']; ring
      _ ≤ inst.optI := hI_ge
  refine ⟨inst, host, hT2, hTb, hPpos, hgap, hV.trans (by omega), hE.trans (by omega),
    hX.le.trans (hTb.trans (by omega)), hEH.trans (by omega), hconn, hcomp⟩

end StoppedDescentAndPropSparse

end ZeroExt
