module
public import ZeroExt.Hierarchy
public import ZeroExt.Forests

@[expose] public section
noncomputable section
namespace ZeroExt
open Finset
open scoped Classical

/-! ### Section 7.1: Small Sets (`lem:sets`) and Small Balls (`lem:balls`) -/

section BallBoundsAndSubSparsity

/-- Closed ball cardinality in any graph of maximum degree `≤ 200`:
`|{ y | G.Reachable x y ∧ G.dist x y ≤ r }| ≤ 201 ^ r ≤ 2 ^ (8 * r)`. -/
theorem card_closedBall_le_pow {V : Type} [Fintype V] (G : SimpleGraph V)
    (hdeg : ∀ v : V, (univ.filter fun w => G.Adj v w).card ≤ 200) (x : V) (r : ℕ) :
    (univ.filter fun y : V => G.Reachable x y ∧ G.dist x y ≤ r).card ≤ 201 ^ r := by
  induction r with
  | zero =>
    have hsub : (univ.filter fun y : V => G.Reachable x y ∧ G.dist x y ≤ 0) ⊆ {x} := by
      intro y hy
      obtain ⟨hreach, hd0⟩ := (mem_filter.mp hy).2
      have hd : G.dist x y = 0 := Nat.eq_zero_of_le_zero hd0
      have hxy : x = y := (SimpleGraph.dist_eq_zero_iff_eq_or_not_reachable.mp hd).resolve_right (not_not.mpr hreach)
      exact mem_singleton.mpr hxy.symm
    exact (card_le_card hsub).trans (by simp)
  | succ r ih =>
    let Br : Finset V := univ.filter fun y : V => G.Reachable x y ∧ G.dist x y ≤ r
    let Bnext : Finset V := univ.filter fun y : V => G.Reachable x y ∧ G.dist x y ≤ r + 1
    have hsub : Bnext ⊆ Br ∪ Br.biUnion (fun u => univ.filter fun w => G.Adj u w) := by
      intro y hy
      obtain ⟨hreach, hle⟩ := (mem_filter.mp hy).2
      by_cases hler : G.dist x y ≤ r
      · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _, hreach, hler⟩)
      · apply mem_union_right
        have hdeq : G.dist x y = r + 1 := by omega
        obtain ⟨p, hp⟩ := hreach.exists_walk_length_eq_dist
        cases hrev : p.reverse with
        | nil =>
          have hlen0 : p.length = 0 := by
            have := congrArg SimpleGraph.Walk.length hrev
            rw [SimpleGraph.Walk.length_reverse] at this; exact this
          omega
        | @cons _ u _ hyu q =>
          have hqlen : q.length = r := by
            have := congrArg SimpleGraph.Walk.length hrev
            rw [SimpleGraph.Walk.length_reverse, SimpleGraph.Walk.length_cons, hp, hdeq] at this
            omega
          have hu_in : u ∈ Br := by
            refine mem_filter.mpr ⟨mem_univ _, ⟨q.reverse⟩, ?_⟩
            exact (G.dist_le q.reverse).trans_eq (by rw [SimpleGraph.Walk.length_reverse, hqlen])
          exact mem_biUnion.mpr ⟨u, hu_in, mem_filter.mpr ⟨mem_univ _, hyu.symm⟩⟩
    calc Bnext.card
        ≤ (Br ∪ Br.biUnion (fun u => univ.filter fun w => G.Adj u w)).card := card_le_card hsub
      _ ≤ Br.card + (Br.biUnion (fun u => univ.filter fun w => G.Adj u w)).card := card_union_le _ _
      _ ≤ Br.card + ∑ u ∈ Br, (univ.filter fun w => G.Adj u w).card :=
          Nat.add_le_add_left card_biUnion_le _
      _ ≤ Br.card + ∑ _u ∈ Br, 200 := Nat.add_le_add_left (sum_le_sum fun u _ => hdeg u) _
      _ = 201 * Br.card := by simp [smul_eq_mul]; ring
      _ ≤ 201 * 201 ^ r := Nat.mul_le_mul_left 201 ih
      _ = 201 ^ (r + 1) := by ring

theorem pow_201_le_pow_two (r : ℕ) : 201 ^ r ≤ 2 ^ (8 * r) := by
  calc 201 ^ r ≤ (2 ^ 8) ^ r := Nat.pow_le_pow_left (by decide) r
    _ = 2 ^ (8 * r) := (Nat.pow_mul 2 8 r).symm

/-- `subGraph G` inherits maximum degree `≤ 200` from `G` (original corners have degree `≤ 200`
and subdivision vertices have degree `2`). -/
theorem subGraph_deg_le {V : Type} [Fintype V] (G : SimpleGraph V)
    (hdeg : ∀ v : V, (univ.filter fun w => G.Adj v w).card ≤ 200) (x : SubVert G) :
    (univ.filter fun y => (subGraph G).Adj x y).card ≤ 200 := by
  have hq4 := qConst_ge_four
  rcases x with v | ⟨e, r⟩
  · -- Corner `Sum.inl v`: each neighbor corresponds to an edge incident to `v` in `G`!
    have hnbr_sub : (univ.filter fun y => (subGraph G).Adj (Sum.inl v) y) ⊆
        (univ.filter fun w => G.Adj v w).attach.image (fun w =>
          let e : G.edgeSet := ⟨s(v, w.1), G.mem_edgeSet.mpr (mem_filter.mp w.2).2⟩
          if (edgeOrient G e).1 = v then layerVert G e ⟨1, by omega⟩
          else layerVert G e ⟨qConst - 1, by omega⟩) := by
      intro y hy
      rcases (mem_filter.mp hy).2 with ⟨e, seg, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
      · have hseg0 : seg.1 = 0 := by
          by_contra hne0
          by_cases hq : seg.1 = qConst
          · omega
          · unfold layerVert at h1; simp [hne0, hq] at h1
        have hv1 : (edgeOrient G e).1 = v := by
          unfold layerVert at h1; simp [hseg0] at h1; exact h1.symm
        let w := (edgeOrient G e).2
        have hvw : G.Adj v w := hv1 ▸ edgeOrient_adj G e
        have he_eq : (⟨s(v, w), hvw⟩ : G.edgeSet) = e := Subtype.ext (by dsimp only; rw [← hv1]; exact edgeOrient_eq G e)
        refine mem_image.mpr ⟨⟨w, mem_filter.mpr ⟨mem_univ _, hvw⟩⟩, mem_attach _ _, ?_⟩
        dsimp only
        rw [he_eq]; simp only [hv1, ite_true]
        rw [h2]; congr 1; exact Fin.ext (by dsimp only; omega)
      · have hsegq : seg.1 + 1 = qConst := by
          by_contra hneq
          unfold layerVert at h1; simp [hneq] at h1
        have hv2 : (edgeOrient G e).2 = v := by
          have hq0 : qConst ≠ 0 := by omega
          unfold layerVert at h1; simp [hsegq, hq0] at h1; exact h1.symm
        let w := (edgeOrient G e).1
        have hvw : G.Adj v w := (hv2 ▸ edgeOrient_adj G e).symm
        have he_eq : (⟨s(v, w), hvw⟩ : G.edgeSet) = e :=
          Subtype.ext (by dsimp only; rw [Sym2.eq_swap, ← hv2]; exact edgeOrient_eq G e)
        have hne1 : (edgeOrient G e).1 ≠ v := by rw [← hv2]; exact edgeOrient_ne G e
        refine mem_image.mpr ⟨⟨w, mem_filter.mpr ⟨mem_univ _, hvw⟩⟩, mem_attach _ _, ?_⟩
        dsimp only
        rw [he_eq]; simp only [hne1, ite_false]
        rw [h2]; congr 1; exact Fin.ext (by dsimp only; omega)
    calc (univ.filter fun y => (subGraph G).Adj (Sum.inl v) y).card
        ≤ _ := card_le_card hnbr_sub
      _ ≤ (univ.filter fun w => G.Adj v w).attach.card := card_image_le
      _ = (univ.filter fun w => G.Adj v w).card := card_attach
      _ ≤ 200 := hdeg v
  · -- Internal vertex `Sum.inr (e, r)` has ONLY 2 neighbors: `layerVert G e ⟨r.1, _⟩` and `layerVert G e ⟨r.1 + 2, _⟩`!
    have hnbr_sub : (univ.filter fun y => (subGraph G).Adj (Sum.inr (e, r)) y) ⊆
        {layerVert G e ⟨r.1, by omega⟩, layerVert G e ⟨r.1 + 2, by omega⟩} := by
      intro y hy
      rcases (mem_filter.mp hy).2 with ⟨e', seg, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
      · have hne0 : seg.1 ≠ 0 := by intro h0; unfold layerVert at h1; simp [h0] at h1
        have hneq : seg.1 ≠ qConst := by omega
        unfold layerVert at h1; simp only [hne0, hneq, dite_false, Sum.inr.injEq, Prod.mk.injEq] at h1
        obtain ⟨heq, hreq⟩ := h1
        subst heq
        have hseg : seg.1 = r.1 + 1 := by
          have := congrArg Fin.val hreq; dsimp only at this; omega
        rw [mem_insert, mem_singleton]; right; rw [h2]; congr 1; exact Fin.ext (by dsimp only; omega)
      · have hne0 : seg.1 + 1 ≠ 0 := by omega
        have hneq : seg.1 + 1 ≠ qConst := by
          intro hq; have hq0 : qConst ≠ 0 := by omega
          unfold layerVert at h1; simp [hq, hq0] at h1
        unfold layerVert at h1; simp only [hne0, hneq, dite_false, Sum.inr.injEq, Prod.mk.injEq] at h1
        obtain ⟨heq, hreq⟩ := h1
        subst heq
        have hseg : seg.1 = r.1 := by
          have := congrArg Fin.val hreq; dsimp only at this; omega
        rw [mem_insert, mem_singleton]; left; rw [h2]; congr 1; exact Fin.ext (by dsimp only; omega)
    exact (card_le_card hnbr_sub).trans ((card_le_two).trans (by norm_num))

/-- Exact two-neighbor characterization of an internal vertex in `subGraph G`. -/
theorem subGraph_internal_neighbors {V : Type} (G : SimpleGraph V)
    (e : G.edgeSet) (r : Fin (qConst - 1)) (y : SubVert G) :
    (subGraph G).Adj (Sum.inr (e, r)) y ↔
      y = layerVert G e ⟨r.1, by omega⟩ ∨ y = layerVert G e ⟨r.1 + 2, by omega⟩ := by
  have hq4 := qConst_ge_four
  have hlayer : layerVert G e ⟨r.1 + 1, by omega⟩ = Sum.inr (e, r) := by
    simp only [layerVert, Nat.add_eq_zero_iff, one_ne_zero, and_false, dite_false,
      show r.1 + 1 ≠ qConst by omega, Nat.add_sub_cancel]
  constructor
  · rintro ⟨e', seg, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
    · have hne0 : seg.1 ≠ 0 := by intro h0; unfold layerVert at h1; simp [h0] at h1
      have hneq : seg.1 ≠ qConst := by omega
      unfold layerVert at h1; simp only [hne0, hneq, dite_false, Sum.inr.injEq, Prod.mk.injEq] at h1
      obtain ⟨rfl, hreq⟩ := h1
      have hseg : seg.1 = r.1 + 1 := by
        have := congrArg Fin.val hreq; dsimp only at this; omega
      right; rw [h2]; congr 1; exact Fin.ext (by dsimp only; omega)
    · have hne0 : seg.1 + 1 ≠ 0 := by omega
      have hneq : seg.1 + 1 ≠ qConst := by
        intro hq; have hq0 : qConst ≠ 0 := by omega
        unfold layerVert at h1; simp [hq, hq0] at h1
      unfold layerVert at h1; simp only [hne0, hneq, dite_false, Sum.inr.injEq, Prod.mk.injEq] at h1
      obtain ⟨rfl, hreq⟩ := h1
      have hseg : seg.1 = r.1 := by
        have := congrArg Fin.val hreq; dsimp only at this; omega
      left; rw [h2]; congr 1; exact Fin.ext (by dsimp only; omega)
  · rintro (rfl | rfl)
    · refine ⟨e, ⟨r.1, by omega⟩, Or.inr ⟨hlayer.symm, rfl⟩⟩
    · refine ⟨e, ⟨r.1 + 1, by omega⟩, Or.inl ⟨hlayer.symm, rfl⟩⟩

theorem layerVert_inj_on_edge {V : Type} (G : SimpleGraph V) (e : G.edgeSet)
    (k₁ k₂ : Fin (qConst + 1)) (h : layerVert G e k₁ = layerVert G e k₂) : k₁ = k₂ := by
  unfold layerVert at h
  have hne := edgeOrient_ne G e
  have hq4 := qConst_ge_four
  split_ifs at h <;>
    first
    | exact Fin.ext (by omega)
    | exact (hne (Sum.inl.inj h)).elim
    | exact (hne (Sum.inl.inj h).symm).elim
    | cases h
    | (have hv := congrArg Fin.val (Prod.mk.inj (Sum.inr.inj h)).2; dsimp only at hv; exact Fin.ext (by omega))

/-- **Subdivision Sparsity Lemma** (`main.tex` §7.1):
if every nonempty subset `S` of `G` with `|S| ≤ |W|` satisfies `L * |E_G(S)| ≤ (L + 4096) * (|S| - 1)`,
then `W` in `subGraph G` satisfies `L * |E_{subGraph G}(W)| ≤ (L + 4096) * (|W| - 1)`. -/
theorem subGraph_sparse_of_parent_sparse {V : Type} [Fintype V] (G : SimpleGraph V) (L : ℕ) :
    ∀ n : ℕ, ∀ W : Finset (SubVert G), W.card = n → W.Nonempty →
      (∀ S : Finset V, S.Nonempty → S.card ≤ W.card →
        L * (univ.filter fun e : G.edgeSet => ∀ v ∈ e.1, v ∈ S).card ≤ (L + 4096) * (S.card - 1)) →
      L * (univ.filter fun e : (subGraph G).edgeSet => ∀ v ∈ e.1, v ∈ W).card ≤ (L + 4096) * (W.card - 1) := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro W hWcard hWne hparent
    have hq4 := qConst_ge_four
    let EW : Finset (subGraph G).edgeSet := univ.filter fun e => ∀ v ∈ e.1, v ∈ W
    by_cases hcard1 : W.card ≤ 1
    · -- No edges inside a singleton!
      have hEW0 : EW = ∅ := by
        ext ⟨p, hp⟩
        simp only [EW, mem_filter, mem_univ, true_and, notMem_empty, iff_false]
        induction p using Sym2.ind with
        | _ a b =>
          intro hall
          have ha : a ∈ W := hall a (by simp)
          have hb : b ∈ W := hall b (by simp)
          exact (subGraph G).ne_of_adj hp (Finset.card_le_one.mp hcard1 a ha b hb)
      rw [show (univ.filter fun e : (subGraph G).edgeSet => ∀ v ∈ e.1, v ∈ W) = EW from rfl, hEW0, card_empty]
      simp
    push Not at hcard1
    by_cases hleaf : ∃ x ∈ W, (W.filter fun y => (subGraph G).Adj x y).card ≤ 1
    · -- Prune a vertex `x ∈ W` of degree `≤ 1` in `W`!
      obtain ⟨x, hxW, hxdeg⟩ := hleaf
      let W' := W.erase x
      have hW'_card : W'.card = W.card - 1 := card_erase_of_mem hxW
      have hW'_ne : W'.Nonempty := Finset.card_pos.mp (by omega)
      have hih := ih W'.card (by omega) W' rfl hW'_ne
        (fun S hSne hSc => hparent S hSne (hSc.trans (by omega)))
      let EW' : Finset (subGraph G).edgeSet := univ.filter fun e => ∀ v ∈ e.1, v ∈ W'
      have hsub_diff : EW \ EW' ⊆ (W.filter fun y => (subGraph G).Adj x y).attach.image
          (fun y => ⟨s(x, y.1), (subGraph G).mem_edgeSet.mpr (mem_filter.mp y.2).2⟩) := by
        intro e he
        obtain ⟨heW, heW'⟩ := mem_sdiff.mp he
        have hallW : ∀ v ∈ e.1, v ∈ W := (mem_filter.mp heW).2
        have hnotW' : ¬ ∀ v ∈ e.1, v ∈ W' := fun h => heW' (mem_filter.mpr ⟨mem_univ _, h⟩)
        push Not at hnotW'
        obtain ⟨u, hue, huW'⟩ := hnotW'
        have hux : u = x := by
          have huW := hallW u hue
          by_contra hne; exact huW' (mem_erase.mpr ⟨hne, huW⟩)
        subst hux
        rcases e with ⟨p, hp⟩
        induction p using Sym2.ind with
        | _ a b =>
          rcases Sym2.mem_iff.mp hue with rfl | rfl
          · have hbW : b ∈ W := hallW b (by simp)
            exact mem_image.mpr ⟨⟨b, mem_filter.mpr ⟨hbW, hp⟩⟩, mem_attach _ _, rfl⟩
          · have haW : a ∈ W := hallW a (by simp)
            exact mem_image.mpr ⟨⟨a, mem_filter.mpr ⟨haW, hp.symm⟩⟩, mem_attach _ _, Subtype.ext Sym2.eq_swap⟩
      have hdiff_le : (EW \ EW').card ≤ 1 :=
        (card_le_card hsub_diff).trans (card_image_le.trans (by rw [card_attach]; exact hxdeg))
      have hEW_le : EW.card ≤ EW'.card + 1 := by
        have hsub : EW ⊆ EW' ∪ (EW \ EW') := fun e he => by
          by_cases h : e ∈ EW'
          · exact mem_union_left _ h
          · exact mem_union_right _ (mem_sdiff.mpr ⟨he, h⟩)
        exact (card_le_card hsub).trans ((card_union_le _ _).trans (Nat.add_le_add_left hdiff_le _))
      have h1 : L * EW.card ≤ L * EW'.card + L := by
        calc L * EW.card ≤ L * (EW'.card + 1) := Nat.mul_le_mul_left L hEW_le
          _ = L * EW'.card + L := by ring
      have h2 : (L + 4096) * (W'.card - 1) + (L + 4096) = (L + 4096) * (W.card - 1) := by
        have hW'1 : 1 ≤ W'.card := by omega
        have : (W'.card - 1) + 1 = W.card - 1 := by omega
        rw [← this]; ring
      change L * EW.card ≤ (L + 4096) * (W.card - 1)
      have hih' : L * EW'.card ≤ (L + 4096) * (W'.card - 1) := hih
      calc L * EW.card ≤ L * EW'.card + L := h1
        _ ≤ (L + 4096) * (W'.card - 1) + (L + 4096) := Nat.add_le_add hih' (by omega)
        _ = (L + 4096) * (W.card - 1) := h2
    · -- Minimum degree in `W` is at least `2`! Every internal vertex in `W` forces its FULL edge into `W`!
      push Not at hleaf
      have hfull_edge : ∀ (e : G.edgeSet) (r : Fin (qConst - 1)), Sum.inr (e, r) ∈ W →
          ∀ k : Fin (qConst + 1), layerVert G e k ∈ W := by
        intro e r hrW
        have hstep_both : ∀ r' : Fin (qConst - 1), Sum.inr (e, r') ∈ W →
            layerVert G e ⟨r'.1, by omega⟩ ∈ W ∧ layerVert G e ⟨r'.1 + 2, by omega⟩ ∈ W := by
          intro r' hr'
          have hdeg2 : 2 ≤ (W.filter fun y => (subGraph G).Adj (Sum.inr (e, r')) y).card := hleaf _ hr'
          have hsub2 : (W.filter fun y => (subGraph G).Adj (Sum.inr (e, r')) y) ⊆
              {layerVert G e ⟨r'.1, by omega⟩, layerVert G e ⟨r'.1 + 2, by omega⟩} := by
            intro y hy
            rcases (subGraph_internal_neighbors G e r' y).mp (mem_filter.mp hy).2 with rfl | rfl <;> simp
          have hne_lr : layerVert G e ⟨r'.1, by omega⟩ ≠ layerVert G e ⟨r'.1 + 2, by omega⟩ := fun h => by
            have := congrArg Fin.val (layerVert_inj_on_edge G e _ _ h); dsimp only at this; omega
          have heq2 : (W.filter fun y => (subGraph G).Adj (Sum.inr (e, r')) y) =
              {layerVert G e ⟨r'.1, by omega⟩, layerVert G e ⟨r'.1 + 2, by omega⟩} :=
            Finset.eq_of_subset_of_card_le hsub2 (by rw [card_pair hne_lr]; exact hdeg2)
          have h1 : layerVert G e ⟨r'.1, by omega⟩ ∈ W.filter fun y => (subGraph G).Adj (Sum.inr (e, r')) y := by
            rw [heq2]; simp
          have h2 : layerVert G e ⟨r'.1 + 2, by omega⟩ ∈ W.filter fun y => (subGraph G).Adj (Sum.inr (e, r')) y := by
            rw [heq2]; simp
          exact ⟨(mem_filter.mp h1).1, (mem_filter.mp h2).1⟩
        have hup : ∀ d : ℕ, (hd : r.1 + 1 + d ≤ qConst) → layerVert G e ⟨r.1 + 1 + d, by omega⟩ ∈ W := by
          intro d
          induction d with
          | zero =>
            intro _
            have hl : layerVert G e ⟨r.1 + 1 + 0, by omega⟩ = Sum.inr (e, r) := by
              simp only [layerVert, Nat.add_zero, Nat.add_eq_zero_iff, one_ne_zero, and_false, dite_false,
                show r.1 + 1 ≠ qConst by omega, Nat.add_sub_cancel]
            rwa [hl]
          | succ d ihd =>
            intro hd
            have hprev := ihd (by omega)
            have hlt_q : r.1 + 1 + d < qConst := by omega
            have hgt_0 : 0 < r.1 + 1 + d := by omega
            let r' : Fin (qConst - 1) := ⟨r.1 + d, by omega⟩
            have hl : layerVert G e ⟨r.1 + 1 + d, by omega⟩ = Sum.inr (e, r') := by
              simp only [layerVert, show r.1 + 1 + d ≠ 0 by omega, show r.1 + 1 + d ≠ qConst by omega,
                dite_false, r']
              congr 2; exact Fin.ext (by dsimp only; omega)
            rw [hl] at hprev
            have hnext := (hstep_both r' hprev).2
            have hidx : (⟨r'.1 + 2, by omega⟩ : Fin (qConst + 1)) = ⟨r.1 + 1 + (d + 1), by omega⟩ :=
              Fin.ext (by dsimp only [r']; omega)
            rwa [hidx] at hnext
        have hdn : ∀ d : ℕ, (hd : d ≤ r.1 + 1) → layerVert G e ⟨r.1 + 1 - d, by omega⟩ ∈ W := by
          intro d
          induction d with
          | zero =>
            intro _
            have hl : layerVert G e ⟨r.1 + 1 - 0, by omega⟩ = Sum.inr (e, r) := by
              simp only [layerVert, Nat.sub_zero, Nat.add_eq_zero_iff, one_ne_zero, and_false, dite_false,
                show r.1 + 1 ≠ qConst by omega, Nat.add_sub_cancel]
            rwa [hl]
          | succ d ihd =>
            intro hd
            have hprev := ihd (by omega)
            have hgt0 : 0 < r.1 + 1 - d := by omega
            have hltq : r.1 + 1 - d < qConst := by omega
            let r' : Fin (qConst - 1) := ⟨r.1 - d, by omega⟩
            have hl : layerVert G e ⟨r.1 + 1 - d, by omega⟩ = Sum.inr (e, r') := by
              simp only [layerVert, show r.1 + 1 - d ≠ 0 by omega, show r.1 + 1 - d ≠ qConst by omega,
                dite_false, r']
              congr 2; exact Fin.ext (by dsimp only; omega)
            rw [hl] at hprev
            have hnext := (hstep_both r' hprev).1
            have hidx : (⟨r'.1, by omega⟩ : Fin (qConst + 1)) = ⟨r.1 + 1 - (d + 1), by omega⟩ :=
              Fin.ext (by dsimp only [r']; omega)
            rwa [hidx] at hnext
        intro k
        by_cases hle : r.1 + 1 ≤ k.1
        · have h := hup (k.1 - (r.1 + 1)) (by omega)
          have hidx : (⟨r.1 + 1 + (k.1 - (r.1 + 1)), by omega⟩ : Fin (qConst + 1)) = k :=
            Fin.ext (by dsimp only; omega)
          rwa [hidx] at h
        · have h := hdn (r.1 + 1 - k.1) (by omega)
          have hidx : (⟨r.1 + 1 - (r.1 + 1 - k.1), by omega⟩ : Fin (qConst + 1)) = k :=
            Fin.ext (by dsimp only; omega)
          rwa [hidx] at h
      let S : Finset V := univ.filter fun v => Sum.inl v ∈ W
      let Efull : Finset G.edgeSet := univ.filter fun e => ∃ r : Fin (qConst - 1), Sum.inr (e, r) ∈ W
      -- 1. Every `e ∈ Efull` has BOTH corner endpoints in `S`!
      have hEfull_sub : Efull ⊆ univ.filter fun e : G.edgeSet => ∀ v ∈ e.1, v ∈ S := by
        intro e he
        obtain ⟨r, hrW⟩ := (mem_filter.mp he).2
        refine mem_filter.mpr ⟨mem_univ _, fun v hv => ?_⟩
        rw [← edgeOrient_eq G e, Sym2.mem_iff] at hv
        refine mem_filter.mpr ⟨mem_univ _, ?_⟩
        rcases hv with rfl | rfl
        · have h0 := hfull_edge e r hrW ⟨0, by omega⟩
          simpa [layerVert] using h0
        · have hq := hfull_edge e r hrW ⟨qConst, by omega⟩
          simpa [layerVert, show qConst ≠ 0 by omega] using hq
      -- 2. Exact vertex count: `W.card = S.card + (qConst - 1) * Efull.card`!
      have hW_split : W = S.image Sum.inl ∪ (Efull ×ˢ (univ : Finset (Fin (qConst - 1)))).image Sum.inr := by
        ext x
        rcases x with v | ⟨e, r⟩
        · simp [S]
        · simp only [mem_union, mem_image, mem_product, mem_univ, and_true,
            Sum.inr.injEq, reduceCtorEq, and_false, exists_false, false_or, exists_eq_right]
          simp only [Efull, mem_filter, mem_univ, true_and]
          exact ⟨fun h => ⟨r, h⟩, fun ⟨r', hr'⟩ => by
            have h := hfull_edge e r' hr' ⟨r.1 + 1, by omega⟩
            simpa [layerVert, show r.1 + 1 ≠ 0 by omega, show r.1 + 1 ≠ qConst by omega] using h⟩
      have hW_disj : Disjoint (S.image Sum.inl)
          ((Efull ×ˢ (univ : Finset (Fin (qConst - 1)))).image Sum.inr) := by
        rw [Finset.disjoint_left]; intro x h1 h2
        rcases mem_image.mp h1 with ⟨_, _, rfl⟩
        rcases mem_image.mp h2 with ⟨_, _, h⟩; cases h
      have hW_count : W.card = S.card + (qConst - 1) * Efull.card := by
        rw [hW_split, card_union_of_disjoint hW_disj,
          card_image_of_injective _ Sum.inl_injective,
          card_image_of_injective _ Sum.inr_injective,
          card_product, card_univ, Fintype.card_fin, mul_comm]
      -- 3. Edge count: `EW.card ≤ qConst * Efull.card`!
      have hEW_sub : EW ⊆ (Efull ×ˢ (univ : Finset (Fin qConst))).image (fun p =>
          ⟨s(layerVert G p.1 ⟨p.2.1, by omega⟩, layerVert G p.1 ⟨p.2.1 + 1, by omega⟩),
            ⟨p.1, p.2, Or.inl ⟨rfl, rfl⟩⟩⟩) := by
        intro eW heW
        have hallW := (mem_filter.mp heW).2
        rcases eW with ⟨p, hp⟩
        induction p using Sym2.ind with
        | _ a b =>
          rcases hp with ⟨e, seg, ⟨ha, hb⟩ | ⟨ha, hb⟩⟩
          · have haW : layerVert G e ⟨seg.1, by omega⟩ ∈ W := ha ▸ hallW a (by simp)
            have hbW : layerVert G e ⟨seg.1 + 1, by omega⟩ ∈ W := hb ▸ hallW b (by simp)
            have he_full : e ∈ Efull := by
              by_cases h0 : seg.1 = 0
              · refine mem_filter.mpr ⟨mem_univ _, ⟨0, by omega⟩, ?_⟩
                have hl : layerVert G e ⟨seg.1 + 1, by omega⟩ = Sum.inr (e, ⟨0, by omega⟩) := by
                  simp [layerVert, h0, show 1 ≠ qConst by omega]
                rwa [← hl]
              · refine mem_filter.mpr ⟨mem_univ _, ⟨seg.1 - 1, by omega⟩, ?_⟩
                have hl : layerVert G e ⟨seg.1, by omega⟩ = Sum.inr (e, ⟨seg.1 - 1, by omega⟩) := by
                  simp [layerVert, h0, show seg.1 ≠ qConst by omega]
                rwa [← hl]
            exact mem_image.mpr ⟨(e, seg), mem_product.mpr ⟨he_full, mem_univ _⟩,
              Subtype.ext (by dsimp only at ha hb ⊢; rw [ha, hb])⟩
          · have haW : layerVert G e ⟨seg.1 + 1, by omega⟩ ∈ W := ha ▸ hallW a (by simp)
            have hbW : layerVert G e ⟨seg.1, by omega⟩ ∈ W := hb ▸ hallW b (by simp)
            have he_full : e ∈ Efull := by
              by_cases h0 : seg.1 = 0
              · refine mem_filter.mpr ⟨mem_univ _, ⟨0, by omega⟩, ?_⟩
                have hl : layerVert G e ⟨seg.1 + 1, by omega⟩ = Sum.inr (e, ⟨0, by omega⟩) := by
                  simp [layerVert, h0, show 1 ≠ qConst by omega]
                rwa [← hl]
              · refine mem_filter.mpr ⟨mem_univ _, ⟨seg.1 - 1, by omega⟩, ?_⟩
                have hl : layerVert G e ⟨seg.1, by omega⟩ = Sum.inr (e, ⟨seg.1 - 1, by omega⟩) := by
                  simp [layerVert, h0, show seg.1 ≠ qConst by omega]
                rwa [← hl]
            exact mem_image.mpr ⟨(e, seg), mem_product.mpr ⟨he_full, mem_univ _⟩,
              Subtype.ext (by dsimp only at ha hb ⊢; rw [ha, hb, Sym2.eq_swap])⟩
      have hEW_le : EW.card ≤ qConst * Efull.card := by
        calc EW.card ≤ _ := card_le_card hEW_sub
          _ ≤ (Efull ×ˢ (univ : Finset (Fin qConst))).card := card_image_le
          _ = qConst * Efull.card := by rw [card_product, card_univ, Fintype.card_fin, mul_comm]
      -- 4. `S` is nonempty (because `W` is nonempty and every vertex has degree `≥ 2` ⇒ `EW` nonempty ⇒ `Efull` nonempty)!
      have hS_ne : S.Nonempty := by
        obtain ⟨x₀, hx₀⟩ := hWne
        have hdeg0 : 2 ≤ (W.filter fun y => (subGraph G).Adj x₀ y).card := hleaf x₀ hx₀
        obtain ⟨y₀, hy₀⟩ := Finset.card_pos.mp (by omega : 0 < (W.filter fun y => (subGraph G).Adj x₀ y).card)
        have he_in : (⟨s(x₀, y₀), (mem_filter.mp hy₀).2⟩ : (subGraph G).edgeSet) ∈ EW := by
          refine mem_filter.mpr ⟨mem_univ _, fun v hv => ?_⟩
          rcases Sym2.mem_iff.mp hv with rfl | rfl
          · exact hx₀
          · exact (mem_filter.mp hy₀).1
        have hEf_pos : 0 < Efull.card := by
          have : 0 < EW.card := Finset.card_pos.mpr ⟨_, he_in⟩
          by_contra h0; push Not at h0
          have hEf0 : Efull.card = 0 := Nat.eq_zero_of_le_zero h0
          rw [hEf0, mul_zero] at hEW_le; omega
        obtain ⟨e₀, he₀⟩ := Finset.card_pos.mp hEf_pos
        have he0S := (mem_filter.mp (hEfull_sub he₀)).2
        exact ⟨(edgeOrient G e₀).1, he0S _ (by rw [← edgeOrient_eq G e₀]; simp)⟩
      -- 5. Apply parent sparsity to `S` and add `(qConst - 1) * Efull.card`!
      have hpar := hparent S hS_ne (by omega)
      have hEf_par : L * Efull.card ≤ (L + 4096) * (S.card - 1) :=
        (Nat.mul_le_mul_left L (card_le_card hEfull_sub)).trans hpar
      have hS1 : 1 ≤ S.card := Finset.card_pos.mpr hS_ne
      change L * EW.card ≤ (L + 4096) * (W.card - 1)
      calc L * EW.card
          ≤ L * (qConst * Efull.card) := Nat.mul_le_mul_left L hEW_le
        _ = L * Efull.card + L * ((qConst - 1) * Efull.card) := by
            have hq1 : qConst = 1 + (qConst - 1) := by omega
            calc L * (qConst * Efull.card) = L * ((1 + (qConst - 1)) * Efull.card) := by rw [← hq1]
              _ = L * Efull.card + L * ((qConst - 1) * Efull.card) := by ring
        _ ≤ (L + 4096) * (S.card - 1) + (L + 4096) * ((qConst - 1) * Efull.card) :=
            Nat.add_le_add hEf_par (Nat.mul_le_mul_right _ (by omega))
        _ = (L + 4096) * ((S.card - 1) + (qConst - 1) * Efull.card) := by ring
        _ = (L + 4096) * (W.card - 1) := by congr 1; omega

end BallBoundsAndSubSparsity

/-! ### Iterated Upward Rounding `G_{k + m} ↦ G_k` (`eq:expected`, `eq:det`) -/

section IteratedRounding

instance : Nonempty (Fin qConst) := ⟨⟨0, by have := qConst_ge_four; omega⟩⟩

/-- Single-step upward rounding function `stepRound L hL k : Fin qConst → (towerLevel L hL (k+1)).V → (towerLevel L hL k).V`. -/
def stepRound (L : ℕ) (hL : 5000 ≤ L) (k : ℕ) (τ : Fin qConst)
    (x : (towerLevel L hL (k + 1)).V) : (towerLevel L hL k).V :=
  roundSub (towerLevel L hL k).G τ (Equiv.cast (towerStep L hL k).child_V_eq x).1

theorem stepResult_dist_eq {L : ℕ} {parent : LevelData L} (st : StepResult L parent)
    (x y : st.child.V) :
    st.child.G.dist x y =
      (liftSimpleGraph (subBase parent.G parent.deg_le) st.w).dist
        (Equiv.cast st.child_V_eq x) (Equiv.cast st.child_V_eq y) := by
  cases st with
  | mk child w hVeq hGeq _ _ _ _ _ _ _ _ =>
    cases child with
    | mk V' G' _ _ _ _ VBase' proj' _ _ =>
      dsimp only at hVeq hGeq x y ⊢
      subst hVeq
      have hG' : G' = liftSimpleGraph (subBase parent.G parent.deg_le) w := hGeq
      exact congrArg (fun H : SimpleGraph (SubVert parent.G × Fin (2 ^ L)) => H.dist x y) hG'

theorem stepResult_adj_eq {L : ℕ} {parent : LevelData L} (st : StepResult L parent)
    (x y : st.child.V) :
    st.child.G.Adj x y ↔
      (liftSimpleGraph (subBase parent.G parent.deg_le) st.w).Adj
        (Equiv.cast st.child_V_eq x) (Equiv.cast st.child_V_eq y) := by
  cases st with
  | mk child w hVeq hGeq _ _ _ _ _ _ _ _ =>
    cases child with
    | mk V' G' _ _ _ _ VBase' proj' _ _ =>
      dsimp only at hVeq hGeq x y ⊢
      subst hVeq
      have hG' : G' = liftSimpleGraph (subBase parent.G parent.deg_le) w := hGeq
      exact iff_of_eq (congrArg (fun H : SimpleGraph (SubVert parent.G × Fin (2 ^ L)) => H.Adj x y) hG')

theorem stepResult_proj_eq {L : ℕ} {parent : LevelData L} (st : StepResult L parent)
    (v : st.child.V) :
    Equiv.cast st.child_VBase_eq (st.child.proj v) = (Equiv.cast st.child_V_eq v).1 := by
  cases st with
  | mk child w hVeq _ hVBeq hpeq _ _ _ _ _ _ =>
    cases child with
    | mk V' G' _ _ _ _ VBase' proj' _ _ =>
      dsimp only at hVeq hVBeq hpeq v ⊢
      subst hVeq; subst hVBeq
      exact hpeq v

theorem towerLevel_step_dist_eq (L : ℕ) (hL : 5000 ≤ L) (k : ℕ)
    (x y : (towerLevel L hL (k + 1)).V) :
    (towerLevel L hL (k + 1)).G.dist x y =
      (liftSimpleGraph (subBase (towerLevel L hL k).G (towerLevel L hL k).deg_le) (towerStep L hL k).w).dist
        (Equiv.cast (towerStep L hL k).child_V_eq x) (Equiv.cast (towerStep L hL k).child_V_eq y) :=
  stepResult_dist_eq (towerStep L hL k) x y

theorem stepRound_expected (L : ℕ) (hL : 5000 ≤ L) (k : ℕ)
    (x y : (towerLevel L hL (k + 1)).V) :
    (Law.uniform (Fin qConst)).avg (fun τ =>
      ((towerLevel L hL k).G.dist (stepRound L hL k τ x) (stepRound L hL k τ y) : ℝ)) ≤
    ((towerLevel L hL (k + 1)).G.dist x y : ℝ) / (qConst : ℝ) := by
  rw [towerLevel_step_dist_eq L hL k x y]
  exact (towerStep L hL k).round_expected
    (Equiv.cast (towerStep L hL k).child_V_eq x) (Equiv.cast (towerStep L hL k).child_V_eq y)

theorem stepRound_det (L : ℕ) (hL : 5000 ≤ L) (k : ℕ) (τ : Fin qConst)
    (x y : (towerLevel L hL (k + 1)).V) :
    qConst * (towerLevel L hL k).G.dist (stepRound L hL k τ x) (stepRound L hL k τ y) ≤
      (towerLevel L hL (k + 1)).G.dist x y + 2 * qConst ∧
    (towerLevel L hL (k + 1)).G.dist x y ≤
      qConst * (towerLevel L hL k).G.dist (stepRound L hL k τ x) (stepRound L hL k τ y) + HConst * L + 2 * qConst := by
  rw [towerLevel_step_dist_eq L hL k x y]
  exact (towerStep L hL k).round_det τ
    (Equiv.cast (towerStep L hL k).child_V_eq x) (Equiv.cast (towerStep L hL k).child_V_eq y)

/-- Iterated `m`-step random upward rounding from `towerLevel L hL (k + m)` up to `towerLevel L hL k`. -/
theorem exists_iterated_round (L : ℕ) (hL : 5000 ≤ L) (k : ℕ) :
    ∀ m : ℕ, ∃ (Ω : Type) (_ : Fintype Ω) (μ : Law Ω)
      (R : Ω → (towerLevel L hL (k + m)).V → (towerLevel L hL k).V),
      (∀ x y, μ.avg (fun ω => ((towerLevel L hL k).G.dist (R ω x) (R ω y) : ℝ)) ≤
        ((towerLevel L hL (k + m)).G.dist x y : ℝ) / ((qConst : ℝ) ^ m)) ∧
      (∀ ω x y,
        ((towerLevel L hL k).G.dist (R ω x) (R ω y) : ℝ) ≤
          ((towerLevel L hL (k + m)).G.dist x y : ℝ) / ((qConst : ℝ) ^ m) +
            2 * ∑ j ∈ Finset.range m, (((qConst : ℝ) ^ j)⁻¹)) ∧
      (∀ ω x y,
        ((towerLevel L hL (k + m)).G.dist x y : ℝ) ≤
          (qConst : ℝ) ^ m * ((towerLevel L hL k).G.dist (R ω x) (R ω y) : ℝ) +
            ((HConst * L + 2 * qConst : ℕ) : ℝ) * ∑ j ∈ Finset.range m, (qConst : ℝ) ^ j) := by
  intro m
  induction m with
  | zero =>
    refine ⟨Unit, inferInstance, Law.atom (), fun _ x => x, ?_, ?_, ?_⟩
    · intro x y; simp
    · intro _ x y; simp
    · intro _ x y; simp
  | succ m ih =>
    obtain ⟨Ω, hFΩ, μ, R, hexp, hup, hdn⟩ := ih
    let Ω' := Ω × Fin qConst
    let μ' : Law Ω' := μ.prod (Law.uniform (Fin qConst))
    let R' : Ω' → (towerLevel L hL (k + (m + 1))).V → (towerLevel L hL k).V :=
      fun ω x => R ω.1 (stepRound L hL (k + m) ω.2 x)
    have hq_pos : (0 : ℝ) < (qConst : ℝ) := by have := qConst_ge_four; positivity
    have hqm_pos : (0 : ℝ) < (qConst : ℝ) ^ m := by
      have : (0 : ℝ) < (qConst : ℝ) := by have := qConst_ge_four; positivity
      exact pow_pos this m
    refine ⟨Ω', inferInstance, μ', R', ?_, ?_, ?_⟩
    · intro x y
      have hswap : μ'.avg (fun ω => ((towerLevel L hL k).G.dist (R' ω x) (R' ω y) : ℝ)) =
          (Law.uniform (Fin qConst)).avg (fun τ =>
            μ.avg (fun ω1 => ((towerLevel L hL k).G.dist (R ω1 (stepRound L hL (k + m) τ x))
              (R ω1 (stepRound L hL (k + m) τ y)) : ℝ))) := by
        dsimp only [μ', R']
        rw [Law.prod_avg, Law.avg, Law.avg]
        simp_rw [Law.avg, Finset.mul_sum]
        rw [Finset.sum_comm]
        apply sum_congr rfl; intro τ _; apply sum_congr rfl; intro ω1 _; ring
      calc μ'.avg (fun ω => ((towerLevel L hL k).G.dist (R' ω x) (R' ω y) : ℝ))
          = (Law.uniform (Fin qConst)).avg (fun τ =>
              μ.avg (fun ω1 => ((towerLevel L hL k).G.dist (R ω1 (stepRound L hL (k + m) τ x))
                (R ω1 (stepRound L hL (k + m) τ y)) : ℝ))) := hswap
        _ ≤ (Law.uniform (Fin qConst)).avg (fun τ =>
              ((towerLevel L hL (k + m)).G.dist (stepRound L hL (k + m) τ x)
                (stepRound L hL (k + m) τ y) : ℝ) / ((qConst : ℝ) ^ m)) :=
              (Law.uniform _).mono fun τ => hexp _ _
        _ = ((Law.uniform (Fin qConst)).avg (fun τ =>
              ((towerLevel L hL (k + m)).G.dist (stepRound L hL (k + m) τ x)
                (stepRound L hL (k + m) τ y) : ℝ))) / ((qConst : ℝ) ^ m) :=
              Law.div _ _ _
        _ ≤ (((towerLevel L hL (k + m + 1)).G.dist x y : ℝ) / (qConst : ℝ)) / ((qConst : ℝ) ^ m) :=
              div_le_div_of_nonneg_right (stepRound_expected L hL (k + m) x y) hqm_pos.le
        _ = ((towerLevel L hL (k + (m + 1))).G.dist x y : ℝ) / ((qConst : ℝ) ^ (m + 1)) := by
              rw [div_div, ← pow_succ']; rfl
    · intro ω x y
      have h1 := hup ω.1 (stepRound L hL (k + m) ω.2 x) (stepRound L hL (k + m) ω.2 y)
      have hstep := (stepRound_det L hL (k + m) ω.2 x y).1
      have hstepR : ((towerLevel L hL (k + m)).G.dist (stepRound L hL (k + m) ω.2 x)
            (stepRound L hL (k + m) ω.2 y) : ℝ) ≤
          ((towerLevel L hL (k + (m + 1))).G.dist x y : ℝ) / (qConst : ℝ) + 2 := by
        have h2 : (qConst : ℝ) * ((towerLevel L hL (k + m)).G.dist (stepRound L hL (k + m) ω.2 x)
              (stepRound L hL (k + m) ω.2 y) : ℝ) ≤
            ((towerLevel L hL (k + (m + 1))).G.dist x y : ℝ) + 2 * (qConst : ℝ) := by exact_mod_cast hstep
        rw [← mul_le_mul_iff_right₀ hq_pos]
        have : (qConst : ℝ) * (((towerLevel L hL (k + (m + 1))).G.dist x y : ℝ) / (qConst : ℝ) + 2) =
            ((towerLevel L hL (k + (m + 1))).G.dist x y : ℝ) + 2 * (qConst : ℝ) := by
          field_simp [hq_pos.ne']
        linarith
      have hdiv := div_le_div_of_nonneg_right hstepR hqm_pos.le
      have hrew : (((towerLevel L hL (k + (m + 1))).G.dist x y : ℝ) / (qConst : ℝ) + 2) / ((qConst : ℝ) ^ m) =
          ((towerLevel L hL (k + (m + 1))).G.dist x y : ℝ) / ((qConst : ℝ) ^ (m + 1)) +
            2 * (((qConst : ℝ) ^ m)⁻¹) := by
        rw [add_div, div_div, ← pow_succ', show (2 : ℝ) / (qConst : ℝ) ^ m = 2 * ((qConst : ℝ) ^ m)⁻¹ from div_eq_mul_inv _ _]
      rw [Finset.sum_range_succ, mul_add]
      linarith
    · intro ω x y
      have h1 := hdn ω.1 (stepRound L hL (k + m) ω.2 x) (stepRound L hL (k + m) ω.2 y)
      have hstep := (stepRound_det L hL (k + m) ω.2 x y).2
      have hstep' : (towerLevel L hL (k + (m + 1))).G.dist x y ≤
          qConst * (towerLevel L hL (k + m)).G.dist (stepRound L hL (k + m) ω.2 x)
            (stepRound L hL (k + m) ω.2 y) + (HConst * L + 2 * qConst) := by
        have hassoc := Nat.add_assoc (qConst * (towerLevel L hL (k + m)).G.dist
          (stepRound L hL (k + m) ω.2 x) (stepRound L hL (k + m) ω.2 y)) (HConst * L) (2 * qConst)
        exact hstep.trans_eq hassoc
      have hstepR : ((towerLevel L hL (k + (m + 1))).G.dist x y : ℝ) ≤
          (qConst : ℝ) * ((towerLevel L hL (k + m)).G.dist (stepRound L hL (k + m) ω.2 x)
            (stepRound L hL (k + m) ω.2 y) : ℝ) + ((HConst * L + 2 * qConst : ℕ) : ℝ) := by
        exact_mod_cast hstep'
      have hmul := mul_le_mul_of_nonneg_left h1 hq_pos.le
      have hsum : (qConst : ℝ) * ∑ j ∈ Finset.range m, (qConst : ℝ) ^ j + 1 =
          ∑ j ∈ Finset.range (m + 1), (qConst : ℝ) ^ j := by
        rw [Finset.sum_range_succ', Finset.mul_sum]
        have : ∑ j ∈ Finset.range m, (qConst : ℝ) * (qConst : ℝ) ^ j =
            ∑ j ∈ Finset.range m, (qConst : ℝ) ^ (j + 1) :=
          sum_congr rfl fun j _ => (pow_succ' _ _).symm
        rw [this, pow_zero]
      have hpow : (qConst : ℝ) * ((qConst : ℝ) ^ m *
            ((towerLevel L hL k).G.dist (R' ω x) (R' ω y) : ℝ)) =
          (qConst : ℝ) ^ (m + 1) * ((towerLevel L hL k).G.dist (R' ω x) (R' ω y) : ℝ) := by
        rw [pow_succ']; ring
      have hR'eq : R' ω x = R ω.1 (stepRound L hL (k + m) ω.2 x) ∧
          R' ω y = R ω.1 (stepRound L hL (k + m) ω.2 y) := ⟨rfl, rfl⟩
      rw [← hR'eq.1, ← hR'eq.2] at hmul
      calc ((towerLevel L hL (k + (m + 1))).G.dist x y : ℝ)
          ≤ (qConst : ℝ) * ((towerLevel L hL (k + m)).G.dist (stepRound L hL (k + m) ω.2 x)
              (stepRound L hL (k + m) ω.2 y) : ℝ) + ((HConst * L + 2 * qConst : ℕ) : ℝ) := hstepR
        _ ≤ (qConst : ℝ) * ((qConst : ℝ) ^ m * ((towerLevel L hL k).G.dist (R' ω x) (R' ω y) : ℝ) +
              ((HConst * L + 2 * qConst : ℕ) : ℝ) * ∑ j ∈ Finset.range m, (qConst : ℝ) ^ j) +
              ((HConst * L + 2 * qConst : ℕ) : ℝ) := add_le_add hmul le_rfl
        _ = (qConst : ℝ) ^ (m + 1) * ((towerLevel L hL k).G.dist (R' ω x) (R' ω y) : ℝ) +
              ((HConst * L + 2 * qConst : ℕ) : ℝ) *
                ((qConst : ℝ) * ∑ j ∈ Finset.range m, (qConst : ℝ) ^ j + 1) := by
              rw [mul_add, hpow]; ring
        _ = (qConst : ℝ) ^ (m + 1) * ((towerLevel L hL k).G.dist (R' ω x) (R' ω y) : ℝ) +
              ((HConst * L + 2 * qConst : ℕ) : ℝ) * ∑ j ∈ Finset.range (m + 1), (qConst : ℝ) ^ j := by
              rw [hsum]

theorem inv_qConst_geom_sum_le (m : ℕ) :
    2 * ∑ j ∈ Finset.range m, (((qConst : ℝ) ^ j)⁻¹) ≤ 3 := by
  have hq4 : (4 : ℝ) ≤ (qConst : ℝ) := by exact_mod_cast qConst_ge_four
  have hinv_eq : ∀ j : ℕ, (((qConst : ℝ) ^ j)⁻¹) = ((qConst : ℝ)⁻¹) ^ j := fun j => (inv_pow _ j).symm
  simp_rw [hinv_eq]
  rw [geom_sum_eq (by
    have : (qConst : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
    exact this.ne)]
  have hpow0 : 0 ≤ ((qConst : ℝ)⁻¹) ^ m := by positivity
  have hden : 0 < 1 - (qConst : ℝ)⁻¹ := by
    have : (qConst : ℝ)⁻¹ ≤ 1 / 4 := by rw [inv_eq_one_div]; exact one_div_le_one_div_of_le (by norm_num) hq4
    linarith
  have h1 : (((qConst : ℝ)⁻¹) ^ m - 1) / ((qConst : ℝ)⁻¹ - 1) =
      (1 - ((qConst : ℝ)⁻¹) ^ m) / (1 - (qConst : ℝ)⁻¹) := by
    rw [← neg_div_neg_eq]; ring
  rw [h1]
  have hle1 : (1 - ((qConst : ℝ)⁻¹) ^ m) / (1 - (qConst : ℝ)⁻¹) ≤ 1 / (1 - (qConst : ℝ)⁻¹) :=
    div_le_div_of_nonneg_right (by linarith) hden.le
  have hle2 : 1 / (1 - (qConst : ℝ)⁻¹) ≤ 4 / 3 := by
    have : (3 / 4 : ℝ) ≤ 1 - (qConst : ℝ)⁻¹ := by
      have : (qConst : ℝ)⁻¹ ≤ 1 / 4 := by rw [inv_eq_one_div]; exact one_div_le_one_div_of_le (by norm_num) hq4
      linarith
    calc 1 / (1 - (qConst : ℝ)⁻¹) ≤ 1 / (3 / 4) := one_div_le_one_div_of_le (by norm_num) this
      _ = 4 / 3 := by norm_num
  linarith

theorem qConst_geom_sum_le (m : ℕ) :
    ∑ j ∈ Finset.range m, (qConst : ℝ) ^ j ≤ (qConst : ℝ) ^ m / ((qConst : ℝ) - 1) := by
  have hq4 : (4 : ℝ) ≤ (qConst : ℝ) := by exact_mod_cast qConst_ge_four
  rw [geom_sum_eq (by linarith : (qConst : ℝ) ≠ 1)]
  apply div_le_div_of_nonneg_right _ (by linarith)
  linarith

end IteratedRounding

/-! ### Lemma 7.1 (`lem:sets`) and Lemma 7.2 (`lem:balls`) -/

section SmallSetsAndBalls

/-- Bridge from natural-number sparsity on subsets of `A` to `IsSparse (G.induce A) (1 + 4096 / L)`. -/
theorem isSparse_induce_of_nat_bound {V : Type} [Fintype V] (G : SimpleGraph V) (A : Finset V)
    {L : ℕ} (hL : 0 < L)
    (hsp : ∀ U : Finset V, U ⊆ A → U.Nonempty →
      L * (univ.filter fun e : G.edgeSet => ∀ v ∈ e.1, v ∈ U).card ≤ (L + 4096) * (U.card - 1)) :
    IsSparse (G.induce (A : Set V)) (1 + 4096 / (L : ℝ)) := by
  intro S hSne
  let Sval : Finset V := S.image Subtype.val
  have hSval_sub : Sval ⊆ A := fun x hx => by
    rcases mem_image.mp hx with ⟨a, _, rfl⟩; exact a.2
  have hSval_ne : Sval.Nonempty := hSne.image Subtype.val
  have hSval_card : Sval.card = S.card := card_image_of_injective S Subtype.val_injective
  have hEdge_le : (spanEdges (G.induce (A : Set V)) S).card ≤
      (univ.filter fun e : G.edgeSet => ∀ v ∈ e.1, v ∈ Sval).card := by
    let E1 : Finset (G.induce (A : Set V)).edgeSet := univ.filter fun e => ∀ v ∈ e.1, v ∈ S
    have hE1_eq : spanEdges (G.induce (A : Set V)) S = E1 := by
      ext e; simp [spanEdges, E1]
    rw [hE1_eq]
    apply Finset.card_le_card_of_injOn (fun e => ⟨Sym2.map Subtype.val e.1, by
      rcases e with ⟨p, hp⟩
      induction p using Sym2.ind with
      | _ a b => exact hp⟩)
    · intro e he
      rw [Finset.mem_coe] at he ⊢
      have hall : ∀ v ∈ e.1, v ∈ S := (mem_filter.mp he).2
      refine mem_filter.mpr ⟨mem_univ _, fun v hv => ?_⟩
      rcases Sym2.mem_map.mp hv with ⟨a, ha, rfl⟩
      exact mem_image_of_mem Subtype.val (hall a ha)
    · intro e₁ _ e₂ _ heq
      exact Subtype.ext (Sym2.map.injective Subtype.val_injective (congrArg Subtype.val heq))
  have hnat := hsp Sval hSval_sub hSval_ne
  have hS1 : 1 ≤ S.card := Finset.card_pos.mpr hSne
  have hnat' : L * (spanEdges (G.induce (A : Set V)) S).card ≤ (L + 4096) * (S.card - 1) := by
    rw [← hSval_card]; exact (Nat.mul_le_mul_left L hEdge_le).trans hnat
  have hreal : (L : ℝ) * ((spanEdges (G.induce (A : Set V)) S).card : ℝ) ≤
      ((L : ℝ) + 4096) * ((S.card : ℝ) - 1) := by
    have h1 : ((L * (spanEdges (G.induce (A : Set V)) S).card : ℕ) : ℝ) ≤
        (((L + 4096) * (S.card - 1) : ℕ) : ℝ) := by exact_mod_cast hnat'
    push_cast [Nat.cast_sub hS1] at h1
    exact h1
  have hLpos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL
  rw [← mul_le_mul_iff_right₀ hLpos]
  have hrhs : (L : ℝ) * ((1 + 4096 / (L : ℝ)) * ((S.card : ℝ) - 1)) =
      ((L : ℝ) + 4096) * ((S.card : ℝ) - 1) := by field_simp [hLpos.ne']
  linarith

/-- Helper: lifting a walk in `G` whose vertices all stay inside `A` to `G.induce A`. -/
theorem induce_dist_le_of_support_subset {V : Type} {G : SimpleGraph V} {A : Finset V}
    {u v : V} (p : G.Walk u v) (hu : u ∈ A) (hv : v ∈ A) (hsub : ∀ w ∈ p.support, w ∈ A) :
    (G.induce (A : Set V)).Reachable ⟨u, hu⟩ ⟨v, hv⟩ ∧
    (G.induce (A : Set V)).dist ⟨u, hu⟩ ⟨v, hv⟩ ≤ p.length := by
  have hlift : ∀ {a b : V} (q : G.Walk a b) (ha : a ∈ A) (hb : b ∈ A),
      (∀ w ∈ q.support, w ∈ A) →
      ∃ qA : (G.induce (A : Set V)).Walk ⟨a, ha⟩ ⟨b, hb⟩, qA.length = q.length := by
    intro a b q
    induction q with
    | nil => intro ha hb _; exact ⟨SimpleGraph.Walk.nil, rfl⟩
    | @cons a b c hab _ ih =>
      intro ha hc hin
      have hb : b ∈ A := hin b (by simp)
      obtain ⟨qA, hqA⟩ := ih hb hc fun w hw => hin w (List.mem_cons_of_mem _ hw)
      exact ⟨SimpleGraph.Walk.cons (show (G.induce (A : Set V)).Adj ⟨a, ha⟩ ⟨b, hb⟩ from hab) qA, by simp [hqA]⟩
  obtain ⟨pA, hpA⟩ := hlift p hu hv hsub
  exact ⟨⟨pA⟩, ((G.induce (A : Set V)).dist_le pA).trans_eq hpA⟩

/-- Helper: distance in an induced subgraph upper bounds distance in the ambient graph. -/
theorem dist_le_induce_dist {V : Type} {G : SimpleGraph V} {A : Set V}
    {u v : A} (hreach : (G.induce A).Reachable u v) :
    G.dist u.1 v.1 ≤ (G.induce A).dist u v := by
  obtain ⟨p, hp⟩ := hreach.exists_walk_length_eq_dist
  let hom : G.induce A →g G := ⟨Subtype.val, fun h => h⟩
  exact (G.dist_le (p.map hom)).trans_eq (by rw [SimpleGraph.Walk.length_map, hp])

/-- Single-level small-set random partition on `towerLevel L hL (k + 1)` (`G_j`, `j < t`),
matching the core argument of Lemma 7.1 (`lem:sets`). -/
theorem lem_sets_single_level (L : ℕ) (hL : 5000 ≤ L) (k : ℕ)
    (Z : Finset (towerLevel L hL (k + 1)).V) (hZ : Z.card ≤ 2 * 2 ^ L) :
    let lvl := towerLevel L hL (k + 1)
    ∃ P : RandomPartition Z,
      (∀ ω (x y : Z), P.part ω x = P.part ω y → lvl.G.dist x.1 y.1 ≤ (HConst + 2) * L) ∧
      (∀ x y : Z, P.sepProb x y ≤ (KConst : ℝ) * (lvl.G.dist x.1 y.1 : ℝ) / (L : ℝ)) := by
  intro lvl
  let parent := towerLevel L hL k
  let st := towerStep L hL k
  -- Identify `lvl` with `st.child` and project `π : lvl.V → SubVert parent.G`!
  let π : lvl.V → SubVert parent.G := fun v => (Equiv.cast st.child_V_eq v).1
  have hproj_dist : ∀ x y : lvl.V,
      (subGraph parent.G).dist (π x) (π y) ≤ lvl.G.dist x y ∧
      lvl.G.dist x y ≤ (subGraph parent.G).dist (π x) (π y) + HConst * L := by
    intro x y
    have h := st.proj_dist_le (Equiv.cast st.child_V_eq x) (Equiv.cast st.child_V_eq y)
    rw [towerLevel_step_dist_eq L hL k x y]
    exact h
  have hproj_adj : ∀ x y : lvl.V, lvl.G.Adj x y → (subGraph parent.G).Adj (π x) (π y) := by
    intro x y hxy
    have h1 := (hproj_dist x y).1
    have hle1 : (subGraph parent.G).dist (π x) (π y) ≤ 1 :=
      h1.trans (lvl.G.dist_le (SimpleGraph.Walk.cons hxy SimpleGraph.Walk.nil))
    have hne : π x ≠ π y := by
      intro heq
      have hGadj : (liftSimpleGraph (subBase parent.G parent.deg_le) st.w).Adj
          (Equiv.cast st.child_V_eq x) (Equiv.cast st.child_V_eq y) :=
        (stepResult_adj_eq st x y).mp hxy
      rcases hGadj with ⟨⟨be, _⟩, h1', h2'⟩ | ⟨⟨be, _⟩, h1', h2'⟩
      · have hs : (subBase parent.G parent.deg_le).src be = π x := congrArg Prod.fst h1'
        have hd : (subBase parent.G parent.deg_le).dst be = π y := congrArg Prod.fst h2'
        exact (subBase parent.G parent.deg_le).loopless be (hs.trans (heq.trans hd.symm))
      · have hs : (subBase parent.G parent.deg_le).src be = π y := congrArg Prod.fst h1'
        have hd : (subBase parent.G parent.deg_le).dst be = π x := congrArg Prod.fst h2'
        exact (subBase parent.G parent.deg_le).loopless be (hs.trans (heq.symm.trans hd.symm))
    obtain ⟨p, hp⟩ := ((subGraph_connected parent.G parent.conn).preconnected (π x) (π y)).exists_walk_length_eq_dist
    have haux : ∀ {a b : SubVert parent.G} (q : (subGraph parent.G).Walk a b),
        a ≠ b → q.length ≤ 1 → (subGraph parent.G).Adj a b := by
      intro a b q hne' hlen
      cases q with
      | nil => exact (hne' rfl).elim
      | @cons _ _ _ hab rest =>
        cases rest with
        | nil => exact hab
        | cons _ _ => simp only [SimpleGraph.Walk.length_cons] at hlen; omega
    exact haux p hne (hp.le.trans hle1)
  have hfib_cap_bridge : ∀ U : Finset lvl.V, U.Nonempty →
      (∀ b : SubVert parent.G, (U.filter fun v => π v = b).card ^ 10 ≤ (2 ^ L) ^ 9) →
      L * (univ.filter fun e : lvl.G.edgeSet => ∀ v ∈ e.1, v ∈ U).card ≤ (L + 4096) * (U.card - 1) := by
    intro U hUne hcap
    apply lvl.sparse U hUne
    intro b'
    let b : SubVert parent.G := Equiv.cast st.child_VBase_eq b'
    have hfilt : (U.filter fun v => lvl.proj v = b') = (U.filter fun v => π v = b) := by
      ext v; simp only [mem_filter, and_congr_right_iff]
      intro _
      have hpv : Equiv.cast st.child_VBase_eq (lvl.proj v) = π v := stepResult_proj_eq st v
      constructor
      · intro h; rw [← hpv, h]
      · intro h; exact (Equiv.cast st.child_VBase_eq).injective (hpv.trans h)
    rw [hfilt]; exact hcap b
  -- Set `ηL = L / 2048` (`≥ 2`, since `L ≥ 5000`), neighborhood `U`, heavy fibers `R`, `A0`, `W0`:
  let ηL : ℕ := L / 2048
  have hηL_pos : 0 < ηL := by dsimp [ηL]; omega
  have hηL_ge : (L : ℝ) / 4096 ≤ (ηL : ℝ) := by
    have h1 : L ≤ 2048 * ηL + 2047 := by dsimp [ηL]; omega
    have h2 : L ≤ 4096 * ηL := by dsimp [ηL]; omega
    have h2R : (L : ℝ) ≤ 4096 * (ηL : ℝ) := by exact_mod_cast h2
    linarith
  let U : Finset lvl.V := Z.biUnion fun z => univ.filter fun v => lvl.G.dist z v ≤ ηL
  have hZ_sub_U : Z ⊆ U := fun z hz =>
    mem_biUnion.mpr ⟨z, hz, mem_filter.mpr ⟨mem_univ _, by simp⟩⟩
  have hU_card : U.card ≤ 2 ^ (L + 8 * ηL + 1) := by
    calc U.card
        ≤ ∑ z ∈ Z, (univ.filter fun v : lvl.V => lvl.G.dist z v ≤ ηL).card := card_biUnion_le
      _ ≤ ∑ _z ∈ Z, 201 ^ ηL := by
          apply sum_le_sum; intro z _
          have hball := card_closedBall_le_pow lvl.G lvl.deg_le z ηL
          have heq : (univ.filter fun v : lvl.V => lvl.G.dist z v ≤ ηL) =
              (univ.filter fun v : lvl.V => lvl.G.Reachable z v ∧ lvl.G.dist z v ≤ ηL) := by
            ext v; simp [lvl.conn.preconnected z v]
          rw [heq]; exact hball
      _ = Z.card * 201 ^ ηL := by simp [smul_eq_mul]
      _ ≤ (2 * 2 ^ L) * 2 ^ (8 * ηL) := Nat.mul_le_mul hZ (pow_201_le_pow_two ηL)
      _ = 2 ^ (L + 8 * ηL + 1) := by rw [pow_add, pow_add, pow_one]; ring
  let R : Finset (SubVert parent.G) := univ.filter fun b => 2 ^ (3 * L / 4) < (U.filter fun v => π v = b).card
  let A0 : Finset lvl.V := univ.filter fun v => π v ∈ R
  let Ulight : Finset lvl.V := U \ A0
  -- 1. Sparsity of `lvl.G.induce Ulight`:
  have hUlight_sparse : IsSparse (lvl.G.induce (Ulight : Set lvl.V)) (1 + 4096 / (L : ℝ)) := by
    apply isSparse_induce_of_nat_bound lvl.G Ulight (by omega)
    intro S hSsub hSne
    apply hfib_cap_bridge S hSne
    intro b
    by_cases hbR : b ∈ R
    · have hemp : S.filter (fun v => π v = b) = ∅ := by
        ext v; simp only [mem_filter, notMem_empty, iff_false, not_and]
        intro hvS hvb
        have hnotA := (mem_sdiff.mp (hSsub hvS)).2
        exact hnotA (mem_filter.mpr ⟨mem_univ _, hvb.symm ▸ hbR⟩)
      rw [hemp, card_empty]; simp
    · have hleU : (U.filter fun v => π v = b).card ≤ 2 ^ (3 * L / 4) := by
        by_contra hgt; push Not at hgt; exact hbR (mem_filter.mpr ⟨mem_univ _, hgt⟩)
      have hleS : (S.filter fun v => π v = b).card ≤ 2 ^ (3 * L / 4) :=
        (card_le_card fun v hv => mem_filter.mpr ⟨(mem_sdiff.mp (hSsub (mem_filter.mp hv).1)).1,
          (mem_filter.mp hv).2⟩).trans hleU
      calc (S.filter fun v => π v = b).card ^ 10
          ≤ (2 ^ (3 * L / 4)) ^ 10 := Nat.pow_le_pow_left hleS 10
        _ = 2 ^ (3 * L / 4 * 10) := (Nat.pow_mul 2 _ 10).symm
        _ ≤ 2 ^ (L * 9) := Nat.pow_le_pow_right (by decide) (by omega)
        _ = (2 ^ L) ^ 9 := Nat.pow_mul 2 L 9
  -- 2. Size of `R` and `W0`, and sparsity of `(subGraph parent.G).induce W0`:
  have hR_card : R.card ≤ 2 ^ (L + 8 * ηL + 1 - 3 * L / 4) := by
    have hmul : R.card * 2 ^ (3 * L / 4) ≤ U.card := by
      have hdisj : (R : Set (SubVert parent.G)).PairwiseDisjoint (fun b => U.filter fun v => π v = b) := by
        intro b₁ _ b₂ _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]; intro v h1 h2
        exact hne ((mem_filter.mp h1).2.symm.trans (mem_filter.mp h2).2)
      calc R.card * 2 ^ (3 * L / 4)
          = ∑ _b ∈ R, 2 ^ (3 * L / 4) := by simp [smul_eq_mul]
        _ ≤ ∑ b ∈ R, (U.filter fun v => π v = b).card :=
            sum_le_sum fun b hb => le_of_lt (mem_filter.mp hb).2
        _ = (R.biUnion fun b => U.filter fun v => π v = b).card := (card_biUnion hdisj).symm
        _ ≤ U.card := card_le_card fun v hv => (mem_filter.mp (mem_biUnion.mp hv).choose_spec.2).1
    have hpow_split : 2 ^ (L + 8 * ηL + 1) = 2 ^ (L + 8 * ηL + 1 - 3 * L / 4) * 2 ^ (3 * L / 4) := by
      rw [← pow_add]; congr 1; omega
    have hle : R.card * 2 ^ (3 * L / 4) ≤ 2 ^ (L + 8 * ηL + 1 - 3 * L / 4) * 2 ^ (3 * L / 4) :=
      hmul.trans (hU_card.trans_eq hpow_split)
    exact Nat.le_of_mul_le_mul_right hle (by positivity)
  let W0 : Finset (SubVert parent.G) :=
    R.biUnion fun r => univ.filter fun w => (subGraph parent.G).dist r w ≤ 4 * ηL
  have hsub_conn := subGraph_connected parent.G parent.conn
  have hsub_deg := subGraph_deg_le parent.G parent.deg_le
  have hW0_card_pow : W0.card ^ 10 ≤ (2 ^ L) ^ 9 := by
    have hW0_le : W0.card ≤ 2 ^ (L + 8 * ηL + 1 - 3 * L / 4 + 32 * ηL) := by
      calc W0.card
          ≤ ∑ r ∈ R, (univ.filter fun w : SubVert parent.G => (subGraph parent.G).dist r w ≤ 4 * ηL).card :=
              card_biUnion_le
        _ ≤ ∑ _r ∈ R, 201 ^ (4 * ηL) := by
            apply sum_le_sum; intro r _
            have hball := card_closedBall_le_pow (subGraph parent.G) hsub_deg r (4 * ηL)
            have heq : (univ.filter fun w : SubVert parent.G => (subGraph parent.G).dist r w ≤ 4 * ηL) =
                (univ.filter fun w : SubVert parent.G => (subGraph parent.G).Reachable r w ∧
                  (subGraph parent.G).dist r w ≤ 4 * ηL) := by
              ext w; simp [hsub_conn.preconnected r w]
            rw [heq]; exact hball
        _ = R.card * 201 ^ (4 * ηL) := by simp [smul_eq_mul]
        _ ≤ 2 ^ (L + 8 * ηL + 1 - 3 * L / 4) * 2 ^ (8 * (4 * ηL)) :=
            Nat.mul_le_mul hR_card (pow_201_le_pow_two (4 * ηL))
        _ = 2 ^ (L + 8 * ηL + 1 - 3 * L / 4 + 32 * ηL) := by rw [← pow_add]; congr 1; ring
    calc W0.card ^ 10
        ≤ (2 ^ (L + 8 * ηL + 1 - 3 * L / 4 + 32 * ηL)) ^ 10 := Nat.pow_le_pow_left hW0_le 10
      _ = 2 ^ ((L + 8 * ηL + 1 - 3 * L / 4 + 32 * ηL) * 10) := (Nat.pow_mul 2 _ 10).symm
      _ ≤ 2 ^ (L * 9) := Nat.pow_le_pow_right (by decide) (by dsimp [ηL]; omega)
      _ = (2 ^ L) ^ 9 := Nat.pow_mul 2 L 9
  have hW0_sparse : IsSparse ((subGraph parent.G).induce (W0 : Set (SubVert parent.G))) (1 + 4096 / (L : ℝ)) := by
    apply isSparse_induce_of_nat_bound (subGraph parent.G) W0 (by omega)
    intro W hWsub hWne
    have hspW := subGraph_sparse_of_parent_sparse parent.G L W.card W rfl hWne (fun S hSne hScard => by
      apply parent.sparse S hSne
      intro b
      have hle : (S.filter fun v => parent.proj v = b).card ≤ W0.card :=
        (card_le_card (filter_subset _ _)).trans (hScard.trans (card_le_card hWsub))
      exact (Nat.pow_le_pow_left hle 10).trans hW0_card_pow)
    exact (by
      have hcard_eq : (univ.filter fun e : (subGraph parent.G).edgeSet => ∀ v ∈ e.1, v ∈ W).card =
          (univ.filter fun e : (subGraph parent.G).edgeSet => ∀ v ∈ e.1, v ∈ W).card := rfl
      convert hspW)
  -- 3. Obtain the two independent sparse forest partitions `Pfar` on `Ulight` and `Pnear` on `W0` at `r₀ = L`!
  have hLpos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (by omega : 0 < L)
  obtain ⟨Pfar, hPfar_diam, _, hPfar_sep⟩ :=
    sparse_random_partition (lvl.G.induce (Ulight : Set lvl.V)) (by positivity : (0 : ℝ) ≤ 4096 / (L : ℝ))
      hUlight_sparse (by omega : 1 ≤ L)
  obtain ⟨Pnear, hPnear_diam, _, hPnear_sep⟩ :=
    sparse_random_partition ((subGraph parent.G).induce (W0 : Set (SubVert parent.G)))
      (by positivity : (0 : ℝ) ≤ 4096 / (L : ℝ)) hW0_sparse (by omega : 1 ≤ L)
  -- Helper for large distances `b > ηL`: `KConst * b / L ≥ 1`!
  have hbig_K : ∀ b : ℕ, ηL < b → (1 : ℝ) ≤ (KConst : ℝ) * (b : ℝ) / (L : ℝ) := by
    intro b hgt
    have hbR : (L : ℝ) / 4096 ≤ (b : ℝ) := hηL_ge.trans (by exact_mod_cast hgt.le)
    rw [le_div_iff₀ hLpos, one_mul, KConst_eq]
    push_cast; linarith
  -- Helper: if `x, y ∈ Z` have `dist x y ≤ ηL` and `∀ a ∈ A0, ηL < dist x a`, then shortest path stays in `Ulight`!
  have hfar_path : ∀ (x y : Z), lvl.G.dist x.1 y.1 ≤ ηL →
      (∀ a ∈ A0, ηL < lvl.G.dist x.1 a) →
      ∃ (hx : x.1 ∈ Ulight) (hy : y.1 ∈ Ulight),
        (lvl.G.induce (Ulight : Set lvl.V)).Reachable ⟨x.1, hx⟩ ⟨y.1, hy⟩ ∧
        (lvl.G.induce (Ulight : Set lvl.V)).dist ⟨x.1, hx⟩ ⟨y.1, hy⟩ ≤ lvl.G.dist x.1 y.1 := by
    intro x y hle hfarx
    obtain ⟨p, hp⟩ := (lvl.conn.preconnected x.1 y.1).exists_walk_length_eq_dist
    have hwin : ∀ w ∈ p.support, w ∈ Ulight := by
      intro w hw
      have hsp := SimpleGraph.Walk.take_spec p hw
      have hlen_sum : (p.takeUntil w hw).length + (p.dropUntil w hw).length = p.length := by
        rw [← SimpleGraph.Walk.length_append, hsp]
      have hdxw : lvl.G.dist x.1 w ≤ ηL := by
        have := lvl.G.dist_le (p.takeUntil w hw); omega
      refine mem_sdiff.mpr ⟨mem_biUnion.mpr ⟨x.1, x.2, mem_filter.mpr ⟨mem_univ _, hdxw⟩⟩, fun hwA => ?_⟩
      have := hfarx w hwA; omega
    have hxU : x.1 ∈ Ulight := hwin x.1 (SimpleGraph.Walk.start_mem_support p)
    have hyU : y.1 ∈ Ulight := hwin y.1 (SimpleGraph.Walk.end_mem_support p)
    obtain ⟨hr, hd⟩ := induce_dist_le_of_support_subset p hxU hyU hwin
    exact ⟨hxU, hyU, hr, hd.trans_eq hp⟩
  -- Helper: if `x, y ∈ Z` have `dist x y ≤ ηL` and `∃ a ∈ A0, dist x a ≤ 2 * ηL`, then projected path stays in `W0`!
  have hnear_path : ∀ (x y : Z), lvl.G.dist x.1 y.1 ≤ ηL →
      (∃ a ∈ A0, lvl.G.dist x.1 a ≤ 2 * ηL) →
      ∃ (hx : π x.1 ∈ W0) (hy : π y.1 ∈ W0),
        ((subGraph parent.G).induce (W0 : Set (SubVert parent.G))).Reachable ⟨π x.1, hx⟩ ⟨π y.1, hy⟩ ∧
        ((subGraph parent.G).induce (W0 : Set (SubVert parent.G))).dist ⟨π x.1, hx⟩ ⟨π y.1, hy⟩ ≤ lvl.G.dist x.1 y.1 := by
    intro x y hle ⟨a, haA, hxa⟩
    have haR : π a ∈ R := (mem_filter.mp haA).2
    obtain ⟨p, hp⟩ := (lvl.conn.preconnected x.1 y.1).exists_walk_length_eq_dist
    let hom : lvl.G →g subGraph parent.G := ⟨π, fun h => hproj_adj _ _ h⟩
    let pSub := p.map hom
    have hwin : ∀ w ∈ pSub.support, w ∈ W0 := by
      intro w hw
      rw [SimpleGraph.Walk.support_map, List.mem_map] at hw
      rcases hw with ⟨u, hu, rfl⟩
      have hsp := SimpleGraph.Walk.take_spec p hu
      have hlen_sum : (p.takeUntil u hu).length + (p.dropUntil u hu).length = p.length := by
        rw [← SimpleGraph.Walk.length_append, hsp]
      have hdxu : lvl.G.dist x.1 u ≤ ηL := (lvl.G.dist_le (p.takeUntil u hu)).trans (by omega)
      have htri := simpleGraph_dist_triangle lvl.conn a x.1 u
      have hax : lvl.G.dist a x.1 = lvl.G.dist x.1 a := SimpleGraph.dist_comm
      have hsub_le := (hproj_dist a u).1
      have hhom_u : hom u = π u := rfl
      rw [hhom_u]
      exact mem_biUnion.mpr ⟨π a, haR, mem_filter.mpr ⟨mem_univ _, by omega⟩⟩
    have hxW : π x.1 ∈ W0 := hwin (π x.1) (SimpleGraph.Walk.start_mem_support pSub)
    have hyW : π y.1 ∈ W0 := hwin (π y.1) (SimpleGraph.Walk.end_mem_support pSub)
    obtain ⟨hr, hd⟩ := induce_dist_le_of_support_subset pSub hxW hyW hwin
    exact ⟨hxW, hyW, hr, hd.trans_eq (by rw [SimpleGraph.Walk.length_map, hp])⟩
  -- Case split on `A0.Nonempty`:
  by_cases hA0 : A0.Nonempty
  · let dANat (v : lvl.V) : ℕ := A0.inf' hA0 (fun a => lvl.G.dist v a)
    let dA (v : lvl.V) : ℝ := (dANat v : ℝ)
    have hη_lt : (ηL : ℝ) < 2 * (ηL : ℝ) := by
      have : (0 : ℝ) < (ηL : ℝ) := by exact_mod_cast hηL_pos
      linarith
    let pts : Finset ℝ := Z.image dA
    let M := IntervalMesh.build (ηL : ℝ) (2 * (ηL : ℝ)) hη_lt pts
    let Ω := Fin M.n × (Pfar.Ω × Pnear.Ω)
    let law : Law Ω := (M.uniformLaw hη_lt).prod (Pfar.law.prod Pnear.law)
    have hnear_W0 : ∀ (z : Z) (i : Fin M.n), dA z.1 ≤ M.midPt i → π z.1 ∈ W0 := by
      intro z i hle
      obtain ⟨a, haA, haeq⟩ := exists_mem_eq_inf' hA0 fun a => lvl.G.dist z.1 a
      have h2η : lvl.G.dist z.1 a ≤ 2 * ηL := by
        have hlt2 : dA z.1 ≤ 2 * (ηL : ℝ) := hle.trans ((M.midPt_lt_hi i).le.trans (M.hi_le_b i))
        have hcast : (lvl.G.dist z.1 a : ℝ) ≤ ((2 * ηL : ℕ) : ℝ) := by
          dsimp only [dA, dANat] at hlt2; rw [haeq] at hlt2; push_cast; linarith
        exact_mod_cast hcast
      have hsub := (hproj_dist a z.1).1
      have hcomm : lvl.G.dist a z.1 = lvl.G.dist z.1 a := SimpleGraph.dist_comm
      exact mem_biUnion.mpr ⟨π a, (mem_filter.mp haA).2, mem_filter.mpr ⟨mem_univ _, by omega⟩⟩
    have hfar_Ulight : ∀ (z : Z) (i : Fin M.n), ¬ (dA z.1 ≤ M.midPt i) → z.1 ∈ Ulight := by
      intro z i hgt
      push Not at hgt
      have hgtη : (ηL : ℝ) < dA z.1 := (M.a_le_lo i).trans_lt ((M.lo_lt_midPt i).trans hgt)
      refine mem_sdiff.mpr ⟨hZ_sub_U z.2, fun hzA => ?_⟩
      have h0 : dANat z.1 = 0 :=
        Nat.eq_zero_of_le_zero ((Finset.inf'_le (fun a => lvl.G.dist z.1 a) hzA).trans_eq (by simp))
      have hd0 : dA z.1 = 0 := by simp [dA, h0]
      have : (0 : ℝ) < (ηL : ℝ) := by exact_mod_cast hηL_pos
      linarith
    -- Encode near parts as `2 * id` and far parts as `2 * id + 1` (disjoint `ℕ` tags!)
    let partFn : Ω → Z → ℕ := fun ω z =>
      if h : dA z.1 ≤ M.midPt ω.1 then 2 * Pnear.part ω.2.2 ⟨π z.1, hnear_W0 z ω.1 h⟩
      else 2 * Pfar.part ω.2.1 ⟨z.1, hfar_Ulight z ω.1 h⟩ + 1
    let P : RandomPartition Z := ⟨Ω, law, partFn⟩
    refine ⟨P, ?_, ?_⟩
    · intro ω x y hsame
      dsimp only [P, partFn] at hsame
      split_ifs at hsame with hx hy hy
      · have hpeq : Pnear.part ω.2.2 ⟨π x.1, hnear_W0 x ω.1 hx⟩ =
            Pnear.part ω.2.2 ⟨π y.1, hnear_W0 y ω.1 hy⟩ := by omega
        obtain ⟨hr, hd⟩ := hPnear_diam ω.2.2 _ _ hpeq
        have hd_sub : (subGraph parent.G).dist (π x.1) (π y.1) ≤ 2 * L := (dist_le_induce_dist hr).trans hd
        have hpr := (hproj_dist x.1 y.1).2
        unfold HConst at hpr ⊢; omega
      · omega
      · omega
      · have hpeq : Pfar.part ω.2.1 ⟨x.1, hfar_Ulight x ω.1 hx⟩ =
            Pfar.part ω.2.1 ⟨y.1, hfar_Ulight y ω.1 hy⟩ := by omega
        obtain ⟨hr, hd⟩ := hPfar_diam ω.2.1 _ _ hpeq
        have hd_lvl : lvl.G.dist x.1 y.1 ≤ 2 * L := (dist_le_induce_dist hr).trans hd
        unfold HConst; omega
    · intro x y
      set b := lvl.G.dist x.1 y.1
      by_cases hb : b ≤ ηL
      · -- `b ≤ ηL`: bound conditional separation probability for each `i : Fin M.n`!
        have hcond : ∀ i : Fin M.n,
            (Pfar.law.prod Pnear.law).prob (fun ω2 => partFn (i, ω2) x ≠ partFn (i, ω2) y) ≤
              bit (min (dA x.1) (dA y.1) < M.midPt i ∧ M.midPt i < max (dA x.1) (dA y.1)) +
              (4096 / (L : ℝ) + 1 / (L : ℝ)) * (b : ℝ) := by
          intro i
          by_cases hx : dA x.1 ≤ M.midPt i <;> by_cases hy : dA y.1 ≤ M.midPt i
          · -- Both near!
            have hle2 : ∃ a ∈ A0, lvl.G.dist x.1 a ≤ 2 * ηL := by
              obtain ⟨a, haA, haeq⟩ := exists_mem_eq_inf' hA0 fun a => lvl.G.dist x.1 a
              have hlt2 : dA x.1 ≤ 2 * (ηL : ℝ) := hx.trans ((M.midPt_lt_hi i).le.trans (M.hi_le_b i))
              have hcast : (lvl.G.dist x.1 a : ℝ) ≤ ((2 * ηL : ℕ) : ℝ) := by
                dsimp only [dA, dANat] at hlt2; rw [haeq] at hlt2; push_cast; linarith
              exact ⟨a, haA, by exact_mod_cast hcast⟩
            obtain ⟨hxW, hyW, hrW, hdW⟩ := hnear_path x y hb hle2
            have hprob_eq : (Pfar.law.prod Pnear.law).prob (fun ω2 => partFn (i, ω2) x ≠ partFn (i, ω2) y) =
                Pnear.sepProb ⟨π x.1, hxW⟩ ⟨π y.1, hyW⟩ := by
              simp only [Law.prob, RandomPartition.sepProb, Law.prod_avg, partFn, hx, hy, dite_true]
              trans (Pfar.law.avg fun _ => Pnear.law.avg fun ωn =>
                bit (Pnear.part ωn ⟨π x.1, hxW⟩ ≠ Pnear.part ωn ⟨π y.1, hyW⟩))
              · apply congrArg Pfar.law.avg; funext _
                apply congrArg Pnear.law.avg; funext ωn
                apply congrArg bit; apply propext
                exact ⟨fun h heq => h (by rw [heq]), fun h heq => h (by omega)⟩
              · exact Pfar.law.const _
            rw [hprob_eq]
            have hsep := hPnear_sep ⟨π x.1, hxW⟩ ⟨π y.1, hyW⟩ hrW
            have hdn : (((subGraph parent.G).induce (W0 : Set (SubVert parent.G))).dist ⟨π x.1, hxW⟩ ⟨π y.1, hyW⟩ : ℝ) ≤
                (b : ℝ) := by exact_mod_cast hdW
            have h1 := hsep.trans (mul_le_mul_of_nonneg_left hdn (by positivity))
            linarith [bit_nonneg (min (dA x.1) (dA y.1) < M.midPt i ∧ M.midPt i < max (dA x.1) (dA y.1))]
          · -- `x` near, `y` far: `dA x < midPt i < dA y`!
            push Not at hy
            have hx_lt : dA x.1 < M.midPt i := lt_of_le_of_ne hx (by
              rcases M.no_pt_inside (mem_image_of_mem dA x.2) i with h | h
              · exact (lt_of_le_of_lt h (M.lo_lt_midPt i)).ne
              · linarith [M.midPt_lt_hi i])
            have hbet : min (dA x.1) (dA y.1) < M.midPt i ∧ M.midPt i < max (dA x.1) (dA y.1) :=
              ⟨(min_le_left _ _).trans_lt hx_lt, hy.trans_le (le_max_right _ _)⟩
            simp only [hbet, and_self, bit, ite_true]
            linarith [(Pfar.law.prod Pnear.law).prob_le_one (fun ω2 => partFn (i, ω2) x ≠ partFn (i, ω2) y),
              (by positivity : (0 : ℝ) ≤ (4096 / (L : ℝ) + 1 / (L : ℝ)) * (b : ℝ))]
          · -- `y` near, `x` far: `dA y < midPt i < dA x`!
            push Not at hx
            have hy_lt : dA y.1 < M.midPt i := lt_of_le_of_ne hy (by
              rcases M.no_pt_inside (mem_image_of_mem dA y.2) i with h | h
              · exact (lt_of_le_of_lt h (M.lo_lt_midPt i)).ne
              · linarith [M.midPt_lt_hi i])
            have hbet : min (dA x.1) (dA y.1) < M.midPt i ∧ M.midPt i < max (dA x.1) (dA y.1) :=
              ⟨(min_le_right _ _).trans_lt hy_lt, hx.trans_le (le_max_left _ _)⟩
            simp only [hbet, and_self, bit, ite_true]
            linarith [(Pfar.law.prod Pnear.law).prob_le_one (fun ω2 => partFn (i, ω2) x ≠ partFn (i, ω2) y),
              (by positivity : (0 : ℝ) ≤ (4096 / (L : ℝ) + 1 / (L : ℝ)) * (b : ℝ))]
          · -- Both far!
            push Not at hx hy
            have hfarx : ∀ a ∈ A0, ηL < lvl.G.dist x.1 a := fun a haA => by
              have hgtη : (ηL : ℝ) < dA x.1 := (M.a_le_lo i).trans_lt ((M.lo_lt_midPt i).trans hx)
              have hle_inf : dA x.1 ≤ (lvl.G.dist x.1 a : ℝ) := by
                dsimp only [dA, dANat]
                exact_mod_cast Finset.inf'_le (fun a' => lvl.G.dist x.1 a') haA
              exact_mod_cast (hgtη.trans_le hle_inf)
            obtain ⟨hxU, hyU, hrU, hdU⟩ := hfar_path x y hb hfarx
            have hnlx : ¬ (dA x.1 ≤ M.midPt i) := not_le.mpr hx
            have hnly : ¬ (dA y.1 ≤ M.midPt i) := not_le.mpr hy
            have hprob_eq : (Pfar.law.prod Pnear.law).prob (fun ω2 => partFn (i, ω2) x ≠ partFn (i, ω2) y) =
                Pfar.sepProb ⟨x.1, hxU⟩ ⟨y.1, hyU⟩ := by
              simp only [Law.prob, RandomPartition.sepProb, Law.prod_avg, partFn, hnlx, hnly, dite_false]
              trans (Pfar.law.avg fun ωf => Pnear.law.avg fun _ =>
                bit (Pfar.part ωf ⟨x.1, hxU⟩ ≠ Pfar.part ωf ⟨y.1, hyU⟩))
              · apply congrArg Pfar.law.avg; funext ωf
                apply congrArg Pnear.law.avg; funext _
                apply congrArg bit; apply propext
                exact ⟨fun h heq => h (by rw [heq]), fun h heq => h (by omega)⟩
              · simp_rw [Pnear.law.const]
            rw [hprob_eq]
            have hsep := hPfar_sep ⟨x.1, hxU⟩ ⟨y.1, hyU⟩ hrU
            have hdn : ((lvl.G.induce (Ulight : Set lvl.V)).dist ⟨x.1, hxU⟩ ⟨y.1, hyU⟩ : ℝ) ≤ (b : ℝ) := by
              exact_mod_cast hdU
            have h1 := hsep.trans (mul_le_mul_of_nonneg_left hdn (by positivity))
            linarith [bit_nonneg (min (dA x.1) (dA y.1) < M.midPt i ∧ M.midPt i < max (dA x.1) (dA y.1))]
        -- Lipschitz bound `|dA x - dA y| ≤ b`!
        have hdA_diff : max (dA x.1) (dA y.1) - min (dA x.1) (dA y.1) ≤ (b : ℝ) := by
          have hb_def : b = lvl.G.dist x.1 y.1 := rfl
          have h1 : dA x.1 - dA y.1 ≤ (b : ℝ) := by
            obtain ⟨a, haA, haeq⟩ := exists_mem_eq_inf' hA0 fun a => lvl.G.dist y.1 a
            have hle_x : dANat x.1 ≤ lvl.G.dist x.1 a := Finset.inf'_le (fun a' => lvl.G.dist x.1 a') haA
            have htri := simpleGraph_dist_triangle lvl.conn x.1 y.1 a
            have haeq' : dANat y.1 = lvl.G.dist y.1 a := haeq
            have hnat : dANat x.1 ≤ b + dANat y.1 := by omega
            have hR : dA x.1 ≤ (b : ℝ) + dA y.1 := by dsimp only [dA]; exact_mod_cast hnat
            linarith
          have h2 : dA y.1 - dA x.1 ≤ (b : ℝ) := by
            obtain ⟨a, haA, haeq⟩ := exists_mem_eq_inf' hA0 fun a => lvl.G.dist x.1 a
            have hle_y : dANat y.1 ≤ lvl.G.dist y.1 a := Finset.inf'_le (fun a' => lvl.G.dist y.1 a') haA
            have htri := simpleGraph_dist_triangle lvl.conn y.1 x.1 a
            have hcomm : lvl.G.dist y.1 x.1 = b := SimpleGraph.dist_comm
            have haeq' : dANat x.1 = lvl.G.dist x.1 a := haeq
            have hnat : dANat y.1 ≤ b + dANat x.1 := by omega
            have hR : dA y.1 ≤ (b : ℝ) + dA x.1 := by dsimp only [dA]; exact_mod_cast hnat
            linarith
          rcases le_total (dA x.1) (dA y.1) with h | h
          · rw [max_eq_right h, min_eq_left h]; linarith
          · rw [max_eq_left h, min_eq_right h]; linarith
        have hmin_pts : min (dA x.1) (dA y.1) ∈ pts := by
          rcases min_choice (dA x.1) (dA y.1) with h | h <;> rw [h]
          · exact mem_image_of_mem dA x.2
          · exact mem_image_of_mem dA y.2
        have hmax_pts : max (dA x.1) (dA y.1) ∈ pts := by
          rcases max_choice (dA x.1) (dA y.1) with h | h <;> rw [h]
          · exact mem_image_of_mem dA x.2
          · exact mem_image_of_mem dA y.2
        have hηposR : (0 : ℝ) < (ηL : ℝ) := by exact_mod_cast hηL_pos
        have hbet := M.uniformLaw_prob_between hη_lt (min_le_max (a := dA x.1) (b := dA y.1)) hmin_pts hmax_pts
        have hwid : 2 * (ηL : ℝ) - (ηL : ℝ) = (ηL : ℝ) := by ring
        rw [hwid] at hbet
        have hprob_bet : (M.uniformLaw hη_lt).prob
            (fun i => min (dA x.1) (dA y.1) < M.midPt i ∧ M.midPt i < max (dA x.1) (dA y.1)) ≤
            4096 * (b : ℝ) / (L : ℝ) := by
          calc _ ≤ (max (dA x.1) (dA y.1) - min (dA x.1) (dA y.1)) / (ηL : ℝ) := hbet
            _ ≤ (b : ℝ) / (ηL : ℝ) := div_le_div_of_nonneg_right hdA_diff hηposR.le
            _ ≤ (b : ℝ) / ((L : ℝ) / 4096) := div_le_div_of_nonneg_left (by positivity) (by positivity) hηL_ge
            _ = 4096 * (b : ℝ) / (L : ℝ) := by field_simp [hLpos.ne']
        have havg_prob : P.sepProb x y = (M.uniformLaw hη_lt).avg fun i =>
            (Pfar.law.prod Pnear.law).prob (fun ω2 => partFn (i, ω2) x ≠ partFn (i, ω2) y) := by
          simp only [RandomPartition.sepProb, Law.prob, P, law]
          exact Law.prod_avg _ _ _
        rw [havg_prob]
        calc (M.uniformLaw hη_lt).avg (fun i => (Pfar.law.prod Pnear.law).prob fun ω2 => partFn (i, ω2) x ≠ partFn (i, ω2) y)
            ≤ (M.uniformLaw hη_lt).avg (fun i =>
                bit (min (dA x.1) (dA y.1) < M.midPt i ∧ M.midPt i < max (dA x.1) (dA y.1)) +
                (4096 / (L : ℝ) + 1 / (L : ℝ)) * (b : ℝ)) := (M.uniformLaw hη_lt).mono hcond
          _ = (M.uniformLaw hη_lt).prob (fun i => min (dA x.1) (dA y.1) < M.midPt i ∧ M.midPt i < max (dA x.1) (dA y.1)) +
              (4096 / (L : ℝ) + 1 / (L : ℝ)) * (b : ℝ) := by rw [Law.add, Law.const]; rfl
          _ ≤ 4096 * (b : ℝ) / (L : ℝ) + (4096 / (L : ℝ) + 1 / (L : ℝ)) * (b : ℝ) := by linarith
          _ ≤ (KConst : ℝ) * (b : ℝ) / (L : ℝ) := by
              rw [KConst_eq]
              have heq1 : 4096 * (b : ℝ) / (L : ℝ) + (4096 / (L : ℝ) + 1 / (L : ℝ)) * (b : ℝ) =
                  8193 * (b : ℝ) / (L : ℝ) := by ring
              rw [heq1]
              apply div_le_div_of_nonneg_right _ hLpos.le
              have hb0 : (0 : ℝ) ≤ (b : ℝ) := by positivity
              push_cast; linarith
      · push Not at hb
        exact (P.sepProb_le_one x y).trans (hbig_K b hb)
  · -- `A0 = ∅`: every point is far (`Z ⊆ Ulight`), use `Pfar` directly!
    have hA0_empty : A0 = ∅ := Finset.not_nonempty_iff_eq_empty.mp hA0
    have hZ_Ulight : ∀ z : Z, z.1 ∈ Ulight := fun z =>
      mem_sdiff.mpr ⟨hZ_sub_U z.2, by rw [hA0_empty]; exact notMem_empty _⟩
    let P : RandomPartition Z := Pfar.comap fun z => ⟨z.1, hZ_Ulight z⟩
    refine ⟨P, ?_, ?_⟩
    · intro ω x y hsame
      obtain ⟨hr, hd⟩ := hPfar_diam ω _ _ hsame
      have h1 : lvl.G.dist x.1 y.1 ≤ 2 * L := (dist_le_induce_dist hr).trans hd
      unfold HConst; omega
    · intro x y
      set b := lvl.G.dist x.1 y.1
      by_cases hb : b ≤ ηL
      · obtain ⟨hxU, hyU, hrU, hdU⟩ := hfar_path x y hb (fun a ha => (notMem_empty a (hA0_empty ▸ ha)).elim)
        have hsep := hPfar_sep ⟨x.1, hxU⟩ ⟨y.1, hyU⟩ hrU
        have hdn : ((lvl.G.induce (Ulight : Set lvl.V)).dist ⟨x.1, hxU⟩ ⟨y.1, hyU⟩ : ℝ) ≤ (b : ℝ) := by
          exact_mod_cast hdU
        have h1 : P.sepProb x y ≤ (4096 / (L : ℝ) + 1 / (L : ℝ)) * (b : ℝ) :=
          hsep.trans (mul_le_mul_of_nonneg_left hdn (by positivity))
        have h2 : (4096 / (L : ℝ) + 1 / (L : ℝ)) * (b : ℝ) ≤ (KConst : ℝ) * (b : ℝ) / (L : ℝ) := by
          rw [KConst_eq]
          have : (4096 / (L : ℝ) + 1 / (L : ℝ)) * (b : ℝ) = 4097 * (b : ℝ) / (L : ℝ) := by ring
          rw [this]; apply div_le_div_of_nonneg_right _ hLpos.le
          have hb0 : (0 : ℝ) ≤ (b : ℝ) := by positivity
          push_cast; linarith
        exact h1.trans h2
      · push Not at hb
        exact (P.sepProb_le_one x y).trans (hbig_K b hb)

theorem towerLevel_dist_congr (L : ℕ) (hL : 5000 ≤ L) {a b : ℕ} (h : a = b)
    (x y : (towerLevel L hL a).V) :
    (towerLevel L hL b).G.dist
      (Equiv.cast (congrArg (fun j => (towerLevel L hL j).V) h) x)
      (Equiv.cast (congrArg (fun j => (towerLevel L hL j).V) h) y) =
    (towerLevel L hL a).G.dist x y := by
  subst h; rfl

/-- **Lemma 7.1 (`lem:sets`, Small sets)**:
For `L ≥ qConst` and `1 ≤ i ≤ t = heightOfL L`, every subset `Z` of `T = V(G_0)` with `|Z| ≤ 2 n`
admits a random partition of `G_0`-diameter `≤ M s_i` separating any `x, y ∈ Z` with probability
at most `K D(x, y) / s_i`. -/
theorem lem_sets (L : ℕ) (hLq : qConst ≤ L)
    (i : ℕ) (hi1 : 1 ≤ i) (hit : i ≤ heightOfL L)
    (Z : Finset (towerLevel L (by have := qConst_eq; omega) (heightOfL L)).V)
    (hZ : Z.card ≤ 2 * 2 ^ L) :
    let hL : 5000 ≤ L := by have := qConst_eq; omega
    let G0 := (towerLevel L hL (heightOfL L)).G
    ∃ P : RandomPartition Z,
      (∀ ω (x y : Z), P.part ω x = P.part ω y → (G0.dist x.1 y.1 : ℝ) ≤ (MConst : ℝ) * scaleOf L i) ∧
      (∀ x y : Z, P.sepProb x y ≤ (KConst : ℝ) * (G0.dist x.1 y.1 : ℝ) / scaleOf L i) := by
  intro hL G0
  let k : ℕ := heightOfL L - i
  let m : ℕ := i - 1
  have hkm : (k + 1) + m = heightOfL L := by dsimp [k, m]; omega
  obtain ⟨ΩR, hFΩR, μR, R, hexpR, _, hdnR⟩ := exists_iterated_round L hL (k + 1) m
  let cast0 : (towerLevel L hL (heightOfL L)).V ≃ (towerLevel L hL ((k + 1) + m)).V :=
    Equiv.cast (congrArg (fun j => (towerLevel L hL j).V) hkm.symm)
  have hcast_dist : ∀ x y : (towerLevel L hL (heightOfL L)).V,
      (towerLevel L hL ((k + 1) + m)).G.dist (cast0 x) (cast0 y) = G0.dist x y :=
    fun x y => towerLevel_dist_congr L hL hkm.symm x y
  let R0 : ΩR → (towerLevel L hL (heightOfL L)).V → (towerLevel L hL (k + 1)).V :=
    fun ω x => R ω (cast0 x)
  have hsingle : ∀ ω : ΩR, ∃ Pω : RandomPartition (Z.image (R0 ω)),
      (∀ s (u v : Z.image (R0 ω)), Pω.part s u = Pω.part s v →
        (towerLevel L hL (k + 1)).G.dist u.1 v.1 ≤ (HConst + 2) * L) ∧
      (∀ u v : Z.image (R0 ω), Pω.sepProb u v ≤
        (KConst : ℝ) * ((towerLevel L hL (k + 1)).G.dist u.1 v.1 : ℝ) / (L : ℝ)) :=
    fun ω => lem_sets_single_level L hL k (Z.image (R0 ω)) (card_image_le.trans hZ)
  choose Pω hPω_diam hPω_sep using hsingle
  let Ωtot := Σ ω : ΩR, (Pω ω).Ω
  let lawTot : Law Ωtot :=
    { w := fun p => μR.w p.1 * (Pω p.1).law.w p.2
      pos := fun p => mul_nonneg (μR.pos p.1) ((Pω p.1).law.pos p.2)
      total := by
        rw [Fintype.sum_sigma]
        have hinner : ∀ ω : ΩR, ∑ s : (Pω ω).Ω, μR.w ω * (Pω ω).law.w s = μR.w ω := fun ω => by
          rw [← mul_sum, (Pω ω).law.total, mul_one]
        simp_rw [hinner]; exact μR.total }
  let Ptot : RandomPartition Z :=
    ⟨Ωtot, lawTot, fun p x => (Pω p.1).part p.2 ⟨R0 p.1 x.1, mem_image_of_mem (R0 p.1) x.2⟩⟩
  have hq4 : (4 : ℝ) ≤ (qConst : ℝ) := by exact_mod_cast qConst_ge_four
  have hLpos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (by omega : 0 < L)
  have hscale_eq : scaleOf L i = (qConst : ℝ) ^ m * (L : ℝ) := by
    unfold scaleOf; dsimp only [m]; push_cast; rfl
  refine ⟨Ptot, ?_, ?_⟩
  · intro ⟨ω, s⟩ x y hsame
    have hdiam := hPω_diam ω s ⟨R0 ω x.1, mem_image_of_mem _ x.2⟩ ⟨R0 ω y.1, mem_image_of_mem _ y.2⟩ hsame
    have hdn := hdnR ω (cast0 x.1) (cast0 y.1)
    rw [hcast_dist x.1 y.1] at hdn
    have hgeom := qConst_geom_sum_le m
    have hdiamR : ((towerLevel L hL (k + 1)).G.dist (R0 ω x.1) (R0 ω y.1) : ℝ) ≤
        ((HConst : ℝ) + 2) * (L : ℝ) := by
      have h1 : (((towerLevel L hL (k + 1)).G.dist (R0 ω x.1) (R0 ω y.1) : ℕ) : ℝ) ≤
          (((HConst + 2) * L : ℕ) : ℝ) := by exact_mod_cast hdiam
      push_cast at h1; exact h1
    have hqm0 : (0 : ℝ) ≤ (qConst : ℝ) ^ m := by positivity
    have hstep1 : (G0.dist x.1 y.1 : ℝ) ≤
        (qConst : ℝ) ^ m * (((HConst : ℝ) + 2) * (L : ℝ)) +
        (((HConst : ℝ) * (L : ℝ) + 2 * (qConst : ℝ)) / ((qConst : ℝ) - 1)) * (qConst : ℝ) ^ m := by
      have hcast_c : ((HConst * L + 2 * qConst : ℕ) : ℝ) = (HConst : ℝ) * (L : ℝ) + 2 * (qConst : ℝ) := by
        push_cast; rfl
      rw [hcast_c] at hdn
      have hmul1 : (qConst : ℝ) ^ m * ((towerLevel L hL (k + 1)).G.dist (R0 ω x.1) (R0 ω y.1) : ℝ) ≤
          (qConst : ℝ) ^ m * (((HConst : ℝ) + 2) * (L : ℝ)) := mul_le_mul_of_nonneg_left hdiamR hqm0
      have hmul2 : ((HConst : ℝ) * (L : ℝ) + 2 * (qConst : ℝ)) * ∑ j ∈ Finset.range m, (qConst : ℝ) ^ j ≤
          ((HConst : ℝ) * (L : ℝ) + 2 * (qConst : ℝ)) * ((qConst : ℝ) ^ m / ((qConst : ℝ) - 1)) :=
        mul_le_mul_of_nonneg_left hgeom (by positivity)
      have hrew : ((HConst : ℝ) * (L : ℝ) + 2 * (qConst : ℝ)) * ((qConst : ℝ) ^ m / ((qConst : ℝ) - 1)) =
          (((HConst : ℝ) * (L : ℝ) + 2 * (qConst : ℝ)) / ((qConst : ℝ) - 1)) * (qConst : ℝ) ^ m := by ring
      linarith
    have hfrac_le : ((HConst : ℝ) * (L : ℝ) + 2 * (qConst : ℝ)) / ((qConst : ℝ) - 1) ≤ (L : ℝ) := by
      rw [div_le_iff₀ (by linarith)]
      have hLqR : (qConst : ℝ) ≤ (L : ℝ) := by exact_mod_cast hLq
      have hH : (HConst : ℝ) = 1000 := by unfold HConst; norm_num
      have hqbig : (1003 : ℝ) ≤ (qConst : ℝ) := by rw [qConst_eq]; norm_num
      nlinarith
    have hM_ge : (HConst : ℝ) + 3 ≤ (MConst : ℝ) := by rw [MConst_eq]; unfold HConst; norm_num
    have hmul_f : (((HConst : ℝ) * (L : ℝ) + 2 * (qConst : ℝ)) / ((qConst : ℝ) - 1)) * (qConst : ℝ) ^ m ≤
        (L : ℝ) * (qConst : ℝ) ^ m := mul_le_mul_of_nonneg_right hfrac_le hqm0
    have hmul_M : ((HConst : ℝ) + 3) * ((qConst : ℝ) ^ m * (L : ℝ)) ≤ (MConst : ℝ) * ((qConst : ℝ) ^ m * (L : ℝ)) :=
      mul_le_mul_of_nonneg_right hM_ge (by positivity)
    rw [hscale_eq]
    linarith
  · intro x y
    have havg : Ptot.sepProb x y = μR.avg fun ω =>
        (Pω ω).sepProb ⟨R0 ω x.1, mem_image_of_mem _ x.2⟩ ⟨R0 ω y.1, mem_image_of_mem _ y.2⟩ := by
      unfold RandomPartition.sepProb Law.prob Law.avg
      change ∑ p : Ωtot, μR.w p.1 * (Pω p.1).law.w p.2 *
          bit ((Pω p.1).part p.2 ⟨R0 p.1 x.1, _⟩ ≠ (Pω p.1).part p.2 ⟨R0 p.1 y.1, _⟩) =
        ∑ ω : ΩR, μR.w ω * ∑ s : (Pω ω).Ω, (Pω ω).law.w s *
          bit ((Pω ω).part s ⟨R0 ω x.1, _⟩ ≠ (Pω ω).part s ⟨R0 ω y.1, _⟩)
      rw [Fintype.sum_sigma]; simp only [mul_sum, mul_assoc]
    rw [havg, hscale_eq]
    calc μR.avg (fun ω => (Pω ω).sepProb ⟨R0 ω x.1, _⟩ ⟨R0 ω y.1, _⟩)
        ≤ μR.avg (fun ω => ((KConst : ℝ) / (L : ℝ)) *
            ((towerLevel L hL (k + 1)).G.dist (R0 ω x.1) (R0 ω y.1) : ℝ)) :=
          μR.mono fun ω => by
            have h1 := hPω_sep ω ⟨R0 ω x.1, mem_image_of_mem _ x.2⟩ ⟨R0 ω y.1, mem_image_of_mem _ y.2⟩
            have h2 : (KConst : ℝ) * ((towerLevel L hL (k + 1)).G.dist (R0 ω x.1) (R0 ω y.1) : ℝ) / (L : ℝ) =
                ((KConst : ℝ) / (L : ℝ)) * ((towerLevel L hL (k + 1)).G.dist (R0 ω x.1) (R0 ω y.1) : ℝ) := by ring
            exact h1.trans_eq h2
      _ = ((KConst : ℝ) / (L : ℝ)) *
            μR.avg (fun ω => ((towerLevel L hL (k + 1)).G.dist (R0 ω x.1) (R0 ω y.1) : ℝ)) := μR.mul _ _
      _ ≤ ((KConst : ℝ) / (L : ℝ)) * ((G0.dist x.1 y.1 : ℝ) / (qConst : ℝ) ^ m) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          have h := hexpR (cast0 x.1) (cast0 y.1)
          rwa [hcast_dist x.1 y.1] at h
      _ = (KConst : ℝ) * (G0.dist x.1 y.1 : ℝ) / ((qConst : ℝ) ^ m * (L : ℝ)) := by ring

/-- **Lemma 7.2 (`lem:balls`, Small balls)**:
For `L ≥ qConst`, `1 ≤ i ≤ t = heightOfL L`, and any center `z ∈ T = V(G_0)`,
the closed ball `B_D(z, 32 a s_i)` admits a random partition of `G_0`-diameter `≤ a s_i / 4`
separating each pair `(x, y)` with probability at most `(K / a) D(x, y) / s_i`. -/
theorem lem_balls (L : ℕ) (hLq : qConst ≤ L)
    (i : ℕ) (hi1 : 1 ≤ i) (hit : i ≤ heightOfL L)
    (z : (towerLevel L (by have := qConst_eq; omega) (heightOfL L)).V) :
    let hL : 5000 ≤ L := by have := qConst_eq; omega
    let G0 := (towerLevel L hL (heightOfL L)).G
    let s := scaleOf L i
    let Ball : Finset (towerLevel L hL (heightOfL L)).V :=
      univ.filter fun x => (G0.dist z x : ℝ) ≤ 32 * aConst * s
    ∃ P : RandomPartition Ball,
      (∀ ω (x y : Ball), P.part ω x = P.part ω y → (G0.dist x.1 y.1 : ℝ) ≤ aConst * s / 4) ∧
      (∀ x y : Ball, P.sepProb x y ≤ (KConst / aConst) * (G0.dist x.1 y.1 : ℝ) / s) := by
  intro hL G0 s Ball
  let k : ℕ := heightOfL L - i
  let m : ℕ := i - 1
  have hkm : (k + 1) + m = heightOfL L := by dsimp [k, m]; omega
  obtain ⟨ΩR, hFΩR, μR, R, hexpR, hupR, hdnR⟩ := exists_iterated_round L hL (k + 1) m
  let cast0 : (towerLevel L hL (heightOfL L)).V ≃ (towerLevel L hL ((k + 1) + m)).V :=
    Equiv.cast (congrArg (fun j => (towerLevel L hL j).V) hkm.symm)
  have hcast_dist : ∀ x y : (towerLevel L hL (heightOfL L)).V,
      (towerLevel L hL ((k + 1) + m)).G.dist (cast0 x) (cast0 y) = G0.dist x y :=
    fun x y => towerLevel_dist_congr L hL hkm.symm x y
  let lvl := towerLevel L hL (k + 1)
  let R0 : ΩR → (towerLevel L hL (heightOfL L)).V → lvl.V := fun ω x => R ω (cast0 x)
  have hLpos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (by omega : 0 < L)
  have ha_pos : 0 < aConst := aConst_pos
  have hscale_eq : s = (qConst : ℝ) ^ m * (L : ℝ) := by
    dsimp only [s, scaleOf, m]; push_cast; rfl
  -- Radius of the rounded ball around `R0 ω z` in `lvl` and modulus `r₀ = ⌊a L / 16⌋`:
  let r0 : ℕ := Nat.floor (aConst * (L : ℝ) / 16)
  have haL_ge : (400000 : ℝ) ≤ aConst * (L : ℝ) := by
    have hLqR : (qConst : ℝ) ≤ (L : ℝ) := by exact_mod_cast hLq
    unfold aConst
    rw [qConst_eq, aInvConst_eq] at *
    push_cast at *; linarith
  have hr0_ge1 : 1 ≤ r0 := by
    have h2 : (2 : ℝ) ≤ aConst * (L : ℝ) / 16 := by linarith
    have : 2 ≤ r0 := Nat.le_floor h2
    omega
  have hr0_lb : aConst * (L : ℝ) / 32 ≤ (r0 : ℝ) := by
    have hlt := Nat.lt_floor_add_one (aConst * (L : ℝ) / 16)
    dsimp only [r0]; linarith
  have hr0_ub : (r0 : ℝ) ≤ aConst * (L : ℝ) / 16 := Nat.floor_le (by positivity)
  let Rbig : ℕ := Nat.floor (64 * aConst * (L : ℝ)) + 7
  -- Cardinality cap of any closed `Rbig`-ball in `lvl`: `≤ 2^(8 * Rbig)` ⇒ `card ^ 10 ≤ (2^L)^9`!
  have hRbig_le : 80 * Rbig ≤ 9 * L := by
    have hfl : (Nat.floor (64 * aConst * (L : ℝ)) : ℝ) ≤ 64 * aConst * (L : ℝ) :=
      Nat.floor_le (by positivity)
    have ha_small : 64 * aConst ≤ (1 : ℝ) / 1000 := by
      unfold aConst; rw [aInvConst_eq]; norm_num
    have hRreal : (80 * Rbig : ℝ) ≤ 9 * (L : ℝ) := by
      dsimp only [Rbig]; push_cast
      have : 64 * aConst * (L : ℝ) ≤ (1 / 1000 : ℝ) * (L : ℝ) :=
        mul_le_mul_of_nonneg_right ha_small hLpos.le
      have hL5000 : (5000 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
      linarith
    exact_mod_cast hRreal
  -- For each realization `ω : ΩR`, partition `B_lvl(R0 ω z, Rbig)` using `sparse_random_partition` at modulus `r0`!
  have hpart_ω : ∀ ω : ΩR,
      let c := R0 ω z
      let BigBall : Finset lvl.V := univ.filter fun v => lvl.G.dist c v ≤ Rbig
      ∃ Pω : RandomPartition BigBall,
        (∀ s' (u v : BigBall), Pω.part s' u = Pω.part s' v → lvl.G.dist u.1 v.1 ≤ 2 * r0) ∧
        (∀ u v : BigBall, (lvl.G.induce (BigBall : Set lvl.V)).Reachable u v →
          Pω.sepProb u v ≤ (4096 / (L : ℝ) + 1 / (r0 : ℝ)) *
            ((lvl.G.induce (BigBall : Set lvl.V)).dist u v : ℝ)) := by
    intro ω c BigBall
    have hBB_card : BigBall.card ^ 10 ≤ (2 ^ L) ^ 9 := by
      have hball := card_closedBall_le_pow lvl.G lvl.deg_le c Rbig
      have heq : BigBall = univ.filter fun v : lvl.V => lvl.G.Reachable c v ∧ lvl.G.dist c v ≤ Rbig := by
        ext v; simp [BigBall, lvl.conn.preconnected c v]
      have hle : BigBall.card ≤ 2 ^ (8 * Rbig) := by
        rw [heq]; exact hball.trans (pow_201_le_pow_two Rbig)
      calc BigBall.card ^ 10
          ≤ (2 ^ (8 * Rbig)) ^ 10 := Nat.pow_le_pow_left hle 10
        _ = 2 ^ (80 * Rbig) := by rw [← Nat.pow_mul]; congr 1; ring
        _ ≤ 2 ^ (L * 9) := Nat.pow_le_pow_right (by decide) (by omega)
        _ = (2 ^ L) ^ 9 := Nat.pow_mul 2 L 9
    have hsp : IsSparse (lvl.G.induce (BigBall : Set lvl.V)) (1 + 4096 / (L : ℝ)) := by
      apply isSparse_induce_of_nat_bound lvl.G BigBall (by omega)
      intro U hUsub hUne
      apply lvl.sparse U hUne
      intro b
      have hle : (U.filter fun v => lvl.proj v = b).card ≤ BigBall.card :=
        (card_le_card (filter_subset _ _)).trans (card_le_card hUsub)
      exact (Nat.pow_le_pow_left hle 10).trans hBB_card
    obtain ⟨Pω, hdiam, _, hsep⟩ :=
      sparse_random_partition (lvl.G.induce (BigBall : Set lvl.V))
        (by positivity : (0 : ℝ) ≤ 4096 / (L : ℝ)) hsp hr0_ge1
    exact ⟨Pω, fun s' u v h => (dist_le_induce_dist (hdiam s' u v h).1).trans (hdiam s' u v h).2, hsep⟩
  choose Pω hPω_diam hPω_sep using hpart_ω
  -- Every `x ∈ Ball` rounds into `BigBall` (in fact within `32 a L + 3` of `R0 ω z`)!
  have hx_near_c : ∀ (ω : ΩR) (x : Ball), (lvl.G.dist (R0 ω z) (R0 ω x.1) : ℝ) ≤ 32 * aConst * (L : ℝ) + 3 := by
    intro ω x
    have hup := hupR ω (cast0 z) (cast0 x.1)
    rw [hcast_dist z x.1] at hup
    have hgeom := inv_qConst_geom_sum_le m
    have hxB : (G0.dist z x.1 : ℝ) ≤ 32 * aConst * s := (mem_filter.mp x.2).2
    have hqm_pos : (0 : ℝ) < (qConst : ℝ) ^ m := by
      have : (0 : ℝ) < (qConst : ℝ) := by have := qConst_ge_four; positivity
      exact pow_pos this m
    have hdiv : (G0.dist z x.1 : ℝ) / (qConst : ℝ) ^ m ≤ 32 * aConst * (L : ℝ) := by
      rw [div_le_iff₀ hqm_pos]
      rw [hscale_eq] at hxB; linarith
    linarith
  have hx_in_BB : ∀ (ω : ΩR) (x : Ball), lvl.G.dist (R0 ω z) (R0 ω x.1) ≤ Rbig := by
    intro ω x
    have h1 := hx_near_c ω x
    have hlt := Nat.lt_floor_add_one (64 * aConst * (L : ℝ))
    have h2 : (lvl.G.dist (R0 ω z) (R0 ω x.1) : ℝ) ≤ (Rbig : ℝ) := by
      dsimp only [Rbig]; push_cast; linarith [show (0 : ℝ) ≤ aConst * (L : ℝ) by positivity]
    exact_mod_cast h2
  let Ωtot := Σ ω : ΩR, (Pω ω).Ω
  let lawTot : Law Ωtot :=
    { w := fun p => μR.w p.1 * (Pω p.1).law.w p.2
      pos := fun p => mul_nonneg (μR.pos p.1) ((Pω p.1).law.pos p.2)
      total := by
        rw [Fintype.sum_sigma]
        have hinner : ∀ ω : ΩR, ∑ s' : (Pω ω).Ω, μR.w ω * (Pω ω).law.w s' = μR.w ω := fun ω => by
          rw [← mul_sum, (Pω ω).law.total, mul_one]
        simp_rw [hinner]; exact μR.total }
  let Ptot : RandomPartition Ball :=
    ⟨Ωtot, lawTot, fun p x =>
      (Pω p.1).part p.2 ⟨R0 p.1 x.1, mem_filter.mpr ⟨mem_univ _, hx_in_BB p.1 x⟩⟩⟩
  refine ⟨Ptot, ?_, ?_⟩
  · -- Diameter `≤ a * s / 4`!
    intro ⟨ω, s'⟩ x y hsame
    have hdiam := hPω_diam ω s' ⟨R0 ω x.1, mem_filter.mpr ⟨mem_univ _, hx_in_BB ω x⟩⟩
      ⟨R0 ω y.1, mem_filter.mpr ⟨mem_univ _, hx_in_BB ω y⟩⟩ hsame
    have hdn := hdnR ω (cast0 x.1) (cast0 y.1)
    rw [hcast_dist x.1 y.1] at hdn
    have hgeom := qConst_geom_sum_le m
    have hqm0 : (0 : ℝ) ≤ (qConst : ℝ) ^ m := by positivity
    have hdiamR : (lvl.G.dist (R0 ω x.1) (R0 ω y.1) : ℝ) ≤ aConst * (L : ℝ) / 8 := by
      have h1 : (lvl.G.dist (R0 ω x.1) (R0 ω y.1) : ℝ) ≤ ((2 * r0 : ℕ) : ℝ) := by exact_mod_cast hdiam
      push_cast at h1; linarith
    have hq4 : (4 : ℝ) ≤ (qConst : ℝ) := by exact_mod_cast qConst_ge_four
    have hcast_c : ((HConst * L + 2 * qConst : ℕ) : ℝ) = (HConst : ℝ) * (L : ℝ) + 2 * (qConst : ℝ) := by
      push_cast; rfl
    rw [hcast_c] at hdn
    have herr : ((HConst : ℝ) * (L : ℝ) + 2 * (qConst : ℝ)) / ((qConst : ℝ) - 1) ≤ aConst * (L : ℝ) / 8 := by
      rw [div_le_iff₀ (by linarith)]
      have hLqR : (qConst : ℝ) ≤ (L : ℝ) := by exact_mod_cast hLq
      have hnum : (HConst : ℝ) * (L : ℝ) + 2 * (qConst : ℝ) ≤ 1002 * (L : ℝ) := by
        unfold HConst; norm_num; linarith
      have hden : 1002 * (L : ℝ) ≤ (aConst * (L : ℝ) / 8) * ((qConst : ℝ) - 1) := by
        have hcoef : (1002 : ℝ) ≤ (aConst / 8) * ((qConst : ℝ) - 1) := by
          unfold aConst; rw [qConst_eq, aInvConst_eq]; norm_num
        nlinarith
      linarith
    have hstep1 : (G0.dist x.1 y.1 : ℝ) ≤
        (qConst : ℝ) ^ m * (aConst * (L : ℝ) / 8) +
        (((HConst : ℝ) * (L : ℝ) + 2 * (qConst : ℝ)) / ((qConst : ℝ) - 1)) * (qConst : ℝ) ^ m := by
      have hmul1 := mul_le_mul_of_nonneg_left hdiamR hqm0
      have hmul2 := mul_le_mul_of_nonneg_left hgeom (by positivity : (0 : ℝ) ≤ (HConst : ℝ) * (L : ℝ) + 2 * (qConst : ℝ))
      have hrew : ((HConst : ℝ) * (L : ℝ) + 2 * (qConst : ℝ)) * ((qConst : ℝ) ^ m / ((qConst : ℝ) - 1)) =
          (((HConst : ℝ) * (L : ℝ) + 2 * (qConst : ℝ)) / ((qConst : ℝ) - 1)) * (qConst : ℝ) ^ m := by ring
      linarith
    rw [hscale_eq]
    nlinarith
  · -- Separation probability `≤ (K / a) * D(x, y) / s`!
    intro x y
    have havg : Ptot.sepProb x y = μR.avg fun ω =>
        (Pω ω).sepProb ⟨R0 ω x.1, mem_filter.mpr ⟨mem_univ _, hx_in_BB ω x⟩⟩
          ⟨R0 ω y.1, mem_filter.mpr ⟨mem_univ _, hx_in_BB ω y⟩⟩ := by
      unfold RandomPartition.sepProb Law.prob Law.avg
      change ∑ p : Ωtot, μR.w p.1 * (Pω p.1).law.w p.2 *
          bit ((Pω p.1).part p.2 ⟨R0 p.1 x.1, _⟩ ≠ (Pω p.1).part p.2 ⟨R0 p.1 y.1, _⟩) =
        ∑ ω : ΩR, μR.w ω * ∑ s' : (Pω ω).Ω, (Pω ω).law.w s' *
          bit ((Pω ω).part s' ⟨R0 ω x.1, _⟩ ≠ (Pω ω).part s' ⟨R0 ω y.1, _⟩)
      rw [Fintype.sum_sigma]; simp only [mul_sum, mul_assoc]
    have hpt : ∀ ω : ΩR,
        (Pω ω).sepProb ⟨R0 ω x.1, mem_filter.mpr ⟨mem_univ _, hx_in_BB ω x⟩⟩
          ⟨R0 ω y.1, mem_filter.mpr ⟨mem_univ _, hx_in_BB ω y⟩⟩ ≤
        ((KConst / aConst) / (L : ℝ)) * (lvl.G.dist (R0 ω x.1) (R0 ω y.1) : ℝ) := by
      intro ω
      set d := lvl.G.dist (R0 ω x.1) (R0 ω y.1)
      by_cases hsmall : (d : ℝ) ≤ 32 * aConst * (L : ℝ) + 3
      · -- Shortest path from `R0 ω x` to `R0 ω y` stays inside `BigBall`!
        let BigBall : Finset lvl.V := univ.filter fun v => lvl.G.dist (R0 ω z) v ≤ Rbig
        obtain ⟨p, hp⟩ := (lvl.conn.preconnected (R0 ω x.1) (R0 ω y.1)).exists_walk_length_eq_dist
        have hwin : ∀ w ∈ p.support, w ∈ BigBall := by
          intro w hw
          have hsp := SimpleGraph.Walk.take_spec p hw
          have hlen_sum : (p.takeUntil w hw).length + (p.dropUntil w hw).length = p.length := by
            rw [← SimpleGraph.Walk.length_append, hsp]
          have hdxw : lvl.G.dist (R0 ω x.1) w ≤ d := (lvl.G.dist_le (p.takeUntil w hw)).trans (by omega)
          have htri := simpleGraph_dist_triangle lvl.conn (R0 ω z) (R0 ω x.1) w
          have htriR : (lvl.G.dist (R0 ω z) w : ℝ) ≤
              (lvl.G.dist (R0 ω z) (R0 ω x.1) : ℝ) + (d : ℝ) := by exact_mod_cast htri.trans (Nat.add_le_add_left hdxw _)
          have hlt := Nat.lt_floor_add_one (64 * aConst * (L : ℝ))
          have hleR : (lvl.G.dist (R0 ω z) w : ℝ) ≤ (Rbig : ℝ) := by
            dsimp only [Rbig]; push_cast; linarith [hx_near_c ω x]
          exact mem_filter.mpr ⟨mem_univ _, by exact_mod_cast hleR⟩
        obtain ⟨hrBB, hdBB⟩ := induce_dist_le_of_support_subset p
          (mem_filter.mpr ⟨mem_univ _, hx_in_BB ω x⟩)
          (mem_filter.mpr ⟨mem_univ _, hx_in_BB ω y⟩) hwin
        have hsep := hPω_sep ω ⟨R0 ω x.1, mem_filter.mpr ⟨mem_univ _, hx_in_BB ω x⟩⟩
          ⟨R0 ω y.1, mem_filter.mpr ⟨mem_univ _, hx_in_BB ω y⟩⟩ hrBB
        have hdBB_le : ((lvl.G.induce (BigBall : Set lvl.V)).dist
            ⟨R0 ω x.1, mem_filter.mpr ⟨mem_univ _, hx_in_BB ω x⟩⟩
            ⟨R0 ω y.1, mem_filter.mpr ⟨mem_univ _, hx_in_BB ω y⟩⟩ : ℝ) ≤ (d : ℝ) := by
          exact_mod_cast hdBB.trans_eq hp
        have hcoef : 4096 / (L : ℝ) + 1 / (r0 : ℝ) ≤ (KConst / aConst) / (L : ℝ) := by
          have hr0_inv : 1 / (r0 : ℝ) ≤ 32 / (aConst * (L : ℝ)) := by
            calc 1 / (r0 : ℝ) ≤ 1 / (aConst * (L : ℝ) / 32) :=
                  one_div_le_one_div_of_le (by positivity) hr0_lb
              _ = 32 / (aConst * (L : ℝ)) := by field_simp [ha_pos.ne', hLpos.ne']
          have hsum : 4096 / (L : ℝ) + 32 / (aConst * (L : ℝ)) =
              ((4096 * aConst + 32) / aConst) / (L : ℝ) := by field_simp [ha_pos.ne', hLpos.ne']
          have hnum : 4096 * aConst + 32 ≤ (KConst : ℝ) := by
            rw [KConst_eq]; unfold aConst; rw [aInvConst_eq]; norm_num
          have hle2 : ((4096 * aConst + 32) / aConst) / (L : ℝ) ≤ (KConst / aConst) / (L : ℝ) :=
            div_le_div_of_nonneg_right (div_le_div_of_nonneg_right hnum ha_pos.le) hLpos.le
          linarith
        calc (Pω ω).sepProb _ _
            ≤ (4096 / (L : ℝ) + 1 / (r0 : ℝ)) * (d : ℝ) :=
              hsep.trans (mul_le_mul_of_nonneg_left hdBB_le (by positivity))
          _ ≤ ((KConst / aConst) / (L : ℝ)) * (d : ℝ) :=
              mul_le_mul_of_nonneg_right hcoef (by positivity)
      · -- Large image distance `d > 32 a L + 3`: RHS `> 32 * KConst ≥ 1 ≥ sepProb`!
        push Not at hsmall
        have hge1 : (1 : ℝ) ≤ ((KConst / aConst) / (L : ℝ)) * (d : ℝ) := by
          have h1 : 32 * aConst * (L : ℝ) ≤ (d : ℝ) := by linarith
          have h2 : ((KConst / aConst) / (L : ℝ)) * (32 * aConst * (L : ℝ)) = 32 * (KConst : ℝ) := by
            field_simp [ha_pos.ne', hLpos.ne']
          have h3 : (1 : ℝ) ≤ 32 * (KConst : ℝ) := by rw [KConst_eq]; norm_num
          have h4 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ (KConst / aConst) / (L : ℝ))
          linarith
        exact ((Pω ω).sepProb_le_one _ _).trans hge1
    rw [havg, hscale_eq]
    calc μR.avg (fun ω => (Pω ω).sepProb _ _)
        ≤ μR.avg (fun ω => ((KConst / aConst) / (L : ℝ)) * (lvl.G.dist (R0 ω x.1) (R0 ω y.1) : ℝ)) :=
          μR.mono hpt
      _ = ((KConst / aConst) / (L : ℝ)) * μR.avg (fun ω => (lvl.G.dist (R0 ω x.1) (R0 ω y.1) : ℝ)) :=
          μR.mul _ _
      _ ≤ ((KConst / aConst) / (L : ℝ)) * ((G0.dist x.1 y.1 : ℝ) / (qConst : ℝ) ^ m) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          have h := hexpR (cast0 x.1) (cast0 y.1)
          rwa [hcast_dist x.1 y.1] at h
      _ = (KConst / aConst) * (G0.dist x.1 y.1 : ℝ) / ((qConst : ℝ) ^ m * (L : ℝ)) := by ring

end SmallSetsAndBalls

end ZeroExt
