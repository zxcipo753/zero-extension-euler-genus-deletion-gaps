module
public import ZeroExt.SmallPartitions

@[expose] public section
noncomputable section
namespace ZeroExt
open Finset
open scoped Classical

/-! ### Section 7.2: Spread, Lower Median, Coarea (`eq:median`), and Expanding Bundle Lemma (`lem:bundle`) -/

section MetricSpreadHelpers

variable {T : Type} [Fintype T] [Nonempty T]

/-- Spread is 1-Lipschitz in Earthmover distance `W`. -/
theorem W_spread_lip (d : Distance T) (μ ν : Law T) :
    |d.spread μ - d.spread ν| ≤ W d μ ν := by
  apply abs_le.mpr
  constructor
  · have h := d.spread_diff (W_test d ν μ)
    rw [W_symm] at h; linarith
  · exact d.spread_diff (W_test d μ ν)

/-- Distance between minimizing centers of `μ` and `ν` is at most `spread(μ) + W(μ, ν) + spread(ν)`. -/
theorem W_center_dist (d : Distance T) (μ ν : Law T) (z₁ z₂ : T)
    (h₁ : d.spread μ = μ.avg fun x => d.D x z₁)
    (h₂ : d.spread ν = ν.avg fun x => d.D x z₂) :
    d.D z₁ z₂ ≤ d.spread μ + W d μ ν + d.spread ν := by
  have htest := (le_abs_self _).trans (W_test d μ ν (fun x => d.D x z₂) (d.radial z₂))
  have havg : d.D z₁ z₂ ≤ μ.avg (fun x => d.D x z₁) + μ.avg (fun x => d.D x z₂) := by
    rw [← Law.add]
    exact μ.lower fun x => by
      have h := d.tri z₁ x z₂
      rw [d.symm z₁ x] at h
      exact h
  linarith

/-- Unweighted graph distance of a connected finite simple graph packaged as a `Distance`. -/
def simpleGraphDist {X : Type} (G : SimpleGraph X) (hconn : G.Connected) : Distance X where
  D u v := (G.dist u v : ℝ)
  refl u := by simp
  symm u v := by simp [SimpleGraph.dist_comm]
  tri u v w := by exact_mod_cast simpleGraph_dist_triangle hconn u v w

end MetricSpreadHelpers

/-! ### Lower Median and Finite Coarea Inequality (`eq:median`) on an Expanding Bundle -/

section ExpandingBundleCoarea

variable {F : Type} [Fintype F] [Nonempty F]

/-- Lower median of a scalar function `h : Bool × F → ℝ`: the smallest value `y` achieved by `h`
such that at least `|F|` vertices satisfy `h v ≤ y`. -/
def lowerMedian (h : Bool × F → ℝ) : ℝ :=
  let Vals : Finset ℝ := (univ : Finset (Bool × F)).image h
  let Good : Finset ℝ := Vals.filter fun y =>
    Fintype.card F ≤ (univ.filter fun v : Bool × F => h v ≤ y).card
  have hGood_ne : Good.Nonempty := by
    have hVne : Vals.Nonempty := univ_nonempty.image h
    let ymax := Vals.max' hVne
    refine ⟨ymax, mem_filter.mpr ⟨max'_mem Vals hVne, ?_⟩⟩
    have hall : (univ.filter fun v : Bool × F => h v ≤ ymax) = univ := by
      ext v; simp [ymax, le_max' Vals (h v) (mem_image_of_mem h (mem_univ v))]
    rw [hall, card_univ, Fintype.card_prod, Fintype.card_bool]
    omega
  Good.min' hGood_ne

theorem lowerMedian_gt_card_le (h : Bool × F → ℝ) :
    (univ.filter fun v : Bool × F => lowerMedian h < h v).card ≤ Fintype.card F := by
  let Vals : Finset ℝ := (univ : Finset (Bool × F)).image h
  let Good : Finset ℝ := Vals.filter fun y =>
    Fintype.card F ≤ (univ.filter fun v : Bool × F => h v ≤ y).card
  have hmem : lowerMedian h ∈ Good := Finset.min'_mem Good _
  have hge : Fintype.card F ≤ (univ.filter fun v : Bool × F => h v ≤ lowerMedian h).card :=
    (mem_filter.mp hmem).2
  have hcomp : (univ.filter fun v : Bool × F => lowerMedian h < h v).card +
      (univ.filter fun v : Bool × F => h v ≤ lowerMedian h).card = 2 * Fintype.card F := by
    have hdisj : Disjoint (univ.filter fun v : Bool × F => lowerMedian h < h v)
        (univ.filter fun v : Bool × F => h v ≤ lowerMedian h) := by
      rw [Finset.disjoint_left]; intro v h1 h2
      linarith [(mem_filter.mp h1).2, (mem_filter.mp h2).2]
    have hunion : (univ.filter fun v : Bool × F => lowerMedian h < h v) ∪
        (univ.filter fun v : Bool × F => h v ≤ lowerMedian h) = univ := by
      ext v; simp only [mem_union, mem_filter, mem_univ, true_and, iff_true]
      exact lt_or_ge (lowerMedian h) (h v)
    rw [← card_union_of_disjoint hdisj, hunion, card_univ, Fintype.card_prod, Fintype.card_bool]
  omega

theorem lowerMedian_lt_card_lt (h : Bool × F → ℝ) :
    (univ.filter fun v : Bool × F => h v < lowerMedian h).card < Fintype.card F := by
  let Slt : Finset (Bool × F) := univ.filter fun v => h v < lowerMedian h
  by_cases hne : Slt.Nonempty
  · let y' := (Slt.image h).max' (hne.image h)
    have hy'_mem : y' ∈ Slt.image h := max'_mem _ _
    rcases mem_image.mp hy'_mem with ⟨v₀, hv₀, hy₀⟩
    have hy'_lt : y' < lowerMedian h := hy₀ ▸ (mem_filter.mp hv₀).2
    have hsub : Slt ⊆ univ.filter fun v : Bool × F => h v ≤ y' := fun v hv =>
      mem_filter.mpr ⟨mem_univ _, le_max' (Slt.image h) (h v) (mem_image_of_mem h hv)⟩
    have hlt_n : (univ.filter fun v : Bool × F => h v ≤ y').card < Fintype.card F := by
      by_contra hge; push Not at hge
      have hy'_good : y' ∈ ((univ : Finset (Bool × F)).image h).filter
          (fun y => Fintype.card F ≤ (univ.filter fun v : Bool × F => h v ≤ y).card) :=
        mem_filter.mpr ⟨mem_image_of_mem h (mem_univ v₀) |> (hy₀ ▸ ·), hge⟩
      have hmin_le : lowerMedian h ≤ y' := Finset.min'_le _ _ hy'_good
      linarith
    exact (card_le_card hsub).trans_lt hlt_n
  · change Slt.card < Fintype.card F
    rw [Finset.not_nonempty_iff_eq_empty.mp hne, card_empty]
    exact Fintype.card_pos

theorem lowerMedian_le_of_card_ge (h : Bool × F → ℝ) (B : ℝ)
    (hcard : Fintype.card F ≤ (univ.filter fun v : Bool × F => h v ≤ B).card) :
    lowerMedian h ≤ B := by
  let Sle : Finset (Bool × F) := univ.filter fun v => h v ≤ B
  have hne : Sle.Nonempty := Finset.card_pos.mp (lt_of_lt_of_le Fintype.card_pos hcard)
  let y' := (Sle.image h).max' (hne.image h)
  have hy'_mem : y' ∈ Sle.image h := max'_mem _ _
  rcases mem_image.mp hy'_mem with ⟨v₀, hv₀, hy₀⟩
  have hy'_le_B : y' ≤ B := hy₀ ▸ (mem_filter.mp hv₀).2
  have hsub : Sle ⊆ univ.filter fun v : Bool × F => h v ≤ y' := fun v hv =>
    mem_filter.mpr ⟨mem_univ _, le_max' (Sle.image h) (h v) (mem_image_of_mem h hv)⟩
  have hy'_good : y' ∈ ((univ : Finset (Bool × F)).image h).filter
      (fun y => Fintype.card F ≤ (univ.filter fun v : Bool × F => h v ≤ y).card) :=
    mem_filter.mpr ⟨hy₀ ▸ mem_image_of_mem h (mem_univ v₀), hcard.trans (card_le_card hsub)⟩
  exact (Finset.min'_le _ _ hy'_good).trans hy'_le_B

/-- Finite-slice coarea decomposition of `|a - b|` on any sorted finite real set `S` containing `a, b`. -/
theorem abs_sub_eq_sum_slices (S : Finset ℝ) (hS2 : 2 ≤ S.card)
    {a b : ℝ} (ha : a ∈ S) (hb : b ∈ S) :
    let e : Fin S.card ≃o S := S.orderIsoOfFin rfl
    let t : Fin S.card → ℝ := fun k => (e k).1
    |a - b| = ∑ j : Fin (S.card - 1),
      (t ⟨j.1 + 1, by omega⟩ - t ⟨j.1, by omega⟩) *
        bit (¬ (a ≤ t ⟨j.1, by omega⟩ ↔ b ≤ t ⟨j.1, by omega⟩)) := by
  intro e t
  have hsm : StrictMono t := fun i j hij => e.strictMono hij
  have hle_iff : ∀ p q : Fin S.card, t p ≤ t q ↔ p.1 ≤ q.1 := fun p q =>
    ⟨fun h => hsm.le_iff_le.mp h, fun h => hsm.monotone h⟩
  -- Helper for ordered indices `p ≤ q`:
  have hord : ∀ p q : Fin S.card, p.1 ≤ q.1 →
      t q - t p = ∑ j : Fin (S.card - 1),
        (t ⟨j.1 + 1, by omega⟩ - t ⟨j.1, by omega⟩) *
          bit (p.1 ≤ j.1 ∧ j.1 < q.1) := by
    intro p q hpq
    have haux : ∀ m (hm : m ≤ S.card - 1),
        ∑ j : Fin m, (t ⟨j.1 + 1, by omega⟩ - t ⟨j.1, by omega⟩) *
            bit (p.1 ≤ j.1 ∧ j.1 < q.1) =
          t ⟨min q.1 (max p.1 m), by omega⟩ - t p := by
      intro m
      induction m with
      | zero =>
        intro _
        simp only [Finset.univ_eq_empty, Finset.sum_empty, max_eq_left (Nat.zero_le p.1),
          min_eq_right hpq, Fin.eta, sub_self]
      | succ m ih =>
        intro hm
        rw [Fin.sum_univ_castSucc]
        simp only [Fin.val_castSucc, Fin.val_last]
        rw [ih (by omega)]
        by_cases hc : p.1 ≤ m ∧ m < q.1
        · have h1 : min q.1 (max p.1 m) = m := by omega
          have h2 : min q.1 (max p.1 (m + 1)) = m + 1 := by omega
          have hfin1 : (⟨min q.1 (max p.1 m), by omega⟩ : Fin S.card) = ⟨m, by omega⟩ := Fin.ext h1
          have hfin2 : (⟨min q.1 (max p.1 (m + 1)), by omega⟩ : Fin S.card) = ⟨m + 1, by omega⟩ := Fin.ext h2
          simp only [bit, hc, and_self, ite_true, mul_one, hfin1, hfin2]
          ring
        · have h12 : min q.1 (max p.1 m) = min q.1 (max p.1 (m + 1)) := by omega
          have hfin : (⟨min q.1 (max p.1 m), by omega⟩ : Fin S.card) =
              ⟨min q.1 (max p.1 (m + 1)), by omega⟩ := Fin.ext h12
          simp only [bit, hc, ite_false, mul_zero, add_zero, hfin]
    have htot := haux (S.card - 1) le_rfl
    have hmax : min q.1 (max p.1 (S.card - 1)) = q.1 := by have := q.2; omega
    have hfin : (⟨min q.1 (max p.1 (S.card - 1)), by omega⟩ : Fin S.card) = q := Fin.ext hmax
    rw [hfin] at htot
    exact htot.symm
  obtain ⟨pa, hpa⟩ := e.surjective ⟨a, ha⟩
  obtain ⟨pb, hpb⟩ := e.surjective ⟨b, hb⟩
  have hta : t pa = a := congrArg Subtype.val hpa
  have htb : t pb = b := congrArg Subtype.val hpb
  rcases le_total pa.1 pb.1 with hle | hle
  · have hab : a ≤ b := by rw [← hta, ← htb]; exact hsm.monotone hle
    rw [abs_of_nonpos (sub_nonpos.mpr hab), neg_sub, ← hta, ← htb, hord pa pb hle]
    apply sum_congr rfl; intro j _
    congr 2; apply propext
    rw [hle_iff pa ⟨j.1, by omega⟩, hle_iff pb ⟨j.1, by omega⟩]
    dsimp only; omega
  · have hba : b ≤ a := by rw [← hta, ← htb]; exact hsm.monotone hle
    rw [abs_of_nonneg (sub_nonneg.mpr hba), ← hta, ← htb, hord pb pa hle]
    apply sum_congr rfl; intro j _
    congr 2; apply propext
    rw [hle_iff pa ⟨j.1, by omega⟩, hle_iff pb ⟨j.1, by omega⟩]
    dsimp only; omega

/-- **Equation `(eq:median)`** on an expanding bundle: for any scalar function `h : Bool × F → ℝ`
with lower median `m₀ = lowerMedian h`,
`∑ v, |h v - m₀| ≤ ∑ b, ∑ x, |h (false, x) - h (true, matchings b x)|`. -/
theorem eq_median (matchings : Fin dConst → Equiv.Perm F)
    (hexp : ∀ X Y : Finset F, X.card + Y.card ≤ Fintype.card F →
      ((X.card + Y.card : ℕ) : ℝ) ≤
        ∑ b : Fin dConst, ∑ x : F, bit (¬ (x ∈ X ↔ matchings b x ∈ Y)))
    (h : Bool × F → ℝ) :
    ∑ v : Bool × F, |h v - lowerMedian h| ≤
      ∑ b : Fin dConst, ∑ x : F, |h (false, x) - h (true, matchings b x)| := by
  let m₀ := lowerMedian h
  let S : Finset ℝ := insert m₀ ((univ : Finset (Bool × F)).image h)
  have hm₀S : m₀ ∈ S := mem_insert_self _ _
  have hvS : ∀ v : Bool × F, h v ∈ S := fun v => mem_insert_of_mem (mem_image_of_mem h (mem_univ v))
  by_cases hS2 : 2 ≤ S.card
  · let e : Fin S.card ≃o S := S.orderIsoOfFin rfl
    let t : Fin S.card → ℝ := fun k => (e k).1
    have hsm : StrictMono t := fun i j hij => e.strictMono hij
    have hslice : ∀ j : Fin (S.card - 1),
        ∑ v : Bool × F, bit (¬ (h v ≤ t ⟨j.1, by omega⟩ ↔ m₀ ≤ t ⟨j.1, by omega⟩)) ≤
        ∑ b : Fin dConst, ∑ x : F,
          bit (¬ (h (false, x) ≤ t ⟨j.1, by omega⟩ ↔ h (true, matchings b x) ≤ t ⟨j.1, by omega⟩)) := by
      intro j
      set c := t ⟨j.1, by omega⟩
      -- Helper connecting any vertex subset `A` of size `≤ |F|` to `hexp`:
      have hcut_of_set : ∀ A : Finset (Bool × F), A.card ≤ Fintype.card F →
          ∑ v : Bool × F, bit (v ∈ A) ≤
          ∑ b : Fin dConst, ∑ x : F, bit (¬ ((false, x) ∈ A ↔ (true, matchings b x) ∈ A)) := by
        intro A hA
        let X : Finset F := univ.filter fun x => (false, x) ∈ A
        let Y : Finset F := univ.filter fun y => (true, y) ∈ A
        have hAcard : A.card = X.card + Y.card := by
          have hpart : A = X.image (fun x => (false, x)) ∪ Y.image (fun y => (true, y)) := by
            ext ⟨b, x⟩; cases b <;> simp [X, Y]
          have hdisj : Disjoint (X.image (fun x => (false, x))) (Y.image (fun y => (true, y))) := by
            rw [Finset.disjoint_left]; intro p h1 h2
            rcases mem_image.mp h1 with ⟨_, _, rfl⟩
            rcases mem_image.mp h2 with ⟨_, _, heq⟩; cases heq
          rw [hpart, card_union_of_disjoint hdisj,
            card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2),
            card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2)]
        have hex := hexp X Y (hAcard ▸ hA)
        have hlhs : ∑ v : Bool × F, bit (v ∈ A) = (A.card : ℝ) := by
          calc ∑ v : Bool × F, bit (v ∈ A)
              = ∑ v ∈ A, bit (v ∈ A) := by
                symm; apply Finset.sum_subset (subset_univ A)
                intro v _ hv; unfold bit; split_ifs; rfl
            _ = ∑ _v ∈ A, (1 : ℝ) := sum_congr rfl fun v hv => by unfold bit; split_ifs; rfl
            _ = (A.card : ℝ) := by simp
        have hrhs : ∑ b : Fin dConst, ∑ x : F, bit (¬ ((false, x) ∈ A ↔ (true, matchings b x) ∈ A)) =
            ∑ b : Fin dConst, ∑ x : F, bit (¬ (x ∈ X ↔ matchings b x ∈ Y)) := by
          apply sum_congr rfl; intro b _
          apply sum_congr rfl; intro x _
          congr 1; apply propext
          simp [X, Y]
        rw [hlhs, hrhs, hAcard]
        exact hex
      by_cases hmc : m₀ ≤ c
      · let A : Finset (Bool × F) := univ.filter fun v => c < h v
        have hAcard : A.card ≤ Fintype.card F :=
          (card_le_card (fun v hv => mem_filter.mpr ⟨mem_univ _, hmc.trans_lt (mem_filter.mp hv).2⟩)).trans
            (lowerMedian_gt_card_le h)
        have h1 := hcut_of_set A hAcard
        have hl : ∀ v : Bool × F, bit (¬ (h v ≤ c ↔ m₀ ≤ c)) = bit (v ∈ A) := fun v => by
          congr 1; apply propext; simp [A, hmc]
        have hr : ∀ (b : Fin dConst) (x : F),
            bit (¬ (h (false, x) ≤ c ↔ h (true, matchings b x) ≤ c)) =
            bit (¬ ((false, x) ∈ A ↔ (true, matchings b x) ∈ A)) := fun b x => by
          congr 1; apply propext
          simp only [A, mem_filter, mem_univ, true_and]
          rcases le_or_gt (h (false, x)) c with h1 | h1 <;>
            rcases le_or_gt (h (true, matchings b x)) c with h2 | h2
          · simp [h1, h2, not_lt.mpr h1, not_lt.mpr h2]
          · simp [h1, h2, not_lt.mpr h1, not_le.mpr h2]
          · simp [h1, h2, not_le.mpr h1, not_lt.mpr h2]
          · simp [h1, h2, not_le.mpr h1, not_le.mpr h2]
        simpa only [hl, hr] using h1
      · push Not at hmc
        let A : Finset (Bool × F) := univ.filter fun v => h v ≤ c
        have hAcard : A.card ≤ Fintype.card F :=
          ((card_le_card (fun v hv => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hv).2.trans_lt hmc⟩)).trans_lt
            (lowerMedian_lt_card_lt h)).le
        have h1 := hcut_of_set A hAcard
        have hl : ∀ v : Bool × F, bit (¬ (h v ≤ c ↔ m₀ ≤ c)) = bit (v ∈ A) := fun v => by
          congr 1; apply propext; simp [A, not_le.mpr hmc]
        have hr : ∀ (b : Fin dConst) (x : F),
            bit (¬ (h (false, x) ≤ c ↔ h (true, matchings b x) ≤ c)) =
            bit (¬ ((false, x) ∈ A ↔ (true, matchings b x) ∈ A)) := fun b x => by
          congr 1; apply propext; simp [A]
        simpa only [hl, hr] using h1
    have hL_eq : ∑ v : Bool × F, |h v - m₀| =
        ∑ j : Fin (S.card - 1), (t ⟨j.1 + 1, by omega⟩ - t ⟨j.1, by omega⟩) *
          ∑ v : Bool × F, bit (¬ (h v ≤ t ⟨j.1, by omega⟩ ↔ m₀ ≤ t ⟨j.1, by omega⟩)) := by
      simp_rw [abs_sub_eq_sum_slices S hS2 (hvS _) hm₀S]
      rw [sum_comm]
      apply sum_congr rfl; intro j _; rw [mul_sum]
    have hR_eq : ∑ b : Fin dConst, ∑ x : F, |h (false, x) - h (true, matchings b x)| =
        ∑ j : Fin (S.card - 1), (t ⟨j.1 + 1, by omega⟩ - t ⟨j.1, by omega⟩) *
          ∑ b : Fin dConst, ∑ x : F,
            bit (¬ (h (false, x) ≤ t ⟨j.1, by omega⟩ ↔ h (true, matchings b x) ≤ t ⟨j.1, by omega⟩)) := by
      simp_rw [abs_sub_eq_sum_slices S hS2 (hvS _) (hvS _)]
      calc ∑ b : Fin dConst, ∑ x : F, ∑ j : Fin (S.card - 1),
              (t ⟨j.1 + 1, by omega⟩ - t ⟨j.1, by omega⟩) *
                bit (¬ (h (false, x) ≤ t ⟨j.1, by omega⟩ ↔ h (true, matchings b x) ≤ t ⟨j.1, by omega⟩))
          = ∑ b : Fin dConst, ∑ j : Fin (S.card - 1), ∑ x : F,
              (t ⟨j.1 + 1, by omega⟩ - t ⟨j.1, by omega⟩) *
                bit (¬ (h (false, x) ≤ t ⟨j.1, by omega⟩ ↔ h (true, matchings b x) ≤ t ⟨j.1, by omega⟩)) := by
              apply sum_congr rfl; intro b _; exact sum_comm
        _ = ∑ j : Fin (S.card - 1), ∑ b : Fin dConst, ∑ x : F,
              (t ⟨j.1 + 1, by omega⟩ - t ⟨j.1, by omega⟩) *
                bit (¬ (h (false, x) ≤ t ⟨j.1, by omega⟩ ↔ h (true, matchings b x) ≤ t ⟨j.1, by omega⟩)) := sum_comm
        _ = _ := by
              apply sum_congr rfl; intro j _
              simp_rw [mul_sum]
    rw [hL_eq, hR_eq]
    apply sum_le_sum; intro j _
    have hdt : 0 ≤ t ⟨j.1 + 1, by omega⟩ - t ⟨j.1, by omega⟩ :=
      sub_nonneg.mpr (hsm.monotone (show (⟨j.1, by omega⟩ : Fin S.card) ≤ ⟨j.1 + 1, by omega⟩ from Nat.le_succ j.1))
    exact mul_le_mul_of_nonneg_left (hslice j) hdt
  · -- `S.card ≤ 1`: every `h v = m₀`, so LHS = 0 ≤ RHS!
    have hcard1 : S.card ≤ 1 := by omega
    have hlhs0 : ∑ v : Bool × F, |h v - m₀| = 0 := by
      apply sum_eq_zero; intro v _
      have heq : h v = m₀ := Finset.card_le_one.mp hcard1 (h v) (hvS v) m₀ hm₀S
      simp [heq]
    rw [hlhs0]
    exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => abs_nonneg _

end ExpandingBundleCoarea

/-! ### Lemma 7.3 (`lem:bundle`, Spread in an Expanding Bundle) -/

/-- **Lemma 7.3 (`lem:bundle`, Spread in a bundle)**:
Let the `2 n` vertices of an expanding bundle (`n = 2^L`, `L ≥ qConst`) carry probability laws
`ν_v` on `T = V(G_0)` with uniform average `νbar`. If `s = s_i` (`1 ≤ i ≤ t`),
`(1 / (d n)) ∑_{uv} W(ν_u, ν_v) ≤ (a / d) s`, and `spread(νbar) > (M + 1) s`,
then strictly fewer than `n` vertices satisfy `spread(ν_v) ≤ 4 a s`. -/
theorem lem_bundle (L : ℕ) (hLq : qConst ≤ L)
    (i : ℕ) (hi1 : 1 ≤ i) (hit : i ≤ heightOfL L)
    (matchings : Fin dConst → Equiv.Perm (Fin (2 ^ L)))
    (hexp : ∀ X Y : Finset (Fin (2 ^ L)), X.card + Y.card ≤ 2 ^ L →
      X.card + Y.card ≤
        ∑ b : Fin dConst, ∑ x : Fin (2 ^ L), if (x ∈ X ↔ matchings b x ∈ Y) then (0 : ℕ) else 1)
    (ν : Bool × Fin (2 ^ L) → Law (towerLevel L (by have := qConst_eq; omega) (heightOfL L)).V) :
    let hL : 5000 ≤ L := by have := qConst_eq; omega
    let G0 := towerLevel L hL (heightOfL L)
    let D := simpleGraphDist G0.G G0.conn
    let s := scaleOf L i
    have : Nonempty G0.V := G0.conn.nonempty
    have : Nonempty (Fin (2 ^ L)) := ⟨⟨0, by positivity⟩⟩
    let νbar : Law G0.V := (Law.uniform (Bool × Fin (2 ^ L))).bind ν
    (1 / ((dConst : ℝ) * (2 ^ L : ℝ))) *
        ∑ b : Fin dConst, ∑ x : Fin (2 ^ L), W D (ν (false, x)) (ν (true, matchings b x)) ≤
      (aConst / (dConst : ℝ)) * s →
    ((MConst : ℝ) + 1) * s < D.spread νbar →
    (univ.filter fun v : Bool × Fin (2 ^ L) => D.spread (ν v) ≤ 4 * aConst * s).card < 2 ^ L := by
  intro hL G0 D s _ _ νbar hWmean hsp_bar
  have : Nonempty G0.V := G0.conn.nonempty
  have : Nonempty (Fin (2 ^ L)) := ⟨⟨0, by positivity⟩⟩
  let n : ℕ := 2 ^ L
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hd_pos : (0 : ℝ) < (dConst : ℝ) := by unfold dConst; positivity
  have ha_pos : 0 < aConst := aConst_pos
  have hs_pos : 0 < s := by
    dsimp only [s, scaleOf]
    have hq : 0 < qConst := by have := qConst_ge_four; omega
    have hLp : 0 < L := by omega
    positivity
  have hhexp : ∀ X Y : Finset (Fin (2 ^ L)), X.card + Y.card ≤ Fintype.card (Fin (2 ^ L)) →
      ((X.card + Y.card : ℕ) : ℝ) ≤
        ∑ b : Fin dConst, ∑ x : Fin (2 ^ L), bit (¬ (x ∈ X ↔ matchings b x ∈ Y)) := by
    intro X Y hXY
    have h1 : ((X.card + Y.card : ℕ) : ℝ) ≤
        ((∑ b : Fin dConst, ∑ x : Fin (2 ^ L), if (x ∈ X ↔ matchings b x ∈ Y) then (0 : ℕ) else 1 : ℕ) : ℝ) := by
      exact_mod_cast hexp X Y (by rw [Fintype.card_fin] at hXY; exact hXY)
    refine h1.trans_eq ?_
    push_cast
    apply sum_congr rfl; intro b _
    apply sum_congr rfl; intro x _
    unfold bit
    by_cases hc : x ∈ X ↔ matchings b x ∈ Y <;> simp [hc]
  -- Sum form of transport bound: `∑ b, ∑ x, W ≤ a * s * n`:
  have hn_R : (n : ℝ) = (2 : ℝ) ^ L := by dsimp [n]; push_cast; rfl
  have hWsum : ∑ b : Fin dConst, ∑ x : Fin (2 ^ L), W D (ν (false, x)) (ν (true, matchings b x)) ≤
      aConst * s * (n : ℝ) := by
    have hmul := mul_le_mul_of_nonneg_left hWmean (show 0 ≤ (dConst : ℝ) * (n : ℝ) by positivity)
    rw [← hn_R] at hmul
    have hlhs : ((dConst : ℝ) * (n : ℝ)) * (1 / ((dConst : ℝ) * (n : ℝ)) *
        ∑ b : Fin dConst, ∑ x : Fin (2 ^ L), W D (ν (false, x)) (ν (true, matchings b x))) =
        ∑ b : Fin dConst, ∑ x : Fin (2 ^ L), W D (ν (false, x)) (ν (true, matchings b x)) := by
      field_simp [hd_pos.ne', hn_pos.ne']
    have hrhs : ((dConst : ℝ) * (n : ℝ)) * ((aConst / (dConst : ℝ)) * s) = aConst * s * (n : ℝ) := by
      field_simp [hd_pos.ne']
    linarith
  -- Suppose for contradiction that at least `n` vertices have `spread(ν_v) ≤ 4 a s`!
  by_contra hcontra; push Not at hcontra
  let h : Bool × Fin (2 ^ L) → ℝ := fun v => D.spread (ν v)
  have hm0_le : lowerMedian h ≤ 4 * aConst * s :=
    lowerMedian_le_of_card_ge h (4 * aConst * s) (by rw [Fintype.card_fin]; exact hcontra)
  -- 1. By `eq_median` and 1-Lipschitzness of spread, `∑ v, h v ≤ 10 a s n`:
  have hsum_h : ∑ v : Bool × Fin (2 ^ L), h v ≤ 10 * aConst * s * (n : ℝ) := by
    have hmed := eq_median matchings hhexp h
    have hlip : ∑ b : Fin dConst, ∑ x : Fin (2 ^ L), |h (false, x) - h (true, matchings b x)| ≤
        ∑ b : Fin dConst, ∑ x : Fin (2 ^ L), W D (ν (false, x)) (ν (true, matchings b x)) :=
      sum_le_sum fun b _ => sum_le_sum fun x _ => W_spread_lip D _ _
    have hdiff : ∑ v : Bool × Fin (2 ^ L), h v - (2 * (n : ℝ)) * lowerMedian h ≤
        ∑ v : Bool × Fin (2 ^ L), |h v - lowerMedian h| := by
      have hcard_bv : ((univ : Finset (Bool × Fin (2 ^ L))).card : ℝ) = 2 * (n : ℝ) := by
        rw [card_univ, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin]; dsimp [n]; push_cast; rfl
      calc ∑ v : Bool × Fin (2 ^ L), h v - (2 * (n : ℝ)) * lowerMedian h
          = ∑ v : Bool × Fin (2 ^ L), (h v - lowerMedian h) := by
              rw [sum_sub_distrib, sum_const, nsmul_eq_mul, hcard_bv]
        _ ≤ ∑ v : Bool × Fin (2 ^ L), |h v - lowerMedian h| := sum_le_sum fun v _ => le_abs_self _
    have h1 : (2 * (n : ℝ)) * lowerMedian h ≤ 8 * aConst * s * (n : ℝ) := by nlinarith
    have hasn : 0 ≤ aConst * s * (n : ℝ) := by positivity
    linarith
  -- 2. Pick minimizing centers `z v` for each `v : Bool × Fin (2 ^ L)`:
  have hz_ex : ∀ v : Bool × Fin (2 ^ L), ∃ z : G0.V, h v = (ν v).avg fun x => D.D x z :=
    fun v => D.spread_center (ν v)
  choose z hz_spec using hz_ex
  -- 3. Regularity gives `∑ b, ∑ x, D(z(false,x), z(true, m b x)) ≤ 11 d a s n`:
  have hDedge_sum : ∑ b : Fin dConst, ∑ x : Fin (2 ^ L),
      D.D (z (false, x)) (z (true, matchings b x)) ≤ 11 * (dConst : ℝ) * aConst * s * (n : ℝ) := by
    have hpw : ∀ (b : Fin dConst) (x : Fin (2 ^ L)),
        D.D (z (false, x)) (z (true, matchings b x)) ≤
        h (false, x) + W D (ν (false, x)) (ν (true, matchings b x)) + h (true, matchings b x) :=
      fun b x => W_center_dist D (ν (false, x)) (ν (true, matchings b x))
        (z (false, x)) (z (true, matchings b x)) (hz_spec _) (hz_spec _)
    have hsum_deg : ∑ b : Fin dConst, ∑ x : Fin (2 ^ L), (h (false, x) + h (true, matchings b x)) =
        (dConst : ℝ) * ∑ v : Bool × Fin (2 ^ L), h v := by
      have hinner : ∀ b : Fin dConst,
          ∑ x : Fin (2 ^ L), (h (false, x) + h (true, matchings b x)) = ∑ v : Bool × Fin (2 ^ L), h v := fun b => by
        rw [sum_add_distrib]
        have hperm : ∑ x : Fin (2 ^ L), h (true, matchings b x) = ∑ y : Fin (2 ^ L), h (true, y) :=
          Equiv.sum_comp (matchings b) (fun y => h (true, y))
        rw [hperm, Fintype.sum_prod_type, Fintype.sum_bool, add_comm]
      simp_rw [hinner, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hle1 : ∑ b : Fin dConst, ∑ x : Fin (2 ^ L), D.D (z (false, x)) (z (true, matchings b x)) ≤
        (dConst : ℝ) * ∑ v : Bool × Fin (2 ^ L), h v +
        ∑ b : Fin dConst, ∑ x : Fin (2 ^ L), W D (ν (false, x)) (ν (true, matchings b x)) := by
      calc ∑ b : Fin dConst, ∑ x : Fin (2 ^ L), D.D (z (false, x)) (z (true, matchings b x))
          ≤ ∑ b : Fin dConst, ∑ x : Fin (2 ^ L),
              ((h (false, x) + h (true, matchings b x)) +
                W D (ν (false, x)) (ν (true, matchings b x))) :=
            sum_le_sum fun b _ => sum_le_sum fun x _ => by linarith [hpw b x]
        _ = (∑ b : Fin dConst, ∑ x : Fin (2 ^ L), (h (false, x) + h (true, matchings b x))) +
            (∑ b : Fin dConst, ∑ x : Fin (2 ^ L), W D (ν (false, x)) (ν (true, matchings b x))) := by
            simp_rw [sum_add_distrib]
        _ = _ := by rw [hsum_deg]
    have hmul_d : (dConst : ℝ) * ∑ v : Bool × Fin (2 ^ L), h v ≤ 10 * (dConst : ℝ) * aConst * s * (n : ℝ) := by
      have := mul_le_mul_of_nonneg_left hsum_h hd_pos.le; linarith
    have hd1 : (1 : ℝ) ≤ (dConst : ℝ) := by unfold dConst; norm_num
    have hasn_nn : 0 ≤ aConst * s * (n : ℝ) := by positivity
    have hW1 : aConst * s * (n : ℝ) ≤ (dConst : ℝ) * aConst * s * (n : ℝ) := by nlinarith
    linarith
  -- 4. Apply Lemma 7.1 (`lem_sets`) to `Z = image z` (`|Z| ≤ 2 n`)!
  let Z : Finset G0.V := (univ : Finset (Bool × Fin n)).image z
  have hZ_card : Z.card ≤ 2 * 2 ^ L := by
    calc Z.card ≤ (univ : Finset (Bool × Fin n)).card := card_image_le
      _ = 2 * 2 ^ L := by rw [card_univ, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin]
  obtain ⟨P, hP_diam, hP_sep⟩ := lem_sets L hLq i hi1 hit Z hZ_card
  let zIn (v : Bool × Fin n) : Z := ⟨z v, mem_image_of_mem z (mem_univ v)⟩
  -- Expected number of crossing bundle edges is at most `11 a K d n < n`:
  let crossCount (ω : P.Ω) : ℝ :=
    ∑ b : Fin dConst, ∑ x : Fin n, bit (P.part ω (zIn (false, x)) ≠ P.part ω (zIn (true, matchings b x)))
  have hcross_avg : P.law.avg crossCount < (n : ℝ) := by
    have havg_eq : P.law.avg crossCount =
        ∑ b : Fin dConst, ∑ x : Fin n, P.sepProb (zIn (false, x)) (zIn (true, matchings b x)) := by
      dsimp only [crossCount]
      rw [Law.sums]
      apply sum_congr rfl; intro b _
      rw [Law.sums]; rfl
    rw [havg_eq]
    have hle_sep : ∑ b : Fin dConst, ∑ x : Fin n, P.sepProb (zIn (false, x)) (zIn (true, matchings b x)) ≤
        ((KConst : ℝ) / s) * ∑ b : Fin dConst, ∑ x : Fin n, D.D (z (false, x)) (z (true, matchings b x)) := by
      rw [mul_sum]
      apply sum_le_sum; intro b _
      rw [mul_sum]
      apply sum_le_sum; intro x _
      have h1 := hP_sep (zIn (false, x)) (zIn (true, matchings b x))
      have h2 : (KConst : ℝ) * D.D (z (false, x)) (z (true, matchings b x)) / s =
          ((KConst : ℝ) / s) * D.D (z (false, x)) (z (true, matchings b x)) := by ring
      exact h1.trans_eq h2
    have h11 : 11 * (KConst : ℝ) * (dConst : ℝ) * aConst < 1 := by
      unfold aConst; rw [KConst_eq, aInvConst_eq]; unfold dConst; norm_num
    have hmul_K : ((KConst : ℝ) / s) * (11 * (dConst : ℝ) * aConst * s * (n : ℝ)) =
        (11 * (KConst : ℝ) * (dConst : ℝ) * aConst) * (n : ℝ) := by
      field_simp [hs_pos.ne']
    have hstep2 := hle_sep.trans (mul_le_mul_of_nonneg_left hDedge_sum (by positivity))
    rw [hmul_K] at hstep2
    nlinarith
  obtain ⟨ω, hω_lt⟩ := P.law.pick crossCount hcross_avg
  -- 5. In realization `ω`, some part `p₀` contains strictly more than `n` bundle vertices!
  let tag (v : Bool × Fin (2 ^ L)) : ℕ := P.part ω (zIn v)
  have hex_big_part : ∃ p₀ : ℕ, 2 ^ L < (univ.filter fun v : Bool × Fin (2 ^ L) => tag v = p₀).card := by
    by_contra! hall_le
    let Parts : Finset ℕ := (univ : Finset (Bool × Fin (2 ^ L))).image tag
    -- Sum of `|V_p|` over `p ∈ Parts` is `2 n`:
    have hsum_V : ∑ p ∈ Parts, (univ.filter fun v : Bool × Fin (2 ^ L) => tag v = p).card = 2 * n := by
      have hfib := Finset.card_eq_sum_card_fiberwise (f := tag) (s := (univ : Finset (Bool × Fin (2 ^ L))))
        (t := Parts) (fun v _ => mem_image_of_mem tag (mem_univ v))
      rw [← hfib, card_univ, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin]
    -- For each part `p`, expansion gives `|V_p| ≤ cut(V_p)`:
    have hpart_exp : ∀ p ∈ Parts,
        (univ.filter fun v : Bool × Fin (2 ^ L) => tag v = p).card ≤
        ∑ b : Fin dConst, ∑ x : Fin (2 ^ L),
          if (tag (false, x) = p ↔ tag (true, matchings b x) = p) then (0 : ℕ) else 1 := by
      intro p _
      let X : Finset (Fin (2 ^ L)) := univ.filter fun x => tag (false, x) = p
      let Y : Finset (Fin (2 ^ L)) := univ.filter fun y => tag (true, y) = p
      have hcard_eq : (univ.filter fun v : Bool × Fin (2 ^ L) => tag v = p).card = X.card + Y.card := by
        have hpart : (univ.filter fun v : Bool × Fin (2 ^ L) => tag v = p) =
            X.image (fun x => (false, x)) ∪ Y.image (fun y => (true, y)) := by
          ext ⟨b, x⟩; cases b <;> simp [X, Y]
        have hdisj : Disjoint (X.image (fun x => (false, x))) (Y.image (fun y => (true, y))) := by
          rw [Finset.disjoint_left]; intro q h1 h2
          rcases mem_image.mp h1 with ⟨_, _, rfl⟩
          rcases mem_image.mp h2 with ⟨_, _, heq⟩; cases heq
        rw [hpart, card_union_of_disjoint hdisj,
          card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2),
          card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2)]
      have hex := hexp X Y (hcard_eq ▸ hall_le p)
      rw [hcard_eq]
      exact hex.trans_eq (sum_congr rfl fun b _ => sum_congr rfl fun x _ => by
        have hiff : (x ∈ X ↔ matchings b x ∈ Y) ↔ (tag (false, x) = p ↔ tag (true, matchings b x) = p) := by
          simp [X, Y]
        by_cases hcond : tag (false, x) = p ↔ tag (true, matchings b x) = p
        · simp [hcond, hiff.mpr hcond]
        · have hcond' : ¬ (x ∈ X ↔ matchings b x ∈ Y) := fun h' => hcond (hiff.mp h')
          simp [hcond, hcond'])
    -- Summing cuts over `p ∈ Parts` counts each crossing edge exactly twice!
    have hsum_cut : ∑ p ∈ Parts, ∑ b : Fin dConst, ∑ x : Fin (2 ^ L),
          (if (tag (false, x) = p ↔ tag (true, matchings b x) = p) then (0 : ℕ) else 1) =
        2 * ∑ b : Fin dConst, ∑ x : Fin (2 ^ L),
          if tag (false, x) ≠ tag (true, matchings b x) then (1 : ℕ) else 0 := by
      have hswap : ∑ p ∈ Parts, ∑ b : Fin dConst, ∑ x : Fin (2 ^ L),
            (if (tag (false, x) = p ↔ tag (true, matchings b x) = p) then (0 : ℕ) else 1) =
          ∑ b : Fin dConst, ∑ x : Fin (2 ^ L), ∑ p ∈ Parts,
            (if (tag (false, x) = p ↔ tag (true, matchings b x) = p) then (0 : ℕ) else 1) := by
        rw [sum_comm]
        apply sum_congr rfl; intro b _; exact sum_comm
      rw [hswap, mul_sum]
      apply sum_congr rfl; intro b _
      rw [mul_sum]
      apply sum_congr rfl; intro x _
      set p1 := tag (false, x)
      set p2 := tag (true, matchings b x)
      have hp1 : p1 ∈ Parts := mem_image_of_mem tag (mem_univ (false, x))
      have hp2 : p2 ∈ Parts := mem_image_of_mem tag (mem_univ (true, matchings b x))
      by_cases heq : p1 = p2
      · simp [heq]
      · simp only [heq, ne_eq, not_false_eq_true, ite_true, mul_one]
        have hpair : (Parts.filter fun p => ¬ (p1 = p ↔ p2 = p)) = {p1, p2} := by
          ext p; simp only [mem_filter, mem_insert, mem_singleton]
          constructor
          · rintro ⟨_, hnot⟩; by_contra hne; push Not at hne
            exact hnot (iff_of_false (Ne.symm hne.1) (Ne.symm hne.2))
          · rintro (rfl | rfl)
            · exact ⟨hp1, fun hiff => heq (hiff.mp rfl).symm⟩
            · exact ⟨hp2, fun hiff => heq (hiff.mpr rfl)⟩
        have hsum_f : ∑ p ∈ Parts, (if (p1 = p ↔ p2 = p) then (0 : ℕ) else 1) =
            (Parts.filter fun p => ¬ (p1 = p ↔ p2 = p)).card := by
          rw [card_eq_sum_ones, Finset.sum_filter]
          apply sum_congr rfl; intro p _
          by_cases hc : p1 = p ↔ p2 = p <;> simp [hc]
        rw [hsum_f, hpair, card_pair heq]
    have hnat_le : 2 * n ≤ 2 * ∑ b : Fin dConst, ∑ x : Fin (2 ^ L),
        if tag (false, x) ≠ tag (true, matchings b x) then (1 : ℕ) else 0 := by
      rw [← hsum_V, ← hsum_cut]; exact sum_le_sum hpart_exp
    have hcross_eq : crossCount ω = ((∑ b : Fin dConst, ∑ x : Fin (2 ^ L),
        if tag (false, x) ≠ tag (true, matchings b x) then (1 : ℕ) else 0 : ℕ) : ℝ) := by
      dsimp only [crossCount]; push_cast
      apply sum_congr rfl; intro b _; apply sum_congr rfl; intro x _
      unfold bit tag
      by_cases hc : P.part ω (zIn (false, x)) ≠ P.part ω (zIn (true, matchings b x)) <;> simp [hc]
    have hnat_n : n ≤ ∑ b : Fin dConst, ∑ x : Fin (2 ^ L),
        if tag (false, x) ≠ tag (true, matchings b x) then (1 : ℕ) else 0 := by omega
    have hR_le : (n : ℝ) ≤ crossCount ω := by rw [hcross_eq]; exact_mod_cast hnat_n
    linarith
  -- 6. Pick a center `z₀` in this large part `p₀`: median of `D(z v, z₀)` is `≤ M s`!
  obtain ⟨p₀, hp₀_gt⟩ := hex_big_part
  have hp₀_ne : (univ.filter fun v : Bool × Fin (2 ^ L) => tag v = p₀).Nonempty :=
    Finset.card_pos.mp (by omega)
  obtain ⟨v₀, hv₀⟩ := hp₀_ne
  have hv₀_tag : tag v₀ = p₀ := (mem_filter.mp hv₀).2
  let z₀ : G0.V := z v₀
  let g : Bool × Fin (2 ^ L) → ℝ := fun v => D.D (z v) z₀
  have hsub_Ms : (univ.filter fun v : Bool × Fin (2 ^ L) => tag v = p₀) ⊆
      (univ.filter fun v : Bool × Fin (2 ^ L) => g v ≤ (MConst : ℝ) * s) := fun v hv => by
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    have hsame : P.part ω (zIn v) = P.part ω (zIn v₀) := ((mem_filter.mp hv).2).trans hv₀_tag.symm
    exact hP_diam ω (zIn v) (zIn v₀) hsame
  have hg_med : lowerMedian g ≤ (MConst : ℝ) * s :=
    lowerMedian_le_of_card_ge g ((MConst : ℝ) * s)
      (by
        have h1 : Fintype.card (Fin (2 ^ L)) ≤ (univ.filter fun v : Bool × Fin (2 ^ L) => tag v = p₀).card := by
          rw [Fintype.card_fin]; omega
        exact h1.trans (card_le_card hsub_Ms))
  -- 7. By `eq_median` on `g`, `∑ v, g v ≤ 2 n (M s) + 11 d a s n`!
  have hsum_g : ∑ v : Bool × Fin (2 ^ L), g v ≤ (2 * (n : ℝ)) * ((MConst : ℝ) * s) + 11 * (dConst : ℝ) * aConst * s * (n : ℝ) := by
    have hmed := eq_median matchings hhexp g
    have hlip : ∑ b : Fin dConst, ∑ x : Fin (2 ^ L), |g (false, x) - g (true, matchings b x)| ≤
        ∑ b : Fin dConst, ∑ x : Fin (2 ^ L), D.D (z (false, x)) (z (true, matchings b x)) :=
      sum_le_sum fun b _ => sum_le_sum fun x _ => D.radial z₀ (z (false, x)) (z (true, matchings b x))
    have hdiff : ∑ v : Bool × Fin (2 ^ L), g v - (2 * (n : ℝ)) * lowerMedian g ≤
        ∑ v : Bool × Fin (2 ^ L), |g v - lowerMedian g| := by
      have hcard_bv : ((univ : Finset (Bool × Fin (2 ^ L))).card : ℝ) = 2 * (n : ℝ) := by
        rw [card_univ, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin]; dsimp [n]; push_cast; rfl
      calc ∑ v : Bool × Fin (2 ^ L), g v - (2 * (n : ℝ)) * lowerMedian g
          = ∑ v : Bool × Fin (2 ^ L), (g v - lowerMedian g) := by
              rw [sum_sub_distrib, sum_const, nsmul_eq_mul, hcard_bv]
        _ ≤ ∑ v : Bool × Fin (2 ^ L), |g v - lowerMedian g| := sum_le_sum fun v _ => le_abs_self _
    have h1 : (2 * (n : ℝ)) * lowerMedian g ≤ (2 * (n : ℝ)) * ((MConst : ℝ) * s) :=
      mul_le_mul_of_nonneg_left hg_med (by positivity)
    linarith
  -- 8. Bound `D.spread νbar` using `z₀` as common center ⇒ contradiction with `hsp_bar`!
  have hsp_ub : D.spread νbar ≤ ((MConst : ℝ) + 1) * s := by
    have h2n_pos : (0 : ℝ) < 2 * (n : ℝ) := by positivity
    have hcard_bv : (Fintype.card (Bool × Fin (2 ^ L)) : ℝ) = 2 * (n : ℝ) := by
      rw [Fintype.card_prod, Fintype.card_bool, Fintype.card_fin]; dsimp [n]; push_cast; rfl
    have havg_z0 : νbar.avg (fun x => D.D x z₀) ≤
        (∑ v : Bool × Fin (2 ^ L), h v + ∑ v : Bool × Fin (2 ^ L), g v) / (2 * (n : ℝ)) := by
      dsimp only [νbar]
      rw [Law.bind_avg, Law.uniform_avg, hcard_bv, ← sum_add_distrib]
      apply div_le_div_of_nonneg_right _ h2n_pos.le
      apply sum_le_sum; intro v _
      rw [hz_spec v]
      calc (ν v).avg (fun x => D.D x z₀)
          ≤ (ν v).avg (fun x => D.D x (z v) + D.D (z v) z₀) := (ν v).mono fun x => D.tri x (z v) z₀
        _ = (ν v).avg (fun x => D.D x (z v)) + D.D (z v) z₀ := by rw [Law.add, Law.const]
    have hcoef : (10 + 11 * (dConst : ℝ)) * aConst ≤ 2 := by
      unfold aConst; rw [aInvConst_eq]; unfold dConst; norm_num
    have hnum : ∑ v : Bool × Fin (2 ^ L), h v + ∑ v : Bool × Fin (2 ^ L), g v ≤
        (2 * (n : ℝ)) * (((MConst : ℝ) + 1) * s) := by
      have h1 : (10 + 11 * (dConst : ℝ)) * aConst * s * (n : ℝ) ≤ 2 * s * (n : ℝ) := by
        have hsn : 0 ≤ s * (n : ℝ) := by positivity
        nlinarith
      linarith
    calc D.spread νbar
        ≤ νbar.avg (fun x => D.D x z₀) := D.spread_le νbar z₀
      _ ≤ (∑ v : Bool × Fin (2 ^ L), h v + ∑ v : Bool × Fin (2 ^ L), g v) / (2 * (n : ℝ)) := havg_z0
      _ ≤ ((2 * (n : ℝ)) * (((MConst : ℝ) + 1) * s)) / (2 * (n : ℝ)) :=
            div_le_div_of_nonneg_right hnum h2n_pos.le
      _ = ((MConst : ℝ) + 1) * s := by field_simp [h2n_pos.ne']
  linarith

end ZeroExt
