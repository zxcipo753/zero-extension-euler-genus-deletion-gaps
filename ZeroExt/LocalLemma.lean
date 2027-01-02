module
public import ZeroExt.Law
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Nat.Factorial.Basic

@[expose] public section
noncomputable section
namespace ZeroExt
open Finset
open scoped Classical

/-! ### Lopsided Lovász Local Lemma for finite probability laws -/

section LLL

variable {I Ω : Type} [Fintype Ω]

def avoid (p : Law Ω) (bad : I → Ω → Prop) (s : Finset I) : ℝ :=
  p.avg fun w => bit (∀ i ∈ s, ¬ bad i w)

theorem chain_avoid (A : Finset I → ℝ) (x : I → ℝ) (hx : ∀ i, x i < 1) (n : ℕ)
    (ih : ∀ s : Finset I, s.card < n → ∀ i ∉ s, (1 - x i) * A s ≤ A (insert i s))
    (s t : Finset I) (hd : Disjoint s t) (hc : (s ∪ t).card ≤ n) :
    A s * ∏ i ∈ t, (1 - x i) ≤ A (s ∪ t) := by
  induction t using Finset.induction_on with
  | empty => simp
  | @insert i t hi rec =>
    rw [union_insert] at hc ⊢
    have hnot : i ∉ s ∪ t := by
      simp only [mem_union, not_or]
      exact ⟨fun h => disjoint_left.mp hd h (mem_insert_self _ _), hi⟩
    rw [card_insert_of_notMem hnot] at hc
    rw [prod_insert hi, mul_left_comm]
    exact (mul_le_mul_of_nonneg_left (rec (hd.mono_right (subset_insert _ _)) (by omega))
      (sub_nonneg.mpr (hx i).le)).trans (ih _ (by omega) _ hnot)

theorem quotient_avoid (A : Finset I → ℝ) (ha : ∀ s, 0 ≤ A s)
    (N : I → Finset I) (p x : I → ℝ) (hx : ∀ i, 0 ≤ x i ∧ x i < 1)
    (lop : ∀ i s, i ∉ s → Disjoint s (N i) → A s - A (insert i s) ≤ p i * A s)
    (mon : ∀ i s t, s ⊆ t → A t - A (insert i t) ≤ A s - A (insert i s))
    (crit : ∀ i s, s ⊆ N i → p i ≤ x i * ∏ j ∈ s, (1 - x j))
    (s : Finset I) (i : I) (hi : i ∉ s) : (1 - x i) * A s ≤ A (insert i s) := by
  induction hn : s.card using Nat.strong_induction_on generalizing s i with
  | h n ih =>
    let t := s \ N i
    let u := s ∩ N i
    have td : t ⊆ s := sdiff_subset
    have eq : t ∪ u = s := by ext; simp [t, u]; tauto
    have dis : Disjoint t u := disjoint_left.mpr fun _ ht hu =>
      (mem_sdiff.mp ht).2 (mem_inter.mp hu).2
    have bound := chain_avoid A x (fun j => (hx j).2) n
      (fun v hv j hj => ih _ hv v j hj rfl) t u dis (by rw [eq, hn])
    rw [eq] at bound
    have h1 := (mon i t s td).trans (lop i t (fun h => hi (td h)) sdiff_disjoint)
    have h2 := mul_le_mul_of_nonneg_right (crit i u inter_subset_right) (ha t)
    have h3 := mul_le_mul_of_nonneg_left bound (hx i).1
    linarith

theorem exp_neg_two_mul_le (x : ℝ) (h0 : 0 ≤ x) (h1 : x ≤ 1 / 2) :
    Real.exp (-2 * x) ≤ 1 - x := by
  rw [neg_mul, Real.exp_neg, inv_eq_one_div, div_le_iff₀ (Real.exp_pos _)]
  nlinarith [mul_le_mul_of_nonneg_left (Real.add_one_le_exp (2 * x)) (show 0 ≤ 1 - x by linarith)]

theorem exp_neg_two_sum_le (x : I → ℝ) (hx : ∀ i, 0 ≤ x i ∧ x i ≤ 1 / 2) (s : Finset I) :
    Real.exp (-2 * ∑ i ∈ s, x i) ≤ ∏ i ∈ s, (1 - x i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [sum_insert hi, prod_insert hi, mul_add, Real.exp_add]
    exact mul_le_mul (exp_neg_two_mul_le _ (hx i).1 (hx i).2) ih (Real.exp_pos _).le
      (by linarith [(hx i).2])

/-- Lopsided Lovász Local Lemma with tilted weights `x i = p i * exp(h i / 1000)`. -/
theorem localLemma [Fintype I] (law : Law Ω) (bad : I → Ω → Prop)
    (N : I → Finset I) (p h : I → ℝ)
    (lop : ∀ i s, i ∉ s → Disjoint s (N i) →
      avoid law bad s - avoid law bad (insert i s) ≤ p i * avoid law bad s)
    (hx : ∀ i, 0 ≤ p i * Real.exp (h i / 1000) ∧ p i * Real.exp (h i / 1000) ≤ 1 / 2)
    (load : ∀ i, 2 * (∑ j ∈ N i, p j * Real.exp (h j / 1000)) ≤ h i / 1000) :
    ∃ w, ∀ i, ¬ bad i w := by
  let A := avoid law bad
  let x := fun i => p i * Real.exp (h i / 1000)
  have ha (s) : 0 ≤ A s := law.lower fun _ => bit_nonneg _
  have mon (i : I) (s t : Finset I) (hst : s ⊆ t) :
      A t - A (insert i t) ≤ A s - A (insert i s) := by
    unfold A avoid
    rw [← Law.sub, ← Law.sub]
    apply law.mono; intro w
    have imp : (∀ j ∈ t, ¬ bad j w) → (∀ j ∈ s, ¬ bad j w) := fun ht j hj => ht j (hst hj)
    simp only [forall_mem_insert, bit]
    by_cases hi : bad i w <;> by_cases ht : ∀ j ∈ t, ¬ bad j w <;>
      by_cases hs : ∀ j ∈ s, ¬ bad j w <;> simp [hi, ht, hs]
    all_goals grind
  have crit (i : I) (s : Finset I) (hs : s ⊆ N i) : p i ≤ x i * ∏ j ∈ s, (1 - x j) := by
    have hh := sum_le_sum_of_subset_of_nonneg (f := x) hs (fun j _ _ => (hx j).1)
    have hl : 2 * (∑ j ∈ N i, x j) ≤ h i / 1000 := load i
    have he : Real.exp (-(h i / 1000)) ≤ ∏ j ∈ s, (1 - x j) :=
      (Real.exp_le_exp.mpr (by linarith)).trans (exp_neg_two_sum_le x hx s)
    have eq : x i * Real.exp (-(h i / 1000)) = p i := by
      unfold x; rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
    exact eq.symm.trans_le (mul_le_mul_of_nonneg_left he (hx i).1)
  have pos (s : Finset I) : 0 < A s := by
    induction s using Finset.induction_on with
    | empty => simp [A, avoid, bit]
    | @insert i s hi ih =>
      have ht (j) : 0 ≤ x j ∧ x j < 1 := ⟨(hx j).1, lt_of_le_of_lt (hx j).2 (by norm_num)⟩
      exact lt_of_lt_of_le (mul_pos (sub_pos.mpr (ht i).2) ih)
        (quotient_avoid A ha N p x ht lop mon crit s i hi)
  by_contra! hn
  have hzero : A univ ≤ 0 := by
    apply law.upper; intro w
    obtain ⟨i, hi⟩ := hn w
    rw [bit, ite_eq_right (fun h => h i (mem_univ i) hi)]
  exact (pos univ).not_ge hzero

end LLL

/-! ### Permutation lifts, consistent list events, switching, and exact falling-factorial probabilities -/

abbrev Lift (B F : Type) := B → Equiv.Perm F

/-- A consistent list event prescribing `w b x = target b x` for all `(b, x) ∈ rows`. -/
structure ListEvent (B F : Type) where
  rows : Finset (B × F)
  target : Lift B F

namespace ListEvent

variable {B F : Type} (A : ListEvent B F)

def holds (w : Lift B F) : Prop := ∀ e ∈ A.rows, w e.1 e.2 = A.target e.1 e.2

def conflict (C : ListEvent B F) : Prop :=
  ∃ b x y, (b, x) ∈ A.rows ∧ (b, y) ∈ C.rows ∧
    (x = y ∨ A.target b x = C.target b y)

def switch (w : Lift B F) (b : B) (x y : F) : Lift B F :=
  fun c => if c = b then (Equiv.swap x y).trans (w c) else w c

theorem switch_involution (w : Lift B F) (b : B) (x y : F) :
    switch (switch w b x y) b x y = w := by
  funext c
  by_cases h : c = b
  · ext i; simp [switch, h]
  · simp [switch, h]

theorem preserve {C : ListEvent B F} {w : Lift B F} {b : B} {x y : F}
    (hn : ¬ A.conflict C) (hr : (b, x) ∈ A.rows)
    (hx : w b x = A.target b x) (hc : C.holds (switch w b x y)) : C.holds w := by
  rintro ⟨c, z⟩ hz
  have he : switch w b x y c z = C.target c z := hc (c, z) hz
  by_cases h : c = b
  · subst c
    have h1 : z ≠ x := fun e => hn ⟨b, x, z, hr, hz, Or.inl e.symm⟩
    have h2 : z ≠ y := by
      rintro rfl
      simp [switch, hx] at he
      exact hn ⟨b, x, z, hr, hz, Or.inr he⟩
    simpa [switch, Equiv.swap_apply_of_ne_of_ne h1 h2] using he
  · simpa [switch, h] using he

variable [Fintype B] [Fintype F]

def compatible (s : Finset (B × F)) (P : Lift B F → Prop) : Finset (Lift B F) :=
  univ.filter fun w : Lift B F => (∀ e ∈ s, w e.1 e.2 = A.target e.1 e.2) ∧ P w

theorem mem_compatible (s : Finset (B × F)) (P : Lift B F → Prop) (w : Lift B F) :
    w ∈ A.compatible s P ↔ (∀ e ∈ s, w e.1 e.2 = A.target e.1 e.2) ∧ P w := by
  simp [compatible]

def free (s : Finset (B × F)) (b : B) : Finset F :=
  univ.filter fun y => (b, y) ∉ s

theorem remove (s : Finset (B × F)) (P : Lift B F → Prop) (b : B) (x : F)
    (stable : ∀ w : Lift B F, ∀ y, w b x = A.target b x → P w → P (switch w b x y))
    (hx : (b, x) ∉ s) :
    (A.compatible (insert (b, x) s) P).card * (free s b).card ≤ (A.compatible s P).card := by
  rw [← card_product]
  apply card_le_card_of_injOn (fun z => switch z.1 b x z.2)
  · rintro ⟨w, y⟩ h
    obtain ⟨hw, hy⟩ := mem_product.mp h
    obtain ⟨hw', hp⟩ := (mem_filter.mp hw).2
    have he : w b x = A.target b x := hw' _ (mem_insert_self _ _)
    refine mem_filter.mpr ⟨mem_univ _, ?_, stable w y he hp⟩
    rintro ⟨c, z⟩ hz
    have hz' : w c z = A.target c z := hw' (c, z) (mem_insert_of_mem hz)
    by_cases hc : c = b
    · subst c
      have h1 : z ≠ x := by rintro rfl; exact hx hz
      have h2 : z ≠ y := by rintro rfl; exact (mem_filter.mp hy).2 hz
      simpa [switch, Equiv.swap_apply_of_ne_of_ne h1 h2] using hz'
    · simpa [switch, hc] using hz'
  · rintro ⟨w, y⟩ hw ⟨v, z⟩ hv he
    change switch w b x y = switch v b x z at he
    have h1 : w b x = A.target b x :=
      (mem_filter.mp (mem_product.mp hw).1).2.1 _ (mem_insert_self _ _)
    have h2 : v b x = A.target b x :=
      (mem_filter.mp (mem_product.mp hv).1).2.1 _ (mem_insert_self _ _)
    have same : y = z := by
      apply (switch v b x z b).injective
      conv_lhs => rw [← he]
      simp [switch, h1, h2]
    subst z
    have hh := congrArg (fun r => switch r b x y) he
    simp only [switch_involution] at hh
    rw [hh]

theorem restore (s : Finset (B × F)) (b : B) (x : F) (hx : (b, x) ∉ s) :
    (A.compatible s (fun _ => True)).card ≤
      (A.compatible (insert (b, x) s) (fun _ => True)).card * (free s b).card := by
  rw [← card_product]
  apply card_le_card_of_surjOn (fun z => switch z.1 b x z.2)
  intro w hw
  have h := ((A.mem_compatible s (fun _ => True) w).mp hw).1
  let y := (w b).symm (A.target b x)
  have he : w b y = A.target b x := Equiv.apply_symm_apply _ _
  have hy : (b, y) ∉ s := by
    intro h'
    have hz : w b y = A.target b y := h (b, y) h'
    exact hx ((A.target b).injective (hz.symm.trans he) ▸ h')
  refine ⟨(switch w b x y, y), mem_product.mpr ⟨?_, mem_filter.mpr ⟨mem_univ _, hy⟩⟩,
    switch_involution _ _ _ _⟩
  refine (A.mem_compatible _ (fun _ => True) _).mpr ⟨?_, trivial⟩
  rintro ⟨c, z⟩ hz
  rcases mem_insert.mp hz with hz1 | hz1
  · cases hz1; simpa [switch] using he
  · have hz' : w c z = A.target c z := h (c, z) hz1
    by_cases hc : c = b
    · subst c
      have h1 : z ≠ x := by rintro rfl; exact hx hz1
      have h2 : z ≠ y := by rintro rfl; exact hy hz1
      simpa [switch, Equiv.swap_apply_of_ne_of_ne h1 h2] using hz'
    · simpa [switch, hc] using hz'

theorem count_le (P : Lift B F → Prop)
    (stable : ∀ w : Lift B F, ∀ b x y, (b, x) ∈ A.rows →
      w b x = A.target b x → P w → P (switch w b x y))
    (s : Finset (B × F)) (hs : s ⊆ A.rows) :
    (A.compatible s P).card * Fintype.card (Lift B F) ≤
      (A.compatible s (fun _ => True)).card * (univ.filter P).card := by
  induction s using Finset.induction_on with
  | empty => simp [compatible, mul_comm]
  | @insert i s hi ih =>
    obtain ⟨b, x⟩ := i
    have hp : 0 < (free s b).card := card_pos.mpr ⟨x, mem_filter.mpr ⟨mem_univ _, hi⟩⟩
    have h1 := A.remove s P b x (fun w y => stable w b x y (hs (mem_insert_self _ _))) hi
    have h2 := A.restore s b x hi
    have h3 := ih ((subset_insert _ _).trans hs)
    apply le_of_mul_le_mul_right _ hp
    calc _ = _ := mul_right_comm _ _ _
      _ ≤ _ := Nat.mul_le_mul_right _ h1
      _ ≤ _ := h3
      _ ≤ _ := Nat.mul_le_mul_right _ h2
      _ = _ := mul_right_comm _ _ _

/-- Number of prescribed rows on base edge `b`. -/
def rowCount (s : Finset (B × F)) (b : B) : ℕ :=
  (s.filter fun e => e.1 = b).card

omit [Fintype B] in
theorem card_free_eq (s : Finset (B × F)) (b : B) :
    (free s b).card = Fintype.card F - rowCount s b := by
  have hdisj : Disjoint (free s b) (univ.filter fun y : F => (b, y) ∈ s) :=
    disjoint_left.mpr fun y h1 h2 => (mem_filter.mp h1).2 (mem_filter.mp h2).2
  have hunion : free s b ∪ univ.filter (fun y : F => (b, y) ∈ s) = univ := by
    ext y; simp [free]; tauto
  have hsum : (free s b).card + (univ.filter fun y : F => (b, y) ∈ s).card = Fintype.card F := by
    rw [← card_union_of_disjoint hdisj, hunion, card_univ]
  have hrc : (univ.filter fun y : F => (b, y) ∈ s).card = rowCount s b := by
    unfold rowCount
    apply Finset.card_bij (fun y _ => (b, y))
    · intro y hy; exact mem_filter.mpr ⟨(mem_filter.mp hy).2, rfl⟩
    · intro y₁ _ y₂ _ h; exact (Prod.mk.inj h).2
    · intro e he
      rcases mem_filter.mp he with ⟨hes, rfl⟩
      exact ⟨e.2, mem_filter.mpr ⟨mem_univ _, hes⟩, rfl⟩
  omega

/-- Exact count of lifts compatible with `s`: `|compat(s)| * ∏_b (|F|)_{h_b} = |Lift B F|`. -/
theorem card_compatible_mul_descFactorial (s : Finset (B × F)) :
    (A.compatible s (fun _ => True)).card *
      ∏ b : B, Nat.descFactorial (Fintype.card F) (rowCount s b) =
    Fintype.card (Lift B F) := by
  induction s using Finset.induction_on with
  | empty =>
    simp [compatible, rowCount]
  | @insert e s he ih =>
    obtain ⟨b, x⟩ := e
    have heq_step : (A.compatible (insert (b, x) s) (fun _ => True)).card * (free s b).card =
        (A.compatible s (fun _ => True)).card :=
      le_antisymm (A.remove s (fun _ => True) b x (fun _ _ _ _ => trivial) he) (A.restore s b x he)
    have hrc_b : rowCount (insert (b, x) s) b = rowCount s b + 1 := by
      unfold rowCount
      simp only [filter_insert, ite_true]
      rw [card_insert_of_notMem]
      intro hm; exact he (mem_filter.mp hm).1
    have hrc_ne : ∀ c : B, c ≠ b → rowCount (insert (b, x) s) c = rowCount s c := by
      intro c hc
      unfold rowCount
      have hne : ¬ (b = c) := hc.symm
      simp only [filter_insert, hne, ite_false]
    have hprod : ∏ c : B, Nat.descFactorial (Fintype.card F) (rowCount (insert (b, x) s) c) =
        (free s b).card * ∏ c : B, Nat.descFactorial (Fintype.card F) (rowCount s c) := by
      rw [← Finset.mul_prod_erase univ _ (mem_univ b),
        ← Finset.mul_prod_erase univ (fun c => Nat.descFactorial (Fintype.card F) (rowCount s c)) (mem_univ b)]
      have hrest : ∏ c ∈ univ.erase b, Nat.descFactorial (Fintype.card F) (rowCount (insert (b, x) s) c) =
          ∏ c ∈ univ.erase b, Nat.descFactorial (Fintype.card F) (rowCount s c) :=
        prod_congr rfl fun c hc => by rw [hrc_ne c (mem_erase.mp hc).1]
      rw [hrest, hrc_b, Nat.descFactorial_succ, card_free_eq]
      ring
    rw [hprod, ← mul_assoc, heq_step]
    exact ih

def prob (C : ListEvent B F) : ℝ :=
  ((univ.filter C.holds).card : ℝ) / Fintype.card (Lift B F)

/-- Exact falling-factorial probability formula for any consistent list event. -/
theorem prob_eq_prod_descFactorial (C : ListEvent B F) :
    C.prob = (∏ b : B, (Nat.descFactorial (Fintype.card F) (rowCount C.rows b) : ℝ))⁻¹ := by
  have hcompat : C.compatible C.rows (fun _ => True) = univ.filter C.holds := by
    ext w; simp [mem_compatible, holds]
  have hmul := C.card_compatible_mul_descFactorial C.rows
  rw [hcompat] at hmul
  have hmulR : ((univ.filter C.holds).card : ℝ) *
      ∏ b : B, (Nat.descFactorial (Fintype.card F) (rowCount C.rows b) : ℝ) =
      (Fintype.card (Lift B F) : ℝ) := by
    exact_mod_cast hmul
  have hLiftPos : (0 : ℝ) < Fintype.card (Lift B F) := by exact_mod_cast Fintype.card_pos
  have hProdNe : (∏ b : B, (Nat.descFactorial (Fintype.card F) (rowCount C.rows b) : ℝ)) ≠ 0 := by
    intro hz; rw [hz, mul_zero] at hmulR; linarith
  unfold prob
  rw [div_eq_iff hLiftPos.ne', inv_mul_eq_div, eq_div_iff hProdNe]
  exact hmulR

def weight (C : ListEvent B F) : ℝ :=
  C.prob * Real.exp (C.rows.card / 1000 : ℝ)

theorem lopsided {I : Type} (A : I → ListEvent B F) (i : I) (s : Finset I)
    (hn : ∀ j ∈ s, ¬ (A i).conflict (A j)) :
    avoid (Law.uniform (Lift B F)) (fun j => (A j).holds) s -
      avoid (Law.uniform (Lift B F)) (fun j => (A j).holds) (insert i s) ≤
      (A i).prob * avoid (Law.uniform (Lift B F)) (fun j => (A j).holds) s := by
  let P := fun w => ∀ j ∈ s, ¬ (A j).holds w
  have stable (w : Lift B F) (b : B) (x y : F) (hr : (b, x) ∈ (A i).rows)
      (hx : w b x = (A i).target b x) (hp : P w) : P (switch w b x y) :=
    fun j hj hc => hp j hj ((A i).preserve (hn j hj) hr hx hc)
  have h := (A i).count_le P stable (A i).rows (fun _ h => h)
  have sub (w : Lift B F) :
      bit (∀ j ∈ s, ¬ (A j).holds w) - bit (∀ j ∈ insert i s, ¬ (A j).holds w) =
      bit ((A i).holds w ∧ P w) := by
    simp only [forall_mem_insert]
    change bit (P w) - bit (¬ (A i).holds w ∧ P w) = _
    by_cases ha : (A i).holds w <;> by_cases hp : P w <;> simp [bit, ha, hp]
  unfold avoid prob
  rw [← Law.sub]
  simp_rw [sub]
  change (Law.uniform (Lift B F)).prob (fun w => (A i).holds w ∧ P w) ≤
    ((univ.filter (A i).holds).card : ℝ) / Fintype.card (Lift B F) *
      (Law.uniform (Lift B F)).prob P
  rw [Law.uniform_prob, Law.uniform_prob, div_mul_div_comm,
    div_le_div_iff₀ (by positivity) (by positivity), ← mul_assoc]
  norm_cast
  have h1 : ∀ (d : DecidablePred fun w => (A i).holds w ∧ P w),
      (@Finset.filter _ (fun w => (A i).holds w ∧ P w) d univ).card =
      ((A i).compatible (A i).rows P).card := fun d => by
    apply congrArg Finset.card; ext w; simp [mem_compatible, holds]
  have h2 : ∀ (d : DecidablePred (A i).holds),
      (@Finset.filter _ (A i).holds d univ).card =
      ((A i).compatible (A i).rows (fun _ => True)).card := fun d => by
    apply congrArg Finset.card; ext w; simp [mem_compatible, holds]
  have h3 : ∀ (d₁ d₂ : DecidablePred P),
      (@Finset.filter _ P d₁ univ).card = (@Finset.filter _ P d₂ univ).card := fun _ _ => by
    apply congrArg Finset.card; ext w; simp
  rw [h1 _, h2 _]
  exact Nat.mul_le_mul_right _ h

theorem avoidLists {I K : Type} [Fintype I] (A : I → ListEvent B F) (touch : I → Finset K)
    (nonempty : ∀ i, (touch i).Nonempty)
    (size : ∀ i, (touch i).card ≤ 2 * (A i).rows.card)
    (meet : ∀ i j, (A i).conflict (A j) → ¬ Disjoint (touch i) (touch j))
    (load : ∀ k, ∑ i ∈ univ.filter (fun i => k ∈ touch i), (A i).weight ≤ 1 / 4000) :
    ∃ w : Lift B F, ∀ i, ¬ (A i).holds w := by
  let N := fun i => univ.filter fun j => (A i).conflict (A j)
  have hp (i) : 0 ≤ (A i).weight := by unfold weight prob; positivity
  have one (i k) (hk : k ∈ touch i) :
      (A i).weight ≤ ∑ j ∈ univ.filter (fun j => k ∈ touch j), (A j).weight :=
    single_le_sum (fun j _ => hp j) (mem_filter.mpr ⟨mem_univ _, hk⟩)
  apply localLemma (Law.uniform (Lift B F)) (fun i => (A i).holds) N
    (fun i => (A i).prob) (fun i => (A i).rows.card)
  · intro i s _ hd
    exact lopsided A i s fun j hj hc =>
      disjoint_left.mp hd hj (mem_filter.mpr ⟨mem_univ _, hc⟩)
  · intro i
    obtain ⟨k, hk⟩ := nonempty i
    exact ⟨hp i, (one i k hk).trans ((load k).trans (by norm_num))⟩
  · intro i
    let g := fun k j => if k ∈ touch j then (A j).weight else 0
    have h1 : ∑ j ∈ N i, (A j).weight ≤ ∑ j ∈ N i, ∑ k ∈ touch i, g k j := by
      apply sum_le_sum; intro j hj
      obtain ⟨k, hi, hj'⟩ := not_disjoint_iff.mp (meet i j (mem_filter.mp hj).2)
      have hh := single_le_sum (f := fun k => g k j) (s := touch i)
        (fun k _ => by unfold g; split; exact hp j; exact le_rfl) hi
      simpa [g, hj'] using hh
    rw [sum_comm (s := N i) (t := touch i)] at h1
    have h2 (k : K) : ∑ j ∈ N i, g k j ≤ 1 / 4000 := by
      have hh := sum_le_sum_of_subset_of_nonneg (f := g k) (subset_univ (N i))
        (fun j _ _ => by unfold g; split; exact hp j; exact le_rfl)
      unfold g at hh
      rw [← sum_filter (s := univ)] at hh
      exact hh.trans (load k)
    have h3 := sum_le_sum (s := touch i) (fun k _ => h2 k)
    rw [sum_const, nsmul_eq_mul] at h3
    have h4 : ((touch i).card : ℝ) ≤ 2 * (A i).rows.card := by exact_mod_cast size i
    change 2 * ∑ j ∈ N i, (A j).weight ≤ _
    linarith

end ListEvent
end ZeroExt
