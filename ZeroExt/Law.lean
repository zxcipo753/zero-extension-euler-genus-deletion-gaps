module
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Finset.Sort
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
namespace ZeroExt
open Finset
open scoped Classical

variable {T U Ω : Type} [Fintype T] [Fintype U] [Fintype Ω]

/-- Real indicator of a proposition. -/
def bit (P : Prop) : ℝ := if P then 1 else 0

theorem bit_nonneg (P : Prop) : 0 ≤ bit P := by
  unfold bit; split <;> norm_num

theorem bit_le_one (P : Prop) : bit P ≤ 1 := by
  unfold bit; split <;> norm_num

theorem bit_mono {P Q : Prop} (h : P → Q) : bit P ≤ bit Q := by
  unfold bit; by_cases hp : P
  · simp [hp, h hp]
  · simp [hp]; split <;> norm_num

theorem bit_or_le (P Q : Prop) : bit (P ∨ Q) ≤ bit P + bit Q := by
  unfold bit; by_cases hp : P <;> by_cases hq : Q <;> simp [hp, hq]

theorem bit_not (P : Prop) : bit (¬ P) = 1 - bit P := by
  unfold bit; by_cases hp : P <;> simp [hp]

theorem bit_and_le_left (P Q : Prop) : bit (P ∧ Q) ≤ bit P :=
  bit_mono fun h => h.1

theorem bit_and_le_right (P Q : Prop) : bit (P ∧ Q) ≤ bit Q :=
  bit_mono fun h => h.2

/-- A finite probability law on a finite type `T`. -/
structure Law (T : Type) [Fintype T] where
  w : T → ℝ
  pos : ∀ x, 0 ≤ w x
  total : ∑ x, w x = 1

namespace Law
variable (p : Law T)

def avg (p : Law T) (f : T → ℝ) : ℝ := ∑ x, p.w x * f x

def prob (p : Law T) (P : T → Prop) : ℝ := p.avg fun x => bit (P x)

theorem mono {f g : T → ℝ} (h : ∀ x, f x ≤ g x) : p.avg f ≤ p.avg g :=
  sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h i) (p.pos i)

@[simp] theorem const (a : ℝ) : p.avg (fun _ => a) = a := by
  simp [avg, ← sum_mul, p.total]

theorem upper {f : T → ℝ} {a : ℝ} (h : ∀ x, f x ≤ a) : p.avg f ≤ a :=
  (p.mono h).trans_eq (p.const a)

theorem lower {f : T → ℝ} {a : ℝ} (h : ∀ x, a ≤ f x) : a ≤ p.avg f :=
  (p.const a).symm.trans_le (p.mono h)

theorem prob_nonneg (P : T → Prop) : 0 ≤ p.prob P :=
  p.lower fun _ => bit_nonneg _

theorem prob_le_one (P : T → Prop) : p.prob P ≤ 1 :=
  p.upper fun _ => bit_le_one _

theorem prob_mono {P Q : T → Prop} (h : ∀ x, P x → Q x) : p.prob P ≤ p.prob Q :=
  p.mono fun x => bit_mono (h x)

theorem prob_or_le (P Q : T → Prop) :
    p.prob (fun x => P x ∨ Q x) ≤ p.prob P + p.prob Q := by
  calc p.prob (fun x => P x ∨ Q x)
      ≤ p.avg (fun x => bit (P x) + bit (Q x)) := p.mono fun x => bit_or_le _ _
    _ = p.prob P + p.prob Q := by simp [prob, avg, mul_add, sum_add_distrib]

theorem prob_not (P : T → Prop) : p.prob (fun x => ¬ P x) = 1 - p.prob P := by
  simp only [prob, bit_not, avg, mul_sub, mul_one, sum_sub_distrib, p.total]

theorem pick (f : T → ℝ) {a : ℝ} (h : p.avg f < a) : ∃ x, f x < a := by
  by_contra! hn
  exact h.not_ge (p.lower hn)

theorem pick_le (f : T → ℝ) {a : ℝ} (h : p.avg f ≤ a) : ∃ x, f x ≤ a := by
  by_contra! hn
  have hpos : ∃ x, 0 < p.w x := by
    by_contra! h0
    have : ∑ x : T, p.w x ≤ 0 := sum_nonpos fun x _ => h0 x
    linarith [p.total]
  obtain ⟨x₀, hx₀⟩ := hpos
  have h1 : p.avg (fun _ => a) < p.avg f := by
    apply sum_lt_sum (fun x _ => mul_le_mul_of_nonneg_left (hn x).le (p.pos x))
    exact ⟨x₀, mem_univ x₀, mul_lt_mul_of_pos_left (hn x₀) hx₀⟩
  simp only [const] at h1
  linarith

theorem add (f g : T → ℝ) : p.avg (fun x => f x + g x) = p.avg f + p.avg g := by
  simp [avg, mul_add, sum_add_distrib]

theorem sub (f g : T → ℝ) : p.avg (fun x => f x - g x) = p.avg f - p.avg g := by
  simp [avg, mul_sub, sum_sub_distrib]

theorem mul (f : T → ℝ) (c : ℝ) : p.avg (fun x => c * f x) = c * p.avg f := by
  simp [avg, mul_sum, mul_left_comm c]

theorem div (f : T → ℝ) (c : ℝ) : p.avg (fun x => f x / c) = p.avg f / c := by
  simp [avg, mul_div_assoc, sum_div]

theorem commute (q : Law U) (k : T → U → ℝ) :
    p.avg (fun x => q.avg (k x)) = q.avg (fun y => p.avg fun x => k x y) := by
  simp only [avg, mul_sum]
  rw [sum_comm]
  simp only [mul_left_comm]

theorem sums {ι : Type} (s : Finset ι) (k : T → ι → ℝ) :
    p.avg (fun x => ∑ y ∈ s, k x y) = ∑ y ∈ s, p.avg fun x => k x y := by
  simp only [avg, mul_sum]
  rw [sum_comm]

theorem absAvg (f : T → ℝ) : |p.avg f| ≤ p.avg fun x => |f x| := by
  apply abs_le.mpr
  constructor
  · have h := p.mono (f := fun x => 0 - |f x|) (g := f) fun x => by
      rw [zero_sub]; exact neg_abs_le _
    rw [sub, const, zero_sub] at h
    exact h
  · exact p.mono fun _ => le_abs_self _

theorem markov {f : T → ℝ} {a : ℝ} (hf : ∀ x, 0 ≤ f x) (_ha : 0 < a) :
    a * p.prob (fun x => a ≤ f x) ≤ p.avg f := by
  rw [prob, ← p.mul (fun x => bit (a ≤ f x)) a]
  apply p.mono
  intro x
  unfold bit
  by_cases hx : a ≤ f x
  · simp [hx]
  · simp [hx, hf x]

def bind (k : T → Law U) : Law U where
  w y := p.avg fun x => (k x).w y
  pos y := p.lower fun _ => Law.pos _ y
  total := by rw [← p.sums univ]; simp [total]

@[simp] theorem bind_avg (k : T → Law U) (h : U → ℝ) :
    (p.bind k).avg h = p.avg fun x => (k x).avg h := by
  simp only [avg, bind, mul_sum, sum_mul, mul_assoc]
  rw [sum_comm]

def map (φ : T → U) : Law U where
  w y := ∑ x ∈ univ.filter (fun x => φ x = y), p.w x
  pos y := sum_nonneg fun x _ => p.pos x
  total := by
    have h := Finset.sum_fiberwise_of_maps_to (s := (univ : Finset T)) (t := (univ : Finset U))
      (g := φ) (f := p.w) (fun _ _ => mem_univ _)
    exact h.trans p.total

@[simp] theorem map_avg (φ : T → U) (h : U → ℝ) :
    (p.map φ).avg h = p.avg (fun x => h (φ x)) := by
  simp only [avg, map, sum_mul]
  have hf := Finset.sum_fiberwise_of_maps_to (s := (univ : Finset T)) (t := (univ : Finset U))
    (g := φ) (f := fun x => p.w x * h (φ x)) (fun _ _ => mem_univ _)
  rw [← hf]
  apply sum_congr rfl
  intro y _
  apply sum_congr rfl
  intro x hx
  rw [(mem_filter.mp hx).2]

def prod (q : Law U) : Law (T × U) where
  w xy := p.w xy.1 * q.w xy.2
  pos xy := mul_nonneg (p.pos xy.1) (q.pos xy.2)
  total := by
    rw [Fintype.sum_prod_type]
    simp_rw [← mul_sum, q.total, mul_one]
    exact p.total

@[simp] theorem prod_avg (q : Law U) (h : T × U → ℝ) :
    (p.prod q).avg h = p.avg fun x => q.avg fun y => h (x, y) := by
  simp only [avg, prod, Fintype.sum_prod_type, mul_sum, mul_assoc]

def mid (q : Law T) : Law T where
  w x := (p.w x + q.w x) / 2
  pos x := by have := p.pos x; have := q.pos x; positivity
  total := by rw [← sum_div, sum_add_distrib, p.total, q.total]; norm_num

@[simp] theorem mid_avg (q : Law T) (f : T → ℝ) :
    (p.mid q).avg f = (p.avg f + q.avg f) / 2 := by
  simp [avg, mid, div_mul_eq_mul_div, add_mul, ← sum_div, sum_add_distrib]

def atom (t : T) : Law T where
  w x := if t = x then 1 else 0
  pos x := by split <;> simp
  total := by simp

@[simp] theorem atom_avg (t : T) (f : T → ℝ) : (atom t).avg f = f t := by
  simp [avg, atom]

def uniform (T : Type) [Fintype T] [Nonempty T] : Law T where
  w _ := 1 / Fintype.card T
  pos _ := by positivity
  total := by
    have h : (0 : ℝ) < Fintype.card T := by exact_mod_cast Fintype.card_pos
    simp [nsmul_eq_mul, h.ne']

theorem uniform_avg [Nonempty T] (f : T → ℝ) :
    (uniform T).avg f = (∑ x : T, f x) / Fintype.card T := by
  simp only [avg, uniform, one_div, inv_mul_eq_div, ← sum_div]

theorem uniform_prob [Nonempty T] (P : T → Prop) :
    (uniform T).prob P = ((univ.filter P).card : ℝ) / Fintype.card T := by
  rw [prob, uniform_avg]
  congr 1
  simp only [bit, ← sum_filter, sum_const, nsmul_eq_mul, mul_one]

def uniformFinset (s : Finset T) (hs : s.Nonempty) : Law T where
  w x := if x ∈ s then 1 / (s.card : ℝ) else 0
  pos x := by split <;> positivity
  total := by
    have h : (0 : ℝ) < s.card := by exact_mod_cast hs.card_pos
    rw [← sum_filter, filter_mem_eq_inter, univ_inter, sum_const, nsmul_eq_mul]
    field_simp [h.ne']

theorem uniformFinset_avg (s : Finset T) (hs : s.Nonempty) (f : T → ℝ) :
    (uniformFinset s hs).avg f = (∑ x ∈ s, f x) / s.card := by
  simp only [avg, uniformFinset, ite_mul, zero_mul, ← sum_filter,
    filter_mem_eq_inter, univ_inter, one_div, inv_mul_eq_div, ← sum_div]

end Law

/-! ### Finite-breakpoint partitions of an interval `[a, b]` -/

/-- A finite strictly increasing partition of `[a, b]` refining a finite set of breakpoints `pts`. -/
structure IntervalMesh (a b : ℝ) (pts : Finset ℝ) where
  n : ℕ
  hn : 0 < n
  pt : Fin (n + 1) → ℝ
  strictMono : StrictMono pt
  left_eq : pt 0 = a
  right_eq : pt ⟨n, Nat.lt_succ_self n⟩ = b
  refines : ∀ x ∈ pts, a < x → x < b → ∃ k : Fin (n + 1), pt k = x

namespace IntervalMesh

/-- Construct an `IntervalMesh` for any `a < b` and finite set `pts`. -/
def build (a b : ℝ) (hab : a < b) (pts : Finset ℝ) : IntervalMesh a b pts := by
  let S : Finset ℝ := (pts.filter fun x => a < x ∧ x < b) ∪ {a, b}
  have haS : a ∈ S := mem_union_right _ (by simp)
  have hbS : b ∈ S := mem_union_right _ (by simp)
  have hcard : 2 ≤ S.card := by
    have hsub : ({a, b} : Finset ℝ) ⊆ S := subset_union_right
    have hpair : ({a, b} : Finset ℝ).card = 2 := card_pair hab.ne
    exact hpair ▸ card_le_card hsub
  let e : Fin S.card ≃o S := S.orderIsoOfFin rfl
  let pt : Fin S.card → ℝ := fun k => (e k).1
  have hsm : StrictMono pt := fun i j hij => e.strictMono hij
  have hmin : pt ⟨0, by omega⟩ = a := by
    have hle : a ≤ pt ⟨0, by omega⟩ := by
      have hm := (e ⟨0, by omega⟩).2
      change a ≤ (e ⟨0, by omega⟩).1
      rcases mem_union.mp hm with h1 | h2
      · exact (mem_filter.mp h1).2.1.le
      · rcases mem_insert.mp h2 with h3 | h3
        · exact h3.ge
        · rw [mem_singleton.mp h3]; exact hab.le
    obtain ⟨k, hk⟩ := e.surjective ⟨a, haS⟩
    have hk0 : (⟨0, by omega⟩ : Fin S.card) ≤ k := Nat.zero_le k.1
    have hge : pt ⟨0, by omega⟩ ≤ a := by
      have := hsm.monotone hk0
      simpa [pt, hk] using this
    exact le_antisymm hge hle
  have hmax : pt ⟨S.card - 1, by omega⟩ = b := by
    have hge : pt ⟨S.card - 1, by omega⟩ ≤ b := by
      have hm := (e ⟨S.card - 1, by omega⟩).2
      change (e ⟨S.card - 1, by omega⟩).1 ≤ b
      rcases mem_union.mp hm with h1 | h2
      · exact (mem_filter.mp h1).2.2.le
      · rcases mem_insert.mp h2 with h3 | h3
        · rw [h3]; exact hab.le
        · rw [mem_singleton.mp h3]
    obtain ⟨k, hk⟩ := e.surjective ⟨b, hbS⟩
    have hkle : k ≤ ⟨S.card - 1, by omega⟩ := by
      change k.1 ≤ S.card - 1; omega
    have hle : b ≤ pt ⟨S.card - 1, by omega⟩ := by
      have := hsm.monotone hkle
      simpa [pt, hk] using this
    exact le_antisymm hge hle
  refine
    { n := S.card - 1
      hn := by omega
      pt := fun k => pt ⟨k.1, by omega⟩
      strictMono := fun i j hij => hsm hij
      left_eq := hmin
      right_eq := hmax
      refines := fun x hx hax hxb => ?_ }
  have hxS : x ∈ S := mem_union_left _ (mem_filter.mpr ⟨hx, hax, hxb⟩)
  obtain ⟨k, hk⟩ := e.surjective ⟨x, hxS⟩
  exact ⟨⟨k.1, by omega⟩, by simpa [pt] using congrArg Subtype.val hk⟩

variable {a b : ℝ} {pts : Finset ℝ} (M : IntervalMesh a b pts)

def lo (i : Fin M.n) : ℝ := M.pt i.castSucc
def hi (i : Fin M.n) : ℝ := M.pt i.succ
def midPt (i : Fin M.n) : ℝ := (M.lo i + M.hi i) / 2

theorem lo_lt_hi (i : Fin M.n) : M.lo i < M.hi i :=
  M.strictMono (show i.castSucc < i.succ from Nat.lt_succ_self i.1)

theorem a_le_lo (i : Fin M.n) : a ≤ M.lo i :=
  calc a = M.pt 0 := M.left_eq.symm
    _ ≤ M.lo i := M.strictMono.monotone (Nat.zero_le _)

theorem hi_le_b (i : Fin M.n) : M.hi i ≤ b :=
  calc M.hi i ≤ M.pt ⟨M.n, Nat.lt_succ_self M.n⟩ :=
        M.strictMono.monotone (Nat.lt_succ_iff.mp i.succ.isLt)
    _ = b := M.right_eq

theorem lo_lt_midPt (i : Fin M.n) : M.lo i < M.midPt i := by
  unfold midPt; linarith [M.lo_lt_hi i]

theorem midPt_lt_hi (i : Fin M.n) : M.midPt i < M.hi i := by
  unfold midPt; linarith [M.lo_lt_hi i]

/-- No breakpoint from `pts` lies strictly inside `(lo i, hi i)`. -/
theorem no_pt_inside {x : ℝ} (hx : x ∈ pts) (i : Fin M.n) :
    x ≤ M.lo i ∨ M.hi i ≤ x := by
  by_cases hax : a < x
  · by_cases hxb : x < b
    · obtain ⟨k, rfl⟩ := M.refines x hx hax hxb
      rcases le_or_gt k i.castSucc with h | h
      · exact Or.inl (M.strictMono.monotone h)
      · exact Or.inr (M.strictMono.monotone (Nat.succ_le_of_lt h))
    · push Not at hxb
      exact Or.inr ((M.hi_le_b i).trans hxb)
  · push Not at hax
    exact Or.inl (hax.trans (M.a_le_lo i))

theorem sum_telescope (f : ℝ → ℝ) :
    ∑ i : Fin M.n, (f (M.hi i) - f (M.lo i)) = f b - f a := by
  have aux : ∀ m (hm : m ≤ M.n),
      ∑ i : Fin m, (f (M.pt ⟨i.1 + 1, by omega⟩) - f (M.pt ⟨i.1, by omega⟩)) =
        f (M.pt ⟨m, by omega⟩) - f (M.pt 0) := by
    intro m
    induction m with
    | zero => intro _; simp
    | succ m ih =>
      intro hm
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last]
      rw [ih (by omega)]
      ring
  have h0 := aux M.n le_rfl
  rw [M.right_eq, M.left_eq] at h0
  exact h0

/-- Exact telescopic sum of subinterval lengths inside `[u, v]`. -/
theorem sum_subinterval_le (f : ℝ → ℝ) (hf : Monotone f) {u v : ℝ} (huv : u ≤ v)
    (P : Fin M.n → Prop) (hP : ∀ i, P i → u ≤ M.lo i ∧ M.hi i ≤ v) :
    ∑ i : Fin M.n, (if P i then f (M.hi i) - f (M.lo i) else 0) ≤ f v - f u := by
  have aux : ∀ m (hm : m ≤ M.n),
      ∑ i : Fin m, (if P ⟨i.1, by omega⟩ then
          f (M.pt ⟨i.1 + 1, by omega⟩) - f (M.pt ⟨i.1, by omega⟩) else 0) ≤
        f (max u (min v (M.pt ⟨m, by omega⟩))) - f (max u (min v (M.pt 0))) := by
    intro m
    induction m with
    | zero => intro _; simp
    | succ m ih =>
      intro hm
      rw [Fin.sum_univ_castSucc]
      have hrec := ih (by omega)
      simp only [Fin.val_castSucc, Fin.val_last]
      set i : Fin M.n := ⟨m, by omega⟩
      have hlo : M.pt ⟨m, by omega⟩ = M.lo i := rfl
      have hhi : M.pt ⟨m + 1, by omega⟩ = M.hi i := rfl
      rw [hlo] at hrec
      rw [hlo, hhi]
      by_cases hp : P i
      · simp only [hp, ite_true]
        obtain ⟨hu, hv⟩ := hP i hp
        have h1 : max u (min v (M.lo i)) = M.lo i := by
          rw [min_eq_right ((M.lo_lt_hi i).le.trans hv), max_eq_right hu]
        have h2 : max u (min v (M.hi i)) = M.hi i := by
          rw [min_eq_right hv, max_eq_right (hu.trans (M.lo_lt_hi i).le)]
        rw [h1] at hrec
        rw [h2]
        linarith
      · simp only [hp, ite_false, add_zero]
        have hmono : max u (min v (M.lo i)) ≤ max u (min v (M.hi i)) :=
          max_le_max_left u (min_le_min_left v (M.lo_lt_hi i).le)
        linarith [hf hmono]
  have htot := aux M.n le_rfl
  have h1 : max u (min v (M.pt ⟨M.n, Nat.lt_succ_self M.n⟩)) ≤ v :=
    max_le huv (min_le_left _ _)
  have h2 : u ≤ max u (min v (M.pt 0)) := le_max_left _ _
  have h3 := hf h1
  have h4 := hf h2
  calc ∑ i : Fin M.n, (if P i then f (M.hi i) - f (M.lo i) else 0)
      ≤ f (max u (min v (M.pt ⟨M.n, Nat.lt_succ_self M.n⟩))) -
          f (max u (min v (M.pt 0))) := htot
    _ ≤ f v - f u := by linarith

/-- Uniform distribution on `[a, b]` represented on `Fin M.n`. -/
def uniformLaw (hab : a < b) : Law (Fin M.n) where
  w i := (M.hi i - M.lo i) / (b - a)
  pos i := div_nonneg (sub_nonneg.mpr (M.lo_lt_hi i).le) (sub_nonneg.mpr hab.le)
  total := by
    rw [← sum_div, M.sum_telescope (fun x => x), div_self (sub_ne_zero.mpr hab.ne')]

theorem uniformLaw_prob_between (hab : a < b) {u v : ℝ} (huv : u ≤ v)
    (hu : u ∈ pts) (hv : v ∈ pts) :
    (M.uniformLaw hab).prob (fun i => u < M.midPt i ∧ M.midPt i < v) ≤ (v - u) / (b - a) := by
  rw [Law.prob, Law.avg]
  have hstep : ∀ i : Fin M.n,
      (M.uniformLaw hab).w i * bit (u < M.midPt i ∧ M.midPt i < v) =
        (if u ≤ M.lo i ∧ M.hi i ≤ v then M.hi i - M.lo i else 0) / (b - a) := by
    intro i
    have hiff : (u < M.midPt i ∧ M.midPt i < v) ↔ (u ≤ M.lo i ∧ M.hi i ≤ v) := by
      constructor
      · rintro ⟨h1, h2⟩
        refine ⟨?_, ?_⟩
        · rcases M.no_pt_inside hu i with h | h
          · exact h
          · linarith [M.midPt_lt_hi i]
        · rcases M.no_pt_inside hv i with h | h
          · linarith [M.lo_lt_midPt i]
          · exact h
      · rintro ⟨h1, h2⟩
        exact ⟨lt_of_le_of_lt h1 (M.lo_lt_midPt i), lt_of_lt_of_le (M.midPt_lt_hi i) h2⟩
    unfold bit uniformLaw
    simp only [hiff]
    split <;> ring
  simp_rw [hstep, ← sum_div]
  have hle := M.sum_subinterval_le (fun x => x) monotone_id huv
    (fun i => u ≤ M.lo i ∧ M.hi i ≤ v) fun _ h => h
  apply div_le_div_of_nonneg_right _ (sub_nonneg.mpr hab.le)
  calc ∑ i : Fin M.n, (if u ≤ M.lo i ∧ M.hi i ≤ v then M.hi i - M.lo i else 0)
      = ∑ i : Fin M.n, (@ite ℝ (u ≤ M.lo i ∧ M.hi i ≤ v) (Classical.propDecidable _) (M.hi i - M.lo i) 0) := by
          apply sum_congr rfl; intro i _; by_cases h : u ≤ M.lo i ∧ M.hi i ≤ v <;> simp [h]
    _ ≤ v - u := hle

/-- Log-uniform distribution with density `1 / (u ln(b/a))` on `[a, b]` (`0 < a < b`). -/
def logUniformLaw (ha : 0 < a) (hab : a < b) : Law (Fin M.n) where
  w i := (Real.log (M.hi i) - Real.log (M.lo i)) / Real.log (b / a)
  pos i := by
    have hlo : 0 < M.lo i := lt_of_lt_of_le ha (M.a_le_lo i)
    have h1 : Real.log (M.lo i) ≤ Real.log (M.hi i) := Real.log_le_log hlo (M.lo_lt_hi i).le
    have h2 : 0 < Real.log (b / a) := Real.log_pos ((one_lt_div ha).mpr hab)
    exact div_nonneg (sub_nonneg.mpr h1) h2.le
  total := by
    have h2 : 0 < Real.log (b / a) := Real.log_pos ((one_lt_div ha).mpr hab)
    rw [← sum_div, M.sum_telescope Real.log, ← Real.log_div (ha.trans hab).ne' ha.ne',
      div_self h2.ne']

theorem logUniformLaw_lo_mul_w_le (ha : 0 < a) (hab : a < b) (i : Fin M.n) :
    (M.logUniformLaw ha hab).w i * M.lo i ≤ (M.hi i - M.lo i) / Real.log (b / a) := by
  have hlo : 0 < M.lo i := lt_of_lt_of_le ha (M.a_le_lo i)
  have hhi : 0 < M.hi i := hlo.trans (M.lo_lt_hi i)
  have h2 : 0 < Real.log (b / a) := Real.log_pos ((one_lt_div ha).mpr hab)
  unfold logUniformLaw
  rw [div_mul_eq_mul_div]
  apply div_le_div_of_nonneg_right _ h2.le
  rw [← Real.log_div hhi.ne' hlo.ne']
  have hlog := Real.log_le_sub_one_of_pos (div_pos hhi hlo)
  have hmul := mul_le_mul_of_nonneg_right hlog hlo.le
  have heq : (M.hi i / M.lo i - 1) * M.lo i = M.hi i - M.lo i := by field_simp [hlo.ne']
  linarith

theorem logUniformLaw_avg_lo_le (ha : 0 < a) (hab : a < b) :
    (M.logUniformLaw ha hab).avg M.lo ≤ (b - a) / Real.log (b / a) := by
  unfold Law.avg
  calc ∑ i : Fin M.n, (M.logUniformLaw ha hab).w i * M.lo i
      ≤ ∑ i : Fin M.n, (M.hi i - M.lo i) / Real.log (b / a) :=
        sum_le_sum fun i _ => M.logUniformLaw_lo_mul_w_le ha hab i
    _ = (b - a) / Real.log (b / a) := by rw [← sum_div, M.sum_telescope (fun x => x)]

/-- Truncated exponential distribution with density `λ exp(-λ u) / (1 - exp(-λ b))` on `[0, b]`. -/
def expLaw {b : ℝ} {pts : Finset ℝ} (M : IntervalMesh 0 b pts)
    (hb : 0 < b) (lam : ℝ) (hlam : 0 < lam) : Law (Fin M.n) where
  w i := (Real.exp (-lam * M.lo i) - Real.exp (-lam * M.hi i)) / (1 - Real.exp (-lam * b))
  pos i := by
    have hZ : 0 < 1 - Real.exp (-lam * b) := by
      have : Real.exp (-lam * b) < 1 := Real.exp_lt_one_iff.mpr (by nlinarith)
      linarith
    have hnum : Real.exp (-lam * M.hi i) ≤ Real.exp (-lam * M.lo i) :=
      Real.exp_le_exp.mpr (by nlinarith [M.lo_lt_hi i])
    exact div_nonneg (sub_nonneg.mpr hnum) hZ.le
  total := by
    have hZ : 0 < 1 - Real.exp (-lam * b) := by
      have : Real.exp (-lam * b) < 1 := Real.exp_lt_one_iff.mpr (by nlinarith)
      linarith
    rw [← sum_div]
    have htel := M.sum_telescope (fun x => -Real.exp (-lam * x))
    have heq : ∑ i : Fin M.n, (Real.exp (-lam * M.lo i) - Real.exp (-lam * M.hi i)) =
        ∑ i : Fin M.n, (-Real.exp (-lam * M.hi i) - -Real.exp (-lam * M.lo i)) := by
      apply sum_congr rfl; intro i _; ring
    rw [heq, htel]
    simp only [mul_zero, Real.exp_zero, sub_neg_eq_add]
    rw [add_comm, ← sub_eq_add_neg, div_self hZ.ne']

end IntervalMesh

/-! ### Pseudometrics, Lipschitz functions, and spread -/

structure Distance (T : Type) where
  D : T → T → ℝ
  refl : ∀ x, D x x = 0
  symm : ∀ x y, D x y = D y x
  tri : ∀ x y z, D x z ≤ D x y + D y z

namespace Distance
variable (d : Distance T)

omit [Fintype T] in
theorem pos (x y : T) : 0 ≤ d.D x y := by
  have h := d.tri x y x
  rw [d.refl, d.symm y x] at h
  linarith

def Lip (f : T → ℝ) : Prop := ∀ x y, |f x - f y| ≤ d.D x y

omit [Fintype T] in
theorem radial (z : T) : d.Lip (fun x => d.D x z) := by
  intro x y
  have h := d.tri y x z
  rw [d.symm y x] at h
  exact abs_le.mpr ⟨by linarith, by linarith [d.tri x y z]⟩

def test (p q : Law T) (r : ℝ) : Prop :=
  ∀ f, d.Lip f → |p.avg f - q.avg f| ≤ r

variable [Nonempty T]

/-- Spread of a probability law `p`: minimum expected distance to a point of `T`. -/
def spread (p : Law T) : ℝ :=
  univ.inf' univ_nonempty (fun z => p.avg fun x => d.D x z)

theorem spread_center (p : Law T) : ∃ z, d.spread p = p.avg fun x => d.D x z := by
  obtain ⟨z, _, h⟩ := exists_mem_eq_inf' univ_nonempty (fun z => p.avg fun x => d.D x z)
  exact ⟨z, h⟩

theorem spread_le (p : Law T) (z : T) : d.spread p ≤ p.avg fun x => d.D x z :=
  inf'_le _ (mem_univ z)

theorem spread_nonneg (p : Law T) : 0 ≤ d.spread p := by
  obtain ⟨z, h⟩ := d.spread_center p
  rw [h]
  exact p.lower fun x => d.pos x z

theorem spread_diff {p q : Law T} {r : ℝ} (h : d.test p q r) :
    d.spread p - d.spread q ≤ r := by
  obtain ⟨z, hz⟩ := d.spread_center q
  rw [hz]
  have hh := (le_abs_self _).trans (h _ (d.radial z))
  linarith [d.spread_le p z]

theorem spread_mid_ge (p q : Law T) :
    (d.spread p + d.spread q) / 2 ≤ d.spread (p.mid q) := by
  obtain ⟨z, h⟩ := d.spread_center (p.mid q)
  rw [h, Law.mid_avg]
  linarith [d.spread_le p z, d.spread_le q z]

end Distance
end ZeroExt
