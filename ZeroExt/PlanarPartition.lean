module
public import ZeroExt.Surface
public import ZeroExt.Forests
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Data.Nat.Log

@[expose] public section
noncomputable section
namespace ZeroExt
open Finset
open scoped Classical

/-! ### Appendix A: Self-Contained Planar Partition Bound (`lem:planar`, β = 24000) -/

/-! #### Part 1: Elementary Exponential & Calculus Bounds -/

/-- Hyperbolic sine lower bound: `2 u ≤ exp u - exp (-u)` for all `u ≥ 0`. -/
theorem two_mul_le_exp_sub_exp_neg {u : ℝ} (hu : 0 ≤ u) :
    2 * u ≤ Real.exp u - Real.exp (-u) := by
  let f : ℝ → ℝ := fun t => Real.exp t - Real.exp (-t) - 2 * t
  have hf_deriv : ∀ t : ℝ, HasDerivAt f (Real.exp t + Real.exp (-t) - 2) t := by
    intro t
    have h1 := Real.hasDerivAt_exp t
    have h2 : HasDerivAt (fun x => Real.exp (-x)) (-Real.exp (-t)) t := by
      simpa using (hasDerivAt_neg t).exp
    have h3 : HasDerivAt (fun x => 2 * x) 2 t := by simpa using (hasDerivAt_id t).const_mul 2
    convert (h1.sub h2).sub h3 using 1; ring
  have hderiv_nonneg : ∀ t : ℝ, 0 ≤ Real.exp t + Real.exp (-t) - 2 := by
    intro t
    have hsq : (Real.exp (t / 2) - Real.exp (-(t / 2))) ^ 2 = Real.exp t + Real.exp (-t) - 2 := by
      have h1 : Real.exp (t / 2) * Real.exp (t / 2) = Real.exp t := by
        rw [← Real.exp_add]; congr 1; ring
      have h2 : Real.exp (-(t / 2)) * Real.exp (-(t / 2)) = Real.exp (-t) := by
        rw [← Real.exp_add]; congr 1; ring
      have h3 : Real.exp (t / 2) * Real.exp (-(t / 2)) = 1 := by
        rw [← Real.exp_add]; simp
      nlinarith
    rw [← hsq]; exact sq_nonneg _
  have hmono : Monotone f := monotone_of_deriv_nonneg (fun t => (hf_deriv t).differentiableAt)
    (fun t => by rw [(hf_deriv t).deriv]; exact hderiv_nonneg t)
  have h0 := hmono hu
  have hf0 : f 0 = 0 := by simp [f]
  dsimp only [f] at h0
  linarith

theorem exp_one_lt_three : Real.exp 1 < 3 := by
  linarith [Real.exp_one_lt_d9]

theorem exp_neg_forty_le : Real.exp (-40) ≤ 1 / 41 := by
  have h1 : (41 : ℝ) ≤ Real.exp 40 := by linarith [Real.add_one_le_exp (40 : ℝ)]
  rw [Real.exp_neg, one_div]
  exact inv_anti₀ (by norm_num) h1

/-- Drift constant bound: for `λ s = 80` and any `h ≥ 0`,
`λ min(h, s) / e - 5 + 40 (1 - exp(-λ(s - h)))_+ ≥ 5`. -/
theorem planar_drift_paren_ge_five {s lam h : ℝ} (hs : 0 < s) (hlam : lam = 80 / s) (hh : 0 ≤ h) :
    5 ≤ lam * min h s / Real.exp 1 - 5 + 40 * max (1 - Real.exp (-lam * (s - h))) 0 := by
  have hlam_pos : 0 < lam := by rw [hlam]; positivity
  have he_pos : 0 < Real.exp 1 := Real.exp_pos 1
  have he_lt3 : Real.exp 1 < 3 := exp_one_lt_three
  have hterm1_nn : 0 ≤ lam * min h s / Real.exp 1 := by
    have : 0 ≤ min h s := le_min hh hs.le
    positivity
  have hterm3_nn : 0 ≤ 40 * max (1 - Real.exp (-lam * (s - h))) 0 := by positivity
  by_cases hhalf : s / 2 ≤ h
  · have hmin : s / 2 ≤ min h s := le_min hhalf (by linarith)
    have hnum : 40 ≤ lam * min h s := by
      have : lam * (s / 2) = 40 := by rw [hlam]; field_simp [hs.ne']; ring
      nlinarith
    have hdiv : 10 ≤ lam * min h s / Real.exp 1 := by
      rw [le_div_iff₀ he_pos]; nlinarith
    linarith
  · push Not at hhalf
    have harg : -lam * (s - h) ≤ -40 := by
      have : lam * (s - h) ≥ 40 := by
        have h1 : s / 2 ≤ s - h := by linarith
        have h2 : lam * (s / 2) = 40 := by rw [hlam]; field_simp [hs.ne']; ring
        nlinarith
      linarith
    have hexp : Real.exp (-lam * (s - h)) ≤ 1 / 41 :=
      (Real.exp_le_exp.mpr harg).trans exp_neg_forty_le
    have hmax : 40 / 41 ≤ max (1 - Real.exp (-lam * (s - h))) 0 :=
      (show (40 / 41 : ℝ) ≤ 1 - Real.exp (-lam * (s - h)) by linarith).trans (le_max_left _ _)
    linarith

/-! #### Part 2: Exact `IntervalMesh.expLaw` Probability & Moment Bounds -/

section ExpLawBounds

variable {s : ℝ} {pts : Finset ℝ} (M : IntervalMesh 0 s pts)

theorem expLaw_prob_ge (hs : 0 < s) {lam : ℝ} (hlam : 0 < lam) {m : ℝ} (hm0 : 0 ≤ m) (hm : m ∈ pts) :
    (M.expLaw hs lam hlam).prob (fun i => m ≤ M.midPt i) =
    max (Real.exp (-lam * m) - Real.exp (-lam * s)) 0 / (1 - Real.exp (-lam * s)) := by
  have hZ : 0 < 1 - Real.exp (-lam * s) := by
    have : Real.exp (-lam * s) < 1 := Real.exp_lt_one_iff.mpr (by nlinarith)
    linarith
  by_cases hms : s ≤ m
  · have hnone : ∀ i : Fin M.n, ¬ (m ≤ M.midPt i) := fun i h => by
      linarith [M.midPt_lt_hi i, M.hi_le_b i]
    have hprob0 : (M.expLaw hs lam hlam).prob (fun i => m ≤ M.midPt i) = 0 := by
      unfold Law.prob Law.avg
      apply sum_eq_zero; intro i _
      simp [bit, hnone i]
    have hmax0 : max (Real.exp (-lam * m) - Real.exp (-lam * s)) 0 = 0 := by
      apply max_eq_right
      have : Real.exp (-lam * m) ≤ Real.exp (-lam * s) := Real.exp_le_exp.mpr (by nlinarith)
      linarith
    rw [hprob0, hmax0, zero_div]
  · push Not at hms
    have hiff : ∀ i : Fin M.n, (m ≤ M.midPt i) ↔ (m ≤ M.lo i) := fun i => by
      constructor
      · intro h
        rcases M.no_pt_inside hm i with h1 | h1
        · exact h1
        · linarith [M.midPt_lt_hi i]
      · intro h; linarith [M.lo_lt_midPt i]
    have hsum : ∑ i : Fin M.n, (if m ≤ M.lo i then Real.exp (-lam * M.lo i) - Real.exp (-lam * M.hi i) else 0) =
        Real.exp (-lam * m) - Real.exp (-lam * s) := by
      -- Telescope `f(x) = -exp(-lam * max m x)` across all `i : Fin M.n`!
      have hterm : ∀ i : Fin M.n,
          (if m ≤ M.lo i then Real.exp (-lam * M.lo i) - Real.exp (-lam * M.hi i) else 0) =
          (-Real.exp (-lam * max m (M.hi i))) - (-Real.exp (-lam * max m (M.lo i))) := by
        intro i
        by_cases h : m ≤ M.lo i
        · have hhi : m ≤ M.hi i := h.trans (M.lo_lt_hi i).le
          simp only [h, ite_true, max_eq_right h, max_eq_right hhi]; ring
        · push Not at h
          have hhi : M.hi i ≤ m := by
            rcases M.no_pt_inside hm i with h1 | h1
            · linarith
            · exact h1
          simp only [not_le.mpr h, ite_false, max_eq_left h.le, max_eq_left hhi]; ring
      simp_rw [hterm]
      rw [M.sum_telescope (fun x => -Real.exp (-lam * max m x))]
      rw [max_eq_right hms.le, max_eq_left hm0]
      ring
    have hmax : max (Real.exp (-lam * m) - Real.exp (-lam * s)) 0 =
        Real.exp (-lam * m) - Real.exp (-lam * s) := by
      apply max_eq_left
      have : Real.exp (-lam * s) ≤ Real.exp (-lam * m) := Real.exp_le_exp.mpr (by nlinarith)
      linarith
    rw [hmax]
    unfold Law.prob Law.avg IntervalMesh.expLaw
    have hstep : ∀ i : Fin M.n,
        (Real.exp (-lam * M.lo i) - Real.exp (-lam * M.hi i)) / (1 - Real.exp (-lam * s)) * bit (m ≤ M.midPt i) =
        (if m ≤ M.lo i then Real.exp (-lam * M.lo i) - Real.exp (-lam * M.hi i) else 0) / (1 - Real.exp (-lam * s)) := by
      intro i; unfold bit; simp only [hiff i]; split_ifs <;> ring
    simp_rw [hstep, ← sum_div, hsum]

theorem expLaw_prob_ge_le (hs : 0 < s) {lam : ℝ} (hlam : 0 < lam) {m : ℝ} (hm0 : 0 ≤ m) (hm : m ∈ pts) :
    (M.expLaw hs lam hlam).prob (fun i => m ≤ M.midPt i) ≤
    Real.exp (-lam * m) / (1 - Real.exp (-lam * s)) := by
  have hZ : 0 < 1 - Real.exp (-lam * s) := by
    have : Real.exp (-lam * s) < 1 := Real.exp_lt_one_iff.mpr (by nlinarith)
    linarith
  rw [expLaw_prob_ge M hs hlam hm0 hm]
  apply div_le_div_of_nonneg_right _ hZ.le
  exact max_le (by linarith [Real.exp_pos (-lam * s)]) (Real.exp_pos _).le

theorem expLaw_prob_halfOpen_le (hs : 0 < s) {lam : ℝ} (hlam : 0 < lam)
    {u v : ℝ} (_hu0 : 0 ≤ u) (huv : u ≤ v) (hu : u ∈ pts) (hv : v ∈ pts) :
    (M.expLaw hs lam hlam).prob (fun i => u ≤ M.midPt i ∧ M.midPt i < v) ≤
    lam * (v - u) * Real.exp (-lam * u) / (1 - Real.exp (-lam * s)) := by
  have hZ : 0 < 1 - Real.exp (-lam * s) := by
    have : Real.exp (-lam * s) < 1 := Real.exp_lt_one_iff.mpr (by nlinarith)
    linarith
  have hiff : ∀ i : Fin M.n, (u ≤ M.midPt i ∧ M.midPt i < v) ↔ (u ≤ M.lo i ∧ M.hi i ≤ v) := fun i => by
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
      exact ⟨(h1.trans (M.lo_lt_midPt i).le), lt_of_lt_of_le (M.midPt_lt_hi i) h2⟩
  have hf_mono : Monotone (fun x => -Real.exp (-lam * x)) := fun x y hxy => by
    have : Real.exp (-lam * y) ≤ Real.exp (-lam * x) := Real.exp_le_exp.mpr (by nlinarith)
    linarith
  have hsum_le := M.sum_subinterval_le (fun x => -Real.exp (-lam * x)) hf_mono huv
    (fun i => u ≤ M.lo i ∧ M.hi i ≤ v) (fun _ h => h)
  have hprob : (M.expLaw hs lam hlam).prob (fun i => u ≤ M.midPt i ∧ M.midPt i < v) ≤
      (Real.exp (-lam * u) - Real.exp (-lam * v)) / (1 - Real.exp (-lam * s)) := by
    unfold Law.prob Law.avg IntervalMesh.expLaw
    have hstep : ∀ i : Fin M.n,
        (Real.exp (-lam * M.lo i) - Real.exp (-lam * M.hi i)) / (1 - Real.exp (-lam * s)) *
          bit (u ≤ M.midPt i ∧ M.midPt i < v) =
        (if u ≤ M.lo i ∧ M.hi i ≤ v then (-Real.exp (-lam * M.hi i) - -Real.exp (-lam * M.lo i)) else 0) /
          (1 - Real.exp (-lam * s)) := by
      intro i; unfold bit; simp only [hiff i]; split_ifs <;> ring
    simp_rw [hstep, ← sum_div]
    apply div_le_div_of_nonneg_right _ hZ.le
    have hconv : ∑ i : Fin M.n, (if u ≤ M.lo i ∧ M.hi i ≤ v then (-Real.exp (-lam * M.hi i) - -Real.exp (-lam * M.lo i)) else 0) ≤
        -Real.exp (-lam * v) - -Real.exp (-lam * u) := by
      calc ∑ i : Fin M.n, (if u ≤ M.lo i ∧ M.hi i ≤ v then (-Real.exp (-lam * M.hi i) - -Real.exp (-lam * M.lo i)) else 0)
          = ∑ i : Fin M.n, (@ite ℝ (u ≤ M.lo i ∧ M.hi i ≤ v) (Classical.propDecidable _)
              (-Real.exp (-lam * M.hi i) - -Real.exp (-lam * M.lo i)) 0) :=
            sum_congr rfl fun i _ => by by_cases h : u ≤ M.lo i ∧ M.hi i ≤ v <;> simp [h]
        _ ≤ -Real.exp (-lam * v) - -Real.exp (-lam * u) := hsum_le
    linarith
  have hdiff_le : Real.exp (-lam * u) - Real.exp (-lam * v) ≤ lam * (v - u) * Real.exp (-lam * u) := by
    have h1 : 1 - Real.exp (-lam * (v - u)) ≤ lam * (v - u) := by
      linarith [Real.add_one_le_exp (-lam * (v - u))]
    have h2 : Real.exp (-lam * v) = Real.exp (-lam * u) * Real.exp (-lam * (v - u)) := by
      rw [← Real.exp_add]; congr 1; ring
    have h3 : Real.exp (-lam * u) - Real.exp (-lam * v) =
        Real.exp (-lam * u) * (1 - Real.exp (-lam * (v - u))) := by rw [h2]; ring
    rw [h3]
    nlinarith [Real.exp_pos (-lam * u)]
  exact hprob.trans (div_le_div_of_nonneg_right hdiff_le hZ.le)

/-- Exact lower bound for the new-neighbor integral in `expLaw` (using `2 u ≤ exp u - exp (-u)`):
`E[1_{U < h} * exp(-λ (h - U + 1/λ))] ≥ (exp(-λ h) / Z) * (λ min(h, s) / e)`. -/
theorem expLaw_new_neighbor_avg_ge (hs : 0 < s) {lam : ℝ} (hlam : 0 < lam)
    {h : ℝ} (hh0 : 0 ≤ h) (hh : h ∈ pts) :
    Real.exp (-lam * h) / (1 - Real.exp (-lam * s)) * (lam * min h s / Real.exp 1) ≤
    (M.expLaw hs lam hlam).avg (fun i =>
      if M.midPt i < h then Real.exp (-lam * (h - M.midPt i + 1 / lam)) else 0) := by
  have hZ : 0 < 1 - Real.exp (-lam * s) := by
    have : Real.exp (-lam * s) < 1 := Real.exp_lt_one_iff.mpr (by nlinarith)
    linarith
  have hiff : ∀ i : Fin M.n, (M.midPt i < h) ↔ (M.hi i ≤ h) := fun i => by
    constructor
    · intro hlt
      rcases M.no_pt_inside hh i with h1 | h1
      · linarith [M.lo_lt_midPt i]
      · exact h1
    · intro hle; exact lt_of_lt_of_le (M.midPt_lt_hi i) hle
  -- Termwise lower bound: `w_i * exp(-λ (h - mid_i + 1/λ)) ≥ (exp(-λ h) / (Z * e)) * λ * (hi_i - lo_i)`!
  have hterm : ∀ i : Fin M.n,
      (if M.hi i ≤ h then (Real.exp (-lam * h) / ((1 - Real.exp (-lam * s)) * Real.exp 1)) * (lam * (M.hi i - M.lo i)) else 0) ≤
      (M.expLaw hs lam hlam).w i * (if M.midPt i < h then Real.exp (-lam * (h - M.midPt i + 1 / lam)) else 0) := by
    intro i
    simp only [hiff i]
    by_cases hhi : M.hi i ≤ h
    · simp only [hhi, ite_true]
      dsimp only [IntervalMesh.expLaw]
      let u : ℝ := lam * (M.hi i - M.lo i) / 2
      have hu0 : 0 ≤ u := by dsimp only [u]; nlinarith [M.lo_lt_hi i]
      have hsinh : lam * (M.hi i - M.lo i) ≤ Real.exp u - Real.exp (-u) := by
        have := two_mul_le_exp_sub_exp_neg hu0
        dsimp only [u] at this ⊢; linarith
      have hexp_id : (Real.exp (-lam * M.lo i) - Real.exp (-lam * M.hi i)) *
          Real.exp (-lam * (h - M.midPt i + 1 / lam)) =
          (Real.exp (-lam * h) / Real.exp 1) * (Real.exp u - Real.exp (-u)) := by
        have h1 : Real.exp (-lam * M.lo i) * Real.exp (-lam * (h - M.midPt i + 1 / lam)) =
            (Real.exp (-lam * h) / Real.exp 1) * Real.exp u := by
          have hrhs : (Real.exp (-lam * h) / Real.exp 1) * Real.exp u = Real.exp (-lam * h - 1 + u) := by
            rw [Real.exp_add, Real.exp_sub]
          rw [← Real.exp_add, hrhs]
          congr 1; unfold IntervalMesh.midPt; dsimp only [u]; field_simp [hlam.ne']; ring
        have h2 : Real.exp (-lam * M.hi i) * Real.exp (-lam * (h - M.midPt i + 1 / lam)) =
            (Real.exp (-lam * h) / Real.exp 1) * Real.exp (-u) := by
          have hrhs : (Real.exp (-lam * h) / Real.exp 1) * Real.exp (-u) = Real.exp (-lam * h - 1 + (-u)) := by
            rw [Real.exp_add, Real.exp_sub]
          rw [← Real.exp_add, hrhs]
          congr 1; unfold IntervalMesh.midPt; dsimp only [u]; field_simp [hlam.ne']; ring
        linarith
      have hcoef : 0 ≤ Real.exp (-lam * h) / ((1 - Real.exp (-lam * s)) * Real.exp 1) := by positivity
      calc (Real.exp (-lam * h) / ((1 - Real.exp (-lam * s)) * Real.exp 1)) * (lam * (M.hi i - M.lo i))
          ≤ (Real.exp (-lam * h) / ((1 - Real.exp (-lam * s)) * Real.exp 1)) * (Real.exp u - Real.exp (-u)) :=
            mul_le_mul_of_nonneg_left hsinh hcoef
        _ = ((Real.exp (-lam * h) / Real.exp 1) * (Real.exp u - Real.exp (-u))) / (1 - Real.exp (-lam * s)) := by
            field_simp [hZ.ne', (Real.exp_pos 1).ne']
        _ = ((Real.exp (-lam * M.lo i) - Real.exp (-lam * M.hi i)) *
              Real.exp (-lam * (h - M.midPt i + 1 / lam))) / (1 - Real.exp (-lam * s)) := by rw [hexp_id]
        _ = (Real.exp (-lam * M.lo i) - Real.exp (-lam * M.hi i)) / (1 - Real.exp (-lam * s)) *
              Real.exp (-lam * (h - M.midPt i + 1 / lam)) := by ring
    · simp only [hhi, ite_false, mul_zero, le_rfl]
  have htel : ∑ i : Fin M.n, (if M.hi i ≤ h then M.hi i - M.lo i else 0) = min h s := by
    have hstep : ∀ i : Fin M.n,
        (if M.hi i ≤ h then M.hi i - M.lo i else 0) = min h (M.hi i) - min h (M.lo i) := by
      intro i
      by_cases hhi : M.hi i ≤ h
      · have hlo : M.lo i ≤ h := (M.lo_lt_hi i).le.trans hhi
        simp only [hhi, ite_true, min_eq_right hhi, min_eq_right hlo]
      · push Not at hhi
        have hlo : h ≤ M.lo i := by
          rcases M.no_pt_inside hh i with h1 | h1
          · exact h1
          · linarith
        simp only [not_le.mpr hhi, ite_false, min_eq_left hhi.le, min_eq_left hlo, sub_self]
    simp_rw [hstep]
    rw [M.sum_telescope (fun x => min h x), min_eq_right hh0, sub_zero]
  unfold Law.avg
  calc Real.exp (-lam * h) / (1 - Real.exp (-lam * s)) * (lam * min h s / Real.exp 1)
      = (Real.exp (-lam * h) / ((1 - Real.exp (-lam * s)) * Real.exp 1)) * (lam * min h s) := by
          field_simp [hZ.ne', (Real.exp_pos 1).ne']
    _ = ∑ i : Fin M.n, (if M.hi i ≤ h then (Real.exp (-lam * h) / ((1 - Real.exp (-lam * s)) * Real.exp 1)) * (lam * (M.hi i - M.lo i)) else 0) := by
        rw [← htel, mul_sum, mul_sum]
        apply sum_congr rfl; intro i _; split_ifs <;> ring
    _ ≤ ∑ i : Fin M.n, (M.expLaw hs lam hlam).w i * (if M.midPt i < h then Real.exp (-lam * (h - M.midPt i + 1 / lam)) else 0) :=
        sum_le_sum fun i _ => hterm i

end ExpLawBounds

/-! #### Part 3: Edge Subdivision Preserving Planarity & Metric (`len ≤ δ`) -/

section Subdivision

/-- One-step edge halving via `subdivideGraph`: replaces edge `u ~ v` of length `L` with
`some u ~ none ~ some v` of lengths `L/2, L/2`, preserving planarity, connectivity, and all distances! -/
def subdivideLen {V : Type} (u v : V) (len : V → V → ℝ) : Option V → Option V → ℝ
  | some x, some y => len x y
  | none, some y => if y = u ∨ y = v then len u v / 2 else 0
  | some x, none => if x = u ∨ x = v then len u v / 2 else 0
  | none, none => 0

theorem subdivide_one_edge {V : Type} [Fintype V] (G : SimpleGraph V) (hconn : G.Connected)
    (hplan : IsPlanar G) (len : V → V → ℝ)
    (hlen_pos : ∀ x y, G.Adj x y → 0 < len x y)
    (hlen_nonneg : ∀ x y, 0 ≤ len x y)
    (hlen_symm : ∀ x y, len x y = len y x)
    {u v : V} (huv : G.Adj u v) :
    let G' := subdivideGraph G u v
    let len' := subdivideLen u v len
    G'.Connected ∧ IsPlanar G' ∧
    (∀ x y, G'.Adj x y → 0 < len' x y) ∧
    (∀ x y, 0 ≤ len' x y) ∧
    (∀ x y, len' x y = len' y x) ∧
    (∀ x y : V, graphDist G' len' (some x) (some y) = graphDist G len x y) := by
  let G' := subdivideGraph G u v
  let len' := subdivideLen u v len
  have hadj_ss : ∀ x y : V, G'.Adj (some x) (some y) ↔ G.Adj x y ∧ s(x, y) ≠ s(u, v) := fun x y => by
    simp only [G', subdivideGraph, SimpleGraph.fromRel_adj, Option.some.injEq, ne_eq]
    constructor
    · rintro ⟨_, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
      · exact ⟨h1, h2⟩
      · exact ⟨h1.symm, by rwa [Sym2.eq_swap] at h2⟩
    · rintro ⟨h1, h2⟩; exact ⟨G.ne_of_adj h1, Or.inl ⟨h1, h2⟩⟩
  have hadj_ns : ∀ y : V, G'.Adj none (some y) ↔ y = u ∨ y = v := fun y => by
    simp [G', subdivideGraph, SimpleGraph.fromRel_adj]
  have hadj_sn : ∀ x : V, G'.Adj (some x) none ↔ x = u ∨ x = v := fun x => by
    simp [G', subdivideGraph, SimpleGraph.fromRel_adj]
  have hlen'_pos : ∀ a b : Option V, G'.Adj a b → 0 < len' a b := by
    rintro (_ | x) (_ | y) h
    · exact (G'.loopless.irrefl none h).elim
    · have hy := (hadj_ns y).mp h; simp [len', subdivideLen, hy]; linarith [hlen_pos u v huv]
    · have hx := (hadj_sn x).mp h; simp [len', subdivideLen, hx]; linarith [hlen_pos u v huv]
    · exact hlen_pos x y ((hadj_ss x y).mp h).1
  have hlen'_nn : ∀ a b : Option V, 0 ≤ len' a b := by
    rintro (_ | x) (_ | y)
    · exact le_rfl
    · simp only [len', subdivideLen]; split_ifs; linarith [hlen_nonneg u v]; exact le_rfl
    · simp only [len', subdivideLen]; split_ifs; linarith [hlen_nonneg u v]; exact le_rfl
    · exact hlen_nonneg x y
  have hlen'_symm : ∀ a b : Option V, len' a b = len' b a := by
    rintro (_ | x) (_ | y) <;> simp [len', subdivideLen, hlen_symm]
  -- Lift any `G`-walk to a `G'`-walk of IDENTICAL weighted length!
  have hlift : ∀ {x y : V} (w : G.Walk x y),
      ∃ w' : G'.Walk (some x) (some y), walkLen len' w' = walkLen len w := by
    intro x y w
    induction w with
    | nil => exact ⟨SimpleGraph.Walk.nil, rfl⟩
    | @cons a b c hab rest ih =>
      obtain ⟨w', hw'⟩ := ih
      by_cases he : s(a, b) = s(u, v)
      · have h1 : G'.Adj (some a) none := (hadj_sn a).mpr (by rcases Sym2.eq_iff.mp he with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> tauto)
        have h2 : G'.Adj none (some b) := (hadj_ns b).mpr (by rcases Sym2.eq_iff.mp he with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> tauto)
        refine ⟨SimpleGraph.Walk.cons h1 (SimpleGraph.Walk.cons h2 w'), ?_⟩
        simp only [walkLen, hw']
        have ha : a = u ∨ a = v := (hadj_sn a).mp h1
        have hb : b = u ∨ b = v := (hadj_ns b).mp h2
        have hlen_ab : len a b = len u v := by
          rcases Sym2.eq_iff.mp he with ⟨ha', hb'⟩ | ⟨ha', hb'⟩
          · rw [ha', hb']
          · rw [ha', hb', hlen_symm]
        simp only [len', subdivideLen, ha, hb, ite_true, hlen_ab]
        ring
      · refine ⟨SimpleGraph.Walk.cons ((hadj_ss a b).mpr ⟨hab, he⟩) w', ?_⟩
        simp only [walkLen, hw', len', subdivideLen]
  -- Project any `G'`-walk between `some x` and `some y` to a `G`-walk of `≤` length!
  have hproj : ∀ {x y : V} (w' : G'.Walk (some x) (some y)),
      ∃ w : G.Walk x y, walkLen len w ≤ walkLen len' w' := by
    suffices h : ∀ n : ℕ, ∀ {x y : V} (w' : G'.Walk (some x) (some y)), w'.length = n →
        ∃ w : G.Walk x y, walkLen len w ≤ walkLen len' w' from fun {x y} w' => h w'.length w' rfl
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro x y w' hn
      cases w' with
      | nil => exact ⟨SimpleGraph.Walk.nil, le_rfl⟩
      | @cons _ b _ hxb rest =>
        cases b with
        | some z =>
          obtain ⟨w, hw⟩ := ih rest.length (by simp [← hn]) rest rfl
          exact ⟨SimpleGraph.Walk.cons ((hadj_ss x z).mp hxb).1 w, by
            simp only [walkLen, len', subdivideLen]; linarith⟩
        | none =>
          cases rest with
          | @cons _ b2 _ hnb2 rest2 =>
            cases b2 with
            | none => exact (G'.loopless.irrefl none hnb2).elim
            | some z =>
              obtain ⟨w, hw⟩ := ih rest2.length (by simp [← hn]) rest2 rfl
              have hx : x = u ∨ x = v := (hadj_sn x).mp hxb
              have hz : z = u ∨ z = v := (hadj_ns z).mp hnb2
              have hstep_cost : len' (some x) none + len' none (some z) = len u v := by
                simp only [len', subdivideLen, hx, hz, ite_true]; ring
              by_cases hxz : x = z
              · subst hxz
                refine ⟨w, ?_⟩
                simp only [walkLen]
                linarith [hlen_nonneg u v]
              · have hadj_xz : G.Adj x z ∧ len x z = len u v := by
                  rcases hx with hxu | hxv <;> rcases hz with hzu | hzv
                  · exact (hxz (hxu.trans hzu.symm)).elim
                  · rw [hxu, hzv]; exact ⟨huv, rfl⟩
                  · rw [hxv, hzu]; exact ⟨huv.symm, hlen_symm v u⟩
                  · exact (hxz (hxv.trans hzv.symm)).elim
                refine ⟨SimpleGraph.Walk.cons hadj_xz.1 w, ?_⟩
                simp only [walkLen, hadj_xz.2]
                linarith
  have hG'_conn : G'.Connected := by
    have : Nonempty (Option V) := ⟨none⟩
    have hnone_u : G'.Reachable none (some u) := ((hadj_ns u).mpr (Or.inl rfl)).reachable
    refine ⟨fun a b => ?_⟩
    have hto_u : ∀ c : Option V, G'.Reachable c (some u) := by
      rintro (_ | x)
      · exact hnone_u
      · obtain ⟨w⟩ := hconn.preconnected x u
        obtain ⟨w', _⟩ := hlift w
        exact ⟨w'⟩
    exact (hto_u a).trans (hto_u b).symm
  refine ⟨hG'_conn, isPlanar_subdivideGraph huv hplan, hlen'_pos, hlen'_nn, hlen'_symm, fun x y => ?_⟩
  apply le_antisymm
  · obtain ⟨w, _, hw⟩ := exists_shortest_path G hlen_nonneg (hconn.preconnected x y)
    obtain ⟨w', hw'⟩ := hlift w
    exact (graphDist_le_walkLen G' hlen'_nn w').trans_eq (hw'.trans hw)
  · obtain ⟨w', _, hw'⟩ := exists_shortest_path G' hlen'_nn (hG'_conn.preconnected (some x) (some y))
    obtain ⟨w, hw⟩ := hproj w'
    exact (graphDist_le_walkLen G hlen_nonneg w).trans (hw.trans_eq hw')

/-- Excess potential of a single edge length `x` relative to threshold `δ > 0`:
`2^(Nat.clog 2 ⌈x / δ⌉) - 1`, which is `0` iff `x ≤ δ` and strictly drops under halving (`x ↦ x/2, x/2`)! -/
def edgeExcess (δ x : ℝ) : ℕ :=
  2 ^ (Nat.clog 2 (Nat.ceil (x / δ))) - 1

theorem clog_two_eq_zero_iff (m : ℕ) : Nat.clog 2 m = 0 ↔ m ≤ 1 := by
  rw [← Nat.le_zero, Nat.clog_le_iff_le_pow (by norm_num : 1 < 2), pow_zero]

theorem edgeExcess_eq_zero_iff {δ x : ℝ} (hδ : 0 < δ) :
    edgeExcess δ x = 0 ↔ x ≤ δ := by
  unfold edgeExcess
  have hpow : 1 ≤ 2 ^ Nat.clog 2 (Nat.ceil (x / δ)) := Nat.one_le_pow _ _ (by norm_num)
  constructor
  · intro h0
    have h1 : 2 ^ Nat.clog 2 (Nat.ceil (x / δ)) = 1 := by omega
    have hclog0 : Nat.clog 2 (Nat.ceil (x / δ)) = 0 := by
      by_contra hne
      have : 2 ≤ 2 ^ Nat.clog 2 (Nat.ceil (x / δ)) :=
        calc 2 = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ Nat.clog 2 (Nat.ceil (x / δ)) := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    have hceil1 : Nat.ceil (x / δ) ≤ 1 := (clog_two_eq_zero_iff _).mp hclog0
    have hdiv : x / δ ≤ 1 := by
      calc x / δ ≤ (Nat.ceil (x / δ) : ℝ) := Nat.le_ceil _
        _ ≤ 1 := by exact_mod_cast hceil1
    exact (div_le_one hδ).mp hdiv
  · intro hle
    have hdiv : x / δ ≤ 1 := (div_le_one hδ).mpr hle
    have hceil1 : Nat.ceil (x / δ) ≤ 1 := Nat.ceil_le.mpr (by exact_mod_cast hdiv)
    have hclog0 : Nat.clog 2 (Nat.ceil (x / δ)) = 0 := (clog_two_eq_zero_iff _).mpr hceil1
    rw [hclog0]; simp

theorem edgeExcess_halve_lt {δ x : ℝ} (hδ : 0 < δ) (hgt : δ < x) :
    edgeExcess δ (x / 2) + edgeExcess δ (x / 2) < edgeExcess δ x := by
  let k := Nat.clog 2 (Nat.ceil (x / δ))
  have h1lt : (1 : ℝ) < x / δ := (one_lt_div hδ).mpr hgt
  have hceil2 : 2 ≤ Nat.ceil (x / δ) := by
    have : 1 < Nat.ceil (x / δ) := Nat.lt_ceil.mpr (by exact_mod_cast h1lt)
    omega
  have hk1 : 1 ≤ k := by
    by_contra h0
    have hk0 : k = 0 := by omega
    have := (clog_two_eq_zero_iff _).mp hk0
    omega
  have hle_pow : Nat.ceil (x / δ) ≤ 2 ^ k := Nat.le_pow_clog (by norm_num) _
  have hx_le : x / δ ≤ (2 ^ k : ℕ) := (Nat.le_ceil _).trans (by exact_mod_cast hle_pow)
  have hhalf_le : (x / 2) / δ ≤ (2 ^ (k - 1) : ℕ) := by
    have hk_eq : (2 ^ k : ℝ) = 2 * (2 ^ (k - 1) : ℝ) := by
      conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ]
      ring
    have hx_le' : x / δ ≤ (2 ^ k : ℝ) := by exact_mod_cast hx_le
    have hdiv : (x / 2) / δ = (x / δ) / 2 := by ring
    rw [hdiv]
    have : (2 ^ (k - 1) : ℕ) = (2 ^ (k - 1) : ℝ) := by push_cast; rfl
    rw [this]; linarith
  have hceil_half : Nat.ceil ((x / 2) / δ) ≤ 2 ^ (k - 1) := Nat.ceil_le.mpr hhalf_le
  have hclog_half : Nat.clog 2 (Nat.ceil ((x / 2) / δ)) ≤ k - 1 :=
    (Nat.clog_le_iff_le_pow (by norm_num : 1 < 2)).mpr hceil_half
  have hpow_half : 2 ^ Nat.clog 2 (Nat.ceil ((x / 2) / δ)) ≤ 2 ^ (k - 1) :=
    Nat.pow_le_pow_right (by norm_num) hclog_half
  have hpow_ge1 : 1 ≤ 2 ^ (k - 1) := Nat.one_le_pow _ _ (by norm_num)
  have hpow_k : 2 ^ k = 2 * 2 ^ (k - 1) := by
    conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ]
    ring
  unfold edgeExcess
  change (2 ^ Nat.clog 2 (Nat.ceil ((x / 2) / δ)) - 1) + (2 ^ Nat.clog 2 (Nat.ceil ((x / 2) / δ)) - 1) < 2 ^ k - 1
  omega

/-- Edge-length helper on `Sym2 V` for a symmetric function `len`. -/
def sym2Len {V : Type} (len : V → V → ℝ) (hlen_symm : ∀ x y, len x y = len y x) : Sym2 V → ℝ :=
  Sym2.lift ⟨len, hlen_symm⟩

/-- **Subdivision Theorem**: Any finite connected planar weighted graph admits a finite connected
planar subdivision where every edge has positive length `≤ δ`, preserving all original distances. -/
theorem subdivide_to_short {δ : ℝ} (hδ : 0 < δ) :
    ∀ n : ℕ, ∀ {V : Type} [Fintype V] (G : SimpleGraph V), G.Connected →
      IsPlanar G → ∀ (len : V → V → ℝ),
      (∀ x y, G.Adj x y → 0 < len x y) →
      (∀ x y, 0 ≤ len x y) →
      ∀ (hlen_symm : ∀ x y, len x y = len y x),
      (∑ e : G.edgeSet, edgeExcess δ (sym2Len len hlen_symm e.1)) = n →
      ∃ (V' : Type) (_ : Fintype V') (G' : SimpleGraph V') (len' : V' → V' → ℝ) (ι : V → V'),
        G'.Connected ∧ IsPlanar G' ∧
        (∀ x y, G'.Adj x y → 0 < len' x y ∧ len' x y ≤ δ) ∧
        (∀ x y, 0 ≤ len' x y) ∧ (∀ x y, len' x y = len' y x) ∧
        (∀ x y : V, graphDist G' len' (ι x) (ι y) = graphDist G len x y) := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro V _ G hconn hplan len hlen_pos hlen_nn hlen_symm hn
    by_cases hall : ∀ e : G.edgeSet, sym2Len len hlen_symm e.1 ≤ δ
    · refine ⟨V, inferInstance, G, len, id, hconn, hplan, fun x y hxy => ⟨hlen_pos x y hxy, ?_⟩,
        hlen_nn, hlen_symm, fun _ _ => rfl⟩
      exact hall ⟨s(x, y), hxy⟩
    · push Not at hall
      obtain ⟨⟨p, hp⟩, hgt⟩ := hall
      induction p using Sym2.ind with
      | _ u v =>
        have huv : G.Adj u v := hp
        have hgt_uv : δ < len u v := hgt
        obtain ⟨hG'_conn, hG'_plan, hlen'_pos, hlen'_nn, hlen'_symm, hdist_eq⟩ :=
          subdivide_one_edge G hconn hplan len hlen_pos hlen_nn hlen_symm huv
        let G' := subdivideGraph G u v
        let len' := subdivideLen u v len
        let e₀ : G.edgeSet := ⟨s(u, v), huv⟩
        -- Show total `edgeExcess` strictly drops!
        have hadj_ss : ∀ x y : V, G'.Adj (some x) (some y) ↔ G.Adj x y ∧ s(x, y) ≠ s(u, v) := fun x y => by
          simp only [G', subdivideGraph, SimpleGraph.fromRel_adj, Option.some.injEq, ne_eq]
          exact ⟨fun ⟨_, h⟩ => h.elim id (fun ⟨h1, h2⟩ => ⟨h1.symm, by rwa [Sym2.eq_swap] at h2⟩),
            fun ⟨h1, h2⟩ => ⟨G.ne_of_adj h1, Or.inl ⟨h1, h2⟩⟩⟩
        have hadj_ns : ∀ y : V, G'.Adj none (some y) ↔ y = u ∨ y = v := fun y => by
          simp [G', subdivideGraph, SimpleGraph.fromRel_adj]
        have hadj_sn : ∀ x : V, G'.Adj (some x) none ↔ x = u ∨ x = v := fun x => by
          simp [G', subdivideGraph, SimpleGraph.fromRel_adj]
        let e1 : G'.edgeSet := ⟨s(none, some u), (hadj_ns u).mpr (Or.inl rfl)⟩
        let e2 : G'.edgeSet := ⟨s(none, some v), (hadj_ns v).mpr (Or.inr rfl)⟩
        have he12 : e1 ≠ e2 := fun h => G.ne_of_adj huv (by
          have hs := congrArg Subtype.val h
          simp only [e1, e2, Sym2.eq_iff, Option.some.injEq] at hs
          rcases hs with ⟨_, h2⟩ | ⟨h1, _⟩
          · exact h2
          · cases h1)
        let embed : { e : G.edgeSet // e ≠ e₀ } → G'.edgeSet := fun ⟨e, he⟩ =>
          ⟨Sym2.map some e.1, by
            rcases e with ⟨q, hq⟩; induction q using Sym2.ind with
            | _ x y => exact (hadj_ss x y).mpr ⟨hq, fun h => he (Subtype.ext h)⟩⟩
        have hsum_drop : ∑ e : G'.edgeSet, edgeExcess δ (sym2Len len' hlen'_symm e.1) < n := by
          let oldSet : Finset G'.edgeSet := univ.image embed
          have hdisj_e1 : e1 ∉ oldSet := by
            intro h; rcases mem_image.mp h with ⟨⟨⟨q, _⟩, _⟩, _, heq⟩
            induction q using Sym2.ind with | _ x y =>
              have hs := congrArg Subtype.val heq; simp [embed, e1] at hs
          have hdisj_e2 : e2 ∉ oldSet := by
            intro h; rcases mem_image.mp h with ⟨⟨⟨q, _⟩, _⟩, _, heq⟩
            induction q using Sym2.ind with | _ x y =>
              have hs := congrArg Subtype.val heq; simp [embed, e2] at hs
          have huniv_eq : (univ : Finset G'.edgeSet) = insert e1 (insert e2 oldSet) := by
            ext ⟨q, hq⟩
            simp only [mem_univ, mem_insert, true_iff]
            induction q using Sym2.ind with
            | _ a b =>
              cases a with
              | none =>
                cases b with
                | none => exact (G'.loopless.irrefl none hq).elim
                | some y =>
                  rcases (hadj_ns y).mp hq with rfl | rfl
                  · exact Or.inl rfl
                  · exact Or.inr (Or.inl rfl)
              | some x =>
                cases b with
                | none =>
                  rcases (hadj_sn x).mp hq with rfl | rfl
                  · exact Or.inl (Subtype.ext Sym2.eq_swap)
                  · exact Or.inr (Or.inl (Subtype.ext Sym2.eq_swap))
                | some y =>
                  right; right
                  obtain ⟨hxy, hne⟩ := (hadj_ss x y).mp hq
                  exact mem_image.mpr ⟨⟨⟨s(x, y), hxy⟩, fun h => hne (congrArg Subtype.val h)⟩, mem_univ _, rfl⟩
          have hembed_inj : Function.Injective embed := fun ⟨e₁, _⟩ ⟨e₂, _⟩ h =>
            Subtype.ext (Subtype.ext (Sym2.map.injective (Option.some_injective V) (congrArg Subtype.val h)))
          have hsum_old : ∑ e ∈ oldSet, edgeExcess δ (sym2Len len' hlen'_symm e.1) =
              ∑ e ∈ univ.erase e₀, edgeExcess δ (sym2Len len hlen_symm e.1) := by
            rw [sum_image (fun a _ b _ h => hembed_inj h)]
            apply Finset.sum_bij (fun (e : { e : G.edgeSet // e ≠ e₀ }) _ => e.1)
            · intro e _; exact mem_erase.mpr ⟨e.2, mem_univ _⟩
            · intro _ _ _ _ h; exact Subtype.ext h
            · intro e he; exact ⟨⟨e, (mem_erase.mp he).1⟩, mem_univ _, rfl⟩
            · intro ⟨⟨q, hq⟩, _⟩ _
              induction q using Sym2.ind with | _ x y => rfl
          have hsum_G : n = edgeExcess δ (len u v) +
              ∑ e ∈ univ.erase e₀, edgeExcess δ (sym2Len len hlen_symm e.1) := by
            rw [← hn, ← Finset.add_sum_erase univ _ (mem_univ e₀)]; rfl
          have he1_val : sym2Len len' hlen'_symm e1.1 = len u v / 2 := by
            change len' none (some u) = len u v / 2; simp [len', subdivideLen]
          have he2_val : sym2Len len' hlen'_symm e2.1 = len u v / 2 := by
            change len' none (some v) = len u v / 2; simp [len', subdivideLen]
          rw [huniv_eq, sum_insert (by simp [he12, hdisj_e1]), sum_insert hdisj_e2,
            hsum_old, he1_val, he2_val]
          have hdrop := edgeExcess_halve_lt hδ hgt_uv
          omega
        obtain ⟨V', hFV', G'', len'', ι', h1, h2, h3, h4, h5, h6⟩ :=
          ih _ hsum_drop G' hG'_conn hG'_plan len' hlen'_pos hlen'_nn hlen'_symm rfl
        exact ⟨V', hFV', G'', len'', fun x => ι' (some x), h1, h2, h3, h4, h5, fun x y =>
          (h6 (some x) (some y)).trans (hdist_eq x y)⟩

end Subdivision

/-! #### Part 4: Geodesic Maximal Net & Net Refinement on `[2s, 3s]` -/

section NetRefinement

variable {V : Type} [Fintype V]

omit [Fintype V] in
/-- Subpath optimality: along any geodesic `p` from `a` to `b`, for any two vertices `u, v ∈ p.support`,
`graphDist G len u v = |graphDist G len a u - graphDist G len a v|`. -/
theorem geodesic_dist_eq_abs_sub {G : SimpleGraph V} {len : V → V → ℝ}
    (hlen_nn : ∀ x y, 0 ≤ len x y) (hlen_symm : ∀ x y, len x y = len y x)
    {a b : V} (p : G.Walk a b) (hp : walkLen len p = graphDist G len a b)
    {u v : V} (hu : u ∈ p.support) (hv : v ∈ p.support) :
    graphDist G len u v = |graphDist G len a u - graphDist G len a v| := by
  have hprefix : ∀ w (hw : w ∈ p.support),
      walkLen len (p.takeUntil w hw) = graphDist G len a w ∧
      walkLen len (p.dropUntil w hw) = graphDist G len w b := by
    intro w hw
    have hsp := SimpleGraph.Walk.take_spec p hw
    have hlen_sp : walkLen len (p.takeUntil w hw) + walkLen len (p.dropUntil w hw) = walkLen len p := by
      rw [← walkLen_append, hsp]
    have h1 := graphDist_le_walkLen G hlen_nn (p.takeUntil w hw)
    have h2 := graphDist_le_walkLen G hlen_nn (p.dropUntil w hw)
    have htri := graphDist_tri G hlen_nn ⟨p.takeUntil w hw⟩ ⟨p.dropUntil w hw⟩
    exact ⟨by linarith, by linarith⟩
  -- Either `u` appears on `p.takeUntil v hv` or `v` appears on `p.takeUntil u hu`!
  have hwalk_order : ∀ {x y : V} (q : G.Walk x y) (hu' : u ∈ q.support) (hv' : v ∈ q.support),
      u ∈ (q.takeUntil v hv').support ∨ v ∈ (q.takeUntil u hu').support := by
    intro x y q
    induction q with
    | @nil x =>
      intro hu' hv'
      have hx1 : u = x := by simpa using hu'
      have hx2 : v = x := by simpa using hv'
      left; subst hx1; subst hx2; exact SimpleGraph.Walk.start_mem_support _
    | @cons x y z hxy rest ih =>
      intro hu' hv'
      by_cases hxu : u = x
      · left; subst hxu; exact SimpleGraph.Walk.start_mem_support _
      · by_cases hxv : v = x
        · right; subst hxv; exact SimpleGraph.Walk.start_mem_support _
        · have hu_r : u ∈ rest.support := (List.mem_cons.mp hu').resolve_left hxu
          have hv_r : v ∈ rest.support := (List.mem_cons.mp hv').resolve_left hxv
          rcases ih hu_r hv_r with h1 | h2
          · left
            rw [SimpleGraph.Walk.takeUntil_cons hv_r (Ne.symm hxv)]
            exact List.mem_cons_of_mem _ h1
          · right
            rw [SimpleGraph.Walk.takeUntil_cons hu_r (Ne.symm hxu)]
            exact List.mem_cons_of_mem _ h2
  have horder := hwalk_order p hu hv
  have hordered : ∀ {x y : V} (hx : x ∈ p.support) (hy : y ∈ p.support),
      x ∈ (p.takeUntil y hy).support →
      graphDist G len x y = graphDist G len a y - graphDist G len a x ∧
      graphDist G len a x ≤ graphDist G len a y := by
    intro x y hx hy hxy
    let q := p.takeUntil y hy
    have hq_len : walkLen len q = graphDist G len a y := (hprefix y hy).1
    have hsp := SimpleGraph.Walk.take_spec q hxy
    have hsum : walkLen len (q.takeUntil x hxy) + walkLen len (q.dropUntil x hxy) = walkLen len q := by
      rw [← walkLen_append, hsp]
    have h1 := graphDist_le_walkLen G hlen_nn (q.takeUntil x hxy)
    have h2 := graphDist_le_walkLen G hlen_nn (q.dropUntil x hxy)
    have htri := graphDist_tri G hlen_nn ⟨q.takeUntil x hxy⟩ ⟨q.dropUntil x hxy⟩
    have h2nn := graphDist_nonneg G hlen_nn x y
    exact ⟨by linarith, by linarith⟩
  rcases horder with h1 | h2
  · obtain ⟨heq, hle⟩ := hordered hu hv h1
    rw [heq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hle)]
  · obtain ⟨heq, hle⟩ := hordered hv hu h2
    rw [graphDist_symm G hlen_symm u v, heq, abs_of_nonneg (sub_nonneg.mpr hle)]

/-- On a geodesic `p` in `(H, len)`, a maximal `s`-separated subset `net ⊆ p.support` covers every
vertex of `p` within distance `s`, and at most `9` points of `net` lie within distance `4 s` of any `x`. -/
theorem geodesic_maximal_net {H : SimpleGraph V} {len : V → V → ℝ}
    (hlen_nn : ∀ x y, 0 ≤ len x y) (hlen_symm : ∀ x y, len x y = len y x)
    {s : ℝ} (hs : 0 < s) {a b : V} (p : H.Walk a b) (hp : walkLen len p = graphDist H len a b) :
    ∃ net : Finset V,
      net ⊆ p.support.toFinset ∧
      (∀ w ∈ p.support, ∃ q ∈ net, graphDist H len w q ≤ s) ∧
      (∀ x : V, (net.filter fun q => H.Reachable x q ∧ graphDist H len x q ≤ 4 * s).card ≤ 9) := by
  let Pset := p.support.toFinset
  let Sep : Finset (Finset V) :=
    Pset.powerset.filter fun M => ∀ q₁ ∈ M, ∀ q₂ ∈ M, q₁ ≠ q₂ → s < graphDist H len q₁ q₂
  have hempty : ∅ ∈ Sep := mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _), by simp⟩
  obtain ⟨net, hnet_mem, hnet_max⟩ := Finset.exists_max_image Sep Finset.card ⟨∅, hempty⟩
  obtain ⟨hnet_sub, hnet_sep⟩ := mem_filter.mp hnet_mem
  have hnet_P : net ⊆ Pset := mem_powerset.mp hnet_sub
  refine ⟨net, hnet_P, ?_, ?_⟩
  · -- Covering within `s`: by maximality of `net`!
    intro w hw
    by_cases hwin : w ∈ net
    · exact ⟨w, hwin, by rw [graphDist_refl H hlen_nn w]; exact hs.le⟩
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
  · -- Packing: at most 9 points of `net` within `4 s` of any `x`!
    intro x
    let A := net.filter fun q => H.Reachable x q ∧ graphDist H len x q ≤ 4 * s
    by_cases hAne : A.Nonempty
    · let t (q : V) : ℝ := graphDist H len a q
      obtain ⟨qmin, hqmin_A, hqmin⟩ := Finset.exists_min_image A t hAne
      -- Map each `q ∈ A` to bucket `⌊(t q - t qmin) / s⌋ ∈ Fin 9`!
      have hdiff_bound : ∀ q ∈ A, 0 ≤ t q - t qmin ∧ t q - t qmin ≤ 8 * s := by
        intro q hqA
        have h1 : 0 ≤ t q - t qmin := sub_nonneg.mpr (hqmin q hqA)
        have hq_p : q ∈ p.support := List.mem_toFinset.mp (hnet_P (mem_filter.mp hqA).1)
        have hqm_p : qmin ∈ p.support := List.mem_toFinset.mp (hnet_P (mem_filter.mp hqmin_A).1)
        have hgeod := geodesic_dist_eq_abs_sub hlen_nn hlen_symm p hp hq_p hqm_p
        have htri := graphDist_tri H hlen_nn (mem_filter.mp hqA).2.1.symm (mem_filter.mp hqmin_A).2.1
        rw [graphDist_symm H hlen_symm q x] at htri
        have hle8 : graphDist H len q qmin ≤ 8 * s := by
          linarith [(mem_filter.mp hqA).2.2, (mem_filter.mp hqmin_A).2.2]
        have habs : |t q - t qmin| ≤ 8 * s := hgeod ▸ hle8
        exact ⟨h1, (abs_of_nonneg h1) ▸ habs⟩
      let bucket (q : V) : ℕ := Nat.floor ((t q - t qmin) / s)
      have hbucket_lt : ∀ q ∈ A, bucket q < 9 := by
        intro q hqA
        have hle : (t q - t qmin) / s ≤ 8 := (div_le_iff₀ hs).mpr (hdiff_bound q hqA).2
        have hfl : bucket q ≤ 8 := Nat.floor_le_of_le hle
        omega
      have hbucket_inj : ∀ q₁ ∈ A, ∀ q₂ ∈ A, bucket q₁ = bucket q₂ → q₁ = q₂ := by
        intro q₁ h1 q₂ h2 hbeq
        by_contra hne
        have hsep : s < graphDist H len q₁ q₂ := hnet_sep q₁ (mem_filter.mp h1).1 q₂ (mem_filter.mp h2).1 hne
        have hq1p : q₁ ∈ p.support := List.mem_toFinset.mp (hnet_P (mem_filter.mp h1).1)
        have hq2p : q₂ ∈ p.support := List.mem_toFinset.mp (hnet_P (mem_filter.mp h2).1)
        have hgeod := geodesic_dist_eq_abs_sub hlen_nn hlen_symm p hp hq1p hq2p
        have habs : s < |t q₁ - t q₂| := hgeod ▸ hsep
        have hb1_lo : (bucket q₁ : ℝ) ≤ (t q₁ - t qmin) / s :=
          Nat.floor_le (div_nonneg (hdiff_bound q₁ h1).1 hs.le)
        have hb1_hi : (t q₁ - t qmin) / s < (bucket q₁ : ℝ) + 1 := Nat.lt_floor_add_one _
        have hb2_lo : (bucket q₂ : ℝ) ≤ (t q₂ - t qmin) / s :=
          Nat.floor_le (div_nonneg (hdiff_bound q₂ h2).1 hs.le)
        have hb2_hi : (t q₂ - t qmin) / s < (bucket q₂ : ℝ) + 1 := Nat.lt_floor_add_one _
        rw [hbeq] at hb1_lo hb1_hi
        have hdiff_lt : |(t q₁ - t q₂) / s| < 1 := by
          have : (t q₁ - t q₂) / s = (t q₁ - t qmin) / s - (t q₂ - t qmin) / s := by ring
          rw [this, abs_lt]; constructor <;> linarith
        have hlt_s : |t q₁ - t q₂| < s := by
          rw [abs_div, abs_of_pos hs, div_lt_one hs] at hdiff_lt; exact hdiff_lt
        linarith
      have hle : A.card ≤ (Finset.range 9).card := by
        apply Finset.card_le_card_of_injOn bucket
        · intro q hq; rw [Finset.mem_coe] at hq ⊢; exact mem_range.mpr (hbucket_lt q hq)
        · intro q₁ h1 q₂ h2 hb; exact hbucket_inj q₁ h1 q₂ h2 hb
      simpa using hle
    · change A.card ≤ 9
      rw [Finset.not_nonempty_iff_eq_empty.mp hAne, card_empty]; omega

/-- Refining a carved region `Reg ⊆ C'` using a net `net ⊆ Reg` covering `Reg` within `2 s`,
via a uniform radius in `[2 s, 3 s]`: diameter `≤ 6 s`, and every ball `B_{C'}(x, b) ⊆ Reg`
(`b ≤ s`) is cut with probability at most `2 * N_x * b / s` where `N_x = |{q ∈ net | d(x, q) ≤ 4 s}|`. -/
theorem refine_region_partition {C : Type} [Fintype C] (H : SimpleGraph C)
    (len : C → C → ℝ) (hlen_nn : ∀ x y, 0 ≤ len x y) (hlen_symm : ∀ x y, len x y = len y x)
    {s : ℝ} (hs : 0 < s) (Reg net : Finset C)
    (hcover : ∀ v ∈ Reg, ∃ q ∈ net, H.Reachable v q ∧ graphDist H len v q ≤ 2 * s) :
    ∃ P : RandomPartition Reg,
      (∀ ω (u v : Reg), P.part ω u = P.part ω v → graphDist H len u.1 v.1 ≤ 6 * s) ∧
      (∀ (x : C) (b : ℝ), 0 ≤ b → b ≤ s →
        ∀ (B : Finset Reg),
          (∀ y ∈ B, H.Reachable x y.1 ∧ graphDist H len x y.1 ≤ b) →
          P.law.prob (fun ω => ∃ u ∈ B, ∃ v ∈ B, P.part ω u ≠ P.part ω v) ≤
          2 * ((net.filter fun q => H.Reachable x q ∧ graphDist H len x q ≤ 4 * s).card : ℝ) * b / s) := by
  let pts : Finset ℝ := (Reg ×ˢ net).image fun p => graphDist H len p.1 p.2
  have h23 : 2 * s < 3 * s := by linarith
  let M := IntervalMesh.build (2 * s) (3 * s) h23 pts
  -- Order `net` via `Fintype.equivFin net`
  let eN : Fin net.card ≃ { q : C // q ∈ net } :=
    (Equiv.cast (congrArg Fin (Fintype.card_coe net).symm)).trans (Fintype.equivFin { q : C // q ∈ net }).symm
  have hex_cap : ∀ (i : Fin M.n) (v : Reg),
      ∃ j : Fin net.card, H.Reachable v.1 (eN j).1 ∧ graphDist H len v.1 (eN j).1 ≤ M.midPt i := by
    intro i v
    obtain ⟨q, hq, hr, hd⟩ := hcover v.1 v.2
    refine ⟨eN.symm ⟨q, hq⟩, ?_, ?_⟩
    · simpa using hr
    · have h2le : 2 * s ≤ M.midPt i := (M.a_le_lo i).trans (M.lo_lt_midPt i).le
      simpa using hd.trans h2le
  -- Assign `v : Reg` to the MINIMUM index `j` capturing `v`!
  let idxOf (i : Fin M.n) (v : Reg) : ℕ :=
    Nat.find (show ∃ k : ℕ, ∃ hk : k < net.card,
      H.Reachable v.1 (eN ⟨k, hk⟩).1 ∧ graphDist H len v.1 (eN ⟨k, hk⟩).1 ≤ M.midPt i by
      obtain ⟨j, hr, hd⟩ := hex_cap i v; exact ⟨j.1, j.2, hr, hd⟩)
  let P : RandomPartition Reg :=
    { Ω := Fin M.n
      fintypeΩ := inferInstance
      law := M.uniformLaw h23
      part := idxOf }
  refine ⟨P, ?_, ?_⟩
  · -- Diameter `≤ 6 s`: if `idxOf i u = idxOf i v = k`, both are within `M.midPt i ≤ 3 s` of `eN k`!
    intro i u v heq
    have hu_spec := Nat.find_spec (show ∃ k : ℕ, ∃ hk : k < net.card,
      H.Reachable u.1 (eN ⟨k, hk⟩).1 ∧ graphDist H len u.1 (eN ⟨k, hk⟩).1 ≤ M.midPt i by
      obtain ⟨j, hr, hd⟩ := hex_cap i u; exact ⟨j.1, j.2, hr, hd⟩)
    have hv_spec := Nat.find_spec (show ∃ k : ℕ, ∃ hk : k < net.card,
      H.Reachable v.1 (eN ⟨k, hk⟩).1 ∧ graphDist H len v.1 (eN ⟨k, hk⟩).1 ≤ M.midPt i by
      obtain ⟨j, hr, hd⟩ := hex_cap i v; exact ⟨j.1, j.2, hr, hd⟩)
    rcases hu_spec with ⟨hku, hru, hdu⟩
    rcases hv_spec with ⟨hkv, hrv, hdv⟩
    have hq_eq : (eN ⟨idxOf i u, hku⟩).1 = (eN ⟨idxOf i v, hkv⟩).1 := by
      congr 1; apply congrArg eN; exact Fin.ext heq
    rw [hq_eq] at hru hdu
    have htri := graphDist_tri H hlen_nn hru hrv.symm
    rw [graphDist_symm H hlen_symm (eN ⟨idxOf i v, hkv⟩).1 v.1] at htri
    have h3 : M.midPt i ≤ 3 * s := (M.midPt_lt_hi i).le.trans (M.hi_le_b i)
    linarith
  · -- Cut bound: union over relevant net points `q ∈ Rel = net.filter (d(x, q) ≤ 4 s)`!
    intro x b hb0 hbs B hB
    let Rel := net.filter fun q => H.Reachable x q ∧ graphDist H len x q ≤ 4 * s
    by_cases hBne : B.Nonempty
    · -- For each `q ∈ Rel`, `partial(q, i)` holds iff `∃ u ∈ B, d(u, q) ≤ midPt i` AND `∃ v ∈ B, midPt i < d(v, q)`
      have hcut_imp : ∀ i : Fin M.n, (∃ u ∈ B, ∃ v ∈ B, idxOf i u ≠ idxOf i v) →
          ∃ q ∈ Rel,
            (∃ u ∈ B, H.Reachable u.1 q ∧ graphDist H len u.1 q ≤ M.midPt i) ∧
            (∃ v ∈ B, M.midPt i < graphDist H len v.1 q) := by
        intro i ⟨u₀, hu₀, v₀, hv₀, hne⟩
        -- Take `u* ∈ B` MINIMIZING `idxOf i u`!
        obtain ⟨u, huB, humin⟩ := Finset.exists_min_image B (idxOf i) hBne
        have hu_spec := Nat.find_spec (show ∃ k : ℕ, ∃ hk : k < net.card,
          H.Reachable u.1 (eN ⟨k, hk⟩).1 ∧ graphDist H len u.1 (eN ⟨k, hk⟩).1 ≤ M.midPt i by
          obtain ⟨j, hr, hd⟩ := hex_cap i u; exact ⟨j.1, j.2, hr, hd⟩)
        rcases hu_spec with ⟨hku, hru, hdu⟩
        let q := (eN ⟨idxOf i u, hku⟩).1
        -- Some `v ∈ B` has `idxOf i v > idxOf i u`!
        have hex_gt : ∃ v ∈ B, idxOf i u < idxOf i v := by
          by_cases h1 : idxOf i u < idxOf i u₀
          · exact ⟨u₀, hu₀, h1⟩
          · have heq1 : idxOf i u = idxOf i u₀ := le_antisymm (humin u₀ hu₀) (by omega)
            have hlt2 : idxOf i u < idxOf i v₀ := by
              have hle2 := humin v₀ hv₀; omega
            exact ⟨v₀, hv₀, hlt2⟩
        obtain ⟨v, hvB, hlt_v⟩ := hex_gt
        have hv_not : ¬ (H.Reachable v.1 q ∧ graphDist H len v.1 q ≤ M.midPt i) := fun hc => by
          have hle := Nat.find_min' (show ∃ k : ℕ, ∃ hk : k < net.card,
            H.Reachable v.1 (eN ⟨k, hk⟩).1 ∧ graphDist H len v.1 (eN ⟨k, hk⟩).1 ≤ M.midPt i by
            obtain ⟨j, hr, hd⟩ := hex_cap i v; exact ⟨j.1, j.2, hr, hd⟩) ⟨hku, hc⟩
          change idxOf i v ≤ idxOf i u at hle
          omega
        have hrv : H.Reachable v.1 q := (hB v hvB).1.symm.trans ((hB u huB).1.trans hru)
        have hdv_gt : M.midPt i < graphDist H len v.1 q := by
          by_contra hle; push Not at hle; exact hv_not ⟨hrv, hle⟩
        have hq_rel : q ∈ Rel := by
          refine mem_filter.mpr ⟨(eN ⟨idxOf i u, hku⟩).2, (hB u huB).1.trans hru, ?_⟩
          have htri := graphDist_tri H hlen_nn (hB u huB).1 hru
          have h3 : M.midPt i ≤ 3 * s := (M.midPt_lt_hi i).le.trans (M.hi_le_b i)
          linarith [(hB u huB).2]
        exact ⟨q, hq_rel, ⟨u, huB, hru, hdu⟩, ⟨v, hvB, hdv_gt⟩⟩
      -- Union bound over `q ∈ Rel`:
      have hsingle : ∀ q ∈ Rel,
          (M.uniformLaw h23).prob (fun i =>
            (∃ u ∈ B, H.Reachable u.1 q ∧ graphDist H len u.1 q ≤ M.midPt i) ∧
            (∃ v ∈ B, M.midPt i < graphDist H len v.1 q)) ≤ 2 * b / s := by
        intro q hqRel
        obtain ⟨uMin, huMinB, huMin⟩ := Finset.exists_min_image B (fun y : Reg => graphDist H len y.1 q) hBne
        obtain ⟨vMax, hvMaxB, hvMax⟩ := Finset.exists_max_image B (fun y : Reg => graphDist H len y.1 q) hBne
        let dMin := graphDist H len uMin.1 q
        let dMax := graphDist H len vMax.1 q
        have hdMin_pts : dMin ∈ pts := mem_image.mpr ⟨(uMin.1, q), mem_product.mpr ⟨uMin.2, (mem_filter.mp hqRel).1⟩, rfl⟩
        have hdMax_pts : dMax ∈ pts := mem_image.mpr ⟨(vMax.1, q), mem_product.mpr ⟨vMax.2, (mem_filter.mp hqRel).1⟩, rfl⟩
        have hle_minmax : dMin ≤ dMax := huMin vMax hvMaxB
        have hdiff_2b : dMax - dMin ≤ 2 * b := by
          have hr_xu : H.Reachable x uMin.1 := (hB uMin huMinB).1
          have hr_xv : H.Reachable x vMax.1 := (hB vMax hvMaxB).1
          have hr_xq : H.Reachable x q := (mem_filter.mp hqRel).2.1
          have h1 := graphDist_tri H hlen_nn (hr_xv.symm.trans hr_xu) (hr_xu.symm.trans hr_xq)
          have h2 := graphDist_tri H hlen_nn hr_xv.symm hr_xu
          rw [graphDist_symm H hlen_symm vMax.1 x] at h2
          linarith [(hB uMin huMinB).2, (hB vMax hvMaxB).2]
        have hsub : ∀ i : Fin M.n,
            ((∃ u ∈ B, H.Reachable u.1 q ∧ graphDist H len u.1 q ≤ M.midPt i) ∧
             (∃ v ∈ B, M.midPt i < graphDist H len v.1 q)) →
            (dMin < M.midPt i ∧ M.midPt i < dMax) := by
          rintro i ⟨⟨u, huB, _, hdu⟩, ⟨v, hvB, hdv⟩⟩
          have h1 : dMin ≤ M.midPt i := (huMin u huB).trans hdu
          have hne : M.midPt i ≠ dMin := by
            rcases M.no_pt_inside hdMin_pts i with h | h
            · exact (lt_of_le_of_lt h (M.lo_lt_midPt i)).ne'
            · exact (lt_of_lt_of_le (M.midPt_lt_hi i) h).ne
          exact ⟨lt_of_le_of_ne h1 hne.symm, lt_of_lt_of_le hdv (hvMax v hvB)⟩
        calc (M.uniformLaw h23).prob (fun i =>
              (∃ u ∈ B, H.Reachable u.1 q ∧ graphDist H len u.1 q ≤ M.midPt i) ∧
              (∃ v ∈ B, M.midPt i < graphDist H len v.1 q))
            ≤ (M.uniformLaw h23).prob (fun i => dMin < M.midPt i ∧ M.midPt i < dMax) :=
              (M.uniformLaw h23).prob_mono hsub
          _ ≤ (dMax - dMin) / (3 * s - 2 * s) :=
              M.uniformLaw_prob_between h23 hle_minmax hdMin_pts hdMax_pts
          _ ≤ (2 * b) / s := by
              rw [show 3 * s - 2 * s = s by ring]
              exact div_le_div_of_nonneg_right hdiff_2b hs.le
      have hunion : ∀ i : Fin M.n,
          bit (∃ u ∈ B, ∃ v ∈ B, idxOf i u ≠ idxOf i v) ≤
          ∑ q ∈ Rel, bit ((∃ u ∈ B, H.Reachable u.1 q ∧ graphDist H len u.1 q ≤ M.midPt i) ∧
                          (∃ v ∈ B, M.midPt i < graphDist H len v.1 q)) := by
        intro i
        by_cases hcut : ∃ u ∈ B, ∃ v ∈ B, idxOf i u ≠ idxOf i v
        · simp only [bit, hcut, ite_true]
          obtain ⟨q, hqRel, hq1, hq2⟩ := hcut_imp i hcut
          have hle := Finset.single_le_sum (s := Rel)
            (f := fun q' => bit ((∃ u ∈ B, H.Reachable u.1 q' ∧ graphDist H len u.1 q' ≤ M.midPt i) ∧
                                 (∃ v ∈ B, M.midPt i < graphDist H len v.1 q')))
            (fun _ _ => bit_nonneg _) hqRel
          simpa [bit, hq1, hq2] using hle
        · simp only [bit, hcut, ite_false]
          exact sum_nonneg fun _ _ => bit_nonneg _
      calc P.law.prob (fun i => ∃ u ∈ B, ∃ v ∈ B, P.part i u ≠ P.part i v)
          ≤ (M.uniformLaw h23).avg (fun i => ∑ q ∈ Rel,
              bit ((∃ u ∈ B, H.Reachable u.1 q ∧ graphDist H len u.1 q ≤ M.midPt i) ∧
                   (∃ v ∈ B, M.midPt i < graphDist H len v.1 q))) := (M.uniformLaw h23).mono hunion
        _ = ∑ q ∈ Rel, (M.uniformLaw h23).prob (fun i =>
              (∃ u ∈ B, H.Reachable u.1 q ∧ graphDist H len u.1 q ≤ M.midPt i) ∧
              (∃ v ∈ B, M.midPt i < graphDist H len v.1 q)) := Law.sums _ _ _
        _ ≤ ∑ _q ∈ Rel, (2 * b / s) := sum_le_sum fun q hq => hsingle q hq
        _ = 2 * (Rel.card : ℝ) * b / s := by simp [nsmul_eq_mul]; ring
    · -- `B` is empty: cut probability is `0`!
      have hempty : B = ∅ := Finset.not_nonempty_iff_eq_empty.mp hBne
      subst hempty
      have h0 : P.law.prob (fun ω => ∃ u ∈ (∅ : Finset Reg), ∃ v ∈ (∅ : Finset Reg), P.part ω u ≠ P.part ω v) = 0 := by
        unfold Law.prob Law.avg; apply sum_eq_zero; intro i _; simp [bit]
      rw [h0]; positivity

end NetRefinement

/-! #### Part 5: Recursive Carving State, `≤ 3` Neighbors via `no_K5_minor_of_planar`, and Potential Induction -/

section RecursiveCarving

variable {V : Type} [Fintype V]

/-- State of one recursive carving call in Appendix A: a connected nonempty remaining component `C'`
and a finite collection `Nbrs` of disjoint, connected, pairwise-adjacent earlier regions each adjacent to `C'`. -/
structure CarveState (G : SimpleGraph V) where
  C' : Finset V
  C'_ne : C'.Nonempty
  C'_conn : (G.induce (C' : Set V)).Connected
  Nbrs : Finset (Finset V)
  nbr_ne : ∀ R ∈ Nbrs, R.Nonempty
  nbr_conn : ∀ R ∈ Nbrs, (G.induce (R : Set V)).Connected
  nbr_disj_C : ∀ R ∈ Nbrs, Disjoint R C'
  nbr_adj_C : ∀ R ∈ Nbrs, ∃ u ∈ R, ∃ v ∈ C', G.Adj u v
  nbr_pw_disj : ∀ R₁ ∈ Nbrs, ∀ R₂ ∈ Nbrs, R₁ ≠ R₂ → Disjoint R₁ R₂
  nbr_pw_adj : ∀ R₁ ∈ Nbrs, ∀ R₂ ∈ Nbrs, R₁ ≠ R₂ → ∃ u ∈ R₁, ∃ v ∈ R₂, G.Adj u v

/-- In a planar graph, any valid carving state has AT MOST `3` neighboring regions (`|Nbrs| ≤ 3`),
otherwise contracting `C'` and 4 neighbors produces a `K₅` minor! -/
theorem carveState_nbrs_le_three {G : SimpleGraph V} (hplan : IsPlanar G) (st : CarveState G) :
    st.Nbrs.card ≤ 3 := by
  by_contra hgt
  push Not at hgt
  have hge4 : 4 ≤ st.Nbrs.card := by omega
  let eN : Fin st.Nbrs.card ≃ { R : Finset V // R ∈ st.Nbrs } :=
    (Equiv.cast (congrArg Fin (Fintype.card_coe st.Nbrs).symm)).trans
      (Fintype.equivFin { R : Finset V // R ∈ st.Nbrs }).symm
  let br : Fin 5 → Finset V := fun i =>
    if h : i.1 < 4 then (eN ⟨i.1, by omega⟩).1 else st.C'
  apply no_K5_minor_of_planar hplan
  refine ⟨⟨br, ?_, ?_, ?_, ?_⟩⟩
  · intro i; dsimp only [br]; split_ifs with h
    · exact st.nbr_ne _ (eN ⟨i.1, by omega⟩).2
    · exact st.C'_ne
  · intro i j hne; dsimp only [br]; split_ifs with hi hj hj
    · apply st.nbr_pw_disj _ (eN ⟨i.1, by omega⟩).2 _ (eN ⟨j.1, by omega⟩).2
      intro heq; apply hne
      have := congrArg Fin.val (eN.injective (Subtype.ext heq))
      exact Fin.ext this
    · exact st.nbr_disj_C _ (eN ⟨i.1, by omega⟩).2
    · exact (st.nbr_disj_C _ (eN ⟨j.1, by omega⟩).2).symm
    · exact (hne (Fin.ext (by omega))).elim
  · intro i; by_cases h : i.1 < 4
    · have hbr : br i = (eN ⟨i.1, by omega⟩).1 := by simp [br, h]
      rw [hbr]; exact st.nbr_conn _ (eN ⟨i.1, by omega⟩).2
    · have hbr : br i = st.C' := by simp [br, h]
      rw [hbr]; exact st.C'_conn
  · intro i j hne; dsimp only [br]; split_ifs with hi hj hj
    · apply st.nbr_pw_adj _ (eN ⟨i.1, by omega⟩).2 _ (eN ⟨j.1, by omega⟩).2
      intro heq; apply hne
      have := congrArg Fin.val (eN.injective (Subtype.ext heq))
      exact Fin.ext this
    · exact st.nbr_adj_C _ (eN ⟨i.1, by omega⟩).2
    · obtain ⟨u, hu, v, hv, hadj⟩ := st.nbr_adj_C _ (eN ⟨j.1, by omega⟩).2
      exact ⟨v, hv, u, hu, hadj.symm⟩
    · exact (hne (Fin.ext (by omega))).elim

/-- Shortest distance from `x ∈ C'` to a neighboring region `R` through `C'` including the last edge `w ~ y` (`w ∈ C'`, `y ∈ R`). -/
def nbrDist (G : SimpleGraph V) (len : V → V → ℝ) (C' R : Finset V)
    (hadj : ∃ u ∈ R, ∃ v ∈ C', G.Adj u v) (x : C') : ℝ :=
  let bdy : Finset (C' × R) := univ.filter fun p => G.Adj p.1.1 p.2.1
  have hbne : bdy.Nonempty := by
    obtain ⟨u, hu, v, hv, h⟩ := hadj
    exact ⟨(⟨v, hv⟩, ⟨u, hu⟩), mem_filter.mpr ⟨mem_univ _, h.symm⟩⟩
  bdy.inf' hbne fun p => graphDist (G.induce (C' : Set V)) (fun a b => len a.1 b.1) x p.1 + len p.1.1 p.2.1

omit [Fintype V] in
theorem nbrDist_le {G : SimpleGraph V} {len : V → V → ℝ} {C' R : Finset V}
    (hadj : ∃ u ∈ R, ∃ v ∈ C', G.Adj u v) (x : C')
    {w : C'} {y : R} (hwy : G.Adj w.1 y.1) :
    nbrDist G len C' R hadj x ≤
      graphDist (G.induce (C' : Set V)) (fun a b => len a.1 b.1) x w + len w.1 y.1 := by
  unfold nbrDist
  exact Finset.inf'_le (fun p : C' × R => graphDist (G.induce (C' : Set V)) (fun a b => len a.1 b.1) x p.1 + len p.1.1 p.2.1)
    (mem_filter.mpr ⟨mem_univ (w, y), hwy⟩)

omit [Fintype V] in
theorem exists_nbrDist_witness {G : SimpleGraph V} {len : V → V → ℝ} {C' R : Finset V}
    (hadj : ∃ u ∈ R, ∃ v ∈ C', G.Adj u v) (x : C') :
    ∃ (w : C') (y : R), G.Adj w.1 y.1 ∧
      nbrDist G len C' R hadj x =
        graphDist (G.induce (C' : Set V)) (fun a b => len a.1 b.1) x w + len w.1 y.1 := by
  let bdy : Finset (C' × R) := univ.filter fun p => G.Adj p.1.1 p.2.1
  have hbne : bdy.Nonempty := by
    obtain ⟨u, hu, v, hv, h⟩ := hadj
    exact ⟨(⟨v, hv⟩, ⟨u, hu⟩), mem_filter.mpr ⟨mem_univ _, h.symm⟩⟩
  obtain ⟨⟨w, y⟩, hmem, heq⟩ := Finset.exists_mem_eq_inf' hbne
    (fun p : C' × R => graphDist (G.induce (C' : Set V)) (fun a b => len a.1 b.1) x p.1 + len p.1.1 p.2.1)
  exact ⟨w, y, (mem_filter.mp hmem).2, heq⟩

omit [Fintype V] in
theorem nbrDist_nonneg {G : SimpleGraph V} {len : V → V → ℝ}
    (hlen_nn : ∀ a b, 0 ≤ len a b) {C' R : Finset V}
    (hadj : ∃ u ∈ R, ∃ v ∈ C', G.Adj u v) (x : C') :
    0 ≤ nbrDist G len C' R hadj x := by
  obtain ⟨w, y, _, heq⟩ := exists_nbrDist_witness hadj x
  rw [heq]
  exact add_nonneg (graphDist_nonneg _ (fun a b => hlen_nn a.1 b.1) x w) (hlen_nn w.1 y.1)

/-- Potential `Φ(st, x) = ∑_{R ∈ st.Nbrs} exp(-λ * nbrDist(C', R, x))`. -/
def carvePot (G : SimpleGraph V) (len : V → V → ℝ) (lam : ℝ) (st : CarveState G) (x : st.C') : ℝ :=
  ∑ R ∈ st.Nbrs.attach, Real.exp (-lam * nbrDist G len st.C' R.1 (st.nbr_adj_C R.1 R.2) x)

theorem carvePot_le_three {G : SimpleGraph V} (hplan : IsPlanar G) {len : V → V → ℝ}
    (hlen_nn : ∀ a b, 0 ≤ len a b) {lam : ℝ} (hlam : 0 < lam)
    (st : CarveState G) (x : st.C') :
    carvePot G len lam st x ≤ 3 := by
  unfold carvePot
  calc ∑ R ∈ st.Nbrs.attach, Real.exp (-lam * nbrDist G len st.C' R.1 (st.nbr_adj_C R.1 R.2) x)
      ≤ ∑ _R ∈ st.Nbrs.attach, (1 : ℝ) := sum_le_sum fun R _ => by
          have := nbrDist_nonneg hlen_nn (st.nbr_adj_C R.1 R.2) x
          exact Real.exp_le_one_iff.mpr (by nlinarith)
    _ = (st.Nbrs.card : ℝ) := by simp
    _ ≤ 3 := by exact_mod_cast carveState_nbrs_le_three hplan st

/-- Combine a finite indexed family of independent random partitions on disjoint subsets of a type
into a single random partition on the union, assigning disjoint part labels to distinct pieces! -/
theorem combine_disjoint_partitions {ι : Type} [Fintype ι] {X : Type} [Fintype X]
    (piece : X → ι)
    (P : ∀ k : ι, RandomPartition { x : X // piece x = k }) :
    ∃ Q : RandomPartition X,
      (∀ ω x y, Q.part ω x = Q.part ω y →
        ∃ h : piece x = piece y, ∃ ωk : (P (piece x)).Ω,
          (P (piece x)).part ωk ⟨x, rfl⟩ = (P (piece x)).part ωk ⟨y, h.symm⟩) ∧
      (∀ (k : ι) (A : Finset { x : X // piece x = k }),
        Q.law.prob (fun ω => ∃ u ∈ A, ∃ v ∈ A, Q.part ω u.1 ≠ Q.part ω v.1) =
        (P k).law.prob (fun ωk => ∃ u ∈ A, ∃ v ∈ A, (P k).part ωk u ≠ (P k).part ωk v)) := by
  -- Product space `Ω := ∀ k : ι, (P k).Ω` with product probability law!
  let Ω := ∀ k : ι, (P k).Ω
  let law : Law Ω :=
    { w := fun ω => ∏ k : ι, (P k).law.w (ω k)
      pos := fun ω => prod_nonneg fun k _ => (P k).law.pos (ω k)
      total := by
        rw [← Fintype.prod_sum (fun k (ωk : (P k).Ω) => (P k).law.w ωk)]
        exact prod_eq_one fun k _ => (P k).law.total }
  let eι := Fintype.equivFin ι
  -- Encode `(k, label)` injectively into `ℕ` via `Nat.pair`!
  let partFn : Ω → X → ℕ := fun ω x => Nat.pair (eι (piece x)).1 ((P (piece x)).part (ω (piece x)) ⟨x, rfl⟩)
  refine ⟨⟨Ω, law, partFn⟩, ?_, ?_⟩
  · intro ω x y heq
    have hp := Nat.pair_eq_pair.mp heq
    have hk : piece x = piece y := eι.injective (Fin.ext hp.1)
    refine ⟨hk, ω (piece x), ?_⟩
    have h2 := hp.2
    have haux : ∀ (k₁ k₂ : ι) (h : k₁ = k₂) (hx : piece x = k₁) (hy : piece y = k₂),
        (P k₁).part (ω k₁) ⟨x, hx⟩ = (P k₂).part (ω k₂) ⟨y, hy⟩ →
        (P k₁).part (ω k₁) ⟨x, hx⟩ = (P k₁).part (ω k₁) ⟨y, hy.trans h.symm⟩ := by
      rintro _ _ rfl _ _ h'; exact h'
    exact haux (piece x) (piece y) hk rfl rfl h2
  · intro k A
    -- Marginalize `law` to coordinate `k`!
    have hcond : ∀ ω : Ω,
        (∃ u ∈ A, ∃ v ∈ A, partFn ω u.1 ≠ partFn ω v.1) ↔
        (∃ u ∈ A, ∃ v ∈ A, (P k).part (ω k) u ≠ (P k).part (ω k) v) := by
      intro ω
      constructor
      · rintro ⟨u, hu, v, hv, hne⟩
        refine ⟨u, hu, v, hv, fun heq => hne ?_⟩
        dsimp only [partFn]
        have hu' := u.2; have hv' := v.2
        have h1 : (P (piece u.1)).part (ω (piece u.1)) ⟨u.1, rfl⟩ = (P k).part (ω k) u := by
          rcases u with ⟨ux, hux⟩; subst hux; rfl
        have h2 : (P (piece v.1)).part (ω (piece v.1)) ⟨v.1, rfl⟩ = (P k).part (ω k) v := by
          rcases v with ⟨vx, hvx⟩; subst hvx; rfl
        rw [h1, h2, hu', hv', heq]
      · rintro ⟨u, hu, v, hv, hne⟩
        refine ⟨u, hu, v, hv, fun heq => hne ?_⟩
        have h2 := (Nat.pair_eq_pair.mp heq).2
        have h1 : (P (piece u.1)).part (ω (piece u.1)) ⟨u.1, rfl⟩ = (P k).part (ω k) u := by
          rcases u with ⟨ux, hux⟩; subst hux; rfl
        have h2' : (P (piece v.1)).part (ω (piece v.1)) ⟨v.1, rfl⟩ = (P k).part (ω k) v := by
          rcases v with ⟨vx, hvx⟩; subst hvx; rfl
        rw [← h1, ← h2']; exact h2
    -- Prove `law.avg (fun ω => f (ω k)) = (P k).law.avg f` using `Fintype.prod_sum` on `k` vs `univ.erase k`!
    let f : (P k).Ω → ℝ := fun ωk => bit (∃ u ∈ A, ∃ v ∈ A, (P k).part ωk u ≠ (P k).part ωk v)
    have hpeq : law.prob (fun ω => ∃ u ∈ A, ∃ v ∈ A, partFn ω u.1 ≠ partFn ω v.1) =
        law.avg (fun ω => f (ω k)) := by
      unfold Law.prob Law.avg; apply sum_congr rfl; intro ω _; dsimp only [f]; rw [hcond ω]
    rw [hpeq]
    unfold Law.prob Law.avg
    -- Factor `∑ ω : ∀ j, (P j).Ω, (∏ j, w_j (ω j)) * f (ω k)` as `∏ j, ∑ ωj, (if j = k then w_k ωk * f ωk else w_j ωj)`!
    let g (j : ι) (ωj : (P j).Ω) : ℝ :=
      if h : j = k then (P j).law.w ωj * f (h ▸ ωj) else (P j).law.w ωj
    have hprod_eq : ∀ ω : Ω, (∏ j : ι, (P j).law.w (ω j)) * f (ω k) = ∏ j : ι, g j (ω j) := by
      intro ω
      rw [← Finset.mul_prod_erase univ _ (mem_univ k), ← Finset.mul_prod_erase univ (fun j => g j (ω j)) (mem_univ k)]
      have hg_k : g k (ω k) = (P k).law.w (ω k) * f (ω k) := by simp [g]
      have hg_ne : ∀ j ∈ univ.erase k, g j (ω j) = (P j).law.w (ω j) := fun j hj => by
        simp [g, (mem_erase.mp hj).1]
      rw [hg_k, prod_congr rfl hg_ne]; ring
    simp_rw [law, hprod_eq]
    rw [← Fintype.prod_sum g, ← Finset.mul_prod_erase univ _ (mem_univ k)]
    have hsum_k : ∑ ωk : (P k).Ω, g k ωk = ∑ ωk : (P k).Ω, (P k).law.w ωk * f ωk := by
      apply sum_congr rfl; intro ωk _; simp [g]
    have hsum_ne : ∀ j ∈ univ.erase k, ∑ ωj : (P j).Ω, g j ωj = 1 := fun j hj => by
      have : ∀ ωj, g j ωj = (P j).law.w ωj := fun ωj => by simp [g, (mem_erase.mp hj).1]
      simp_rw [this]; exact (P j).law.total
    rw [hsum_k, prod_eq_one hsum_ne, mul_one]

set_option maxHeartbeats 600000 in
/-- **Core Recursive Carving Theorem** (Appendix A, by strong induction on `st.C'.card`):
On any short-edge planar graph (`len ≤ 1 / λ`), for any valid `CarveState G`, there is a random
partition of `st.C'` of `G`-diameter `≤ 6 s = D_*` such that every closed `G`-ball `B_G(x, b) ⊆ st.C'`
(`0 ≤ b ≤ 1 / λ`) is cut with probability at most `(2 λ b exp(λ b)) * (40 - Φ(st, x)) / 5 + 90 b / s`. -/
theorem carve_recursive {G : SimpleGraph V} (hplan : IsPlanar G)
    {len : V → V → ℝ} (_hlen_pos : ∀ u v, G.Adj u v → 0 < len u v)
    (hlen_nn : ∀ u v, 0 ≤ len u v) (hlen_symm : ∀ u v, len u v = len v u)
    {s lam : ℝ} (hs : 0 < s) (hlam : lam = 80 / s)
    (hshort : ∀ u v, G.Adj u v → len u v ≤ 1 / lam) :
    ∀ n : ℕ, ∀ st : CarveState G, st.C'.card = n →
      ∃ P : RandomPartition st.C',
        (∀ ω (u v : st.C'), P.part ω u = P.part ω v → graphDist G len u.1 v.1 ≤ 6 * s) ∧
        (∀ (x : st.C') (b : ℝ), 0 ≤ b → b ≤ 1 / lam →
          (∀ y : V, G.Reachable x.1 y → graphDist G len x.1 y ≤ b → y ∈ st.C') →
          P.law.prob (fun ω => ∃ u v : st.C',
            G.Reachable x.1 u.1 ∧ graphDist G len x.1 u.1 ≤ b ∧
            G.Reachable x.1 v.1 ∧ graphDist G len x.1 v.1 ≤ b ∧
            P.part ω u ≠ P.part ω v) ≤
          (2 * lam * b * Real.exp (lam * b)) * ((40 - carvePot G len lam st x) / 5) + 90 * b / s) := by
  have hlam_pos : 0 < lam := by rw [hlam]; positivity
  have hZ_pos : 0 < 1 - Real.exp (-lam * s) := by
    have : Real.exp (-lam * s) < 1 := Real.exp_lt_one_iff.mpr (by nlinarith)
    linarith
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro st hcard
    let H := G.induce (st.C' : Set V)
    let lenH : st.C' → st.C' → ℝ := fun a b => len a.1 b.1
    have hlenH_nn : ∀ a b, 0 ≤ lenH a b := fun a b => hlen_nn a.1 b.1
    have hlenH_symm : ∀ a b, lenH a b = lenH b a := fun a b => hlen_symm a.1 b.1
    -- Pick root `r ∈ st.C'`, and for each neighbor `R ∈ st.Nbrs` pick an adjacent vertex `w_R ∈ st.C'` and a shortest path `p_R` in `H`!
    obtain ⟨rV, hrV⟩ := st.C'_ne
    let r : st.C' := ⟨rV, hrV⟩
    have hpick_path : ∀ R : { R : Finset V // R ∈ st.Nbrs },
        ∃ (w : st.C') (p : H.Walk r w),
          (∃ u ∈ R.1, G.Adj u w.1) ∧ walkLen lenH p = graphDist H lenH r w := by
      intro R
      obtain ⟨u, hu, w, hw, hadj⟩ := st.nbr_adj_C R.1 R.2
      obtain ⟨p, _, hp⟩ := exists_shortest_path H hlenH_nn (st.C'_conn.preconnected r ⟨w, hw⟩)
      exact ⟨⟨w, hw⟩, p, ⟨u, hu, hadj⟩, hp⟩
    let wOf (R : { R : Finset V // R ∈ st.Nbrs }) : st.C' := (hpick_path R).choose
    let pOf (R : { R : Finset V // R ∈ st.Nbrs }) : H.Walk r (wOf R) := (hpick_path R).choose_spec.choose
    have hpOf_adj (R : { R : Finset V // R ∈ st.Nbrs }) : ∃ u ∈ R.1, G.Adj u (wOf R).1 :=
      (hpick_path R).choose_spec.choose_spec.1
    have hpOf_len (R : { R : Finset V // R ∈ st.Nbrs }) : walkLen lenH (pOf R) = graphDist H lenH r (wOf R) :=
      (hpick_path R).choose_spec.choose_spec.2
    -- Skeleton `S' := {r} ∪ ⋃_{R ∈ st.Nbrs} (pOf R).support`
    let S' : Finset st.C' := insert r (univ.biUnion fun R : { R : Finset V // R ∈ st.Nbrs } => (pOf R).support.toFinset)
    have hr_S' : r ∈ S' := mem_insert_self _ _
    have hS'_ne : S'.Nonempty := ⟨r, hr_S'⟩
    -- Distance from any `v : st.C'` to `S'` in `H`:
    let dS (v : st.C') : ℝ := S'.inf' hS'_ne fun q => graphDist H lenH v q
    have hdS_nn : ∀ v : st.C', 0 ≤ dS v := fun v => by
      obtain ⟨q, _, hq⟩ := exists_mem_eq_inf' hS'_ne (fun q => graphDist H lenH v q)
      dsimp only [dS]; rw [hq]; exact graphDist_nonneg H hlenH_nn v q
    have hdS_zero : dS r = 0 :=
      le_antisymm ((inf'_le _ hr_S').trans_eq (graphDist_refl H hlenH_nn r)) (hdS_nn r)
    have hdS_lip : ∀ u v : st.C', dS u ≤ graphDist H lenH u v + dS v := fun u v => by
      obtain ⟨q, hqS, hq⟩ := exists_mem_eq_inf' hS'_ne (fun q => graphDist H lenH v q)
      have h1 : dS u ≤ graphDist H lenH u q := inf'_le _ hqS
      have htri := graphDist_tri H hlenH_nn (st.C'_conn.preconnected u v) (st.C'_conn.preconnected v q)
      linarith
    -- Build the `b`-independent exponential mesh on `[0, s]` with breakpoints `{ dS v | v : st.C' }`!
    let pts : Finset ℝ := univ.image dS
    let M := IntervalMesh.build 0 s hs pts
    -- Construct the net on `S'` ONCE (independent of `U`!): `{r} ∪ ⋃_{R ∈ Nbrs} net(pOf R)`!
    have hnet_each : ∀ R : { R : Finset V // R ∈ st.Nbrs },
        ∃ netR : Finset st.C',
          netR ⊆ (pOf R).support.toFinset ∧
          (∀ w ∈ (pOf R).support, ∃ q ∈ netR, graphDist H lenH w q ≤ s) ∧
          (∀ x : st.C', (netR.filter fun q => H.Reachable x q ∧ graphDist H lenH x q ≤ 4 * s).card ≤ 9) :=
      fun R => by convert geodesic_maximal_net hlenH_nn hlenH_symm hs (pOf R) (hpOf_len R)
    let netS : Finset st.C' :=
      insert r (univ.biUnion fun R : { R : Finset V // R ∈ st.Nbrs } => (hnet_each R).choose)
    have hnetS_sub : netS ⊆ S' := by
      intro q hq
      rcases mem_insert.mp hq with rfl | hq'
      · exact hr_S'
      · rcases mem_biUnion.mp hq' with ⟨R, _, hqR⟩
        exact mem_insert_of_mem (mem_biUnion.mpr ⟨R, mem_univ R, (hnet_each R).choose_spec.1 hqR⟩)
    have hnetS_cover : ∀ w ∈ S', ∃ q ∈ netS, graphDist H lenH w q ≤ s := by
      intro w hw
      rcases mem_insert.mp hw with rfl | hw'
      · exact ⟨r, mem_insert_self _ _, by rw [graphDist_refl H hlenH_nn]; exact hs.le⟩
      · rcases mem_biUnion.mp hw' with ⟨R, _, hwR⟩
        obtain ⟨q, hqR, hdq⟩ := (hnet_each R).choose_spec.2.1 w (List.mem_toFinset.mp hwR)
        exact ⟨q, mem_insert_of_mem (mem_biUnion.mpr ⟨R, mem_univ R, hqR⟩), hdq⟩
    have hnetS_pack : ∀ x : st.C',
        (netS.filter fun q => H.Reachable x q ∧ graphDist H lenH x q ≤ 4 * s).card ≤ 45 := by
      intro x
      have hsub : (netS.filter fun q => H.Reachable x q ∧ graphDist H lenH x q ≤ 4 * s) ⊆
          insert r (univ.biUnion fun R : { R : Finset V // R ∈ st.Nbrs } =>
            ((hnet_each R).choose).filter fun q => H.Reachable x q ∧ graphDist H lenH x q ≤ 4 * s) := by
        intro q hq
        rcases mem_filter.mp hq with ⟨hqN, hcond⟩
        rcases mem_insert.mp hqN with rfl | hq'
        · exact mem_insert_self _ _
        · rcases mem_biUnion.mp hq' with ⟨R, _, hqR⟩
          exact mem_insert_of_mem (mem_biUnion.mpr ⟨R, mem_univ R, mem_filter.mpr ⟨hqR, hcond⟩⟩)
      have hnbr3 := carveState_nbrs_le_three hplan st
      calc (netS.filter fun q => H.Reachable x q ∧ graphDist H lenH x q ≤ 4 * s).card
          ≤ (insert r (univ.biUnion fun R : { R : Finset V // R ∈ st.Nbrs } =>
              ((hnet_each R).choose).filter fun q => H.Reachable x q ∧ graphDist H lenH x q ≤ 4 * s)).card :=
            card_le_card hsub
        _ ≤ 1 + (univ.biUnion fun R : { R : Finset V // R ∈ st.Nbrs } =>
              ((hnet_each R).choose).filter fun q => H.Reachable x q ∧ graphDist H lenH x q ≤ 4 * s).card :=
            (card_insert_le _ _).trans (by omega)
        _ ≤ 1 + ∑ R : { R : Finset V // R ∈ st.Nbrs },
              (((hnet_each R).choose).filter fun q => H.Reachable x q ∧ graphDist H lenH x q ≤ 4 * s).card :=
            Nat.add_le_add_left card_biUnion_le 1
        _ ≤ 1 + ∑ _R : { R : Finset V // R ∈ st.Nbrs }, 9 :=
            Nat.add_le_add_left (sum_le_sum fun R _ => (hnet_each R).choose_spec.2.2 x) 1
        _ = 1 + 9 * st.Nbrs.card := by simp [mul_comm]
        _ ≤ 45 := by omega
    -- Now, for EACH mesh interval `i : Fin M.n`, define the carved region `Reg i` and build a conditional partition `Pcond i`!
    let Reg (i : Fin M.n) : Finset st.C' := univ.filter fun v : st.C' => dS v ≤ M.midPt i
    let RegV (i : Fin M.n) : Finset V := (Reg i).image Subtype.val
    have hr_Reg : ∀ i, r ∈ Reg i := fun i => mem_filter.mpr ⟨mem_univ _, by
      rw [hdS_zero]; exact (M.a_le_lo i).trans (M.lo_lt_midPt i).le⟩
    have hS'_Reg : ∀ i, S' ⊆ Reg i := fun i w hw => mem_filter.mpr ⟨mem_univ _, by
      have h0 : dS w = 0 := le_antisymm ((inf'_le _ hw).trans_eq (graphDist_refl H hlenH_nn w)) (hdS_nn w)
      rw [h0]; exact (M.a_le_lo i).trans (M.lo_lt_midPt i).le⟩
    -- `RegV i` is nonempty, connected in `G`, and adjacent to EVERY `R ∈ st.Nbrs`!
    have hRegV_conn : ∀ i : Fin M.n, (G.induce (RegV i : Set V)).Connected := by
      intro i
      have : Nonempty (RegV i : Set V) := ⟨⟨r.1, mem_image_of_mem Subtype.val (hr_Reg i)⟩⟩
      refine SimpleGraph.Connected.mk fun a b => ?_
      have hto_r : ∀ z : (RegV i : Set V), (G.induce (RegV i : Set V)).Reachable z ⟨r.1, mem_image_of_mem Subtype.val (hr_Reg i)⟩ := by
        intro z
        rcases mem_image.mp z.2 with ⟨v, hvReg, hvz⟩
        have hdv : dS v ≤ M.midPt i := (mem_filter.mp hvReg).2
        obtain ⟨q, hqS, hqv⟩ := exists_mem_eq_inf' hS'_ne (fun q => graphDist H lenH v q)
        obtain ⟨p, _, hp_len⟩ := exists_shortest_path H hlenH_nn (st.C'_conn.preconnected v q)
        -- Every vertex `w` on `p` has `dS w ≤ graphDist H lenH w q ≤ graphDist H lenH v q = dS v ≤ midPt i`!
        have hp_in : ∀ w ∈ p.support, w ∈ Reg i := by
          intro w hw
          have hsp := SimpleGraph.Walk.take_spec p hw
          have hsum : walkLen lenH (p.takeUntil w hw) + walkLen lenH (p.dropUntil w hw) = walkLen lenH p := by
            rw [← walkLen_append, hsp]
          have h1 := walkLen_nonneg hlenH_nn (p.takeUntil w hw)
          have h2 := graphDist_le_walkLen H hlenH_nn (p.dropUntil w hw)
          have hdw : dS w ≤ graphDist H lenH w q := inf'_le _ hqS
          exact mem_filter.mpr ⟨mem_univ _, by linarith⟩
        have hlift_p : ∀ {x₁ x₂ : st.C'} (wl : H.Walk x₁ x₂) (hwin : ∀ w ∈ wl.support, w ∈ Reg i),
            (G.induce (RegV i : Set V)).Reachable
              ⟨x₁.1, mem_image_of_mem Subtype.val (hwin x₁ (SimpleGraph.Walk.start_mem_support wl))⟩
              ⟨x₂.1, mem_image_of_mem Subtype.val (hwin x₂ (SimpleGraph.Walk.end_mem_support wl))⟩ := by
          intro x₁ x₂ wl
          induction wl with
          | nil => intro _; exact SimpleGraph.Reachable.refl _
          | @cons x₁ x₂ x₃ h12 rest ihw =>
            intro hwin
            have hx1 : x₁ ∈ Reg i := hwin x₁ (by simp)
            have hx2 : x₂ ∈ Reg i := hwin x₂ (by simp)
            have hstep : (G.induce (RegV i : Set V)).Adj
                ⟨x₁.1, mem_image_of_mem Subtype.val hx1⟩ ⟨x₂.1, mem_image_of_mem Subtype.val hx2⟩ := h12
            exact hstep.reachable.trans (ihw fun w hw => hwin w (List.mem_cons_of_mem _ hw))
        have hzq : (G.induce (RegV i : Set V)).Reachable z ⟨q.1, mem_image_of_mem Subtype.val (hS'_Reg i hqS)⟩ := by
          have hz_eq : z = ⟨v.1, mem_image_of_mem Subtype.val hvReg⟩ := Subtype.ext hvz.symm
          rw [hz_eq]
          exact hlift_p p hp_in
        -- And `q ∈ S'` reaches `r` along `pOf R` (all of whose vertices lie in `S' ⊆ Reg i`)!
        have hqr : (G.induce (RegV i : Set V)).Reachable ⟨q.1, mem_image_of_mem Subtype.val (hS'_Reg i hqS)⟩
            ⟨r.1, mem_image_of_mem Subtype.val (hr_Reg i)⟩ := by
          rcases mem_insert.mp hqS with rfl | hq'
          · exact SimpleGraph.Reachable.refl _
          · rcases mem_biUnion.mp hq' with ⟨R, _, hqR⟩
            have hqR' : q ∈ (pOf R).support := List.mem_toFinset.mp hqR
            let pref := ((pOf R).takeUntil q hqR').reverse
            have hpref_in : ∀ w ∈ pref.support, w ∈ Reg i := fun w hw => by
              have hw' : w ∈ (pOf R).support :=
                SimpleGraph.Walk.support_takeUntil_subset_support (pOf R) hqR'
                  (by rwa [SimpleGraph.Walk.support_reverse, List.mem_reverse] at hw)
              exact hS'_Reg i (mem_insert_of_mem (mem_biUnion.mpr ⟨R, mem_univ R, List.mem_toFinset.mpr hw'⟩))
            exact hlift_p pref hpref_in
        exact hzq.trans hqr
      exact (hto_r a).trans (hto_r b).symm
    have hRegV_adj_nbr : ∀ i : Fin M.n, ∀ R ∈ st.Nbrs, ∃ u ∈ RegV i, ∃ v ∈ R, G.Adj u v := by
      intro i R hR
      obtain ⟨u, huR, hadj⟩ := hpOf_adj ⟨R, hR⟩
      have hw_S' : wOf ⟨R, hR⟩ ∈ S' :=
        mem_insert_of_mem (mem_biUnion.mpr ⟨⟨R, hR⟩, mem_univ _, List.mem_toFinset.mpr (SimpleGraph.Walk.end_mem_support _)⟩)
      exact ⟨(wOf ⟨R, hR⟩).1, mem_image_of_mem Subtype.val (hS'_Reg i hw_S'), u, huR, hadj.symm⟩
    -- Helper: if every `y` in the closed `G`-ball `B_G(x, b)` belongs to a subset `A ⊆ V`,
    -- then `G.induce A` preserves `graphDist` from `x` to every `y ∈ B_G(x, b)`!
    have hball_induce_dist : ∀ (A : Finset V) (xV : V) (hxA : xV ∈ A) (b : ℝ),
        (∀ y : V, G.Reachable xV y → graphDist G len xV y ≤ b → y ∈ A) →
        ∀ (y : A), G.Reachable xV y.1 → graphDist G len xV y.1 ≤ b →
          (G.induce (A : Set V)).Reachable ⟨xV, hxA⟩ y ∧
          graphDist (G.induce (A : Set V)) (fun u v => len u.1 v.1) ⟨xV, hxA⟩ y = graphDist G len xV y.1 := by
      intro A xV hxA b hballA y hry hdy
      obtain ⟨w, _, hw⟩ := exists_shortest_path G hlen_nn hry
      have hwin : ∀ z ∈ w.support, z ∈ A := by
        intro z hz
        have hsp := SimpleGraph.Walk.take_spec w hz
        have hsum : walkLen len (w.takeUntil z hz) + walkLen len (w.dropUntil z hz) = walkLen len w := by
          rw [← walkLen_append, hsp]
        have h1 := graphDist_le_walkLen G hlen_nn (w.takeUntil z hz)
        have h2 := walkLen_nonneg hlen_nn (w.dropUntil z hz)
        exact hballA z ⟨w.takeUntil z hz⟩ (by linarith)
      have hlift_A : ∀ {u v : V} (p : G.Walk u v) (hu : u ∈ A) (hv : v ∈ A),
          (∀ z ∈ p.support, z ∈ A) →
          ∃ pA : (G.induce (A : Set V)).Walk ⟨u, hu⟩ ⟨v, hv⟩,
            walkLen (fun a b => len a.1 b.1) pA = walkLen len p := by
        intro u v p
        induction p with
        | nil => intro hu hv _; exact ⟨SimpleGraph.Walk.nil, rfl⟩
        | @cons u v z huv rest ihw =>
          intro hu hz hpin
          have hv : v ∈ A := hpin v (by simp)
          obtain ⟨pA, hpA⟩ := ihw hv hz fun t ht => hpin t (List.mem_cons_of_mem _ ht)
          exact ⟨SimpleGraph.Walk.cons (show (G.induce (A : Set V)).Adj ⟨u, hu⟩ ⟨v, hv⟩ from huv) pA,
            by simp only [walkLen, hpA]⟩
      obtain ⟨wA, hwA⟩ := hlift_A w hxA y.2 hwin
      refine ⟨⟨wA⟩, le_antisymm ((graphDist_le_walkLen _ (fun a b => hlen_nn a.1 b.1) wA).trans_eq (hwA.trans hw)) ?_⟩
      obtain ⟨pA, _, hpA⟩ := exists_shortest_path (G.induce (A : Set V)) (fun a b => hlen_nn a.1 b.1) ⟨wA⟩
      have hproj_G : ∀ {u v : A} (q : (G.induce (A : Set V)).Walk u v),
          ∃ qG : G.Walk u.1 v.1, walkLen len qG = walkLen (fun a b => len a.1 b.1) q := by
        intro u v q; induction q with
        | nil => exact ⟨SimpleGraph.Walk.nil, rfl⟩
        | @cons a b c hab _ ihq =>
          obtain ⟨qG, hqG⟩ := ihq; exact ⟨SimpleGraph.Walk.cons hab qG, by simp [walkLen, hqG]⟩
      obtain ⟨pG, hpG⟩ := hproj_G pA
      exact (graphDist_le_walkLen G hlen_nn pG).trans_eq (hpG.trans hpA)
    -- Build conditional partition `Pi i` and next potential `Φnext i` for EACH mesh interval `i : Fin M.n`!
    have hstep_i : ∀ i : Fin M.n,
        ∃ (Pi : RandomPartition st.C') (Φnext : st.C' → ℝ),
          (∀ ω (u v : st.C'), Pi.part ω u = Pi.part ω v → graphDist G len u.1 v.1 ≤ 6 * s) ∧
          (∀ x : st.C', Φnext x ≤ 40) ∧
          (∀ x : st.C', dS x ≤ M.midPt i → Φnext x = 40) ∧
          (∀ x : st.C', M.midPt i < dS x →
            Real.exp (-lam * (dS x - M.midPt i + 1 / lam)) +
            ∑ R ∈ st.Nbrs.attach,
              (if ∀ w : st.C', w ∈ (exists_shortest_path H hlenH_nn (st.C'_conn.preconnected x
                    (exists_nbrDist_witness (len := len) (st.nbr_adj_C R.1 R.2) x).choose)).choose.support → M.midPt i < dS w
               then Real.exp (-lam * nbrDist G len st.C' R.1 (st.nbr_adj_C R.1 R.2) x) else 0) ≤
            Φnext x) ∧
          (∀ (x : st.C') (b : ℝ), 0 ≤ b → b ≤ 1 / lam →
            (∀ y : V, G.Reachable x.1 y → graphDist G len x.1 y ≤ b → y ∈ st.C') →
            let Bfin : Finset st.C' := univ.filter fun y : st.C' => G.Reachable x.1 y.1 ∧ graphDist G len x.1 y.1 ≤ b
            Pi.law.prob (fun ω => ∃ u ∈ Bfin, ∃ v ∈ Bfin, Pi.part ω u ≠ Pi.part ω v) ≤
            bit ((∃ u ∈ Bfin, dS u ≤ M.midPt i) ∧ (∃ v ∈ Bfin, M.midPt i < dS v)) +
            (2 * lam * b * Real.exp (lam * b)) * ((40 - Φnext x) / 5) + 90 * b / s) := by
      intro i
      let RemV : Finset V := st.C' \ RegV i
      have hRem_iff : ∀ v : st.C', v.1 ∈ RemV ↔ M.midPt i < dS v := fun v => by
        simp only [RemV, RegV, Reg, mem_sdiff, mem_image, mem_filter, mem_univ, true_and, v.2,
          not_exists, not_and]
        constructor
        · intro h; by_contra hle; push Not at hle; exact h v hle rfl
        · intro hlt w hle hw; have : w = v := Subtype.ext hw; subst this; linarith
      let Hrem := G.induce (RemV : Set V)
      let Piece := Option (Quotient Hrem.reachableSetoid)
      let pieceFn : st.C' → Piece := fun v =>
        if h : v.1 ∈ RemV then some (Quotient.mk Hrem.reachableSetoid ⟨v.1, h⟩) else none
      -- 1. Build `P_none` on `{ v : st.C' // pieceFn v = none } ≃ Reg i` using `refine_region_partition`!
      have hcov_Reg : ∀ v ∈ Reg i, ∃ q ∈ netS, H.Reachable v q ∧ graphDist H lenH v q ≤ 2 * s := by
        intro v hv
        have hdv : dS v ≤ M.midPt i := (mem_filter.mp hv).2
        have hms : M.midPt i ≤ s := (M.midPt_lt_hi i).le.trans (M.hi_le_b i)
        obtain ⟨w, hwS, hvw⟩ := exists_mem_eq_inf' hS'_ne (fun q => graphDist H lenH v q)
        obtain ⟨q, hqN, hwq⟩ := hnetS_cover w hwS
        have htri := graphDist_tri H hlenH_nn (st.C'_conn.preconnected v w) (st.C'_conn.preconnected w q)
        exact ⟨q, hqN, st.C'_conn.preconnected v q, by linarith⟩
      obtain ⟨Preg, hPreg_diam, hPreg_cut⟩ :=
        refine_region_partition H lenH hlenH_nn hlenH_symm hs (Reg i) netS hcov_Reg
      -- 2. For each component `q : Quotient Hrem.reachableSetoid`, build `st_q : CarveState G` and apply IH!
      let Ck (q : Quotient Hrem.reachableSetoid) : Finset V :=
        RemV.attach.filter (fun z => Quotient.mk Hrem.reachableSetoid z = q) |>.image Subtype.val
      have hCk_mem : ∀ q (v : V), v ∈ Ck q ↔ ∃ hv : v ∈ RemV, Quotient.mk Hrem.reachableSetoid ⟨v, hv⟩ = q := by
        intro q v; simp only [Ck, mem_image, mem_filter]
        constructor
        · rintro ⟨⟨w, hw⟩, ⟨_, hq⟩, rfl⟩; exact ⟨hw, hq⟩
        · rintro ⟨hv, hq⟩; exact ⟨⟨v, hv⟩, ⟨mem_attach _ _, hq⟩, rfl⟩
      have hCk_sub_Rem : ∀ q, Ck q ⊆ RemV := fun q v hv => ((hCk_mem q v).mp hv).1
      have hCk_sub_C : ∀ q, Ck q ⊆ st.C' := fun q v hv => (mem_sdiff.mp (hCk_sub_Rem q hv)).1
      have hCk_lt : ∀ q, (Ck q).card < n := fun q => by
        rw [← hcard]
        apply Finset.card_lt_card
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨hCk_sub_C q, fun heq => ?_⟩
        have hr_in : r.1 ∈ Ck q := by rw [heq]; exact r.2
        have hr_rem : r.1 ∈ RemV := hCk_sub_Rem q hr_in
        exact (mem_sdiff.mp hr_rem).2 (mem_image_of_mem Subtype.val (hr_Reg i))
      have hCk_conn : ∀ q, (G.induce (Ck q : Set V)).Connected := by
        intro q
        obtain ⟨z₀, hz₀⟩ := Quotient.exists_rep q
        have hz₀_in : z₀.1 ∈ Ck q := (hCk_mem q z₀.1).mpr ⟨z₀.2, hz₀⟩
        have : Nonempty (Ck q : Set V) := ⟨⟨z₀.1, hz₀_in⟩⟩
        refine SimpleGraph.Connected.mk fun a b => ?_
        obtain ⟨haRem, haq⟩ := (hCk_mem q a.1).mp a.2
        obtain ⟨hbRem, hbq⟩ := (hCk_mem q b.1).mp b.2
        have hrab : Hrem.Reachable ⟨a.1, haRem⟩ ⟨b.1, hbRem⟩ := Quotient.exact (haq.trans hbq.symm)
        obtain ⟨wl⟩ := hrab
        have hlift : ∀ {u v : RemV} (p : Hrem.Walk u v) (huq : Quotient.mk Hrem.reachableSetoid u = q),
            (G.induce (Ck q : Set V)).Reachable
              ⟨u.1, (hCk_mem q u.1).mpr ⟨u.2, huq⟩⟩
              ⟨v.1, (hCk_mem q v.1).mpr ⟨v.2, (Quotient.sound (show Hrem.Reachable u v from ⟨p⟩)).symm.trans huq⟩⟩ := by
          intro u v p
          induction p with
          | nil => intro _; exact SimpleGraph.Reachable.refl _
          | @cons u v w huv rest ihw =>
            intro huq
            have hvq : Quotient.mk Hrem.reachableSetoid v = q :=
              (Quotient.sound huv.reachable).symm.trans huq
            have hstep : (G.induce (Ck q : Set V)).Adj
                ⟨u.1, (hCk_mem q u.1).mpr ⟨u.2, huq⟩⟩ ⟨v.1, (hCk_mem q v.1).mpr ⟨v.2, hvq⟩⟩ := huv
            exact hstep.reachable.trans (ihw hvq)
        exact hlift wl haq
      let stOf (q : Quotient Hrem.reachableSetoid) : CarveState G :=
        let oldN : Finset (Finset V) := st.Nbrs.filter fun R => ∃ u ∈ R, ∃ v ∈ Ck q, G.Adj u v
        let newN : Finset (Finset V) := if ∃ u ∈ RegV i, ∃ v ∈ Ck q, G.Adj u v then {RegV i} else ∅
        { C' := Ck q
          C'_ne := by
            obtain ⟨z₀, hz₀⟩ := Quotient.exists_rep q
            exact ⟨z₀.1, (hCk_mem q z₀.1).mpr ⟨z₀.2, hz₀⟩⟩
          C'_conn := hCk_conn q
          Nbrs := oldN ∪ newN
          nbr_ne := fun R hR => by
            rcases mem_union.mp hR with h1 | h2
            · exact st.nbr_ne R (mem_filter.mp h1).1
            · dsimp only [newN] at h2; split_ifs at h2 with hadj
              · rw [mem_singleton.mp h2]; exact ⟨r.1, mem_image_of_mem Subtype.val (hr_Reg i)⟩
              · exact (notMem_empty _ h2).elim
          nbr_conn := fun R hR => by
            rcases mem_union.mp hR with h1 | h2
            · exact st.nbr_conn R (mem_filter.mp h1).1
            · dsimp only [newN] at h2; split_ifs at h2 with hadj
              · rw [mem_singleton.mp h2]; exact hRegV_conn i
              · exact (notMem_empty _ h2).elim
          nbr_disj_C := fun R hR => by
            rcases mem_union.mp hR with h1 | h2
            · exact (st.nbr_disj_C R (mem_filter.mp h1).1).mono_right (hCk_sub_C q)
            · dsimp only [newN] at h2; split_ifs at h2 with hadj
              · rw [mem_singleton.mp h2]
                rw [Finset.disjoint_left]
                intro v hvReg hvCk
                exact (mem_sdiff.mp (hCk_sub_Rem q hvCk)).2 hvReg
              · exact (notMem_empty _ h2).elim
          nbr_adj_C := fun R hR => by
            rcases mem_union.mp hR with h1 | h2
            · exact (mem_filter.mp h1).2
            · dsimp only [newN] at h2; split_ifs at h2 with hadj
              · rw [mem_singleton.mp h2]; exact hadj
              · exact (notMem_empty _ h2).elim
          nbr_pw_disj := fun R₁ h1 R₂ h2 hne => by
            have hReg_sub_C : RegV i ⊆ st.C' := fun v hv => by
              rcases mem_image.mp hv with ⟨w, _, rfl⟩; exact w.2
            rcases mem_union.mp h1 with ha1 | hb1 <;> rcases mem_union.mp h2 with ha2 | hb2
            · exact st.nbr_pw_disj R₁ (mem_filter.mp ha1).1 R₂ (mem_filter.mp ha2).1 hne
            · dsimp only [newN] at hb2; split_ifs at hb2 with hadj
              · rw [mem_singleton.mp hb2]
                exact (st.nbr_disj_C R₁ (mem_filter.mp ha1).1).mono_right hReg_sub_C
              · exact (notMem_empty _ hb2).elim
            · dsimp only [newN] at hb1; split_ifs at hb1 with hadj
              · rw [mem_singleton.mp hb1]
                exact ((st.nbr_disj_C R₂ (mem_filter.mp ha2).1).mono_right hReg_sub_C).symm
              · exact (notMem_empty _ hb1).elim
            · dsimp only [newN] at hb1 hb2; split_ifs at hb1 hb2 with hadj
              · exact (hne ((mem_singleton.mp hb1).trans (mem_singleton.mp hb2).symm)).elim
              · exact (notMem_empty _ hb2).elim
          nbr_pw_adj := fun R₁ h1 R₂ h2 hne => by
            rcases mem_union.mp h1 with ha1 | hb1 <;> rcases mem_union.mp h2 with ha2 | hb2
            · exact st.nbr_pw_adj R₁ (mem_filter.mp ha1).1 R₂ (mem_filter.mp ha2).1 hne
            · dsimp only [newN] at hb2; split_ifs at hb2 with hadj
              · rw [mem_singleton.mp hb2]
                obtain ⟨u, hu, v, hv, h⟩ := hRegV_adj_nbr i R₁ (mem_filter.mp ha1).1
                exact ⟨v, hv, u, hu, h.symm⟩
              · exact (notMem_empty _ hb2).elim
            · dsimp only [newN] at hb1; split_ifs at hb1 with hadj
              · rw [mem_singleton.mp hb1]
                exact hRegV_adj_nbr i R₂ (mem_filter.mp ha2).1
              · exact (notMem_empty _ hb1).elim
            · dsimp only [newN] at hb1 hb2; split_ifs at hb1 hb2 with hadj
              · exact (hne ((mem_singleton.mp hb1).trans (mem_singleton.mp hb2).symm)).elim
              · exact (notMem_empty _ hb2).elim }
      have hIH_q : ∀ q, ∃ Pq : RandomPartition (stOf q).C',
          (∀ ω (u v : (stOf q).C'), Pq.part ω u = Pq.part ω v → graphDist G len u.1 v.1 ≤ 6 * s) ∧
          (∀ (x : (stOf q).C') (b : ℝ), 0 ≤ b → b ≤ 1 / lam →
            (∀ y : V, G.Reachable x.1 y → graphDist G len x.1 y ≤ b → y ∈ (stOf q).C') →
            Pq.law.prob (fun ω => ∃ u v : (stOf q).C',
              G.Reachable x.1 u.1 ∧ graphDist G len x.1 u.1 ≤ b ∧
              G.Reachable x.1 v.1 ∧ graphDist G len x.1 v.1 ≤ b ∧
              Pq.part ω u ≠ Pq.part ω v) ≤
            (2 * lam * b * Real.exp (lam * b)) * ((40 - carvePot G len lam (stOf q) x) / 5) + 90 * b / s) :=
        fun q => ih (Ck q).card (hCk_lt q) (stOf q) rfl
      -- Assemble the indexed family `Ppiece : ∀ k : Piece, RandomPartition { v : st.C' // pieceFn v = k }`!
      let mapNone : { v : st.C' // pieceFn v = none } → Reg i := fun ⟨v, hv⟩ =>
        ⟨v, mem_filter.mpr ⟨mem_univ _, by
          by_contra hgt; push Not at hgt
          have hvRem : v.1 ∈ RemV := (hRem_iff v).mpr hgt
          simp [pieceFn, hvRem] at hv⟩⟩
      let mapSome (q : Quotient Hrem.reachableSetoid) : { v : st.C' // pieceFn v = some q } → (stOf q).C' :=
        fun ⟨v, hv⟩ => ⟨v.1, by
          by_cases hvRem : v.1 ∈ RemV
          · simp only [pieceFn, hvRem, dite_true] at hv
            exact (hCk_mem q v.1).mpr ⟨hvRem, Option.some.inj hv⟩
          · simp [pieceFn, hvRem] at hv⟩
      let Ppiece : ∀ k : Piece, RandomPartition { v : st.C' // pieceFn v = k }
        | none => Preg.comap mapNone
        | some q => (hIH_q q).choose.comap (mapSome q)
      obtain ⟨Pi, hPi_diam, hPi_prob⟩ := combine_disjoint_partitions pieceFn Ppiece
      let Φnext : st.C' → ℝ := fun x =>
        if h : x.1 ∈ RemV then
          let q := Quotient.mk Hrem.reachableSetoid ⟨x.1, h⟩
          carvePot G len lam (stOf q) ⟨x.1, (hCk_mem q x.1).mpr ⟨h, rfl⟩⟩
        else 40
      refine ⟨Pi, Φnext, ?_, ?_, ?_, ?_, ?_⟩
      · -- Diameter `≤ 6 s`:
        intro ω u v heq
        obtain ⟨hp, ωk, hk⟩ := hPi_diam ω u v heq
        have haux_none : ∀ (pu : Piece) (hpu : pu = none) (ω' : (Ppiece pu).Ω)
            (hu : pieceFn u = pu) (hv : pieceFn v = pu),
            (Ppiece pu).part ω' ⟨u, hu⟩ = (Ppiece pu).part ω' ⟨v, hv⟩ →
            ∃ ωr : Preg.Ω, Preg.part ωr (mapNone ⟨u, hu.trans hpu⟩) =
              Preg.part ωr (mapNone ⟨v, hv.trans hpu⟩) := by
          intro pu hpu; subst hpu; exact fun ω' _ _ h => ⟨ω', h⟩
        have haux_some : ∀ (q : Quotient Hrem.reachableSetoid) (pu : Piece) (hpu : pu = some q)
            (ω' : (Ppiece pu).Ω) (hu : pieceFn u = pu) (hv : pieceFn v = pu),
            (Ppiece pu).part ω' ⟨u, hu⟩ = (Ppiece pu).part ω' ⟨v, hv⟩ →
            ∃ ωr : (hIH_q q).choose.Ω, (hIH_q q).choose.part ωr (mapSome q ⟨u, hu.trans hpu⟩) =
              (hIH_q q).choose.part ωr (mapSome q ⟨v, hv.trans hpu⟩) := by
          intro q pu hpu; subst hpu; exact fun ω' _ _ h => ⟨ω', h⟩
        cases hpu : pieceFn u with
        | none =>
          obtain ⟨ωr, h1⟩ := haux_none (pieceFn u) hpu ωk rfl hp.symm hk
          have hdH : graphDist H lenH u v ≤ 6 * s := hPreg_diam ωr _ _ h1
          -- `graphDist G len u.1 v.1 ≤ graphDist H lenH u v`:
          obtain ⟨pH, _, hpH⟩ := exists_shortest_path H hlenH_nn (st.C'_conn.preconnected u v)
          have hproj : ∀ {a b : st.C'} (wl : H.Walk a b), ∃ wlG : G.Walk a.1 b.1, walkLen len wlG = walkLen lenH wl := by
            intro a b wl; induction wl with
            | nil => exact ⟨SimpleGraph.Walk.nil, rfl⟩
            | @cons a b c hab _ ihw =>
              obtain ⟨wlG, hwlG⟩ := ihw; exact ⟨SimpleGraph.Walk.cons hab wlG, by simp [walkLen, lenH, hwlG]⟩
          obtain ⟨pG, hpG⟩ := hproj pH
          exact ((graphDist_le_walkLen G hlen_nn pG).trans_eq (hpG.trans hpH)).trans hdH
        | some q =>
          obtain ⟨ωr, h1⟩ := haux_some q (pieceFn u) hpu ωk rfl hp.symm hk
          exact (hIH_q q).choose_spec.1 ωr _ _ h1
      · -- `Φnext x ≤ 40`:
        intro x; dsimp only [Φnext]; split_ifs with h
        · exact (carvePot_le_three hplan hlen_nn hlam_pos _ _).trans (by norm_num)
        · exact le_rfl
      · -- `dS x ≤ M.midPt i → Φnext x = 40`:
        intro x hx
        have hnot : x.1 ∉ RemV := fun h => by linarith [(hRem_iff x).mp h]
        simp [Φnext, hnot]
      · -- Drift lower bound when `M.midPt i < dS x`:
        intro x hx
        have hxRem : x.1 ∈ RemV := (hRem_iff x).mpr hx
        let q := Quotient.mk Hrem.reachableSetoid ⟨x.1, hxRem⟩
        let xq : (stOf q).C' := ⟨x.1, (hCk_mem q x.1).mpr ⟨hxRem, rfl⟩⟩
        have hΦeq : Φnext x = carvePot G len lam (stOf q) xq := by simp [Φnext, hxRem, q, xq]
        rw [hΦeq]
        -- (a) New neighbor `RegV i`: follow shortest path in `H` from `x` to `S'` until entering `Reg i`!
        obtain ⟨s0, hs0S, hxs0⟩ := exists_mem_eq_inf' hS'_ne (fun y => graphDist H lenH x y)
        obtain ⟨pS, _, hpS_len⟩ := exists_shortest_path H hlenH_nn (st.C'_conn.preconnected x s0)
        -- Find the first edge along `pS` transitioning from `∉ Reg i` to `∈ Reg i`!
        have hex_cross : ∀ {a b : st.C'} (wl : H.Walk a b),
            a ∉ Reg i → b ∈ Reg i →
            ∃ (u v : st.C') (hu : u ∈ wl.support) (huv : H.Adj u v),
              v ∈ Reg i ∧ (∀ w ∈ (wl.takeUntil u hu).support, w ∉ Reg i) := by
          intro a b wl
          induction wl with
          | nil => intro ha hb; exact (ha hb).elim
          | @cons a b c hab rest ihw =>
            intro ha hc
            by_cases hb : b ∈ Reg i
            · exact ⟨a, b, SimpleGraph.Walk.start_mem_support _, hab, hb, fun w hw => by
                have htu : (SimpleGraph.Walk.cons hab rest).takeUntil a (SimpleGraph.Walk.start_mem_support _) =
                    SimpleGraph.Walk.nil := by simp [SimpleGraph.Walk.takeUntil]
                rw [htu, SimpleGraph.Walk.support_nil, List.mem_singleton] at hw
                rwa [hw]⟩
            · obtain ⟨u, v, hu, huv, hv, hpre⟩ := ihw hb hc
              by_cases hua : u = a
              · exact ⟨a, v, SimpleGraph.Walk.start_mem_support _, hua ▸ huv, hv, fun w hw => by
                  have htu : (SimpleGraph.Walk.cons hab rest).takeUntil a (SimpleGraph.Walk.start_mem_support _) =
                      SimpleGraph.Walk.nil := by simp [SimpleGraph.Walk.takeUntil]
                  rw [htu, SimpleGraph.Walk.support_nil, List.mem_singleton] at hw
                  rwa [hw]⟩
              · refine ⟨u, v, List.mem_cons_of_mem _ hu, huv, hv, fun w hw => ?_⟩
                have htu : (SimpleGraph.Walk.cons hab rest).takeUntil u (List.mem_cons_of_mem _ hu) =
                    SimpleGraph.Walk.cons hab (rest.takeUntil u hu) := by
                  simp [SimpleGraph.Walk.takeUntil, Ne.symm hua]
                rw [htu, SimpleGraph.Walk.support_cons] at hw
                rcases List.mem_cons.mp hw with rfl | hw'
                · exact ha
                · exact hpre w hw'
        have hx_notReg : x ∉ Reg i := fun h => by linarith [(mem_filter.mp h).2]
        obtain ⟨u, v, hu_supp, huv, hvReg, hpre_notReg⟩ := hex_cross pS hx_notReg (hS'_Reg i hs0S)
        have hlift_Ck : ∀ {a b : st.C'} (wl : H.Walk a b),
            (∀ w ∈ wl.support, w ∉ Reg i) →
            ∀ (haCk : a.1 ∈ Ck q),
              ∃ (hbCk : b.1 ∈ Ck q) (wlC : (G.induce (Ck q : Set V)).Walk ⟨a.1, haCk⟩ ⟨b.1, hbCk⟩),
                walkLen (fun y z => len y.1 z.1) wlC = walkLen lenH wl := by
          intro a b wl
          induction wl with
          | nil => intro _ haCk; exact ⟨haCk, SimpleGraph.Walk.nil, rfl⟩
          | @cons a b c hab rest ihw =>
            intro hno haCk
            have hb_notReg : b ∉ Reg i := hno b (by simp)
            have hbRem : b.1 ∈ RemV := (hRem_iff b).mpr (by
              by_contra hle; push Not at hle; exact hb_notReg (mem_filter.mpr ⟨mem_univ _, hle⟩))
            obtain ⟨haRem, haq⟩ := (hCk_mem q a.1).mp haCk
            have hbCk : b.1 ∈ Ck q := (hCk_mem q b.1).mpr ⟨hbRem,
              (Quotient.sound (SimpleGraph.Adj.reachable (show Hrem.Adj ⟨a.1, haRem⟩ ⟨b.1, hbRem⟩ from hab))).symm.trans haq⟩
            obtain ⟨hcCk, wlC, hlenC⟩ := ihw (fun w hw => hno w (List.mem_cons_of_mem _ hw)) hbCk
            exact ⟨hcCk, SimpleGraph.Walk.cons (show (G.induce (Ck q : Set V)).Adj ⟨a.1, haCk⟩ ⟨b.1, hbCk⟩ from hab) wlC,
              by simp only [walkLen, lenH]; rw [hlenC]⟩
        obtain ⟨huCk, wlXu, hlenXu⟩ := hlift_Ck (pS.takeUntil u hu_supp) hpre_notReg xq.2
        have hReg_adj_Ck : ∃ a ∈ RegV i, ∃ b ∈ Ck q, G.Adj a b :=
          ⟨v.1, mem_image_of_mem Subtype.val hvReg, u.1, huCk, huv.symm⟩
        have hReg_in_Nbrs : RegV i ∈ (stOf q).Nbrs :=
          mem_union_right _ (by simp [hReg_adj_Ck])
        have hReg_not_old : RegV i ∉ st.Nbrs := fun hIn =>
          Finset.disjoint_left.mp (st.nbr_disj_C (RegV i) hIn)
            (mem_image_of_mem Subtype.val (hr_Reg i)) r.2
        -- Bound `nbrDist(Ck q, RegV i, xq) ≤ dS x - M.midPt i + 1 / lam`!
        have hnd_Reg : nbrDist G len (stOf q).C' (RegV i) ((stOf q).nbr_adj_C (RegV i) hReg_in_Nbrs) xq ≤
            dS x - M.midPt i + 1 / lam := by
          have h1 := nbrDist_le (len := len) ((stOf q).nbr_adj_C (RegV i) hReg_in_Nbrs) xq
            (w := ⟨u.1, huCk⟩) (y := ⟨v.1, mem_image_of_mem Subtype.val hvReg⟩) huv
          have h2 : graphDist (G.induce ((stOf q).C' : Set V)) (fun a b => len a.1 b.1) xq ⟨u.1, huCk⟩ ≤
              walkLen lenH (pS.takeUntil u hu_supp) :=
            (graphDist_le_walkLen _ (fun a b => hlen_nn a.1 b.1) wlXu).trans_eq hlenXu
          have hsp := SimpleGraph.Walk.take_spec pS hu_supp
          have hsum : walkLen lenH (pS.takeUntil u hu_supp) + walkLen lenH (pS.dropUntil u hu_supp) = walkLen lenH pS := by
            rw [← walkLen_append, hsp]
          have hdrop : dS u ≤ walkLen lenH (pS.dropUntil u hu_supp) :=
            (inf'_le _ hs0S).trans (graphDist_le_walkLen H hlenH_nn (pS.dropUntil u hu_supp))
          have hu_gt : M.midPt i < dS u := by
            have hu_not : u ∉ Reg i := hpre_notReg u (SimpleGraph.Walk.end_mem_support _)
            by_contra hle; push Not at hle; exact hu_not (mem_filter.mpr ⟨mem_univ _, hle⟩)
          have hlen_uv : len u.1 v.1 ≤ 1 / lam := hshort u.1 v.1 huv
          linarith
        -- (b) Retained old neighbors `R ∈ st.Nbrs` whose witness path avoids `Reg i`:
        let Keep := st.Nbrs.attach.filter fun R =>
          ∀ w : st.C', w ∈ (exists_shortest_path H hlenH_nn (st.C'_conn.preconnected x
            (exists_nbrDist_witness (len := len) (st.nbr_adj_C R.1 R.2) x).choose)).choose.support → M.midPt i < dS w
        have hKeep_mem : ∀ R ∈ Keep, R.1 ∈ (stOf q).Nbrs := by
          intro R hRK
          let wR := (exists_nbrDist_witness (len := len) (st.nbr_adj_C R.1 R.2) x).choose
          let yR := (exists_nbrDist_witness (len := len) (st.nbr_adj_C R.1 R.2) x).choose_spec.choose
          have hwyR := (exists_nbrDist_witness (len := len) (st.nbr_adj_C R.1 R.2) x).choose_spec.choose_spec.1
          let pR := (exists_shortest_path H hlenH_nn (st.C'_conn.preconnected x wR)).choose
          have hnoR : ∀ w ∈ pR.support, w ∉ Reg i := fun w hw hIn => by
            linarith [(mem_filter.mp hIn).2, (mem_filter.mp hRK).2 w hw]
          obtain ⟨hwCk, _, _⟩ := hlift_Ck pR hnoR xq.2
          exact mem_union_left _ (mem_filter.mpr ⟨R.2, yR.1, yR.2, wR.1, hwCk, hwyR.symm⟩)
        have hKeep_le : ∀ (R) (hRK : R ∈ Keep),
            nbrDist G len (stOf q).C' R.1 ((stOf q).nbr_adj_C R.1 (hKeep_mem R hRK)) xq ≤
            nbrDist G len st.C' R.1 (st.nbr_adj_C R.1 R.2) x := by
          intro R hRK
          let wR := (exists_nbrDist_witness (len := len) (st.nbr_adj_C R.1 R.2) x).choose
          let yR := (exists_nbrDist_witness (len := len) (st.nbr_adj_C R.1 R.2) x).choose_spec.choose
          have hwyR := (exists_nbrDist_witness (len := len) (st.nbr_adj_C R.1 R.2) x).choose_spec.choose_spec.1
          have hnd_eq := (exists_nbrDist_witness (len := len) (st.nbr_adj_C R.1 R.2) x).choose_spec.choose_spec.2
          let pR := (exists_shortest_path H hlenH_nn (st.C'_conn.preconnected x wR)).choose
          have hpR_len := (exists_shortest_path H hlenH_nn (st.C'_conn.preconnected x wR)).choose_spec.2
          have hnoR : ∀ w ∈ pR.support, w ∉ Reg i := fun w hw hIn => by
            linarith [(mem_filter.mp hIn).2, (mem_filter.mp hRK).2 w hw]
          obtain ⟨hwCk, wlR, hlenR⟩ := hlift_Ck pR hnoR xq.2
          have h1 := nbrDist_le (len := len) ((stOf q).nbr_adj_C R.1 (hKeep_mem R hRK)) xq (w := ⟨wR.1, hwCk⟩) (y := yR) hwyR
          have h2 : graphDist (G.induce ((stOf q).C' : Set V)) (fun a b => len a.1 b.1) xq ⟨wR.1, hwCk⟩ ≤
              graphDist (G.induce (st.C' : Set V)) (fun a b => len a.1 b.1) x wR :=
            (graphDist_le_walkLen _ (fun a b => hlen_nn a.1 b.1) wlR).trans_eq (hlenR.trans hpR_len)
          linarith only [h1, h2, hnd_eq]
        -- Sum over `insert ⟨RegV i, hReg_in_Nbrs⟩ (Keep mapped into (stOf q).Nbrs.attach)`!
        let fKeep : { R : Finset V // R ∈ st.Nbrs } → { R : Finset V // R ∈ (stOf q).Nbrs } := fun R =>
          if h : R ∈ Keep then ⟨R.1, hKeep_mem R h⟩ else ⟨RegV i, hReg_in_Nbrs⟩
        let SubN : Finset { R : Finset V // R ∈ (stOf q).Nbrs } :=
          insert ⟨RegV i, hReg_in_Nbrs⟩ (Keep.image fKeep)
        have hnot_in_img : (⟨RegV i, hReg_in_Nbrs⟩ : { R : Finset V // R ∈ (stOf q).Nbrs }) ∉ Keep.image fKeep := by
          intro h; rcases mem_image.mp h with ⟨R, hRK, hEq⟩
          simp only [fKeep, hRK, dite_true, Subtype.mk.injEq] at hEq
          exact hReg_not_old (hEq ▸ R.2)
        have hinj_fKeep : Set.InjOn fKeep (Keep : Set _) := fun R₁ h1 R₂ h2 hEq => by
          rw [Finset.mem_coe] at h1 h2
          simp only [fKeep, h1, h2, dite_true, Subtype.mk.injEq] at hEq
          exact Subtype.ext hEq
        unfold carvePot
        calc Real.exp (-lam * (dS x - M.midPt i + 1 / lam)) +
            ∑ R ∈ st.Nbrs.attach,
              (if ∀ w : st.C', w ∈ (exists_shortest_path H hlenH_nn (st.C'_conn.preconnected x
                    (exists_nbrDist_witness (len := len) (st.nbr_adj_C R.1 R.2) x).choose)).choose.support → M.midPt i < dS w
               then Real.exp (-lam * nbrDist G len st.C' R.1 (st.nbr_adj_C R.1 R.2) x) else 0)
            = Real.exp (-lam * (dS x - M.midPt i + 1 / lam)) +
              ∑ R ∈ Keep, Real.exp (-lam * nbrDist G len st.C' R.1 (st.nbr_adj_C R.1 R.2) x) := by
                rw [Finset.sum_filter]
          _ ≤ Real.exp (-lam * nbrDist G len (stOf q).C' (RegV i) ((stOf q).nbr_adj_C (RegV i) hReg_in_Nbrs) xq) +
              ∑ R ∈ Keep.image fKeep, Real.exp (-lam * nbrDist G len (stOf q).C' R.1 ((stOf q).nbr_adj_C R.1 R.2) xq) := by
                apply add_le_add (Real.exp_le_exp.mpr (by nlinarith))
                rw [Finset.sum_image hinj_fKeep]
                apply sum_le_sum; intro R hRK
                simp only [fKeep, hRK, dite_true]
                exact Real.exp_le_exp.mpr (by have := hKeep_le R hRK; nlinarith)
          _ = ∑ R ∈ SubN, Real.exp (-lam * nbrDist G len (stOf q).C' R.1 ((stOf q).nbr_adj_C R.1 R.2) xq) := by
                rw [sum_insert hnot_in_img]
          _ ≤ ∑ R ∈ (stOf q).Nbrs.attach, Real.exp (-lam * nbrDist G len (stOf q).C' R.1 ((stOf q).nbr_adj_C R.1 R.2) xq) :=
                Finset.sum_le_sum_of_subset_of_nonneg (subset_univ SubN) fun _ _ _ => (Real.exp_pos _).le
      · -- Conditional cut probability of `Bfin` under `Pi`:
        intro x b hb0 hblam hballC Bfin
        have h40_nn : 0 ≤ (40 - Φnext x) / 5 := by
          have : Φnext x ≤ 40 := by
            dsimp only [Φnext]; split_ifs with h
            · exact (carvePot_le_three hplan hlen_nn hlam_pos _ _).trans (by norm_num)
            · exact le_rfl
          linarith
        have hcoef_nn : 0 ≤ (2 * lam * b * Real.exp (lam * b)) * ((40 - Φnext x) / 5) := by positivity
        have h90_nn : 0 ≤ 90 * b / s := by positivity
        by_cases hsplit : (∃ u ∈ Bfin, dS u ≤ M.midPt i) ∧ (∃ v ∈ Bfin, M.midPt i < dS v)
        · -- Case C: `Bfin` is split by `Reg i`, so `bit hsplit = 1 ≥ Pi.prob`!
          have hbit1 : bit ((∃ u ∈ Bfin, dS u ≤ M.midPt i) ∧ (∃ v ∈ Bfin, M.midPt i < dS v)) = 1 := by
            unfold bit; split_ifs; rfl
          rw [hbit1]
          linarith [Pi.law.prob_le_one (fun ω => ∃ u ∈ Bfin, ∃ v ∈ Bfin, Pi.part ω u ≠ Pi.part ω v)]
        · have hbit0 : bit ((∃ u ∈ Bfin, dS u ≤ M.midPt i) ∧ (∃ v ∈ Bfin, M.midPt i < dS v)) = 0 := by
            unfold bit; split_ifs; rfl
          rw [hbit0, zero_add]
          have hx_inB : x ∈ Bfin := mem_filter.mpr ⟨mem_univ _, SimpleGraph.Reachable.refl _,
            by rw [graphDist_refl G hlen_nn]; exact hb0⟩
          by_cases hx_in : dS x ≤ M.midPt i
          · -- Case A: ALL of `Bfin` lies in `Reg i` (`pieceFn y = none`)!
            have hall_Reg : ∀ y ∈ Bfin, dS y ≤ M.midPt i := fun y hy => by
              by_contra hgt; push Not at hgt; exact hsplit ⟨⟨x, hx_inB, hx_in⟩, ⟨y, hy, hgt⟩⟩
            have hall_none : ∀ y ∈ Bfin, pieceFn y = none := fun y hy => by
              have hnot : y.1 ∉ RemV := fun h => by linarith [hall_Reg y hy, (hRem_iff y).mp h]
              simp [pieceFn, hnot]
            let Bsub : Finset { v : st.C' // pieceFn v = none } :=
              Bfin.attach.image fun y => ⟨y.1, hall_none y.1 y.2⟩
            have hprob_eq : Pi.law.prob (fun ω => ∃ u ∈ Bfin, ∃ v ∈ Bfin, Pi.part ω u ≠ Pi.part ω v) =
                (Ppiece none).law.prob (fun ωk => ∃ u ∈ Bsub, ∃ v ∈ Bsub, (Ppiece none).part ωk u ≠ (Ppiece none).part ωk v) := by
              rw [← hPi_prob none Bsub]
              unfold Law.prob Law.avg; apply sum_congr rfl; intro ω _
              congr 1; apply congrArg bit; apply propext
              constructor
              · rintro ⟨u, hu, v, hv, hne⟩
                exact ⟨⟨u, hall_none u hu⟩, mem_image.mpr ⟨⟨u, hu⟩, mem_attach _ _, rfl⟩,
                  ⟨v, hall_none v hv⟩, mem_image.mpr ⟨⟨v, hv⟩, mem_attach _ _, rfl⟩, hne⟩
              · rintro ⟨u', hu', v', hv', hne⟩
                rcases mem_image.mp hu' with ⟨⟨u, hu⟩, _, rfl⟩
                rcases mem_image.mp hv' with ⟨⟨v, hv⟩, _, rfl⟩
                exact ⟨u, hu, v, hv, hne⟩
            rw [hprob_eq]
            let Breg : Finset (Reg i) := Bsub.image mapNone
            have hBreg_bound : ∀ y ∈ Breg, H.Reachable x y.1 ∧ graphDist H lenH x y.1 ≤ b := by
              intro y hy
              rcases mem_image.mp hy with ⟨z, hz, rfl⟩
              rcases mem_image.mp hz with ⟨⟨u, hu⟩, _, hzEq⟩
              have hu_cond := (mem_filter.mp hu).2
              have hdist := hball_induce_dist st.C' x.1 x.2 b hballC u hu_cond.1 hu_cond.2
              have hval : (mapNone z).1 = u := by
                have := congrArg Subtype.val hzEq; simpa [mapNone] using this.symm
              rw [hval]
              exact ⟨hdist.1, hdist.2.le.trans hu_cond.2⟩
            have h1lam : 1 / lam = s / 80 := by rw [hlam, one_div_div]
            have hbs : b ≤ s := by linarith
            have hcut := hPreg_cut x b hb0 hbs Breg hBreg_bound
            have hpack : ((netS.filter fun q => H.Reachable x q ∧ graphDist H lenH x q ≤ 4 * s).card : ℝ) ≤ 45 := by
              exact_mod_cast hnetS_pack x
            have hprob_reg : (Ppiece none).law.prob (fun ωk => ∃ u ∈ Bsub, ∃ v ∈ Bsub, (Ppiece none).part ωk u ≠ (Ppiece none).part ωk v) =
                Preg.law.prob (fun ωk => ∃ u ∈ Breg, ∃ v ∈ Breg, Preg.part ωk u ≠ Preg.part ωk v) := by
              unfold Law.prob Law.avg; apply sum_congr rfl; intro ωk _
              congr 1; apply congrArg bit; apply propext
              simp only [Breg, mem_image, Ppiece, RandomPartition.comap]
              constructor
              · rintro ⟨u, hu, v, hv, hne⟩; exact ⟨mapNone u, ⟨u, hu, rfl⟩, mapNone v, ⟨v, hv, rfl⟩, hne⟩
              · rintro ⟨_, ⟨u, hu, rfl⟩, _, ⟨v, hv, rfl⟩, hne⟩; exact ⟨u, hu, v, hv, hne⟩
            rw [hprob_reg]
            have h90 : 2 * ((netS.filter fun q => H.Reachable x q ∧ graphDist H lenH x q ≤ 4 * s).card : ℝ) * b / s ≤ 90 * b / s := by
              apply div_le_div_of_nonneg_right _ hs.le; nlinarith
            have hcut90 : Preg.law.prob (fun ωk => ∃ u ∈ Breg, ∃ v ∈ Breg, Preg.part ωk u ≠ Preg.part ωk v) ≤ 90 * b / s :=
              hcut.trans (by convert h90)
            linarith
          · -- Case B: ALL of `Bfin` avoids `Reg i`, hence lies inside `Ck q` (`pieceFn y = some q`)!
            push Not at hx_in
            have hall_out : ∀ y ∈ Bfin, M.midPt i < dS y := fun y hy => by
              by_contra hle; push Not at hle; exact hsplit ⟨⟨y, hy, hle⟩, ⟨x, hx_inB, hx_in⟩⟩
            have hxRem : x.1 ∈ RemV := (hRem_iff x).mpr hx_in
            let q := Quotient.mk Hrem.reachableSetoid ⟨x.1, hxRem⟩
            have hball_Rem : ∀ y : V, G.Reachable x.1 y → graphDist G len x.1 y ≤ b → y ∈ RemV := by
              intro y hry hdy
              have hyC : y ∈ st.C' := hballC y hry hdy
              have hyB : ⟨y, hyC⟩ ∈ Bfin := mem_filter.mpr ⟨mem_univ _, hry, hdy⟩
              exact (hRem_iff ⟨y, hyC⟩).mpr (hall_out ⟨y, hyC⟩ hyB)
            have hball_Ck : ∀ y : V, G.Reachable x.1 y → graphDist G len x.1 y ≤ b → y ∈ (stOf q).C' := by
              intro y hry hdy
              have hyRem := hball_Rem y hry hdy
              have hreachRem := (hball_induce_dist RemV x.1 hxRem b hball_Rem ⟨y, hyRem⟩ hry hdy).1
              exact (hCk_mem q y).mpr ⟨hyRem, (Quotient.sound hreachRem).symm⟩
            have hall_some : ∀ y ∈ Bfin, pieceFn y = some q := fun y hy => by
              have hy_cond := (mem_filter.mp hy).2
              have hyRem := hball_Rem y.1 hy_cond.1 hy_cond.2
              have hreachRem := (hball_induce_dist RemV x.1 hxRem b hball_Rem ⟨y.1, hyRem⟩ hy_cond.1 hy_cond.2).1
              simp only [pieceFn, hyRem, dite_true, q]
              exact congrArg some (Quotient.sound hreachRem).symm
            let Bsub : Finset { v : st.C' // pieceFn v = some q } :=
              Bfin.attach.image fun y => ⟨y.1, hall_some y.1 y.2⟩
            have hprob_eq : Pi.law.prob (fun ω => ∃ u ∈ Bfin, ∃ v ∈ Bfin, Pi.part ω u ≠ Pi.part ω v) =
                (Ppiece (some q)).law.prob (fun ωk => ∃ u ∈ Bsub, ∃ v ∈ Bsub, (Ppiece (some q)).part ωk u ≠ (Ppiece (some q)).part ωk v) := by
              rw [← hPi_prob (some q) Bsub]
              unfold Law.prob Law.avg; apply sum_congr rfl; intro ω _
              congr 1; apply congrArg bit; apply propext
              constructor
              · rintro ⟨u, hu, v, hv, hne⟩
                exact ⟨⟨u, hall_some u hu⟩, mem_image.mpr ⟨⟨u, hu⟩, mem_attach _ _, rfl⟩,
                  ⟨v, hall_some v hv⟩, mem_image.mpr ⟨⟨v, hv⟩, mem_attach _ _, rfl⟩, hne⟩
              · rintro ⟨u', hu', v', hv', hne⟩
                rcases mem_image.mp hu' with ⟨⟨u, hu⟩, _, rfl⟩
                rcases mem_image.mp hv' with ⟨⟨v, hv⟩, _, rfl⟩
                exact ⟨u, hu, v, hv, hne⟩
            rw [hprob_eq]
            have hIH_cut := (hIH_q q).choose_spec.2 ⟨x.1, (hCk_mem q x.1).mpr ⟨hxRem, rfl⟩⟩ b hb0 hblam hball_Ck
            have hΦeq : Φnext x = carvePot G len lam (stOf q) ⟨x.1, (hCk_mem q x.1).mpr ⟨hxRem, rfl⟩⟩ := by
              simp [Φnext, hxRem, q]
            rw [hΦeq]
            refine le_trans ?_ hIH_cut
            apply (hIH_q q).choose.law.prob_mono
            rintro ωk ⟨u, hu, v, hv, hne⟩
            rcases mem_image.mp hu with ⟨⟨u₀, hu₀⟩, _, rfl⟩
            rcases mem_image.mp hv with ⟨⟨v₀, hv₀⟩, _, rfl⟩
            have hu_c := (mem_filter.mp hu₀).2
            have hv_c := (mem_filter.mp hv₀).2
            exact ⟨mapSome q ⟨u₀, hall_some u₀ hu₀⟩, mapSome q ⟨v₀, hall_some v₀ hv₀⟩,
              hu_c.1, hu_c.2, hv_c.1, hv_c.2, hne⟩
    -- Combine the family `{ Pi i | i : Fin M.n }` with outer law `M.expLaw hs lam hlam_pos`!
    let PiOf (i : Fin M.n) : RandomPartition st.C' := (hstep_i i).choose
    let ΦnextOf (i : Fin M.n) : st.C' → ℝ := (hstep_i i).choose_spec.choose
    let Ωtot := Σ i : Fin M.n, (PiOf i).Ω
    let lawTot : Law Ωtot :=
      { w := fun p => (M.expLaw hs lam hlam_pos).w p.1 * (PiOf p.1).law.w p.2
        pos := fun p => mul_nonneg ((M.expLaw hs lam hlam_pos).pos p.1) ((PiOf p.1).law.pos p.2)
        total := by
          rw [Fintype.sum_sigma]
          have hin : ∀ i : Fin M.n, ∑ ω : (PiOf i).Ω, (M.expLaw hs lam hlam_pos).w i * (PiOf i).law.w ω =
              (M.expLaw hs lam hlam_pos).w i := fun i => by rw [← mul_sum, (PiOf i).law.total, mul_one]
          simp_rw [hin]; exact (M.expLaw hs lam hlam_pos).total }
    let Ptot : RandomPartition st.C' :=
      { Ω := Ωtot
        fintypeΩ := inferInstance
        law := lawTot
        part := fun p v => (PiOf p.1).part p.2 v }
    refine ⟨Ptot, fun ⟨i, ω⟩ u v heq => (hstep_i i).choose_spec.choose_spec.1 ω u v heq, ?_⟩
    -- Prove the inductive cut-probability inequality via the exact drift cancellation!
    intro x b hb0 hblam hballC
    let h : ℝ := dS x
    have hh0 : 0 ≤ h := hdS_nn x
    have hh_pts : h ∈ pts := mem_image_of_mem dS (mem_univ x)
    -- Step A: Potential drift `5 * exp(-lam * h) / Z ≤ E[Φnext i x] - carvePot G len lam st x`!
    have hdrift : 5 * (Real.exp (-lam * h) / (1 - Real.exp (-lam * s))) ≤
        (M.expLaw hs lam hlam_pos).avg (fun i => ΦnextOf i x) - carvePot G len lam st x := by
      -- For each `R ∈ st.Nbrs.attach`, let `mR = min_{w ∈ pR.support} dS w ∈ pts`!
      let pR (R : { R : Finset V // R ∈ st.Nbrs }) :=
        (exists_shortest_path H hlenH_nn (st.C'_conn.preconnected x
          (exists_nbrDist_witness (len := len) (st.nbr_adj_C R.1 R.2) x).choose)).choose
      have hpR_ne (R : { R : Finset V // R ∈ st.Nbrs }) : (pR R).support.toFinset.Nonempty :=
        ⟨x, List.mem_toFinset.mpr (SimpleGraph.Walk.start_mem_support _)⟩
      let mR (R : { R : Finset V // R ∈ st.Nbrs }) : ℝ :=
        (pR R).support.toFinset.inf' (hpR_ne R) dS
      have hmR_pts (R : { R : Finset V // R ∈ st.Nbrs }) : mR R ∈ pts := by
        obtain ⟨w, _, hw⟩ := exists_mem_eq_inf' (hpR_ne R) dS
        dsimp only [mR]; rw [hw]; exact mem_image_of_mem dS (mem_univ w)
      have hmR_nn (R : { R : Finset V // R ∈ st.Nbrs }) : 0 ≤ mR R := by
        obtain ⟨w, _, hw⟩ := exists_mem_eq_inf' (hpR_ne R) dS
        dsimp only [mR]; rw [hw]; exact hdS_nn w
      have hmR_add_ge (R : { R : Finset V // R ∈ st.Nbrs }) :
          h ≤ nbrDist G len st.C' R.1 (st.nbr_adj_C R.1 R.2) x + mR R := by
        obtain ⟨w, hw_fin, hw_eq⟩ := exists_mem_eq_inf' (hpR_ne R) dS
        have hw : w ∈ (pR R).support := List.mem_toFinset.mp hw_fin
        have hsp := SimpleGraph.Walk.take_spec (pR R) hw
        have hsum : walkLen lenH ((pR R).takeUntil w hw) + walkLen lenH ((pR R).dropUntil w hw) = walkLen lenH (pR R) := by
          rw [← walkLen_append, hsp]
        have h1 := graphDist_le_walkLen H hlenH_nn ((pR R).takeUntil w hw)
        have h2 := walkLen_nonneg hlenH_nn ((pR R).dropUntil w hw)
        have hpR_len : walkLen lenH (pR R) =
            graphDist (G.induce (st.C' : Set V)) (fun a b => len a.1 b.1) x
              (exists_nbrDist_witness (len := len) (st.nbr_adj_C R.1 R.2) x).choose :=
          (exists_shortest_path H hlenH_nn (st.C'_conn.preconnected x
            (exists_nbrDist_witness (len := len) (st.nbr_adj_C R.1 R.2) x).choose)).choose_spec.2
        have hnd_eq := (exists_nbrDist_witness (len := len) (st.nbr_adj_C R.1 R.2) x).choose_spec.choose_spec.2
        have hwy_nn := hlen_nn (exists_nbrDist_witness (len := len) (st.nbr_adj_C R.1 R.2) x).choose.1
          (exists_nbrDist_witness (len := len) (st.nbr_adj_C R.1 R.2) x).choose_spec.choose.1
        have hlip := hdS_lip x w
        dsimp only [mR, h]; rw [hw_eq]; linarith
      -- Pointwise lower bound on `ΦnextOf i x - carvePot G len lam st x`!
      have hpw : ∀ i : Fin M.n,
          40 * bit (h ≤ M.midPt i) +
          (if M.midPt i < h then Real.exp (-lam * (h - M.midPt i + 1 / lam)) else 0) -
          ∑ R ∈ st.Nbrs.attach,
            Real.exp (-lam * nbrDist G len st.C' R.1 (st.nbr_adj_C R.1 R.2) x) * bit (mR R ≤ M.midPt i) ≤
          ΦnextOf i x - carvePot G len lam st x := by
        intro i
        by_cases hi : h ≤ M.midPt i
        · have hΦ40 : ΦnextOf i x = 40 := (hstep_i i).choose_spec.choose_spec.2.2.1 x hi
          have hbit1 : bit (h ≤ M.midPt i) = 1 := by unfold bit; simp only [hi, ite_true]
          have hnotlt : ¬ (M.midPt i < h) := not_lt.mpr hi
          have hmR_le : ∀ R : { R : Finset V // R ∈ st.Nbrs }, mR R ≤ M.midPt i := fun R =>
            (inf'_le _ (List.mem_toFinset.mpr (SimpleGraph.Walk.start_mem_support _))).trans hi
          rw [hΦ40, hbit1, mul_one]; simp only [hnotlt, ite_false, add_zero]
          have hsum_eq : ∑ R ∈ st.Nbrs.attach,
              Real.exp (-lam * nbrDist G len st.C' R.1 (st.nbr_adj_C R.1 R.2) x) * bit (mR R ≤ M.midPt i) =
              carvePot G len lam st x := by
            unfold carvePot; apply sum_congr rfl; intro R _
            simp only [bit, hmR_le R, ite_true, mul_one]
          rw [hsum_eq]
        · push Not at hi
          have hbit0 : bit (h ≤ M.midPt i) = 0 := by unfold bit; simp only [not_le.mpr hi, ite_false]
          rw [hbit0, mul_zero, zero_add]; simp only [hi, ite_true]
          have hstep_ge := (hstep_i i).choose_spec.choose_spec.2.2.2.1 x hi
          have hloss : carvePot G len lam st x -
              ∑ R ∈ st.Nbrs.attach,
                (if ∀ w : st.C', w ∈ (pR R).support → M.midPt i < dS w
                 then Real.exp (-lam * nbrDist G len st.C' R.1 (st.nbr_adj_C R.1 R.2) x) else 0) ≤
              ∑ R ∈ st.Nbrs.attach,
                Real.exp (-lam * nbrDist G len st.C' R.1 (st.nbr_adj_C R.1 R.2) x) * bit (mR R ≤ M.midPt i) := by
            unfold carvePot; rw [← sum_sub_distrib]
            apply sum_le_sum; intro R _
            split_ifs with hall
            · rw [sub_self]
              exact mul_nonneg (Real.exp_pos _).le (bit_nonneg _)
            · rw [sub_zero]
              push Not at hall
              obtain ⟨w, hw, hwle⟩ := hall
              have hmle : mR R ≤ M.midPt i := (inf'_le _ (List.mem_toFinset.mpr hw)).trans hwle
              have hb1 : bit (mR R ≤ M.midPt i) = 1 := by unfold bit; split_ifs; rfl
              rw [hb1, mul_one]
          linarith
      have havg_pw := (M.expLaw hs lam hlam_pos).mono hpw
      rw [Law.sub, Law.sub, Law.const, Law.add, Law.mul, Law.sums] at havg_pw
      have hterm1 : (M.expLaw hs lam hlam_pos).avg (fun i => bit (h ≤ M.midPt i)) =
          Real.exp (-lam * h) / (1 - Real.exp (-lam * s)) * max (1 - Real.exp (-lam * (s - h))) 0 := by
        change (M.expLaw hs lam hlam_pos).prob (fun i => h ≤ M.midPt i) = _
        rw [expLaw_prob_ge M hs hlam_pos hh0 hh_pts]
        have hfac : Real.exp (-lam * h) - Real.exp (-lam * s) =
            Real.exp (-lam * h) * (1 - Real.exp (-lam * (s - h))) := by
          have : Real.exp (-lam * h) * Real.exp (-lam * (s - h)) = Real.exp (-lam * s) := by
            rw [← Real.exp_add]; congr 1; ring
          linarith
        have hmax_eq : max (Real.exp (-lam * h) * (1 - Real.exp (-lam * (s - h)))) 0 =
            Real.exp (-lam * h) * max (1 - Real.exp (-lam * (s - h))) 0 := by
          rw [mul_max_of_nonneg _ _ (Real.exp_pos (-lam * h)).le, mul_zero]
        rw [hfac, hmax_eq]; ring
      have hterm2 := expLaw_new_neighbor_avg_ge M hs hlam_pos hh0 hh_pts
      have hterm3 : ∑ R ∈ st.Nbrs.attach, (M.expLaw hs lam hlam_pos).avg (fun i =>
            Real.exp (-lam * nbrDist G len st.C' R.1 (st.nbr_adj_C R.1 R.2) x) * bit (mR R ≤ M.midPt i)) ≤
          5 * (Real.exp (-lam * h) / (1 - Real.exp (-lam * s))) := by
        have hcard3 : (st.Nbrs.card : ℝ) ≤ 5 := by
          have := carveState_nbrs_le_three hplan st
          have : st.Nbrs.card ≤ 5 := by omega
          exact_mod_cast this
        calc ∑ R ∈ st.Nbrs.attach, (M.expLaw hs lam hlam_pos).avg (fun i =>
              Real.exp (-lam * nbrDist G len st.C' R.1 (st.nbr_adj_C R.1 R.2) x) * bit (mR R ≤ M.midPt i))
            = ∑ R ∈ st.Nbrs.attach, Real.exp (-lam * nbrDist G len st.C' R.1 (st.nbr_adj_C R.1 R.2) x) *
                (M.expLaw hs lam hlam_pos).prob (fun i => mR R ≤ M.midPt i) := by
              apply sum_congr rfl; intro R _; rw [Law.mul]; rfl
          _ ≤ ∑ R ∈ st.Nbrs.attach, Real.exp (-lam * nbrDist G len st.C' R.1 (st.nbr_adj_C R.1 R.2) x) *
                (Real.exp (-lam * mR R) / (1 - Real.exp (-lam * s))) := by
              apply sum_le_sum; intro R _
              exact mul_le_mul_of_nonneg_left (expLaw_prob_ge_le M hs hlam_pos (hmR_nn R) (hmR_pts R)) (Real.exp_pos _).le
          _ ≤ ∑ _R ∈ st.Nbrs.attach, (Real.exp (-lam * h) / (1 - Real.exp (-lam * s))) := by
              apply sum_le_sum; intro R _
              rw [mul_div_assoc', ← Real.exp_add]
              apply div_le_div_of_nonneg_right _ hZ_pos.le
              apply Real.exp_le_exp.mpr
              have := hmR_add_ge R; nlinarith
          _ = (st.Nbrs.card : ℝ) * (Real.exp (-lam * h) / (1 - Real.exp (-lam * s))) := by
              simp [nsmul_eq_mul]
          _ ≤ 5 * (Real.exp (-lam * h) / (1 - Real.exp (-lam * s))) := by
              have : 0 ≤ Real.exp (-lam * h) / (1 - Real.exp (-lam * s)) := by positivity
              nlinarith
      have hparen := planar_drift_paren_ge_five hs hlam hh0
      have hcoef_pos : 0 ≤ Real.exp (-lam * h) / (1 - Real.exp (-lam * s)) := by positivity
      rw [hterm1] at havg_pw
      nlinarith
    -- Step B: Partial first-touch probability bound!
    let Bfin : Finset st.C' := univ.filter fun y : st.C' => G.Reachable x.1 y.1 ∧ graphDist G len x.1 y.1 ≤ b
    have hBne : Bfin.Nonempty := ⟨x, mem_filter.mpr ⟨mem_univ _, SimpleGraph.Reachable.refl _,
      by rw [graphDist_refl G hlen_nn]; exact hb0⟩⟩
    obtain ⟨uMin, huMinB, huMin⟩ := Finset.exists_min_image Bfin dS hBne
    obtain ⟨vMax, hvMaxB, hvMax⟩ := Finset.exists_max_image Bfin dS hBne
    have huMin_pts : dS uMin ∈ pts := mem_image_of_mem dS (mem_univ uMin)
    have hvMax_pts : dS vMax ∈ pts := mem_image_of_mem dS (mem_univ vMax)
    have htouch_prob : (M.expLaw hs lam hlam_pos).prob (fun i =>
          (∃ u ∈ Bfin, dS u ≤ M.midPt i) ∧ (∃ v ∈ Bfin, M.midPt i < dS v)) ≤
        (2 * lam * b * Real.exp (lam * b)) * (Real.exp (-lam * h) / (1 - Real.exp (-lam * s))) := by
      have hsub : ∀ i : Fin M.n,
          ((∃ u ∈ Bfin, dS u ≤ M.midPt i) ∧ (∃ v ∈ Bfin, M.midPt i < dS v)) →
          (dS uMin ≤ M.midPt i ∧ M.midPt i < dS vMax) := by
        rintro i ⟨⟨u, hu, hdu⟩, ⟨v, hv, hdv⟩⟩
        exact ⟨(huMin u hu).trans hdu, lt_of_lt_of_le hdv (hvMax v hv)⟩
      have hmin_ge : h - b ≤ dS uMin := by
        have huc := (mem_filter.mp huMinB).2
        have hd : graphDist H lenH x uMin = graphDist G len x.1 uMin.1 :=
          (hball_induce_dist st.C' x.1 x.2 b hballC uMin huc.1 huc.2).2
        have hlip := hdS_lip x uMin
        dsimp only [h]; linarith
      have hmax_le : dS vMax ≤ h + b := by
        have hvc := (mem_filter.mp hvMaxB).2
        have hd : graphDist H lenH x vMax = graphDist G len x.1 vMax.1 :=
          (hball_induce_dist st.C' x.1 x.2 b hballC vMax hvc.1 hvc.2).2
        have hlip := hdS_lip vMax x
        rw [graphDist_symm H hlenH_symm vMax x] at hlip
        dsimp only [h]; linarith
      calc (M.expLaw hs lam hlam_pos).prob (fun i =>
            (∃ u ∈ Bfin, dS u ≤ M.midPt i) ∧ (∃ v ∈ Bfin, M.midPt i < dS v))
          ≤ (M.expLaw hs lam hlam_pos).prob (fun i => dS uMin ≤ M.midPt i ∧ M.midPt i < dS vMax) :=
            (M.expLaw hs lam hlam_pos).prob_mono hsub
        _ ≤ lam * (dS vMax - dS uMin) * Real.exp (-lam * dS uMin) / (1 - Real.exp (-lam * s)) :=
            expLaw_prob_halfOpen_le M hs hlam_pos (hdS_nn uMin) (huMin vMax hvMaxB) huMin_pts hvMax_pts
        _ ≤ (2 * lam * b * Real.exp (lam * b)) * (Real.exp (-lam * h) / (1 - Real.exp (-lam * s))) := by
            have hexp_le : Real.exp (-lam * dS uMin) ≤ Real.exp (lam * b) * Real.exp (-lam * h) := by
              rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by nlinarith)
            have hdiff_le : dS vMax - dS uMin ≤ 2 * b := by linarith
            have hmul : lam * (dS vMax - dS uMin) * Real.exp (-lam * dS uMin) ≤
                (2 * lam * b * Real.exp (lam * b)) * Real.exp (-lam * h) := by
              have h1 : lam * (dS vMax - dS uMin) ≤ 2 * lam * b := by nlinarith
              have h2 : 0 ≤ lam * (dS vMax - dS uMin) := by
                have := huMin vMax hvMaxB; nlinarith
              have h3 : 0 ≤ Real.exp (-lam * dS uMin) := (Real.exp_pos _).le
              nlinarith
            rw [← mul_div_assoc]
            exact div_le_div_of_nonneg_right hmul hZ_pos.le
    -- Step C: Average conditional cut bound over `i ~ M.expLaw` and cancel `exp(-lam * h) / Z`!
    have hprob_tot : Ptot.law.prob (fun ω => ∃ u v : st.C',
          G.Reachable x.1 u.1 ∧ graphDist G len x.1 u.1 ≤ b ∧
          G.Reachable x.1 v.1 ∧ graphDist G len x.1 v.1 ≤ b ∧
          Ptot.part ω u ≠ Ptot.part ω v) =
        (M.expLaw hs lam hlam_pos).avg (fun i =>
          (PiOf i).law.prob (fun ω => ∃ u ∈ Bfin, ∃ v ∈ Bfin, (PiOf i).part ω u ≠ (PiOf i).part ω v)) := by
      unfold Law.prob Law.avg
      change ∑ p : Ωtot, lawTot.w p * bit _ = _
      rw [Fintype.sum_sigma]
      apply sum_congr rfl; intro i _
      dsimp only [lawTot, Ptot]
      rw [mul_sum]
      apply sum_congr rfl; intro ω _
      rw [mul_assoc]; congr 2; unfold bit; congr 1
      simp only [Bfin, mem_filter, mem_univ, true_and]
      apply propext; constructor
      · rintro ⟨u, v, h1, h2, h3, h4, h5⟩; exact ⟨u, ⟨h1, h2⟩, v, ⟨h3, h4⟩, h5⟩
      · rintro ⟨u, ⟨h1, h2⟩, v, ⟨h3, h4⟩, h5⟩; exact ⟨u, v, h1, h2, h3, h4, h5⟩
    rw [hprob_tot]
    have hstep_avg : (M.expLaw hs lam hlam_pos).avg (fun i =>
          (PiOf i).law.prob (fun ω => ∃ u ∈ Bfin, ∃ v ∈ Bfin, (PiOf i).part ω u ≠ (PiOf i).part ω v)) ≤
        (M.expLaw hs lam hlam_pos).prob (fun i =>
          (∃ u ∈ Bfin, dS u ≤ M.midPt i) ∧ (∃ v ∈ Bfin, M.midPt i < dS v)) +
        (2 * lam * b * Real.exp (lam * b)) * ((40 - (M.expLaw hs lam hlam_pos).avg (fun i => ΦnextOf i x)) / 5) +
        90 * b / s := by
      have h1 := (M.expLaw hs lam hlam_pos).mono (fun i => (hstep_i i).choose_spec.choose_spec.2.2.2.2 x b hb0 hblam hballC)
      rw [Law.add, Law.add, Law.const, Law.mul, Law.div, Law.sub, Law.const] at h1
      exact h1
    have hcancel : 0 ≤ 2 * lam * b * Real.exp (lam * b) := by positivity
    have hfin_alg : ∀ (p_tot p_touch EΦ Φ0 Zterm c k90 : ℝ),
        0 ≤ c → 5 * Zterm ≤ EΦ - Φ0 → p_touch ≤ c * Zterm →
        p_tot ≤ p_touch + c * ((40 - EΦ) / 5) + k90 →
        p_tot ≤ c * ((40 - Φ0) / 5) + k90 := by
      intro p_tot p_touch EΦ Φ0 Zterm c k90 hc h1 h2 h3
      have h4 : c * Zterm ≤ c * ((EΦ - Φ0) / 5) :=
        mul_le_mul_of_nonneg_left (by linarith only [h1]) hc
      linarith only [h2, h3, h4]
    exact hfin_alg _ _ _ _ _ _ _ hcancel hdrift htouch_prob hstep_avg

end RecursiveCarving

/-! #### Part 6: Lemma A.1 (`lem:planar`, β = 24000) -/

/-- **Lemma A.1 (`lem:planar`)**: For any finite connected planar graph `G` with positive
symmetric edge lengths `len` and any `D_* > 0`, there is a finite random partition `P` of `V`
into parts of `graphDist G len`-diameter at most `D_*` such that every closed ball of radius
`b ≥ 0` is cut with probability at most `24000 * b / D_*`. -/
theorem lem_planar {V : Type} [Fintype V] (G : SimpleGraph V) (hconn : G.Connected)
    (hplan : IsPlanar G) (len : V → V → ℝ)
    (hlen_pos : ∀ u v, G.Adj u v → 0 < len u v)
    (hlen_nonneg : ∀ u v, 0 ≤ len u v)
    (hlen_symm : ∀ u v, len u v = len v u)
    {Dstar : ℝ} (hD : 0 < Dstar) :
    ∃ P : RandomPartition V,
      (∀ ω u v, P.part ω u = P.part ω v → graphDist G len u v ≤ Dstar) ∧
      (∀ (x : V) (b : ℝ), 0 ≤ b →
        P.law.prob (fun ω => ∃ u v : V,
          graphDist G len x u ≤ b ∧ graphDist G len x v ≤ b ∧ P.part ω u ≠ P.part ω v) ≤
        24000 * b / Dstar) := by
  let s : ℝ := Dstar / 6
  have hs : 0 < s := by dsimp only [s]; positivity
  let lam : ℝ := 80 / s
  have hlam : lam = 80 / s := rfl
  have hlam_pos : 0 < lam := by dsimp only [lam]; positivity
  -- Step 1: Subdivide `G` so all edges have length `≤ 1 / lam`!
  obtain ⟨V', hFV', G', len', ι, hG'_conn, hG'_plan, hlen'_short, hlen'_nn, hlen'_symm, hdist_eq⟩ :=
    subdivide_to_short (show 0 < 1 / lam by positivity) _ G hconn hplan len hlen_pos hlen_nonneg hlen_symm rfl
  -- Step 2: Apply `carve_recursive` to `(G', len')` starting from `(C' = univ, Nbrs = ∅)`!
  have hV'_ne : (univ : Finset V').Nonempty := ⟨hG'_conn.nonempty.some, mem_univ _⟩
  have hG'_ind_conn : (G'.induce ((univ : Finset V') : Set V')).Connected := by
    have : Nonempty ((univ : Finset V') : Set V') := ⟨⟨hG'_conn.nonempty.some, mem_univ _⟩⟩
    refine SimpleGraph.Connected.mk fun a b => ?_
    obtain ⟨w⟩ := hG'_conn.preconnected a.1 b.1
    have hlift : ∀ {u v : V'} (p : G'.Walk u v),
        (G'.induce ((univ : Finset V') : Set V')).Reachable ⟨u, mem_univ _⟩ ⟨v, mem_univ _⟩ := by
      intro u v p; induction p with
      | nil => exact SimpleGraph.Reachable.refl _
      | @cons u v z huv _ ih =>
        have hstep : (G'.induce ((univ : Finset V') : Set V')).Adj ⟨u, mem_univ _⟩ ⟨v, mem_univ _⟩ := huv
        exact hstep.reachable.trans ih
    exact hlift w
  let st0 : CarveState G' :=
    { C' := univ
      C'_ne := hV'_ne
      C'_conn := hG'_ind_conn
      Nbrs := ∅
      nbr_ne := fun _ h => (notMem_empty _ h).elim
      nbr_conn := fun _ h => (notMem_empty _ h).elim
      nbr_disj_C := fun _ h => (notMem_empty _ h).elim
      nbr_adj_C := fun _ h => (notMem_empty _ h).elim
      nbr_pw_disj := fun _ h => (notMem_empty _ h).elim
      nbr_pw_adj := fun _ h => (notMem_empty _ h).elim }
  obtain ⟨P', hP'_diam, hP'_cut⟩ :=
    carve_recursive hG'_plan (fun u v h => (hlen'_short u v h).1) hlen'_nn hlen'_symm hs hlam
      (fun u v h => (hlen'_short u v h).2) _ st0 rfl
  -- Step 3: Pull `P'` back to `V` via `fun v => ⟨ι v, mem_univ _⟩`!
  let P : RandomPartition V := P'.comap (fun v => ⟨ι v, mem_univ _⟩)
  refine ⟨P, ?_, ?_⟩
  · intro ω u v heq
    rw [← hdist_eq u v]
    have := hP'_diam ω ⟨ι u, mem_univ _⟩ ⟨ι v, mem_univ _⟩ heq
    have h6s : 6 * s = Dstar := by dsimp only [s]; ring
    linarith
  · intro x b hb0
    by_cases hsmall : b ≤ 1 / lam
    · have hpot0 : carvePot G' len' lam st0 ⟨ι x, mem_univ _⟩ = 0 := by simp [carvePot, st0]
      have h1 := hP'_cut ⟨ι x, mem_univ _⟩ b hb0 hsmall (fun y _ _ => mem_univ y)
      rw [hpot0, sub_zero] at h1
      have hprob_le : P.law.prob (fun ω => ∃ u v : V,
            graphDist G len x u ≤ b ∧ graphDist G len x v ≤ b ∧ P.part ω u ≠ P.part ω v) ≤
          P'.law.prob (fun ω => ∃ u v : st0.C',
            G'.Reachable (ι x) u.1 ∧ graphDist G' len' (ι x) u.1 ≤ b ∧
            G'.Reachable (ι x) v.1 ∧ graphDist G' len' (ι x) v.1 ≤ b ∧
            P'.part ω u ≠ P'.part ω v) := by
        apply P'.law.prob_mono
        rintro ω ⟨u, v, hu, hv, hne⟩
        exact ⟨⟨ι u, mem_univ _⟩, ⟨ι v, mem_univ _⟩, hG'_conn.preconnected _ _, (hdist_eq x u).le.trans hu,
          hG'_conn.preconnected _ _, (hdist_eq x v).le.trans hv, hne⟩
      have hexp3 : Real.exp (lam * b) ≤ 3 := by
        have hlb : lam * b ≤ 1 := by
          have := mul_le_mul_of_nonneg_left hsmall hlam_pos.le
          rwa [mul_one_div_cancel hlam_pos.ne'] at this
        exact (Real.exp_le_exp.mpr hlb).trans exp_one_lt_three.le
      have hbound : (2 * lam * b * Real.exp (lam * b)) * (40 / 5) + 90 * b / s ≤ 24000 * b / Dstar := by
        have hnum : (2 * lam * b * Real.exp (lam * b)) * (40 / 5) + 90 * b / s ≤
            (2 * lam * b * 3) * 8 + 90 * b / s := by
          have hnn : 0 ≤ 2 * lam * b := by positivity
          nlinarith
        have hsimp : (2 * lam * b * 3) * 8 + 90 * b / s = 23580 * b / Dstar := by
          dsimp only [lam, s]; field_simp [hD.ne']; ring
        have h24 : 23580 * b / Dstar ≤ 24000 * b / Dstar := by
          apply div_le_div_of_nonneg_right _ hD.le; linarith
        linarith
      exact hprob_le.trans (h1.trans hbound)
    · -- `b > 1 / lam`: `24000 * b / Dstar = 50 * lam * b > 50 ≥ 1 ≥ prob`!
      push Not at hsmall
      have hge1 : 1 ≤ 24000 * b / Dstar := by
        have h1 : 1 < lam * b := by
          have := mul_lt_mul_of_pos_left hsmall hlam_pos
          rwa [mul_one_div_cancel hlam_pos.ne'] at this
        have heq : 24000 * b / Dstar = 50 * (lam * b) := by
          dsimp only [lam, s]; field_simp [hD.ne']; ring
        linarith
      exact (P.law.prob_le_one _).trans hge1

end ZeroExt
