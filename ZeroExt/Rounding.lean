module
public import ZeroExt.LP
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Algebra.Order.Floor.Ring

@[expose] public section
noncomputable section
namespace ZeroExt
open Finset
open scoped Classical

/-! ### Section 2: Combining bands (`lem:band`), local choice (`lem:choice`), and general bound (`eq:general`) -/

section HeightAndBands

/-- Height `h(v) = min_{t ∈ T} δ(v, ι t)` of a point relative to the terminals. -/
def height {V T : Type} [Fintype T] [Nonempty T] (δ : Distance V) (ι : T → V) (v : V) : ℝ :=
  univ.inf' univ_nonempty fun t => δ.D v (ι t)

theorem height_nonneg {V T : Type} [Fintype T] [Nonempty T]
    (δ : Distance V) (ι : T → V) (v : V) : 0 ≤ height δ ι v := by
  obtain ⟨t, _, ht⟩ := exists_mem_eq_inf' univ_nonempty fun t => δ.D v (ι t)
  rw [height, ht]
  exact δ.pos v (ι t)

theorem height_le {V T : Type} [Fintype T] [Nonempty T]
    (δ : Distance V) (ι : T → V) (v : V) (t : T) :
    height δ ι v ≤ δ.D v (ι t) :=
  inf'_le _ (mem_univ t)

theorem exists_nearest_terminal {V T : Type} [Fintype T] [Nonempty T]
    (δ : Distance V) (ι : T → V) (v : V) :
    ∃ t : T, δ.D v (ι t) = height δ ι v := by
  obtain ⟨t, _, ht⟩ := exists_mem_eq_inf' univ_nonempty fun t => δ.D v (ι t)
  exact ⟨t, ht.symm⟩

theorem height_term {V T : Type} [Fintype T] [Nonempty T]
    (δ : Distance V) (ι : T → V) (t : T) : height δ ι (ι t) = 0 :=
  le_antisymm ((height_le δ ι (ι t) t).trans_eq (δ.refl _)) (height_nonneg δ ι (ι t))

/-- Height is 1-Lipschitz in `δ`. -/
theorem height_lip {V T : Type} [Fintype T] [Nonempty T]
    (δ : Distance V) (ι : T → V) : δ.Lip (height δ ι) := by
  intro u v
  rw [abs_le]
  constructor
  · obtain ⟨t, ht⟩ := exists_nearest_terminal δ ι u
    have h1 := height_le δ ι v t
    have h2 := δ.tri v u (ι t)
    rw [δ.symm v u] at h2
    linarith
  · obtain ⟨t, ht⟩ := exists_nearest_terminal δ ι v
    have h1 := height_le δ ι u t
    have h2 := δ.tri u v (ι t)
    linarith

/-- A height-zero point has a unique terminal at distance zero when `δ|_T ≥ D` and `D` is strict. -/
theorem height_zero_unique {V T : Type} (δ : Distance V) (D : Distance T) (ι : T → V)
    (hdom : ∀ x y, D.D x y ≤ δ.D (ι x) (ι y))
    (hpos : ∀ x y, x ≠ y → 0 < D.D x y)
    {v : V} {t₁ t₂ : T} (h₁ : δ.D v (ι t₁) = 0) (h₂ : δ.D v (ι t₂) = 0) : t₁ = t₂ := by
  by_contra hne
  have h1 := hpos t₁ t₂ hne
  have h2 := hdom t₁ t₂
  have h3 := δ.tri (ι t₁) v (ι t₂)
  rw [δ.symm (ι t₁) v] at h3
  linarith

/-- Band index `j = ⌊log₂ h(v) - θ⌋` for a point with positive height. -/
def bandIdx {V : Type} (h : V → ℝ) (θ : ℝ) (v : V) : ℤ :=
  Int.floor (Real.logb 2 (h v) - θ)

/-- Band scale `A = 2^{j + θ}` such that `A ≤ h(v) < 2 A`. -/
def bandScale {V : Type} (h : V → ℝ) (θ : ℝ) (v : V) : ℝ :=
  (2 : ℝ) ^ ((bandIdx h θ v : ℝ) + θ)

theorem bandScale_pos {V : Type} (h : V → ℝ) (θ : ℝ) (v : V) : 0 < bandScale h θ v :=
  Real.rpow_pos_of_pos (by norm_num) _

theorem bandScale_bounds {V : Type} {h : V → ℝ} {v : V} (hv : 0 < h v) (θ : ℝ) :
    bandScale h θ v ≤ h v ∧ h v < 2 * bandScale h θ v := by
  unfold bandScale bandIdx
  set j : ℤ := Int.floor (Real.logb 2 (h v) - θ)
  have hj1 : (j : ℝ) ≤ Real.logb 2 (h v) - θ := Int.floor_le _
  have hj2 : Real.logb 2 (h v) - θ < (j : ℝ) + 1 := Int.lt_floor_add_one _
  have hrpow : (2 : ℝ) ^ Real.logb 2 (h v) = h v := Real.rpow_logb (by norm_num) (by norm_num) hv
  constructor
  · rw [← hrpow]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  · have h2 : (2 : ℝ) ^ (((j : ℝ) + θ) + 1) = 2 * (2 : ℝ) ^ ((j : ℝ) + θ) := by
      rw [Real.rpow_add (by norm_num : (0 : ℝ) < 2), Real.rpow_one, mul_comm]
    rw [← h2, ← hrpow]
    exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by linarith)

/-- `ln 2 ≥ 1/2` (from `e < 4`). -/
theorem half_le_log_two : (1 / 2 : ℝ) ≤ Real.log 2 := by
  have he : Real.exp 1 < 4 := by linarith [Real.exp_one_lt_d9]
  have h1 : (1 : ℝ) < Real.log 4 := by
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ < Real.log 4 := Real.log_lt_log (Real.exp_pos 1) he
  have h4 : Real.log (4 : ℝ) = 2 * Real.log 2 := by
    have : (4 : ℝ) = 2 ^ (2 : ℕ) := by norm_num
    rw [this, Real.log_pow]; norm_num
  linarith

/-- If `x ≤ y < x + 1` and `θ ∈ (0, 1)`, `⌊x - θ⌋ ≠ ⌊y - θ⌋` iff `θ` lies in the open
circular arc from `fract x` to `fract y`. -/
theorem floor_sub_ne_iff {x y θ : ℝ} (hxy : x ≤ y) (hlt : y < x + 1)
    (hθ0 : 0 < θ) (hθ1 : θ < 1)
    (_hne1 : θ ≠ Int.fract x) (hne2 : θ ≠ Int.fract y) :
    Int.floor (x - θ) ≠ Int.floor (y - θ) ↔
      (if Int.fract x + (y - x) < 1
       then Int.fract x < θ ∧ θ < Int.fract x + (y - x)
       else Int.fract x < θ ∨ θ < Int.fract x + (y - x) - 1) := by
  have hfx0 : 0 ≤ Int.fract x := Int.fract_nonneg x
  have hfx1 : Int.fract x < 1 := Int.fract_lt_one x
  have hfy0 : 0 ≤ Int.fract y := Int.fract_nonneg y
  have hfy1 : Int.fract y < 1 := Int.fract_lt_one y
  have hx : x = Int.floor x + Int.fract x := (Int.floor_add_fract x).symm
  have hy : y = Int.floor y + Int.fract y := (Int.floor_add_fract y).symm
  have hflx : Int.floor (x - θ) = if Int.fract x < θ then Int.floor x - 1 else Int.floor x := by
    split_ifs with h
    · apply Int.floor_eq_iff.mpr; push_cast; constructor <;> linarith
    · apply Int.floor_eq_iff.mpr; constructor <;> linarith
  have hfly : Int.floor (y - θ) = if Int.fract y < θ then Int.floor y - 1 else Int.floor y := by
    split_ifs with h
    · apply Int.floor_eq_iff.mpr; push_cast; constructor <;> linarith
    · apply Int.floor_eq_iff.mpr; constructor <;> linarith
  split_ifs with hcase
  · have hfl_eq : Int.floor y = Int.floor x := by
      apply Int.floor_eq_iff.mpr; constructor <;> linarith
    have hfy_eq : Int.fract y = Int.fract x + (y - x) := by
      have : (Int.floor y : ℝ) = Int.floor x := by exact_mod_cast hfl_eq
      linarith
    rw [hflx, hfly, hfl_eq, hfy_eq]
    by_cases h1 : Int.fract x < θ <;> by_cases h2 : Int.fract x + (y - x) < θ
    · simp only [h1, h2, ite_true, ne_eq, not_true_eq_false, false_iff, true_and, not_lt]
      linarith
    · simp only [h1, h2, ite_true, ite_false, true_and]
      exact ⟨fun _ => lt_of_le_of_ne (not_lt.mp h2) (by rw [← hfy_eq]; exact hne2), fun _ => by omega⟩
    · exfalso; linarith
    · simp only [h1, h2, ite_false, ne_eq, not_true_eq_false, false_and]
  · push Not at hcase
    have hfl_eq : Int.floor y = Int.floor x + 1 := by
      apply Int.floor_eq_iff.mpr; push_cast; constructor <;> linarith
    have hfy_eq : Int.fract y = Int.fract x + (y - x) - 1 := by
      have : (Int.floor y : ℝ) = Int.floor x + 1 := by exact_mod_cast hfl_eq
      linarith
    rw [hflx, hfly, hfl_eq, hfy_eq]
    by_cases h1 : Int.fract x < θ <;> by_cases h2 : Int.fract x + (y - x) - 1 < θ
    · simp only [h1, h2, ite_true, true_or, iff_true]; omega
    · exfalso; linarith
    · simp only [h1, h2, ite_false, ite_true, false_or]
      constructor
      · intro h; exfalso; apply h; omega
      · intro hc; linarith
    · simp only [h1, h2, ite_false, false_or]
      constructor
      · intro _; exact lt_of_le_of_ne (not_lt.mp h2) (by rw [← hfy_eq]; exact hne2)
      · intro _; omega

/-- Lemma 2.1 (`lem:band`, Combining bands):
Given a per-shift random rounding rule fixing zero-height points, with conditional mean
movement `≤ B A` in each band `[A, 2A)` (`B ≥ 1`) and conditional expected image distance
`≤ B b` for same-band pairs at distance `b < A`, averaging over the shift yields a finite
random assignment `R` fixing all terminals with `E[D(R(v), R(w))] ≤ 12 B δ(v, w)`. -/
theorem lem_band {V T : Type} [Fintype V] [Fintype T] [Nonempty T]
    (δ : Distance V) (D : Distance T) (ι : T → V)
    (hdom : ∀ x y, D.D x y ≤ δ.D (ι x) (ι y))
    (hpos : ∀ x y, x ≠ y → 0 < D.D x y)
    (B : ℝ) (hB : 1 ≤ B)
    (Ω : ℝ → Type) [∀ θ, Fintype (Ω θ)]
    (law : ∀ θ, Law (Ω θ))
    (R : ∀ θ, Ω θ → V → T)
    (hzero : ∀ θ ω v, height δ ι v = 0 → δ.D v (ι (R θ ω v)) = 0)
    (hmove : ∀ θ v, 0 < height δ ι v →
      (law θ).avg (fun ω => δ.D v (ι (R θ ω v))) ≤ B * bandScale (height δ ι) θ v)
    (hpair : ∀ θ v w, 0 < height δ ι v → 0 < height δ ι w →
      bandIdx (height δ ι) θ v = bandIdx (height δ ι) θ w →
      δ.D v w < bandScale (height δ ι) θ v →
      (law θ).avg (fun ω => D.D (R θ ω v) (R θ ω w)) ≤ B * δ.D v w) :
    ∃ (Γ : Type) (_ : Fintype Γ) (μ : Law Γ) (assign : Γ → V → T),
      (∀ γ t, assign γ (ι t) = t) ∧
      (∀ v w, μ.avg (fun γ => D.D (assign γ v) (assign γ w)) ≤ 12 * B * δ.D v w) := by
  let h := height δ ι
  let pts : Finset ℝ := univ.image (fun v : V => Int.fract (Real.logb 2 (h v)))
  let M := IntervalMesh.build 0 1 zero_lt_one pts
  let Γ := Σ i : Fin M.n, Ω (M.midPt i)
  let μ : Law Γ :=
    { w := fun γ => (M.uniformLaw zero_lt_one).w γ.1 * (law (M.midPt γ.1)).w γ.2
      pos := fun γ => mul_nonneg ((M.uniformLaw zero_lt_one).pos γ.1) ((law _).pos γ.2)
      total := by
        rw [Fintype.sum_sigma]
        have hinner : ∀ i : Fin M.n,
            ∑ x : Ω (M.midPt i), (M.uniformLaw zero_lt_one).w i * (law (M.midPt i)).w x =
              (M.uniformLaw zero_lt_one).w i := fun i => by
          rw [← mul_sum, (law (M.midPt i)).total, mul_one]
        simp_rw [hinner]
        exact (M.uniformLaw zero_lt_one).total }
  let assign : Γ → V → T := fun γ v => R (M.midPt γ.1) γ.2 v
  refine ⟨Γ, inferInstance, μ, assign, ?_, ?_⟩
  · intro γ t
    have hz : δ.D (ι t) (ι (assign γ (ι t))) = 0 := hzero _ _ _ (height_term δ ι t)
    exact (height_zero_unique δ D ι hdom hpos (δ.refl (ι t)) hz).symm
  · intro v w
    have havg : μ.avg (fun γ => D.D (assign γ v) (assign γ w)) =
        (M.uniformLaw zero_lt_one).avg fun i =>
          (law (M.midPt i)).avg fun ω => D.D (R (M.midPt i) ω v) (R (M.midPt i) ω w) := by
      unfold Law.avg
      change ∑ γ : Γ, (M.uniformLaw zero_lt_one).w γ.1 * (law (M.midPt γ.1)).w γ.2 *
            D.D (R (M.midPt γ.1) γ.2 v) (R (M.midPt γ.1) γ.2 w) =
          ∑ i : Fin M.n, (M.uniformLaw zero_lt_one).w i *
            ∑ ω : Ω (M.midPt i), (law (M.midPt i)).w ω * D.D (R (M.midPt i) ω v) (R (M.midPt i) ω w)
      rw [Fintype.sum_sigma]
      simp only [mul_sum, mul_assoc]
    rw [havg]
    suffices hsym : ∀ u₁ u₂ : V, h u₁ ≤ h u₂ →
        (M.uniformLaw zero_lt_one).avg (fun i =>
          (law (M.midPt i)).avg fun ω => D.D (R (M.midPt i) ω u₁) (R (M.midPt i) ω u₂)) ≤
        12 * B * δ.D u₁ u₂ by
      rcases le_total (h v) (h w) with hvw | hwv
      · exact hsym v w hvw
      · have := hsym w v hwv
        simp_rw [D.symm, δ.symm w v] at this
        exact this
    intro u₁ u₂ hu
    let b := δ.D u₁ u₂
    have hb0 : 0 ≤ b := δ.pos u₁ u₂
    have hlip : h u₂ ≤ h u₁ + b := by
      have := (abs_le.mp (height_lip δ ι u₂ u₁)).2
      rw [δ.symm u₂ u₁] at this
      linarith
    have hmov_all : ∀ (θ : ℝ) (u : V),
        (law θ).avg (fun ω => δ.D u (ι (R θ ω u))) ≤ B * h u := by
      intro θ u
      by_cases h0 : h u = 0
      · have heq : (law θ).avg (fun ω => δ.D u (ι (R θ ω u))) = 0 := by
          trans (law θ).avg (fun _ => 0)
          · apply congrArg; funext ω; exact hzero θ ω u h0
          · exact Law.const _ 0
        rw [heq, h0, mul_zero]
      · have hpos_u : 0 < h u := lt_of_le_of_ne (height_nonneg δ ι u) (Ne.symm h0)
        exact (hmove θ u hpos_u).trans
          (mul_le_mul_of_nonneg_left (bandScale_bounds hpos_u θ).1 (by linarith))
    have htri_all : ∀ θ : ℝ,
        (law θ).avg (fun ω => D.D (R θ ω u₁) (R θ ω u₂)) ≤ B * h u₁ + b + B * h u₂ := by
      intro θ
      calc (law θ).avg (fun ω => D.D (R θ ω u₁) (R θ ω u₂))
          ≤ (law θ).avg (fun ω => δ.D u₁ (ι (R θ ω u₁)) + b + δ.D u₂ (ι (R θ ω u₂))) := by
            apply (law θ).mono; intro ω
            have h1 := hdom (R θ ω u₁) (R θ ω u₂)
            have h2 := δ.tri (ι (R θ ω u₁)) u₁ (ι (R θ ω u₂))
            have h3 := δ.tri u₁ u₂ (ι (R θ ω u₂))
            rw [δ.symm (ι (R θ ω u₁)) u₁] at h2
            linarith
        _ = (law θ).avg (fun ω => δ.D u₁ (ι (R θ ω u₁))) + b +
              (law θ).avg (fun ω => δ.D u₂ (ι (R θ ω u₂))) := by
            simp only [Law.add, Law.const]
        _ ≤ B * h u₁ + b + B * h u₂ := by linarith [hmov_all θ u₁, hmov_all θ u₂]
    by_cases hsmall : h u₁ ≤ b
    · apply (M.uniformLaw zero_lt_one).upper
      intro i
      have h1 := htri_all (M.midPt i)
      nlinarith
    push Not at hsmall
    have hu1_pos : 0 < h u₁ := lt_of_le_of_lt hb0 hsmall
    have hu2_pos : 0 < h u₂ := lt_of_lt_of_le hu1_pos hu
    have hstep : ∀ i : Fin M.n,
        (law (M.midPt i)).avg (fun ω => D.D (R (M.midPt i) ω u₁) (R (M.midPt i) ω u₂)) ≤
        3 * B * b + 4 * B * h u₁ * bit (bandIdx h (M.midPt i) u₁ ≠ bandIdx h (M.midPt i) u₂) := by
      intro i
      set θ := M.midPt i
      by_cases hsame : bandIdx h θ u₁ = bandIdx h θ u₂
      · have hbit : bit (bandIdx h θ u₁ ≠ bandIdx h θ u₂) = 0 := by
          unfold bit; simp [hsame]
        rw [hbit, mul_zero, add_zero]
        by_cases hltA : b < bandScale h θ u₁
        · have := hpair θ u₁ u₂ hu1_pos hu2_pos hsame hltA
          nlinarith
        · push Not at hltA
          have hsc : bandScale h θ u₂ = bandScale h θ u₁ := by simp [bandScale, hsame]
          have h1 : (law θ).avg (fun ω => δ.D u₁ (ι (R θ ω u₁))) ≤ B * bandScale h θ u₁ :=
            hmove θ u₁ hu1_pos
          have h2 : (law θ).avg (fun ω => δ.D u₂ (ι (R θ ω u₂))) ≤ B * bandScale h θ u₁ := by
            rw [← hsc]; exact hmove θ u₂ hu2_pos
          have h3 : (law θ).avg (fun ω => D.D (R θ ω u₁) (R θ ω u₂)) ≤
              (law θ).avg (fun ω => δ.D u₁ (ι (R θ ω u₁))) + b +
              (law θ).avg (fun ω => δ.D u₂ (ι (R θ ω u₂))) := by
            rw [← Law.const (law θ) b, ← Law.add, ← Law.add]
            apply (law θ).mono; intro ω
            have d1 := hdom (R θ ω u₁) (R θ ω u₂)
            have d2 := δ.tri (ι (R θ ω u₁)) u₁ (ι (R θ ω u₂))
            have d3 := δ.tri u₁ u₂ (ι (R θ ω u₂))
            rw [δ.symm (ι (R θ ω u₁)) u₁] at d2
            linarith
          nlinarith
      · have hbit : bit (bandIdx h θ u₁ ≠ bandIdx h θ u₂) = 1 := by
          unfold bit; simp [hsame]
        rw [hbit, mul_one]
        have := htri_all θ
        nlinarith
    let x := Real.logb 2 (h u₁)
    let y := Real.logb 2 (h u₂)
    have hxy : x ≤ y := Real.logb_le_logb_of_le (by norm_num) hu1_pos hu
    have hlt1 : y < x + 1 := by
      have h2u : h u₂ < 2 * h u₁ := by linarith
      have : y - x = Real.logb 2 (h u₂ / h u₁) :=
        (Real.logb_div hu2_pos.ne' hu1_pos.ne').symm
      have hlt2 : h u₂ / h u₁ < 2 := (div_lt_iff₀ hu1_pos).mpr h2u
      have hlog : Real.logb 2 (h u₂ / h u₁) < Real.logb 2 2 :=
        Real.logb_lt_logb (by norm_num) (div_pos hu2_pos hu1_pos) hlt2
      rw [Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)] at hlog
      linarith
    have hpts1 : Int.fract x ∈ pts := mem_image_of_mem _ (mem_univ u₁)
    have hpts2 : Int.fract y ∈ pts := mem_image_of_mem _ (mem_univ u₂)
    have hprob : (M.uniformLaw zero_lt_one).prob
        (fun i => bandIdx h (M.midPt i) u₁ ≠ bandIdx h (M.midPt i) u₂) ≤ y - x := by
      have hpoint : ∀ i : Fin M.n,
          (bandIdx h (M.midPt i) u₁ ≠ bandIdx h (M.midPt i) u₂) ↔
          (if Int.fract x + (y - x) < 1
           then Int.fract x < M.midPt i ∧ M.midPt i < Int.fract x + (y - x)
           else Int.fract x < M.midPt i ∨ M.midPt i < Int.fract x + (y - x) - 1) := by
        intro i
        have h0 : 0 < M.midPt i := lt_of_le_of_lt (M.a_le_lo i) (M.lo_lt_midPt i)
        have h1 : M.midPt i < 1 := lt_of_lt_of_le (M.midPt_lt_hi i) (M.hi_le_b i)
        have hne1 : M.midPt i ≠ Int.fract x := by
          rcases M.no_pt_inside hpts1 i with hle | hge
          · exact (lt_of_le_of_lt hle (M.lo_lt_midPt i)).ne'
          · exact (lt_of_lt_of_le (M.midPt_lt_hi i) hge).ne
        have hne2 : M.midPt i ≠ Int.fract y := by
          rcases M.no_pt_inside hpts2 i with hle | hge
          · exact (lt_of_le_of_lt hle (M.lo_lt_midPt i)).ne'
          · exact (lt_of_lt_of_le (M.midPt_lt_hi i) hge).ne
        exact floor_sub_ne_iff hxy hlt1 h0 h1 hne1 hne2
      have hpeq : (M.uniformLaw zero_lt_one).prob
            (fun i => bandIdx h (M.midPt i) u₁ ≠ bandIdx h (M.midPt i) u₂) =
          (M.uniformLaw zero_lt_one).prob (fun i =>
            if Int.fract x + (y - x) < 1
            then Int.fract x < M.midPt i ∧ M.midPt i < Int.fract x + (y - x)
            else Int.fract x < M.midPt i ∨ M.midPt i < Int.fract x + (y - x) - 1) := by
        unfold Law.prob; congr 1; funext i; dsimp only; rw [hpoint i]
      rw [hpeq]
      by_cases hcase : Int.fract x + (y - x) < 1
      · simp only [hcase, ite_true]
        have hfy : Int.fract y = Int.fract x + (y - x) := by
          have hfl : Int.floor y = Int.floor x := by
            apply Int.floor_eq_iff.mpr
            have := Int.floor_add_fract x
            have := Int.fract_nonneg x
            constructor <;> linarith
          have hx' := Int.floor_add_fract x
          have hy' := Int.floor_add_fract y
          have : (Int.floor y : ℝ) = Int.floor x := by exact_mod_cast hfl
          linarith
        rw [← hfy]
        have hle := M.uniformLaw_prob_between zero_lt_one (u := Int.fract x) (v := Int.fract y)
          (by linarith) hpts1 hpts2
        linarith
      · simp only [hcase, ite_false]
        push Not at hcase
        have hfy : Int.fract y = Int.fract x + (y - x) - 1 := by
          have hfl : Int.floor y = Int.floor x + 1 := by
            apply Int.floor_eq_iff.mpr
            have := Int.floor_add_fract x
            have := Int.fract_lt_one x
            push_cast; constructor <;> linarith
          have hx' := Int.floor_add_fract x
          have hy' := Int.floor_add_fract y
          have : (Int.floor y : ℝ) = Int.floor x + 1 := by exact_mod_cast hfl
          linarith
        rw [← hfy]
        have h1 : (M.uniformLaw zero_lt_one).prob
            (fun i => Int.fract x < M.midPt i ∨ M.midPt i < Int.fract y) ≤
            (M.uniformLaw zero_lt_one).prob (fun i => Int.fract x < M.midPt i ∧ M.midPt i < 1) +
            (M.uniformLaw zero_lt_one).prob (fun i => 0 < M.midPt i ∧ M.midPt i < Int.fract y) := by
          calc (M.uniformLaw zero_lt_one).prob (fun i => Int.fract x < M.midPt i ∨ M.midPt i < Int.fract y)
              ≤ (M.uniformLaw zero_lt_one).prob (fun i => Int.fract x < M.midPt i) +
                (M.uniformLaw zero_lt_one).prob (fun i => M.midPt i < Int.fract y) :=
                  Law.prob_or_le _ _ _
            _ ≤ _ := add_le_add
                  (Law.prob_mono _ fun i hi => ⟨hi, lt_of_lt_of_le (M.midPt_lt_hi i) (M.hi_le_b i)⟩)
                  (Law.prob_mono _ fun i hi => ⟨lt_of_le_of_lt (M.a_le_lo i) (M.lo_lt_midPt i), hi⟩)
        have hb1 : (M.uniformLaw zero_lt_one).prob (fun i => Int.fract x < M.midPt i ∧ M.midPt i < 1) ≤
            1 - Int.fract x := by
          rw [Law.prob, Law.avg]
          have hs : ∀ i : Fin M.n, (M.uniformLaw zero_lt_one).w i * bit (Int.fract x < M.midPt i ∧ M.midPt i < 1) =
              if Int.fract x ≤ M.lo i ∧ M.hi i ≤ 1 then M.hi i - M.lo i else 0 := by
            intro i
            have hiff : (Int.fract x < M.midPt i ∧ M.midPt i < 1) ↔ (Int.fract x ≤ M.lo i ∧ M.hi i ≤ 1) := by
              constructor
              · rintro ⟨ha, _⟩
                refine ⟨?_, M.hi_le_b i⟩
                rcases M.no_pt_inside hpts1 i with hle | hge
                · exact hle
                · linarith [M.midPt_lt_hi i]
              · rintro ⟨ha, _⟩
                exact ⟨lt_of_le_of_lt ha (M.lo_lt_midPt i), lt_of_lt_of_le (M.midPt_lt_hi i) (M.hi_le_b i)⟩
            unfold bit IntervalMesh.uniformLaw
            simp only [hiff, sub_zero, div_one]; split <;> ring
          simp_rw [hs]
          have hle := M.sum_subinterval_le (fun t => t) monotone_id (Int.fract_lt_one x).le
            (fun i => Int.fract x ≤ M.lo i ∧ M.hi i ≤ 1) (fun _ h => h)
          calc ∑ i : Fin M.n, (if Int.fract x ≤ M.lo i ∧ M.hi i ≤ 1 then M.hi i - M.lo i else 0)
              = ∑ i : Fin M.n, (@ite ℝ (Int.fract x ≤ M.lo i ∧ M.hi i ≤ 1) (Classical.propDecidable _) (M.hi i - M.lo i) 0) := by
                apply sum_congr rfl; intro i _; by_cases h : Int.fract x ≤ M.lo i ∧ M.hi i ≤ 1 <;> simp [h]
            _ ≤ 1 - Int.fract x := hle
        have hb2 : (M.uniformLaw zero_lt_one).prob (fun i => 0 < M.midPt i ∧ M.midPt i < Int.fract y) ≤
            Int.fract y - 0 := by
          rw [Law.prob, Law.avg]
          have hs : ∀ i : Fin M.n, (M.uniformLaw zero_lt_one).w i * bit (0 < M.midPt i ∧ M.midPt i < Int.fract y) =
              if 0 ≤ M.lo i ∧ M.hi i ≤ Int.fract y then M.hi i - M.lo i else 0 := by
            intro i
            have hiff : (0 < M.midPt i ∧ M.midPt i < Int.fract y) ↔ (0 ≤ M.lo i ∧ M.hi i ≤ Int.fract y) := by
              constructor
              · rintro ⟨_, hb⟩
                refine ⟨M.a_le_lo i, ?_⟩
                rcases M.no_pt_inside hpts2 i with hle | hge
                · linarith [M.lo_lt_midPt i]
                · exact hge
              · rintro ⟨_, hb⟩
                exact ⟨lt_of_le_of_lt (M.a_le_lo i) (M.lo_lt_midPt i), lt_of_lt_of_le (M.midPt_lt_hi i) hb⟩
            unfold bit IntervalMesh.uniformLaw
            simp only [hiff, sub_zero, div_one]; split <;> ring
          simp_rw [hs]
          have hle := M.sum_subinterval_le (fun t => t) monotone_id (Int.fract_nonneg y)
            (fun i => 0 ≤ M.lo i ∧ M.hi i ≤ Int.fract y) (fun _ h => h)
          calc ∑ i : Fin M.n, (if 0 ≤ M.lo i ∧ M.hi i ≤ Int.fract y then M.hi i - M.lo i else 0)
              = ∑ i : Fin M.n, (@ite ℝ (0 ≤ M.lo i ∧ M.hi i ≤ Int.fract y) (Classical.propDecidable _) (M.hi i - M.lo i) 0) := by
                apply sum_congr rfl; intro i _; by_cases h : 0 ≤ M.lo i ∧ M.hi i ≤ Int.fract y <;> simp [h]
            _ ≤ Int.fract y - 0 := hle
        linarith
    have hyx_le : y - x ≤ 2 * b / h u₁ := by
      have hdiv : y - x = Real.log (h u₂ / h u₁) / Real.log 2 := by
        rw [show y - x = Real.logb 2 (h u₂ / h u₁) from (Real.logb_div hu2_pos.ne' hu1_pos.ne').symm,
          Real.logb]
      rw [hdiv]
      have hlog : Real.log (h u₂ / h u₁) ≤ b / h u₁ := by
        have h1 := Real.log_le_sub_one_of_pos (div_pos hu2_pos hu1_pos)
        have h2 : h u₂ / h u₁ - 1 ≤ b / h u₁ := by
          rw [div_sub_one hu1_pos.ne']
          exact div_le_div_of_nonneg_right (by linarith) hu1_pos.le
        linarith
      have hln2 := half_le_log_two
      have hln2_pos : 0 < Real.log 2 := by linarith
      calc Real.log (h u₂ / h u₁) / Real.log 2
          ≤ (b / h u₁) / Real.log 2 := div_le_div_of_nonneg_right hlog hln2_pos.le
        _ ≤ (b / h u₁) / (1 / 2) := div_le_div_of_nonneg_left (div_nonneg hb0 hu1_pos.le) (by norm_num) hln2
        _ = 2 * b / h u₁ := by ring
    calc (M.uniformLaw zero_lt_one).avg (fun i =>
            (law (M.midPt i)).avg fun ω => D.D (R (M.midPt i) ω u₁) (R (M.midPt i) ω u₂))
        ≤ (M.uniformLaw zero_lt_one).avg (fun i =>
            3 * B * b + 4 * B * h u₁ * bit (bandIdx h (M.midPt i) u₁ ≠ bandIdx h (M.midPt i) u₂)) :=
          (M.uniformLaw zero_lt_one).mono hstep
      _ = 3 * B * b + 4 * B * h u₁ *
            (M.uniformLaw zero_lt_one).prob (fun i => bandIdx h (M.midPt i) u₁ ≠ bandIdx h (M.midPt i) u₂) := by
          rw [Law.add, Law.const, Law.mul, Law.prob]
      _ ≤ 3 * B * b + 4 * B * h u₁ * (2 * b / h u₁) := by
          have h4 : 0 ≤ 4 * B * h u₁ := by positivity
          linarith [mul_le_mul_of_nonneg_left (hprob.trans hyx_le) h4]
      _ = 11 * B * b := by field_simp [hu1_pos.ne']; ring
      _ ≤ 12 * B * b := by nlinarith

end HeightAndBands

/-! ### Lemma 2.2 (`lem:choice`, Local choice) -/

section LocalChoice

/-- Harmonic sum bound `∑_{i=0}^{s-1} 1/(i+1) ≤ 1 + ln s` for `s ≥ 1`. -/
theorem harmonic_le_one_add_log (s : ℕ) (hs : 1 ≤ s) :
    ∑ i : Fin s, (1 : ℝ) / ((i.1 : ℝ) + 1) ≤ 1 + Real.log (s : ℝ) := by
  induction s with
  | zero => omega
  | succ m ih =>
    rcases m with _ | m
    · simp
    · rw [Fin.sum_univ_castSucc]
      have hrec := ih (by omega)
      simp only [Fin.val_castSucc, Fin.val_last]
      have hm1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
      have hm2 : (0 : ℝ) < (m : ℝ) + 2 := by positivity
      have hlog := Real.log_le_sub_one_of_pos (div_pos hm1 hm2)
      rw [Real.log_div hm1.ne' hm2.ne'] at hlog
      have hstep : (1 : ℝ) / ((m : ℝ) + 2) ≤ Real.log ((m : ℝ) + 2) - Real.log ((m : ℝ) + 1) := by
        have : ((m : ℝ) + 1) / ((m : ℝ) + 2) - 1 = -((1 : ℝ) / ((m : ℝ) + 2)) := by
          field_simp [hm2.ne']; ring
        linarith
      have hcast1 : ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 := by push_cast; ring
      have hcast2 : ((m + 1 + 1 : ℕ) : ℝ) = (m : ℝ) + 2 := by push_cast; ring
      have hcast3 : (((m + 1 : ℕ) : ℝ) + 1) = (m : ℝ) + 2 := by push_cast; ring
      rw [hcast1] at hrec
      rw [hcast2, hcast3]
      linarith

/-- In a uniform random permutation of `L`, each element of a nonempty subset `E ⊆ L`
is the unique `π`-minimum of `E` with exact probability `1 / E.card`. -/
theorem perm_min_prob {L : Type} [DecidableEq L] [Fintype L] [Nonempty L]
    (e : L ≃ Fin (Fintype.card L)) (E : Finset L) (x : L) (hx : x ∈ E) :
    (Law.uniform (Equiv.Perm L)).prob (fun π => ∀ y ∈ E, (e (π x)).1 ≤ (e (π y)).1) =
      1 / (E.card : ℝ) := by
  let isMin : L → Equiv.Perm L → Prop := fun z π => ∀ y ∈ E, (e (π z)).1 ≤ (e (π y)).1
  have hsame : ∀ z ∈ E,
      (univ.filter (isMin z)).card = (univ.filter (isMin x)).card := by
    intro z hz
    apply Finset.card_bij (fun π _ => π * Equiv.swap x z)
    · intro π hπ
      rw [mem_filter] at hπ ⊢
      refine ⟨mem_univ _, fun y hy => ?_⟩
      by_cases hyx : y = x
      · subst hyx; simp [Equiv.Perm.mul_apply]
      · by_cases hyz : y = z
        · subst hyz; simpa [Equiv.Perm.mul_apply] using hπ.2 x hx
        · simpa [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hyx hyz] using hπ.2 y hy
    · intro π₁ _ π₂ _ heq
      exact mul_right_cancel heq
    · intro σ hσ
      refine ⟨σ * Equiv.swap x z, ?_, by simp [mul_assoc]⟩
      rw [mem_filter] at hσ ⊢
      refine ⟨mem_univ _, fun y hy => ?_⟩
      by_cases hyx : y = x
      · subst hyx; simpa [Equiv.Perm.mul_apply] using hσ.2 z hz
      · by_cases hyz : y = z
        · subst hyz; simp [Equiv.Perm.mul_apply]
        · simpa [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hyx hyz] using hσ.2 y hy
  have hpart : ∑ z ∈ E, (univ.filter (isMin z)).card = Fintype.card (Equiv.Perm L) := by
    rw [← card_biUnion]
    · congr 1
      ext π
      simp only [mem_biUnion, mem_filter, mem_univ, true_and, iff_true]
      obtain ⟨z, hz, hmin⟩ := Finset.exists_min_image E (fun y => (e (π y)).1) ⟨x, hx⟩
      exact ⟨z, hz, hmin⟩
    · intro z₁ hz₁ z₂ hz₂ hne
      change Disjoint (univ.filter (isMin z₁)) (univ.filter (isMin z₂))
      rw [Finset.disjoint_left]
      intro π h1 h2
      have a1 := (mem_filter.mp h1).2 z₂ hz₂
      have a2 := (mem_filter.mp h2).2 z₁ hz₁
      have heq : (e (π z₁)).1 = (e (π z₂)).1 := le_antisymm a1 a2
      exact hne (π.injective (e.injective (Fin.ext heq)))
  have hmul : E.card * (univ.filter (isMin x)).card = Fintype.card (Equiv.Perm L) := by
    calc E.card * (univ.filter (isMin x)).card
        = ∑ _z ∈ E, (univ.filter (isMin x)).card := by simp [smul_eq_mul]
      _ = ∑ z ∈ E, (univ.filter (isMin z)).card := sum_congr rfl fun z hz => (hsame z hz).symm
      _ = Fintype.card (Equiv.Perm L) := hpart
  have hprob : (Law.uniform (Equiv.Perm L)).prob (fun π => ∀ y ∈ E, (e (π x)).1 ≤ (e (π y)).1) =
      ((univ.filter (isMin x)).card : ℝ) / Fintype.card (Equiv.Perm L) := by
    rw [Law.uniform_prob]
    congr 1; exact_mod_cast (show (univ.filter fun π : Equiv.Perm L => ∀ y ∈ E, (e (π x)).1 ≤ (e (π y)).1).card =
      (univ.filter (isMin x)).card by apply congrArg Finset.card; ext π; simp [isMin])
  rw [hprob]
  have hEpos : (0 : ℝ) < E.card := by exact_mod_cast Finset.card_pos.mpr ⟨x, hx⟩
  have hPpos : (0 : ℝ) < Fintype.card (Equiv.Perm L) := by exact_mod_cast Fintype.card_pos
  have hmulR : (E.card : ℝ) * ((univ.filter (isMin x)).card : ℝ) =
      (Fintype.card (Equiv.Perm L) : ℝ) := by exact_mod_cast hmul
  field_simp [hEpos.ne', hPpos.ne']
  linarith

/-- Helper: log-uniform straddle integral bound on an `IntervalMesh`. -/
theorem logUniform_straddle_le {a b : ℝ} {pts : Finset ℝ} (M : IntervalMesh a b pts)
    (ha : 0 < a) (hab : a < b) {d₁ d₂ : ℝ} (hd : d₁ ≤ d₂) (hd₂ : d₂ ∈ pts) :
    (M.logUniformLaw ha hab).avg (fun i => 3 * M.lo i * bit (d₁ ≤ M.lo i ∧ M.lo i < d₂)) ≤
      3 * (d₂ - d₁) / Real.log (b / a) := by
  have hlog_pos : 0 < Real.log (b / a) := Real.log_pos ((one_lt_div ha).mpr hab)
  rw [Law.avg]
  calc ∑ i : Fin M.n, (M.logUniformLaw ha hab).w i * (3 * M.lo i * bit (d₁ ≤ M.lo i ∧ M.lo i < d₂))
      ≤ ∑ i : Fin M.n, (if d₁ ≤ M.lo i ∧ M.hi i ≤ d₂ then M.hi i - M.lo i else 0) *
          (3 / Real.log (b / a)) := by
        apply sum_le_sum; intro i _
        by_cases hcond : d₁ ≤ M.lo i ∧ M.lo i < d₂
        · have hhi_le : M.hi i ≤ d₂ := by
            rcases M.no_pt_inside hd₂ i with hle | hge
            · linarith
            · exact hge
          have hbox : d₁ ≤ M.lo i ∧ M.hi i ≤ d₂ := ⟨hcond.1, hhi_le⟩
          simp only [hcond.1, hcond.2, hbox.2, and_self, bit, ite_true, mul_one]
          have hstep := M.logUniformLaw_lo_mul_w_le ha hab i
          calc (M.logUniformLaw ha hab).w i * (3 * M.lo i)
              = 3 * ((M.logUniformLaw ha hab).w i * M.lo i) := by ring
            _ ≤ 3 * ((M.hi i - M.lo i) / Real.log (b / a)) := mul_le_mul_of_nonneg_left hstep (by norm_num)
            _ = (M.hi i - M.lo i) * (3 / Real.log (b / a)) := by ring
        · simp only [hcond, bit, ite_false, mul_zero]
          split_ifs
          · exact mul_nonneg (sub_nonneg.mpr (M.lo_lt_hi i).le) (by positivity)
          · simp
    _ = (∑ i : Fin M.n, (if d₁ ≤ M.lo i ∧ M.hi i ≤ d₂ then M.hi i - M.lo i else 0)) *
          (3 / Real.log (b / a)) := by rw [← sum_mul]
    _ ≤ (d₂ - d₁) * (3 / Real.log (b / a)) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        have hsub := M.sum_subinterval_le (fun z => z) monotone_id hd
          (fun i => d₁ ≤ M.lo i ∧ M.hi i ≤ d₂) fun _ h => h
        calc ∑ i : Fin M.n, (if d₁ ≤ M.lo i ∧ M.hi i ≤ d₂ then M.hi i - M.lo i else 0)
            = ∑ i : Fin M.n, (@ite ℝ (d₁ ≤ M.lo i ∧ M.hi i ≤ d₂) (Classical.propDecidable _) (M.hi i - M.lo i) 0) := by
              apply sum_congr rfl; intro i _; by_cases h : d₁ ≤ M.lo i ∧ M.hi i ≤ d₂ <;> simp [h]
          _ ≤ d₂ - d₁ := hsub
    _ = 3 * (d₂ - d₁) / Real.log (b / a) := by ring

/-- Helper: fixed-radius expected split distance over a uniform permutation of `LType`. -/
theorem perm_radius_split_le {V T LType : Type} [DecidableEq LType] [Fintype LType] [Nonempty LType]
    (δ : Distance V) (D : Distance T) (ι : T → V) (val : LType → T)
    (hdom : ∀ x y, D.D x y ≤ δ.D (ι x) (ι y))
    (eL : LType ≃ Fin (Fintype.card LType))
    (v w : V) (u : ℝ) (hu : δ.D v w ≤ u)
    (Cand : Finset LType)
    (sortedList : List LType)
    (hmem_sort : ∀ t, t ∈ sortedList ↔ t ∈ Cand)
    (hnd : sortedList.Nodup)
    (hpw : sortedList.Pairwise fun x y => min (δ.D v (ι (val x))) (δ.D w (ι (val x))) ≤
        min (δ.D v (ι (val y))) (δ.D w (ι (val y))))
    (hsub : (univ.filter fun t : LType => δ.D v (ι (val t)) ≤ u ∨ δ.D w (ι (val t)) ≤ u) ⊆ Cand)
    (Rv Rw : Equiv.Perm LType → LType)
    (hRv : ∀ π, δ.D v (ι (val (Rv π))) ≤ u ∧
        ∀ y : LType, δ.D v (ι (val y)) ≤ u → (eL (π (Rv π))).1 ≤ (eL (π y)).1)
    (hRw : ∀ π, δ.D w (ι (val (Rw π))) ≤ u ∧
        ∀ y : LType, δ.D w (ι (val y)) ≤ u → (eL (π (Rw π))).1 ≤ (eL (π y)).1) :
    (Law.uniform (Equiv.Perm LType)).avg (fun π => D.D (val (Rv π)) (val (Rw π))) ≤
      3 * u * ∑ idx : Fin sortedList.length,
        bit (min (δ.D v (ι (val sortedList[idx.1]))) (δ.D w (ι (val sortedList[idx.1]))) ≤ u ∧
             u < max (δ.D v (ι (val sortedList[idx.1]))) (δ.D w (ι (val sortedList[idx.1])))) *
        (1 / ((idx.1 : ℝ) + 1)) := by
  let U : Finset LType := univ.filter fun t : LType => δ.D v (ι (val t)) ≤ u ∨ δ.D w (ι (val t)) ≤ u
  have hu0 : 0 ≤ u := (δ.pos v w).trans hu
  have hU_ne : U.Nonempty := ⟨Rv 1, mem_filter.mpr ⟨mem_univ _, Or.inl (hRv 1).1⟩⟩
  let key (t : LType) : ℝ := min (δ.D v (ι (val t))) (δ.D w (ι (val t)))
  let mx (t : LType) : ℝ := max (δ.D v (ι (val t))) (δ.D w (ι (val t)))
  have hpt : ∀ π : Equiv.Perm LType,
      D.D (val (Rv π)) (val (Rw π)) ≤
        3 * u * ∑ idx : Fin sortedList.length,
          bit ((key sortedList[idx.1] ≤ u ∧ u < mx sortedList[idx.1]) ∧
               (∀ y ∈ U, (eL (π sortedList[idx.1])).1 ≤ (eL (π y)).1)) := by
    intro π
    by_cases heq : Rv π = Rw π
    · rw [heq, D.refl]
      exact mul_nonneg (by linarith) (sum_nonneg fun _ _ => bit_nonneg _)
    · have hdist : D.D (val (Rv π)) (val (Rw π)) ≤ 3 * u := by
        have d1 := hdom (val (Rv π)) (val (Rw π))
        have d2 := δ.tri (ι (val (Rv π))) v (ι (val (Rw π)))
        have d3 := δ.tri v w (ι (val (Rw π)))
        rw [δ.symm (ι (val (Rv π))) v] at d2
        linarith [(hRv π).1, (hRw π).1, hu]
      obtain ⟨tstar, htstarU, hminU⟩ := Finset.exists_min_image U (fun t => (eL (π t)).1) hU_ne
      have hexcl : ¬ (δ.D v (ι (val tstar)) ≤ u ∧ δ.D w (ι (val tstar)) ≤ u) := by
        rintro ⟨h1, h2⟩
        have eqv : Rv π = tstar := by
          have a1 := (hRv π).2 tstar h1
          have a2 := hminU (Rv π) (mem_filter.mpr ⟨mem_univ _, Or.inl (hRv π).1⟩)
          exact π.injective (eL.injective (Fin.ext (le_antisymm a1 a2)))
        have eqw : Rw π = tstar := by
          have a1 := (hRw π).2 tstar h2
          have a2 := hminU (Rw π) (mem_filter.mpr ⟨mem_univ _, Or.inr (hRw π).1⟩)
          exact π.injective (eL.injective (Fin.ext (le_antisymm a1 a2)))
        exact heq (eqv.trans eqw.symm)
      have hstraddle : key tstar ≤ u ∧ u < mx tstar := by
        rcases (mem_filter.mp htstarU).2 with h1 | h2
        · have h2' : u < δ.D w (ι (val tstar)) := not_le.mp fun h => hexcl ⟨h1, h⟩
          exact ⟨(min_le_left _ _).trans h1, lt_of_lt_of_le h2' (le_max_right _ _)⟩
        · have h1' : u < δ.D v (ι (val tstar)) := not_le.mp fun h => hexcl ⟨h, h2⟩
          exact ⟨(min_le_right _ _).trans h2, lt_of_lt_of_le h1' (le_max_left _ _)⟩
      have htstar_mem : tstar ∈ sortedList := (hmem_sort tstar).mpr (hsub htstarU)
      obtain ⟨k, hk, hget⟩ := List.mem_iff_getElem.mp htstar_mem
      have hterm : (1 : ℝ) ≤ ∑ idx : Fin sortedList.length,
          bit ((key sortedList[idx.1] ≤ u ∧ u < mx sortedList[idx.1]) ∧
               (∀ y ∈ U, (eL (π sortedList[idx.1])).1 ≤ (eL (π y)).1)) := by
        have hsingle := Finset.single_le_sum (s := (univ : Finset (Fin sortedList.length)))
          (f := fun idx : Fin sortedList.length =>
            bit ((key sortedList[idx.1] ≤ u ∧ u < mx sortedList[idx.1]) ∧
                 (∀ y ∈ U, (eL (π sortedList[idx.1])).1 ≤ (eL (π y)).1)))
          (fun _ _ => bit_nonneg _) (mem_univ ⟨k, hk⟩)
        have h1 : bit ((key sortedList[k] ≤ u ∧ u < mx sortedList[k]) ∧
               (∀ y ∈ U, (eL (π sortedList[k])).1 ≤ (eL (π y)).1)) = 1 := by
          rw [hget]; unfold bit; split_ifs with h
          · rfl
          · exact (h ⟨hstraddle, hminU⟩).elim
        linarith
      nlinarith
  calc (Law.uniform (Equiv.Perm LType)).avg (fun π => D.D (val (Rv π)) (val (Rw π)))
      ≤ (Law.uniform (Equiv.Perm LType)).avg (fun π => 3 * u * ∑ idx : Fin sortedList.length,
          bit ((key sortedList[idx.1] ≤ u ∧ u < mx sortedList[idx.1]) ∧
               (∀ y ∈ U, (eL (π sortedList[idx.1])).1 ≤ (eL (π y)).1))) :=
        (Law.uniform _).mono hpt
    _ = 3 * u * ∑ idx : Fin sortedList.length,
          (Law.uniform (Equiv.Perm LType)).prob (fun π =>
            (key sortedList[idx.1] ≤ u ∧ u < mx sortedList[idx.1]) ∧
            (∀ y ∈ U, (eL (π sortedList[idx.1])).1 ≤ (eL (π y)).1)) := by
        rw [Law.mul, Law.sums]; rfl
    _ ≤ 3 * u * ∑ idx : Fin sortedList.length,
          bit (key sortedList[idx.1] ≤ u ∧ u < mx sortedList[idx.1]) *
          (1 / ((idx.1 : ℝ) + 1)) := by
        apply mul_le_mul_of_nonneg_left _ (by linarith)
        apply sum_le_sum; intro idx _
        by_cases hstr : key sortedList[idx.1] ≤ u ∧ u < mx sortedList[idx.1]
        · have hcard_le : idx.1 + 1 ≤ U.card := by
            let pref : Finset (Fin sortedList.length) := univ.filter fun j => j.1 ≤ idx.1
            have hpref_card : pref.card = idx.1 + 1 := by
              have : pref = (Finset.range (idx.1 + 1)).attach.image
                  (fun j => ⟨j.1, lt_of_lt_of_le (Finset.mem_range.mp j.2) idx.isLt⟩) := by
                ext j; simp only [pref, mem_filter, mem_univ, true_and, mem_image, mem_attach,
                  Subtype.exists, mem_range]
                constructor
                · intro h; exact ⟨j.1, by omega, rfl⟩
                · rintro ⟨a, ha, rfl⟩; dsimp only; omega
              rw [this, card_image_of_injective _ (fun a b h => Subtype.ext (congrArg Fin.val h)),
                card_attach, card_range]
            rw [← hpref_card]
            apply Finset.card_le_card_of_injOn (fun j => sortedList[j.1])
            · intro j hj
              have hjle : j.1 ≤ idx.1 := (mem_filter.mp hj).2
              have hkj : key sortedList[j.1] ≤ key sortedList[idx.1] := by
                rcases eq_or_lt_of_le hjle with heq | hlt'
                · simp [heq]
                · exact List.pairwise_iff_getElem.mp hpw j.1 idx.1 j.isLt idx.isLt hlt'
              exact mem_filter.mpr ⟨mem_univ _, min_le_iff.mp (hkj.trans hstr.1)⟩
            · intro j₁ _ j₂ _ heq
              exact Fin.ext ((List.Nodup.getElem_inj_iff hnd).mp heq)
          have hmemU : sortedList[idx.1] ∈ U :=
            mem_filter.mpr ⟨mem_univ _, min_le_iff.mp hstr.1⟩
          simp only [hstr, true_and, bit, ite_true, one_mul]
          rw [perm_min_prob eL U _ hmemU]
          exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast hcard_le)
        · simp only [hstr, false_and, bit, ite_false, zero_mul]
          have : (Law.uniform (Equiv.Perm LType)).prob (fun _ => False) = 0 := by
            simp [Law.prob, bit]
          rw [this]

/-- Lemma 2.2 (`lem:choice`, Local choice):
In a band `[A, 2A)`, given a list `L` of terminals covering `S` within `c A` (`c ≥ 2`)
and having at most `N` entries within `(c J + 2) A` of each point of `S` (`J ≥ 2`, `1 ≤ N`),
there is a finite random assignment `R` mapping `S` into `L` with:
- mean movement `E[δ(v, ι(R(v)))] ≤ c A (J - 1) / ln J` for all `v ∈ S`, and
- expected image distance `E[D(R(v), R(w))] ≤ (3 b / ln J) (1 + ln(2 N))` for all `v, w ∈ S`
  with `b = δ(v, w) < A`. -/
theorem lem_choice {V T : Type} [Fintype V] [Fintype T] [Nonempty T]
    (δ : Distance V) (D : Distance T) (ι : T → V)
    (hdom : ∀ x y, D.D x y ≤ δ.D (ι x) (ι y))
    {A c J : ℝ} (hA : 0 < A) (hc : 2 ≤ c) (hJ : 2 ≤ J)
    (S : Finset V) (L : Finset T) (hL : L.Nonempty)
    (N : ℕ) (hN : 1 ≤ N)
    (hcover : ∀ v ∈ S, ∃ t ∈ L, δ.D v (ι t) ≤ c * A)
    (hlocal : ∀ v ∈ S, (L.filter fun t => δ.D v (ι t) ≤ (c * J + 2) * A).card ≤ N) :
    ∃ (Ω : Type) (_ : Fintype Ω) (μ : Law Ω) (R : Ω → V → T),
      (∀ ω v, v ∈ S → R ω v ∈ L) ∧
      (∀ v ∈ S, μ.avg (fun ω => δ.D v (ι (R ω v))) ≤ c * A * (J - 1) / Real.log J) ∧
      (∀ v ∈ S, ∀ w ∈ S, δ.D v w < A →
        μ.avg (fun ω => D.D (R ω v) (R ω w)) ≤
          (3 * δ.D v w / Real.log J) * (1 + Real.log (2 * (N : ℝ)))) := by
  have hcA : 0 < c * A := by positivity
  have hlt : c * A < c * J * A := by nlinarith
  have hlogJ : 0 < Real.log J := Real.log_pos (by linarith)
  have hdiv_eq : c * J * A / (c * A) = J := by field_simp [hcA.ne']
  let pts : Finset ℝ := (S ×ˢ L).image fun vt => δ.D vt.1 (ι vt.2)
  obtain ⟨M, hM⟩ : ∃ M : IntervalMesh (c * A) (c * J * A) pts, M = IntervalMesh.build (c * A) (c * J * A) hlt pts :=
    ⟨_, rfl⟩
  clear hM
  let LType := { t : T // t ∈ L }
  have : Nonempty LType := ⟨⟨hL.choose, hL.choose_spec⟩⟩
  obtain ⟨eL⟩ : Nonempty (LType ≃ Fin (Fintype.card LType)) := ⟨Fintype.equivFin LType⟩
  let Ω := Equiv.Perm LType × Fin M.n
  let μ : Law Ω := (Law.uniform (Equiv.Perm LType)).prod (M.logUniformLaw hcA hlt)
  let t₀ : LType := ⟨hL.choose, hL.choose_spec⟩
  let elig (v : V) (u : ℝ) : Finset LType := univ.filter fun t : LType => δ.D v (ι t.1) ≤ u
  have helig_ne : ∀ v ∈ S, ∀ i : Fin M.n, (elig v (M.lo i)).Nonempty := by
    intro v hv i
    obtain ⟨t, htL, htd⟩ := hcover v hv
    exact ⟨⟨t, htL⟩, mem_filter.mpr ⟨mem_univ _, htd.trans (M.a_le_lo i)⟩⟩
  have hex_Rsub : ∃ Rsub : Ω → V → LType,
      ∀ ω v, v ∈ S →
        δ.D v (ι (Rsub ω v).1) ≤ M.lo ω.2 ∧
        ∀ y : LType, δ.D v (ι y.1) ≤ M.lo ω.2 → (eL (ω.1 (Rsub ω v))).1 ≤ (eL (ω.1 y)).1 := by
    refine ⟨fun ω v => if hv : (elig v (M.lo ω.2)).Nonempty then
      (Finset.exists_min_image (elig v (M.lo ω.2)) (fun t => (eL (ω.1 t)).1) hv).choose else t₀,
      fun ω v hv => ?_⟩
    have hne := helig_ne v hv ω.2
    have hspec := (Finset.exists_min_image (elig v (M.lo ω.2)) (fun t => (eL (ω.1 t)).1) hne).choose_spec
    simp only [hne, dite_true]
    exact ⟨(mem_filter.mp hspec.1).2, fun y hy => hspec.2 y (mem_filter.mpr ⟨mem_univ _, hy⟩)⟩
  obtain ⟨Rsub, hRsub_spec⟩ := hex_Rsub
  let R : Ω → V → T := fun ω v => (Rsub ω v).1
  refine ⟨Ω, inferInstance, μ, R, ?_, ?_, ?_⟩
  · intro ω v _; exact (Rsub ω v).2
  · intro v hv
    calc μ.avg (fun ω => δ.D v (ι (R ω v)))
        ≤ μ.avg (fun ω => M.lo ω.2) := μ.mono fun ω => (hRsub_spec ω v hv).1
      _ = (M.logUniformLaw hcA hlt).avg M.lo := by
          dsimp only [μ]; rw [Law.prod_avg]; simp [Law.const]
      _ ≤ (c * J * A - c * A) / Real.log (c * J * A / (c * A)) := M.logUniformLaw_avg_lo_le hcA hlt
      _ = c * A * (J - 1) / Real.log J := by rw [hdiv_eq]; ring
  · intro v hv w hw hb
    let b := δ.D v w
    let Cand : Finset LType := univ.filter fun t : LType =>
      δ.D v (ι t.1) ≤ (c * J + 2) * A ∨ δ.D w (ι t.1) ≤ (c * J + 2) * A
    have hCand_card : Cand.card ≤ 2 * N := by
      let C1 : Finset LType := univ.filter fun t : LType => δ.D v (ι t.1) ≤ (c * J + 2) * A
      let C2 : Finset LType := univ.filter fun t : LType => δ.D w (ι t.1) ≤ (c * J + 2) * A
      have hsub : Cand ⊆ C1 ∪ C2 := by
        intro t ht
        rcases (mem_filter.mp ht).2 with h1 | h2
        · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _, h1⟩)
        · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _, h2⟩)
      have hc1 : C1.card ≤ N := by
        have heq : C1.card = (L.filter fun t => δ.D v (ι t) ≤ (c * J + 2) * A).card := by
          apply Finset.card_bij (fun t _ => t.1)
          · intro t ht; exact mem_filter.mpr ⟨t.2, (mem_filter.mp ht).2⟩
          · intro _ _ _ _ h; exact Subtype.ext h
          · intro t ht; exact ⟨⟨t, (mem_filter.mp ht).1⟩, mem_filter.mpr ⟨mem_univ _, (mem_filter.mp ht).2⟩, rfl⟩
        rw [heq]; exact hlocal v hv
      have hc2 : C2.card ≤ N := by
        have heq : C2.card = (L.filter fun t => δ.D w (ι t) ≤ (c * J + 2) * A).card := by
          apply Finset.card_bij (fun t _ => t.1)
          · intro t ht; exact mem_filter.mpr ⟨t.2, (mem_filter.mp ht).2⟩
          · intro _ _ _ _ h; exact Subtype.ext h
          · intro t ht; exact ⟨⟨t, (mem_filter.mp ht).1⟩, mem_filter.mpr ⟨mem_univ _, (mem_filter.mp ht).2⟩, rfl⟩
        rw [heq]; exact hlocal w hw
      calc Cand.card ≤ (C1 ∪ C2).card := card_le_card hsub
        _ ≤ C1.card + C2.card := card_union_le C1 C2
        _ ≤ N + N := Nat.add_le_add hc1 hc2
        _ = 2 * N := by omega
    let key (t : LType) : ℝ := min (δ.D v (ι t.1)) (δ.D w (ι t.1))
    let r (x y : LType) : Prop := key x < key y ∨ (key x = key y ∧ (eL x).1 ≤ (eL y).1)
    have : IsTrans LType r := ⟨fun x y z h1 h2 => by
      rcases h1 with h1 | ⟨e1, h1⟩ <;> rcases h2 with h2 | ⟨e2, h2⟩
      · exact Or.inl (h1.trans h2)
      · exact Or.inl (e2 ▸ h1)
      · exact Or.inl (e1.symm ▸ h2)
      · exact Or.inr ⟨e1.trans e2, h1.trans h2⟩⟩
    have : Std.Antisymm r := ⟨fun x y h1 h2 => by
      rcases h1 with h1 | ⟨e1, h1⟩
      · rcases h2 with h2 | ⟨e2, _⟩
        · exact (lt_asymm h1 h2).elim
        · exact (h1.ne e2.symm).elim
      · rcases h2 with h2 | ⟨_, h2⟩
        · exact (h2.ne e1.symm).elim
        · exact eL.injective (Fin.ext (le_antisymm h1 h2))⟩
    have : Std.Total r := ⟨fun x y => by
      rcases lt_trichotomy (key x) (key y) with h | h | h
      · exact Or.inl (Or.inl h)
      · rcases le_total (eL x).1 (eL y).1 with hle | hle
        · exact Or.inl (Or.inr ⟨h, hle⟩)
        · exact Or.inr (Or.inr ⟨h.symm, hle⟩)
      · exact Or.inr (Or.inl h)⟩
    obtain ⟨sortedList, hlen, hmem_sort, hnd, hpw_key⟩ :
        ∃ sortedList : List LType,
          sortedList.length = Cand.card ∧
          (∀ t, t ∈ sortedList ↔ t ∈ Cand) ∧
          sortedList.Nodup ∧
          sortedList.Pairwise (fun x y => key x ≤ key y) :=
      ⟨Cand.sort r, Finset.length_sort r, fun _ => Finset.mem_sort r, Finset.sort_nodup Cand r,
        (Finset.pairwise_sort Cand r).imp fun {x y} h => by
          rcases h with h | ⟨h, _⟩
          · exact h.le
          · exact h.le⟩
    have hinner : ∀ i : Fin M.n,
        (Law.uniform (Equiv.Perm LType)).avg (fun π => D.D (R (π, i) v) (R (π, i) w)) ≤
          3 * M.lo i * ∑ idx : Fin sortedList.length,
            bit (key sortedList[idx.1] ≤ M.lo i ∧
                 M.lo i < max (δ.D v (ι sortedList[idx.1].1)) (δ.D w (ι sortedList[idx.1].1))) *
            (1 / ((idx.1 : ℝ) + 1)) := by
      intro i
      exact perm_radius_split_le δ D ι Subtype.val hdom eL v w (M.lo i)
        (by nlinarith [M.a_le_lo i]) Cand sortedList hmem_sort hnd hpw_key
        (fun t ht => by
          apply mem_filter.mpr; refine ⟨mem_univ _, ?_⟩
          have hle := (M.lo_lt_hi i).le.trans (M.hi_le_b i)
          rcases (mem_filter.mp ht).2 with h1 | h2
          · exact Or.inl (h1.trans (by nlinarith))
          · exact Or.inr (h2.trans (by nlinarith)))
        (fun π => Rsub (π, i) v) (fun π => Rsub (π, i) w)
        (fun π => hRsub_spec (π, i) v hv) (fun π => hRsub_spec (π, i) w hw)
    calc μ.avg (fun ω => D.D (R ω v) (R ω w))
        = (M.logUniformLaw hcA hlt).avg (fun i =>
            (Law.uniform (Equiv.Perm LType)).avg fun π => D.D (R (π, i) v) (R (π, i) w)) := by
          rw [Law.prod_avg, Law.commute]
      _ ≤ (M.logUniformLaw hcA hlt).avg (fun i =>
            3 * M.lo i * ∑ idx : Fin sortedList.length,
              bit (key sortedList[idx.1] ≤ M.lo i ∧
                   M.lo i < max (δ.D v (ι sortedList[idx.1].1)) (δ.D w (ι sortedList[idx.1].1))) *
              (1 / ((idx.1 : ℝ) + 1))) :=
          (M.logUniformLaw hcA hlt).mono hinner
      _ = ∑ idx : Fin sortedList.length, (1 / ((idx.1 : ℝ) + 1)) *
            (M.logUniformLaw hcA hlt).avg (fun i =>
              3 * M.lo i * bit (key sortedList[idx.1] ≤ M.lo i ∧
                M.lo i < max (δ.D v (ι sortedList[idx.1].1)) (δ.D w (ι sortedList[idx.1].1)))) := by
          simp_rw [mul_sum]
          rw [Law.sums]
          apply sum_congr rfl; intro idx _
          rw [← Law.mul]
          congr 1; funext i; ring
      _ ≤ ∑ idx : Fin sortedList.length, (1 / ((idx.1 : ℝ) + 1)) * (3 * b / Real.log J) := by
          apply sum_le_sum; intro idx _
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          let t := sortedList[idx.1]
          let d1 := key t
          let d2 := max (δ.D v (ι t.1)) (δ.D w (ι t.1))
          have hd2_pts : d2 ∈ pts := by
            rcases max_choice (δ.D v (ι t.1)) (δ.D w (ι t.1)) with h | h <;> rw [show d2 = _ from h]
            · exact mem_image.mpr ⟨(v, t.1), mem_product.mpr ⟨hv, t.2⟩, rfl⟩
            · exact mem_image.mpr ⟨(w, t.1), mem_product.mpr ⟨hw, t.2⟩, rfl⟩
          have hdiff : d2 - d1 ≤ b := by
            have h1 := δ.tri v w (ι t.1)
            have h2 := δ.tri w v (ι t.1); rw [δ.symm w v] at h2
            simp only [d1, d2, key]
            rcases le_total (δ.D v (ι t.1)) (δ.D w (ι t.1)) with hle | hle
            · rw [min_eq_left hle, max_eq_right hle]; linarith
            · rw [min_eq_right hle, max_eq_left hle]; linarith
          have hstr := logUniform_straddle_le M hcA hlt (d₁ := d1) (d₂ := d2) min_le_max hd2_pts
          rw [hdiv_eq] at hstr
          exact hstr.trans (div_le_div_of_nonneg_right (by linarith) hlogJ.le)
      _ = (3 * b / Real.log J) * ∑ idx : Fin sortedList.length, (1 : ℝ) / ((idx.1 : ℝ) + 1) := by
          rw [← sum_mul, mul_comm]
      _ ≤ (3 * b / Real.log J) * (1 + Real.log (2 * (N : ℝ))) := by
          have hb0 : 0 ≤ b := δ.pos v w
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          by_cases hlen0 : sortedList.length = 0
          · have hz : ∑ idx : Fin sortedList.length, (1 : ℝ) / ((idx.1 : ℝ) + 1) = 0 :=
              Finset.sum_eq_zero fun idx _ => (Nat.not_lt_zero idx.1 (hlen0 ▸ idx.isLt)).elim
            rw [hz]
            have h2N : (1 : ℝ) ≤ 2 * (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ 2 * N)
            linarith [Real.log_nonneg h2N]
          · have hlen1 : 1 ≤ sortedList.length := Nat.pos_of_ne_zero hlen0
            calc ∑ idx : Fin sortedList.length, (1 : ℝ) / ((idx.1 : ℝ) + 1)
                ≤ 1 + Real.log (sortedList.length : ℝ) := harmonic_le_one_add_log _ hlen1
              _ ≤ 1 + Real.log (2 * (N : ℝ)) := by
                  have hle : (sortedList.length : ℝ) ≤ 2 * (N : ℝ) := by
                    rw [hlen]; exact_mod_cast hCand_card
                  linarith [Real.log_le_log (by exact_mod_cast hlen1) hle]

end LocalChoice

/-! ### Quantitative coefficient bound and Eq. `(eq:general)`: `I ≤ O(F(k)) P` -/

/-- For `z ≥ 0`, `J = max(2, log₂(2 + z))`, and `N ≤ C_n (1 + z) (1 + J)`,
both coefficients in Lemma 2.2 are `O(F(z))`. -/
theorem local_choice_coeff_bound {z c : ℝ} (hz : 0 ≤ z) (hc : 2 ≤ c)
    {C_n : ℝ} (hCn : 1 ≤ C_n) {N : ℕ} (hN : 1 ≤ N)
    (hN_le : (N : ℝ) ≤ C_n * (1 + z) * (1 + max 2 (Real.logb 2 (2 + z)))) :
    let J := max 2 (Real.logb 2 (2 + z))
    c * (J - 1) / Real.log J ≤ 4 * c * F z ∧
    (3 / Real.log J) * (1 + Real.log (2 * (N : ℝ))) ≤ 36 * (1 + Real.log C_n) * F z := by
  intro J
  have hu : 1 ≤ Real.logb 2 (2 + z) := logb_two_ge_one (by linarith)
  have hJ2 : 2 ≤ J := le_max_left _ _
  have hJpos : 0 < J := by linarith
  have hlogJ : 0 < Real.log J := Real.log_pos (by linarith)
  have hln2 : (1 / 2 : ℝ) ≤ Real.log 2 := half_le_log_two
  have hln2_lt : Real.log 2 < 1 := by
    have h2e : (2 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    calc Real.log 2 < Real.log (Real.exp 1) := Real.log_lt_log (by norm_num) h2e
      _ = 1 := Real.log_exp 1
  have hJ_over_log : J / Real.log J ≤ 4 * F z := by
    have hF1 : 1 ≤ F z := F_ge_one hz
    by_cases hsmall : Real.logb 2 (2 + z) ≤ 2
    · have hJeq : J = 2 := max_eq_left hsmall
      rw [hJeq]
      calc (2 : ℝ) / Real.log 2 ≤ 2 / (1 / 2) :=
            div_le_div_of_nonneg_left (by norm_num) (by norm_num) hln2
        _ = 4 := by norm_num
        _ ≤ 4 * F z := by linarith
    · push Not at hsmall
      have hJeq : J = Real.logb 2 (2 + z) := max_eq_right hsmall.le
      rw [hJeq]
      set u := Real.logb 2 (2 + z)
      have hlogu_pos : 0 < Real.log u := Real.log_pos (by linarith)
      have hden : Real.logb 2 (2 + u) ≤ 4 * Real.log u := by
        have h2u : 2 + u ≤ 2 * u := by linarith
        have hlog2u : Real.log (2 + u) ≤ Real.log (2 * u) := Real.log_le_log (by linarith) h2u
        rw [Real.log_mul (by norm_num) (by linarith)] at hlog2u
        have hlogu : Real.log 2 ≤ Real.log u := Real.log_le_log (by norm_num) hsmall.le
        have hnum : Real.log (2 + u) ≤ 2 * Real.log u := by linarith
        rw [Real.logb]
        calc Real.log (2 + u) / Real.log 2
            ≤ (2 * Real.log u) / (1 / 2) :=
              div_le_div₀ (by linarith) hnum (by norm_num) hln2
          _ = 4 * Real.log u := by ring
      have hden_pos : 0 < Real.logb 2 (2 + u) := lt_of_lt_of_le zero_lt_one (logb_two_ge_one (by linarith))
      have hdiv : u / Real.log u ≤ 4 * (u / Real.logb 2 (2 + u)) := by
        rw [mul_div_assoc', div_le_div_iff₀ hlogu_pos hden_pos]
        nlinarith
      have hFdef : F z = 1 + u / Real.logb 2 (2 + u) := rfl
      linarith
  constructor
  · calc c * (J - 1) / Real.log J
        ≤ c * J / Real.log J := by
          apply div_le_div_of_nonneg_right _ hlogJ.le
          nlinarith
      _ = c * (J / Real.log J) := by ring
      _ ≤ c * (4 * F z) := mul_le_mul_of_nonneg_left hJ_over_log (by linarith)
      _ = 4 * c * F z := by ring
  · have hlogCn : 0 ≤ Real.log C_n := Real.log_nonneg hCn
    have h1z : 1 + z ≤ 2 + z := by linarith
    have hlog_1z : Real.log (1 + z) ≤ J := by
      have h1 : Real.log (1 + z) ≤ Real.log (2 + z) := Real.log_le_log (by linarith) h1z
      have h2 : Real.log (2 + z) = Real.log 2 * Real.logb 2 (2 + z) := by
        rw [Real.logb]; field_simp [(by linarith : Real.log 2 ≠ 0)]
      have h3 : Real.logb 2 (2 + z) ≤ J := le_max_right _ _
      nlinarith
    have hlog_1J : Real.log (1 + J) ≤ J := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1 + J by linarith)
      linarith
    have h2N_le : 2 * (N : ℝ) ≤ 2 * C_n * (1 + z) * (1 + J) := by linarith
    have hlog2N : Real.log (2 * (N : ℝ)) ≤ Real.log 2 + Real.log C_n + J + J := by
      calc Real.log (2 * (N : ℝ))
          ≤ Real.log (2 * C_n * (1 + z) * (1 + J)) :=
            Real.log_le_log (by positivity) h2N_le
        _ = Real.log 2 + Real.log C_n + Real.log (1 + z) + Real.log (1 + J) := by
            rw [Real.log_mul (by positivity) (by positivity),
              Real.log_mul (by positivity) (by positivity),
              Real.log_mul (by positivity) (by positivity)]
        _ ≤ Real.log 2 + Real.log C_n + J + J := by linarith
    have hnum : 1 + Real.log (2 * (N : ℝ)) ≤ 3 * (1 + Real.log C_n) * J := by
      have h12 : 1 + Real.log 2 ≤ J := by linarith
      nlinarith
    calc (3 / Real.log J) * (1 + Real.log (2 * (N : ℝ)))
        ≤ (3 / Real.log J) * (3 * (1 + Real.log C_n) * J) :=
          mul_le_mul_of_nonneg_left hnum (by positivity)
      _ = 9 * (1 + Real.log C_n) * (J / Real.log J) := by ring
      _ ≤ 9 * (1 + Real.log C_n) * (4 * F z) :=
          mul_le_mul_of_nonneg_left hJ_over_log (by positivity)
      _ = 36 * (1 + Real.log C_n) * F z := by ring

/-- Product of finitely many finite probability laws. -/
def piLaw {ι : Type} [DecidableEq ι] [Fintype ι] (Ω : ι → Type) [∀ i, Fintype (Ω i)]
    (μ : ∀ i, Law (Ω i)) : Law (∀ i, Ω i) where
  w ω := ∏ i, (μ i).w (ω i)
  pos ω := prod_nonneg fun i _ => (μ i).pos (ω i)
  total := by rw [← Fintype.prod_sum]; exact prod_eq_one fun i _ => (μ i).total

/-- Helper: product of finitely many finite probability laws preserves single-coordinate expectations. -/
theorem piLaw_marginal {ι : Type} [DecidableEq ι] [Fintype ι] (Ω : ι → Type) [∀ i, Fintype (Ω i)]
    (μ : ∀ i, Law (Ω i)) (i₀ : ι) (g : Ω i₀ → ℝ) :
    (piLaw Ω μ).avg (fun ω => g (ω i₀)) = (μ i₀).avg g := by
  simp only [Law.avg, piLaw]
  let Ff : ∀ i, Ω i → ℝ := fun i x => if h : i = i₀ then (μ i).w x * g (h ▸ x) else (μ i).w x
  have hfact : ∀ ω : ∀ i, Ω i, (∏ i, (μ i).w (ω i)) * g (ω i₀) = ∏ i, Ff i (ω i) := by
    intro ω
    rw [← Finset.mul_prod_erase univ (fun i => (μ i).w (ω i)) (mem_univ i₀),
      ← Finset.mul_prod_erase univ (fun i => Ff i (ω i)) (mem_univ i₀)]
    have h1 : Ff i₀ (ω i₀) = (μ i₀).w (ω i₀) * g (ω i₀) := by simp [Ff]
    have h2 : ∏ i ∈ univ.erase i₀, Ff i (ω i) = ∏ i ∈ univ.erase i₀, (μ i).w (ω i) :=
      prod_congr rfl fun i hi => by simp [Ff, (mem_erase.mp hi).1]
    rw [h1, h2]; ring
  simp_rw [hfact]
  rw [← Fintype.prod_sum Ff, ← Finset.mul_prod_erase univ _ (mem_univ i₀)]
  have hother : ∏ i ∈ univ.erase i₀, ∑ x : Ω i, Ff i x = 1 := by
    apply prod_eq_one; intro i hi
    have hne : i ≠ i₀ := (mem_erase.mp hi).1
    simp only [Ff, hne, dite_false]
    exact (μ i).total
  rw [hother, mul_one]
  simp [Ff]

/-- Equation `(eq:general)`: general `O(F(k))` rounding bound `I ≤ 432 * F(k) * P`. -/
theorem general_bound (inst : ZeroExtInstance) :
    inst.optI ≤ 432 * F (Fintype.card inst.T : ℝ) * inst.optP := by
  let k : ℕ := Fintype.card inst.T
  have hk1 : 1 ≤ k := Fintype.card_pos
  have hk0 : (0 : ℝ) ≤ (k : ℝ) := by positivity
  have hfeas : ∀ ρ : Distance inst.V, inst.IsMetric ρ →
      inst.optI ≤ 432 * F (k : ℝ) * inst.metricCost ρ := by
    intro ρ hρ
    let J : ℝ := max 2 (Real.logb 2 (2 + (k : ℝ)))
    have hJ2 : 2 ≤ J := le_max_left _ _
    have hcoeff := local_choice_coeff_bound hk0 (c := 2) le_rfl (C_n := 1) le_rfl hk1
      (by nlinarith [show (2 : ℝ) ≤ J from hJ2])
    let B : ℝ := 36 * F (k : ℝ)
    have hB1 : 1 ≤ B := by linarith [F_ge_one hk0]
    let bandSet (θ : ℝ) (j : ℤ) : Finset inst.V :=
      univ.filter fun v => 0 < height ρ inst.ι v ∧ bandIdx (height ρ inst.ι) θ v = j
    have hband_choice : ∀ θ : ℝ, ∀ j : ℤ,
        ∃ (Ω : Type) (_ : Fintype Ω) (μ : Law Ω) (R : Ω → inst.V → inst.T),
          (∀ v ∈ bandSet θ j, μ.avg (fun ω => ρ.D v (inst.ι (R ω v))) ≤
            B * (2 : ℝ) ^ ((j : ℝ) + θ)) ∧
          (∀ v ∈ bandSet θ j, ∀ w ∈ bandSet θ j, ρ.D v w < (2 : ℝ) ^ ((j : ℝ) + θ) →
            μ.avg (fun ω => inst.D.D (R ω v) (R ω w)) ≤ B * ρ.D v w) := by
      intro θ j
      let A : ℝ := (2 : ℝ) ^ ((j : ℝ) + θ)
      have hA : 0 < A := Real.rpow_pos_of_pos (by norm_num) _
      obtain ⟨Ω, hF, μ, R, _, hmov, hpair⟩ := lem_choice ρ inst.D inst.ι
        (fun x y => (hρ x y).ge) hA le_rfl hJ2 (bandSet θ j) univ univ_nonempty k hk1
        (fun v hv => by
          obtain ⟨hpos_v, hj_v⟩ := (mem_filter.mp hv).2
          obtain ⟨t, ht⟩ := exists_nearest_terminal ρ inst.ι v
          have hlt2 := (bandScale_bounds hpos_v θ).2
          have hsc : bandScale (height ρ inst.ι) θ v = A := by simp [bandScale, hj_v, A]
          rw [hsc] at hlt2
          exact ⟨t, mem_univ t, by linarith⟩)
        (fun v _ => (card_le_card (filter_subset _ _)).trans_eq (by simp [k]))
      refine ⟨Ω, hF, μ, R, ?_, ?_⟩
      · intro v hv
        have h1 := hmov v hv
        have h2 : 2 * A * (J - 1) / Real.log J = A * (2 * (J - 1) / Real.log J) := by ring
        rw [h2] at h1
        have h3 : 2 * (J - 1) / Real.log J ≤ B := by
          have := hcoeff.1
          dsimp only [B, J] at *; linarith [F_pos hk0]
        nlinarith [hA]
      · intro v hv w hw hltA
        have h1 := hpair v hv w hw hltA
        have h2 : (3 * ρ.D v w / Real.log J) * (1 + Real.log (2 * (k : ℝ))) =
            ((3 / Real.log J) * (1 + Real.log (2 * (k : ℝ)))) * ρ.D v w := by ring
        rw [h2] at h1
        have h3 : (3 / Real.log J) * (1 + Real.log (2 * (k : ℝ))) ≤ B := by
          have := hcoeff.2
          simp only [Real.log_one, add_zero] at this
          dsimp only [B, J] at *; linarith [F_pos hk0]
        exact h1.trans (mul_le_mul_of_nonneg_right h3 (ρ.pos v w))
    let usedBands (θ : ℝ) : Finset ℤ :=
      (univ.filter fun v : inst.V => 0 < height ρ inst.ι v).image (bandIdx (height ρ inst.ι) θ)
    have hshift : ∀ θ : ℝ, ∃ (Ω : Type) (_ : Fintype Ω) (μ : Law Ω) (R : Ω → inst.V → inst.T),
        (∀ ω v, height ρ inst.ι v = 0 → ρ.D v (inst.ι (R ω v)) = 0) ∧
        (∀ v, 0 < height ρ inst.ι v →
          μ.avg (fun ω => ρ.D v (inst.ι (R ω v))) ≤ B * bandScale (height ρ inst.ι) θ v) ∧
        (∀ v w, 0 < height ρ inst.ι v → 0 < height ρ inst.ι w →
          bandIdx (height ρ inst.ι) θ v = bandIdx (height ρ inst.ι) θ w →
          ρ.D v w < bandScale (height ρ inst.ι) θ v →
          μ.avg (fun ω => inst.D.D (R ω v) (R ω w)) ≤ B * ρ.D v w) := by
      intro θ
      choose ΩB hFB μB RB hmovB hpairB using hband_choice θ
      let _ : ∀ j : { j : ℤ // j ∈ usedBands θ }, Fintype (ΩB j.1) := fun j => hFB j.1
      let Ωtot := ∀ j : { j : ℤ // j ∈ usedBands θ }, ΩB j.1
      let μtot : Law Ωtot := piLaw (fun j : { j : ℤ // j ∈ usedBands θ } => ΩB j.1) (fun j => μB j.1)
      let Rtot : Ωtot → inst.V → inst.T := fun ω v =>
        if hv : 0 < height ρ inst.ι v then
          let jv : { j : ℤ // j ∈ usedBands θ } :=
            ⟨bandIdx (height ρ inst.ι) θ v, mem_image.mpr ⟨v, mem_filter.mpr ⟨mem_univ _, hv⟩, rfl⟩⟩
          RB jv.1 (ω jv) v
        else
          (exists_nearest_terminal ρ inst.ι v).choose
      refine ⟨Ωtot, inferInstance, μtot, Rtot, ?_, ?_, ?_⟩
      · intro ω v hz
        have hnot : ¬ (0 < height ρ inst.ι v) := by linarith
        simp only [Rtot, hnot, dite_false]
        exact (exists_nearest_terminal ρ inst.ι v).choose_spec.trans hz
      · intro v hv
        let jv : { j : ℤ // j ∈ usedBands θ } :=
          ⟨bandIdx (height ρ inst.ι) θ v, mem_image.mpr ⟨v, mem_filter.mpr ⟨mem_univ _, hv⟩, rfl⟩⟩
        have hEq : μtot.avg (fun ω => ρ.D v (inst.ι (Rtot ω v))) =
            (μB jv.1).avg (fun x => ρ.D v (inst.ι (RB jv.1 x v))) := by
          have hfun : (fun ω : Ωtot => ρ.D v (inst.ι (Rtot ω v))) =
              fun ω : Ωtot => (fun x => ρ.D v (inst.ι (RB jv.1 x v))) (ω jv) := by
            funext ω; simp [Rtot, hv, jv]
          rw [hfun]
          dsimp only [μtot]
          exact piLaw_marginal (fun j : { j : ℤ // j ∈ usedBands θ } => ΩB j.1)
            (fun j => μB j.1) jv (fun x => ρ.D v (inst.ι (RB jv.1 x v)))
        rw [hEq]
        exact hmovB jv.1 v (mem_filter.mpr ⟨mem_univ _, hv, rfl⟩)
      · intro v w hv hw hsame hltA
        let jv : { j : ℤ // j ∈ usedBands θ } :=
          ⟨bandIdx (height ρ inst.ι) θ v, mem_image.mpr ⟨v, mem_filter.mpr ⟨mem_univ _, hv⟩, rfl⟩⟩
        let jw : { j : ℤ // j ∈ usedBands θ } :=
          ⟨bandIdx (height ρ inst.ι) θ w, mem_image.mpr ⟨w, mem_filter.mpr ⟨mem_univ _, hw⟩, rfl⟩⟩
        have hjw_eq : jw = jv := Subtype.ext hsame.symm
        have hEq : μtot.avg (fun ω => inst.D.D (Rtot ω v) (Rtot ω w)) =
            (μB jv.1).avg (fun x => inst.D.D (RB jv.1 x v) (RB jv.1 x w)) := by
          have hfun : (fun ω : Ωtot => inst.D.D (Rtot ω v) (Rtot ω w)) =
              fun ω : Ωtot => (fun x => inst.D.D (RB jv.1 x v) (RB jv.1 x w)) (ω jv) := by
            funext ω
            have hv' : Rtot ω v = RB jv.1 (ω jv) v := by simp [Rtot, hv, jv]
            have hw' : Rtot ω w = RB jv.1 (ω jv) w := by
              have h0 : Rtot ω w = RB jw.1 (ω jw) w := by simp [Rtot, hw, jw]
              rw [h0, hjw_eq]
            rw [hv', hw']
          rw [hfun]
          dsimp only [μtot]
          exact piLaw_marginal (fun j : { j : ℤ // j ∈ usedBands θ } => ΩB j.1)
            (fun j => μB j.1) jv (fun x => inst.D.D (RB jv.1 x v) (RB jv.1 x w))
        rw [hEq]
        exact hpairB jv.1 v (mem_filter.mpr ⟨mem_univ _, hv, rfl⟩) w
          (mem_filter.mpr ⟨mem_univ _, hw, hsame.symm⟩) hltA
    choose ΩS hFS μS RS hzS hmS hpS using hshift
    let _ : ∀ θ, Fintype (ΩS θ) := hFS
    obtain ⟨Γ, hFΓ, μΓ, assign, hfix, hdist⟩ :=
      lem_band ρ inst.D inst.ι (fun x y => (hρ x y).ge) inst.D_pos B hB1 ΩS μS RS hzS hmS hpS
    have h1 := inst.optI_le_expected_edges μΓ assign hfix
    have h2 : inst.edgeObj (fun u v => μΓ.avg fun γ => inst.D.D (assign γ u) (assign γ v)) ≤
        inst.edgeObj (fun u v => (12 * B) * ρ.D u v) :=
      inst.edgeObj_mono fun u v _ => hdist u v
    have h3 : inst.edgeObj (fun u v => (12 * B) * ρ.D u v) = (12 * B) * inst.metricCost ρ := by
      simp only [ZeroExtInstance.metricCost, ZeroExtInstance.edgeObj]
      have : ∀ u v, inst.w u v * (12 * B * ρ.D u v) = 12 * B * (inst.w u v * ρ.D u v) := fun _ _ => by ring
      simp_rw [this, ← mul_sum]
      ring
    have h4 : 12 * B = 432 * F (k : ℝ) := by dsimp [B]; ring
    linarith
  have hC0 : 0 < 432 * F (k : ℝ) := by linarith [F_pos hk0]
  rw [← div_le_iff₀' hC0]
  apply le_csInf inst.optP_nonempty
  rintro _ ⟨ρ, hρ, rfl⟩
  exact (div_le_iff₀' hC0).mpr (hfeas ρ hρ)

end ZeroExt
