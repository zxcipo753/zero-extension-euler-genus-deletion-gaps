module
public import ZeroExt.Law
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.Calculus.MeanValue

@[expose] public section
noncomputable section
namespace ZeroExt
open Finset
open scoped Classical

variable {T V : Type} [Fintype T] [Fintype V]

/-! ### Earthmover distance (couplings) -/

/-- A coupling (transport plan) between two finite probability laws `μ` and `ν`. -/
structure Plan (μ ν : Law T) where
  law : Law (T × T)
  fst : ∀ x, ∑ y : T, law.w (x, y) = μ.w x
  snd : ∀ y, ∑ x : T, law.w (x, y) = ν.w y

namespace Plan

def cost {μ ν : Law T} (π : Plan μ ν) (d : Distance T) : ℝ :=
  π.law.avg fun xy => d.D xy.1 xy.2

theorem cost_nonneg {μ ν : Law T} (π : Plan μ ν) (d : Distance T) :
    0 ≤ π.cost d :=
  π.law.lower fun xy => d.pos xy.1 xy.2

def prod (μ ν : Law T) : Plan μ ν where
  law := μ.prod ν
  fst x := by simp [Law.prod, ← mul_sum, ν.total]
  snd y := by simp [Law.prod, ← sum_mul, μ.total]

def refl (μ : Law T) : Plan μ μ where
  law :=
    { w := fun xy => if xy.1 = xy.2 then μ.w xy.1 else 0
      pos := fun xy => by split; exact μ.pos _; norm_num
      total := by
        rw [Fintype.sum_prod_type]
        simp [μ.total] }
  fst x := by simp
  snd y := by simp

theorem refl_cost (μ : Law T) (d : Distance T) : (Plan.refl μ).cost d = 0 := by
  simp only [cost, refl, Law.avg, Fintype.sum_prod_type]
  apply sum_eq_zero; intro x _
  apply sum_eq_zero; intro y _
  split_ifs with h
  · subst h; simp [d.refl]
  · simp

def symm {μ ν : Law T} (π : Plan μ ν) : Plan ν μ where
  law :=
    { w := fun xy => π.law.w (xy.2, xy.1)
      pos := fun xy => π.law.pos (xy.2, xy.1)
      total := by
        rw [Fintype.sum_prod_type, sum_comm, ← Fintype.sum_prod_type]
        exact π.law.total }
  fst x := π.snd x
  snd y := π.fst y

theorem symm_cost {μ ν : Law T} (π : Plan μ ν) (d : Distance T) :
    π.symm.cost d = π.cost d := by
  simp only [cost, symm, Law.avg, Fintype.sum_prod_type]
  rw [sum_comm]
  apply sum_congr rfl; intro x _
  apply sum_congr rfl; intro y _
  rw [d.symm]

/-- Glue two transport plans with a common middle marginal by conditionally independent sampling. -/
def glue {μ ρ ν : Law T} (π₁ : Plan μ ρ) (π₂ : Plan ρ ν) : Plan μ ν where
  law :=
    { w := fun xz => ∑ y : T, if ρ.w y = 0 then 0 else π₁.law.w (xz.1, y) * π₂.law.w (y, xz.2) / ρ.w y
      pos := fun xz => sum_nonneg fun y _ => by
        split_ifs
        · exact le_rfl
        · exact div_nonneg (mul_nonneg (π₁.law.pos _) (π₂.law.pos _)) (ρ.pos y)
      total := by
        rw [Fintype.sum_prod_type]
        have hsum : ∀ x, ∑ z : T, ∑ y : T,
            (if ρ.w y = 0 then 0 else π₁.law.w (x, y) * π₂.law.w (y, z) / ρ.w y) = μ.w x := by
          intro x
          rw [sum_comm]
          have inner : ∀ y : T, ∑ z : T,
              (if ρ.w y = 0 then 0 else π₁.law.w (x, y) * π₂.law.w (y, z) / ρ.w y) = π₁.law.w (x, y) := by
            intro y
            by_cases hy : ρ.w y = 0
            · simp only [hy, ite_true, sum_const_zero]
              have hle : π₁.law.w (x, y) ≤ ∑ x' : T, π₁.law.w (x', y) :=
                single_le_sum (fun x' _ => π₁.law.pos (x', y)) (mem_univ x)
              rw [π₁.snd y, hy] at hle
              exact (le_antisymm hle (π₁.law.pos (x, y))).symm
            · simp only [hy, ite_false]
              rw [← sum_div, ← mul_sum, π₂.fst y, mul_div_cancel_right₀ _ hy]
          simp_rw [inner]
          exact π₁.fst x
        simp_rw [hsum]
        exact μ.total }
  fst x := by
    rw [sum_comm]
    have inner : ∀ y : T, ∑ z : T,
        (if ρ.w y = 0 then 0 else π₁.law.w (x, y) * π₂.law.w (y, z) / ρ.w y) = π₁.law.w (x, y) := by
      intro y
      by_cases hy : ρ.w y = 0
      · simp only [hy, ite_true, sum_const_zero]
        have hle : π₁.law.w (x, y) ≤ ∑ x' : T, π₁.law.w (x', y) :=
          single_le_sum (fun x' _ => π₁.law.pos (x', y)) (mem_univ x)
        rw [π₁.snd y, hy] at hle
        exact (le_antisymm hle (π₁.law.pos (x, y))).symm
      · simp only [hy, ite_false]
        rw [← sum_div, ← mul_sum, π₂.fst y, mul_div_cancel_right₀ _ hy]
    simp_rw [inner]
    exact π₁.fst x
  snd z := by
    rw [sum_comm]
    have inner : ∀ y : T, ∑ x : T,
        (if ρ.w y = 0 then 0 else π₁.law.w (x, y) * π₂.law.w (y, z) / ρ.w y) = π₂.law.w (y, z) := by
      intro y
      by_cases hy : ρ.w y = 0
      · simp only [hy, ite_true, sum_const_zero]
        have hle : π₂.law.w (y, z) ≤ ∑ z' : T, π₂.law.w (y, z') :=
          single_le_sum (fun z' _ => π₂.law.pos (y, z')) (mem_univ z)
        rw [π₂.fst y, hy] at hle
        exact (le_antisymm hle (π₂.law.pos (y, z))).symm
      · simp only [hy, ite_false]
        rw [← sum_div, ← sum_mul, π₁.snd y, mul_div_cancel_left₀ _ hy]
    simp_rw [inner]
    exact π₂.snd z

theorem glue_cost_le {μ ρ ν : Law T} (π₁ : Plan μ ρ) (π₂ : Plan ρ ν) (d : Distance T) :
    (π₁.glue π₂).cost d ≤ π₁.cost d + π₂.cost d := by
  simp only [cost, glue, Law.avg, Fintype.sum_prod_type]
  have htri : ∀ x z, (∑ y : T, if ρ.w y = 0 then 0 else π₁.law.w (x, y) * π₂.law.w (y, z) / ρ.w y) * d.D x z ≤
      ∑ y : T, (if ρ.w y = 0 then 0 else π₁.law.w (x, y) * π₂.law.w (y, z) / ρ.w y) * (d.D x y + d.D y z) := by
    intro x z
    rw [sum_mul]
    apply sum_le_sum; intro y _
    apply mul_le_mul_of_nonneg_left (d.tri x y z)
    split_ifs
    · exact le_rfl
    · exact div_nonneg (mul_nonneg (π₁.law.pos _) (π₂.law.pos _)) (ρ.pos y)
  calc ∑ x : T, ∑ z : T, (∑ y : T, if ρ.w y = 0 then 0 else π₁.law.w (x, y) * π₂.law.w (y, z) / ρ.w y) * d.D x z
      ≤ ∑ x : T, ∑ z : T, ∑ y : T,
          (if ρ.w y = 0 then 0 else π₁.law.w (x, y) * π₂.law.w (y, z) / ρ.w y) * (d.D x y + d.D y z) :=
        sum_le_sum fun x _ => sum_le_sum fun z _ => htri x z
    _ = (∑ x : T, ∑ z : T, ∑ y : T,
          (if ρ.w y = 0 then 0 else π₁.law.w (x, y) * π₂.law.w (y, z) / ρ.w y) * d.D x y) +
        (∑ x : T, ∑ z : T, ∑ y : T,
          (if ρ.w y = 0 then 0 else π₁.law.w (x, y) * π₂.law.w (y, z) / ρ.w y) * d.D y z) := by
        simp_rw [mul_add, sum_add_distrib]
    _ = (∑ x : T, ∑ y : T, π₁.law.w (x, y) * d.D x y) +
        (∑ y : T, ∑ z : T, π₂.law.w (y, z) * d.D y z) := by
        congr 1
        · apply sum_congr rfl; intro x _
          rw [sum_comm]
          apply sum_congr rfl; intro y _
          rw [← sum_mul]
          congr 1
          by_cases hy : ρ.w y = 0
          · simp only [hy, ite_true, sum_const_zero]
            have hle : π₁.law.w (x, y) ≤ ∑ x' : T, π₁.law.w (x', y) :=
              single_le_sum (fun x' _ => π₁.law.pos (x', y)) (mem_univ x)
            rw [π₁.snd y, hy] at hle
            exact (le_antisymm hle (π₁.law.pos (x, y))).symm
          · simp only [hy, ite_false]
            rw [← sum_div, ← mul_sum, π₂.fst y, mul_div_cancel_right₀ _ hy]
        · rw [sum_comm]
          trans (∑ z : T, ∑ y : T, π₂.law.w (y, z) * d.D y z)
          · apply sum_congr rfl; intro z _
            rw [sum_comm]
            apply sum_congr rfl; intro y _
            rw [← sum_mul]
            congr 1
            by_cases hy : ρ.w y = 0
            · simp only [hy, ite_true, sum_const_zero]
              have hle : π₂.law.w (y, z) ≤ ∑ z' : T, π₂.law.w (y, z') :=
                single_le_sum (fun z' _ => π₂.law.pos (y, z')) (mem_univ z)
              rw [π₂.fst y, hy] at hle
              exact (le_antisymm hle (π₂.law.pos (y, z))).symm
            · simp only [hy, ite_false]
              rw [← sum_div, ← sum_mul, π₁.snd y, mul_div_cancel_left₀ _ hy]
          · exact sum_comm

/-- Convex mixture of a family of plans weighted by a finite law `α`. -/
def mix {ι : Type} [Fintype ι] (α : Law ι) {μ ν : ι → Law T}
    (π : ∀ i, Plan (μ i) (ν i)) :
    Plan (α.bind μ) (α.bind ν) where
  law := α.bind (fun i => (π i).law)
  fst x := by
    simp only [Law.bind, Law.avg]
    rw [sum_comm]
    apply sum_congr rfl; intro i _
    rw [← mul_sum, (π i).fst x]
  snd y := by
    simp only [Law.bind, Law.avg]
    rw [sum_comm]
    apply sum_congr rfl; intro i _
    rw [← mul_sum, (π i).snd y]

theorem mix_cost {ι : Type} [Fintype ι] (α : Law ι) {μ ν : ι → Law T}
    (π : ∀ i, Plan (μ i) (ν i)) (d : Distance T) :
    (Plan.mix α π).cost d = α.avg fun i => (π i).cost d := by
  simp [cost, mix]

/-- Pushing a plan forward along a map `φ : T → T`. -/
def push {μ ν : Law T} (π : Plan μ ν) (φ : T → T) : Plan (μ.map φ) (ν.map φ) where
  law := π.law.map (fun xy => (φ xy.1, φ xy.2))
  fst x := by
    simp only [Law.map]
    have hfib := Finset.sum_fiberwise_of_maps_to
      (s := univ.filter (fun xy : T × T => φ xy.1 = x)) (t := (univ : Finset T))
      (g := fun xy : T × T => φ xy.2) (f := π.law.w) (fun _ _ => mem_univ _)
    have hEq : ∑ y : T, ∑ xy ∈ univ.filter (fun xy : T × T => (φ xy.1, φ xy.2) = (x, y)), π.law.w xy =
        ∑ xy ∈ univ.filter (fun xy : T × T => φ xy.1 = x), π.law.w xy := by
      rw [← hfib]
      apply sum_congr rfl; intro y _
      apply sum_congr _ (fun _ _ => rfl)
      ext ⟨a, b⟩; simp [Prod.mk.injEq]
    rw [hEq]
    have hprod : univ.filter (fun xy : T × T => φ xy.1 = x) =
        (univ.filter (fun a : T => φ a = x)) ×ˢ (univ : Finset T) := by
      ext ⟨a, b⟩; simp
    rw [hprod, sum_product]
    apply sum_congr rfl; intro a _
    exact π.fst a
  snd y := by
    simp only [Law.map]
    have hfib := Finset.sum_fiberwise_of_maps_to
      (s := univ.filter (fun xy : T × T => φ xy.2 = y)) (t := (univ : Finset T))
      (g := fun xy : T × T => φ xy.1) (f := π.law.w) (fun _ _ => mem_univ _)
    have hEq : ∑ x : T, ∑ xy ∈ univ.filter (fun xy : T × T => (φ xy.1, φ xy.2) = (x, y)), π.law.w xy =
        ∑ xy ∈ univ.filter (fun xy : T × T => φ xy.2 = y), π.law.w xy := by
      rw [← hfib]
      apply sum_congr rfl; intro x _
      apply sum_congr _ (fun _ _ => rfl)
      ext ⟨a, b⟩; simp [Prod.mk.injEq, and_comm]
    rw [hEq]
    have hprod : univ.filter (fun xy : T × T => φ xy.2 = y) =
        (univ : Finset T) ×ˢ (univ.filter (fun b : T => φ b = y)) := by
      ext ⟨a, b⟩; simp
    rw [hprod, sum_product, sum_comm]
    apply sum_congr rfl; intro b _
    exact π.snd b

theorem push_cost {μ ν : Law T} (π : Plan μ ν) (φ : T → T) (d : Distance T) :
    (π.push φ).cost d = π.law.avg fun xy => d.D (φ xy.1) (φ xy.2) := by
  simp [cost, push]

/-- Any 1-Lipschitz function gives a lower bound on every coupling's cost. -/
theorem test {μ ν : Law T} (π : Plan μ ν) (d : Distance T)
    (f : T → ℝ) (hf : d.Lip f) : |μ.avg f - ν.avg f| ≤ π.cost d := by
  have hμ : μ.avg f = π.law.avg fun xy => f xy.1 := by
    simp only [Law.avg, Fintype.sum_prod_type]
    apply sum_congr rfl; intro x _
    rw [← sum_mul, π.fst x]
  have hν : ν.avg f = π.law.avg fun xy => f xy.2 := by
    simp only [Law.avg, Fintype.sum_prod_type]
    rw [sum_comm]
    apply sum_congr rfl; intro y _
    rw [← sum_mul, π.snd y]
  rw [hμ, hν, ← Law.sub]
  exact (π.law.absAvg _).trans (π.law.mono fun xy => hf xy.1 xy.2)

theorem atom_cost {x y : T} (π : Plan (Law.atom x) (Law.atom y)) (d : Distance T) :
    π.cost d = d.D x y := by
  have hw : ∀ a b : T, π.law.w (a, b) = if a = x ∧ b = y then 1 else 0 := by
    intro a b
    by_cases hax : a = x
    · subst hax
      by_cases hby : b = y
      · subst hby
        have hsum := π.fst a
        have hzero : ∀ b' : T, b' ≠ b → π.law.w (a, b') = 0 := by
          intro b' hb'
          have hle : π.law.w (a, b') ≤ ∑ a' : T, π.law.w (a', b') :=
            single_le_sum (fun a' _ => π.law.pos (a', b')) (mem_univ a)
          rw [π.snd b'] at hle
          simp only [Law.atom, hb'.symm, ite_false] at hle
          exact le_antisymm hle (π.law.pos (a, b'))
        rw [sum_eq_single b (fun b' _ hb' => hzero b' hb') (fun h => (h (mem_univ b)).elim)] at hsum
        simpa [Law.atom] using hsum
      · simp only [hby, and_false, ite_false]
        have hle : π.law.w (a, b) ≤ ∑ a' : T, π.law.w (a', b) :=
          single_le_sum (fun a' _ => π.law.pos (a', b)) (mem_univ a)
        rw [π.snd b] at hle
        simp only [Law.atom, Ne.symm hby, ite_false] at hle
        exact le_antisymm hle (π.law.pos (a, b))
    · simp only [hax, false_and, ite_false]
      have hle : π.law.w (a, b) ≤ ∑ b' : T, π.law.w (a, b') :=
        single_le_sum (fun b' _ => π.law.pos (a, b')) (mem_univ b)
      rw [π.fst a] at hle
      simp only [Law.atom, Ne.symm hax, ite_false] at hle
      exact le_antisymm hle (π.law.pos (a, b))
  simp only [cost, Law.avg, Fintype.sum_prod_type]
  simp_rw [hw]
  have h1 : ∀ a : T, (∑ b : T, (if a = x ∧ b = y then (1 : ℝ) else 0) * d.D a b) =
      if a = x then d.D a y else 0 := by
    intro a
    by_cases ha : a = x
    · simp [ha]
    · simp [ha]
  simp_rw [h1]
  simp

end Plan

/-- Earthmover (Wasserstein-1) distance between finite probability laws. -/
def W (d : Distance T) (μ ν : Law T) : ℝ :=
  sInf { c : ℝ | ∃ π : Plan μ ν, π.cost d = c }

theorem W_bddBelow (d : Distance T) (μ ν : Law T) :
    BddBelow { c : ℝ | ∃ π : Plan μ ν, π.cost d = c } :=
  ⟨0, by rintro _ ⟨π, rfl⟩; exact π.cost_nonneg d⟩

theorem W_nonempty (d : Distance T) (μ ν : Law T) :
    { c : ℝ | ∃ π : Plan μ ν, π.cost d = c }.Nonempty :=
  ⟨_, Plan.prod μ ν, rfl⟩

theorem W_le_cost (d : Distance T) {μ ν : Law T} (π : Plan μ ν) :
    W d μ ν ≤ π.cost d :=
  csInf_le (W_bddBelow d μ ν) ⟨π, rfl⟩

theorem W_nonneg (d : Distance T) (μ ν : Law T) : 0 ≤ W d μ ν :=
  le_csInf (W_nonempty d μ ν) (by rintro _ ⟨π, rfl⟩; exact π.cost_nonneg d)

theorem W_refl (d : Distance T) (μ : Law T) : W d μ μ = 0 :=
  le_antisymm ((W_le_cost d (Plan.refl μ)).trans_eq (Plan.refl_cost μ d)) (W_nonneg d μ μ)

theorem W_symm (d : Distance T) (μ ν : Law T) : W d μ ν = W d ν μ := by
  apply le_antisymm
  · exact le_csInf (W_nonempty d ν μ) (by rintro _ ⟨π, rfl⟩; rw [← π.symm_cost d]; exact W_le_cost d π.symm)
  · exact le_csInf (W_nonempty d μ ν) (by rintro _ ⟨π, rfl⟩; rw [← π.symm_cost d]; exact W_le_cost d π.symm)

theorem W_tri (d : Distance T) (μ ρ ν : Law T) : W d μ ν ≤ W d μ ρ + W d ρ ν := by
  by_contra! hlt
  let ε : ℝ := (W d μ ν - (W d μ ρ + W d ρ ν)) / 3
  have hε : 0 < ε := by dsimp [ε]; linarith
  obtain ⟨c₁, ⟨π₁, rfl⟩, hc₁⟩ := exists_lt_of_csInf_lt (W_nonempty d μ ρ) (show W d μ ρ < W d μ ρ + ε by linarith)
  obtain ⟨c₂, ⟨π₂, rfl⟩, hc₂⟩ := exists_lt_of_csInf_lt (W_nonempty d ρ ν) (show W d ρ ν < W d ρ ν + ε by linarith)
  have h1 := (W_le_cost d (π₁.glue π₂)).trans (π₁.glue_cost_le π₂ d)
  dsimp [ε] at hc₁ hc₂
  linarith

def WDist (d : Distance T) : Distance (Law T) where
  D := W d
  refl := W_refl d
  symm := W_symm d
  tri := W_tri d

theorem W_atom (d : Distance T) (x y : T) : W d (Law.atom x) (Law.atom y) = d.D x y := by
  apply le_antisymm
  · exact (W_le_cost d (Plan.prod (Law.atom x) (Law.atom y))).trans_eq
      ((Plan.prod (Law.atom x) (Law.atom y)).atom_cost d)
  · exact le_csInf (W_nonempty d _ _) (by rintro _ ⟨π, rfl⟩; rw [π.atom_cost d])

theorem W_test (d : Distance T) (μ ν : Law T) : d.test μ ν (W d μ ν) := by
  intro f hf
  exact le_csInf (W_nonempty d μ ν) (by rintro _ ⟨π, rfl⟩; exact π.test d f hf)

theorem W_mix_le {ι : Type} [Fintype ι] (d : Distance T) (α : Law ι) (μ ν : ι → Law T) :
    W d (α.bind μ) (α.bind ν) ≤ α.avg fun i => W d (μ i) (ν i) := by
  by_contra! hlt
  let ε : ℝ := (W d (α.bind μ) (α.bind ν) - α.avg fun i => W d (μ i) (ν i)) / 2
  have hε : 0 < ε := by dsimp [ε]; linarith
  have hchoose : ∀ i : ι, ∃ π : Plan (μ i) (ν i), π.cost d < W d (μ i) (ν i) + ε := by
    intro i
    obtain ⟨_, ⟨π, rfl⟩, hπ⟩ :=
      exists_lt_of_csInf_lt (W_nonempty d (μ i) (ν i)) (show W d (μ i) (ν i) < W d (μ i) (ν i) + ε by linarith)
    exact ⟨π, hπ⟩
  choose π hπ using hchoose
  have h1 := (W_le_cost d (Plan.mix α π)).trans_eq (Plan.mix_cost α π d)
  have h2 : α.avg (fun i => (π i).cost d) ≤ α.avg (fun i => W d (μ i) (ν i) + ε) :=
    α.mono fun i => (hπ i).le
  rw [Law.add, Law.const] at h2
  dsimp [ε] at h2
  linarith

theorem W_mid_le (d : Distance T) (μ₁ μ₂ ν₁ ν₂ : Law T) :
    W d (μ₁.mid μ₂) (ν₁.mid ν₂) ≤ (W d μ₁ ν₁ + W d μ₂ ν₂) / 2 := by
  let α : Law Bool := Law.uniform Bool
  have hbind : ∀ (p q : Law T), α.bind (fun b => if b then p else q) = p.mid q := by
    intro p q
    rcases p with ⟨pw, ppos, ptot⟩
    rcases q with ⟨qw, qpos, qtot⟩
    simp only [Law.bind, Law.mid, Law.mk.injEq]
    funext x
    simp [Law.avg, α, Law.uniform]
    ring
  have h := W_mix_le d α (fun b => if b then μ₁ else μ₂) (fun b => if b then ν₁ else ν₂)
  rw [hbind, hbind] at h
  simpa [α, Law.uniform_avg] using h

/-! ### Shortest-path distance on finite weighted graphs -/

/-- Total edge length of a walk in a simple graph. -/
def walkLen {X : Type} {H : SimpleGraph X} (len : X → X → ℝ) :
    ∀ {u v : X}, H.Walk u v → ℝ
  | _, _, .nil => 0
  | u, _, .cons (v := w) _ p => len u w + walkLen len p

theorem walkLen_nonneg {X : Type} {H : SimpleGraph X} {len : X → X → ℝ}
    (hlen : ∀ u v, 0 ≤ len u v) : ∀ {u v : X} (p : H.Walk u v), 0 ≤ walkLen len p
  | _, _, .nil => le_rfl
  | u, _, .cons _ p => add_nonneg (hlen u _) (walkLen_nonneg hlen p)

theorem walkLen_append {X : Type} {H : SimpleGraph X} (len : X → X → ℝ) :
    ∀ {u v w : X} (p : H.Walk u v) (q : H.Walk v w),
      walkLen len (p.append q) = walkLen len p + walkLen len q
  | _, _, _, .nil, q => by simp [walkLen]
  | _, _, _, .cons _ p, q => by simp [walkLen, walkLen_append len p q, add_assoc]

theorem walkLen_reverse {X : Type} {H : SimpleGraph X} {len : X → X → ℝ}
    (hsym : ∀ u v, len u v = len v u) :
    ∀ {u v : X} (p : H.Walk u v), walkLen len p.reverse = walkLen len p
  | _, _, .nil => by simp [walkLen]
  | u, _, .cons (v := w) h p => by
    simp only [SimpleGraph.Walk.reverse_cons, walkLen_append, walkLen, add_zero]
    rw [walkLen_reverse hsym p, hsym w u, add_comm]

theorem walkLen_dropUntil_le {X : Type} {H : SimpleGraph X} {len : X → X → ℝ}
    (hlen : ∀ u v, 0 ≤ len u v) :
    ∀ {a b : X} (q : H.Walk a b) (u : X) (ha : u ∈ q.support),
      walkLen len (q.dropUntil u ha) ≤ walkLen len q
  | a, _, .nil, u, ha => by
    have hux : u = a := by simpa using ha
    subst hux; simp [SimpleGraph.Walk.dropUntil]
  | x, _, .cons (v := y) hxy q, u, ha => by
    by_cases hxu : x = u
    · subst hxu; simp [SimpleGraph.Walk.dropUntil]
    · have ha' : u ∈ q.support := by
        simp only [SimpleGraph.Walk.support_cons, List.mem_cons] at ha
        exact ha.resolve_left (Ne.symm hxu)
      have hstep : (SimpleGraph.Walk.cons hxy q).dropUntil u ha = q.dropUntil u ha' := by
        simp [SimpleGraph.Walk.dropUntil, hxu]
      rw [hstep, walkLen]
      linarith [walkLen_dropUntil_le hlen q u ha', hlen x y]

theorem walkLen_bypass_le {X : Type} {H : SimpleGraph X} {len : X → X → ℝ}
    (hlen : ∀ u v, 0 ≤ len u v) :
    ∀ {u v : X} (p : H.Walk u v), walkLen len p.bypass ≤ walkLen len p
  | _, _, .nil => le_rfl
  | u, _, .cons (v := w) h p => by
    simp only [SimpleGraph.Walk.bypass]
    split_ifs with hu
    · have h1 := walkLen_dropUntil_le hlen p.bypass u hu
      have h2 := walkLen_bypass_le hlen p
      simp only [walkLen]
      linarith [hlen u w]
    · simp only [walkLen]
      linarith [walkLen_bypass_le hlen p]

/-- Shortest-path distance in a finite weighted simple graph (0 if unreachable). -/
def graphDist {X : Type} (H : SimpleGraph X) (len : X → X → ℝ) (u v : X) : ℝ :=
  if H.Reachable u v then sInf { r : ℝ | ∃ p : H.Walk u v, walkLen len p = r } else 0

theorem graphDist_nonneg {X : Type} (H : SimpleGraph X) {len : X → X → ℝ}
    (hlen : ∀ u v, 0 ≤ len u v) (u v : X) : 0 ≤ graphDist H len u v := by
  unfold graphDist
  split_ifs with hr
  · apply le_csInf
    · obtain ⟨p⟩ := hr; exact ⟨_, p, rfl⟩
    · rintro _ ⟨p, rfl⟩; exact walkLen_nonneg hlen p
  · exact le_rfl

theorem graphDist_le_walkLen {X : Type} (H : SimpleGraph X) {len : X → X → ℝ}
    (hlen : ∀ u v, 0 ≤ len u v) {u v : X} (p : H.Walk u v) :
    graphDist H len u v ≤ walkLen len p := by
  unfold graphDist
  simp only [show H.Reachable u v from ⟨p⟩, ite_true]
  exact csInf_le ⟨0, by rintro _ ⟨q, rfl⟩; exact walkLen_nonneg hlen q⟩ ⟨p, rfl⟩

theorem graphDist_refl {X : Type} (H : SimpleGraph X) {len : X → X → ℝ}
    (hlen : ∀ u v, 0 ≤ len u v) (u : X) : graphDist H len u u = 0 :=
  le_antisymm (graphDist_le_walkLen H hlen SimpleGraph.Walk.nil) (graphDist_nonneg H hlen u u)

theorem graphDist_symm {X : Type} (H : SimpleGraph X) {len : X → X → ℝ}
    (hsym : ∀ u v, len u v = len v u) (u v : X) :
    graphDist H len u v = graphDist H len v u := by
  unfold graphDist
  by_cases hr : H.Reachable u v
  · simp only [hr, hr.symm, ite_true]
    congr 1; ext r
    constructor
    · rintro ⟨p, rfl⟩; exact ⟨p.reverse, walkLen_reverse hsym p⟩
    · rintro ⟨p, rfl⟩; exact ⟨p.reverse, walkLen_reverse hsym p⟩
  · have hr' : ¬ H.Reachable v u := fun h => hr h.symm
    simp only [hr, hr', ite_false]

theorem graphDist_tri {X : Type} (H : SimpleGraph X) {len : X → X → ℝ}
    (hlen : ∀ u v, 0 ≤ len u v) {u v w : X}
    (huv : H.Reachable u v) (hvw : H.Reachable v w) :
    graphDist H len u w ≤ graphDist H len u v + graphDist H len v w := by
  by_contra! hlt
  let ε : ℝ := (graphDist H len u w - (graphDist H len u v + graphDist H len v w)) / 3
  have hε : 0 < ε := by dsimp [ε]; linarith
  have hne1 : { r : ℝ | ∃ p : H.Walk u v, walkLen len p = r }.Nonempty := by
    obtain ⟨p⟩ := huv; exact ⟨_, p, rfl⟩
  have hne2 : { r : ℝ | ∃ p : H.Walk v w, walkLen len p = r }.Nonempty := by
    obtain ⟨p⟩ := hvw; exact ⟨_, p, rfl⟩
  have h1 : graphDist H len u v = sInf { r : ℝ | ∃ p : H.Walk u v, walkLen len p = r } := by
    simp [graphDist, huv]
  have h2 : graphDist H len v w = sInf { r : ℝ | ∃ p : H.Walk v w, walkLen len p = r } := by
    simp [graphDist, hvw]
  obtain ⟨_, ⟨p, rfl⟩, hp⟩ :=
    exists_lt_of_csInf_lt hne1 (show sInf { r : ℝ | ∃ p : H.Walk u v, walkLen len p = r } <
      graphDist H len u v + ε by linarith [h1])
  obtain ⟨_, ⟨q, rfl⟩, hq⟩ :=
    exists_lt_of_csInf_lt hne2 (show sInf { r : ℝ | ∃ p : H.Walk v w, walkLen len p = r } <
      graphDist H len v w + ε by linarith [h2])
  have hle := graphDist_le_walkLen H hlen (p.append q)
  rw [walkLen_append] at hle
  dsimp [ε] at hp hq
  linarith

theorem graphDist_adj_le {X : Type} (H : SimpleGraph X) {len : X → X → ℝ}
    (hlen : ∀ u v, 0 ≤ len u v) {u v : X} (hadj : H.Adj u v) :
    graphDist H len u v ≤ len u v := by
  have h := graphDist_le_walkLen H hlen (SimpleGraph.Walk.cons hadj SimpleGraph.Walk.nil)
  simpa [walkLen] using h

/-- Every reachable pair in a finite nonnegative weighted graph has an exact shortest simple path. -/
theorem exists_shortest_path {X : Type} [Fintype X] (H : SimpleGraph X) {len : X → X → ℝ}
    (hlen : ∀ u v, 0 ≤ len u v) {u v : X} (hr : H.Reachable u v) :
    ∃ p : H.Walk u v, p.IsPath ∧ walkLen len p = graphDist H len u v := by
  let enc : { p : H.Walk u v // p.IsPath } → Fin (Fintype.card X + 1) → Option X :=
    fun p i => p.1.support[i.1]?
  have henc : Function.Injective enc := by
    rintro ⟨p₁, hp₁⟩ ⟨p₂, hp₂⟩ heq
    apply Subtype.ext
    apply SimpleGraph.Walk.ext_support
    apply List.ext_getElem?
    intro i
    by_cases hi : i < Fintype.card X + 1
    · exact congrFun heq ⟨i, hi⟩
    · have h1 : p₁.support.length ≤ i := by
        have := hp₁.length_lt; simp only [SimpleGraph.Walk.length_support]; omega
      have h2 : p₂.support.length ≤ i := by
        have := hp₂.length_lt; simp only [SimpleGraph.Walk.length_support]; omega
      rw [List.getElem?_eq_none h1, List.getElem?_eq_none h2]
  have : Finite { p : H.Walk u v // p.IsPath } := Finite.of_injective enc henc
  let S : Set ℝ := Set.range (fun p : { p : H.Walk u v // p.IsPath } => walkLen len p.1)
  have hfin : S.Finite := Set.finite_range _
  have hne : hfin.toFinset.Nonempty := by
    obtain ⟨p⟩ := hr
    exact ⟨walkLen len p.toPath.1, hfin.mem_toFinset.mpr ⟨p.toPath, rfl⟩⟩
  obtain ⟨r, hr_mem, hmin⟩ := Finset.exists_min_image hfin.toFinset id hne
  obtain ⟨⟨p₀, hp₀⟩, rfl⟩ := hfin.mem_toFinset.mp hr_mem
  refine ⟨p₀, hp₀, le_antisymm ?_ (graphDist_le_walkLen H hlen p₀)⟩
  unfold graphDist
  simp only [hr, ite_true]
  apply le_csInf
  · exact ⟨_, p₀, rfl⟩
  · rintro _ ⟨q, rfl⟩
    have hbp : walkLen len q.bypass ≤ walkLen len q := walkLen_bypass_le hlen q
    have hmem : walkLen len q.bypass ∈ hfin.toFinset :=
      hfin.mem_toFinset.mpr ⟨⟨q.bypass, q.bypass_isPath⟩, rfl⟩
    exact (hmin _ hmem).trans hbp

theorem walkLen_unit {X : Type} (H : SimpleGraph X) :
    ∀ {u v : X} (p : H.Walk u v), walkLen (fun _ _ => (1 : ℝ)) p = (p.length : ℝ)
  | _, _, .nil => by simp [walkLen]
  | _, _, .cons _ p => by simp [walkLen, walkLen_unit H p, add_comm]

theorem graphDist_unit_eq_dist {X : Type} [Fintype X] (H : SimpleGraph X)
    {u v : X} (hr : H.Reachable u v) :
    graphDist H (fun _ _ => 1) u v = (H.dist u v : ℝ) := by
  obtain ⟨p, _, hp⟩ := exists_shortest_path H (len := fun _ _ => 1) (fun _ _ => zero_le_one) hr
  apply le_antisymm
  · obtain ⟨q, hq⟩ := hr.exists_walk_length_eq_dist
    exact (graphDist_le_walkLen H (fun _ _ => zero_le_one) q).trans_eq (by rw [walkLen_unit, hq])
  · rw [← hp, walkLen_unit]
    exact_mod_cast H.dist_le p

/-! ### 0-Extension instances, optima `I`, `E`, `P`, and host graphs -/

/-- A finite instance of 0-Extension with nonnegative edge weights and a terminal metric. -/
structure ZeroExtInstance where
  V : Type
  [fintypeV : Fintype V]
  G : SimpleGraph V
  w : V → V → ℝ
  w_nonneg : ∀ u v, 0 ≤ w u v
  w_symm : ∀ u v, w u v = w v u
  w_support : ∀ u v, ¬ G.Adj u v → w u v = 0
  T : Type
  [fintypeT : Fintype T]
  [nonemptyT : Nonempty T]
  ι : T → V
  ι_inj : Function.Injective ι
  D : Distance T
  D_pos : ∀ x y, x ≠ y → 0 < D.D x y

attribute [instance] ZeroExtInstance.fintypeV ZeroExtInstance.fintypeT ZeroExtInstance.nonemptyT

namespace ZeroExtInstance
variable (inst : ZeroExtInstance)

/-- Weighted objective summed over unordered edges `uv ∈ E(G)` (half the ordered sum). -/
def edgeObj (d : inst.V → inst.V → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ u : inst.V, ∑ v : inst.V, inst.w u v * d u v

theorem edgeObj_nonneg {d : inst.V → inst.V → ℝ} (hd : ∀ u v, 0 ≤ d u v) :
    0 ≤ inst.edgeObj d := by
  unfold edgeObj
  exact mul_nonneg (by norm_num) (sum_nonneg fun u _ => sum_nonneg fun v _ =>
    mul_nonneg (inst.w_nonneg u v) (hd u v))

theorem edgeObj_mono {d₁ d₂ : inst.V → inst.V → ℝ} (h : ∀ u v, inst.G.Adj u v → d₁ u v ≤ d₂ u v) :
    inst.edgeObj d₁ ≤ inst.edgeObj d₂ := by
  unfold edgeObj
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply sum_le_sum; intro u _
  apply sum_le_sum; intro v _
  by_cases hadj : inst.G.Adj u v
  · exact mul_le_mul_of_nonneg_left (h u v hadj) (inst.w_nonneg u v)
  · rw [inst.w_support u v hadj]; simp

def IsIntegral (f : inst.V → inst.T) : Prop := ∀ t : inst.T, f (inst.ι t) = t

def IsEarthmover (μ : inst.V → Law inst.T) : Prop := ∀ t : inst.T, μ (inst.ι t) = Law.atom t

def IsMetric (ρ : Distance inst.V) : Prop :=
  ∀ x y : inst.T, ρ.D (inst.ι x) (inst.ι y) = inst.D.D x y

def integralCost (f : inst.V → inst.T) : ℝ :=
  inst.edgeObj fun u v => inst.D.D (f u) (f v)

def earthmoverCost (μ : inst.V → Law inst.T) : ℝ :=
  inst.edgeObj fun u v => W inst.D (μ u) (μ v)

def metricCost (ρ : Distance inst.V) : ℝ :=
  inst.edgeObj ρ.D

theorem exists_integral : ∃ f : inst.V → inst.T, inst.IsIntegral f := by
  let t₀ : inst.T := Classical.arbitrary inst.T
  refine ⟨fun v => if h : ∃ t, inst.ι t = v then h.choose else t₀, fun t => ?_⟩
  have hex : ∃ t', inst.ι t' = inst.ι t := ⟨t, rfl⟩
  simp only [hex, dite_true]
  exact inst.ι_inj hex.choose_spec

/-- Integral optimum `I`. -/
def optI : ℝ := sInf { c : ℝ | ∃ f, inst.IsIntegral f ∧ inst.integralCost f = c }

/-- Earthmover relaxation optimum `E`. -/
def optE : ℝ := sInf { c : ℝ | ∃ μ, inst.IsEarthmover μ ∧ inst.earthmoverCost μ = c }

/-- Metric relaxation optimum `P`. -/
def optP : ℝ := sInf { c : ℝ | ∃ ρ, inst.IsMetric ρ ∧ inst.metricCost ρ = c }

theorem optI_bddBelow : BddBelow { c : ℝ | ∃ f, inst.IsIntegral f ∧ inst.integralCost f = c } :=
  ⟨0, by rintro _ ⟨f, _, rfl⟩; exact inst.edgeObj_nonneg fun u v => inst.D.pos _ _⟩

theorem optE_bddBelow : BddBelow { c : ℝ | ∃ μ, inst.IsEarthmover μ ∧ inst.earthmoverCost μ = c } :=
  ⟨0, by rintro _ ⟨μ, _, rfl⟩; exact inst.edgeObj_nonneg fun u v => W_nonneg _ _ _⟩

theorem optP_bddBelow : BddBelow { c : ℝ | ∃ ρ, inst.IsMetric ρ ∧ inst.metricCost ρ = c } :=
  ⟨0, by rintro _ ⟨ρ, _, rfl⟩; exact inst.edgeObj_nonneg fun u v => ρ.pos _ _⟩

theorem optI_nonempty : { c : ℝ | ∃ f, inst.IsIntegral f ∧ inst.integralCost f = c }.Nonempty := by
  obtain ⟨f, hf⟩ := inst.exists_integral; exact ⟨_, f, hf, rfl⟩

theorem optE_nonempty : { c : ℝ | ∃ μ, inst.IsEarthmover μ ∧ inst.earthmoverCost μ = c }.Nonempty := by
  obtain ⟨f, hf⟩ := inst.exists_integral
  exact ⟨_, fun v => Law.atom (f v), fun t => by simp [hf t], rfl⟩

theorem optP_nonempty : { c : ℝ | ∃ ρ, inst.IsMetric ρ ∧ inst.metricCost ρ = c }.Nonempty := by
  obtain ⟨f, hf⟩ := inst.exists_integral
  let ρ : Distance inst.V :=
    { D := fun u v => inst.D.D (f u) (f v)
      refl := fun u => inst.D.refl _
      symm := fun u v => inst.D.symm _ _
      tri := fun u v w => inst.D.tri _ _ _ }
  exact ⟨_, ρ, fun x y => by simp [ρ, hf x, hf y], rfl⟩

theorem optI_le {f : inst.V → inst.T} (hf : inst.IsIntegral f) :
    inst.optI ≤ inst.integralCost f :=
  csInf_le inst.optI_bddBelow ⟨f, hf, rfl⟩

theorem optE_le {μ : inst.V → Law inst.T} (hμ : inst.IsEarthmover μ) :
    inst.optE ≤ inst.earthmoverCost μ :=
  csInf_le inst.optE_bddBelow ⟨μ, hμ, rfl⟩

theorem optP_le {ρ : Distance inst.V} (hρ : inst.IsMetric ρ) :
    inst.optP ≤ inst.metricCost ρ :=
  csInf_le inst.optP_bddBelow ⟨ρ, hρ, rfl⟩

theorem optP_nonneg : 0 ≤ inst.optP :=
  le_csInf inst.optP_nonempty (by rintro _ ⟨ρ, _, rfl⟩; exact inst.edgeObj_nonneg fun u v => ρ.pos u v)

/-- Equation `(eq:order)`: `P ≤ E ≤ I`. -/
theorem eq_order : inst.optP ≤ inst.optE ∧ inst.optE ≤ inst.optI := by
  constructor
  · apply le_csInf inst.optE_nonempty
    rintro _ ⟨μ, hμ, rfl⟩
    let ρ : Distance inst.V :=
      { D := fun u v => W inst.D (μ u) (μ v)
        refl := fun u => W_refl inst.D (μ u)
        symm := fun u v => W_symm inst.D (μ u) (μ v)
        tri := fun u v w => W_tri inst.D (μ u) (μ v) (μ w) }
    have hρ : inst.IsMetric ρ := fun x y => by
      simp only [ρ, hμ x, hμ y, W_atom]
    exact inst.optP_le hρ
  · apply le_csInf inst.optI_nonempty
    rintro _ ⟨f, hf, rfl⟩
    let μ : inst.V → Law inst.T := fun v => Law.atom (f v)
    have hμ : inst.IsEarthmover μ := fun t => by simp [μ, hf t]
    have hcost : inst.earthmoverCost μ = inst.integralCost f := by
      simp only [earthmoverCost, integralCost, edgeObj, μ, W_atom]
    rw [← hcost]
    exact inst.optE_le hμ

theorem optE_nonneg : 0 ≤ inst.optE := inst.optP_nonneg.trans inst.eq_order.1
theorem optI_nonneg : 0 ≤ inst.optI := inst.optE_nonneg.trans inst.eq_order.2

/-- Minimum integral cost is at most the expected cost of any random terminal-fixing assignment. -/
theorem optI_le_expected {Ω : Type} [Fintype Ω] (law : Law Ω)
    (R : Ω → inst.V → inst.T) (hR : ∀ ω, inst.IsIntegral (R ω)) :
    inst.optI ≤ law.avg fun ω => inst.integralCost (R ω) :=
  law.lower fun ω => inst.optI_le (hR ω)

theorem optI_le_expected_edges {Ω : Type} [Fintype Ω] (law : Law Ω)
    (R : Ω → inst.V → inst.T) (hR : ∀ ω, inst.IsIntegral (R ω)) :
    inst.optI ≤ inst.edgeObj fun u v => law.avg fun ω => inst.D.D (R ω u) (R ω v) := by
  have h1 := inst.optI_le_expected law R hR
  have h2 : law.avg (fun ω => inst.integralCost (R ω)) =
      inst.edgeObj fun u v => law.avg fun ω => inst.D.D (R ω u) (R ω v) := by
    simp only [integralCost, edgeObj, Law.mul, Law.sums]
  exact h1.trans_eq h2

/-- A host graph realizing the terminal metric `inst.D`. -/
structure HostGraph where
  X : Type
  [fintypeX : Fintype X]
  H : SimpleGraph X
  len : X → X → ℝ
  len_nonneg : ∀ u v, 0 ≤ len u v
  len_symm : ∀ u v, len u v = len v u
  mark : inst.T → X
  mark_inj : Function.Injective mark
  reachable : ∀ x y : inst.T, H.Reachable (mark x) (mark y)
  realizes : ∀ x y : inst.T, graphDist H len (mark x) (mark y) = inst.D.D x y

attribute [instance] HostGraph.fintypeX

end ZeroExtInstance

/-! ### The gap function `F(x) = 1 + log₂(2+x) / log₂(2 + log₂(2+x))` (Eq. `(eq:F)`) -/

/-- Equation `(eq:F)`: the tight integrality gap rate. -/
def F (x : ℝ) : ℝ :=
  1 + Real.logb 2 (2 + x) / Real.logb 2 (2 + Real.logb 2 (2 + x))

theorem logb_two_ge_one {y : ℝ} (hy : 2 ≤ y) : 1 ≤ Real.logb 2 y := by
  have h1 : Real.logb 2 2 ≤ Real.logb 2 y :=
    Real.logb_le_logb_of_le (by norm_num) (by norm_num) hy
  simpa [Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)] using h1

theorem F_ge_one {x : ℝ} (hx : 0 ≤ x) : 1 ≤ F x := by
  unfold F
  have hu : 1 ≤ Real.logb 2 (2 + x) := logb_two_ge_one (by linarith)
  have hd : 1 ≤ Real.logb 2 (2 + Real.logb 2 (2 + x)) := logb_two_ge_one (by linarith)
  have hdiv : 0 ≤ Real.logb 2 (2 + x) / Real.logb 2 (2 + Real.logb 2 (2 + x)) :=
    div_nonneg (by linarith) (by linarith)
  linarith

theorem F_pos {x : ℝ} (hx : 0 ≤ x) : 0 < F x :=
  lt_of_lt_of_le zero_lt_one (F_ge_one hx)

/-- Auxiliary monotonicity: `u ↦ u / ln(2 + u)` is increasing on `[1, ∞)`. -/
theorem div_log_two_add_mono {u v : ℝ} (hu : 1 ≤ u) (huv : u ≤ v) :
    u / Real.log (2 + u) ≤ v / Real.log (2 + v) := by
  by_cases heq : u = v
  · rw [heq]
  have hlt : u < v := lt_of_le_of_ne huv heq
  let f : ℝ → ℝ := fun t => t / Real.log (2 + t)
  have hlog_pos : ∀ t ∈ Set.Icc u v, 0 < Real.log (2 + t) := fun t ht =>
    Real.log_pos (by linarith [ht.1])
  have hlog_gt_one : ∀ t ∈ Set.Icc u v, 1 < Real.log (2 + t) := by
    intro t ht
    have h3 : (3 : ℝ) ≤ 2 + t := by linarith [ht.1]
    have he : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
    have hlt3 : Real.exp 1 < 2 + t := lt_of_lt_of_le he h3
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ < Real.log (2 + t) := Real.log_lt_log (Real.exp_pos 1) hlt3
  have hderiv : ∀ t ∈ Set.Icc u v,
      HasDerivAt f ((Real.log (2 + t) - t / (2 + t)) / (Real.log (2 + t)) ^ 2) t := by
    intro t ht
    have h2t : 2 + t ≠ 0 := by linarith [ht.1]
    have hlogne : Real.log (2 + t) ≠ 0 := (hlog_pos t ht).ne'
    have h1 : HasDerivAt (fun s => 2 + s) 1 t := by
      simpa using (hasDerivAt_id t).const_add (2 : ℝ)
    have h2 : HasDerivAt (fun s => Real.log (2 + s)) (1 / (2 + t)) t := by
      simpa [one_div] using h1.log h2t
    have h3 := (hasDerivAt_id t).div h2 hlogne
    have h4 : (1 * Real.log (2 + t) - id t * (1 / (2 + t))) / Real.log (2 + t) ^ 2 =
        (Real.log (2 + t) - t / (2 + t)) / Real.log (2 + t) ^ 2 := by
      simp only [id_eq]; ring
    rw [h4] at h3
    exact h3
  have hmono := monotoneOn_of_deriv_nonneg (convex_Icc u v)
    (fun t ht => (hderiv t ht).continuousAt.continuousWithinAt)
    (fun t ht => (hderiv t (interior_subset ht)).differentiableAt.differentiableWithinAt)
    (fun t ht => by
      have ht' := interior_subset ht
      rw [(hderiv t ht').deriv]
      apply div_nonneg _ (sq_nonneg _)
      have hfrac : t / (2 + t) < 1 := (div_lt_one (by linarith [ht'.1])).mpr (by linarith)
      linarith [hlog_gt_one t ht'])
  exact hmono ⟨le_rfl, huv⟩ ⟨huv, le_rfl⟩ huv

/-- `F` is monotonically increasing on `[0, ∞)`. -/
theorem F_mono {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) : F x ≤ F y := by
  unfold F
  have hu : 1 ≤ Real.logb 2 (2 + x) := logb_two_ge_one (by linarith)
  have huv : Real.logb 2 (2 + x) ≤ Real.logb 2 (2 + y) :=
    Real.logb_le_logb_of_le (by norm_num) (by linarith) (by linarith)
  have hln2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have heq : ∀ z : ℝ, z / Real.logb 2 (2 + z) = Real.log 2 * (z / Real.log (2 + z)) := by
    intro z
    unfold Real.logb
    rw [div_div_eq_mul_div, mul_comm, mul_div_assoc]
  rw [heq, heq]
  linarith [mul_le_mul_of_nonneg_left (div_log_two_add_mono hu huv) hln2.le]

/-- Upper comparison: for any `c ≥ 1` and `x ≥ 0`, `F(c * x) ≤ (1 + log₂ c) * F(x)` (rough clean factor). -/
theorem F_mul_le {c x : ℝ} (hc : 1 ≤ c) (hx : 0 ≤ x) :
    F (c * x) ≤ (1 + Real.logb 2 c) * F x := by
  have hu : 1 ≤ Real.logb 2 (2 + x) := logb_two_ge_one (by linarith)
  have hlogc : 0 ≤ Real.logb 2 c := Real.logb_nonneg (by norm_num) hc
  have h2cx : 2 + c * x ≤ c * (2 + x) := by nlinarith
  have hlog_le : Real.logb 2 (2 + c * x) ≤ Real.logb 2 c + Real.logb 2 (2 + x) := by
    calc Real.logb 2 (2 + c * x)
        ≤ Real.logb 2 (c * (2 + x)) :=
          Real.logb_le_logb_of_le (by norm_num) (by nlinarith) h2cx
      _ = Real.logb 2 c + Real.logb 2 (2 + x) :=
          Real.logb_mul (by linarith) (by linarith)
  have hden1 : 1 ≤ Real.logb 2 (2 + Real.logb 2 (2 + x)) := logb_two_ge_one (by linarith)
  have hden_le : Real.logb 2 (2 + Real.logb 2 (2 + x)) ≤ Real.logb 2 (2 + Real.logb 2 (2 + c * x)) := by
    apply Real.logb_le_logb_of_le (b := 2) (by norm_num) (by linarith)
    linarith [Real.logb_le_logb_of_le (b := 2) (by norm_num) (by linarith) (show 2 + x ≤ 2 + c * x by nlinarith)]
  unfold F
  have hdiv : Real.logb 2 (2 + c * x) / Real.logb 2 (2 + Real.logb 2 (2 + c * x)) ≤
      (1 + Real.logb 2 c) * (Real.logb 2 (2 + x) / Real.logb 2 (2 + Real.logb 2 (2 + x))) := by
    calc Real.logb 2 (2 + c * x) / Real.logb 2 (2 + Real.logb 2 (2 + c * x))
        ≤ Real.logb 2 (2 + c * x) / Real.logb 2 (2 + Real.logb 2 (2 + x)) :=
          div_le_div_of_nonneg_left (by linarith [logb_two_ge_one (show 2 ≤ 2 + c * x by nlinarith)])
            (by linarith) hden_le
      _ ≤ (Real.logb 2 c + Real.logb 2 (2 + x)) / Real.logb 2 (2 + Real.logb 2 (2 + x)) :=
          div_le_div_of_nonneg_right hlog_le (by linarith)
      _ ≤ ((1 + Real.logb 2 c) * Real.logb 2 (2 + x)) / Real.logb 2 (2 + Real.logb 2 (2 + x)) := by
          apply div_le_div_of_nonneg_right _ (by linarith)
          nlinarith
      _ = (1 + Real.logb 2 c) * (Real.logb 2 (2 + x) / Real.logb 2 (2 + Real.logb 2 (2 + x))) := by ring
  nlinarith

end ZeroExt
