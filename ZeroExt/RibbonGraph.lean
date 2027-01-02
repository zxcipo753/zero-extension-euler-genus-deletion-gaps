module
public import ZeroExt.Ribbon

@[expose] public section
noncomputable section
namespace ZeroExt
open Finset
open scoped Classical

/-! ### Part 1: Permutation first-return, dart removal, and cycle gluing -/

section RemoveDart

variable {X : Type} [DecidableEq X]

/-- Splicing a single element `d₀` out of a permutation `π` so `d₀` becomes a fixed point
and `π⁻¹ d₀` maps directly to `π d₀`. -/
def removeDart (π : Equiv.Perm X) (d₀ : X) : Equiv.Perm X :=
  π * Equiv.swap d₀ (π.symm d₀)

theorem removeDart_apply_self (π : Equiv.Perm X) (d₀ : X) :
    removeDart π d₀ d₀ = d₀ := by
  simp [removeDart, Equiv.Perm.mul_apply]

theorem removeDart_apply_ne (π : Equiv.Perm X) (d₀ x : X) (hx : x ≠ d₀) :
    removeDart π d₀ x = if π x = d₀ then π d₀ else π x := by
  unfold removeDart
  rw [Equiv.Perm.mul_apply]
  by_cases hpx : π x = d₀
  · have hxs : x = π.symm d₀ := by rw [← hpx, Equiv.symm_apply_apply]
    simp only [hpx, ite_true]
    rw [hxs, Equiv.swap_apply_right]
  · have hxs : x ≠ π.symm d₀ := fun h => hpx (by rw [h, Equiv.apply_symm_apply])
    simp only [hpx, ite_false, Equiv.swap_apply_of_ne_of_ne hx hxs]

theorem removeDart_eq_self_of_fixed (π : Equiv.Perm X) (d₀ : X) (h : π d₀ = d₀) :
    removeDart π d₀ = π := by
  ext x
  by_cases hx : x = d₀
  · subst hx; rw [removeDart_apply_self, h]
  · rw [removeDart_apply_ne π d₀ x hx]
    have : π x ≠ d₀ := fun hp => hx (π.injective (hp.trans h.symm))
    simp [this]

end RemoveDart

section PermOps

variable {X : Type} [Fintype X] [DecidableEq X]

omit [DecidableEq X] in
/-- For any permutation `π` on a finite type and any `x` with `P x`, there is `m : ℕ`
such that `(π ^ (m + 1)) x` satisfies `P`. -/
theorem exists_retTime (π : Equiv.Perm X) (P : X → Prop) (x : X) (hx : P x) :
    ∃ m : ℕ, P ((π ^ (m + 1)) x) := by
  have hord : 0 < orderOf π := orderOf_pos π
  refine ⟨orderOf π - 1, ?_⟩
  rw [Nat.sub_add_cancel hord, pow_orderOf_eq_one, Equiv.Perm.one_apply]
  exact hx

def retTime (π : Equiv.Perm X) (P : X → Prop) (x : X) (hx : P x) : ℕ :=
  Nat.find (exists_retTime π P x hx) + 1

omit [DecidableEq X] in
theorem retTime_pos (π : Equiv.Perm X) (P : X → Prop) (x : X) (hx : P x) :
    0 < retTime π P x hx := Nat.succ_pos _

omit [DecidableEq X] in
theorem retTime_spec (π : Equiv.Perm X) (P : X → Prop) (x : X) (hx : P x) :
    P ((π ^ retTime π P x hx) x) :=
  Nat.find_spec (exists_retTime π P x hx)

omit [DecidableEq X] in
theorem retTime_min (π : Equiv.Perm X) (P : X → Prop) (x : X) (hx : P x)
    {j : ℕ} (hj0 : 0 < j) (hjl : j < retTime π P x hx) :
    ¬ P ((π ^ j) x) := by
  have hlt : j - 1 < Nat.find (exists_retTime π P x hx) := by
    unfold retTime at hjl; omega
  have := Nat.find_min (exists_retTime π P x hx) hlt
  rwa [Nat.sub_add_cancel hj0] at this

omit [DecidableEq X] in
theorem retTime_le_of_pos (π : Equiv.Perm X) (P : X → Prop) (x : X) (hx : P x)
    {k : ℕ} (hk0 : 0 < k) (hkP : P ((π ^ k) x)) :
    retTime π P x hx ≤ k := by
  by_contra! hlt
  exact retTime_min π P x hx hk0 hlt hkP

omit [DecidableEq X] in
theorem retTime_congr (π : Equiv.Perm X) {P Q : X → Prop} (hPQ : ∀ z, P z ↔ Q z)
    (x : X) (hxP : P x) (hxQ : Q x) :
    retTime π P x hxP = retTime π Q x hxQ :=
  le_antisymm
    (retTime_le_of_pos π P x hxP (retTime_pos π Q x hxQ) ((hPQ _).mpr (retTime_spec π Q x hxQ)))
    (retTime_le_of_pos π Q x hxQ (retTime_pos π P x hxP) ((hPQ _).mp (retTime_spec π P x hxP)))

/-- The first-return permutation of `π` induced on `{ x // P x }`. -/
def firstReturn (π : Equiv.Perm X) (P : X → Prop) : Equiv.Perm { x : X // P x } :=
  let f : { x : X // P x } → { x : X // P x } :=
    fun x => ⟨(π ^ retTime π P x.1 x.2) x.1, retTime_spec π P x.1 x.2⟩
  have hinj : Function.Injective f := by
    intro a b hab
    have hval : (π ^ retTime π P a.1 a.2) a.1 = (π ^ retTime π P b.1 b.2) b.1 :=
      congrArg Subtype.val hab
    rcases lt_trichotomy (retTime π P a.1 a.2) (retTime π P b.1 b.2) with hlt | heq | hgt
    · have hd : retTime π P b.1 b.2 = retTime π P a.1 a.2 + (retTime π P b.1 b.2 - retTime π P a.1 a.2) := by omega
      rw [hd, pow_add, Equiv.Perm.mul_apply] at hval
      have heq' : a.1 = (π ^ (retTime π P b.1 b.2 - retTime π P a.1 a.2)) b.1 :=
        (π ^ retTime π P a.1 a.2).injective hval
      exact (retTime_min π P b.1 b.2 (by omega) (by have := retTime_pos π P a.1 a.2; omega) (heq' ▸ a.2)).elim
    · rw [heq] at hval
      exact Subtype.ext ((π ^ retTime π P b.1 b.2).injective hval)
    · have hd : retTime π P a.1 a.2 = retTime π P b.1 b.2 + (retTime π P a.1 a.2 - retTime π P b.1 b.2) := by omega
      rw [hd, pow_add, Equiv.Perm.mul_apply] at hval
      have heq' : (π ^ (retTime π P a.1 a.2 - retTime π P b.1 b.2)) a.1 = b.1 :=
        (π ^ retTime π P b.1 b.2).injective hval
      exact (retTime_min π P a.1 a.2 (by omega) (by have := retTime_pos π P b.1 b.2; omega) (heq' ▸ b.2)).elim
  Equiv.ofBijective f (Finite.injective_iff_bijective.mp hinj)

omit [DecidableEq X] in
theorem firstReturn_apply (π : Equiv.Perm X) (P : X → Prop) (x : { x : X // P x }) :
    (firstReturn π P x).1 = (π ^ retTime π P x.1 x.2) x.1 := rfl

omit [DecidableEq X] in
theorem firstReturn_pow_exists (π : Equiv.Perm X) (P : X → Prop) (x : { x : X // P x }) (m : ℕ) :
    ∃ n : ℕ, ((firstReturn π P ^ m) x).1 = (π ^ n) x.1 := by
  induction m with
  | zero => exact ⟨0, by simp⟩
  | succ m ih =>
    obtain ⟨n, hn⟩ := ih
    let r := retTime π P ((firstReturn π P ^ m) x).1 ((firstReturn π P ^ m) x).2
    refine ⟨r + n, ?_⟩
    rw [pow_succ', Equiv.Perm.mul_apply, firstReturn_apply]
    change (π ^ r) ((firstReturn π P ^ m) x).1 = (π ^ (r + n)) x.1
    rw [hn, pow_add, Equiv.Perm.mul_apply]

omit [DecidableEq X] in
theorem firstReturn_trans (π : Equiv.Perm X) (P : X → Prop) (x y : { x : X // P x })
    {n : ℕ} (hn : (π ^ n) x.1 = y.1) :
    ∃ m : ℕ, (firstReturn π P ^ m) x = y := by
  induction n using Nat.strong_induction_on generalizing x with
  | h n ih =>
    by_cases hn0 : n = 0
    · subst hn0; exact ⟨0, Subtype.ext (by simpa using hn)⟩
    · have hrle : retTime π P x.1 x.2 ≤ n :=
        retTime_le_of_pos π P x.1 x.2 (by omega) (hn ▸ y.2)
      let x' : { x : X // P x } := firstReturn π P x
      have hx' : (π ^ (n - retTime π P x.1 x.2)) x'.1 = y.1 := by
        dsimp only [x']
        rw [firstReturn_apply, ← Equiv.Perm.mul_apply, ← pow_add,
          Nat.sub_add_cancel hrle, hn]
      have hlt : n - retTime π P x.1 x.2 < n := by
        have := retTime_pos π P x.1 x.2; omega
      obtain ⟨m, hm⟩ := ih (n - retTime π P x.1 x.2) hlt x' hx'
      refine ⟨m + 1, ?_⟩
      rw [pow_succ, Equiv.Perm.mul_apply]
      exact hm

theorem removeDart_eq_firstReturn (π : Equiv.Perm X) (d₀ : X) (x : { x : X // x ≠ d₀ }) :
    (firstReturn π (· ≠ d₀) x).1 = removeDart π d₀ x.1 := by
  rw [firstReturn_apply, removeDart_apply_ne π d₀ x.1 x.2]
  by_cases hpx : π x.1 = d₀
  · simp only [hpx, ite_true]
    have h2 : (π ^ 2) x.1 = π d₀ := by rw [pow_two, Equiv.Perm.mul_apply, hpx]
    have hne : π d₀ ≠ d₀ := fun h => x.2 (π.injective (hpx.trans h.symm))
    have hle : retTime π (· ≠ d₀) x.1 x.2 ≤ 2 :=
      retTime_le_of_pos π (· ≠ d₀) x.1 x.2 (by norm_num) (h2.symm ▸ hne)
    have hne1 : retTime π (· ≠ d₀) x.1 x.2 ≠ 1 := by
      intro h1
      have := retTime_spec π (· ≠ d₀) x.1 x.2
      rw [h1, pow_one, hpx] at this
      exact this rfl
    have hpos := retTime_pos π (· ≠ d₀) x.1 x.2
    have hreq : retTime π (· ≠ d₀) x.1 x.2 = 2 := by omega
    rw [hreq, h2]
  · simp only [hpx, ite_false]
    have hle : retTime π (· ≠ d₀) x.1 x.2 ≤ 1 :=
      retTime_le_of_pos π (· ≠ d₀) x.1 x.2 (by norm_num) (by simpa using hpx)
    have hpos := retTime_pos π (· ≠ d₀) x.1 x.2
    have hreq : retTime π (· ≠ d₀) x.1 x.2 = 1 := by omega
    rw [hreq, pow_one]

/-- Deleting two distinct elements `d₀ ≠ d₁` via `removeDart` agrees with `firstReturn` on `· ∉ {d₀, d₁}`. -/
theorem removeDart_two_eq_firstReturn (π : Equiv.Perm X) (d₀ d₁ : X) (h01 : d₀ ≠ d₁)
    (x : { x : X // x ≠ d₀ ∧ x ≠ d₁ }) :
    (firstReturn π (fun z => z ≠ d₀ ∧ z ≠ d₁) x).1 = removeDart (removeDart π d₀) d₁ x.1 := by
  let π₁ := removeDart π d₀
  let P (z : X) : Prop := z ≠ d₀ ∧ z ≠ d₁
  have h1 : (π ^ 1) x.1 = π x.1 := pow_one π ▸ rfl
  have h2 : (π ^ 2) x.1 = π (π x.1) := by rw [pow_two, Equiv.Perm.mul_apply]
  have h3 : (π ^ 3) x.1 = π (π (π x.1)) := by rw [pow_succ', Equiv.Perm.mul_apply, h2]
  rw [firstReturn_apply]
  have hx1 : π₁ x.1 = if π x.1 = d₀ then π d₀ else π x.1 := removeDart_apply_ne π d₀ x.1 x.2.1
  have hπ₁d₁ : π₁ d₁ = if π d₁ = d₀ then π d₀ else π d₁ := removeDart_apply_ne π d₀ d₁ h01.symm
  have hres : removeDart π₁ d₁ x.1 = if π₁ x.1 = d₁ then π₁ d₁ else π₁ x.1 :=
    removeDart_apply_ne π₁ d₁ x.1 x.2.2
  rw [hres]
  by_cases hp1 : π x.1 = d₀
  · -- Step 1 hits `d₀`
    have hne_d0 : π d₀ ≠ d₀ := fun h => x.2.1 (π.injective (hp1.trans h.symm))
    simp only [hx1, hp1, ite_true]
    by_cases hp2 : π d₀ = d₁
    · -- Step 2 hits `d₁`, so step 3 is `π d₁` (which is neither `d₀` nor `d₁`)
      have hd1_ne_d0 : π d₁ ≠ d₀ := fun h => x.2.2 (π.injective (hp1.trans h.symm))
      have hd1_ne_d1 : π d₁ ≠ d₁ := fun h => h01 (π.injective (hp2.trans h.symm))
      simp only [hp2, ite_true, hπ₁d₁, hd1_ne_d0, ite_false]
      have h3v : (π ^ 3) x.1 = π d₁ := by rw [h3, hp1, hp2]
      have hle : retTime π P x.1 x.2 ≤ 3 :=
        retTime_le_of_pos π P x.1 x.2 (by norm_num) (h3v.symm ▸ ⟨hd1_ne_d0, hd1_ne_d1⟩)
      have hne1 : retTime π P x.1 x.2 ≠ 1 := fun h => (retTime_spec π P x.1 x.2).1 (by rw [h, h1, hp1])
      have hne2 : retTime π P x.1 x.2 ≠ 2 := fun h => (retTime_spec π P x.1 x.2).2 (by rw [h, h2, hp1, hp2])
      have hpos := retTime_pos π P x.1 x.2
      have hreq : retTime π P x.1 x.2 = 3 := by omega
      rw [hreq, h3v]
    · -- Step 2 is `π d₀ ∉ {d₀, d₁}`
      simp only [hp2, ite_false]
      have h2v : (π ^ 2) x.1 = π d₀ := by rw [h2, hp1]
      have hle : retTime π P x.1 x.2 ≤ 2 :=
        retTime_le_of_pos π P x.1 x.2 (by norm_num) (h2v.symm ▸ ⟨hne_d0, hp2⟩)
      have hne1 : retTime π P x.1 x.2 ≠ 1 := fun h => (retTime_spec π P x.1 x.2).1 (by rw [h, h1, hp1])
      have hpos := retTime_pos π P x.1 x.2
      have hreq : retTime π P x.1 x.2 = 2 := by omega
      rw [hreq, h2v]
  · -- Step 1 does NOT hit `d₀`
    simp only [hx1, hp1, ite_false]
    by_cases hp1' : π x.1 = d₁
    · -- Step 1 hits `d₁`
      simp only [hp1', ite_true, hπ₁d₁]
      by_cases hp2 : π d₁ = d₀
      · -- Step 2 hits `d₀`, step 3 is `π d₀ ∉ {d₀, d₁}`
        have hd0_ne_d0 : π d₀ ≠ d₀ := fun h => h01 (π.injective (hp2.trans h.symm)).symm
        have hd0_ne_d1 : π d₀ ≠ d₁ := fun h => x.2.1 (π.injective (hp1'.trans h.symm))
        simp only [hp2, ite_true]
        have h3v : (π ^ 3) x.1 = π d₀ := by rw [h3, hp1', hp2]
        have hle : retTime π P x.1 x.2 ≤ 3 :=
          retTime_le_of_pos π P x.1 x.2 (by norm_num) (h3v.symm ▸ ⟨hd0_ne_d0, hd0_ne_d1⟩)
        have hne1 : retTime π P x.1 x.2 ≠ 1 := fun h => (retTime_spec π P x.1 x.2).2 (by rw [h, h1, hp1'])
        have hne2 : retTime π P x.1 x.2 ≠ 2 := fun h => (retTime_spec π P x.1 x.2).1 (by rw [h, h2, hp1', hp2])
        have hpos := retTime_pos π P x.1 x.2
        have hreq : retTime π P x.1 x.2 = 3 := by omega
        rw [hreq, h3v]
      · -- Step 2 is `π d₁ ∉ {d₀, d₁}`
        have hd1_ne_d1 : π d₁ ≠ d₁ := fun h => x.2.2 (π.injective (hp1'.trans h.symm))
        simp only [hp2, ite_false]
        have h2v : (π ^ 2) x.1 = π d₁ := by rw [h2, hp1']
        have hle : retTime π P x.1 x.2 ≤ 2 :=
          retTime_le_of_pos π P x.1 x.2 (by norm_num) (h2v.symm ▸ ⟨hp2, hd1_ne_d1⟩)
        have hne1 : retTime π P x.1 x.2 ≠ 1 := fun h => (retTime_spec π P x.1 x.2).2 (by rw [h, h1, hp1'])
        have hpos := retTime_pos π P x.1 x.2
        have hreq : retTime π P x.1 x.2 = 2 := by omega
        rw [hreq, h2v]
    · -- Step 1 hits neither `d₀` nor `d₁`
      simp only [hp1', ite_false]
      have hle : retTime π P x.1 x.2 ≤ 1 :=
        retTime_le_of_pos π P x.1 x.2 (by norm_num) (h1.symm ▸ ⟨hp1, hp1'⟩)
      have hpos := retTime_pos π P x.1 x.2
      have hreq : retTime π P x.1 x.2 = 1 := by omega
      rw [hreq, h1]

/-- Gluing two disjoint cycles of `π` containing `d₀` and `d₁` via `π * Equiv.swap d₀ d₁`
merges them into a single cycle containing both orbits! -/
theorem gluePerm_trans (π : Equiv.Perm X) (d₀ d₁ : X)
    (hdisj : ∀ n : ℕ, (π ^ n) d₀ ≠ d₁) :
    let σ := π * Equiv.swap d₀ d₁
    (∀ x, (∃ n : ℕ, (π ^ n) d₀ = x) ∨ (∃ n : ℕ, (π ^ n) d₁ = x) → ∃ m : ℕ, (σ ^ m) d₀ = x) ∧
    (∀ x, (∃ n : ℕ, (π ^ n) d₀ = x) ∨ (∃ n : ℕ, (π ^ n) d₁ = x) → ∃ m : ℕ, (σ ^ m) x = d₀) := by
  intro σ
  have h01 : d₀ ≠ d₁ := fun h => hdisj 0 (by simpa using h)
  have hdisj_rev : ∀ n : ℕ, (π ^ n) d₁ ≠ d₀ := by
    intro n heq
    have hord : 0 < orderOf π := orderOf_pos π
    let m := n % orderOf π
    have hm : (π ^ m) d₁ = d₀ := by
      have hdiv : n = orderOf π * (n / orderOf π) + m := (Nat.div_add_mod n (orderOf π)).symm
      rw [hdiv, pow_add, pow_mul, pow_orderOf_eq_one, one_pow, one_mul] at heq
      exact heq
    have hlt : m < orderOf π := Nat.mod_lt n hord
    have hback : (π ^ (orderOf π - m)) d₀ = d₁ := by
      rw [← hm, ← Equiv.Perm.mul_apply, ← pow_add, Nat.sub_add_cancel hlt.le,
        pow_orderOf_eq_one, Equiv.Perm.one_apply]
    exact hdisj (orderOf π - m) hback
  -- Cycle lengths `k₀, k₁ ≥ 1` of `d₀` and `d₁` under `π`
  let k₀ := retTime π (· = d₀) d₀ rfl
  let k₁ := retTime π (· = d₁) d₁ rfl
  have hk₀_pos : 0 < k₀ := retTime_pos _ _ _ _
  have hk₁_pos : 0 < k₁ := retTime_pos _ _ _ _
  have hk₀_eq : (π ^ k₀) d₀ = d₀ := retTime_spec π (· = d₀) d₀ rfl
  have hk₁_eq : (π ^ k₁) d₁ = d₁ := retTime_spec π (· = d₁) d₁ rfl
  -- Step 1: for `1 ≤ j ≤ k₁`, `(σ ^ j) d₀ = (π ^ j) d₁`
  have htrace1 : ∀ j : ℕ, 1 ≤ j → j ≤ k₁ → (σ ^ j) d₀ = (π ^ j) d₁ := by
    intro j hj1
    induction j with
    | zero => omega
    | succ j ih =>
      intro hjle
      by_cases hj0 : j = 0
      · subst hj0; simp [σ, Equiv.Perm.mul_apply]
      · have hrec := ih (by omega) (by omega)
        rw [pow_succ', Equiv.Perm.mul_apply, hrec]
        have hne0 : (π ^ j) d₁ ≠ d₀ := hdisj_rev j
        have hne1 : (π ^ j) d₁ ≠ d₁ := retTime_min π (· = d₁) d₁ rfl (by omega) (by omega)
        simp only [σ, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hne0 hne1]
        rw [pow_succ', Equiv.Perm.mul_apply]
  have hmid : (σ ^ k₁) d₀ = d₁ := (htrace1 k₁ hk₁_pos le_rfl).trans hk₁_eq
  -- Step 2: for `1 ≤ j ≤ k₀`, `(σ ^ (k₁ + j)) d₀ = (π ^ j) d₀`
  have htrace2 : ∀ j : ℕ, 1 ≤ j → j ≤ k₀ → (σ ^ (k₁ + j)) d₀ = (π ^ j) d₀ := by
    intro j hj1
    induction j with
    | zero => omega
    | succ j ih =>
      intro hjle
      by_cases hj0 : j = 0
      · subst hj0
        rw [add_comm, pow_add, Equiv.Perm.mul_apply, hmid, pow_one, pow_one]
        simp [σ, Equiv.Perm.mul_apply]
      · have hrec := ih (by omega) (by omega)
        rw [show k₁ + (j + 1) = (k₁ + j) + 1 by omega, pow_succ', Equiv.Perm.mul_apply, hrec]
        have hne0 : (π ^ j) d₀ ≠ d₀ := retTime_min π (· = d₀) d₀ rfl (by omega) (by omega)
        have hne1 : (π ^ j) d₀ ≠ d₁ := hdisj j
        simp only [σ, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hne0 hne1]
        rw [pow_succ', Equiv.Perm.mul_apply]
  have hfull : (σ ^ (k₁ + k₀)) d₀ = d₀ := (htrace2 k₀ hk₀_pos le_rfl).trans hk₀_eq
  have hreach : ∀ x, (∃ n : ℕ, (π ^ n) d₀ = x) ∨ (∃ n : ℕ, (π ^ n) d₁ = x) → ∃ m : ℕ, (σ ^ m) d₀ = x := by
    intro x hx
    rcases hx with ⟨n, rfl⟩ | ⟨n, rfl⟩
    · have hmod : (π ^ (n % k₀)) d₀ = (π ^ n) d₀ := by
        have hdiv : n = n % k₀ + k₀ * (n / k₀) := by have := Nat.div_add_mod n k₀; omega
        have hmul : ∀ q : ℕ, (π ^ (k₀ * q)) d₀ = d₀ := fun q => by
          induction q with
          | zero => simp
          | succ q ihq => rw [Nat.mul_succ, add_comm, pow_add, Equiv.Perm.mul_apply, ihq, hk₀_eq]
        conv_rhs => rw [hdiv, pow_add, Equiv.Perm.mul_apply, hmul]
      rw [← hmod]
      by_cases hm0 : n % k₀ = 0
      · exact ⟨0, by simp [hm0]⟩
      · exact ⟨k₁ + n % k₀, htrace2 (n % k₀) (by omega) (Nat.mod_lt n hk₀_pos).le⟩
    · have hmod : (π ^ (n % k₁)) d₁ = (π ^ n) d₁ := by
        have hdiv : n = n % k₁ + k₁ * (n / k₁) := by have := Nat.div_add_mod n k₁; omega
        have hmul : ∀ q : ℕ, (π ^ (k₁ * q)) d₁ = d₁ := fun q => by
          induction q with
          | zero => simp
          | succ q ihq => rw [Nat.mul_succ, add_comm, pow_add, Equiv.Perm.mul_apply, ihq, hk₁_eq]
        conv_rhs => rw [hdiv, pow_add, Equiv.Perm.mul_apply, hmul]
      rw [← hmod]
      by_cases hm0 : n % k₁ = 0
      · exact ⟨k₁, by simpa [hm0] using hmid⟩
      · exact ⟨n % k₁, htrace1 (n % k₁) (by omega) (Nat.mod_lt n hk₁_pos).le⟩
  refine ⟨hreach, fun x hx => ?_⟩
  obtain ⟨m, hm⟩ := hreach x hx
  have hord : 0 < orderOf σ := orderOf_pos σ
  let r := m % orderOf σ
  have hr : (σ ^ r) d₀ = x := by
    have hdiv : m = orderOf σ * (m / orderOf σ) + r := (Nat.div_add_mod m (orderOf σ)).symm
    rw [hdiv, pow_add, pow_mul, pow_orderOf_eq_one, one_pow, one_mul] at hm
    exact hm
  refine ⟨orderOf σ - r, ?_⟩
  rw [← hr, ← Equiv.Perm.mul_apply, ← pow_add, Nat.sub_add_cancel (Nat.mod_lt m hord).le,
    pow_orderOf_eq_one, Equiv.Perm.one_apply]

/-- Helper from dihedral walks: for any `α`-invariant subset `S` and `a ∈ S`,
`baseRel` pairs `a` with some distinct element `y ∈ S`. -/
theorem exists_baseRel_mate {α β : Equiv.Perm X}
    (hα : ∀ x, α (α x) = x) (hαfpf : ∀ x, α x ≠ x)
    (hβ : ∀ x, β (β x) = x) (hβfpf : ∀ x, β x ≠ x)
    (S : Finset X) (hSα : ∀ z, α z ∈ S ↔ z ∈ S) (a : X) (ha : a ∈ S) :
    let baseRel : X → X → Prop := Relation.EqvGen fun u v => v = β u ∨ (v = α u ∧ u ∉ S)
    ∃ y ∈ S, y ≠ a ∧ baseRel a y := by
  intro baseRel
  have hex : ∃ k : ℕ, ((β * α) ^ k) (β a) ∈ S := by
    have hord : 0 < orderOf (β * α) := orderOf_pos (β * α)
    refine ⟨orderOf (β * α) - 1, ?_⟩
    have h1 : ((β * α) ^ (orderOf (β * α) - 1)) (β a) = α a := by
      have hmul := congrArg (fun f : Equiv.Perm X => f (α a)) (pow_orderOf_eq_one (β * α))
      rw [Equiv.Perm.one_apply, ← Nat.sub_add_cancel hord, pow_succ, Equiv.Perm.mul_apply,
        Equiv.Perm.mul_apply, hα] at hmul
      exact hmul
    rw [h1]
    exact (hSα a).mpr ha
  let k₀ := Nat.find hex
  refine ⟨((β * α) ^ k₀) (β a), Nat.find_spec hex, dihedral_walk_ne_self hα hαfpf hβ hβfpf k₀ a, ?_⟩
  have hwalk : ∀ j : ℕ, j ≤ k₀ → baseRel a (((β * α) ^ j) (β a)) := by
    intro j
    induction j with
    | zero =>
      intro _
      exact Relation.EqvGen.rel a (β a) (Or.inl rfl)
    | succ j ih =>
      intro hjle
      have hrec := ih (by omega)
      have hnotS : ((β * α) ^ j) (β a) ∉ S := Nat.find_min hex (by omega)
      have hstep1 : baseRel (((β * α) ^ j) (β a)) (α (((β * α) ^ j) (β a))) :=
        Relation.EqvGen.rel _ _ (Or.inr ⟨rfl, hnotS⟩)
      have hstep2 : baseRel (α (((β * α) ^ j) (β a))) (β (α (((β * α) ^ j) (β a)))) :=
        Relation.EqvGen.rel _ _ (Or.inl rfl)
      rw [pow_succ', Equiv.Perm.mul_apply, Equiv.Perm.mul_apply]
      exact Relation.EqvGen.trans _ _ _ (Relation.EqvGen.trans _ _ _ hrec hstep1) hstep2
  exact hwalk k₀ le_rfl

end PermOps

/-! ### Part 2: Signed Rotation Systems (Ribbon Graphs) and Euler Defect -/

/-- Vertex-corner involution `α(π)` on dart-sides `D × Bool` induced by a dart rotation `π`. -/
def alphaOfPerm {D : Type} (π : Equiv.Perm D) : Equiv.Perm (D × Bool) where
  toFun p := if p.2 then (π p.1, false) else (π.symm p.1, true)
  invFun p := if p.2 then (π p.1, false) else (π.symm p.1, true)
  left_inv p := by rcases p with ⟨d, b⟩; cases b <;> simp
  right_inv p := by rcases p with ⟨d, b⟩; cases b <;> simp

theorem alphaOfPerm_invol {D : Type} (π : Equiv.Perm D) (p : D × Bool) :
    alphaOfPerm π (alphaOfPerm π p) = p := by
  rcases p with ⟨d, b⟩; cases b <;> simp [alphaOfPerm]

theorem alphaOfPerm_fpf {D : Type} (π : Equiv.Perm D) (p : D × Bool) :
    alphaOfPerm π p ≠ p := by
  rcases p with ⟨d, b⟩; cases b <;> simp [alphaOfPerm]

/-- Splicing `d₀` out of `π` (when `π d₀ ≠ d₀`) literally splices `alphaOfPerm π` at `(d₀, false), (d₀, true)`. -/
theorem alphaOfPerm_removeDart {D : Type} [DecidableEq D] (π : Equiv.Perm D) (d₀ : D)
    (hne : π d₀ ≠ d₀) :
    alphaOfPerm (removeDart π d₀) = splice (alphaOfPerm π) (d₀, false) (d₀, true) := by
  have hα := alphaOfPerm_invol π
  have hαf := alphaOfPerm_fpf π
  have hab : (d₀, false) ≠ (d₀, true) := by simp
  have hinv_ne : π.symm d₀ ≠ d₀ := fun h =>
    hne (by have := congrArg π h; rw [Equiv.apply_symm_apply] at this; exact this.symm)
  have hxa : alphaOfPerm π (d₀, false) = (π.symm d₀, true) := rfl
  have hxb : alphaOfPerm π (d₀, true) = (π d₀, false) := rfl
  apply Equiv.ext; rintro ⟨d, s⟩
  by_cases h1 : (d, s) = (d₀, false)
  · rcases Prod.mk.inj h1 with ⟨rfl, rfl⟩
    rw [splice_apply_a hαf hab]
    have hs : (removeDart π d).symm d = d :=
      (removeDart π d).injective (by rw [Equiv.apply_symm_apply, removeDart_apply_self])
    simp [alphaOfPerm, hs]
  · by_cases h2 : (d, s) = (d₀, true)
    · rcases Prod.mk.inj h2 with ⟨rfl, rfl⟩
      rw [splice_apply_b hα hαf hab]
      simp [alphaOfPerm, removeDart_apply_self]
    · by_cases h3 : (d, s) = (π.symm d₀, true)
      · rcases Prod.mk.inj h3 with ⟨rfl, rfl⟩
        rw [← hxa, splice_apply_xa hαf hab, hxb]
        change (removeDart π d₀ (π.symm d₀), false) = (π d₀, false)
        rw [removeDart_apply_ne π d₀ (π.symm d₀) hinv_ne]
        simp
      · by_cases h4 : (d, s) = (π d₀, false)
        · rcases Prod.mk.inj h4 with ⟨rfl, rfl⟩
          rw [← hxb, splice_apply_xb hα hαf hab, hxa]
          change ((removeDart π d₀).symm (π d₀), true) = (π.symm d₀, true)
          have hsym : (removeDart π d₀).symm (π d₀) = π.symm d₀ :=
            (removeDart π d₀).injective (by
              rw [Equiv.apply_symm_apply, removeDart_apply_ne π d₀ (π.symm d₀) hinv_ne]; simp)
          rw [hsym]
        · rw [splice_apply_other hα h1 h2 (hxa.symm ▸ h3) (hxb.symm ▸ h4)]
          cases s
          · change ((removeDart π d₀).symm d, true) = (π.symm d, true)
            have hd_ne : d ≠ d₀ := fun hd => h1 (Prod.ext hd rfl)
            have hd_ne_pd : d ≠ π d₀ := fun hd => h4 (Prod.ext hd rfl)
            have hsym : (removeDart π d₀).symm d = π.symm d :=
              (removeDart π d₀).injective (by
                rw [Equiv.apply_symm_apply, removeDart_apply_ne π d₀ (π.symm d)
                  (fun hs => hd_ne_pd (by have := congrArg π hs; rw [Equiv.apply_symm_apply] at this; exact this))]
                simp [hd_ne])
            rw [hsym]
          · change (removeDart π d₀ d, false) = (π d, false)
            have hd_ne : d ≠ d₀ := fun hd => h2 (Prod.ext hd rfl)
            have hpd_ne : π d ≠ d₀ := fun hp => h3 (Prod.ext (by rw [← hp, Equiv.symm_apply_apply]) rfl)
            rw [removeDart_apply_ne π d₀ d hd_ne]
            simp [hpd_ne]

/-- A combinatorial cellular surface embedding (signed rotation system / ribbon graph) on finite
vertex type `V` and edge type `E`. Each edge `e : E` has two darts `(e, false)` and `(e, true)`;
`rot` cycles all darts incident to each vertex in one cyclic order, and `twist : E → Bool` records
whether the ribbon band is twisted (non-orientable). -/
structure RibbonGraph (V E : Type) [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] where
  vert : E × Bool → V
  rot : Equiv.Perm (E × Bool)
  rot_vert : ∀ d, vert (rot d) = vert d
  rot_trans : ∀ d₁ d₂, vert d₁ = vert d₂ → ∃ n : ℕ, (rot ^ n) d₁ = d₂
  twist : E → Bool

namespace RibbonGraph

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]

@[ext]
theorem ext {R₁ R₂ : RibbonGraph V E}
    (hv : R₁.vert = R₂.vert) (hr : R₁.rot = R₂.rot) (ht : R₁.twist = R₂.twist) : R₁ = R₂ := by
  cases R₁; cases R₂; simp only at hv hr ht; subst hv; subst hr; subst ht; rfl

theorem rot_symm_vert (R : RibbonGraph V E) (d : E × Bool) :
    R.vert (R.rot.symm d) = R.vert d := by
  have := R.rot_vert (R.rot.symm d)
  simpa using this.symm

theorem rot_pow_vert (R : RibbonGraph V E) (n : ℕ) (d : E × Bool) :
    R.vert ((R.rot ^ n) d) = R.vert d := by
  induction n with
  | zero => rfl
  | succ n ih => rw [pow_succ', Equiv.Perm.mul_apply, R.rot_vert, ih]

/-- Vertex-corner involution `α` on flags `(E × Bool) × Bool`. -/
def alpha (R : RibbonGraph V E) : Equiv.Perm ((E × Bool) × Bool) :=
  alphaOfPerm R.rot

/-- Across-edge involution `β` on flags `(E × Bool) × Bool`.
An untwisted ribbon (`twist e = false`) connects the right side of one end to the left side of the
other end (`side ↦ !side`); a twisted ribbon (`twist e = true`) preserves `side`. -/
def beta (R : RibbonGraph V E) : Equiv.Perm ((E × Bool) × Bool) where
  toFun f := ((f.1.1, !f.1.2), xor (!f.2) (R.twist f.1.1))
  invFun f := ((f.1.1, !f.1.2), xor (!f.2) (R.twist f.1.1))
  left_inv f := by
    rcases f with ⟨⟨e, b⟩, s⟩
    cases b <;> cases s <;> cases h : R.twist e <;> simp [h]
  right_inv f := by
    rcases f with ⟨⟨e, b⟩, s⟩
    cases b <;> cases s <;> cases h : R.twist e <;> simp [h]

theorem alpha_invol (R : RibbonGraph V E) (f : (E × Bool) × Bool) :
    R.alpha (R.alpha f) = f := alphaOfPerm_invol R.rot f

theorem alpha_fpf (R : RibbonGraph V E) (f : (E × Bool) × Bool) :
    R.alpha f ≠ f := alphaOfPerm_fpf R.rot f

theorem beta_invol (R : RibbonGraph V E) (f : (E × Bool) × Bool) :
    R.beta (R.beta f) = f := by
  rcases f with ⟨⟨e, b⟩, s⟩; cases b <;> cases s <;> cases h : R.twist e <;> simp [beta, h]

theorem beta_fpf (R : RibbonGraph V E) (f : (E × Bool) × Bool) :
    R.beta f ≠ f := by
  rcases f with ⟨⟨e, b⟩, s⟩; cases b <;> simp [beta]

/-- Underlying simple graph on `V` (forgetting loops and parallel multiplicities). -/
def underlying (R : RibbonGraph V E) : SimpleGraph V where
  Adj u v := u ≠ v ∧ ∃ e : E,
    (R.vert (e, false) = u ∧ R.vert (e, true) = v) ∨
    (R.vert (e, false) = v ∧ R.vert (e, true) = u)
  symm := ⟨fun _ _ ⟨hne, e, h⟩ => ⟨hne.symm, e, h.symm⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ => hne rfl⟩

def compSetoid (R : RibbonGraph V E) : Setoid V where
  r u v := R.underlying.Reachable u v
  iseqv := ⟨fun _ => SimpleGraph.Reachable.refl _, fun h => h.symm, fun h1 h2 => h1.trans h2⟩

def numComps (R : RibbonGraph V E) : ℕ :=
  Fintype.card (Quotient R.compSetoid)

def isolatedVerts (R : RibbonGraph V E) : Finset V :=
  univ.filter fun v => ∀ d : E × Bool, R.vert d ≠ v

/-- Total number of cellular faces: boundary orbits of `⟨α, β⟩` plus one spherical face per isolated vertex. -/
def numFaces (R : RibbonGraph V E) : ℕ :=
  numOrbits R.alpha R.beta + R.isolatedVerts.card

/-- Combinatorial Euler genus (Euler defect `2c - v + e - f`). -/
def eulerDefect (R : RibbonGraph V E) : ℤ :=
  2 * (R.numComps : ℤ) - (Fintype.card V : ℤ) + (Fintype.card E : ℤ) - (R.numFaces : ℤ)

/-- Reindexing vertices or edges along equivalences preserves `eulerDefect`. -/
def reindex {V' E' : Type} [Fintype V'] [DecidableEq V'] [Fintype E'] [DecidableEq E']
    (R : RibbonGraph V E) (eV : V ≃ V') (eE : E ≃ E') : RibbonGraph V' E' where
  vert d := eV (R.vert (eE.symm d.1, d.2))
  rot :=
    let eD : (E × Bool) ≃ (E' × Bool) := Equiv.prodCongr eE (Equiv.refl Bool)
    eD.symm.trans (R.rot.trans eD)
  rot_vert d := by
    change eV (R.vert (eE.symm (eE (R.rot (eE.symm d.1, d.2)).1), (R.rot (eE.symm d.1, d.2)).2)) = _
    simp [R.rot_vert]
  rot_trans d₁ d₂ h := by
    have h1 : R.vert (eE.symm d₁.1, d₁.2) = R.vert (eE.symm d₂.1, d₂.2) := eV.injective h
    obtain ⟨n, hn⟩ := R.rot_trans _ _ h1
    refine ⟨n, ?_⟩
    let eD : (E × Bool) ≃ (E' × Bool) := Equiv.prodCongr eE (Equiv.refl Bool)
    have hpow : ∀ k : ℕ, ∀ x : E' × Bool,
        ((eD.symm.trans (R.rot.trans eD)) ^ k) x = eD ((R.rot ^ k) (eD.symm x)) := by
      intro k
      induction k with
      | zero => intro x; simp
      | succ k ih =>
        intro x
        rw [pow_succ', Equiv.Perm.mul_apply, ih, pow_succ', Equiv.Perm.mul_apply]
        simp [Equiv.trans_apply]
    rw [hpow n d₁]
    change eD ((R.rot ^ n) (eE.symm d₁.1, d₁.2)) = d₂
    rw [hn]
    rcases d₂ with ⟨e₂, b₂⟩
    simp [eD]
  twist e := R.twist (eE.symm e)

theorem eulerDefect_reindex {V' E' : Type} [Fintype V'] [DecidableEq V'] [Fintype E'] [DecidableEq E']
    (R : RibbonGraph V E) (eV : V ≃ V') (eE : E ≃ E') :
    (R.reindex eV eE).eulerDefect = R.eulerDefect := by
  let R' := R.reindex eV eE
  have hV : Fintype.card V' = Fintype.card V := Fintype.card_congr eV.symm
  have hE : Fintype.card E' = Fintype.card E := Fintype.card_congr eE.symm
  have hreach : ∀ u v : V, R'.underlying.Reachable (eV u) (eV v) ↔ R.underlying.Reachable u v := by
    intro u v
    constructor
    · rintro ⟨w⟩
      have hwalk : ∀ {a b : V'}, R'.underlying.Walk a b → R.underlying.Reachable (eV.symm a) (eV.symm b) := by
        intro a b w
        induction w with
        | nil => exact SimpleGraph.Reachable.refl _
        | @cons a b c hab _ ih =>
          have hstep : R.underlying.Adj (eV.symm a) (eV.symm b) := by
            refine ⟨fun h => hab.1 (eV.symm.injective h), ?_⟩
            rcases hab.2 with ⟨e', ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
            · exact ⟨eE.symm e', Or.inl ⟨by simpa [R', reindex] using congrArg eV.symm h1,
                by simpa [R', reindex] using congrArg eV.symm h2⟩⟩
            · exact ⟨eE.symm e', Or.inr ⟨by simpa [R', reindex] using congrArg eV.symm h1,
                by simpa [R', reindex] using congrArg eV.symm h2⟩⟩
          exact hstep.reachable.trans ih
      simpa using hwalk w
    · rintro ⟨w⟩
      induction w with
      | nil => exact SimpleGraph.Reachable.refl _
      | @cons a b c hab _ ih =>
        have hstep : R'.underlying.Adj (eV a) (eV b) := by
          refine ⟨fun h => hab.1 (eV.injective h), ?_⟩
          rcases hab.2 with ⟨e, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
          · exact ⟨eE e, Or.inl ⟨by simp [R', reindex, h1], by simp [R', reindex, h2]⟩⟩
          · exact ⟨eE e, Or.inr ⟨by simp [R', reindex, h1], by simp [R', reindex, h2]⟩⟩
        exact hstep.reachable.trans ih
  have hc : R'.numComps = R.numComps := by
    unfold numComps
    apply Fintype.card_congr
    refine
      { toFun := Quotient.lift (fun v' => Quotient.mk R.compSetoid (eV.symm v')) fun a b h => by
          change R'.underlying.Reachable a b at h
          exact Quotient.sound ((hreach (eV.symm a) (eV.symm b)).mp (by simpa using h))
        invFun := Quotient.lift (fun v => Quotient.mk R'.compSetoid (eV v)) fun a b h =>
          Quotient.sound ((hreach a b).mpr h)
        left_inv := fun q => Quotient.inductionOn q fun v' => by simp
        right_inv := fun q => Quotient.inductionOn q fun v => by simp }
  have hiso : R'.isolatedVerts.card = R.isolatedVerts.card := by
    apply Finset.card_bij (fun v' _ => eV.symm v')
    · intro v' hv'
      refine mem_filter.mpr ⟨mem_univ _, fun ⟨e, b⟩ h => ?_⟩
      exact (mem_filter.mp hv').2 (eE e, b) (by simp [R', reindex, h])
    · intro a _ b _ h; exact eV.symm.injective h
    · intro v hv
      refine ⟨eV v, mem_filter.mpr ⟨mem_univ _, fun ⟨e', b⟩ h => ?_⟩, by simp⟩
      exact (mem_filter.mp hv).2 (eE.symm e', b) (eV.injective h)
  let eF : ((E × Bool) × Bool) ≃ ((E' × Bool) × Bool) :=
    Equiv.prodCongr (Equiv.prodCongr eE (Equiv.refl Bool)) (Equiv.refl Bool)
  have horb_iff : ∀ x y, orbitRel R'.alpha R'.beta (eF x) (eF y) ↔ orbitRel R.alpha R.beta x y := by
    have hα : ∀ x, R'.alpha (eF x) = eF (R.alpha x) := by
      rintro ⟨⟨e, b⟩, s⟩
      cases s <;> simp [R', reindex, alpha, alphaOfPerm, eF, Equiv.trans_apply]
    have hβ : ∀ x, R'.beta (eF x) = eF (R.beta x) := by
      rintro ⟨⟨e, b⟩, s⟩
      simp [R', reindex, beta, eF]
    intro x y
    constructor
    · intro h
      have hgen : ∀ a b, orbitRel R'.alpha R'.beta a b → orbitRel R.alpha R.beta (eF.symm a) (eF.symm b) := by
        intro a b hab
        induction hab with
        | rel u v huv =>
          rcases huv with rfl | rfl
          · have : eF.symm (R'.alpha u) = R.alpha (eF.symm u) :=
              eF.injective (by rw [Equiv.apply_symm_apply]; simpa using hα (eF.symm u))
            rw [this]; exact orbitRel_α _ _ _
          · have : eF.symm (R'.beta u) = R.beta (eF.symm u) :=
              eF.injective (by rw [Equiv.apply_symm_apply]; simpa using hβ (eF.symm u))
            rw [this]; exact orbitRel_β _ _ _
        | refl _ => exact Relation.EqvGen.refl _
        | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
        | trans _ _ _ _ _ ih1 ih2 => exact Relation.EqvGen.trans _ _ _ ih1 ih2
      simpa using hgen (eF x) (eF y) h
    · intro h
      induction h with
      | rel u v huv =>
        rcases huv with rfl | rfl
        · rw [← hα]; exact orbitRel_α _ _ _
        · rw [← hβ]; exact orbitRel_β _ _ _
      | refl _ => exact Relation.EqvGen.refl _
      | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
      | trans _ _ _ _ _ ih1 ih2 => exact Relation.EqvGen.trans _ _ _ ih1 ih2
  have horb : numOrbits R'.alpha R'.beta = numOrbits R.alpha R.beta := by
    unfold numOrbits
    apply Fintype.card_congr
    refine
      { toFun := Quotient.lift (fun x' => Quotient.mk (orbitSetoid R.alpha R.beta) (eF.symm x')) fun a b h => by
          change orbitRel R'.alpha R'.beta a b at h
          exact Quotient.sound ((horb_iff (eF.symm a) (eF.symm b)).mp (by simpa using h))
        invFun := Quotient.lift (fun x => Quotient.mk (orbitSetoid R'.alpha R'.beta) (eF x)) fun a b h =>
          Quotient.sound ((horb_iff a b).mpr h)
        left_inv := fun q => Quotient.inductionOn q fun x' => by simp
        right_inv := fun q => Quotient.inductionOn q fun x => by simp }
  unfold eulerDefect numFaces
  change 2 * (R'.numComps : ℤ) - (Fintype.card V' : ℤ) + (Fintype.card E' : ℤ) -
      ((numOrbits R'.alpha R'.beta + R'.isolatedVerts.card : ℕ) : ℤ) = _
  rw [hc, hV, hE, horb, hiso]

/-! ### Part 3: Local Orientation Flip at a Vertex -/

/-- Flipping the local disk orientation around a single vertex `v`:
reverses `rot` at `v` and toggles `twist` on all non-loop edges incident to `v`. -/
def flipVert (R : RibbonGraph V E) (v : V) : RibbonGraph V E where
  vert := R.vert
  rot :=
    { toFun := fun d => if R.vert d = v then R.rot.symm d else R.rot d
      invFun := fun d => if R.vert d = v then R.rot d else R.rot.symm d
      left_inv := fun d => by
        by_cases h : R.vert d = v
        · simp [h, R.rot_symm_vert]
        · simp [h, R.rot_vert]
      right_inv := fun d => by
        by_cases h : R.vert d = v
        · simp [h, R.rot_vert]
        · simp [h, R.rot_symm_vert] }
  rot_vert d := by
    change R.vert (if R.vert d = v then R.rot.symm d else R.rot d) = R.vert d
    split_ifs
    · exact R.rot_symm_vert d
    · exact R.rot_vert d
  rot_trans d₁ d₂ h := by
    obtain ⟨n, hn⟩ := R.rot_trans d₁ d₂ h
    by_cases hv : R.vert d₁ = v
    · -- On darts at `v`, the new rotation acts as `R.rot⁻¹`, which has the same orbits since `R.rot` has finite order!
      have hord : 0 < orderOf R.rot := orderOf_pos R.rot
      let r := n % orderOf R.rot
      have hr : (R.rot ^ r) d₁ = d₂ := by
        have hdiv : n = orderOf R.rot * (n / orderOf R.rot) + r := (Nat.div_add_mod n (orderOf R.rot)).symm
        rw [hdiv, pow_add, pow_mul, pow_orderOf_eq_one, one_pow, one_mul] at hn
        exact hn
      refine ⟨orderOf R.rot - r, ?_⟩
      have hpow_symm : ∀ k : ℕ, ∀ d : E × Bool, R.vert d = v →
          (({ toFun := fun d => if R.vert d = v then R.rot.symm d else R.rot d
              invFun := fun d => if R.vert d = v then R.rot d else R.rot.symm d
              left_inv := fun d => by by_cases h : R.vert d = v <;> simp [h, R.rot_symm_vert, R.rot_vert]
              right_inv := fun d => by by_cases h : R.vert d = v <;> simp [h, R.rot_symm_vert, R.rot_vert] } :
            Equiv.Perm (E × Bool)) ^ k) d = (R.rot.symm ^ k) d := by
        intro k
        induction k with
        | zero => intro _ _; simp
        | succ k ih =>
          intro d hd
          rw [pow_succ', Equiv.Perm.mul_apply, ih d hd, pow_succ', Equiv.Perm.mul_apply]
          have hvk : R.vert ((R.rot.symm ^ k) d) = v := by
            clear ih
            induction k with
            | zero => simpa using hd
            | succ k ihk => rw [pow_succ', Equiv.Perm.mul_apply, R.rot_symm_vert, ihk]
          simp [hvk]
      rw [hpow_symm _ d₁ hv]
      -- `(R.rot.symm ^ (orderOf R.rot - r)) d₁ = (R.rot ^ r) d₁ = d₂`
      have hinv_eq : (R.rot ^ (orderOf R.rot - r)) ((R.rot.symm ^ (orderOf R.rot - r)) d₁) = d₁ := by
        have hcancel : ∀ k : ℕ, ∀ x, (R.rot ^ k) ((R.rot.symm ^ k) x) = x := fun k => by
          induction k with
          | zero => intro _; simp
          | succ k ih =>
            intro x
            rw [pow_succ, pow_succ', Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, Equiv.apply_symm_apply]
            exact ih x
        exact hcancel _ d₁
      apply (R.rot ^ (orderOf R.rot - r)).injective
      rw [hinv_eq, ← hr, ← Equiv.Perm.mul_apply, ← pow_add,
        Nat.sub_add_cancel (Nat.mod_lt n hord).le, pow_orderOf_eq_one, Equiv.Perm.one_apply]
    · refine ⟨n, ?_⟩
      have hpow_same : ∀ k : ℕ, ∀ d : E × Bool, R.vert d ≠ v →
          (({ toFun := fun d => if R.vert d = v then R.rot.symm d else R.rot d
              invFun := fun d => if R.vert d = v then R.rot d else R.rot.symm d
              left_inv := fun d => by by_cases h : R.vert d = v <;> simp [h, R.rot_symm_vert, R.rot_vert]
              right_inv := fun d => by by_cases h : R.vert d = v <;> simp [h, R.rot_symm_vert, R.rot_vert] } :
            Equiv.Perm (E × Bool)) ^ k) d = (R.rot ^ k) d := by
        intro k
        induction k with
        | zero => intro _ _; simp
        | succ k ih =>
          intro d hd
          rw [pow_succ', Equiv.Perm.mul_apply, ih d hd, pow_succ', Equiv.Perm.mul_apply]
          have hvk : R.vert ((R.rot ^ k) d) ≠ v := by rw [R.rot_pow_vert]; exact hd
          simp [hvk]
      rw [hpow_same n d₁ hv, hn]
  twist e := xor (R.twist e) (xor (decide (R.vert (e, false) = v)) (decide (R.vert (e, true) = v)))

theorem flipVert_eulerDefect (R : RibbonGraph V E) (v : V) :
    (R.flipVert v).eulerDefect = R.eulerDefect := by
  let γ : Equiv.Perm ((E × Bool) × Bool) :=
    { toFun := fun f => (f.1, if R.vert f.1 = v then !f.2 else f.2)
      invFun := fun f => (f.1, if R.vert f.1 = v then !f.2 else f.2)
      left_inv := fun ⟨d, s⟩ => by by_cases h : R.vert d = v <;> cases s <;> simp [h]
      right_inv := fun ⟨d, s⟩ => by by_cases h : R.vert d = v <;> cases s <;> simp [h] }
  have hα : (R.flipVert v).alpha = γ * R.alpha * γ⁻¹ := by
    apply Equiv.ext; rintro ⟨d, s⟩
    change (R.flipVert v).alpha (d, s) = γ (R.alpha (γ.symm (d, s)))
    by_cases h : R.vert d = v
    · cases s <;> simp [γ, flipVert, alpha, alphaOfPerm, h, R.rot_vert, R.rot_symm_vert]
    · cases s <;> simp [γ, flipVert, alpha, alphaOfPerm, h, R.rot_vert, R.rot_symm_vert]
  have hβ : (R.flipVert v).beta = γ * R.beta * γ⁻¹ := by
    apply Equiv.ext; rintro ⟨⟨e, b⟩, s⟩
    change (R.flipVert v).beta ((e, b), s) = γ (R.beta (γ.symm ((e, b), s)))
    by_cases h0 : R.vert (e, false) = v <;> by_cases h1 : R.vert (e, true) = v <;>
      cases b <;> cases s <;> cases ht : R.twist e <;>
      simp [γ, flipVert, beta, h0, h1, ht]
  have horb : numOrbits (R.flipVert v).alpha (R.flipVert v).beta = numOrbits R.alpha R.beta := by
    rw [hα, hβ]; exact numOrbits_conj R.alpha R.beta γ
  unfold eulerDefect numFaces
  rw [horb]
  rfl

/-! ### Part 4: Edge Deletion and Exact Euler Defect Change -/

/-- Canonical equivalence between `{ d : E × Bool // d.1 ≠ e₀ }` and `{ e : E // e ≠ e₀ } × Bool`. -/
def delDartEquiv (e₀ : E) : { d : E × Bool // d.1 ≠ e₀ } ≃ { e : E // e ≠ e₀ } × Bool where
  toFun d := (⟨d.1.1, d.2⟩, d.1.2)
  invFun d := ⟨(d.1.1, d.2), d.1.2⟩
  left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
  right_inv := fun ⟨⟨_, _⟩, _⟩ => rfl

/-- Deleting one edge `e₀` from a ribbon graph `R` induces a ribbon graph on `{ e // e ≠ e₀ }`. -/
def deleteEdge (R : RibbonGraph V E) (e₀ : E) : RibbonGraph V { e : E // e ≠ e₀ } where
  vert d := R.vert (d.1.1, d.2)
  rot :=
    let eD := delDartEquiv e₀
    eD.symm.trans ((firstReturn R.rot fun d => d.1 ≠ e₀).trans eD)
  rot_vert d := by
    let x : { d : E × Bool // d.1 ≠ e₀ } := (delDartEquiv e₀).symm d
    change R.vert (firstReturn R.rot (fun d => d.1 ≠ e₀) x).1 = R.vert x.1
    rw [firstReturn_apply, R.rot_pow_vert]
  rot_trans d₁ d₂ h := by
    let eD := delDartEquiv e₀
    obtain ⟨n, hn⟩ := R.rot_trans (eD.symm d₁).1 (eD.symm d₂).1 h
    obtain ⟨m, hm⟩ := firstReturn_trans R.rot (fun d => d.1 ≠ e₀) (eD.symm d₁) (eD.symm d₂) hn
    refine ⟨m, ?_⟩
    have hpow : ∀ k : ℕ, ∀ x,
        ((eD.symm.trans ((firstReturn R.rot fun d => d.1 ≠ e₀).trans eD)) ^ k) x =
        eD (((firstReturn R.rot fun d => d.1 ≠ e₀) ^ k) (eD.symm x)) := fun k => by
      induction k with
      | zero => intro x; simp
      | succ k ih =>
        intro x
        rw [pow_succ', Equiv.Perm.mul_apply, ih, pow_succ', Equiv.Perm.mul_apply]
        simp [Equiv.trans_apply]
    rw [hpow m d₁, hm, Equiv.apply_symm_apply]
  twist e := R.twist e.1

theorem deleteEdge_underlying_le (R : RibbonGraph V E) (e₀ : E) :
    (R.deleteEdge e₀).underlying ≤ R.underlying := by
  intro u v ⟨hne, ⟨e, _⟩, h⟩
  exact ⟨hne, e, h⟩

/-- Change in number of connected components upon deleting `e₀`. -/
theorem deleteEdge_numComps (R : RibbonGraph V E) (e₀ : E) :
    R.numComps + (if (R.deleteEdge e₀).underlying.Reachable (R.vert (e₀, false)) (R.vert (e₀, true)) then 0 else 1) =
    (R.deleteEdge e₀).numComps := by
  let R' := R.deleteEdge e₀
  let u := R.vert (e₀, false)
  let v := R.vert (e₀, true)
  let S0 : Setoid V := R'.compSetoid
  have hadd := card_quotient_add_rel S0.r S0.iseqv u v
  let R1 := Relation.EqvGen fun a b => R'.underlying.Reachable a b ∨ (a = u ∧ b = v)
  have hiff : ∀ x y : V, R.underlying.Reachable x y ↔ R1 x y := by
    intro x y
    constructor
    · rintro ⟨w⟩
      induction w with
      | nil => exact Relation.EqvGen.refl _
      | @cons a b c hab _ ih =>
        have hstep : R1 a b := by
          rcases hab.2 with ⟨e, he⟩
          by_cases hee : e = e₀
          · subst hee
            rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact Relation.EqvGen.rel _ _ (Or.inr ⟨rfl, rfl⟩)
            · exact Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ (Or.inr ⟨rfl, rfl⟩))
          · exact Relation.EqvGen.rel _ _
              (Or.inl (SimpleGraph.Adj.reachable (G := R'.underlying) ⟨hab.1, ⟨e, hee⟩, he⟩))
        exact Relation.EqvGen.trans _ _ _ hstep ih
    · intro h
      induction h with
      | rel a b hab =>
        rcases hab with h0 | ⟨rfl, rfl⟩
        · obtain ⟨w⟩ := h0
          exact ⟨w.mapLe (R.deleteEdge_underlying_le e₀)⟩
        · by_cases huv : u = v
          · rw [huv]
          · exact SimpleGraph.Adj.reachable (G := R.underlying) ⟨huv, e₀, Or.inl ⟨rfl, rfl⟩⟩
      | refl _ => exact SimpleGraph.Reachable.refl _
      | symm _ _ _ ih => exact ih.symm
      | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2
  have hcard : R.numComps = Fintype.card (Quotient (Setoid.mk R1 (Relation.EqvGen.is_equivalence _))) := by
    unfold numComps
    apply Fintype.card_congr
    refine
      { toFun := Quotient.lift (fun x => Quotient.mk _ x) fun a b h => Quotient.sound ((hiff a b).mp h)
        invFun := Quotient.lift (fun x => Quotient.mk _ x) fun a b h => Quotient.sound ((hiff a b).mpr h)
        left_inv := fun q => Quotient.inductionOn q fun _ => rfl
        right_inv := fun q => Quotient.inductionOn q fun _ => rfl }
  rw [hcard]
  exact hadd

/-- Core deletion identity comparing `numOrbits` of `R.deleteEdge e₀` with the two-step dart removal
`rot2 = removeDart (removeDart R.rot (e₀, false)) (e₀, true)`. -/
private theorem deleteEdge_numOrbits_add_one (R : RibbonGraph V E) (e₀ : E) :
    let rot2 := removeDart (removeDart R.rot (e₀, false)) (e₀, true)
    numOrbits (R.deleteEdge e₀).alpha (R.deleteEdge e₀).beta + 1 =
      numOrbits (alphaOfPerm rot2) R.beta := by
  intro rot2
  let R' := R.deleteEdge e₀
  let α₂ := alphaOfPerm rot2
  have h01 : (e₀, false) ≠ (e₀, true) := by simp
  have hfix0 : rot2 (e₀, false) = (e₀, false) := by
    dsimp only [rot2]
    rw [removeDart_apply_ne _ (e₀, true) (e₀, false) h01, removeDart_apply_self]
    simp [h01]
  have hfix1 : rot2 (e₀, true) = (e₀, true) := removeDart_apply_self _ _
  have hfix0_symm : rot2.symm (e₀, false) = (e₀, false) :=
    rot2.injective (by rw [Equiv.apply_symm_apply, hfix0])
  have hfix1_symm : rot2.symm (e₀, true) = (e₀, true) :=
    rot2.injective (by rw [Equiv.apply_symm_apply, hfix1])
  -- On flags of `e ≠ e₀`, `α₂` and `R.beta` agree with `R'.alpha` and `R'.beta` via `inj`!
  let inj : (({ e : E // e ≠ e₀ } × Bool) × Bool) → ((E × Bool) × Bool) :=
    fun f => ((f.1.1.1, f.1.2), f.2)
  have hrot2_agree : ∀ d : { e : E // e ≠ e₀ } × Bool,
      rot2 (d.1.1, d.2) = ((R'.rot d).1.1, (R'.rot d).2) := by
    intro d
    let x : { p : E × Bool // p ≠ (e₀, false) ∧ p ≠ (e₀, true) } :=
      ⟨(d.1.1, d.2), by intro h; exact d.1.2 (congrArg Prod.fst h),
        by intro h; exact d.1.2 (congrArg Prod.fst h)⟩
    have hfr := removeDart_two_eq_firstReturn R.rot (e₀, false) (e₀, true) h01 x
    have hPeq : (fun p : E × Bool => p ≠ (e₀, false) ∧ p ≠ (e₀, true)) = (fun p : E × Bool => p.1 ≠ e₀) := by
      funext ⟨e, b⟩; apply propext; cases b <;> simp
    have hmatch : (firstReturn R.rot (fun p => p ≠ (e₀, false) ∧ p ≠ (e₀, true)) x).1 =
        (firstReturn R.rot (fun p => p.1 ≠ e₀) ⟨(d.1.1, d.2), d.1.2⟩).1 := by
      simp only [firstReturn_apply]
      congr 2
      exact retTime_congr R.rot (fun p => by rcases p with ⟨e, b⟩; cases b <;> simp) (d.1.1, d.2) _ _
    rw [← hfr, hmatch]
    rfl
  have hα_agree : ∀ f, α₂ (inj f) = inj (R'.alpha f) := by
    rintro ⟨d, s⟩
    cases s
    · have hsymm : rot2.symm (d.1.1, d.2) = ((R'.rot.symm d).1.1, (R'.rot.symm d).2) := by
        apply rot2.injective
        rw [Equiv.apply_symm_apply, hrot2_agree (R'.rot.symm d), Equiv.apply_symm_apply]
      simp [α₂, alphaOfPerm, inj, R', alpha, hsymm]
    · simp [α₂, alphaOfPerm, inj, R', alpha, hrot2_agree d]
  have hβ_agree : ∀ f, R.beta (inj f) = inj (R'.beta f) := by
    rintro ⟨⟨⟨e, he⟩, b⟩, s⟩; rfl
  -- The 4 flags of `e₀` form ONE isolated orbit of `⟨α₂, R.beta⟩`, closed under `α₂` and `R.beta`!
  let base0 : (E × Bool) × Bool := ((e₀, false), false)
  have hclosed_e0 : ∀ f, f.1.1 = e₀ → (α₂ f).1.1 = e₀ ∧ (R.beta f).1.1 = e₀ := by
    rintro ⟨⟨e, b⟩, s⟩ rfl
    cases b <;> cases s <;> simp [α₂, alphaOfPerm, beta, hfix0, hfix1, hfix0_symm, hfix1_symm]
  have hclosed_ne : ∀ f, f.1.1 ≠ e₀ → (α₂ f).1.1 ≠ e₀ ∧ (R.beta f).1.1 ≠ e₀ := by
    rintro ⟨⟨e, b⟩, s⟩ hne
    have h1 := hα_agree ((⟨e, hne⟩, b), s)
    have h2 := hβ_agree ((⟨e, hne⟩, b), s)
    exact ⟨by rw [h1]; exact (R'.alpha ((⟨e, hne⟩, b), s)).1.1.2,
           by rw [h2]; exact (R'.beta ((⟨e, hne⟩, b), s)).1.1.2⟩
  have horb_e0 : ∀ f, f.1.1 = e₀ → orbitRel α₂ R.beta f base0 := by
    rintro ⟨⟨e, b⟩, s⟩ (he : e = e₀)
    rw [he]
    have h0f_0t : orbitRel α₂ R.beta ((e₀, false), false) ((e₀, false), true) := by
      have : α₂ ((e₀, false), false) = ((e₀, false), true) := by simp [α₂, alphaOfPerm, hfix0_symm]
      rw [← this]; exact orbitRel_α _ _ _
    have h1f_1t : orbitRel α₂ R.beta ((e₀, true), false) ((e₀, true), true) := by
      have : α₂ ((e₀, true), false) = ((e₀, true), true) := by simp [α₂, alphaOfPerm, hfix1_symm]
      rw [← this]; exact orbitRel_α _ _ _
    have hcross : orbitRel α₂ R.beta ((e₀, true), false) ((e₀, false), xor true (R.twist e₀)) :=
      orbitRel_β _ _ _
    have h1_0 : orbitRel α₂ R.beta ((e₀, true), false) base0 := by
      cases ht : R.twist e₀
      · rw [ht] at hcross; exact Relation.EqvGen.trans _ _ _ hcross (Relation.EqvGen.symm _ _ h0f_0t)
      · rw [ht] at hcross; exact hcross
    cases b <;> cases s
    · exact Relation.EqvGen.refl _
    · exact Relation.EqvGen.symm _ _ h0f_0t
    · exact h1_0
    · exact Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ h1f_1t) h1_0
  have horb_pres : ∀ x y, orbitRel α₂ R.beta x y → (x.1.1 = e₀ ↔ y.1.1 = e₀) := by
    intro x y h
    induction h with
    | rel u v huv =>
      rcases huv with rfl | rfl
      · exact ⟨fun hu => (hclosed_e0 u hu).1, fun hv => by_contra fun hu => (hclosed_ne u hu).1 hv⟩
      · exact ⟨fun hu => (hclosed_e0 u hu).2, fun hv => by_contra fun hu => (hclosed_ne u hu).2 hv⟩
    | refl _ => exact Iff.rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2
  have horb_inj : ∀ x y, orbitRel α₂ R.beta (inj x) (inj y) ↔ orbitRel R'.alpha R'.beta x y := by
    intro x y
    constructor
    · intro h
      have hback : ∀ a b, orbitRel α₂ R.beta a b → ∀ (ha : a.1.1 ≠ e₀) (hb : b.1.1 ≠ e₀),
          orbitRel R'.alpha R'.beta ((⟨a.1.1, ha⟩, a.1.2), a.2) ((⟨b.1.1, hb⟩, b.1.2), b.2) := by
        intro a b hab
        induction hab with
        | rel u v huv =>
          intro hu hv
          rcases u with ⟨⟨ue, ub⟩, us⟩
          rcases huv with rfl | rfl
          · have h1 := hα_agree ((⟨ue, hu⟩, ub), us)
            dsimp only [inj] at h1
            have heq : ((⟨(α₂ ((ue, ub), us)).1.1, hv⟩, (α₂ ((ue, ub), us)).1.2), (α₂ ((ue, ub), us)).2) =
                R'.alpha ((⟨ue, hu⟩, ub), us) :=
              Prod.ext (Prod.ext (Subtype.ext (congrArg (fun f : (E × Bool) × Bool => f.1.1) h1))
                (congrArg (fun f : (E × Bool) × Bool => f.1.2) h1))
                (congrArg (fun f : (E × Bool) × Bool => f.2) h1)
            rw [heq]; exact orbitRel_α _ _ _
          · have h1 := hβ_agree ((⟨ue, hu⟩, ub), us)
            dsimp only [inj] at h1
            have heq : ((⟨(R.beta ((ue, ub), us)).1.1, hv⟩, (R.beta ((ue, ub), us)).1.2), (R.beta ((ue, ub), us)).2) =
                R'.beta ((⟨ue, hu⟩, ub), us) :=
              Prod.ext (Prod.ext (Subtype.ext (congrArg (fun f : (E × Bool) × Bool => f.1.1) h1))
                (congrArg (fun f : (E × Bool) × Bool => f.1.2) h1))
                (congrArg (fun f : (E × Bool) × Bool => f.2) h1)
            rw [heq]; exact orbitRel_β _ _ _
        | refl _ => intro _ _; exact Relation.EqvGen.refl _
        | symm _ _ _ ih => intro ha hb; exact Relation.EqvGen.symm _ _ (ih hb ha)
        | trans u v w huv _ ih1 ih2 =>
          intro hu hw
          have hv : v.1.1 ≠ e₀ := fun h => hu ((horb_pres u v huv).mpr h)
          exact Relation.EqvGen.trans _ _ _ (ih1 hu hv) (ih2 hv hw)
      exact hback (inj x) (inj y) h x.1.1.2 y.1.1.2
    · intro h
      induction h with
      | rel u v huv =>
        rcases huv with rfl | rfl
        · rw [← hα_agree]; exact orbitRel_α _ _ _
        · rw [← hβ_agree]; exact orbitRel_β _ _ _
      | refl _ => exact Relation.EqvGen.refl _
      | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
      | trans _ _ _ _ _ ih1 ih2 => exact Relation.EqvGen.trans _ _ _ ih1 ih2
  -- Bijection `Option (Quotient (orbitSetoid R'.alpha R'.beta)) ≃ Quotient (orbitSetoid α₂ R.beta)`!
  unfold numOrbits
  have hbij : Fintype.card (Option (Quotient (orbitSetoid R'.alpha R'.beta))) =
      Fintype.card (Quotient (orbitSetoid α₂ R.beta)) := by
    apply Fintype.card_congr
    refine
      { toFun := fun o =>
          match o with
          | none => Quotient.mk _ base0
          | some q => Quotient.lift (fun x => Quotient.mk (orbitSetoid α₂ R.beta) (inj x))
              (fun a b h => Quotient.sound ((horb_inj a b).mpr h)) q
        invFun := Quotient.lift (fun f =>
          if hf : f.1.1 = e₀ then none
          else some (Quotient.mk (orbitSetoid R'.alpha R'.beta) ((⟨f.1.1, hf⟩, f.1.2), f.2)))
          (fun a b h => by
            by_cases ha : a.1.1 = e₀
            · have hb : b.1.1 = e₀ := (horb_pres a b h).mp ha
              simp [ha, hb]
            · have hb : b.1.1 ≠ e₀ := fun hb' => ha ((horb_pres a b h).mpr hb')
              simp only [ha, hb, dite_false]
              congr 1; apply Quotient.sound
              exact (horb_inj _ _).mp h)
        left_inv := fun o => by
          cases o with
          | none => simp [base0]
          | some q =>
            refine Quotient.inductionOn q fun ⟨⟨⟨e, he⟩, b⟩, s⟩ => ?_
            simp [inj, he]
        right_inv := fun q => by
          refine Quotient.inductionOn q fun f => ?_
          by_cases hf : f.1.1 = e₀
          · simp only [Quotient.lift_mk, hf, dite_true]
            exact Quotient.sound (Relation.EqvGen.symm _ _ (horb_e0 f hf))
          · simp [hf, inj] }
  simpa [Fintype.card_option] using hbij

/-- Master Edge-Deletion Theorem:
Deleting any edge `e₀` never increases `eulerDefect`; moreover, `eulerDefect` is preserved if
the two sides of `e₀` lie on different faces OR if `e₀` is a bridge in `R`. -/
theorem eulerDefect_deleteEdge (R : RibbonGraph V E) (e₀ : E) :
    (R.deleteEdge e₀).eulerDefect ≤ R.eulerDefect ∧
    (¬ orbitRel R.alpha R.beta ((e₀, false), false) ((e₀, false), true) →
      (R.deleteEdge e₀).eulerDefect = R.eulerDefect) ∧
    (¬ (R.deleteEdge e₀).underlying.Reachable (R.vert (e₀, false)) (R.vert (e₀, true)) →
      (R.deleteEdge e₀).eulerDefect = R.eulerDefect) := by
  let R' := R.deleteEdge e₀
  let d₀ : E × Bool := (e₀, false)
  let d₁ : E × Bool := (e₀, true)
  let u := R.vert d₀
  let v := R.vert d₁
  let rot1 := removeDart R.rot d₀
  let rot2 := removeDart rot1 d₁
  let α₀ := R.alpha
  let α₁ := alphaOfPerm rot1
  let α₂ := alphaOfPerm rot2
  have h01 : d₀ ≠ d₁ := by simp [d₀, d₁]
  have hEcard : Fintype.card { e : E // e ≠ e₀ } + 1 = Fintype.card E := by
    have h1 := Fintype.card_subtype_compl (fun e : E => e = e₀)
    have h2 : Fintype.card { e : E // e = e₀ } = 1 := Fintype.card_unique
    have hpos : 1 ≤ Fintype.card E := Fintype.card_pos_iff.mpr ⟨e₀⟩
    change Fintype.card { e : E // ¬ e = e₀ } + 1 = Fintype.card E
    rw [h2] at h1; omega
  have hc_eq : R.numComps + (if R'.underlying.Reachable u v then 0 else 1) = R'.numComps :=
    R.deleteEdge_numComps e₀
  have horb_del : numOrbits R'.alpha R'.beta + 1 = numOrbits α₂ R.beta :=
    R.deleteEdge_numOrbits_add_one e₀
  -- Characterize `R'.isolatedVerts` in terms of `R.isolatedVerts`
  have hiso_sub : R.isolatedVerts ⊆ R'.isolatedVerts := fun w hw =>
    mem_filter.mpr ⟨mem_univ _, fun d h => (mem_filter.mp hw).2 (d.1.1, d.2) h⟩
  have hiso_new : ∀ w : V, w ∈ R'.isolatedVerts \ R.isolatedVerts ↔
      (w = u ∧ ∀ d, R.vert d = u → d.1 = e₀) ∨ (w = v ∧ ∀ d, R.vert d = v → d.1 = e₀) := by
    intro w
    simp only [mem_sdiff, isolatedVerts, mem_filter, mem_univ, true_and, not_forall, Classical.not_not]
    constructor
    · rintro ⟨hnone, ⟨⟨e, b⟩, hew⟩⟩
      have hee : e = e₀ := by
        by_contra hne
        exact hnone (⟨e, hne⟩, b) hew
      subst hee
      cases b
      · refine Or.inl ⟨hew.symm, fun ⟨e', b'⟩ h => ?_⟩
        by_contra hne; exact hnone (⟨e', hne⟩, b') (h.trans hew)
      · refine Or.inr ⟨hew.symm, fun ⟨e', b'⟩ h => ?_⟩
        by_contra hne; exact hnone (⟨e', hne⟩, b') (h.trans hew)
    · rintro (⟨rfl, hu⟩ | ⟨rfl, hv⟩)
      · exact ⟨fun ⟨⟨e, he⟩, b⟩ h => he (hu (e, b) h), ⟨d₀, rfl⟩⟩
      · exact ⟨fun ⟨⟨e, he⟩, b⟩ h => he (hv (e, b) h), ⟨d₁, rfl⟩⟩
  -- Helper: a dart `d` is fixed by `R.rot` iff it is the ONLY dart at `R.vert d`!
  have hrot_fix_iff : ∀ d : E × Bool, R.rot d = d ↔ ∀ d', R.vert d' = R.vert d → d' = d := by
    intro d
    constructor
    · intro hfix d' hd'
      obtain ⟨n, hn⟩ := R.rot_trans d d' hd'.symm
      have hpow : ∀ k : ℕ, (R.rot ^ k) d = d := fun k => by
        induction k with
        | zero => simp
        | succ k ih => rw [pow_succ', Equiv.Perm.mul_apply, ih, hfix]
      rw [hpow n] at hn; exact hn.symm
    · intro hall; exact hall (R.rot d) (R.rot_vert d)
  -- Helper: `rot1 d₁ = d₁` iff either `R.rot d₁ = d₁` (when `u ≠ v`) or `{d₀, d₁}` are the only darts at `u = v`
  have hrot1_fix : rot1 d₁ = d₁ ↔ (R.rot d₁ = d₁ ∨ (u = v ∧ R.rot d₁ = d₀ ∧ R.rot d₀ = d₁)) := by
    have h1 : rot1 d₁ = if R.rot d₁ = d₀ then R.rot d₀ else R.rot d₁ :=
      removeDart_apply_ne R.rot d₀ d₁ h01.symm
    by_cases hp : R.rot d₁ = d₀
    · have hval : rot1 d₁ = R.rot d₀ := by rw [h1]; simp [hp]
      rw [hval]
      constructor
      · intro h2
        exact Or.inr ⟨(R.rot_vert d₁ ▸ congrArg R.vert hp).symm, hp, h2⟩
      · rintro (h | ⟨_, _, h⟩)
        · exact (h01 (hp.symm.trans h)).elim
        · exact h
    · have hval : rot1 d₁ = R.rot d₁ := by rw [h1]; simp [hp]
      rw [hval]
      constructor
      · exact Or.inl
      · rintro (h | ⟨_, h, _⟩)
        · exact h
        · exact (hp h).elim
  -- Helper: `Step 2` splice always increases `numOrbits` by `+1` whenever `rot1 d₁ ≠ d₁`!
  have hstep2_inc : rot1 d₁ ≠ d₁ → numOrbits α₂ R.beta = numOrbits α₁ R.beta + 1 := by
    intro hne1
    have hα₂_eq : α₂ = splice α₁ (d₁, false) (d₁, true) := alphaOfPerm_removeDart rot1 d₁ hne1
    have hrot1_fix0 : rot1 d₀ = d₀ := removeDart_apply_self R.rot d₀
    have hrot1_fix0s : rot1.symm d₀ = d₀ := rot1.injective (by rw [Equiv.apply_symm_apply, hrot1_fix0])
    have hα1_0 : α₁ (d₀, false) = (d₀, true) := by simp [α₁, alphaOfPerm, hrot1_fix0s]
    have hα1_0' : α₁ (d₀, true) = (d₀, false) := by simp [α₁, alphaOfPerm, hrot1_fix0]
    have hα1_not_d0 : ∀ s : Bool, (d₀, s) ∉ ({(d₁, false), (d₁, true), α₁ (d₁, false), α₁ (d₁, true)} : Finset _) := by
      intro s hmem
      simp only [mem_insert, mem_singleton] at hmem
      rcases hmem with h | h | h | h
      · exact h01 (congrArg Prod.fst h)
      · exact h01 (congrArg Prod.fst h)
      · have h2 := congrArg α₁ h
        rw [alphaOfPerm_invol] at h2
        cases s <;> [rw [hα1_0] at h2; rw [hα1_0'] at h2] <;> exact h01 (congrArg Prod.fst h2)
      · have h2 := congrArg α₁ h
        rw [alphaOfPerm_invol] at h2
        cases s <;> [rw [hα1_0] at h2; rw [hα1_0'] at h2] <;> exact h01 (congrArg Prod.fst h2)
    have hα1_ne : α₁ (d₁, false) ≠ (d₁, true) := by
      intro h
      have hs : rot1.symm d₁ = d₁ := congrArg Prod.fst h
      exact hne1 (rot1.symm.injective (by rw [Equiv.symm_apply_apply, hs]))
    have hsp := oneSplice_orbits (alphaOfPerm_invol rot1) (alphaOfPerm_fpf rot1)
      R.beta_invol R.beta_fpf (show (d₁, false) ≠ (d₁, true) by simp) hα1_ne
    rw [hα₂_eq]
    apply hsp.2.1
    -- Show `baseRel (d₁, false) (d₁, true)` via `(d₁, false) -β-> (d₀, s) -α₁-> (d₀, !s) -β-> (d₁, true)`!
    let s := xor true (R.twist e₀)
    have hb1 : R.beta (d₁, false) = (d₀, s) := by simp [beta, d₀, d₁, s]
    have hb2 : R.beta (d₀, !s) = (d₁, true) := by
      cases ht : R.twist e₀ <;> simp [beta, d₀, d₁, s, ht]
    have ha1 : α₁ (d₀, s) = (d₀, !s) := by cases s <;> simp [hα1_0, hα1_0']
    exact Relation.EqvGen.trans _ (d₀, s) _
      (Relation.EqvGen.rel _ _ (Or.inl hb1.symm))
      (Relation.EqvGen.trans _ (d₀, !s) _
        (Relation.EqvGen.rel _ _ (Or.inr ⟨ha1.symm, fun hmem => by
          have : (d₀, s) ∈ ({(d₁, false), (d₁, true), α₁ (d₁, false), α₁ (d₁, true)} : Finset _) := by
            simp only [mem_insert, mem_singleton] at hmem ⊢; exact hmem
          exact hα1_not_d0 s this⟩))
        (Relation.EqvGen.rel _ _ (Or.inl hb2.symm)))
  -- Helper: when `R.rot d₀ = d₀`, `u` is isolated in `R'` and disconnected from `v`!
  have hleaf0_disc : R.rot d₀ = d₀ → u ≠ v ∧ ¬ R'.underlying.Reachable u v := by
    intro hfix0
    have huv : u ≠ v := fun h => h01 ((hrot_fix_iff d₀).mp hfix0 d₁ h.symm).symm
    refine ⟨huv, ?_⟩
    have hwalk : ∀ {a b : V}, R'.underlying.Walk a b → a = u → b = v → False := by
      intro a b w ha hb
      cases w with
      | nil => exact huv (ha.symm.trans hb)
      | cons hadj _ =>
        rcases hadj.2 with ⟨⟨e, he⟩, ⟨h1, _⟩ | ⟨_, h2⟩⟩
        · exact he (congrArg Prod.fst ((hrot_fix_iff d₀).mp hfix0 (e, false) (h1.trans ha)))
        · exact he (congrArg Prod.fst ((hrot_fix_iff d₀).mp hfix0 (e, true) (h2.trans ha)))
    rintro ⟨w⟩; exact hwalk w rfl rfl
  have hleaf1_disc : R.rot d₁ = d₁ → u ≠ v ∧ ¬ R'.underlying.Reachable u v := by
    intro hfix1
    have huv : u ≠ v := fun h => h01 ((hrot_fix_iff d₁).mp hfix1 d₀ h)
    refine ⟨huv, ?_⟩
    have hwalk : ∀ {a b : V}, R'.underlying.Walk a b → a = v → b = u → False := by
      intro a b w ha hb
      cases w with
      | nil => exact huv (hb.symm.trans ha)
      | cons hadj _ =>
        rcases hadj.2 with ⟨⟨e, he⟩, ⟨h1, _⟩ | ⟨_, h2⟩⟩
        · exact he (congrArg Prod.fst ((hrot_fix_iff d₁).mp hfix1 (e, false) (h1.trans ha)))
        · exact he (congrArg Prod.fst ((hrot_fix_iff d₁).mp hfix1 (e, true) (h2.trans ha)))
    rintro ⟨w⟩; exact hwalk w.reverse rfl rfl
  -- Split into the 4 cases on `(R.rot d₀ = d₀)` and `(rot1 d₁ = d₁)`!
  by_cases hfix0 : R.rot d₀ = d₀
  · have hrot1_eq : rot1 = R.rot := removeDart_eq_self_of_fixed R.rot d₀ hfix0
    have ⟨huv, hdisc⟩ := hleaf0_disc hfix0
    simp only [hdisc, ite_false] at hc_eq
    by_cases hfix1 : rot1 d₁ = d₁
    · -- Case 1: isolated edge `u — v` (`Δc = +1, Δiso = +2, Δorb = -1 ⇒ Δg = 0`)
      have hfix1' : R.rot d₁ = d₁ := hrot1_eq ▸ hfix1
      have hrot2_eq : rot2 = R.rot := (removeDart_eq_self_of_fixed rot1 d₁ hfix1).trans hrot1_eq
      have horb_eq : numOrbits R'.alpha R'.beta + 1 = numOrbits R.alpha R.beta := by
        simpa [α₂, rot2, hrot2_eq, alpha] using horb_del
      have hsdiff : R'.isolatedVerts \ R.isolatedVerts = {u, v} := by
        ext w; rw [hiso_new, mem_insert, mem_singleton]
        constructor
        · rintro (⟨rfl, _⟩ | ⟨rfl, _⟩) <;> simp
        · rintro (rfl | rfl)
          · exact Or.inl ⟨rfl, fun d hd => congrArg Prod.fst ((hrot_fix_iff d₀).mp hfix0 d hd)⟩
          · exact Or.inr ⟨rfl, fun d hd => congrArg Prod.fst ((hrot_fix_iff d₁).mp hfix1' d hd)⟩
      have hiso_card : R'.isolatedVerts.card = R.isolatedVerts.card + 2 := by
        have h1 : (R'.isolatedVerts \ R.isolatedVerts).card = 2 := by rw [hsdiff, card_pair huv]
        have h2 : (R'.isolatedVerts \ R.isolatedVerts).card + R.isolatedVerts.card = R'.isolatedVerts.card := by
          rw [card_sdiff, inter_eq_left.mpr hiso_sub]; have := card_le_card hiso_sub; omega
        omega
      have hg_eq : R'.eulerDefect = R.eulerDefect := by
        unfold eulerDefect numFaces; omega
      exact ⟨hg_eq.le, fun _ => hg_eq, fun _ => hg_eq⟩
    · -- Case 2: leaf at `u`, `deg(v) ≥ 2` (`Δc = +1, Δiso = +1, Δorb = 0 ⇒ Δg = 0`)
      have hne1' : R.rot d₁ ≠ d₁ := hrot1_eq ▸ hfix1
      have hstep2 := hstep2_inc hfix1
      have horb_eq : numOrbits R'.alpha R'.beta = numOrbits R.alpha R.beta := by
        have hα1_eq : α₁ = R.alpha := by simp [α₁, hrot1_eq, alpha]
        rw [hα1_eq] at hstep2; omega
      have hnot_v : ¬ ∀ d, R.vert d = v → d.1 = e₀ := by
        intro hall
        have hrv : R.vert (R.rot d₁) = v := R.rot_vert d₁
        have he1 : (R.rot d₁).1 = e₀ := hall (R.rot d₁) hrv
        rcases hdt : R.rot d₁ with ⟨e, b⟩
        rw [hdt] at he1 hrv hne1'
        change e = e₀ at he1; rw [he1] at hrv hne1'
        cases b
        · exact huv (show u = v from hrv)
        · exact hne1' rfl
      have hsdiff : R'.isolatedVerts \ R.isolatedVerts = {u} := by
        ext w; rw [hiso_new, mem_singleton]
        constructor
        · rintro (⟨rfl, _⟩ | ⟨_, hv⟩)
          · rfl
          · exact (hnot_v hv).elim
        · rintro rfl
          exact Or.inl ⟨rfl, fun d hd => congrArg Prod.fst ((hrot_fix_iff d₀).mp hfix0 d hd)⟩
      have hiso_card : R'.isolatedVerts.card = R.isolatedVerts.card + 1 := by
        have h1 : (R'.isolatedVerts \ R.isolatedVerts).card = 1 := by rw [hsdiff, card_singleton]
        have h2 : (R'.isolatedVerts \ R.isolatedVerts).card + R.isolatedVerts.card = R'.isolatedVerts.card := by
          rw [card_sdiff, inter_eq_left.mpr hiso_sub]; have := card_le_card hiso_sub; omega
        omega
      have hg_eq : R'.eulerDefect = R.eulerDefect := by
        unfold eulerDefect numFaces; omega
      exact ⟨hg_eq.le, fun _ => hg_eq, fun _ => hg_eq⟩
  · -- `R.rot d₀ ≠ d₀`: Step 1 is a genuine splice!
    have hα₁_eq : α₁ = splice α₀ (d₀, false) (d₀, true) := alphaOfPerm_removeDart R.rot d₀ hfix0
    have hα0_ne : α₀ (d₀, false) ≠ (d₀, true) := by
      intro h
      have hs : R.rot.symm d₀ = d₀ := congrArg Prod.fst h
      exact hfix0 (R.rot.symm.injective (by rw [Equiv.symm_apply_apply, hs]))
    have hsp1 := oneSplice_orbits R.alpha_invol R.alpha_fpf R.beta_invol R.beta_fpf
      (show (d₀, false) ≠ (d₀, true) by simp) hα0_ne
    by_cases hfix1 : rot1 d₁ = d₁
    · rcases hrot1_fix.mp hfix1 with hfix1' | ⟨huv, hrd1, hrd0⟩
      · -- Case 3a: leaf at `v`, `deg(u) ≥ 2` (`Δc = +1, Δiso = +1, Δorb = 0 ⇒ Δg = 0`)
        have ⟨huv, hdisc⟩ := hleaf1_disc hfix1'
        simp only [hdisc, ite_false] at hc_eq
        have hrot2_eq : rot2 = rot1 := removeDart_eq_self_of_fixed rot1 d₁ hfix1
        have hα₂_eq : α₂ = α₁ := by simp [α₂, α₁, hrot2_eq]
        -- Show `baseRel₁ (d₀, false) (d₀, true)` because `R.rot d₁ = d₁`!
        have hfix1s : R.rot.symm d₁ = d₁ := R.rot.injective (by rw [Equiv.apply_symm_apply, hfix1'])
        have hα0_1 : α₀ (d₁, false) = (d₁, true) := by simp [α₀, alpha, alphaOfPerm, hfix1s]
        have hα0_1' : α₀ (d₁, true) = (d₁, false) := by simp [α₀, alpha, alphaOfPerm, hfix1']
        have hnotS1 : ∀ s : Bool, (d₁, s) ∉ ({(d₀, false), (d₀, true), α₀ (d₀, false), α₀ (d₀, true)} : Finset _) := by
          intro s hmem
          simp only [mem_insert, mem_singleton] at hmem
          rcases hmem with h | h | h | h
          · exact h01 (congrArg Prod.fst h).symm
          · exact h01 (congrArg Prod.fst h).symm
          · have h2 := congrArg α₀ h; rw [R.alpha_invol] at h2
            cases s <;> [rw [hα0_1] at h2; rw [hα0_1'] at h2] <;> exact h01 (congrArg Prod.fst h2).symm
          · have h2 := congrArg α₀ h; rw [R.alpha_invol] at h2
            cases s <;> [rw [hα0_1] at h2; rw [hα0_1'] at h2] <;> exact h01 (congrArg Prod.fst h2).symm
        have hstep1 : numOrbits α₁ R.beta = numOrbits α₀ R.beta + 1 := by
          rw [hα₁_eq]; apply hsp1.2.1
          let s := xor true (R.twist e₀)
          have hb1 : R.beta (d₀, false) = (d₁, s) := by simp [beta, d₀, d₁, s]
          have hb2 : R.beta (d₁, !s) = (d₀, true) := by
            cases ht : R.twist e₀ <;> simp [beta, d₀, d₁, s, ht]
          have ha1 : α₀ (d₁, s) = (d₁, !s) := by cases s <;> simp [hα0_1, hα0_1']
          exact Relation.EqvGen.trans _ (d₁, s) _
            (Relation.EqvGen.rel _ _ (Or.inl hb1.symm))
            (Relation.EqvGen.trans _ (d₁, !s) _
              (Relation.EqvGen.rel _ _ (Or.inr ⟨ha1.symm, fun hmem => by
                have : (d₁, s) ∈ ({(d₀, false), (d₀, true), α₀ (d₀, false), α₀ (d₀, true)} : Finset _) := by
                  simp only [mem_insert, mem_singleton] at hmem ⊢; exact hmem
                exact hnotS1 s this⟩))
              (Relation.EqvGen.rel _ _ (Or.inl hb2.symm)))
        have horb_eq : numOrbits R'.alpha R'.beta = numOrbits R.alpha R.beta := by
          rw [hα₂_eq] at horb_del
          dsimp only [α₀] at hstep1
          omega
        have hnot_u : ¬ ∀ d, R.vert d = u → d.1 = e₀ := by
          intro hall
          have hru : R.vert (R.rot d₀) = u := R.rot_vert d₀
          have he1 : (R.rot d₀).1 = e₀ := hall (R.rot d₀) hru
          rcases hdt : R.rot d₀ with ⟨e, b⟩
          rw [hdt] at he1 hru hfix0
          change e = e₀ at he1; rw [he1] at hru hfix0
          cases b
          · exact hfix0 rfl
          · exact huv (show u = v from hru.symm)
        have hsdiff : R'.isolatedVerts \ R.isolatedVerts = {v} := by
          ext w; rw [hiso_new, mem_singleton]
          constructor
          · rintro (⟨_, hu⟩ | ⟨rfl, _⟩)
            · exact (hnot_u hu).elim
            · rfl
          · rintro rfl
            exact Or.inr ⟨rfl, fun d hd => congrArg Prod.fst ((hrot_fix_iff d₁).mp hfix1' d hd)⟩
        have hiso_card : R'.isolatedVerts.card = R.isolatedVerts.card + 1 := by
          have h1 : (R'.isolatedVerts \ R.isolatedVerts).card = 1 := by rw [hsdiff, card_singleton]
          have h2 : (R'.isolatedVerts \ R.isolatedVerts).card + R.isolatedVerts.card = R'.isolatedVerts.card := by
            rw [card_sdiff, inter_eq_left.mpr hiso_sub]; have := card_le_card hiso_sub; omega
          omega
        have hg_eq : R'.eulerDefect = R.eulerDefect := by
          unfold eulerDefect numFaces; omega
        exact ⟨hg_eq.le, fun _ => hg_eq, fun _ => hg_eq⟩
      · -- Case 3b: isolated loop at `u = v` (`Δc = 0, Δiso = +1`, cancels drop of 4-cycle!)
        have hreach : R'.underlying.Reachable u v := by rw [huv]
        simp only [hreach, ite_true, add_zero] at hc_eq
        have hrot2_eq : rot2 = rot1 := removeDart_eq_self_of_fixed rot1 d₁ hfix1
        have hα₂_eq : α₂ = α₁ := by simp [α₂, α₁, hrot2_eq]
        have hall_u : ∀ d, R.vert d = u → d.1 = e₀ := by
          intro d hd
          obtain ⟨n, hn⟩ := R.rot_trans d₀ d hd.symm
          have hpow : ∀ k : ℕ, (R.rot ^ k) d₀ = d₀ ∨ (R.rot ^ k) d₀ = d₁ := fun k => by
            induction k with
            | zero => exact Or.inl rfl
            | succ k ih =>
              rw [pow_succ', Equiv.Perm.mul_apply]
              rcases ih with h | h
              · rw [h, hrd0]; exact Or.inr rfl
              · rw [h, hrd1]; exact Or.inl rfl
          rcases hpow n with h | h
          · rw [← hn, h]
          · rw [← hn, h]
        have hsdiff : R'.isolatedVerts \ R.isolatedVerts = {u} := by
          ext w; rw [hiso_new, mem_singleton]
          constructor
          · rintro (⟨rfl, _⟩ | ⟨rfl, _⟩); rfl; exact huv.symm
          · rintro rfl; exact Or.inl ⟨rfl, hall_u⟩
        have hiso_card : R'.isolatedVerts.card = R.isolatedVerts.card + 1 := by
          have h1 : (R'.isolatedVerts \ R.isolatedVerts).card = 1 := by rw [hsdiff, card_singleton]
          have h2 : (R'.isolatedVerts \ R.isolatedVerts).card + R.isolatedVerts.card = R'.isolatedVerts.card := by
            rw [card_sdiff, inter_eq_left.mpr hiso_sub]; have := card_le_card hiso_sub; omega
          omega
        have hf_eq : R'.numFaces = numOrbits α₁ R.beta + R.isolatedVerts.card := by
          unfold numFaces; rw [hα₂_eq] at horb_del; omega
        refine ⟨?_, ?_, fun h => (h hreach).elim⟩
        · by_cases horb : orbitRel R.alpha R.beta (d₀, false) (d₀, true)
          · have hge := (hsp1.2.2 horb).1
            rw [← hα₁_eq] at hge
            change R'.eulerDefect ≤ R.eulerDefect
            unfold eulerDefect; rw [hf_eq]; unfold numFaces; omega
          · have heq := hsp1.1 horb
            rw [← hα₁_eq] at heq
            change R'.eulerDefect ≤ R.eulerDefect
            unfold eulerDefect; rw [hf_eq]; unfold numFaces; omega
        · intro horb
          have heq := hsp1.1 horb
          rw [← hα₁_eq] at heq
          change R'.eulerDefect = R.eulerDefect
          unfold eulerDefect; rw [hf_eq]; unfold numFaces; omega
    · -- Case 4: `R.rot d₀ ≠ d₀` and `rot1 d₁ ≠ d₁` (neither endpoint becomes isolated!)
      have hstep2 := hstep2_inc hfix1
      have horb_eq : numOrbits R'.alpha R'.beta = numOrbits α₁ R.beta := by omega
      have hnot_u : ¬ ∀ d, R.vert d = u → d.1 = e₀ := by
        intro hall
        have hru : R.vert (R.rot d₀) = u := R.rot_vert d₀
        have he1 : (R.rot d₀).1 = e₀ := hall (R.rot d₀) hru
        rcases hdt : R.rot d₀ with ⟨e, b⟩
        rw [hdt] at he1 hru hfix0
        change e = e₀ at he1; rw [he1] at hru hfix0 hdt
        cases b
        · exact hfix0 rfl
        · have hru1 : R.vert (R.rot d₁) = u := (R.rot_vert d₁).trans hru
          have he2 : (R.rot d₁).1 = e₀ := hall (R.rot d₁) hru1
          rcases hdt1 : R.rot d₁ with ⟨e2, b2⟩
          rw [hdt1] at he2
          change e2 = e₀ at he2; rw [he2] at hdt1
          cases b2
          · exact hfix1 (hrot1_fix.mpr (Or.inr ⟨hru.symm, hdt1, hdt⟩))
          · exact h01 (R.rot.injective (hdt.trans hdt1.symm))
      have hnot_v : ¬ ∀ d, R.vert d = v → d.1 = e₀ := by
        intro hall
        have hfix1' : R.rot d₁ ≠ d₁ := fun h => hfix1 (hrot1_fix.mpr (Or.inl h))
        have hrv : R.vert (R.rot d₁) = v := R.rot_vert d₁
        have he1 : (R.rot d₁).1 = e₀ := hall (R.rot d₁) hrv
        rcases hdt : R.rot d₁ with ⟨e, b⟩
        rw [hdt] at he1 hrv hfix1'
        change e = e₀ at he1; rw [he1] at hrv hfix1'
        cases b
        · have huv : u = v := hrv
          exact hnot_u (fun d hd => hall d (hd.trans huv))
        · exact hfix1' rfl
      have hiso_eq : R'.isolatedVerts = R.isolatedVerts := by
        apply Subset.antisymm _ hiso_sub
        intro w hw
        by_contra hnot
        rcases (hiso_new w).mp (mem_sdiff.mpr ⟨hw, hnot⟩) with ⟨_, hu⟩ | ⟨_, hv⟩
        · exact hnot_u hu
        · exact hnot_v hv
      have hf_eq : R'.numFaces = numOrbits α₁ R.beta + R.isolatedVerts.card := by
        unfold numFaces; rw [horb_eq, hiso_eq]
      by_cases hreach : R'.underlying.Reachable u v
      · simp only [hreach, ite_true, add_zero] at hc_eq
        refine ⟨?_, ?_, fun h => (h hreach).elim⟩
        · by_cases horb : orbitRel R.alpha R.beta (d₀, false) (d₀, true)
          · have hge := (hsp1.2.2 horb).1
            rw [← hα₁_eq] at hge
            change R'.eulerDefect ≤ R.eulerDefect
            unfold eulerDefect; rw [hf_eq]; unfold numFaces; omega
          · have heq := hsp1.1 horb
            rw [← hα₁_eq] at heq
            change R'.eulerDefect ≤ R.eulerDefect
            unfold eulerDefect; rw [hf_eq]; unfold numFaces; omega
        · intro horb
          have heq := hsp1.1 horb
          rw [← hα₁_eq] at heq
          change R'.eulerDefect = R.eulerDefect
          unfold eulerDefect; rw [hf_eq]; unfold numFaces; omega
      · -- Subcase 4b: `e₀` is a bridge (`¬ R'.underlying.Reachable u v`, `Δc = +1`)!
        simp only [hreach, ite_false] at hc_eq
        have huv : u ≠ v := fun h => hreach (h ▸ SimpleGraph.Reachable.refl _)
        -- Invariant predicate `P` closed under `baseRel₁`: separates `{(d₀, F), (d₀, T)}` from `{α₀ (d₀, F), α₀ (d₀, T)}`!
        let S₁ : Finset ((E × Bool) × Bool) := {(d₀, false), (d₀, true), α₀ (d₀, false), α₀ (d₀, true)}
        let P (f : (E × Bool) × Bool) : Prop :=
          f = (d₀, false) ∨ f = (d₀, true) ∨ R'.underlying.Reachable v (R.vert f.1)
        have hS₁α : ∀ z, α₀ z ∈ S₁ ↔ z ∈ S₁ := by
          intro z
          simp only [S₁, mem_insert, mem_singleton]
          constructor
          · rintro (h | h | h | h)
            · exact Or.inr (Or.inr (Or.inl (by rw [← h, R.alpha_invol])))
            · exact Or.inr (Or.inr (Or.inr (by rw [← h, R.alpha_invol])))
            · exact Or.inl (α₀.injective h)
            · exact Or.inr (Or.inl (α₀.injective h))
          · rintro (rfl | rfl | rfl | rfl)
            · exact Or.inr (Or.inr (Or.inl rfl))
            · exact Or.inr (Or.inr (Or.inr rfl))
            · exact Or.inl (R.alpha_invol _)
            · exact Or.inr (Or.inl (R.alpha_invol _))
        have hP_closed : ∀ x y,
            Relation.EqvGen (fun a b => b = R.beta a ∨ (b = α₀ a ∧ a ∉ S₁)) x y → (P x ↔ P y) := by
          intro x y hxy
          have hβP : ∀ a, P a → P (R.beta a) := by
            rintro ⟨⟨e, b⟩, s⟩ ha
            by_cases hee : e = e₀
            · rw [hee]
              cases b
              · exact Or.inr (Or.inr (by simp [beta, v, d₁]))
              · cases hs : xor (!s) (R.twist e₀)
                · exact Or.inl (by change ((e₀, !true), xor (!s) (R.twist e₀)) = (d₀, false); rw [hs]; rfl)
                · exact Or.inr (Or.inl (by change ((e₀, !true), xor (!s) (R.twist e₀)) = (d₀, true); rw [hs]; rfl))
            · rcases ha with h | h | hr
              · exact (hee (congrArg (fun f => f.1.1) h)).elim
              · exact (hee (congrArg (fun f => f.1.1) h)).elim
              · refine Or.inr (Or.inr (hr.trans ?_))
                by_cases hveq : R.vert (e, b) = R.vert (e, !b)
                · change R'.underlying.Reachable (R.vert (e, b)) (R.vert (e, !b))
                  rw [hveq]
                · apply SimpleGraph.Adj.reachable (G := R'.underlying)
                  refine ⟨hveq, ⟨e, hee⟩, ?_⟩
                  cases b
                  · exact Or.inl ⟨rfl, rfl⟩
                  · exact Or.inr ⟨rfl, rfl⟩
          have hαP : ∀ a, a ∉ S₁ → P a → P (α₀ a) := by
            intro a haS haP
            have hne0f : a ≠ (d₀, false) := fun h => haS (h ▸ mem_insert_self _ _)
            have hne0t : a ≠ (d₀, true) := fun h => haS (h ▸ mem_insert_of_mem (mem_insert_self _ _))
            have hvr : R'.underlying.Reachable v (R.vert a.1) := by
              rcases haP with h | h | hr
              · exact (hne0f h).elim
              · exact (hne0t h).elim
              · exact hr
            have hveq : R.vert (α₀ a).1 = R.vert a.1 := by
              rcases a with ⟨d, s⟩; cases s
              · exact R.rot_symm_vert d
              · exact R.rot_vert d
            exact Or.inr (Or.inr (hveq.symm ▸ hvr))
          induction hxy with
          | rel a b hab =>
            rcases hab with rfl | ⟨rfl, haS⟩
            · exact ⟨hβP a, fun h => by simpa [R.beta_invol] using hβP (R.beta a) h⟩
            · have hαS : α₀ a ∉ S₁ := fun h => haS ((hS₁α a).mp h)
              exact ⟨hαP a haS, fun h => by have := hαP (α₀ a) hαS h; rwa [R.alpha_invol] at this⟩
          | refl _ => exact Iff.rfl
          | symm _ _ _ ih => exact ih.symm
          | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2
        obtain ⟨y, hyS, hyne, hyrel⟩ := exists_baseRel_mate R.alpha_invol R.alpha_fpf
          R.beta_invol R.beta_fpf S₁ hS₁α (d₀, false) (mem_insert_self _ _)
        have hPy : P y := (hP_closed (d₀, false) y hyrel).mp (Or.inl rfl)
        have hy_eq : y = (d₀, true) := by
          simp only [S₁, mem_insert, mem_singleton] at hyS
          rcases hyS with h | h | h | h
          · exact (hyne h).elim
          · exact h
          · subst h
            rcases hPy with h1 | h1 | hr
            · exact (R.alpha_fpf _ h1).elim
            · exact (hα0_ne h1).elim
            · have : R.vert (α₀ (d₀, false)).1 = u := R.rot_symm_vert d₀
              rw [this] at hr; exact (hreach hr.symm).elim
          · subst h
            rcases hPy with h1 | h1 | hr
            · exact (hα0_ne (by rw [← h1, R.alpha_invol])).elim
            · exact (R.alpha_fpf _ h1).elim
            · have : R.vert (α₀ (d₀, true)).1 = u := R.rot_vert d₀
              rw [this] at hr; exact (hreach hr.symm).elim
        have hstep1 : numOrbits α₁ R.beta = numOrbits R.alpha R.beta + 1 := by
          rw [hα₁_eq]; apply hsp1.2.1
          have hmono : ∀ {r₁ r₂ : ((E × Bool) × Bool) → ((E × Bool) × Bool) → Prop},
              (∀ a b, r₁ a b → r₂ a b) → ∀ x y, Relation.EqvGen r₁ x y → Relation.EqvGen r₂ x y := by
            intro r₁ r₂ hsub x y h
            induction h with
            | rel a b hab => exact Relation.EqvGen.rel _ _ (hsub a b hab)
            | refl _ => exact Relation.EqvGen.refl _
            | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
            | trans _ _ _ _ _ ih1 ih2 => exact Relation.EqvGen.trans _ _ _ ih1 ih2
          apply hmono _ _ _ (hy_eq ▸ hyrel)
          rintro a b (rfl | ⟨rfl, haS⟩)
          · exact Or.inl rfl
          · exact Or.inr ⟨rfl, fun hmem => haS (by
              simp only [S₁, mem_insert, mem_singleton] at hmem ⊢; exact hmem)⟩
        have hg_eq : R'.eulerDefect = R.eulerDefect := by
          unfold eulerDefect; rw [hf_eq]; unfold numFaces; omega
        exact ⟨hg_eq.le, fun _ => hg_eq, fun _ => hg_eq⟩

theorem eulerDefect_deleteEdge_le (R : RibbonGraph V E) (e₀ : E) :
    (R.deleteEdge e₀).eulerDefect ≤ R.eulerDefect :=
  (R.eulerDefect_deleteEdge e₀).1

theorem eulerDefect_deleteEdge_eq_of_diff_faces (R : RibbonGraph V E) (e₀ : E)
    (h : ¬ orbitRel R.alpha R.beta ((e₀, false), false) ((e₀, false), true)) :
    (R.deleteEdge e₀).eulerDefect = R.eulerDefect :=
  (R.eulerDefect_deleteEdge e₀).2.1 h

theorem eulerDefect_deleteEdge_eq_of_bridge (R : RibbonGraph V E) (e₀ : E)
    (h : ¬ (R.deleteEdge e₀).underlying.Reachable (R.vert (e₀, false)) (R.vert (e₀, true))) :
    (R.deleteEdge e₀).eulerDefect = R.eulerDefect :=
  (R.eulerDefect_deleteEdge e₀).2.2 h

/-! ### Part 5: Isolated Vertex Deletion, Nonnegativity, Restrictions, Forests, and Disjoint Additivity -/

/-- Deleting an isolated vertex `v₀` preserves `eulerDefect` (`Δc = -1, Δv = -1, Δf = -1`). -/
def deleteIsolatedVert (R : RibbonGraph V E) (v₀ : V) (hv₀ : v₀ ∈ R.isolatedVerts) :
    RibbonGraph { v : V // v ≠ v₀ } E where
  vert d := ⟨R.vert d, (mem_filter.mp hv₀).2 d⟩
  rot := R.rot
  rot_vert d := Subtype.ext (R.rot_vert d)
  rot_trans d₁ d₂ h := R.rot_trans d₁ d₂ (congrArg Subtype.val h)
  twist := R.twist

theorem eulerDefect_deleteIsolatedVert (R : RibbonGraph V E) (v₀ : V) (hv₀ : v₀ ∈ R.isolatedVerts) :
    (R.deleteIsolatedVert v₀ hv₀).eulerDefect = R.eulerDefect := by
  let R' := R.deleteIsolatedVert v₀ hv₀
  have hV : Fintype.card { v : V // v ≠ v₀ } + 1 = Fintype.card V := by
    have h1 := Fintype.card_subtype_compl (fun v : V => v = v₀)
    have h2 : Fintype.card { v : V // v = v₀ } = 1 := Fintype.card_unique
    have hpos : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr ⟨v₀⟩
    change Fintype.card { v : V // ¬ v = v₀ } + 1 = Fintype.card V
    rw [h2] at h1; omega
  have hno_adj : ∀ w : V, ¬ R.underlying.Adj v₀ w := fun w ⟨_, e, h⟩ => by
    rcases h with ⟨h1, _⟩ | ⟨_, h2⟩
    · exact (mem_filter.mp hv₀).2 (e, false) h1
    · exact (mem_filter.mp hv₀).2 (e, true) h2
  have hreach_v0 : ∀ w : V, R.underlying.Reachable v₀ w ↔ w = v₀ := fun w =>
    ⟨fun ⟨wl⟩ => by cases wl with | nil => rfl | cons h _ => exact (hno_adj _ h).elim,
     fun h => h ▸ SimpleGraph.Reachable.refl _⟩
  have hreach_sub : ∀ x y : { v : V // v ≠ v₀ },
      R'.underlying.Reachable x y ↔ R.underlying.Reachable x.1 y.1 := by
    intro x y
    constructor
    · rintro ⟨w⟩
      induction w with
      | nil => exact SimpleGraph.Reachable.refl _
      | @cons a b c hab _ ih =>
        have hstep : R.underlying.Adj a.1 b.1 := by
          refine ⟨fun h => hab.1 (Subtype.ext h), ?_⟩
          rcases hab.2 with ⟨e, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
          · exact ⟨e, Or.inl ⟨congrArg Subtype.val h1, congrArg Subtype.val h2⟩⟩
          · exact ⟨e, Or.inr ⟨congrArg Subtype.val h1, congrArg Subtype.val h2⟩⟩
        exact hstep.reachable.trans ih
    · rintro ⟨w⟩
      have hwalk : ∀ {a b : V}, R.underlying.Walk a b → ∀ (ha : a ≠ v₀) (hb : b ≠ v₀),
          R'.underlying.Reachable ⟨a, ha⟩ ⟨b, hb⟩ := by
        intro a b w
        induction w with
        | nil => intro _ _; exact SimpleGraph.Reachable.refl _
        | @cons a b c hab _ ih =>
          intro ha hc
          have hb : b ≠ v₀ := fun h => hno_adj a (h ▸ hab.symm)
          have hstep : R'.underlying.Adj ⟨a, ha⟩ ⟨b, hb⟩ := by
            refine ⟨fun h => hab.1 (congrArg Subtype.val h), ?_⟩
            rcases hab.2 with ⟨e, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
            · exact ⟨e, Or.inl ⟨Subtype.ext h1, Subtype.ext h2⟩⟩
            · exact ⟨e, Or.inr ⟨Subtype.ext h1, Subtype.ext h2⟩⟩
          exact hstep.reachable.trans (ih hb hc)
      exact hwalk w x.2 y.2
  have hc : R'.numComps + 1 = R.numComps := by
    unfold numComps
    have hbij : Fintype.card (Option (Quotient R'.compSetoid)) = Fintype.card (Quotient R.compSetoid) := by
      apply Fintype.card_congr
      refine
        { toFun := fun o => match o with
            | none => Quotient.mk _ v₀
            | some q => Quotient.lift (fun x => Quotient.mk R.compSetoid x.1)
                (fun a b h => Quotient.sound ((hreach_sub a b).mp h)) q
          invFun := Quotient.lift (fun v => if h : v = v₀ then none
            else some (Quotient.mk R'.compSetoid ⟨v, h⟩))
            (fun a b hab => by
              by_cases ha : a = v₀
              · have hb : b = v₀ := (hreach_v0 b).mp (ha ▸ hab)
                simp [ha, hb]
              · have hb : b ≠ v₀ := fun hb' => ha ((hreach_v0 a).mp (hb' ▸ hab.symm))
                simp only [ha, hb, dite_false]
                congr 1; apply Quotient.sound; exact (hreach_sub _ _).mpr hab)
          left_inv := fun o => by
            cases o with
            | none => simp
            | some q => refine Quotient.inductionOn q fun ⟨v, hv⟩ => ?_; simp [hv]
          right_inv := fun q => by
            refine Quotient.inductionOn q fun v => ?_
            by_cases hv : v = v₀
            · subst hv; simp
            · simp [hv] }
    simpa [Fintype.card_option] using hbij
  have hiso : R'.isolatedVerts.card + 1 = R.isolatedVerts.card := by
    have hbij : R'.isolatedVerts.card = (R.isolatedVerts.erase v₀).card := by
      apply Finset.card_bij (fun x _ => x.1)
      · intro x hx
        exact mem_erase.mpr ⟨x.2, mem_filter.mpr ⟨mem_univ _, fun d h => (mem_filter.mp hx).2 d (Subtype.ext h)⟩⟩
      · intro a _ b _ h; exact Subtype.ext h
      · intro v hv
        rcases mem_erase.mp hv with ⟨hne, hvis⟩
        exact ⟨⟨v, hne⟩, mem_filter.mpr ⟨mem_univ _, fun d h => (mem_filter.mp hvis).2 d (congrArg Subtype.val h)⟩, rfl⟩
    rw [hbij, card_erase_of_mem hv₀]
    have : 1 ≤ R.isolatedVerts.card := card_pos.mpr ⟨v₀, hv₀⟩
    omega
  have horb : numOrbits R'.alpha R'.beta = numOrbits R.alpha R.beta := rfl
  change R'.eulerDefect = R.eulerDefect
  unfold eulerDefect numFaces
  omega

/-- An edgeless ribbon graph has `eulerDefect = 0`. -/
theorem eulerDefect_empty (R : RibbonGraph V E) (hE : IsEmpty E) : R.eulerDefect = 0 := by
  have hE0 : Fintype.card E = 0 := Fintype.card_eq_zero
  have horb0 : numOrbits R.alpha R.beta = 0 := by
    unfold numOrbits
    have : IsEmpty ((E × Bool) × Bool) := ⟨fun f => hE.false f.1.1⟩
    have : IsEmpty (Quotient (orbitSetoid R.alpha R.beta)) :=
      ⟨fun q => Quotient.inductionOn q fun f => hE.false f.1.1⟩
    exact Fintype.card_eq_zero
  have hiso : R.isolatedVerts.card = Fintype.card V := by
    have : R.isolatedVerts = univ := by
      ext v; simp only [isolatedVerts, mem_filter, mem_univ, true_and, iff_true]
      intro d; exact hE.elim d.1
    rw [this, card_univ]
  have hc : R.numComps = Fintype.card V := by
    unfold numComps
    have hwalk : ∀ {a b : V}, R.underlying.Walk a b → a = b := fun w => by
      cases w with
      | nil => rfl
      | cons h _ => rcases h.2 with ⟨e, _⟩; exact (hE.false e).elim
    apply Fintype.card_congr
    refine
      { toFun := Quotient.lift id fun _ _ ⟨w⟩ => hwalk w
        invFun := fun v => Quotient.mk _ v
        left_inv := fun q => Quotient.inductionOn q fun _ => rfl
        right_inv := fun _ => rfl }
  unfold eulerDefect numFaces
  omega

/-- Every ribbon graph has nonnegative Euler defect (`0 ≤ 2c - v + e - f`). -/
theorem eulerDefect_nonneg (R : RibbonGraph V E) : 0 ≤ R.eulerDefect := by
  suffices h : ∀ n : ℕ, ∀ {V' E' : Type} [Fintype V'] [DecidableEq V'] [Fintype E'] [DecidableEq E']
      (R' : RibbonGraph V' E'), Fintype.card E' = n → 0 ≤ R'.eulerDefect from
    h (Fintype.card E) R rfl
  intro n
  induction n with
  | zero =>
    intro V' E' _ _ _ _ R' h0
    have hE : IsEmpty E' := Fintype.card_eq_zero_iff.mp h0
    rw [R'.eulerDefect_empty hE]
  | succ n ih =>
    intro V' E' _ _ _ _ R' hcard
    have hne : Nonempty E' := Fintype.card_pos_iff.mp (by omega)
    obtain ⟨e₀⟩ := hne
    have hcard' : Fintype.card { e : E' // e ≠ e₀ } = n := by
      have h1 := Fintype.card_subtype_compl (fun e : E' => e = e₀)
      have h2 : Fintype.card { e : E' // e = e₀ } = 1 := Fintype.card_unique
      change Fintype.card { e : E' // ¬ e = e₀ } = n
      rw [h2] at h1; omega
    exact (ih (R'.deleteEdge e₀) hcard').trans (R'.eulerDefect_deleteEdge_le e₀)

/-- Every ribbon graph has `eulerDefect ≤ |E|` (since `c ≤ v` and `c ≤ f`). -/
theorem eulerDefect_le_edges (R : RibbonGraph V E) : R.eulerDefect ≤ (Fintype.card E : ℤ) := by
  have hcv : R.numComps ≤ Fintype.card V := by
    unfold numComps
    exact Fintype.card_le_of_surjective (Quotient.mk R.compSetoid) Quotient.exists_rep
  -- Surjection from `Quotient (orbitSetoid α β) ⊕ isolatedVerts` to `Quotient compSetoid` proves `c ≤ f`!
  have hcf : R.numComps ≤ R.numFaces := by
    unfold numComps numFaces
    have hmap_orb : ∀ f₁ f₂ : (E × Bool) × Bool,
        orbitRel R.alpha R.beta f₁ f₂ → R.underlying.Reachable (R.vert f₁.1) (R.vert f₂.1) := by
      intro f₁ f₂ h
      induction h with
      | rel u v huv =>
        rcases huv with rfl | rfl
        · have : R.vert (R.alpha u).1 = R.vert u.1 := by
            rcases u with ⟨d, s⟩; cases s; exact R.rot_symm_vert d; exact R.rot_vert d
          rw [this]
        · rcases u with ⟨⟨e, b⟩, s⟩
          by_cases hveq : R.vert (e, b) = R.vert (e, !b)
          · change R.underlying.Reachable (R.vert (e, b)) (R.vert (e, !b))
            rw [hveq]
          · apply SimpleGraph.Adj.reachable (G := R.underlying)
            refine ⟨hveq, e, ?_⟩
            cases b; exact Or.inl ⟨rfl, rfl⟩; exact Or.inr ⟨rfl, rfl⟩
      | refl _ => exact SimpleGraph.Reachable.refl _
      | symm _ _ _ ih => exact ih.symm
      | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2
    let φ : Quotient (orbitSetoid R.alpha R.beta) ⊕ { v : V // v ∈ R.isolatedVerts } →
        Quotient R.compSetoid :=
      Sum.elim
        (Quotient.lift (fun f => Quotient.mk R.compSetoid (R.vert f.1))
          (fun a b h => Quotient.sound (hmap_orb a b h)))
        (fun v => Quotient.mk R.compSetoid v.1)
    have hsurj : Function.Surjective φ := by
      intro q
      refine Quotient.inductionOn q fun v => ?_
      by_cases hv : v ∈ R.isolatedVerts
      · exact ⟨Sum.inr ⟨v, hv⟩, rfl⟩
      · simp only [isolatedVerts, mem_filter, mem_univ, true_and, not_forall, Classical.not_not] at hv
        obtain ⟨d, hd⟩ := hv
        exact ⟨Sum.inl (Quotient.mk (orbitSetoid R.alpha R.beta) (d, false)), by simp [φ, hd]⟩
    have hle := Fintype.card_le_of_surjective φ hsurj
    simpa [numOrbits, Fintype.card_sum, Fintype.card_coe] using hle
  unfold eulerDefect
  omega

/-- Restricting a ribbon graph `R` to a subset of edges `S : Finset E`. -/
def restrictEdges (R : RibbonGraph V E) (S : Finset E) : RibbonGraph V { e : E // e ∈ S } where
  vert d := R.vert (d.1.1, d.2)
  rot :=
    let eD : { d : E × Bool // d.1 ∈ S } ≃ { e : E // e ∈ S } × Bool :=
      { toFun := fun d => (⟨d.1.1, d.2⟩, d.1.2)
        invFun := fun d => ⟨(d.1.1, d.2), d.1.2⟩
        left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
        right_inv := fun ⟨⟨_, _⟩, _⟩ => rfl }
    eD.symm.trans ((firstReturn R.rot fun d => d.1 ∈ S).trans eD)
  rot_vert d := by
    let x : { d : E × Bool // d.1 ∈ S } := ⟨(d.1.1, d.2), d.1.2⟩
    change R.vert (firstReturn R.rot (fun d => d.1 ∈ S) x).1 = R.vert x.1
    rw [firstReturn_apply, R.rot_pow_vert]
  rot_trans d₁ d₂ h := by
    let eD : { d : E × Bool // d.1 ∈ S } ≃ { e : E // e ∈ S } × Bool :=
      { toFun := fun d => (⟨d.1.1, d.2⟩, d.1.2)
        invFun := fun d => ⟨(d.1.1, d.2), d.1.2⟩
        left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
        right_inv := fun ⟨⟨_, _⟩, _⟩ => rfl }
    obtain ⟨n, hn⟩ := R.rot_trans (eD.symm d₁).1 (eD.symm d₂).1 h
    obtain ⟨m, hm⟩ := firstReturn_trans R.rot (fun d => d.1 ∈ S) (eD.symm d₁) (eD.symm d₂) hn
    refine ⟨m, ?_⟩
    have hpow : ∀ k : ℕ, ∀ x,
        ((eD.symm.trans ((firstReturn R.rot fun d => d.1 ∈ S).trans eD)) ^ k) x =
        eD (((firstReturn R.rot fun d => d.1 ∈ S) ^ k) (eD.symm x)) := fun k => by
      induction k with
      | zero => intro x; simp
      | succ k ih =>
        intro x
        rw [pow_succ', Equiv.Perm.mul_apply, ih, pow_succ', Equiv.Perm.mul_apply]
        simp [Equiv.trans_apply]
    rw [hpow m d₁, hm, Equiv.apply_symm_apply]
  twist e := R.twist e.1

/-- First-return is transitive under shrinking subsets (`Q ⊆ P`). -/
theorem firstReturn_comp_val {D : Type} [Fintype D] [DecidableEq D]
    (π : Equiv.Perm D) (P Q : D → Prop) (hQP : ∀ x, Q x → P x) (x : { d : D // Q d }) :
    (firstReturn π Q x).1 =
    (firstReturn (firstReturn π P) (fun d : { d : D // P d } => Q d.1) ⟨⟨x.1, hQP x.1 x.2⟩, x.2⟩).1.1 := by
  let σ := firstReturn π P
  let xP : { d : D // P d } := ⟨x.1, hQP x.1 x.2⟩
  let rQ := retTime π Q x.1 x.2
  let rσ := retTime σ (fun d => Q d.1) xP x.2
  have h1 : Q ((π ^ rQ) x.1) := retTime_spec π Q x.1 x.2
  have h1P : P ((π ^ rQ) x.1) := hQP _ h1
  -- Express `((σ ^ k) xP).1 = (π ^ n_k) x.1` where `n_k` is strictly increasing with `k`!
  let nSum : ℕ → ℕ := fun k =>
    ∑ j ∈ Finset.range k, retTime π P ((σ ^ j) xP).1 ((σ ^ j) xP).2
  have hnSum_eq : ∀ k, ((σ ^ k) xP).1 = (π ^ nSum k) x.1 := by
    intro k
    induction k with
    | zero => simp [nSum, xP]
    | succ k ih =>
      let r := retTime π P ((σ ^ k) xP).1 ((σ ^ k) xP).2
      rw [pow_succ', Equiv.Perm.mul_apply, firstReturn_apply]
      have hsucc : nSum (k + 1) = nSum k + r := by
        dsimp only [nSum, r]; rw [Finset.sum_range_succ]
      change (π ^ r) ((σ ^ k) xP).1 = (π ^ nSum (k + 1)) x.1
      rw [hsucc, ih, ← Equiv.Perm.mul_apply, ← pow_add, add_comm]
  have hnSum_pos : ∀ k, 0 < k → 0 < nSum k := fun k hk => by
    cases k with
    | zero => omega
    | succ k =>
      have hsucc : nSum (k + 1) = nSum k + retTime π P ((σ ^ k) xP).1 ((σ ^ k) xP).2 := by
        dsimp only [nSum]; rw [Finset.sum_range_succ]
      have := retTime_pos π P ((σ ^ k) xP).1 ((σ ^ k) xP).2
      omega
  have hle1 : rQ ≤ nSum rσ := by
    apply retTime_le_of_pos π Q x.1 x.2 (hnSum_pos rσ (retTime_pos _ _ _ _))
    rw [← hnSum_eq rσ]
    exact retTime_spec σ (fun d => Q d.1) xP x.2
  -- Conversely, every `j` with `0 < j ≤ rQ` and `P ((π ^ j) x.1)` is a `nSum k`!
  have hhit : ∀ m, m ≤ nSum rσ → P ((π ^ m) x.1) → ∃ k ≤ rσ, nSum k = m := by
    intro m hm hPm
    let kmax := Finset.max' ((Finset.range (rσ + 1)).filter fun k => nSum k ≤ m)
      ⟨0, mem_filter.mpr ⟨mem_range.mpr (by omega), Nat.zero_le _⟩⟩
    have hkmem : kmax ∈ (Finset.range (rσ + 1)).filter fun k => nSum k ≤ m := Finset.max'_mem _ _
    have hkle : kmax ≤ rσ := by have := mem_range.mp (mem_filter.mp hkmem).1; omega
    have hnm : nSum kmax ≤ m := (mem_filter.mp hkmem).2
    by_cases heq : nSum kmax = m
    · exact ⟨kmax, hkle, heq⟩
    · have hklt : kmax < rσ := by
        by_contra! hge
        have hkr : kmax = rσ := by omega
        rw [hkr] at hnm heq; omega
      have hgt : m < nSum (kmax + 1) := by
        by_contra! hle
        have hmem1 : kmax + 1 ∈ (Finset.range (rσ + 1)).filter fun k => nSum k ≤ m :=
          mem_filter.mpr ⟨mem_range.mpr (by omega), hle⟩
        have := Finset.le_max' _ _ hmem1
        omega
      have hsucc : nSum (kmax + 1) = nSum kmax + retTime π P ((σ ^ kmax) xP).1 ((σ ^ kmax) xP).2 := by
        dsimp only [nSum]; rw [Finset.sum_range_succ]
      rw [hsucc] at hgt
      have hmin := retTime_min π P ((σ ^ kmax) xP).1 ((σ ^ kmax) xP).2
        (show 0 < m - nSum kmax by omega) (show m - nSum kmax < retTime π P _ _ by omega)
      rw [hnSum_eq kmax, ← Equiv.Perm.mul_apply, ← pow_add, Nat.sub_add_cancel hnm] at hmin
      exact (hmin hPm).elim
  obtain ⟨k, hkle, hkeq⟩ := hhit rQ hle1 h1P
  have hkpos : 0 < k := by
    by_contra! hk0
    have : k = 0 := by omega
    rw [this] at hkeq
    have hrQpos : 0 < rQ := retTime_pos π Q x.1 x.2
    have h0 : nSum 0 = 0 := by simp [nSum]
    omega
  have hQ_k : Q ((σ ^ k) xP).1 := by rw [hnSum_eq k, hkeq]; exact h1
  have hrle : rσ ≤ k := retTime_le_of_pos σ (fun d => Q d.1) xP x.2 hkpos hQ_k
  have hkeq_r : k = rσ := by omega
  rw [firstReturn_apply, firstReturn_apply, hnSum_eq rσ, ← hkeq_r, hkeq]

/-- Restricting to `S.erase e₀` has the exact same `eulerDefect` as deleting `⟨e₀, he₀⟩` from `R.restrictEdges S`. -/
theorem eulerDefect_restrictEdges_erase (R : RibbonGraph V E) (S : Finset E) (e₀ : E) (he₀ : e₀ ∈ S) :
    (R.restrictEdges (S.erase e₀)).eulerDefect =
    ((R.restrictEdges S).deleteEdge ⟨e₀, he₀⟩).eulerDefect := by
  let eE : { e : E // e ∈ S.erase e₀ } ≃ { e : { e : E // e ∈ S } // e ≠ ⟨e₀, he₀⟩ } :=
    { toFun := fun e => ⟨⟨e.1, (mem_erase.mp e.2).2⟩, fun h => (mem_erase.mp e.2).1 (congrArg Subtype.val h)⟩
      invFun := fun e => ⟨e.1.1, mem_erase.mpr ⟨fun h => e.2 (Subtype.ext h), e.1.2⟩⟩
      left_inv := fun ⟨_, _⟩ => rfl
      right_inv := fun ⟨⟨_, _⟩, _⟩ => rfl }
  have hre : (R.restrictEdges (S.erase e₀)).reindex (Equiv.refl V) eE =
      (R.restrictEdges S).deleteEdge ⟨e₀, he₀⟩ := by
    have hrot : ((R.restrictEdges (S.erase e₀)).reindex (Equiv.refl V) eE).rot =
        ((R.restrictEdges S).deleteEdge ⟨e₀, he₀⟩).rot := by
      apply Equiv.ext; rintro ⟨⟨⟨e, heS⟩, hne⟩, b⟩
      have hne' : e ≠ e₀ := fun h => hne (Subtype.ext h)
      have hcomp := firstReturn_comp_val R.rot (fun d => d.1 ∈ S) (fun d => d.1 ∈ S.erase e₀)
        (fun d hd => (mem_erase.mp hd).2) ⟨(e, b), mem_erase.mpr ⟨hne', heS⟩⟩
      -- Both sides evaluate to the exact same `E × Bool` pair!
      have hleft : ((((R.restrictEdges (S.erase e₀)).reindex (Equiv.refl V) eE).rot (⟨⟨e, heS⟩, hne⟩, b)).1.1.1,
          (((R.restrictEdges (S.erase e₀)).reindex (Equiv.refl V) eE).rot (⟨⟨e, heS⟩, hne⟩, b)).2) =
          (firstReturn R.rot (fun d => d.1 ∈ S.erase e₀) ⟨(e, b), mem_erase.mpr ⟨hne', heS⟩⟩).1 := rfl
      -- Show the RHS also matches `(firstReturn (firstReturn R.rot (·.1 ∈ S)) ...).1.1`
      let σS := firstReturn R.rot (fun d => d.1 ∈ S)
      let eD : { d : E × Bool // d.1 ∈ S } ≃ { e : E // e ∈ S } × Bool :=
        { toFun := fun d => (⟨d.1.1, d.2⟩, d.1.2)
          invFun := fun d => ⟨(d.1.1, d.2), d.1.2⟩
          left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
          right_inv := fun ⟨⟨_, _⟩, _⟩ => rfl }
      have hpow_conj : ∀ k : ℕ, ∀ x : { d : E × Bool // d.1 ∈ S },
          (((R.restrictEdges S).rot ^ k) (eD x)) = eD ((σS ^ k) x) := fun k => by
        induction k with
        | zero => intro _; simp
        | succ k ih =>
          intro x
          rw [pow_succ', Equiv.Perm.mul_apply, ih, pow_succ', Equiv.Perm.mul_apply]
          rfl
      let x₀ : { d : E × Bool // d.1 ∈ S } := ⟨(e, b), heS⟩
      have hrt : retTime (R.restrictEdges S).rot (fun d => d.1 ≠ ⟨e₀, he₀⟩) (eD x₀) hne =
          retTime σS (fun d => d.1.1 ∈ S.erase e₀) x₀ (mem_erase.mpr ⟨hne', heS⟩) := by
        apply le_antisymm
        · apply retTime_le_of_pos _ _ _ _ (retTime_pos σS _ x₀ _)
          rw [hpow_conj]
          have hsp := retTime_spec σS (fun d => d.1.1 ∈ S.erase e₀) x₀ (mem_erase.mpr ⟨hne', heS⟩)
          intro h; exact (mem_erase.mp hsp).1 (congrArg Subtype.val h)
        · apply retTime_le_of_pos _ _ _ _ (retTime_pos (R.restrictEdges S).rot _ (eD x₀) _)
          have hsp := retTime_spec (R.restrictEdges S).rot (fun d => d.1 ≠ ⟨e₀, he₀⟩) (eD x₀) hne
          rw [hpow_conj] at hsp
          exact mem_erase.mpr ⟨fun h => hsp (Subtype.ext h), ((σS ^ _) x₀).2⟩
      have hright_val : ((((R.restrictEdges S).deleteEdge ⟨e₀, he₀⟩).rot (⟨⟨e, heS⟩, hne⟩, b)).1.1.1,
          (((R.restrictEdges S).deleteEdge ⟨e₀, he₀⟩).rot (⟨⟨e, heS⟩, hne⟩, b)).2) =
          (firstReturn σS (fun d => d.1.1 ∈ S.erase e₀) ⟨x₀, mem_erase.mpr ⟨hne', heS⟩⟩).1.1 := by
        change ((firstReturn (R.restrictEdges S).rot (fun d => d.1 ≠ ⟨e₀, he₀⟩) ⟨eD x₀, hne⟩).1.1.1,
          (firstReturn (R.restrictEdges S).rot (fun d => d.1 ≠ ⟨e₀, he₀⟩) ⟨eD x₀, hne⟩).1.2) = _
        rw [firstReturn_apply, firstReturn_apply, hrt, hpow_conj]
        rfl
      have hboth : ((((R.restrictEdges (S.erase e₀)).reindex (Equiv.refl V) eE).rot (⟨⟨e, heS⟩, hne⟩, b)).1.1.1,
          (((R.restrictEdges (S.erase e₀)).reindex (Equiv.refl V) eE).rot (⟨⟨e, heS⟩, hne⟩, b)).2) =
          ((((R.restrictEdges S).deleteEdge ⟨e₀, he₀⟩).rot (⟨⟨e, heS⟩, hne⟩, b)).1.1.1,
          (((R.restrictEdges S).deleteEdge ⟨e₀, he₀⟩).rot (⟨⟨e, heS⟩, hne⟩, b)).2) :=
        hleft.trans (hcomp.trans hright_val.symm)
      exact Prod.ext (Subtype.ext (Subtype.ext (Prod.mk.inj hboth).1)) (Prod.mk.inj hboth).2
    exact RibbonGraph.ext rfl hrot rfl
  rw [← R.restrictEdges (S.erase e₀) |>.eulerDefect_reindex (Equiv.refl V) eE, hre]

/-- Subgraph monotonicity of Euler defect: `eulerDefect (R.restrictEdges S) ≤ eulerDefect R`. -/
theorem eulerDefect_restrictEdges_le (R : RibbonGraph V E) (S : Finset E) :
    (R.restrictEdges S).eulerDefect ≤ R.eulerDefect := by
  have huniv : (R.restrictEdges univ).eulerDefect = R.eulerDefect := by
    let eE : { e : E // e ∈ (univ : Finset E) } ≃ E := Equiv.subtypeUnivEquiv mem_univ
    have hre : (R.restrictEdges univ).reindex (Equiv.refl V) eE = R := by
      have hrot : ((R.restrictEdges univ).reindex (Equiv.refl V) eE).rot = R.rot := by
        apply Equiv.ext; rintro ⟨e, b⟩
        have h1 : retTime R.rot (fun d => d.1 ∈ (univ : Finset E)) (e, b) (mem_univ e) = 1 := by
          have hle := retTime_le_of_pos R.rot (fun d => d.1 ∈ (univ : Finset E)) (e, b) (mem_univ e)
            (k := 1) (by norm_num) (mem_univ _)
          have hpos := retTime_pos R.rot (fun d => d.1 ∈ (univ : Finset E)) (e, b) (mem_univ e)
          omega
        change (firstReturn R.rot (fun d => d.1 ∈ (univ : Finset E)) ⟨(e, b), mem_univ e⟩).1 = R.rot (e, b)
        rw [firstReturn_apply, h1, pow_one]
      exact RibbonGraph.ext rfl hrot rfl
    rw [← (R.restrictEdges univ).eulerDefect_reindex (Equiv.refl V) eE, hre]
  rw [← huniv]
  suffices h : ∀ D : Finset E, ∀ T : Finset E, S ⊆ T → T \ S = D →
      (R.restrictEdges S).eulerDefect ≤ (R.restrictEdges T).eulerDefect from
    h (univ \ S) univ (subset_univ S) rfl
  intro D
  induction D using Finset.induction_on with
  | empty =>
    intro T hST hdiff
    have hTeq : T = S := Subset.antisymm (sdiff_eq_empty_iff_subset.mp hdiff) hST
    subst hTeq; exact le_rfl
  | @insert e₀ D he₀D ih =>
    intro T hST hdiff
    have he₀T : e₀ ∈ T := (mem_sdiff.mp (hdiff ▸ mem_insert_self e₀ D)).1
    have he₀S : e₀ ∉ S := (mem_sdiff.mp (hdiff ▸ mem_insert_self e₀ D)).2
    have hST' : S ⊆ T.erase e₀ := fun e he => mem_erase.mpr ⟨fun h => he₀S (h ▸ he), hST he⟩
    have hdiff' : T.erase e₀ \ S = D := by
      ext e; simp only [mem_sdiff, mem_erase]
      constructor
      · rintro ⟨⟨hne, heT⟩, heS⟩
        have hmem : e ∈ insert e₀ D := hdiff ▸ mem_sdiff.mpr ⟨heT, heS⟩
        exact (mem_insert.mp hmem).resolve_left hne
      · intro heD
        have hne : e ≠ e₀ := fun h => he₀D (h ▸ heD)
        have hmem : e ∈ T \ S := hdiff ▸ mem_insert_of_mem heD
        exact ⟨⟨hne, (mem_sdiff.mp hmem).1⟩, (mem_sdiff.mp hmem).2⟩
    have h1 := ih (T.erase e₀) hST' hdiff'
    rw [R.eulerDefect_restrictEdges_erase T e₀ he₀T] at h1
    exact h1.trans ((R.restrictEdges T).eulerDefect_deleteEdge_le ⟨e₀, he₀T⟩)

/-- Every forest (ribbon graph in which every edge is a bridge) has `eulerDefect = 0`! -/
theorem eulerDefect_forest_eq_zero (R : RibbonGraph V E)
    (hfor : ∀ e : E, ¬ (R.deleteEdge e).underlying.Reachable (R.vert (e, false)) (R.vert (e, true))) :
    R.eulerDefect = 0 := by
  suffices h : ∀ n : ℕ, ∀ {V' E' : Type} [Fintype V'] [DecidableEq V'] [Fintype E'] [DecidableEq E']
      (R' : RibbonGraph V' E'), Fintype.card E' = n →
      (∀ e : E', ¬ (R'.deleteEdge e).underlying.Reachable (R'.vert (e, false)) (R'.vert (e, true))) →
      R'.eulerDefect = 0 from
    h (Fintype.card E) R rfl hfor
  intro n
  induction n with
  | zero =>
    intro V' E' _ _ _ _ R' h0 _
    have hE : IsEmpty E' := Fintype.card_eq_zero_iff.mp h0
    exact R'.eulerDefect_empty hE
  | succ n ih =>
    intro V' E' _ _ _ _ R' hcard hfor'
    obtain ⟨e₀⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card E')
    have hcard' : Fintype.card { e : E' // e ≠ e₀ } = n := by
      have h1 := Fintype.card_subtype_compl (fun e : E' => e = e₀)
      have h2 : Fintype.card { e : E' // e = e₀ } = 1 := Fintype.card_unique
      change Fintype.card { e : E' // ¬ e = e₀ } = n
      rw [h2] at h1; omega
    have hfor'' : ∀ e : { e : E' // e ≠ e₀ },
        ¬ ((R'.deleteEdge e₀).deleteEdge e).underlying.Reachable
          ((R'.deleteEdge e₀).vert (e, false)) ((R'.deleteEdge e₀).vert (e, true)) := by
      intro ⟨e, hee⟩ ⟨w⟩
      apply hfor' e
      have hle : ((R'.deleteEdge e₀).deleteEdge ⟨e, hee⟩).underlying ≤ (R'.deleteEdge e).underlying := by
        intro u v ⟨hne, ⟨⟨e', he'0⟩, he'e⟩, h⟩
        exact ⟨hne, ⟨e', fun h => he'e (Subtype.ext h)⟩, h⟩
      exact ⟨w.mapLe hle⟩
    rw [← R'.eulerDefect_deleteEdge_eq_of_bridge e₀ (hfor' e₀)]
    exact ih (R'.deleteEdge e₀) hcard' hfor''

/-- A spanning tree (`numComps = 1` and every edge is a bridge, hence `|E| + 1 = |V|`) has `numFaces = 1`! -/
theorem tree_numFaces_eq_one (R : RibbonGraph V E)
    (hconn : R.numComps = 1) (hcard : Fintype.card E + 1 = Fintype.card V)
    (hfor : ∀ e : E, ¬ (R.deleteEdge e).underlying.Reachable (R.vert (e, false)) (R.vert (e, true))) :
    R.numFaces = 1 := by
  have hg0 := eulerDefect_forest_eq_zero R hfor
  unfold eulerDefect at hg0
  omega

/-- Vertex-disjoint additivity (exact equality on the union of disjoint edge subsets). -/
theorem eulerDefect_disjoint_add_eq (R : RibbonGraph V E) (S₁ S₂ : Finset E)
    (hvdisj : ∀ e₁ ∈ S₁, ∀ e₂ ∈ S₂, ∀ b₁ b₂ : Bool, R.vert (e₁, b₁) ≠ R.vert (e₂, b₂)) :
    (R.restrictEdges S₁).eulerDefect + (R.restrictEdges S₂).eulerDefect =
    (R.restrictEdges (S₁ ∪ S₂)).eulerDefect := by
  have hSdisj : Disjoint S₁ S₂ := disjoint_left.mpr fun e h1 h2 => hvdisj e h1 e h2 false false rfl
  let R₁ := R.restrictEdges S₁
  let R₂ := R.restrictEdges S₂
  let R₁₂ := R.restrictEdges (S₁ ∪ S₂)
  change R₁.eulerDefect + R₂.eulerDefect = R₁₂.eulerDefect
  -- Partition `V` into `V₁` (incident to `S₁`), `V₂` (incident to `S₂`), and `V₀` (isolated in `R₁₂`)
  let V₁ : Finset V := univ.filter fun v => ∃ e ∈ S₁, ∃ b : Bool, R.vert (e, b) = v
  let V₂ : Finset V := univ.filter fun v => ∃ e ∈ S₂, ∃ b : Bool, R.vert (e, b) = v
  have hV12_disj : Disjoint V₁ V₂ := disjoint_left.mpr fun v h1 h2 => by
    obtain ⟨e₁, he₁, b₁, rfl⟩ := (mem_filter.mp h1).2
    obtain ⟨e₂, he₂, b₂, h⟩ := (mem_filter.mp h2).2
    exact hvdisj e₁ he₁ e₂ he₂ b₁ b₂ h.symm
  -- 1. Edges: `|S₁ ∪ S₂| = |S₁| + |S₂|`
  have hE : Fintype.card { e : E // e ∈ S₁ ∪ S₂ } =
      Fintype.card { e : E // e ∈ S₁ } + Fintype.card { e : E // e ∈ S₂ } := by
    simp only [Fintype.card_coe, card_union_of_disjoint hSdisj]
  -- 2. Isolated vertices: `iso(R₁) = V \ V₁`, `iso(R₂) = V \ V₂`, `iso(R₁₂) = V \ (V₁ ∪ V₂)`
  --    so `|iso(R₁)| + |iso(R₂)| = |iso(R₁₂)| + |V|`!
  have hiso1 : R₁.isolatedVerts = univ \ V₁ := by
    ext v; simp only [isolatedVerts, V₁, mem_filter, mem_sdiff, mem_univ, true_and, not_exists, not_and]
    exact ⟨fun h e he b hb => h (⟨e, he⟩, b) hb, fun h ⟨⟨e, he⟩, b⟩ hb => h e he b hb⟩
  have hiso2 : R₂.isolatedVerts = univ \ V₂ := by
    ext v; simp only [isolatedVerts, V₂, mem_filter, mem_sdiff, mem_univ, true_and, not_exists, not_and]
    exact ⟨fun h e he b hb => h (⟨e, he⟩, b) hb, fun h ⟨⟨e, he⟩, b⟩ hb => h e he b hb⟩
  have hiso12 : R₁₂.isolatedVerts = univ \ (V₁ ∪ V₂) := by
    ext v; simp only [isolatedVerts, V₁, V₂, mem_filter, mem_sdiff, mem_union, mem_univ, true_and, not_or, not_exists, not_and]
    constructor
    · intro h
      exact ⟨fun e he b hb => h (⟨e, mem_union_left _ he⟩, b) hb,
             fun e he b hb => h (⟨e, mem_union_right _ he⟩, b) hb⟩
    · rintro ⟨h1, h2⟩ ⟨⟨e, he⟩, b⟩ hb
      rcases mem_union.mp he with he1 | he2
      · exact h1 e he1 b hb
      · exact h2 e he2 b hb
  have hiso_sum : R₁.isolatedVerts.card + R₂.isolatedVerts.card =
      R₁₂.isolatedVerts.card + Fintype.card V := by
    rw [hiso1, hiso2, hiso12, card_sdiff, card_sdiff, card_sdiff,
      inter_eq_left.mpr (subset_univ _), inter_eq_left.mpr (subset_univ _),
      inter_eq_left.mpr (subset_univ _), card_univ, card_union_of_disjoint hV12_disj]
    have hle : V₁.card + V₂.card ≤ Fintype.card V := by
      rw [← card_union_of_disjoint hV12_disj]; exact card_le_univ _
    omega
  -- 3. Connected components: `c(R₁) + c(R₂) = c(R₁₂) + |V|`!
  have hcomp_sum : R₁.numComps + R₂.numComps = R₁₂.numComps + Fintype.card V := by
    -- On `V₁`, `R₁₂` has the exact same reachability as `R₁`; on `V₂`, the exact same as `R₂`;
    -- and no edges cross between `V₁`, `V₂`, `V \ (V₁ ∪ V₂)`.
    have hadj12 : ∀ u v, R₁₂.underlying.Adj u v ↔ R₁.underlying.Adj u v ∨ R₂.underlying.Adj u v := by
      intro u v; constructor
      · rintro ⟨hne, ⟨e, he⟩, h⟩
        rcases mem_union.mp he with h1 | h2
        · exact Or.inl ⟨hne, ⟨e, h1⟩, h⟩
        · exact Or.inr ⟨hne, ⟨e, h2⟩, h⟩
      · rintro (⟨hne, ⟨e, h1⟩, h⟩ | ⟨hne, ⟨e, h2⟩, h⟩)
        · exact ⟨hne, ⟨e, mem_union_left _ h1⟩, h⟩
        · exact ⟨hne, ⟨e, mem_union_right _ h2⟩, h⟩
    have hadj1_in : ∀ u v, R₁.underlying.Adj u v → u ∈ V₁ ∧ v ∈ V₁ := fun u v ⟨_, ⟨e, he⟩, h⟩ => by
      rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨mem_filter.mpr ⟨mem_univ _, e, he, false, rfl⟩, mem_filter.mpr ⟨mem_univ _, e, he, true, rfl⟩⟩
      · exact ⟨mem_filter.mpr ⟨mem_univ _, e, he, true, rfl⟩, mem_filter.mpr ⟨mem_univ _, e, he, false, rfl⟩⟩
    have hadj2_in : ∀ u v, R₂.underlying.Adj u v → u ∈ V₂ ∧ v ∈ V₂ := fun u v ⟨_, ⟨e, he⟩, h⟩ => by
      rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨mem_filter.mpr ⟨mem_univ _, e, he, false, rfl⟩, mem_filter.mpr ⟨mem_univ _, e, he, true, rfl⟩⟩
      · exact ⟨mem_filter.mpr ⟨mem_univ _, e, he, true, rfl⟩, mem_filter.mpr ⟨mem_univ _, e, he, false, rfl⟩⟩
    have hr12_char : ∀ u v, R₁₂.underlying.Reachable u v ↔
        (u ∈ V₁ ∧ R₁.underlying.Reachable u v) ∨ (u ∈ V₂ ∧ R₂.underlying.Reachable u v) ∨ u = v := by
      intro u v
      constructor
      · rintro ⟨w⟩
        induction w with
        | nil => exact Or.inr (Or.inr rfl)
        | @cons a b c hab _ ih =>
          rcases (hadj12 a b).mp hab with h1 | h2
          · have ⟨ha1, hb1⟩ := hadj1_in a b h1
            have hbnot2 : b ∉ V₂ := fun h => disjoint_left.mp hV12_disj hb1 h
            rcases ih with ⟨_, hr1⟩ | ⟨hb2, _⟩ | rfl
            · exact Or.inl ⟨ha1, h1.reachable.trans hr1⟩
            · exact (hbnot2 hb2).elim
            · exact Or.inl ⟨ha1, h1.reachable⟩
          · have ⟨ha2, hb2⟩ := hadj2_in a b h2
            have hbnot1 : b ∉ V₁ := fun h => disjoint_left.mp hV12_disj h hb2
            rcases ih with ⟨hb1, _⟩ | ⟨_, hr2⟩ | rfl
            · exact (hbnot1 hb1).elim
            · exact Or.inr (Or.inl ⟨ha2, h2.reachable.trans hr2⟩)
            · exact Or.inr (Or.inl ⟨ha2, h2.reachable⟩)
      · rintro (⟨_, ⟨w⟩⟩ | ⟨_, ⟨w⟩⟩ | rfl)
        · exact ⟨w.mapLe fun a b h => (hadj12 a b).mpr (Or.inl h)⟩
        · exact ⟨w.mapLe fun a b h => (hadj12 a b).mpr (Or.inr h)⟩
        · exact SimpleGraph.Reachable.refl _
    -- Split `Quotient R₁.compSetoid` into `V₁`-components + singletons `V \ V₁`,
    -- `Quotient R₂.compSetoid` into `V₂`-components + singletons `V \ V₂`,
    -- and `Quotient R₁₂.compSetoid` into `V₁`-components + `V₂`-components + singletons `V \ (V₁ ∪ V₂)`!
    let c1V := Fintype.card (Quotient (Setoid.mk (fun a b : { v : V // v ∈ V₁ } => R₁.underlying.Reachable a.1 b.1)
      ⟨fun _ => SimpleGraph.Reachable.refl _, fun h => h.symm, fun h1 h2 => h1.trans h2⟩))
    let c2V := Fintype.card (Quotient (Setoid.mk (fun a b : { v : V // v ∈ V₂ } => R₂.underlying.Reachable a.1 b.1)
      ⟨fun _ => SimpleGraph.Reachable.refl _, fun h => h.symm, fun h1 h2 => h1.trans h2⟩))
    have hsplit1 : R₁.numComps = c1V + (Fintype.card V - V₁.card) := by
      have hne1 : ∀ u v, u ∉ V₁ → (R₁.underlying.Reachable u v ↔ u = v) := fun u v hu =>
        ⟨fun ⟨w⟩ => by cases w with | nil => rfl | cons h _ => exact (hu (hadj1_in _ _ h).1).elim,
         fun h => h ▸ SimpleGraph.Reachable.refl _⟩
      have hcard_c : Fintype.card { v : V // v ∉ V₁ } = Fintype.card V - V₁.card := by
        have := Fintype.card_subtype_compl (fun v : V => v ∈ V₁)
        rw [Fintype.card_coe] at this; omega
      rw [← hcard_c, ← Fintype.card_sum]
      unfold numComps
      apply Fintype.card_congr
      refine
        { toFun := Quotient.lift (fun v => if h : v ∈ V₁ then Sum.inl (Quotient.mk _ ⟨v, h⟩) else Sum.inr ⟨v, h⟩)
            (fun a b hab => by
              by_cases ha : a ∈ V₁
              · have hb : b ∈ V₁ := by
                  by_contra hb; exact hb ((hne1 b a hb).mp hab.symm ▸ ha)
                simp only [ha, hb, dite_true]; congr 1; exact Quotient.sound hab
              · have hba : a = b := (hne1 a b ha).mp hab
                subst hba; simp [ha])
          invFun := Sum.elim (Quotient.lift (fun x => Quotient.mk _ x.1) fun _ _ h => Quotient.sound h)
            (fun x => Quotient.mk _ x.1)
          left_inv := fun q => Quotient.inductionOn q fun v => by by_cases hv : v ∈ V₁ <;> simp [hv]
          right_inv := fun s => by
            cases s with
            | inl q => refine Quotient.inductionOn q fun ⟨v, hv⟩ => ?_; simp [hv]
            | inr x => simp [x.2] }
    have hsplit2 : R₂.numComps = c2V + (Fintype.card V - V₂.card) := by
      have hne2 : ∀ u v, u ∉ V₂ → (R₂.underlying.Reachable u v ↔ u = v) := fun u v hu =>
        ⟨fun ⟨w⟩ => by cases w with | nil => rfl | cons h _ => exact (hu (hadj2_in _ _ h).1).elim,
         fun h => h ▸ SimpleGraph.Reachable.refl _⟩
      have hcard_c : Fintype.card { v : V // v ∉ V₂ } = Fintype.card V - V₂.card := by
        have := Fintype.card_subtype_compl (fun v : V => v ∈ V₂)
        rw [Fintype.card_coe] at this; omega
      rw [← hcard_c, ← Fintype.card_sum]
      unfold numComps
      apply Fintype.card_congr
      refine
        { toFun := Quotient.lift (fun v => if h : v ∈ V₂ then Sum.inl (Quotient.mk _ ⟨v, h⟩) else Sum.inr ⟨v, h⟩)
            (fun a b hab => by
              by_cases ha : a ∈ V₂
              · have hb : b ∈ V₂ := by
                  by_contra hb; exact hb ((hne2 b a hb).mp hab.symm ▸ ha)
                simp only [ha, hb, dite_true]; congr 1; exact Quotient.sound hab
              · have hba : a = b := (hne2 a b ha).mp hab
                subst hba; simp [ha])
          invFun := Sum.elim (Quotient.lift (fun x => Quotient.mk _ x.1) fun _ _ h => Quotient.sound h)
            (fun x => Quotient.mk _ x.1)
          left_inv := fun q => Quotient.inductionOn q fun v => by by_cases hv : v ∈ V₂ <;> simp [hv]
          right_inv := fun s => by
            cases s with
            | inl q => refine Quotient.inductionOn q fun ⟨v, hv⟩ => ?_; simp [hv]
            | inr x => simp [x.2] }
    have hsplit12 : R₁₂.numComps = c1V + c2V + (Fintype.card V - (V₁.card + V₂.card)) := by
      have hcard_c : Fintype.card { v : V // v ∉ V₁ ∪ V₂ } = Fintype.card V - (V₁.card + V₂.card) := by
        have := Fintype.card_subtype_compl (fun v : V => v ∈ V₁ ∪ V₂)
        rw [Fintype.card_coe, card_union_of_disjoint hV12_disj] at this; omega
      rw [← hcard_c, ← Fintype.card_sum, ← Fintype.card_sum]
      unfold numComps
      apply Fintype.card_congr
      refine
        { toFun := Quotient.lift (fun v =>
            if h1 : v ∈ V₁ then Sum.inl (Sum.inl (Quotient.mk _ ⟨v, h1⟩))
            else if h2 : v ∈ V₂ then Sum.inl (Sum.inr (Quotient.mk _ ⟨v, h2⟩))
            else Sum.inr ⟨v, fun h => (mem_union.mp h).elim h1 h2⟩)
            (fun a b hab => by
              rcases (hr12_char a b).mp hab with ⟨ha1, hr1⟩ | ⟨ha2, hr2⟩ | rfl
              · have hb1' : b ∈ V₁ := by
                  obtain ⟨w⟩ := hr1
                  have hlast : ∀ {x y : V}, R₁.underlying.Walk x y → x ∈ V₁ → y ∈ V₁ := by
                    intro x y wl
                    induction wl with
                    | nil => exact id
                    | cons h _ ihw => intro _; exact ihw (hadj1_in _ _ h).2
                  exact hlast w ha1
                simp only [ha1, hb1', dite_true]; congr 2; exact Quotient.sound hr1
              · have ha_n1 : a ∉ V₁ := fun h => disjoint_left.mp hV12_disj h ha2
                have hb2 : b ∈ V₂ := by
                  obtain ⟨w⟩ := hr2
                  have hlast : ∀ {x y : V}, R₂.underlying.Walk x y → x ∈ V₂ → y ∈ V₂ := by
                    intro x y wl
                    induction wl with
                    | nil => exact id
                    | cons h _ ihw => intro _; exact ihw (hadj2_in _ _ h).2
                  exact hlast w ha2
                have hb_n1 : b ∉ V₁ := fun h => disjoint_left.mp hV12_disj h hb2
                simp only [ha_n1, hb_n1, ha2, hb2, dite_false, dite_true]; congr 2; exact Quotient.sound hr2
              · rfl)
          invFun := Sum.elim (Sum.elim
              (Quotient.lift (fun x => Quotient.mk _ x.1) fun a b h => Quotient.sound ((hr12_char _ _).mpr (Or.inl ⟨a.2, h⟩)))
              (Quotient.lift (fun x => Quotient.mk _ x.1) fun a b h => Quotient.sound ((hr12_char _ _).mpr (Or.inr (Or.inl ⟨a.2, h⟩)))))
            (fun x => Quotient.mk _ x.1)
          left_inv := fun q => Quotient.inductionOn q fun v => by
            by_cases h1 : v ∈ V₁
            · simp [h1]
            · by_cases h2 : v ∈ V₂ <;> simp [h1, h2]
          right_inv := fun s => by
            rcases s with (q1 | q2) | x
            · refine Quotient.inductionOn q1 fun ⟨v, hv⟩ => ?_; simp [hv]
            · refine Quotient.inductionOn q2 fun ⟨v, hv⟩ => ?_
              have hn1 : v ∉ V₁ := fun h => disjoint_left.mp hV12_disj h hv
              simp [hn1, hv]
            · have hn1 : x.1 ∉ V₁ := fun h => x.2 (mem_union_left _ h)
              have hn2 : x.1 ∉ V₂ := fun h => x.2 (mem_union_right _ h)
              simp [hn1, hn2] }
    have hle : V₁.card + V₂.card ≤ Fintype.card V := by
      rw [← card_union_of_disjoint hV12_disj]; exact card_le_univ _
    omega
  -- 4. Orbits: `numOrbits R₁₂ = numOrbits R₁ + numOrbits R₂` (since `R₁₂`'s flags split into `S₁`-flags and `S₂`-flags!)
  have horb_sum : numOrbits R₁₂.alpha R₁₂.beta = numOrbits R₁.alpha R₁.beta + numOrbits R₂.alpha R₂.beta := by
    -- Since `S₁` and `S₂` are vertex-disjoint, `R.rot` preserves `d.1 ∈ S₁` on `S₁ ∪ S₂`!
    have hrot_pres : ∀ (d : E × Bool) (h1 : d.1 ∈ S₁), (firstReturn R.rot (fun x => x.1 ∈ S₁ ∪ S₂) ⟨d, mem_union_left _ h1⟩).1 =
        (firstReturn R.rot (fun x => x.1 ∈ S₁) ⟨d, h1⟩).1 := by
      intro d h1
      have hno2 : ∀ k : ℕ, ((R.rot ^ k) d).1 ∉ S₂ := by
        intro k h2
        have hv : R.vert ((R.rot ^ k) d) = R.vert d := R.rot_pow_vert k d
        exact hvdisj d.1 h1 ((R.rot ^ k) d).1 h2 d.2 ((R.rot ^ k) d).2 hv.symm
      have hrt : retTime R.rot (fun x => x.1 ∈ S₁ ∪ S₂) d (mem_union_left _ h1) =
          retTime R.rot (fun x => x.1 ∈ S₁) d h1 := by
        apply le_antisymm
        · exact retTime_le_of_pos R.rot (fun x => x.1 ∈ S₁ ∪ S₂) d (mem_union_left _ h1)
            (retTime_pos R.rot (fun x => x.1 ∈ S₁) d h1)
            (mem_union_left _ (retTime_spec R.rot (fun x => x.1 ∈ S₁) d h1))
        · apply retTime_le_of_pos R.rot (fun x => x.1 ∈ S₁) d h1
            (retTime_pos R.rot (fun x => x.1 ∈ S₁ ∪ S₂) d (mem_union_left _ h1))
          exact (mem_union.mp (retTime_spec R.rot (fun x => x.1 ∈ S₁ ∪ S₂) d (mem_union_left _ h1))).resolve_right (hno2 _)
      simp only [firstReturn_apply, hrt]
    have hrot_pres2 : ∀ (d : E × Bool) (h2 : d.1 ∈ S₂), (firstReturn R.rot (fun x => x.1 ∈ S₁ ∪ S₂) ⟨d, mem_union_right _ h2⟩).1 =
        (firstReturn R.rot (fun x => x.1 ∈ S₂) ⟨d, h2⟩).1 := by
      intro d h2
      have hno1 : ∀ k : ℕ, ((R.rot ^ k) d).1 ∉ S₁ := by
        intro k h1
        have hv : R.vert ((R.rot ^ k) d) = R.vert d := R.rot_pow_vert k d
        exact hvdisj ((R.rot ^ k) d).1 h1 d.1 h2 ((R.rot ^ k) d).2 d.2 hv
      have hrt : retTime R.rot (fun x => x.1 ∈ S₁ ∪ S₂) d (mem_union_right _ h2) =
          retTime R.rot (fun x => x.1 ∈ S₂) d h2 := by
        apply le_antisymm
        · exact retTime_le_of_pos R.rot (fun x => x.1 ∈ S₁ ∪ S₂) d (mem_union_right _ h2)
            (retTime_pos R.rot (fun x => x.1 ∈ S₂) d h2)
            (mem_union_right _ (retTime_spec R.rot (fun x => x.1 ∈ S₂) d h2))
        · apply retTime_le_of_pos R.rot (fun x => x.1 ∈ S₂) d h2
            (retTime_pos R.rot (fun x => x.1 ∈ S₁ ∪ S₂) d (mem_union_right _ h2))
          exact (mem_union.mp (retTime_spec R.rot (fun x => x.1 ∈ S₁ ∪ S₂) d (mem_union_right _ h2))).resolve_left (hno1 _)
      simp only [firstReturn_apply, hrt]
    let i1 : (({ e : E // e ∈ S₁ } × Bool) × Bool) → (({ e : E // e ∈ S₁ ∪ S₂ } × Bool) × Bool) :=
      fun f => ((⟨f.1.1.1, mem_union_left _ f.1.1.2⟩, f.1.2), f.2)
    let i2 : (({ e : E // e ∈ S₂ } × Bool) × Bool) → (({ e : E // e ∈ S₁ ∪ S₂ } × Bool) × Bool) :=
      fun f => ((⟨f.1.1.1, mem_union_right _ f.1.1.2⟩, f.1.2), f.2)
    have hα1 : ∀ f, R₁₂.alpha (i1 f) = i1 (R₁.alpha f) := by
      rintro ⟨⟨⟨e, he⟩, b⟩, s⟩
      have hrot1 : R₁₂.rot (⟨e, mem_union_left _ he⟩, b) =
          (⟨(R₁.rot (⟨e, he⟩, b)).1.1, mem_union_left _ (R₁.rot (⟨e, he⟩, b)).1.2⟩, (R₁.rot (⟨e, he⟩, b)).2) := by
        have h : ((R₁₂.rot (⟨e, mem_union_left _ he⟩, b)).1.1, (R₁₂.rot (⟨e, mem_union_left _ he⟩, b)).2) =
            ((R₁.rot (⟨e, he⟩, b)).1.1, (R₁.rot (⟨e, he⟩, b)).2) := hrot_pres (e, b) he
        exact Prod.ext (Subtype.ext (Prod.mk.inj h).1) (Prod.mk.inj h).2
      cases s
      · have hsymm : R₁₂.rot.symm (⟨e, mem_union_left _ he⟩, b) =
            (⟨(R₁.rot.symm (⟨e, he⟩, b)).1.1, mem_union_left _ (R₁.rot.symm (⟨e, he⟩, b)).1.2⟩,
              (R₁.rot.symm (⟨e, he⟩, b)).2) := by
          apply R₁₂.rot.injective
          rw [Equiv.apply_symm_apply]
          let d' := R₁.rot.symm (⟨e, he⟩, b)
          have h : ((R₁₂.rot (⟨d'.1.1, mem_union_left _ d'.1.2⟩, d'.2)).1.1,
              (R₁₂.rot (⟨d'.1.1, mem_union_left _ d'.1.2⟩, d'.2)).2) =
              ((R₁.rot d').1.1, (R₁.rot d').2) := hrot_pres (d'.1.1, d'.2) d'.1.2
          have h2 : R₁₂.rot (⟨d'.1.1, mem_union_left _ d'.1.2⟩, d'.2) =
              (⟨(R₁.rot d').1.1, mem_union_left _ (R₁.rot d').1.2⟩, (R₁.rot d').2) :=
            Prod.ext (Subtype.ext (Prod.mk.inj h).1) (Prod.mk.inj h).2
          have hd' : R₁.rot d' = (⟨e, he⟩, b) := Equiv.apply_symm_apply R₁.rot _
          rw [hd'] at h2
          exact h2.symm
        simp [alpha, alphaOfPerm, i1, hsymm]
      · simp [alpha, alphaOfPerm, i1, hrot1]
    have hα2 : ∀ f, R₁₂.alpha (i2 f) = i2 (R₂.alpha f) := by
      rintro ⟨⟨⟨e, he⟩, b⟩, s⟩
      have hrot2 : R₁₂.rot (⟨e, mem_union_right _ he⟩, b) =
          (⟨(R₂.rot (⟨e, he⟩, b)).1.1, mem_union_right _ (R₂.rot (⟨e, he⟩, b)).1.2⟩, (R₂.rot (⟨e, he⟩, b)).2) := by
        have h : ((R₁₂.rot (⟨e, mem_union_right _ he⟩, b)).1.1, (R₁₂.rot (⟨e, mem_union_right _ he⟩, b)).2) =
            ((R₂.rot (⟨e, he⟩, b)).1.1, (R₂.rot (⟨e, he⟩, b)).2) := hrot_pres2 (e, b) he
        exact Prod.ext (Subtype.ext (Prod.mk.inj h).1) (Prod.mk.inj h).2
      cases s
      · have hsymm : R₁₂.rot.symm (⟨e, mem_union_right _ he⟩, b) =
            (⟨(R₂.rot.symm (⟨e, he⟩, b)).1.1, mem_union_right _ (R₂.rot.symm (⟨e, he⟩, b)).1.2⟩,
              (R₂.rot.symm (⟨e, he⟩, b)).2) := by
          apply R₁₂.rot.injective
          rw [Equiv.apply_symm_apply]
          let d' := R₂.rot.symm (⟨e, he⟩, b)
          have h : ((R₁₂.rot (⟨d'.1.1, mem_union_right _ d'.1.2⟩, d'.2)).1.1,
              (R₁₂.rot (⟨d'.1.1, mem_union_right _ d'.1.2⟩, d'.2)).2) =
              ((R₂.rot d').1.1, (R₂.rot d').2) := hrot_pres2 (d'.1.1, d'.2) d'.1.2
          have h2 : R₁₂.rot (⟨d'.1.1, mem_union_right _ d'.1.2⟩, d'.2) =
              (⟨(R₂.rot d').1.1, mem_union_right _ (R₂.rot d').1.2⟩, (R₂.rot d').2) :=
            Prod.ext (Subtype.ext (Prod.mk.inj h).1) (Prod.mk.inj h).2
          have hd' : R₂.rot d' = (⟨e, he⟩, b) := Equiv.apply_symm_apply R₂.rot _
          rw [hd'] at h2
          exact h2.symm
        simp [alpha, alphaOfPerm, i2, hsymm]
      · simp [alpha, alphaOfPerm, i2, hrot2]
    have hβ1 : ∀ f, R₁₂.beta (i1 f) = i1 (R₁.beta f) := fun ⟨⟨⟨_, _⟩, _⟩, _⟩ => rfl
    have hβ2 : ∀ f, R₁₂.beta (i2 f) = i2 (R₂.beta f) := fun ⟨⟨⟨_, _⟩, _⟩, _⟩ => rfl
    have hpres : ∀ x y, orbitRel R₁₂.alpha R₁₂.beta x y → (x.1.1.1 ∈ S₁ ↔ y.1.1.1 ∈ S₁) := by
      intro x y h
      induction h with
      | rel u v huv =>
        rcases huv with rfl | rfl
        · by_cases hu : u.1.1.1 ∈ S₁
          · have h1 := hα1 ((⟨u.1.1.1, hu⟩, u.1.2), u.2)
            have : (R₁₂.alpha u).1.1.1 ∈ S₁ := by
              change (R₁₂.alpha (i1 ((⟨u.1.1.1, hu⟩, u.1.2), u.2))).1.1.1 ∈ S₁
              rw [h1]; exact (R₁.alpha _).1.1.2
            exact iff_of_true hu this
          · have hu2 : u.1.1.1 ∈ S₂ := (mem_union.mp u.1.1.2).resolve_left hu
            have h2 := hα2 ((⟨u.1.1.1, hu2⟩, u.1.2), u.2)
            have : (R₁₂.alpha u).1.1.1 ∉ S₁ := by
              change (R₁₂.alpha (i2 ((⟨u.1.1.1, hu2⟩, u.1.2), u.2))).1.1.1 ∉ S₁
              rw [h2]; exact fun h => disjoint_left.mp hSdisj h (R₂.alpha _).1.1.2
            exact iff_of_false hu this
        · exact Iff.rfl
      | refl _ => exact Iff.rfl
      | symm _ _ _ ih => exact ih.symm
      | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2
    have hiff1 : ∀ x y, orbitRel R₁₂.alpha R₁₂.beta (i1 x) (i1 y) ↔ orbitRel R₁.alpha R₁.beta x y := by
      intro x y; constructor
      · intro h
        have hback : ∀ a b, orbitRel R₁₂.alpha R₁₂.beta a b → ∀ (ha : a.1.1.1 ∈ S₁) (hb : b.1.1.1 ∈ S₁),
            orbitRel R₁.alpha R₁.beta ((⟨a.1.1.1, ha⟩, a.1.2), a.2) ((⟨b.1.1.1, hb⟩, b.1.2), b.2) := by
          intro a b hab
          induction hab with
          | rel u v huv =>
            intro hu hv
            rcases u with ⟨⟨⟨ue, hue⟩, ub⟩, us⟩
            rcases huv with rfl | rfl
            · have h1 := hα1 ((⟨ue, hu⟩, ub), us)
              dsimp only [i1] at h1
              have heq : ((⟨(R₁₂.alpha ((⟨ue, hue⟩, ub), us)).1.1.1, hv⟩,
                  (R₁₂.alpha ((⟨ue, hue⟩, ub), us)).1.2), (R₁₂.alpha ((⟨ue, hue⟩, ub), us)).2) =
                  R₁.alpha ((⟨ue, hu⟩, ub), us) :=
                Prod.ext (Prod.ext (Subtype.ext (congrArg (fun f : ({ e : E // e ∈ S₁ ∪ S₂ } × Bool) × Bool => f.1.1.1) h1))
                  (congrArg (fun f : ({ e : E // e ∈ S₁ ∪ S₂ } × Bool) × Bool => f.1.2) h1))
                  (congrArg (fun f : ({ e : E // e ∈ S₁ ∪ S₂ } × Bool) × Bool => f.2) h1)
              rw [heq]; exact orbitRel_α _ _ _
            · exact orbitRel_β _ _ _
          | refl _ => intro _ _; exact Relation.EqvGen.refl _
          | symm _ _ _ ih => intro ha hb; exact Relation.EqvGen.symm _ _ (ih hb ha)
          | trans u v w huv _ ih1 ih2 =>
            intro hu hw
            exact Relation.EqvGen.trans _ _ _ (ih1 hu ((hpres u v huv).mp hu)) (ih2 ((hpres u v huv).mp hu) hw)
        exact hback (i1 x) (i1 y) h x.1.1.2 y.1.1.2
      · intro h
        induction h with
        | rel u v huv =>
          rcases huv with rfl | rfl
          · rw [← hα1]; exact orbitRel_α _ _ _
          · rw [← hβ1]; exact orbitRel_β _ _ _
        | refl _ => exact Relation.EqvGen.refl _
        | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
        | trans _ _ _ _ _ ih1 ih2 => exact Relation.EqvGen.trans _ _ _ ih1 ih2
    have hiff2 : ∀ x y, orbitRel R₁₂.alpha R₁₂.beta (i2 x) (i2 y) ↔ orbitRel R₂.alpha R₂.beta x y := by
      intro x y; constructor
      · intro h
        have hback : ∀ a b, orbitRel R₁₂.alpha R₁₂.beta a b → ∀ (ha : a.1.1.1 ∈ S₂) (hb : b.1.1.1 ∈ S₂),
            orbitRel R₂.alpha R₂.beta ((⟨a.1.1.1, ha⟩, a.1.2), a.2) ((⟨b.1.1.1, hb⟩, b.1.2), b.2) := by
          intro a b hab
          induction hab with
          | rel u v huv =>
            intro hu hv
            rcases u with ⟨⟨⟨ue, hue⟩, ub⟩, us⟩
            rcases huv with rfl | rfl
            · have h2 := hα2 ((⟨ue, hu⟩, ub), us)
              dsimp only [i2] at h2
              have heq : ((⟨(R₁₂.alpha ((⟨ue, hue⟩, ub), us)).1.1.1, hv⟩,
                  (R₁₂.alpha ((⟨ue, hue⟩, ub), us)).1.2), (R₁₂.alpha ((⟨ue, hue⟩, ub), us)).2) =
                  R₂.alpha ((⟨ue, hu⟩, ub), us) :=
                Prod.ext (Prod.ext (Subtype.ext (congrArg (fun f : ({ e : E // e ∈ S₁ ∪ S₂ } × Bool) × Bool => f.1.1.1) h2))
                  (congrArg (fun f : ({ e : E // e ∈ S₁ ∪ S₂ } × Bool) × Bool => f.1.2) h2))
                  (congrArg (fun f : ({ e : E // e ∈ S₁ ∪ S₂ } × Bool) × Bool => f.2) h2)
              rw [heq]; exact orbitRel_α _ _ _
            · exact orbitRel_β _ _ _
          | refl _ => intro _ _; exact Relation.EqvGen.refl _
          | symm _ _ _ ih => intro ha hb; exact Relation.EqvGen.symm _ _ (ih hb ha)
          | trans u v w huv _ ih1 ih2 =>
            intro hu hw
            have hv1 : v.1.1.1 ∉ S₁ := fun h => disjoint_left.mp hSdisj ((hpres u v huv).mpr h) hu
            have hv2 : v.1.1.1 ∈ S₂ := (mem_union.mp v.1.1.2).resolve_left hv1
            exact Relation.EqvGen.trans _ _ _ (ih1 hu hv2) (ih2 hv2 hw)
        exact hback (i2 x) (i2 y) h x.1.1.2 y.1.1.2
      · intro h
        induction h with
        | rel u v huv =>
          rcases huv with rfl | rfl
          · rw [← hα2]; exact orbitRel_α _ _ _
          · rw [← hβ2]; exact orbitRel_β _ _ _
        | refl _ => exact Relation.EqvGen.refl _
        | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
        | trans _ _ _ _ _ ih1 ih2 => exact Relation.EqvGen.trans _ _ _ ih1 ih2
    unfold numOrbits
    rw [← Fintype.card_sum]
    apply Fintype.card_congr
    refine
      { toFun := Quotient.lift (fun f =>
          if h1 : f.1.1.1 ∈ S₁ then Sum.inl (Quotient.mk _ ((⟨f.1.1.1, h1⟩, f.1.2), f.2))
          else Sum.inr (Quotient.mk _ ((⟨f.1.1.1, (mem_union.mp f.1.1.2).resolve_left h1⟩, f.1.2), f.2)))
          (fun a b hab => by
            by_cases ha : a.1.1.1 ∈ S₁
            · have hb : b.1.1.1 ∈ S₁ := (hpres a b hab).mp ha
              simp only [ha, hb, dite_true]; congr 1; exact Quotient.sound ((hiff1 _ _).mp hab)
            · have hb : b.1.1.1 ∉ S₁ := fun hb' => ha ((hpres a b hab).mpr hb')
              simp only [ha, hb, dite_false]; congr 1; exact Quotient.sound ((hiff2 _ _).mp hab))
        invFun := Sum.elim
          (Quotient.lift (fun x => Quotient.mk _ (i1 x)) fun a b h => Quotient.sound ((hiff1 a b).mpr h))
          (Quotient.lift (fun x => Quotient.mk _ (i2 x)) fun a b h => Quotient.sound ((hiff2 a b).mpr h))
        left_inv := fun q => Quotient.inductionOn q fun f => by
          by_cases h1 : f.1.1.1 ∈ S₁ <;> simp [h1, i1, i2]
        right_inv := fun s => by
          cases s with
          | inl q => refine Quotient.inductionOn q fun ⟨⟨⟨e, he⟩, b⟩, s⟩ => ?_; simp [i1, he]
          | inr q => refine Quotient.inductionOn q fun ⟨⟨⟨e, he⟩, b⟩, s⟩ => ?_
                     have hn1 : e ∉ S₁ := fun h => disjoint_left.mp hSdisj h he
                     simp [i2, hn1] }
  unfold eulerDefect numFaces
  omega

/-- Vertex-disjoint additivity of Euler defect: if edge subsets `S₁, S₂` share no incident vertex,
then `g(R[S₁]) + g(R[S₂]) ≤ g(R)`. -/
theorem eulerDefect_disjoint_add (R : RibbonGraph V E) (S₁ S₂ : Finset E)
    (hvdisj : ∀ e₁ ∈ S₁, ∀ e₂ ∈ S₂, ∀ b₁ b₂ : Bool, R.vert (e₁, b₁) ≠ R.vert (e₂, b₂)) :
    (R.restrictEdges S₁).eulerDefect + (R.restrictEdges S₂).eulerDefect ≤ R.eulerDefect :=
  (R.eulerDefect_disjoint_add_eq S₁ S₂ hvdisj).le.trans (R.eulerDefect_restrictEdges_le (S₁ ∪ S₂))

/-! ### Part 6: Edge Contraction (Exact Euler Defect Preservation) -/

/-- Helper vertex projection merging `v` into `u`. -/
def contractVert (u v : V) (hnl : u ≠ v) (w : V) : { x : V // x ≠ v } :=
  if hw : w = v then ⟨u, hnl⟩ else ⟨w, hw⟩

omit [Fintype V] in
theorem contractVert_val (u v : V) (hnl : u ≠ v) (w : V) :
    (contractVert u v hnl w).1 = if w = v then u else w := by
  unfold contractVert; split_ifs <;> rfl

/-- Contracting an UNTWISTED non-loop edge `e₀` merges its two endpoints `u = vert (e₀, false)` and
`v = vert (e₀, true)` (`u ≠ v`) into `u` and splices their dart cycles via `firstReturn (rot * swap d₀ d₁)`. -/
def contractUntwisted (R : RibbonGraph V E) (e₀ : E)
    (hnl : R.vert (e₀, false) ≠ R.vert (e₀, true)) (_htw : R.twist e₀ = false) :
    RibbonGraph { v : V // v ≠ R.vert (e₀, true) } { e : E // e ≠ e₀ } :=
  let u := R.vert (e₀, false)
  let v := R.vert (e₀, true)
  let σ := R.rot * Equiv.swap (e₀, false) (e₀, true)
  let eD := delDartEquiv e₀
  { vert := fun d => contractVert u v hnl (R.vert (d.1.1, d.2))
    rot := eD.symm.trans ((firstReturn σ fun d => d.1 ≠ e₀).trans eD)
    rot_vert := fun d => by
      have hσ_map : ∀ x : E × Bool,
          (if R.vert (σ x) = v then u else R.vert (σ x)) =
          (if R.vert x = v then u else R.vert x) := by
        intro x
        by_cases hx0 : x = (e₀, false)
        · subst hx0
          have h1 : σ (e₀, false) = R.rot (e₀, true) := by simp [σ, Equiv.Perm.mul_apply]
          rw [h1, R.rot_vert]; simp [u, v]
        · by_cases hx1 : x = (e₀, true)
          · subst hx1
            have h1 : σ (e₀, true) = R.rot (e₀, false) := by simp [σ, Equiv.Perm.mul_apply]
            rw [h1, R.rot_vert]; simp [u, v, hnl]
          · have h1 : σ x = R.rot x := by simp [σ, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hx0 hx1]
            rw [h1, R.rot_vert]
      have hpow_map : ∀ k : ℕ, ∀ x : E × Bool,
          (if R.vert ((σ ^ k) x) = v then u else R.vert ((σ ^ k) x)) =
          (if R.vert x = v then u else R.vert x) := fun k => by
        induction k with
        | zero => intro _; simp
        | succ k ih => intro x; rw [pow_succ', Equiv.Perm.mul_apply, hσ_map, ih]
      apply Subtype.ext
      let x : { d : E × Bool // d.1 ≠ e₀ } := eD.symm d
      rw [contractVert_val, contractVert_val]
      change (if R.vert (firstReturn σ (fun d => d.1 ≠ e₀) x).1 = v then u else R.vert (firstReturn σ (fun d => d.1 ≠ e₀) x).1) =
        (if R.vert x.1 = v then u else R.vert x.1)
      rw [firstReturn_apply, hpow_map]
    rot_trans := fun d₁ d₂ h => by
      have hv_eq : (if R.vert (eD.symm d₁).1 = v then u else R.vert (eD.symm d₁).1) =
          (if R.vert (eD.symm d₂).1 = v then u else R.vert (eD.symm d₂).1) := by
        have hv1 := congrArg Subtype.val h
        rwa [contractVert_val, contractVert_val] at hv1
      have hdisj : ∀ n : ℕ, (R.rot ^ n) (e₀, false) ≠ (e₀, true) := fun n heq =>
        hnl (by rw [← R.rot_pow_vert n (e₀, false), heq])
      have hreach_σ : ∃ n : ℕ, (σ ^ n) (eD.symm d₁).1 = (eD.symm d₂).1 := by
        by_cases h1uv : R.vert (eD.symm d₁).1 = u ∨ R.vert (eD.symm d₁).1 = v
        · have h2uv : R.vert (eD.symm d₂).1 = u ∨ R.vert (eD.symm d₂).1 = v := by
            by_cases h1v : R.vert (eD.symm d₁).1 = v <;> by_cases h2v : R.vert (eD.symm d₂).1 = v
            · exact Or.inr h2v
            · simp [h1v, h2v] at hv_eq; exact Or.inl hv_eq.symm
            · exact Or.inr h2v
            · simp [h1v, h2v] at hv_eq; exact Or.inl (hv_eq.symm.trans (h1uv.resolve_right h1v))
          have h1orb : (∃ n, (R.rot ^ n) (e₀, false) = (eD.symm d₁).1) ∨
              (∃ n, (R.rot ^ n) (e₀, true) = (eD.symm d₁).1) :=
            h1uv.elim (fun h1 => Or.inl (R.rot_trans _ _ h1.symm)) (fun h1 => Or.inr (R.rot_trans _ _ h1.symm))
          have h2orb : (∃ n, (R.rot ^ n) (e₀, false) = (eD.symm d₂).1) ∨
              (∃ n, (R.rot ^ n) (e₀, true) = (eD.symm d₂).1) :=
            h2uv.elim (fun h2 => Or.inl (R.rot_trans _ _ h2.symm)) (fun h2 => Or.inr (R.rot_trans _ _ h2.symm))
          have hg := gluePerm_trans R.rot (e₀, false) (e₀, true) hdisj
          obtain ⟨m₁, hm₁⟩ := hg.2 _ h1orb
          obtain ⟨m₂, hm₂⟩ := hg.1 _ h2orb
          exact ⟨m₂ + m₁, by rw [pow_add, Equiv.Perm.mul_apply, hm₁, hm₂]⟩
        · push Not at h1uv
          have h2v : R.vert (eD.symm d₂).1 ≠ v := by
            intro hv2; simp [h1uv.2, hv2] at hv_eq; exact h1uv.1 hv_eq
          simp only [h1uv.2, h2v, ite_false] at hv_eq
          obtain ⟨n, hn⟩ := R.rot_trans _ _ hv_eq
          refine ⟨n, ?_⟩
          have hsame : ∀ k : ℕ, (σ ^ k) (eD.symm d₁).1 = (R.rot ^ k) (eD.symm d₁).1 := fun k => by
            induction k with
            | zero => simp
            | succ k ih =>
              rw [pow_succ', Equiv.Perm.mul_apply, ih, pow_succ', Equiv.Perm.mul_apply]
              have hne0 : (R.rot ^ k) (eD.symm d₁).1 ≠ (e₀, false) := fun heq =>
                h1uv.1 (by rw [← R.rot_pow_vert k, heq])
              have hne1 : (R.rot ^ k) (eD.symm d₁).1 ≠ (e₀, true) := fun heq =>
                h1uv.2 (by rw [← R.rot_pow_vert k, heq])
              simp [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hne0 hne1]
          rw [hsame n, hn]
      obtain ⟨n, hn⟩ := hreach_σ
      obtain ⟨m, hm⟩ := firstReturn_trans σ (fun d => d.1 ≠ e₀) (eD.symm d₁) (eD.symm d₂) hn
      refine ⟨m, ?_⟩
      have hpow : ∀ k : ℕ, ∀ x,
          ((eD.symm.trans ((firstReturn σ fun d => d.1 ≠ e₀).trans eD)) ^ k) x =
          eD (((firstReturn σ fun d => d.1 ≠ e₀) ^ k) (eD.symm x)) := fun k => by
        induction k with
        | zero => intro _; simp
        | succ k ih =>
          intro x; rw [pow_succ', Equiv.Perm.mul_apply, ih, pow_succ', Equiv.Perm.mul_apply]
          simp [Equiv.trans_apply]
      rw [hpow m d₁, hm, Equiv.apply_symm_apply]
    twist := fun e => R.twist e.1 }

theorem eulerDefect_contractUntwisted (R : RibbonGraph V E) (e₀ : E)
    (hnl : R.vert (e₀, false) ≠ R.vert (e₀, true)) (htw : R.twist e₀ = false) :
    (R.contractUntwisted e₀ hnl htw).eulerDefect = R.eulerDefect := by
  let R' := R.contractUntwisted e₀ hnl htw
  let u := R.vert (e₀, false)
  let v := R.vert (e₀, true)
  let d₀ : E × Bool := (e₀, false)
  let d₁ : E × Bool := (e₀, true)
  let σ := R.rot * Equiv.swap d₀ d₁
  have h01 : d₀ ≠ d₁ := by simp [d₀, d₁]
  have hV : Fintype.card { w : V // w ≠ v } + 1 = Fintype.card V := by
    have h1 := Fintype.card_subtype_compl (fun w : V => w = v)
    have h2 : Fintype.card { w : V // w = v } = 1 := Fintype.card_unique
    have hpos : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr ⟨v⟩
    change Fintype.card { w : V // ¬ w = v } + 1 = Fintype.card V
    rw [h2] at h1; omega
  have hE : Fintype.card { e : E // e ≠ e₀ } + 1 = Fintype.card E := by
    have h1 := Fintype.card_subtype_compl (fun e : E => e = e₀)
    have h2 : Fintype.card { e : E // e = e₀ } = 1 := Fintype.card_unique
    have hpos : 1 ≤ Fintype.card E := Fintype.card_pos_iff.mpr ⟨e₀⟩
    change Fintype.card { e : E // ¬ e = e₀ } + 1 = Fintype.card E
    rw [h2] at h1; omega
  -- 1. Connected components are identical (`R'.numComps = R.numComps`)!
  let proj (w : V) : { x : V // x ≠ v } := contractVert u v hnl w
  have hproj_uv : proj u = proj v := by simp [proj, contractVert]
  have hreach_uv : R.underlying.Reachable u v :=
    SimpleGraph.Adj.reachable (G := R.underlying) ⟨hnl, e₀, Or.inl ⟨rfl, rfl⟩⟩
  have hreach_iff : ∀ a b : V, R'.underlying.Reachable (proj a) (proj b) ↔ R.underlying.Reachable a b := by
    intro a b
    constructor
    · rintro ⟨w⟩
      have hwalk : ∀ {x y : { z : V // z ≠ v }}, R'.underlying.Walk x y → R.underlying.Reachable x.1 y.1 := by
        intro x y wl
        induction wl with
        | nil => exact SimpleGraph.Reachable.refl _
        | @cons x y z hxy _ ih =>
          have hstep : R.underlying.Reachable x.1 y.1 := by
            rcases hxy.2 with ⟨⟨e, _⟩, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
            · have hr1 : R.underlying.Reachable x.1 (R.vert (e, false)) := by
                have hval : (proj (R.vert (e, false))).1 = x.1 := congrArg Subtype.val h1
                rw [contractVert_val] at hval; split_ifs at hval with h
                · rw [← hval, h]; exact hreach_uv
                · rw [← hval]
              have hr2 : R.underlying.Reachable (R.vert (e, true)) y.1 := by
                have hval : (proj (R.vert (e, true))).1 = y.1 := congrArg Subtype.val h2
                rw [contractVert_val] at hval; split_ifs at hval with h
                · rw [← hval, h]; exact hreach_uv.symm
                · rw [← hval]
              have he_r : R.underlying.Reachable (R.vert (e, false)) (R.vert (e, true)) := by
                by_cases hveq : R.vert (e, false) = R.vert (e, true)
                · rw [hveq]
                · exact SimpleGraph.Adj.reachable (G := R.underlying) ⟨hveq, e, Or.inl ⟨rfl, rfl⟩⟩
              exact hr1.trans (he_r.trans hr2)
            · have hr1 : R.underlying.Reachable x.1 (R.vert (e, true)) := by
                have hval : (proj (R.vert (e, true))).1 = x.1 := congrArg Subtype.val h2
                rw [contractVert_val] at hval; split_ifs at hval with h
                · rw [← hval, h]; exact hreach_uv
                · rw [← hval]
              have hr2 : R.underlying.Reachable (R.vert (e, false)) y.1 := by
                have hval : (proj (R.vert (e, false))).1 = y.1 := congrArg Subtype.val h1
                rw [contractVert_val] at hval; split_ifs at hval with h
                · rw [← hval, h]; exact hreach_uv.symm
                · rw [← hval]
              have he_r : R.underlying.Reachable (R.vert (e, true)) (R.vert (e, false)) := by
                by_cases hveq : R.vert (e, true) = R.vert (e, false)
                · rw [hveq]
                · exact SimpleGraph.Adj.reachable (G := R.underlying) ⟨hveq, e, Or.inr ⟨rfl, rfl⟩⟩
              exact hr1.trans (he_r.trans hr2)
          exact hstep.trans ih
      have hpa : R.underlying.Reachable a (proj a).1 := by
        dsimp only [proj]; rw [contractVert_val]; split_ifs with ha
        · rw [ha]; exact hreach_uv.symm
        · exact SimpleGraph.Reachable.refl _
      have hpb : R.underlying.Reachable (proj b).1 b := by
        dsimp only [proj]; rw [contractVert_val]; split_ifs with hb
        · rw [hb]; exact hreach_uv
        · exact SimpleGraph.Reachable.refl _
      exact hpa.trans ((hwalk w).trans hpb)
    · rintro ⟨w⟩
      induction w with
      | nil => exact SimpleGraph.Reachable.refl _
      | @cons x y z hxy _ ih =>
        have hstep : R'.underlying.Reachable (proj x) (proj y) := by
          rcases hxy.2 with ⟨e, he⟩
          by_cases hee : e = e₀
          · subst hee
            rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · rw [hproj_uv]
            · rw [hproj_uv]
          · by_cases hpeq : proj x = proj y
            · rw [hpeq]
            · apply SimpleGraph.Adj.reachable (G := R'.underlying)
              refine ⟨hpeq, ⟨e, hee⟩, ?_⟩
              rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact Or.inl ⟨rfl, rfl⟩
              · exact Or.inr ⟨rfl, rfl⟩
        exact hstep.trans ih
  have hc : R'.numComps = R.numComps := by
    unfold numComps
    apply Fintype.card_congr
    refine
      { toFun := Quotient.lift (fun x => Quotient.mk R.compSetoid x.1)
          (fun a b hab => Quotient.sound ((hreach_iff a.1 b.1).mp (by
            have ha : proj a.1 = a := Subtype.ext (by
              rw [contractVert_val]; split_ifs with h; exact (a.2 h).elim; rfl)
            have hb : proj b.1 = b := Subtype.ext (by
              rw [contractVert_val]; split_ifs with h; exact (b.2 h).elim; rfl)
            rwa [ha, hb])))
        invFun := Quotient.lift (fun w => Quotient.mk R'.compSetoid (proj w))
          (fun a b hab => Quotient.sound ((hreach_iff a b).mpr hab))
        left_inv := fun q => Quotient.inductionOn q fun x => by
          have hx : proj x.1 = x := Subtype.ext (by
            rw [contractVert_val]; split_ifs with h; exact (x.2 h).elim; rfl)
          simp [hx]
        right_inv := fun q => Quotient.inductionOn q fun w => by
          by_cases hw : w = v
          · subst hw
            have hv_p : proj v = ⟨u, hnl⟩ := by simp [proj, contractVert]
            simp only [Quotient.lift_mk, hv_p]
            exact Quotient.sound hreach_uv
          · have hwp : proj w = ⟨w, hw⟩ := Subtype.ext (by rw [contractVert_val]; simp [hw])
            simp [hwp] }
  -- 2. Faces are identical (`R'.numFaces = R.numFaces`)!
  -- Check whether `e₀` is an isolated edge (`R.rot d₀ = d₀ ∧ R.rot d₁ = d₁`) or not!
  have hrot_fix_iff : ∀ d : E × Bool, R.rot d = d ↔ ∀ d', R.vert d' = R.vert d → d' = d := fun d =>
    ⟨fun hfix d' hd' => by
      obtain ⟨n, hn⟩ := R.rot_trans d d' hd'.symm
      have hpow : ∀ k : ℕ, (R.rot ^ k) d = d := fun k => by
        induction k with | zero => simp | succ k ih => rw [pow_succ', Equiv.Perm.mul_apply, ih, hfix]
      rw [hpow n] at hn; exact hn.symm,
     fun hall => hall (R.rot d) (R.rot_vert d)⟩
  -- Short-circuit key: for every non-`e₀` flag `f`, `R'.alpha f` is `orbitRel R.alpha R.beta`-equivalent to `f`!
  let inj : (({ e : E // e ≠ e₀ } × Bool) × Bool) → ((E × Bool) × Bool) :=
    fun f => ((f.1.1.1, f.1.2), f.2)
  have hβ0_ft : R.beta (d₀, false) = (d₁, true) := by simp [beta, d₀, d₁, htw]
  have hβ0_tf : R.beta (d₀, true) = (d₁, false) := by simp [beta, d₀, d₁, htw]
  have hβ1_ft : R.beta (d₁, false) = (d₀, true) := by simp [beta, d₀, d₁, htw]
  have hβ1_tf : R.beta (d₁, true) = (d₀, false) := by simp [beta, d₀, d₁, htw]
  -- Explicit formula for `R'.rot` on `d` with `d.1 ≠ e₀`:
  -- `σ` sends `d ↦ R.rot d` (if `d ∉ {d₀, d₁}`), `d₀ ↦ R.rot d₁`, `d₁ ↦ R.rot d₀`.
  -- So walking `σ` from `d` (with `d.1 ≠ e₀`):
  -- * if `R.rot d ∉ {d₀, d₁}`: returns `R.rot d` in 1 step!
  -- * if `R.rot d = d₀`: next is `σ d₀ = R.rot d₁`;
  --     if `R.rot d₁ ≠ d₁`, returns `R.rot d₁` in 2 steps!
  --     if `R.rot d₁ = d₁`, next is `σ d₁ = R.rot d₀` (which `≠ d₀` since `R.rot d = d₀` and `d ≠ d₀`!), returns `R.rot d₀` in 3 steps!
  -- * if `R.rot d = d₁`: symmetric!
  have hrot'_eq : ∀ (d : { e : E // e ≠ e₀ } × Bool),
      ((R'.rot d).1.1, (R'.rot d).2) =
      if R.rot (d.1.1, d.2) = d₀ then (if R.rot d₁ = d₁ then R.rot d₀ else R.rot d₁)
      else if R.rot (d.1.1, d.2) = d₁ then (if R.rot d₀ = d₀ then R.rot d₁ else R.rot d₀)
      else R.rot (d.1.1, d.2) := by
    intro d
    let x : E × Bool := (d.1.1, d.2)
    have hx0 : x ≠ d₀ := fun h => d.1.2 (congrArg Prod.fst h)
    have hx1 : x ≠ d₁ := fun h => d.1.2 (congrArg Prod.fst h)
    have hσx : σ x = R.rot x := by simp [σ, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hx0 hx1]
    have hσ0 : σ d₀ = R.rot d₁ := by simp [σ, Equiv.Perm.mul_apply]
    have hσ1 : σ d₁ = R.rot d₀ := by simp [σ, Equiv.Perm.mul_apply]
    have hP : ∀ z : E × Bool, z.1 ≠ e₀ ↔ z ≠ d₀ ∧ z ≠ d₁ := fun ⟨e, b⟩ => by cases b <;> simp [d₀, d₁]
    change (firstReturn σ (fun z => z.1 ≠ e₀) ⟨x, d.1.2⟩).1 =
      if R.rot x = d₀ then (if R.rot d₁ = d₁ then R.rot d₀ else R.rot d₁)
      else if R.rot x = d₁ then (if R.rot d₀ = d₀ then R.rot d₁ else R.rot d₀)
      else R.rot x
    rw [firstReturn_apply]
    by_cases hr0 : R.rot x = d₀
    · simp only [hr0, ite_true]
      have hne00 : R.rot d₀ ≠ d₀ := fun h => hx0 (R.rot.injective (hr0.trans h.symm))
      have hne01 : R.rot d₀ ≠ d₁ := fun h => hnl (by rw [← R.rot_vert d₀, h])
      by_cases hr11 : R.rot d₁ = d₁
      · simp only [hr11, ite_true]
        have h3 : (σ ^ 3) x = R.rot d₀ := by
          rw [show (3 : ℕ) = 1 + 1 + 1 by rfl, pow_add, pow_add, pow_one,
            Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, hσx, hr0, hσ0, hr11, hσ1]
        have hle := retTime_le_of_pos σ (fun z => z.1 ≠ e₀) x d.1.2 (k := 3) (by norm_num)
          (h3.symm ▸ (hP _).mpr ⟨hne00, hne01⟩)
        have hne1 : retTime σ (fun z => z.1 ≠ e₀) x d.1.2 ≠ 1 := fun h => by
          have := retTime_spec σ (fun z => z.1 ≠ e₀) x d.1.2; rw [h, pow_one, hσx, hr0] at this; exact this rfl
        have hne2 : retTime σ (fun z => z.1 ≠ e₀) x d.1.2 ≠ 2 := fun h => by
          have := retTime_spec σ (fun z => z.1 ≠ e₀) x d.1.2
          rw [h, pow_two, Equiv.Perm.mul_apply, hσx, hr0, hσ0, hr11] at this; exact this rfl
        have hpos := retTime_pos σ (fun z => z.1 ≠ e₀) x d.1.2
        have hreq : retTime σ (fun z => z.1 ≠ e₀) x d.1.2 = 3 := by omega
        rw [hreq, h3]
      · simp only [hr11, ite_false]
        have hne10 : R.rot d₁ ≠ d₀ := fun h => hnl ((R.rot_vert d₁).symm.trans (congrArg R.vert h)).symm
        have h2 : (σ ^ 2) x = R.rot d₁ := by rw [pow_two, Equiv.Perm.mul_apply, hσx, hr0, hσ0]
        have hle := retTime_le_of_pos σ (fun z => z.1 ≠ e₀) x d.1.2 (k := 2) (by norm_num)
          (h2.symm ▸ (hP _).mpr ⟨hne10, hr11⟩)
        have hne1 : retTime σ (fun z => z.1 ≠ e₀) x d.1.2 ≠ 1 := fun h => by
          have := retTime_spec σ (fun z => z.1 ≠ e₀) x d.1.2; rw [h, pow_one, hσx, hr0] at this; exact this rfl
        have hpos := retTime_pos σ (fun z => z.1 ≠ e₀) x d.1.2
        have hreq : retTime σ (fun z => z.1 ≠ e₀) x d.1.2 = 2 := by omega
        rw [hreq, h2]
    · simp only [hr0, ite_false]
      by_cases hr1 : R.rot x = d₁
      · simp only [hr1, ite_true]
        have hne11 : R.rot d₁ ≠ d₁ := fun h => hx1 (R.rot.injective (hr1.trans h.symm))
        have hne10 : R.rot d₁ ≠ d₀ := fun h => hnl ((R.rot_vert d₁).symm.trans (congrArg R.vert h)).symm
        by_cases hr00 : R.rot d₀ = d₀
        · simp only [hr00, ite_true]
          have h3 : (σ ^ 3) x = R.rot d₁ := by
            rw [show (3 : ℕ) = 1 + 1 + 1 by rfl, pow_add, pow_add, pow_one,
              Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, hσx, hr1, hσ1, hr00, hσ0]
          have hle := retTime_le_of_pos σ (fun z => z.1 ≠ e₀) x d.1.2 (k := 3) (by norm_num)
            (h3.symm ▸ (hP _).mpr ⟨hne10, hne11⟩)
          have hne1 : retTime σ (fun z => z.1 ≠ e₀) x d.1.2 ≠ 1 := fun h => by
            have := retTime_spec σ (fun z => z.1 ≠ e₀) x d.1.2; rw [h, pow_one, hσx, hr1] at this; exact this rfl
          have hne2 : retTime σ (fun z => z.1 ≠ e₀) x d.1.2 ≠ 2 := fun h => by
            have := retTime_spec σ (fun z => z.1 ≠ e₀) x d.1.2
            rw [h, pow_two, Equiv.Perm.mul_apply, hσx, hr1, hσ1, hr00] at this; exact this rfl
          have hpos := retTime_pos σ (fun z => z.1 ≠ e₀) x d.1.2
          have hreq : retTime σ (fun z => z.1 ≠ e₀) x d.1.2 = 3 := by omega
          rw [hreq, h3]
        · simp only [hr00, ite_false]
          have hne01 : R.rot d₀ ≠ d₁ := fun h => hnl (by rw [← R.rot_vert d₀, h])
          have h2 : (σ ^ 2) x = R.rot d₀ := by rw [pow_two, Equiv.Perm.mul_apply, hσx, hr1, hσ1]
          have hle := retTime_le_of_pos σ (fun z => z.1 ≠ e₀) x d.1.2 (k := 2) (by norm_num)
            (h2.symm ▸ (hP _).mpr ⟨hr00, hne01⟩)
          have hne1 : retTime σ (fun z => z.1 ≠ e₀) x d.1.2 ≠ 1 := fun h => by
            have := retTime_spec σ (fun z => z.1 ≠ e₀) x d.1.2; rw [h, pow_one, hσx, hr1] at this; exact this rfl
          have hpos := retTime_pos σ (fun z => z.1 ≠ e₀) x d.1.2
          have hreq : retTime σ (fun z => z.1 ≠ e₀) x d.1.2 = 2 := by omega
          rw [hreq, h2]
      · simp only [hr1, ite_false]
        have hle := retTime_le_of_pos σ (fun z => z.1 ≠ e₀) x d.1.2 (k := 1) (by norm_num)
          (by rw [pow_one, hσx]; exact (hP _).mpr ⟨hr0, hr1⟩)
        have hpos := retTime_pos σ (fun z => z.1 ≠ e₀) x d.1.2
        have hreq : retTime σ (fun z => z.1 ≠ e₀) x d.1.2 = 1 := by omega
        rw [hreq, pow_one, hσx]
  -- Now prove `orbitRel R'.alpha R'.beta x y ↔ orbitRel R.alpha R.beta (inj x) (inj y)`!
  -- First, forward direction: `R'.alpha` and `R'.beta` steps correspond to `orbitRel R.alpha R.beta` walks!
  have hfwd_α : ∀ f, orbitRel R.alpha R.beta (inj f) (inj (R'.alpha f)) := by
    -- Suffices to check `s = true` (since `R'.alpha` is an involution!)
    have htrue : ∀ d : { e : E // e ≠ e₀ } × Bool,
        orbitRel R.alpha R.beta (inj (d, true)) (inj (R'.alpha (d, true))) := by
      intro d
      change orbitRel R.alpha R.beta ((d.1.1, d.2), true) (((R'.rot d).1.1, (R'.rot d).2), false)
      rw [hrot'_eq d]
      by_cases hr0 : R.rot (d.1.1, d.2) = d₀
      · simp only [hr0, ite_true]
        have h1 : orbitRel R.alpha R.beta ((d.1.1, d.2), true) (d₀, false) := by
          have : R.alpha ((d.1.1, d.2), true) = (d₀, false) := by simp [alpha, alphaOfPerm, hr0]
          rw [← this]; exact orbitRel_α _ _ _
        have h2 : orbitRel R.alpha R.beta (d₀, false) (d₁, true) := hβ0_ft ▸ orbitRel_β _ _ _
        by_cases hr11 : R.rot d₁ = d₁
        · simp only [hr11, ite_true]
          have h3 : orbitRel R.alpha R.beta (d₁, true) (d₁, false) := by
            have : R.alpha (d₁, true) = (d₁, false) := by simp [alpha, alphaOfPerm, hr11]
            rw [← this]; exact orbitRel_α _ _ _
          have h4 : orbitRel R.alpha R.beta (d₁, false) (d₀, true) := hβ1_ft ▸ orbitRel_β _ _ _
          have h5 : orbitRel R.alpha R.beta (d₀, true) (R.rot d₀, false) := orbitRel_α _ _ _
          exact Relation.EqvGen.trans _ _ _ h1 (Relation.EqvGen.trans _ _ _ h2
            (Relation.EqvGen.trans _ _ _ h3 (Relation.EqvGen.trans _ _ _ h4 h5)))
        · simp only [hr11, ite_false]
          have h3 : orbitRel R.alpha R.beta (d₁, true) (R.rot d₁, false) := orbitRel_α _ _ _
          exact Relation.EqvGen.trans _ _ _ h1 (Relation.EqvGen.trans _ _ _ h2 h3)
      · simp only [hr0, ite_false]
        by_cases hr1 : R.rot (d.1.1, d.2) = d₁
        · simp only [hr1, ite_true]
          have h1 : orbitRel R.alpha R.beta ((d.1.1, d.2), true) (d₁, false) := by
            have : R.alpha ((d.1.1, d.2), true) = (d₁, false) := by simp [alpha, alphaOfPerm, hr1]
            rw [← this]; exact orbitRel_α _ _ _
          have h2 : orbitRel R.alpha R.beta (d₁, false) (d₀, true) := hβ1_ft ▸ orbitRel_β _ _ _
          by_cases hr00 : R.rot d₀ = d₀
          · simp only [hr00, ite_true]
            have h3 : orbitRel R.alpha R.beta (d₀, true) (d₀, false) := by
              have : R.alpha (d₀, true) = (d₀, false) := by simp [alpha, alphaOfPerm, hr00]
              rw [← this]; exact orbitRel_α _ _ _
            have h4 : orbitRel R.alpha R.beta (d₀, false) (d₁, true) := hβ0_ft ▸ orbitRel_β _ _ _
            have h5 : orbitRel R.alpha R.beta (d₁, true) (R.rot d₁, false) := orbitRel_α _ _ _
            exact Relation.EqvGen.trans _ _ _ h1 (Relation.EqvGen.trans _ _ _ h2
              (Relation.EqvGen.trans _ _ _ h3 (Relation.EqvGen.trans _ _ _ h4 h5)))
          · simp only [hr00, ite_false]
            have h3 : orbitRel R.alpha R.beta (d₀, true) (R.rot d₀, false) := orbitRel_α _ _ _
            exact Relation.EqvGen.trans _ _ _ h1 (Relation.EqvGen.trans _ _ _ h2 h3)
        · simp only [hr1, ite_false]
          exact orbitRel_α _ _ _
    rintro ⟨d, s⟩
    cases s
    · have := htrue (R'.rot.symm d)
      have h1 : R'.alpha (R'.rot.symm d, true) = (d, false) := by simp [alpha, alphaOfPerm]
      have h2 : R'.alpha (d, false) = (R'.rot.symm d, true) := rfl
      rw [h1] at this; rw [h2]; exact Relation.EqvGen.symm _ _ this
    · exact htrue d
  have hfwd_β : ∀ f, R.beta (inj f) = inj (R'.beta f) := fun ⟨⟨⟨_, _⟩, _⟩, _⟩ => rfl
  -- Now split on whether `e₀` is an isolated edge (`R.rot d₀ = d₀ ∧ R.rot d₁ = d₁`) or NOT!
  by_cases hisol : R.rot d₀ = d₀ ∧ R.rot d₁ = d₁
  · -- Case A: `e₀` is an isolated edge!
    -- `R'` has 1 MORE isolated vertex (`⟨u, hnl⟩`) and 1 FEWER orbit (the 4-cycle of `e₀`), so `Δf = 0`!
    have hrot'_same : ∀ d : { e : E // e ≠ e₀ } × Bool, ((R'.rot d).1.1, (R'.rot d).2) = R.rot (d.1.1, d.2) := by
      intro d
      rw [hrot'_eq d]
      have hne0 : R.rot (d.1.1, d.2) ≠ d₀ := fun h => d.1.2 (congrArg Prod.fst (R.rot.injective (h.trans hisol.1.symm)))
      have hne1 : R.rot (d.1.1, d.2) ≠ d₁ := fun h => d.1.2 (congrArg Prod.fst (R.rot.injective (h.trans hisol.2.symm)))
      simp [hne0, hne1]
    have hα_same : ∀ f, R.alpha (inj f) = inj (R'.alpha f) := by
      rintro ⟨d, s⟩
      cases s
      · have hsymm : R.rot.symm (d.1.1, d.2) = ((R'.rot.symm d).1.1, (R'.rot.symm d).2) := by
          apply R.rot.injective; rw [Equiv.apply_symm_apply, ← hrot'_same (R'.rot.symm d), Equiv.apply_symm_apply]
        simp [alpha, alphaOfPerm, inj, hsymm]
      · simp [alpha, alphaOfPerm, inj, hrot'_same d]
    -- Show `numOrbits R'.alpha R'.beta + 1 = numOrbits R.alpha R.beta`
    have hrot_eq_rot2 : R.rot = removeDart (removeDart R.rot d₀) d₁ := by
      rw [removeDart_eq_self_of_fixed R.rot d₀ hisol.1, removeDart_eq_self_of_fixed R.rot d₁ hisol.2]
    have horb : numOrbits R'.alpha R'.beta + 1 = numOrbits R.alpha R.beta := by
      have hdel := R.deleteEdge_numOrbits_add_one e₀
      have hdel_eq : numOrbits (R.deleteEdge e₀).alpha (R.deleteEdge e₀).beta = numOrbits R'.alpha R'.beta := by
        have hrot_del : ∀ d, (R.deleteEdge e₀).rot d = R'.rot d := by
          intro d
          have h1 := hrot'_same d
          have h2 : (((R.deleteEdge e₀).rot d).1.1, ((R.deleteEdge e₀).rot d).2) = R.rot (d.1.1, d.2) := by
            let x : { p : E × Bool // p ≠ d₀ ∧ p ≠ d₁ } :=
              ⟨(d.1.1, d.2), fun h => d.1.2 (congrArg Prod.fst h), fun h => d.1.2 (congrArg Prod.fst h)⟩
            have hfr := removeDart_two_eq_firstReturn R.rot d₀ d₁ h01 x
            rw [← hrot_eq_rot2] at hfr
            have hPiff : ∀ p : E × Bool, (p ≠ d₀ ∧ p ≠ d₁) ↔ p.1 ≠ e₀ := fun ⟨e, b⟩ => by cases b <;> simp [d₀, d₁]
            have hm : (firstReturn R.rot (fun p => p ≠ d₀ ∧ p ≠ d₁) x).1 =
                (firstReturn R.rot (fun p => p.1 ≠ e₀) ⟨(d.1.1, d.2), d.1.2⟩).1 :=
              congrArg (fun k => (R.rot ^ k) (d.1.1, d.2)) (retTime_congr R.rot hPiff (d.1.1, d.2) x.2 d.1.2)
            change (firstReturn R.rot (fun p => p.1 ≠ e₀) ⟨(d.1.1, d.2), d.1.2⟩).1 = _
            rw [← hm, hfr]
          exact Prod.ext (Subtype.ext (Prod.mk.inj (h2.trans h1.symm)).1) (Prod.mk.inj (h2.trans h1.symm)).2
        have hα_del : (R.deleteEdge e₀).alpha = R'.alpha := by
          apply Equiv.ext; rintro ⟨d, s⟩
          have hrot_eq : (R.deleteEdge e₀).rot = R'.rot := Equiv.ext hrot_del
          simp [alpha, hrot_eq]
        rw [hα_del]; rfl
      rw [← hdel_eq]
      rw [← hrot_eq_rot2] at hdel
      exact hdel
    -- Show `R'.isolatedVerts.card = R.isolatedVerts.card + 1` (gaining `⟨u, hnl⟩`)
    have hu_iso : ⟨u, hnl⟩ ∈ R'.isolatedVerts := by
      refine mem_filter.mpr ⟨mem_univ _, fun ⟨⟨e, he⟩, b⟩ h => ?_⟩
      have hval := congrArg Subtype.val h
      dsimp only [R', contractUntwisted] at hval
      rw [contractVert_val] at hval
      split_ifs at hval with hv
      · exact he (congrArg Prod.fst ((hrot_fix_iff d₁).mp hisol.2 (e, b) hv))
      · exact he (congrArg Prod.fst ((hrot_fix_iff d₀).mp hisol.1 (e, b) hval))
    have hiso : R'.isolatedVerts.card = R.isolatedVerts.card + 1 := by
      have hbij : (R'.isolatedVerts.erase ⟨u, hnl⟩).card = R.isolatedVerts.card := by
        apply Finset.card_bij (fun x _ => x.1)
        · intro x hx
          rcases mem_erase.mp hx with ⟨hxu, hxis⟩
          refine mem_filter.mpr ⟨mem_univ _, fun ⟨e, b⟩ h => ?_⟩
          by_cases hee : e = e₀
          · subst hee
            cases b
            · exact hxu (Subtype.ext h.symm)
            · exact x.2 h.symm
          · exact (mem_filter.mp hxis).2 (⟨e, hee⟩, b) (Subtype.ext (by
              dsimp only [R', contractUntwisted]; rw [contractVert_val]; split_ifs with hv
              · exact (x.2 (h.symm.trans hv)).elim
              · exact h))
        · intro a _ b _ h; exact Subtype.ext h
        · intro w hw
          have hwv : w ≠ v := fun h => (mem_filter.mp hw).2 d₁ h.symm
          have hwu : w ≠ u := fun h => (mem_filter.mp hw).2 d₀ h.symm
          refine ⟨⟨w, hwv⟩, mem_erase.mpr ⟨fun h => hwu (congrArg Subtype.val h),
            mem_filter.mpr ⟨mem_univ _, fun ⟨⟨e, _⟩, b⟩ h => ?_⟩⟩, rfl⟩
          have hval := congrArg Subtype.val h
          dsimp only [R', contractUntwisted] at hval
          rw [contractVert_val] at hval
          split_ifs at hval with hv
          · exact hwu hval.symm
          · exact (mem_filter.mp hw).2 (e, b) hval
      rw [← hbij, card_erase_of_mem hu_iso]
      have : 1 ≤ R'.isolatedVerts.card := card_pos.mpr ⟨⟨u, hnl⟩, hu_iso⟩
      omega
    change R'.eulerDefect = R.eulerDefect
    dsimp only [v] at hV
    unfold eulerDefect numFaces; omega
  · -- Case B: at least one of `u, v` has another dart (`¬ (R.rot d₀ = d₀ ∧ R.rot d₁ = d₁)`)!
    -- `isolatedVerts` has the EXACT same size, and `numOrbits` is IDENTICAL!
    have hiso : R'.isolatedVerts.card = R.isolatedVerts.card := by
      apply Finset.card_bij (fun x _ => x.1)
      · intro x hx
        refine mem_filter.mpr ⟨mem_univ _, fun ⟨e, b⟩ h => ?_⟩
        by_cases hee : e = e₀
        · change e = e₀ at hee; rw [hee] at h
          cases b
          · -- `x.1 = u`, impossible because at least one of `u, v` has a non-`e₀` dart!
            have hx_u : x = ⟨u, hnl⟩ := Subtype.ext h.symm
            by_cases hr0 : R.rot d₀ = d₀
            · have hr1 : R.rot d₁ ≠ d₁ := fun h1 => hisol ⟨hr0, h1⟩
              have he1 : (R.rot d₁).1 ≠ e₀ := by
                intro heq
                rcases hdt : R.rot d₁ with ⟨e', b'⟩
                rw [hdt] at heq hr1
                change e' = e₀ at heq; rw [heq] at hdt hr1
                cases b'
                · exact hnl ((R.rot_vert d₁).symm.trans (congrArg R.vert hdt)).symm
                · exact hr1 rfl
              have hhit : R'.vert (⟨(R.rot d₁).1, he1⟩, (R.rot d₁).2) = x := by
                rw [hx_u]; apply Subtype.ext; dsimp only [R', contractUntwisted]; rw [contractVert_val]
                have hv1 : R.vert ((R.rot d₁).1, (R.rot d₁).2) = R.vert (e₀, true) := R.rot_vert d₁
                rw [hv1]; simp [u]
              exact (mem_filter.mp hx).2 (⟨(R.rot d₁).1, he1⟩, (R.rot d₁).2) hhit
            · have he0 : (R.rot d₀).1 ≠ e₀ := by
                intro heq
                rcases hdt : R.rot d₀ with ⟨e', b'⟩
                rw [hdt] at heq hr0
                change e' = e₀ at heq; rw [heq] at hdt hr0
                cases b'
                · exact hr0 rfl
                · exact hnl ((R.rot_vert d₀).symm.trans (congrArg R.vert hdt))
              have hhit : R'.vert (⟨(R.rot d₀).1, he0⟩, (R.rot d₀).2) = x := by
                rw [hx_u]; apply Subtype.ext; dsimp only [R', contractUntwisted]; rw [contractVert_val]
                have hu0 : R.vert ((R.rot d₀).1, (R.rot d₀).2) = R.vert (e₀, false) := R.rot_vert d₀
                rw [hu0]; simp [u]
              exact (mem_filter.mp hx).2 (⟨(R.rot d₀).1, he0⟩, (R.rot d₀).2) hhit
          · exact x.2 h.symm
        · exact (mem_filter.mp hx).2 (⟨e, hee⟩, b) (Subtype.ext (by
            dsimp only [R', contractUntwisted]; rw [contractVert_val]; split_ifs with hv
            · exact (x.2 (h.symm.trans hv)).elim
            · exact h))
      · intro a _ b _ h; exact Subtype.ext h
      · intro w hw
        have hwv : w ≠ v := fun h => (mem_filter.mp hw).2 d₁ h.symm
        have hwu : w ≠ u := fun h => (mem_filter.mp hw).2 d₀ h.symm
        refine ⟨⟨w, hwv⟩, mem_filter.mpr ⟨mem_univ _, fun ⟨⟨e, _⟩, b⟩ h => ?_⟩, rfl⟩
        have hval := congrArg Subtype.val h
        dsimp only [R', contractUntwisted] at hval
        rw [contractVert_val] at hval
        split_ifs at hval with hv
        · exact hwu hval.symm
        · exact (mem_filter.mp hw).2 (e, b) hval
    have hne0_of_nr : R.rot d₀ ≠ d₀ → (R.rot d₀).1 ≠ e₀ := fun hr0 heq => by
      rcases hdt : R.rot d₀ with ⟨e', b'⟩; rw [hdt] at heq hr0
      change e' = e₀ at heq; rw [heq] at hdt hr0
      cases b'; exact hr0 rfl; exact hnl ((R.rot_vert d₀).symm.trans (congrArg R.vert hdt))
    have hne1_of_nr : R.rot d₁ ≠ d₁ → (R.rot d₁).1 ≠ e₀ := fun hr1 heq => by
      rcases hdt : R.rot d₁ with ⟨e', b'⟩; rw [hdt] at heq hr1
      change e' = e₀ at heq; rw [heq] at hdt hr1
      cases b'; exact hnl ((R.rot_vert d₁).symm.trans (congrArg R.vert hdt)).symm; exact hr1 rfl
    -- Define `ret : Flag E → Flag E'`!
    let d_A : { e : E // e ≠ e₀ } × Bool :=
      if h1 : R.rot d₁ ≠ d₁ then (⟨(R.rot d₁).1, hne1_of_nr h1⟩, (R.rot d₁).2)
      else (⟨(R.rot d₀).1, hne0_of_nr fun h0 => hisol ⟨h0, Classical.not_not.mp h1⟩⟩, (R.rot d₀).2)
    let d_B : { e : E // e ≠ e₀ } × Bool :=
      if h0 : R.rot d₀ ≠ d₀ then (⟨(R.rot d₀).1, hne0_of_nr h0⟩, (R.rot d₀).2)
      else (⟨(R.rot d₁).1, hne1_of_nr fun h1 => hisol ⟨Classical.not_not.mp h0, h1⟩⟩, (R.rot d₁).2)
    let ret (f : (E × Bool) × Bool) : ({ e : E // e ≠ e₀ } × Bool) × Bool :=
      if hf : f.1.1 ≠ e₀ then ((⟨f.1.1, hf⟩, f.1.2), f.2)
      else if f = (d₀, false) ∨ f = (d₁, true) then (d_A, false)
      else (d_B, false)
    -- Verify `ret` sends `R.alpha`-pairs and `R.beta`-pairs into `orbitRel R'.alpha R'.beta`-equivalent flags!
    have hret_β : ∀ f, orbitRel R'.alpha R'.beta (ret f) (ret (R.beta f)) := by
      rintro ⟨⟨e, b⟩, s⟩
      by_cases hf : e ≠ e₀
      · have h1 : ret ((e, b), s) = ((⟨e, hf⟩, b), s) := by simp [ret, hf]
        have h2 : ret (R.beta ((e, b), s)) = R'.beta ((⟨e, hf⟩, b), s) := by simp [ret, beta, hf, R', contractUntwisted]
        rw [h1, h2]; exact orbitRel_β _ _ _
      · push Not at hf
        change e = e₀ at hf; rw [hf]
        cases b <;> cases s <;> simp [ret, d₀, d₁, hβ0_ft, hβ0_tf, hβ1_ft, hβ1_tf]
        all_goals exact Relation.EqvGen.refl _
    have hret_α : ∀ f, orbitRel R'.alpha R'.beta (ret f) (ret (R.alpha f)) := by
      -- Suffices to prove for `f = (d, true)` because `R.alpha` is an involution!
      have htrue : ∀ d : E × Bool, orbitRel R'.alpha R'.beta (ret (d, true)) (ret (R.rot d, false)) := by
        intro d
        by_cases hd : d.1 ≠ e₀
        · -- `d ∉ {d₀, d₁}`: compare `R.rot d` against `d₀`, `d₁`, or other!
          have hd_ret : ret (d, true) = ((⟨d.1, hd⟩, d.2), true) := by simp [ret, hd]
          rw [hd_ret]
          let d' : { e : E // e ≠ e₀ } × Bool := (⟨d.1, hd⟩, d.2)
          have hstep : orbitRel R'.alpha R'.beta (d', true) (R'.rot d', false) := orbitRel_α _ _ _
          by_cases hr0 : R.rot d = d₀
          · have hr0_ret : ret (R.rot d, false) = (d_A, false) := by simp [ret, hr0, d₀]
            have hrot'_d : R'.rot d' = d_A := by
              have h := hrot'_eq d'
              have hr0' : R.rot (d'.1.1, d'.2) = d₀ := hr0
              simp only [hr0', ite_true] at h
              by_cases h1 : R.rot d₁ = d₁
              · simp only [h1, ite_true] at h
                have hdA : d_A = (⟨(R.rot d₀).1, hne0_of_nr fun h0 => hisol ⟨h0, h1⟩⟩, (R.rot d₀).2) := by
                  simp [d_A, h1]
                rw [hdA]
                exact Prod.ext (Subtype.ext (Prod.mk.inj h).1) (Prod.mk.inj h).2
              · simp only [h1, ite_false] at h
                have hdA : d_A = (⟨(R.rot d₁).1, hne1_of_nr h1⟩, (R.rot d₁).2) := by
                  simp [d_A, h1]
                rw [hdA]
                exact Prod.ext (Subtype.ext (Prod.mk.inj h).1) (Prod.mk.inj h).2
            rw [hr0_ret, ← hrot'_d]; exact hstep
          · by_cases hr1 : R.rot d = d₁
            · have hr1_ret : ret (R.rot d, false) = (d_B, false) := by
                have hne1 : (d₁, false) ≠ (d₀, false) := by simp [d₀, d₁]
                have hne2 : (d₁, false) ≠ (d₁, true) := by simp [d₁]
                simp [ret, hr1, d₁, hne1, hne2]
              have hrot'_d : R'.rot d' = d_B := by
                have h := hrot'_eq d'
                have hr1' : R.rot (d'.1.1, d'.2) = d₁ := hr1
                rw [hr1'] at h
                simp only [h01.symm, ite_false, ite_true] at h
                by_cases h0 : R.rot d₀ = d₀
                · simp only [h0, ite_true] at h
                  have hdB : d_B = (⟨(R.rot d₁).1, hne1_of_nr fun h1 => hisol ⟨h0, h1⟩⟩, (R.rot d₁).2) := by
                    simp [d_B, h0]
                  rw [hdB]
                  exact Prod.ext (Subtype.ext (Prod.mk.inj h).1) (Prod.mk.inj h).2
                · simp only [h0, ite_false] at h
                  have hdB : d_B = (⟨(R.rot d₀).1, hne0_of_nr h0⟩, (R.rot d₀).2) := by
                    simp [d_B, h0]
                  rw [hdB]
                  exact Prod.ext (Subtype.ext (Prod.mk.inj h).1) (Prod.mk.inj h).2
              rw [hr1_ret, ← hrot'_d]; exact hstep
            · have hne_e0 : (R.rot d).1 ≠ e₀ := by
                rcases hdt : R.rot d with ⟨e', b'⟩
                intro h; change e' = e₀ at h; rw [h] at hdt; cases b'; exact hr0 hdt; exact hr1 hdt
              have hrot_ret : ret (R.rot d, false) = ((⟨(R.rot d).1, hne_e0⟩, (R.rot d).2), false) := by
                simp [ret, hne_e0]
              have hrot'_d : R'.rot d' = (⟨(R.rot d).1, hne_e0⟩, (R.rot d).2) := by
                have h := hrot'_eq d'
                have hr0' : R.rot (d'.1.1, d'.2) ≠ d₀ := hr0
                have hr1' : R.rot (d'.1.1, d'.2) ≠ d₁ := hr1
                simp only [hr0', hr1', ite_false] at h
                exact Prod.ext (Subtype.ext (Prod.mk.inj h).1) (Prod.mk.inj h).2
              rw [hrot_ret, ← hrot'_d]; exact hstep
        · push Not at hd
          rcases d with ⟨e, b⟩
          change e = e₀ at hd; rw [hd]
          cases b
          · -- `d = d₀`, `f = (d₀, true)` (`ret = (d_B, false)`), `R.alpha f = (R.rot d₀, false)`!
            have h1 : ret (d₀, true) = (d_B, false) := by
              have hne1 : (d₀, true) ≠ (d₀, false) := by simp [d₀]
              have hne2 : (d₀, true) ≠ (d₁, true) := by simp [d₀, d₁]
              simp [ret, d₀, hne1, hne2]
            change orbitRel R'.alpha R'.beta (ret (d₀, true)) (ret (R.rot d₀, false))
            rw [h1]
            by_cases hr0 : R.rot d₀ = d₀
            · have hr1 : R.rot d₁ ≠ d₁ := fun h => hisol ⟨hr0, h⟩
              have hAB : d_B = d_A := by simp [d_A, d_B, hr0, hr1]
              have h2 : ret (R.rot d₀, false) = (d_A, false) := by simp [ret, hr0, d₀]
              rw [h2, hAB]; exact Relation.EqvGen.refl _
            · have hne := hne0_of_nr hr0
              have h2 : ret (R.rot d₀, false) = (d_B, false) := by simp [ret, d_B, hr0, hne]
              rw [h2]; exact Relation.EqvGen.refl _
          · -- `d = d₁`, `f = (d₁, true)` (`ret = (d_A, false)`), `R.alpha f = (R.rot d₁, false)`!
            have h1 : ret (d₁, true) = (d_A, false) := by simp [ret, d₁]
            change orbitRel R'.alpha R'.beta (ret (d₁, true)) (ret (R.rot d₁, false))
            rw [h1]
            by_cases hr1 : R.rot d₁ = d₁
            · have hr0 : R.rot d₀ ≠ d₀ := fun h => hisol ⟨h, hr1⟩
              have hAB : d_A = d_B := by simp [d_A, d_B, hr0, hr1]
              have h2 : ret (R.rot d₁, false) = (d_B, false) := by
                have hne1 : (d₁, false) ≠ (d₀, false) := by simp [d₀, d₁]
                have hne2 : (d₁, false) ≠ (d₁, true) := by simp [d₁]
                simp [ret, hr1, d₁, hne1, hne2]
              rw [h2, hAB]; exact Relation.EqvGen.refl _
            · have hne := hne1_of_nr hr1
              have h2 : ret (R.rot d₁, false) = (d_A, false) := by simp [ret, d_A, hr1, hne]
              rw [h2]; exact Relation.EqvGen.refl _
      rintro ⟨d, s⟩
      cases s
      · have := htrue (R.rot.symm d)
        have h1 : R.rot (R.rot.symm d) = d := Equiv.apply_symm_apply _ _
        rw [h1] at this
        exact Relation.EqvGen.symm _ _ this
      · exact htrue d
    -- Also `inj (ret f)` is `orbitRel R.alpha R.beta`-equivalent to `f` for ALL `f`!
    have hinj_ret : ∀ f, orbitRel R.alpha R.beta f (inj (ret f)) := by
      intro f
      by_cases hf : f.1.1 ≠ e₀
      · simp [ret, inj, hf]; exact Relation.EqvGen.refl _
      · push Not at hf
        rcases f with ⟨⟨e, b⟩, s⟩
        change e = e₀ at hf; rw [hf]
        have h0f_1t : orbitRel R.alpha R.beta (d₀, false) (d₁, true) := hβ0_ft ▸ orbitRel_β _ _ _
        have h0t_1f : orbitRel R.alpha R.beta (d₀, true) (d₁, false) := hβ0_tf ▸ orbitRel_β _ _ _
        have h_1t_A : orbitRel R.alpha R.beta (d₁, true) (inj (d_A, false)) := by
          by_cases h1 : R.rot d₁ ≠ d₁
          · have hinjA : inj (d_A, false) = (R.rot d₁, false) := by simp [inj, d_A, h1]
            rw [hinjA]; exact orbitRel_α _ _ _
          · push Not at h1
            have h0 : R.rot d₀ ≠ d₀ := fun h => hisol ⟨h, h1⟩
            have hinjA : inj (d_A, false) = (R.rot d₀, false) := by simp [inj, d_A, h1]
            rw [hinjA]
            have ha1 : orbitRel R.alpha R.beta (d₁, true) (d₁, false) := by
              have : R.alpha (d₁, true) = (d₁, false) := by simp [alpha, alphaOfPerm, h1]
              rw [← this]; exact orbitRel_α _ _ _
            have hb1 : orbitRel R.alpha R.beta (d₁, false) (d₀, true) := hβ1_ft ▸ orbitRel_β _ _ _
            have ha0 : orbitRel R.alpha R.beta (d₀, true) (R.rot d₀, false) := orbitRel_α _ _ _
            exact Relation.EqvGen.trans _ _ _ ha1 (Relation.EqvGen.trans _ _ _ hb1 ha0)
        have h_0t_B : orbitRel R.alpha R.beta (d₀, true) (inj (d_B, false)) := by
          by_cases h0 : R.rot d₀ ≠ d₀
          · have hinjB : inj (d_B, false) = (R.rot d₀, false) := by simp [inj, d_B, h0]
            rw [hinjB]; exact orbitRel_α _ _ _
          · push Not at h0
            have h1 : R.rot d₁ ≠ d₁ := fun h => hisol ⟨h0, h⟩
            have hinjB : inj (d_B, false) = (R.rot d₁, false) := by simp [inj, d_B, h0]
            rw [hinjB]
            have ha0 : orbitRel R.alpha R.beta (d₀, true) (d₀, false) := by
              have : R.alpha (d₀, true) = (d₀, false) := by simp [alpha, alphaOfPerm, h0]
              rw [← this]; exact orbitRel_α _ _ _
            have hb0 : orbitRel R.alpha R.beta (d₀, false) (d₁, true) := hβ0_ft ▸ orbitRel_β _ _ _
            have ha1 : orbitRel R.alpha R.beta (d₁, true) (R.rot d₁, false) := orbitRel_α _ _ _
            exact Relation.EqvGen.trans _ _ _ ha0 (Relation.EqvGen.trans _ _ _ hb0 ha1)
        cases b <;> cases s
        · have hret0 : ret (d₀, false) = (d_A, false) := by simp [ret, d₀]
          change orbitRel R.alpha R.beta (d₀, false) (inj (ret (d₀, false)))
          rw [hret0]; exact Relation.EqvGen.trans _ _ _ h0f_1t h_1t_A
        · have hret0 : ret (d₀, true) = (d_B, false) := by
            have hne1 : (d₀, true) ≠ (d₀, false) := by simp [d₀]
            have hne2 : (d₀, true) ≠ (d₁, true) := by simp [d₀, d₁]
            simp [ret, d₀, hne1, hne2]
          change orbitRel R.alpha R.beta (d₀, true) (inj (ret (d₀, true)))
          rw [hret0]; exact h_0t_B
        · have hret0 : ret (d₁, false) = (d_B, false) := by
            have hne1 : (d₁, false) ≠ (d₀, false) := by simp [d₀, d₁]
            have hne2 : (d₁, false) ≠ (d₁, true) := by simp [d₁]
            simp [ret, d₁, hne1, hne2]
          change orbitRel R.alpha R.beta (d₁, false) (inj (ret (d₁, false)))
          rw [hret0]; exact Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ h0t_1f) h_0t_B
        · have hret0 : ret (d₁, true) = (d_A, false) := by simp [ret, d₁]
          change orbitRel R.alpha R.beta (d₁, true) (inj (ret (d₁, true)))
          rw [hret0]; exact h_1t_A
    -- Bijection on face orbits!
    have horb : numOrbits R'.alpha R'.beta = numOrbits R.alpha R.beta := by
      unfold numOrbits
      apply Fintype.card_congr
      refine
        { toFun := Quotient.lift (fun x => Quotient.mk (orbitSetoid R.alpha R.beta) (inj x))
            (fun a b hab => Quotient.sound (by
              induction hab with
              | rel u v huv =>
                rcases huv with rfl | rfl
                · exact hfwd_α u
                · rw [← hfwd_β]; exact orbitRel_β _ _ _
              | refl _ => exact Relation.EqvGen.refl _
              | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
              | trans _ _ _ _ _ ih1 ih2 => exact Relation.EqvGen.trans _ _ _ ih1 ih2))
          invFun := Quotient.lift (fun f => Quotient.mk (orbitSetoid R'.alpha R'.beta) (ret f))
            (fun a b hab => Quotient.sound (by
              induction hab with
              | rel u v huv =>
                rcases huv with rfl | rfl
                · exact hret_α u
                · exact hret_β u
              | refl _ => exact Relation.EqvGen.refl _
              | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
              | trans _ _ _ _ _ ih1 ih2 => exact Relation.EqvGen.trans _ _ _ ih1 ih2))
          left_inv := fun q => Quotient.inductionOn q fun ⟨⟨⟨e, he⟩, b⟩, s⟩ => by
            simp [inj, ret, he]
          right_inv := fun q => Quotient.inductionOn q fun f =>
            Quotient.sound (Relation.EqvGen.symm _ _ (hinj_ret f)) }
    change R'.eulerDefect = R.eulerDefect
    dsimp only [v] at hV
    unfold eulerDefect numFaces; omega

/-- General non-loop edge contraction (flipping local orientation at `dst e₀` first if twisted):
preserves `eulerDefect` EXACTLY! -/
def contractEdge (R : RibbonGraph V E) (e₀ : E)
    (hnl : R.vert (e₀, false) ≠ R.vert (e₀, true)) :
    RibbonGraph { v : V // v ≠ R.vert (e₀, true) } { e : E // e ≠ e₀ } :=
  match htw : R.twist e₀ with
  | false => R.contractUntwisted e₀ hnl htw
  | true =>
    let R₁ := R.flipVert (R.vert (e₀, true))
    have hnl1 : R₁.vert (e₀, false) ≠ R₁.vert (e₀, true) := by simpa [R₁, flipVert] using hnl
    have htw1 : R₁.twist e₀ = false := by
      dsimp only [R₁, flipVert]
      have hne : decide (R.vert (e₀, false) = R.vert (e₀, true)) = false := decide_eq_false hnl
      simp [hne, htw]
    R₁.contractUntwisted e₀ hnl1 htw1

theorem eulerDefect_contractEdge (R : RibbonGraph V E) (e₀ : E)
    (hnl : R.vert (e₀, false) ≠ R.vert (e₀, true)) :
    (R.contractEdge e₀ hnl).eulerDefect = R.eulerDefect := by
  unfold contractEdge
  split
  · exact R.eulerDefect_contractUntwisted e₀ hnl ‹_›
  · exact (eulerDefect_contractUntwisted _ _ _ _).trans (R.flipVert_eulerDefect _)

/-! ### Part 7: Edge Subdivision (Exact Inverse of Contraction) -/

/-- Canonical equivalence `(E × Bool) ⊕ Bool ≃ Option E × Bool` used for subdividing `e₀`:
replaces dart `(e₀, false)` by `(none, false)` and adds the two darts `(none, true), (some e₀, false)`
at the new degree-2 midpoint vertex `none : Option V`. -/
def subDartEquiv (e₀ : E) : (E × Bool) ⊕ Bool ≃ Option E × Bool where
  toFun
    | Sum.inl d => if d = (e₀, false) then (none, false) else (some d.1, d.2)
    | Sum.inr false => (none, true)
    | Sum.inr true => (some e₀, false)
  invFun
    | (none, false) => Sum.inl (e₀, false)
    | (none, true) => Sum.inr false
    | (some e, b) => if e = e₀ ∧ b = false then Sum.inr true else Sum.inl (e, b)
  left_inv x := by
    rcases x with ⟨e, b⟩ | b
    · by_cases h : (e, b) = (e₀, false)
      · rcases Prod.mk.inj h with ⟨rfl, rfl⟩; simp
      · have hnot : ¬ (e = e₀ ∧ b = false) := fun ⟨h1, h2⟩ => h (Prod.ext h1 h2)
        simp [h, hnot]
    · cases b <;> simp
  right_inv d := by
    rcases d with ⟨oe, b⟩
    cases oe with
    | none => cases b <;> simp
    | some e =>
      by_cases h : e = e₀ ∧ b = false
      · rcases h with ⟨rfl, rfl⟩; simp
      · have hne : (e, b) ≠ (e₀, false) := fun he => h ⟨congrArg Prod.fst he, congrArg Prod.snd he⟩
        simp [h, hne]

/-- Subdividing an edge `e₀`: inserts a degree-2 vertex `none : Option V` and replaces `e₀` by:
- edge `none` (untwisted) from `some (src e₀)` to `none`, and
- edge `some e₀` (inheriting `twist e₀`) from `none` to `some (dst e₀)`. -/
def subdivideEdge (R : RibbonGraph V E) (e₀ : E) :
    RibbonGraph (Option V) (Option E) where
  vert
    | (none, false) => some (R.vert (e₀, false))
    | (none, true) => none
    | (some e, b) => if e = e₀ ∧ b = false then none else some (R.vert (e, b))
  rot :=
    let eS := subDartEquiv e₀
    eS.symm.trans ((Equiv.sumCongr R.rot (Equiv.swap false true)).trans eS)
  rot_vert d := by
    let eS := subDartEquiv e₀
    have hv_eS : ∀ x : (E × Bool) ⊕ Bool,
        (match eS x with
          | (none, false) => some (R.vert (e₀, false))
          | (none, true) => none
          | (some e, b) => if e = e₀ ∧ b = false then none else some (R.vert (e, b))) =
        match x with
        | Sum.inl p => some (R.vert p)
        | Sum.inr _ => none := by
      rintro (⟨e, b⟩ | b)
      · by_cases h : (e, b) = (e₀, false)
        · rcases Prod.mk.inj h with ⟨rfl, rfl⟩; simp [eS, subDartEquiv]
        · have hnot : ¬ (e = e₀ ∧ b = false) := fun ⟨h1, h2⟩ => h (Prod.ext h1 h2)
          simp [eS, subDartEquiv, h, hnot]
      · cases b <;> simp [eS, subDartEquiv]
    have h1 := hv_eS ((Equiv.sumCongr R.rot (Equiv.swap false true)) (eS.symm d))
    have h2 := hv_eS (eS.symm d)
    rw [Equiv.apply_symm_apply] at h2
    change (match eS ((Equiv.sumCongr R.rot (Equiv.swap false true)) (eS.symm d)) with
      | (none, false) => some (R.vert (e₀, false))
      | (none, true) => none
      | (some e, b) => if e = e₀ ∧ b = false then none else some (R.vert (e, b))) = _
    rw [h1, h2]
    cases hx : eS.symm d with
    | inl p => simp [R.rot_vert]
    | inr b => simp
  rot_trans d₁ d₂ h := by
    let eS := subDartEquiv e₀
    let π := Equiv.sumCongr R.rot (Equiv.swap false true)
    have hpow : ∀ k : ℕ, ∀ x, ((eS.symm.trans (π.trans eS)) ^ k) x = eS ((π ^ k) (eS.symm x)) := fun k => by
      induction k with
      | zero => intro _; simp
      | succ k ih =>
        intro x; rw [pow_succ', Equiv.Perm.mul_apply, ih, pow_succ', Equiv.Perm.mul_apply]
        simp [Equiv.trans_apply]
    have hpow_inl : ∀ k : ℕ, ∀ p : E × Bool, (π ^ k) (Sum.inl p) = Sum.inl ((R.rot ^ k) p) := fun k => by
      induction k with
      | zero => intro _; simp
      | succ k ih => intro p; rw [pow_succ', Equiv.Perm.mul_apply, ih, pow_succ', Equiv.Perm.mul_apply]; rfl
    have hv_eS : ∀ x : (E × Bool) ⊕ Bool,
        (match eS x with
          | (none, false) => some (R.vert (e₀, false))
          | (none, true) => none
          | (some e, b) => if e = e₀ ∧ b = false then none else some (R.vert (e, b))) =
        match x with
        | Sum.inl p => some (R.vert p)
        | Sum.inr _ => none := by
      rintro (⟨e, b⟩ | b)
      · by_cases hx : (e, b) = (e₀, false)
        · rcases Prod.mk.inj hx with ⟨rfl, rfl⟩; simp [eS, subDartEquiv]
        · have hnot : ¬ (e = e₀ ∧ b = false) := fun ⟨h1, h2⟩ => hx (Prod.ext h1 h2)
          simp [eS, subDartEquiv, hx, hnot]
      · cases b <;> simp [eS, subDartEquiv]
    have h1 := hv_eS (eS.symm d₁); rw [Equiv.apply_symm_apply] at h1
    have h2 := hv_eS (eS.symm d₂); rw [Equiv.apply_symm_apply] at h2
    rw [h1, h2] at h
    cases hx1 : eS.symm d₁ with
    | inl p₁ =>
      cases hx2 : eS.symm d₂ with
      | inl p₂ =>
        rw [hx1, hx2] at h
        obtain ⟨n, hn⟩ := R.rot_trans p₁ p₂ (Option.some.inj h)
        refine ⟨n, ?_⟩
        rw [hpow n d₁, hx1, hpow_inl n p₁, hn, ← hx2, Equiv.apply_symm_apply]
      | inr b₂ => rw [hx1, hx2] at h; simp at h
    | inr b₁ =>
      cases hx2 : eS.symm d₂ with
      | inl p₂ => rw [hx1, hx2] at h; simp at h
      | inr b₂ =>
        by_cases hb : b₁ = b₂
        · subst hb
          refine ⟨0, ?_⟩
          rw [pow_zero, Equiv.Perm.one_apply]
          exact eS.symm.injective (hx1.trans hx2.symm)
        · refine ⟨1, ?_⟩
          rw [hpow 1 d₁, hx1, pow_one]
          have hsw : Equiv.swap false true b₁ = b₂ := by cases b₁ <;> cases b₂ <;> simp_all
          change eS (Sum.inr (Equiv.swap false true b₁)) = d₂
          rw [hsw, ← hx2, Equiv.apply_symm_apply]
  twist
    | none => false
    | some e => R.twist e

/-- Subdividing any edge `e₀` preserves `eulerDefect` (because contracting the untwisted half-edge `none`
recovers `R` up to canonical reindexing!). -/
theorem eulerDefect_subdivideEdge (R : RibbonGraph V E) (e₀ : E) :
    (R.subdivideEdge e₀).eulerDefect = R.eulerDefect := by
  let S := R.subdivideEdge e₀
  have hnl : S.vert (none, false) ≠ S.vert (none, true) := by simp [S, subdivideEdge]
  have htw : S.twist none = false := rfl
  let C := S.contractUntwisted none hnl htw
  have hC_def : C.eulerDefect = S.eulerDefect := S.eulerDefect_contractUntwisted none hnl htw
  -- Reindex `C` from `{ v : Option V // v ≠ none }`, `{ e : Option E // e ≠ none }` back to `V`, `E`!
  let eV : { v : Option V // v ≠ none } ≃ V :=
    { toFun := fun v => match h : v.1 with | some x => x | none => (v.2 h).elim
      invFun := fun x => ⟨some x, by simp⟩
      left_inv := fun ⟨ov, hv⟩ => by cases ov with | none => exact (hv rfl).elim | some x => rfl
      right_inv := fun _ => rfl }
  let eE : { e : Option E // e ≠ none } ≃ E :=
    { toFun := fun e => match h : e.1 with | some x => x | none => (e.2 h).elim
      invFun := fun x => ⟨some x, by simp⟩
      left_inv := fun ⟨oe, he⟩ => by cases oe with | none => exact (he rfl).elim | some x => rfl
      right_inv := fun _ => rfl }
  have hre : C.reindex eV eE = R := by
    have hv : (C.reindex eV eE).vert = R.vert := by
      funext ⟨e, b⟩
      change eV (contractVert (some (R.vert (e₀, false))) none hnl
        (if e = e₀ ∧ b = false then none else some (R.vert (e, b)))) = R.vert (e, b)
      by_cases h : e = e₀ ∧ b = false
      · rcases h with ⟨rfl, rfl⟩
        simp [contractVert, eV]
      · simp [contractVert, eV, h]
    have ht : (C.reindex eV eE).twist = R.twist := by
      funext e; rfl
    have hrot : (C.reindex eV eE).rot = R.rot := by
      apply Equiv.ext; rintro ⟨e, b⟩
      -- Compute `σ = S.rot * swap (none, false) (none, true)` on `d`!
      let σ := S.rot * Equiv.swap (none, false) (none, true)
      have hS_none_f : S.rot (none, false) = (subDartEquiv e₀ (Sum.inl (R.rot (e₀, false)))) := by
        simp [S, subdivideEdge, subDartEquiv, Equiv.trans_apply]
      have hS_none_t : S.rot (none, true) = (some e₀, false) := by
        simp [S, subdivideEdge, subDartEquiv, Equiv.trans_apply]
      have hS_some_0 : S.rot (some e₀, false) = (none, true) := by
        simp [S, subdivideEdge, subDartEquiv, Equiv.trans_apply]
      have hS_other : ∀ p : E × Bool, p ≠ (e₀, false) →
          S.rot (some p.1, p.2) = subDartEquiv e₀ (Sum.inl (R.rot p)) := by
        intro ⟨e', b'⟩ hne
        have hnot : ¬ (e' = e₀ ∧ b' = false) := fun ⟨h1, h2⟩ => hne (Prod.ext h1 h2)
        simp [S, subdivideEdge, subDartEquiv, Equiv.trans_apply, hnot]
      have hσ_nf : σ (none, false) = (some e₀, false) := by simp [σ, Equiv.Perm.mul_apply, hS_none_t]
      have hσ_nt : σ (none, true) = subDartEquiv e₀ (Sum.inl (R.rot (e₀, false))) := by
        simp [σ, Equiv.Perm.mul_apply, hS_none_f]
      have hret_val : (firstReturn σ (fun d => d.1 ≠ none) ⟨(some e, b), by simp⟩).1 = (some (R.rot (e, b)).1, (R.rot (e, b)).2) := by
        rw [firstReturn_apply]
        by_cases h0 : (e, b) = (e₀, false)
        · obtain ⟨he0, hb0⟩ := Prod.mk.inj h0
          rw [he0, hb0]
          have hstep1 : σ (some e₀, false) = (none, true) := by
            have hsw : Equiv.swap (none, false) (none, true) (some e₀, false) = (some e₀, false) :=
              Equiv.swap_apply_of_ne_of_ne (by intro h; cases h) (by intro h; cases h)
            simp [σ, Equiv.Perm.mul_apply, hsw, hS_some_0]
          by_cases hfix : R.rot (e₀, false) = (e₀, false)
          · have hstep2 : (σ ^ 2) (some e₀, false) = (none, false) := by
              rw [pow_two, Equiv.Perm.mul_apply, hstep1, hσ_nt, hfix]; simp [subDartEquiv]
            have hstep3 : (σ ^ 3) (some e₀, false) = (some e₀, false) := by
              rw [show (3 : ℕ) = 2 + 1 by rfl, pow_succ', Equiv.Perm.mul_apply, hstep2, hσ_nf]
            have hle := retTime_le_of_pos σ (fun d => d.1 ≠ none) (some e₀, false) (by simp) (k := 3) (by norm_num) (by rw [hstep3]; simp)
            have hne1 : retTime σ (fun d => d.1 ≠ none) (some e₀, false) (by simp) ≠ 1 := fun h => by
              have := retTime_spec σ (fun d => d.1 ≠ none) (some e₀, false) (by simp)
              rw [h, pow_one, hstep1] at this; exact this rfl
            have hne2 : retTime σ (fun d => d.1 ≠ none) (some e₀, false) (by simp) ≠ 2 := fun h => by
              have := retTime_spec σ (fun d => d.1 ≠ none) (some e₀, false) (by simp)
              rw [h, hstep2] at this; exact this rfl
            have hpos := retTime_pos σ (fun d => d.1 ≠ none) (some e₀, false) (by simp)
            have hreq : retTime σ (fun d => d.1 ≠ none) (some e₀, false) (by simp) = 3 := by omega
            rw [hreq, hstep3, hfix]
          · have hstep2 : (σ ^ 2) (some e₀, false) = (some (R.rot (e₀, false)).1, (R.rot (e₀, false)).2) := by
              rw [pow_two, Equiv.Perm.mul_apply, hstep1, hσ_nt]; simp [subDartEquiv, hfix]
            have hle := retTime_le_of_pos σ (fun d => d.1 ≠ none) (some e₀, false) (by simp) (k := 2) (by norm_num) (by rw [hstep2]; simp)
            have hne1 : retTime σ (fun d => d.1 ≠ none) (some e₀, false) (by simp) ≠ 1 := fun h => by
              have := retTime_spec σ (fun d => d.1 ≠ none) (some e₀, false) (by simp)
              rw [h, pow_one, hstep1] at this; exact this rfl
            have hpos := retTime_pos σ (fun d => d.1 ≠ none) (some e₀, false) (by simp)
            have hreq : retTime σ (fun d => d.1 ≠ none) (some e₀, false) (by simp) = 2 := by omega
            rw [hreq, hstep2]
        · have hstep1 : σ (some e, b) = subDartEquiv e₀ (Sum.inl (R.rot (e, b))) := by
            have hsw : Equiv.swap (none, false) (none, true) (some e, b) = (some e, b) :=
              Equiv.swap_apply_of_ne_of_ne (by intro h; cases h) (by intro h; cases h)
            simp [σ, Equiv.Perm.mul_apply, hsw, hS_other (e, b) h0]
          by_cases hr0 : R.rot (e, b) = (e₀, false)
          · have hstep1' : σ (some e, b) = (none, false) := by rw [hstep1, hr0]; simp [subDartEquiv]
            have hstep2 : (σ ^ 2) (some e, b) = (some e₀, false) := by
              rw [pow_two, Equiv.Perm.mul_apply, hstep1', hσ_nf]
            have hle := retTime_le_of_pos σ (fun d => d.1 ≠ none) (some e, b) (by simp) (k := 2) (by norm_num) (by rw [hstep2]; simp)
            have hne1 : retTime σ (fun d => d.1 ≠ none) (some e, b) (by simp) ≠ 1 := fun h => by
              have := retTime_spec σ (fun d => d.1 ≠ none) (some e, b) (by simp)
              rw [h, pow_one, hstep1'] at this; exact this rfl
            have hpos := retTime_pos σ (fun d => d.1 ≠ none) (some e, b) (by simp)
            have hreq : retTime σ (fun d => d.1 ≠ none) (some e, b) (by simp) = 2 := by omega
            rw [hreq, hstep2, hr0]
          · have hstep1' : σ (some e, b) = (some (R.rot (e, b)).1, (R.rot (e, b)).2) := by
              rw [hstep1]; simp [subDartEquiv, hr0]
            have hle := retTime_le_of_pos σ (fun d => d.1 ≠ none) (some e, b) (by simp) (k := 1) (by norm_num) (by rw [pow_one, hstep1']; simp)
            have hpos := retTime_pos σ (fun d => d.1 ≠ none) (some e, b) (by simp)
            have hreq : retTime σ (fun d => d.1 ≠ none) (some e, b) (by simp) = 1 := by omega
            rw [hreq, pow_one, hstep1']
      change (eE (C.rot (eE.symm e, b)).1, (C.rot (eE.symm e, b)).2) = R.rot (e, b)
      have hC_rot : (C.rot (eE.symm e, b)).1.1 = some (R.rot (e, b)).1 ∧ (C.rot (eE.symm e, b)).2 = (R.rot (e, b)).2 :=
        Prod.mk.inj hret_val
      apply Prod.ext
      · dsimp only [eE]; rcases h1 : (C.rot (eE.symm e, b)).1 with ⟨oe, hoe⟩
        have h2 : oe = some (R.rot (e, b)).1 := by rw [← hC_rot.1, h1]
        subst h2; rfl
      · exact hC_rot.2
    exact RibbonGraph.ext hv hrot ht
  rw [← hC_def, ← C.eulerDefect_reindex eV eE, hre]

/-! ### Part 8: Euler's Face-Size Bound (`3 f ≤ 2 e`) and Nonplanarity of `K₅` -/

/-- For a loopless, parallel-edge-free ribbon graph with no degree-0 or degree-1 vertices,
every facial walk has length at least 3 edges (≥ 6 flags), hence `3 * numFaces ≤ 2 * |E|`. -/
theorem three_mul_faces_le_two_mul_edges (R : RibbonGraph V E)
    (hloop : ∀ e : E, R.vert (e, false) ≠ R.vert (e, true))
    (hpar : ∀ e₁ e₂ : E,
      ({R.vert (e₁, false), R.vert (e₁, true)} : Finset V) = {R.vert (e₂, false), R.vert (e₂, true)} → e₁ = e₂)
    (hmin2 : ∀ d : E × Bool, R.rot d ≠ d)
    (hnoiso : R.isolatedVerts = ∅) :
    3 * R.numFaces ≤ 2 * Fintype.card E := by
  have hfiber_ge6 : ∀ q : Quotient (orbitSetoid R.alpha R.beta),
      6 ≤ (univ.filter fun f : (E × Bool) × Bool => Quotient.mk (orbitSetoid R.alpha R.beta) f = q).card := by
    intro q
    obtain ⟨f0, rfl⟩ := Quotient.exists_rep q
    -- Pick a flag `f1 = (d1, true)` in the same orbit (if `f0.2 = false`, step once by `R.alpha`!)
    let f1 : (E × Bool) × Bool := if f0.2 then f0 else R.alpha f0
    have hf1_true : f1.2 = true := by
      rcases f0 with ⟨d, s⟩; cases s <;> simp [f1, alpha, alphaOfPerm]
    have hf1_eq : Quotient.mk (orbitSetoid R.alpha R.beta) f1 = Quotient.mk (orbitSetoid R.alpha R.beta) f0 := by
      rcases f0 with ⟨d, s⟩; cases s
      · exact Quotient.sound (Relation.EqvGen.symm _ _ (orbitRel_α _ _ _))
      · rfl
    let d1 := f1.1
    let e1 := d1.1
    let v1 := R.vert d1
    -- Step 1 (`α`): `f2 = R.alpha f1 = (R.rot d1, false)`
    let d2 := R.rot d1
    let f2 := R.alpha f1
    have hf2_eq : f2 = (d2, false) := by
      simp [f2, d2, d1, alpha, alphaOfPerm, hf1_true]
    let e2 := d2.1
    have hd2_ne_d1 : d2 ≠ d1 := hmin2 d1
    have hv_d2 : R.vert d2 = v1 := R.rot_vert d1
    have he2_ne_e1 : e2 ≠ e1 := by
      intro heq
      rcases h1 : d1 with ⟨e1', b1⟩; rcases h2 : d2 with ⟨e2', b2⟩
      have heq' : e2' = e1' := by simpa [e1, e2, h1, h2] using heq
      dsimp only [v1] at hv_d2
      rw [h1, h2] at hd2_ne_d1 hv_d2
      rw [heq'] at hd2_ne_d1 hv_d2
      cases b1 <;> cases b2
      · exact hd2_ne_d1 rfl
      · exact hloop e1' hv_d2.symm
      · exact hloop e1' hv_d2
      · exact hd2_ne_d1 rfl
    -- Step 2 (`β`): `f3 = R.beta f2` is on edge `e2` at the opposite endpoint `v2 ≠ v1`!
    let f3 := R.beta f2
    let d2' := f3.1
    have hd2'_e : d2'.1 = e2 := by dsimp only [d2', f3]; rw [hf2_eq]; rfl
    have hd2'_b : d2'.2 = !d2.2 := by dsimp only [d2', f3]; rw [hf2_eq]; rfl
    let v2 := R.vert d2'
    have hv2_ne_v1 : v2 ≠ v1 := by
      rw [← hv_d2]
      rcases h2 : d2 with ⟨e2', b2⟩
      have hd2'_eq : d2' = (e2', !b2) := Prod.ext (by simpa [e2, h2] using hd2'_e) (by simpa [h2] using hd2'_b)
      dsimp only [v2]; rw [hd2'_eq]
      cases b2
      · exact (hloop e2').symm
      · exact hloop e2'
    -- Step 3 (`α`): `f4 = R.alpha f3` is on some dart `d3` at `v2` with `d3 ≠ d2'`, hence `e3 ≠ e2` AND `e3 ≠ e1`!
    let f4 := R.alpha f3
    let d3 := f4.1
    let e3 := d3.1
    have hd3_ne : d3 ≠ d2' := by
      change (if f3.2 = true then (R.rot f3.1, false) else (R.rot.symm f3.1, true)).1 ≠ f3.1
      cases hs3 : f3.2
      · simp only [Bool.false_eq_true, ite_false]
        intro h; exact hmin2 f3.1 (R.rot.symm.injective (by rw [Equiv.symm_apply_apply]; exact h.symm))
      · simp only [ite_true]; exact hmin2 f3.1
    have hv_d3 : R.vert d3 = v2 := by
      change R.vert (if f3.2 = true then (R.rot f3.1, false) else (R.rot.symm f3.1, true)).1 = R.vert f3.1
      cases f3.2
      · simp only [Bool.false_eq_true, ite_false]; exact R.rot_symm_vert f3.1
      · simp only [ite_true]; exact R.rot_vert f3.1
    have he3_ne_e2 : e3 ≠ e2 := by
      intro heq
      rcases h2' : d2' with ⟨e2', b2'⟩; rcases h3 : d3 with ⟨e3', b3⟩
      have he2' : e2' = e2 := by simpa [h2'] using hd2'_e
      have he3' : e3' = e2 := by simpa [e3, h3] using heq
      dsimp only [v2] at hv_d3
      rw [h2', h3] at hd3_ne hv_d3
      rw [he2', he3'] at hd3_ne hv_d3
      cases b2' <;> cases b3
      · exact hd3_ne rfl
      · exact hloop e2 hv_d3.symm
      · exact hloop e2 hv_d3
      · exact hd3_ne rfl
    have he3_ne_e1 : e3 ≠ e1 := by
      intro heq
      -- Both `e1` and `e2` have endpoints `{v1, v2}`!
      have hset1 : ({R.vert (e1, false), R.vert (e1, true)} : Finset V) = {v1, v2} := by
        have hv1_in : v1 ∈ ({R.vert (e1, false), R.vert (e1, true)} : Finset V) := by
          rcases d1 with ⟨e1', b1⟩; cases b1 <;> simp [v1, e1]
        have hv2_in : v2 ∈ ({R.vert (e1, false), R.vert (e1, true)} : Finset V) := by
          rw [← hv_d3]
          rcases d3 with ⟨e3', b3⟩; change e3' = e1 at heq; subst heq
          cases b3 <;> simp
        have hsub : ({v1, v2} : Finset V) ⊆ {R.vert (e1, false), R.vert (e1, true)} := by
          intro x hx; rcases mem_insert.mp hx with rfl | h; exact hv1_in; rw [mem_singleton.mp h]; exact hv2_in
        exact (Finset.eq_of_subset_of_card_le hsub (by rw [card_pair (hloop e1), card_pair hv2_ne_v1.symm])).symm
      have hset2 : ({R.vert (e2, false), R.vert (e2, true)} : Finset V) = {v1, v2} := by
        have hv1_in : v1 ∈ ({R.vert (e2, false), R.vert (e2, true)} : Finset V) := by
          rw [← hv_d2]; rcases d2 with ⟨e2', b2⟩; cases b2 <;> simp [e2]
        have hv2_in : v2 ∈ ({R.vert (e2, false), R.vert (e2, true)} : Finset V) := by
          rcases d2' with ⟨e2', b2'⟩; change e2' = e2 at hd2'_e; subst hd2'_e
          cases b2' <;> simp [v2]
        have hsub : ({v1, v2} : Finset V) ⊆ {R.vert (e2, false), R.vert (e2, true)} := by
          intro x hx; rcases mem_insert.mp hx with rfl | h; exact hv1_in; rw [mem_singleton.mp h]; exact hv2_in
        exact (Finset.eq_of_subset_of_card_le hsub (by rw [card_pair (hloop e2), card_pair hv2_ne_v1.symm])).symm
      exact he2_ne_e1 (hpar e1 e2 (hset1.trans hset2.symm)).symm
    -- Now the 6 flags `{f1, R.beta f1, f2, f3, f4, R.beta f4}` are ALL distinct and ALL in the orbit of `f0`!
    let S6 : Finset ((E × Bool) × Bool) := {f1, R.beta f1, f2, R.beta f2, f4, R.beta f4}
    have hS6_sub : S6 ⊆ univ.filter fun f => Quotient.mk (orbitSetoid R.alpha R.beta) f = Quotient.mk _ f0 := by
      intro f hf
      refine mem_filter.mpr ⟨mem_univ _, ?_⟩
      rw [← hf1_eq]
      have h12 : orbitRel R.alpha R.beta f1 f2 := orbitRel_α _ _ _
      have h23 : orbitRel R.alpha R.beta f2 f3 := orbitRel_β _ _ _
      have h34 : orbitRel R.alpha R.beta f3 f4 := orbitRel_α _ _ _
      simp only [S6, mem_insert, mem_singleton] at hf
      rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
      · rfl
      · exact Quotient.sound (Relation.EqvGen.symm _ _ (orbitRel_β _ _ _))
      · exact Quotient.sound (Relation.EqvGen.symm _ _ h12)
      · exact Quotient.sound (Relation.EqvGen.symm _ _ (Relation.EqvGen.trans _ _ _ h12 h23))
      · exact Quotient.sound (Relation.EqvGen.symm _ _ (Relation.EqvGen.trans _ _ _ h12 (Relation.EqvGen.trans _ _ _ h23 h34)))
      · exact Quotient.sound (Relation.EqvGen.symm _ _ (Relation.EqvGen.trans _ _ _ h12
          (Relation.EqvGen.trans _ _ _ h23 (Relation.EqvGen.trans _ _ _ h34 (orbitRel_β _ _ _)))))
    have hS6_card : S6.card = 6 := by
      have hf1_e : f1.1.1 = e1 := rfl
      have hbf1_e : (R.beta f1).1.1 = e1 := rfl
      have hf2_e : f2.1.1 = e2 := by rw [hf2_eq]
      have hbf2_e : (R.beta f2).1.1 = e2 := by rw [hf2_eq]; rfl
      have hf4_e : f4.1.1 = e3 := rfl
      have hbf4_e : (R.beta f4).1.1 = e3 := rfl
      have hne_e : ∀ x y : (E × Bool) × Bool, x.1.1 ≠ y.1.1 → x ≠ y := fun _ _ h heq => h (heq ▸ rfl)
      rw [card_insert_of_notMem, card_insert_of_notMem, card_insert_of_notMem,
        card_insert_of_notMem, card_insert_of_notMem, card_singleton]
      · simp [(R.beta_fpf f4).symm]
      · simp only [mem_insert, mem_singleton, not_or]
        exact ⟨hne_e _ _ (by rw [hbf2_e, hf4_e]; exact he3_ne_e2.symm),
               hne_e _ _ (by rw [hbf2_e, hbf4_e]; exact he3_ne_e2.symm)⟩
      · simp only [mem_insert, mem_singleton, not_or]
        exact ⟨(R.beta_fpf f2).symm,
               hne_e _ _ (by rw [hf2_e, hf4_e]; exact he3_ne_e2.symm),
               hne_e _ _ (by rw [hf2_e, hbf4_e]; exact he3_ne_e2.symm)⟩
      · simp only [mem_insert, mem_singleton, not_or]
        exact ⟨hne_e _ _ (by rw [hbf1_e, hf2_e]; exact he2_ne_e1.symm),
               hne_e _ _ (by rw [hbf1_e, hbf2_e]; exact he2_ne_e1.symm),
               hne_e _ _ (by rw [hbf1_e, hf4_e]; exact he3_ne_e1.symm),
               hne_e _ _ (by rw [hbf1_e, hbf4_e]; exact he3_ne_e1.symm)⟩
      · simp only [mem_insert, mem_singleton, not_or]
        exact ⟨(R.beta_fpf f1).symm,
               hne_e _ _ (by rw [hf1_e, hf2_e]; exact he2_ne_e1.symm),
               hne_e _ _ (by rw [hf1_e, hbf2_e]; exact he2_ne_e1.symm),
               hne_e _ _ (by rw [hf1_e, hf4_e]; exact he3_ne_e1.symm),
               hne_e _ _ (by rw [hf1_e, hbf4_e]; exact he3_ne_e1.symm)⟩
    exact hS6_card ▸ card_le_card hS6_sub
  -- Sum fiber sizes over all orbits `q`: `6 * numOrbits ≤ 4 * |E|`!
  have hsum_card : ∑ q : Quotient (orbitSetoid R.alpha R.beta),
      (univ.filter fun f : (E × Bool) × Bool => Quotient.mk (orbitSetoid R.alpha R.beta) f = q).card =
      4 * Fintype.card E := by
    rw [← card_biUnion]
    · have hunion : (univ : Finset (Quotient (orbitSetoid R.alpha R.beta))).biUnion
          (fun q => univ.filter fun f => Quotient.mk (orbitSetoid R.alpha R.beta) f = q) = univ := by
        ext f; simp
      rw [hunion, card_univ, Fintype.card_prod, Fintype.card_prod, Fintype.card_bool]
      ring
    · intro q₁ _ q₂ _ hne
      change Disjoint _ _; rw [Finset.disjoint_left]
      intro f h1 h2; exact hne ((mem_filter.mp h1).2.symm.trans (mem_filter.mp h2).2)
  have h6le : 6 * numOrbits R.alpha R.beta ≤ 4 * Fintype.card E := by
    calc 6 * numOrbits R.alpha R.beta
        = ∑ _q : Quotient (orbitSetoid R.alpha R.beta), 6 := by
            simp [numOrbits, sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ q : Quotient (orbitSetoid R.alpha R.beta),
            (univ.filter fun f => Quotient.mk (orbitSetoid R.alpha R.beta) f = q).card :=
          sum_le_sum fun q _ => hfiber_ge6 q
      _ = 4 * Fintype.card E := hsum_card
  unfold numFaces
  rw [hnoiso, card_empty, add_zero]
  omega

/-- Every loopless, parallel-edge-free ribbon graph on `5` vertices and `10` edges (`K₅`) has
Euler defect at least `1` (hence `K₅` is nonplanar!). -/
theorem K5_eulerDefect_ge_one (R : RibbonGraph V E)
    (hV : Fintype.card V = 5) (hE : Fintype.card E = 10)
    (hloop : ∀ e : E, R.vert (e, false) ≠ R.vert (e, true))
    (hpar : ∀ e₁ e₂ : E,
      ({R.vert (e₁, false), R.vert (e₁, true)} : Finset V) = {R.vert (e₂, false), R.vert (e₂, true)} → e₁ = e₂) :
    1 ≤ R.eulerDefect := by
  -- Every vertex has at most 4 incident darts (since loopless & parallel-free), and sum of degrees is 20, so every degree is 4!
  let deg (v : V) : ℕ := (univ.filter fun d : E × Bool => R.vert d = v).card
  have hdeg_le4 : ∀ v : V, deg v ≤ 4 := by
    intro v
    have hinj : deg v ≤ (univ.erase v).card := by
      apply card_le_card_of_injOn (fun d : E × Bool => R.vert (d.1, !d.2))
      · intro d hd
        rw [Finset.mem_coe] at hd
        have hdv : R.vert d = v := (mem_filter.mp hd).2
        refine mem_erase.mpr ⟨?_, mem_univ _⟩
        rw [← hdv]; rcases d with ⟨e, b⟩; cases b; exact (hloop e).symm; exact hloop e
      · intro d₁ hd₁ d₂ hd₂ heq
        rw [Finset.mem_coe] at hd₁ hd₂
        have hv1 : R.vert d₁ = v := (mem_filter.mp hd₁).2
        have hv2 : R.vert d₂ = v := (mem_filter.mp hd₂).2
        have hset_eq : ({R.vert (d₁.1, false), R.vert (d₁.1, true)} : Finset V) =
            {R.vert (d₂.1, false), R.vert (d₂.1, true)} := by
          rcases d₁ with ⟨e₁, b₁⟩; rcases d₂ with ⟨e₂, b₂⟩
          cases b₁ <;> cases b₂ <;> simp only [Bool.not_false, Bool.not_true] at hv1 hv2 heq ⊢
          · rw [hv1, hv2, heq]
          · rw [hv1, hv2, heq, pair_comm]
          · rw [hv1, hv2, heq, pair_comm]
          · rw [hv1, hv2, heq]
        have he_eq : d₁.1 = d₂.1 := hpar d₁.1 d₂.1 hset_eq
        rcases d₁ with ⟨e₁, b₁⟩; rcases d₂ with ⟨e₂, b₂⟩
        change e₁ = e₂ at he_eq; subst he_eq
        have hb_eq : b₁ = b₂ := by
          cases b₁ <;> cases b₂
          · rfl
          · exact (hloop e₁ (hv1.trans hv2.symm)).elim
          · exact (hloop e₁ (hv2.trans hv1.symm)).elim
          · rfl
        rw [hb_eq]
    have hcard_er : (univ.erase v).card = 4 := by rw [card_erase_of_mem (mem_univ v), card_univ, hV]
    omega
  have hsum_deg : ∑ v : V, deg v = 20 := by
    have hpart : ∑ v : V, deg v = Fintype.card (E × Bool) := by
      unfold deg
      rw [← card_biUnion]
      · have hunion : (univ : Finset V).biUnion (fun v => univ.filter fun d : E × Bool => R.vert d = v) = univ := by
          ext d; simp
        rw [hunion, card_univ]
      · intro v₁ _ v₂ _ hne
        change Disjoint _ _; rw [Finset.disjoint_left]
        intro d h1 h2; exact hne ((mem_filter.mp h1).2.symm.trans (mem_filter.mp h2).2)
    rw [hpart, Fintype.card_prod, hE, Fintype.card_bool]
  have hdeg_eq4 : ∀ v : V, deg v = 4 := by
    intro v
    by_contra hne
    have hlt : deg v ≤ 3 := by have := hdeg_le4 v; omega
    have hsum_lt : ∑ w : V, deg w ≤ 3 + 4 * 4 := by
      rw [← add_sum_erase univ deg (mem_univ v)]
      have hrest : ∑ w ∈ univ.erase v, deg w ≤ ∑ _w ∈ univ.erase v, 4 := sum_le_sum fun w _ => hdeg_le4 w
      rw [sum_const, card_erase_of_mem (mem_univ v), card_univ, hV, smul_eq_mul] at hrest
      omega
    omega
  have hnoiso : R.isolatedVerts = ∅ := by
    rw [eq_empty_iff_forall_notMem]
    intro v hv
    have hd0 : deg v = 0 := by
      rw [card_eq_zero, filter_eq_empty_iff]
      intro d _; exact (mem_filter.mp hv).2 d
    have := hdeg_eq4 v; omega
  have hmin2 : ∀ d : E × Bool, R.rot d ≠ d := by
    intro d hfix
    have hle1 : deg (R.vert d) ≤ 1 := by
      have hsub : univ.filter (fun d' : E × Bool => R.vert d' = R.vert d) ⊆ {d} := by
        intro d' hd'
        rw [mem_singleton]
        obtain ⟨n, hn⟩ := R.rot_trans d d' (mem_filter.mp hd').2.symm
        have hpow : ∀ k : ℕ, (R.rot ^ k) d = d := fun k => by
          induction k with | zero => simp | succ k ih => rw [pow_succ', Equiv.Perm.mul_apply, ih, hfix]
        rw [hpow n] at hn; exact hn.symm
      exact (card_le_card hsub).trans_eq (card_singleton d)
    have := hdeg_eq4 (R.vert d); omega
  have h3f := R.three_mul_faces_le_two_mul_edges hloop hpar hmin2 hnoiso
  have hc1 : 1 ≤ R.numComps := by
    obtain ⟨v₀⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card V)
    unfold numComps
    exact Fintype.card_pos_iff.mpr ⟨Quotient.mk _ v₀⟩
  unfold eulerDefect
  omega

end RibbonGraph
end ZeroExt
