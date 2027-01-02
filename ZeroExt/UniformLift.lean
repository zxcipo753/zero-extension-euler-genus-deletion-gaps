module
public import ZeroExt.LocalLemma
public import ZeroExt.Ribbon
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section
noncomputable section
namespace ZeroExt
open Finset
open scoped Classical

/-! ### Elementary combinatorial and real inequalities for Lemma 6.1 (`lem:lift`) -/

/-- Standard binomial bound `C(N, k) ≤ (e * N / k)^k` for `1 ≤ k`. -/
theorem choose_le_exp_div_pow (N k : ℕ) (hk : 1 ≤ k) :
    (N.choose k : ℝ) ≤ (Real.exp 1 * (N : ℝ) / (k : ℝ)) ^ k := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · have : Nat.choose 0 k = 0 := Nat.choose_eq_zero_of_lt hk
    simp [this, zero_pow (by omega : k ≠ 0)]
  · have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
    have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
    let x : ℝ := (k : ℝ) / (N : ℝ)
    have hx : 0 < x := div_pos hkpos hNpos
    have hbinom : (N.choose k : ℝ) * x ^ k ≤ (1 + x) ^ N := by
      by_cases hkn : k ≤ N
      · have hsum := add_pow x (1 : ℝ) N
        rw [add_comm] at hsum
        rw [hsum]
        have hmem : k ∈ Finset.range (N + 1) := Finset.mem_range.mpr (by omega)
        have hsingle := Finset.single_le_sum (s := Finset.range (N + 1))
          (f := fun m => x ^ m * (1 : ℝ) ^ (N - m) * (N.choose m : ℝ))
          (fun m _ => by positivity) hmem
        simpa [one_pow, mul_one, mul_comm] using hsingle
      · have : N.choose k = 0 := Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge hkn)
        rw [this, Nat.cast_zero, zero_mul]
        positivity
    have hexp : (1 + x) ^ N ≤ (Real.exp 1) ^ k := by
      calc (1 + x) ^ N
          ≤ (Real.exp x) ^ N := pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp x]) N
        _ = Real.exp ((N : ℝ) * x) := (Real.exp_nat_mul x N).symm
        _ = Real.exp ((k : ℝ) * 1) := by dsimp [x]; field_simp [hNpos.ne']
        _ = (Real.exp 1) ^ k := by rw [mul_one, ← Real.exp_nat_mul, mul_one]
    have hmul : (N.choose k : ℝ) * x ^ k ≤ (Real.exp 1) ^ k := hbinom.trans hexp
    have hxp : 0 < x ^ k := pow_pos hx k
    have heq : (Real.exp 1 * (N : ℝ) / (k : ℝ)) ^ k = (Real.exp 1) ^ k / x ^ k := by
      rw [← div_pow]; congr 1; dsimp [x]; field_simp [hNpos.ne', hkpos.ne']
    rw [heq, le_div_iff₀ hxp]
    exact hmul

/-- Ratio of falling factorials: `(a)_j / (n)_j ≤ (a / n)^j` for `a ≤ n` and `0 < n`. -/
theorem descFactorial_div_le (a n j : ℕ) (han : a ≤ n) (hn : 0 < n) (hjn : j ≤ n) :
    ((a.descFactorial j : ℝ) / (n.descFactorial j : ℝ)) ≤ ((a : ℝ) / (n : ℝ)) ^ j := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Nat.descFactorial_succ, Nat.descFactorial_succ, pow_succ']
    have hrec := ih (by omega)
    have hnr : (0 : ℝ) < ((n - j : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < n - j)
    by_cases hja : j < a
    · have har : ((a - j : ℕ) : ℝ) / ((n - j : ℕ) : ℝ) ≤ (a : ℝ) / (n : ℝ) := by
        have h1 : ((a - j : ℕ) : ℝ) = (a : ℝ) - (j : ℝ) := by exact_mod_cast Nat.cast_sub hja.le
        have h2 : ((n - j : ℕ) : ℝ) = (n : ℝ) - (j : ℝ) := by exact_mod_cast Nat.cast_sub (by omega)
        rw [h1, h2, div_le_div_iff₀ (by linarith [show (j : ℝ) < (n : ℝ) by exact_mod_cast (by omega : j < n)])
          (by exact_mod_cast hn)]
        have hanR : (a : ℝ) ≤ (n : ℝ) := by exact_mod_cast han
        nlinarith
      push_cast
      rw [mul_div_mul_comm]
      exact mul_le_mul har hrec (by positivity) (by positivity)
    · have hz : a - j = 0 := by omega
      rw [hz, zero_mul, Nat.cast_zero, zero_div]
      positivity

/-- Lower bound on falling factorial when `4 * h ≤ n`: `((3/4) n)^h ≤ (n)_h`. -/
theorem descFactorial_ge_pow (n h : ℕ) (h4 : 4 * h ≤ n) :
    ((3 / 4 : ℝ) * (n : ℝ)) ^ h ≤ (n.descFactorial h : ℝ) := by
  induction h with
  | zero => simp
  | succ h ih =>
    rw [pow_succ, Nat.descFactorial_succ, Nat.cast_mul]
    have hrec := ih (by omega)
    have hfac : (3 / 4 : ℝ) * (n : ℝ) ≤ ((n - h : ℕ) : ℝ) := by
      have hsub : ((n - h : ℕ) : ℝ) = (n : ℝ) - (h : ℝ) := by exact_mod_cast Nat.cast_sub (by omega)
      rw [hsub]
      have : 4 * (h : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 4 * h ≤ n)
      linarith
    have hpos : (0 : ℝ) ≤ (3 / 4 : ℝ) * (n : ℝ) := by positivity
    calc ((3 / 4 : ℝ) * (n : ℝ)) ^ h * ((3 / 4 : ℝ) * (n : ℝ))
        ≤ (n.descFactorial h : ℝ) * ((n - h : ℕ) : ℝ) := mul_le_mul hrec hfac hpos (by positivity)
      _ = ((n - h : ℕ) : ℝ) * (n.descFactorial h : ℝ) := mul_comm _ _

/-- `(4/3) * exp(1/1000) ≤ 2`. -/
theorem four_thirds_exp_le_two : (4 / 3 : ℝ) * Real.exp (1 / 1000 : ℝ) ≤ 2 := by
  have h1 : (999 / 1000 : ℝ) ≤ Real.exp (-(1 / 1000 : ℝ)) := by
    have := Real.add_one_le_exp (-(1 / 1000 : ℝ)); linarith
  have h2 : Real.exp (1 / 1000 : ℝ) ≤ 1000 / 999 := by
    rw [← inv_inv (Real.exp (1 / 1000 : ℝ)), ← Real.exp_neg]
    rw [inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
    linarith
  linarith

/-- Rational majorant for the expansion bound:
`exp(2.03) * (100 * exp 1) * 1.03^99 * exp(0.099) ≤ 2^26`. -/
theorem expansion_const_bound :
    Real.exp (203 / 100 : ℝ) * (100 * Real.exp 1) * (103 / 100 : ℝ) ^ 99 *
      Real.exp (99 / 1000 : ℝ) ≤ (2 : ℝ) ^ 26 := by
  have he : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
  have h1 : Real.exp (203 / 100 : ℝ) ≤ 3 ^ 3 := by
    calc Real.exp (203 / 100 : ℝ) ≤ Real.exp 3 := Real.exp_le_exp.mpr (by norm_num)
      _ = (Real.exp 1) ^ 3 := by rw [← Real.exp_nat_mul]; norm_num
      _ ≤ 3 ^ 3 := pow_le_pow_left₀ (Real.exp_pos 1).le he.le 3
  have h2 : Real.exp (99 / 1000 : ℝ) ≤ 3 := by
    calc Real.exp (99 / 1000 : ℝ) ≤ Real.exp 1 := Real.exp_le_exp.mpr (by norm_num)
      _ ≤ 3 := he.le
  have hnum : (3 : ℝ) ^ 3 * (100 * 3) * (103 / 100 : ℝ) ^ 99 * 3 ≤ (2 : ℝ) ^ 26 := by norm_num
  have ha : Real.exp (203 / 100 : ℝ) * (100 * Real.exp 1) ≤ 3 ^ 3 * (100 * 3) :=
    mul_le_mul h1 (by linarith) (by positivity) (by positivity)
  have hb : Real.exp (203 / 100 : ℝ) * (100 * Real.exp 1) * (103 / 100 : ℝ) ^ 99 ≤
      3 ^ 3 * (100 * 3) * (103 / 100 : ℝ) ^ 99 :=
    mul_le_mul_of_nonneg_right ha (by positivity)
  exact (mul_le_mul hb h2 (by positivity) (by positivity)).trans hnum

theorem twenty_mul_le_two_pow (m : ℕ) (hm : 8 ≤ m) : 20 * m ≤ 2 ^ m := by
  induction m with
  | zero => omega
  | succ m ih =>
    by_cases h8 : 8 ≤ m
    · have := ih h8
      rw [pow_succ]; omega
    · have hm8 : m = 7 := by omega
      subst hm8; norm_num

/-- Finite geometric series bound: `∑_{m=1}^{N} (1/2)^m ≤ 1`. -/
theorem geom_half_sum_le_one (N : ℕ) :
    ∑ m ∈ Finset.Icc 1 N, ((1 / 2 : ℝ) ^ m) ≤ 1 := by
  induction N with
  | zero => simp
  | succ N ih =>
    by_cases hN : N = 0
    · subst hN; simp; norm_num
    · have hsub : ∑ m ∈ Finset.Icc 1 (N + 1), ((1 / 2 : ℝ) ^ m) = 1 - (1 / 2 : ℝ) ^ (N + 1) := by
        clear ih hN
        induction N with
        | zero => simp; norm_num
        | succ k ihk =>
          rw [show Finset.Icc 1 (k + 2) = insert (k + 2) (Finset.Icc 1 (k + 1)) by
            ext x; simp only [mem_Icc, mem_insert]; omega]
          rw [sum_insert (by simp)]
          rw [ihk]
          ring
      rw [hsub]
      have : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (N + 1) := by positivity
      linarith

private theorem prod_le_prod_nonneg {ι : Type} (s : Finset ι) (f g : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [prod_insert ha, prod_insert ha]
    have h1 := ih (fun i hi => hf i (mem_insert_of_mem hi)) (fun i hi => hfg i (mem_insert_of_mem hi))
    have h2 : 0 ≤ ∏ i ∈ s, f i := prod_nonneg fun i hi => hf i (mem_insert_of_mem hi)
    have h3 : 0 ≤ g a := (hf a (mem_insert_self a s)).trans (hfg a (mem_insert_self a s))
    exact mul_le_mul (hfg a (mem_insert_self a s)) h1 h2 h3

private theorem sum_union_le_nonneg {α : Type} [DecidableEq α] (s t : Finset α) (f : α → ℝ)
    (hf : ∀ x, 0 ≤ f x) : ∑ x ∈ s ∪ t, f x ≤ ∑ x ∈ s, f x + ∑ x ∈ t, f x := by
  have h := Finset.sum_union_inter (s₁ := s) (s₂ := t) (f := f)
  have hi : 0 ≤ ∑ x ∈ s ∩ t, f x := sum_nonneg fun x _ => hf x
  linarith

private theorem sum_biUnion_le_nonneg {ι α : Type} [DecidableEq α] (s : Finset ι) (t : ι → Finset α)
    (f : α → ℝ) (hf : ∀ x, 0 ≤ f x) :
    ∑ x ∈ s.biUnion t, f x ≤ ∑ i ∈ s, ∑ x ∈ t i, f x := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [biUnion_insert, sum_insert ha]
    exact (sum_union_le_nonneg _ _ f hf).trans (add_le_add le_rfl ih)

private theorem orderIsoOfFin_val_eq {α : Type} [LinearOrder α] {s t : Finset α} {n : ℕ}
    (hs : s.card = n) (ht : t.card = n) (hst : s = t) (k : Fin n) :
    (s.orderIsoOfFin hs k).1 = (t.orderIsoOfFin ht k).1 := by
  subst hst; rfl

/-! ### Base multigraph structure and lift properties -/

/-- A finite loopless multigraph of maximum degree at most `200`, with designated
pairwise edge-disjoint parallel bundles of size `100`. -/
structure BaseGraph (V B : Type) [Fintype V] [Fintype B] where
  src : B → V
  dst : B → V
  loopless : ∀ b, src b ≠ dst b
  deg_le : ∀ v, (univ.filter fun b => src b = v ∨ dst b = v).card ≤ 200
  designated : Finset B → Prop
  des_size : ∀ D, designated D → D.card = 100
  des_parallel : ∀ D, designated D → ∀ b ∈ D, ∀ c ∈ D, src b = src c ∧ dst b = dst c
  des_disjoint : ∀ D₁ D₂, designated D₁ → designated D₂ → D₁ ≠ D₂ → Disjoint D₁ D₂

namespace BaseGraph

variable {V B F : Type} [Fintype V] [Fintype B] [Fintype F]
variable (G : BaseGraph V B)

def first (e : B × F) : V × F := (G.src e.1, e.2)
def last (w : Lift B F) (e : B × F) : V × F := (G.dst e.1, w e.1 e.2)

/-- Fiber cap: at most `|F|^{9/10}` vertices of `U` per fiber. -/
def cap (U : Finset (V × F)) : Prop :=
  ∀ v : V, (U.filter fun x => x.1 = v).card ^ 10 ≤ Fintype.card F ^ 9

def induced (w : Lift B F) (U : Finset (V × F)) : Finset (B × F) :=
  univ.filter fun e => G.first e ∈ U ∧ G.last w e ∈ U

def inner (w : Lift B F) (D : Finset B) (X Y : Finset F) : Finset (B × F) :=
  univ.filter fun e : B × F => e.1 ∈ D ∧ e.2 ∈ X ∧ w e.1 e.2 ∈ Y

def cutSize (w : Lift B F) (D : Finset B) (X Y : Finset F) : ℕ :=
  ∑ b ∈ D, ∑ x : F, if (x ∈ X ↔ w b x ∈ Y) then (0 : ℕ) else 1

theorem incidence (w : Lift B F) (D : Finset B) (X Y : Finset F) :
    2 * (inner w D X Y).card + cutSize w D X Y = D.card * (X.card + Y.card) := by
  have eq : inner w D X Y = (D ×ˢ (univ : Finset F)).filter
      (fun e => e.2 ∈ X ∧ w e.1 e.2 ∈ Y) := by
    ext; simp [inner]
  rw [eq, card_eq_sum_ones, Finset.sum_filter, Finset.sum_product]
  unfold cutSize
  rw [mul_sum, ← sum_add_distrib]
  have each (b : B) : 2 * (∑ x : F, if x ∈ X ∧ w b x ∈ Y then (1 : ℕ) else 0) +
      (∑ x : F, if (x ∈ X ↔ w b x ∈ Y) then (0 : ℕ) else 1) = X.card + Y.card := by
    rw [mul_sum, ← sum_add_distrib]
    have h (x : F) : 2 * (if x ∈ X ∧ w b x ∈ Y then (1 : ℕ) else 0) +
        (if (x ∈ X ↔ w b x ∈ Y) then 0 else 1) =
        (if x ∈ X then 1 else 0) + (if w b x ∈ Y then 1 else 0) := by
      by_cases hx : x ∈ X <;> by_cases hy : w b x ∈ Y <;> simp [hx, hy]
    simp only [h, sum_add_distrib]
    rw [Equiv.sum_comp (w b) (fun y => if y ∈ Y then (1 : ℕ) else 0)]
    simp
  simp only [each, sum_const, smul_eq_mul]

/-- Prescribed lifted edge `((b, x), y)` connects `(G.src b, x)` to `(G.dst b, y)`. -/
abbrev PEdge (B F : Type) := (B × F) × F

def eSrc (p : PEdge B F) : V × F := (G.src p.1.1, p.1.2)
def eDst (p : PEdge B F) : V × F := (G.dst p.1.1, p.2)

def pVerts (g : Finset (PEdge B F)) : Finset (V × F) :=
  g.image G.eSrc ∪ g.image G.eDst

def pattern (s : Finset (B × F)) (w : Lift B F) : Finset (PEdge B F) :=
  s.image fun e => (e, w e.1 e.2)

def IsConsistent (g : Finset (PEdge B F)) : Prop :=
  ∃ w : Lift B F, ∃ s : Finset (B × F), pattern s w = g

omit [Fintype B] [Fintype F] in
theorem pattern_card (s : Finset (B × F)) (w : Lift B F) :
    (pattern s w).card = s.card := by
  apply card_image_of_injective
  intro a b h
  exact (Prod.mk.inj h).1

omit [Fintype B] [Fintype F] in
theorem consistent_event {g : Finset (PEdge B F)} (hg : IsConsistent g) :
    ∃ A : ListEvent B F, pattern A.rows A.target = g := by
  obtain ⟨w, s, h⟩ := hg
  exact ⟨⟨s, w⟩, h⟩

omit [Fintype B] [Fintype F] in
theorem holds_iff_of_pattern {A : ListEvent B F} {g : Finset (PEdge B F)}
    (hpat : pattern A.rows A.target = g) (w : Lift B F) :
    A.holds w ↔ ∀ p ∈ g, w p.1.1 p.1.2 = p.2 := by
  constructor
  · intro hw p hp
    rw [← hpat] at hp
    obtain ⟨e, he, rfl⟩ := mem_image.mp hp
    exact hw e he
  · intro hw e he
    have hp : (e, A.target e.1 e.2) ∈ g := hpat ▸ mem_image_of_mem _ he
    exact hw _ hp

omit [Fintype B] [Fintype F] in
theorem rowCount_eq_of_pattern {A : ListEvent B F} {g : Finset (PEdge B F)}
    (hpat : pattern A.rows A.target = g) (b : B) :
    ListEvent.rowCount A.rows b = (g.filter fun p => p.1.1 = b).card := by
  unfold ListEvent.rowCount
  rw [← hpat]
  apply Finset.card_bij (fun e _ => (e, A.target e.1 e.2))
  · intro e he
    rcases mem_filter.mp he with ⟨her, rfl⟩
    exact mem_filter.mpr ⟨mem_image_of_mem _ her, rfl⟩
  · intro a _ b' _ h; exact (Prod.mk.inj h).1
  · intro p hp
    rcases mem_filter.mp hp with ⟨hpg, hpb⟩
    obtain ⟨e, he, rfl⟩ := mem_image.mp hpg
    exact ⟨e, mem_filter.mpr ⟨he, hpb⟩, rfl⟩

/-- Exact probability of any consistent pattern `g`. -/
def patProb (g : Finset (PEdge B F)) : ℝ :=
  (∏ b : B, (Nat.descFactorial (Fintype.card F) (g.filter fun p => p.1.1 = b).card : ℝ))⁻¹

theorem event_prob_eq_patProb {A : ListEvent B F} {g : Finset (PEdge B F)}
    (hpat : pattern A.rows A.target = g) : A.prob = patProb g := by
  rw [A.prob_eq_prod_descFactorial, patProb]
  congr 1; apply prod_congr rfl; intro b _
  rw [rowCount_eq_of_pattern hpat b]

theorem event_weight_eq {A : ListEvent B F} {g : Finset (PEdge B F)}
    (hpat : pattern A.rows A.target = g) :
    A.weight = patProb g * Real.exp ((g.card : ℝ) / 1000) := by
  unfold ListEvent.weight
  rw [event_prob_eq_patProb hpat, ← hpat, pattern_card]

/-! ### Graph connectivity on `U`, spanning trees, and balanced DFS words -/

/-- Simple graph on `V × F` induced by a finite set of prescribed lifted edges `T`. -/
def edgeGraph (T : Finset (PEdge B F)) : SimpleGraph (V × F) where
  Adj x y := x ≠ y ∧ ∃ p ∈ T, (G.eSrc p = x ∧ G.eDst p = y) ∨ (G.eSrc p = y ∧ G.eDst p = x)
  symm := ⟨fun _ _ ⟨hne, p, hp, h⟩ => ⟨hne.symm, p, hp, h.symm⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ => hne rfl⟩

/-- Number of connected components of `edgeGraph S` on `U`. -/
def compSetoid (U : Finset (V × F)) (S : Finset (PEdge B F)) : Setoid { u : V × F // u ∈ U } where
  r x y := (G.edgeGraph S).Reachable x.1 y.1
  iseqv := ⟨fun _ => SimpleGraph.Reachable.refl _, fun h => h.symm, fun h1 h2 => h1.trans h2⟩

def numCompsOn (U : Finset (V × F)) (S : Finset (PEdge B F)) : ℕ :=
  Fintype.card (Quotient (G.compSetoid U S))

omit [Fintype F] in
theorem numCompsOn_empty (U : Finset (V × F)) : G.numCompsOn U ∅ = U.card := by
  unfold numCompsOn
  have hcardU : Fintype.card { u : V × F // u ∈ U } = U.card := Fintype.card_coe U
  rw [← hcardU]
  have hwalk_eq : ∀ {a b : V × F}, (G.edgeGraph ∅).Walk a b → a = b := fun w => by
    cases w with
    | nil => rfl
    | cons hadj _ => rcases hadj.2 with ⟨_, hp, _⟩; simp at hp
  apply Fintype.card_congr
  refine
    { toFun := Quotient.lift id fun x y hxy => by
        obtain ⟨w⟩ := hxy
        exact Subtype.ext (hwalk_eq w)
      invFun := fun x => Quotient.mk _ x
      left_inv := fun q => Quotient.inductionOn q fun _ => rfl
      right_inv := fun _ => rfl }

omit [Fintype F] in
/-- Adding one edge inside `U` decreases `numCompsOn` by 1 if endpoints are disconnected, else 0. -/
theorem numCompsOn_insert (U : Finset (V × F)) (S : Finset (PEdge B F)) (p : PEdge B F)
    (hSin : ∀ q ∈ S, G.eSrc q ∈ U ∧ G.eDst q ∈ U) (hp : G.eSrc p ∈ U ∧ G.eDst p ∈ U) :
    G.numCompsOn U (insert p S) + (if (G.edgeGraph S).Reachable (G.eSrc p) (G.eDst p) then 0 else 1) =
    G.numCompsOn U S := by
  let R0 (x y : { u : V × F // u ∈ U }) : Prop := (G.edgeGraph S).Reachable x.1 y.1
  have hR0 : Equivalence R0 := (G.compSetoid U S).iseqv
  let R1 : { u : V × F // u ∈ U } → { u : V × F // u ∈ U } → Prop :=
    Relation.EqvGen fun a b => R0 a b ∨ (a = ⟨G.eSrc p, hp.1⟩ ∧ b = ⟨G.eDst p, hp.2⟩)
  have hadd := card_quotient_add_rel R0 hR0 ⟨G.eSrc p, hp.1⟩ ⟨G.eDst p, hp.2⟩
  have hiff : ∀ x y : { u : V × F // u ∈ U }, (G.edgeGraph (insert p S)).Reachable x.1 y.1 ↔ R1 x y := by
    intro x y
    constructor
    · rintro ⟨w⟩
      have hwalk : ∀ {a b : V × F} (w : (G.edgeGraph (insert p S)).Walk a b)
          (ha : a ∈ U) (hb : b ∈ U), R1 ⟨a, ha⟩ ⟨b, hb⟩ := by
        intro a b w
        induction w with
        | nil => intro ha hb; exact Relation.EqvGen.refl _
        | @cons a b c hab _ ihw =>
          intro ha hc
          have hb : b ∈ U := by
            rcases hab.2 with ⟨q, hq, ⟨_, rfl⟩ | ⟨rfl, _⟩⟩
            · rcases mem_insert.mp hq with rfl | hqS; exact hp.2; exact (hSin q hqS).2
            · rcases mem_insert.mp hq with rfl | hqS; exact hp.1; exact (hSin q hqS).1
          have h1 : R1 ⟨a, ha⟩ ⟨b, hb⟩ := by
            rcases hab.2 with ⟨q, hq, hqab⟩
            rcases mem_insert.mp hq with rfl | hqS
            · rcases hqab with ⟨h1, h2⟩ | ⟨h1, h2⟩
              · have ea : (⟨a, ha⟩ : { u // u ∈ U }) = ⟨G.eSrc q, hp.1⟩ := Subtype.ext h1.symm
                have eb : (⟨b, hb⟩ : { u // u ∈ U }) = ⟨G.eDst q, hp.2⟩ := Subtype.ext h2.symm
                rw [ea, eb]; exact Relation.EqvGen.rel _ _ (Or.inr ⟨rfl, rfl⟩)
              · have ea : (⟨a, ha⟩ : { u // u ∈ U }) = ⟨G.eDst q, hp.2⟩ := Subtype.ext h2.symm
                have eb : (⟨b, hb⟩ : { u // u ∈ U }) = ⟨G.eSrc q, hp.1⟩ := Subtype.ext h1.symm
                rw [ea, eb]; exact Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ (Or.inr ⟨rfl, rfl⟩))
            · exact Relation.EqvGen.rel _ _
                (Or.inl (SimpleGraph.Adj.reachable (G := G.edgeGraph S) ⟨hab.1, q, hqS, hqab⟩))
          exact Relation.EqvGen.trans _ _ _ h1 (ihw hb hc)
      exact hwalk w x.2 y.2
    · intro h
      induction h with
      | rel a b hab =>
        rcases hab with h0 | ⟨rfl, rfl⟩
        · obtain ⟨w⟩ := h0
          have hle : G.edgeGraph S ≤ G.edgeGraph (insert p S) :=
            fun _ _ ⟨hne, q, hq, hq'⟩ => ⟨hne, q, mem_insert_of_mem hq, hq'⟩
          exact ⟨w.mapLe hle⟩
        · have hne : G.eSrc p ≠ G.eDst p := fun e => G.loopless p.1.1 (congrArg Prod.fst e)
          exact SimpleGraph.Adj.reachable (G := G.edgeGraph (insert p S)) ⟨hne, p, mem_insert_self p S, Or.inl ⟨rfl, rfl⟩⟩
      | refl _ => exact SimpleGraph.Reachable.refl _
      | symm _ _ _ ih => exact ih.symm
      | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2
  have hcard_eq : G.numCompsOn U (insert p S) =
      Fintype.card (Quotient (Setoid.mk R1 (Relation.EqvGen.is_equivalence _))) := by
    unfold numCompsOn; apply Fintype.card_congr
    exact
      { toFun := Quotient.lift (fun x => Quotient.mk _ x) fun x y h => Quotient.sound ((hiff x y).mp h)
        invFun := Quotient.lift (fun x => Quotient.mk _ x) fun x y h => Quotient.sound ((hiff x y).mpr h)
        left_inv := fun q => Quotient.inductionOn q fun _ => rfl
        right_inv := fun q => Quotient.inductionOn q fun _ => rfl }
  rw [hcard_eq]
  exact hadd

omit [Fintype F] in
theorem numCompsOn_add_card_ge (U : Finset (V × F)) (S : Finset (PEdge B F))
    (hSin : ∀ q ∈ S, G.eSrc q ∈ U ∧ G.eDst q ∈ U) :
    U.card ≤ G.numCompsOn U S + S.card := by
  induction S using Finset.induction_on with
  | empty => rw [G.numCompsOn_empty, card_empty, add_zero]
  | @insert p S hpS ih =>
    have hrec := ih fun q hq => hSin q (mem_insert_of_mem hq)
    have hstep := G.numCompsOn_insert U S p (fun q hq => hSin q (mem_insert_of_mem hq))
      (hSin p (mem_insert_self p S))
    rw [card_insert_of_notMem hpS]
    split_ifs at hstep <;> omega

omit [Fintype F] in
theorem numCompsOn_eq_one_of_conn (U : Finset (V × F)) (S : Finset (PEdge B F))
    (hU : U.Nonempty) (hconn : ∀ x ∈ U, ∀ y ∈ U, (G.edgeGraph S).Reachable x y) :
    G.numCompsOn U S = 1 := by
  obtain ⟨v₀, hv₀⟩ := hU
  unfold numCompsOn
  have : Unique (Quotient (G.compSetoid U S)) :=
    { default := Quotient.mk _ ⟨v₀, hv₀⟩
      uniq := fun q => Quotient.inductionOn q fun x => Quotient.sound (hconn x.1 x.2 v₀ hv₀) }
  exact Fintype.card_unique

/-- Fixed enumeration of incident base edges at each base vertex `v` into `Fin 200`. -/
def incEdge (v : V) (idx : Fin 200) : Option B :=
  let S := univ.filter fun b : B => G.src b = v ∨ G.dst b = v
  let e : Fin S.card ≃ S := S.equivFin.symm
  if h : idx.1 < S.card then some (e ⟨idx.1, h⟩).1 else none

theorem exists_incEdge (v : V) (b : B) (hb : G.src b = v ∨ G.dst b = v) :
    ∃ idx : Fin 200, G.incEdge v idx = some b := by
  let S := univ.filter fun b' : B => G.src b' = v ∨ G.dst b' = v
  have hbS : b ∈ S := mem_filter.mpr ⟨mem_univ _, hb⟩
  let e : Fin S.card ≃ S := S.equivFin.symm
  let k : Fin S.card := e.symm ⟨b, hbS⟩
  have hcard : S.card ≤ 200 := G.deg_le v
  refine ⟨⟨k.1, lt_of_lt_of_le k.isLt hcard⟩, ?_⟩
  unfold incEdge
  change (if h : k.1 < S.card then some (e ⟨k.1, h⟩).1 else none) = some b
  simp only [k.isLt, dite_true]
  have hk : (⟨k.1, k.isLt⟩ : Fin S.card) = k := Fin.eta k k.isLt
  rw [hk]; simp [k]

/-- Replay a DFS step word starting from a stack `cur :: rest` collecting lifted edges. -/
def replayDFSAux : List (V × F) → List (Option (Fin 200 × F)) →
    Option (List (V × F) × Finset (PEdge B F))
  | stack, [] => some (stack, ∅)
  | [], _ :: _ => none
  | _cur :: rest, none :: tl => replayDFSAux rest tl
  | cur :: rest, some (idx, y) :: tl =>
    match G.incEdge cur.1 idx with
    | none => none
    | some b =>
      if G.src b = cur.1 then
        let nxt : V × F := (G.dst b, y)
        let e : PEdge B F := ((b, cur.2), y)
        match replayDFSAux (nxt :: cur :: rest) tl with
        | none => none
        | some (st', acc) => some (st', insert e acc)
      else if G.dst b = cur.1 then
        let nxt : V × F := (G.src b, y)
        let e : PEdge B F := ((b, y), cur.2)
        match replayDFSAux (nxt :: cur :: rest) tl with
        | none => none
        | some (st', acc) => some (st', insert e acc)
      else none

omit [Fintype F] in
theorem replayDFSAux_append (st₁ st₂ st₃ : List (V × F))
    (w₁ w₂ : List (Option (Fin 200 × F))) (acc₁ acc₂ : Finset (PEdge B F))
    (h₁ : G.replayDFSAux st₁ w₁ = some (st₂, acc₁))
    (h₂ : G.replayDFSAux st₂ w₂ = some (st₃, acc₂)) :
    G.replayDFSAux st₁ (w₁ ++ w₂) = some (st₃, acc₁ ∪ acc₂) := by
  induction w₁ generalizing st₁ acc₁ with
  | nil => cases h₁; simpa [replayDFSAux] using h₂
  | cons hd tl ih =>
    cases st₁ with
    | nil => simp [replayDFSAux] at h₁
    | cons cur rest =>
      cases hd with
      | none =>
        simp only [List.cons_append, replayDFSAux] at h₁ ⊢
        exact ih rest acc₁ h₁
      | some p =>
        rcases p with ⟨idx, y⟩
        simp only [List.cons_append, replayDFSAux] at h₁ ⊢
        cases hinc : G.incEdge cur.1 idx with
        | none => simp [hinc] at h₁
        | some b =>
          simp only [hinc] at h₁ ⊢
          by_cases hs : G.src b = cur.1
          · simp only [hs, ite_true] at h₁ ⊢
            cases hrec : G.replayDFSAux ((G.dst b, y) :: cur :: rest) tl with
            | none => simp [hrec] at h₁
            | some pair =>
              simp only [hrec, Option.some.injEq, Prod.mk.injEq] at h₁
              rcases h₁ with ⟨rfl, rfl⟩
              rw [ih ((G.dst b, y) :: cur :: rest) pair.2 hrec]
              simp [insert_union]
          · simp only [hs, ite_false] at h₁ ⊢
            by_cases hd' : G.dst b = cur.1
            · simp only [hd', ite_true] at h₁ ⊢
              cases hrec : G.replayDFSAux ((G.src b, y) :: cur :: rest) tl with
              | none => simp [hrec] at h₁
              | some pair =>
                simp only [hrec, Option.some.injEq, Prod.mk.injEq] at h₁
                rcases h₁ with ⟨rfl, rfl⟩
                rw [ih ((G.src b, y) :: cur :: rest) pair.2 hrec]
                simp [insert_union]
            · simp [hd'] at h₁

def IsBalancedWord (m : ℕ) (w : List (Option (Fin 200 × F))) : Prop :=
  w.length = 2 * m ∧ (w.filter Option.isSome).length = m

def HasDFSWord (v₀ : V × F) (m : ℕ) (T : Finset (PEdge B F)) : Prop :=
  ∃ w : List (Option (Fin 200 × F)), IsBalancedWord m w ∧
    ∀ rest : List (V × F), G.replayDFSAux (v₀ :: rest) w = some (v₀ :: rest, T)

omit [Fintype F] in
/-- Strong induction: every spanning tree `(U, T)` (`T.card + 1 = U.card`, connected on `U`)
has a balanced DFS word rooted at any `v₀ ∈ U`! -/
theorem tree_has_dfs_word :
    ∀ (n : ℕ) (U : Finset (V × F)) (T : Finset (PEdge B F)),
      U.card = n →
      (∀ p ∈ T, G.eSrc p ∈ U ∧ G.eDst p ∈ U) →
      (∀ x ∈ U, ∀ y ∈ U, (G.edgeGraph T).Reachable x y) →
      T.card + 1 = U.card →
      ∀ v₀ ∈ U, G.HasDFSWord v₀ (U.card - 1) T := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro U T hUn hTin hTconn hTcard v₀ hv₀
    by_cases h1 : U.card ≤ 1
    · have hTe : T = ∅ := card_eq_zero.mp (by omega)
      subst hTe
      refine ⟨[], ⟨by simp; omega, by simp; omega⟩, fun rest => rfl⟩
    · obtain ⟨y, hyU, hyv0⟩ := Finset.exists_mem_ne (show 1 < U.card by omega) v₀
      obtain ⟨w⟩ := hTconn v₀ hv₀ y hyU
      have hex_inc : ∃ e ∈ T, ∃ v₁ ∈ U, (G.eSrc e = v₀ ∧ G.eDst e = v₁) ∨ (G.eSrc e = v₁ ∧ G.eDst e = v₀) := by
        cases w with
        | nil => exact (hyv0 rfl).elim
        | @cons _ b _ hadj _ =>
          rcases hadj.2 with ⟨e, heT, h⟩
          refine ⟨e, heT, b, ?_, h⟩
          rcases h with ⟨_, rfl⟩ | ⟨rfl, _⟩
          · exact (hTin e heT).2
          · exact (hTin e heT).1
      obtain ⟨e, heT, v₁, hv₁U, hev⟩ := hex_inc
      let T' := T.erase e
      have hT'in : ∀ q ∈ T', G.eSrc q ∈ U ∧ G.eDst q ∈ U := fun q hq => hTin q (mem_of_mem_erase hq)
      have hT'card : T'.card = U.card - 2 := by rw [card_erase_of_mem heT]; omega
      -- Every vertex in `U` reaches `v₀` or `v₁` in `T'`
      have hwalk_inv : ∀ {a b : V × F}, (G.edgeGraph T).Walk a b →
          ((G.edgeGraph T').Reachable v₀ a ∨ (G.edgeGraph T').Reachable v₁ a) →
          ((G.edgeGraph T').Reachable v₀ b ∨ (G.edgeGraph T').Reachable v₁ b) := by
        intro a b wl
        induction wl with
        | nil => exact id
        | @cons a b c hab _ ihw =>
          intro ha
          apply ihw
          rcases hab.2 with ⟨q, hqT, hqab⟩
          by_cases hqe : q = e
          · subst hqe
            rcases hev with ⟨hs, hd⟩ | ⟨hs, hd⟩ <;> rcases hqab with ⟨_, rfl⟩ | ⟨rfl, _⟩
            · exact Or.inr (hd ▸ SimpleGraph.Reachable.refl _)
            · exact Or.inl (hs ▸ SimpleGraph.Reachable.refl _)
            · exact Or.inl (hd ▸ SimpleGraph.Reachable.refl _)
            · exact Or.inr (hs ▸ SimpleGraph.Reachable.refl _)
          · have hstep : (G.edgeGraph T').Reachable a b :=
              SimpleGraph.Adj.reachable ⟨hab.1, q, mem_erase.mpr ⟨hqe, hqT⟩, hqab⟩
            exact ha.imp (fun h => h.trans hstep) (fun h => h.trans hstep)
      have hreach01 : ∀ u ∈ U, (G.edgeGraph T').Reachable v₀ u ∨ (G.edgeGraph T').Reachable v₁ u := by
        intro u hu
        obtain ⟨wu⟩ := hTconn v₀ hv₀ u hu
        exact hwalk_inv wu (Or.inl (SimpleGraph.Reachable.refl _))
      -- `v₁` cannot reach `v₀` in `T'`, else `T'` would connect all of `U`, violating `numCompsOn + card ≥ U.card`
      have hnot01 : ¬ (G.edgeGraph T').Reachable v₀ v₁ := by
        intro h01
        have hconn' : ∀ x ∈ U, ∀ y ∈ U, (G.edgeGraph T').Reachable x y := by
          have hall : ∀ u ∈ U, (G.edgeGraph T').Reachable v₀ u := fun u hu =>
            (hreach01 u hu).elim id fun h => h01.trans h
          intro x hx y hy; exact (hall x hx).symm.trans (hall y hy)
        have h1c := G.numCompsOn_eq_one_of_conn U T' ⟨v₀, hv₀⟩ hconn'
        have hge := G.numCompsOn_add_card_ge U T' hT'in
        omega
      let U₀ := U.filter fun u => (G.edgeGraph T').Reachable v₀ u
      let U₁ := U.filter fun u => ¬ (G.edgeGraph T').Reachable v₀ u
      have hv₀U₀ : v₀ ∈ U₀ := mem_filter.mpr ⟨hv₀, SimpleGraph.Reachable.refl _⟩
      have hv₁U₁ : v₁ ∈ U₁ := mem_filter.mpr ⟨hv₁U, hnot01⟩
      have hU_disj : Disjoint U₀ U₁ := disjoint_left.mpr fun _ h0 h1 => (mem_filter.mp h1).2 (mem_filter.mp h0).2
      have hU_union : U₀ ∪ U₁ = U := by
        ext u; simp only [U₀, U₁, mem_union, mem_filter]; tauto
      have hU_card : U₀.card + U₁.card = U.card := by rw [← card_union_of_disjoint hU_disj, hU_union]
      have hU₀_lt : U₀.card < n := by
        have : 1 ≤ U₁.card := card_pos.mpr ⟨v₁, hv₁U₁⟩; omega
      have hU₁_lt : U₁.card < n := by
        have : 1 ≤ U₀.card := card_pos.mpr ⟨v₀, hv₀U₀⟩; omega
      let T₀ := T'.filter fun q => G.eSrc q ∈ U₀
      let T₁ := T'.filter fun q => G.eSrc q ∈ U₁
      have hT'_same : ∀ q ∈ T', (G.eSrc q ∈ U₀ ↔ G.eDst q ∈ U₀) ∧ (G.eSrc q ∈ U₁ ↔ G.eDst q ∈ U₁) := by
        intro q hq
        have hqU := hT'in q hq
        have hne : G.eSrc q ≠ G.eDst q := fun h => G.loopless q.1.1 (congrArg Prod.fst h)
        have hadj : (G.edgeGraph T').Reachable (G.eSrc q) (G.eDst q) :=
          SimpleGraph.Adj.reachable ⟨hne, q, hq, Or.inl ⟨rfl, rfl⟩⟩
        constructor
        · simp only [U₀, mem_filter, hqU.1, hqU.2, true_and]
          exact ⟨fun h => h.trans hadj, fun h => h.trans hadj.symm⟩
        · simp only [U₁, mem_filter, hqU.1, hqU.2, true_and]
          exact ⟨fun h h2 => h (h2.trans hadj.symm), fun h h2 => h (h2.trans hadj)⟩
      have hT_disj : Disjoint T₀ T₁ := disjoint_left.mpr fun q h0 h1 =>
        disjoint_left.mp hU_disj (mem_filter.mp h0).2 (mem_filter.mp h1).2
      have hT_union : T₀ ∪ T₁ = T' := by
        ext q; simp only [T₀, T₁, mem_union, mem_filter]
        constructor
        · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
        · intro hq
          have hm : G.eSrc q ∈ U₀ ∪ U₁ := hU_union.symm ▸ (hT'in q hq).1
          rcases mem_union.mp hm with h0 | h1
          · exact Or.inl ⟨hq, h0⟩
          · exact Or.inr ⟨hq, h1⟩
      have hT_card_sum : T₀.card + T₁.card = T'.card := by rw [← card_union_of_disjoint hT_disj, hT_union]
      have hT₀_in : ∀ q ∈ T₀, G.eSrc q ∈ U₀ ∧ G.eDst q ∈ U₀ := fun q hq => by
        rcases mem_filter.mp hq with ⟨hq', h0⟩
        exact ⟨h0, (hT'_same q hq').1.mp h0⟩
      have hT₁_in : ∀ q ∈ T₁, G.eSrc q ∈ U₁ ∧ G.eDst q ∈ U₁ := fun q hq => by
        rcases mem_filter.mp hq with ⟨hq', h1⟩
        exact ⟨h1, (hT'_same q hq').2.mp h1⟩
      -- Walks in `T'` starting in `U₀` use only `T₀`; walks starting in `U₁` use only `T₁`!
      have hT₀_conn : ∀ x ∈ U₀, ∀ y ∈ U₀, (G.edgeGraph T₀).Reachable x y := by
        have hlift : ∀ {a b : V × F}, (G.edgeGraph T').Walk a b → a ∈ U₀ → (G.edgeGraph T₀).Reachable a b := by
          intro a b wl
          induction wl with
          | nil => intro _; exact SimpleGraph.Reachable.refl _
          | @cons a b c hab _ ihw =>
            intro ha
            rcases hab.2 with ⟨q, hq', hqab⟩
            have hq0 : q ∈ T₀ := mem_filter.mpr ⟨hq', by
              rcases hqab with ⟨rfl, _⟩ | ⟨_, rfl⟩
              · exact ha
              · exact (hT'_same q hq').1.mpr ha⟩
            have hb : b ∈ U₀ := by
              rcases hqab with ⟨_, rfl⟩ | ⟨rfl, _⟩
              · exact (hT₀_in q hq0).2
              · exact (hT₀_in q hq0).1
            exact (SimpleGraph.Adj.reachable (G := G.edgeGraph T₀) ⟨hab.1, q, hq0, hqab⟩).trans (ihw hb)
        intro x hx y hy
        obtain ⟨wx⟩ := (mem_filter.mp hx).2
        obtain ⟨wy⟩ := (mem_filter.mp hy).2
        exact (hlift wx hv₀U₀).symm.trans (hlift wy hv₀U₀)
      have hT₁_conn : ∀ x ∈ U₁, ∀ y ∈ U₁, (G.edgeGraph T₁).Reachable x y := by
        have hlift : ∀ {a b : V × F}, (G.edgeGraph T').Walk a b → a ∈ U₁ → (G.edgeGraph T₁).Reachable a b := by
          intro a b wl
          induction wl with
          | nil => intro _; exact SimpleGraph.Reachable.refl _
          | @cons a b c hab _ ihw =>
            intro ha
            rcases hab.2 with ⟨q, hq', hqab⟩
            have hq1 : q ∈ T₁ := mem_filter.mpr ⟨hq', by
              rcases hqab with ⟨rfl, _⟩ | ⟨_, rfl⟩
              · exact ha
              · exact (hT'_same q hq').2.mpr ha⟩
            have hb : b ∈ U₁ := by
              rcases hqab with ⟨_, rfl⟩ | ⟨rfl, _⟩
              · exact (hT₁_in q hq1).2
              · exact (hT₁_in q hq1).1
            exact (SimpleGraph.Adj.reachable (G := G.edgeGraph T₁) ⟨hab.1, q, hq1, hqab⟩).trans (ihw hb)
        intro x hx y hy
        have hx1 : (G.edgeGraph T').Reachable v₁ x :=
          (hreach01 x (mem_filter.mp hx).1).resolve_left (mem_filter.mp hx).2
        have hy1 : (G.edgeGraph T').Reachable v₁ y :=
          (hreach01 y (mem_filter.mp hy).1).resolve_left (mem_filter.mp hy).2
        obtain ⟨wx⟩ := hx1
        obtain ⟨wy⟩ := hy1
        exact (hlift wx hv₁U₁).symm.trans (hlift wy hv₁U₁)
      have hc0 := G.numCompsOn_eq_one_of_conn U₀ T₀ ⟨v₀, hv₀U₀⟩ hT₀_conn
      have hc1 := G.numCompsOn_eq_one_of_conn U₁ T₁ ⟨v₁, hv₁U₁⟩ hT₁_conn
      have hg0 := G.numCompsOn_add_card_ge U₀ T₀ hT₀_in
      have hg1 := G.numCompsOn_add_card_ge U₁ T₁ hT₁_in
      have hT₀_card : T₀.card + 1 = U₀.card := by omega
      have hT₁_card : T₁.card + 1 = U₁.card := by omega
      obtain ⟨w₀, hw₀_bal, hw₀_rep⟩ := ih U₀.card hU₀_lt U₀ T₀ rfl hT₀_in hT₀_conn hT₀_card v₀ hv₀U₀
      obtain ⟨w₁, hw₁_bal, hw₁_rep⟩ := ih U₁.card hU₁_lt U₁ T₁ rfl hT₁_in hT₁_conn hT₁_card v₁ hv₁U₁
      -- Pick `idx : Fin 200` for base edge `e.1.1` at `v₀.1`
      have hinc_cond : G.src e.1.1 = v₀.1 ∨ G.dst e.1.1 = v₀.1 := by
        rcases hev with ⟨hs, _⟩ | ⟨_, hd⟩
        · exact Or.inl (congrArg Prod.fst hs)
        · exact Or.inr (congrArg Prod.fst hd)
      obtain ⟨idx, hidx⟩ := G.exists_incEdge v₀.1 e.1.1 hinc_cond
      let word : List (Option (Fin 200 × F)) := [some (idx, v₁.2)] ++ w₁ ++ [none] ++ w₀
      refine ⟨word, ?_, ?_⟩
      · refine ⟨?_, ?_⟩
        · simp only [word, List.length_append, List.length_singleton, hw₀_bal.1, hw₁_bal.1]; omega
        · simp only [word, List.filter_append, List.filter_cons, List.filter_nil, Option.isSome_some,
            Option.isSome_none, Bool.false_eq_true, ite_true, ite_false, List.length_append,
            List.length_singleton, List.length_nil, hw₀_bal.2, hw₁_bal.2]
          omega
      · intro rest
        have hstep1 : G.replayDFSAux (v₀ :: rest) ([some (idx, v₁.2)] ++ (w₁ ++ (none :: w₀))) =
            some (v₀ :: rest, insert e (T₁ ∪ T₀)) := by
          have htail : G.replayDFSAux (v₁ :: v₀ :: rest) (w₁ ++ (none :: w₀)) =
              some (v₀ :: rest, T₁ ∪ T₀) := by
            have hpop : G.replayDFSAux (v₁ :: v₀ :: rest) (none :: w₀) = some (v₀ :: rest, T₀) := by
              simpa [replayDFSAux] using hw₀_rep rest
            exact G.replayDFSAux_append _ _ _ _ _ _ _ (hw₁_rep (v₀ :: rest)) hpop
          simp only [List.singleton_append, replayDFSAux, hidx]
          rcases hev with ⟨hs, hd⟩ | ⟨hs, hd⟩
          · have hsrc : G.src e.1.1 = v₀.1 := congrArg Prod.fst hs
            have hnxt : (G.dst e.1.1, v₁.2) = v₁ :=
              Prod.ext (by simpa [eDst] using congrArg Prod.fst hd) rfl
            have he_eq : ((e.1.1, v₀.2), v₁.2) = e := by
              rcases e with ⟨⟨b, x⟩, y⟩
              exact Prod.ext (Prod.ext rfl (congrArg Prod.snd hs).symm) (congrArg Prod.snd hd).symm
            simp only [hsrc, ite_true, hnxt, he_eq, htail]
          · have hdst : G.dst e.1.1 = v₀.1 := congrArg Prod.fst hd
            have hnsrc : G.src e.1.1 ≠ v₀.1 := fun h => G.loopless e.1.1 (h.trans hdst.symm)
            have hnxt : (G.src e.1.1, v₁.2) = v₁ :=
              Prod.ext (by simpa [eSrc] using congrArg Prod.fst hs) rfl
            have he_eq : ((e.1.1, v₁.2), v₀.2) = e := by
              rcases e with ⟨⟨b, x⟩, y⟩
              exact Prod.ext (Prod.ext rfl (congrArg Prod.snd hs).symm) (congrArg Prod.snd hd).symm
            simp only [hnsrc, hdst, ite_false, ite_true, hnxt, he_eq, htail]
        have hword_eq : word = [some (idx, v₁.2)] ++ (w₁ ++ (none :: w₀)) := by
          simp [word, List.append_assoc]
        have hT_eq : insert e (T₁ ∪ T₀) = T := by
          rw [union_comm, hT_union, insert_erase heT]
        rw [hword_eq, hstep1, hT_eq]

omit [Fintype F] in
/-- Every connected nonempty edge set `E_set` on `U` containing `v₀` contains a spanning tree `T ⊆ E_set`
having a balanced DFS word rooted at `v₀`! -/
theorem exists_dfs_spanning_tree (U : Finset (V × F)) (E_set : Finset (PEdge B F))
    (hE_in : ∀ p ∈ E_set, G.eSrc p ∈ U ∧ G.eDst p ∈ U)
    (hconn : ∀ x ∈ U, ∀ y ∈ U, (G.edgeGraph E_set).Reachable x y)
    (v₀ : V × F) (hv₀ : v₀ ∈ U) :
    ∃ T ⊆ E_set, T.card + 1 = U.card ∧
      (∀ p ∈ T, G.eSrc p ∈ U ∧ G.eDst p ∈ U) ∧
      (∀ x ∈ U, ∀ y ∈ U, (G.edgeGraph T).Reachable x y) ∧
      (U.card ≥ 2 → G.pVerts T = U) ∧
      G.HasDFSWord v₀ (U.card - 1) T := by
  have hex_conn : ∃ k : ℕ, ∃ T ⊆ E_set, T.card = k ∧
      ∀ x ∈ U, ∀ y ∈ U, (G.edgeGraph T).Reachable x y :=
    ⟨E_set.card, E_set, Subset.rfl, rfl, hconn⟩
  let kmin := Nat.find hex_conn
  obtain ⟨T, hTsub, hTcard, hTconn⟩ := Nat.find_spec hex_conn
  have hTmin : ∀ p ∈ T, ¬ (∀ x ∈ U, ∀ y ∈ U, (G.edgeGraph (T.erase p)).Reachable x y) := by
    intro p hp hc
    have hpos : 1 ≤ T.card := card_pos.mpr ⟨p, hp⟩
    have hlt : (T.erase p).card < kmin := by rw [card_erase_of_mem hp]; dsimp only [kmin]; omega
    exact Nat.find_min hex_conn hlt ⟨T.erase p, (erase_subset p T).trans hTsub, rfl, hc⟩
  have hT_size : T.card + 1 = U.card := by
    have hcomp_eq : ∀ S : Finset (PEdge B F), S ⊆ T → G.numCompsOn U S + S.card = U.card := by
      intro S hS
      induction S using Finset.induction_on with
      | empty => rw [G.numCompsOn_empty, card_empty, add_zero]
      | @insert p S hpS ih =>
        have hST : S ⊆ T := (subset_insert p S).trans hS
        have hpT : p ∈ T := hS (mem_insert_self p S)
        have hrec := ih hST
        have hnot_reach : ¬ (G.edgeGraph S).Reachable (G.eSrc p) (G.eDst p) := by
          intro hreach
          apply hTmin p hpT
          intro x hx y hy
          obtain ⟨w⟩ := hTconn x hx y hy
          have hSsub : S ⊆ T.erase p := fun q hq =>
            mem_erase.mpr ⟨fun hqp => hpS (hqp ▸ hq), hST hq⟩
          have hSreach : (G.edgeGraph (T.erase p)).Reachable (G.eSrc p) (G.eDst p) := by
            obtain ⟨wp⟩ := hreach
            have hle : G.edgeGraph S ≤ G.edgeGraph (T.erase p) :=
              fun _ _ ⟨hne, q, hq, hq'⟩ => ⟨hne, q, hSsub hq, hq'⟩
            exact ⟨wp.mapLe hle⟩
          induction w with
          | nil => exact SimpleGraph.Reachable.refl _
          | @cons a b c hab _ ihw =>
            have hstep : (G.edgeGraph (T.erase p)).Reachable a b := by
              rcases hab.2 with ⟨q, hqT, hqab⟩
              by_cases hqp : q = p
              · subst hqp
                rcases hqab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                · exact hSreach
                · exact hSreach.symm
              · exact SimpleGraph.Adj.reachable (G := G.edgeGraph (T.erase p)) ⟨hab.1, q, mem_erase.mpr ⟨hqp, hqT⟩, hqab⟩
            exact hstep.trans (ihw (by
              rcases hab.2 with ⟨q, hqT, ⟨_, rfl⟩ | ⟨rfl, _⟩⟩
              · exact (hE_in q (hTsub hqT)).2
              · exact (hE_in q (hTsub hqT)).1) hy)
        have hstep := G.numCompsOn_insert U S p (fun q hq => hE_in q (hTsub (hST hq)))
          (hE_in p (hTsub hpT))
        simp only [hnot_reach, ite_false] at hstep
        rw [card_insert_of_notMem hpS]
        omega
    have h1 := G.numCompsOn_eq_one_of_conn U T ⟨v₀, hv₀⟩ hTconn
    have h2 := hcomp_eq T Subset.rfl
    omega
  refine ⟨T, hTsub, hT_size, fun p hp => hE_in p (hTsub hp), hTconn, ?_,
    G.tree_has_dfs_word U.card U T rfl (fun p hp => hE_in p (hTsub hp)) hTconn hT_size v₀ hv₀⟩
  intro hU2
  apply Subset.antisymm
  · intro x hx
    rcases mem_union.mp hx with h | h <;> obtain ⟨p, hp, rfl⟩ := mem_image.mp h
    · exact (hE_in p (hTsub hp)).1
    · exact (hE_in p (hTsub hp)).2
  · intro x hx
    obtain ⟨y, hy, hxy⟩ := Finset.exists_mem_ne (show 1 < U.card by omega) x
    obtain ⟨w⟩ := hTconn x hx y hy
    cases w with
    | nil => exact (hxy rfl).elim
    | cons hadj _ =>
      rcases hadj.2 with ⟨p, hp, ⟨rfl, _⟩ | ⟨_, rfl⟩⟩
      · exact mem_union_left _ (mem_image_of_mem _ hp)
      · exact mem_union_right _ (mem_image_of_mem _ hp)

/-- Counting balanced DFS words of length `2 m` with `m` `some`s: at most `(800 * |F|)^m`. -/
abbrev BalancedVec (F : Type) (m : ℕ) :=
  { f : Fin (2 * m) → Option (Fin 200 × F) // (univ.filter fun i => (f i).isSome).card = m }

theorem card_balancedVec_le (m : ℕ) :
    Fintype.card (BalancedVec F m) ≤ (800 * Fintype.card F) ^ m := by
  let enc : BalancedVec F m → (Fin (2 * m) → Bool) × (Fin m → Fin 200 × F) := fun f =>
    let S := univ.filter fun i : Fin (2 * m) => (f.1 i).isSome
    let e : Fin m ≃o S := S.orderIsoOfFin f.2
    (fun i => (f.1 i).isSome,
     fun k => (f.1 (e k).1).get (mem_filter.mp (e k).2).2)
  have henc : Function.Injective enc := by
    intro f₁ f₂ heq
    have hmask : (fun i => (f₁.1 i).isSome) = (fun i => (f₂.1 i).isSome) := congrArg Prod.fst heq
    have hpay : (enc f₁).2 = (enc f₂).2 := congrArg Prod.snd heq
    apply Subtype.ext; funext i
    by_cases hs : (f₁.1 i).isSome
    · have hs2 : (f₂.1 i).isSome := by simpa [← congrFun hmask i] using hs
      let S₁ := univ.filter fun j : Fin (2 * m) => (f₁.1 j).isSome
      let S₂ := univ.filter fun j : Fin (2 * m) => (f₂.1 j).isSome
      have hSeq : S₁ = S₂ := by ext j; simp [S₁, S₂, congrFun hmask j]
      let e₁ : Fin m ≃o S₁ := S₁.orderIsoOfFin f₁.2
      let e₂ : Fin m ≃o S₂ := S₂.orderIsoOfFin f₂.2
      obtain ⟨k, hk⟩ := e₁.surjective ⟨i, mem_filter.mpr ⟨mem_univ _, hs⟩⟩
      have he_eq : (e₁ k).1 = (e₂ k).1 := orderIsoOfFin_val_eq f₁.2 f₂.2 hSeq k
      have hi1 : (e₁ k).1 = i := congrArg Subtype.val hk
      have hi2 : (e₂ k).1 = i := he_eq.symm.trans hi1
      have hget := congrFun hpay k
      dsimp only [enc] at hget
      change (f₁.1 (e₁ k).1).get _ = (f₂.1 (e₂ k).1).get _ at hget
      have hg1 : f₁.1 i = some ((f₁.1 i).get hs) := (Option.some_get hs).symm
      have hg2 : f₂.1 i = some ((f₂.1 i).get hs2) := (Option.some_get hs2).symm
      rw [hg1, hg2]; congr 1
      calc (f₁.1 i).get hs = (f₁.1 (e₁ k).1).get (mem_filter.mp (e₁ k).2).2 := by cases hi1; rfl
        _ = (f₂.1 (e₂ k).1).get (mem_filter.mp (e₂ k).2).2 := hget
        _ = (f₂.1 i).get hs2 := by cases hi2; rfl
    · have hs2 : ¬ (f₂.1 i).isSome := by simpa [← congrFun hmask i] using hs
      rw [Option.not_isSome_iff_eq_none.mp hs, Option.not_isSome_iff_eq_none.mp hs2]
  calc Fintype.card (BalancedVec F m)
      ≤ Fintype.card ((Fin (2 * m) → Bool) × (Fin m → Fin 200 × F)) := Fintype.card_le_of_injective enc henc
    _ = 2 ^ (2 * m) * (200 * Fintype.card F) ^ m := by
        simp [Fintype.card_prod, Fintype.card_bool, Fintype.card_fin]
    _ = (800 * Fintype.card F) ^ m := by
        rw [pow_mul, ← mul_pow]; congr 1; ring

/-- Cardinality of all lifted trees of size `m` having a balanced DFS word at `v₀`. -/
theorem card_dfs_trees_le (v₀ : V × F) (m : ℕ) :
    (univ.filter fun T : Finset (PEdge B F) => G.HasDFSWord v₀ m T).card ≤
      (800 * Fintype.card F) ^ m := by
  let decode : BalancedVec F m → Finset (PEdge B F) := fun f =>
    match G.replayDFSAux [v₀] (List.ofFn f.1) with
    | some (_, T) => T
    | none => ∅
  have hsurj : (univ.filter fun T : Finset (PEdge B F) => G.HasDFSWord v₀ m T) ⊆
      (univ : Finset (BalancedVec F m)).image decode := by
    intro T hT
    obtain ⟨w, ⟨hwlen, hwsome⟩, hrep⟩ := (mem_filter.mp hT).2
    let fv : Fin (2 * m) → Option (Fin 200 × F) := fun i => w[i.1]'(by omega)
    have hofFn : List.ofFn fv = w := by
      apply List.ext_getElem
      · simp [hwlen]
      · intro i h1 h2; simp [fv]
    have hcard_some : (univ.filter fun i : Fin (2 * m) => (fv i).isSome).card = m := by
      have hcount : (w.filter Option.isSome).length =
          (univ.filter fun i : Fin (2 * m) => (fv i).isSome).card := by
        rw [← hofFn]
        have hlist : ∀ {α : Type} (n : ℕ) (g : Fin n → α) (p : α → Bool),
            ((List.ofFn g).filter p).length = (univ.filter fun i : Fin n => p (g i) = true).card := by
          intro α n g p
          induction n with
          | zero => simp
          | succ n ih =>
            rw [List.ofFn_succ, List.filter_cons]
            have hrec := ih (fun i : Fin n => g i.succ)
            have hsplit : (univ.filter fun i : Fin (n + 1) => p (g i) = true).card =
                (if p (g 0) = true then 1 else 0) +
                (univ.filter fun i : Fin n => p (g i.succ) = true).card := by
              simp only [card_eq_sum_ones, sum_filter]
              exact Fin.sum_univ_succ (fun i : Fin (n + 1) => if p (g i) = true then (1 : ℕ) else 0)
            by_cases h0 : p (g 0) = true
            · simp only [h0, ite_true, List.length_cons, hrec, hsplit]; omega
            · have h0f : p (g 0) = false := Bool.eq_false_iff.mpr h0
              simp only [h0f, Bool.false_eq_true, ite_false, zero_add, hrec, hsplit]
        simpa using hlist (2 * m) fv Option.isSome
      omega
    refine mem_image.mpr ⟨⟨fv, hcard_some⟩, mem_univ _, ?_⟩
    simp only [decode, hofFn, hrep []]
  calc (univ.filter fun T : Finset (PEdge B F) => G.HasDFSWord v₀ m T).card
      ≤ ((univ : Finset (BalancedVec F m)).image decode).card := card_le_card hsurj
    _ ≤ Fintype.card (BalancedVec F m) := card_image_le.trans_eq (card_univ)
    _ ≤ (800 * Fintype.card F) ^ m := card_balancedVec_le m

/-! ### Candidate extra edges and sparsity tilted weight bound (`≤ 1/8000`) -/

def candEdges (U : Finset (V × F)) : Finset (PEdge B F) :=
  univ.filter fun p : PEdge B F => G.eSrc p ∈ U ∧ G.eDst p ∈ U

/-- If `U` satisfies the fiber cap with `M_cap^10 ≤ |F|^9`, then `|candEdges U| ≤ 200 * |U| * M_cap`. -/
theorem card_candEdges_le (U : Finset (V × F)) (M_cap : ℕ)
    (hcap : ∀ v : V, (U.filter fun x => x.1 = v).card ≤ M_cap) :
    (G.candEdges U).card ≤ U.card * 200 * M_cap := by
  have hpart : (G.candEdges U).card =
      ∑ u ∈ U, ((G.candEdges U).filter fun p => G.eSrc p = u).card := by
    rw [← card_biUnion]
    · congr 1; ext p
      simp only [candEdges, mem_filter, mem_univ, true_and, mem_biUnion]
      constructor
      · intro h; exact ⟨G.eSrc p, h.1, ⟨h, rfl⟩⟩
      · rintro ⟨_, _, h, _⟩; exact h
    · intro u₁ _ u₂ _ hne
      change Disjoint _ _; rw [Finset.disjoint_left]
      intro p h1 h2; exact hne ((mem_filter.mp h1).2.symm.trans (mem_filter.mp h2).2)
  rw [hpart]
  calc ∑ u ∈ U, ((G.candEdges U).filter fun p => G.eSrc p = u).card
      ≤ ∑ _u ∈ U, (200 * M_cap) := by
        apply sum_le_sum; intro u hu
        let B_u := univ.filter fun b : B => G.src b = u.1
        have hBu_card : B_u.card ≤ 200 :=
          (card_le_card fun b hb => mem_filter.mpr ⟨mem_univ _, Or.inl (mem_filter.mp hb).2⟩).trans (G.deg_le u.1)
        have hfiber : ((G.candEdges U).filter fun p => G.eSrc p = u).card =
            ∑ b ∈ B_u, ((G.candEdges U).filter fun p => G.eSrc p = u ∧ p.1.1 = b).card := by
          rw [← card_biUnion]
          · congr 1; ext p
            simp only [mem_filter, mem_biUnion, B_u, mem_univ, true_and]
            constructor
            · rintro ⟨hp, he⟩; exact ⟨p.1.1, congrArg Prod.fst he, hp, he, rfl⟩
            · rintro ⟨_, _, hp, he, _⟩; exact ⟨hp, he⟩
          · intro b₁ _ b₂ _ hne
            change Disjoint _ _; rw [Finset.disjoint_left]
            intro p h1 h2; exact hne ((mem_filter.mp h1).2.2.symm.trans (mem_filter.mp h2).2.2)
        rw [hfiber]
        calc ∑ b ∈ B_u, ((G.candEdges U).filter fun p => G.eSrc p = u ∧ p.1.1 = b).card
            ≤ ∑ _b ∈ B_u, M_cap := by
              apply sum_le_sum; intro b hb
              have hinj : ((G.candEdges U).filter fun p => G.eSrc p = u ∧ p.1.1 = b).card ≤
                  (U.filter fun x => x.1 = G.dst b).card := by
                apply card_le_card_of_injOn G.eDst
                · intro p hp
                  rcases mem_filter.mp hp with ⟨hpU, _, rfl⟩
                  exact mem_filter.mpr ⟨(mem_filter.mp hpU).2.2, rfl⟩
                · intro p₁ hp₁ p₂ hp₂ heq
                  rcases mem_filter.mp hp₁ with ⟨_, he₁, hb₁⟩
                  rcases mem_filter.mp hp₂ with ⟨_, he₂, hb₂⟩
                  rcases p₁ with ⟨⟨b₁, x₁⟩, y₁⟩; rcases p₂ with ⟨⟨b₂, x₂⟩, y₂⟩
                  dsimp only at hb₁ hb₂; subst hb₁; subst hb₂
                  have hx : x₁ = x₂ := (congrArg Prod.snd he₁).trans (congrArg Prod.snd he₂).symm
                  have hy : y₁ = y₂ := congrArg Prod.snd heq
                  simp [hx, hy]
              exact hinj.trans (hcap (G.dst b))
          _ = B_u.card * M_cap := by simp [smul_eq_mul]
          _ ≤ 200 * M_cap := Nat.mul_le_mul_right M_cap hBu_card
    _ = U.card * (200 * M_cap) := by simp [smul_eq_mul]
    _ = U.card * 200 * M_cap := by ring

/-- Explicit sparsity bad-event predicate on consistent patterns `g`. -/
def IsSparsityPat (L : ℕ) (g : Finset (PEdge B F)) : Prop :=
  IsConsistent g ∧
  2 ≤ (G.pVerts g).card ∧
  cap (G.pVerts g) ∧
  (∃ T ⊆ g, T.card + 1 = (G.pVerts g).card ∧
    ∀ x ∈ G.pVerts g, ∀ y ∈ G.pVerts g, (G.edgeGraph T).Reachable x y) ∧
  g.card = (G.pVerts g).card - 1 + (4096 * ((G.pVerts g).card - 1) / L + 1)

/-- Explicit expansion bad-event predicate on consistent patterns `g`. -/
def IsExpansionPat (g : Finset (PEdge B F)) : Prop :=
  IsConsistent g ∧
  ∃ D : Finset B, G.designated D ∧
  ∃ dir : Bool, ∃ S₁ S₂ : Finset F,
    1 ≤ S₁.card ∧ S₁.card ≤ S₂.card ∧
    S₁.card + S₂.card ≤ Fintype.card F ∧
    100 * S₂.card ≤ 103 * S₁.card ∧
    g.card = 99 * S₁.card ∧
    ∀ p ∈ g, p.1.1 ∈ D ∧ (if dir then p.2 ∈ S₁ ∧ p.1.2 ∈ S₂ else p.1.2 ∈ S₁ ∧ p.2 ∈ S₂)

/-- Sparsity tilted weight touching any single lifted vertex `v₀` is at most `1/8000` for `L ≥ 5000`. -/
theorem sparsity_load_le (L : ℕ) (hL : 5000 ≤ L) (hF : Fintype.card F = 2 ^ L) (v₀ : V × F) :
    ∑ g ∈ univ.filter (fun g : Finset (PEdge B F) => G.IsSparsityPat L g ∧ v₀ ∈ G.pVerts g),
      patProb g * Real.exp ((g.card : ℝ) / 1000) ≤ 1 / 8000 := by
  let n : ℕ := Fintype.card F
  have hn_eq : n = 2 ^ L := hF
  have hn_pos : (0 : ℝ) < (n : ℝ) := by rw [hn_eq]; positivity
  -- Largest integer `M_cap` with `M_cap^10 ≤ n^9`
  let M_cap : ℕ := Nat.floor ((n : ℝ) ^ ((9 : ℝ) / 10))
  have hMcap_real : (M_cap : ℝ) ≤ (n : ℝ) ^ ((9 : ℝ) / 10) := Nat.floor_le (by positivity)
  have hcap_le_M : ∀ U : Finset (V × F), cap U → ∀ v : V, (U.filter fun x => x.1 = v).card ≤ M_cap := by
    intro U hU v
    apply Nat.le_floor
    have h10 : ((U.filter fun x => x.1 = v).card : ℝ) ^ (10 : ℝ) ≤ ((n : ℝ) ^ ((9 : ℝ) / 10)) ^ (10 : ℝ) := by
      have hnat : ((U.filter fun x => x.1 = v).card : ℝ) ^ (10 : ℕ) ≤ (n : ℝ) ^ (9 : ℕ) := by
        exact_mod_cast hU v
      calc ((U.filter fun x => x.1 = v).card : ℝ) ^ (10 : ℝ)
          = ((U.filter fun x => x.1 = v).card : ℝ) ^ (10 : ℕ) := by
              rw [show (10 : ℝ) = ((10 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        _ ≤ (n : ℝ) ^ (9 : ℕ) := hnat
        _ = ((n : ℝ) ^ ((9 : ℝ) / 10)) ^ (10 : ℝ) := by
              rw [← Real.rpow_mul hn_pos.le, show ((9 : ℝ) / 10) * 10 = ((9 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    exact (Real.rpow_le_rpow_iff (by positivity) (by positivity) (by norm_num : (0 : ℝ) < 10)).mp h10
  have h4M : 4 * M_cap ≤ n := by
    have hpow : (4 * M_cap) ^ 10 ≤ n ^ 10 := by
      have hM10 : (M_cap : ℝ) ^ (10 : ℕ) ≤ (n : ℝ) ^ (9 : ℕ) := by
        calc (M_cap : ℝ) ^ (10 : ℕ) = (M_cap : ℝ) ^ (10 : ℝ) := (Real.rpow_natCast _ 10).symm
          _ ≤ ((n : ℝ) ^ ((9 : ℝ) / 10)) ^ (10 : ℝ) := Real.rpow_le_rpow (by positivity) hMcap_real (by norm_num)
          _ = (n : ℝ) ^ (9 : ℕ) := by
              rw [← Real.rpow_mul hn_pos.le, show (9 : ℝ) / 10 * 10 = ((9 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      have hM10N : M_cap ^ 10 ≤ n ^ 9 := by exact_mod_cast hM10
      have h410 : 4 ^ 10 ≤ n := by
        rw [hn_eq]
        have : 4 ^ 10 = 2 ^ 20 := by norm_num
        rw [this]
        exact Nat.pow_le_pow_right (by norm_num) (by omega)
      calc (4 * M_cap) ^ 10 = 4 ^ 10 * M_cap ^ 10 := Nat.mul_pow 4 M_cap 10
        _ ≤ n * n ^ 9 := Nat.mul_le_mul h410 hM10N
        _ = n ^ 10 := (pow_succ' n 9).symm
    by_contra! hlt
    have : n ^ 10 < (4 * M_cap) ^ 10 := Nat.pow_lt_pow_left hlt (by norm_num)
    omega
  -- Per-pattern weight bound: `patProb g * exp(g.card / 1000) ≤ (2 / n)^g.card`
  have hwt_le : ∀ g : Finset (PEdge B F), G.IsSparsityPat L g →
      patProb g * Real.exp ((g.card : ℝ) / 1000) ≤ (2 / (n : ℝ)) ^ g.card := by
    intro g hg
    have hrc_le : ∀ b : B, (g.filter fun p => p.1.1 = b).card ≤ M_cap := by
      intro b
      have hinj : (g.filter fun p => p.1.1 = b).card ≤ ((G.pVerts g).filter fun x => x.1 = G.src b).card := by
        apply card_le_card_of_injOn G.eSrc
        · intro p hp
          rcases mem_filter.mp hp with ⟨hpg, hpb⟩
          exact mem_filter.mpr ⟨mem_union_left _ (mem_image_of_mem _ hpg), by simp [eSrc, hpb]⟩
        · intro p₁ hp₁ p₂ hp₂ heq
          rcases hg.1 with ⟨w, s, rfl⟩
          rcases mem_filter.mp hp₁ with ⟨h1, hb1⟩
          rcases mem_filter.mp hp₂ with ⟨h2, hb2⟩
          obtain ⟨e₁, _, rfl⟩ := mem_image.mp h1
          obtain ⟨e₂, _, rfl⟩ := mem_image.mp h2
          have hb_eq : e₁.1 = e₂.1 := hb1.trans hb2.symm
          dsimp only [eSrc] at heq
          have hx_eq : e₁.2 = e₂.2 := (Prod.mk.inj heq).2
          have he_eq : e₁ = e₂ := Prod.ext hb_eq hx_eq
          rw [he_eq]
      exact hinj.trans (hcap_le_M (G.pVerts g) hg.2.2.1 (G.src b))
    have hsum_rc : ∑ b : B, (g.filter fun p => p.1.1 = b).card = g.card := by
      have hpart := Finset.card_biUnion (s := (univ : Finset B))
        (t := fun b => g.filter fun p => p.1.1 = b)
        (fun b₁ _ b₂ _ hne => by
          change Disjoint _ _; rw [Finset.disjoint_left]
          intro p h1 h2; exact hne ((mem_filter.mp h1).2.symm.trans (mem_filter.mp h2).2))
      have hunion : (univ : Finset B).biUnion (fun b => g.filter fun p => p.1.1 = b) = g := by
        ext p; simp
      rw [hunion] at hpart
      exact hpart.symm
    have hprod_ge : ((3 / 4 : ℝ) * (n : ℝ)) ^ g.card ≤
        ∏ b : B, (Nat.descFactorial n (g.filter fun p => p.1.1 = b).card : ℝ) := by
      calc ((3 / 4 : ℝ) * (n : ℝ)) ^ g.card
          = ((3 / 4 : ℝ) * (n : ℝ)) ^ (∑ b : B, (g.filter fun p => p.1.1 = b).card) := by rw [hsum_rc]
        _ = ∏ b : B, ((3 / 4 : ℝ) * (n : ℝ)) ^ (g.filter fun p => p.1.1 = b).card := by rw [Finset.prod_pow_eq_pow_sum]
        _ ≤ ∏ b : B, (Nat.descFactorial n (g.filter fun p => p.1.1 = b).card : ℝ) :=
            prod_le_prod_nonneg univ _ _ (fun _ _ => by positivity)
              (fun b _ => descFactorial_ge_pow n _ (by have := hrc_le b; omega))
    have hprod_pos : (0 : ℝ) < ((3 / 4 : ℝ) * (n : ℝ)) ^ g.card := by positivity
    have hprob_le : patProb g ≤ (((3 / 4 : ℝ) * (n : ℝ)) ^ g.card)⁻¹ := by
      unfold patProb
      exact inv_anti₀ hprod_pos hprod_ge
    calc patProb g * Real.exp ((g.card : ℝ) / 1000)
        ≤ (((3 / 4 : ℝ) * (n : ℝ)) ^ g.card)⁻¹ * Real.exp ((g.card : ℝ) / 1000) :=
          mul_le_mul_of_nonneg_right hprob_le (Real.exp_pos _).le
      _ = (((4 / 3 : ℝ) * Real.exp (1 / 1000 : ℝ)) / (n : ℝ)) ^ g.card := by
          rw [show (g.card : ℝ) / 1000 = (g.card : ℝ) * (1 / 1000 : ℝ) by ring, Real.exp_nat_mul]
          rw [← inv_pow, ← mul_pow]; congr 1; field_simp [hn_pos.ne']
      _ ≤ (2 / (n : ℝ)) ^ g.card := by
          apply pow_le_pow_left₀ (by positivity)
          exact div_le_div_of_nonneg_right four_thirds_exp_le_two hn_pos.le
  -- Partition sparsity patterns touching `v₀` by `m = |pVerts g| - 1 ∈ Icc 1 |V × F|`
  let All := univ.filter fun g : Finset (PEdge B F) => G.IsSparsityPat L g ∧ v₀ ∈ G.pVerts g
  let slice (m : ℕ) := All.filter fun g => (G.pVerts g).card = m + 1
  have hpart_all : ∑ g ∈ All, patProb g * Real.exp ((g.card : ℝ) / 1000) =
      ∑ m ∈ Finset.Icc 1 (Fintype.card (V × F)),
        ∑ g ∈ slice m, patProb g * Real.exp ((g.card : ℝ) / 1000) := by
    rw [← Finset.sum_biUnion]
    · congr 1; ext g
      simp only [slice, mem_biUnion, mem_Icc, mem_filter]
      constructor
      · intro hg
        have hu2 : 2 ≤ (G.pVerts g).card := (mem_filter.mp hg).2.1.2.1
        have hule : (G.pVerts g).card ≤ Fintype.card (V × F) := card_le_univ _
        exact ⟨(G.pVerts g).card - 1, ⟨by omega, by omega⟩, hg, by omega⟩
      · rintro ⟨_, _, hg, _⟩; exact hg
    · intro m₁ _ m₂ _ hne
      change Disjoint _ _; rw [Finset.disjoint_left]
      intro g h1 h2; have := (mem_filter.mp h1).2.symm.trans (mem_filter.mp h2).2; omega
  rw [hpart_all]
  -- Bound each slice `m ∈ Icc 1 N` by `2^(-L/40) * (1/2)^m`!
  have hslice_le : ∀ m ∈ Finset.Icc 1 (Fintype.card (V × F)),
      ∑ g ∈ slice m, patProb g * Real.exp ((g.card : ℝ) / 1000) ≤
        (2 : ℝ) ^ (-(L : ℝ) / 40) * ((1 / 2 : ℝ) ^ m) := by
    intro m hm
    have hm1 : 1 ≤ m := (mem_Icc.mp hm).1
    let u := m + 1
    let j := 4096 * m / L + 1
    have hj1 : 1 ≤ j := Nat.succ_le_succ (Nat.zero_le _)
    -- Bound `(slice m).card ≤ (800 * n)^m * (u * 200 * M_cap).choose j`
    have hcard_slice : (slice m).card ≤ (800 * n) ^ m * (u * 200 * M_cap).choose j := by
      let Trees := univ.filter fun T : Finset (PEdge B F) => G.HasDFSWord v₀ m T ∧ cap (G.pVerts T) ∧ (G.pVerts T).card = u
      let Pairs := Trees.sigma fun T => (G.candEdges (G.pVerts T)).powersetCard j
      have hsurj : slice m ⊆ Pairs.image fun TX => TX.1 ∪ TX.2 := by
        intro g hg
        rcases mem_filter.mp hg with ⟨hgAll, hcardU⟩
        rcases mem_filter.mp hgAll with ⟨_, hsp, hv0g⟩
        obtain ⟨T, hTsub, hTcard, hTconn⟩ := hsp.2.2.2.1
        have hTin : ∀ p ∈ T, G.eSrc p ∈ G.pVerts g ∧ G.eDst p ∈ G.pVerts g := fun p hp =>
          ⟨mem_union_left _ (mem_image_of_mem _ (hTsub hp)), mem_union_right _ (mem_image_of_mem _ (hTsub hp))⟩
        have hTdfs : G.HasDFSWord v₀ m T := by
          have := G.tree_has_dfs_word (G.pVerts g).card (G.pVerts g) T rfl hTin hTconn hTcard v₀ hv0g
          simpa [hcardU] using this
        have hTpV : G.pVerts T = G.pVerts g := by
          apply Subset.antisymm
          · intro x hx
            rcases mem_union.mp hx with h | h <;> obtain ⟨p, hp, rfl⟩ := mem_image.mp h
            · exact (hTin p hp).1
            · exact (hTin p hp).2
          · intro x hx
            obtain ⟨y, hy, hxy⟩ := Finset.exists_mem_ne (show 1 < (G.pVerts g).card by omega) x
            obtain ⟨w⟩ := hTconn x hx y hy
            cases w with
            | nil => exact (hxy rfl).elim
            | cons hadj _ =>
              rcases hadj.2 with ⟨p, hp, ⟨rfl, _⟩ | ⟨_, rfl⟩⟩
              · exact mem_union_left _ (mem_image_of_mem _ hp)
              · exact mem_union_right _ (mem_image_of_mem _ hp)
        have hTmem : T ∈ Trees := mem_filter.mpr ⟨mem_univ _, hTdfs, hTpV ▸ hsp.2.2.1, hTpV ▸ hcardU⟩
        let X := g \ T
        have hXsub : X ⊆ G.candEdges (G.pVerts T) := by
          intro p hp
          have hpg : p ∈ g := (mem_sdiff.mp hp).1
          rw [hTpV]
          exact mem_filter.mpr ⟨mem_univ _, mem_union_left _ (mem_image_of_mem _ hpg),
            mem_union_right _ (mem_image_of_mem _ hpg)⟩
        have hXcard : X.card = j := by
          have hgcard : g.card = m + j := by
            have := hsp.2.2.2.2; rw [hcardU] at this; exact this
          have hTc : T.card = m := by omega
          rw [card_sdiff, inter_eq_left.mpr hTsub, hgcard, hTc]; omega
        refine mem_image.mpr ⟨⟨T, X⟩, mem_sigma.mpr ⟨hTmem, mem_powersetCard.mpr ⟨hXsub, hXcard⟩⟩, ?_⟩
        exact union_sdiff_of_subset hTsub
      have hTrees_le : Trees.card ≤ (800 * n) ^ m := by
        calc Trees.card ≤ (univ.filter fun T : Finset (PEdge B F) => G.HasDFSWord v₀ m T).card :=
              card_le_card fun T hT => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hT).2.1⟩
          _ ≤ (800 * n) ^ m := G.card_dfs_trees_le v₀ m
      calc (slice m).card
          ≤ (Pairs.image fun TX => TX.1 ∪ TX.2).card := card_le_card hsurj
        _ ≤ Pairs.card := card_image_le
        _ = ∑ T ∈ Trees, ((G.candEdges (G.pVerts T)).powersetCard j).card := card_sigma _ _
        _ ≤ ∑ _T ∈ Trees, (u * 200 * M_cap).choose j := by
            apply sum_le_sum; intro T hT
            rw [card_powersetCard]
            apply Nat.choose_le_choose j
            rcases (mem_filter.mp hT).2 with ⟨_, hcapT, hcardT⟩
            have hce := G.card_candEdges_le (G.pVerts T) M_cap (hcap_le_M _ hcapT)
            rwa [hcardT] at hce
        _ = Trees.card * (u * 200 * M_cap).choose j := by simp [smul_eq_mul]
        _ ≤ (800 * n) ^ m * (u * 200 * M_cap).choose j := Nat.mul_le_mul_right _ hTrees_le
    -- Multiply `(slice m).card` by `(2 / n)^(m + j)`
    have hsum_le : ∑ g ∈ slice m, patProb g * Real.exp ((g.card : ℝ) / 1000) ≤
        ((slice m).card : ℝ) * (2 / (n : ℝ)) ^ (m + j) := by
      calc ∑ g ∈ slice m, patProb g * Real.exp ((g.card : ℝ) / 1000)
          ≤ ∑ _g ∈ slice m, (2 / (n : ℝ)) ^ (m + j) := by
            apply sum_le_sum; intro g hg
            rcases mem_filter.mp hg with ⟨hgAll, hcardU⟩
            have hsp := (mem_filter.mp hgAll).2.1
            have hgcard : g.card = m + j := by
              have := hsp.2.2.2.2; rw [hcardU] at this; exact this
            rw [← hgcard]; exact hwt_le g hsp
        _ = ((slice m).card : ℝ) * (2 / (n : ℝ)) ^ (m + j) := by simp [nsmul_eq_mul]
    -- Analytic simplification: `(800 n)^m * (e * 200 u M_cap / j)^j * (2/n)^(m+j) ≤ 2^(-L/40) * (1/2)^m`
    have hcardR : ((slice m).card : ℝ) ≤ (800 * (n : ℝ)) ^ m *
        (Real.exp 1 * ((u : ℝ) * 200 * (M_cap : ℝ)) / (j : ℝ)) ^ j := by
      have h1 : ((slice m).card : ℝ) ≤ ((800 * n) ^ m : ℝ) * ((u * 200 * M_cap).choose j : ℝ) := by
        exact_mod_cast hcard_slice
      have h2 := choose_le_exp_div_pow (u * 200 * M_cap) j hj1
      push_cast at h1 h2 ⊢
      exact h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
    -- Key ratio bound: `2 * e * 200 * (u / j) * (M_cap / n) ≤ 2^(-L / 20)`
    have hbase_le : (Real.exp 1 * ((u : ℝ) * 200 * (M_cap : ℝ)) / (j : ℝ)) * (2 / (n : ℝ)) ≤
        (2 : ℝ) ^ (-(L : ℝ) / 20) := by
      -- `u / j ≤ 2 L / 4096`
      have huj : (u : ℝ) / (j : ℝ) ≤ 2 * (L : ℝ) / 4096 := by
        have hLj : 4096 * m < L * j := by
          have : L * (4096 * m / L) + 4096 * m % L = 4096 * m := Nat.div_add_mod (4096 * m) L
          have hmod : 4096 * m % L < L := Nat.mod_lt _ (by omega)
          dsimp only [j]; nlinarith
        have hLjR : 4096 * (m : ℝ) ≤ (L : ℝ) * (j : ℝ) := by exact_mod_cast hLj.le
        have hu2m : (u : ℝ) ≤ 2 * (m : ℝ) := by dsimp only [u]; push_cast; linarith [show (1 : ℝ) ≤ m by exact_mod_cast hm1]
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        nlinarith
      -- `M_cap / n ≤ 2^(-L / 10)`
      have hMn : (M_cap : ℝ) / (n : ℝ) ≤ (2 : ℝ) ^ (-(L : ℝ) / 10) := by
        have h1 : (M_cap : ℝ) / (n : ℝ) ≤ (n : ℝ) ^ (-(1 : ℝ) / 10) := by
          rw [div_le_iff₀ hn_pos]
          calc (M_cap : ℝ) ≤ (n : ℝ) ^ ((9 : ℝ) / 10) := hMcap_real
            _ = (n : ℝ) ^ (-(1 : ℝ) / 10) * (n : ℝ) := by
                rw [← Real.rpow_add_one hn_pos.ne']; congr 1; norm_num
        have h2 : (n : ℝ) ^ (-(1 : ℝ) / 10) = (2 : ℝ) ^ (-(L : ℝ) / 10) := by
          rw [hn_eq, Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
          congr 1; ring
        linarith
      -- `L ≤ 2^(L / 20)` for `L ≥ 5000`
      have hL_pow : (L : ℝ) ≤ (2 : ℝ) ^ ((L : ℝ) / 20) := by
        let q := L / 20
        have hq8 : 8 ≤ q := by omega
        have hqL : L ≤ 20 * q + 19 := by omega
        have h2q : 20 * q ≤ 2 ^ q := twenty_mul_le_two_pow q hq8
        have hL2q : (L : ℝ) ≤ (2 : ℝ) ^ q := by
          have : L ≤ 2 ^ q := by
            have hq2 : 20 * (q + 1) ≤ 2 ^ (q + 1) := twenty_mul_le_two_pow (q + 1) (by omega)
            have h19 : 19 ≤ 20 * q := by omega
            have : 2 * (20 * q) ≤ 2 ^ q + 2 ^ q := by omega
            -- Even simpler: `q ≥ 250`, so `20 * q + 19 ≤ 20 * q + 20 * q`... wait `2^q ≥ 20 * q + 20`!
            have h2q' : 20 * (q - 1) ≤ 2 ^ (q - 1) := twenty_mul_le_two_pow (q - 1) (by omega)
            have hpow_split : 2 ^ q = 2 * 2 ^ (q - 1) := by
              conv_lhs => rw [show q = (q - 1) + 1 by omega, pow_succ']
            omega
          exact_mod_cast this
        have hq_le : (q : ℝ) ≤ (L : ℝ) / 20 := by
          rw [le_div_iff₀ (by norm_num)]; exact_mod_cast Nat.div_mul_le_self L 20
        calc (L : ℝ) ≤ (2 : ℝ) ^ q := hL2q
          _ = (2 : ℝ) ^ (q : ℝ) := (Real.rpow_natCast 2 q).symm
          _ ≤ (2 : ℝ) ^ ((L : ℝ) / 20) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hq_le
      have he3 : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
      calc (Real.exp 1 * ((u : ℝ) * 200 * (M_cap : ℝ)) / (j : ℝ)) * (2 / (n : ℝ))
          = (400 * Real.exp 1) * ((u : ℝ) / (j : ℝ)) * ((M_cap : ℝ) / (n : ℝ)) := by ring
        _ ≤ (400 * 3) * (2 * (L : ℝ) / 4096) * (2 : ℝ) ^ (-(L : ℝ) / 10) := by
            have ha : 400 * Real.exp 1 * ((u : ℝ) / (j : ℝ)) ≤ 400 * 3 * (2 * (L : ℝ) / 4096) :=
              mul_le_mul (by linarith) huj (by positivity) (by norm_num)
            exact mul_le_mul ha hMn (by positivity) (by positivity)
        _ ≤ (L : ℝ) * (2 : ℝ) ^ (-(L : ℝ) / 10) := by
            have hcoef : (400 * 3 : ℝ) * (2 / 4096) ≤ 1 := by norm_num
            have hpos2 : (0 : ℝ) ≤ (2 : ℝ) ^ (-(L : ℝ) / 10) := by positivity
            nlinarith [show (0 : ℝ) ≤ (L : ℝ) * (2 : ℝ) ^ (-(L : ℝ) / 10) by positivity]
        _ ≤ (2 : ℝ) ^ ((L : ℝ) / 20) * (2 : ℝ) ^ (-(L : ℝ) / 10) :=
            mul_le_mul_of_nonneg_right hL_pow (by positivity)
        _ = (2 : ℝ) ^ (-(L : ℝ) / 20) := by
            rw [← Real.rpow_add (by norm_num)]; congr 1; ring
    -- Combine `1600^m * 2^(-L*j/20) ≤ 2^(-L/40) * (1/2)^m`
    have hLj_ge : (L : ℝ) / 40 + 100 * (m : ℝ) ≤ ((L : ℝ) * (j : ℝ)) / 20 := by
      have h1 : (L : ℝ) ≤ (L : ℝ) * (j : ℝ) := by
        have : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj1
        nlinarith [show (0 : ℝ) ≤ (L : ℝ) by positivity]
      have h2 : 4096 * (m : ℝ) ≤ (L : ℝ) * (j : ℝ) := by
        have : 4096 * m < L * j := by
          have := Nat.div_add_mod (4096 * m) L
          have := Nat.mod_lt (4096 * m) (show 0 < L by omega)
          dsimp only [j]; nlinarith
        exact_mod_cast this.le
      linarith
    have h1600 : (1600 : ℝ) * (2 : ℝ) ^ (-(100 : ℝ)) ≤ 1 / 2 := by
      rw [show (-(100 : ℝ)) = -((100 : ℕ) : ℝ) by norm_num, Real.rpow_neg (by norm_num),
        Real.rpow_natCast]
      norm_num
    calc ∑ g ∈ slice m, patProb g * Real.exp ((g.card : ℝ) / 1000)
        ≤ ((slice m).card : ℝ) * (2 / (n : ℝ)) ^ (m + j) := hsum_le
      _ ≤ ((800 * (n : ℝ)) ^ m * (Real.exp 1 * ((u : ℝ) * 200 * (M_cap : ℝ)) / (j : ℝ)) ^ j) *
            ((2 / (n : ℝ)) ^ m * (2 / (n : ℝ)) ^ j) := by
          rw [pow_add]; exact mul_le_mul_of_nonneg_right hcardR (by positivity)
      _ = (1600 : ℝ) ^ m * ((Real.exp 1 * ((u : ℝ) * 200 * (M_cap : ℝ)) / (j : ℝ)) * (2 / (n : ℝ))) ^ j := by
          have h1 : (800 * (n : ℝ)) ^ m * (2 / (n : ℝ)) ^ m = (1600 : ℝ) ^ m := by
            rw [← mul_pow]; congr 1; field_simp [hn_pos.ne']; ring
          rw [mul_mul_mul_comm, h1, ← mul_pow]
      _ ≤ (1600 : ℝ) ^ m * ((2 : ℝ) ^ (-(L : ℝ) / 20)) ^ j :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hbase_le j) (by positivity)
      _ = (1600 : ℝ) ^ m * (2 : ℝ) ^ (-(((L : ℝ) * (j : ℝ)) / 20)) := by
          rw [← Real.rpow_natCast _ j, ← Real.rpow_mul (by norm_num)]; congr 2; ring
      _ ≤ (1600 : ℝ) ^ m * (2 : ℝ) ^ (-((L : ℝ) / 40 + 100 * (m : ℝ))) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      _ = (2 : ℝ) ^ (-(L : ℝ) / 40) * ((1600 : ℝ) * (2 : ℝ) ^ (-(100 : ℝ))) ^ m := by
          rw [show -((L : ℝ) / 40 + 100 * (m : ℝ)) = (-(L : ℝ) / 40) + (-(100 : ℝ)) * (m : ℝ) by ring,
            Real.rpow_add (by norm_num), Real.rpow_mul (by norm_num), Real.rpow_natCast, mul_pow]
          ring
      _ ≤ (2 : ℝ) ^ (-(L : ℝ) / 40) * ((1 / 2 : ℝ) ^ m) :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h1600 m) (by positivity)
  -- Sum over `m` using `geom_half_sum_le_one`
  calc ∑ m ∈ Finset.Icc 1 (Fintype.card (V × F)),
          ∑ g ∈ slice m, patProb g * Real.exp ((g.card : ℝ) / 1000)
      ≤ ∑ m ∈ Finset.Icc 1 (Fintype.card (V × F)), (2 : ℝ) ^ (-(L : ℝ) / 40) * ((1 / 2 : ℝ) ^ m) :=
        sum_le_sum hslice_le
    _ = (2 : ℝ) ^ (-(L : ℝ) / 40) * ∑ m ∈ Finset.Icc 1 (Fintype.card (V × F)), ((1 / 2 : ℝ) ^ m) := by
        rw [← mul_sum]
    _ ≤ (2 : ℝ) ^ (-(L : ℝ) / 40) * 1 :=
        mul_le_mul_of_nonneg_left (geom_half_sum_le_one _) (by positivity)
    _ ≤ 1 / 8000 := by
        rw [mul_one]
        have hL40 : (-(L : ℝ) / 40) ≤ -(13 : ℝ) := by
          have : (5000 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
          linarith
        calc (2 : ℝ) ^ (-(L : ℝ) / 40) ≤ (2 : ℝ) ^ (-(13 : ℝ)) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) hL40
          _ ≤ 1 / 8000 := by
              rw [show (-(13 : ℝ)) = -((13 : ℕ) : ℝ) by norm_num, Real.rpow_neg (by norm_num),
                Real.rpow_natCast]
              norm_num

/-! ### Expansion tilted weight bound (`≤ 1/8000`) -/

/-- Exact sum of `patProb g` over all consistent patterns `g` on a fixed row set `R ⊆ D ×ˢ S₁`
mapping into `S₂` (with `S₁, S₂ : Finset F`) is at most `(|S₂| / |F|)^|R|`. -/
theorem sum_patProb_fixed_rows_le (D : Finset B) (S₁ S₂ : Finset F) (R : Finset (B × F))
    (hRD : ∀ e ∈ R, e.1 ∈ D) (hR : R.card ≤ 100 * S₁.card) (hS₂ : S₂.card ≤ Fintype.card F)
    (hFpos : 0 < Fintype.card F) (hRS₁ : ∀ b ∈ D, (R.filter fun e => e.1 = b).card ≤ Fintype.card F) :
    ∑ g ∈ univ.filter (fun g : Finset (PEdge B F) =>
        IsConsistent g ∧ g.image Prod.fst = R ∧ ∀ p ∈ g, p.2 ∈ S₂),
      patProb g ≤ ((S₂.card : ℝ) / (Fintype.card F : ℝ)) ^ R.card := by
  let Pats := univ.filter fun g : Finset (PEdge B F) =>
    IsConsistent g ∧ g.image Prod.fst = R ∧ ∀ p ∈ g, p.2 ∈ S₂
  -- Every `g ∈ Pats` has the SAME `patProb g = (∏ b ∈ D, (|F|)_{j_b})⁻¹`!
  let jb (b : B) : ℕ := (R.filter fun e => e.1 = b).card
  have hprob_const : ∀ g ∈ Pats,
      patProb g = (∏ b ∈ D, (Nat.descFactorial (Fintype.card F) (jb b) : ℝ))⁻¹ := by
    intro g hg
    rcases (mem_filter.mp hg).2 with ⟨⟨w, s, rfl⟩, himg, _⟩
    have hs_eq : s = R := by
      rw [← himg]; ext ⟨b, x⟩; simp [pattern]
    subst hs_eq
    unfold patProb
    congr 1
    rw [← Finset.prod_subset (subset_univ D)]
    · apply prod_congr rfl; intro b _
      have hrc := rowCount_eq_of_pattern (A := ⟨s, w⟩) (g := pattern s w) rfl b
      rw [← hrc]; rfl
    · intro b _ hbD
      have hz : (pattern s w |>.filter fun p => p.1.1 = b).card = 0 := by
        rw [card_eq_zero, filter_eq_empty_iff]
        intro p hp hpb
        obtain ⟨e, he, rfl⟩ := mem_image.mp hp
        exact hbD (hpb ▸ hRD e he)
      rw [hz]; simp
  -- Count `|Pats| ≤ ∏ b ∈ D, Nat.descFactorial S₂.card (jb b)` via injective assignment per `b ∈ D`!
  have hcard_pats : Pats.card ≤ ∏ b ∈ D, Nat.descFactorial S₂.card (jb b) := by
    let Fiber (b : B) := { e : B × F // e ∈ R ∧ e.1 = b }
    let InjMap (b : B) := Fiber b ↪ { y : F // y ∈ S₂ }
    let toInj (g : Finset (PEdge B F)) (hg : g ∈ Pats) : ∀ b : { b : B // b ∈ D }, InjMap b.1 :=
      fun b =>
        let hw := (mem_filter.mp hg).2.1
        let w : Lift B F := hw.choose
        let s : Finset (B × F) := hw.choose_spec.choose
        have hpat : pattern s w = g := hw.choose_spec.choose_spec
        have hsR : s = R := by
          have := (mem_filter.mp hg).2.2.1
          rw [← this, ← hpat]; ext ⟨b', x'⟩; simp [pattern]
        ⟨fun e => ⟨w e.1.1 e.1.2, (mem_filter.mp hg).2.2.2 (e.1, w e.1.1 e.1.2) (by
            rw [← hpat]; exact mem_image_of_mem _ (hsR.symm ▸ e.2.1))⟩,
          fun e₁ e₂ heq => by
            apply Subtype.ext
            have hb1 : e₁.1.1 = b.1 := e₁.2.2
            have hb2 : e₂.1.1 = b.1 := e₂.2.2
            have hw_eq : w b.1 e₁.1.2 = w b.1 e₂.1.2 := by
              have hval := congrArg Subtype.val heq
              simpa [hb1, hb2] using hval
            exact Prod.ext (hb1.trans hb2.symm) ((w b.1).injective hw_eq)⟩
    have hcard_each : ∀ b : { b : B // b ∈ D }, Fintype.card (InjMap b.1) = Nat.descFactorial S₂.card (jb b.1) := by
      intro b
      have hcardF : Fintype.card (Fiber b.1) = jb b.1 := by
        unfold Fiber jb
        rw [Fintype.card_subtype]
        congr 1; ext e; simp
      have hcardS2 : Fintype.card { y : F // y ∈ S₂ } = S₂.card := Fintype.card_coe S₂
      rw [← hcardS2, ← hcardF]
      exact Fintype.card_embedding_eq
    have hinj_pats : Pats.card ≤ Fintype.card (∀ b : { b : B // b ∈ D }, InjMap b.1) := by
      have : Fintype.card { g : Finset (PEdge B F) // g ∈ Pats } ≤
          Fintype.card (∀ b : { b : B // b ∈ D }, InjMap b.1) := by
        apply Fintype.card_le_of_injective (fun g => toInj g.1 g.2)
        intro g₁ g₂ heq
        apply Subtype.ext
        have hsub : ∀ (a b : { g : Finset (PEdge B F) // g ∈ Pats }),
            toInj a.1 a.2 = toInj b.1 b.2 → a.1 ⊆ b.1 := by
          intro a b hab p hp
          have ha := (mem_filter.mp a.2).2
          have hb := (mem_filter.mp b.2).2
          let wa := ha.1.choose
          let sa := ha.1.choose_spec.choose
          have hpa : pattern sa wa = a.1 := ha.1.choose_spec.choose_spec
          have hsa : sa = R := by rw [← ha.2.1, ← hpa]; ext ⟨b', x'⟩; simp [pattern]
          let wb := hb.1.choose
          let sb := hb.1.choose_spec.choose
          have hpb : pattern sb wb = b.1 := hb.1.choose_spec.choose_spec
          have hsb : sb = R := by rw [← hb.2.1, ← hpb]; ext ⟨b', x'⟩; simp [pattern]
          have hpR : p.1 ∈ R := ha.2.1 ▸ mem_image_of_mem _ hp
          have hpD : p.1.1 ∈ D := hRD p.1 hpR
          have hwa : wa p.1.1 p.1.2 = p.2 := by
            rw [← hpa] at hp
            obtain ⟨e, _, heq'⟩ := mem_image.mp hp
            rcases Prod.mk.inj heq' with ⟨he1, he2⟩
            rw [he1] at he2; exact he2
          have hfun := congrFun (congrArg DFunLike.coe (congrFun hab ⟨p.1.1, hpD⟩)) ⟨p.1, hpR, rfl⟩
          have hval : wa p.1.1 p.1.2 = wb p.1.1 p.1.2 := congrArg Subtype.val hfun
          have hwb : wb p.1.1 p.1.2 = p.2 := hval.symm.trans hwa
          rw [← hpb]
          exact mem_image.mpr ⟨p.1, hsb.symm ▸ hpR, Prod.ext rfl hwb⟩
        exact Subset.antisymm (hsub g₁ g₂ heq) (hsub g₂ g₁ heq.symm)
      simpa [Fintype.card_coe] using this
    calc Pats.card ≤ Fintype.card (∀ b : { b : B // b ∈ D }, InjMap b.1) := hinj_pats
      _ = ∏ b : { b : B // b ∈ D }, Fintype.card (InjMap b.1) := Fintype.card_pi
      _ = ∏ b : { b : B // b ∈ D }, Nat.descFactorial S₂.card (jb b.1) :=
          prod_congr rfl fun b _ => hcard_each b
      _ = ∏ b ∈ D, Nat.descFactorial S₂.card (jb b) :=
          Finset.prod_coe_sort D (fun b => Nat.descFactorial S₂.card (jb b))
  have hsum_jb : ∑ b ∈ D, jb b = R.card := by
    have hpart := Finset.card_biUnion (s := D) (t := fun b => R.filter fun e => e.1 = b)
      (fun b₁ _ b₂ _ hne => by
        change Disjoint _ _; rw [Finset.disjoint_left]
        intro e h1 h2; exact hne ((mem_filter.mp h1).2.symm.trans (mem_filter.mp h2).2))
    have hunion : D.biUnion (fun b => R.filter fun e => e.1 = b) = R := by
      ext e; simp only [mem_biUnion, mem_filter]
      exact ⟨fun ⟨_, _, he, _⟩ => he, fun he => ⟨e.1, hRD e he, he, rfl⟩⟩
    rw [hunion] at hpart
    exact hpart.symm
  calc ∑ g ∈ Pats, patProb g
      = ∑ _g ∈ Pats, (∏ b ∈ D, (Nat.descFactorial (Fintype.card F) (jb b) : ℝ))⁻¹ :=
        sum_congr rfl hprob_const
    _ = (Pats.card : ℝ) / ∏ b ∈ D, (Nat.descFactorial (Fintype.card F) (jb b) : ℝ) := by
        rw [sum_const, nsmul_eq_mul, div_eq_mul_inv]
    _ ≤ (∏ b ∈ D, (Nat.descFactorial S₂.card (jb b) : ℝ)) /
          ∏ b ∈ D, (Nat.descFactorial (Fintype.card F) (jb b) : ℝ) := by
        apply div_le_div_of_nonneg_right _ (prod_nonneg fun _ _ => by positivity)
        exact_mod_cast hcard_pats
    _ = ∏ b ∈ D, ((Nat.descFactorial S₂.card (jb b) : ℝ) / (Nat.descFactorial (Fintype.card F) (jb b) : ℝ)) := by
        rw [Finset.prod_div_distrib]
    _ ≤ ∏ b ∈ D, ((S₂.card : ℝ) / (Fintype.card F : ℝ)) ^ (jb b) :=
        prod_le_prod_nonneg D _ _ (fun _ _ => by positivity)
          (fun b hb => descFactorial_div_le S₂.card (Fintype.card F) (jb b) hS₂ hFpos (hRS₁ b hb))
    _ = ((S₂.card : ℝ) / (Fintype.card F : ℝ)) ^ (∑ b ∈ D, jb b) := by rw [Finset.prod_pow_eq_pow_sum]
    _ = ((S₂.card : ℝ) / (Fintype.card F : ℝ)) ^ R.card := by rw [hsum_jb]

/-- Flipping source and target fiber coordinates in a pattern (for reversing orientation `dir = true`). -/
def flipPat (g : Finset (PEdge B F)) : Finset (PEdge B F) :=
  g.image fun p => ((p.1.1, p.2), p.1.2)

omit [Fintype B] [Fintype F] in
theorem flipPat_invol (g : Finset (PEdge B F)) : flipPat (flipPat g) = g := by
  ext ⟨⟨b, x⟩, y⟩
  simp [flipPat]

omit [Fintype B] [Fintype F] in
theorem flipPat_card (g : Finset (PEdge B F)) : (flipPat g).card = g.card := by
  apply card_image_of_injective
  rintro ⟨⟨b₁, x₁⟩, y₁⟩ ⟨⟨b₂, x₂⟩, y₂⟩ h
  rcases Prod.mk.inj h with ⟨h1, rfl⟩
  rcases Prod.mk.inj h1 with ⟨rfl, rfl⟩
  rfl

omit [Fintype B] [Fintype F] in
theorem flipPat_consistent {g : Finset (PEdge B F)} (hg : IsConsistent g) :
    IsConsistent (flipPat g) := by
  rcases hg with ⟨w, s, rfl⟩
  refine ⟨fun b => (w b).symm, s.image fun e => (e.1, w e.1 e.2), ?_⟩
  ext ⟨⟨b, y⟩, x⟩
  simp only [pattern, flipPat, mem_image]
  constructor
  · rintro ⟨⟨b', y'⟩, ⟨⟨b'', x''⟩, hs, h1⟩, h2⟩
    rcases Prod.mk.inj h1 with ⟨rfl, rfl⟩
    rcases Prod.mk.inj h2 with ⟨h2a, hx⟩
    rcases Prod.mk.inj h2a with ⟨rfl, rfl⟩
    have hx' : x'' = x := by simpa using hx
    subst hx'
    exact ⟨((b'', x''), w b'' x''), ⟨(b'', x''), hs, rfl⟩, rfl⟩
  · rintro ⟨⟨⟨b', x'⟩, y'⟩, ⟨⟨b'', x''⟩, hs, h1⟩, h2⟩
    rcases Prod.mk.inj h1 with ⟨h1a, rfl⟩
    rcases Prod.mk.inj h1a with ⟨rfl, rfl⟩
    rcases Prod.mk.inj h2 with ⟨h2a, rfl⟩
    rcases Prod.mk.inj h2a with ⟨rfl, rfl⟩
    exact ⟨(b'', w b'' x''), ⟨(b'', x''), hs, rfl⟩, Prod.ext rfl (by simp)⟩

theorem flipPat_prob (g : Finset (PEdge B F)) : patProb (flipPat g) = patProb g := by
  unfold patProb
  congr 1; apply prod_congr rfl; intro b _
  congr 2
  apply Finset.card_bij (fun p _ => ((p.1.1, p.2), p.1.2))
  · intro p hp
    rcases mem_filter.mp hp with ⟨hpf, hpb⟩
    obtain ⟨q, hqg, rfl⟩ := mem_image.mp hpf
    exact mem_filter.mpr ⟨hqg, hpb⟩
  · rintro ⟨⟨b₁, x₁⟩, y₁⟩ _ ⟨⟨b₂, x₂⟩, y₂⟩ _ h
    rcases Prod.mk.inj h with ⟨h1, rfl⟩
    rcases Prod.mk.inj h1 with ⟨rfl, rfl⟩
    rfl
  · intro q hq
    rcases mem_filter.mp hq with ⟨hqg, hqb⟩
    exact ⟨((q.1.1, q.2), q.1.2), mem_filter.mpr ⟨mem_image_of_mem _ hqg, hqb⟩, rfl⟩

/-- Single `(a₁, a₂)` expansion weight bound: at most `n^(-35)` for `L ≥ 5000`. -/
theorem expansion_pair_bound (L a₁ a₂ : ℕ) (hL : 5000 ≤ L) (ha1 : 1 ≤ a₁) (ha12 : a₁ ≤ a₂)
    (hsum : a₁ + a₂ ≤ 2 ^ L) (hratio : 100 * a₂ ≤ 103 * a₁) :
    let n : ℝ := ((2 ^ L : ℕ) : ℝ)
    ((2 ^ L).choose a₁ : ℝ) * ((2 ^ L).choose a₂ : ℝ) * ((100 * a₁).choose (99 * a₁) : ℝ) *
      ((a₂ : ℝ) / n) ^ (99 * a₁) * Real.exp ((99 * a₁ : ℝ) / 1000) ≤
      n ^ (-(35 : ℝ)) := by
  intro n
  have hn_pos : 0 < n := by dsimp [n]; positivity
  have ha1_pos : (0 : ℝ) < (a₁ : ℝ) := by exact_mod_cast ha1
  have ha2_pos : (0 : ℝ) < (a₂ : ℝ) := by exact_mod_cast (by omega : 0 < a₂)
  have h2a1 : 2 * (a₁ : ℝ) ≤ n := by
    have : 2 * a₁ ≤ 2 ^ L := by omega
    dsimp only [n]; exact_mod_cast this
  have hna1_ge2 : (2 : ℝ) ≤ n / (a₁ : ℝ) := (le_div_iff₀ ha1_pos).mpr (by linarith)
  have ha1n_le_half : (a₁ : ℝ) / n ≤ 1 / 2 := (div_le_iff₀ hn_pos).mpr (by linarith)
  have h103 : (a₂ : ℝ) ≤ (103 / 100 : ℝ) * (a₁ : ℝ) := by
    have : (100 : ℝ) * (a₂ : ℝ) ≤ 103 * (a₁ : ℝ) := by exact_mod_cast hratio
    linarith
  have hc1 : ((2 ^ L).choose a₁ : ℝ) ≤ (Real.exp 1 * n / (a₁ : ℝ)) ^ a₁ :=
    choose_le_exp_div_pow (2 ^ L) a₁ ha1
  have hc2 : ((2 ^ L).choose a₂ : ℝ) ≤ (Real.exp 1 * n / (a₁ : ℝ)) ^ a₂ := by
    have h1 := choose_le_exp_div_pow (2 ^ L) a₂ (by omega)
    have h2 : Real.exp 1 * n / (a₂ : ℝ) ≤ Real.exp 1 * n / (a₁ : ℝ) :=
      div_le_div_of_nonneg_left (by positivity) ha1_pos (by exact_mod_cast ha12)
    exact h1.trans (pow_le_pow_left₀ (by positivity) h2 a₂)
  have hc3 : ((100 * a₁).choose (99 * a₁) : ℝ) ≤ (100 * Real.exp 1) ^ a₁ := by
    rw [show 99 * a₁ = 100 * a₁ - a₁ by omega, Nat.choose_symm (by omega)]
    have h1 := choose_le_exp_div_pow (100 * a₁) a₁ ha1
    convert h1 using 2
    push_cast; field_simp [ha1_pos.ne']
  have hbase_ge1 : 1 ≤ Real.exp 1 * n / (a₁ : ℝ) := by
    have : (1 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have h1 : (a₁ : ℝ) ≤ Real.exp 1 * n := by nlinarith
    exact (one_le_div ha1_pos).mpr h1
  have hc12 : ((2 ^ L).choose a₁ : ℝ) * ((2 ^ L).choose a₂ : ℝ) ≤
      (Real.exp (203 / 100 : ℝ) * (n / (a₁ : ℝ)) ^ (203 / 100 : ℝ)) ^ a₁ := by
    calc ((2 ^ L).choose a₁ : ℝ) * ((2 ^ L).choose a₂ : ℝ)
        ≤ (Real.exp 1 * n / (a₁ : ℝ)) ^ a₁ * (Real.exp 1 * n / (a₁ : ℝ)) ^ a₂ :=
          mul_le_mul hc1 hc2 (by positivity) (by positivity)
      _ = (Real.exp 1 * n / (a₁ : ℝ)) ^ (a₁ + a₂) := (pow_add _ _ _).symm
      _ = (Real.exp 1 * n / (a₁ : ℝ)) ^ ((a₁ + a₂ : ℕ) : ℝ) := (Real.rpow_natCast _ _).symm
      _ ≤ (Real.exp 1 * n / (a₁ : ℝ)) ^ ((203 / 100 : ℝ) * (a₁ : ℝ)) := by
          apply Real.rpow_le_rpow_of_exponent_le hbase_ge1
          push_cast; linarith
      _ = ((Real.exp 1 * (n / (a₁ : ℝ))) ^ (203 / 100 : ℝ)) ^ a₁ := by
          rw [mul_div_assoc, Real.rpow_mul (by positivity), Real.rpow_natCast]
      _ = (Real.exp (203 / 100 : ℝ) * (n / (a₁ : ℝ)) ^ (203 / 100 : ℝ)) ^ a₁ := by
          rw [Real.mul_rpow (Real.exp_pos 1).le (by positivity), ← Real.exp_mul, one_mul]
  have ha2n : ((a₂ : ℝ) / n) ^ (99 * a₁) ≤ ((103 / 100 : ℝ) ^ 99 * ((a₁ : ℝ) / n) ^ 99) ^ a₁ := by
    rw [pow_mul]
    apply pow_le_pow_left₀ (by positivity)
    rw [← mul_pow]
    apply pow_le_pow_left₀ (by positivity)
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right h103 hn_pos.le
  have hexp : Real.exp ((99 * a₁ : ℝ) / 1000) = (Real.exp (99 / 1000 : ℝ)) ^ a₁ := by
    rw [show (99 * (a₁ : ℝ)) / 1000 = (a₁ : ℝ) * (99 / 1000 : ℝ) by ring, Real.exp_nat_mul]
  -- Step 1: Bound entire product by `(a₁ / n) ^ (70 * a₁)`
  have h70 : ((2 ^ L).choose a₁ : ℝ) * ((2 ^ L).choose a₂ : ℝ) * ((100 * a₁).choose (99 * a₁) : ℝ) *
      ((a₂ : ℝ) / n) ^ (99 * a₁) * Real.exp ((99 * a₁ : ℝ) / 1000) ≤
      ((a₁ : ℝ) / n) ^ (70 * a₁) := by
    have hstep1 : ((2 ^ L).choose a₁ : ℝ) * ((2 ^ L).choose a₂ : ℝ) * ((100 * a₁).choose (99 * a₁) : ℝ) *
        ((a₂ : ℝ) / n) ^ (99 * a₁) * Real.exp ((99 * a₁ : ℝ) / 1000) ≤
        (Real.exp (203 / 100 : ℝ) * (100 * Real.exp 1) * (103 / 100 : ℝ) ^ 99 *
          Real.exp (99 / 1000 : ℝ) * ((n / (a₁ : ℝ)) ^ (203 / 100 : ℝ) * ((a₁ : ℝ) / n) ^ 99)) ^ a₁ := by
      rw [hexp]
      have p1 : ((2 ^ L).choose a₁ : ℝ) * ((2 ^ L).choose a₂ : ℝ) * ((100 * a₁).choose (99 * a₁) : ℝ) ≤
          (Real.exp (203 / 100 : ℝ) * (n / (a₁ : ℝ)) ^ (203 / 100 : ℝ)) ^ a₁ * (100 * Real.exp 1) ^ a₁ :=
        mul_le_mul hc12 hc3 (by positivity) (by positivity)
      have p2 := mul_le_mul p1 ha2n (by positivity) (by positivity)
      have p3 := mul_le_mul_of_nonneg_right p2 (by positivity : (0 : ℝ) ≤ (Real.exp (99 / 1000 : ℝ)) ^ a₁)
      refine p3.trans_eq ?_
      simp only [← mul_pow]; congr 1; ring
    have hinner : Real.exp (203 / 100 : ℝ) * (100 * Real.exp 1) * (103 / 100 : ℝ) ^ 99 *
        Real.exp (99 / 1000 : ℝ) * ((n / (a₁ : ℝ)) ^ (203 / 100 : ℝ) * ((a₁ : ℝ) / n) ^ 99) ≤
        ((a₁ : ℝ) / n) ^ 70 := by
      have hconst := expansion_const_bound
      have h26 : (2 : ℝ) ^ 26 ≤ (n / (a₁ : ℝ)) ^ 26 := pow_le_pow_left₀ (by norm_num) hna1_ge2 26
      have hconst2 : Real.exp (203 / 100 : ℝ) * (100 * Real.exp 1) * (103 / 100 : ℝ) ^ 99 *
          Real.exp (99 / 1000 : ℝ) ≤ (n / (a₁ : ℝ)) ^ (26 : ℝ) := by
        rw [show (26 : ℝ) = ((26 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        exact hconst.trans h26
      have hinv : n / (a₁ : ℝ) = ((a₁ : ℝ) / n)⁻¹ := (inv_div (a₁ : ℝ) n).symm
      have hcomb : (n / (a₁ : ℝ)) ^ (26 : ℝ) * ((n / (a₁ : ℝ)) ^ (203 / 100 : ℝ) * ((a₁ : ℝ) / n) ^ 99) ≤
          ((a₁ : ℝ) / n) ^ 70 := by
        rw [hinv, Real.inv_rpow (by positivity), Real.inv_rpow (by positivity),
          ← Real.rpow_neg (by positivity), ← Real.rpow_neg (by positivity),
          ← Real.rpow_natCast _ 99, ← Real.rpow_add (by positivity),
          ← Real.rpow_add (by positivity), ← Real.rpow_natCast _ 70]
        apply Real.rpow_le_rpow_of_exponent_ge (by positivity) (by linarith)
        norm_num
      exact (mul_le_mul_of_nonneg_right hconst2 (by positivity)).trans hcomb
    calc _ ≤ _ := hstep1
      _ ≤ (((a₁ : ℝ) / n) ^ 70) ^ a₁ := pow_le_pow_left₀ (by positivity) hinner a₁
      _ = ((a₁ : ℝ) / n) ^ (70 * a₁) := (pow_mul _ _ _).symm
  -- Step 2: `((a₁ / n)^(70 * a₁)) ≤ n^(-35)` by splitting at `a₁^2 ≤ 2^L` vs `2^L < a₁^2`
  refine h70.trans ?_
  by_cases hsq : a₁ * a₁ ≤ 2 ^ L
  · have hsqR : ((a₁ : ℝ) / n) ^ 2 ≤ n⁻¹ := by
      rw [div_pow, inv_eq_one_div, div_le_div_iff₀ (by positivity) hn_pos]
      have : (a₁ : ℝ) * (a₁ : ℝ) ≤ n := by dsimp only [n]; exact_mod_cast hsq
      nlinarith
    calc ((a₁ : ℝ) / n) ^ (70 * a₁)
        ≤ ((a₁ : ℝ) / n) ^ 70 :=
          pow_le_pow_of_le_one (by positivity) (by linarith) (by omega)
      _ = (((a₁ : ℝ) / n) ^ 2) ^ 35 := by rw [← pow_mul]
      _ ≤ (n⁻¹) ^ 35 := pow_le_pow_left₀ (by positivity) hsqR 35
      _ = n ^ (-(35 : ℝ)) := by
          rw [show (-(35 : ℝ)) = -((35 : ℕ) : ℝ) by norm_num, Real.rpow_neg hn_pos.le,
            Real.rpow_natCast, inv_pow]
  · push Not at hsq
    have ha1_ge : L ≤ a₁ := by
      let q := L / 2
      have hq8 : 8 ≤ q := by omega
      have h2q : 2 ^ q ≤ a₁ := by
        by_contra! hlt
        have h1 : a₁ * a₁ < 2 ^ q * 2 ^ q := Nat.mul_lt_mul'' hlt hlt
        have h2 : 2 ^ q * 2 ^ q ≤ 2 ^ L := by
          rw [← pow_add]; exact Nat.pow_le_pow_right (by norm_num) (by omega)
        omega
      have hqle : L ≤ 2 ^ q := by
        have := twenty_mul_le_two_pow q hq8; omega
      omega
    have h70L : 35 * L ≤ 70 * a₁ := by omega
    calc ((a₁ : ℝ) / n) ^ (70 * a₁)
        ≤ (1 / 2 : ℝ) ^ (70 * a₁) := pow_le_pow_left₀ (by positivity) ha1n_le_half _
      _ ≤ (1 / 2 : ℝ) ^ (35 * L) := pow_le_pow_of_le_one (by norm_num) (by norm_num) h70L
      _ = n ^ (-(35 : ℝ)) := by
          rw [show (-(35 : ℝ)) = -((35 : ℕ) : ℝ) by norm_num, Real.rpow_neg hn_pos.le,
            Real.rpow_natCast]
          dsimp [n]
          rw [one_div, inv_pow, mul_comm 35 L, pow_mul]
          norm_cast

/-- Expansion tilted weight touching any single lifted vertex `v₀` is at most `1/8000` for `L ≥ 5000`. -/
theorem expansion_load_le (L : ℕ) (hL : 5000 ≤ L) (hF : Fintype.card F = 2 ^ L) (v₀ : V × F) :
    ∑ g ∈ univ.filter (fun g : Finset (PEdge B F) => G.IsExpansionPat g ∧ v₀ ∈ G.pVerts g),
      patProb g * Real.exp ((g.card : ℝ) / 1000) ≤ 1 / 8000 := by
  let n : ℕ := Fintype.card F
  have hn_eq : n = 2 ^ L := hF
  have hn_pos : 0 < n := by rw [hn_eq]; positivity
  -- Collect all designated bundles `D` touching `v₀.1`
  let Bundles : Finset (Finset B) :=
    univ.filter fun D : Finset B => G.designated D ∧ ∃ b ∈ D, G.src b = v₀.1 ∨ G.dst b = v₀.1
  have hBundles_card : Bundles.card ≤ 200 := by
    by_cases hBne : Bundles.Nonempty
    · obtain ⟨D₀, hD₀⟩ := hBne
      obtain ⟨b₀, _, _⟩ := (mem_filter.mp hD₀).2.2
      have hinj : Bundles.card ≤ (univ.filter fun b : B => G.src b = v₀.1 ∨ G.dst b = v₀.1).card := by
        have hchoose : ∀ D ∈ Bundles, ∃ b ∈ D, G.src b = v₀.1 ∨ G.dst b = v₀.1 :=
          fun D hD => (mem_filter.mp hD).2.2
        apply card_le_card_of_injOn (fun D => if h : D ∈ Bundles then (hchoose D h).choose else b₀)
        · intro D hD
          rw [Finset.mem_coe] at hD
          dsimp only; simp only [hD, dite_true]
          exact mem_filter.mpr ⟨mem_univ _, (hchoose D hD).choose_spec.2⟩
        · intro D₁ hD₁ D₂ hD₂ heq
          rw [Finset.mem_coe] at hD₁ hD₂
          dsimp only at heq; simp only [hD₁, hD₂, dite_true] at heq
          by_contra hne
          have hdisj := G.des_disjoint D₁ D₂ (mem_filter.mp hD₁).2.1 (mem_filter.mp hD₂).2.1 hne
          exact disjoint_left.mp hdisj (hchoose D₁ hD₁).choose_spec.1 (heq ▸ (hchoose D₂ hD₂).choose_spec.1)
      exact hinj.trans (G.deg_le v₀.1)
    · rw [not_nonempty_iff_eq_empty.mp hBne, card_empty]; omega
  -- For fixed `(D, dir, a₁, a₂)` with `G.designated D`, sum of tilted weights over matching patterns is `≤ n^(-35)`!
  let validPairs : Finset (ℕ × ℕ) :=
    (Finset.Icc 1 n ×ˢ Finset.Icc 1 n).filter fun p =>
      p.1 ≤ p.2 ∧ p.1 + p.2 ≤ n ∧ 100 * p.2 ≤ 103 * p.1
  have hvp_card : validPairs.card ≤ n * n := by
    calc validPairs.card ≤ (Finset.Icc 1 n ×ˢ Finset.Icc 1 n).card := card_le_card (filter_subset _ _)
      _ = n * n := by simp [card_product]
  let Slice (D : Finset B) (dir : Bool) (a₁ a₂ : ℕ) : Finset (Finset (PEdge B F)) :=
    univ.filter fun g : Finset (PEdge B F) =>
      IsConsistent g ∧ g.card = 99 * a₁ ∧
      ∃ S₁ S₂ : Finset F, S₁.card = a₁ ∧ S₂.card = a₂ ∧
        ∀ p ∈ g, p.1.1 ∈ D ∧ (if dir then p.2 ∈ S₁ ∧ p.1.2 ∈ S₂ else p.1.2 ∈ S₁ ∧ p.2 ∈ S₂)
  have hslice_dir_false : ∀ D ∈ Bundles, ∀ p ∈ validPairs,
      ∑ g ∈ Slice D false p.1 p.2, patProb g * Real.exp ((g.card : ℝ) / 1000) ≤
        ((n : ℝ) ^ (-(35 : ℝ))) := by
    intro D hD ⟨a₁, a₂⟩ hp
    have hDdes : G.designated D := (mem_filter.mp hD).2.1
    have hDcard : D.card = 100 := G.des_size D hDdes
    rcases mem_filter.mp hp with ⟨hmem, ha12, hsum, hratio⟩
    rcases mem_product.mp hmem with ⟨ha1_mem, ha2_mem⟩
    have ha1 : 1 ≤ a₁ := (mem_Icc.mp ha1_mem).1
    -- Cover `Slice D false a₁ a₂` by `(S₁, S₂, R)` with `|S₁| = a₁, |S₂| = a₂, R ⊆ D ×ˢ S₁, |R| = 99 * a₁`
    let Sets1 := (univ : Finset F).powersetCard a₁
    let Sets2 := (univ : Finset F).powersetCard a₂
    let RowSets (S₁ : Finset F) := (D ×ˢ S₁).powersetCard (99 * a₁)
    let SubSlice (S₁ S₂ : Finset F) (R : Finset (B × F)) :=
      univ.filter fun g : Finset (PEdge B F) =>
        IsConsistent g ∧ g.image Prod.fst = R ∧ ∀ p ∈ g, p.2 ∈ S₂
    have hcover : Slice D false a₁ a₂ ⊆
        Sets1.biUnion fun S₁ => Sets2.biUnion fun S₂ => (RowSets S₁).biUnion fun R => SubSlice S₁ S₂ R := by
      intro g hg
      rcases (mem_filter.mp hg).2 with ⟨hcon, hcard, S₁, S₂, hS1, hS2, hall⟩
      refine mem_biUnion.mpr ⟨S₁, mem_powersetCard.mpr ⟨subset_univ _, hS1⟩,
        mem_biUnion.mpr ⟨S₂, mem_powersetCard.mpr ⟨subset_univ _, hS2⟩,
        mem_biUnion.mpr ⟨g.image Prod.fst, ?_, mem_filter.mpr ⟨mem_univ _, hcon, rfl, fun p hp => (hall p hp).2.2⟩⟩⟩⟩
      apply mem_powersetCard.mpr
      refine ⟨?_, ?_⟩
      · intro e he
        obtain ⟨p, hp, rfl⟩ := mem_image.mp he
        exact mem_product.mpr ⟨(hall p hp).1, (hall p hp).2.1⟩
      · rcases hcon with ⟨w, s, rfl⟩
        have himg : (pattern s w).image Prod.fst = s := by ext ⟨b', x'⟩; simp [pattern]
        rw [himg, ← pattern_card s w, hcard]
    have hbound : ∑ g ∈ Slice D false a₁ a₂, patProb g * Real.exp ((g.card : ℝ) / 1000) ≤
        ∑ S₁ ∈ Sets1, ∑ S₂ ∈ Sets2, ∑ R ∈ RowSets S₁,
          ∑ g ∈ SubSlice S₁ S₂ R, patProb g * Real.exp ((99 * a₁ : ℝ) / 1000) := by
      calc ∑ g ∈ Slice D false a₁ a₂, patProb g * Real.exp ((g.card : ℝ) / 1000)
          = ∑ g ∈ Slice D false a₁ a₂, patProb g * Real.exp ((99 * a₁ : ℝ) / 1000) := by
            apply sum_congr rfl; intro g hg
            rw [(mem_filter.mp hg).2.2.1]; push_cast; rfl
        _ ≤ ∑ g ∈ Sets1.biUnion (fun S₁ => Sets2.biUnion (fun S₂ => (RowSets S₁).biUnion (fun R => SubSlice S₁ S₂ R))),
              patProb g * Real.exp ((99 * a₁ : ℝ) / 1000) :=
            sum_le_sum_of_subset_of_nonneg hcover fun g _ _ => by unfold patProb; positivity
        _ ≤ ∑ S₁ ∈ Sets1, ∑ S₂ ∈ Sets2, ∑ R ∈ RowSets S₁,
              ∑ g ∈ SubSlice S₁ S₂ R, patProb g * Real.exp ((99 * a₁ : ℝ) / 1000) := by
            refine (sum_biUnion_le_nonneg _ _ _ fun g => by unfold patProb; positivity).trans ?_
            apply sum_le_sum; intro S₁ _
            refine (sum_biUnion_le_nonneg _ _ _ fun g => by unfold patProb; positivity).trans ?_
            apply sum_le_sum; intro S₂ _
            exact sum_biUnion_le_nonneg _ _ _ fun g => by unfold patProb; positivity
    calc ∑ g ∈ Slice D false a₁ a₂, patProb g * Real.exp ((g.card : ℝ) / 1000)
        ≤ ∑ S₁ ∈ Sets1, ∑ S₂ ∈ Sets2, ∑ R ∈ RowSets S₁,
            ((a₂ : ℝ) / (n : ℝ)) ^ (99 * a₁) * Real.exp ((99 * a₁ : ℝ) / 1000) := by
          refine hbound.trans ?_
          apply sum_le_sum; intro S₁ hS₁
          have hS1c : S₁.card = a₁ := (mem_powersetCard.mp hS₁).2
          apply sum_le_sum; intro S₂ hS₂
          have hS2c : S₂.card = a₂ := (mem_powersetCard.mp hS₂).2
          apply sum_le_sum; intro R hR
          rcases mem_powersetCard.mp hR with ⟨hRsub, hRcard⟩
          rw [← sum_mul]
          apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
          have hsub_le := sum_patProb_fixed_rows_le D S₁ S₂ R
            (fun e he => (mem_product.mp (hRsub he)).1)
            (by omega) (by rw [hS2c]; omega) hn_pos
            (fun b _ => by
              calc (R.filter fun e => e.1 = b).card
                  ≤ ((D ×ˢ S₁).filter fun e => e.1 = b).card := card_le_card (filter_subset_filter _ hRsub)
                _ ≤ S₁.card := by
                    apply card_le_card_of_injOn Prod.snd
                    · intro e he; exact (mem_product.mp (mem_filter.mp he).1).2
                    · intro e₁ h1 e₂ h2 hsnd
                      exact Prod.ext ((mem_filter.mp h1).2.trans (mem_filter.mp h2).2.symm) hsnd
                _ ≤ n := by omega)
          rwa [hS2c, hRcard] at hsub_le
      _ = ((n.choose a₁ : ℝ) * (n.choose a₂ : ℝ) * ((100 * a₁).choose (99 * a₁) : ℝ)) *
            ((a₂ : ℝ) / (n : ℝ)) ^ (99 * a₁) * Real.exp ((99 * a₁ : ℝ) / 1000) := by
          have hcardR : ∀ S₁ ∈ Sets1, (RowSets S₁).card = (100 * a₁).choose (99 * a₁) := by
            intro S₁ hS₁
            simp [RowSets, card_powersetCard, card_product, hDcard, (mem_powersetCard.mp hS₁).2]
          simp only [sum_const, nsmul_eq_mul]
          have h1 : ∀ S₁ ∈ Sets1, (Sets2.card : ℝ) * ((RowSets S₁).card : ℝ) *
              (((a₂ : ℝ) / (n : ℝ)) ^ (99 * a₁) * Real.exp ((99 * a₁ : ℝ) / 1000)) =
              (n.choose a₂ : ℝ) * ((100 * a₁).choose (99 * a₁) : ℝ) *
                (((a₂ : ℝ) / (n : ℝ)) ^ (99 * a₁) * Real.exp ((99 * a₁ : ℝ) / 1000)) := by
            intro S₁ hS₁
            rw [hcardR S₁ hS₁]
            simp [Sets2, card_powersetCard, n]
          have h2 : ∑ S₁ ∈ Sets1, ((Sets2.card : ℝ) * (((RowSets S₁).card : ℝ) *
              (((a₂ : ℝ) / (n : ℝ)) ^ (99 * a₁) * Real.exp ((99 * a₁ : ℝ) / 1000)))) =
              (Sets1.card : ℝ) * ((n.choose a₂ : ℝ) * ((100 * a₁).choose (99 * a₁) : ℝ) *
                (((a₂ : ℝ) / (n : ℝ)) ^ (99 * a₁) * Real.exp ((99 * a₁ : ℝ) / 1000))) := by
            rw [← nsmul_eq_mul, ← sum_const]
            apply sum_congr rfl; intro S₁ hS₁
            rw [← mul_assoc, h1 S₁ hS₁]
          rw [h2]
          simp only [Sets1, card_powersetCard, card_univ]
          change (n.choose a₁ : ℝ) * ((n.choose a₂ : ℝ) * ((100 * a₁).choose (99 * a₁) : ℝ) *
              (((a₂ : ℝ) / (n : ℝ)) ^ (99 * a₁) * Real.exp ((99 * a₁ : ℝ) / 1000))) = _
          ring
      _ ≤ (n : ℝ) ^ (-(35 : ℝ)) := by
          have := expansion_pair_bound L a₁ a₂ hL ha1 ha12 (hn_eq ▸ hsum) hratio
          simpa only [hn_eq] using this
  have hslice_dir_true : ∀ D ∈ Bundles, ∀ p ∈ validPairs,
      ∑ g ∈ Slice D true p.1 p.2, patProb g * Real.exp ((g.card : ℝ) / 1000) ≤
        ((n : ℝ) ^ (-(35 : ℝ))) := by
    intro D hD p hp
    have hbij : ∑ g ∈ Slice D true p.1 p.2, patProb g * Real.exp ((g.card : ℝ) / 1000) =
        ∑ g ∈ Slice D false p.1 p.2, patProb g * Real.exp ((g.card : ℝ) / 1000) := by
      apply Finset.sum_bij (fun g _ => flipPat g)
      · intro g hg
        rcases (mem_filter.mp hg).2 with ⟨hcon, hcard, S₁, S₂, hS1, hS2, hall⟩
        refine mem_filter.mpr ⟨mem_univ _, flipPat_consistent hcon, by rw [flipPat_card, hcard],
          S₁, S₂, hS1, hS2, fun q hq => ?_⟩
        obtain ⟨r, hr, rfl⟩ := mem_image.mp hq
        exact ⟨(hall r hr).1, (hall r hr).2.1, (hall r hr).2.2⟩
      · intro g₁ _ g₂ _ heq
        rw [← flipPat_invol g₁, ← flipPat_invol g₂, heq]
      · intro g hg
        rcases (mem_filter.mp hg).2 with ⟨hcon, hcard, S₁, S₂, hS1, hS2, hall⟩
        refine ⟨flipPat g, mem_filter.mpr ⟨mem_univ _, flipPat_consistent hcon, by rw [flipPat_card, hcard],
          S₁, S₂, hS1, hS2, fun q hq => ?_⟩, flipPat_invol g⟩
        obtain ⟨r, hr, rfl⟩ := mem_image.mp hq
        exact ⟨(hall r hr).1, (hall r hr).2.1, (hall r hr).2.2⟩
      · intro g _
        rw [flipPat_prob, flipPat_card]
    rw [hbij]
    exact hslice_dir_false D hD p hp
  -- Cover all expansion patterns touching `v₀` by `(D ∈ Bundles, dir ∈ Bool, p ∈ validPairs)`
  let All := univ.filter fun g : Finset (PEdge B F) => G.IsExpansionPat g ∧ v₀ ∈ G.pVerts g
  have hcover_all : All ⊆
      Bundles.biUnion fun D => (univ : Finset Bool).biUnion fun dir =>
        validPairs.biUnion fun p => Slice D dir p.1 p.2 := by
    intro g hg
    rcases (mem_filter.mp hg).2 with ⟨⟨hcon, D, hDdes, dir, S₁, S₂, ha1, ha12, hsum, hratio, hcard, hall⟩, hv0⟩
    have hDin : D ∈ Bundles := by
      apply mem_filter.mpr; refine ⟨mem_univ _, hDdes, ?_⟩
      rcases mem_union.mp hv0 with h | h <;> obtain ⟨q, hqg, hqe⟩ := mem_image.mp h
      · exact ⟨q.1.1, (hall q hqg).1, Or.inl (congrArg Prod.fst hqe)⟩
      · exact ⟨q.1.1, (hall q hqg).1, Or.inr (congrArg Prod.fst hqe)⟩
    have hpin : (S₁.card, S₂.card) ∈ validPairs := by
      refine mem_filter.mpr ⟨mem_product.mpr ⟨mem_Icc.mpr ⟨ha1, by omega⟩, mem_Icc.mpr ⟨by omega, by omega⟩⟩,
        ha12, hsum, hratio⟩
    exact mem_biUnion.mpr ⟨D, hDin, mem_biUnion.mpr ⟨dir, mem_univ _,
      mem_biUnion.mpr ⟨(S₁.card, S₂.card), hpin, mem_filter.mpr ⟨mem_univ _, hcon, hcard, S₁, S₂, rfl, rfl, hall⟩⟩⟩⟩
  calc ∑ g ∈ All, patProb g * Real.exp ((g.card : ℝ) / 1000)
      ≤ ∑ D ∈ Bundles, ∑ dir : Bool, ∑ p ∈ validPairs,
          ∑ g ∈ Slice D dir p.1 p.2, patProb g * Real.exp ((g.card : ℝ) / 1000) := by
        refine (sum_le_sum_of_subset_of_nonneg hcover_all fun _ _ _ => by unfold patProb; positivity).trans ?_
        refine (sum_biUnion_le_nonneg _ _ _ fun _ => by unfold patProb; positivity).trans ?_
        apply sum_le_sum; intro D _
        refine (sum_biUnion_le_nonneg _ _ _ fun _ => by unfold patProb; positivity).trans ?_
        apply sum_le_sum; intro dir _
        exact sum_biUnion_le_nonneg _ _ _ fun _ => by unfold patProb; positivity
    _ ≤ ∑ D ∈ Bundles, ∑ _dir : Bool, ∑ _p ∈ validPairs, ((n : ℝ) ^ (-(35 : ℝ))) := by
        apply sum_le_sum; intro D hD
        apply sum_le_sum; intro dir _
        apply sum_le_sum; intro p hp
        cases dir
        · exact hslice_dir_false D hD p hp
        · exact hslice_dir_true D hD p hp
    _ = (Bundles.card : ℝ) * 2 * (validPairs.card : ℝ) * ((n : ℝ) ^ (-(35 : ℝ))) := by
        simp only [sum_const, card_univ, Fintype.card_bool, nsmul_eq_mul, Nat.cast_ofNat]; ring
    _ ≤ 200 * 2 * ((n : ℝ) * (n : ℝ)) * ((n : ℝ) ^ (-(35 : ℝ))) := by
        have hB : (Bundles.card : ℝ) ≤ 200 := by exact_mod_cast hBundles_card
        have hV : (validPairs.card : ℝ) ≤ (n : ℝ) * (n : ℝ) := by exact_mod_cast hvp_card
        have hpos : (0 : ℝ) ≤ (n : ℝ) ^ (-(35 : ℝ)) := by positivity
        have hBV : (Bundles.card : ℝ) * (validPairs.card : ℝ) ≤ 200 * ((n : ℝ) * (n : ℝ)) :=
          mul_le_mul hB hV (Nat.cast_nonneg _) (by norm_num)
        nlinarith [mul_le_mul_of_nonneg_right hBV hpos]
    _ = 400 / ((n : ℝ) ^ 33) := by
        have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn_pos
        rw [show (-(35 : ℝ)) = -((35 : ℕ) : ℝ) by norm_num, Real.rpow_neg hnR.le, Real.rpow_natCast]
        field_simp [hnR.ne']; ring
    _ ≤ 1 / 8000 := by
        have h220 : (3200000 : ℝ) ≤ (n : ℝ) ^ 33 := by
          have : 3200000 ≤ (2 ^ L) ^ 33 := by
            have h1 : 2 ^ 22 ≤ 2 ^ L := Nat.pow_le_pow_right (by norm_num) (by omega)
            have h2 : 3200000 ≤ 2 ^ 22 := by norm_num
            have h3 : 2 ^ L ≤ (2 ^ L) ^ 33 := Nat.le_self_pow (by norm_num) _
            omega
          rw [hn_eq]; exact_mod_cast this
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        linarith

/-! ### Unconditional Lemma 6.1 (`lem:lift`, Uniform lift) -/

private theorem sparsity_of_no_pat (L : ℕ) (hL : 5000 ≤ L) (w : Lift B F)
    (hno_sp : ∀ g : Finset (PEdge B F), G.IsSparsityPat L g → ¬ (∀ p ∈ g, w p.1.1 p.1.2 = p.2)) :
    ∀ U : Finset (V × F), U.Nonempty → cap U →
      L * (G.induced w U).card ≤ (L + 4096) * (U.card - 1) := by
  intro U
  induction hn : U.card using Nat.strong_induction_on generalizing U with
  | h m ih =>
    intro hUne hUcap
    by_cases hU1 : U.card ≤ 1
    · have hemp : G.induced w U = ∅ := by
        rw [eq_empty_iff_forall_notMem]
        intro e he
        rcases (mem_filter.mp he).2 with ⟨h1, h2⟩
        have heq : G.first e = G.last w e := Finset.card_le_one.mp hU1 _ h1 _ h2
        exact G.loopless e.1 (congrArg Prod.fst heq)
      simp [hemp]
    · let E_U := pattern (G.induced w U) w
      have hEU_card : E_U.card = (G.induced w U).card := pattern_card _ _
      have hEU_in : ∀ p ∈ E_U, G.eSrc p ∈ U ∧ G.eDst p ∈ U := by
        intro p hp
        obtain ⟨e, he, rfl⟩ := mem_image.mp hp
        exact (mem_filter.mp he).2
      by_cases hconn : ∀ x ∈ U, ∀ y ∈ U, (G.edgeGraph E_U).Reachable x y
      · by_contra! hviol
        obtain ⟨v₀, hv₀⟩ := hUne
        obtain ⟨T, hTsub, hTcard, _, hTconn, hTpV, _⟩ :=
          G.exists_dfs_spanning_tree U E_U hEU_in hconn v₀ hv₀
        let j := 4096 * (U.card - 1) / L + 1
        have hrem_card : j ≤ (E_U \ T).card := by
          rw [card_sdiff, inter_eq_left.mpr hTsub, hEU_card]
          have hdiv : L * (4096 * (U.card - 1) / L) ≤ 4096 * (U.card - 1) := Nat.mul_div_le _ _
          have h1 : L * (U.card - 1 + j) ≤ (L + 4096) * (U.card - 1) + L := by
            dsimp only [j]; nlinarith
          have : U.card - 1 + j ≤ (G.induced w U).card := by
            by_contra! hlt
            have : L * (G.induced w U).card ≤ L * (U.card - 1 + (j - 1)) := Nat.mul_le_mul_left L (by omega)
            have hdiv2 : 4096 * (U.card - 1) < L * j := by
              have := Nat.div_add_mod (4096 * (U.card - 1)) L
              have := Nat.mod_lt (4096 * (U.card - 1)) (show 0 < L by omega)
              dsimp only [j]; nlinarith
            have h2 : L * (U.card - 1 + (j - 1)) = L * (U.card - 1) + L * (4096 * (U.card - 1) / L) := by
              rw [mul_add]; congr 2
            rw [← hn] at hviol
            nlinarith
          omega
        obtain ⟨X, hXsub, hXcard⟩ := Finset.exists_subset_card_eq hrem_card
        let g := T ∪ X
        have hgsub : g ⊆ E_U := union_subset hTsub (hXsub.trans sdiff_subset)
        have hdisjTX : Disjoint T X := disjoint_sdiff.mono_right hXsub
        have hgcard : g.card = (U.card - 1) + j := by
          rw [card_union_of_disjoint hdisjTX, hXcard]; omega
        have hgpV : G.pVerts g = U := by
          apply Subset.antisymm
          · intro x hx
            rcases mem_union.mp hx with h | h <;> obtain ⟨p, hp, rfl⟩ := mem_image.mp h
            · exact (hEU_in p (hgsub hp)).1
            · exact (hEU_in p (hgsub hp)).2
          · rw [← hTpV (by omega)]
            intro x hx
            rcases mem_union.mp hx with h | h <;> obtain ⟨p, hp, rfl⟩ := mem_image.mp h
            · exact mem_union_left _ (mem_image_of_mem _ (mem_union_left _ hp))
            · exact mem_union_right _ (mem_image_of_mem _ (mem_union_left _ hp))
        have hgcon : IsConsistent g := by
          refine ⟨w, g.image Prod.fst, ?_⟩
          ext p; simp only [pattern, mem_image]
          constructor
          · rintro ⟨e, ⟨q, hqg, rfl⟩, rfl⟩
            obtain ⟨e', _, he'⟩ := mem_image.mp (hgsub hqg)
            rcases Prod.mk.inj he' with ⟨he1, he2⟩
            have hq_eq : (q.1, w q.1.1 q.1.2) = q := Prod.ext rfl (by rw [← he1, he2])
            exact hq_eq.symm ▸ hqg
          · intro hp
            obtain ⟨e', _, he'⟩ := mem_image.mp (hgsub hp)
            rcases Prod.mk.inj he' with ⟨he1, he2⟩
            exact ⟨e', ⟨p, hp, he1.symm⟩, Prod.ext he1 he2⟩
        have hgsp : G.IsSparsityPat L g :=
          ⟨hgcon, by rw [hgpV]; omega, hgpV ▸ hUcap,
            ⟨T, subset_union_left, by rw [hgpV]; exact hTcard, fun x hx y hy => by
              rw [hgpV] at hx hy; exact hTconn x hx y hy⟩,
            by rw [hgpV]; exact hgcard⟩
        apply hno_sp g hgsp
        intro p hp
        obtain ⟨e, _, he⟩ := mem_image.mp (hgsub hp)
        rcases Prod.mk.inj he with ⟨he1, he2⟩
        rw [← he1, he2]
      · push Not at hconn
        obtain ⟨x₀, hx₀, y₀, hy₀, hnotxy⟩ := hconn
        let U₁ := U.filter fun u => (G.edgeGraph E_U).Reachable x₀ u
        let U₂ := U.filter fun u => ¬ (G.edgeGraph E_U).Reachable x₀ u
        have hx₀U₁ : x₀ ∈ U₁ := mem_filter.mpr ⟨hx₀, SimpleGraph.Reachable.refl _⟩
        have hy₀U₂ : y₀ ∈ U₂ := mem_filter.mpr ⟨hy₀, hnotxy⟩
        have hdisj : Disjoint U₁ U₂ := disjoint_left.mpr fun _ h1 h2 => (mem_filter.mp h2).2 (mem_filter.mp h1).2
        have hunion : U₁ ∪ U₂ = U := by
          ext u; simp only [U₁, U₂, mem_union, mem_filter]; tauto
        have hcard_sum : U₁.card + U₂.card = U.card := by rw [← card_union_of_disjoint hdisj, hunion]
        have hlt1 : U₁.card < m := by have : 1 ≤ U₂.card := card_pos.mpr ⟨y₀, hy₀U₂⟩; omega
        have hlt2 : U₂.card < m := by have : 1 ≤ U₁.card := card_pos.mpr ⟨x₀, hx₀U₁⟩; omega
        have hcap1 : cap U₁ := fun v =>
          Nat.pow_le_pow_left (card_le_card (filter_subset_filter _ (filter_subset _ _))) 10 |>.trans (hUcap v)
        have hcap2 : cap U₂ := fun v =>
          Nat.pow_le_pow_left (card_le_card (filter_subset_filter _ (filter_subset _ _))) 10 |>.trans (hUcap v)
        have hih1 := ih U₁.card hlt1 U₁ rfl ⟨x₀, hx₀U₁⟩ hcap1
        have hih2 := ih U₂.card hlt2 U₂ rfl ⟨y₀, hy₀U₂⟩ hcap2
        have hind_sub : G.induced w U ⊆ G.induced w U₁ ∪ G.induced w U₂ := by
          intro e he
          rcases (mem_filter.mp he).2 with ⟨h1, h2⟩
          have hne : G.first e ≠ G.last w e := fun h => G.loopless e.1 (congrArg Prod.fst h)
          have hadj : (G.edgeGraph E_U).Reachable (G.first e) (G.last w e) :=
            SimpleGraph.Adj.reachable (G := G.edgeGraph E_U) ⟨hne, (e, w e.1 e.2), mem_image_of_mem _ he, Or.inl ⟨rfl, rfl⟩⟩
          by_cases hr : (G.edgeGraph E_U).Reachable x₀ (G.first e)
          · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _, mem_filter.mpr ⟨h1, hr⟩,
              mem_filter.mpr ⟨h2, hr.trans hadj⟩⟩)
          · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _, mem_filter.mpr ⟨h1, hr⟩,
              mem_filter.mpr ⟨h2, fun h => hr (h.trans hadj.symm)⟩⟩)
        have hcard_ind : (G.induced w U).card ≤ (G.induced w U₁).card + (G.induced w U₂).card :=
          (card_le_card hind_sub).trans (card_union_le _ _)
        have hpos1 : 1 ≤ U₁.card := card_pos.mpr ⟨x₀, hx₀U₁⟩
        have hpos2 : 1 ≤ U₂.card := card_pos.mpr ⟨y₀, hy₀U₂⟩
        have hsub_le : (U₁.card - 1) + (U₂.card - 1) ≤ m - 1 := by omega
        have : L * (G.induced w U).card ≤ L * (G.induced w U₁).card + L * (G.induced w U₂).card := by
          rw [← mul_add]; exact Nat.mul_le_mul_left L hcard_ind
        nlinarith

private theorem expansion_of_no_pat (w : Lift B F)
    (hno_exp : ∀ g : Finset (PEdge B F), G.IsExpansionPat g → ¬ (∀ p ∈ g, w p.1.1 p.1.2 = p.2)) :
    ∀ D, ∀ X Y : Finset F, G.designated D → X.card + Y.card ≤ Fintype.card F →
      X.card + Y.card ≤ cutSize w D X Y := by
  intro D X Y hDdes hXY
  by_contra! hcut
  have hinc := incidence w D X Y
  rw [G.des_size D hDdes] at hinc
  have h2in : 99 * (X.card + Y.card) < 2 * (inner w D X Y).card := by omega
  have hin_le_X : (inner w D X Y).card ≤ 100 * X.card := by
    have hsub : inner w D X Y ⊆ D ×ˢ X := fun e he => by
      rcases (mem_filter.mp he).2 with ⟨h1, h2, _⟩; exact mem_product.mpr ⟨h1, h2⟩
    exact (card_le_card hsub).trans_eq (by rw [card_product, G.des_size D hDdes])
  have hin_le_Y : (inner w D X Y).card ≤ 100 * Y.card := by
    have hinj : (inner w D X Y).card ≤ (D ×ˢ Y).card := by
      apply card_le_card_of_injOn (fun e => (e.1, w e.1 e.2))
      · intro e he; rcases (mem_filter.mp he).2 with ⟨h1, _, h3⟩; exact mem_product.mpr ⟨h1, h3⟩
      · intro e₁ _ e₂ _ heq
        rcases Prod.mk.inj heq with ⟨hb, hy⟩
        exact Prod.ext hb ((w e₁.1).injective (by simpa [hb] using hy))
    exact hinj.trans_eq (by rw [card_product, G.des_size D hDdes])
  by_cases hle : X.card ≤ Y.card
  · have ha1 : 1 ≤ X.card := by omega
    have hrat : 100 * Y.card ≤ 103 * X.card := by omega
    have h99 : 99 * X.card ≤ (inner w D X Y).card := by omega
    obtain ⟨s, hssub, hscard⟩ := Finset.exists_subset_card_eq h99
    let g := pattern s w
    have hgexp : G.IsExpansionPat g :=
      ⟨⟨w, s, rfl⟩, D, hDdes, false, X, Y, ha1, hle, hXY, hrat, by rw [pattern_card, hscard],
        fun p hp => by
          obtain ⟨e, he, rfl⟩ := mem_image.mp hp
          rcases (mem_filter.mp (hssub he)).2 with ⟨h1, h2, h3⟩
          exact ⟨h1, h2, h3⟩⟩
    apply hno_exp g hgexp
    intro p hp; obtain ⟨e, _, rfl⟩ := mem_image.mp hp; rfl
  · have hle' : Y.card ≤ X.card := by omega
    have ha1 : 1 ≤ Y.card := by omega
    have hrat : 100 * X.card ≤ 103 * Y.card := by omega
    have h99 : 99 * Y.card ≤ (inner w D X Y).card := by omega
    obtain ⟨s, hssub, hscard⟩ := Finset.exists_subset_card_eq h99
    let g := pattern s w
    have hgexp : G.IsExpansionPat g :=
      ⟨⟨w, s, rfl⟩, D, hDdes, true, Y, X, ha1, hle', by omega, hrat, by rw [pattern_card, hscard],
        fun p hp => by
          obtain ⟨e, he, rfl⟩ := mem_image.mp hp
          rcases (mem_filter.mp (hssub he)).2 with ⟨h1, h2, h3⟩
          exact ⟨h1, h3, h2⟩⟩
    apply hno_exp g hgexp
    intro p hp; obtain ⟨e, _, rfl⟩ := mem_image.mp hp; rfl

private theorem simplicity_of_sparse (L : ℕ) (hL : 5000 ≤ L) (hF : Fintype.card F = 2 ^ L) (w : Lift B F)
    (hsparse : ∀ U : Finset (V × F), U.Nonempty → cap U →
      L * (G.induced w U).card ≤ (L + 4096) * (U.card - 1)) :
    ∀ e₁ e₂ : B × F, e₁ ≠ e₂ →
      ¬ ((G.first e₁ = G.first e₂ ∧ G.last w e₁ = G.last w e₂) ∨
         (G.first e₁ = G.last w e₂ ∧ G.last w e₁ = G.first e₂)) := by
  intro e₁ e₂ hne hsame
  let U : Finset (V × F) := {G.first e₁, G.last w e₁}
  have hflne : G.first e₁ ≠ G.last w e₁ := fun h => G.loopless e₁.1 (congrArg Prod.fst h)
  have hUcard : U.card = 2 := card_pair hflne
  have hUcap : cap U := by
    intro v
    have hle2 : (U.filter fun x => x.1 = v).card ≤ 2 := (card_le_card (filter_subset _ _)).trans_eq hUcard
    have h210 : 2 ^ 10 ≤ (2 ^ L) ^ 9 := by
      rw [← pow_mul]; exact Nat.pow_le_pow_right (by norm_num) (by omega)
    calc (U.filter fun x => x.1 = v).card ^ 10 ≤ 2 ^ 10 := Nat.pow_le_pow_left hle2 10
      _ ≤ (2 ^ L) ^ 9 := h210
      _ = Fintype.card F ^ 9 := by rw [hF]
  have hpair_sub : ({e₁, e₂} : Finset (B × F)) ⊆ G.induced w U := by
    intro e he
    rcases mem_insert.mp he with rfl | h2
    · exact mem_filter.mpr ⟨mem_univ _, mem_insert_self _ _, mem_insert_of_mem (mem_singleton_self _)⟩
    · rw [mem_singleton.mp h2]
      rcases hsame with ⟨h1, h2'⟩ | ⟨h1, h2'⟩
      · exact mem_filter.mpr ⟨mem_univ _, h1 ▸ mem_insert_self _ _, h2' ▸ mem_insert_of_mem (mem_singleton_self _)⟩
      · exact mem_filter.mpr ⟨mem_univ _, h2' ▸ mem_insert_of_mem (mem_singleton_self _), h1 ▸ mem_insert_self _ _⟩
  have hind2 : 2 ≤ (G.induced w U).card := by
    rw [← card_pair hne]; exact card_le_card hpair_sub
  have hsp2 := hsparse U ⟨G.first e₁, mem_insert_self _ _⟩ hUcap
  rw [hUcard] at hsp2
  have h2L : 2 * L ≤ L * (G.induced w U).card := by nlinarith
  omega

/-- Lemma 6.1 (`lem:lift`, Uniform lift — unconditional):
For every finite loopless multigraph `G` of maximum degree at most `200` with pairwise edge-disjoint
designated bundles of `100` parallel edges, every `L ≥ 5000`, and any fiber `F` of size `2 ^ L`,
there exists an `n`-lift `w : Lift B F` satisfying simultaneously:
1. (Sparsity) Every nonempty `U ⊆ V × F` with at most `|F|^{9/10}` vertices per fiber spans at most
   `(1 + 4096 / L)(|U| - 1)` edges (stated integrally as `L * |induced w U| ≤ (L + 4096) * (|U| - 1)`).
2. (Expansion) In every designated bundle `D`, every set `(X, Y)` of at most `|F|` vertices has at
   least `|X| + |Y|` boundary edges within `D`.
3. (Simplicity) No two distinct lifted edges connect the same unordered pair of vertices. -/
theorem lem_lift (L : ℕ) (hL : 5000 ≤ L) (hF : Fintype.card F = 2 ^ L) :
    ∃ w : Lift B F,
      (∀ U : Finset (V × F), U.Nonempty → cap U →
        L * (G.induced w U).card ≤ (L + 4096) * (U.card - 1)) ∧
      (∀ D, ∀ X Y : Finset F, G.designated D → X.card + Y.card ≤ Fintype.card F →
        X.card + Y.card ≤ cutSize w D X Y) ∧
      (∀ e₁ e₂ : B × F, e₁ ≠ e₂ →
        ¬ ((G.first e₁ = G.first e₂ ∧ G.last w e₁ = G.last w e₂) ∨
           (G.first e₁ = G.last w e₂ ∧ G.last w e₁ = G.first e₂))) := by
  let Bad := { g : Finset (PEdge B F) // G.IsSparsityPat L g ∨ G.IsExpansionPat g }
  have hcon_bad : ∀ i : Bad, IsConsistent i.1 := fun i => i.2.elim (fun h => h.1) (fun h => h.1)
  let A : Bad → ListEvent B F := fun i => (consistent_event (hcon_bad i)).choose
  have hpatA : ∀ i : Bad, pattern (A i).rows (A i).target = i.1 :=
    fun i => (consistent_event (hcon_bad i)).choose_spec
  let touch : Bad → Finset (V × F) := fun i => G.pVerts i.1
  have htouch_ne : ∀ i : Bad, (touch i).Nonempty := by
    intro i
    rcases i.2 with hsp | hexp
    · have h2 : 2 ≤ (G.pVerts i.1).card := hsp.2.1
      dsimp only [touch]; exact card_pos.mp (by omega)
    · rcases hexp.2 with ⟨_, _, _, S₁, _, ha1, _, _, _, hcard, _⟩
      obtain ⟨p, hp⟩ := card_pos.mp (by omega : 0 < i.1.card)
      exact ⟨G.eSrc p, mem_union_left _ (mem_image_of_mem _ hp)⟩
  have htouch_size : ∀ i : Bad, (touch i).card ≤ 2 * (A i).rows.card := by
    intro i
    have hcard : (A i).rows.card = i.1.card := by rw [← hpatA i, pattern_card]
    rw [hcard, two_mul]
    exact (card_union_le _ _).trans (Nat.add_le_add card_image_le card_image_le)
  have hmeet : ∀ i j : Bad, (A i).conflict (A j) → ¬ Disjoint (touch i) (touch j) := by
    intro i j ⟨b, x, y, hx, hy, hxy⟩
    apply not_disjoint_iff.mpr
    have hpi : ((b, x), (A i).target b x) ∈ i.1 := hpatA i ▸ mem_image_of_mem _ hx
    have hpj : ((b, y), (A j).target b y) ∈ j.1 := hpatA j ▸ mem_image_of_mem _ hy
    rcases hxy with rfl | heq
    · exact ⟨(G.src b, x), mem_union_left _ (mem_image_of_mem G.eSrc hpi),
        mem_union_left _ (mem_image_of_mem G.eSrc hpj)⟩
    · exact ⟨(G.dst b, (A i).target b x), mem_union_right _ (mem_image_of_mem G.eDst hpi),
        mem_union_right _ (by rw [heq]; exact mem_image_of_mem G.eDst hpj)⟩
  have hload : ∀ v₀ : V × F, ∀ (d : DecidablePred fun i : Bad => v₀ ∈ touch i),
      ∑ i ∈ @Finset.filter Bad (fun i : Bad => v₀ ∈ touch i) d univ, (A i).weight ≤ 1 / 4000 := by
    intro v₀ d
    let Fset := @Finset.filter Bad (fun i : Bad => v₀ ∈ touch i) d univ
    let Sp := univ.filter fun g : Finset (PEdge B F) => G.IsSparsityPat L g ∧ v₀ ∈ G.pVerts g
    let Ex := univ.filter fun g : Finset (PEdge B F) => G.IsExpansionPat g ∧ v₀ ∈ G.pVerts g
    have hsum_val : ∑ i ∈ Fset, (A i).weight =
        ∑ g ∈ Fset.image Subtype.val, patProb g * Real.exp ((g.card : ℝ) / 1000) := by
      rw [sum_image (fun a _ b _ h => Subtype.ext h)]
      apply sum_congr rfl; intro i _
      exact event_weight_eq (hpatA i)
    have hsub_union : Fset.image Subtype.val ⊆ Sp ∪ Ex := by
      intro g hg
      obtain ⟨i, hi, rfl⟩ := mem_image.mp hg
      have hv0 : v₀ ∈ G.pVerts i.1 := (@mem_filter Bad (fun i => v₀ ∈ touch i) d univ i).mp hi |>.2
      rcases i.2 with hsp | hexp
      · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _, hsp, hv0⟩)
      · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _, hexp, hv0⟩)
    rw [hsum_val]
    calc ∑ g ∈ Fset.image Subtype.val, patProb g * Real.exp ((g.card : ℝ) / 1000)
        ≤ ∑ g ∈ Sp ∪ Ex, patProb g * Real.exp ((g.card : ℝ) / 1000) :=
          sum_le_sum_of_subset_of_nonneg hsub_union fun _ _ _ => by unfold patProb; positivity
      _ ≤ (∑ g ∈ Sp, patProb g * Real.exp ((g.card : ℝ) / 1000)) +
          (∑ g ∈ Ex, patProb g * Real.exp ((g.card : ℝ) / 1000)) :=
          sum_union_le_nonneg Sp Ex _ (fun _ => by unfold patProb; positivity)
      _ ≤ 1 / 8000 + 1 / 8000 := add_le_add (G.sparsity_load_le L hL hF v₀) (G.expansion_load_le L hL hF v₀)
      _ = 1 / 4000 := by norm_num
  obtain ⟨w, hw⟩ := ListEvent.avoidLists A touch htouch_ne htouch_size hmeet (fun v₀ => hload v₀ _)
  have hno_pat : ∀ g : Finset (PEdge B F), (G.IsSparsityPat L g ∨ G.IsExpansionPat g) →
      ¬ (∀ p ∈ g, w p.1.1 p.1.2 = p.2) := by
    intro g hg hholds
    let i : Bad := ⟨g, hg⟩
    exact hw i ((holds_iff_of_pattern (hpatA i) w).mpr hholds)
  have hsparse := G.sparsity_of_no_pat L hL w (fun g hg => hno_pat g (Or.inl hg))
  have hexp := G.expansion_of_no_pat w (fun g hg => hno_pat g (Or.inr hg))
  have hsimple := G.simplicity_of_sparse L hL hF w hsparse
  exact ⟨w, hsparse, hexp, hsimple⟩

end BaseGraph
end ZeroExt
