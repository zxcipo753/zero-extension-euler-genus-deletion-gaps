module
public import ZeroExt.GeodesicRounding
public import ZeroExt.Descent

@[expose] public section
noncomputable section
namespace ZeroExt
open Finset
open scoped Classical

/-!
# Section 5 & Theorem 1.1: The Budget Theorem (`thm:main`)

This final module assembles the unconditional Budget Theorem (Theorem 1.1, Eq. `(eq:main)`):
- Part 1: Single-step and iterated terminal padding (Section 5: adding isolated terminals in the
  cost graph and unit leaves attached to a single old terminal in the host graph), preserving
  `I`, `E`, `P > 0`, Euler genus budgets, and planarizing vertex deletion budgets.
- Part 2: Unit-path base-case instance on `k ≥ 2` terminals (`I = E = P = 1`, both graphs planar),
  covering all bounded budgets including `g = 0` and `p = 0`.
- Part 3: General budget specifications `BudgetSpec`, `GapE`, `GapP`, and the unconditional
  **Theorem 1.1 (`thm_main`)** together with its explicit clauses for Euler genus (`thm_main_eulerGenus`)
  and planarizing vertex deletion (`thm_main_planarizingSet`), including `P = 0`.
-/

/-! ### Part 1: Earthmover pushforward & terminal padding -/

section Padding

/-- Push a coupling forward along a map between possibly distinct finite types. -/
def Plan.mapCross {T₁ T₂ : Type} [Fintype T₁] [Fintype T₂] {μ ν : Law T₁}
    (π : Plan μ ν) (φ : T₁ → T₂) : Plan (μ.map φ) (ν.map φ) where
  law := π.law.map fun xy => (φ xy.1, φ xy.2)
  fst x := by
    simp only [Law.map]
    have hfib := Finset.sum_fiberwise_of_maps_to
      (s := univ.filter (fun xy : T₁ × T₁ => φ xy.1 = x)) (t := (univ : Finset T₂))
      (g := fun xy : T₁ × T₁ => φ xy.2) (f := π.law.w) (fun _ _ => mem_univ _)
    have hEq : ∑ y : T₂, ∑ xy ∈ univ.filter (fun xy : T₁ × T₁ => (φ xy.1, φ xy.2) = (x, y)), π.law.w xy =
        ∑ xy ∈ univ.filter (fun xy : T₁ × T₁ => φ xy.1 = x), π.law.w xy := by
      rw [← hfib]
      apply sum_congr rfl; intro y _
      apply sum_congr _ (fun _ _ => rfl)
      ext ⟨a, b⟩; simp [Prod.mk.injEq]
    rw [hEq]
    have hprod : univ.filter (fun xy : T₁ × T₁ => φ xy.1 = x) =
        (univ.filter (fun a : T₁ => φ a = x)) ×ˢ (univ : Finset T₁) := by
      ext ⟨a, b⟩; simp
    rw [hprod, sum_product]
    apply sum_congr rfl; intro a _
    exact π.fst a
  snd y := by
    simp only [Law.map]
    have hfib := Finset.sum_fiberwise_of_maps_to
      (s := univ.filter (fun xy : T₁ × T₁ => φ xy.2 = y)) (t := (univ : Finset T₂))
      (g := fun xy : T₁ × T₁ => φ xy.1) (f := π.law.w) (fun _ _ => mem_univ _)
    have hEq : ∑ x : T₂, ∑ xy ∈ univ.filter (fun xy : T₁ × T₁ => (φ xy.1, φ xy.2) = (x, y)), π.law.w xy =
        ∑ xy ∈ univ.filter (fun xy : T₁ × T₁ => φ xy.2 = y), π.law.w xy := by
      rw [← hfib]
      apply sum_congr rfl; intro x _
      apply sum_congr _ (fun _ _ => rfl)
      ext ⟨a, b⟩; simp [Prod.mk.injEq, and_comm]
    rw [hEq]
    have hprod : univ.filter (fun xy : T₁ × T₁ => φ xy.2 = y) =
        (univ : Finset T₁) ×ˢ (univ.filter (fun b : T₁ => φ b = y)) := by
      ext ⟨a, b⟩; simp
    rw [hprod, sum_product, sum_comm]
    apply sum_congr rfl; intro b _
    exact π.snd b

theorem Plan.mapCross_cost {T₁ T₂ : Type} [Fintype T₁] [Fintype T₂] {μ ν : Law T₁}
    (π : Plan μ ν) (φ : T₁ → T₂) (d₂ : Distance T₂) :
    (π.mapCross φ).cost d₂ = π.law.avg fun xy => d₂.D (φ xy.1) (φ xy.2) := by
  simp [Plan.cost, Plan.mapCross]

/-- Any 1-Lipschitz map between finite pseudometric spaces contracts earthmover distance `W`. -/
theorem W_map_le {T₁ T₂ : Type} [Fintype T₁] [Fintype T₂]
    (d₁ : Distance T₁) (d₂ : Distance T₂) (φ : T₁ → T₂)
    (hφ : ∀ x y, d₂.D (φ x) (φ y) ≤ d₁.D x y) (μ ν : Law T₁) :
    W d₂ (μ.map φ) (ν.map φ) ≤ W d₁ μ ν := by
  apply le_csInf (W_nonempty d₁ μ ν)
  rintro _ ⟨π, rfl⟩
  calc W d₂ (μ.map φ) (ν.map φ)
      ≤ (π.mapCross φ).cost d₂ := W_le_cost d₂ (π.mapCross φ)
    _ = π.law.avg fun xy => d₂.D (φ xy.1) (φ xy.2) := π.mapCross_cost φ d₂
    _ ≤ π.law.avg fun xy => d₁.D xy.1 xy.2 := π.law.mono fun xy => hφ xy.1 xy.2
    _ = π.cost d₁ := rfl

/-- Graph obtained by adding a single isolated vertex `none : Option V`. -/
def addIsolatedGraph {V : Type} (G : SimpleGraph V) : SimpleGraph (Option V) :=
  SimpleGraph.fromRel fun a b : Option V =>
    match a, b with | some u, some v => G.Adj u v | _, _ => False

/-- Graph obtained by attaching a single pendant leaf `none : Option X` to `some v₀`. -/
def addLeafGraph {X : Type} (H : SimpleGraph X) (v₀ : X) : SimpleGraph (Option X) :=
  SimpleGraph.fromRel fun a b : Option X =>
    match a, b with
    | some u, some v => H.Adj u v
    | none, some v => v = v₀
    | some u, none => u = v₀
    | none, none => False

/-- Edge lengths on `addLeafGraph H v₀`: old lengths on `some/some`, unit length `1` on the leaf. -/
def addLeafLen {X : Type} (len : X → X → ℝ) : Option X → Option X → ℝ
  | some u, some v => len u v
  | none, some _ => 1
  | some _, none => 1
  | none, none => 0

theorem addLeafLen_nonneg {X : Type} {len : X → X → ℝ} (h : ∀ u v, 0 ≤ len u v) :
    ∀ a b : Option X, 0 ≤ addLeafLen len a b
  | some u, some v => h u v
  | none, some _ => zero_le_one
  | some _, none => zero_le_one
  | none, none => le_rfl

theorem addLeafLen_symm {X : Type} {len : X → X → ℝ} (h : ∀ u v, len u v = len v u) :
    ∀ a b : Option X, addLeafLen len a b = addLeafLen len b a
  | some u, some v => h u v
  | none, some _ => rfl
  | some _, none => rfl
  | none, none => rfl

/-- Retraction `Option α → α` sending the new element `none` to `x₀`. -/
def optRet {α : Type} (x₀ : α) : Option α → α
  | none => x₀
  | some x => x

theorem addLeafGraph_adj_ss {X : Type} {H : SimpleGraph X} {v₀ : X} {u v : X} :
    (addLeafGraph H v₀).Adj (some u) (some v) ↔ H.Adj u v := by
  simp only [addLeafGraph, SimpleGraph.fromRel_adj, Option.some.injEq, ne_eq]
  exact ⟨fun ⟨_, h⟩ => h.elim id SimpleGraph.Adj.symm, fun h => ⟨H.ne_of_adj h, Or.inl h⟩⟩

theorem addLeafGraph_adj_ns {X : Type} {H : SimpleGraph X} {v₀ : X} {v : X} :
    (addLeafGraph H v₀).Adj none (some v) ↔ v = v₀ := by
  simp [addLeafGraph, SimpleGraph.fromRel_adj]

theorem addLeafGraph_adj_sn {X : Type} {H : SimpleGraph X} {v₀ : X} {u : X} :
    (addLeafGraph H v₀).Adj (some u) none ↔ u = v₀ := by
  simp [addLeafGraph, SimpleGraph.fromRel_adj]

theorem addLeafGraph_reachable_ret {X : Type} {H : SimpleGraph X} {v₀ : X}
    {a b : Option X} (h : (addLeafGraph H v₀).Reachable a b) :
    H.Reachable (optRet v₀ a) (optRet v₀ b) := by
  rcases h with ⟨p⟩
  induction p with
  | nil => exact SimpleGraph.Reachable.refl _
  | @cons x y z hxy _ ih =>
    cases x with
    | none =>
      cases y with
      | none => exact (hxy.ne rfl).elim
      | some v =>
        have hv : v = v₀ := addLeafGraph_adj_ns.mp hxy
        subst hv; exact ih
    | some u =>
      cases y with
      | none =>
        have hu : u = v₀ := addLeafGraph_adj_sn.mp hxy
        subst hu; exact ih
      | some v =>
        exact (addLeafGraph_adj_ss.mp hxy).reachable.trans ih

theorem addLeafGraph_walkLen_ge_dist {X : Type} {H : SimpleGraph X} {v₀ : X}
    {len : X → X → ℝ} (hlen : ∀ u v, 0 ≤ len u v)
    {a b : Option X} (p : (addLeafGraph H v₀).Walk a b) :
    graphDist H len (optRet v₀ a) (optRet v₀ b) ≤ walkLen (addLeafLen len) p := by
  induction p with
  | @nil x =>
    rw [graphDist_refl H hlen]; exact le_rfl
  | @cons x y z hxy p' ih =>
    have hrz : H.Reachable (optRet v₀ y) (optRet v₀ z) :=
      addLeafGraph_reachable_ret ⟨p'⟩
    cases x with
    | none =>
      cases y with
      | none => exact (hxy.ne rfl).elim
      | some v =>
        have hv : v = v₀ := addLeafGraph_adj_ns.mp hxy
        subst hv
        simp only [optRet, walkLen, addLeafLen] at ih ⊢
        linarith
    | some u =>
      cases y with
      | none =>
        have hu : u = v₀ := addLeafGraph_adj_sn.mp hxy
        subst hu
        simp only [optRet, walkLen, addLeafLen] at ih ⊢
        linarith
      | some v =>
        have huv : H.Adj u v := addLeafGraph_adj_ss.mp hxy
        have htri := graphDist_tri H hlen huv.reachable hrz
        have hadj := graphDist_adj_le H hlen huv
        simp only [optRet, walkLen, addLeafLen] at ih htri ⊢
        linarith

theorem addLeafGraph_lift_walk {X : Type} {H : SimpleGraph X} {v₀ : X}
    {len : X → X → ℝ} {u v : X} (p : H.Walk u v) :
    ∃ p' : (addLeafGraph H v₀).Walk (some u) (some v),
      walkLen (addLeafLen len) p' = walkLen len p := by
  induction p with
  | nil => exact ⟨.nil, rfl⟩
  | @cons a b c hab _ ih =>
    obtain ⟨q, hq⟩ := ih
    exact ⟨.cons (addLeafGraph_adj_ss.mpr hab) q, by simp [walkLen, addLeafLen, hq]⟩

theorem addLeafGraph_dist_ss {X : Type} {H : SimpleGraph X} {v₀ : X}
    {len : X → X → ℝ} (hlen : ∀ u v, 0 ≤ len u v)
    {u v : X} (hr : H.Reachable u v) :
    graphDist (addLeafGraph H v₀) (addLeafLen len) (some u) (some v) = graphDist H len u v := by
  have hr' : (addLeafGraph H v₀).Reachable (some u) (some v) := by
    obtain ⟨p⟩ := hr; obtain ⟨p', _⟩ := addLeafGraph_lift_walk (v₀ := v₀) (len := len) p; exact ⟨p'⟩
  apply le_antisymm
  · rw [show graphDist H len u v = sInf { r : ℝ | ∃ p : H.Walk u v, walkLen len p = r } by
      simp [graphDist, hr]]
    apply le_csInf (by obtain ⟨p⟩ := hr; exact ⟨_, p, rfl⟩)
    rintro _ ⟨p, rfl⟩
    obtain ⟨p', hp'⟩ := addLeafGraph_lift_walk (v₀ := v₀) (len := len) p
    exact (graphDist_le_walkLen _ (addLeafLen_nonneg hlen) p').trans_eq hp'
  · rw [show graphDist (addLeafGraph H v₀) (addLeafLen len) (some u) (some v) =
      sInf { r : ℝ | ∃ p : (addLeafGraph H v₀).Walk (some u) (some v), walkLen (addLeafLen len) p = r } by
      simp [graphDist, hr']]
    apply le_csInf (by obtain ⟨p'⟩ := hr'; exact ⟨_, p', rfl⟩)
    rintro _ ⟨p', rfl⟩
    exact addLeafGraph_walkLen_ge_dist hlen p'

theorem addLeafGraph_dist_ns {X : Type} {H : SimpleGraph X} {v₀ : X}
    {len : X → X → ℝ} (hlen : ∀ u v, 0 ≤ len u v)
    {v : X} (hr : H.Reachable v₀ v) :
    graphDist (addLeafGraph H v₀) (addLeafLen len) none (some v) = 1 + graphDist H len v₀ v := by
  have hleaf : (addLeafGraph H v₀).Adj none (some v₀) := addLeafGraph_adj_ns.mpr rfl
  have hr_ss : (addLeafGraph H v₀).Reachable (some v₀) (some v) := by
    obtain ⟨p⟩ := hr; obtain ⟨p', _⟩ := addLeafGraph_lift_walk (v₀ := v₀) (len := len) p; exact ⟨p'⟩
  have hr' : (addLeafGraph H v₀).Reachable none (some v) := hleaf.reachable.trans hr_ss
  apply le_antisymm
  · have htri := graphDist_tri (addLeafGraph H v₀) (addLeafLen_nonneg hlen) hleaf.reachable hr_ss
    have hadj : graphDist (addLeafGraph H v₀) (addLeafLen len) none (some v₀) ≤ 1 :=
      graphDist_adj_le (addLeafGraph H v₀) (addLeafLen_nonneg hlen) hleaf
    rw [addLeafGraph_dist_ss hlen hr] at htri
    linarith
  · rw [show graphDist (addLeafGraph H v₀) (addLeafLen len) none (some v) =
      sInf { r : ℝ | ∃ p : (addLeafGraph H v₀).Walk none (some v), walkLen (addLeafLen len) p = r } by
      simp [graphDist, hr']]
    apply le_csInf (by obtain ⟨p'⟩ := hr'; exact ⟨_, p', rfl⟩)
    rintro _ ⟨p', rfl⟩
    cases p' with
    | @cons _ y _ hny q =>
      cases y with
      | none => exact (hny.ne rfl).elim
      | some w =>
        have hw : w = v₀ := addLeafGraph_adj_ns.mp hny
        subst hw
        have hq := addLeafGraph_walkLen_ge_dist hlen q
        simp only [optRet, walkLen, addLeafLen] at hq ⊢
        linarith

/-- Distance on `Option T` obtained by attaching `none` at distance `1` from `t₀`. -/
def padOneDist {T : Type} (D : Distance T) (t₀ : T) : Distance (Option T) where
  D a b := match a, b with
    | some x, some y => D.D x y
    | none, some y => 1 + D.D t₀ y
    | some x, none => D.D x t₀ + 1
    | none, none => 0
  refl a := by cases a with | none => rfl | some x => exact D.refl x
  symm a b := by
    cases a <;> cases b
    · rfl
    · dsimp only; rw [D.symm]; ring
    · dsimp only; rw [D.symm]; ring
    · exact D.symm _ _
  tri a b c := by
    cases a with
    | none =>
      cases b with
      | none => cases c <;> dsimp only <;> linarith
      | some y =>
        cases c with
        | none => dsimp only; linarith [D.pos t₀ y, D.pos y t₀]
        | some z => dsimp only; linarith [D.tri t₀ y z]
    | some x =>
      cases b with
      | none =>
        cases c with
        | none => dsimp only; linarith
        | some z => dsimp only; linarith [D.tri x t₀ z]
      | some y =>
        cases c with
        | none => dsimp only; linarith [D.tri x y t₀]
        | some z => exact D.tri x y z

/-- Add one isolated terminal to `inst` (with metric attached at distance `1` from `t₀`). -/
def padOneInst (inst : ZeroExtInstance) (t₀ : inst.T) : ZeroExtInstance where
  V := Option inst.V
  G := addIsolatedGraph inst.G
  w a b := match a, b with | some u, some v => inst.w u v | _, _ => 0
  w_nonneg a b := by cases a <;> cases b <;> [exact le_rfl; exact le_rfl; exact le_rfl; exact inst.w_nonneg _ _]
  w_symm a b := by cases a <;> cases b <;> [rfl; rfl; rfl; exact inst.w_symm _ _]
  w_support a b h := by
    cases a with
    | none => rfl
    | some u =>
      cases b with
      | none => rfl
      | some v =>
        apply inst.w_support u v
        intro huv
        apply h
        simp [addIsolatedGraph, SimpleGraph.fromRel_adj, inst.G.ne_of_adj huv, huv]
  T := Option inst.T
  nonemptyT := ⟨none⟩
  ι a := a.map inst.ι
  ι_inj := by
    rintro (_ | x) (_ | y) h
    · rfl
    · simp at h
    · simp at h
    · exact congrArg some (inst.ι_inj (Option.some.inj h))
  D := padOneDist inst.D t₀
  D_pos a b h := by
    cases a with
    | none =>
      cases b with
      | none => exact (h rfl).elim
      | some y => dsimp only [padOneDist]; linarith [inst.D.pos t₀ y]
    | some x =>
      cases b with
      | none => dsimp only [padOneDist]; linarith [inst.D.pos x t₀]
      | some y => exact inst.D_pos x y (fun hxy => h (congrArg some hxy))

/-- Corresponding padded host graph with one unit leaf attached to `host.mark t₀`. -/
def padOneHost (inst : ZeroExtInstance) (host : inst.HostGraph) (t₀ : inst.T) :
    (padOneInst inst t₀).HostGraph where
  X := Option host.X
  H := addLeafGraph host.H (host.mark t₀)
  len := addLeafLen host.len
  len_nonneg := addLeafLen_nonneg host.len_nonneg
  len_symm := addLeafLen_symm host.len_symm
  mark a := a.map host.mark
  mark_inj := by
    rintro (_ | x) (_ | y) h
    · rfl
    · simp at h
    · simp at h
    · exact congrArg some (host.mark_inj (Option.some.inj h))
  reachable a b := by
    have hleaf : (addLeafGraph host.H (host.mark t₀)).Adj none (some (host.mark t₀)) :=
      addLeafGraph_adj_ns.mpr rfl
    have hss : ∀ x y : inst.T,
        (addLeafGraph host.H (host.mark t₀)).Reachable (some (host.mark x)) (some (host.mark y)) := fun x y => by
      obtain ⟨p⟩ := host.reachable x y
      obtain ⟨p', _⟩ := addLeafGraph_lift_walk (v₀ := host.mark t₀) (len := host.len) p
      exact ⟨p'⟩
    cases a with
    | none =>
      cases b with
      | none => exact SimpleGraph.Reachable.refl _
      | some y => exact hleaf.reachable.trans (hss t₀ y)
    | some x =>
      cases b with
      | none => exact (hss x t₀).trans hleaf.symm.reachable
      | some y => exact hss x y
  realizes a b := by
    cases a with
    | none =>
      cases b with
      | none =>
        rw [graphDist_refl _ (addLeafLen_nonneg host.len_nonneg)]; rfl
      | some y =>
        change graphDist (addLeafGraph host.H (host.mark t₀)) (addLeafLen host.len) none (some (host.mark y)) =
          1 + inst.D.D t₀ y
        rw [addLeafGraph_dist_ns host.len_nonneg (host.reachable t₀ y), host.realizes t₀ y]
    | some x =>
      cases b with
      | none =>
        change graphDist (addLeafGraph host.H (host.mark t₀)) (addLeafLen host.len) (some (host.mark x)) none =
          inst.D.D x t₀ + 1
        rw [graphDist_symm _ (addLeafLen_symm host.len_symm),
          addLeafGraph_dist_ns host.len_nonneg (host.reachable t₀ x), host.realizes t₀ x, inst.D.symm, add_comm]
      | some y =>
        change graphDist (addLeafGraph host.H (host.mark t₀)) (addLeafLen host.len) (some (host.mark x)) (some (host.mark y)) =
          inst.D.D x y
        rw [addLeafGraph_dist_ss host.len_nonneg (host.reachable x y), host.realizes x y]

theorem padOneInst_edgeObj (inst : ZeroExtInstance) (t₀ : inst.T)
    (d : (padOneInst inst t₀).V → (padOneInst inst t₀).V → ℝ) :
    (padOneInst inst t₀).edgeObj d = inst.edgeObj (fun u v => d (some u) (some v)) := by
  change (1 / 2 : ℝ) * ∑ u : Option inst.V, ∑ v : Option inst.V, (padOneInst inst t₀).w u v * d u v =
    (1 / 2 : ℝ) * ∑ u : inst.V, ∑ v : inst.V, inst.w u v * d (some u) (some v)
  simp only [Fintype.sum_option]
  have h0 : ∑ v : inst.V, (padOneInst inst t₀).w none (some v) * d none (some v) = 0 := by
    apply sum_eq_zero; intro v _; change (0 : ℝ) * _ = 0; ring
  have h1 : ∀ u : inst.V,
      (padOneInst inst t₀).w (some u) none * d (some u) none +
        ∑ v : inst.V, (padOneInst inst t₀).w (some u) (some v) * d (some u) (some v) =
      ∑ v : inst.V, inst.w u v * d (some u) (some v) := fun u => by
    change (0 : ℝ) * _ + ∑ v : inst.V, inst.w u v * d (some u) (some v) = _
    ring
  have hnn : (padOneInst inst t₀).w none none * d none none = 0 := by change (0 : ℝ) * _ = 0; ring
  simp_rw [hnn, h0, h1]; ring

private theorem law_map_atom {α β : Type} [Fintype α] [Fintype β] (a : α) (f : α → β) :
    (Law.atom a).map f = Law.atom (f a) := by
  simp only [Law.map, Law.atom, Law.mk.injEq]
  funext y
  by_cases h : f a = y
  · subst h
    simp only [ite_true]
    rw [sum_eq_single a]
    · simp
    · intro x _ hx; simp [hx.symm]
    · intro hna; exact (hna (mem_filter.mpr ⟨mem_univ _, rfl⟩)).elim
  · simp only [h, ite_false]
    apply sum_eq_zero; intro x hx
    have hfx : f x = y := (mem_filter.mp hx).2
    have hxa : x ≠ a := fun hEq => h (hEq ▸ hfx)
    simp [hxa.symm]

theorem padOneInst_optRet_lip (inst : ZeroExtInstance) (t₀ : inst.T) :
    ∀ a b : Option inst.T, inst.D.D (optRet t₀ a) (optRet t₀ b) ≤ (padOneDist inst.D t₀).D a b
  | none, none => by simp [optRet, padOneDist, inst.D.refl]
  | none, some y => by dsimp only [optRet, padOneDist]; linarith
  | some x, none => by dsimp only [optRet, padOneDist]; linarith
  | some x, some y => le_rfl

theorem padOneInst_optI (inst : ZeroExtInstance) (t₀ : inst.T) :
    (padOneInst inst t₀).optI = inst.optI := by
  apply le_antisymm
  · apply le_csInf inst.optI_nonempty
    rintro _ ⟨f, hf, rfl⟩
    let f' : (padOneInst inst t₀).V → (padOneInst inst t₀).T := Option.map f
    have hf' : (padOneInst inst t₀).IsIntegral f' := fun t => by
      cases t with
      | none => rfl
      | some x => simp [f', padOneInst, hf x]
    have hcost : (padOneInst inst t₀).integralCost f' = inst.integralCost f := by
      unfold ZeroExtInstance.integralCost
      rw [padOneInst_edgeObj inst t₀ (fun u v => (padOneInst inst t₀).D.D (f' u) (f' v))]; rfl
    exact ((padOneInst inst t₀).optI_le hf').trans_eq hcost
  · apply le_csInf (padOneInst inst t₀).optI_nonempty
    rintro _ ⟨f', hf', rfl⟩
    let f : inst.V → inst.T := fun v => optRet t₀ (f' (some v))
    have hf : inst.IsIntegral f := fun t => by
      have h := hf' (some t)
      change f' (some (inst.ι t)) = some t at h
      simp [f, h, optRet]
    have hcost : inst.integralCost f ≤ (padOneInst inst t₀).integralCost f' := by
      unfold ZeroExtInstance.integralCost
      rw [padOneInst_edgeObj inst t₀ (fun u v => (padOneInst inst t₀).D.D (f' u) (f' v))]
      exact inst.edgeObj_mono fun u v _ => padOneInst_optRet_lip inst t₀ (f' (some u)) (f' (some v))
    exact (inst.optI_le hf).trans hcost

theorem padOneInst_optE (inst : ZeroExtInstance) (t₀ : inst.T) :
    (padOneInst inst t₀).optE = inst.optE := by
  apply le_antisymm
  · apply le_csInf inst.optE_nonempty
    rintro _ ⟨μ, hμ, rfl⟩
    let μ' : (padOneInst inst t₀).V → Law (padOneInst inst t₀).T
      | none => Law.atom none
      | some v => (μ v).map some
    have hμ' : (padOneInst inst t₀).IsEarthmover μ' := fun t => by
      cases t with
      | none => rfl
      | some x =>
        change (μ (inst.ι x)).map some = Law.atom (some x)
        rw [hμ x, law_map_atom]
    have hcost : (padOneInst inst t₀).earthmoverCost μ' ≤ inst.earthmoverCost μ := by
      unfold ZeroExtInstance.earthmoverCost
      rw [padOneInst_edgeObj inst t₀ (fun u v => W (padOneInst inst t₀).D (μ' u) (μ' v))]
      exact inst.edgeObj_mono fun u v _ =>
        W_map_le inst.D (padOneDist inst.D t₀) some (fun _ _ => le_rfl) (μ u) (μ v)
    exact ((padOneInst inst t₀).optE_le hμ').trans hcost
  · apply le_csInf (padOneInst inst t₀).optE_nonempty
    rintro _ ⟨μ', hμ', rfl⟩
    let μ : inst.V → Law inst.T := fun v => (μ' (some v)).map (optRet t₀)
    have hμ : inst.IsEarthmover μ := fun t => by
      have h : μ' (some (inst.ι t)) = Law.atom (some t) := hμ' (some t)
      exact (congrArg (fun p : Law (Option inst.T) => p.map (optRet t₀)) h).trans (law_map_atom (some t) (optRet t₀))
    have hcost : inst.earthmoverCost μ ≤ (padOneInst inst t₀).earthmoverCost μ' := by
      unfold ZeroExtInstance.earthmoverCost
      rw [padOneInst_edgeObj inst t₀ (fun u v => W (padOneInst inst t₀).D (μ' u) (μ' v))]
      exact inst.edgeObj_mono fun u v _ =>
        W_map_le (padOneDist inst.D t₀) inst.D (optRet t₀) (padOneInst_optRet_lip inst t₀)
          (μ' (some u)) (μ' (some v))
    exact (inst.optE_le hμ).trans hcost

theorem padOneInst_optP_ge (inst : ZeroExtInstance) (t₀ : inst.T) :
    inst.optP ≤ (padOneInst inst t₀).optP := by
  apply le_csInf (padOneInst inst t₀).optP_nonempty
  rintro _ ⟨ρ', hρ', rfl⟩
  let ρ : Distance inst.V :=
    { D := fun u v => ρ'.D (some u) (some v)
      refl := fun u => ρ'.refl (some u)
      symm := fun u v => ρ'.symm (some u) (some v)
      tri := fun u v w => ρ'.tri (some u) (some v) (some w) }
  have hρ : inst.IsMetric ρ := fun x y => hρ' (some x) (some y)
  have hcost : inst.metricCost ρ = (padOneInst inst t₀).metricCost ρ' := by
    unfold ZeroExtInstance.metricCost
    rw [padOneInst_edgeObj inst t₀ ρ'.D]
  rw [← hcost]
  exact inst.optP_le hρ

private theorem isPlanar_induce_congr {V : Type} {G₁ G₂ : SimpleGraph V} {S₁ S₂ : Finset V}
    {f₁ : Fintype { x : V | x ∉ S₁ }} {f₂ : Fintype { x : V | x ∉ S₂ }}
    (hG : ∀ u v, G₁.Adj u v ↔ G₂.Adj u v)
    (hS : ∀ x, x ∈ S₁ ↔ x ∈ S₂)
    (h : @IsPlanar _ f₁ (G₁.induce { x : V | x ∉ S₁ })) :
    @IsPlanar _ f₂ (G₂.induce { x : V | x ∉ S₂ }) := by
  let iso : (G₁.induce { x : V | x ∉ S₁ }) ≃g (G₂.induce { x : V | x ∉ S₂ }) :=
    { toFun := fun ⟨x, hx⟩ => ⟨x, fun hm => hx ((hS x).mpr hm)⟩
      invFun := fun ⟨x, hx⟩ => ⟨x, fun hm => hx ((hS x).mp hm)⟩
      left_inv := fun ⟨_, _⟩ => rfl
      right_inv := fun ⟨_, _⟩ => rfl
      map_rel_iff' := by rintro ⟨a, _⟩ ⟨b, _⟩; exact (hG a b).symm }
  exact @hasEulerGenus_iso _ _ f₁ f₂ _ _ 0 iso h

/-- Iterated terminal padding (Section 5): add `m` isolated terminals to `inst` and `m` unit
leaves attached to one old terminal in `host`, preserving `I`, `E`, `P > 0`, Euler genus, and
planarizing vertex sets (deleting all original host vertices leaves all new leaves isolated!). -/
theorem exists_padded_instance (inst : ZeroExtInstance) (host : inst.HostGraph) (m : ℕ) :
    ∃ (inst' : ZeroExtInstance) (host' : inst'.HostGraph) (t₀' : inst'.T) (S : Finset host'.X),
      Fintype.card inst'.T = Fintype.card inst.T + m ∧
      inst'.optI = inst.optI ∧
      inst'.optE = inst.optE ∧
      inst.optP ≤ inst'.optP ∧
      (∀ g, HasEulerGenus inst.G g → HasEulerGenus inst'.G g) ∧
      (∀ p, HasPlanarizingSet inst.G p → HasPlanarizingSet inst'.G p) ∧
      (∀ g, HasEulerGenus host.H g → HasEulerGenus host'.H g) ∧
      S.card ≤ Fintype.card host.X ∧
      host'.mark t₀' ∈ S ∧
      IsPlanar (host'.H.induce { x : host'.X | x ∉ S }) := by
  induction m with
  | zero =>
    let t₀ : inst.T := Classical.arbitrary inst.T
    refine ⟨inst, host, t₀, univ, by omega, rfl, rfl, le_rfl,
      fun _ h => h, fun _ h => h, fun _ h => h, by simp, mem_univ _, ?_⟩
    apply isPlanar_of_card_le_one
    have : IsEmpty { x : host.X | x ∉ (univ : Finset host.X) } := ⟨fun ⟨x, hx⟩ => hx (mem_univ x)⟩
    simp
  | succ m ih =>
    obtain ⟨inst₁, host₁, t₀₁, S₁, hcard, hI, hE, hP, hG_g, hG_p, hH_g, hSc, ht₀S, hSp⟩ := ih
    refine ⟨padOneInst inst₁ t₀₁, padOneHost inst₁ host₁ t₀₁, some t₀₁,
      S₁.image (Option.some : host₁.X → Option host₁.X), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · show Fintype.card (Option inst₁.T) = Fintype.card inst.T + (m + 1)
      rw [Fintype.card_option]; omega
    · exact (padOneInst_optI inst₁ t₀₁).trans hI
    · exact (padOneInst_optE inst₁ t₀₁).trans hE
    · exact hP.trans (padOneInst_optP_ge inst₁ t₀₁)
    · intro g hg; exact hasEulerGenus_add_isolated (hG_g g hg)
    · intro p hp; exact hasPlanarizingSet_add_isolated (hG_p p hp)
    · intro g hg; exact hasEulerGenus_add_leaf (host₁.mark t₀₁) (hH_g g hg)
    · exact card_image_le.trans hSc
    · exact @Finset.mem_image_of_mem _ _ (Classical.decEq _) S₁ Option.some (host₁.mark t₀₁) ht₀S
    · exact @isPlanar_induce_congr (Option host₁.X) _ _ _ _ _ _
        (fun _ _ => Iff.rfl)
        (fun x => (@Finset.mem_image _ _ _ Option.some S₁ x).trans
          (@Finset.mem_image _ _ (Classical.decEq _) Option.some S₁ x).symm)
        (hasPlanarizingSet_add_leaf_of_subset (host₁.mark t₀₁) ht₀S hSp)

end Padding

/-! ### Part 2: Unit-path base-case instance on `k ≥ 2` terminals (Section 5) -/

section UnitPathBase

/-- The undirected unit path graph on `Fin k`. -/
def pathGraph (k : ℕ) : SimpleGraph (Fin k) where
  Adj i j := i.1 + 1 = j.1 ∨ j.1 + 1 = i.1
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun _ h => by omega⟩

theorem isPlanar_pathGraph (k : ℕ) : IsPlanar (pathGraph k) := by
  induction k with
  | zero => exact isPlanar_of_card_le_one _ (by simp)
  | succ n ih =>
    cases n with
    | zero => exact isPlanar_of_card_le_one _ (by simp)
    | succ m =>
      let v₀ : Fin (m + 1) := ⟨m, by omega⟩
      have hleaf : IsPlanar (addLeafGraph (pathGraph (m + 1)) v₀) :=
        hasEulerGenus_add_leaf v₀ ih
      let iso : addLeafGraph (pathGraph (m + 1)) v₀ ≃g pathGraph (m + 2) :=
        { toFun
            | none => ⟨m + 1, by omega⟩
            | some i => ⟨i.1, by omega⟩
          invFun := fun j => if h : j.1 < m + 1 then some ⟨j.1, h⟩ else none
          left_inv := fun x => by
            cases x with
            | none => simp
            | some i => simp [i.2]
          right_inv := fun j => by
            by_cases h : j.1 < m + 1
            · simp [h]
            · simp only [h, dite_false]; exact Fin.ext (by dsimp only; have := j.isLt; omega)
          map_rel_iff' := by
            intro a b
            cases a with
            | none =>
              cases b with
              | none => simp [pathGraph, addLeafGraph]
              | some j =>
                simp only [addLeafGraph_adj_ns, pathGraph, Fin.ext_iff, v₀, Equiv.coe_fn_mk]
                have := j.isLt
                omega
            | some i =>
              cases b with
              | none =>
                simp only [addLeafGraph_adj_sn, pathGraph, Fin.ext_iff, v₀, Equiv.coe_fn_mk]
                have := i.isLt
                omega
              | some j =>
                simp only [addLeafGraph_adj_ss, pathGraph]; rfl }
      exact hasEulerGenus_iso iso hleaf

theorem pathGraph_reachable_of_le (k : ℕ) :
    ∀ (d : ℕ) (i j : Fin k), i.1 + d = j.1 →
      ∃ p : (pathGraph k).Walk i j, walkLen (fun _ _ => (1 : ℝ)) p = (d : ℝ)
  | 0, i, j, h => by
    have hij : i = j := Fin.ext (by omega)
    subst hij; exact ⟨.nil, by simp [walkLen]⟩
  | d + 1, i, j, h => by
    let i' : Fin k := ⟨i.1 + 1, by omega⟩
    have hadj : (pathGraph k).Adj i i' := Or.inl rfl
    obtain ⟨q, hq⟩ := pathGraph_reachable_of_le k d i' j (by dsimp [i']; omega)
    exact ⟨.cons hadj q, by simp [walkLen, hq, add_comm]⟩

theorem pathGraph_reachable (k : ℕ) (i j : Fin k) : (pathGraph k).Reachable i j := by
  by_cases h : i.1 ≤ j.1
  · obtain ⟨p, _⟩ := pathGraph_reachable_of_le k (j.1 - i.1) i j (by omega)
    exact ⟨p⟩
  · obtain ⟨p, _⟩ := pathGraph_reachable_of_le k (i.1 - j.1) j i (by omega)
    exact ⟨p.reverse⟩

theorem pathGraph_dist (k : ℕ) (i j : Fin k) :
    graphDist (pathGraph k) (fun _ _ => 1) i j = |(i.1 : ℝ) - (j.1 : ℝ)| := by
  have hr := pathGraph_reachable k i j
  apply le_antisymm
  · by_cases h : i.1 ≤ j.1
    · obtain ⟨p, hp⟩ := pathGraph_reachable_of_le k (j.1 - i.1) i j (by omega)
      have hle := graphDist_le_walkLen (pathGraph k) (fun _ _ => zero_le_one) p
      rw [hp] at hle
      have habs : |(i.1 : ℝ) - (j.1 : ℝ)| = ((j.1 - i.1 : ℕ) : ℝ) := by
        rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast h)), Nat.cast_sub h]
      rwa [habs]
    · obtain ⟨p, hp⟩ := pathGraph_reachable_of_le k (i.1 - j.1) j i (by omega)
      have hle := graphDist_le_walkLen (pathGraph k) (fun _ _ => zero_le_one) p.reverse
      rw [walkLen_reverse (fun _ _ => rfl), hp] at hle
      have hji : j.1 ≤ i.1 := by omega
      have habs : |(i.1 : ℝ) - (j.1 : ℝ)| = ((i.1 - j.1 : ℕ) : ℝ) := by
        rw [abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast hji)), Nat.cast_sub hji]
      rwa [habs]
  · rw [show graphDist (pathGraph k) (fun _ _ => 1) i j =
      sInf { r : ℝ | ∃ p : (pathGraph k).Walk i j, walkLen (fun _ _ => 1) p = r } by
      simp [graphDist, hr]]
    apply le_csInf (by obtain ⟨p⟩ := hr; exact ⟨_, p, rfl⟩)
    rintro _ ⟨p, rfl⟩
    induction p with
    | nil => simp [walkLen]
    | @cons a b c hab _ ih =>
      simp only [walkLen]
      have hstep : |(a.1 : ℝ) - (b.1 : ℝ)| = 1 := by
        rcases hab with h1 | h2
        · have : (b.1 : ℝ) = (a.1 : ℝ) + 1 := by exact_mod_cast h1.symm
          rw [this]; norm_num
        · have : (a.1 : ℝ) = (b.1 : ℝ) + 1 := by exact_mod_cast h2.symm
          rw [this]; norm_num
      have htri : |(a.1 : ℝ) - (c.1 : ℝ)| ≤ |(a.1 : ℝ) - (b.1 : ℝ)| + |(b.1 : ℝ) - (c.1 : ℝ)| := by
        simpa [sub_add_sub_cancel] using abs_add_le ((a.1 : ℝ) - (b.1 : ℝ)) ((b.1 : ℝ) - (c.1 : ℝ))
      have ih' := ih (pathGraph_reachable k b c)
      linarith

/-- Single-edge cost graph on `Fin k` (`k ≥ 2`), with edge `0 ~ 1`. -/
def oneEdgeGraph (k : ℕ) : SimpleGraph (Fin k) where
  Adj u v := (u.1 = 0 ∧ v.1 = 1) ∨ (u.1 = 1 ∧ v.1 = 0)
  symm := ⟨fun _ _ h => by rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩; exact Or.inr ⟨h2, h1⟩; exact Or.inl ⟨h2, h1⟩⟩
  loopless := ⟨fun _ h => by omega⟩

theorem oneEdgeGraph_le_pathGraph (k : ℕ) : oneEdgeGraph k ≤ pathGraph k := by
  intro u v h; rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> [exact Or.inl (by omega); exact Or.inr (by omega)]

/-- Unit-path base-case 0-Extension instance on `k ≥ 2` terminals (Section 5: `I = E = P = 1`). -/
def pathInst (k : ℕ) (hk : 2 ≤ k) : ZeroExtInstance where
  V := Fin k
  G := oneEdgeGraph k
  w u v := if (oneEdgeGraph k).Adj u v then 1 else 0
  w_nonneg u v := by split_ifs <;> norm_num
  w_symm u v := by simp only [(oneEdgeGraph k).adj_comm]
  w_support u v h := by simp [h]
  T := Fin k
  nonemptyT := ⟨⟨0, by omega⟩⟩
  ι := id
  ι_inj := Function.injective_id
  D :=
    { D := fun i j => |(i.1 : ℝ) - (j.1 : ℝ)|
      refl := fun i => by simp
      symm := fun i j => abs_sub_comm _ _
      tri := fun i j l => by
        simpa [sub_add_sub_cancel] using abs_add_le ((i.1 : ℝ) - (j.1 : ℝ)) ((j.1 : ℝ) - (l.1 : ℝ)) }
  D_pos i j h := by
    apply abs_pos.mpr
    intro heq
    have h1 : (i.1 : ℝ) = (j.1 : ℝ) := sub_eq_zero.mp heq
    exact h (Fin.ext (by exact_mod_cast h1))

def pathHost (k : ℕ) (hk : 2 ≤ k) : (pathInst k hk).HostGraph where
  X := Fin k
  H := pathGraph k
  len _ _ := 1
  len_nonneg _ _ := zero_le_one
  len_symm _ _ := rfl
  mark := id
  mark_inj := Function.injective_id
  reachable i j := pathGraph_reachable k i j
  realizes i j := pathGraph_dist k i j

theorem pathInst_edgeObj (k : ℕ) (hk : 2 ≤ k) (d : Fin k → Fin k → ℝ)
    (hsym : ∀ u v, d u v = d v u) :
    (pathInst k hk).edgeObj d = d ⟨0, by omega⟩ ⟨1, by omega⟩ := by
  let v0 : Fin k := ⟨0, by omega⟩
  let v1 : Fin k := ⟨1, by omega⟩
  have hne : v0 ≠ v1 := by intro h; have := congrArg Fin.val h; simp [v0, v1] at this
  have hinner : ∀ u : Fin k,
      ∑ v : Fin k, (if (oneEdgeGraph k).Adj u v then (1 : ℝ) else 0) * d u v =
        if u = v0 then d v0 v1 else if u = v1 then d v1 v0 else 0 := by
    intro u
    by_cases hu0 : u = v0
    · subst hu0
      simp only [ite_true]
      rw [sum_eq_single v1]
      · have hadj : (oneEdgeGraph k).Adj v0 v1 := Or.inl ⟨rfl, rfl⟩
        simp [hadj]
      · intro v _ hv
        have hnot : ¬ (oneEdgeGraph k).Adj v0 v := by
          rintro (⟨_, h1⟩ | ⟨h0, _⟩)
          · exact hv (Fin.ext h1)
          · simp [v0] at h0
        simp [hnot]
      · intro h; exact (h (mem_univ _)).elim
    · simp only [hu0, ite_false]
      by_cases hu1 : u = v1
      · subst hu1
        simp only [ite_true]
        rw [sum_eq_single v0]
        · have hadj : (oneEdgeGraph k).Adj v1 v0 := Or.inr ⟨rfl, rfl⟩
          simp [hadj]
        · intro v _ hv
          have hnot : ¬ (oneEdgeGraph k).Adj v1 v := by
            rintro (⟨h0, _⟩ | ⟨_, h1⟩)
            · simp [v1] at h0
            · exact hv (Fin.ext h1)
          simp [hnot]
        · intro h; exact (h (mem_univ _)).elim
      · simp only [hu1, ite_false]
        apply sum_eq_zero; intro v _
        have hnot : ¬ (oneEdgeGraph k).Adj u v := by
          rintro (⟨h0, _⟩ | ⟨h1, _⟩)
          · exact hu0 (Fin.ext h0)
          · exact hu1 (Fin.ext h1)
        simp [hnot]
  unfold ZeroExtInstance.edgeObj
  change (1 / 2 : ℝ) * ∑ u : Fin k, ∑ v : Fin k,
    (if (oneEdgeGraph k).Adj u v then (1 : ℝ) else 0) * d u v = d v0 v1
  simp_rw [hinner]
  rw [sum_eq_add v0 v1 hne]
  · simp [hne.symm, hsym v1 v0]; ring
  · intro u _ h0; simp [h0.1, h0.2]
  · intro h; exact (h (mem_univ _)).elim
  · intro h; exact (h (mem_univ _)).elim

theorem pathInst_optima (k : ℕ) (hk : 2 ≤ k) :
    (pathInst k hk).optP = 1 ∧ (pathInst k hk).optE = 1 ∧ (pathInst k hk).optI = 1 := by
  let v0 : Fin k := ⟨0, by omega⟩
  let v1 : Fin k := ⟨1, by omega⟩
  have hD01 : (pathInst k hk).D.D v0 v1 = 1 := by
    simp [pathInst, v0, v1]
  have hI_le : (pathInst k hk).optI ≤ 1 := by
    have hf : (pathInst k hk).IsIntegral id := fun _ => rfl
    have hcost : (pathInst k hk).integralCost id = 1 := by
      unfold ZeroExtInstance.integralCost
      have hobj := pathInst_edgeObj k hk (fun u v : Fin k => (pathInst k hk).D.D u v)
        (fun u v => (pathInst k hk).D.symm u v)
      exact hobj.trans hD01
    exact ((pathInst k hk).optI_le hf).trans_eq hcost
  have hP_ge : 1 ≤ (pathInst k hk).optP := by
    apply le_csInf (pathInst k hk).optP_nonempty
    rintro _ ⟨ρ, hρ, rfl⟩
    unfold ZeroExtInstance.metricCost
    rw [pathInst_edgeObj k hk ρ.D ρ.symm]
    have h01 := hρ v0 v1
    change ρ.D v0 v1 = (pathInst k hk).D.D v0 v1 at h01
    rw [h01, hD01]
  have ⟨hPE, hEI⟩ := (pathInst k hk).eq_order
  exact ⟨by linarith, by linarith, by linarith⟩

theorem isPlanar_hasPlanarizingSet {V : Type} [Fintype V] {G : SimpleGraph V}
    (hG : IsPlanar G) (p : ℕ) : HasPlanarizingSet G p := by
  refine ⟨∅, by simp, ?_⟩
  let iso : G ≃g G.induce { v : V | v ∉ (∅ : Finset V) } :=
    { toFun := fun v => ⟨v, by simp⟩
      invFun := Subtype.val
      left_inv := fun _ => rfl
      right_inv := fun ⟨_, _⟩ => rfl
      map_rel_iff' := Iff.rfl }
  exact hasEulerGenus_fintype_congr (hasEulerGenus_iso iso hG)

end UnitPathBase

/-! ### Part 3: Budget Specifications, `GapE`, `GapP`, and Theorem 1.1 (`thm:main`) -/

section BudgetTheorem

/-- A combination of optional topological budgets (Euler genus and/or planarizing vertex deletion
on the input cost graph and/or the terminal host graph) with fixed terminal count `k ≥ 2`. -/
structure BudgetSpec where
  k : ℕ
  hk : 2 ≤ k
  inputGenus : Option ℕ := none
  inputDeletion : Option ℕ := none
  hostGenus : Option ℕ := none
  hostDeletion : Option ℕ := none

/-- Effective budget parameter `m = min({k} ∪ {all imposed budgets})`. -/
def BudgetSpec.effectiveM (S : BudgetSpec) : ℕ :=
  let m1 := S.inputGenus.elim S.k (min S.k)
  let m2 := S.inputDeletion.elim m1 (min m1)
  let m3 := S.hostGenus.elim m2 (min m2)
  S.hostDeletion.elim m3 (min m3)

/-- An instance-host pair satisfies `S` if it has exactly `S.k` terminals and fits every imposed
budget constraint in `S`. -/
def BudgetSpec.Satisfies (S : BudgetSpec) (inst : ZeroExtInstance) (host : inst.HostGraph) : Prop :=
  Fintype.card inst.T = S.k ∧
  (∀ g, S.inputGenus = some g → HasEulerGenus inst.G g) ∧
  (∀ p, S.inputDeletion = some p → HasPlanarizingSet inst.G p) ∧
  (∀ g, S.hostGenus = some g → HasEulerGenus host.H g) ∧
  (∀ p, S.hostDeletion = some p → HasPlanarizingSet host.H p)

/-- Worst-case earthmover integrality gap `Gap_E(C)` of the class specified by `S`. -/
def GapE (S : BudgetSpec) : ℝ :=
  sSup { r : ℝ | ∃ (inst : ZeroExtInstance) (host : inst.HostGraph),
    S.Satisfies inst host ∧ 0 < inst.optE ∧ r = inst.optI / inst.optE }

/-- Worst-case metric-relaxation integrality gap `Gap_P(C)` of the class specified by `S`. -/
def GapP (S : BudgetSpec) : ℝ :=
  sSup { r : ℝ | ∃ (inst : ZeroExtInstance) (host : inst.HostGraph),
    S.Satisfies inst host ∧ 0 < inst.optP ∧ r = inst.optI / inst.optP }

theorem BudgetSpec.effectiveM_le_all (S : BudgetSpec) :
    S.effectiveM ≤ S.k ∧
    (∀ g, S.inputGenus = some g → S.effectiveM ≤ g) ∧
    (∀ p, S.inputDeletion = some p → S.effectiveM ≤ p) ∧
    (∀ g, S.hostGenus = some g → S.effectiveM ≤ g) ∧
    (∀ p, S.hostDeletion = some p → S.effectiveM ≤ p) := by
  unfold effectiveM
  rcases S with ⟨k, hk, ig, idel, hg, hdel⟩
  cases ig <;> cases idel <;> cases hg <;> cases hdel <;> simp

theorem BudgetSpec.effectiveM_cases (S : BudgetSpec) :
    S.effectiveM = S.k ∨
    (∃ g, S.inputGenus = some g ∧ S.effectiveM = g) ∨
    (∃ p, S.inputDeletion = some p ∧ S.effectiveM = p) ∨
    (∃ g, S.hostGenus = some g ∧ S.effectiveM = g) ∨
    (∃ p, S.hostDeletion = some p ∧ S.effectiveM = p) := by
  unfold effectiveM
  rcases S with ⟨k, hk, ig, idel, hg, hdel⟩
  have hmin : ∀ a b : ℕ, min a b = a ∨ min a b = b := fun a b => by
    rcases le_total a b with h | h
    · exact Or.inl (min_eq_left h)
    · exact Or.inr (min_eq_right h)
  cases ig with
  | none =>
    cases idel with
    | none =>
      cases hg with
      | none =>
        cases hdel with
        | none => exact Or.inl rfl
        | some d =>
          rcases hmin k d with h | h
          · exact Or.inl h
          · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨d, rfl, h⟩)))
      | some c =>
        cases hdel with
        | none =>
          rcases hmin k c with h | h
          · exact Or.inl h
          · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨c, rfl, h⟩)))
        | some d =>
          rcases hmin (min k c) d with h1 | h1
          · rcases hmin k c with h2 | h2
            · exact Or.inl (h1.trans h2)
            · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨c, rfl, h1.trans h2⟩)))
          · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨d, rfl, h1⟩)))
    | some b =>
      cases hg with
      | none =>
        cases hdel with
        | none =>
          rcases hmin k b with h | h
          · exact Or.inl h
          · exact Or.inr (Or.inr (Or.inl ⟨b, rfl, h⟩))
        | some d =>
          rcases hmin (min k b) d with h1 | h1
          · rcases hmin k b with h2 | h2
            · exact Or.inl (h1.trans h2)
            · exact Or.inr (Or.inr (Or.inl ⟨b, rfl, h1.trans h2⟩))
          · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨d, rfl, h1⟩)))
      | some c =>
        cases hdel with
        | none =>
          rcases hmin (min k b) c with h1 | h1
          · rcases hmin k b with h2 | h2
            · exact Or.inl (h1.trans h2)
            · exact Or.inr (Or.inr (Or.inl ⟨b, rfl, h1.trans h2⟩))
          · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨c, rfl, h1⟩)))
        | some d =>
          rcases hmin (min (min k b) c) d with h1 | h1
          · rcases hmin (min k b) c with h2 | h2
            · rcases hmin k b with h3 | h3
              · exact Or.inl (h1.trans (h2.trans h3))
              · exact Or.inr (Or.inr (Or.inl ⟨b, rfl, h1.trans (h2.trans h3)⟩))
            · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨c, rfl, h1.trans h2⟩)))
          · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨d, rfl, h1⟩)))
  | some a =>
    cases idel with
    | none =>
      cases hg with
      | none =>
        cases hdel with
        | none =>
          rcases hmin k a with h | h
          · exact Or.inl h
          · exact Or.inr (Or.inl ⟨a, rfl, h⟩)
        | some d =>
          rcases hmin (min k a) d with h1 | h1
          · rcases hmin k a with h2 | h2
            · exact Or.inl (h1.trans h2)
            · exact Or.inr (Or.inl ⟨a, rfl, h1.trans h2⟩)
          · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨d, rfl, h1⟩)))
      | some c =>
        cases hdel with
        | none =>
          rcases hmin (min k a) c with h1 | h1
          · rcases hmin k a with h2 | h2
            · exact Or.inl (h1.trans h2)
            · exact Or.inr (Or.inl ⟨a, rfl, h1.trans h2⟩)
          · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨c, rfl, h1⟩)))
        | some d =>
          rcases hmin (min (min k a) c) d with h1 | h1
          · rcases hmin (min k a) c with h2 | h2
            · rcases hmin k a with h3 | h3
              · exact Or.inl (h1.trans (h2.trans h3))
              · exact Or.inr (Or.inl ⟨a, rfl, h1.trans (h2.trans h3)⟩)
            · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨c, rfl, h1.trans h2⟩)))
          · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨d, rfl, h1⟩)))
    | some b =>
      cases hg with
      | none =>
        cases hdel with
        | none =>
          rcases hmin (min k a) b with h1 | h1
          · rcases hmin k a with h2 | h2
            · exact Or.inl (h1.trans h2)
            · exact Or.inr (Or.inl ⟨a, rfl, h1.trans h2⟩)
          · exact Or.inr (Or.inr (Or.inl ⟨b, rfl, h1⟩))
        | some d =>
          rcases hmin (min (min k a) b) d with h1 | h1
          · rcases hmin (min k a) b with h2 | h2
            · rcases hmin k a with h3 | h3
              · exact Or.inl (h1.trans (h2.trans h3))
              · exact Or.inr (Or.inl ⟨a, rfl, h1.trans (h2.trans h3)⟩)
            · exact Or.inr (Or.inr (Or.inl ⟨b, rfl, h1.trans h2⟩))
          · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨d, rfl, h1⟩)))
      | some c =>
        cases hdel with
        | none =>
          rcases hmin (min (min k a) b) c with h1 | h1
          · rcases hmin (min k a) b with h2 | h2
            · rcases hmin k a with h3 | h3
              · exact Or.inl (h1.trans (h2.trans h3))
              · exact Or.inr (Or.inl ⟨a, rfl, h1.trans (h2.trans h3)⟩)
            · exact Or.inr (Or.inr (Or.inl ⟨b, rfl, h1.trans h2⟩))
          · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨c, rfl, h1⟩)))
        | some d =>
          rcases hmin (min (min (min k a) b) c) d with h1 | h1
          · rcases hmin (min (min k a) b) c with h2 | h2
            · rcases hmin (min k a) b with h3 | h3
              · rcases hmin k a with h4 | h4
                · exact Or.inl (h1.trans (h2.trans (h3.trans h4)))
                · exact Or.inr (Or.inl ⟨a, rfl, h1.trans (h2.trans (h3.trans h4))⟩)
              · exact Or.inr (Or.inr (Or.inl ⟨b, rfl, h1.trans (h2.trans h3)⟩))
            · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨c, rfl, h1.trans h2⟩)))
          · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨d, rfl, h1⟩)))

/-- Explicit absolute upper constant `C₀ = 112,000,000` for Theorem 1.1 (`thm:main`). -/
def C0Const : ℝ := 112000000

/-- Helper threshold formula `101 * u + 101` (parameterized to keep `Nat.pow` symbolic). -/
def mThreshOf (u : ℕ) : ℕ := 101 * u + 101

/-- Threshold separating the bounded initial range from the sparse-lift lower construction. -/
def mThreshConst : ℕ := mThreshOf (envelopeU qConst)

private theorem envelopeU_pos (L : ℕ) : 1 ≤ envelopeU L := by
  unfold envelopeU
  have h1 : 0 < 1 + qConst * dConst := by rw [Nat.add_comm]; exact Nat.succ_pos _
  exact Nat.mul_pos (Nat.mul_pos (by decide) (Nat.pow_pos (by decide)))
    (Nat.pow_pos (Nat.mul_pos (Nat.pow_pos (by decide)) h1))

private theorem le_div_101_of_mThreshOf {u m : ℕ} (h : mThreshOf u ≤ m) : u ≤ m / 101 := by
  unfold mThreshOf at h; omega

/-- Explicit absolute lower constant `c₀ > 0` for Theorem 1.1 (`thm:main`). -/
def c0Const : ℝ := min (c1Const / 9) (1 / F (mThreshConst : ℝ))

theorem C0Const_pos : 0 < C0Const := by unfold C0Const; norm_num

theorem c0Const_pos : 0 < c0Const := by
  unfold c0Const
  apply lt_min
  · linarith [c1Const_pos]
  · exact div_pos zero_lt_one (F_pos (by positivity))

/-- Upper bound for every instance-host pair satisfying `S`, INCLUDING `P = 0`! -/
theorem thm_main_upper_pointwise (S : BudgetSpec) (inst : ZeroExtInstance) (host : inst.HostGraph)
    (hS : S.Satisfies inst host) :
    inst.optI ≤ C0Const * F (S.effectiveM : ℝ) * inst.optP := by
  rcases hS with ⟨hk, hig, hid, hhg, hhd⟩
  rcases S.effectiveM_cases with hmk | ⟨g, hge, hmg⟩ | ⟨p, hpe, hmp⟩ | ⟨g, hge, hmg⟩ | ⟨p, hpe, hmp⟩
  · have h1 := general_bound inst
    rw [hk, ← hmk] at h1
    have hFP : 0 ≤ F (S.effectiveM : ℝ) * inst.optP :=
      mul_nonneg (F_pos (by positivity)).le inst.optP_nonneg
    unfold C0Const; nlinarith
  · rw [hmg]; exact upper_bound_input_genus inst (hig g hge)
  · rw [hmp]; exact upper_bound_input_deletion inst (hid p hpe)
  · rw [hmg]; exact upper_bound_host_genus inst host (hhg g hge)
  · rw [hmp]; exact upper_bound_host_deletion inst host (hhd p hpe)

/-- The unit-path base instance satisfies EVERY budget specification `S` with `I = E = P = 1`. -/
theorem pathInst_satisfies (S : BudgetSpec) :
    S.Satisfies (pathInst S.k S.hk) (pathHost S.k S.hk) := by
  have hH_plan : IsPlanar (pathHost S.k S.hk).H := isPlanar_pathGraph S.k
  have hG_plan : IsPlanar (pathInst S.k S.hk).G :=
    hasEulerGenus_of_le (oneEdgeGraph_le_pathGraph S.k) hH_plan
  refine ⟨by change Fintype.card (Fin S.k) = S.k; exact Fintype.card_fin S.k, ?_, ?_, ?_, ?_⟩
  · intro g _; exact hasEulerGenus_mono (Nat.zero_le g) hG_plan
  · intro p _; exact isPlanar_hasPlanarizingSet hG_plan p
  · intro g _; exact hasEulerGenus_mono (Nat.zero_le g) hH_plan
  · intro p _; exact isPlanar_hasPlanarizingSet hH_plan p

/-- Lower-bound witness for any `S : BudgetSpec`: a SINGLE instance and a SINGLE host simultaneously
satisfying ALL imposed budgets in `S` with `P > 0`, `E > 0`, and `I / E ≥ c₀ F(m)`. -/
theorem thm_main_lower_witness (S : BudgetSpec) :
    ∃ (inst : ZeroExtInstance) (host : inst.HostGraph),
      S.Satisfies inst host ∧
      0 < inst.optP ∧
      0 < inst.optE ∧
      c0Const * F (S.effectiveM : ℝ) ≤ inst.optI / inst.optE := by
  by_cases hm_big : mThreshConst ≤ S.effectiveM
  · let b : ℕ := S.effectiveM / 101
    have hb_ge : envelopeU qConst ≤ b := le_div_101_of_mThreshOf hm_big
    have hb_pos : 1 ≤ b := (envelopeU_pos qConst).trans hb_ge
    clear hm_big
    obtain ⟨inst₀, host₀, _, hT_le_b, hP0, hgap0, hV0, hE0, hX0, hEH0, _, _⟩ := prop_sparse b hb_ge
    clear hb_ge
    obtain ⟨hm_k, hm_ig, hm_id, hm_hg, hm_hd⟩ := S.effectiveM_le_all
    have hT_le_k : Fintype.card inst₀.T ≤ S.k := hT_le_b.trans (by dsimp [b]; omega)
    let pad : ℕ := S.k - Fintype.card inst₀.T
    obtain ⟨inst, host, _, Sh, hcardT, hIeq, hEeq, hPle, hGg, hGp, hHg, hShc, _, hShp⟩ :=
      exists_padded_instance inst₀ host₀ pad
    have hcard_k : Fintype.card inst.T = S.k := by omega
    have hSat : S.Satisfies inst host := by
      refine ⟨hcard_k, ?_, ?_, ?_, ?_⟩
      · intro g hg
        have hmg := hm_ig g hg
        have h101 : 101 * b ≤ g := by dsimp [b]; omega
        exact hGg g (hasEulerGenus_mono (hE0.trans h101) (hasEulerGenus_le_edges inst₀.G))
      · intro p hp
        have hmp := hm_id p hp
        have h2b : 2 * b ≤ p := by dsimp [b]; omega
        exact hGp p (hasPlanarizingSet_mono (hV0.trans h2b) (hasPlanarizingSet_card inst₀.G))
      · intro g hg
        have hmg := hm_hg g hg
        have h101 : 101 * b ≤ g := by dsimp [b]; omega
        exact hHg g (hasEulerGenus_mono (hEH0.trans h101) (hasEulerGenus_le_edges host₀.H))
      · intro p hp
        have hmp := hm_hd p hp
        have h2b : 2 * b ≤ p := by dsimp [b]; omega
        exact ⟨Sh, hShc.trans (hX0.trans h2b), hShp⟩
    have hPpos : 0 < inst.optP := lt_of_lt_of_le hP0 hPle
    have hEpos : 0 < inst.optE := lt_of_lt_of_le hPpos inst.eq_order.1
    -- Compare `F(m) ≤ 9 * F(b)` via `m ≤ 256 * b` and `F_mul_le`:
    have hm_le_256b : (S.effectiveM : ℝ) ≤ 256 * (b : ℝ) := by
      have hnat : S.effectiveM ≤ 256 * b := by dsimp [b]; omega
      exact_mod_cast hnat
    have hF_cmp : F (S.effectiveM : ℝ) ≤ 9 * F (b : ℝ) := by
      have h1 : F (S.effectiveM : ℝ) ≤ F (256 * (b : ℝ)) := F_mono (by positivity) hm_le_256b
      have h2 := F_mul_le (c := 256) (x := (b : ℝ)) (by norm_num) (by positivity)
      have hlog : Real.logb 2 256 = 8 := by
        rw [show (256 : ℝ) = (2 : ℝ) ^ (8 : ℕ) by norm_num, Real.logb_pow,
          Real.logb_self_eq_one (by norm_num)]
        norm_num
      rw [hlog] at h2
      linarith
    have hc0_le : c0Const ≤ c1Const / 9 := min_le_left _ _
    have hgap : c0Const * F (S.effectiveM : ℝ) ≤ inst.optI / inst.optE := by
      rw [hIeq, hEeq]
      calc c0Const * F (S.effectiveM : ℝ)
          ≤ (c1Const / 9) * (9 * F (b : ℝ)) :=
            mul_le_mul hc0_le hF_cmp (F_pos (by positivity)).le (by linarith [c1Const_pos])
        _ = c1Const * F (b : ℝ) := by ring
        _ ≤ inst₀.optI / inst₀.optE := hgap0
    exact ⟨inst, host, hSat, hPpos, hEpos, hgap⟩
  · -- Bounded initial range `S.effectiveM < mThreshConst`: unit path gives `I = E = P = 1`!
    have hm_le : (S.effectiveM : ℝ) ≤ (mThreshConst : ℝ) := by exact_mod_cast Nat.le_of_not_ge hm_big
    have hF_le : F (S.effectiveM : ℝ) ≤ F (mThreshConst : ℝ) := F_mono (by positivity) hm_le
    have hFm_pos : 0 < F (mThreshConst : ℝ) := F_pos (by positivity)
    obtain ⟨hP, hE, hI⟩ := pathInst_optima S.k S.hk
    refine ⟨pathInst S.k S.hk, pathHost S.k S.hk, pathInst_satisfies S, by linarith, by linarith, ?_⟩
    rw [hI, hE, div_one]
    have hc0_le : c0Const ≤ 1 / F (mThreshConst : ℝ) := min_le_right _ _
    calc c0Const * F (S.effectiveM : ℝ)
        ≤ (1 / F (mThreshConst : ℝ)) * F (mThreshConst : ℝ) :=
          mul_le_mul hc0_le hF_le (F_pos (by positivity)).le (by positivity)
      _ = 1 := by field_simp [hFm_pos.ne']

/-- **Theorem 1.1 (`thm:main`, Budget theorem — Full Combined Form, Eq. `(eq:main)`)**:
There exist absolute constants `c₀, C₀ > 0` (`c0Const`, `C0Const`) such that for EVERY fixed
terminal count `k ≥ 2` and ANY combination of Euler-genus and planarizing vertex-deletion budgets
on the input cost graph, the terminal host graph, or both (with `m` the minimum of `k` and all
imposed budgets):
1. `c₀ F(m) ≤ Gap_E(C) ≤ Gap_P(C) ≤ C₀ F(m)`;
2. Every instance-host pair in `C` satisfies `I ≤ C₀ F(m) P` (including when `P = 0`). -/
theorem thm_main :
    0 < c0Const ∧ 0 < C0Const ∧
    (∀ S : BudgetSpec,
      c0Const * F (S.effectiveM : ℝ) ≤ GapE S ∧
      GapE S ≤ GapP S ∧
      GapP S ≤ C0Const * F (S.effectiveM : ℝ)) ∧
    (∀ (S : BudgetSpec) (inst : ZeroExtInstance) (host : inst.HostGraph),
      S.Satisfies inst host →
      inst.optI ≤ C0Const * F (S.effectiveM : ℝ) * inst.optP) := by
  refine ⟨c0Const_pos, C0Const_pos, ?_, fun S inst host hS => thm_main_upper_pointwise S inst host hS⟩
  intro S
  obtain ⟨inst_w, host_w, hSat_w, hP_w, hE_w, hgap_w⟩ := thm_main_lower_witness S
  have hP_ne : { r : ℝ | ∃ (inst : ZeroExtInstance) (host : inst.HostGraph),
      S.Satisfies inst host ∧ 0 < inst.optP ∧ r = inst.optI / inst.optP }.Nonempty :=
    ⟨inst_w.optI / inst_w.optP, inst_w, host_w, hSat_w, hP_w, rfl⟩
  have hE_ne : { r : ℝ | ∃ (inst : ZeroExtInstance) (host : inst.HostGraph),
      S.Satisfies inst host ∧ 0 < inst.optE ∧ r = inst.optI / inst.optE }.Nonempty :=
    ⟨inst_w.optI / inst_w.optE, inst_w, host_w, hSat_w, hE_w, rfl⟩
  have hP_bdd : BddAbove { r : ℝ | ∃ (inst : ZeroExtInstance) (host : inst.HostGraph),
      S.Satisfies inst host ∧ 0 < inst.optP ∧ r = inst.optI / inst.optP } := by
    refine ⟨C0Const * F (S.effectiveM : ℝ), ?_⟩
    rintro _ ⟨inst, host, hSat, hPpos, rfl⟩
    exact (div_le_iff₀ hPpos).mpr (thm_main_upper_pointwise S inst host hSat)
  have hE_le_P : ∀ r ∈ { r : ℝ | ∃ (inst : ZeroExtInstance) (host : inst.HostGraph),
      S.Satisfies inst host ∧ 0 < inst.optE ∧ r = inst.optI / inst.optE },
      r ≤ GapP S := by
    rintro _ ⟨inst, host, hSat, hEpos, rfl⟩
    have hPpos : 0 < inst.optP := by
      by_contra hle; push Not at hle
      have hP0 : inst.optP = 0 := le_antisymm hle inst.optP_nonneg
      have hI0 := thm_main_upper_pointwise S inst host hSat
      rw [hP0, mul_zero] at hI0
      linarith [inst.eq_order.2]
    have hdiv : inst.optI / inst.optE ≤ inst.optI / inst.optP :=
      div_le_div_of_nonneg_left inst.optI_nonneg hPpos inst.eq_order.1
    exact hdiv.trans (le_csSup hP_bdd ⟨inst, host, hSat, hPpos, rfl⟩)
  have hE_bdd : BddAbove { r : ℝ | ∃ (inst : ZeroExtInstance) (host : inst.HostGraph),
      S.Satisfies inst host ∧ 0 < inst.optE ∧ r = inst.optI / inst.optE } :=
    ⟨GapP S, hE_le_P⟩
  refine ⟨?_, ?_, ?_⟩
  · exact hgap_w.trans (le_csSup hE_bdd ⟨inst_w, host_w, hSat_w, hE_w, rfl⟩)
  · exact csSup_le hE_ne hE_le_P
  · exact csSup_le hP_ne fun r hr => by
      rcases hr with ⟨inst, host, hSat, hPpos, rfl⟩
      exact (div_le_iff₀ hPpos).mpr (thm_main_upper_pointwise S inst host hSat)

/-- **Theorem 1.1, Clause 1 (Euler genus at most `g`, `m = min {k, g}`)**:
Applies when Euler genus `≤ g` is imposed on the input graph, on the terminal host, or on both. -/
theorem thm_main_eulerGenus (k g : ℕ) (hk : 2 ≤ k)
    (onInput onHost : Bool) (hactive : onInput = true ∨ onHost = true) :
    let S : BudgetSpec :=
      { k := k, hk := hk
        inputGenus := if onInput then some g else none
        hostGenus := if onHost then some g else none }
    S.effectiveM = min k g ∧
    c0Const * F ((min k g : ℕ) : ℝ) ≤ GapE S ∧
    GapE S ≤ GapP S ∧
    GapP S ≤ C0Const * F ((min k g : ℕ) : ℝ) := by
  intro S
  have hm : S.effectiveM = min k g := by
    cases onInput <;> cases onHost <;> simp [S, BudgetSpec.effectiveM] at hactive ⊢
  have hmain := thm_main.2.2.1 S
  rw [hm] at hmain
  exact ⟨hm, hmain⟩

/-- **Theorem 1.1, Clause 2 (Planarizing vertex set of size at most `p`, `m = min {k, p}`)**:
Applies when deletion of `≤ p` vertices to planarity is imposed on the input graph, on the
terminal host, or on both. -/
theorem thm_main_planarizingSet (k p : ℕ) (hk : 2 ≤ k)
    (onInput onHost : Bool) (hactive : onInput = true ∨ onHost = true) :
    let S : BudgetSpec :=
      { k := k, hk := hk
        inputDeletion := if onInput then some p else none
        hostDeletion := if onHost then some p else none }
    S.effectiveM = min k p ∧
    c0Const * F ((min k p : ℕ) : ℝ) ≤ GapE S ∧
    GapE S ≤ GapP S ∧
    GapP S ≤ C0Const * F ((min k p : ℕ) : ℝ) := by
  intro S
  have hm : S.effectiveM = min k p := by
    cases onInput <;> cases onHost <;> simp [S, BudgetSpec.effectiveM] at hactive ⊢
  have hmain := thm_main.2.2.1 S
  rw [hm] at hmain
  exact ⟨hm, hmain⟩

end BudgetTheorem

end ZeroExt
