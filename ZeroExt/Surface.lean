module
public import ZeroExt.RibbonGraph
public import ZeroExt.LP

@[expose] public section
noncomputable section
namespace ZeroExt
open Finset
open scoped Classical

/-! ### Part 1: Combinatorial Surface Embeddings, Euler Genus, Planarity, and Planarizing Sets -/

/-- Re-wrap a `RibbonGraph` across any `Fintype`/`DecidableEq` instances (which are subsingletons). -/
def castRibbon {V E : Type} {fV₁ fV₂ : Fintype V} {dV₁ dV₂ : DecidableEq V}
    {fE₁ fE₂ : Fintype E} {dE₁ dE₂ : DecidableEq E}
    (R : @RibbonGraph V E fV₁ dV₁ fE₁ dE₁) : @RibbonGraph V E fV₂ dV₂ fE₂ dE₂ :=
  @RibbonGraph.mk V E fV₂ dV₂ fE₂ dE₂
    (@RibbonGraph.vert V E fV₁ dV₁ fE₁ dE₁ R)
    (@RibbonGraph.rot V E fV₁ dV₁ fE₁ dE₁ R)
    (@RibbonGraph.rot_vert V E fV₁ dV₁ fE₁ dE₁ R)
    (@RibbonGraph.rot_trans V E fV₁ dV₁ fE₁ dE₁ R)
    (@RibbonGraph.twist V E fV₁ dV₁ fE₁ dE₁ R)

theorem eulerDefect_castRibbon {V E : Type} {fV₁ fV₂ : Fintype V} {dV₁ dV₂ : DecidableEq V}
    {fE₁ fE₂ : Fintype E} {dE₁ dE₂ : DecidableEq E}
    (R : @RibbonGraph V E fV₁ dV₁ fE₁ dE₁) :
    @RibbonGraph.eulerDefect V E fV₂ dV₂ fE₂ dE₂ (@castRibbon V E fV₁ fV₂ dV₁ dV₂ fE₁ fE₂ dE₁ dE₂ R) =
    @RibbonGraph.eulerDefect V E fV₁ dV₁ fE₁ dE₁ R := by
  obtain rfl : fV₁ = fV₂ := Subsingleton.elim _ _
  obtain rfl : dV₁ = dV₂ := Subsingleton.elim _ _
  obtain rfl : fE₁ = fE₂ := Subsingleton.elim _ _
  obtain rfl : dE₁ = dE₂ := Subsingleton.elim _ _
  rfl

/-- A combinatorial cellular surface embedding (signed rotation system / ribbon graph) of a
finite simple graph `G` with edge set `G.edgeSet`. -/
structure RibbonEmbedding {V : Type} [Fintype V] (G : SimpleGraph V) where
  R : RibbonGraph V G.edgeSet
  endpoints_eq : ∀ e : G.edgeSet, s(R.vert (e, false), R.vert (e, true)) = e.1

namespace RibbonEmbedding

variable {V : Type} [Fintype V] {G : SimpleGraph V}

theorem endpoints_ne (E : RibbonEmbedding G) (e : G.edgeSet) :
    E.R.vert (e, false) ≠ E.R.vert (e, true) := by
  have hnd : ¬ e.1.IsDiag := G.not_isDiag_of_mem_edgeSet e.2
  rw [← E.endpoints_eq e] at hnd
  simpa [Sym2.mk_isDiag_iff] using hnd

theorem underlying_eq (E : RibbonEmbedding G) : E.R.underlying = G := by
  ext u v
  constructor
  · rintro ⟨huv, e, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
    · have he := E.endpoints_eq e
      rw [h1, h2] at he
      have hm : s(u, v) ∈ G.edgeSet := he ▸ e.2
      exact G.mem_edgeSet.mp hm
    · have he := E.endpoints_eq e
      rw [h1, h2, Sym2.eq_swap] at he
      have hm : s(u, v) ∈ G.edgeSet := he ▸ e.2
      exact G.mem_edgeSet.mp hm
  · intro hadj
    refine ⟨G.ne_of_adj hadj, ⟨s(u, v), G.mem_edgeSet.mpr hadj⟩, ?_⟩
    have he := E.endpoints_eq ⟨s(u, v), G.mem_edgeSet.mpr hadj⟩
    exact Sym2.eq_iff.mp he

theorem edge_unique (E : RibbonEmbedding G) (e₁ e₂ : G.edgeSet)
    (h : ({E.R.vert (e₁, false), E.R.vert (e₁, true)} : Finset V) =
         {E.R.vert (e₂, false), E.R.vert (e₂, true)}) : e₁ = e₂ := by
  apply Subtype.ext
  rw [← E.endpoints_eq e₁, ← E.endpoints_eq e₂, Sym2.eq_iff]
  have h1 : E.R.vert (e₁, false) ∈ ({E.R.vert (e₂, false), E.R.vert (e₂, true)} : Finset V) :=
    h ▸ mem_insert_self _ _
  have h2 : E.R.vert (e₁, true) ∈ ({E.R.vert (e₂, false), E.R.vert (e₂, true)} : Finset V) :=
    h ▸ mem_insert_of_mem (mem_singleton_self _)
  simp only [mem_insert, mem_singleton] at h1 h2
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
  · exact (E.endpoints_ne e₁ (h1.trans h2.symm)).elim
  · exact Or.inl ⟨h1, h2⟩
  · exact Or.inr ⟨h1, h2⟩
  · exact (E.endpoints_ne e₁ (h1.trans h2.symm)).elim

end RibbonEmbedding

/-- A finite simple graph `G` has Euler genus at most `g` if it admits a cellular ribbon-graph
embedding of Euler defect `2c - v + e - f ≤ g`. -/
def HasEulerGenus {V : Type} [Fintype V] (G : SimpleGraph V) (g : ℕ) : Prop :=
  ∃ E : RibbonEmbedding G, E.R.eulerDefect ≤ (g : ℤ)

/-- Planarity is Euler genus `0`. -/
def IsPlanar {V : Type} [Fintype V] (G : SimpleGraph V) : Prop :=
  HasEulerGenus G 0

/-- A graph admits a planarizing vertex deletion set of size at most `p`. -/
def HasPlanarizingSet {V : Type} [Fintype V] (G : SimpleGraph V) (p : ℕ) : Prop :=
  ∃ S : Finset V, S.card ≤ p ∧ IsPlanar (G.induce { v : V | v ∉ S })

theorem hasEulerGenus_fintype_congr {V : Type} {f₁ f₂ : Fintype V} {G : SimpleGraph V} {g : ℕ}
    (h : @HasEulerGenus V f₁ G g) : @HasEulerGenus V f₂ G g := by
  obtain rfl : f₁ = f₂ := Subsingleton.elim _ _
  exact h

theorem hasEulerGenus_mono {V : Type} [Fintype V] {G : SimpleGraph V} {g₁ g₂ : ℕ}
    (hle : g₁ ≤ g₂) (h : HasEulerGenus G g₁) : HasEulerGenus G g₂ := by
  rcases h with ⟨E, hE⟩
  exact ⟨E, hE.trans (by exact_mod_cast hle)⟩

theorem hasPlanarizingSet_mono {V : Type} [Fintype V] {G : SimpleGraph V} {p₁ p₂ : ℕ}
    (hle : p₁ ≤ p₂) (h : HasPlanarizingSet G p₁) : HasPlanarizingSet G p₂ := by
  rcases h with ⟨S, hSc, hSp⟩
  exact ⟨S, hSc.trans hle, hSp⟩

/-- Deleting all vertices outside `A` from a ribbon graph `R` whose darts all land in `A`
preserves `eulerDefect` identically. -/
def restrictVerts {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (R : RibbonGraph V E) (A : Finset V) (hA : ∀ d : E × Bool, R.vert d ∈ A) :
    RibbonGraph { v : V // v ∈ A } E where
  vert d := ⟨R.vert d, hA d⟩
  rot := R.rot
  rot_vert d := Subtype.ext (R.rot_vert d)
  rot_trans d₁ d₂ h := R.rot_trans d₁ d₂ (congrArg Subtype.val h)
  twist := R.twist

theorem eulerDefect_restrictVerts {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (R : RibbonGraph V E) (A : Finset V) (hA : ∀ d : E × Bool, R.vert d ∈ A) :
    (restrictVerts R A hA).eulerDefect = R.eulerDefect := by
  let R' := restrictVerts R A hA
  let k : ℕ := (univ \ A).card
  have hV : Fintype.card { v : V // v ∈ A } + k = Fintype.card V := by
    have h1 : Fintype.card { v : V // v ∈ A } = A.card := Fintype.card_coe A
    have h2 : A.card + (univ \ A).card = (univ : Finset V).card := by
      rw [card_sdiff, inter_eq_left.mpr (subset_univ A)]
      have := card_le_card (subset_univ A); omega
    rw [card_univ] at h2
    omega
  have hno_out : ∀ v : V, v ∉ A → ∀ d : E × Bool, R.vert d ≠ v := fun v hv d h => hv (h ▸ hA d)
  have hiso : R'.isolatedVerts.card + k = R.isolatedVerts.card := by
    have hpart : R.isolatedVerts =
        R'.isolatedVerts.image Subtype.val ∪ (univ \ A) := by
      ext v
      simp only [mem_union, mem_image, mem_sdiff, mem_univ, true_and,
        RibbonGraph.isolatedVerts, mem_filter]
      constructor
      · intro hv
        by_cases hvA : v ∈ A
        · exact Or.inl ⟨⟨v, hvA⟩, fun d h => hv d (congrArg Subtype.val h), rfl⟩
        · exact Or.inr hvA
      · rintro (⟨⟨x, hxA⟩, hx, rfl⟩ | hvA)
        · intro d h; exact hx d (Subtype.ext h)
        · exact hno_out v hvA
    have hdisj : Disjoint (R'.isolatedVerts.image Subtype.val) (univ \ A) := by
      rw [Finset.disjoint_left]
      intro v h1 h2
      rcases mem_image.mp h1 with ⟨⟨x, hxA⟩, _, rfl⟩
      exact (mem_sdiff.mp h2).2 hxA
    rw [hpart, card_union_of_disjoint hdisj, card_image_of_injective _ Subtype.val_injective]
  have hreach_iff : ∀ a b : { v : V // v ∈ A },
      R'.underlying.Reachable a b ↔ R.underlying.Reachable a.1 b.1 := by
    intro a b
    constructor
    · rintro ⟨w⟩
      induction w with
      | nil => exact SimpleGraph.Reachable.refl _
      | @cons x y z hxy _ ih =>
        have hstep : R.underlying.Adj x.1 y.1 := by
          refine ⟨fun h => hxy.1 (Subtype.ext h), ?_⟩
          rcases hxy.2 with ⟨e, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
          · exact ⟨e, Or.inl ⟨congrArg Subtype.val h1, congrArg Subtype.val h2⟩⟩
          · exact ⟨e, Or.inr ⟨congrArg Subtype.val h1, congrArg Subtype.val h2⟩⟩
        exact hstep.reachable.trans ih
    · rintro ⟨w⟩
      have hwalk : ∀ {x y : V}, R.underlying.Walk x y → ∀ (hx : x ∈ A) (hy : y ∈ A),
          R'.underlying.Reachable ⟨x, hx⟩ ⟨y, hy⟩ := by
        intro x y wl
        induction wl with
        | nil => intro hx hy; exact SimpleGraph.Reachable.refl _
        | @cons x y z hxy _ ih =>
          intro hx hz
          have hy : y ∈ A := by
            rcases hxy.2 with ⟨e, ⟨_, rfl⟩ | ⟨rfl, _⟩⟩
            · exact hA (e, true)
            · exact hA (e, false)
          have hstep : R'.underlying.Adj ⟨x, hx⟩ ⟨y, hy⟩ := by
            refine ⟨fun h => hxy.1 (congrArg Subtype.val h), ?_⟩
            rcases hxy.2 with ⟨e, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
            · exact ⟨e, Or.inl ⟨Subtype.ext h1, Subtype.ext h2⟩⟩
            · exact ⟨e, Or.inr ⟨Subtype.ext h1, Subtype.ext h2⟩⟩
          exact hstep.reachable.trans (ih hy hz)
      exact hwalk w a.2 b.2
  have hout_walk : ∀ {x y : V}, R.underlying.Walk x y → x ∉ A → x = y := by
    intro x y wl hx
    cases wl with
    | nil => rfl
    | cons hxy _ =>
      rcases hxy.2 with ⟨e, ⟨h1, _⟩ | ⟨_, h2⟩⟩
      · exact (hno_out x hx (e, false) h1).elim
      · exact (hno_out x hx (e, true) h2).elim
  have hc : R'.numComps + k = R.numComps := by
    unfold RibbonGraph.numComps
    let B : Finset V := univ \ A
    have hcard_sum : Fintype.card (Quotient R'.compSetoid ⊕ B) =
        Fintype.card (Quotient R.compSetoid) := by
      apply Fintype.card_congr
      refine
        { toFun := Sum.elim
            (Quotient.lift (fun a => Quotient.mk R.compSetoid a.1)
              (fun a b hab => @Quotient.sound V R.compSetoid a.1 b.1 ((hreach_iff a b).mp hab)))
            (fun v => Quotient.mk R.compSetoid v.1)
          invFun := Quotient.lift (fun v =>
            if hv : v ∈ A then Sum.inl (Quotient.mk R'.compSetoid ⟨v, hv⟩)
            else Sum.inr ⟨v, mem_sdiff.mpr ⟨mem_univ v, hv⟩⟩)
            (fun a b hab => by
              by_cases ha : a ∈ A
              · have hb : b ∈ A := by
                  by_contra hb
                  rcases hab.symm with ⟨w⟩
                  exact hb (hout_walk w hb ▸ ha)
                simp only [ha, hb, dite_true]; congr 1
                exact @Quotient.sound _ R'.compSetoid _ _ ((hreach_iff ⟨a, ha⟩ ⟨b, hb⟩).mpr hab)
              · rcases hab with ⟨w⟩
                have heq : a = b := hout_walk w ha
                subst heq; simp [ha])
          left_inv := fun s => by
            cases s with
            | inl q => refine Quotient.inductionOn q fun ⟨x, hx⟩ => ?_; simp [hx]
            | inr v =>
              have hv : v.1 ∉ A := (mem_sdiff.mp v.2).2
              simp [hv]
          right_inv := fun q => Quotient.inductionOn q fun v => by
            by_cases hv : v ∈ A <;> simp [hv] }
    rw [Fintype.card_sum, Fintype.card_coe] at hcard_sum
    exact hcard_sum
  have horb : numOrbits R'.alpha R'.beta = numOrbits R.alpha R.beta := rfl
  change R'.eulerDefect = R.eulerDefect
  unfold RibbonGraph.eulerDefect RibbonGraph.numFaces
  omega

/-- Subgraph monotonicity of Euler genus. -/
theorem hasEulerGenus_of_le {V : Type} [Fintype V] {H G : SimpleGraph V} {g : ℕ}
    (hle : H ≤ G) (hG : HasEulerGenus G g) : HasEulerGenus H g := by
  rcases hG with ⟨E, hE⟩
  let S : Finset G.edgeSet := univ.filter fun e : G.edgeSet => e.1 ∈ H.edgeSet
  let R₁ := E.R.restrictEdges S
  let eE : { e : G.edgeSet // e ∈ S } ≃ H.edgeSet :=
    { toFun := fun e => ⟨e.1.1, (mem_filter.mp e.2).2⟩
      invFun := fun e => ⟨⟨e.1, SimpleGraph.edgeSet_mono hle e.2⟩, mem_filter.mpr ⟨mem_univ _, e.2⟩⟩
      left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
      right_inv := fun ⟨_, _⟩ => rfl }
  refine ⟨⟨R₁.reindex (Equiv.refl V) eE, fun e => E.endpoints_eq ⟨e.1, SimpleGraph.edgeSet_mono hle e.2⟩⟩, ?_⟩
  rw [RibbonGraph.eulerDefect_reindex]
  exact (E.R.eulerDefect_restrictEdges_le S).trans hE

/-- Induced-subgraph monotonicity of Euler genus. -/
theorem hasEulerGenus_induce {V : Type} [Fintype V] {G : SimpleGraph V} {g : ℕ}
    (A : Set V) (hG : HasEulerGenus G g) : HasEulerGenus (G.induce A) g := by
  rcases hG with ⟨E, hE⟩
  let Af : Finset V := univ.filter fun v => v ∈ A
  let S : Finset G.edgeSet := univ.filter fun e : G.edgeSet =>
    E.R.vert (e, false) ∈ Af ∧ E.R.vert (e, true) ∈ Af
  let R₁ := E.R.restrictEdges S
  have hA : ∀ d : { e : G.edgeSet // e ∈ S } × Bool, R₁.vert d ∈ Af := by
    rintro ⟨⟨e, he⟩, b⟩
    have hmem := (mem_filter.mp he).2
    cases b; exact hmem.1; exact hmem.2
  let R₂ := restrictVerts R₁ Af hA
  let eV : { v : V // v ∈ Af } ≃ A :=
    { toFun := fun v => ⟨v.1, (mem_filter.mp v.2).2⟩
      invFun := fun v => ⟨v.1, mem_filter.mpr ⟨mem_univ _, v.2⟩⟩
      left_inv := fun ⟨_, _⟩ => rfl
      right_inv := fun ⟨_, _⟩ => rfl }
  let eE : { e : G.edgeSet // e ∈ S } ≃ (G.induce A).edgeSet :=
    { toFun := fun ⟨e, he⟩ =>
        let hmem := (mem_filter.mp he).2
        let u : A := ⟨E.R.vert (e, false), (mem_filter.mp hmem.1).2⟩
        let v : A := ⟨E.R.vert (e, true), (mem_filter.mp hmem.2).2⟩
        ⟨s(u, v), by
          change (G.induce A).Adj u v
          change G.Adj u.1 v.1
          rw [← G.mem_edgeSet, E.endpoints_eq e]; exact e.2⟩
      invFun := fun e =>
        ⟨⟨Sym2.map Subtype.val e.1, by
            rcases e with ⟨p, hp⟩
            induction p using Sym2.ind with
            | _ a b => exact hp⟩,
          by
            refine mem_filter.mpr ⟨mem_univ _, ?_⟩
            rcases e with ⟨p, hp⟩
            induction p using Sym2.ind with
            | _ a b =>
              have hEq := E.endpoints_eq ⟨s(a.1, b.1), hp⟩
              rcases Sym2.eq_iff.mp hEq with ⟨h1, h2⟩ | ⟨h1, h2⟩
              · exact ⟨mem_filter.mpr ⟨mem_univ _, h1 ▸ a.2⟩, mem_filter.mpr ⟨mem_univ _, h2 ▸ b.2⟩⟩
              · exact ⟨mem_filter.mpr ⟨mem_univ _, h1 ▸ b.2⟩, mem_filter.mpr ⟨mem_univ _, h2 ▸ a.2⟩⟩⟩
      left_inv := fun ⟨e, he⟩ => by
        apply Subtype.ext; apply Subtype.ext
        change Sym2.map Subtype.val s(⟨E.R.vert (e, false), _⟩, ⟨E.R.vert (e, true), _⟩) = e.1
        simpa using E.endpoints_eq e
      right_inv := fun ⟨p, hp⟩ => by
        apply Subtype.ext
        induction p using Sym2.ind with
        | _ a b =>
          have hEq := E.endpoints_eq ⟨s(a.1, b.1), hp⟩
          change s(⟨E.R.vert (⟨s(a.1, b.1), hp⟩, false), _⟩, ⟨E.R.vert (⟨s(a.1, b.1), hp⟩, true), _⟩) = s(a, b)
          rw [Sym2.eq_iff]
          rcases Sym2.eq_iff.mp hEq with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact Or.inl ⟨Subtype.ext h1, Subtype.ext h2⟩
          · exact Or.inr ⟨Subtype.ext h1, Subtype.ext h2⟩ }
  refine ⟨⟨castRibbon (R₂.reindex eV eE), fun e => ?_⟩, ?_⟩
  · rcases e with ⟨p, hp⟩
    induction p using Sym2.ind with
    | _ a b =>
      have hEq := E.endpoints_eq ⟨s(a.1, b.1), hp⟩
      change s(⟨E.R.vert (⟨s(a.1, b.1), hp⟩, false), _⟩, ⟨E.R.vert (⟨s(a.1, b.1), hp⟩, true), _⟩) = s(a, b)
      rw [Sym2.eq_iff]
      rcases Sym2.eq_iff.mp hEq with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl ⟨Subtype.ext h1, Subtype.ext h2⟩
      · exact Or.inr ⟨Subtype.ext h1, Subtype.ext h2⟩
  · rw [eulerDefect_castRibbon, RibbonGraph.eulerDefect_reindex, eulerDefect_restrictVerts]
    exact (E.R.eulerDefect_restrictEdges_le S).trans hE

/-- Graph isomorphism preserves Euler genus. -/
theorem hasEulerGenus_iso {V W : Type} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} {g : ℕ}
    (iso : G ≃g H) (hG : HasEulerGenus G g) : HasEulerGenus H g := by
  rcases hG with ⟨E, hE⟩
  let eE : G.edgeSet ≃ H.edgeSet :=
    { toFun := fun e => ⟨Sym2.map iso e.1, by
        rcases e with ⟨p, hp⟩
        induction p using Sym2.ind with
        | _ a b => exact iso.map_rel_iff.mpr hp⟩
      invFun := fun e => ⟨Sym2.map iso.symm e.1, by
        rcases e with ⟨p, hp⟩
        induction p using Sym2.ind with
        | _ a b => exact iso.symm.map_rel_iff.mpr hp⟩
      left_inv := fun ⟨p, _⟩ => by
        apply Subtype.ext; induction p using Sym2.ind with
        | _ a b => simp
      right_inv := fun ⟨p, _⟩ => by
        apply Subtype.ext; induction p using Sym2.ind with
        | _ a b => simp }
  refine ⟨⟨E.R.reindex iso.toEquiv eE, fun e => ?_⟩, ?_⟩
  · rcases e with ⟨p, hp⟩
    induction p using Sym2.ind with
    | _ a b =>
      have hEq := E.endpoints_eq (eE.symm ⟨s(a, b), hp⟩)
      change s(iso (E.R.vert (eE.symm ⟨s(a, b), hp⟩, false)),
             iso (E.R.vert (eE.symm ⟨s(a, b), hp⟩, true))) = s(a, b)
      change Sym2.map iso s(E.R.vert (eE.symm ⟨s(a, b), hp⟩, false),
             E.R.vert (eE.symm ⟨s(a, b), hp⟩, true)) = s(a, b)
      rw [hEq]
      simp [eE]
  · rw [RibbonGraph.eulerDefect_reindex]; exact hE

/-- Cyclic shift `i ↦ (i + 1) mod n` on `Fin n` (`n > 0`). -/
def finShift (n : ℕ) (hn : 0 < n) : Equiv.Perm (Fin n) where
  toFun i := ⟨(i.1 + 1) % n, Nat.mod_lt _ hn⟩
  invFun i := ⟨(i.1 + n - 1) % n, Nat.mod_lt _ hn⟩
  left_inv := fun ⟨i, hi⟩ => Fin.ext (by
    dsimp only
    by_cases h1 : i + 1 < n
    · rw [Nat.mod_eq_of_lt h1]
      have : i + 1 + n - 1 = i + n := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hi]
    · have heq : i + 1 = n := by omega
      rw [heq, Nat.mod_self, zero_add, Nat.mod_eq_of_lt (by omega)]; omega)
  right_inv := fun ⟨i, hi⟩ => Fin.ext (by
    dsimp only
    by_cases h0 : i = 0
    · subst h0
      rw [zero_add, Nat.mod_eq_of_lt (by omega : n - 1 < n), show n - 1 + 1 = n by omega, Nat.mod_self]
    · have h1 : i + n - 1 = (i - 1) + n := by omega
      rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : i - 1 < n),
        show i - 1 + 1 = i by omega, Nat.mod_eq_of_lt hi])

/-- Build a canonical cyclic permutation on a nonempty finite type `α` (`i ↦ (i + 1) mod |α|`). -/
def cyclicPerm (α : Type) [Fintype α] : Equiv.Perm α :=
  let e := Fintype.equivFin α
  if h : Fintype.card α = 0 then 1
  else e.trans ((finShift (Fintype.card α) (Nat.pos_of_ne_zero h)).trans e.symm)

theorem cyclicPerm_trans (α : Type) [Fintype α] (x y : α) :
    ∃ k : ℕ, (cyclicPerm α ^ k) x = y := by
  have hpos : 0 < Fintype.card α := Fintype.card_pos_iff.mpr ⟨x⟩
  have hne : Fintype.card α ≠ 0 := hpos.ne'
  let n := Fintype.card α
  let e := Fintype.equivFin α
  let shift := finShift n hpos
  have hcp : cyclicPerm α = e.trans (shift.trans e.symm) := by
    unfold cyclicPerm; simp only [hne, dite_false]; rfl
  have hpow_shift : ∀ k : ℕ, ∀ i : Fin n, ((shift ^ k) i).1 = (i.1 + k) % n := fun k => by
    induction k with
    | zero => intro ⟨i, hi⟩; simp [Nat.mod_eq_of_lt hi]
    | succ k ih =>
      intro i
      rw [pow_succ', Equiv.Perm.mul_apply]
      change (((shift ^ k) i).1 + 1) % n = (i.1 + (k + 1)) % n
      rw [ih i, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, add_assoc]
  have hpow : ∀ k : ℕ, (cyclicPerm α ^ k) x = e.symm ((shift ^ k) (e x)) := fun k => by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', Equiv.Perm.mul_apply, ih, hcp, pow_succ', Equiv.Perm.mul_apply]
      simp [Equiv.trans_apply]
  refine ⟨(e y).1 + n - (e x).1, ?_⟩
  rw [hpow]
  apply e.injective
  rw [Equiv.apply_symm_apply]
  apply Fin.ext
  rw [hpow_shift]
  have hlt1 : (e x).1 < n := (e x).2
  have hlt2 : (e y).1 < n := (e y).2
  have hadd : (e x).1 + ((e y).1 + n - (e x).1) = (e y).1 + n := by omega
  rw [hadd, Nat.add_mod_right, Nat.mod_eq_of_lt hlt2]

/-- Every finite simple graph `G` admits an untwisted cellular ribbon embedding with Euler genus
at most `|E(G)|` (Section 5: "A graph with `e` edges has Euler genus at most `e`"). -/
theorem hasEulerGenus_le_edges {V : Type} [Fintype V] (G : SimpleGraph V) :
    HasEulerGenus G (Fintype.card G.edgeSet) := by
  have hchoose : ∀ e : G.edgeSet, ∃ p : V × V, s(p.1, p.2) = e.1 := fun e => by
    rcases e with ⟨p, _⟩
    induction p using Sym2.ind with
    | _ a b => exact ⟨(a, b), rfl⟩
  let vertFn : G.edgeSet × Bool → V := fun d =>
    if d.2 then (hchoose d.1).choose.2 else (hchoose d.1).choose.1
  let fiber (v : V) := { d : G.edgeSet × Bool // vertFn d = v }
  let rotFn : G.edgeSet × Bool → G.edgeSet × Bool := fun d =>
    (cyclicPerm (fiber (vertFn d)) ⟨d, rfl⟩).1
  have hrot_vert : ∀ d, vertFn (rotFn d) = vertFn d := fun d =>
    (cyclicPerm (fiber (vertFn d)) ⟨d, rfl⟩).2
  let invFn : G.edgeSet × Bool → G.edgeSet × Bool := fun d =>
    ((cyclicPerm (fiber (vertFn d))).symm ⟨d, rfl⟩).1
  have hfib_rot : ∀ {v₁ v₂ : V} (hv : v₁ = v₂) (a : fiber v₁) (b : fiber v₂),
      a.1 = b.1 → (cyclicPerm (fiber v₁) a).1 = (cyclicPerm (fiber v₂) b).1 := fun hv a b hab => by
    subst hv; have : a = b := Subtype.ext hab; rw [this]
  have hfib_inv : ∀ {v₁ v₂ : V} (hv : v₁ = v₂) (a : fiber v₁) (b : fiber v₂),
      a.1 = b.1 → ((cyclicPerm (fiber v₁)).symm a).1 = ((cyclicPerm (fiber v₂)).symm b).1 := fun hv a b hab => by
    subst hv; have : a = b := Subtype.ext hab; rw [this]
  let rotPerm : Equiv.Perm (G.edgeSet × Bool) :=
    { toFun := rotFn
      invFun := invFn
      left_inv := fun d => by
        dsimp only [invFn, rotFn]
        let y := cyclicPerm (fiber (vertFn d)) ⟨d, rfl⟩
        rw [hfib_inv y.2 ⟨y.1, rfl⟩ y rfl]
        exact congrArg Subtype.val (Equiv.symm_apply_apply (cyclicPerm (fiber (vertFn d))) ⟨d, rfl⟩)
      right_inv := fun d => by
        dsimp only [invFn, rotFn]
        let y := (cyclicPerm (fiber (vertFn d))).symm ⟨d, rfl⟩
        rw [hfib_rot y.2 ⟨y.1, rfl⟩ y rfl]
        exact congrArg Subtype.val (Equiv.apply_symm_apply (cyclicPerm (fiber (vertFn d))) ⟨d, rfl⟩) }
  have hpow_fib : ∀ (v : V) (k : ℕ) (x : fiber v),
      (rotPerm ^ k) x.1 = ((cyclicPerm (fiber v) ^ k) x).1 := fun v k => by
    induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro x
      rw [pow_succ', Equiv.Perm.mul_apply, ih x, pow_succ', Equiv.Perm.mul_apply]
      dsimp only [rotPerm, Equiv.coe_fn_mk, rotFn]
      let y := (cyclicPerm (fiber v) ^ k) x
      exact hfib_rot y.2 ⟨y.1, rfl⟩ y rfl
  let R : RibbonGraph V G.edgeSet :=
    { vert := vertFn
      rot := rotPerm
      rot_vert := hrot_vert
      rot_trans := fun d₁ d₂ h => by
        obtain ⟨k, hk⟩ := cyclicPerm_trans (fiber (vertFn d₁)) ⟨d₁, rfl⟩ ⟨d₂, h.symm⟩
        exact ⟨k, by rw [hpow_fib (vertFn d₁) k ⟨d₁, rfl⟩, hk]⟩
      twist := fun _ => false }
  refine ⟨⟨R, fun e => (hchoose e).choose_spec⟩, R.eulerDefect_le_edges⟩

theorem isPlanar_of_edgeless {V : Type} [Fintype V] {G : SimpleGraph V}
    (hE : IsEmpty G.edgeSet) : IsPlanar G := by
  have h := hasEulerGenus_le_edges G
  rwa [Fintype.card_eq_zero] at h

theorem isPlanar_of_card_le_one {V : Type} [Fintype V] (G : SimpleGraph V)
    (hc : Fintype.card V ≤ 1) : IsPlanar G := by
  apply isPlanar_of_edgeless
  refine ⟨fun ⟨p, hp⟩ => ?_⟩
  induction p using Sym2.ind with
  | _ a b =>
    have hne : a ≠ b := G.ne_of_adj hp
    have : Subsingleton V := Fintype.card_le_one_iff_subsingleton.mp hc
    exact hne (Subsingleton.elim a b)

/-- Adding an isolated vertex preserves Euler genus. -/
theorem hasEulerGenus_add_isolated {V : Type} [Fintype V] {G : SimpleGraph V} {g : ℕ}
    (hG : HasEulerGenus G g) :
    HasEulerGenus (SimpleGraph.fromRel fun a b : Option V =>
      match a, b with | some u, some v => G.Adj u v | _, _ => False) g := by
  rcases hG with ⟨E, hE⟩
  let G' : SimpleGraph (Option V) := SimpleGraph.fromRel fun a b =>
    match a, b with | some u, some v => G.Adj u v | _, _ => False
  change HasEulerGenus G' g
  have hadj_iff : ∀ a b : Option V, G'.Adj a b ↔ ∃ u v : V, a = some u ∧ b = some v ∧ G.Adj u v := by
    intro a b
    simp only [G', SimpleGraph.fromRel_adj]
    cases a <;> cases b <;> simp
    · constructor
      · rintro ⟨_, h | h⟩; exact h; exact h.symm
      · intro h; exact ⟨G.ne_of_adj h, Or.inl h⟩
  have hpre : ∀ e : G'.edgeSet, ∃ e₀ : G.edgeSet, Sym2.map some e₀.1 = e.1 := by
    rintro ⟨p, hp⟩
    induction p using Sym2.ind with
    | _ a b =>
      obtain ⟨u, v, rfl, rfl, huv⟩ := (hadj_iff a b).mp hp
      exact ⟨⟨s(u, v), huv⟩, rfl⟩
  let eE : G.edgeSet ≃ G'.edgeSet :=
    { toFun := fun e => ⟨Sym2.map some e.1, by
        rcases e with ⟨p, hp⟩
        induction p using Sym2.ind with
        | _ u v => exact (hadj_iff _ _).mpr ⟨u, v, rfl, rfl, hp⟩⟩
      invFun := fun e => (hpre e).choose
      left_inv := fun e => by
        apply Subtype.ext
        exact Sym2.map.injective (Option.some_injective V) (hpre _).choose_spec
      right_inv := fun e => Subtype.ext (hpre e).choose_spec }
  let R' : RibbonGraph (Option V) G.edgeSet :=
    { vert := fun d => some (E.R.vert d)
      rot := E.R.rot
      rot_vert := fun d => congrArg some (E.R.rot_vert d)
      rot_trans := fun d₁ d₂ h => E.R.rot_trans d₁ d₂ (Option.some.inj h)
      twist := E.R.twist }
  have hdef : R'.eulerDefect = E.R.eulerDefect := by
    have hnone : (none : Option V) ∈ R'.isolatedVerts := by
      refine mem_filter.mpr ⟨mem_univ _, fun d h => ?_⟩
      cases h
    have hdel := R'.eulerDefect_deleteIsolatedVert none hnone
    let eV : { x : Option V // x ≠ none } ≃ V :=
      { toFun := fun x => match h : x.1 with | some v => v | none => (x.2 h).elim
        invFun := fun v => ⟨some v, by simp⟩
        left_inv := fun ⟨ox, hx⟩ => by cases ox with | none => exact (hx rfl).elim | some _ => rfl
        right_inv := fun _ => rfl }
    have hre : castRibbon ((R'.deleteIsolatedVert none hnone).reindex eV (Equiv.refl G.edgeSet)) = E.R :=
      RibbonGraph.ext rfl rfl rfl
    rw [← hdel, ← (R'.deleteIsolatedVert none hnone).eulerDefect_reindex eV (Equiv.refl _),
      ← eulerDefect_castRibbon, hre]
  refine ⟨⟨castRibbon (R'.reindex (Equiv.refl (Option V)) eE), fun e => ?_⟩, ?_⟩
  · have hEq := E.endpoints_eq (eE.symm e)
    change Sym2.map some s(E.R.vert (eE.symm e, false), E.R.vert (eE.symm e, true)) = e.1
    rw [hEq]
    exact (hpre e).choose_spec
  · dsimp only
    rw [eulerDefect_castRibbon, RibbonGraph.eulerDefect_reindex, hdef]; exact hE

/-- Adding a new pendant leaf `none : Option V` attached to `v₀ : V` preserves Euler genus. -/
theorem hasEulerGenus_add_leaf {V : Type} [Fintype V] {G : SimpleGraph V} {g : ℕ}
    (v₀ : V) (hG : HasEulerGenus G g) :
    HasEulerGenus (SimpleGraph.fromRel fun a b : Option V =>
      match a, b with
      | some u, some v => G.Adj u v
      | none, some v => v = v₀
      | some u, none => u = v₀
      | none, none => False) g := by
  rcases hG with ⟨E, hE⟩
  let G' : SimpleGraph (Option V) := SimpleGraph.fromRel fun a b =>
    match a, b with
    | some u, some v => G.Adj u v
    | none, some v => v = v₀
    | some u, none => u = v₀
    | none, none => False
  change HasEulerGenus G' g
  have hadj_ss : ∀ u v : V, G'.Adj (some u) (some v) ↔ G.Adj u v := fun u v => by
    simp only [G', SimpleGraph.fromRel_adj, Option.some.injEq, ne_eq]
    exact ⟨fun ⟨_, h⟩ => h.elim id SimpleGraph.Adj.symm, fun h => ⟨G.ne_of_adj h, Or.inl h⟩⟩
  have hadj_ns : ∀ v : V, G'.Adj none (some v) ↔ v = v₀ := fun v => by
    simp [G', SimpleGraph.fromRel_adj]
  have hadj_sn : ∀ u : V, G'.Adj (some u) none ↔ u = v₀ := fun u => by
    simp [G', SimpleGraph.fromRel_adj]
  have hleaf_adj : G'.Adj none (some v₀) := (hadj_ns v₀).mpr rfl
  let eE : Option G.edgeSet ≃ G'.edgeSet :=
    { toFun
        | none => ⟨s(none, some v₀), G'.mem_edgeSet.mpr hleaf_adj⟩
        | some e => ⟨Sym2.map some e.1, by
            rcases e with ⟨p, hp⟩
            induction p using Sym2.ind with
            | _ u v => exact (hadj_ss u v).mpr hp⟩
      invFun := fun ⟨p, hp⟩ =>
        if h : p = s(none, some v₀) then none
        else some ⟨Sym2.map (fun x => x.getD v₀) p, by
          induction p using Sym2.ind with
          | _ a b =>
            cases a with
            | none =>
              cases b with
              | none => exact (G'.loopless.irrefl none hp).elim
              | some v => exact (h (by rw [(hadj_ns v).mp hp])).elim
            | some u =>
              cases b with
              | none => exact (h (by rw [(hadj_sn u).mp hp, Sym2.eq_swap])).elim
              | some v => simpa using (hadj_ss u v).mp hp⟩
      left_inv := fun oe => by
        cases oe with
        | none => simp
        | some e =>
          rcases e with ⟨p, hp⟩
          induction p using Sym2.ind with
          | _ u v =>
            have hne : s(some u, some v) ≠ s(none, some v₀) := by
              simp
            simp [hne]
      right_inv := fun ⟨p, hp⟩ => by
        apply Subtype.ext
        by_cases h : p = s(none, some v₀)
        · simp [h]
        · simp only [h, dite_false]
          induction p using Sym2.ind with
          | _ a b =>
            cases a with
            | none =>
              cases b with
              | none => exact (G'.loopless.irrefl none hp).elim
              | some v => exact (h (by rw [(hadj_ns v).mp hp])).elim
            | some u =>
              cases b with
              | none => exact (h (by rw [(hadj_sn u).mp hp, Sym2.eq_swap])).elim
              | some v => simp }
  -- Build a RibbonGraph on `Option V`, `Option G.edgeSet`:
  -- Edge `none` has `(none, false) ↦ none` (fixed point of `rot`) and `(none, true) ↦ some v₀`
  -- inserted into the cycle at `some v₀` (if `v₀` has a dart `d₀`, swap `(none, true)` with `d₀` after `E.R.rot`!).
  let eD : (G.edgeSet × Bool) ⊕ Bool ≃ Option G.edgeSet × Bool :=
    { toFun
        | Sum.inl (e, b) => (some e, b)
        | Sum.inr b => (none, b)
      invFun
        | (some e, b) => Sum.inl (e, b)
        | (none, b) => Sum.inr b
      left_inv := fun x => by rcases x with ⟨_, _⟩ | _ <;> rfl
      right_inv := fun x => by rcases x with ⟨_ | _, _⟩ <;> rfl }
  let vert' : Option G.edgeSet × Bool → Option V
    | (none, false) => none
    | (none, true) => some v₀
    | (some e, b) => some (E.R.vert (e, b))
  let baseRot : Equiv.Perm (Option G.edgeSet × Bool) :=
    eD.symm.trans ((Equiv.sumCongr E.R.rot 1).trans eD)
  let rot' : Equiv.Perm (Option G.edgeSet × Bool) :=
    if h : ∃ d : G.edgeSet × Bool, E.R.vert d = v₀ then
      let d₀ := h.choose
      baseRot * Equiv.swap (some d₀.1, d₀.2) (none, true)
    else baseRot
  have hbase_vert : ∀ d, vert' (baseRot d) = vert' d := by
    rintro ⟨_ | e, b⟩
    · cases b <;> rfl
    · exact congrArg some (E.R.rot_vert (e, b))
  have hrot'_vert : ∀ d, vert' (rot' d) = vert' d := by
    intro d
    dsimp only [rot']
    split_ifs with h
    · rw [Equiv.Perm.mul_apply, hbase_vert]
      by_cases h1 : d = (some h.choose.1, h.choose.2)
      · rw [h1, Equiv.swap_apply_left]; simp [vert', h.choose_spec]
      · by_cases h2 : d = (none, true)
        · rw [h2, Equiv.swap_apply_right]; simp [vert', h.choose_spec]
        · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
    · exact hbase_vert d
  have hrot'_trans : ∀ d₁ d₂, vert' d₁ = vert' d₂ → ∃ n : ℕ, (rot' ^ n) d₁ = d₂ := by
    intro d₁ d₂ hveq
    have hpow_base : ∀ k : ℕ, ∀ p : G.edgeSet × Bool,
        (baseRot ^ k) (some p.1, p.2) = (some ((E.R.rot ^ k) p).1, ((E.R.rot ^ k) p).2) := fun k => by
      induction k with
      | zero => intro _; simp
      | succ k ih =>
        intro p; rw [pow_succ', Equiv.Perm.mul_apply, ih, pow_succ', Equiv.Perm.mul_apply]; rfl
    dsimp only [rot']
    split_ifs with h
    · let a : Option G.edgeSet × Bool := (some h.choose.1, h.choose.2)
      let b : Option G.edgeSet × Bool := (none, true)
      have hab : a ≠ b := by simp [a, b]
      have hba_fix : baseRot b = b := rfl
      have hfix_not_ab : ∀ x, vert' x ≠ some v₀ → (baseRot * Equiv.swap a b) x = baseRot x := by
        intro x hx
        have hxa : x ≠ a := fun hx1 => hx (by rw [hx1]; exact congrArg some h.choose_spec)
        have hxb : x ≠ b := fun hx2 => hx (by rw [hx2])
        simp [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hxa hxb]
      by_cases hv : vert' d₁ = some v₀
      · -- Both `d₁, d₂` are in the merged cycle at `some v₀`!
        have hv2 : vert' d₂ = some v₀ := hveq.symm.trans hv
        have hreach_a : ∀ x, vert' x = some v₀ →
            (∃ k : ℕ, ((baseRot * Equiv.swap a b) ^ k) a = x) ∧
            (∃ m : ℕ, ((baseRot * Equiv.swap a b) ^ m) x = a) := by
          have hdisj_orb : ∀ n : ℕ, (baseRot ^ n) a ≠ b := fun n hEq => by
            rw [hpow_base n h.choose] at hEq
            have h1 := (Prod.mk.inj hEq).1; cases h1
          have hgt := gluePerm_trans baseRot a b hdisj_orb
          intro x hx
          have hbase_or : (∃ n : ℕ, (baseRot ^ n) a = x) ∨ (∃ n : ℕ, (baseRot ^ n) b = x) := by
            rcases x with ⟨_ | e, s⟩
            · cases s
              · simp [vert'] at hx
              · exact Or.inr ⟨0, rfl⟩
            · have hpv : E.R.vert (e, s) = v₀ := Option.some.inj (by simpa [vert'] using hx)
              obtain ⟨n, hn⟩ := E.R.rot_trans h.choose (e, s) (h.choose_spec.trans hpv.symm)
              exact Or.inl ⟨n, by rw [hpow_base n h.choose, hn]⟩
          exact ⟨hgt.1 x hbase_or, hgt.2 x hbase_or⟩
        obtain ⟨_, m1, hm1⟩ := hreach_a d₁ hv
        obtain ⟨⟨k2, hk2⟩, _⟩ := hreach_a d₂ hv2
        exact ⟨k2 + m1, by rw [pow_add, Equiv.Perm.mul_apply, hm1, hk2]⟩
      · -- Neither `d₁` nor `d₂` is at `some v₀`, so `rot'` agrees with `baseRot` along the whole orbit!
        have hpow_ne : ∀ k : ℕ, ((baseRot * Equiv.swap a b) ^ k) d₁ = (baseRot ^ k) d₁ := fun k => by
          induction k with
          | zero => simp
          | succ k ih =>
            rw [pow_succ', Equiv.Perm.mul_apply, ih, pow_succ', Equiv.Perm.mul_apply]
            apply hfix_not_ab
            have : vert' ((baseRot ^ k) d₁) = vert' d₁ := by
              clear ih; induction k with
              | zero => rfl
              | succ j ihj => rw [pow_succ', Equiv.Perm.mul_apply, hbase_vert, ihj]
            rw [this]; exact hv
        rcases d₁ with ⟨_ | e₁, b₁⟩ <;> rcases d₂ with ⟨_ | e₂, b₂⟩
        · cases b₁ <;> cases b₂
          · exact ⟨0, rfl⟩
          · simp [vert'] at hveq
          · simp [vert'] at hveq
          · exact (hv rfl).elim
        · cases b₁
          · simp [vert'] at hveq
          · exact (hv rfl).elim
        · cases b₂
          · simp [vert'] at hveq
          · exact (hv (hveq.trans rfl)).elim
        · obtain ⟨n, hn⟩ := E.R.rot_trans (e₁, b₁) (e₂, b₂) (Option.some.inj (by simpa [vert'] using hveq))
          exact ⟨n, by rw [hpow_ne n, hpow_base n (e₁, b₁), hn]⟩
    · -- No dart of `E.R` is at `v₀`, so `rot' = baseRot`!
      rcases d₁ with ⟨_ | e₁, b₁⟩ <;> rcases d₂ with ⟨_ | e₂, b₂⟩
      · cases b₁ <;> cases b₂
        · exact ⟨0, rfl⟩
        · simp [vert'] at hveq
        · simp [vert'] at hveq
        · exact ⟨0, rfl⟩
      · cases b₁
        · simp [vert'] at hveq
        · exact (h ⟨(e₂, b₂), (Option.some.inj (by simpa [vert'] using hveq)).symm⟩).elim
      · cases b₂
        · simp [vert'] at hveq
        · exact (h ⟨(e₁, b₁), Option.some.inj (by simpa [vert'] using hveq)⟩).elim
      · obtain ⟨n, hn⟩ := E.R.rot_trans (e₁, b₁) (e₂, b₂) (Option.some.inj (by simpa [vert'] using hveq))
        exact ⟨n, by rw [hpow_base n (e₁, b₁), hn]⟩
  let R' : RibbonGraph (Option V) (Option G.edgeSet) :=
    { vert := vert'
      rot := rot'
      rot_vert := hrot'_vert
      rot_trans := hrot'_trans
      twist := fun oe => match oe with | none => false | some e => E.R.twist e }
  -- Deleting the pendant bridge `none` from `R'` preserves `eulerDefect` and gives `E.R` + isolated `none`!
  have hbridge : ¬ (R'.deleteEdge none).underlying.Reachable (R'.vert (none, false)) (R'.vert (none, true)) := by
    have hwalk : ∀ {a b : Option V}, (R'.deleteEdge none).underlying.Walk a b → a = none → b = some v₀ → False := by
      intro a b w ha hb
      cases w with
      | nil => rw [ha] at hb; cases hb
      | cons hadj _ =>
        rcases hadj.2 with ⟨⟨oe, he⟩, ⟨h1, _⟩ | ⟨_, h2⟩⟩
        · cases oe with
          | none => exact he rfl
          | some e =>
            have : some (E.R.vert (e, false)) = none := h1.trans ha
            cases this
        · cases oe with
          | none => exact he rfl
          | some e =>
            have : some (E.R.vert (e, true)) = none := h2.trans ha
            cases this
    rintro ⟨w⟩; exact hwalk w rfl rfl
  have hdel_eq : (R'.deleteEdge none).eulerDefect = R'.eulerDefect :=
    R'.eulerDefect_deleteEdge_eq_of_bridge none hbridge
  -- Now delete the isolated vertex `none` from `R'.deleteEdge none` and reindex back to `E.R`!
  have hnone_iso : (none : Option V) ∈ (R'.deleteEdge none).isolatedVerts := by
    refine mem_filter.mpr ⟨mem_univ _, fun d h => ?_⟩
    rcases d with ⟨⟨oe, he⟩, b⟩
    cases oe with
    | none => exact he rfl
    | some e =>
      have : some (E.R.vert (e, b)) = none := h
      cases this
  let R_del := (R'.deleteEdge none).deleteIsolatedVert none hnone_iso
  have hdel_iso : R_del.eulerDefect = (R'.deleteEdge none).eulerDefect :=
    (R'.deleteEdge none).eulerDefect_deleteIsolatedVert none hnone_iso
  let eV : { x : Option V // x ≠ none } ≃ V :=
    { toFun := fun x => match h : x.1 with | some v => v | none => (x.2 h).elim
      invFun := fun v => ⟨some v, by simp⟩
      left_inv := fun ⟨ox, hx⟩ => by cases ox with | none => exact (hx rfl).elim | some _ => rfl
      right_inv := fun _ => rfl }
  let eE' : { e : Option G.edgeSet // e ≠ none } ≃ G.edgeSet :=
    { toFun := fun e => match h : e.1 with | some x => x | none => (e.2 h).elim
      invFun := fun x => ⟨some x, by simp⟩
      left_inv := fun ⟨oe, he⟩ => by cases oe with | none => exact (he rfl).elim | some _ => rfl
      right_inv := fun _ => rfl }
  have hre : castRibbon (R_del.reindex eV eE') = E.R := by
    apply RibbonGraph.ext
    · funext ⟨e, b⟩; rfl
    · apply Equiv.ext; rintro ⟨e, b⟩
      -- Show `firstReturn rot' (·.1 ≠ none) ⟨(some e, b), _⟩ = (some (E.R.rot (e, b)).1, (E.R.rot (e, b)).2)`!
      have hfr : (firstReturn rot' (fun d => d.1 ≠ none) ⟨(some e, b), by simp⟩).1 =
          (some (E.R.rot (e, b)).1, (E.R.rot (e, b)).2) := by
        rw [firstReturn_apply]
        dsimp only [rot']
        split_ifs with h
        · let a : Option G.edgeSet × Bool := (some h.choose.1, h.choose.2)
          let b0 : Option G.edgeSet × Bool := (none, true)
          by_cases heq : (e, b) = h.choose
          · have ha_eq : (some e, b) = a := by simp [a, ← heq]
            have hstep1 : (baseRot * Equiv.swap a b0) (some e, b) = b0 := by
              rw [ha_eq, Equiv.Perm.mul_apply, Equiv.swap_apply_left]; rfl
            have hstep2 : ((baseRot * Equiv.swap a b0) ^ 2) (some e, b) =
                (some (E.R.rot (e, b)).1, (E.R.rot (e, b)).2) := by
              rw [pow_two, Equiv.Perm.mul_apply, hstep1, Equiv.Perm.mul_apply, Equiv.swap_apply_right, ← ha_eq]; rfl
            have hle := retTime_le_of_pos (baseRot * Equiv.swap a b0) (fun d => d.1 ≠ none) (some e, b)
              (by simp) (k := 2) (by norm_num) (by rw [hstep2]; simp)
            have hne1 : retTime (baseRot * Equiv.swap a b0) (fun d => d.1 ≠ none) (some e, b) (by simp) ≠ 1 :=
              fun h1 => by
                have := retTime_spec (baseRot * Equiv.swap a b0) (fun d => d.1 ≠ none) (some e, b) (by simp)
                rw [h1, pow_one, hstep1] at this; exact this rfl
            have hpos := retTime_pos (baseRot * Equiv.swap a b0) (fun d => d.1 ≠ none) (some e, b) (by simp)
            have hreq : retTime (baseRot * Equiv.swap a b0) (fun d => d.1 ≠ none) (some e, b) (by simp) = 2 := by omega
            rw [hreq, hstep2]
          · have hnea : (some e, b) ≠ a := fun h1 => heq (Prod.ext (Option.some.inj (Prod.mk.inj h1).1) (Prod.mk.inj h1).2)
            have hneb : (some e, b) ≠ b0 := by simp [b0]
            have hstep1 : (baseRot * Equiv.swap a b0) (some e, b) = (some (E.R.rot (e, b)).1, (E.R.rot (e, b)).2) := by
              rw [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hnea hneb]; rfl
            have hle := retTime_le_of_pos (baseRot * Equiv.swap a b0) (fun d => d.1 ≠ none) (some e, b)
              (by simp) (k := 1) (by norm_num) (by rw [pow_one, hstep1]; simp)
            have hpos := retTime_pos (baseRot * Equiv.swap a b0) (fun d => d.1 ≠ none) (some e, b) (by simp)
            have hreq : retTime (baseRot * Equiv.swap a b0) (fun d => d.1 ≠ none) (some e, b) (by simp) = 1 := by omega
            rw [hreq, pow_one, hstep1]
        · have hstep1 : baseRot (some e, b) = (some (E.R.rot (e, b)).1, (E.R.rot (e, b)).2) := rfl
          have hle := retTime_le_of_pos baseRot (fun d => d.1 ≠ none) (some e, b)
            (by simp) (k := 1) (by norm_num) (by rw [pow_one, hstep1]; simp)
          have hpos := retTime_pos baseRot (fun d => d.1 ≠ none) (some e, b) (by simp)
          have hreq : retTime baseRot (fun d => d.1 ≠ none) (some e, b) (by simp) = 1 := by omega
          rw [hreq, pow_one, hstep1]
      change (eE' (R_del.rot (eE'.symm e, b)).1, (R_del.rot (eE'.symm e, b)).2) = E.R.rot (e, b)
      have hpair : (R_del.rot (eE'.symm e, b)).1.1 = some (E.R.rot (e, b)).1 ∧
          (R_del.rot (eE'.symm e, b)).2 = (E.R.rot (e, b)).2 := Prod.mk.inj hfr
      apply Prod.ext
      · dsimp only [eE']; rcases h1 : (R_del.rot (eE'.symm e, b)).1 with ⟨oe, hoe⟩
        have h2 : oe = some (E.R.rot (e, b)).1 := by rw [← hpair.1, h1]
        subst h2; rfl
      · exact hpair.2
    · funext e; rfl
  have hdef : R'.eulerDefect = E.R.eulerDefect := by
    rw [← hdel_eq, ← hdel_iso, ← R_del.eulerDefect_reindex eV eE', ← eulerDefect_castRibbon, hre]
  refine ⟨⟨castRibbon (R'.reindex (Equiv.refl (Option V)) eE), fun e => ?_⟩, ?_⟩
  · rcases e with ⟨p, hp⟩
    by_cases h0 : p = s(none, some v₀)
    · subst h0
      have hsym : eE.symm ⟨s(none, some v₀), hp⟩ = none := by simp [eE]
      change s(R'.vert (eE.symm ⟨s(none, some v₀), hp⟩, false),
             R'.vert (eE.symm ⟨s(none, some v₀), hp⟩, true)) = s(none, some v₀)
      rw [hsym]
    · induction p using Sym2.ind with
      | _ a b =>
        cases a with
        | none =>
          cases b with
          | none => exact (G'.loopless.irrefl none hp).elim
          | some v => exact (h0 (by rw [(hadj_ns v).mp hp])).elim
        | some u =>
          cases b with
          | none => exact (h0 (by rw [(hadj_sn u).mp hp, Sym2.eq_swap])).elim
          | some v =>
            have hsym : eE.symm ⟨s(some u, some v), hp⟩ = some ⟨s(u, v), (hadj_ss u v).mp hp⟩ := by
              simp [eE, h0]
            change s(R'.vert (eE.symm ⟨s(some u, some v), hp⟩, false),
                   R'.vert (eE.symm ⟨s(some u, some v), hp⟩, true)) = s(some u, some v)
            rw [hsym]
            change Sym2.map some s(E.R.vert (⟨s(u, v), _⟩, false), E.R.vert (⟨s(u, v), _⟩, true)) = s(some u, some v)
            rw [E.endpoints_eq]
            rfl
  · dsimp only
    rw [eulerDefect_castRibbon, RibbonGraph.eulerDefect_reindex, hdef]; exact hE

/-- Subdividing a single edge `e₀` of a simple graph `G` (replacing `u ~ v` by `u ~ none ~ v`)
preserves Euler genus (and in particular planarity!). -/
def subdivideGraph {V : Type} (G : SimpleGraph V) (u v : V) : SimpleGraph (Option V) :=
  SimpleGraph.fromRel fun a b =>
    match a, b with
    | some x, some y => G.Adj x y ∧ s(x, y) ≠ s(u, v)
    | none, some y => y = u ∨ y = v
    | some x, none => x = u ∨ x = v
    | none, none => False

theorem hasEulerGenus_subdivideGraph {V : Type} [Fintype V] {G : SimpleGraph V} {g : ℕ}
    {u v : V} (huv : G.Adj u v) (hG : HasEulerGenus G g) :
    HasEulerGenus (subdivideGraph G u v) g := by
  rcases hG with ⟨E, hE⟩
  let e₀ : G.edgeSet := ⟨s(u, v), huv⟩
  let S := E.R.subdivideEdge e₀
  have hS_def : S.eulerDefect = E.R.eulerDefect := E.R.eulerDefect_subdivideEdge e₀
  let G' := subdivideGraph G u v
  have hu0 : E.R.vert (e₀, false) = u ∨ E.R.vert (e₀, false) = v := by
    have h := Sym2.eq_iff.mp (E.endpoints_eq e₀)
    rcases h with ⟨h1, _⟩ | ⟨h1, _⟩ <;> [exact Or.inl h1; exact Or.inr h1]
  have hv0 : E.R.vert (e₀, true) = u ∨ E.R.vert (e₀, true) = v := by
    have h := Sym2.eq_iff.mp (E.endpoints_eq e₀)
    rcases h with ⟨_, h2⟩ | ⟨_, h2⟩ <;> [exact Or.inr h2; exact Or.inl h2]
  have hne0 : E.R.vert (e₀, false) ≠ E.R.vert (e₀, true) := E.endpoints_ne e₀
  have hadj_ss : ∀ x y : V, G'.Adj (some x) (some y) ↔ G.Adj x y ∧ s(x, y) ≠ s(u, v) := fun x y => by
    simp only [G', subdivideGraph, SimpleGraph.fromRel_adj, Option.some.injEq, ne_eq]
    constructor
    · rintro ⟨_, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
      · exact ⟨h1, h2⟩
      · exact ⟨h1.symm, by rwa [Sym2.eq_swap] at h2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨G.ne_of_adj h1, Or.inl ⟨h1, h2⟩⟩
  have hadj_ns : ∀ y : V, G'.Adj none (some y) ↔ y = u ∨ y = v := fun y => by
    simp [G', subdivideGraph, SimpleGraph.fromRel_adj]
  have hadj_sn : ∀ x : V, G'.Adj (some x) none ↔ x = u ∨ x = v := fun x => by
    simp [G', subdivideGraph, SimpleGraph.fromRel_adj]
  let eE : Option G.edgeSet ≃ G'.edgeSet :=
    { toFun
        | none => ⟨s(some (E.R.vert (e₀, false)), none), (hadj_sn _).mpr hu0⟩
        | some e =>
          if h : e = e₀ then ⟨s(none, some (E.R.vert (e₀, true))), (hadj_ns _).mpr hv0⟩
          else ⟨Sym2.map some e.1, by
            rcases e with ⟨p, hp⟩
            induction p using Sym2.ind with
            | _ x y =>
              exact (hadj_ss x y).mpr ⟨hp, fun heq => h (Subtype.ext heq)⟩⟩
      invFun := fun ⟨p, hp⟩ =>
        if h1 : p = s(some (E.R.vert (e₀, false)), none) then none
        else if h2 : p = s(none, some (E.R.vert (e₀, true))) then some e₀
        else some ⟨Sym2.map (fun x => x.getD u) p, by
          induction p using Sym2.ind with
          | _ a b =>
            cases a with
            | none =>
              cases b with
              | none => exact (G'.loopless.irrefl none hp).elim
              | some y =>
                rcases (hadj_ns y).mp hp with rfl | rfl <;>
                rcases Sym2.eq_iff.mp (E.endpoints_eq e₀) with ⟨ha, hb⟩ | ⟨ha, hb⟩
                · exact (h1 (by rw [ha, Sym2.eq_swap])).elim
                · exact (h2 (by rw [hb])).elim
                · exact (h2 (by rw [hb])).elim
                · exact (h1 (by rw [ha, Sym2.eq_swap])).elim
            | some x =>
              cases b with
              | none =>
                rcases (hadj_sn x).mp hp with rfl | rfl <;>
                rcases Sym2.eq_iff.mp (E.endpoints_eq e₀) with ⟨ha, hb⟩ | ⟨ha, hb⟩
                · exact (h1 (by rw [ha])).elim
                · exact (h2 (by rw [hb, Sym2.eq_swap])).elim
                · exact (h2 (by rw [hb, Sym2.eq_swap])).elim
                · exact (h1 (by rw [ha])).elim
              | some y => simpa using ((hadj_ss x y).mp hp).1⟩
      left_inv := fun oe => by
        cases oe with
        | none => simp
        | some e =>
          by_cases h : e = e₀
          · subst h
            have hne1 : s(none, some (E.R.vert (e₀, true))) ≠ s(some (E.R.vert (e₀, false)), none) := by
              intro heq; rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨_, h2⟩
              · cases h1
              · exact hne0 (Option.some.inj h2).symm
            simp [hne1]
          · rcases e with ⟨p, hp⟩
            induction p using Sym2.ind with
            | _ x y =>
              have hne1 : s(some x, some y) ≠ s(some (E.R.vert (e₀, false)), none) := by simp
              have hne2 : s(some x, some y) ≠ s(none, some (E.R.vert (e₀, true))) := by simp
              simp [h, hne1, hne2]
      right_inv := fun ⟨p, hp⟩ => by
        apply Subtype.ext
        by_cases h1 : p = s(some (E.R.vert (e₀, false)), none)
        · simp [h1]
        · by_cases h2 : p = s(none, some (E.R.vert (e₀, true)))
          · simp [h2, hne0.symm]
          · simp only [h1, h2, dite_false]
            induction p using Sym2.ind with
            | _ a b =>
              cases a with
              | none =>
                cases b with
                | none => exact (G'.loopless.irrefl none hp).elim
                | some y =>
                  rcases (hadj_ns y).mp hp with rfl | rfl <;>
                  rcases Sym2.eq_iff.mp (E.endpoints_eq e₀) with ⟨ha, hb⟩ | ⟨ha, hb⟩
                  · exact (h1 (by rw [ha, Sym2.eq_swap])).elim
                  · exact (h2 (by rw [hb])).elim
                  · exact (h2 (by rw [hb])).elim
                  · exact (h1 (by rw [ha, Sym2.eq_swap])).elim
              | some x =>
                cases b with
                | none =>
                  rcases (hadj_sn x).mp hp with rfl | rfl <;>
                  rcases Sym2.eq_iff.mp (E.endpoints_eq e₀) with ⟨ha, hb⟩ | ⟨ha, hb⟩
                  · exact (h1 (by rw [ha])).elim
                  · exact (h2 (by rw [hb, Sym2.eq_swap])).elim
                  · exact (h2 (by rw [hb, Sym2.eq_swap])).elim
                  · exact (h1 (by rw [ha])).elim
                | some y =>
                  have hne_e0 : (⟨s(x, y), ((hadj_ss x y).mp hp).1⟩ : G.edgeSet) ≠ e₀ :=
                    fun he => ((hadj_ss x y).mp hp).2 (congrArg Subtype.val he)
                  simp [hne_e0] }
  refine ⟨⟨castRibbon (S.reindex (Equiv.refl (Option V)) eE), fun e => ?_⟩, ?_⟩
  · have hinv : ∀ oe : Option G.edgeSet, s(S.vert (oe, false), S.vert (oe, true)) = (eE oe).1 := by
      intro oe
      cases oe with
      | none => rfl
      | some e' =>
        by_cases h : e' = e₀
        · subst h; simp [S, RibbonGraph.subdivideEdge, eE]
        · have h1 : S.vert (some e', false) = some (E.R.vert (e', false)) := by
            simp [S, RibbonGraph.subdivideEdge, h]
          have h2 : S.vert (some e', true) = some (E.R.vert (e', true)) := by
            simp [S, RibbonGraph.subdivideEdge, h]
          have h3 : (eE (some e')).1 = Sym2.map some e'.1 := by simp [eE, h]
          rw [h1, h2, h3]
          exact congrArg (Sym2.map some) (E.endpoints_eq e')
    have := hinv (eE.symm e)
    change s(S.vert (eE.symm e, false), S.vert (eE.symm e, true)) = e.1
    simpa [Equiv.apply_symm_apply] using this
  · rw [eulerDefect_castRibbon, RibbonGraph.eulerDefect_reindex, hS_def]; exact hE

theorem isPlanar_subdivideGraph {V : Type} [Fintype V] {G : SimpleGraph V}
    {u v : V} (huv : G.Adj u v) (hG : IsPlanar G) :
    IsPlanar (subdivideGraph G u v) :=
  hasEulerGenus_subdivideGraph huv hG

/-! ### Part 2: Graph Minors, Preservation of Budgets, and Nonplanarity of `K₅` -/

/-- Branch-set model of `H` as a minor of `G` (Section 4). -/
structure BranchModel {U V : Type} (H : SimpleGraph U) (G : SimpleGraph V) where
  branch : U → Finset V
  nonempty : ∀ u, (branch u).Nonempty
  disjoint : ∀ u₁ u₂, u₁ ≠ u₂ → Disjoint (branch u₁) (branch u₂)
  connected : ∀ u, (G.induce (branch u : Set V)).Connected
  adj : ∀ u₁ u₂, H.Adj u₁ u₂ → ∃ v₁ ∈ branch u₁, ∃ v₂ ∈ branch u₂, G.Adj v₁ v₂

/-- `H` is a minor of `G` iff there exists a branch-set model of `H` in `G`. -/
def IsMinor {U V : Type} (H : SimpleGraph U) (G : SimpleGraph V) : Prop :=
  Nonempty (BranchModel H G)

theorem isMinor_of_le {V : Type} {H G : SimpleGraph V} (hle : H ≤ G) : IsMinor H G := by
  refine ⟨⟨fun v => {v}, fun v => singleton_nonempty v, fun u v h => disjoint_singleton.mpr h, ?_, ?_⟩⟩
  · intro u
    have : Nonempty (({u} : Finset V) : Set V) := ⟨⟨u, mem_singleton_self u⟩⟩
    exact SimpleGraph.Connected.mk fun a b => by
      have ha : a.1 = u := mem_singleton.mp a.2
      have hb : b.1 = u := mem_singleton.mp b.2
      have hab : a = b := Subtype.ext (ha.trans hb.symm)
      rw [hab]
  · intro u₁ u₂ h; exact ⟨u₁, mem_singleton_self _, u₂, mem_singleton_self _, hle h⟩

theorem isMinor_induce {V : Type} (G : SimpleGraph V) (A : Set V) : IsMinor (G.induce A) G := by
  refine ⟨⟨fun v => {v.1}, fun v => singleton_nonempty _, fun u v h => disjoint_singleton.mpr (fun he => h (Subtype.ext he)), ?_, ?_⟩⟩
  · intro u
    have : Nonempty (({u.1} : Finset V) : Set V) := ⟨⟨u.1, mem_singleton_self _⟩⟩
    exact SimpleGraph.Connected.mk fun a b => by
      have hab : a = b := Subtype.ext ((mem_singleton.mp a.2).trans (mem_singleton.mp b.2).symm)
      rw [hab]
  · intro u₁ u₂ h; exact ⟨u₁.1, mem_singleton_self _, u₂.1, mem_singleton_self _, h⟩

/-- Core minor-closure theorem on arbitrary ribbon graphs (by strong induction on `|V|`):
if `H` is a minor of `R.underlying`, then `H` admits a cellular ribbon embedding with
Euler defect at most `R.eulerDefect`. -/
theorem hasEulerGenus_of_minor_ribbon {U : Type} [Fintype U] {H : SimpleGraph U} {g : ℕ} :
    ∀ n : ℕ, ∀ {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
      (R : RibbonGraph V E), Fintype.card V = n → R.eulerDefect ≤ (g : ℤ) →
      IsMinor H R.underlying → HasEulerGenus H g := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro V E _ _ _ _ R hV hdef ⟨M⟩
    by_cases hbig : ∃ u₀ : U, 2 ≤ (M.branch u₀).card
    · -- Contract an internal edge of `M.branch u₀`!
      obtain ⟨u₀, hu₀⟩ := hbig
      obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp (by omega : 1 < (M.branch u₀).card)
      obtain ⟨w⟩ := (M.connected u₀).preconnected ⟨x, hx⟩ ⟨y, hy⟩
      -- First step of `w` (or walk until leaving `x`) gives an edge inside `M.branch u₀`!
      have hex_edge : ∃ a ∈ M.branch u₀, ∃ b ∈ M.branch u₀, R.underlying.Adj a b := by
        cases w with
        | nil => exact (hxy rfl).elim
        | @cons _ q _ hpq _ => exact ⟨x, hx, q.1, q.2, hpq⟩
      obtain ⟨a, ha, b, hb, hab⟩ := hex_edge
      obtain ⟨e₀, he₀⟩ := hab.2
      have hnl : R.vert (e₀, false) ≠ R.vert (e₀, true) := by
        rcases he₀ with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [h1, h2]; exact hab.1
        · rw [h1, h2]; exact hab.1.symm
      have he0_in : R.vert (e₀, false) ∈ M.branch u₀ ∧ R.vert (e₀, true) ∈ M.branch u₀ := by
        rcases he₀ with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact ⟨h1 ▸ ha, h2 ▸ hb⟩
        · exact ⟨h1 ▸ hb, h2 ▸ ha⟩
      let uV := R.vert (e₀, false)
      let vV := R.vert (e₀, true)
      let R' := R.contractEdge e₀ hnl
      have hdef' : R'.eulerDefect ≤ (g : ℤ) := (R.eulerDefect_contractEdge e₀ hnl).le.trans hdef
      have hV' : Fintype.card { w : V // w ≠ vV } < n := by
        have h1 := Fintype.card_subtype_compl (fun w : V => w = vV)
        have h2 : Fintype.card { w : V // w = vV } = 1 := Fintype.card_unique
        have hpos : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr ⟨vV⟩
        change Fintype.card { w : V // ¬ w = vV } < n
        rw [h2] at h1; omega
      let proj : V → { w : V // w ≠ vV } := RibbonGraph.contractVert uV vV hnl
      have hproj_uv : proj uV = proj vV := by simp [proj, RibbonGraph.contractVert]
      have hproj_inj_other : ∀ w₁ w₂ : V, proj w₁ = proj w₂ →
          w₁ = w₂ ∨ (w₁ ∈ M.branch u₀ ∧ w₂ ∈ M.branch u₀) := by
        intro w₁ w₂ heq
        have hval := congrArg Subtype.val heq
        rw [RibbonGraph.contractVert_val, RibbonGraph.contractVert_val] at hval
        split_ifs at hval with h1 h2 h2
        · exact Or.inl (h1.trans h2.symm)
        · exact Or.inr ⟨h1 ▸ he0_in.2, hval ▸ he0_in.1⟩
        · exact Or.inr ⟨hval.symm ▸ he0_in.1, h2 ▸ he0_in.2⟩
        · exact Or.inl hval
      have hR'_vert : ∀ d : { e : E // e ≠ e₀ } × Bool, R'.vert d = proj (R.vert (d.1.1, d.2)) := by
        intro d
        dsimp only [R', RibbonGraph.contractEdge]
        split <;> rfl
      have hadj_map : ∀ x y : V, R.underlying.Adj x y →
          proj x = proj y ∨ R'.underlying.Adj (proj x) (proj y) := by
        intro x y hxy'
        by_cases hp : proj x = proj y
        · exact Or.inl hp
        · right
          rcases hxy'.2 with ⟨e, he⟩
          have hee : e ≠ e₀ := by
            intro h; subst h
            rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact hp hproj_uv
            · exact hp hproj_uv.symm
          refine ⟨hp, ⟨e, hee⟩, ?_⟩
          rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact Or.inl ⟨hR'_vert _, hR'_vert _⟩
          · exact Or.inr ⟨hR'_vert _, hR'_vert _⟩
      let M' : BranchModel H R'.underlying :=
        { branch := fun u => (M.branch u).image proj
          nonempty := fun u => (M.nonempty u).image proj
          disjoint := fun u₁ u₂ hne => by
            rw [Finset.disjoint_left]
            intro z hz1 hz2
            rcases mem_image.mp hz1 with ⟨w₁, hw1, rfl⟩
            rcases mem_image.mp hz2 with ⟨w₂, hw2, heq⟩
            rcases hproj_inj_other w₂ w₁ heq with rfl | ⟨hb2, hb1⟩
            · exact disjoint_left.mp (M.disjoint u₁ u₂ hne) hw1 hw2
            · by_cases h1 : u₁ = u₀
              · subst h1; exact disjoint_left.mp (M.disjoint u₁ u₂ hne) hb2 hw2
              · exact disjoint_left.mp (M.disjoint u₁ u₀ h1) hw1 hb1
          connected := fun u => by
            let Bu : Finset { w : V // w ≠ vV } := (M.branch u).image proj
            have : Nonempty (Bu : Set { w : V // w ≠ vV }) := by
              obtain ⟨x, hx⟩ := M.nonempty u
              exact ⟨⟨proj x, mem_image_of_mem proj hx⟩⟩
            exact SimpleGraph.Connected.mk fun p q => by
              rcases mem_image.mp p.2 with ⟨x, hx, hpx⟩
              rcases mem_image.mp q.2 with ⟨y, hy, hqy⟩
              obtain ⟨wl⟩ := (M.connected u).preconnected ⟨x, hx⟩ ⟨y, hy⟩
              have hwalk : ∀ {a b : (M.branch u : Set V)},
                  (R.underlying.induce (M.branch u : Set V)).Walk a b →
                  (R'.underlying.induce (Bu : Set { w : V // w ≠ vV })).Reachable
                    ⟨proj a.1, mem_image_of_mem proj a.2⟩ ⟨proj b.1, mem_image_of_mem proj b.2⟩ := by
                intro a b wl'
                induction wl' with
                | nil => exact SimpleGraph.Reachable.refl _
                | @cons a b c hab' _ ihw =>
                  rcases hadj_map a.1 b.1 hab' with hpeq | hadj'
                  · have : (⟨proj a.1, mem_image_of_mem proj a.2⟩ : (Bu : Set { w : V // w ≠ vV })) =
                        ⟨proj b.1, mem_image_of_mem proj b.2⟩ := Subtype.ext hpeq
                    rw [this]; exact ihw
                  · have hstep : (R'.underlying.induce (Bu : Set { w : V // w ≠ vV })).Adj
                        ⟨proj a.1, mem_image_of_mem proj a.2⟩ ⟨proj b.1, mem_image_of_mem proj b.2⟩ := hadj'
                    exact hstep.reachable.trans ihw
              have hp_eq : p = ⟨proj x, mem_image_of_mem proj hx⟩ := Subtype.ext hpx.symm
              have hq_eq : q = ⟨proj y, mem_image_of_mem proj hy⟩ := Subtype.ext hqy.symm
              rw [hp_eq, hq_eq]
              exact hwalk wl
          adj := fun u₁ u₂ h12 => by
            obtain ⟨v₁, hv1, v₂, hv2, hadj⟩ := M.adj u₁ u₂ h12
            have hne12 : u₁ ≠ u₂ := H.ne_of_adj h12
            have hpne : proj v₁ ≠ proj v₂ := by
              intro heq
              rcases hproj_inj_other v₁ v₂ heq with rfl | ⟨hb1, hb2⟩
              · exact disjoint_left.mp (M.disjoint u₁ u₂ hne12) hv1 hv2
              · by_cases h1 : u₁ = u₀
                · subst h1; exact disjoint_left.mp (M.disjoint u₁ u₂ hne12) hb2 hv2
                · exact disjoint_left.mp (M.disjoint u₁ u₀ h1) hv1 hb1
            exact ⟨proj v₁, mem_image_of_mem proj hv1, proj v₂, mem_image_of_mem proj hv2,
              (hadj_map v₁ v₂ hadj).resolve_left hpne⟩ }
      exact ih (Fintype.card { w : V // w ≠ vV }) hV' R' rfl hdef' ⟨M'⟩
    · -- Every branch set has cardinality 1! Restrict to one representative edge per edge of `H`!
      push Not at hbig
      have hcard1 : ∀ u : U, (M.branch u).card = 1 := fun u =>
        le_antisymm (by have := hbig u; omega) (Finset.card_pos.mpr (M.nonempty u))
      let φ : U → V := fun u => (M.nonempty u).choose
      have hφ_mem : ∀ u, φ u ∈ M.branch u := fun u => (M.nonempty u).choose_spec
      have hφ_eq : ∀ u w, w ∈ M.branch u → w = φ u := fun u w hw =>
        Finset.card_le_one.mp (hcard1 u).le w hw (φ u) (hφ_mem u)
      have hφ_inj : Function.Injective φ := by
        intro u₁ u₂ heq
        by_contra hne
        exact disjoint_left.mp (M.disjoint u₁ u₂ hne) (hφ_mem u₁) (heq ▸ hφ_mem u₂)
      have hchooseE : ∀ e : H.edgeSet, ∃ e' : E,
          s(R.vert (e', false), R.vert (e', true)) = Sym2.map φ e.1 := by
        rintro ⟨p, hp⟩
        induction p using Sym2.ind with
        | _ u₁ u₂ =>
          obtain ⟨v₁, hv1, v₂, hv2, hadj⟩ := M.adj u₁ u₂ hp
          rw [hφ_eq u₁ v₁ hv1, hφ_eq u₂ v₂ hv2] at hadj
          obtain ⟨e', he'⟩ := hadj.2
          refine ⟨e', ?_⟩
          rcases he' with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · simp [h1, h2]
          · simp [h1, h2, Sym2.eq_swap]
      let ψ : H.edgeSet → E := fun e => (hchooseE e).choose
      have hψ_spec : ∀ e : H.edgeSet, s(R.vert (ψ e, false), R.vert (ψ e, true)) = Sym2.map φ e.1 :=
        fun e => (hchooseE e).choose_spec
      have hψ_inj : Function.Injective ψ := by
        intro e₁ e₂ heq
        have h1 : Sym2.map φ e₁.1 = Sym2.map φ e₂.1 := by
          rw [← hψ_spec e₁, ← hψ_spec e₂, heq]
        exact Subtype.ext (Sym2.map.injective hφ_inj h1)
      let S : Finset E := univ.image ψ
      let R₁ := R.restrictEdges S
      let A : Finset V := univ.image φ
      have hA : ∀ d : { e : E // e ∈ S } × Bool, R₁.vert d ∈ A := by
        rintro ⟨⟨e, he⟩, b⟩
        rcases mem_image.mp he with ⟨eH, _, rfl⟩
        rcases eH with ⟨p, hp⟩
        induction p using Sym2.ind with
        | _ u₁ u₂ =>
          have hsp := hψ_spec ⟨s(u₁, u₂), hp⟩
          change s(R.vert (ψ ⟨s(u₁, u₂), hp⟩, false), R.vert (ψ ⟨s(u₁, u₂), hp⟩, true)) = s(φ u₁, φ u₂) at hsp
          rcases Sym2.eq_iff.mp hsp with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · cases b
            · exact mem_image.mpr ⟨u₁, mem_univ _, h1.symm⟩
            · exact mem_image.mpr ⟨u₂, mem_univ _, h2.symm⟩
          · cases b
            · exact mem_image.mpr ⟨u₂, mem_univ _, h1.symm⟩
            · exact mem_image.mpr ⟨u₁, mem_univ _, h2.symm⟩
      let R₂ := restrictVerts R₁ A hA
      let eV' : { v : V // v ∈ A } ≃ U :=
        { toFun := fun v => (mem_image.mp v.2).choose
          invFun := fun u => ⟨φ u, mem_image_of_mem φ (mem_univ u)⟩
          left_inv := fun v => Subtype.ext (mem_image.mp v.2).choose_spec.2
          right_inv := fun u => hφ_inj (mem_image.mp (mem_image_of_mem φ (mem_univ u))).choose_spec.2 }
      let eE' : { e : E // e ∈ S } ≃ H.edgeSet :=
        { toFun := fun e => (mem_image.mp e.2).choose
          invFun := fun eH => ⟨ψ eH, mem_image_of_mem ψ (mem_univ eH)⟩
          left_inv := fun e => Subtype.ext (mem_image.mp e.2).choose_spec.2
          right_inv := fun eH => hψ_inj (mem_image.mp (mem_image_of_mem ψ (mem_univ eH))).choose_spec.2 }
      let R₃ : RibbonGraph U H.edgeSet := castRibbon (R₂.reindex eV' eE')
      refine ⟨⟨R₃, fun eH => ?_⟩, ?_⟩
      · apply Sym2.map.injective hφ_inj
        have he1 : ∀ v : { v : V // v ∈ A }, φ (eV' v) = v.1 := fun v => (mem_image.mp v.2).choose_spec.2
        change s(φ (eV' (R₂.vert (eE'.symm eH, false))), φ (eV' (R₂.vert (eE'.symm eH, true)))) = Sym2.map φ eH.1
        rw [he1, he1]
        exact hψ_spec eH
      · change (castRibbon (R₂.reindex eV' eE')).eulerDefect ≤ (g : ℤ)
        rw [eulerDefect_castRibbon, RibbonGraph.eulerDefect_reindex, eulerDefect_restrictVerts]
        exact (R.eulerDefect_restrictEdges_le S).trans hdef

/-- Minor closure of Euler genus (`HasEulerGenus G g → IsMinor H G → HasEulerGenus H g`). -/
theorem hasEulerGenus_of_minor {U V : Type} [Fintype U] [Fintype V]
    {H : SimpleGraph U} {G : SimpleGraph V} {g : ℕ}
    (hmin : IsMinor H G) (hG : HasEulerGenus G g) : HasEulerGenus H g := by
  rcases hG with ⟨E, hE⟩
  rw [← E.underlying_eq] at hmin
  exact hasEulerGenus_of_minor_ribbon (Fintype.card V) E.R rfl hE hmin

/-- Minor closure of planarity. -/
theorem isPlanar_of_minor {U V : Type} [Fintype U] [Fintype V]
    {H : SimpleGraph U} {G : SimpleGraph V}
    (hmin : IsMinor H G) (hG : IsPlanar G) : IsPlanar H :=
  hasEulerGenus_of_minor hmin hG

/-- Minor closure of planarizing vertex deletion sets (Section 4). -/
theorem hasPlanarizingSet_of_minor {U V : Type} [Fintype U] [Fintype V]
    {H : SimpleGraph U} {G : SimpleGraph V} {p : ℕ}
    (hmin : IsMinor H G) (hG : HasPlanarizingSet G p) : HasPlanarizingSet H p := by
  rcases hmin with ⟨M⟩
  rcases hG with ⟨S, hSc, hSp⟩
  let SH : Finset U := univ.filter fun u => ¬ Disjoint (M.branch u) S
  have hSH_card : SH.card ≤ S.card := by
    have hpick : ∀ u : U, u ∈ SH → ∃ v ∈ S, v ∈ M.branch u := by
      intro u hu
      have hnd := (mem_filter.mp hu).2
      rw [Finset.not_disjoint_iff] at hnd
      rcases hnd with ⟨v, hv1, hv2⟩
      exact ⟨v, hv2, hv1⟩
    by_cases hSH_ne : SH.Nonempty
    · obtain ⟨u₀, hu₀⟩ := hSH_ne
      let v₀ : V := (hpick u₀ hu₀).choose
      apply Finset.card_le_card_of_injOn (fun u => if h : u ∈ SH then (hpick u h).choose else v₀)
      · intro u hu
        rw [Finset.mem_coe] at hu ⊢
        simp only [hu, dite_true]
        exact (hpick u hu).choose_spec.1
      · intro u₁ hu₁ u₂ hu₂ heq
        rw [Finset.mem_coe] at hu₁ hu₂
        simp only [hu₁, hu₂, dite_true] at heq
        by_contra hne
        exact disjoint_left.mp (M.disjoint u₁ u₂ hne) (hpick u₁ hu₁).choose_spec.2
          (heq ▸ (hpick u₂ hu₂).choose_spec.2)
    · rw [Finset.not_nonempty_iff_eq_empty.mp hSH_ne, card_empty]; exact Nat.zero_le _
  refine ⟨SH, hSH_card.trans hSc, ?_⟩
  apply isPlanar_of_minor _ hSp
  -- Construct `BranchModel (H.induce SHᶜ) (G.induce Sᶜ)`!
  have hsub_compl : ∀ u : { u : U | u ∉ SH }, ∀ v ∈ M.branch u.1, v ∉ S := by
    intro u v hv
    have hdisj : Disjoint (M.branch u.1) S := by
      by_contra hnd; exact u.2 (mem_filter.mpr ⟨mem_univ _, hnd⟩)
    exact disjoint_left.mp hdisj hv
  refine ⟨⟨fun u => (M.branch u.1).attach.image (fun x => ⟨x.1, hsub_compl u x.1 x.2⟩), ?_, ?_, ?_, ?_⟩⟩
  · intro u
    obtain ⟨v, hv⟩ := M.nonempty u.1
    exact ⟨⟨v, hsub_compl u v hv⟩, mem_image.mpr ⟨⟨v, hv⟩, mem_attach _ _, rfl⟩⟩
  · intro u₁ u₂ hne
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    rcases mem_image.mp hx1 with ⟨⟨v₁, hv1⟩, _, hv1eq⟩
    rcases mem_image.mp hx2 with ⟨⟨v₂, hv2⟩, _, hv2eq⟩
    have heq : v₁ = v₂ := congrArg Subtype.val (hv1eq.trans hv2eq.symm)
    exact disjoint_left.mp (M.disjoint u₁.1 u₂.1 fun h => hne (Subtype.ext h)) hv1 (heq ▸ hv2)
  · intro u
    let Bu : Finset { v : V | v ∉ S } := (M.branch u.1).attach.image fun x => ⟨x.1, hsub_compl u x.1 x.2⟩
    have : Nonempty (Bu : Set { v : V | v ∉ S }) := by
      obtain ⟨v, hv⟩ := M.nonempty u.1
      exact ⟨⟨⟨v, hsub_compl u v hv⟩, mem_image.mpr ⟨⟨v, hv⟩, mem_attach _ _, rfl⟩⟩⟩
    exact SimpleGraph.Connected.mk fun a b => by
      rcases mem_image.mp a.2 with ⟨⟨v₁, hv1⟩, _, ha⟩
      rcases mem_image.mp b.2 with ⟨⟨v₂, hv2⟩, _, hb⟩
      obtain ⟨w⟩ := (M.connected u.1).preconnected ⟨v₁, hv1⟩ ⟨v₂, hv2⟩
      have hwalk : ∀ {p q : (M.branch u.1 : Set V)},
          (G.induce (M.branch u.1 : Set V)).Walk p q →
          ((G.induce { v : V | v ∉ S }).induce (Bu : Set { v : V | v ∉ S })).Reachable
            ⟨⟨p.1, hsub_compl u p.1 p.2⟩, mem_image.mpr ⟨⟨p.1, p.2⟩, mem_attach _ _, rfl⟩⟩
            ⟨⟨q.1, hsub_compl u q.1 q.2⟩, mem_image.mpr ⟨⟨q.1, q.2⟩, mem_attach _ _, rfl⟩⟩ := by
        intro p q wl
        induction wl with
        | nil => exact SimpleGraph.Reachable.refl _
        | @cons p q r hpq _ ih =>
          have hstep : ((G.induce { v : V | v ∉ S }).induce (Bu : Set { v : V | v ∉ S })).Adj
              ⟨⟨p.1, hsub_compl u p.1 p.2⟩, mem_image.mpr ⟨⟨p.1, p.2⟩, mem_attach _ _, rfl⟩⟩
              ⟨⟨q.1, hsub_compl u q.1 q.2⟩, mem_image.mpr ⟨⟨q.1, q.2⟩, mem_attach _ _, rfl⟩⟩ := hpq
          exact hstep.reachable.trans ih
      have ha_eq : a = ⟨⟨v₁, hsub_compl u v₁ hv1⟩, mem_image.mpr ⟨⟨v₁, hv1⟩, mem_attach _ _, rfl⟩⟩ :=
        Subtype.ext ha.symm
      have hb_eq : b = ⟨⟨v₂, hsub_compl u v₂ hv2⟩, mem_image.mpr ⟨⟨v₂, hv2⟩, mem_attach _ _, rfl⟩⟩ :=
        Subtype.ext hb.symm
      rw [ha_eq, hb_eq]
      exact hwalk w
  · intro u₁ u₂ hadj
    obtain ⟨v₁, hv1, v₂, hv2, hg⟩ := M.adj u₁.1 u₂.1 hadj
    exact ⟨⟨v₁, hsub_compl u₁ v₁ hv1⟩, mem_image.mpr ⟨⟨v₁, hv1⟩, mem_attach _ _, rfl⟩,
           ⟨v₂, hsub_compl u₂ v₂ hv2⟩, mem_image.mpr ⟨⟨v₂, hv2⟩, mem_attach _ _, rfl⟩, hg⟩

theorem hasPlanarizingSet_of_le {V : Type} [Fintype V] {H G : SimpleGraph V} {p : ℕ}
    (hle : H ≤ G) (hG : HasPlanarizingSet G p) : HasPlanarizingSet H p :=
  hasPlanarizingSet_of_minor (isMinor_of_le hle) hG

theorem hasPlanarizingSet_induce {V : Type} [Fintype V] {G : SimpleGraph V} {p : ℕ}
    (A : Set V) (hG : HasPlanarizingSet G p) : HasPlanarizingSet (G.induce A) p :=
  hasPlanarizingSet_of_minor (isMinor_induce G A) hG

theorem hasPlanarizingSet_card {V : Type} [Fintype V] (G : SimpleGraph V) :
    HasPlanarizingSet G (Fintype.card V) := by
  refine ⟨univ, by simp, ?_⟩
  apply isPlanar_of_card_le_one
  have : IsEmpty { v : V | v ∉ (univ : Finset V) } := ⟨fun ⟨v, hv⟩ => hv (mem_univ v)⟩
  simp

/-- Deleting a planarizing set of `G` also planarizes `G` plus an isolated vertex. -/
theorem hasPlanarizingSet_add_isolated {V : Type} [Fintype V] {G : SimpleGraph V} {p : ℕ}
    (hG : HasPlanarizingSet G p) :
    HasPlanarizingSet (SimpleGraph.fromRel fun a b : Option V =>
      match a, b with | some u, some v => G.Adj u v | _, _ => False) p := by
  rcases hG with ⟨S, hSc, hSp⟩
  let G' : SimpleGraph (Option V) := SimpleGraph.fromRel fun a b =>
    match a, b with | some u, some v => G.Adj u v | _, _ => False
  refine ⟨S.image some, (card_image_le).trans hSc, ?_⟩
  -- `(G'.induce (S.image some)ᶜ)` is isomorphic to `(G.induce Sᶜ)` + isolated vertex `none`!
  let iso : (SimpleGraph.fromRel fun a b : Option { v : V | v ∉ S } =>
      match a, b with | some u, some v => (G.induce { v : V | v ∉ S }).Adj u v | _, _ => False) ≃g
      G'.induce { x : Option V | x ∉ S.image some } :=
    { toFun
        | none => ⟨none, by simp⟩
        | some ⟨v, hv⟩ => ⟨some v, by simpa using hv⟩
      invFun := fun ⟨x, hx⟩ =>
        match x, hx with
        | none, _ => none
        | some v, hv => some ⟨v, by simpa using hv⟩
      left_inv := fun x => by cases x with | none => rfl | some v => rfl
      right_inv := fun ⟨x, hx⟩ => by cases x with | none => rfl | some v => rfl
      map_rel_iff' := by
        intro a b
        cases a with
        | none =>
          cases b with
          | none => simp [G']
          | some v => simp [G', SimpleGraph.fromRel_adj]
        | some u =>
          cases b with
          | none => simp [G', SimpleGraph.fromRel_adj]
          | some v =>
            change G'.Adj (some u.1) (some v.1) ↔
              (SimpleGraph.fromRel fun a b : Option { v : V | v ∉ S } =>
                match a, b with | some u, some v => (G.induce { v : V | v ∉ S }).Adj u v | _, _ => False).Adj (some u) (some v)
            simp only [G', SimpleGraph.fromRel_adj, SimpleGraph.induce_adj, Option.some.injEq, ne_eq, Subtype.ext_iff] }
  have h1 := hasEulerGenus_add_isolated hSp
  exact hasEulerGenus_fintype_congr (hasEulerGenus_iso iso (by convert h1; rename_i x y; cases x <;> cases y <;> rfl))

/-- Deleting ALL vertices of `G` leaves a new pendant leaf isolated (Section 5: "Deleting all old vertices
suffices for each deletion budget; new leaves are isolated after deleting the old vertices"). -/
theorem hasPlanarizingSet_add_leaf_of_subset {V : Type} [Fintype V] {G : SimpleGraph V}
    (v₀ : V) {S : Finset V} (hv₀ : v₀ ∈ S) (hSp : IsPlanar (G.induce { v : V | v ∉ S })) :
    IsPlanar ((SimpleGraph.fromRel fun a b : Option V =>
      match a, b with
      | some u, some v => G.Adj u v
      | none, some v => v = v₀
      | some u, none => u = v₀
      | none, none => False).induce { x : Option V | x ∉ S.image some }) := by
  let G' : SimpleGraph (Option V) := SimpleGraph.fromRel fun a b =>
    match a, b with
    | some u, some v => G.Adj u v
    | none, some v => v = v₀
    | some u, none => u = v₀
    | none, none => False
  let iso : (SimpleGraph.fromRel fun a b : Option { v : V | v ∉ S } =>
      match a, b with | some u, some v => (G.induce { v : V | v ∉ S }).Adj u v | _, _ => False) ≃g
      G'.induce { x : Option V | x ∉ S.image some } :=
    { toFun
        | none => ⟨none, by simp⟩
        | some ⟨v, hv⟩ => ⟨some v, by simpa using hv⟩
      invFun := fun ⟨x, hx⟩ =>
        match x, hx with
        | none, _ => none
        | some v, hv => some ⟨v, by simpa using hv⟩
      left_inv := fun x => by cases x with | none => rfl | some v => rfl
      right_inv := fun ⟨x, hx⟩ => by cases x with | none => rfl | some v => rfl
      map_rel_iff' := by
        intro a b
        cases a with
        | none =>
          cases b with
          | none => simp [G']
          | some v =>
            have hne : v.1 ≠ v₀ := fun h => v.2 (h ▸ hv₀)
            simp [G', SimpleGraph.fromRel_adj, hne]
        | some u =>
          cases b with
          | none =>
            have hne : u.1 ≠ v₀ := fun h => u.2 (h ▸ hv₀)
            simp [G', SimpleGraph.fromRel_adj, hne]
          | some v =>
            change G'.Adj (some u.1) (some v.1) ↔
              (SimpleGraph.fromRel fun a b : Option { v : V | v ∉ S } =>
                match a, b with | some u, some v => (G.induce { v : V | v ∉ S }).Adj u v | _, _ => False).Adj (some u) (some v)
            simp only [G', SimpleGraph.fromRel_adj, SimpleGraph.induce_adj, Option.some.injEq, ne_eq, Subtype.ext_iff] }
  have h1 := hasEulerGenus_add_isolated hSp
  exact hasEulerGenus_fintype_congr (hasEulerGenus_iso iso (by convert h1; rename_i x y; cases x <;> cases y <;> rfl))

/-- `K₅` is nonplanar: every cellular ribbon embedding of `K₅` has Euler defect at least `1`. -/
theorem K5_not_planar : ¬ IsPlanar (⊤ : SimpleGraph (Fin 5)) := by
  rintro ⟨E, hE⟩
  let R : RibbonGraph (Fin 5) ((⊤ : SimpleGraph (Fin 5)).edgeSet) := castRibbon E.R
  have hEcard : Fintype.card ((⊤ : SimpleGraph (Fin 5)).edgeSet) = 10 := by
    have h1 : Fintype.card ((⊤ : SimpleGraph (Fin 5)).edgeSet) =
        ((univ : Finset (Sym2 (Fin 5))).filter fun p => ¬ p.IsDiag).card := by
      rw [← Fintype.card_coe]
      apply Fintype.card_congr
      refine
        { toFun := fun e => ⟨e.1, mem_filter.mpr ⟨mem_univ _, (⊤ : SimpleGraph (Fin 5)).not_isDiag_of_mem_edgeSet e.2⟩⟩
          invFun := fun p => ⟨p.1, by
            rcases p with ⟨q, hq⟩
            induction q using Sym2.ind with
            | _ a b =>
              have hnd := (mem_filter.mp hq).2
              simpa [Sym2.mk_isDiag_iff] using hnd⟩
          left_inv := fun ⟨_, _⟩ => rfl
          right_inv := fun ⟨_, _⟩ => rfl }
    rw [h1]
    decide
  have hge1 : 1 ≤ R.eulerDefect :=
    R.K5_eulerDefect_ge_one (Fintype.card_fin 5) hEcard E.endpoints_ne
      (fun e₁ e₂ h => E.edge_unique e₁ e₂ (by
        ext x; simpa [R, castRibbon, mem_insert, mem_singleton] using Finset.ext_iff.mp h x))
  rw [eulerDefect_castRibbon] at hge1
  omega

/-- Every planar graph excludes `K₅` as a minor (Appendix A & Section 9). -/
theorem no_K5_minor_of_planar {V : Type} [Fintype V] {G : SimpleGraph V}
    (hG : IsPlanar G) : ¬ IsMinor (⊤ : SimpleGraph (Fin 5)) G :=
  fun hmin => K5_not_planar (isPlanar_of_minor hmin hG)

/-! ### Part 3: Lemma 4.1 (`lem:surface`) — From a Surface to `≤ 2g` Planarizing Geodesics -/

/-- A geodesic in `(G, len)` is a simple path whose weighted length equals `graphDist G len`. -/
def IsGeodesic {V : Type} (G : SimpleGraph V) (len : V → V → ℝ) {u v : V} (p : G.Walk u v) : Prop :=
  p.IsPath ∧ walkLen len p = graphDist G len u v

/-- A vertex set `S : Finset V` is covered by at most `ℓ` geodesics in `(G, len)`. -/
def IsGeodesicUnion {V : Type} (G : SimpleGraph V) (len : V → V → ℝ) (ℓ : ℕ) (S : Finset V) : Prop :=
  ∃ (m : ℕ) (_ : m ≤ ℓ) (u v : Fin m → V) (p : ∀ i : Fin m, G.Walk (u i) (v i)),
    (∀ i, IsGeodesic G len (p i)) ∧
    ∀ x : V, x ∈ S ↔ ∃ i : Fin m, x ∈ (p i).support

theorem isGeodesicUnion_empty {V : Type} (G : SimpleGraph V) (len : V → V → ℝ) (ℓ : ℕ) :
    IsGeodesicUnion G len ℓ ∅ :=
  ⟨0, Nat.zero_le _, Fin.elim0, Fin.elim0, fun i => i.elim0, fun i => i.elim0,
    fun x => by simp⟩

/-- Every singleton vertex is a 0-length geodesic, so a planarizing set of size `p` is a union
of at most `p` geodesics (Section 4). -/
theorem isGeodesicUnion_of_finset {V : Type} (G : SimpleGraph V) {len : V → V → ℝ}
    (hlen : ∀ u v, 0 ≤ len u v) (S : Finset V) :
    IsGeodesicUnion G len S.card S := by
  let e : Fin S.card ≃ { x : V // x ∈ S } :=
    (Equiv.cast (congrArg Fin (Fintype.card_coe S).symm)).trans (Fintype.equivFin { x : V // x ∈ S }).symm
  refine ⟨S.card, le_rfl, fun i => (e i).1, fun i => (e i).1, fun _ => SimpleGraph.Walk.nil, ?_, ?_⟩
  · intro i
    exact ⟨SimpleGraph.Walk.IsPath.nil, (graphDist_refl G hlen (e i).1).symm⟩
  · intro x
    constructor
    · intro hx; refine ⟨e.symm ⟨x, hx⟩, ?_⟩; simp
    · rintro ⟨i, hi⟩
      have hxe : x = (e i).1 := by simpa using hi
      exact hxe ▸ (e i).2

/-- **Lemma 4.1 (`lem:surface`)**: Every finite connected graph `G` of Euler genus at most `g`
with positive symmetric edge lengths admits at most `2g` geodesics whose vertex union `S` has
planar complement `G - S`. -/
theorem lem_surface {V : Type} [Fintype V] (G : SimpleGraph V) (hconn : G.Connected)
    (len : V → V → ℝ) (hlen_pos : ∀ u v, G.Adj u v → 0 < len u v)
    (hlen_nonneg : ∀ u v, 0 ≤ len u v) (hlen_symm : ∀ u v, len u v = len v u)
    {g : ℕ} (hg : HasEulerGenus G g) :
    ∃ S : Finset V, IsGeodesicUnion G len (2 * g) S ∧ IsPlanar (G.induce { v : V | v ∉ S }) := by
  rcases hg with ⟨E, hE⟩
  -- Trivial case: `|V| ≤ 1` or `E.R.eulerDefect ≤ 0` (already planar ⇒ 0 geodesics, `S = ∅`!)
  by_cases hplan : E.R.eulerDefect ≤ 0
  · refine ⟨∅, isGeodesicUnion_empty G len (2 * g), ?_⟩
    have hG0 : IsPlanar G := ⟨E, hplan⟩
    exact hasEulerGenus_fintype_congr (hasEulerGenus_induce _ hG0)
  push Not at hplan
  have hV2 : 2 ≤ Fintype.card V := by
    by_contra hlt
    have hV1 : Fintype.card V ≤ 1 := by omega
    have hE0 : IsEmpty G.edgeSet := by
      refine ⟨fun ⟨p, hp⟩ => ?_⟩
      induction p using Sym2.ind with
      | _ a b =>
        have : Subsingleton V := Fintype.card_le_one_iff_subsingleton.mp hV1
        exact G.ne_of_adj hp (Subsingleton.elim a b)
    have := E.R.eulerDefect_empty hE0
    omega
  -- Pick a root `r : V` and build a shortest-path tree `Q` rooted at `r`!
  obtain ⟨r⟩ := hconn.nonempty
  have hpred : ∀ v : V, v ≠ r →
      ∃ u : V, G.Adj u v ∧ graphDist G len r u + len u v = graphDist G len r v := by
    intro v hvr
    obtain ⟨p, _, hp⟩ := exists_shortest_path G hlen_nonneg (hconn.preconnected r v)
    cases hrev : p.reverse with
    | nil => exact (hvr rfl).elim
    | @cons _ u _ hvu q =>
      have hlen_rev : walkLen len p.reverse = graphDist G len r v := by
        rw [walkLen_reverse hlen_symm p, hp]
      rw [hrev, walkLen] at hlen_rev
      have hq_ge : graphDist G len r u ≤ walkLen len q := by
        have := graphDist_le_walkLen G hlen_nonneg q.reverse
        rwa [walkLen_reverse hlen_symm q] at this
      have htri : graphDist G len r v ≤ graphDist G len r u + len u v := by
        have h1 := graphDist_tri G hlen_nonneg (hconn.preconnected r u) hvu.symm.reachable
        have h2 := graphDist_adj_le G hlen_nonneg hvu.symm
        linarith
      rw [hlen_symm v u] at hlen_rev
      exact ⟨u, hvu.symm, by linarith⟩
  let parent (v : V) : V := if h : v = r then r else (hpred v h).choose
  have hparent_adj : ∀ v : V, v ≠ r → G.Adj (parent v) v := fun v hv => by
    simp only [parent, hv, dite_false]; exact (hpred v hv).choose_spec.1
  have hparent_dist : ∀ v : V, v ≠ r → graphDist G len r (parent v) + len (parent v) v = graphDist G len r v :=
    fun v hv => by simp only [parent, hv, dite_false]; exact (hpred v hv).choose_spec.2
  have hparent_lt : ∀ v : V, v ≠ r → graphDist G len r (parent v) < graphDist G len r v := fun v hv => by
    have h1 := hparent_dist v hv
    have h2 := hlen_pos (parent v) v (hparent_adj v hv)
    linarith
  let edgeOf (v : V) (hv : v ≠ r) : G.edgeSet := ⟨s(parent v, v), G.mem_edgeSet.mpr (hparent_adj v hv)⟩
  let Q : Finset G.edgeSet := (univ.erase r).attach.image fun v => edgeOf v.1 (mem_erase.mp v.2).1
  have hedgeOf_inj : ∀ v₁ (h1 : v₁ ≠ r) v₂ (h2 : v₂ ≠ r), edgeOf v₁ h1 = edgeOf v₂ h2 → v₁ = v₂ := by
    intro v₁ h1 v₂ h2 heq
    have hs := congrArg Subtype.val heq
    rcases Sym2.eq_iff.mp hs with ⟨_, h⟩ | ⟨ha, hb⟩
    · exact h
    · have lt1 := hparent_lt v₁ h1
      have lt2 := hparent_lt v₂ h2
      rw [ha, hb] at lt1; linarith
  have hQ_card : Q.card + 1 = Fintype.card V := by
    have h1 : Q.card = (univ.erase r).attach.card :=
      card_image_of_injective _ (fun a b h => Subtype.ext (hedgeOf_inj a.1 (mem_erase.mp a.2).1 b.1 (mem_erase.mp b.2).1 h))
    rw [h1, card_attach, card_erase_of_mem (mem_univ r), card_univ]
    omega
  -- Shortest-path geodesic from `r` to any `v` using ONLY edges in `Q`!
  have hQ_geodesic : ∀ v : V, ∃ p : G.Walk r v,
      IsGeodesic G len p ∧
      (∀ e ∈ p.edges, ∃ he : e ∈ G.edgeSet, ⟨e, he⟩ ∈ Q) ∧
      (∀ w ∈ p.support, ∀ hw : w ≠ r, parent w ∈ p.support ∧ edgeOf w hw ∈ Q) ∧
      (∀ w ∈ p.support, graphDist G len r w ≤ graphDist G len r v) := by
    let rank (x : V) : ℕ := (univ.filter fun w : V => graphDist G len r w < graphDist G len r x).card
    have hrank_lt : ∀ v : V, v ≠ r → rank (parent v) < rank v := by
      intro v hv
      apply Finset.card_lt_card
      rw [Finset.ssubset_iff_subset_ne]
      refine ⟨fun w hw => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hw).2.trans (hparent_lt v hv)⟩, ?_⟩
      intro heq
      have hmem : parent v ∈ univ.filter fun w : V => graphDist G len r w < graphDist G len r v :=
        mem_filter.mpr ⟨mem_univ _, hparent_lt v hv⟩
      rw [← heq] at hmem
      exact lt_irrefl _ (mem_filter.mp hmem).2
    suffices h : ∀ k : ℕ, ∀ v : V, rank v = k →
        ∃ p : G.Walk r v, IsGeodesic G len p ∧
          (∀ e ∈ p.edges, ∃ he : e ∈ G.edgeSet, ⟨e, he⟩ ∈ Q) ∧
          (∀ w ∈ p.support, ∀ hw : w ≠ r, parent w ∈ p.support) ∧
          (∀ w ∈ p.support, graphDist G len r w ≤ graphDist G len r v) by
      intro v
      obtain ⟨p, hg1, hg2, hg3, hg4⟩ := h (rank v) v rfl
      refine ⟨p, hg1, hg2, fun w hw hwr => ⟨hg3 w hw hwr,
        mem_image.mpr ⟨⟨w, mem_erase.mpr ⟨hwr, mem_univ w⟩⟩, mem_attach _ _, rfl⟩⟩, hg4⟩
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro v hrv
      by_cases hvr : v = r
      · subst hvr
        refine ⟨SimpleGraph.Walk.nil, ⟨SimpleGraph.Walk.IsPath.nil, (graphDist_refl G hlen_nonneg v).symm⟩,
          fun _ h => by simp at h, fun w hw hwr => (hwr (by simpa using hw)).elim,
          fun w hw => by have hEq : w = v := (by simpa using hw); rw [hEq]⟩
      · obtain ⟨p, ⟨hp_path, hp_len⟩, hp_Q, hp_par, hp_le⟩ :=
          ih (rank (parent v)) (hrv ▸ hrank_lt v hvr) (parent v) rfl
        have hv_not_in : v ∉ p.support := fun hv_in => by
          have := hp_le v hv_in; linarith [hparent_lt v hvr]
        let p' : G.Walk r v := p.concat (hparent_adj v hvr)
        have hp'_supp : ∀ w, w ∈ p'.support ↔ w ∈ p.support ∨ w = v := by
          intro w; simp [p', SimpleGraph.Walk.support_concat]
        have hp'_path : p'.IsPath := by
          rw [SimpleGraph.Walk.isPath_def, SimpleGraph.Walk.support_concat]
          simpa [List.concat_eq_append] using hp_path.support_nodup.concat hv_not_in
        have hp'_len : walkLen len p' = graphDist G len r v := by
          have hc : p' = p.append (SimpleGraph.Walk.cons (hparent_adj v hvr) SimpleGraph.Walk.nil) :=
            SimpleGraph.Walk.concat_eq_append p (hparent_adj v hvr)
          rw [hc, walkLen_append, walkLen, walkLen, add_zero, hp_len, hparent_dist v hvr]
        refine ⟨p', ⟨hp'_path, hp'_len⟩, ?_, ?_, ?_⟩
        · intro e he
          have he' : e ∈ p.edges ∨ e = s(parent v, v) := by
            dsimp only [p'] at he
            rw [SimpleGraph.Walk.edges_concat, List.concat_eq_append, List.mem_append, List.mem_singleton] at he
            exact he
          rcases he' with he' | rfl
          · exact hp_Q e he'
          · exact ⟨G.mem_edgeSet.mpr (hparent_adj v hvr),
              mem_image.mpr ⟨⟨v, mem_erase.mpr ⟨hvr, mem_univ v⟩⟩, mem_attach _ _, rfl⟩⟩
        · intro w hw hwr
          rcases (hp'_supp w).mp hw with hw' | rfl
          · exact (hp'_supp _).mpr (Or.inl (hp_par w hw' hwr))
          · exact (hp'_supp _).mpr (Or.inl (SimpleGraph.Walk.end_mem_support p))
        · intro w hw
          rcases (hp'_supp w).mp hw with hw' | rfl
          · exact (hp_le w hw').trans (hparent_lt v hvr).le
          · exact le_rfl
  -- Verify `E.R.restrictEdges Q` is connected and has `numFaces = 1`!
  have hRQ_reach : ∀ v : V, (E.R.restrictEdges Q).underlying.Reachable r v := by
    intro v
    obtain ⟨p, _, hpQ, _, _⟩ := hQ_geodesic v
    have hwalk : ∀ {a b : V} (wl : G.Walk a b),
        (∀ e ∈ wl.edges, ∃ he : e ∈ G.edgeSet, ⟨e, he⟩ ∈ Q) →
        (E.R.restrictEdges Q).underlying.Reachable a b := by
      intro a b wl hwl
      induction wl with
      | nil => exact SimpleGraph.Reachable.refl _
      | @cons a b c hab rest ih =>
        obtain ⟨he, hQmem⟩ := hwl s(a, b) (by simp)
        have hstep : (E.R.restrictEdges Q).underlying.Adj a b := by
          refine ⟨G.ne_of_adj hab, ⟨⟨s(a, b), he⟩, hQmem⟩, ?_⟩
          exact Sym2.eq_iff.mp (E.endpoints_eq ⟨s(a, b), he⟩)
        exact hstep.reachable.trans (ih fun e he' => hwl e (List.mem_cons_of_mem _ he'))
    exact hwalk p hpQ
  have hRQ_c1 : (E.R.restrictEdges Q).numComps = 1 := by
    unfold RibbonGraph.numComps
    have huniq : ∀ q : Quotient (E.R.restrictEdges Q).compSetoid,
        q = Quotient.mk _ r := fun q => Quotient.inductionOn q fun v =>
      Quotient.sound (hRQ_reach v).symm
    have : Unique (Quotient (E.R.restrictEdges Q).compSetoid) :=
      ⟨⟨Quotient.mk _ r⟩, huniq⟩
    exact Fintype.card_unique
  have hRQ_for : ∀ e : { e : G.edgeSet // e ∈ Q },
      ¬ ((E.R.restrictEdges Q).deleteEdge e).underlying.Reachable
          ((E.R.restrictEdges Q).vert (e, false)) ((E.R.restrictEdges Q).vert (e, true)) := by
    intro ⟨e, heQ⟩
    rcases mem_image.mp heQ with ⟨⟨v₀, hv₀_er⟩, _, rfl⟩
    have hv₀r : v₀ ≠ r := (mem_erase.mp hv₀_er).1
    -- Define ancestor iteration `anc k x = parent^[k] x` and subtree `inSub x := ∃ k, anc k x = v₀`!
    let anc : ℕ → V → V := fun k x => Nat.rec x (fun _ acc => parent acc) k
    have hanc_le : ∀ k x, graphDist G len r (anc k x) ≤ graphDist G len r x := fun k => by
      induction k with
      | zero => intro _; exact le_rfl
      | succ k ih =>
        intro x
        by_cases h0 : anc k x = r
        · have : parent (anc k x) = r := by simp [parent, h0]
          change graphDist G len r (parent (anc k x)) ≤ graphDist G len r x
          rw [this, graphDist_refl G hlen_nonneg]
          exact graphDist_nonneg G hlen_nonneg r x
        · exact (hparent_lt (anc k x) h0).le.trans (ih x)
    let inSub (x : V) : Prop := ∃ k : ℕ, anc k x = v₀
    have hv₀_in : inSub v₀ := ⟨0, rfl⟩
    have hpar_not : ¬ inSub (parent v₀) := by
      rintro ⟨k, hk⟩
      have h1 := hanc_le k (parent v₀)
      rw [hk] at h1
      linarith [hparent_lt v₀ hv₀r]
    have hinv_other : ∀ {w : V} (hw : w ≠ r), w ≠ v₀ → (inSub w ↔ inSub (parent w)) := by
      intro w _ hne
      constructor
      · rintro ⟨k, hk⟩
        cases k with
        | zero => exact (hne hk).elim
        | succ k =>
          have hshift : ∀ j x, anc (j + 1) x = anc j (parent x) := fun j => by
            induction j with
            | zero => intro _; rfl
            | succ j ih => intro x; exact congrArg parent (ih x)
          exact ⟨k, (hshift k w).symm.trans hk⟩
      · rintro ⟨k, hk⟩
        have hshift : ∀ j x, anc (j + 1) x = anc j (parent x) := fun j => by
          induction j with
          | zero => intro _; rfl
          | succ j ih => intro x; exact congrArg parent (ih x)
        exact ⟨k + 1, (hshift k w).trans hk⟩
    have hno_cross : ∀ {a b : V}, ((E.R.restrictEdges Q).deleteEdge ⟨edgeOf v₀ hv₀r, heQ⟩).underlying.Walk a b →
        (inSub a ↔ inSub b) := by
      intro a b wl
      induction wl with
      | nil => exact Iff.rfl
      | @cons a b c hab _ ih =>
        rcases hab.2 with ⟨⟨⟨e', he'Q⟩, he'ne⟩, hend⟩
        rcases mem_image.mp he'Q with ⟨⟨w, hw_er⟩, _, rfl⟩
        have hwr : w ≠ r := (mem_erase.mp hw_er).1
        have hw_ne : w ≠ v₀ := fun h => he'ne (Subtype.ext (by subst h; rfl))
        have hab_eq : s(a, b) = s(parent w, w) := by
          have he := E.endpoints_eq (edgeOf w hwr)
          rcases hend with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · rw [← h1, ← h2]; exact he
          · rw [← h1, ← h2, Sym2.eq_swap]; exact he
        have hstep : inSub a ↔ inSub b := by
          rcases Sym2.eq_iff.mp hab_eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact (hinv_other hwr hw_ne).symm
          · exact hinv_other hwr hw_ne
        exact hstep.trans ih
    rintro ⟨wl⟩
    have hiff := hno_cross wl
    have he := E.endpoints_eq (edgeOf v₀ hv₀r)
    rcases Sym2.eq_iff.mp he with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · change inSub (E.R.vert (edgeOf v₀ hv₀r, false)) ↔ inSub (E.R.vert (edgeOf v₀ hv₀r, true)) at hiff
      rw [h1, h2] at hiff; exact hpar_not (hiff.mpr hv₀_in)
    · change inSub (E.R.vert (edgeOf v₀ hv₀r, false)) ↔ inSub (E.R.vert (edgeOf v₀ hv₀r, true)) at hiff
      rw [h1, h2] at hiff; exact hpar_not (hiff.mp hv₀_in)
  have hRQ_f1 : (E.R.restrictEdges Q).numFaces = 1 :=
    (E.R.restrictEdges Q).tree_numFaces_eq_one hRQ_c1 (by rw [Fintype.card_coe]; exact hQ_card) hRQ_for
  -- Pick a MINIMAL `A : Finset G.edgeSet` with `Q ⊆ A` and `(E.R.restrictEdges A).eulerDefect = E.R.eulerDefect`!
  let Good : Finset (Finset G.edgeSet) :=
    univ.filter fun A => Q ⊆ A ∧ (E.R.restrictEdges A).eulerDefect = E.R.eulerDefect
  have huniv_good : univ ∈ Good := by
    refine mem_filter.mpr ⟨mem_univ _, subset_univ Q, ?_⟩
    let eE : { e : G.edgeSet // e ∈ (univ : Finset G.edgeSet) } ≃ G.edgeSet :=
      Equiv.subtypeUnivEquiv mem_univ
    have hre : (E.R.restrictEdges univ).reindex (Equiv.refl V) eE = E.R := by
      apply RibbonGraph.ext
      · rfl
      · apply Equiv.ext; rintro ⟨e, b⟩
        have h1 : retTime E.R.rot (fun d => d.1 ∈ (univ : Finset G.edgeSet)) (e, b) (mem_univ e) = 1 := by
          have hle := retTime_le_of_pos E.R.rot (fun d => d.1 ∈ (univ : Finset G.edgeSet)) (e, b) (mem_univ e)
            (k := 1) (by norm_num) (mem_univ _)
          have hpos := retTime_pos E.R.rot (fun d => d.1 ∈ (univ : Finset G.edgeSet)) (e, b) (mem_univ e)
          omega
        change (firstReturn E.R.rot (fun d => d.1 ∈ (univ : Finset G.edgeSet)) ⟨(e, b), mem_univ e⟩).1 = E.R.rot (e, b)
        rw [firstReturn_apply, h1, pow_one]
      · rfl
    rw [← (E.R.restrictEdges univ).eulerDefect_reindex (Equiv.refl V) eE, hre]
  obtain ⟨A, hA_mem, hA_min⟩ := Finset.exists_min_image Good Finset.card ⟨univ, huniv_good⟩
  obtain ⟨hQA, hA_def⟩ := (mem_filter.mp hA_mem).2
  let RA := E.R.restrictEdges A
  let RQ := E.R.restrictEdges Q
  -- Step 1: Every `e ∈ A \ Q` has BOTH sides in the SAME face orbit of `RA`!
  have hsame_face : ∀ (e : G.edgeSet) (heA : e ∈ A), e ∉ Q →
      ∀ b : Bool, orbitRel RA.alpha RA.beta ((⟨e, heA⟩, b), false) ((⟨e, heA⟩, b), true) := by
    intro e heA heQ
    have hfalse : orbitRel RA.alpha RA.beta ((⟨e, heA⟩, false), false) ((⟨e, heA⟩, false), true) := by
      by_contra hdiff
      have heq_del : (RA.deleteEdge ⟨e, heA⟩).eulerDefect = RA.eulerDefect :=
        RA.eulerDefect_deleteEdge_eq_of_diff_faces ⟨e, heA⟩ hdiff
      have her_def : (E.R.restrictEdges (A.erase e)).eulerDefect = E.R.eulerDefect := by
        rw [E.R.eulerDefect_restrictEdges_erase A e heA, heq_del, hA_def]
      have hQ_er : Q ⊆ A.erase e := fun x hx => mem_erase.mpr ⟨fun h => heQ (h ▸ hx), hQA hx⟩
      have her_good : A.erase e ∈ Good := mem_filter.mpr ⟨mem_univ _, hQ_er, her_def⟩
      have hle := hA_min (A.erase e) her_good
      rw [card_erase_of_mem heA] at hle
      have hpos : 1 ≤ A.card := card_pos.mpr ⟨e, heA⟩
      omega
    intro b
    cases b
    · exact hfalse
    · -- Apply `RA.beta` to both sides of `hfalse`!
      have h1 : orbitRel RA.alpha RA.beta (RA.beta ((⟨e, heA⟩, false), false))
          (RA.beta ((⟨e, heA⟩, false), true)) :=
        Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ (orbitRel_β _ _ _))
          (Relation.EqvGen.trans _ _ _ hfalse (orbitRel_β _ _ _))
      cases htw : E.R.twist e
      · have hb1 : RA.beta ((⟨e, heA⟩, false), false) = ((⟨e, heA⟩, true), true) := by
          simp [RA, RibbonGraph.beta, RibbonGraph.restrictEdges, htw]
        have hb2 : RA.beta ((⟨e, heA⟩, false), true) = ((⟨e, heA⟩, true), false) := by
          simp [RA, RibbonGraph.beta, RibbonGraph.restrictEdges, htw]
        rw [hb1, hb2] at h1; exact Relation.EqvGen.symm _ _ h1
      · have hb1 : RA.beta ((⟨e, heA⟩, false), false) = ((⟨e, heA⟩, true), false) := by
          simp [RA, RibbonGraph.beta, RibbonGraph.restrictEdges, htw]
        have hb2 : RA.beta ((⟨e, heA⟩, false), true) = ((⟨e, heA⟩, true), true) := by
          simp [RA, RibbonGraph.beta, RibbonGraph.restrictEdges, htw]
        rw [hb1, hb2] at h1; exact h1
  -- Step 2: `RA` is connected (`numComps = 1`) and has NO isolated vertices!
  have hRA_c1 : RA.numComps = 1 := by
    unfold RibbonGraph.numComps
    have hmono : ∀ {a b : V}, (E.R.restrictEdges Q).underlying.Reachable a b → RA.underlying.Reachable a b := by
      intro a b ⟨w⟩
      induction w with
      | nil => exact SimpleGraph.Reachable.refl _
      | @cons x y z hxy _ ih =>
        have hstep : RA.underlying.Adj x y := by
          refine ⟨hxy.1, ?_⟩
          rcases hxy.2 with ⟨⟨e, heQ⟩, he⟩
          exact ⟨⟨e, hQA heQ⟩, he⟩
        exact hstep.reachable.trans ih
    have : Unique (Quotient RA.compSetoid) :=
      ⟨⟨Quotient.mk _ r⟩, fun q => Quotient.inductionOn q fun v => Quotient.sound (hmono (hRQ_reach v)).symm⟩
    exact Fintype.card_unique
  have hQ_has_dart : ∀ v : V, ∃ d : { e : G.edgeSet // e ∈ Q } × Bool, RQ.vert d = v := by
    intro v
    have hne : ∃ w : V, w ≠ v := by
      by_contra hall; push Not at hall
      have : Subsingleton V := ⟨fun a b => (hall a).trans (hall b).symm⟩
      have := Fintype.card_le_one_iff_subsingleton.mpr this; omega
    obtain ⟨w, hne⟩ := hne
    obtain ⟨wl⟩ := (hRQ_reach v).symm.trans (hRQ_reach w)
    cases wl with
    | nil => exact (hne rfl).elim
    | cons hadj _ =>
      rcases hadj.2 with ⟨e, ⟨h1, _⟩ | ⟨_, h2⟩⟩
      · exact ⟨(e, false), h1⟩
      · exact ⟨(e, true), h2⟩
  have hRA_noiso : RA.isolatedVerts = ∅ := by
    rw [eq_empty_iff_forall_notMem]
    intro v hv
    obtain ⟨⟨⟨e, heQ⟩, b⟩, hdv⟩ := hQ_has_dart v
    exact (mem_filter.mp hv).2 (⟨e, hQA heQ⟩, b) hdv
  have hRQ_noiso : RQ.isolatedVerts = ∅ := by
    rw [eq_empty_iff_forall_notMem]
    intro v hv
    obtain ⟨d, hdv⟩ := hQ_has_dart v
    exact (mem_filter.mp hv).2 d hdv
  -- Step 3: Prove `RA.numFaces = 1`!
  -- (a) Walking `RA.rot` around any vertex preserves `orbitRel RA.alpha RA.beta` across every `A \ Q`-dart!
  have hwalk_rot : ∀ (k : ℕ) (d : { e : G.edgeSet // e ∈ A } × Bool),
      (∀ j < k, ((RA.rot ^ j) d).1.1 ∉ Q) →
      orbitRel RA.alpha RA.beta (d, false) ((RA.rot ^ k) d, false) := by
    intro k
    induction k with
    | zero => intro _ _; exact Relation.EqvGen.refl _
    | succ k ih =>
      intro d hno
      have h1 := ih d fun j hj => hno j (by omega)
      let dk := (RA.rot ^ k) d
      have hdk_notQ : dk.1.1 ∉ Q := hno k (by omega)
      have hflip : orbitRel RA.alpha RA.beta (dk, false) (dk, true) :=
        hsame_face dk.1.1 dk.1.2 hdk_notQ dk.2
      have hstep : orbitRel RA.alpha RA.beta (dk, true) (RA.rot dk, false) := orbitRel_α _ _ _
      have hpow : (RA.rot ^ (k + 1)) d = RA.rot dk := by rw [pow_succ', Equiv.Perm.mul_apply]
      rw [hpow]
      exact Relation.EqvGen.trans _ _ _ h1 (Relation.EqvGen.trans _ _ _ hflip hstep)
  -- (b) Every `RA`-flag is `orbitRel RA.alpha RA.beta`-equivalent to some `Q`-flag!
  let injQ : (({ e : G.edgeSet // e ∈ Q } × Bool) × Bool) → (({ e : G.edgeSet // e ∈ A } × Bool) × Bool) :=
    fun f => ((⟨f.1.1.1, hQA f.1.1.2⟩, f.1.2), f.2)
  have hhit_Q : ∀ f : ({ e : G.edgeSet // e ∈ A } × Bool) × Bool,
      ∃ g : ({ e : G.edgeSet // e ∈ Q } × Bool) × Bool, orbitRel RA.alpha RA.beta f (injQ g) := by
    rintro ⟨d, s⟩
    by_cases hdQ : d.1.1 ∈ Q
    · exact ⟨((⟨d.1.1, hdQ⟩, d.2), s), Relation.EqvGen.refl _⟩
    · have hf0 : orbitRel RA.alpha RA.beta (d, s) (d, false) := by
        cases s
        · exact Relation.EqvGen.refl _
        · exact Relation.EqvGen.symm _ _ (hsame_face d.1.1 d.1.2 hdQ d.2)
      obtain ⟨⟨⟨eQ, heQ⟩, bQ⟩, hdQ_v⟩ := hQ_has_dart (RA.vert d)
      obtain ⟨n, hn⟩ := RA.rot_trans d (⟨eQ, hQA heQ⟩, bQ) hdQ_v.symm
      have hex : ∃ m : ℕ, ((RA.rot ^ m) d).1.1 ∈ Q := ⟨n, by rw [hn]; exact heQ⟩
      let m := Nat.find hex
      have hm_spec : ((RA.rot ^ m) d).1.1 ∈ Q := Nat.find_spec hex
      have hm_min : ∀ j < m, ((RA.rot ^ j) d).1.1 ∉ Q := fun j hj => Nat.find_min hex hj
      have hw := hwalk_rot m d hm_min
      let dm := (RA.rot ^ m) d
      refine ⟨((⟨dm.1.1, hm_spec⟩, dm.2), false), Relation.EqvGen.trans _ _ _ hf0 hw⟩
  -- (c) `orbitRel RQ.alpha RQ.beta x y → orbitRel RA.alpha RA.beta (injQ x) (injQ y)`!
  have hQ_to_A : ∀ x y, orbitRel RQ.alpha RQ.beta x y → orbitRel RA.alpha RA.beta (injQ x) (injQ y) := by
    have hrot_step : ∀ d : { e : G.edgeSet // e ∈ Q } × Bool,
        orbitRel RA.alpha RA.beta (injQ (d, true)) (injQ (RQ.rot d, false)) := by
      intro d
      let dA : { e : G.edgeSet // e ∈ A } × Bool := (⟨d.1.1, hQA d.1.2⟩, d.2)
      -- Compare `RQ.rot d` with `firstReturn RA.rot (·.1.1 ∈ Q) dA`!
      let eDA : { x : G.edgeSet × Bool // x.1 ∈ A } ≃ { e : G.edgeSet // e ∈ A } × Bool :=
        { toFun := fun x => (⟨x.1.1, x.2⟩, x.1.2)
          invFun := fun x => ⟨(x.1.1, x.2), x.1.2⟩
          left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
          right_inv := fun ⟨⟨_, _⟩, _⟩ => rfl }
      let σA := firstReturn E.R.rot (fun x => x.1 ∈ A)
      have hpow_conj : ∀ k : ℕ, ∀ x : { x : G.edgeSet × Bool // x.1 ∈ A },
          (RA.rot ^ k) (eDA x) = eDA ((σA ^ k) x) := fun k => by
        induction k with
        | zero => intro _; simp
        | succ k ih => intro x; rw [pow_succ', Equiv.Perm.mul_apply, ih, pow_succ', Equiv.Perm.mul_apply]; rfl
      have hcomp := RibbonGraph.firstReturn_comp_val E.R.rot (fun x => x.1 ∈ A) (fun x => x.1 ∈ Q)
        (fun x hx => hQA hx) ⟨(d.1.1, d.2), d.1.2⟩
      let x₀ : { x : G.edgeSet × Bool // x.1 ∈ A } := ⟨(d.1.1, d.2), hQA d.1.2⟩
      let r := retTime σA (fun x => x.1.1 ∈ Q) x₀ d.1.2
      have hr_pos : 0 < r := retTime_pos σA (fun x => x.1.1 ∈ Q) x₀ d.1.2
      have hr_val : (RA.rot ^ r) dA = (⟨(RQ.rot d).1.1, hQA (RQ.rot d).1.2⟩, (RQ.rot d).2) := by
        have h1 : ((RA.rot ^ r) dA).1.1 = (RQ.rot d).1.1 ∧ ((RA.rot ^ r) dA).2 = (RQ.rot d).2 := by
          have h2 : (RA.rot ^ r) (eDA x₀) = eDA ((σA ^ r) x₀) := hpow_conj r x₀
          have h3 : ((σA ^ r) x₀).1 = (firstReturn E.R.rot (fun x => x.1 ∈ Q) ⟨(d.1.1, d.2), d.1.2⟩).1 := by
            have hfr := firstReturn_apply σA (fun x => x.1.1 ∈ Q) ⟨x₀, d.1.2⟩
            have hfr' : ((σA ^ r) x₀).1 = ((firstReturn σA (fun x => x.1.1 ∈ Q) ⟨x₀, d.1.2⟩).1).1 :=
              congrArg Subtype.val hfr.symm
            rw [hfr']
            exact hcomp.symm
          have h23 : (((RA.rot ^ r) dA).1.1, ((RA.rot ^ r) dA).2) = ((RQ.rot d).1.1, (RQ.rot d).2) := by
            have h2' := congrArg (fun p : { e : G.edgeSet // e ∈ A } × Bool => (p.1.1, p.2)) h2
            exact h2'.trans h3
          exact Prod.mk.inj h23
        exact Prod.ext (Subtype.ext h1.1) h1.2
      have hstep0 : orbitRel RA.alpha RA.beta (dA, true) (RA.rot dA, false) := orbitRel_α _ _ _
      have hwalk' := hwalk_rot (r - 1) (RA.rot dA) (fun j hj => by
        have hpow_j : (RA.rot ^ j) (RA.rot dA) = (RA.rot ^ (j + 1)) dA := by
          rw [pow_succ, Equiv.Perm.mul_apply]
        rw [hpow_j, show dA = eDA x₀ from rfl, hpow_conj (j + 1) x₀]
        exact retTime_min σA (fun x => x.1.1 ∈ Q) x₀ d.1.2 (by omega) (by omega))
      have hpow_end : (RA.rot ^ (r - 1)) (RA.rot dA) = (RA.rot ^ r) dA := by
        rw [← Equiv.Perm.mul_apply, ← pow_succ, Nat.sub_add_cancel hr_pos]
      rw [hpow_end, hr_val] at hwalk'
      exact Relation.EqvGen.trans _ _ _ hstep0 hwalk'
    intro x y h
    induction h with
    | rel u v huv =>
      rcases huv with rfl | rfl
      · rcases u with ⟨d, s⟩
        cases s
        · have := hrot_step (RQ.rot.symm d)
          have h1 : RQ.rot (RQ.rot.symm d) = d := Equiv.apply_symm_apply _ _
          rw [h1] at this
          exact Relation.EqvGen.symm _ _ this
        · exact hrot_step d
      · exact orbitRel_β _ _ _
    | refl _ => exact Relation.EqvGen.refl _
    | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
    | trans _ _ _ _ _ ih1 ih2 => exact Relation.EqvGen.trans _ _ _ ih1 ih2
  have hRQ_orb1 : numOrbits RQ.alpha RQ.beta = 1 := by
    have := hRQ_f1; unfold RibbonGraph.numFaces at this; rw [hRQ_noiso, card_empty, add_zero] at this; exact this
  have hRA_f1 : RA.numFaces = 1 := by
    unfold RibbonGraph.numFaces; rw [hRA_noiso, card_empty, add_zero]
    unfold numOrbits at hRQ_orb1 ⊢
    have hsubQ : Subsingleton (Quotient (orbitSetoid RQ.alpha RQ.beta)) :=
      Fintype.card_le_one_iff_subsingleton.mp hRQ_orb1.le
    have hsubA : Subsingleton (Quotient (orbitSetoid RA.alpha RA.beta)) := by
      refine ⟨fun q₁ q₂ => ?_⟩
      refine Quotient.inductionOn₂ q₁ q₂ fun f₁ f₂ => ?_
      obtain ⟨g₁, hg1⟩ := hhit_Q f₁
      obtain ⟨g₂, hg2⟩ := hhit_Q f₂
      have hg12 : orbitRel RQ.alpha RQ.beta g₁ g₂ :=
        Quotient.exact (Subsingleton.elim (Quotient.mk (orbitSetoid RQ.alpha RQ.beta) g₁)
          (Quotient.mk (orbitSetoid RQ.alpha RQ.beta) g₂))
      exact Quotient.sound (Relation.EqvGen.trans _ _ _ hg1
        (Relation.EqvGen.trans _ _ _ (hQ_to_A g₁ g₂ hg12) (Relation.EqvGen.symm _ _ hg2)))
    have hneA : Nonempty (Quotient (orbitSetoid RA.alpha RA.beta)) := by
      obtain ⟨⟨eQ, bQ⟩, _⟩ := hQ_has_dart r
      exact ⟨Quotient.mk _ ((⟨eQ.1, hQA eQ.2⟩, bQ), false)⟩
    have : Unique (Quotient (orbitSetoid RA.alpha RA.beta)) :=
      ⟨⟨hneA.some⟩, fun q => Subsingleton.elim q hneA.some⟩
    exact Fintype.card_unique
  -- Step 4: Count `B = A \ Q`: `|B| = RA.eulerDefect = E.R.eulerDefect ≤ g`!
  let B : Finset G.edgeSet := A \ Q
  have hB_card : (B.card : ℤ) = E.R.eulerDefect := by
    have hA_card : A.card = Q.card + B.card := by
      have : Q.card + B.card = A.card := by
        dsimp only [B]; rw [card_sdiff, inter_eq_left.mpr hQA]
        have := card_le_card hQA; omega
      omega
    have hdefA : RA.eulerDefect = (B.card : ℤ) := by
      unfold RibbonGraph.eulerDefect
      rw [hRA_c1, hRA_f1, Fintype.card_coe]
      omega
    rw [← hA_def, hdefA]
  have hB_le_g : B.card ≤ g := by omega
  -- Step 5: Take the `2 * B.card ≤ 2 * g` geodesics from `r` to the two endpoints of each `e ∈ B`!
  let eB : Fin B.card ≃ { e : G.edgeSet // e ∈ B } :=
    (Equiv.cast (congrArg Fin (Fintype.card_coe B).symm)).trans (Fintype.equivFin { e : G.edgeSet // e ∈ B }).symm
  let endpointsList : Fin (2 * B.card) → V := fun i =>
    let idx : Fin B.card := ⟨i.1 / 2, by omega⟩
    E.R.vert ((eB idx).1, decide (i.1 % 2 = 1))
  let geo (i : Fin (2 * B.card)) := (hQ_geodesic (endpointsList i)).choose
  have hgeo_spec (i : Fin (2 * B.card)) := (hQ_geodesic (endpointsList i)).choose_spec
  let S : Finset V := univ.filter fun x : V => ∃ i : Fin (2 * B.card), x ∈ (geo i).support
  have hS_geo : IsGeodesicUnion G len (2 * g) S :=
    ⟨2 * B.card, by omega, fun _ => r, endpointsList, geo, fun i => (hgeo_spec i).1,
      fun x => by simp [S]⟩
  have hS_par : ∀ w ∈ S, w ≠ r → parent w ∈ S := by
    intro w hw hwr
    rcases (mem_filter.mp hw).2 with ⟨i, hi⟩
    exact mem_filter.mpr ⟨mem_univ _, ⟨i, ((hgeo_spec i).2.2.1 w hi hwr).1⟩⟩
  have hB_in_S : ∀ e ∈ B, E.R.vert (e, false) ∈ S ∧ E.R.vert (e, true) ∈ S := by
    intro e heB
    let j : Fin B.card := eB.symm ⟨e, heB⟩
    have hj_eq : (eB j).1 = e := congrArg Subtype.val (Equiv.apply_symm_apply eB ⟨e, heB⟩)
    constructor
    · let i0 : Fin (2 * B.card) := ⟨2 * j.1, by omega⟩
      have hi0 : endpointsList i0 = E.R.vert (e, false) := by
        simp only [endpointsList, i0]
        have hd : 2 * j.1 / 2 = j.1 := by omega
        have hm : decide (2 * j.1 % 2 = 1) = false := by
          have : 2 * j.1 % 2 = 0 := by omega
          simp [this]
        have hidx : (⟨2 * j.1 / 2, by omega⟩ : Fin B.card) = j := Fin.ext hd
        rw [hidx, hj_eq, hm]
      refine mem_filter.mpr ⟨mem_univ _, i0, ?_⟩
      rw [← hi0]; exact SimpleGraph.Walk.end_mem_support (geo i0)
    · let i1 : Fin (2 * B.card) := ⟨2 * j.1 + 1, by omega⟩
      have hi1 : endpointsList i1 = E.R.vert (e, true) := by
        simp only [endpointsList, i1]
        have hd : (2 * j.1 + 1) / 2 = j.1 := by omega
        have hm : decide ((2 * j.1 + 1) % 2 = 1) = true := by
          have : (2 * j.1 + 1) % 2 = 1 := by omega
          simp [this]
        have hidx : (⟨(2 * j.1 + 1) / 2, by omega⟩ : Fin B.card) = j := Fin.ext hd
        rw [hidx, hj_eq, hm]
      refine mem_filter.mpr ⟨mem_univ _, i1, ?_⟩
      rw [← hi1]; exact SimpleGraph.Walk.end_mem_support (geo i1)
  -- Step 6: Prune all `Q`-edges outside `S` (`Q_out = { edgeOf v | v ∉ S, v ≠ r }`) preserving `eulerDefect`!
  -- Because `B` is nonempty (`0 < E.R.eulerDefect`), `r ∈ S`!
  have hB_ne : B.Nonempty := Finset.card_pos.mp (by omega)
  have hr_in_S : r ∈ S := by
    obtain ⟨e, he⟩ := hB_ne
    have h0 : 0 < 2 * B.card := by have := Finset.card_pos.mpr ⟨e, he⟩; omega
    exact mem_filter.mpr ⟨mem_univ _, ⟨0, h0⟩, SimpleGraph.Walk.start_mem_support (geo ⟨0, h0⟩)⟩
  let E_H : Finset G.edgeSet := A.filter fun e => E.R.vert (e, false) ∈ S ∧ E.R.vert (e, true) ∈ S
  have hEH_sub_A : E_H ⊆ A := filter_subset _ _
  have hB_sub_EH : B ⊆ E_H := fun e he =>
    mem_filter.mpr ⟨(mem_sdiff.mp he).1, hB_in_S e he⟩
  -- Every edge `e ∈ A \ E_H` belongs to `Q`, i.e., `e = edgeOf v` for a unique `v ∉ S`!
  have hA_diff_Q : ∀ e ∈ A \ E_H, ∃ v : V, ∃ hv : v ≠ r, v ∉ S ∧ e = edgeOf v hv := by
    intro e he
    rcases mem_sdiff.mp he with ⟨heA, henotH⟩
    have heQ : e ∈ Q := by
      by_contra hnotQ
      exact henotH (hB_sub_EH (mem_sdiff.mpr ⟨heA, hnotQ⟩))
    rcases mem_image.mp heQ with ⟨⟨v, hv_er⟩, _, rfl⟩
    have hvr : v ≠ r := (mem_erase.mp hv_er).1
    have hv_notS : v ∉ S := by
      intro hvS
      have hpS : parent v ∈ S := hS_par v hvS hvr
      apply henotH
      refine mem_filter.mpr ⟨heA, ?_⟩
      rcases Sym2.eq_iff.mp (E.endpoints_eq (edgeOf v hvr)) with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [h1, h2]; exact ⟨hpS, hvS⟩
      · rw [h1, h2]; exact ⟨hvS, hpS⟩
    exact ⟨v, hvr, hv_notS, rfl⟩
  -- By induction on `|T \ E_H|`, for any `E_H ⊆ T ⊆ A` that is `parent`-closed (no edge of `T \ E_H` has a child in `T \ E_H`),
  -- wait: simply induct on `n = |T \ E_H|` for ALL `T` with `E_H ⊆ T ⊆ A`!
  -- At each step, pick `e₀ = edgeOf v₀ ∈ T \ E_H` MAXIMIZING `graphDist G len r v₀`!
  -- Then `v₀` has NO other incident edge in `T` (so `e₀` is a bridge in `E.R.restrictEdges T`!)!
  have hprune : ∀ n : ℕ, ∀ T : Finset G.edgeSet,
      E_H ⊆ T → T ⊆ A → (T \ E_H).card = n →
      (E.R.restrictEdges E_H).eulerDefect = (E.R.restrictEdges T).eulerDefect := by
    intro n
    induction n with
    | zero =>
      intro T h1 _ h0
      have heq : T = E_H := Subset.antisymm (sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp h0)) h1
      rw [heq]
    | succ n ih =>
      intro T hEHT hTA hcard
      have hne : (T \ E_H).Nonempty := card_pos.mp (by omega)
      -- Map each `e ∈ T \ E_H` to its deeper endpoint `v` (with `e = edgeOf v`)
      let vOf (e : G.edgeSet) : V :=
        if h : e ∈ A \ E_H then (hA_diff_Q e h).choose else r
      obtain ⟨e₀, he₀_diff, hmax⟩ := Finset.exists_max_image (T \ E_H) (fun e => graphDist G len r (vOf e)) hne
      have he₀_A : e₀ ∈ A \ E_H := mem_sdiff.mpr ⟨hTA (mem_sdiff.mp he₀_diff).1, (mem_sdiff.mp he₀_diff).2⟩
      have he₀_T : e₀ ∈ T := (mem_sdiff.mp he₀_diff).1
      let v₀ := vOf e₀
      have hv₀_spec : ∃ hv₀ : v₀ ≠ r, v₀ ∉ S ∧ e₀ = edgeOf v₀ hv₀ := by
        dsimp only [v₀, vOf]; simp only [he₀_A, dite_true]; exact (hA_diff_Q e₀ he₀_A).choose_spec
      obtain ⟨hv₀r, hv₀S, he₀_eq⟩ := hv₀_spec
      -- Show `v₀` is incident to NO edge `e ∈ T.erase e₀`!
      have hv₀_deg0 : ∀ e ∈ T.erase e₀, ∀ b : Bool, E.R.vert (e, b) ≠ v₀ := by
        intro e he b hveq
        rcases mem_erase.mp he with ⟨hene, heT⟩
        by_cases heH : e ∈ E_H
        · have hmem := (mem_filter.mp heH).2
          cases b
          · exact hv₀S (hveq ▸ hmem.1)
          · exact hv₀S (hveq ▸ hmem.2)
        · have he_diffT : e ∈ T \ E_H := mem_sdiff.mpr ⟨heT, heH⟩
          have he_diffA : e ∈ A \ E_H := mem_sdiff.mpr ⟨hTA heT, heH⟩
          let v₁ := vOf e
          have hv₁_spec : ∃ hv₁ : v₁ ≠ r, v₁ ∉ S ∧ e = edgeOf v₁ hv₁ := by
            dsimp only [v₁, vOf]; simp only [he_diffA, dite_true]; exact (hA_diff_Q e he_diffA).choose_spec
          obtain ⟨hv₁r, _, he_eq⟩ := hv₁_spec
          have hdist_le : graphDist G len r v₁ ≤ graphDist G len r v₀ := hmax e he_diffT
          have he_end := E.endpoints_eq e
          rw [he_eq] at he_end
          have hveq' : E.R.vert (edgeOf v₁ hv₁r, b) = v₀ := by rwa [← he_eq]
          have hv₀_in : v₀ = parent v₁ ∨ v₀ = v₁ := by
            rcases Sym2.eq_iff.mp he_end with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · cases b
              · exact Or.inl (hveq'.symm.trans h1)
              · exact Or.inr (hveq'.symm.trans h2)
            · cases b
              · exact Or.inr (hveq'.symm.trans h1)
              · exact Or.inl (hveq'.symm.trans h2)
          rcases hv₀_in with hpar | hsame
          · have hlt := hparent_lt v₁ hv₁r
            rw [← hpar] at hlt; linarith
          · have he_same : edgeOf v₁ hv₁r = edgeOf v₀ hv₀r := Subtype.ext (by
              show s(parent v₁, v₁) = s(parent v₀, v₀); rw [hsame])
            exact hene (he_eq.trans (he_same.trans he₀_eq.symm))
      -- Therefore `⟨e₀, he₀_T⟩` is a bridge in `E.R.restrictEdges T`!
      have hbridge : ¬ ((E.R.restrictEdges T).deleteEdge ⟨e₀, he₀_T⟩).underlying.Reachable
          (E.R.vert (e₀, false)) (E.R.vert (e₀, true)) := by
        have hne_end : E.R.vert (e₀, false) ≠ E.R.vert (e₀, true) := E.endpoints_ne e₀
        have hv₀_end : E.R.vert (e₀, false) = v₀ ∨ E.R.vert (e₀, true) = v₀ := by
          have h := E.endpoints_eq e₀; rw [he₀_eq] at h
          rcases Sym2.eq_iff.mp h with ⟨_, h2⟩ | ⟨h1, _⟩
          · exact Or.inr (by rw [he₀_eq]; exact h2)
          · exact Or.inl (by rw [he₀_eq]; exact h1)
        have hno_walk : ∀ {a b : V}, ((E.R.restrictEdges T).deleteEdge ⟨e₀, he₀_T⟩).underlying.Walk a b →
            a = v₀ → a = b := by
          intro a b w ha
          cases w with
          | nil => rfl
          | cons hadj _ =>
            rcases hadj.2 with ⟨⟨⟨e, heT⟩, hene⟩, ⟨h1, _⟩ | ⟨_, h2⟩⟩
            · exact (hv₀_deg0 e (mem_erase.mpr ⟨fun h => hene (Subtype.ext h), heT⟩) false (h1.trans ha)).elim
            · exact (hv₀_deg0 e (mem_erase.mpr ⟨fun h => hene (Subtype.ext h), heT⟩) true (h2.trans ha)).elim
        rintro ⟨w⟩
        rcases hv₀_end with h0 | h1
        · exact hne_end (hno_walk w h0)
        · exact hne_end (hno_walk w.reverse h1).symm
      have her_def : (E.R.restrictEdges (T.erase e₀)).eulerDefect = (E.R.restrictEdges T).eulerDefect := by
        rw [E.R.eulerDefect_restrictEdges_erase T e₀ he₀_T]
        exact (E.R.restrictEdges T).eulerDefect_deleteEdge_eq_of_bridge ⟨e₀, he₀_T⟩ hbridge
      have hsub' : E_H ⊆ T.erase e₀ := fun x hx =>
        mem_erase.mpr ⟨fun h => (mem_sdiff.mp he₀_diff).2 (h ▸ hx), hEHT hx⟩
      have hcard' : ((T.erase e₀) \ E_H).card = n := by
        have heq_s : (T.erase e₀) \ E_H = (T \ E_H).erase e₀ := by ext x; simp; tauto
        rw [heq_s, card_erase_of_mem he₀_diff]; omega
      rw [ih (T.erase e₀) hsub' ((erase_subset e₀ T).trans hTA) hcard', her_def]
  have hEH_def : (E.R.restrictEdges E_H).eulerDefect = E.R.eulerDefect :=
    (hprune (A \ E_H).card A hEH_sub_A Subset.rfl rfl).trans hA_def
  -- Step 7: Apply `eulerDefect_disjoint_add` to `E_H` (inside `S`) and `E_rem` (inside `V \ S`)!
  let E_rem : Finset G.edgeSet := univ.filter fun e => E.R.vert (e, false) ∉ S ∧ E.R.vert (e, true) ∉ S
  have hdisj_v : ∀ e₁ ∈ E_H, ∀ e₂ ∈ E_rem, ∀ b₁ b₂ : Bool, E.R.vert (e₁, b₁) ≠ E.R.vert (e₂, b₂) := by
    intro e₁ he1 e₂ he2 b₁ b₂ heq
    have h1 := (mem_filter.mp he1).2
    have h2 := (mem_filter.mp he2).2
    have hm1 : E.R.vert (e₁, b₁) ∈ S := by cases b₁; exact h1.1; exact h1.2
    have hm2 : E.R.vert (e₂, b₂) ∉ S := by cases b₂; exact h2.1; exact h2.2
    exact hm2 (heq ▸ hm1)
  have hadd := E.R.eulerDefect_disjoint_add E_H E_rem hdisj_v
  have hle_tot := E.R.eulerDefect_restrictEdges_le (E_H ∪ E_rem)
  have hnonneg := (E.R.restrictEdges E_rem).eulerDefect_nonneg
  have hrem_zero : (E.R.restrictEdges E_rem).eulerDefect ≤ 0 := by omega
  -- Restrict vertices to `V \ S` and reindex to `G.induce { v : V | v ∉ S }`!
  refine ⟨S, hS_geo, ?_⟩
  let Af : Finset V := univ.filter fun v => v ∉ S
  have hA_rem : ∀ d : { e : G.edgeSet // e ∈ E_rem } × Bool, (E.R.restrictEdges E_rem).vert d ∈ Af := by
    rintro ⟨⟨e, he⟩, b⟩
    have hm := (mem_filter.mp he).2
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    cases b; exact hm.1; exact hm.2
  let R₂ := restrictVerts (E.R.restrictEdges E_rem) Af hA_rem
  let eV : { v : V // v ∈ Af } ≃ { v : V | v ∉ S } :=
    { toFun := fun v => ⟨v.1, (mem_filter.mp v.2).2⟩
      invFun := fun v => ⟨v.1, mem_filter.mpr ⟨mem_univ _, v.2⟩⟩
      left_inv := fun ⟨_, _⟩ => rfl
      right_inv := fun ⟨_, _⟩ => rfl }
  let eE : { e : G.edgeSet // e ∈ E_rem } ≃ (G.induce { v : V | v ∉ S }).edgeSet :=
    { toFun := fun ⟨e, he⟩ =>
        let hm := (mem_filter.mp he).2
        ⟨s(⟨E.R.vert (e, false), hm.1⟩, ⟨E.R.vert (e, true), hm.2⟩), by
          change G.Adj (E.R.vert (e, false)) (E.R.vert (e, true))
          rw [← G.mem_edgeSet, E.endpoints_eq e]; exact e.2⟩
      invFun := fun ⟨p, hp⟩ =>
        ⟨⟨Sym2.map Subtype.val p, by
            induction p using Sym2.ind with | _ a b => exact hp⟩,
          by
            refine mem_filter.mpr ⟨mem_univ _, ?_⟩
            induction p using Sym2.ind with
            | _ a b =>
              rcases Sym2.eq_iff.mp (E.endpoints_eq ⟨s(a.1, b.1), hp⟩) with ⟨h1, h2⟩ | ⟨h1, h2⟩
              · exact ⟨h1 ▸ a.2, h2 ▸ b.2⟩
              · exact ⟨h1 ▸ b.2, h2 ▸ a.2⟩⟩
      left_inv := fun ⟨e, _⟩ => by
        apply Subtype.ext; apply Subtype.ext
        change Sym2.map Subtype.val s(⟨E.R.vert (e, false), _⟩, ⟨E.R.vert (e, true), _⟩) = e.1
        simpa using E.endpoints_eq e
      right_inv := fun ⟨p, hp⟩ => by
        apply Subtype.ext
        induction p using Sym2.ind with
        | _ a b =>
          change s(⟨E.R.vert (⟨s(a.1, b.1), hp⟩, false), _⟩, ⟨E.R.vert (⟨s(a.1, b.1), hp⟩, true), _⟩) = s(a, b)
          rw [Sym2.eq_iff]
          rcases Sym2.eq_iff.mp (E.endpoints_eq ⟨s(a.1, b.1), hp⟩) with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact Or.inl ⟨Subtype.ext h1, Subtype.ext h2⟩
          · exact Or.inr ⟨Subtype.ext h1, Subtype.ext h2⟩ }
  refine ⟨⟨castRibbon (R₂.reindex eV eE), fun ⟨p, hp⟩ => ?_⟩, ?_⟩
  · induction p using Sym2.ind with
    | _ a b =>
      change s(⟨E.R.vert (⟨s(a.1, b.1), hp⟩, false), _⟩, ⟨E.R.vert (⟨s(a.1, b.1), hp⟩, true), _⟩) = s(a, b)
      rw [Sym2.eq_iff]
      rcases Sym2.eq_iff.mp (E.endpoints_eq ⟨s(a.1, b.1), hp⟩) with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl ⟨Subtype.ext h1, Subtype.ext h2⟩
      · exact Or.inr ⟨Subtype.ext h1, Subtype.ext h2⟩
  · rw [eulerDefect_castRibbon, RibbonGraph.eulerDefect_reindex, eulerDefect_restrictVerts]
    exact hrem_zero

/-! ### Part 4: Section 9 (`sec:scope`) — Excluded `K₆`-Minor Graphs with Arbitrarily Large Budgets -/

/-- `N` disjoint copies of `K₅`. -/
def K5Disjoint (N : ℕ) : SimpleGraph (Fin N × Fin 5) where
  Adj u v := u.1 = v.1 ∧ u.2 ≠ v.2
  symm := ⟨fun _ _ ⟨h1, h2⟩ => ⟨h1.symm, h2.symm⟩⟩
  loopless := ⟨fun _ ⟨_, h⟩ => h rfl⟩

/-- `N` copies of `K₅` joined consecutively by single bridges `(i, 0) ~ (i+1, 1)`. -/
def K5Bridge (N : ℕ) : SimpleGraph (Fin N × Fin 5) where
  Adj u v :=
    (u.1 = v.1 ∧ u.2 ≠ v.2) ∨
    (u.1.1 + 1 = v.1.1 ∧ u.2 = 0 ∧ v.2 = 1) ∨
    (v.1.1 + 1 = u.1.1 ∧ v.2 = 0 ∧ u.2 = 1)
  symm := ⟨fun _ _ h => by
    rcases h with ⟨h1, h2⟩ | h | h
    · exact Or.inl ⟨h1.symm, h2.symm⟩
    · exact Or.inr (Or.inr h)
    · exact Or.inr (Or.inl h)⟩
  loopless := ⟨fun u h => by
    rcases h with ⟨_, h2⟩ | ⟨h1, _, _⟩ | ⟨h1, _, _⟩
    · exact h2 rfl
    · omega
    · omega⟩

theorem K5Disjoint_le_K5Bridge (N : ℕ) : K5Disjoint N ≤ K5Bridge N :=
  fun _ _ h => Or.inl h

theorem K5Bridge_connected {N : ℕ} (hN : 1 ≤ N) : (K5Bridge N).Connected := by
  have : Nonempty (Fin N × Fin 5) := ⟨(⟨0, by omega⟩, 0)⟩
  refine ⟨fun u v => ?_⟩
  have hwithin : ∀ (i : Fin N) (a b : Fin 5), (K5Bridge N).Reachable (i, a) (i, b) := fun i a b => by
    by_cases h : a = b
    · rw [h]
    · exact SimpleGraph.Adj.reachable (Or.inl ⟨rfl, h⟩)
  have hstep_copy : ∀ (k : ℕ) (hk : k < N), (K5Bridge N).Reachable (⟨0, by omega⟩, 0) (⟨k, hk⟩, 0) := by
    intro k
    induction k with
    | zero => intro _; exact SimpleGraph.Reachable.refl _
    | succ k ih =>
      intro hk
      have h1 := ih (by omega)
      have hbr : (K5Bridge N).Adj (⟨k, by omega⟩, 0) (⟨k + 1, hk⟩, 1) :=
        Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)
      exact h1.trans (hbr.reachable.trans (hwithin ⟨k + 1, hk⟩ 1 0))
  exact (hwithin u.1 u.2 0).trans ((hstep_copy u.1.1 u.1.2).symm.trans
    ((hstep_copy v.1.1 v.1.2).trans (hwithin v.1 0 v.2)))

/-- `N` disjoint copies of `K₅` require Euler genus at least `N`. -/
theorem K5Disjoint_eulerGenus_ge (N g : ℕ) (hg : HasEulerGenus (K5Disjoint N) g) : N ≤ g := by
  rcases hg with ⟨E, hE⟩
  let R : RibbonGraph (Fin N × Fin 5) (K5Disjoint N).edgeSet := castRibbon E.R
  let Ecopy (i : Fin N) : Finset (K5Disjoint N).edgeSet :=
    univ.filter fun e => (R.vert (e, false)).1 = i
  have hcopy_both : ∀ i : Fin N, ∀ e ∈ Ecopy i, ∀ b : Bool, (R.vert (e, b)).1 = i := by
    intro i e he b
    have h0 : (R.vert (e, false)).1 = i := (mem_filter.mp he).2
    cases b
    · exact h0
    · have hadj : (K5Disjoint N).Adj (R.vert (e, false)) (R.vert (e, true)) := by
        rw [← (K5Disjoint N).mem_edgeSet]
        have heq : s(R.vert (e, false), R.vert (e, true)) = e.1 := E.endpoints_eq e
        rw [heq]; exact e.2
      exact hadj.1.symm.trans h0
  have hcopy_ge1 : ∀ i : Fin N, 1 ≤ (R.restrictEdges (Ecopy i)).eulerDefect := by
    intro i
    -- Restrict vertices to copy `i` and obtain a `K₅` embedding!
    let Ai : Finset (Fin N × Fin 5) := univ.filter fun x => x.1 = i
    have hAi : ∀ d : { e : (K5Disjoint N).edgeSet // e ∈ Ecopy i } × Bool,
        (R.restrictEdges (Ecopy i)).vert d ∈ Ai := fun ⟨⟨e, he⟩, b⟩ =>
      mem_filter.mpr ⟨mem_univ _, hcopy_both i e he b⟩
    let Ri := restrictVerts (R.restrictEdges (Ecopy i)) Ai hAi
    have hcardV : Fintype.card { x : Fin N × Fin 5 // x ∈ Ai } = 5 := by
      rw [Fintype.card_coe]
      have hbi : Ai = univ.image (fun a : Fin 5 => (i, a)) := by
        ext ⟨j, a⟩; simp [Ai, eq_comm]
      rw [hbi, card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2), card_univ, Fintype.card_fin]
    have hcardE : Fintype.card { e : (K5Disjoint N).edgeSet // e ∈ Ecopy i } = 10 := by
      have hbi : (Ecopy i).card = ((univ : Finset (Sym2 (Fin 5))).filter fun p => ¬ p.IsDiag).card := by
        apply Finset.card_bij (fun e _ => Sym2.map Prod.snd e.1)
        · intro e he
          refine mem_filter.mpr ⟨mem_univ _, ?_⟩
          rcases e with ⟨p, hp⟩
          induction p using Sym2.ind with
          | _ u v => simpa [Sym2.mk_isDiag_iff] using hp.2
        · intro e₁ he1 e₂ he2 heq
          apply Subtype.ext
          rw [← E.endpoints_eq e₁, ← E.endpoints_eq e₂] at heq ⊢
          have h1f := hcopy_both i e₁ he1 false; have h1t := hcopy_both i e₁ he1 true
          have h2f := hcopy_both i e₂ he2 false; have h2t := hcopy_both i e₂ he2 true
          change s((R.vert (e₁, false)).2, (R.vert (e₁, true)).2) =
            s((R.vert (e₂, false)).2, (R.vert (e₂, true)).2) at heq
          rw [Sym2.eq_iff] at heq ⊢
          rcases heq with ⟨ha, hb⟩ | ⟨ha, hb⟩
          · exact Or.inl ⟨Prod.ext (h1f.trans h2f.symm) ha, Prod.ext (h1t.trans h2t.symm) hb⟩
          · exact Or.inr ⟨Prod.ext (h1f.trans h2t.symm) ha, Prod.ext (h1t.trans h2f.symm) hb⟩
        · intro q hq
          induction q using Sym2.ind with
          | _ a b =>
            have hab : a ≠ b := by simpa [Sym2.mk_isDiag_iff] using (mem_filter.mp hq).2
            let e : (K5Disjoint N).edgeSet := ⟨s((i, a), (i, b)), ⟨rfl, hab⟩⟩
            have he_in : e ∈ Ecopy i := by
              refine mem_filter.mpr ⟨mem_univ _, ?_⟩
              rcases Sym2.eq_iff.mp (E.endpoints_eq e) with ⟨h1, _⟩ | ⟨h1, _⟩
              · exact congrArg Prod.fst h1
              · exact congrArg Prod.fst h1
            exact ⟨e, he_in, by simp [e]⟩
      rw [Fintype.card_coe, hbi]; decide
    have hge := Ri.K5_eulerDefect_ge_one hcardV hcardE
      (fun e h => E.endpoints_ne e.1 (congrArg Subtype.val h))
      (fun e₁ e₂ h => Subtype.ext (E.edge_unique e₁.1 e₂.1 (by
        have h1 := congrArg (Finset.image Subtype.val) h
        simp only [Finset.image_insert, Finset.image_singleton] at h1
        ext x; simpa [Ri, restrictVerts, RibbonGraph.restrictEdges, R, castRibbon, mem_insert, mem_singleton] using Finset.ext_iff.mp h1 x)))
    rwa [eulerDefect_restrictVerts] at hge
  -- Sum over `i ∈ S : Finset (Fin N)` by induction using `eulerDefect_disjoint_add_eq`!
  have hsum_le : ∀ S : Finset (Fin N),
      ∑ i ∈ S, (R.restrictEdges (Ecopy i)).eulerDefect =
      (R.restrictEdges (S.biUnion Ecopy)).eulerDefect := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      simp only [sum_empty, biUnion_empty]
      have hEmp : IsEmpty { e : (K5Disjoint N).edgeSet // e ∈ (∅ : Finset _) } :=
        ⟨fun ⟨_, h⟩ => notMem_empty _ h⟩
      exact ((R.restrictEdges ∅).eulerDefect_empty hEmp).symm
    | @insert i₀ S hi₀ ih =>
      rw [sum_insert hi₀, ih, biUnion_insert]
      apply R.eulerDefect_disjoint_add_eq (Ecopy i₀) (S.biUnion Ecopy)
      intro e₁ he1 e₂ he2 b₁ b₂ heq
      rcases mem_biUnion.mp he2 with ⟨j, hjS, he2j⟩
      have h1 := hcopy_both i₀ e₁ he1 b₁
      have h2 := hcopy_both j e₂ he2j b₂
      have hij : i₀ = j := h1.symm.trans ((congrArg Prod.fst heq).trans h2)
      exact hi₀ (hij ▸ hjS)
  have hN_le : (N : ℤ) ≤ R.eulerDefect := by
    calc (N : ℤ) = ∑ _i : Fin N, (1 : ℤ) := by simp
      _ ≤ ∑ i : Fin N, (R.restrictEdges (Ecopy i)).eulerDefect := sum_le_sum fun i _ => hcopy_ge1 i
      _ = (R.restrictEdges (univ.biUnion Ecopy)).eulerDefect := hsum_le univ
      _ ≤ R.eulerDefect := R.eulerDefect_restrictEdges_le _
  rw [eulerDefect_castRibbon] at hN_le
  omega

/-- `N` disjoint copies of `K₅` require planarizing set of size at least `N`. -/
theorem K5Disjoint_planarizing_ge (N p : ℕ) (hp : HasPlanarizingSet (K5Disjoint N) p) : N ≤ p := by
  rcases hp with ⟨S, hSc, hSp⟩
  by_contra hlt
  push Not at hlt
  have hmiss : ∃ i : Fin N, ∀ a : Fin 5, (i, a) ∉ S := by
    by_contra hall; push Not at hall
    have hle : N ≤ S.card := by
      have h1 : (univ : Finset (Fin N)).card ≤ S.card := by
        apply Finset.card_le_card_of_injOn (fun i => (i, (hall i).choose))
        · intro i _; rw [Finset.mem_coe]; exact (hall i).choose_spec
        · intro i₁ _ i₂ _ h; exact (Prod.mk.inj h).1
      simpa using h1
    omega
  obtain ⟨i, hi⟩ := hmiss
  apply no_K5_minor_of_planar (hasEulerGenus_fintype_congr hSp)
  refine ⟨⟨fun a => ({⟨(i, a), hi a⟩} : Finset { v : Fin N × Fin 5 | v ∉ S }), fun a => singleton_nonempty _,
    fun a b h => disjoint_singleton.mpr fun he => h (Prod.mk.inj (congrArg Subtype.val he)).2,
    fun a => by
      have : Nonempty (({⟨(i, a), hi a⟩} : Finset { v : Fin N × Fin 5 | v ∉ S }) : Set { v : Fin N × Fin 5 | v ∉ S }) :=
        ⟨⟨⟨(i, a), hi a⟩, mem_singleton_self _⟩⟩
      exact SimpleGraph.Connected.mk fun x y => by
        have : x = y := Subtype.ext ((mem_singleton.mp x.2).trans (mem_singleton.mp y.2).symm)
        rw [this],
    fun a b hab => ⟨⟨(i, a), hi a⟩, mem_singleton_self _, ⟨(i, b), hi b⟩, mem_singleton_self _, ⟨rfl, hab⟩⟩⟩⟩

/-- `N` bridge-joined copies of `K₅` also require Euler genus `≥ N` and planarizing set `≥ N`. -/
theorem K5Bridge_eulerGenus_ge (N g : ℕ) (hg : HasEulerGenus (K5Bridge N) g) : N ≤ g :=
  K5Disjoint_eulerGenus_ge N g (hasEulerGenus_of_le (K5Disjoint_le_K5Bridge N) hg)

theorem K5Bridge_planarizing_ge (N p : ℕ) (hp : HasPlanarizingSet (K5Bridge N) p) : N ≤ p :=
  K5Disjoint_planarizing_ge N p (hasPlanarizingSet_of_le (K5Disjoint_le_K5Bridge N) hp)

/-- Both `K5Bridge N` and `K5Disjoint N` exclude `K₆` as a minor (Section 9). -/
theorem K5Bridge_no_K6_minor (N : ℕ) : ¬ IsMinor (⊤ : SimpleGraph (Fin 6)) (K5Bridge N) := by
  rintro ⟨M⟩
  by_cases hN0 : N = 0
  · subst hN0; obtain ⟨⟨i, _⟩, _⟩ := M.nonempty 0; exact i.elim0
  -- For any cut `i < N`, let `L(i) = { (j, a) | j ≤ i }` and `R(i) = { (j, a) | j > i }`.
  -- Every bridge edge crossing `(L(i), R(i))` is `((i, 0), (i+1, 1))`!
  let Lset (i : ℕ) : Finset (Fin N × Fin 5) := univ.filter fun x => x.1.1 ≤ i
  let Rset (i : ℕ) : Finset (Fin N × Fin 5) := univ.filter fun x => i < x.1.1
  have hcross_only : ∀ (i : ℕ) (x y : Fin N × Fin 5),
      x ∈ Lset i → y ∈ Rset i → (K5Bridge N).Adj x y →
      x.1.1 = i ∧ x.2 = 0 ∧ y.1.1 = i + 1 ∧ y.2 = 1 := by
    intro i x y hx hy hadj
    have hxi : x.1.1 ≤ i := (mem_filter.mp hx).2
    have hyi : i < y.1.1 := (mem_filter.mp hy).2
    rcases hadj with ⟨h1, _⟩ | ⟨h1, h2, h3⟩ | ⟨h1, _, _⟩
    · have : x.1.1 = y.1.1 := congrArg Fin.val h1; omega
    · exact ⟨by omega, h2, by omega, h3⟩
    · omega
  -- Key 3-branch-set lemma: for every `i`, it is IMPOSSIBLE that some `u` lies purely in `Lset i`
  -- AND some `v` lies purely in `Rset i`!
  have hcut_side : ∀ i : ℕ,
      (∀ u : Fin 6, (M.branch u ∩ Lset i).Nonempty) ∨
      (∀ u : Fin 6, (M.branch u ∩ Rset i).Nonempty) := by
    intro i
    by_contra hboth
    push Not at hboth
    obtain ⟨⟨u, hu⟩, ⟨v, hv⟩⟩ := hboth
    have huR : ∀ x ∈ M.branch u, x ∈ Rset i := fun x hx => by
      by_contra hxR
      have hxL : x ∈ Lset i := mem_filter.mpr ⟨mem_univ _, by
        have : ¬ i < x.1.1 := fun h => hxR (mem_filter.mpr ⟨mem_univ _, h⟩); omega⟩
      exact (Finset.not_nonempty_iff_eq_empty.mpr hu) ⟨x, mem_inter.mpr ⟨hx, hxL⟩⟩
    have hvL : ∀ x ∈ M.branch v, x ∈ Lset i := fun x hx => by
      by_contra hxL
      have hxR : x ∈ Rset i := mem_filter.mpr ⟨mem_univ _, by
        have : ¬ x.1.1 ≤ i := fun h => hxL (mem_filter.mpr ⟨mem_univ _, h⟩); omega⟩
      exact (Finset.not_nonempty_iff_eq_empty.mpr hv) ⟨x, mem_inter.mpr ⟨hx, hxR⟩⟩
    have huv : u ≠ v := by
      intro h; subst h
      obtain ⟨x, hx⟩ := M.nonempty u
      have h1 := (mem_filter.mp (huR x hx)).2
      have h2 := (mem_filter.mp (hvL x hx)).2
      omega
    -- Pick a 3rd vertex `w ∈ Fin 6` distinct from `u` and `v`!
    have hex_w : ∃ w : Fin 6, w ≠ u ∧ w ≠ v := by
      have hlt : ({u, v} : Finset (Fin 6)).card < (univ : Finset (Fin 6)).card := by
        rw [card_pair huv, card_univ, Fintype.card_fin]; omega
      obtain ⟨w, _, hw⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
      exact ⟨w, by simp only [mem_insert, mem_singleton, not_or] at hw; exact hw⟩
    obtain ⟨w, hwu, hwv⟩ := hex_w
    -- Check edges `(v, u)`, `(w, u)`, `(v, w)` across the single bridge!
    obtain ⟨x_vu, hxvu_v, y_vu, hyvu_u, hadj_vu⟩ := M.adj v u huv.symm
    have hbr_vu := hcross_only i x_vu y_vu (hvL x_vu hxvu_v) (huR y_vu hyvu_u) hadj_vu
    by_cases hw_inL : ∃ x ∈ M.branch w, x ∈ Lset i
    · by_cases hw_inR : ∃ y ∈ M.branch w, y ∈ Rset i
      · -- `w` crosses `(Lset i, Rset i)`, so by connectivity `w` contains an edge across the cut,
        -- hence owns the bridge endpoint `x_vu`, contradicting `Disjoint (M.branch v) (M.branch w)`!
        rcases hw_inL with ⟨a, ha, haL⟩
        rcases hw_inR with ⟨b, hb, hbR⟩
        obtain ⟨wl⟩ := (M.connected w).preconnected ⟨a, ha⟩ ⟨b, hb⟩
        have hcross_w : ∀ {p q : (M.branch w : Set _)},
            ((K5Bridge N).induce (M.branch w : Set _)).Walk p q →
            p.1 ∈ Lset i → q.1 ∈ Rset i →
            ∃ p' ∈ M.branch w, ∃ q' ∈ M.branch w, p' ∈ Lset i ∧ q' ∈ Rset i ∧ (K5Bridge N).Adj p' q' := by
          intro p q wl'
          induction wl' with
          | nil =>
            intro hpL hqR
            have := (mem_filter.mp hpL).2; have := (mem_filter.mp hqR).2; omega
          | @cons p q r hpq _ ih =>
            intro hpL hrR
            by_cases hqR : q.1 ∈ Rset i
            · exact ⟨p.1, p.2, q.1, q.2, hpL, hqR, hpq⟩
            · have hqL : q.1 ∈ Lset i := mem_filter.mpr ⟨mem_univ _, by
                have : ¬ i < q.1.1.1 := fun h => hqR (mem_filter.mpr ⟨mem_univ _, h⟩); omega⟩
              exact ih hqL hrR
        obtain ⟨p', hp', q', _, hp'L, hq'R, hpq'⟩ := hcross_w wl haL hbR
        have hbr_w := hcross_only i p' q' hp'L hq'R hpq'
        have hpx : p' = x_vu := Prod.ext (Fin.ext (hbr_w.1.trans hbr_vu.1.symm)) (hbr_w.2.1.trans hbr_vu.2.1.symm)
        exact disjoint_left.mp (M.disjoint v w hwv.symm) hxvu_v (hpx ▸ hp')
      · -- `w` lies purely in `Lset i`, so edge `(w, u)` forces `x_vu ∈ M.branch w`, contradiction!
        push Not at hw_inR
        have hwL : ∀ x ∈ M.branch w, x ∈ Lset i := fun x hx => mem_filter.mpr ⟨mem_univ _, by
          have : ¬ i < x.1.1 := fun h => hw_inR x hx (mem_filter.mpr ⟨mem_univ _, h⟩); omega⟩
        obtain ⟨x_wu, hxwu_w, y_wu, hywu_u, hadj_wu⟩ := M.adj w u hwu
        have hbr_wu := hcross_only i x_wu y_wu (hwL x_wu hxwu_w) (huR y_wu hywu_u) hadj_wu
        have hpx : x_wu = x_vu := Prod.ext (Fin.ext (hbr_wu.1.trans hbr_vu.1.symm)) (hbr_wu.2.1.trans hbr_vu.2.1.symm)
        exact disjoint_left.mp (M.disjoint v w hwv.symm) hxvu_v (hpx ▸ hxwu_w)
    · -- `w` lies purely in `Rset i`, so edge `(v, w)` forces `y_vu ∈ M.branch w`, contradiction!
      push Not at hw_inL
      have hwR : ∀ y ∈ M.branch w, y ∈ Rset i := fun y hy => mem_filter.mpr ⟨mem_univ _, by
        have : ¬ y.1.1 ≤ i := fun h => hw_inL y hy (mem_filter.mpr ⟨mem_univ _, h⟩); omega⟩
      obtain ⟨x_vw, hxvw_v, y_vw, hyvw_w, hadj_vw⟩ := M.adj v w hwv.symm
      have hbr_vw := hcross_only i x_vw y_vw (hvL x_vw hxvw_v) (hwR y_vw hyvw_w) hadj_vw
      have hpy : y_vw = y_vu := Prod.ext (Fin.ext (hbr_vw.2.2.1.trans hbr_vu.2.2.1.symm))
        (hbr_vw.2.2.2.trans hbr_vu.2.2.2.symm)
      exact disjoint_left.mp (M.disjoint u w hwu.symm) hyvu_u (hpy ▸ hyvw_w)
  -- Pick minimal `i₀ : ℕ` such that `∀ u : Fin 6, (M.branch u ∩ Lset i₀).Nonempty`!
  have hex_i : ∃ i : ℕ, ∀ u : Fin 6, (M.branch u ∩ Lset i).Nonempty := by
    refine ⟨N, fun u => ?_⟩
    obtain ⟨x, hx⟩ := M.nonempty u
    exact ⟨x, mem_inter.mpr ⟨hx, mem_filter.mpr ⟨mem_univ _, by omega⟩⟩⟩
  let i₀ := Nat.find hex_i
  have hi₀_spec : ∀ u : Fin 6, (M.branch u ∩ Lset i₀).Nonempty := Nat.find_spec hex_i
  have hi₀_lt : i₀ < N := by
    by_contra! hge
    have hN1 : ∀ u : Fin 6, (M.branch u ∩ Lset (N - 1)).Nonempty := fun u => by
      obtain ⟨x, hx⟩ := M.nonempty u
      exact ⟨x, mem_inter.mpr ⟨hx, mem_filter.mpr ⟨mem_univ _, by omega⟩⟩⟩
    have := Nat.find_min' hex_i hN1; omega
  -- Every branch set `M.branch u` must meet copy `i₀` (which has only 5 vertices — contradiction!)
  have hmeet_i0 : ∀ u : Fin 6, ∃ a : Fin 5, (⟨i₀, hi₀_lt⟩, a) ∈ M.branch u := by
    intro u
    by_cases h0 : i₀ = 0
    · obtain ⟨x, hx⟩ := hi₀_spec u
      rcases mem_inter.mp hx with ⟨hxu, hxL⟩
      have hx0 : x.1 = ⟨i₀, hi₀_lt⟩ := Fin.ext (by
        have hle := (mem_filter.mp hxL).2; dsimp only; omega)
      exact ⟨x.2, hx0 ▸ hxu⟩
    · have hprev_not : ¬ ∀ w : Fin 6, (M.branch w ∩ Lset (i₀ - 1)).Nonempty :=
        Nat.find_min hex_i (by omega)
      have hprev_R : ∀ w : Fin 6, (M.branch w ∩ Rset (i₀ - 1)).Nonempty :=
        (hcut_side (i₀ - 1)).resolve_left hprev_not
      obtain ⟨a, ha⟩ := hi₀_spec u
      obtain ⟨b, hb⟩ := hprev_R u
      rcases mem_inter.mp ha with ⟨hau, haL⟩
      rcases mem_inter.mp hb with ⟨hbu, hbR⟩
      obtain ⟨wl⟩ := (M.connected u).preconnected ⟨a, hau⟩ ⟨b, hbu⟩
      have hhit : ∀ {p q : (M.branch u : Set (Fin N × Fin 5))},
          ((K5Bridge N).induce (M.branch u : Set (Fin N × Fin 5))).Walk p q →
          p.1.1.1 ≤ i₀ → i₀ - 1 < q.1.1.1 →
          ∃ r ∈ M.branch u, r.1.1 = i₀ := by
        have hi0_pos : 1 ≤ i₀ := by omega
        intro p q wl'
        induction wl' with
        | @nil u₀ =>
          intro hp hq
          exact ⟨u₀.1, u₀.2, by omega⟩
        | @cons p q r hpq _ ih =>
          intro hp hr
          by_cases hpi : p.1.1.1 = i₀
          · exact ⟨p.1, p.2, hpi⟩
          · have hqi : q.1.1.1 ≤ i₀ := by
              change (K5Bridge N).Adj p.1 q.1 at hpq
              rcases hpq with ⟨h1, _⟩ | ⟨h1, _, _⟩ | ⟨h1, _, _⟩
              · have : p.1.1.1 = q.1.1.1 := congrArg Fin.val h1; omega
              · omega
              · omega
            exact ih hqi hr
      obtain ⟨x, hxu, hxi⟩ := hhit wl (mem_filter.mp haL).2 (mem_filter.mp hbR).2
      exact ⟨x.2, (Prod.ext (Fin.ext hxi) rfl : x = (⟨i₀, hi₀_lt⟩, x.2)) ▸ hxu⟩
  -- 6 disjoint nonempty subsets meeting a 5-element set: contradiction!
  have hle : (univ : Finset (Fin 6)).card ≤ (univ : Finset (Fin 5)).card := by
    apply Finset.card_le_card_of_injOn (fun u => (hmeet_i0 u).choose)
    · intro _ _; exact mem_univ _
    · intro u₁ _ u₂ _ heq
      by_contra hne
      have h2 := (hmeet_i0 u₂).choose_spec
      dsimp only at heq
      rw [← heq] at h2
      exact disjoint_left.mp (M.disjoint u₁ u₂ hne) (hmeet_i0 u₁).choose_spec h2
  simp at hle

theorem K5Disjoint_no_K6_minor (N : ℕ) : ¬ IsMinor (⊤ : SimpleGraph (Fin 6)) (K5Disjoint N) := by
  rintro ⟨M⟩
  apply K5Bridge_no_K6_minor N
  refine ⟨⟨M.branch, M.nonempty, M.disjoint, ?_, fun u₁ u₂ h => ?_⟩⟩
  · intro u
    have : Nonempty (M.branch u : Set (Fin N × Fin 5)) := (M.connected u).nonempty
    exact SimpleGraph.Connected.mk fun a b => by
      obtain ⟨w⟩ := (M.connected u).preconnected a b
      induction w with
      | nil => exact SimpleGraph.Reachable.refl _
      | @cons x y z hxy _ ih =>
        have hstep : ((K5Bridge N).induce (M.branch u : Set (Fin N × Fin 5))).Adj x y :=
          K5Disjoint_le_K5Bridge N hxy
        exact hstep.reachable.trans ih
  · obtain ⟨v₁, hv1, v₂, hv2, hadj⟩ := M.adj u₁ u₂ h
    exact ⟨v₁, hv1, v₂, hv2, K5Disjoint_le_K5Bridge N hadj⟩

end ZeroExt
