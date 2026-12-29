/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.CoverSpinorGenMap

/-!
# The covering generators of the first localization

QED3.tex 31a47c5, prop:rgcov-common-lifts (l.13070–13076: "The covering generators identify the
local Grassmann algebras, preserving degrees, bars and coefficient norms at fixed corresponding
connections and generator weights. At `k=0` use chamber `W` and omit the auxiliary `Ψ`"), at the
levels `k ≥ 1`, where the auxiliary unit generators `Ψ` are present: the generators of the first
localization are `FirstLeg N sc s B₁ = (B₁ × s) ⊕ ActivityLeg N sc s` (the unit labels `(b, β)`
of `Ψ` and the activity legs), and their covering generators are the unit labels over a finite
set `B_u` of covering unit sites together with the covering legs `CoverLeg B sc s` over a finite
set `B` of covering sites.

* `Extraction.CoverFirstLeg` (PROVISIONAL DEFINITION, a type abbreviation): `(B_u × s) ⊕
  CoverLeg B sc s`.
* `Extraction.coverFirstLegProj` (PROVISIONAL DEFINITION): the reduction of a covering unit label
  to the unit torus `(ℤ/N_u)³` and of a covering leg by `coverLegProj`;
  `Extraction.coverFirstLegProj_injective`: injective when both reductions are injective on
  `B_u` and `B`.
* `Extraction.coverFirstGenSign` (PROVISIONAL DEFINITION): the antiperiodic sign `σ_{N_u}(b)` of
  the unit site at a unit label, `coverGenSign` at a leg.
* `Extraction.coverFirstGenMap` (PROVISIONAL DEFINITION, a linear map of generators):
  `e_g ↦ σ(g) e_{λ g}` (`Extraction.coverFirstGenMap_single`,
  `Extraction.coverFirstGenMap_single_inl`).
* `Extraction.coverFirstGenMap_comp_extendByZero_lexMap_inr`: on the activity legs it is
  `coverGenMap`.

The sign of a unit label is the antiperiodic sign on the unit torus; for a unit `b = ⌊z / ℓ⌋` of
a fine site `z` it is the sign of `z` on the fine torus of side `ℓ N_u`
(`OddCover.latticeFermionSign_mul_eq_latticeCoarse`).

NOT HERE, said first: the substitution of the unit labels by the reconstruction rows on the
cover, the range of the finite activity in the image of these maps, the cover local terms of
`chamberFiniteActivity` and the comparison of the logarithms at the activity legs. Nothing here
is a claim about a mass gap.
-/

@[expose] public section

noncomputable section

open Finset ExteriorAlgebra LatticeGauge LatticeGauge.Abelian AffineSignedPerm

namespace AbelianGauge

namespace Extraction

open OddCover

/-- PROVISIONAL DEFINITION (a type abbreviation). **The covering generators of the first
localization over `B_u` and `B`** (QED3.tex 31a47c5 prop:rgcov-common-lifts l.13070–13076): the
covering unit labels `(b, β)`, `b ∈ B_u`, and the covering legs over `B`, in the order of
`FirstLeg`. -/
abbrev CoverFirstLeg (Bu B : Finset (Fin 3 → ℤ)) (sc : ℕ) (s : Type*) : Type _ :=
  (Bu × s) ⊕ CoverLeg B sc s

variable {Bu B : Finset (Fin 3 → ℤ)} {sc N Nu : ℕ} {s : Type*}

/-- PROVISIONAL DEFINITION. **The reduction of a covering generator of the first localization**:
a covering unit label `(b, β)` goes to `(pr_{N_u} b, β)` on the unit torus `(ℤ/N_u)³`, a covering
leg goes to its reduction `coverLegProj` (on a set `B` on which the reduction to `(ℤ/N)³` is
injective). -/
def coverFirstLegProj [NeZero N] (Nu : ℕ)
    (hB : Set.InjOn (latticeProj N) (B : Set (Fin 3 → ℤ))) :
    CoverFirstLeg Bu B sc s → FirstLeg N sc s (Fin 3 → ZMod Nu) :=
  Sum.map (Prod.map (fun b : Bu ↦ latticeProj Nu (b : Fin 3 → ℤ)) id) (coverLegProj hB)

/-- The reduction of the covering generators of the first localization is injective when the
reductions of the unit sites and of the sites are injective on `B_u` and on `B`. -/
theorem coverFirstLegProj_injective [NeZero N]
    (hBu : Set.InjOn (latticeProj Nu) (Bu : Set (Fin 3 → ℤ)))
    (hB : Set.InjOn (latticeProj N) (B : Set (Fin 3 → ℤ))) :
    Function.Injective (coverFirstLegProj (Bu := Bu) (sc := sc) (s := s) Nu hB) :=
  (Function.Injective.prodMap (fun b b' h ↦ Subtype.ext (hBu (mem_coe.2 b.2) (mem_coe.2 b'.2) h))
    Function.injective_id).sumMap (coverLegProj_injective hB)

/-- PROVISIONAL DEFINITION. **The sign of a covering generator of the first localization**: the
antiperiodic sign `σ_{N_u}(b)` of the unit site at a unit label `(b, β)`, and `coverGenSign` (the
sign of the first site on the torus of side `N`) at a leg. -/
def coverFirstGenSign (N Nu : ℕ) (g : CoverFirstLeg Bu B sc s ×ₗ Fin 2) : ℂ :=
  Sum.elim (fun a ↦ latticeFermionSign Nu ((a.1 : Bu) : Fin 3 → ℤ))
    (fun ξ ↦ coverGenSign N (toLex (ξ, (ofLex g).2))) (ofLex g).1

/-- PROVISIONAL DEFINITION (a linear map of generators). **The identification of the covering
generators of the first localization with the torus generators** (QED3.tex 31a47c5
prop:rgcov-common-lifts l.13070–13076; the form of `coverGenMap` with the unit labels of `Ψ`):
`e_g ↦ σ(g) e_{λ g}`, `λ = coverFirstLegProj` with the bar kept, `σ = coverFirstGenSign`. Without
the injectivity of the reductions the extension by zero keeps one chosen preimage of a torus
generator, and no statement is made there. -/
def coverFirstGenMap [NeZero N] (Nu : ℕ)
    (hB : Set.InjOn (latticeProj N) (B : Set (Fin 3 → ℤ))) :
    (CoverFirstLeg Bu B sc s ×ₗ Fin 2 → ℂ) →ₗ[ℂ]
      (FirstLeg N sc s (Fin 3 → ZMod Nu) ×ₗ Fin 2 → ℂ) :=
  Function.ExtendByZero.linearMap ℂ ℂ (lexMap (coverFirstLegProj Nu hB)) ∘ₗ
    LinearMap.mulLeft ℂ (coverFirstGenSign N Nu)

/-- REVIEWED DEFINITION (RV246; a linear map of generators). **The signed cover map on the unit
modes over `B_u`** (QED3.tex 31a47c5 prop:rgcov-common-lifts l.13070–13076; the unit-site twin of
`coverSpinorGenMap`, for the mode factor `((ℤ/N_u)³ × s) ×ₗ Fin 2` of `chamberFiniteActivity`):
on a set `B_u` on which the reduction to `(ℤ/N_u)³` is injective, the generator of the mode
`(b, β)` with bar `c` goes to the antiperiodic sign `σ_{N_u}(b)` times the generator of
`(pr_{N_u} b, β)` with the same bar (`coverUnitGenMap_single`). Without the injectivity the
extension by zero keeps one chosen preimage of a torus generator, and no statement is made
there. -/
def coverUnitGenMap (Bu : Finset (Fin 3 → ℤ)) (s : Type*) (Nu : ℕ) :
    ((Bu × s) ×ₗ Fin 2 → ℂ) →ₗ[ℂ] (((Fin 3 → ZMod Nu) × s) ×ₗ Fin 2 → ℂ) :=
  Function.ExtendByZero.linearMap ℂ ℂ
      (lexMap (Prod.map (fun b : Bu ↦ latticeProj Nu (b : Fin 3 → ℤ)) (id : s → s))) ∘ₗ
    LinearMap.mulLeft ℂ fun g : (Bu × s) ×ₗ Fin 2 ↦
      latticeFermionSign Nu (((ofLex g).1.1 : Bu) : Fin 3 → ℤ)

/-- **The covering generator map of the first localization on a generator**: `e_g ↦ σ(g) e_{λ g}`
on sets `B_u`, `B` on which the reductions are injective. -/
theorem coverFirstGenMap_single [NeZero N] [DecidableEq (CoverFirstLeg Bu B sc s ×ₗ Fin 2)]
    [DecidableEq (FirstLeg N sc s (Fin 3 → ZMod Nu) ×ₗ Fin 2)]
    (hBu : Set.InjOn (latticeProj Nu) (Bu : Set (Fin 3 → ℤ)))
    (hB : Set.InjOn (latticeProj N) (B : Set (Fin 3 → ℤ)))
    (g : CoverFirstLeg Bu B sc s ×ₗ Fin 2) :
    coverFirstGenMap Nu hB (Pi.single g 1) =
      coverFirstGenSign N Nu g • Pi.single (lexMap (coverFirstLegProj Nu hB) g) 1 :=
  extendByZero_comp_mulLeft_single (lexMap_injective (coverFirstLegProj_injective hBu hB)) _ g

/-- **The covering generator map at a unit label**: the generator of the covering unit label
`(b, β)` with bar `c` goes to `σ_{N_u}(b)` times the generator of `(pr_{N_u} b, β)` with bar
`c`. -/
theorem coverFirstGenMap_single_inl [NeZero N]
    [DecidableEq (CoverFirstLeg Bu B sc s ×ₗ Fin 2)]
    [DecidableEq (FirstLeg N sc s (Fin 3 → ZMod Nu) ×ₗ Fin 2)]
    (hBu : Set.InjOn (latticeProj Nu) (Bu : Set (Fin 3 → ℤ)))
    (hB : Set.InjOn (latticeProj N) (B : Set (Fin 3 → ℤ))) (b : Bu) (β : s) (c : Fin 2) :
    coverFirstGenMap Nu hB
        (Pi.single (toLex (Sum.inl (b, β), c) : CoverFirstLeg Bu B sc s ×ₗ Fin 2) 1) =
      latticeFermionSign Nu (b : Fin 3 → ℤ) •
        Pi.single (toLex (Sum.inl (latticeProj Nu (b : Fin 3 → ℤ), β), c) :
          FirstLeg N sc s (Fin 3 → ZMod Nu) ×ₗ Fin 2) 1 :=
  coverFirstGenMap_single hBu hB _

/-- **On the activity legs the covering generator map of the first localization is
`coverGenMap`** (QED3.tex 31a47c5 prop:rgcov-common-lifts l.13070–13076): on sets `B_u`, `B` on
which the reductions are injective, `coverFirstGenMap` after the inclusion of the covering legs
is the inclusion of the activity legs after `coverGenMap` (`coverFirstGenMap_single`,
`coverGenMap_single`, `extendByZero_single`). -/
theorem coverFirstGenMap_comp_extendByZero_lexMap_inr [NeZero N] [Finite s]
    (hBu : Set.InjOn (latticeProj Nu) (Bu : Set (Fin 3 → ℤ)))
    (hB : Set.InjOn (latticeProj N) (B : Set (Fin 3 → ℤ))) :
    coverFirstGenMap (Bu := Bu) (sc := sc) (s := s) Nu hB ∘ₗ Function.ExtendByZero.linearMap ℂ ℂ
        (lexMap (Sum.inr : CoverLeg B sc s → CoverFirstLeg Bu B sc s)) =
      Function.ExtendByZero.linearMap ℂ ℂ
          (lexMap (Sum.inr : ActivityLeg N sc s → FirstLeg N sc s (Fin 3 → ZMod Nu))) ∘ₗ
        coverGenMap hB := by
  classical
  have : Fintype s := Fintype.ofFinite s
  have : Fintype (CoverLeg B sc s ×ₗ Fin 2) :=
    inferInstanceAs (Fintype (CoverLeg B sc s × Fin 2))
  refine LinearMap.pi_ext' fun g ↦ LinearMap.ext_ring ?_
  simp only [LinearMap.comp_apply, LinearMap.single_apply]
  rw [extendByZero_single (lexMap_injective Sum.inr_injective), coverFirstGenMap_single hBu hB,
    coverGenMap_single hB, map_smul, extendByZero_single (lexMap_injective Sum.inr_injective)]
  rfl

/-- The reduction of the covering unit modes is injective when the reduction of the unit sites
is injective on `B_u`. -/
theorem injective_prodMap_latticeProj_unit
    (hBu : Set.InjOn (latticeProj Nu) (Bu : Set (Fin 3 → ℤ))) :
    Function.Injective (Prod.map (fun b : Bu ↦ latticeProj Nu (b : Fin 3 → ℤ)) (id : s → s)) :=
  Function.Injective.prodMap (f := fun b : Bu ↦ latticeProj Nu (b : Fin 3 → ℤ))
    (fun b b' h ↦ Subtype.ext (hBu (mem_coe.2 b.2) (mem_coe.2 b'.2) h)) Function.injective_id

/-- **The signed cover map on the unit modes on a generator**: `e_g ↦ σ_{N_u}(b) e_{pr g}` on a
set `B_u` on which the reduction is injective. -/
theorem coverUnitGenMap_single [DecidableEq ((Bu × s) ×ₗ Fin 2)]
    [DecidableEq (((Fin 3 → ZMod Nu) × s) ×ₗ Fin 2)]
    (hBu : Set.InjOn (latticeProj Nu) (Bu : Set (Fin 3 → ℤ))) (g : (Bu × s) ×ₗ Fin 2) :
    coverUnitGenMap Bu s Nu (Pi.single g 1) =
      latticeFermionSign Nu (((ofLex g).1.1 : Bu) : Fin 3 → ℤ) •
        Pi.single (lexMap (Prod.map (fun b : Bu ↦ latticeProj Nu (b : Fin 3 → ℤ)) (id : s → s))
          g) 1 :=
  extendByZero_comp_mulLeft_single (lexMap_injective (injective_prodMap_latticeProj_unit hBu)) _ g

/-- **The signed cover map on the unit modes preserves the pairings of ordered products** (QED3.tex
31a47c5, proof of thm:rgcov-step-comparison l.13277–13279; the hypothesis `hi` of
`val_fluctuationLogarithm_image_eq_map_of_localTerms` on the mode factor at the levels `k ≥ 1`):
on a set `B_u` on which the reduction to `(ℤ/N_u)³` is injective, for mode weights `ν` of the
cover and `ν'` of the torus with `ν' (pr t) = ν t`, the normalized Gaussian pairing of the images
of two generators is the pairing of the generators. -/
theorem diagonalGaussianMoment_coverUnitGenMap_pair [NeZero Nu] [Fintype s]
    [LinearOrder (Bu × s)] [LinearOrder ((Fin 3 → ZMod Nu) × s)]
    (hBu : Set.InjOn (latticeProj Nu) (Bu : Set (Fin 3 → ℤ))) (ν : Bu × s → ℂˣ)
    (ν' : (Fin 3 → ZMod Nu) × s → ℂˣ)
    (hν : ∀ t, ν' (Prod.map (fun b : Bu ↦ latticeProj Nu (b : Fin 3 → ℤ)) (id : s → s) t) = ν t)
    (u v : (Bu × s) ×ₗ Fin 2 → ℂ) :
    diagonalGaussianMoment ν'
        (ι ℂ (coverUnitGenMap Bu s Nu u) * ι ℂ (coverUnitGenMap Bu s Nu v)) =
      diagonalGaussianMoment ν (ι ℂ u * ι ℂ v) := by
  unfold coverUnitGenMap
  exact diagonalGaussianMoment_extendByZero_comp_mulLeft_pair
    (injective_prodMap_latticeProj_unit hBu) ν ν' hν
    (c := fun g : (Bu × s) ×ₗ Fin 2 ↦ latticeFermionSign Nu (((ofLex g).1.1 : Bu) : Fin 3 → ℤ))
    (fun t ↦ latticeFermionSign_mul_self Nu ((t.1 : Bu) : Fin 3 → ℤ)) u v

/-- **On the unit labels the covering generator map of the first localization is
`coverUnitGenMap`** (QED3.tex 31a47c5 prop:rgcov-common-lifts l.13070–13076; the `inl` twin of
`coverFirstGenMap_comp_extendByZero_lexMap_inr`): on sets `B_u`, `B` on which the reductions are
injective, `coverFirstGenMap` after the inclusion of the covering unit labels is the inclusion of
the unit labels after `coverUnitGenMap`. -/
theorem coverFirstGenMap_comp_extendByZero_lexMap_inl [NeZero N] [Finite s]
    (hBu : Set.InjOn (latticeProj Nu) (Bu : Set (Fin 3 → ℤ)))
    (hB : Set.InjOn (latticeProj N) (B : Set (Fin 3 → ℤ))) :
    coverFirstGenMap (Bu := Bu) (sc := sc) (s := s) Nu hB ∘ₗ Function.ExtendByZero.linearMap ℂ ℂ
        (lexMap (Sum.inl : Bu × s → CoverFirstLeg Bu B sc s)) =
      Function.ExtendByZero.linearMap ℂ ℂ
          (lexMap (Sum.inl : (Fin 3 → ZMod Nu) × s → FirstLeg N sc s (Fin 3 → ZMod Nu))) ∘ₗ
        coverUnitGenMap Bu s Nu := by
  classical
  have : Fintype s := Fintype.ofFinite s
  have : Fintype ((Bu × s) ×ₗ Fin 2) := inferInstanceAs (Fintype ((Bu × s) × Fin 2))
  refine LinearMap.pi_ext' fun g ↦ LinearMap.ext_ring ?_
  simp only [LinearMap.comp_apply, LinearMap.single_apply]
  rw [extendByZero_single (lexMap_injective Sum.inl_injective), coverFirstGenMap_single hBu hB,
    coverUnitGenMap_single hBu, map_smul,
    extendByZero_single (lexMap_injective Sum.inl_injective)]
  rfl

/-- **The sign of a covering generator of the first localization squares to one**
(`latticeFermionSign_mul_self` on the unit labels and on the legs). -/
theorem coverFirstGenSign_mul_self (N Nu : ℕ) (g : CoverFirstLeg Bu B sc s ×ₗ Fin 2) :
    coverFirstGenSign N Nu g * coverFirstGenSign N Nu g = 1 := by
  obtain ⟨⟨a | ξ, c⟩, rfl⟩ := toLex.surjective g
  · simp only [coverFirstGenSign, ofLex_toLex, Sum.elim_inl]
    exact latticeFermionSign_mul_self Nu _
  · simp only [coverFirstGenSign, ofLex_toLex, Sum.elim_inr]
    rcases ξ with a | q
    · simp only [coverGenSign, ofLex_toLex, Sum.elim_inl]
      exact latticeFermionSign_mul_self N _
    · simp only [coverGenSign, ofLex_toLex, Sum.elim_inr]
      exact latticeFermionSign_mul_self N _

/-- **The signs of the covering generators of the first localization have norm one** (the sign
hypothesis `hc` of `val_fluctuationLogarithm_connectedPolymers_eq_map_cover`). -/
theorem norm_coverFirstGenSign (N Nu : ℕ) (g : CoverFirstLeg Bu B sc s ×ₗ Fin 2) :
    ‖coverFirstGenSign N Nu g‖ = 1 := by
  have h := congrArg norm (coverFirstGenSign_mul_self N Nu g)
  rw [norm_mul, norm_one] at h
  rcases mul_self_eq_one_iff.1 h with h1 | h1
  · exact h1
  · linarith [norm_nonneg (coverFirstGenSign N Nu g)]

end Extraction

end AbelianGauge
