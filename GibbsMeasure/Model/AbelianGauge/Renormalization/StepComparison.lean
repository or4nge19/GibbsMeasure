/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.CoverLift
public import GibbsMeasure.Model.AbelianGauge.Renormalization.Extraction
public import GibbsMeasure.Mathlib.Analysis.InnerProductSpace.TreeLength.TorusLift
public import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# The comparison of one renormalization step on two tori

[CV1, Theorem B] (`thm:rgcov-step-comparison`): on two odd tori, activities that agree on flat
polymers have the same extracted mass and vacuum, the same box vacuum shift, and outgoing
activities that agree again. This file proves the parts that are statements about W103's
extraction (`Renormalization/Extraction.lean`), M20's polymers and reblocking
(`Renormalization/PolymerGeometry.lean`, `EuclideanSpace.torusCoarse`), and the common lifts
(`TreeLength/TorusLift.lean`, `Renormalization/CoverLift.lean`).

## Main results

* `Extraction.vacuumCounterterm_eq_of_equiv_tori`, `Extraction.massCounterterm_eq_of_equiv_tori`:
  the counterterms `ε_v(□) = -∑_{X ∋ □ small} a₀(X)`, `M(□) = -∑ a₂(X)` of two tori are equal when a
  bijection of the small polymers through the two cubes preserves the local coefficients;
  `Extraction.vacuumCoeff_eq_of` (constant coefficient and volume) and
  `Extraction.polymerVolume_eq_mul_card` (`Vol(X) = ν K #X` for `K` sites per cube).
* `Extraction.smallPolymersEquiv`: for `2(L + 1) < N₁, N₂`, the small polymers
  (`Extraction.smallPolymers`: wall-connected, tree length `≤ L`) through the cubes over a
  covering cube `q` correspond on the two tori through their lifts (`torusCoveringEquiv`).
* `Extraction.vacuumCounterterm_eq_of_agree`, `Extraction.massCounterterm_eq_of_agree` (**[CV1,
  eq:rgcov-counterterms]**, `m(𝓔₁) = m(𝓔₂)`, `ε_v(𝓔₁) = ε_v(𝓔₂)`): if the local coefficients of
  the reductions of every small covering polymer through `q` agree, the counterterms of the cubes
  over `q` agree. The scalar recursions `m' = L(m + m(E))`, `ε' = L³(ε + ε_v(E) + δε⁰)` with a
  common incoming pair therefore agree.
* `OddCover.sum_torusReblockingSet_eq_of_agree` (**[CV1, eq:rgcov-reblocked-comparison]**): the
  outgoing activity at a flat block set is a sum over the reblocking index set
  `{X : X̄ᴸ = pr_i Ỹ}`; summands agreeing on every covering polymer with blocks `Ỹ` give equal sums
  (the index sets correspond through `torusReblockingEquiv`). The same applies to the external
  scalar recursion [CV1, eq:rgnl-external-scalar-map].
* `boxVacuumShift` (**[CV1, eq:rgcov-box-vacuum]**): `δε⁰ = -(2 - 2L⁻³) log ((2π)^{-1/2}
  ∫_{-p}^{p} e^{-z²/2} dz)`, a function of `L` and `p₀,k` only;
  `boxVacuumShift_eq_log_gaussianReal`: it is `-(2 - 2L⁻³) log Pr(|g| ≤ p)`, `g` a standard
  Gaussian (`ProbabilityTheory.gaussianReal 0 1`); `boxVacuumShift_nonneg`.

The termwise agreement of the three entries of the outgoing activity — `(R𝓔)^{nat}` (extraction
and adjustment), `δE^{det}` ([CV1, eq:rgcov-determinant-agreement]) and `E^#` ([CV1,
eq:rgcov-logarithm-agreement]) — and the identification of the restricted photon law's vacuum
contribution with `boxVacuumShift` are statements about the chamber determinants, the
nonlinear-step correction and the photon box law, which are not in the carrier. The smallness
hypotheses `|m| ≤ w^m`, `‖𝓔_i‖ ≤ w^E` of [CV1, Theorem B] (omitted in the master theorem) are
the domain of that correction; the statements proved here hold without them.

## References

* [CV1] *Cover agreement and common tuning* (`QED3/Submanuscripts/Cover agreement and common
  tuning (CV1)/CVM1.tex`), Theorem B (lines 1523–1542), §5.4 (lines 1934–1950), the proof of
  Theorem B (lines 2298–2389), eq:rgcov-box-vacuum (lines 1919–1932).

## Searches

`Renormalization/Extraction.lean` has `vacuumCounterterm_eq_of_equiv`, `massCounterterm_eq_of_equiv`
for one torus (an equivalence of `Finset C`); `OddCover.renormalizationStep_agree_of_agree` takes
the extraction agreements as hypotheses. No comparison across two tori, no small-polymer
correspondence and no box vacuum shift in the carrier (searched `counterterm`, `boxVacuum`,
`gaussianReal`, `reblock` in `Model/AbelianGauge/`). The codex-cvm1 draft (uncommitted) defined
`boxVacuumShift` without the Gaussian identity and restated `renormalizationStep_agree_of_agree`
with unused bounds.
-/

@[expose] public section

open Finset

namespace AbelianGauge.Extraction

/-! ### The counterterms on two tori -/

section TwoTori

variable {G₁ G₂ C₁ C₂ V₁ V₂ s : Type*} [Finite G₁] [LinearOrder G₁] [Finite G₂] [LinearOrder G₂]
  [DecidableEq C₁] [DecidableEq C₂] [Fintype V₁] [Fintype V₂] [Fintype s]
  {cube₁ : V₁ → C₁} {cube₂ : V₂ → C₂}

/-- **The vacuum counterterms of two tori agree** when a bijection of the small polymers through
the two cubes preserves the local vacuum coefficients. -/
theorem vacuumCounterterm_eq_of_equiv_tori {𝒮₁ : Finset (Finset C₁)} {𝒮₂ : Finset (Finset C₂)}
    {ν : ℝ} {E₁ : Finset C₁ → ExteriorAlgebra ℂ (G₁ → ℂ)}
    {E₂ : Finset C₂ → ExteriorAlgebra ℂ (G₂ → ℂ)} {q₁ : C₁} {q₂ : C₂}
    (e : {X // X ∈ 𝒮₁ ∧ q₁ ∈ X} ≃ {X // X ∈ 𝒮₂ ∧ q₂ ∈ X})
    (hcoeff : ∀ X, vacuumCoeff cube₂ ν E₂ (e X).1 = vacuumCoeff cube₁ ν E₁ X.1) :
    vacuumCounterterm cube₁ 𝒮₁ ν E₁ q₁ = vacuumCounterterm cube₂ 𝒮₂ ν E₂ q₂ := by
  rw [vacuumCounterterm, vacuumCounterterm, neg_inj]
  refine Finset.sum_bij (fun X hX ↦ (e ⟨X, by simpa using hX⟩).1)
    (fun X hX ↦ by simpa using (e _).2)
    (fun X₁ h₁ X₂ h₂ h ↦ congrArg Subtype.val (e.injective (Subtype.ext h)))
    (fun Y hY ↦ ⟨(e.symm ⟨Y, by simpa using hY⟩).1, by simpa using (e.symm _).2,
      by simp only [Subtype.coe_eta, Equiv.apply_symm_apply]⟩)
    (fun X hX ↦ (hcoeff ⟨X, by simpa using hX⟩).symm)

variable {ψ₁ ψb₁ : V₁ × s → G₁} {ψ₂ ψb₂ : V₂ × s → G₂}

omit [Fintype s] in
/-- **The mass counterterms of two tori agree** when a bijection of the small polymers through
the two cubes preserves the local mass matrices. -/
theorem massCounterterm_eq_of_equiv_tori {𝒮₁ : Finset (Finset C₁)} {𝒮₂ : Finset (Finset C₂)}
    {ν : ℝ} {σ₁ : Finset C₁ → V₁ → ℂ} {σ₂ : Finset C₂ → V₂ → ℂ}
    {E₁ : Finset C₁ → ExteriorAlgebra ℂ (G₁ → ℂ)}
    {E₂ : Finset C₂ → ExteriorAlgebra ℂ (G₂ → ℂ)} {q₁ : C₁} {q₂ : C₂}
    (e : {X // X ∈ 𝒮₁ ∧ q₁ ∈ X} ≃ {X // X ∈ 𝒮₂ ∧ q₂ ∈ X})
    (hcoeff : ∀ X, massCoeff cube₂ ψ₂ ψb₂ ν σ₂ E₂ (e X).1 = massCoeff cube₁ ψ₁ ψb₁ ν σ₁ E₁ X.1) :
    massCounterterm cube₁ ψ₁ ψb₁ 𝒮₁ ν σ₁ E₁ q₁ = massCounterterm cube₂ ψ₂ ψb₂ 𝒮₂ ν σ₂ E₂ q₂ := by
  rw [massCounterterm, massCounterterm, neg_inj]
  refine Finset.sum_bij (fun X hX ↦ (e ⟨X, by simpa using hX⟩).1)
    (fun X hX ↦ by simpa using (e _).2)
    (fun X₁ h₁ X₂ h₂ h ↦ congrArg Subtype.val (e.injective (Subtype.ext h)))
    (fun Y hY ↦ ⟨(e.symm ⟨Y, by simpa using hY⟩).1, by simpa using (e.symm _).2,
      by simp only [Subtype.coe_eta, Equiv.apply_symm_apply]⟩)
    (fun X hX ↦ (hcoeff ⟨X, by simpa using hX⟩).symm)

omit [Finite G₁] [LinearOrder G₁] [Finite G₂] [LinearOrder G₂] [Fintype V₂] in
/-- **The volume of a polymer** when every cube carries `K` sites: `Vol(X) = ν K #X`. -/
theorem polymerVolume_eq_mul_card {K : ℕ} (hK : ∀ q, #{v | cube₁ v = q} = K) (ν : ℝ)
    (X : Finset C₁) : polymerVolume cube₁ ν X = ν * K * X.card := by
  rw [polymerVolume, sitesOver, card_eq_sum_card_fiberwise (f := cube₁)
    (s := univ.filter fun v ↦ cube₁ v ∈ X) (t := X) (fun v hv ↦ (mem_filter.1 hv).2)]
  have : ∀ q ∈ X, #{v ∈ univ.filter (fun v ↦ cube₁ v ∈ X) | cube₁ v = q} = K := fun q hq ↦ by
    rw [← hK q, filter_filter]
    congr 1
    ext v
    simp only [mem_filter, mem_univ, true_and]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨h ▸ hq, h⟩⟩
  rw [sum_congr rfl this, sum_const, smul_eq_mul]
  push_cast
  ring

/-- The local vacuum coefficients of two polymers agree when their constant coefficients and
volumes do. -/
theorem vacuumCoeff_eq_of {ν : ℝ} {E₁ : Finset C₁ → ExteriorAlgebra ℂ (G₁ → ℂ)}
    {E₂ : Finset C₂ → ExteriorAlgebra ℂ (G₂ → ℂ)} {X₁ : Finset C₁}
    {X₂ : Finset C₂} (hconst : constCoeff (E₂ X₂) = constCoeff (E₁ X₁))
    (hvol : polymerVolume cube₂ ν X₂ = polymerVolume cube₁ ν X₁) :
    vacuumCoeff cube₂ ν E₂ X₂ = vacuumCoeff cube₁ ν E₁ X₁ := by
  rw [vacuumCoeff, vacuumCoeff, hconst, hvol]

end TwoTori

/-! ### Small polymers on two tori -/

section SmallPolymers

open EuclideanSpace SimpleGraph
open scoped ENNReal

open Classical in
/-- The small polymers of the torus `(ℤ/N)³`: wall-connected, with tree length at most `L`. -/
noncomputable def smallPolymers (N : ℕ) [NeZero N] (L : ℝ≥0∞) : Finset (Finset (Fin 3 → ZMod N)) :=
  univ.filter fun X ↦ ((cubeWallGraph (Fin 3) (ZMod N)).induce
    (X : Set (Fin 3 → ZMod N))).Connected ∧ torusTreeLength N X ≤ L

theorem mem_smallPolymers {N : ℕ} [NeZero N] {L : ℝ≥0∞} {X : Finset (Fin 3 → ZMod N)} :
    X ∈ smallPolymers N L ↔ ((cubeWallGraph (Fin 3) (ZMod N)).induce
      (X : Set (Fin 3 → ZMod N))).Connected ∧ torusTreeLength N X ≤ L := by
  simp [smallPolymers]

variable {L : ℝ≥0∞} {N₁ N₂ : ℕ} [NeZero N₁] [NeZero N₂]

/-- The small polymers through a cube, as the subtype of `torusCoveringEquiv`. -/
def smallPolymersSubtypeEquiv (N : ℕ) [NeZero N] (q : Fin 3 → ℤ) :
    {X // X ∈ smallPolymers N L ∧ (fun i ↦ (q i : ZMod N)) ∈ X} ≃
      {X : Finset (Fin 3 → ZMod N) // (fun i ↦ (q i : ZMod N)) ∈ X ∧
        ((cubeWallGraph (Fin 3) (ZMod N)).induce (X : Set (Fin 3 → ZMod N))).Connected ∧
        torusTreeLength N X ≤ L} :=
  Equiv.subtypeEquivRight fun X ↦ by rw [mem_smallPolymers]; tauto

/-- **The small polymers through a cube on two large tori** ([CV1, §5.3]: "fixing a covering cube
identifies all small polymers containing its image on either torus"): the lift through the
covering cube `q` and the reduction. -/
noncomputable def smallPolymersEquiv (h₁ : 2 * (L + 1) < N₁) (h₂ : 2 * (L + 1) < N₂)
    (q : Fin 3 → ℤ) :
    {X // X ∈ smallPolymers N₁ L ∧ (fun i ↦ (q i : ZMod N₁)) ∈ X} ≃
      {X // X ∈ smallPolymers N₂ L ∧ (fun i ↦ (q i : ZMod N₂)) ∈ X} :=
  ((smallPolymersSubtypeEquiv N₁ q).trans ((torusCoveringEquiv h₁ q).symm.trans
    (torusCoveringEquiv h₂ q))).trans (smallPolymersSubtypeEquiv N₂ q).symm

/-- The image of `X` under `smallPolymersEquiv` is the reduction of the lift of `X`. -/
theorem smallPolymersEquiv_apply (h₁ : 2 * (L + 1) < N₁) (h₂ : 2 * (L + 1) < N₂)
    (q : Fin 3 → ℤ) (X) :
    (smallPolymersEquiv h₁ h₂ q X).1 =
      ((torusCoveringEquiv h₁ q).symm (smallPolymersSubtypeEquiv N₁ q X)).1.image
        fun n i ↦ (n i : ZMod N₂) :=
  rfl

theorem smallPolymersSubtypeEquiv_lift (h₁ : 2 * (L + 1) < N₁) (q : Fin 3 → ℤ) (X) :
    ((torusCoveringEquiv h₁ q).symm (smallPolymersSubtypeEquiv N₁ q X)).1.image
      (fun n i ↦ (n i : ZMod N₁)) = X.1 :=
  image_coe_torusCoveringEquiv_symm_apply h₁ q _

/-- **The vacuum counterterms of two large tori agree** ([CV1, eq:rgcov-counterterms]): if the
local vacuum coefficients of the reductions of every small covering polymer through `q` agree
(agreement of the activities on flat polymers), the vacuum counterterms of the cubes over `q`
are equal. -/
theorem vacuumCounterterm_eq_of_agree {G₁ G₂ V₁ V₂ : Type*} [Finite G₁] [LinearOrder G₁]
    [Finite G₂] [LinearOrder G₂] [Fintype V₁] [Fintype V₂] {cube₁ : V₁ → Fin 3 → ZMod N₁}
    {cube₂ : V₂ → Fin 3 → ZMod N₂} (h₁ : 2 * (L + 1) < N₁) (h₂ : 2 * (L + 1) < N₂)
    (q : Fin 3 → ℤ) {ν : ℝ} {E₁ : Finset (Fin 3 → ZMod N₁) → ExteriorAlgebra ℂ (G₁ → ℂ)}
    {E₂ : Finset (Fin 3 → ZMod N₂) → ExteriorAlgebra ℂ (G₂ → ℂ)}
    (hagree : ∀ Z : {Z : Finset (Fin 3 → ℤ) // q ∈ Z ∧
        ((cubeWallGraph (Fin 3) ℤ).induce (Z : Set (Fin 3 → ℤ))).Connected ∧
        treeLength (⋃ n ∈ Z, unitCube n) (unitCube '' Z) ≤ L},
      vacuumCoeff cube₂ ν E₂ (Z.1.image fun n i ↦ (n i : ZMod N₂)) =
        vacuumCoeff cube₁ ν E₁ (Z.1.image fun n i ↦ (n i : ZMod N₁))) :
    vacuumCounterterm cube₁ (smallPolymers N₁ L) ν E₁ (fun i ↦ (q i : ZMod N₁)) =
      vacuumCounterterm cube₂ (smallPolymers N₂ L) ν E₂ (fun i ↦ (q i : ZMod N₂)) := by
  refine vacuumCounterterm_eq_of_equiv_tori (smallPolymersEquiv h₁ h₂ q) fun X ↦ ?_
  rw [smallPolymersEquiv_apply]
  have := hagree ((torusCoveringEquiv h₁ q).symm (smallPolymersSubtypeEquiv N₁ q X))
  rwa [smallPolymersSubtypeEquiv_lift] at this

/-- **The mass counterterms of two large tori agree** ([CV1, eq:rgcov-counterterms]). -/
theorem massCounterterm_eq_of_agree {G₁ G₂ V₁ V₂ s : Type*} [Finite G₁] [LinearOrder G₁]
    [Finite G₂] [LinearOrder G₂] [Fintype V₁] [Fintype V₂] {cube₁ : V₁ → Fin 3 → ZMod N₁}
    {cube₂ : V₂ → Fin 3 → ZMod N₂} {ψ₁ ψb₁ : V₁ × s → G₁} {ψ₂ ψb₂ : V₂ × s → G₂}
    (h₁ : 2 * (L + 1) < N₁) (h₂ : 2 * (L + 1) < N₂) (q : Fin 3 → ℤ) {ν : ℝ}
    {σ₁ : Finset (Fin 3 → ZMod N₁) → V₁ → ℂ} {σ₂ : Finset (Fin 3 → ZMod N₂) → V₂ → ℂ}
    {E₁ : Finset (Fin 3 → ZMod N₁) → ExteriorAlgebra ℂ (G₁ → ℂ)}
    {E₂ : Finset (Fin 3 → ZMod N₂) → ExteriorAlgebra ℂ (G₂ → ℂ)}
    (hagree : ∀ Z : {Z : Finset (Fin 3 → ℤ) // q ∈ Z ∧
        ((cubeWallGraph (Fin 3) ℤ).induce (Z : Set (Fin 3 → ℤ))).Connected ∧
        treeLength (⋃ n ∈ Z, unitCube n) (unitCube '' Z) ≤ L},
      massCoeff cube₂ ψ₂ ψb₂ ν σ₂ E₂ (Z.1.image fun n i ↦ (n i : ZMod N₂)) =
        massCoeff cube₁ ψ₁ ψb₁ ν σ₁ E₁ (Z.1.image fun n i ↦ (n i : ZMod N₁))) :
    massCounterterm cube₁ ψ₁ ψb₁ (smallPolymers N₁ L) ν σ₁ E₁ (fun i ↦ (q i : ZMod N₁)) =
      massCounterterm cube₂ ψ₂ ψb₂ (smallPolymers N₂ L) ν σ₂ E₂ (fun i ↦ (q i : ZMod N₂)) := by
  refine massCounterterm_eq_of_equiv_tori (smallPolymersEquiv h₁ h₂ q) fun X ↦ ?_
  rw [smallPolymersEquiv_apply]
  have := hagree ((torusCoveringEquiv h₁ q).symm (smallPolymersSubtypeEquiv N₁ q X))
  rwa [smallPolymersSubtypeEquiv_lift] at this

end SmallPolymers

end AbelianGauge.Extraction

namespace AbelianGauge

/-! ### The outgoing activity: reblocking sums on two tori -/

namespace OddCover

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {L N₁ N₂ : ℕ} [NeZero L] [NeZero N₁]
  [NeZero N₂] {Yc : Finset (ι → ℤ)}

open Classical in
/-- **The outgoing activities agree** ([CV1, eq:rgcov-reblocked-comparison], the reblocking step
of the proof of Theorem B): the outgoing activity at a flat block set is the sum over the
reblocking index set `{X : X̄ᴸ = pr_i Yc}` of the scaled incoming terms. If the summands of the two
tori agree on the reductions of every covering polymer with blocks `Yc` (agreement of
`(R𝓔)^{nat}`, `δE^{det}` and `E^#` under the common lift), the two sums agree. -/
theorem sum_torusReblockingSet_eq_of_agree {A : Type*} [AddCommMonoid A]
    (h₁ : ∀ y ∈ Yc, ∀ y' ∈ Yc, ∀ μ, |y μ - y' μ| + 2 ≤ N₁)
    (h₂ : ∀ y ∈ Yc, ∀ y' ∈ Yc, ∀ μ, |y μ - y' μ| + 2 ≤ N₂)
    (F₁ : Finset (ι → ZMod (L * N₁)) → A) (F₂ : Finset (ι → ZMod (L * N₂)) → A)
    (hF : ∀ X : coverReblockingSet L Yc,
      F₁ (X.1.image (latticeProj (L * N₁))) = F₂ (X.1.image (latticeProj (L * N₂)))) :
    ∑ X : torusReblockingSet L N₁ Yc, F₁ X.1 = ∑ X : torusReblockingSet L N₂ Yc, F₂ X.1 := by
  refine Fintype.sum_equiv (torusReblockingEquiv h₁ h₂) _ _ fun X ↦ ?_
  obtain ⟨Z, rfl⟩ := (reblockingEquiv h₁).surjective X
  rw [torusReblockingEquiv_apply, reblockingEquiv_apply, reblockingEquiv_apply]
  exact hF Z

end OddCover

/-! ### The box vacuum shift -/

/-- **The box vacuum shift** ([CV1, eq:rgcov-box-vacuum]):
`δε⁰ = -(2 - 2L⁻³) log ((2π)^{-1/2} ∫_{-p}^{p} e^{-z²/2} dz)`, the vacuum contribution of the
restricted photon law, a normalized Gaussian on `[-p₀,k, p₀,k]` in each coordinate. It depends on
`L` and `p` only, not on the side of the torus. -/
noncomputable def boxVacuumShift (L p : ℝ) : ℝ :=
  -(2 - 2 * (L ^ 3)⁻¹) * Real.log ((√(2 * Real.pi))⁻¹ * ∫ z in -p..p, Real.exp (-z ^ 2 / 2))

/-- The box vacuum shift is `-(2 - 2L⁻³) log Pr(|g| ≤ p)` for a standard Gaussian `g`. -/
theorem boxVacuumShift_eq_log_gaussianReal (L : ℝ) {p : ℝ} (hp : 0 ≤ p) :
    boxVacuumShift L p = -(2 - 2 * (L ^ 3)⁻¹) *
      Real.log ((ProbabilityTheory.gaussianReal 0 1).real (Set.Icc (-p) p)) := by
  rw [boxVacuumShift, MeasureTheory.measureReal_def,
    ProbabilityTheory.gaussianReal_apply_eq_integral 0 one_ne_zero,
    ENNReal.toReal_ofReal (MeasureTheory.setIntegral_nonneg measurableSet_Icc fun z _ ↦
      ProbabilityTheory.gaussianPDFReal_nonneg 0 1 z), MeasureTheory.integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by linarith)]
  congr 2
  rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun z _ ↦ ?_
  simp [ProbabilityTheory.gaussianPDFReal]

/-- The box vacuum shift is nonnegative for `L ≥ 1`. -/
theorem boxVacuumShift_nonneg {L : ℝ} (hL : 1 ≤ L) {p : ℝ} (hp : 0 ≤ p) :
    0 ≤ boxVacuumShift L p := by
  rw [boxVacuumShift_eq_log_gaussianReal L hp]
  have hdV : 0 ≤ 2 - 2 * (L ^ 3)⁻¹ := by
    have : (L ^ 3)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hL)
    linarith
  have hlog : Real.log ((ProbabilityTheory.gaussianReal 0 1).real (Set.Icc (-p) p)) ≤ 0 :=
    Real.log_nonpos MeasureTheory.measureReal_nonneg MeasureTheory.measureReal_le_one
  nlinarith

end AbelianGauge
