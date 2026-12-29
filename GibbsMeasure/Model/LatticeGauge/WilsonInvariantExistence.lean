/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LinkShift
public import GibbsMeasure.Specification.InvariantExistenceGroup
public import GibbsMeasure.Potential.Existence
public import GibbsMeasure.Mathlib.Analysis.CStarAlgebra.Matrix.Unitary

/-!
# Translation-invariant Wilson Gibbs measures at every coupling

On the links of a countable abelian lattice `X` with unit steps `e : ι → X`, over a standard
Borel gauge group `G` with any probability prior `μ`, the Wilson specification of a continuous
unitary representation `ρ` has, at **every** real coupling `β`, a Gibbs measure invariant under all
lattice translations (`exists_mem_GP_wilsonPotential_forall_measurePreserving_translation`).
This is Georgii's Theorem (4.23)(a) (`Potential.GP_gibbsSpecification_nonempty` and the
compactness `Potential.isCompact_setOf_mem_GP_gibbsSpecification`: the Wilson potential is
absolutely summable, its specification quasilocal) with Corollary (5.16) for the abelian group of
the translations (`exists_mem_GP_and_forall_measurePreserving_of_isCompact`): the translations
compose (`cubicalTransformation_mul`), preserve the prior link by link
(`measurePreserving_translation_spin`) and the potential (`map_translation_plaquettePotential`),
hence the specification (Georgii (5.9)(b), `Potential.isInvariant_gibbsSpecification`). No
smallness of `β` is used; at strong coupling every Gibbs measure is invariant
(`measurePreserving_translation_of_mem_GP_wilsonPotential`).

* `actionShift_eq_cubicalTransformation`: the shift `θ_a` of the translation action on the bonds
  (`MeasureTheory.GibbsMeasure.actionShift`) is the carrier's translation
  `cubicalTransformation e (Equiv.addRight a) 1 1`: one translation object.
* `periodicWilsonGibbsStates_nonempty`: on `ℤᵈ`, for `SU(n)`, every probability prior and every
  real `β`, a periodic Gibbs state exists — one invariant under all of `ℤᵈ` (YM3_I, `YM3/YM3_I.tex`
  L362–368, upstream `5d883a6`: "Such states exist at every `K` and `β > 0`").

The standard Borel structure of `SU(n)` (a closed subset of `Mₙ(ℂ)`) is built in the proof from
`MeasurableSet.standardBorel` (the instance is not declared at
`Mathlib/Topology/Algebra/Star/SpecialUnitary.lean`).
-/

@[expose] public section

noncomputable section

open MeasureTheory MeasureTheory.GibbsMeasure Potential Matrix

namespace LatticeGauge

/-- **One translation object.** The shift `θ_a` of the translation action of the sites on the
bonds is the carrier's translation of gauge fields, the cubical bijection `x ↦ x + a` with trivial
directions and signs. -/
theorem actionShift_eq_cubicalTransformation {X ι G : Type*} [AddCommGroup X] [LinearOrder ι]
    [Group G] [MeasurableSpace G] [MeasurableInv G] (e : ι → X) (a : X) :
    (actionShift G a : Transformation (LatticeLink X ι) G) =
      cubicalTransformation e (Equiv.addRight a) 1 1 := by
  refine Transformation.ext (Equiv.ext fun l ↦ ?_) (funext fun l ↦ ?_)
  · change (⟨a + l.site, l.dir⟩ : LatticeLink X ι) = edgeLink e (l.site + a) l.dir 1
    simp [edgeLink, add_comm]
  · simp [actionShift, cubicalTransformation]

section Existence

variable {X ι G 𝕜 n : Type*} [AddCommGroup X] [DecidableEq X] [Countable X] [LinearOrder ι]
  [Finite ι] [Group G] [MeasurableSpace G] [TopologicalSpace G] [OpensMeasurableSpace G]
  [MeasurableMul₂ G] [MeasurableInv G] [RCLike 𝕜] [Fintype n] [DecidableEq n]

/-- **Translation-invariant Wilson Gibbs measures exist at every coupling** (Georgii, Theorem
(4.23)(a) with Corollary (5.16)): over a standard Borel gauge group `G`, for every continuous
unitary representation `ρ`, probability prior `μ` and real `β`, the Wilson specification on the
links of a countable abelian lattice `X` has a Gibbs measure preserved by every translation
`x ↦ x + a`. -/
theorem exists_mem_GP_wilsonPotential_forall_measurePreserving_translation
    [StandardBorelSpace G] (e : ι → X) (ρ : G →ₜ* unitaryGroup n 𝕜) (μ : Measure G)
    [IsProbabilityMeasure μ] (β : ℝ) :
    ∃ ν ∈ GP (gibbsSpecificationOfAbsolutelySummable (Φ := wilsonPotential e ρ) μ β),
      ∀ a : X, MeasurePreserving (cubicalTransformation (G := G) e (Equiv.addRight a) 1 1).toFun
        ν ν := by
  refine exists_mem_GP_and_forall_measurePreserving_of_isCompact
    (Φ := fun a : X ↦ cubicalTransformation (G := G) e (Equiv.addRight a) 1 1)
    (fun a b ↦ ?_) (fun a ↦ ?_) (isCompact_setOf_mem_GP_gibbsSpecification μ β)
    (GP_gibbsSpecification_nonempty μ β)
  · have hφ : ∀ x i, Equiv.addRight a (x + e i) =
        Equiv.addRight a x + ((1 : ι → ℤˣ) i : ℤ) • e ((1 : Equiv.Perm ι) i) := fun x i ↦ by
      simp [add_right_comm]
    rw [cubicalTransformation_mul hφ]
    congr 1
    exact Equiv.ext fun x ↦ by simp [add_comm a b, add_assoc]
  · exact isInvariant_gibbsSpecification _ _ μ β (measurePreserving_translation_spin e a μ)
      (map_translation_plaquettePotential e (wilsonEnergy ρ) a)

end Existence

/-- **Periodic Gibbs states of the `SU(n)` Wilson action exist at every coupling** (YM3_I,
`YM3/YM3_I.tex` L362–368, upstream `5d883a6`: "On the infinite lattice `a_Kℤ³`, a periodic Gibbs
state is a probability law invariant under a finite-index subgroup of lattice translations whose
conditional law on each finite set of bonds has density proportional to the Wilson factor …
Such states exist at every `K` and `β > 0`"; here for every dimension `d`, every `n`, every
probability prior `μ` and every real `β`): there is a Wilson Gibbs state on the bonds of `ℤᵈ`
invariant under every translation `linkShift v` (the subgroup `ℤᵈ` itself). -/
theorem periodicWilsonGibbsStates_nonempty (d : ℕ) {n : ℕ}
    (μ : Measure (Matrix.specialUnitaryGroup (Fin n) ℂ)) [IsProbabilityMeasure μ] (β : ℝ) :
    (periodicWilsonGibbsStates d μ β).Nonempty := by
  have : StandardBorelSpace (Matrix (Fin n) (Fin n) ℂ) :=
    inferInstanceAs (StandardBorelSpace (Fin n → Fin n → ℂ))
  have : StandardBorelSpace (Matrix.specialUnitaryGroup (Fin n) ℂ) :=
    isCompact_specialUnitaryGroup.isClosed.measurableSet.standardBorel
  obtain ⟨ν, hν, hinv⟩ := exists_mem_GP_wilsonPotential_forall_measurePreserving_translation
    (fun i : Fin d ↦ Pi.single i (1 : ℤ)) (specialUnitaryRep n) μ (β / n)
  refine ⟨ν, hν, ⊤, inferInstance, fun v _ ↦ ?_⟩
  rw [← actionShift_neg_toFun_eq_linkShift, actionShift_eq_cubicalTransformation
    (fun i : Fin d ↦ Pi.single i (1 : ℤ))]
  exact (hinv (-v)).map_eq

end LatticeGauge
