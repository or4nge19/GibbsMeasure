/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Basic
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Unique
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Unitary
public import Mathlib.Analysis.CStarAlgebra.Spectrum
public import Mathlib.Algebra.Star.UnitaryStarAlgAut
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.Analysis.CStarAlgebra.Exponential

/-!
# The continuous functional calculus under unitary conjugation; the logarithm of a unitary

In a C⋆-algebra `A`, conjugation `a ↦ u a u⋆` by a unitary `u` is a star-algebra automorphism
(`Unitary.conjStarAlgAut`), so it commutes with the continuous functional calculus:
`cfc f (u a u⋆) = u (cfc f a) u⋆` for every `f : ℂ → ℂ` and every `a` (`cfc_unitary_conj`). When
`f` is not continuous on the spectrum of `a`, or `a` is not normal, both sides are `0`: the
automorphism preserves the spectrum and normality.

The principal logarithm of a unitary, `cfc Complex.log u`, is skew-adjoint
(`cfc_log_mem_skewAdjoint`): on the unit circle, which contains the spectrum,
`log z = i arg z`, so `conj (log z) = -log z`.

The unitary exponential `x ↦ exp (i x)` of the self-adjoint elements commutes with unitary
conjugation (`selfAdjoint.expUnitary_eq_mul_mul_inv`).
-/

public section

namespace CStarAlgebra

variable {A : Type*} [CStarAlgebra A]

/-- **The continuous functional calculus commutes with unitary conjugation.** -/
theorem cfc_unitary_conj (f : ℂ → ℂ) (u : unitary A) (a : A) :
    cfc f ((u : A) * a * star (u : A)) = (u : A) * cfc f a * star (u : A) := by
  set φ := Unitary.conjStarAlgAut ℂ A u
  have hφ (x : A) : φ x = (u : A) * x * star (u : A) := Unitary.conjStarAlgAut_apply u x
  have hφc : Continuous φ := by
    simp_rw [funext hφ]
    fun_prop
  rw [← hφ, ← hφ]
  have hspec : spectrum ℂ (φ a) = spectrum ℂ a := AlgEquiv.spectrum_eq (φ : A ≃⋆ₐ[ℂ] A).toAlgEquiv a
  by_cases ha : IsStarNormal a
  · by_cases hf : ContinuousOn f (spectrum ℂ a)
    · exact (StarAlgHomClass.map_cfc φ f a hf hφc ha (ha.map φ)).symm
    · rw [cfc_apply_of_not_continuousOn _ hf, cfc_apply_of_not_continuousOn _ (hspec ▸ hf),
        map_zero]
  · have hφa : ¬ IsStarNormal (φ a) := fun h ↦ ha (by simpa using h.map φ.symm)
    rw [cfc_apply_of_not_predicate _ ha, cfc_apply_of_not_predicate _ hφa, map_zero]

/-- **The principal logarithm of a unitary is skew-adjoint.** -/
theorem cfc_log_mem_skewAdjoint {u : A} (hu : u ∈ unitary A) :
    cfc Complex.log u ∈ skewAdjoint A := by
  rw [skewAdjoint.mem_iff, ← cfc_star, ← cfc_neg]
  refine cfc_congr fun z hz ↦ ?_
  have hz₁ : ‖z‖ = 1 := by simpa using spectrum.subset_circle_of_unitary hu hz
  apply Complex.ext <;> simp [Complex.log_re, Complex.log_im, hz₁]

end CStarAlgebra

namespace selfAdjoint

variable {A : Type*} [CStarAlgebra A]

/-- **The unitary exponential commutes with unitary conjugation**: if `y = u x u⋆`, then
`exp (i y) = u exp (i x) u⁻¹`. -/
theorem expUnitary_eq_mul_mul_inv {x y : selfAdjoint A} (u : unitary A)
    (h : (y : A) = u * x * star (u : A)) : expUnitary y = u * expUnitary x * u⁻¹ := by
  let +nondep : NormedAlgebra ℚ A := .restrictScalars ℚ ℂ A
  ext
  simp only [expUnitary_coe, Submonoid.coe_mul, ← Unitary.star_eq_inv, Unitary.coe_star, h]
  rw [show Complex.I • ((u : A) * x * star (u : A)) =
      (u : A) * (Complex.I • (x : A)) * star (u : A) by rw [mul_smul_comm, smul_mul_assoc]]
  exact NormedSpace.exp_units_conj (Unitary.toUnits u) _

end selfAdjoint
