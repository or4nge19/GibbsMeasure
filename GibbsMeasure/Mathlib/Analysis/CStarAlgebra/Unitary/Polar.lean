/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.ExpLog.Basic
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Basic

/-!
# The polar decomposition of an invertible element of a C⋆-algebra

`IsUnit.exists_mem_unitary_eq_mul_exp`: an invertible `g` of a unital C⋆-algebra is `u exp h`
with `u` unitary and `h` self-adjoint: `h = log (g⋆ g) / 2` (`g⋆ g` is strictly positive, so its
logarithm is defined, `CFC.exp_log`) and `u = g exp (-h)`, `u⋆ u = exp (-h) g⋆ g exp (-h) = 1`.

Searched: Mathlib at the pin (`Analysis/CStarAlgebra`, `Analysis/SpecialFunctions/
ContinuousFunctionalCalculus`): the strict positivity of `g⋆ g`
(`CStarAlgebra.isStrictlyPositive_iff_eq_star_mul_self`) and `exp ∘ log` are there; the
decomposition is not. `ContinuousLinearMap.polar` (`Analysis/InnerProductSpace/Polar.lean`) is the
partial isometry of a Hilbert-space operator, not this unitary.
-/

@[expose] public section

open NormedSpace

variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

/-- **The polar decomposition of an invertible element**: `g = u exp h`, `u` unitary, `h`
self-adjoint (`h = log (g⋆ g) / 2`). -/
theorem IsUnit.exists_mem_unitary_eq_mul_exp {g : A} (hg : IsUnit g) :
    ∃ u ∈ unitary A, ∃ h : A, IsSelfAdjoint h ∧ g = u * exp h := by
  let +nondep : NormedAlgebra ℚ A := .restrictScalars ℚ ℂ A
  have ha : IsStrictlyPositive (star g * g) :=
    CStarAlgebra.isStrictlyPositive_iff_eq_star_mul_self.2 ⟨g, hg, rfl⟩
  set h : A := (2⁻¹ : ℝ) • CFC.log (star g * g) with hdef
  have hh : IsSelfAdjoint h := (IsSelfAdjoint.all _).smul IsSelfAdjoint.log
  have hexp : exp h * exp h = star g * g := by
    rw [← exp_add_of_commute (Commute.refl h), ← two_smul ℝ h, hdef, smul_smul,
      mul_inv_cancel₀ two_ne_zero, one_smul, CFC.exp_log (star g * g) ha]
  have hinv : exp (-h) * exp h = 1 := by
    rw [← exp_add_of_commute (Commute.neg_left (Commute.refl h)), neg_add_cancel, exp_zero]
  have hinv' : exp h * exp (-h) = 1 := by
    rw [← exp_add_of_commute (Commute.neg_right (Commute.refl h)), add_neg_cancel, exp_zero]
  have hstar : star (exp (-h)) = exp (-h) := by
    rw [star_exp, star_neg, hh.star_eq]
  set u := g * exp (-h) with hudef
  have h1 : star u * u = 1 := by
    rw [hudef, star_mul, hstar]
    calc exp (-h) * star g * (g * exp (-h)) = exp (-h) * (star g * g) * exp (-h) := by
          simp only [mul_assoc]
      _ = (exp (-h) * exp h) * (exp h * exp (-h)) := by rw [← hexp]; simp only [mul_assoc]
      _ = 1 := by rw [hinv, hinv', one_mul]
  obtain ⟨v, hv⟩ : IsUnit u := hg.mul (isUnit_exp _)
  have hs : star u = ↑v⁻¹ := by
    calc star u = star u * (↑v * ↑v⁻¹) := by rw [Units.mul_inv, mul_one]
      _ = (star u * ↑v) * ↑v⁻¹ := (mul_assoc _ _ _).symm
      _ = ↑v⁻¹ := by rw [hv, h1, one_mul]
  refine ⟨u, Unitary.mem_iff.2 ⟨h1, ?_⟩, h, hh, ?_⟩
  · rw [hs, ← hv, Units.mul_inv]
  · rw [hudef, mul_assoc, hinv, mul_one]
