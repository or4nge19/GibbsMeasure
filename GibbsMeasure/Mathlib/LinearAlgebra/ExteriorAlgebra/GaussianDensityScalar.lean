/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.LinearAlgebra.ExteriorAlgebra.BlockDensity

/-!
# A scalar summand of the interaction of a Gaussian density

The weighted even Grassmann algebra is a commutative Banach algebra, so a scalar summand `a` of
the even interaction of a Gaussian density factors out of its exponential and moves into its
constant: `(det D₀)⁻¹ e^c exp (-⟨Ψ̄, A Ψ⟩ + (a + V)) = (det D₀)⁻¹ e^{c + a} exp (-⟨Ψ̄, A Ψ⟩ + V)`.

* `ExteriorAlgebra.WeightedEven.gaussianDensity_algebraMap_add`
-/

@[expose] public section

noncomputable section

namespace ExteriorAlgebra

namespace WeightedEven

variable {κ : Type*} [Fintype κ] [LinearOrder κ] [DecidableEq κ] (w : κ ×ₗ Fin 2 → ℝ)
  [Fact (∀ q, 0 < w q)]

/-- **A scalar summand of the interaction moves into the constant of the Gaussian density**:
`gaussianDensity D₀ A c (a + V) = gaussianDensity D₀ A (c + a) V` for a scalar `a`. -/
theorem gaussianDensity_algebraMap_add (D₀ A : Matrix κ κ ℂ) (c a : ℂ)
    (V : WeightedEven (Pi.basisFun ℂ (κ ×ₗ Fin 2)) w) :
    gaussianDensity w D₀ A c (algebraMap ℂ _ a + V) = gaussianDensity w D₀ A (c + a) V := by
  simp only [gaussianDensity]
  have h : NormedSpace.exp (algebraMap ℂ (WeightedEven (Pi.basisFun ℂ (κ ×ₗ Fin 2)) w) a +
      (gaussianFormEven w A + V)) =
      NormedSpace.exp (algebraMap ℂ (WeightedEven (Pi.basisFun ℂ (κ ×ₗ Fin 2)) w) a) *
        NormedSpace.exp (gaussianFormEven w A + V) := by
    let _ : NormedAlgebra ℚ (WeightedEven (Pi.basisFun ℂ (κ ×ₗ Fin 2)) w) :=
      NormedAlgebra.restrictScalars ℚ ℂ _
    exact NormedSpace.exp_add
  rw [add_left_comm, h, ← NormedSpace.algebraMap_exp_comm, ← Algebra.smul_def, smul_smul]
  congr 1
  rw [Complex.exp_add, Complex.exp_eq_exp_ℂ]
  ring

end WeightedEven

end ExteriorAlgebra
