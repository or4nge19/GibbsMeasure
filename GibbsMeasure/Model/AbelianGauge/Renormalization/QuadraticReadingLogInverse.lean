/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.QuadraticReadingLog
public import GibbsMeasure.Mathlib.LinearAlgebra.ExteriorAlgebra.WeightedEvenExpLog

/-!
# The logarithm of the reading is a logarithm

The reading number is minus the component of degree `(1, 1)` of
`log (𝓕_k(Ω_k; Ψ) / 𝓕_k(Ω_k; 0))` (QED3_supplement.tex l.4990–4994). In `QuadraticReadingLog` the
logarithm is the logarithmic series `NormedSpace.seriesLog` at the normalised element, a finite
sum. Here that series is shown to be a logarithm: its exponential is the normalised element, for
every element of the even Grassmann algebra with a nonzero scalar part and with no condition on
its norm. This file owns:

* `AbelianGauge.Extraction.exp_seriesLog_inv_constCoeff_smul`: `exp (log (x / x_∅)) = x / x_∅`;
* `AbelianGauge.Extraction.exists_eq_smul_exp_and_quadraticReading_eq`: every even `x` with
  `x_∅ ≠ 0` is `x_∅ exp ℓ` for an even `ℓ` (the logarithmic series at `x / x_∅`) such that the
  reading of `x` at every `v` is minus the component of degree `(1, 1)` of `ℓ` at `(v̄, v)`;
* `AbelianGauge.Extraction.pairCoeff_val_one_add_gaussianFormEven`: the coefficient of `ψ̄_i ψ_j`
  of the element `1 - ψ̄ D ψ` is `-D i j` (the element at which the host identity is exhibited,
  `ExteriorAlgebra.WeightedEven.exp_seriesLog_one_add_gaussianFormEven`).

## References

* QED3_supplement.tex: Proposition 6.3 (b), proof, Step 2 (l.4985–4994).
-/

@[expose] public section

noncomputable section

open Matrix Finset Module ExteriorAlgebra

namespace AbelianGauge.Extraction

section Reading

variable {κ : Type*} [Fintype κ] [LinearOrder κ]

/-- **The logarithmic series at the normalised element is a logarithm** (QED3_supplement.tex
l.4990–4994, `log (𝓕_k(Ω_k; Ψ) / 𝓕_k(Ω_k; 0))`): for every element `x` of the even Grassmann
algebra with a nonzero scalar part `x_∅`, `exp (log (x / x_∅)) = x / x_∅`, the logarithm being
the logarithmic series `NormedSpace.seriesLog`. No norm condition. -/
theorem exp_seriesLog_inv_constCoeff_smul (w : κ ×ₗ Fin 2 → ℝ) [Fact (∀ q, 0 < w q)]
    {x : WeightedEven (Pi.basisFun ℂ (κ ×ₗ Fin 2)) w}
    (hx : constCoeff (WeightedEven.val _ w x) ≠ 0) :
    NormedSpace.exp (NormedSpace.seriesLog ℂ ((constCoeff (WeightedEven.val _ w x))⁻¹ • x)) =
      (constCoeff (WeightedEven.val _ w x))⁻¹ • x := by
  have ha : algebraMapInv
      (WeightedEven.val _ w ((constCoeff (WeightedEven.val _ w x))⁻¹ • x)) = 1 := by
    rw [map_smul, map_smul, smul_eq_mul,
      ← repr_empty_eq_algebraMapInv (Pi.basisFun ℂ (κ ×ₗ Fin 2)), ← constCoeff_apply,
      inv_mul_cancel₀ hx]
  exact WeightedEven.exp_seriesLog_of_algebraMapInv_eq_one _ w ha

/-- **Every even element with a nonzero scalar part is a scalar times an exponential, and its
reading is read from the exponent** (QED3_supplement.tex l.4990–4994): for every element `x` of
the even Grassmann algebra with `x_∅ ≠ 0` there is an even `ℓ` - the logarithmic series at
`x / x_∅` - with `x = x_∅ exp ℓ`, such that the reading of `x` at every vector `v` is minus the
component of degree `(1, 1)` of `ℓ` at `(v̄, v)`. -/
theorem exists_eq_smul_exp_and_quadraticReading_eq (w : κ ×ₗ Fin 2 → ℝ) [Fact (∀ q, 0 < w q)]
    {x : WeightedEven (Pi.basisFun ℂ (κ ×ₗ Fin 2)) w}
    (hx : constCoeff (WeightedEven.val _ w x) ≠ 0) :
    ∃ ℓ : WeightedEven (Pi.basisFun ℂ (κ ×ₗ Fin 2)) w,
      x = constCoeff (WeightedEven.val _ w x) • NormedSpace.exp ℓ ∧
      ∀ v : κ → ℂ, quadraticReading v (WeightedEven.val _ w x) =
        -(bilinearCoeff (star v) v (WeightedEven.val _ w ℓ)) := by
  refine ⟨NormedSpace.seriesLog ℂ ((constCoeff (WeightedEven.val _ w x))⁻¹ • x), ?_, fun v ↦
    quadraticReading_val_eq_neg_bilinearCoeff_seriesLog w v hx⟩
  rw [exp_seriesLog_inv_constCoeff_smul w hx, smul_smul, mul_inv_cancel₀ hx, one_smul]

/-- **The degree-two part of `1 - ψ̄ D ψ`**: the coefficient of `ψ̄_i ψ_j` is `-D i j`; the
element is not a scalar unless `D = 0`. -/
theorem pairCoeff_val_one_add_gaussianFormEven (w : κ ×ₗ Fin 2 → ℝ) (D : Matrix κ κ ℂ)
    (i j : κ) :
    pairCoeff (toLex (i, (1 : Fin 2))) (toLex (j, (0 : Fin 2)))
      (WeightedEven.val _ w (1 + WeightedEven.gaussianFormEven w D)) = -D i j := by
  rw [map_add, map_one, WeightedEven.val_gaussianFormEven, map_add, pairCoeff_one, zero_add,
    pairCoeff_gaussianForm]

/-- A compiled instance in the Grassmann algebra of two generators: the element `1 - ψ̄ ψ` has
the coefficient `-1` on `ψ̄ ψ`. -/
example : pairCoeff (toLex ((0 : Fin 1), (1 : Fin 2))) (toLex ((0 : Fin 1), (0 : Fin 2)))
    (WeightedEven.val _ 1
      (1 + WeightedEven.gaussianFormEven 1 (1 : Matrix (Fin 1) (Fin 1) ℂ))) = -1 := by
  rw [pairCoeff_val_one_add_gaussianFormEven, Matrix.one_apply_eq]

end Reading

end AbelianGauge.Extraction

/-! ### Axiom guards -/

/-- info:
'AbelianGauge.Extraction.exp_seriesLog_inv_constCoeff_smul'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.Extraction.exp_seriesLog_inv_constCoeff_smul

/-- info:
'AbelianGauge.Extraction.exists_eq_smul_exp_and_quadraticReading_eq'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.Extraction.exists_eq_smul_exp_and_quadraticReading_eq

/-- info:
'AbelianGauge.Extraction.pairCoeff_val_one_add_gaussianFormEven'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.Extraction.pairCoeff_val_one_add_gaussianFormEven
