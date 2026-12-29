/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
public import Mathlib.Topology.Instances.Matrix
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# Jacobi's formula: the derivative of the determinant

For a curve `T : 𝕜 → Matrix n n 𝕜` over a nontrivially normed field:

* `Matrix.sum_perm_sign_smul_prod_erase_mul`: the Leibniz expansion of the determinant with one
  column replaced;
* **Jacobi's formula** `HasDerivAt.matrix_det`: `(det T)' = tr (adj T · T')`, and
  `HasDerivAt.matrix_det_of_isUnit`: `(det T)' = det T · tr (T⁻¹ T')` at an invertible point;
* over `ℂ`, `HasDerivAt.log_matrix_det`: `(log det T)' = tr (T⁻¹ T')` where `det T` lies in the
  slit plane.

Intended home: `Mathlib/Analysis/Calculus/Deriv/` (a `Det` file).

## Searches

Mathlib `d13f23b7`: `Matrix.det_apply`, `Matrix.cramer_apply`, `Matrix.cramer_eq_adjugate_mulVec`,
`Matrix.inv_def`, `HasDerivAt.fun_finsetProd`, `HasDerivAt.fun_sum`, `hasDerivAt_pi` and
`HasDerivAt.clog` are consumed. There is no derivative of `Matrix.det` (`grep det` in
`Analysis/Calculus`: none).
-/

@[expose] public section

section Matrix

namespace Matrix

open Equiv Finset

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {n : Type*} [Fintype n] [DecidableEq n]

/-- **The determinant with one column replaced, expanded along the permutations**:
`∑_σ sign σ (∏_{j ≠ k} A_{σ j, j}) v_{σ k} = det (A with column k := v)`. -/
theorem sum_perm_sign_smul_prod_erase_mul (A : Matrix n n 𝕜) (k : n) (v : n → 𝕜) :
    ∑ σ : Perm n, Perm.sign σ • ((∏ j ∈ univ.erase k, A (σ j) j) * v (σ k)) =
      (A.updateCol k v).det := by
  rw [det_apply]
  refine sum_congr rfl fun σ _ ↦ ?_
  congr 1
  rw [← mul_prod_erase univ _ (mem_univ k), updateCol_self, mul_comm]
  congr 1
  refine prod_congr rfl fun j hj ↦ ?_
  rw [updateCol_ne (ne_of_mem_erase hj)]

/-- **Jacobi's formula**: `(det T)' = tr (adj T · T')`. -/
theorem _root_.HasDerivAt.matrix_det {T : 𝕜 → Matrix n n 𝕜} {T' : Matrix n n 𝕜} {z : 𝕜}
    (hT : HasDerivAt T T' z) :
    HasDerivAt (fun w ↦ (T w).det) ((T z).adjugate * T').trace z := by
  have he : ∀ i j, HasDerivAt (fun w ↦ T w i j) (T' i j) z := fun i j ↦
    hasDerivAt_pi.1 (hasDerivAt_pi.1 hT i) j
  have h := HasDerivAt.fun_sum (u := univ) (A := fun σ w ↦ Perm.sign σ • ∏ j, T w (σ j) j)
    fun σ _ ↦ (HasDerivAt.fun_finsetProd (u := univ) (f := fun j w ↦ T w (σ j) j)
      fun j _ ↦ he (σ j) j).const_smul (Perm.sign σ)
  simp only [← det_apply] at h
  convert h using 1
  simp only [smul_eq_mul, smul_sum]
  rw [sum_comm]
  calc ((T z).adjugate * T').trace
      = ∑ k, ((T z).updateCol k (fun i ↦ T' i k)).det := by
        simp only [trace, diag, Matrix.mul_apply]
        refine sum_congr rfl fun k _ ↦ ?_
        rw [← cramer_apply, cramer_eq_adjugate_mulVec, mulVec, dotProduct]
    _ = _ := by
        refine sum_congr rfl fun k _ ↦ ?_
        rw [← sum_perm_sign_smul_prod_erase_mul]

/-- **Jacobi's formula at an invertible point**: `(det T)' = det T · tr (T⁻¹ T')`. -/
theorem _root_.HasDerivAt.matrix_det_of_isUnit {T : 𝕜 → Matrix n n 𝕜} {T' : Matrix n n 𝕜} {z : 𝕜}
    (hT : HasDerivAt T T' z) (hz : IsUnit (T z).det) :
    HasDerivAt (fun w ↦ (T w).det) ((T z).det * ((T z)⁻¹ * T').trace) z := by
  convert hT.matrix_det using 1
  rw [inv_def, smul_mul_assoc, trace_smul, smul_eq_mul, ← mul_assoc,
    Ring.mul_inverse_cancel _ hz, one_mul]

end Matrix

end Matrix
/-- **The logarithmic derivative of the determinant**: if `det T(z)` lies in the slit plane,
`(log det T)' = tr (T⁻¹ T')`. -/
theorem HasDerivAt.log_matrix_det {n : Type*} [Fintype n] [DecidableEq n]
    {T : ℂ → Matrix n n ℂ} {T' : Matrix n n ℂ} {z : ℂ} (hT : HasDerivAt T T' z)
    (hz : (T z).det ∈ Complex.slitPlane) :
    HasDerivAt (fun w ↦ Complex.log (T w).det) ((T z)⁻¹ * T').trace z := by
  have hne : (T z).det ≠ 0 := Complex.slitPlane_ne_zero hz
  convert (hT.matrix_det_of_isUnit (isUnit_iff_ne_zero.2 hne)).clog hz using 1
  field_simp
