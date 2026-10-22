/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Topology.Instances.Matrix
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# Derivatives of the determinant and of cyclic resolvent traces

**Abstract resolvents.** In a complete normed algebra `R` (any `HasSummableGeomSeries` normed
ring), along a curve `T` with `T(z)` a unit and `G = T⁻¹`:

* `(T⁻¹)' = -G T' G` (`HasDerivAt.ringInverse`), from Mathlib's `hasFDerivAt_ringInverse`;
* `(G T₁)' = G T₂ - G T₁ G T₁` for `T₁ = T'`, `T₂ = T₁'` (`HasDerivAt.ringInverse_mul`);
* for a continuous linear `τ` with `τ (a b) = τ (b a)`, the second and third derivatives of
  `τ (G T₁)` (`HasDerivAt.map_ringInverse_mul_sub`, `HasDerivAt.map_ringInverse_mul_third`):
  `(τ (G T₁))''' = τ (G T₄) - 4 τ (G T₁ G T₃) - 3 τ (G T₂ G T₂) + 12 τ (G T₁ G T₁ G T₂)
    - 6 τ ((G T₁)⁴)`.

**Matrices.** Over a nontrivially normed field:

* **Jacobi's formula** `(det T)' = tr (adj T · T')` (`HasDerivAt.matrix_det`), from the Leibniz
  expansion and Cramer's rule, and `(det T)' = det T · tr (T⁻¹ T')` at an invertible point
  (`HasDerivAt.matrix_det_of_isUnit`);
* over `ℂ`, `(log det T)' = tr (T⁻¹ T')` where `det T` lies in the slit plane
  (`HasDerivAt.log_matrix_det`).

With `τ = tr` these are the derivatives `∂F = tr (G T₁)`, `∂G = -G T₁ G` and the fourth
derivative of `F = log det 𝒯` in [TP1] eq:term-Bloch-fourth.

## References

* [TP1] *Terminal measure and pressure* (`QED3/Submanuscripts/Terminal measure and pressure
  (TP1)/TPM1.tex`), proof of Prop. 4.2.

## Searches

Mathlib `d13f23b7`: `hasFDerivAt_ringInverse` (Fréchet derivative of `Ring.inverse` at a unit),
`HasDerivAt.fun_finsetProd`, `HasDerivAt.fun_sum`, `hasDerivAt_pi`, `Matrix.det_apply`,
`Matrix.cramer_apply`, `Matrix.cramer_eq_adjugate_mulVec`, `Matrix.inv_def` and
`HasDerivAt.clog` are consumed. There is no derivative of `Matrix.det` (`grep det` in
`Analysis/Calculus`: none) and no derivative formula for a resolvent trace.
-/

@[expose] public section

open Filter Topology

section RingInverse

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {R : Type*} [NormedRing R] [NormedAlgebra 𝕜 R]
  [HasSummableGeomSeries R]

/-- **The derivative of the inverse along a curve**: `(T⁻¹)' = -T⁻¹ T' T⁻¹` at a unit. -/
theorem HasDerivAt.ringInverse {f : 𝕜 → R} {f' : R} {x : 𝕜} (hf : HasDerivAt f f' x)
    (hx : IsUnit (f x)) :
    HasDerivAt (fun y ↦ Ring.inverse (f y))
      (-(Ring.inverse (f x) * f' * Ring.inverse (f x))) x := by
  obtain ⟨u, hu⟩ := hx
  have h := (hu ▸ hasFDerivAt_ringInverse (𝕜 := 𝕜) u).comp_hasDerivAt x hf
  simpa [Function.comp_def, ← hu, Ring.inverse_unit] using h

end RingInverse

section Trace

open scoped Ring

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {R : Type*} [NormedRing R] [NormedAlgebra 𝕜 R]
  [HasSummableGeomSeries R] {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {T T₁ T₂ T₃ : 𝕜 → R} {T₄ : R} {z : 𝕜}

/-- **The derivative of `G T₁`**, `G = T⁻¹`: `(G T₁)' = G T₂ - G T₁ G T₁`. -/
theorem HasDerivAt.ringInverse_mul (hT : HasDerivAt T (T₁ z) z) (hT₁ : HasDerivAt T₁ (T₂ z) z)
    (hz : IsUnit (T z)) :
    HasDerivAt (fun w ↦ (T w)⁻¹ʳ * T₁ w) ((T z)⁻¹ʳ * T₂ z - (T z)⁻¹ʳ * T₁ z * (T z)⁻¹ʳ * T₁ z)
      z := by
  convert (hT.ringInverse hz).fun_mul hT₁ using 1
  noncomm_ring

/-- **The second derivative of a cyclic resolvent trace**: for `G = T⁻¹`,
`(τ (G T₂ - G T₁ G T₁))' = τ (G T₃) - 3 τ (G T₁ G T₂) + 2 τ ((G T₁)³)`. -/
theorem HasDerivAt.map_ringInverse_mul_sub (τ : R →L[𝕜] F) (hτ : ∀ a b, τ (a * b) = τ (b * a))
    (hT : HasDerivAt T (T₁ z) z) (hT₁ : HasDerivAt T₁ (T₂ z) z) (hT₂ : HasDerivAt T₂ (T₃ z) z)
    (hz : IsUnit (T z)) :
    HasDerivAt (fun w ↦ τ ((T w)⁻¹ʳ * T₂ w - (T w)⁻¹ʳ * T₁ w * (T w)⁻¹ʳ * T₁ w))
      (τ ((T z)⁻¹ʳ * T₃ z) - 3 • τ ((T z)⁻¹ʳ * T₁ z * (T z)⁻¹ʳ * T₂ z) +
        2 • τ ((T z)⁻¹ʳ * T₁ z * (T z)⁻¹ʳ * T₁ z * (T z)⁻¹ʳ * T₁ z)) z := by
  have hG := hT.ringInverse hz
  have h : HasDerivAt (fun w ↦ τ ((T w)⁻¹ʳ * T₂ w - (T w)⁻¹ʳ * T₁ w * (T w)⁻¹ʳ * T₁ w)) _ z :=
    τ.hasFDerivAt.comp_hasDerivAt z
      ((hG.fun_mul hT₂).fun_sub (((hG.fun_mul hT₁).fun_mul hG).fun_mul hT₁))
  convert h using 1
  set G := (T z)⁻¹ʳ
  have c : τ (G * T₂ z * G * T₁ z) = τ (G * T₁ z * G * T₂ z) := by
    simpa only [mul_assoc] using hτ (G * T₂ z) (G * T₁ z)
  calc _ = τ (G * T₃ z - 2 • (G * T₁ z * G * T₂ z) - G * T₂ z * G * T₁ z +
        2 • (G * T₁ z * G * T₁ z * G * T₁ z)) := by
        simp only [map_add, map_sub, map_nsmul, c]
        abel
    _ = _ := congrArg τ (by noncomm_ring)

/-- **The fourth log-determinant derivative** ([TP1] eq:term-Bloch-fourth): for `G = T⁻¹` and a
cyclic `τ`, the derivative of `τ (G T₃) - 3 τ (G T₁ G T₂) + 2 τ ((G T₁)³)` is
`τ (G T₄) - 4 τ (G T₁ G T₃) - 3 τ (G T₂ G T₂) + 12 τ (G T₁ G T₁ G T₂) - 6 τ ((G T₁)⁴)`. -/
theorem HasDerivAt.map_ringInverse_mul_third (τ : R →L[𝕜] F) (hτ : ∀ a b, τ (a * b) = τ (b * a))
    (hT : HasDerivAt T (T₁ z) z) (hT₁ : HasDerivAt T₁ (T₂ z) z) (hT₂ : HasDerivAt T₂ (T₃ z) z)
    (hT₃ : HasDerivAt T₃ T₄ z) (hz : IsUnit (T z)) :
    HasDerivAt (fun w ↦ τ ((T w)⁻¹ʳ * T₃ w) - 3 • τ ((T w)⁻¹ʳ * T₁ w * (T w)⁻¹ʳ * T₂ w) +
        2 • τ ((T w)⁻¹ʳ * T₁ w * (T w)⁻¹ʳ * T₁ w * (T w)⁻¹ʳ * T₁ w))
      (τ ((T z)⁻¹ʳ * T₄) - 4 • τ ((T z)⁻¹ʳ * T₁ z * (T z)⁻¹ʳ * T₃ z) -
        3 • τ ((T z)⁻¹ʳ * T₂ z * (T z)⁻¹ʳ * T₂ z) +
        12 • τ ((T z)⁻¹ʳ * T₁ z * (T z)⁻¹ʳ * T₁ z * (T z)⁻¹ʳ * T₂ z) -
        6 • τ (((T z)⁻¹ʳ * T₁ z) ^ 4)) z := by
  have hG := hT.ringInverse hz
  have h : HasDerivAt (fun w ↦ τ ((T w)⁻¹ʳ * T₃ w - 3 • ((T w)⁻¹ʳ * T₁ w * (T w)⁻¹ʳ * T₂ w) +
      2 • ((T w)⁻¹ʳ * T₁ w * (T w)⁻¹ʳ * T₁ w * (T w)⁻¹ʳ * T₁ w))) _ z :=
    τ.hasFDerivAt.comp_hasDerivAt z
      (((hG.fun_mul hT₃).fun_sub ((((hG.fun_mul hT₁).fun_mul hG).fun_mul hT₂).const_smul 3)).fun_add
        ((((((hG.fun_mul hT₁).fun_mul hG).fun_mul hT₁).fun_mul hG).fun_mul hT₁).const_smul 2))
  convert h using 1
  · funext w
    simp only [map_add, map_sub, map_nsmul]
  set G := (T z)⁻¹ʳ
  have c₁ : τ (G * T₂ z * G * T₁ z * G * T₁ z) = τ (G * T₁ z * G * T₁ z * G * T₂ z) := by
    simpa only [mul_assoc] using hτ (G * T₂ z) (G * T₁ z * G * T₁ z)
  have c₂ : τ (G * T₁ z * G * T₂ z * G * T₁ z) = τ (G * T₁ z * G * T₁ z * G * T₂ z) := by
    simpa only [mul_assoc] using hτ (G * T₁ z * G * T₂ z) (G * T₁ z)
  have c₃ : (G * T₁ z) ^ 4 = G * T₁ z * G * T₁ z * G * T₁ z * G * T₁ z := by noncomm_ring
  calc _ = τ (G * T₄ - 4 • (G * T₁ z * G * T₃ z) - 3 • (G * T₂ z * G * T₂ z) +
        8 • (G * T₁ z * G * T₁ z * G * T₂ z) + 2 • (G * T₂ z * G * T₁ z * G * T₁ z) +
        2 • (G * T₁ z * G * T₂ z * G * T₁ z) -
        6 • (G * T₁ z * G * T₁ z * G * T₁ z * G * T₁ z)) := by
        simp only [map_add, map_sub, map_nsmul, c₁, c₂, c₃]
        abel
    _ = _ := congrArg τ (by noncomm_ring)

end Trace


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
        simp only [trace, diag, mul_apply]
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
