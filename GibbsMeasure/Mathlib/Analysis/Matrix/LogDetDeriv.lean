/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.Calculus.Deriv.Mul
public import GibbsMeasure.Mathlib.Analysis.Calculus.Deriv.Det
public import Mathlib.Analysis.Calculus.Deriv.Add

/-!
# Derivatives of cyclic resolvent traces

In a normed algebra `R` with summable geometric series, along a curve `T` with `T(z)` a unit and
`G = T⁻¹`, `T₁ = T'`, `T₂ = T₁'`, `T₃ = T₂'`, `T₄ = T₃'`, and for a continuous linear `τ` with
`τ (a b) = τ (b a)`:

* `HasDerivAt.map_ringInverse_mul_sub`: `(τ (G T₂ - G T₁ G T₁))' = τ (G T₃) - 3 τ (G T₁ G T₂) +
  2 τ ((G T₁)³)`;
* `HasDerivAt.map_ringInverse_mul_third`: the derivative of the latter is
  `τ (G T₄) - 4 τ (G T₁ G T₃) - 3 τ (G T₂ G T₂) + 12 τ (G T₁ G T₁ G T₂) - 6 τ ((G T₁)⁴)`.

With `τ = tr`, Jacobi's formula `(log det T)' = tr (T⁻¹ T')` (`HasDerivAt.log_matrix_det` in
`Mathlib/Analysis/Calculus/Deriv/Det.lean`) and `(T⁻¹)' = -T⁻¹ T' T⁻¹`
(`HasDerivAt.ringInverse` in `Mathlib/Analysis/Calculus/Deriv/Mul.lean`), these are the
derivatives of `F = log det 𝒯` up to [TP1] eq:term-Bloch-fourth.

## References

* [TP1] *Terminal measure and pressure* (`QED3/Submanuscripts/Terminal measure and pressure
  (TP1)/TPM1.tex`), proof of Prop. 4.2.

## Searches

Mathlib `d13f23b7` has no derivative formula for a resolvent trace.
-/

@[expose] public section

open Filter Topology

section Trace

open scoped Ring

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {R : Type*} [NormedRing R] [NormedAlgebra 𝕜 R]
  [HasSummableGeomSeries R] {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {T T₁ T₂ T₃ : 𝕜 → R} {T₄ : R} {z : 𝕜}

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
