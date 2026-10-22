/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.FDeriv.Mul

/-!
# Derivatives of the inverse along a curve in a normed algebra

In a normed algebra `R` with summable geometric series, along a curve `T : 𝕜 → R` with `T z` a
unit:

* `HasDerivAt.ringInverse`: `(T⁻¹)' = -T⁻¹ T' T⁻¹`, from `hasFDerivAt_ringInverse`;
* `HasDerivAt.ringInverse_mul`: `(T⁻¹ T₁)' = T⁻¹ T₂ - T⁻¹ T₁ T⁻¹ T₁` for `T₁ = T'`, `T₂ = T₁'`.

Intended home: `Mathlib/Analysis/Calculus/Deriv/Mul.lean`.

## Searches

Mathlib `d13f23b7` has the Fréchet derivative `hasFDerivAt_ringInverse` at a unit
(`Mathlib/Analysis/Calculus/FDeriv/Mul.lean`) and `HasDerivAt.inv` for fields; no `HasDerivAt`
form for `Ring.inverse` along a curve.
-/

@[expose] public section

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

section RingInverseMul

open scoped Ring

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {R : Type*} [NormedRing R] [NormedAlgebra 𝕜 R]
  [HasSummableGeomSeries R] {T T₁ T₂ : 𝕜 → R} {z : 𝕜}

/-- **The derivative of `G T₁`**, `G = T⁻¹`: `(G T₁)' = G T₂ - G T₁ G T₁`. -/
theorem HasDerivAt.ringInverse_mul (hT : HasDerivAt T (T₁ z) z) (hT₁ : HasDerivAt T₁ (T₂ z) z)
    (hz : IsUnit (T z)) :
    HasDerivAt (fun w ↦ (T w)⁻¹ʳ * T₁ w) ((T z)⁻¹ʳ * T₂ z - (T z)⁻¹ʳ * T₁ z * (T z)⁻¹ʳ * T₁ z)
      z := by
  convert (hT.ringInverse hz).fun_mul hT₁ using 1
  noncomm_ring

end RingInverseMul
