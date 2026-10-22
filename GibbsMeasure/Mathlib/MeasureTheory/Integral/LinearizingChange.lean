/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.Analytic.LinearizingChange
public import Mathlib.MeasureTheory.Function.Jacobian

/-!
# The linearising change of variables in integrals

T. Bałaban, CMP 109 (1987), §2, from (2.10) to (2.12), p. 267–268: in the integral
`∫ dB′ δ(Q̃(B′)) F(B′)`, `Q̃ = Q + C` with a right inverse `h` of `Q`, the substitution
`B′ = B - h D(B)`, `D = C(B - h D)`, linearises the constraint, `Q̃(B′) = Q B`, and produces the
Jacobian `Tr log (I - h δD̃/δB)` of (2.12). On a finite-dimensional real space with an additive Haar
measure:

* `integral_image_linearizingChange`: on an open set `s` on which the substitution is injective,
  `∫_{Φ(s)} g = ∫_s |det (1 + C′(Φ B) h)|⁻¹ g(Φ B)`, `Φ(B) = B - h D(B)`. The determinant is on the
  target space `Y` of the constraint (the coarse fields), by `det_linearizingChange_jacobian`:
  `det (1 - h D′(B)) = det (1 + C′(Φ B) h)⁻¹`;
* `integral_image_linearizingChange_constraint` (the form of (2.10) → (2.12) with the δ-function
  replaced by an arbitrary function `k` of the constraint): `∫_{Φ(s)} k(Q̃(B′)) f(B′) dB′ =
  ∫_s |det (1 + C′(Φ B) h)|⁻¹ k(Q B) f(Φ B) dB`. With `k → δ` this is Bałaban's statement.
-/

@[expose] public section

open MeasureTheory

variable {E Y G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]

/-- **The linearising change of variables in an integral** (CMP 109 (2.12)): where `D = C(B - h D)`
on an open set `s` on which `Φ(B) = B - h D(B)` is injective,
`∫_{Φ(s)} g = ∫_s |det (1 + C′(Φ B) h)|⁻¹ g(Φ B)`. -/
theorem integral_image_linearizingChange (h : Y →L[ℝ] E) {C D : E → Y} {s : Set E}
    (hs : IsOpen s) (hD : DifferentiableOn ℝ D s) (hfix : ∀ B ∈ s, D B = C (B - h (D B)))
    (hC : ∀ B ∈ s, DifferentiableAt ℝ C (B - h (D B)))
    (hinj : Set.InjOn (fun B ↦ B - h (D B)) s) (g : E → G) :
    ∫ B' in (fun B ↦ B - h (D B)) '' s, g B' ∂μ =
      ∫ B in s, |LinearMap.det ((1 + fderiv ℝ C (B - h (D B)) ∘L h : Y →L[ℝ] Y) :
        Y →ₗ[ℝ] Y)|⁻¹ • g (B - h (D B)) ∂μ := by
  have hderiv : ∀ B ∈ s, HasFDerivWithinAt (fun B ↦ B - h (D B))
      (1 - h ∘L fderiv ℝ D B : E →L[ℝ] E) s B := fun B hB ↦ by
    have hDB : DifferentiableAt ℝ D B := (hD B hB).differentiableAt (hs.mem_nhds hB)
    exact ((hasFDerivAt_id B).sub (h.hasFDerivAt.comp B hDB.hasFDerivAt)).hasFDerivWithinAt
  rw [integral_image_eq_integral_abs_det_fderiv_smul μ hs.measurableSet hderiv hinj g]
  refine setIntegral_congr_fun hs.measurableSet fun B hB ↦ ?_
  have hdet := det_linearizingChange_jacobian h hs hD hfix hB (hC B hB)
  have e : (1 - h ∘L fderiv ℝ D B : E →L[ℝ] E).det =
      (LinearMap.det ((1 + fderiv ℝ C (B - h (D B)) ∘L h : Y →L[ℝ] Y) : Y →ₗ[ℝ] Y))⁻¹ :=
    eq_inv_of_mul_eq_one_left hdet
  rw [e, abs_inv]

/-- **The substitution linearises the constraint inside integrals** (CMP 109, (2.10) → (2.12), with
the δ-function `δ(Q̃(B′))` replaced by an arbitrary function `k` of the constraint): if `Q h = 1`
and `D = C(B - h D)` on `s`, then `Q̃(Φ B) = Q B` for `Q̃ = Q + C`, and
`∫_{Φ(s)} k(Q B′ + C B′) • f(B′) = ∫_s |det (1 + C′(Φ B) h)|⁻¹ • k(Q B) • f(Φ B)`. -/
theorem integral_image_linearizingChange_constraint (Q : E →L[ℝ] Y) (h : Y →L[ℝ] E)
    (hQh : ∀ w, Q (h w) = w) {C D : E → Y} {s : Set E} (hs : IsOpen s)
    (hD : DifferentiableOn ℝ D s) (hfix : ∀ B ∈ s, D B = C (B - h (D B)))
    (hC : ∀ B ∈ s, DifferentiableAt ℝ C (B - h (D B)))
    (hinj : Set.InjOn (fun B ↦ B - h (D B)) s) (k : Y → ℝ) (f : E → G) :
    ∫ B' in (fun B ↦ B - h (D B)) '' s, k (Q B' + C B') • f B' ∂μ =
      ∫ B in s, |LinearMap.det ((1 + fderiv ℝ C (B - h (D B)) ∘L h : Y →L[ℝ] Y) :
        Y →ₗ[ℝ] Y)|⁻¹ • (k (Q B) • f (B - h (D B))) ∂μ := by
  rw [integral_image_linearizingChange μ h hs hD hfix hC hinj]
  refine setIntegral_congr_fun hs.measurableSet fun B hB ↦ ?_
  have hlin : Q (B - h (D B)) + C (B - h (D B)) = Q B := by
    rw [map_sub, hQh, ← hfix B hB]
    abel
  simp only [hlin]
