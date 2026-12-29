/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.Analytic.LinearizingChange
public import GibbsMeasure.Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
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
  ∫_s |det (1 + C′(Φ B) h)|⁻¹ k(Q B) f(Φ B) dB`. With `k → δ` this is Bałaban's statement;
  `lintegral_image_linearizingChange_constraint` is its form for nonnegative functions.
* `lintegral_image_linearizingChange_constraint_eq_fibre` (rs19 (R4-16)–(R4-17), CMP 99b
  (3.109)–(3.128)): **the push-forward density along the fibres**. In coordinates `ℝ^ι`, `ℝ^κ`,
  with `Q h = 1` and `f` an isometry of a Euclidean space onto `ker Q`, the image under the
  constraint `Q̃ = Q + C` of `ρ dB′` on `Φ(s)` has the density
  `F(b) = J_Q ∫ 1_s(h b + f y) ρ(Φ(h b + f y)) |det (1 + C′(Φ(h b + f y)) h)|⁻¹ dy`,
  `J_Q = det (Q Qᵀ)^{-1/2}` (`MeasureTheory.volume_eq_inv_sqrt_det_mul_transpose_smul_map`,
  rs19 (R4-15)): `∫_{Φ(s)} k(Q̃ B′) ρ(B′) dB′ = ∫ k(b) F(b) db` for measurable `k, ρ ≥ 0`.
-/

@[expose] public section

open MeasureTheory

open scoped ENNReal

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

/-- **The linearising change for nonnegative functions** (CMP 109, (2.10) → (2.12)): if `Q h = 1`
and `D = C(B - h D)` on `s`, then for `k, ρ ≥ 0`,
`∫⁻_{Φ(s)} k(Q B′ + C B′) ρ(B′) = ∫⁻_s |det (1 + C′(Φ B) h)|⁻¹ k(Q B) ρ(Φ B)`. -/
theorem lintegral_image_linearizingChange_constraint (Q : E →L[ℝ] Y) (h : Y →L[ℝ] E)
    (hQh : ∀ w, Q (h w) = w) {C D : E → Y} {s : Set E} (hs : IsOpen s)
    (hD : DifferentiableOn ℝ D s) (hfix : ∀ B ∈ s, D B = C (B - h (D B)))
    (hC : ∀ B ∈ s, DifferentiableAt ℝ C (B - h (D B)))
    (hinj : Set.InjOn (fun B ↦ B - h (D B)) s) (k : Y → ℝ≥0∞) (ρ : E → ℝ≥0∞) :
    ∫⁻ B' in (fun B ↦ B - h (D B)) '' s, k (Q B' + C B') * ρ B' ∂μ =
      ∫⁻ B in s, ENNReal.ofReal |LinearMap.det ((1 + fderiv ℝ C (B - h (D B)) ∘L h :
        Y →L[ℝ] Y) : Y →ₗ[ℝ] Y)|⁻¹ * (k (Q B) * ρ (B - h (D B))) ∂μ := by
  have hderiv : ∀ B ∈ s, HasFDerivWithinAt (fun B ↦ B - h (D B))
      (1 - h ∘L fderiv ℝ D B : E →L[ℝ] E) s B := fun B hB ↦ by
    have hDB : DifferentiableAt ℝ D B := (hD B hB).differentiableAt (hs.mem_nhds hB)
    exact ((hasFDerivAt_id B).sub (h.hasFDerivAt.comp B hDB.hasFDerivAt)).hasFDerivWithinAt
  rw [lintegral_image_eq_lintegral_abs_det_fderiv_mul μ hs.measurableSet hderiv hinj]
  refine setLIntegral_congr_fun hs.measurableSet fun B hB ↦ ?_
  have hdet := det_linearizingChange_jacobian h hs hD hfix hB (hC B hB)
  have e : (1 - h ∘L fderiv ℝ D B : E →L[ℝ] E).det =
      (LinearMap.det ((1 + fderiv ℝ C (B - h (D B)) ∘L h : Y →L[ℝ] Y) : Y →ₗ[ℝ] Y))⁻¹ :=
    eq_inv_of_mul_eq_one_left hdet
  have hlin : Q (B - h (D B)) + C (B - h (D B)) = Q B := by
    rw [map_sub, hQh, ← hfix B hB]
    abel
  rw [e, abs_inv, hlin]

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

section Fibre

variable {ι κ F : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ] [NormedAddCommGroup F]
  [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]

open Matrix in
/-- **The push-forward density along the fibres** (rs19 (R4-16)–(R4-17); CMP 99b
(3.109)–(3.128)). In coordinates, let `Q H = 1`, let `f` be a linear isometry of a Euclidean
space onto `ker Q` with `L (b, y) = H b + f y` a linear equivalence, and let `D = C(B - H D)` on
an open set `s` on which `Φ(B) = B - H D(B)` is injective. Then for measurable `k, ρ ≥ 0`,
`∫⁻_{Φ(s)} k(Q B′ + C B′) ρ(B′) dB′ = J_Q ∫⁻ k(b) ∫⁻ 1_s(H b + f y) W(H b + f y) dy db`,
`W(B) = |det (1 + C′(Φ B) H)|⁻¹ ρ(Φ B)`, `J_Q = det (Q Qᵀ)^{-1/2}`: the image of `ρ` under the
constraint `Q + C` has the density `b ↦ J_Q ∫ 1_s W (H b + f y) dy`. -/
theorem lintegral_image_linearizingChange_constraint_eq_fibre (Q : Matrix κ ι ℝ)
    (H : Matrix ι κ ℝ) (hQH : Q * H = 1) (f : F →ₗᵢ[ℝ] EuclideanSpace ℝ ι)
    (hf : ∀ y, Q *ᵥ (f y).ofLp = 0) (L : ((κ → ℝ) × F) ≃ₗ[ℝ] (ι → ℝ))
    (hL : ∀ p, L p = H *ᵥ p.1 + (f p.2).ofLp) {C D : (ι → ℝ) → κ → ℝ} {s : Set (ι → ℝ)}
    (hs : IsOpen s) (hD : DifferentiableOn ℝ D s) (hfix : ∀ B ∈ s, D B = C (B - H *ᵥ D B))
    (hC : ∀ B ∈ s, DifferentiableAt ℝ C (B - H *ᵥ D B))
    (hinj : Set.InjOn (fun B ↦ B - H *ᵥ D B) s) {k : (κ → ℝ) → ℝ≥0∞} (hk : Measurable k)
    {ρ : (ι → ℝ) → ℝ≥0∞} (hρ : Measurable ρ) :
    ∫⁻ B' in (fun B ↦ B - H *ᵥ D B) '' s, k (Q *ᵥ B' + C B') * ρ B' =
      ENNReal.ofReal (√(Q * Qᵀ).det)⁻¹ * ∫⁻ b, k b * ∫⁻ y, s.indicator (fun B ↦
        ENNReal.ofReal |LinearMap.det ((1 + fderiv ℝ C (B - H *ᵥ D B) ∘L
          LinearMap.toContinuousLinearMap (Matrix.toLin' H) : (κ → ℝ) →L[ℝ] κ → ℝ) :
          (κ → ℝ) →ₗ[ℝ] κ → ℝ)|⁻¹ * ρ (B - H *ᵥ D B)) (H *ᵥ b + (f y).ofLp) := by
  classical
  set h : (κ → ℝ) →L[ℝ] (ι → ℝ) := LinearMap.toContinuousLinearMap (Matrix.toLin' H) with hh
  set Qc : (ι → ℝ) →L[ℝ] (κ → ℝ) := LinearMap.toContinuousLinearMap (Matrix.toLin' Q) with hQc
  have hhw : ∀ w, h w = H *ᵥ w := fun _ ↦ rfl
  have hQx : ∀ x, Qc x = Q *ᵥ x := fun _ ↦ rfl
  have hQh : ∀ w, Qc (h w) = w := fun w ↦ by rw [hQx, hhw, mulVec_mulVec, hQH, one_mulVec]
  set G' : (ι → ℝ) → ℝ≥0∞ := fun B ↦ ENNReal.ofReal |LinearMap.det ((1 + fderiv ℝ C
    (B - H *ᵥ D B) ∘L h : (κ → ℝ) →L[ℝ] κ → ℝ) : (κ → ℝ) →ₗ[ℝ] κ → ℝ)|⁻¹ *
      ρ (B - H *ᵥ D B) with hG'
  -- measurability of the fibre integrand
  have hΦc : ContinuousOn (fun B ↦ B - H *ᵥ D B) s :=
    continuousOn_id.sub (h.continuous.comp_continuousOn hD.continuousOn)
  set Φ' := s.piecewise (fun B ↦ B - H *ᵥ D B) id with hΦ'
  have hΦm : Measurable Φ' := hΦc.measurable_piecewise continuousOn_id hs.measurableSet
  set J : (ι → ℝ) → ℝ≥0∞ := fun z ↦ ENNReal.ofReal |LinearMap.det ((1 + fderiv ℝ C z ∘L h :
    (κ → ℝ) →L[ℝ] κ → ℝ) : (κ → ℝ) →ₗ[ℝ] κ → ℝ)|⁻¹ * ρ z with hJ
  have hJm : Measurable J := by
    have hc : Continuous fun T : (ι → ℝ) →L[ℝ] (κ → ℝ) ↦
        (1 + T ∘L h : (κ → ℝ) →L[ℝ] κ → ℝ).det :=
      ContinuousLinearMap.continuous_det.comp
        (continuous_const.add (continuous_id.clm_comp continuous_const))
    exact (ENNReal.measurable_ofReal.comp (measurable_inv.comp (continuous_abs.measurable.comp
      (hc.measurable.comp (measurable_fderiv ℝ C))))).mul hρ
  have hG'eq : s.indicator G' = s.indicator (J ∘ Φ') := by
    funext B
    by_cases hB : B ∈ s <;> simp [hB, hΦ', hG', hJ]
  have hG'm : Measurable (s.indicator G') := by
    rw [hG'eq]
    exact (hJm.comp hΦm).indicator hs.measurableSet
  have hLm : Measurable L := L.toLinearMap.continuous_of_finiteDimensional.measurable
  have hQm : Measurable fun B : ι → ℝ ↦ Q *ᵥ B := Qc.continuous.measurable
  have hm : Measurable fun B ↦ k (Q *ᵥ B) * s.indicator G' B := (hk.comp hQm).mul hG'm
  have h1 : ∫⁻ B' in (fun B ↦ B - H *ᵥ D B) '' s, k (Q *ᵥ B' + C B') * ρ B' =
      ∫⁻ B in s, ENNReal.ofReal |LinearMap.det ((1 + fderiv ℝ C (B - h (D B)) ∘L h :
        (κ → ℝ) →L[ℝ] κ → ℝ) : (κ → ℝ) →ₗ[ℝ] κ → ℝ)|⁻¹ * (k (Qc B) * ρ (B - h (D B))) :=
    lintegral_image_linearizingChange_constraint volume Qc h hQh hs hD hfix hC hinj k ρ
  rw [h1, ← lintegral_indicator hs.measurableSet,
    lintegral_congr (g := fun B ↦ k (Q *ᵥ B) * s.indicator G' B) fun B ↦ by
      by_cases hB : B ∈ s
      · simp only [Set.indicator_of_mem hB, hG', hQx, hhw]
        ring
      · simp [Set.indicator_of_notMem hB],
    volume_eq_inv_sqrt_det_mul_transpose_smul_map Q H hQH f hf L hL, lintegral_smul_measure,
    lintegral_map hm hLm,
    lintegral_prod (fun a ↦ k (Q *ᵥ L a) * s.indicator G' (L a)) (hm.comp hLm).aemeasurable,
    smul_eq_mul]
  congr 1
  refine lintegral_congr fun b ↦ ?_
  have hQL : ∀ y, Q *ᵥ L (b, y) = b := fun y ↦ by
    rw [hL, mulVec_add, mulVec_mulVec, hQH, one_mulVec, hf, add_zero]
  simp only [hQL]
  rw [lintegral_const_mul (k b) (f := fun y ↦ s.indicator G' (L (b, y)))
    (hG'm.comp (hLm.comp measurable_prodMk_left))]
  simp only [hL]

end Fibre
