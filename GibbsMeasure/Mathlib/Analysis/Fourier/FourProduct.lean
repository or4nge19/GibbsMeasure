/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.MeasureTheory.Group.LoopCoordinates
public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
public import Mathlib.MeasureTheory.Integral.Prod

/-!
# The Fourier four-product formula

For Schwartz functions `f₁ f₂ f₃ f₄ : 𝓢(V, ℂ)` on a finite-dimensional real inner product space,
with Mathlib's normalization `𝓕 f ξ = ∫ x, 𝐞 (-⟪x, ξ⟫) • f x`, the product of the Fourier
transforms on the hyperplane `ξ₁ + ξ₂ + ξ₃ + ξ₄ = 0` is integrable
(`SchwartzMap.integrable_fourier_mul_fourier_mul_fourier_mul_fourier_neg`) and

  `∫ z : V × V × V, 𝓕 f₁ z.1 * 𝓕 f₂ z.2.1 * 𝓕 f₃ z.2.2 * 𝓕 f₄ (-(z.1 + z.2.1 + z.2.2))`
  `  = ∫ x, f₁ x * f₂ x * f₃ x * f₄ x`

(`SchwartzMap.integral_fourier_mul_fourier_mul_fourier_mul_fourier_neg`). Proof: write
`𝓕 f₄ (-(a + b + c)) = ∫ x, 𝐞 ⟪a, x⟫ 𝐞 ⟪b, x⟫ 𝐞 ⟪c, x⟫ f₄ x`, exchange the `x` and `(a, b, c)`
integrals (the integrand is dominated by `|𝓕 f₁ a| |𝓕 f₂ b| |𝓕 f₃ c| |f₄ x|`), factor the inner
integral (`MeasureTheory.integral_prod_mul`) and invert each `𝓕 fᵢ`. In the leg notation of
`conservedLegs`: `∫ z, ∏ i, 𝓕 (f i) (conservedLegs z i) = ∫ x, ∏ i, f i x`
(`SchwartzMap.integral_prod_fourier_conservedLegs`; integrability:
`SchwartzMap.integrable_prod_fourier_conservedLegs`).

Derivatives become multipliers: `𝓕 (∂_{m} f) ξ = (2 * π * I * ⟪ξ, m⟫) • 𝓕 f ξ`
(`SchwartzMap.fourier_lineDerivOp_apply`, the pointwise form of Mathlib's
`SchwartzMap.fourier_lineDerivOp_eq`); on `EuclideanSpace ℝ ι`, in the coordinate direction `ν`,
`𝓕 (∂_{single ν 1} f) κ = 2 * π * I * κ ν * 𝓕 f κ`
(`SchwartzMap.fourier_lineDerivOp_single_apply`). The identification
`∂_{m} f x = fderiv ℝ f x m` is Mathlib's `SchwartzMap.lineDerivOp_apply_eq_fderiv` (`rfl`).

## Searches

Mathlib `d13f23b7` has the two-factor self-adjointness `SchwartzMap.integral_fourier_mul_eq`
(`∫ 𝓕 f * g = ∫ f * 𝓕 g`), the Fourier transform of a convolution
(`Real.fourier_mul_convolution_eq`, `SchwartzMap.fourier_convolution`) and
`SchwartzMap.fourier_lineDerivOp_eq` (as an identity of Schwartz maps), but no multi-factor
product formula and no pointwise form of the derivative rule. The carrier's
`SchwartzMap.fourier_pairing_apply_eq_integral` (in
`GibbsMeasure.Mathlib.Analysis.Fourier.ProductConvolution`) is the operator-valued two-factor
`𝓕 (a u) = 𝓕 a ⋆ 𝓕 u`; the direct Fubini argument here is shorter than iterating it. Searched
Mathlib and the carrier for `integral_fourier_mul_fourier`, `integral_prod_fourier`,
`fourier_lineDerivOp_apply`: absent.
-/

@[expose] public section

open MeasureTheory FourierTransform
open scoped RealInnerProductSpace

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

namespace SchwartzMap

/-- The product of the Fourier transforms of four Schwartz functions on the hyperplane
`ξ₁ + ξ₂ + ξ₃ + ξ₄ = 0` is integrable. -/
theorem integrable_fourier_mul_fourier_mul_fourier_mul_fourier_neg (f₁ f₂ f₃ f₄ : 𝓢(V, ℂ)) :
    Integrable fun z : V × V × V ↦
      𝓕 f₁ z.1 * 𝓕 f₂ z.2.1 * 𝓕 f₃ z.2.2 * 𝓕 f₄ (-(z.1 + z.2.1 + z.2.2)) := by
  have h := ((𝓕 f₁).integrable (μ := volume)).mul_prod
    (((𝓕 f₂).integrable (μ := volume)).mul_prod ((𝓕 f₃).integrable (μ := volume)))
  have := h.mul_bdd (((𝓕 f₄).continuous.comp
    (by fun_prop : Continuous fun z : V × V × V ↦ -(z.1 + z.2.1 + z.2.2))).aestronglyMeasurable)
    (ae_of_all _ fun z ↦ norm_le_seminorm ℝ (𝓕 f₄) (-(z.1 + z.2.1 + z.2.2)))
  simp only [mul_assoc] at this ⊢
  exact this

/-- **The Fourier four-product formula**: integrating the product of the Fourier transforms of
four Schwartz functions over the hyperplane `ξ₁ + ξ₂ + ξ₃ + ξ₄ = 0` gives the integral of their
product. -/
theorem integral_fourier_mul_fourier_mul_fourier_mul_fourier_neg (f₁ f₂ f₃ f₄ : 𝓢(V, ℂ)) :
    ∫ z : V × V × V, 𝓕 f₁ z.1 * 𝓕 f₂ z.2.1 * 𝓕 f₃ z.2.2 * 𝓕 f₄ (-(z.1 + z.2.1 + z.2.2)) =
      ∫ x, f₁ x * f₂ x * f₃ x * f₄ x := by
  set e : V → V → ℂ := fun y x ↦ (𝐞 ⟪y, x⟫ : ℂ)
  have he_add (a b x : V) : e (a + b) x = e a x * e b x := by
    simp [e, inner_add_left, AddChar.map_add_eq_mul]
  have hec : Continuous fun p : V × V ↦ e p.1 p.2 := by
    simp only [e]; fun_prop
  have hinv (f : 𝓢(V, ℂ)) (x : V) : ∫ y, e y x * 𝓕 f y = f x := by
    conv_rhs => rw [← FourierTransform.fourierInv_fourier_eq (F := 𝓢(V, ℂ)) f]
    rw [SchwartzMap.fourierInv_coe, Real.fourierInv_eq]
    simp [e, Circle.smul_def, SchwartzMap.fourier_coe]
  have h4 (z : V × V × V) : 𝓕 f₄ (-(z.1 + z.2.1 + z.2.2)) =
      ∫ x, e z.1 x * e z.2.1 x * e z.2.2 x * f₄ x := by
    rw [SchwartzMap.fourier_coe, Real.fourier_eq]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    dsimp only
    rw [← he_add, ← he_add]
    change 𝐞 (-⟪x, -(z.1 + z.2.1 + z.2.2)⟫) • f₄ x = (𝐞 ⟪z.1 + z.2.1 + z.2.2, x⟫ : ℂ) * f₄ x
    rw [inner_neg_right, neg_neg, real_inner_comm, Circle.smul_def, smul_eq_mul]
  set Φ : V × V × V → V → ℂ := fun z x ↦
    e z.1 x * 𝓕 f₁ z.1 * ((e z.2.1 x * 𝓕 f₂ z.2.1) * (e z.2.2 x * 𝓕 f₃ z.2.2)) * f₄ x
  have hΦ : Integrable (Function.uncurry Φ) ((volume : Measure (V × V × V)).prod volume) := by
    have hint := (((𝓕 f₁).integrable (μ := volume)).norm.mul_prod
      (((𝓕 f₂).integrable (μ := volume)).norm.mul_prod
        ((𝓕 f₃).integrable (μ := volume)).norm)).mul_prod (f₄.integrable (μ := volume)).norm
    refine hint.mono' (Continuous.aestronglyMeasurable ?_) (ae_of_all _ fun p ↦ ?_)
    · have h1 : Continuous fun p : (V × V × V) × V ↦ e p.1.1 p.2 :=
        hec.comp (f := fun p : (V × V × V) × V ↦ (p.1.1, p.2)) (by fun_prop)
      have h2 : Continuous fun p : (V × V × V) × V ↦ e p.1.2.1 p.2 :=
        hec.comp (f := fun p : (V × V × V) × V ↦ (p.1.2.1, p.2)) (by fun_prop)
      have h3 : Continuous fun p : (V × V × V) × V ↦ e p.1.2.2 p.2 :=
        hec.comp (f := fun p : (V × V × V) × V ↦ (p.1.2.2, p.2)) (by fun_prop)
      simp only [Φ, Function.uncurry_def]
      fun_prop
    · simp [Φ, e, Function.uncurry_def, mul_assoc]
  calc ∫ z : V × V × V, 𝓕 f₁ z.1 * 𝓕 f₂ z.2.1 * 𝓕 f₃ z.2.2 * 𝓕 f₄ (-(z.1 + z.2.1 + z.2.2))
      = ∫ z : V × V × V, ∫ x, Φ z x := by
        refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
        dsimp only
        rw [h4 z, ← integral_const_mul]
        refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
        simp only [Φ]
        ring
    _ = ∫ x, ∫ z : V × V × V, Φ z x := integral_integral_swap hΦ
    _ = ∫ x, f₁ x * f₂ x * f₃ x * f₄ x := by
        refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
        dsimp only
        have h23 : ∫ w : V × V, (e w.1 x * 𝓕 f₂ w.1) * (e w.2 x * 𝓕 f₃ w.2) = f₂ x * f₃ x := by
          rw [← hinv f₂ x, ← hinv f₃ x]
          exact integral_prod_mul (fun y ↦ e y x * 𝓕 f₂ y) (fun y ↦ e y x * 𝓕 f₃ y)
        have h123 : ∫ z : V × V × V,
            e z.1 x * 𝓕 f₁ z.1 * ((e z.2.1 x * 𝓕 f₂ z.2.1) * (e z.2.2 x * 𝓕 f₃ z.2.2)) =
              f₁ x * (f₂ x * f₃ x) := by
          rw [← hinv f₁ x, ← h23]
          exact integral_prod_mul (fun y ↦ e y x * 𝓕 f₁ y)
            (fun w : V × V ↦ (e w.1 x * 𝓕 f₂ w.1) * (e w.2 x * 𝓕 f₃ w.2))
        simp only [Φ]
        rw [integral_mul_const, h123]
        ring

/-- The product of the Fourier transforms of four Schwartz functions along `conservedLegs` is
integrable. -/
theorem integrable_prod_fourier_conservedLegs (f : Fin 4 → 𝓢(V, ℂ)) :
    Integrable fun z : V × V × V ↦ ∏ i, 𝓕 (f i) (conservedLegs z i) := by
  simpa only [Fin.prod_univ_four, conservedLegs_zero, conservedLegs_one, conservedLegs_two,
    conservedLegs_three] using
    integrable_fourier_mul_fourier_mul_fourier_mul_fourier_neg (f 0) (f 1) (f 2) (f 3)

/-- **The Fourier four-product formula** in leg notation:
`∫ z, ∏ i, 𝓕 (f i) (conservedLegs z i) = ∫ x, ∏ i, f i x`. -/
theorem integral_prod_fourier_conservedLegs (f : Fin 4 → 𝓢(V, ℂ)) :
    ∫ z : V × V × V, ∏ i, 𝓕 (f i) (conservedLegs z i) = ∫ x, ∏ i, f i x := by
  simpa only [Fin.prod_univ_four, conservedLegs_zero, conservedLegs_one, conservedLegs_two,
    conservedLegs_three] using
    integral_fourier_mul_fourier_mul_fourier_mul_fourier_neg (f 0) (f 1) (f 2) (f 3)

open LineDeriv in
/-- The Fourier transform of the line derivative in direction `m`, pointwise:
`𝓕 (∂_{m} f) ξ = (2 * π * I * ⟪ξ, m⟫) • 𝓕 f ξ`. -/
theorem fourier_lineDerivOp_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] (f : 𝓢(V, E)) (m ξ : V) :
    𝓕 (∂_{m} f) ξ = (2 * Real.pi * Complex.I * ⟪ξ, m⟫) • 𝓕 f ξ := by
  have : (inner ℝ · m).HasTemperateGrowth := ((innerSL ℝ).flip m).hasTemperateGrowth
  rw [fourier_lineDerivOp_eq]
  simp only [smulLeftCLM_apply_apply this, smul_apply]
  simp only [mul_smul, Complex.coe_smul]

open LineDeriv in
/-- The Fourier transform of the partial derivative in the coordinate direction `ν` of
`EuclideanSpace ℝ ι`: `𝓕 (∂_{single ν 1} f) κ = 2 * π * I * κ ν * 𝓕 f κ`. -/
theorem fourier_lineDerivOp_single_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : 𝓢(EuclideanSpace ℝ ι, ℂ)) (ν : ι) (κ : EuclideanSpace ℝ ι) :
    𝓕 (∂_{EuclideanSpace.single ν (1 : ℝ)} f) κ = 2 * Real.pi * Complex.I * κ ν * 𝓕 f κ := by
  simp [fourier_lineDerivOp_apply, EuclideanSpace.inner_single_right]

end SchwartzMap
