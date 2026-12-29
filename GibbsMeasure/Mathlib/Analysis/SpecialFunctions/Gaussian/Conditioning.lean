/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.SpecialFunctions.Gaussian.MultivariateComplex
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Algebra.Order.Star.Real

/-!
# Gaussian conditioning with a complex covariance and a complex coupling

For a complex symmetric matrix `O` with positive definite real part and `J : ι → ℂ`,
`I(O, J) = ∫_{ℝ^ι} exp (-(1/2) Bᵀ O B + Jᵀ B) dB` (`Matrix.gaussianIntegral`). The **conditional
Gaussian data** (`ConditionalGaussianData I J`) are a covariance `C` on the field coordinates `I`
and a coupling `Γ : ℂ^J → ℂ^I` to auxiliary real coordinates `J`. Their density is
```
Θ_{C,Γ}(X, B) = I(C⁻¹, 0)⁻¹ (2π)^{-#J/2}
    exp (-(1/2) |X|² - (1/2) Bᵀ C⁻¹ B - Bᵀ Γ X - (1/2) Xᵀ Γᵀ C Γ X)
```
and the conditioning integral of `F : ℝ^I → ℂ` is `𝔍(C, Γ)[F] = ∫_X ∫_B Θ_{C,Γ}(X, B) F(B)`. This
is YM3_main (ethanwsussman/Yang--Mills-LLM-experiment, `YM3/YM3_main.tex` at `5d883a6`)
L35165–35211: (II-19-65) and (II-19-83). The root `det^{1/2}(C⁻¹/2π)` of (II-19-83) is
`I(C⁻¹, 0)⁻¹`, "the unique holomorphic square root of `det(O/2π)` which is positive for real
positive `O`" (L35184–35187); here it is the integral itself, so no branch of a scalar square root
is chosen (`gaussianIntegral_zero_sq_mul_det` identifies its square).

`𝔍` is the iterated Bochner integral of the source; it is the source value "when the integral of
the modulus is finite" (L35210–35211): `ConditioningDefined` records the source hypotheses on
`C` (symmetric, invertible, `Re C⁻¹ > 0`, L35196–35198) and the integrability of the joint
density times `F`, under which `𝔍` is the joint integral (`conditioningIntegral_eq_integral_prod`);
`conditioningDefined_one_zero` is its witness.

* `Matrix.gaussianIntegral_eq_mul_cexp`, `Matrix.gaussianIntegral_zero_sq_mul_det`: (II-19-65),
  `I(O, J) = I(O, 0) e^{Jᵀ O⁻¹ J / 2}` and `I(O, 0)² det(O/2π) = 1`;
* `Matrix.gaussianIntegral_of_isEmpty`: in dimension zero the integral is one (L35192);
* `ConditionalGaussianData.integral_density`: `∫_B Θ_{C,Γ}(X, B) dB = (2π)^{-#J/2} e^{-|X|²/2}`;
* `ConditionalGaussianData.conditioningIntegral_one`: `𝔍(C, Γ)[1] = 1` (the normalisation
  `∫ dμ_C = 1` of L35188–35193 for the joint density).
-/

@[expose] public section

noncomputable section

open MeasureTheory Complex Matrix
open scoped Real

namespace Matrix

variable {ι : Type*} [Fintype ι]

/-- **The complex Gaussian integral** `I(O, J) = ∫_{ℝ^ι} exp (-(1/2) Bᵀ O B + Jᵀ B) dB`
(YM3_main L35165–35170), the real vector `B` entering through `ofReal ∘ B`. -/
def gaussianIntegral (O : Matrix ι ι ℂ) (J : ι → ℂ) : ℂ :=
  ∫ B : ι → ℝ, cexp (-(1 / 2) * ((ofReal ∘ B) ⬝ᵥ O *ᵥ (ofReal ∘ B)) + J ⬝ᵥ (ofReal ∘ B))

theorem gaussianIntegral_zero (O : Matrix ι ι ℂ) :
    gaussianIntegral O 0 =
      ∫ B : ι → ℝ, cexp (-(1 / 2) * ((ofReal ∘ B) ⬝ᵥ O *ᵥ (ofReal ∘ B))) := by
  simp [gaussianIntegral]

variable [DecidableEq ι] {O : Matrix ι ι ℂ}

/-- **(II-19-65), second identity**: `I(O, J) = I(O, 0) e^{Jᵀ O⁻¹ J / 2}` for a complex symmetric
`O` with positive definite real part. -/
theorem gaussianIntegral_eq_mul_cexp (hO : O.IsSymm) (hre : (O.map re).PosDef) (J : ι → ℂ) :
    gaussianIntegral O J = gaussianIntegral O 0 * cexp ((1 / 2) * (J ⬝ᵥ O⁻¹ *ᵥ J)) := by
  rw [gaussianIntegral_zero]
  exact integral_cexp_neg_half_dotProduct_mulVec_add_dotProduct hO hre J

/-- **(II-19-65), first identity**: `I(O, 0)² det(O/2π) = 1`; so `I(O, 0)⁻¹` is a square root of
`det(O/2π)`. -/
theorem gaussianIntegral_zero_sq_mul_det (hO : O.IsSymm) (hre : (O.map re).PosDef) :
    gaussianIntegral O 0 ^ 2 * ((2 * π : ℂ)⁻¹ • O).det = 1 := by
  have hdet := (isUnit_det_of_isSymm_of_posDef_map_re hO hre).ne_zero
  have hπ : (2 * π : ℂ) ≠ 0 := by exact_mod_cast Real.two_pi_pos.ne'
  rw [gaussianIntegral_zero, integral_cexp_neg_half_dotProduct_mulVec_sq hO hre, det_smul,
    inv_pow]
  field_simp

omit [DecidableEq ι] in
/-- The complex Gaussian integral does not vanish. -/
theorem gaussianIntegral_zero_ne_zero (hO : O.IsSymm) (hre : (O.map re).PosDef) :
    gaussianIntegral O 0 ≠ 0 := by
  rw [gaussianIntegral_zero]
  exact integral_cexp_neg_half_dotProduct_mulVec_ne_zero hO hre

omit [DecidableEq ι] in
/-- **In dimension zero the Gaussian integral is one** (YM3_main L35192). -/
theorem gaussianIntegral_of_isEmpty [IsEmpty ι] (O : Matrix ι ι ℂ) (J : ι → ℂ) :
    gaussianIntegral O J = 1 := by
  have : Unique (ι → ℝ) := Pi.uniqueOfIsEmpty _
  rw [gaussianIntegral, integral_unique, measureReal_def, volume_pi, Measure.pi_univ]
  simp [dotProduct]

end Matrix

/-- **Conditional Gaussian data** (YM3_main L35196–35199): a covariance `C` on the field
coordinates `I` and a coupling `Γ : ℂ^J → ℂ^I` to the auxiliary coordinates `J`. The fields are
operators; the source hypotheses on them are the predicate `ConditioningDefined`. -/
structure ConditionalGaussianData (I J : Type*) where
  /-- The covariance `C`. -/
  covariance : Matrix I I ℂ
  /-- The coupling `Γ`. -/
  coupling : Matrix I J ℂ

namespace ConditionalGaussianData

variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I]

/-- **The conditional Gaussian density** (YM3_main (II-19-83), L35200–35207):
`Θ_{C,Γ}(X, B) = I(C⁻¹, 0)⁻¹ (2π)^{-#J/2}
  exp (-(1/2) |X|² - (1/2) Bᵀ C⁻¹ B - Bᵀ Γ X - (1/2) Xᵀ Γᵀ C Γ X)`;
the factor `det^{1/2}(C⁻¹) (2π)^{-#I/2}` of the source is the root `I(C⁻¹, 0)⁻¹` (L35207–35208). -/
def density (G : ConditionalGaussianData I J) (X : J → ℝ) (B : I → ℝ) : ℂ :=
  (Matrix.gaussianIntegral G.covariance⁻¹ 0)⁻¹ * ((√((2 * π) ^ Fintype.card J) : ℝ) : ℂ)⁻¹ *
    cexp (-(1 / 2) * ((ofReal ∘ X) ⬝ᵥ (ofReal ∘ X)) -
      (1 / 2) * ((ofReal ∘ B) ⬝ᵥ G.covariance⁻¹ *ᵥ (ofReal ∘ B)) -
      (ofReal ∘ B) ⬝ᵥ G.coupling *ᵥ (ofReal ∘ X) -
      (1 / 2) * ((G.coupling *ᵥ (ofReal ∘ X)) ⬝ᵥ G.covariance *ᵥ (G.coupling *ᵥ (ofReal ∘ X))))

/-- **The conditioning integral** `𝔍(C, Γ)[F] = ∫_{ℝ^J} ∫_{ℝ^I} Θ_{C,Γ}(X, B) F(B) dB dX`
(YM3_main L35209–35211). -/
def conditioningIntegral (G : ConditionalGaussianData I J) (F : (I → ℝ) → ℂ) : ℂ :=
  ∫ X : J → ℝ, ∫ B : I → ℝ, G.density X B * F B

/-- **The domain of the conditioning integral** (YM3_main L35196–35211): `C` is symmetric and
invertible, `Re C⁻¹` is positive definite, and the modulus of the joint density times `F` is
integrable on `ℝ^J × ℝ^I`. -/
def ConditioningDefined (G : ConditionalGaussianData I J) (F : (I → ℝ) → ℂ) : Prop :=
  G.covariance.IsSymm ∧ IsUnit G.covariance.det ∧ (G.covariance⁻¹.map re).PosDef ∧
    Integrable fun q : (J → ℝ) × (I → ℝ) ↦ G.density q.1 q.2 * F q.2

/-- On its domain the conditioning integral is the joint integral. -/
theorem conditioningIntegral_eq_integral_prod {G : ConditionalGaussianData I J}
    {F : (I → ℝ) → ℂ} (h : G.ConditioningDefined F) :
    G.conditioningIntegral F = ∫ q : (J → ℝ) × (I → ℝ), G.density q.1 q.2 * F q.2 := by
  have hi := h.2.2.2
  rw [Measure.volume_eq_prod] at hi ⊢
  exact (integral_prod _ hi).symm

/-- **The field marginal of the density**: for `C` symmetric and invertible with `Re C⁻¹`
positive definite, `∫_B Θ_{C,Γ}(X, B) dB = (2π)^{-#J/2} e^{-|X|²/2}` (completion of the square,
(II-19-65) at `O = C⁻¹`, `J = -Γ X`). -/
theorem integral_density {G : ConditionalGaussianData I J} (hC : G.covariance.IsSymm)
    (hu : IsUnit G.covariance.det) (hre : (G.covariance⁻¹.map re).PosDef) (X : J → ℝ) :
    ∫ B : I → ℝ, G.density X B =
      ((√((2 * π) ^ Fintype.card J) : ℝ) : ℂ)⁻¹ *
        cexp (-(1 / 2) * ((ofReal ∘ X) ⬝ᵥ (ofReal ∘ X))) := by
  have hI0 := Matrix.gaussianIntegral_zero_ne_zero hC.inv hre
  obtain ⟨v, hv⟩ : ∃ v, G.coupling *ᵥ (ofReal ∘ X) = v := ⟨_, rfl⟩
  obtain ⟨I0, hI⟩ : ∃ z, Matrix.gaussianIntegral G.covariance⁻¹ 0 = z := ⟨_, rfl⟩
  obtain ⟨s, hs⟩ : ∃ z : ℂ, ((√((2 * π) ^ Fintype.card J) : ℝ) : ℂ) = z := ⟨_, rfl⟩
  obtain ⟨a, ha⟩ : ∃ z, -(1 / 2) * ((ofReal ∘ X) ⬝ᵥ (ofReal ∘ X)) = z := ⟨_, rfl⟩
  rw [hI] at hI0
  have hpt : ∀ B : I → ℝ, G.density X B =
      I0⁻¹ * s⁻¹ * cexp (a - (1 / 2) * (v ⬝ᵥ G.covariance *ᵥ v)) *
        cexp (-(1 / 2) * ((ofReal ∘ B) ⬝ᵥ G.covariance⁻¹ *ᵥ (ofReal ∘ B)) +
          (-v) ⬝ᵥ (ofReal ∘ B)) := by
    intro B
    rw [density, hv, hI, hs, ha, mul_assoc _ (cexp _), ← Complex.exp_add, neg_dotProduct,
      dotProduct_comm v (ofReal ∘ B)]
    congr 2
    ring
  rw [hs, ha]
  simp_rw [hpt]
  rw [integral_const_mul, ← Matrix.gaussianIntegral,
    Matrix.gaussianIntegral_eq_mul_cexp hC.inv hre, Matrix.nonsing_inv_nonsing_inv _ hu, hI,
    neg_dotProduct, mulVec_neg, dotProduct_neg, neg_neg]
  calc _ = s⁻¹ * (I0⁻¹ * I0) * (cexp (a - (1 / 2) * (v ⬝ᵥ G.covariance *ᵥ v)) *
        cexp (1 / 2 * (v ⬝ᵥ G.covariance *ᵥ v))) := by ring
    _ = s⁻¹ * cexp a := by
      rw [inv_mul_cancel₀ hI0, mul_one, ← Complex.exp_add]
      congr 2
      ring

/-- **The conditioning integral of one is one** (YM3_main L35188–35193, `∫ dμ_C = 1`, for the
joint density): `𝔍(C, Γ)[1] = 1` for `C` symmetric and invertible with `Re C⁻¹` positive
definite. -/
theorem conditioningIntegral_one {G : ConditionalGaussianData I J} (hC : G.covariance.IsSymm)
    (hu : IsUnit G.covariance.det) (hre : (G.covariance⁻¹.map re).PosDef) :
    G.conditioningIntegral (fun _ ↦ 1) = 1 := by
  classical
  have hs : (√((2 * π) ^ Fintype.card J) : ℝ) ≠ 0 :=
    (Real.sqrt_pos.2 (pow_pos Real.two_pi_pos _)).ne'
  have hX : ∀ X : J → ℝ, cexp (-(1 / 2) * ((ofReal ∘ X) ⬝ᵥ (ofReal ∘ X))) =
      ((Real.exp (-(1 / 2) * (X ⬝ᵥ (1 : Matrix J J ℝ) *ᵥ X)) : ℝ) : ℂ) := by
    intro X
    rw [one_mulVec, Complex.ofReal_exp]
    congr 1
    simp [dotProduct]
  have hint : ∫ X : J → ℝ, ((Real.exp (-(1 / 2) * (X ⬝ᵥ (1 : Matrix J J ℝ) *ᵥ X)) : ℝ) : ℂ) =
      ((√((2 * π) ^ Fintype.card J) : ℝ) : ℂ) := by
    have h1 := Matrix.PosDef.integral_exp_neg_half_dotProduct_mulVec (ι := J)
      (A := (1 : Matrix J J ℝ)) Matrix.PosDef.one
    rw [det_one, div_one] at h1
    rw [integral_complex_ofReal, h1]
  simp only [conditioningIntegral, mul_one, integral_density hC hu hre, hX]
  rw [integral_const_mul, hint]
  exact inv_mul_cancel₀ (by exact_mod_cast hs)

/-- **Witness of the domain**: the standard data `C = 1`, `Γ = 0` with `F = 1` lie in the domain
of the conditioning integral. -/
theorem conditioningDefined_one_zero :
    (⟨1, 0⟩ : ConditionalGaussianData I J).ConditioningDefined fun _ ↦ 1 := by
  classical
  have hreI : ((1 : Matrix I I ℂ).map re).PosDef := by
    rw [Matrix.map_one _ Complex.zero_re Complex.one_re]; exact Matrix.PosDef.one
  have hreJ : ((1 : Matrix J J ℂ).map re).PosDef := by
    rw [Matrix.map_one _ Complex.zero_re Complex.one_re]; exact Matrix.PosDef.one
  have hgI : Integrable fun x : I → ℝ ↦ cexp (-(1 / 2) * ((ofReal ∘ x) ⬝ᵥ (ofReal ∘ x))) := by
    simpa using integrable_cexp_neg_half_dotProduct_mulVec_add_dotProduct hreI 0
  have hgJ : Integrable fun x : J → ℝ ↦ cexp (-(1 / 2) * ((ofReal ∘ x) ⬝ᵥ (ofReal ∘ x))) := by
    simpa using integrable_cexp_neg_half_dotProduct_mulVec_add_dotProduct hreJ 0
  refine ⟨isSymm_one, by simp, by simpa using hreI, ?_⟩
  have hfun : (fun q : (J → ℝ) × (I → ℝ) ↦
      (⟨1, 0⟩ : ConditionalGaussianData I J).density q.1 q.2 * 1) = fun q ↦
      ((Matrix.gaussianIntegral (1 : Matrix I I ℂ)⁻¹ 0)⁻¹ *
        ((√((2 * π) ^ Fintype.card J) : ℝ) : ℂ)⁻¹) *
      (cexp (-(1 / 2) * ((ofReal ∘ q.1) ⬝ᵥ (ofReal ∘ q.1))) *
        cexp (-(1 / 2) * ((ofReal ∘ q.2) ⬝ᵥ (ofReal ∘ q.2)))) := by
    funext q
    simp only [density, mul_one, inv_one, one_mulVec, zero_mulVec, dotProduct_zero, mul_zero,
      sub_zero, ← Complex.exp_add]
    congr 2
    ring
  rw [hfun, Measure.volume_eq_prod]
  exact (hgJ.mul_prod hgI).const_mul _

end ConditionalGaussianData
