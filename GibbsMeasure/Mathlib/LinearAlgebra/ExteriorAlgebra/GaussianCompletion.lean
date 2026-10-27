/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.LinearAlgebra.ExteriorAlgebra.GaussianCovarianceNorm
public import GibbsMeasure.Mathlib.LinearAlgebra.ExteriorAlgebra.GaussianAnalytic

/-!
# Normalized Grassmann Gaussians and Gaussian completion

For a matrix `D` with `det D ≠ 0`, the normalized Grassmann Gaussian of covariance `D⁻¹` is
`gaussianExpectation D x = (det D)⁻¹ ∫ e^{-ψ̄ D ψ} x`; it integrates `1` to `1`
(`gaussianExpectation_one`). The **Berezin density** of a quadratic action `A` and an even
interaction `V`, relative to a reference matrix `D₀` and with scalar exponent `c`, is

  `berezinDensity D₀ A c V = (det D₀)⁻¹ e^c ∫ e^{-ψ̄ A ψ} e^V`.

Its exponential is taken in the even Grassmann algebra with unit weights; it does not depend on
the weights (`WeightedEven.reweight_exp`, `WeightedEven.val_exp_reweight`: the same element
normed with other weights, `WeightedEven.reweight`), so the density is estimated at any weight.

* `berezinDensity_eq_mul_gaussianExpectation` (**Gaussian completion**): for any `D` with
  `det D ≠ 0`, `berezinDensity D₀ A c V = e^c (det D / det D₀) 𝔼_{D⁻¹}[e^{-ψ̄ (A - D) ψ + V}]`
  (`exp_gaussianForm_mul_val_exp_eq`);
* `berezinDensity_eq_mul_one_add`: it is `e^c (det D / det D₀) (1 + r)` for the normalized
  remainder `r = (det D)⁻¹ ∫ e^{-ψ̄ A ψ} e^V - 1`, which
  `norm_berezin_exp_gaussianForm_mul_exp_div_det_sub_one_le` bounds at any weight;
* `continuousOn_berezin_exp_gaussianForm_mul_val`, `continuousOn_berezinDensity`: joint
  continuity in the matrices, the scalar and the interaction (the Berezin integral is linear in
  the interaction, which ranges over a finite-dimensional space, and polynomial in the matrix).
-/

@[expose] public section

noncomputable section

open Module Matrix Finset

namespace ExteriorAlgebra

namespace WeightedEven

variable {M I : Type*} [AddCommGroup M] [Module ℂ M] [Fintype I] [LinearOrder I]
  (b : Module.Basis I ℂ M)

instance fact_one_pos : Fact (∀ i : I, 0 < (1 : I → ℝ) i) := ⟨fun _ ↦ one_pos⟩

/-- The same even element, normed with the weights `w'` instead of `w`. -/
def reweight (w w' : I → ℝ) : WeightedEven b w ≃ₐ[ℂ] WeightedEven b w' :=
  AlgEquiv.refl (A₁ := WeightedEven b w)

omit [Fintype I] [LinearOrder I] in
@[simp]
theorem val_reweight (w w' : I → ℝ) (x : WeightedEven b w) :
    val b w' (reweight b w w' x) = val b w x := rfl

theorem continuous_reweight (w w' : I → ℝ) [Fact (∀ i, 0 < w i)] [Fact (∀ i, 0 < w' i)] :
    Continuous (reweight b w w') :=
  (reweight b w w').toLinearMap.continuous_of_finiteDimensional

/-- **The exponential of an even Grassmann element does not depend on the weights** of the norm:
reweighting is a continuous algebra map. -/
theorem reweight_exp (w w' : I → ℝ) [Fact (∀ i, 0 < w i)] [Fact (∀ i, 0 < w' i)]
    (x : WeightedEven b w) :
    reweight b w w' (NormedSpace.exp x) = NormedSpace.exp (reweight b w w' x) := by
  let : NormedAlgebra ℚ (WeightedEven b w) := NormedAlgebra.restrictScalars ℚ ℂ _
  let : NormedAlgebra ℚ (WeightedEven b w') := NormedAlgebra.restrictScalars ℚ ℂ _
  exact NormedSpace.map_exp (reweight b w w') (continuous_reweight b w w') x

theorem val_exp_reweight (w w' : I → ℝ) [Fact (∀ i, 0 < w i)] [Fact (∀ i, 0 < w' i)]
    (x : WeightedEven b w) :
    val b w' (NormedSpace.exp (reweight b w w' x)) = val b w (NormedSpace.exp x) := by
  rw [← reweight_exp, val_reweight]

end WeightedEven

variable {κ : Type*} [Fintype κ] [LinearOrder κ] [DecidableEq κ]

omit [DecidableEq κ] in
/-- The quadratic form `-ψ̄ D ψ` as an element of the even Grassmann algebra with weights `w`. -/
def WeightedEven.gaussianFormEven (w : κ ×ₗ Fin 2 → ℝ) (D : Matrix κ κ ℂ) :
    WeightedEven (Pi.basisFun ℂ (κ ×ₗ Fin 2)) w :=
  ⟨gaussianForm D, mem_even_of_mem_exteriorPower_two (gaussianForm_mem_exteriorPower _)⟩

omit [DecidableEq κ] in
@[simp]
theorem WeightedEven.val_gaussianFormEven (w : κ ×ₗ Fin 2 → ℝ) (D : Matrix κ κ ℂ) :
    WeightedEven.val _ w (WeightedEven.gaussianFormEven w D) = gaussianForm D := rfl

/-- **The normalized Grassmann Gaussian of covariance `D⁻¹`**:
`𝔼_{D⁻¹}[x] = (det D)⁻¹ ∫ e^{-ψ̄ D ψ} x`. -/
def gaussianExpectation (D : Matrix κ κ ℂ) (x : ExteriorAlgebra ℂ (κ ×ₗ Fin 2 → ℂ)) : ℂ :=
  berezin (Pi.basisFun ℂ (κ ×ₗ Fin 2)) (IsNilpotent.exp (gaussianForm D) * x) / D.det

/-- The normalized Gaussian integrates `1` to `1`. -/
theorem gaussianExpectation_one {D : Matrix κ κ ℂ} (hD : D.det ≠ 0) :
    gaussianExpectation D 1 = 1 := by
  rw [gaussianExpectation, mul_one, berezin_exp_gaussianForm]
  convert div_self hD

/-- **The Berezin density** `(det D₀)⁻¹ e^c ∫ e^{-ψ̄ A ψ} e^V` of the quadratic action `A` and
the even interaction `V`, relative to the reference matrix `D₀`. -/
def berezinDensity (D₀ A : Matrix κ κ ℂ) (c : ℂ)
    (V : WeightedEven (Pi.basisFun ℂ (κ ×ₗ Fin 2)) 1) : ℂ :=
  (D₀.det)⁻¹ * Complex.exp c * berezin (Pi.basisFun ℂ (κ ×ₗ Fin 2))
    (IsNilpotent.exp (gaussianForm A) * WeightedEven.val _ _ (NormedSpace.exp V))

variable {w : κ ×ₗ Fin 2 → ℝ} [Fact (∀ q, 0 < w q)]

/-- The Berezin density at any weight: `e^c (det D / det D₀)` times the `D`-normalized integral. -/
theorem berezinDensity_eq_mul_div (D₀ A D : Matrix κ κ ℂ) (hD : D.det ≠ 0)
    (c : ℂ) (V : WeightedEven (Pi.basisFun ℂ (κ ×ₗ Fin 2)) 1) :
    berezinDensity D₀ A c V = Complex.exp c * (D.det / D₀.det) *
      (berezin (Pi.basisFun ℂ (κ ×ₗ Fin 2)) (IsNilpotent.exp (gaussianForm A) *
        WeightedEven.val _ w (NormedSpace.exp (WeightedEven.reweight _ 1 w V))) / D.det) := by
  rw [berezinDensity, WeightedEven.val_exp_reweight]
  by_cases h₀ : D₀.det = 0
  · simp [h₀]
  · field_simp

/-- **Gaussian completion**: relative to any `D` with `det D ≠ 0`,
`(det D₀)⁻¹ e^c ∫ e^{-ψ̄ A ψ} e^V = e^c (det D / det D₀) 𝔼_{D⁻¹}[e^{-ψ̄ (A - D) ψ + V}]`. -/
theorem berezinDensity_eq_mul_gaussianExpectation (D₀ A D : Matrix κ κ ℂ) (hD : D.det ≠ 0)
    (c : ℂ) (V : WeightedEven (Pi.basisFun ℂ (κ ×ₗ Fin 2)) 1) :
    berezinDensity D₀ A c V = Complex.exp c * (D.det / D₀.det) *
      gaussianExpectation D (WeightedEven.val _ w (NormedSpace.exp
        (WeightedEven.gaussianFormEven w (A - D) + WeightedEven.reweight _ 1 w V))) := by
  rw [berezinDensity_eq_mul_div D₀ A D hD c V (w := w), gaussianExpectation,
    WeightedEven.exp_gaussianForm_mul_val_exp_eq A D]
  rfl

/-- The Berezin density is `e^c (det D / det D₀) (1 + r)` for the normalized remainder `r`, with
`‖r‖ ≤ exp (∑ ‖(A - D)ᵢⱼ‖ w̄ᵢ wⱼ + ‖V‖_w) - 1` whenever the rows of `D⁻¹` have weighted sums at
most `w` on unbarred generators and the barred weights are at least one. -/
theorem berezinDensity_eq_mul_one_add (D₀ A D : Matrix κ κ ℂ) (hD : IsUnit D.det)
    (hrow : ∀ j, ∑ k, ‖D⁻¹ j k‖ ≤ w (toLex (j, 0)))
    (hbar : ∀ j, 1 ≤ w (toLex (j, 1))) (c : ℂ)
    (V : WeightedEven (Pi.basisFun ℂ (κ ×ₗ Fin 2)) 1) :
    ∃ r : ℂ, berezinDensity D₀ A c V = Complex.exp c * (D.det / D₀.det) * (1 + r) ∧
      ‖r‖ ≤ Real.exp ((∑ i, ∑ j, ‖(A - D) i j‖ * (w (toLex (i, 1)) * w (toLex (j, 0)))) +
        ‖WeightedEven.reweight (Pi.basisFun ℂ (κ ×ₗ Fin 2)) 1 w V‖) - 1 := by
  refine ⟨berezin (Pi.basisFun ℂ (κ ×ₗ Fin 2)) (IsNilpotent.exp (gaussianForm A) *
      WeightedEven.val _ w (NormedSpace.exp (WeightedEven.reweight _ 1 w V))) / D.det - 1, ?_, ?_⟩
  · rw [berezinDensity_eq_mul_div D₀ A D hD.ne_zero c V (w := w), add_sub_cancel]
  · convert WeightedEven.norm_berezin_exp_gaussianForm_mul_exp_div_det_sub_one_le A D
      (by convert hD) (by convert hrow) hbar (WeightedEven.reweight _ 1 w V) using 5

/-! ### Continuity -/

omit [DecidableEq κ] in
/-- The Berezin integral `∫ e^{-ψ̄ A ψ} x` is jointly continuous in the matrix `A` and in the even
interaction `x`. -/
theorem continuousOn_berezin_exp_gaussianForm_mul_val {Θ : Type*} [TopologicalSpace Θ]
    {S : Set Θ} {A : Θ → Matrix κ κ ℂ} {x : Θ → WeightedEven (Pi.basisFun ℂ (κ ×ₗ Fin 2)) w}
    (hA : ∀ i j, ContinuousOn (fun θ ↦ A θ i j) S) (hx : ContinuousOn x S) :
    ContinuousOn (fun θ ↦ berezin (Pi.basisFun ℂ (κ ×ₗ Fin 2))
      (IsNilpotent.exp (gaussianForm (A θ)) * WeightedEven.val _ _ (x θ))) S := by
  let B := Module.finBasis ℂ (WeightedEven (Pi.basisFun ℂ (κ ×ₗ Fin 2)) w)
  have hexp (θ : Θ) : berezin (Pi.basisFun ℂ (κ ×ₗ Fin 2))
        (IsNilpotent.exp (gaussianForm (A θ)) * WeightedEven.val _ _ (x θ)) =
      ∑ i, B.repr (x θ) i * berezin (Pi.basisFun ℂ (κ ×ₗ Fin 2))
        (IsNilpotent.exp (gaussianForm (A θ)) * WeightedEven.val _ _ (B i)) := by
    conv_lhs => rw [← B.sum_repr (x θ)]
    simp only [map_sum, map_smul, Finset.mul_sum, Algebra.mul_smul_comm, smul_eq_mul]
  have hcoord (i : Fin (Module.finrank ℂ (WeightedEven (Pi.basisFun ℂ (κ ×ₗ Fin 2)) w))) :
      ContinuousOn (fun θ ↦ B.repr (x θ) i) S :=
    ((B.coord i).continuous_of_finiteDimensional).comp_continuousOn hx
  have hmat (y : ExteriorAlgebra ℂ (κ ×ₗ Fin 2 → ℂ)) :
      ContinuousOn (fun θ ↦ berezin (Pi.basisFun ℂ (κ ×ₗ Fin 2))
        (IsNilpotent.exp (gaussianForm (A θ)) * y)) S := by
    have hdiff := differentiable_berezin_exp_gaussianForm_mul (E := κ → κ → ℂ)
      (D := fun e ↦ Matrix.of e)
      (fun i j ↦ differentiable_pi.1 (differentiable_pi.1 differentiable_id i) j) y
    have hcont : ContinuousOn (fun θ ↦ (fun i j ↦ A θ i j : κ → κ → ℂ)) S :=
      continuousOn_pi.2 fun i ↦ continuousOn_pi.2 fun j ↦ hA i j
    exact hdiff.continuous.comp_continuousOn hcont
  exact (continuousOn_finsetSum _ fun i _ ↦ (hcoord i).mul (hmat _)).congr fun θ _ ↦ hexp θ

/-- **Joint continuity of the Berezin density** in the action, the scalar and the interaction. -/
theorem continuousOn_berezinDensity {Θ : Type*} [TopologicalSpace Θ] {S : Set Θ}
    (D₀ : Matrix κ κ ℂ) {A : Θ → Matrix κ κ ℂ} {c : Θ → ℂ}
    {V : Θ → WeightedEven (Pi.basisFun ℂ (κ ×ₗ Fin 2)) 1}
    (hA : ∀ i j, ContinuousOn (fun θ ↦ A θ i j) S) (hc : ContinuousOn c S)
    (hV : ContinuousOn V S) :
    ContinuousOn (fun θ ↦ berezinDensity D₀ (A θ) (c θ) (V θ)) S := by
  have hexp : ContinuousOn (fun θ ↦ NormedSpace.exp (V θ)) S :=
    continuous_iff_continuousAt.2 (fun y ↦ (NormedSpace.exp_analytic (𝕂 := ℂ) y).continuousAt)
      |>.comp_continuousOn hV
  exact (continuousOn_const.mul (Complex.continuous_exp.comp_continuousOn hc)).mul
    (continuousOn_berezin_exp_gaussianForm_mul_val hA hexp)

end ExteriorAlgebra
