/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
public import GibbsMeasure.Mathlib.Analysis.Fourier.FourProduct
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.Calculus.ContDiff.Bounds

/-!
# The vertex field `iγ·a` and weighted integrability on the conserved hyperplane

Let `γ : ι → F →L[ℂ] F` be operators on a complex normed space `F` (for instance a Clifford
family) and `a : ι → 𝓢(V, ℝ)` a real Schwartz vector potential.

* **The vertex field.** `SchwartzMap.vertexField γ : (ι → 𝓢(V, ℝ)) →L[ℝ] 𝓢(V, F →L[ℂ] F)` is
  the operator field `iγ·a`: `vertexField γ a x = ∑ μ, (I * a μ x) • γ μ`
  (`SchwartzMap.vertexField_apply`, `SchwartzMap.coe_vertexField`). It is the sum over `μ` of
  the complexified components `ofRealCLM (a μ)` postcomposed with `z ↦ z • (I • γ μ)`
  (`SchwartzMap.vertexField_eq_sum`), so its Fourier transform is
  `𝓕 (vertexField γ a) κ = ∑ μ, (I * 𝓕 (ofRealCLM (a μ)) κ) • γ μ`
  (`SchwartzMap.fourier_vertexField_apply`).
* **Derivatives in `L¹`.** `∫ ‖Dʲ (iγ·a)‖ ≤ ∑_μ ‖γ_μ‖ ∫ ‖Dʲ a_μ‖`
  (`SchwartzMap.integral_norm_iteratedFDeriv_vertexField_le`).
* **Symmetries of the values.** An operator anticommuting with every `γ_μ` anticommutes with
  `vertexField γ a x` (`SchwartzMap.mul_vertexField_apply`); for self-adjoint `γ_μ` on a Hilbert
  space the values are skew-adjoint (`SchwartzMap.adjoint_vertexField_apply`).
* **Derivatives.** On `EuclideanSpace ℝ ι`, for real `f`,
  `𝓕 (ofRealCLM (∂_{single ν 1} f)) κ = 2 * π * I * κ ν * 𝓕 (ofRealCLM f) κ`
  (`SchwartzMap.fourier_ofRealCLM_lineDerivOp_single_apply`). The identification
  `∂_{m} f x = fderiv ℝ f x m` is Mathlib's `SchwartzMap.lineDerivOp_apply_eq_fderiv` (`rfl`).
* **Weighted integrability on the conserved hyperplane.** For Schwartz maps
  `G : Fin 4 → 𝓢(V, E)` and `m : ℕ`,
  `z ↦ (1 + ‖z.1‖ + ‖z.2.1‖ + ‖z.2.2‖) ^ m * ∏ l, ‖G l (conservedLegs z l)‖` is integrable for
  `μ ⊗ μ ⊗ μ` (`SchwartzMap.integrable_one_add_norm_pow_mul_prod_conservedLegs`): the weight is
  at most `(1 + ‖z.1‖) ^ m * (1 + ‖z.2.1‖) ^ m * (1 + ‖z.2.2‖) ^ m`, the fourth leg is bounded
  by the seminorm `SchwartzMap.seminorm ℝ 0 0 (G 3)`, and each weighted free leg is integrable
  (`SchwartzMap.integrable_one_add_norm_pow_mul`).

## Searches

Mathlib `d13f23b7` has no operator field built from a vector potential and a family of
operators. The carrier's `ContinuousLinearMap.cliffordDot` (`DiracResolvent`) is the pointwise
contraction `∑ ξ_μ γ_μ` with a vector, not a Schwartz field, and the carrier's
`SchwartzMap.integrable_prod_fourier_conservedLegs` (`FourProduct`) is the unweighted
integrability of a product of Fourier transforms. Searched Mathlib and the carrier for
`vertexField`, `cliffordField`, `postcompCLM`, `conservedLegs` with `integrable`,
`fourier_lineDerivOp`: no weighted or operator-field statement.
-/

@[expose] public section

open MeasureTheory FourierTransform LineDeriv

namespace SchwartzMap

section Vertex

variable {ι V F : Type*} [Fintype ι] [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup F] [NormedSpace ℂ F]

/-- **The vertex field** `iγ·a`: `x ↦ ∑ μ, (I * a μ x) • γ μ` for a real Schwartz vector
potential `a`, as a continuous real-linear map of `a`. -/
noncomputable def vertexField (γ : ι → F →L[ℂ] F) :
    (ι → 𝓢(V, ℝ)) →L[ℝ] 𝓢(V, F →L[ℂ] F) :=
  ∑ μ, (postcompCLM (ContinuousLinearMap.toSpanSingleton ℝ (Complex.I • γ μ))).comp
    (ContinuousLinearMap.proj μ)

theorem vertexField_apply (γ : ι → F →L[ℂ] F) (a : ι → 𝓢(V, ℝ)) (x : V) :
    vertexField γ a x = ∑ μ, (Complex.I * (a μ x : ℂ)) • γ μ := by
  simp only [vertexField, sum_apply, ContinuousLinearMap.coe_comp, Function.comp_apply,
    ContinuousLinearMap.proj_apply, postcompCLM_apply, ContinuousLinearMap.toSpanSingleton_apply]
  refine Finset.sum_congr rfl fun μ _ ↦ ?_
  rw [← Complex.coe_smul, smul_smul, mul_comm]

theorem coe_vertexField (γ : ι → F →L[ℂ] F) (a : ι → 𝓢(V, ℝ)) :
    (vertexField γ a : V → F →L[ℂ] F) = fun x ↦ ∑ μ, (Complex.I * (a μ x : ℂ)) • γ μ :=
  funext (vertexField_apply γ a)

/-- The vertex field is the sum of the complexified components postcomposed with the
complex-linear maps `z ↦ z • (I • γ μ)`. -/
theorem vertexField_eq_sum (γ : ι → F →L[ℂ] F) (a : ι → 𝓢(V, ℝ)) :
    vertexField γ a = ∑ μ, (ofRealCLM (a μ)).postcompCLM
      (ContinuousLinearMap.toSpanSingleton ℂ (Complex.I • γ μ)) := by
  ext x : 1
  rw [vertexField_apply, sum_apply]
  refine Finset.sum_congr rfl fun μ _ ↦ ?_
  rw [postcompCLM_apply, ContinuousLinearMap.toSpanSingleton_apply, ofRealCLM_apply, smul_smul,
    mul_comm]

/-- An operator anticommuting with every `γ_μ` anticommutes with the values of `iγ·a`. -/
theorem mul_vertexField_apply {γ : ι → F →L[ℂ] F} {U : F →L[ℂ] F}
    (hUγ : ∀ μ, U * γ μ = -(γ μ * U)) (a : ι → 𝓢(V, ℝ)) (x : V) :
    U * vertexField γ a x = -(vertexField γ a x * U) := by
  simp only [vertexField_apply, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_neg_distrib,
    mul_smul_comm, smul_mul_assoc, hUγ, smul_neg]

end Vertex

section VertexAdjoint

open scoped InnerProduct

variable {ι V F : Type*} [Fintype ι] [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

/-- For self-adjoint `γ_μ` and real `a`, the values of `iγ·a` are skew-adjoint. -/
theorem adjoint_vertexField_apply {γ : ι → F →L[ℂ] F} (hγ : ∀ μ, (γ μ)† = γ μ)
    (a : ι → 𝓢(V, ℝ)) (x : V) : (vertexField γ a x)† = -vertexField γ a x := by
  simp only [vertexField_apply, map_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun μ _ ↦ ?_
  rw [LinearIsometryEquiv.map_smulₛₗ, hγ, map_mul, Complex.conj_I, Complex.conj_ofReal,
    neg_mul, neg_smul]

end VertexAdjoint

section VertexFourier

variable {ι V F : Type*} [Fintype ι] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]

/-- **The Fourier transform of the vertex field**:
`𝓕 (iγ·a) κ = ∑ μ, (I * 𝓕 (a μ) κ) • γ μ`. -/
theorem fourier_vertexField_apply (γ : ι → F →L[ℂ] F) (a : ι → 𝓢(V, ℝ)) (κ : V) :
    𝓕 (vertexField γ a : V → F →L[ℂ] F) κ =
      ∑ μ, (Complex.I * 𝓕 (ofRealCLM (a μ) : V → ℂ) κ) • γ μ := by
  rw [← fourier_coe, vertexField_eq_sum, ← fourierCLM_apply (R := ℂ), map_sum, sum_apply]
  refine Finset.sum_congr rfl fun μ _ ↦ ?_
  rw [fourierCLM_apply, fourier_postcompCLM_apply, ContinuousLinearMap.toSpanSingleton_apply,
    smul_smul, mul_comm, fourier_coe]

end VertexFourier

section Deriv

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The Fourier transform of the complexified partial derivative in the coordinate direction `ν`
of `EuclideanSpace ℝ ι`: `𝓕 (∂_ν f) κ = 2 * π * I * κ ν * 𝓕 f κ` for a real Schwartz map `f`. -/
theorem fourier_ofRealCLM_lineDerivOp_single_apply (f : 𝓢(EuclideanSpace ℝ ι, ℝ)) (ν : ι)
    (κ : EuclideanSpace ℝ ι) :
    𝓕 (ofRealCLM (∂_{EuclideanSpace.single ν (1 : ℝ)} f)) κ =
      2 * Real.pi * Complex.I * κ ν * 𝓕 (ofRealCLM f) κ := by
  rw [← lineDerivOp_ofRealCLM, fourier_lineDerivOp_single_apply]

end Deriv

section Weighted

variable {V E : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [MeasurableSpace V]
  [BorelSpace V] [SecondCountableTopology V] [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Weighted integrability on the conserved hyperplane**: for Schwartz maps `G l`, the product
`∏ l, ‖G l (conservedLegs z l)‖` times the weight `(1 + ‖z.1‖ + ‖z.2.1‖ + ‖z.2.2‖) ^ m` is
integrable for `μ ⊗ μ ⊗ μ`. -/
theorem integrable_one_add_norm_pow_mul_prod_conservedLegs (μ : Measure V)
    [μ.HasTemperateGrowth] [SFinite μ] (G : Fin 4 → 𝓢(V, E)) (m : ℕ) :
    Integrable (fun z : V × V × V ↦
      (1 + ‖z.1‖ + ‖z.2.1‖ + ‖z.2.2‖) ^ m * ∏ l, ‖G l (conservedLegs z l)‖)
      (μ.prod (μ.prod μ)) := by
  have h := (((G 0).integrable_one_add_norm_pow_mul μ m).mul_prod
    (((G 1).integrable_one_add_norm_pow_mul μ m).mul_prod
      ((G 2).integrable_one_add_norm_pow_mul μ m))).mul_const (SchwartzMap.seminorm ℝ 0 0 (G 3))
  simp only [Fin.prod_univ_four, conservedLegs_zero, conservedLegs_one, conservedLegs_two,
    conservedLegs_three]
  refine h.mono' (Continuous.aestronglyMeasurable (by fun_prop))
    (Filter.Eventually.of_forall fun z ↦ ?_)
  rw [Real.norm_of_nonneg (by positivity)]
  have hw : (1 + ‖z.1‖ + ‖z.2.1‖ + ‖z.2.2‖) ^ m ≤
      (1 + ‖z.1‖) ^ m * ((1 + ‖z.2.1‖) ^ m * (1 + ‖z.2.2‖) ^ m) := by
    rw [← mul_pow, ← mul_pow]
    gcongr
    have h₁ := norm_nonneg z.1
    have h₂ := norm_nonneg z.2.1
    have h₃ := norm_nonneg z.2.2
    nlinarith [mul_nonneg h₁ h₂, mul_nonneg h₂ h₃, mul_nonneg h₁ h₃,
      mul_nonneg (mul_nonneg h₁ h₂) h₃]
  have h₄ := (G 3).norm_le_seminorm ℝ (-(z.1 + z.2.1 + z.2.2))
  calc (1 + ‖z.1‖ + ‖z.2.1‖ + ‖z.2.2‖) ^ m *
        (‖G 0 z.1‖ * ‖G 1 z.2.1‖ * ‖G 2 z.2.2‖ * ‖G 3 (-(z.1 + z.2.1 + z.2.2))‖)
      ≤ (1 + ‖z.1‖) ^ m * ((1 + ‖z.2.1‖) ^ m * (1 + ‖z.2.2‖) ^ m) *
        (‖G 0 z.1‖ * ‖G 1 z.2.1‖ * ‖G 2 z.2.2‖ * SchwartzMap.seminorm ℝ 0 0 (G 3)) := by
        gcongr
    _ = _ := by ring

end Weighted

section VertexDeriv

variable {ι V F : Type*} [Fintype ι] [NormedAddCommGroup V] [NormedSpace ℝ V]
  [MeasurableSpace V] [BorelSpace V] [SecondCountableTopology V]
  [NormedAddCommGroup F] [NormedSpace ℂ F]

/-- `∫ ‖Dʲ (iγ·a)‖ ≤ ∑_μ ‖γ_μ‖ ∫ ‖Dʲ a_μ‖`. -/
theorem integral_norm_iteratedFDeriv_vertexField_le (μ' : Measure V) [μ'.HasTemperateGrowth]
    (γ : ι → F →L[ℂ] F) (a : ι → 𝓢(V, ℝ)) (j : ℕ) :
    ∫ x, ‖iteratedFDeriv ℝ j (vertexField γ a) x‖ ∂μ' ≤
      ∑ μ, ‖γ μ‖ * ∫ x, ‖iteratedFDeriv ℝ j (a μ) x‖ ∂μ' := by
  have e : ⇑(vertexField γ a) =
      fun x ↦ ∑ μ, (ContinuousLinearMap.toSpanSingleton ℝ (Complex.I • γ μ) ∘ (a μ)) x := by
    funext x
    simp [vertexField]
  have hpt : ∀ x, ‖iteratedFDeriv ℝ j (vertexField γ a) x‖ ≤
      ∑ μ, ‖γ μ‖ * ‖iteratedFDeriv ℝ j (a μ) x‖ := by
    intro x
    rw [e, iteratedFDeriv_fun_sum_apply fun μ _ ↦
      (((ContinuousLinearMap.toSpanSingleton ℝ _).contDiff.comp ((a μ).smooth ⊤)).of_le
        (mod_cast le_top)).contDiffAt]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun μ _ ↦ ?_)
    refine ((ContinuousLinearMap.toSpanSingleton ℝ (Complex.I • γ μ)).norm_iteratedFDeriv_comp_left
      ((a μ).smooth ⊤).contDiffAt (mod_cast le_top)).trans_eq ?_
    rw [ContinuousLinearMap.norm_toSpanSingleton, norm_smul, Complex.norm_I, one_mul]
  have hint : ∀ μ, Integrable (fun x ↦ ‖iteratedFDeriv ℝ j (a μ) x‖) μ' := fun μ ↦ by
    simpa using (a μ).integrable_pow_mul_iteratedFDeriv μ' 0 j
  calc ∫ x, ‖iteratedFDeriv ℝ j (vertexField γ a) x‖ ∂μ'
      ≤ ∫ x, ∑ μ, ‖γ μ‖ * ‖iteratedFDeriv ℝ j (a μ) x‖ ∂μ' :=
        integral_mono_of_nonneg (Filter.Eventually.of_forall fun x ↦ norm_nonneg _)
          (integrable_finsetSum _ fun μ _ ↦ (hint μ).const_mul _) (Filter.Eventually.of_forall hpt)
    _ = _ := by
        rw [integral_finsetSum _ fun μ _ ↦ (hint μ).const_mul _]
        simp_rw [integral_const_mul]

end VertexDeriv

end SchwartzMap
