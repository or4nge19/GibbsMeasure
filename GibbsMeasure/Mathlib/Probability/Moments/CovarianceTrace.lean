/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Probability.Moments.CovarianceBilin
public import Mathlib.Analysis.InnerProductSpace.Trace
public import GibbsMeasure.Mathlib.Probability.Moments.LogIntegralReadout

/-!
# The expectation of a quadratic form, and the half trace of a second-order vertex

For a measure `μ` with finite second moments on a finite-dimensional real inner product space,
the expectation of a quadratic form is a trace against the (uncentred) covariance operator:
`∫ ⟪T z, z⟫ dμ = Tr (T Σ)`, `Σ = covarianceOperator μ` (`integral_inner_apply_self_eq_trace`).
Pushed forward by a linear map `C`, the covariance of `C z` is `C Σ C†`
(`integral_inner_apply_comp_eq_trace`).

**The half-trace identity of a second-order vertex** (`integral_vertex_add_covariance_eq`): let
`μ` be centred with finite second moments, and let a vertex have the Taylor coefficients
`S¹(z) = ⟪g, C z⟫`, `S²(z) = ½ ⟪H (C z), C z⟫ - ⟪g, q (C z)⟫` in a source-strength parameter
(`g` the gradient, `H` the Hessian, `q` the second-order part of the change of variables). Then
for every `V` with `z ↦ V z • C z` integrable,
`E S² + Cov (S¹, V) = ½ Tr (H 𝒢) - ⟪g, w₁⟫ + ⟪g, w₂⟫`, with `𝒢 = C Σ C†` the covariance of
`C z`, `w₁ = E q (C z)` and `w₂ = E V(z) C z`. This is [CA] §10.6, Lemma half-trace (a), at the
generality of any centred measure with second moments: there `μ` is Bałaban's Gaussian measure
`dμ_{C^{(j)}}` of covariance `C^{(j)} = (C† Δ^{(j)} C)⁻¹` (T. Bałaban, CMP 109 (1987), (2.5),
(1.5)), `𝒢 = 𝒢_P^{(j+1)}(W)`, `g = ∇𝒮_j`, `H = ∇²𝒮_j` at the critical point `V^{(j)}(W)` of
CMP 109 (2.2)–(2.3), `q = h C̃^{(2)}` and `V = V_rem^{[1]}`.

Searched (pin `d13f23b7`): Mathlib has `ProbabilityTheory.covarianceOperator` with
`covarianceOperator_inner` and `LinearMap.trace_eq_sum_inner`, but not the trace form of the
expectation of a quadratic form.

## References

* [CA] *Theorem 0: complete account*, §10.6, Lemma (the one-loop number as a half trace) (a).
* T. Bałaban, *Renormalization group approach to lattice gauge field theories. I*, Comm. Math.
  Phys. 109 (1987), 249–301, (1.5), (2.2)–(2.5).
-/

@[expose] public section

open MeasureTheory InnerProductSpace
open scoped RealInnerProductSpace

namespace ProbabilityTheory

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E}

omit [MeasurableSpace E] [BorelSpace E] in
/-- A quadratic form in an orthonormal basis: `⟪T z, z⟫ = ∑ᵢ ⟪bᵢ, z⟫ ⟪T† bᵢ, z⟫`. -/
theorem inner_apply_self_eq_sum {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ E)
    (T : E →L[ℝ] E) (z : E) :
    ⟪T z, z⟫ = ∑ i, ⟪b i, z⟫ * ⟪ContinuousLinearMap.adjoint T (b i), z⟫ := by
  rw [← b.sum_inner_mul_inner (T z) z]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_left, real_inner_comm (T z) (b i)]
  ring

omit [BorelSpace E] in
/-- A quadratic form is integrable against a measure with finite second moments. -/
theorem integrable_inner_apply_self (hμ : MemLp id 2 μ) (T : E →L[ℝ] E) :
    Integrable (fun z ↦ ⟪T z, z⟫) μ := by
  set b := stdOrthonormalBasis ℝ E
  simp_rw [inner_apply_self_eq_sum b T]
  exact integrable_finsetSum _ fun i _ ↦
    MemLp.integrable_mul (hμ.const_inner _) (hμ.const_inner _)

/-- **The expectation of a quadratic form is a trace against the covariance**:
`∫ ⟪T z, z⟫ dμ = Tr (T Σ)`, `Σ` the uncentred covariance operator of `μ`. -/
theorem integral_inner_apply_self_eq_trace (hμ : MemLp id 2 μ) (T : E →L[ℝ] E) :
    ∫ z, ⟪T z, z⟫ ∂μ = LinearMap.trace ℝ E (T ∘L covarianceOperator μ).toLinearMap := by
  set b := stdOrthonormalBasis ℝ E
  rw [LinearMap.trace_eq_sum_inner _ b]
  simp_rw [inner_apply_self_eq_sum b T]
  rw [integral_finsetSum _ fun i _ ↦
    MemLp.integrable_mul (hμ.const_inner _) (hμ.const_inner _)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← covarianceOperator_inner hμ, ContinuousLinearMap.adjoint_inner_right, real_inner_comm]
  rfl

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

/-- **The covariance of a linear image**: `∫ ⟪H (C z), C z⟫ dμ = Tr (H C Σ C†)`. -/
theorem integral_inner_apply_comp_eq_trace (hμ : MemLp id 2 μ) (C : E →L[ℝ] F)
    (H : F →L[ℝ] F) :
    ∫ z, ⟪H (C z), C z⟫ ∂μ = LinearMap.trace ℝ F
      (H ∘L (C ∘L covarianceOperator μ ∘L ContinuousLinearMap.adjoint C)).toLinearMap := by
  have h := integral_inner_apply_self_eq_trace hμ (ContinuousLinearMap.adjoint C ∘L H ∘L C)
  have e (z : E) : ⟪(ContinuousLinearMap.adjoint C ∘L H ∘L C) z, z⟫ = ⟪H (C z), C z⟫ := by
    simp [ContinuousLinearMap.adjoint_inner_left]
  simp_rw [e] at h
  rw [h]
  have e1 : ((ContinuousLinearMap.adjoint C ∘L H ∘L C) ∘L covarianceOperator μ).toLinearMap =
      (ContinuousLinearMap.adjoint C).toLinearMap ∘ₗ
        (H ∘L C ∘L covarianceOperator μ).toLinearMap := rfl
  have e2 : (H ∘L (C ∘L covarianceOperator μ ∘L ContinuousLinearMap.adjoint C)).toLinearMap =
      (H ∘L C ∘L covarianceOperator μ).toLinearMap ∘ₗ
        (ContinuousLinearMap.adjoint C).toLinearMap := rfl
  rw [e1, e2, LinearMap.trace_comp_comm']

/-- **The half-trace identity of a second-order vertex** ([CA] §10.6, Lemma half-trace (a)):
for a centred measure with finite second moments, a vertex with Taylor coefficients
`S¹(z) = ⟪g, C z⟫` and `S²(z) = ½ ⟪H (C z), C z⟫ - ⟪g, q (C z)⟫`, and `V` with `V` and
`V • C` integrable (`V` need not be integrable: `E S¹ = 0`),
`E S² + Cov (S¹, V) = ½ Tr (H 𝒢) - ⟪g, E q (C z)⟫ + ⟪g, E V(z) C z⟫`, `𝒢 = C Σ C†`. -/
theorem integral_vertex_add_covariance_eq [IsProbabilityMeasure μ] (hμ : MemLp id 2 μ)
    (hc : ∫ z, z ∂μ = 0) (C : E →L[ℝ] F) (g : F) (H : F →L[ℝ] F) {q : F → F}
    (hq : Integrable (fun z ↦ q (C z)) μ) {V : E → ℝ}
    (hVC : Integrable (fun z ↦ V z • C z) μ) :
    ∫ z, (2⁻¹ * ⟪H (C z), C z⟫ - ⟪g, q (C z)⟫) ∂μ +
        (∫ z, ⟪g, C z⟫ * V z ∂μ - (∫ z, ⟪g, C z⟫ ∂μ) * ∫ z, V z ∂μ) =
      2⁻¹ * LinearMap.trace ℝ F
          (H ∘L (C ∘L covarianceOperator μ ∘L ContinuousLinearMap.adjoint C)).toLinearMap -
        ⟪g, ∫ z, q (C z) ∂μ⟫ + ⟪g, ∫ z, V z • C z ∂μ⟫ := by
  have hid : Integrable (fun z : E ↦ z) μ := hμ.integrable one_le_two
  have hC : Integrable (fun z ↦ C z) μ := C.integrable_comp hid
  have hS1 : ∫ z, ⟪g, C z⟫ ∂μ = 0 := by
    rw [integral_inner hC, C.integral_comp_comm hid, hc, map_zero, inner_zero_right]
  have hS1V : ∫ z, ⟪g, C z⟫ * V z ∂μ = ⟪g, ∫ z, V z • C z ∂μ⟫ := by
    rw [← integral_inner hVC]
    refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
    simp only [inner_smul_right]
    ring
  have hHC : Integrable (fun z ↦ ⟪H (C z), C z⟫) μ := by
    have h := integrable_inner_apply_self hμ (ContinuousLinearMap.adjoint C ∘L H ∘L C)
    refine h.congr (ae_of_all _ fun z ↦ ?_)
    simp [ContinuousLinearMap.adjoint_inner_left]
  rw [integral_sub (hHC.const_mul _) (hq.const_inner g), integral_const_mul,
    integral_inner_apply_comp_eq_trace hμ C H, integral_inner hq, hS1, hS1V]
  ring

/-- **The Gaussian response jet of a second-order vertex** (RS7 (8.8), [CA] Lemma half-trace
(a) in the form read by the cut-free number): the response jet of `S¹ = ⟪g, C z⟫`,
`S² = ½ ⟪H (C z), C z⟫ - ⟪g, q (C z)⟫` and `V` is `½ Tr (H 𝒢) - ⟪g, w₁⟩ + ⟪g, w₂⟩`. -/
theorem responseJet_vertex_eq [IsProbabilityMeasure μ] (hμ : MemLp id 2 μ)
    (hc : ∫ z, z ∂μ = 0) (C : E →L[ℝ] F) (g : F) (H : F →L[ℝ] F) {q : F → F}
    (hq : Integrable (fun z ↦ q (C z)) μ) {V : E → ℝ}
    (hVC : Integrable (fun z ↦ V z • C z) μ) :
    MeasureTheory.responseJet μ (fun z ↦ ⟪g, C z⟫) (fun z ↦ 2⁻¹ * ⟪H (C z), C z⟫ - ⟪g, q (C z)⟫) V =
      2⁻¹ * LinearMap.trace ℝ F
          (H ∘L (C ∘L covarianceOperator μ ∘L ContinuousLinearMap.adjoint C)).toLinearMap -
        ⟪g, ∫ z, q (C z) ∂μ⟫ + ⟪g, ∫ z, V z • C z ∂μ⟫ := by
  rw [MeasureTheory.responseJet]
  exact integral_vertex_add_covariance_eq hμ hc C g H hq hVC

end ProbabilityTheory
