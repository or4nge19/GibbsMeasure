/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Probability.Moments.CovarianceBilin
public import Mathlib.Probability.Distributions.Gaussian.Fernique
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

**The integrability premises** (the research note RS10 §6.2): a map of quadratic growth
(`integrable_of_norm_le_mul_norm_sq`, (6.7)) and `V • C` for `V` of cubic growth
(`integrable_smul_of_abs_le`, (6.8)–(6.10)) are integrable; for a centred Gaussian
(`IsGaussian.memLp_id`) the response jet is then `responseJet_vertex_eq_of_isGaussian`.
`integral_map_eq_of_intertwine` is the change of variables of RS10 (8.12).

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

/-! ### The integrability premises (research note RS10 (6.7), (6.10)) -/

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
/-- **A map of quadratic growth is integrable** against a measure with finite second moments
(RS10 (6.7): `q = h C̃^{(2)}` is homogeneous quadratic). -/
theorem integrable_of_norm_le_mul_norm_sq {G : Type*} [NormedAddCommGroup G]
    (hμ : MemLp id 2 μ) {f : E → G} (hf : AEStronglyMeasurable f μ) {K : ℝ}
    (hK : ∀ z, ‖f z‖ ≤ K * ‖z‖ ^ 2) : Integrable f μ := by
  have h2 : Integrable (fun z : E ↦ ‖id z‖ ^ 2) μ := hμ.integrable_norm_pow (p := 2) (by norm_num)
  exact (h2.const_mul K).mono' hf (ae_of_all _ fun z ↦ by simpa using hK z)

/-- **A vertex of cubic growth paired with a linear map is integrable** against a finite measure
with finite fourth moments (RS10 (6.8)–(6.10): `|V₁(B)| ≤ K₁ ‖B‖ + K₃ ‖B‖³`, the cubic part
coming from the cubic action coefficient). -/
theorem integrable_smul_of_abs_le [IsFiniteMeasure μ] (hμ : MemLp id 4 μ) {V : E → ℝ}
    (hV : AEStronglyMeasurable V μ) {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℝ F']
    (C : E →L[ℝ] F') {K₁ K₃ : ℝ} (hK : ∀ z, |V z| ≤ K₁ * ‖z‖ + K₃ * ‖z‖ ^ 3) :
    Integrable (fun z ↦ V z • C z) μ := by
  have h2 : Integrable (fun z : E ↦ ‖id z‖ ^ 2) μ :=
    (hμ.mono_exponent (p := 2) (by norm_num)).integrable_norm_pow (p := 2) (by norm_num)
  have h4 : Integrable (fun z : E ↦ ‖id z‖ ^ 4) μ := hμ.integrable_norm_pow (p := 4) (by norm_num)
  refine ((h2.const_mul (‖C‖ * K₁)).add (h4.const_mul (‖C‖ * K₃))).mono'
    (hV.smul (C.continuous.comp_aestronglyMeasurable aestronglyMeasurable_id))
    (ae_of_all _ fun z ↦ ?_)
  have hpos : 0 ≤ K₁ * ‖z‖ + K₃ * ‖z‖ ^ 3 := (abs_nonneg _).trans (hK z)
  simp only [id, norm_smul, Real.norm_eq_abs]
  calc |V z| * ‖C z‖ ≤ (K₁ * ‖z‖ + K₃ * ‖z‖ ^ 3) * (‖C‖ * ‖z‖) :=
        mul_le_mul (hK z) (C.le_opNorm z) (norm_nonneg _) hpos
    _ = ‖C‖ * K₁ * ‖z‖ ^ 2 + ‖C‖ * K₃ * ‖z‖ ^ 4 := by ring

/-- **The Gaussian response jet of a second-order vertex** (RS10 §6.2): for a centred Gaussian
measure (finite moments of every order, `IsGaussian.memLp_id`), a continuous `q` of quadratic
growth and a measurable `V` of cubic growth, the integrability premises of
`ProbabilityTheory.responseJet_vertex_eq` hold, and the response jet is
`½ Tr (H 𝒢) - ⟪g, w₁⟫ + ⟪g, w₂⟫`. -/
theorem responseJet_vertex_eq_of_isGaussian [IsGaussian μ] (hc : ∫ z, z ∂μ = 0)
    (C : E →L[ℝ] F) (g : F) (H : F →L[ℝ] F) {q : F → F} (hqc : Continuous q) {K : ℝ}
    (hqK : ∀ w, ‖q w‖ ≤ K * ‖w‖ ^ 2) {V : E → ℝ} (hV : AEStronglyMeasurable V μ) {K₁ K₃ : ℝ}
    (hVK : ∀ z, |V z| ≤ K₁ * ‖z‖ + K₃ * ‖z‖ ^ 3) :
    MeasureTheory.responseJet μ (fun z ↦ ⟪g, C z⟫) (fun z ↦ 2⁻¹ * ⟪H (C z), C z⟫ - ⟪g, q (C z)⟫) V =
      2⁻¹ * LinearMap.trace ℝ F
          (H ∘L (C ∘L covarianceOperator μ ∘L ContinuousLinearMap.adjoint C)).toLinearMap -
        ⟪g, ∫ z, q (C z) ∂μ⟫ + ⟪g, ∫ z, V z • C z ∂μ⟫ := by
  have h2 := IsGaussian.memLp_two_id (μ := μ)
  have hq : Integrable (fun z ↦ q (C z)) μ :=
    integrable_of_norm_le_mul_norm_sq h2 (hqc.comp C.continuous).aestronglyMeasurable
      (K := max K 0 * ‖C‖ ^ 2) fun z ↦ by
        calc ‖q (C z)‖ ≤ K * ‖C z‖ ^ 2 := hqK _
          _ ≤ max K 0 * ‖C z‖ ^ 2 :=
              mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
          _ ≤ max K 0 * (‖C‖ * ‖z‖) ^ 2 := mul_le_mul_of_nonneg_left
              (pow_le_pow_left₀ (norm_nonneg _) (C.le_opNorm z) 2) (le_max_right _ _)
          _ = max K 0 * ‖C‖ ^ 2 * ‖z‖ ^ 2 := by ring
  exact responseJet_vertex_eq h2 hc C g H hq
    (integrable_smul_of_abs_le (IsGaussian.memLp_id μ 4 (by norm_num)) hV C hVK)

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
/-- **Covariance of an expectation under an intertwined change of variables** (RS10 (8.12)): if
`f'(r B) = R (f B)`, then `∫ f' d(r_* μ) = R ∫ f dμ`; with `(r_u)_* μ_W = μ_{W^u}` this is the
gauge covariance `w_i(W^u) = R_u w_i(W)` of the two gradient vectors. -/
theorem integral_map_eq_of_intertwine {E' G G' : Type*} [MeasurableSpace E']
    [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G] [NormedAddCommGroup G']
    [NormedSpace ℝ G'] [CompleteSpace G'] {r : E → E'} (hr : AEMeasurable r μ) {f : E → G}
    {f' : E' → G'} (R : G →L[ℝ] G') (hf : Integrable f μ)
    (hf' : AEStronglyMeasurable f' (μ.map r)) (hff : ∀ B, f' (r B) = R (f B)) :
    ∫ B', f' B' ∂(μ.map r) = R (∫ B, f B ∂μ) := by
  rw [integral_map hr hf']
  simp_rw [hff]
  exact R.integral_comp_comm hf

end ProbabilityTheory
