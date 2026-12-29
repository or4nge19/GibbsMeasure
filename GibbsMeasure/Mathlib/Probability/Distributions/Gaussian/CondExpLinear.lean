/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Probability.Distributions.Gaussian.Fernique
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.ConditionalExpectation

/-!
# The standard Gaussian conditioned on a linear observation

For the standard Gaussian `stdGaussian E` of a finite-dimensional real inner product space and
a continuous linear observation `T : E → F`, the conditional expectation of the identity given
`σ(T)` is the orthogonal projection onto `(ker T)ᗮ`
(`ProbabilityTheory.condExp_comap_stdGaussian`), and more generally that of a continuous linear
observable `A` is `A ∘ P_{(ker T)ᗮ}` (`ProbabilityTheory.condExp_comp_comap_stdGaussian`).

**Proof.** With `P = P_{(ker T)ᗮ}`, `x = P x + P^⊥ x`. The component `P x` is a function of
`T x`, `P = S ∘ T` for a linear left inverse `S` of `T` on `(ker T)ᗮ`
(`LinearMap.exists_leftInverse_of_injective`), so it is its own conditional expectation. The
component `P^⊥ x` lies in `ker T`; it is uncorrelated with `T x` (`⟪P^⊥ a, T* b⟫ = ⟪T P^⊥ a, b⟫ =
0`), hence independent of it (`HasGaussianLaw.indepFun_of_covariance_inner`), so its
conditional expectation is its mean `0`.

* `ProbabilityTheory.integral_inner_mul_inner_stdGaussian`: `∫ ⟪u, x⟫ ⟪v, x⟫ = ⟪u, v⟫`, the
  covariance of the conditioned field (`covarianceBilin_stdGaussian`).

Searched: Mathlib at the pin (`condExp_indep_eq`, `condExp_of_stronglyMeasurable`,
`ContinuousLinearMap.comp_condExp_comm`, `covarianceBilin_stdGaussian`,
`HasGaussianLaw.indepFun_of_covariance_inner`; no conditional expectation of a Gaussian given a
linear map); carrier `Gaussian/CondExp` (regression of one real coordinate,
`IsGaussianProcess.exists_condExp_eq_affine`) and `Gaussian/LinearConstraint` (the conditional
law of `multivariateGaussian` given `Q x` for `Q S Qᵀ` invertible, as a disintegration).
-/

@[expose] public section

open MeasureTheory
open scoped RealInnerProductSpace

namespace ProbabilityTheory

variable {E F G : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F] [NormedAddCommGroup G]
  [NormedSpace ℝ G] [CompleteSpace G]

/-- **The covariance of the standard Gaussian**: `∫ ⟪u, x⟫ ⟪v, x⟫ = ⟪u, v⟫`. -/
theorem integral_inner_mul_inner_stdGaussian (u v : E) :
    ∫ x, ⟪u, x⟫ * ⟪v, x⟫ ∂(stdGaussian E) = ⟪u, v⟫ := by
  have h := covarianceBilin_apply_eq_cov (μ := stdGaussian E) (IsGaussian.memLp_two_id) u v
  rw [covarianceBilin_stdGaussian, innerSL_apply_apply] at h
  rw [h, covariance]
  have hm : ∀ w : E, ∫ x, ⟪w, x⟫ ∂(stdGaussian E) = 0 := fun w ↦ by
    have h₀ := integral_inner (𝕜 := ℝ) (IsGaussian.integrable_id (μ := stdGaussian E)) w
    simp only [id] at h₀
    rw [h₀, integral_id_stdGaussian, inner_zero_right]
  simp only [hm, sub_zero]

omit [MeasurableSpace E] [BorelSpace E] [MeasurableSpace F] [BorelSpace F] in
/-- The observation `T` restricted to `(ker T)ᗮ` has a linear left inverse: `S (T x) = P x`. -/
theorem exists_comp_eq_starProjection_orthogonal_ker (T : E →L[ℝ] F) :
    ∃ S : F →L[ℝ] E, ∀ x, S (T x) = (LinearMap.ker (T : E →ₗ[ℝ] F))ᗮ.starProjection x := by
  set K := (LinearMap.ker (T : E →ₗ[ℝ] F))ᗮ
  have hinj : LinearMap.ker ((T : E →ₗ[ℝ] F) ∘ₗ K.subtype) = ⊥ := by
    refine LinearMap.ker_eq_bot'.2 fun x hx ↦ ?_
    have hxk : (x : E) ∈ LinearMap.ker (T : E →ₗ[ℝ] F) := hx
    have hxK : (x : E) ∈ K := x.2
    exact Subtype.ext (Submodule.inf_orthogonal_eq_bot _ |>.le ⟨hxk, hxK⟩)
  obtain ⟨g, hg⟩ := LinearMap.exists_leftInverse_of_injective _ hinj
  refine ⟨LinearMap.toContinuousLinearMap (K.subtype ∘ₗ g), fun x ↦ ?_⟩
  have hdec := Submodule.starProjection_add_starProjection_orthogonal (K := K) x
  have hKK : Kᗮ = LinearMap.ker (T : E →ₗ[ℝ] F) := Submodule.orthogonal_orthogonal _
  have hker : T (Kᗮ.starProjection x) = 0 :=
    hKK.le (Submodule.starProjection_apply_mem Kᗮ x)
  have hTx : T x = T (K.starProjection x) := by
    conv_lhs => rw [← hdec]
    rw [map_add, hker, add_zero]
  set v : K := ⟨K.starProjection x, Submodule.starProjection_apply_mem K x⟩
  have hv : K.starProjection x = K.subtype v := rfl
  have hgv : g (T (K.subtype v)) = v := by
    have h := LinearMap.congr_fun hg v
    simp only [LinearMap.comp_apply, LinearMap.id_apply] at h
    exact h
  simp only [LinearMap.coe_toContinuousLinearMap', LinearMap.comp_apply]
  rw [hTx, hv]
  exact congrArg K.subtype hgv

/-- **The standard Gaussian conditioned on a linear observation, for a linear observable**:
`𝔼[A x | T x] = A (P_{(ker T)ᗮ} x)` almost surely. -/
theorem condExp_comp_comap_stdGaussian (T : E →L[ℝ] F) (A : E →L[ℝ] G) :
    (stdGaussian E)[fun x ↦ A x | MeasurableSpace.comap T inferInstance] =ᵐ[stdGaussian E]
      fun x ↦ A ((LinearMap.ker (T : E →ₗ[ℝ] F))ᗮ.starProjection x) := by
  set K := (LinearMap.ker (T : E →ₗ[ℝ] F))ᗮ with hK
  set P := K.starProjection
  set R := Kᗮ.starProjection
  have hm : MeasurableSpace.comap T inferInstance ≤ (inferInstance : MeasurableSpace E) :=
    T.continuous.measurable.comap_le
  have hint : Integrable (id : E → E) (stdGaussian E) := IsGaussian.integrable_id
  have hAP : Integrable (fun x ↦ A (P x)) (stdGaussian E) :=
    (A.comp P).integrable_comp hint
  have hAR : Integrable (fun x ↦ A (R x)) (stdGaussian E) :=
    (A.comp R).integrable_comp hint
  have hsplit : (fun x ↦ A x) = (fun x ↦ A (P x)) + fun x ↦ A (R x) := by
    funext x
    rw [Pi.add_apply, ← map_add, Submodule.starProjection_add_starProjection_orthogonal (K := K)]
  -- the projected part is a function of `T x`
  obtain ⟨S, hS⟩ := exists_comp_eq_starProjection_orthogonal_ker T
  have hPmeas : StronglyMeasurable[MeasurableSpace.comap T inferInstance] fun x ↦ A (P x) := by
    have e : (fun x ↦ A (P x)) = (fun y ↦ A (S y)) ∘ T := by
      funext x
      simp only [Function.comp_apply, hS]
      rfl
    rw [e]
    have hT : StronglyMeasurable[MeasurableSpace.comap T inferInstance] T :=
      (Measurable.of_comap_le le_rfl).stronglyMeasurable
    exact (A.comp S).continuous.comp_stronglyMeasurable hT
  have hP : (stdGaussian E)[fun x ↦ A (P x) | MeasurableSpace.comap T inferInstance] =
      fun x ↦ A (P x) := condExp_of_stronglyMeasurable hm hPmeas hAP
  -- the orthogonal part is independent of `T x`
  have hind : IndepFun R T (stdGaussian E) := by
    have hG : HasGaussianLaw (fun x ↦ (R x, T x)) (stdGaussian E) :=
      (IsGaussian.hasGaussianLaw_id (μ := stdGaussian E)).map_fun (R.prod T)
    refine hG.indepFun_of_covariance_inner fun a b ↦ ?_
    have e₁ : (fun x ↦ ⟪a, R x⟫) = fun x ↦ ⟪R a, x⟫ := funext fun x ↦
      (Submodule.inner_starProjection_left_eq_right Kᗮ a x).symm
    have e₂ : (fun x ↦ ⟪b, T x⟫) = fun x ↦ ⟪ContinuousLinearMap.adjoint T b, x⟫ :=
      funext fun x ↦ (ContinuousLinearMap.adjoint_inner_left T x b).symm
    rw [e₁, e₂, ← covarianceBilin_apply_eq_cov IsGaussian.memLp_two_id,
      covarianceBilin_stdGaussian, innerSL_apply_apply, ContinuousLinearMap.adjoint_inner_right]
    have hmem : R a ∈ Kᗮ := Submodule.starProjection_apply_mem _ _
    rw [hK, Submodule.orthogonal_orthogonal] at hmem
    rw [show T (R a) = 0 from hmem, inner_zero_left]
  have hRmeas : StronglyMeasurable[MeasurableSpace.comap R inferInstance] fun x ↦ A (R x) :=
    A.continuous.comp_stronglyMeasurable (Measurable.of_comap_le le_rfl).stronglyMeasurable
  have hR := condExp_indep_eq (μ := stdGaussian E) R.continuous.measurable.comap_le hm hRmeas
    ((IndepFun_iff_Indep R T _).1 hind)
  have hmean : ∫ x, A (R x) ∂(stdGaussian E) = 0 := by
    have h₀ := (A.comp R).integral_comp_comm hint
    simp only [id, ContinuousLinearMap.comp_apply] at h₀
    rw [h₀, integral_id_stdGaussian, map_zero, map_zero]
  rw [hsplit]
  filter_upwards [condExp_add hAP hAR (MeasurableSpace.comap T inferInstance), hR] with x h₁ h₂
  rw [h₁, Pi.add_apply, hP, h₂, hmean, add_zero]

/-- `condExp_comp_comap_stdGaussian` for a subspace `W` known to be `(ker T)ᗮ`. -/
theorem condExp_comp_comap_stdGaussian_of_eq (T : E →L[ℝ] F) (A : E →L[ℝ] G)
    {W : Submodule ℝ E} [W.HasOrthogonalProjection]
    (hW : (LinearMap.ker (T : E →ₗ[ℝ] F))ᗮ = W) :
    (stdGaussian E)[fun x ↦ A x | MeasurableSpace.comap T inferInstance] =ᵐ[stdGaussian E]
      fun x ↦ A (W.starProjection x) := by
  subst hW
  exact condExp_comp_comap_stdGaussian T A

/-- **The standard Gaussian conditioned on a linear observation**:
`𝔼[x | T x] = P_{(ker T)ᗮ} x` almost surely. -/
theorem condExp_comap_stdGaussian (T : E →L[ℝ] F) :
    (stdGaussian E)[id | MeasurableSpace.comap T inferInstance] =ᵐ[stdGaussian E]
      (LinearMap.ker (T : E →ₗ[ℝ] F))ᗮ.starProjection :=
  condExp_comp_comap_stdGaussian T (ContinuousLinearMap.id ℝ E)

end ProbabilityTheory
