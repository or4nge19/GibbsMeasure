/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.LinearAlgebra.Matrix.ConstrainedMinimizer
public import GibbsMeasure.Mathlib.Probability.Distributions.Gaussian.Density
public import GibbsMeasure.Mathlib.Probability.Moments.Covariance
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
public import Mathlib.Probability.Kernel.CondDistrib

/-!
# Gaussian measures under a linear map, and conditioning on a linear constraint

For the Gaussian measure `N(μ, S) = ProbabilityTheory.multivariateGaussian μ S` on
`EuclideanSpace ℝ ι` (`S` positive semidefinite) and a matrix `Q : Matrix κ ι ℝ`:

* `ProbabilityTheory.multivariateGaussian_map_toEuclideanLin`: the image of `N(μ, S)` under
  `x ↦ Q x` is `N(Q μ, Q S Qᵀ)` (any `Q`). Iterating, `(N.map Q₁).map Q₂ = N.map (Q₂ Q₁)` has
  covariance `Q₂ (Q₁ S Q₁ᵀ) Q₂ᵀ`.
* `ProbabilityTheory.multivariateGaussianPi_map_mulVec`: the same for the density measure
  `multivariateGaussianPi A m` on `ι → ℝ` with precision `A`: for `Q` with linearly independent
  rows the image has precision `(Q A⁻¹ Qᵀ)⁻¹`, the effective form of `A` on the values of `Q`
  (`Matrix.PosDef.isLeast_dotProduct_mulVec_image`).
* `ProbabilityTheory.multivariateGaussianCondKernel μ S Q`: the kernel
  `y ↦ N(μ + H (y - Q μ), S - S Qᵀ (Q S Qᵀ)⁻¹ Q S)`, `H = Matrix.constrainedMinimizer S Q`.
* `ProbabilityTheory.multivariateGaussian_map_prodMk_eq_compProd`: **conditioning on `Q x = y`
  as a disintegration**, `law (Q x, x) = N(Q μ, Q S Qᵀ) ⊗ₘ multivariateGaussianCondKernel μ S Q`
  when `Q S Qᵀ` is invertible;
  `ProbabilityTheory.condDistrib_id_toEuclideanLin_multivariateGaussian` identifies the kernel
  with `condDistrib`.
* `ProbabilityTheory.lintegral_multivariateGaussian_eq_lintegral_condKernel`,
  `ProbabilityTheory.integral_multivariateGaussian_eq_integral_condKernel`: integrating first
  over the fibre `{x | Q x = y}` and then over `y`.
* `ProbabilityTheory.multivariateGaussian_map_add_const`: translation moves the mean.
* `ProbabilityTheory.IsGaussian.eq_multivariateGaussian`: every Gaussian measure on
  `EuclideanSpace ℝ ι` is `multivariateGaussian` with its mean and covariance matrix.

## Proof of the disintegration

With `H = S Qᵀ (Q S Qᵀ)⁻¹` and `R = 1 - H Q`, every `x` is `R x + H (Q x)`. The pair
`(Q x, R x)` is Gaussian with cross-covariance `Q S Rᵀ = 0`
(`Matrix.mul_mul_transpose_one_sub_constrainedMinimizer_mul`), hence independent
(`ProbabilityTheory.HasGaussianLaw.indepFun_of_covariance_inner`); `R x ∼ N(R μ, R S Rᵀ)` with
`R S Rᵀ = S - S Qᵀ (Q S Qᵀ)⁻¹ Q S`
(`Matrix.one_sub_constrainedMinimizer_mul_mul_mul_transpose_one_sub`). So `(Q x, x)` is the
image of the product law under `(y, z) ↦ (y, z + H y)`, which is the composition-product with
the translated kernel. The fibres `{x | Q x = y}` are Lebesgue-null when `Q ≠ 0`: the statement
is about measures, not densities.

Searched: Mathlib at the pin (`multivariateGaussian` has `measurePreserving_restrict₂` for
coordinate projections only; no image under a general linear map, no conditional law), open
Mathlib PRs ("multivariateGaussian map", "Gaussian conditioning"), the GibbsMeasure carrier
(`IsGaussianProcess.exists_condExp_eq_affine`: regression for one real coordinate, as a
conditional expectation), balaban-lean `Gaussian/BlockSpin.lean` (Lebesgue integrals for the
soft constraint `exp (-(a/2) |y - Q x|²)`, no hard constraint).
-/

@[expose] public section

open MeasureTheory Matrix WithLp
open scoped InnerProductSpace

namespace ProbabilityTheory

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

omit [Fintype κ] [DecidableEq κ] in
/-- `Matrix.toEuclideanLin Q` acts on coordinates by `Q *ᵥ ·`. -/
theorem ofLp_toEuclideanLin_apply (Q : Matrix κ ι ℝ) (x : EuclideanSpace ℝ ι) :
    ofLp (Matrix.toEuclideanLin Q x) = Q *ᵥ ofLp x := rfl

/-- **The push-forward of a Gaussian measure under a linear map.** For `S` positive
semidefinite and any matrix `Q`, the image of `N(μ, S)` under `x ↦ Q x` is `N(Q μ, Q S Qᵀ)`. -/
theorem multivariateGaussian_map_toEuclideanLin {μ : EuclideanSpace ℝ ι} {S : Matrix ι ι ℝ}
    (hS : S.PosSemidef) (Q : Matrix κ ι ℝ) :
    (multivariateGaussian μ S).map (Matrix.toEuclideanLin Q) =
      multivariateGaussian (Matrix.toEuclideanLin Q μ) (Q * S * Qᵀ) := by
  set L : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ κ :=
    LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin Q) with hLdef
  have hL : (Matrix.toEuclideanLin Q : EuclideanSpace ℝ ι → EuclideanSpace ℝ κ) = L := rfl
  have hQS : (Q * S * Qᵀ).PosSemidef := by
    simpa [conjTranspose_eq_transpose_of_trivial] using hS.mul_mul_conjTranspose_same Q
  rw [hL]
  refine IsGaussian.ext ?_ ?_
  · simp only [id_eq, integral_id_multivariateGaussian]
    rw [ContinuousLinearMap.integral_id_map IsGaussian.integrable_id,
      integral_id_multivariateGaussian]
  · ext u v
    have hadj : ∀ w, L.adjoint w = Matrix.toEuclideanLin Qᵀ w := fun w ↦ by
      rw [hLdef, ← LinearMap.adjoint_toContinuousLinearMap,
        ← conjTranspose_eq_transpose_of_trivial, Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
      rfl
    rw [covarianceBilin_map IsGaussian.memLp_two_id L u v, covarianceBilin_multivariateGaussian hS,
      covarianceBilin_multivariateGaussian hQS, hadj, hadj, ofLp_toEuclideanLin_apply,
      ofLp_toEuclideanLin_apply, mulVec_transpose, ← dotProduct_mulVec, mulVec_mulVec,
      mulVec_mulVec]

omit [Fintype κ] [DecidableEq κ] in
/-- **Translating a Gaussian measure moves its mean.** -/
theorem multivariateGaussian_map_add_const (μ c : EuclideanSpace ℝ ι) (S : Matrix ι ι ℝ) :
    (multivariateGaussian μ S).map (· + c) = multivariateGaussian (μ + c) S := by
  rw [multivariateGaussian, multivariateGaussian, Measure.map_map (by fun_prop) (by fun_prop)]
  congr 1
  funext x
  simp only [Function.comp_apply]
  abel

/-- **The conditional law of a Gaussian vector given a linear observation.** For `x ∼ N(μ, S)`
and `Q` with `Q S Qᵀ` invertible, the conditional law of `x` given `Q x = y` is
`N(μ + H (y - Q μ), S - S Qᵀ (Q S Qᵀ)⁻¹ Q S)` with `H = S Qᵀ (Q S Qᵀ)⁻¹`
(`Matrix.constrainedMinimizer S Q`), supported on the affine subspace `{x | Q x = y}`
(`ProbabilityTheory.multivariateGaussian_map_prodMk_eq_compProd`). -/
noncomputable def multivariateGaussianCondKernel (μ : EuclideanSpace ℝ ι) (S : Matrix ι ι ℝ)
    (Q : Matrix κ ι ℝ) : Kernel (EuclideanSpace ℝ κ) (EuclideanSpace ℝ ι) where
  toFun y := multivariateGaussian
    (μ + Matrix.toEuclideanLin (constrainedMinimizer S Q) (y - Matrix.toEuclideanLin Q μ))
    (S - S * Qᵀ * (Q * S * Qᵀ)⁻¹ * Q * S)
  measurable' := by
    have hc : Continuous fun y : EuclideanSpace ℝ κ ↦
        μ + Matrix.toEuclideanLin (constrainedMinimizer S Q) (y - Matrix.toEuclideanLin Q μ) :=
      continuous_const.add
        (((Matrix.toEuclideanLin (constrainedMinimizer S Q)).continuous_of_finiteDimensional).comp
          (continuous_id.sub continuous_const))
    exact measurable_multivariateGaussian.comp (hc.measurable.prodMk measurable_const)

theorem multivariateGaussianCondKernel_apply (μ : EuclideanSpace ℝ ι) (S : Matrix ι ι ℝ)
    (Q : Matrix κ ι ℝ) (y : EuclideanSpace ℝ κ) :
    multivariateGaussianCondKernel μ S Q y = multivariateGaussian
      (μ + Matrix.toEuclideanLin (constrainedMinimizer S Q) (y - Matrix.toEuclideanLin Q μ))
      (S - S * Qᵀ * (Q * S * Qᵀ)⁻¹ * Q * S) := rfl

instance (μ : EuclideanSpace ℝ ι) (S : Matrix ι ι ℝ) (Q : Matrix κ ι ℝ) :
    IsMarkovKernel (multivariateGaussianCondKernel μ S Q) :=
  ⟨fun y ↦ by rw [multivariateGaussianCondKernel_apply]; infer_instance⟩

/-- `⟪a, Q x⟫ = ⟪Qᵀ a, x⟫` on Euclidean spaces. -/
theorem inner_toEuclideanLin (Q : Matrix κ ι ℝ) (a : EuclideanSpace ℝ κ)
    (x : EuclideanSpace ℝ ι) :
    ⟪a, Matrix.toEuclideanLin Q x⟫_ℝ = ⟪Matrix.toEuclideanLin Qᵀ a, x⟫_ℝ := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct,
    ofLp_toEuclideanLin_apply, ofLp_toEuclideanLin_apply, star_trivial, star_trivial,
    dotProduct_comm, dotProduct_mulVec, mulVec_transpose, dotProduct_comm]

/-- **Gaussian conditioning on a linear constraint, as a disintegration.** For `x ∼ N(μ, S)` and
`Q` with `Q S Qᵀ` invertible, the joint law of `(Q x, x)` is the law `N(Q μ, Q S Qᵀ)` of `Q x`
composed with the conditional kernel `multivariateGaussianCondKernel μ S Q`. The constraint set
`{x | Q x = y}` is Lebesgue-null; no density is involved. -/
theorem multivariateGaussian_map_prodMk_eq_compProd {μ : EuclideanSpace ℝ ι}
    {S : Matrix ι ι ℝ} (hS : S.PosSemidef) {Q : Matrix κ ι ℝ} (hQS : IsUnit (Q * S * Qᵀ).det) :
    (multivariateGaussian μ S).map (fun x ↦ (Matrix.toEuclideanLin Q x, x)) =
      multivariateGaussian (Matrix.toEuclideanLin Q μ) (Q * S * Qᵀ) ⊗ₘ
        multivariateGaussianCondKernel μ S Q := by
  have hSsymm : S.IsSymm := by
    have h : Sᴴ = S := hS.isHermitian
    rwa [conjTranspose_eq_transpose_of_trivial] at h
  obtain ⟨H, hH⟩ : ∃ H, H = constrainedMinimizer S Q := ⟨_, rfl⟩
  obtain ⟨R, hR⟩ : ∃ R, R = 1 - H * Q := ⟨_, rfl⟩
  have hLQc : Continuous (Matrix.toEuclideanLin Q) :=
    LinearMap.continuous_of_finiteDimensional _
  have hLRc : Continuous (Matrix.toEuclideanLin R) :=
    LinearMap.continuous_of_finiteDimensional _
  have hLHc : Continuous (Matrix.toEuclideanLin H) :=
    LinearMap.continuous_of_finiteDimensional _
  -- the decomposition `x = R x + H (Q x)`
  have hdec : ∀ x, Matrix.toEuclideanLin R x + Matrix.toEuclideanLin H
      (Matrix.toEuclideanLin Q x) = x := fun x ↦ by
    apply WithLp.ofLp_injective
    rw [ofLp_add, ofLp_toEuclideanLin_apply, ofLp_toEuclideanLin_apply,
      ofLp_toEuclideanLin_apply, hR, sub_mulVec, one_mulVec, mulVec_mulVec, sub_add_cancel]
  -- `Q x` and `R x` are independent
  have hind : IndepFun (Matrix.toEuclideanLin Q) (Matrix.toEuclideanLin R)
      (multivariateGaussian μ S) := by
    have hG : HasGaussianLaw (fun x ↦ (Matrix.toEuclideanLin Q x, Matrix.toEuclideanLin R x))
        (multivariateGaussian μ S) :=
      (IsGaussian.hasGaussianLaw_id (μ := multivariateGaussian μ S)).map_fun
        ((LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin Q)).prod
          (LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin R)))
    refine hG.indepFun_of_covariance_inner fun a b ↦ ?_
    simp_rw [inner_toEuclideanLin]
    rw [← covarianceBilin_apply_eq_cov IsGaussian.memLp_two_id,
      covarianceBilin_multivariateGaussian hS, ofLp_toEuclideanLin_apply,
      ofLp_toEuclideanLin_apply, mulVec_transpose, ← dotProduct_mulVec, mulVec_mulVec,
      mulVec_mulVec, hR, hH, mul_mul_transpose_one_sub_constrainedMinimizer_mul hSsymm hQS,
      zero_mulVec, dotProduct_zero]
  have hprod := (indepFun_iff_map_prod_eq_prod_map_map hLQc.aemeasurable
    hLRc.aemeasurable).mp hind
  -- push the product law forward along `T (y, z) = (y, z + H y)`
  have hTm : Measurable fun p : EuclideanSpace ℝ κ × EuclideanSpace ℝ ι ↦
      (p.1, p.2 + Matrix.toEuclideanLin H p.1) :=
    measurable_fst.prodMk (measurable_snd.add (hLHc.measurable.comp measurable_fst))
  have hT : (fun x ↦ (Matrix.toEuclideanLin Q x, x)) =
      (fun p : EuclideanSpace ℝ κ × EuclideanSpace ℝ ι ↦ (p.1, p.2 + Matrix.toEuclideanLin H p.1))
        ∘ fun x ↦ (Matrix.toEuclideanLin Q x, Matrix.toEuclideanLin R x) := by
    funext x
    simp [hdec]
  rw [hT, ← Measure.map_map hTm (hLQc.measurable.prodMk hLRc.measurable), hprod,
    multivariateGaussian_map_toEuclideanLin hS Q, multivariateGaussian_map_toEuclideanLin hS R]
  ext s hs
  rw [Measure.map_apply hTm hs, Measure.prod_apply (hTm hs), Measure.compProd_apply hs]
  refine lintegral_congr fun y ↦ ?_
  have hmean : Matrix.toEuclideanLin R μ + Matrix.toEuclideanLin H y =
      μ + Matrix.toEuclideanLin (constrainedMinimizer S Q) (y - Matrix.toEuclideanLin Q μ) := by
    apply WithLp.ofLp_injective
    simp only [ofLp_add, ofLp_sub, ofLp_toEuclideanLin_apply, hR, hH, sub_mulVec, one_mulVec,
      mulVec_sub, mulVec_mulVec]
    abel
  have hcov : R * S * Rᵀ = S - S * Qᵀ * (Q * S * Qᵀ)⁻¹ * Q * S := by
    rw [hR, hH, one_sub_constrainedMinimizer_mul_mul_mul_transpose_one_sub hQS,
      one_sub_constrainedMinimizer_mul_mul, conjTranspose_eq_transpose_of_trivial]
  rw [multivariateGaussianCondKernel_apply, ← hmean, ← hcov,
    ← multivariateGaussian_map_add_const, Measure.map_apply (measurable_add_const _)
      (measurable_prodMk_left hs)]
  rfl

/-- **The conditional distribution of a Gaussian vector given a linear observation.** For
`x ∼ N(μ, S)` and `Q` with `Q S Qᵀ` invertible, `condDistrib id (x ↦ Q x)` is a.e. the kernel
`y ↦ N(μ + H (y - Q μ), S - S Qᵀ (Q S Qᵀ)⁻¹ Q S)`. -/
theorem condDistrib_id_toEuclideanLin_multivariateGaussian {μ : EuclideanSpace ℝ ι}
    {S : Matrix ι ι ℝ} (hS : S.PosSemidef) {Q : Matrix κ ι ℝ} (hQS : IsUnit (Q * S * Qᵀ).det) :
    condDistrib id (Matrix.toEuclideanLin Q) (multivariateGaussian μ S) =ᵐ[multivariateGaussian
      (Matrix.toEuclideanLin Q μ) (Q * S * Qᵀ)] multivariateGaussianCondKernel μ S Q := by
  have hLQc : Continuous (Matrix.toEuclideanLin Q) :=
    LinearMap.continuous_of_finiteDimensional _
  rw [← multivariateGaussian_map_toEuclideanLin hS Q]
  refine condDistrib_ae_eq_of_measure_eq_compProd hLQc.aemeasurable aemeasurable_id ?_
  rw [multivariateGaussian_map_toEuclideanLin hS Q]
  exact multivariateGaussian_map_prodMk_eq_compProd hS hQS

/-- **Integration against a Gaussian measure by conditioning on a linear constraint** (the
`∫ dx δ(y - Q x) …` formalism): for measurable `f ≥ 0`,
`∫⁻ f dN(μ, S) = ∫⁻ (∫⁻ f d(condKernel y)) dN(Q μ, Q S Qᵀ)(y)`. -/
theorem lintegral_multivariateGaussian_eq_lintegral_condKernel {μ : EuclideanSpace ℝ ι}
    {S : Matrix ι ι ℝ} (hS : S.PosSemidef) {Q : Matrix κ ι ℝ} (hQS : IsUnit (Q * S * Qᵀ).det)
    {f : EuclideanSpace ℝ ι → ENNReal} (hf : Measurable f) :
    ∫⁻ x, f x ∂multivariateGaussian μ S =
      ∫⁻ y, ∫⁻ x, f x ∂multivariateGaussianCondKernel μ S Q y
        ∂multivariateGaussian (Matrix.toEuclideanLin Q μ) (Q * S * Qᵀ) := by
  have hLQc : Continuous (Matrix.toEuclideanLin Q) :=
    LinearMap.continuous_of_finiteDimensional _
  have h := congrArg (fun m ↦ ∫⁻ p, f p.2 ∂m)
    (multivariateGaussian_map_prodMk_eq_compProd (μ := μ) hS hQS)
  have hm : Measurable fun x : EuclideanSpace ℝ ι ↦ (Matrix.toEuclideanLin Q x, x) :=
    hLQc.measurable.prodMk measurable_id
  rwa [lintegral_map (f := fun p : EuclideanSpace ℝ κ × EuclideanSpace ℝ ι ↦ f p.2)
    (hf.comp measurable_snd) hm,
    Measure.lintegral_compProd (f := fun p : EuclideanSpace ℝ κ × EuclideanSpace ℝ ι ↦ f p.2)
      (hf.comp measurable_snd)] at h

/-- **Integration against a Gaussian measure by conditioning on a linear constraint**, Bochner
version: for `f` integrable against `N(μ, S)`,
`∫ f dN(μ, S) = ∫ (∫ f d(condKernel y)) dN(Q μ, Q S Qᵀ)(y)`. -/
theorem integral_multivariateGaussian_eq_integral_condKernel {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {μ : EuclideanSpace ℝ ι} {S : Matrix ι ι ℝ}
    (hS : S.PosSemidef) {Q : Matrix κ ι ℝ} (hQS : IsUnit (Q * S * Qᵀ).det)
    {f : EuclideanSpace ℝ ι → E} (hf : Integrable f (multivariateGaussian μ S)) :
    ∫ x, f x ∂multivariateGaussian μ S =
      ∫ y, ∫ x, f x ∂multivariateGaussianCondKernel μ S Q y
        ∂multivariateGaussian (Matrix.toEuclideanLin Q μ) (Q * S * Qᵀ) := by
  have hLQc : Continuous (Matrix.toEuclideanLin Q) :=
    LinearMap.continuous_of_finiteDimensional _
  have hm : Measurable fun x : EuclideanSpace ℝ ι ↦ (Matrix.toEuclideanLin Q x, x) :=
    hLQc.measurable.prodMk measurable_id
  have hrange : Set.range (fun x : EuclideanSpace ℝ ι ↦ (Matrix.toEuclideanLin Q x, x)) =
      {p | Matrix.toEuclideanLin Q p.2 = p.1} := by
    ext ⟨y, x⟩
    exact ⟨by rintro ⟨x', hx'⟩; simp only [Prod.mk.injEq] at hx'; simp [← hx'.1, ← hx'.2],
      fun h ↦ ⟨x, by simpa using h⟩⟩
  have hemb : MeasurableEmbedding fun x : EuclideanSpace ℝ ι ↦ (Matrix.toEuclideanLin Q x, x) :=
    MeasurableEmbedding.of_measurable_inverse hm
      (hrange ▸ measurableSet_eq_fun (hLQc.measurable.comp measurable_snd) measurable_fst)
      measurable_snd fun _ ↦ rfl
  have hmap := multivariateGaussian_map_prodMk_eq_compProd (μ := μ) hS hQS
  have hfi : Integrable (fun p : EuclideanSpace ℝ κ × EuclideanSpace ℝ ι ↦ f p.2)
      (multivariateGaussian (Matrix.toEuclideanLin Q μ) (Q * S * Qᵀ) ⊗ₘ
        multivariateGaussianCondKernel μ S Q) := by
    rw [← hmap]
    exact hemb.integrable_map_iff.mpr hf
  calc ∫ x, f x ∂multivariateGaussian μ S
      = ∫ p, f p.2 ∂(multivariateGaussian μ S).map
          (fun x ↦ (Matrix.toEuclideanLin Q x, x)) :=
        (hemb.integral_map (fun p : EuclideanSpace ℝ κ × EuclideanSpace ℝ ι ↦ f p.2)).symm
    _ = _ := by rw [hmap, Measure.integral_compProd hfi]

omit [Fintype κ] [DecidableEq κ] in
/-- The Gaussian density measure on `ι → ℝ` with precision `A` is the image of Mathlib's
`multivariateGaussian` with covariance `A⁻¹` under `WithLp.ofLp`. -/
theorem multivariateGaussianPi_eq_map_ofLp {A : Matrix ι ι ℝ} (hA : A.PosDef) (m : ι → ℝ) :
    multivariateGaussianPi A m = (multivariateGaussian (WithLp.toLp 2 m) A⁻¹).map WithLp.ofLp := by
  rw [← map_toLp_multivariateGaussianPi hA m, Measure.map_map (by fun_prop) (by fun_prop)]
  ext s hs
  rw [Measure.map_apply (by fun_prop) hs]
  rfl

/-- **The push-forward of the Gaussian density under a surjective linear map** (precision form).
For `A` positive definite and `Q` with linearly independent rows, the image of the Gaussian on
`ι → ℝ` with mean `m` and precision `A` under `x ↦ Q x` is the Gaussian with mean `Q m` and
precision `(Q A⁻¹ Qᵀ)⁻¹`: the effective quadratic form on the constraint values. -/
theorem multivariateGaussianPi_map_mulVec {A : Matrix ι ι ℝ} (hA : A.PosDef)
    {Q : Matrix κ ι ℝ} (hQ : Function.Injective Q.vecMul) (m : ι → ℝ) :
    (multivariateGaussianPi A m).map (Q *ᵥ ·) =
      multivariateGaussianPi (Q * A⁻¹ * Qᵀ)⁻¹ (Q *ᵥ m) := by
  have hS : (Q * A⁻¹ * Qᵀ).PosDef := hA.inv.mul_mul_transpose_same hQ
  rw [multivariateGaussianPi_eq_map_ofLp hA m, Measure.map_map (by fun_prop) (by fun_prop),
    multivariateGaussianPi_eq_map_ofLp hS.inv, nonsing_inv_nonsing_inv _ hS.det_pos.ne'.isUnit,
    show WithLp.toLp 2 (Q *ᵥ m) = Matrix.toEuclideanLin Q (WithLp.toLp 2 m) from rfl,
    ← multivariateGaussian_map_toEuclideanLin hA.inv.posSemidef Q,
    Measure.map_map (by fun_prop) (LinearMap.continuous_of_finiteDimensional _).measurable]
  rfl

omit [Fintype κ] [DecidableEq κ] in
/-- **Every Gaussian measure on `EuclideanSpace ℝ ι` is a `multivariateGaussian`**, with its mean
and its covariance matrix `(cov[x i, x j])ᵢⱼ`. -/
theorem IsGaussian.eq_multivariateGaussian (ν : Measure (EuclideanSpace ℝ ι)) [IsGaussian ν] :
    ν = multivariateGaussian (∫ x, x ∂ν)
      (Matrix.of fun i j ↦ cov[fun x : EuclideanSpace ℝ ι ↦ x i, fun x ↦ x j; ν]) := by
  have hcoord : ∀ i, MemLp (fun x : EuclideanSpace ℝ ι ↦ x i) 2 ν := fun i ↦
    IsGaussian.memLp_dual ν (EuclideanSpace.proj i) 2 (by simp)
  have hC : (Matrix.of fun i j ↦
      cov[fun x : EuclideanSpace ℝ ι ↦ x i, fun x ↦ x j; ν]).PosSemidef :=
    Matrix.posSemidef_covariance hcoord
  refine IsGaussian.ext ?_ ?_
  · simp [integral_id_multivariateGaussian]
  · rw [← ContinuousLinearMap.toBilinForm_inj]
    refine LinearMap.BilinForm.ext_basis (EuclideanSpace.basisFun ι ℝ).toBasis fun i j ↦ ?_
    rw [ContinuousLinearMap.toBilinForm_apply, ContinuousLinearMap.toBilinForm_apply,
      covarianceBilin_multivariateGaussian hC, covarianceBilin_apply_eq_cov IsGaussian.memLp_two_id]
    have hb : ∀ k : ι, (fun u : EuclideanSpace ℝ ι ↦
        inner ℝ ((EuclideanSpace.basisFun ι ℝ).toBasis k) u) = fun u ↦ u k := by
      intro k; ext u; simp [PiLp.inner_apply]
    rw [hb, hb]
    simp

end ProbabilityTheory
