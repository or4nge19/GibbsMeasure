/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.Normed.Algebra.MatrixExpIntegral
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# The determinant of `∫₀¹ exp (-t K) dt` for a skew-adjoint operator

For a continuous linear endomorphism `K` of a finite-dimensional real normed space `E`, the
operator `Φ (K) = ∫₀¹ exp (-t K) dt` is the Jacobian of the exponential map of a compact Lie
group in exponential coordinates (`K = ad X`, rs18 (12.1)).

* `ContinuousLinearMap.toMatrix_integral_exp_neg_smul`, `det_integral_exp_neg_smul_eq`: in any
  basis, the matrix of `Φ (K)` is the entrywise integral of `exp (-t M)`, `M` the matrix of `K`,
  so `det Φ (K)` is the determinant of `Matrix.det_integral_exp_neg_smul_eq_prod_sinc`.
* `ContinuousLinearMap.exp_neg_finrank_mul_sq_div_twelve_le_det_integral_exp_neg_smul_of_inner`:
  **rs18 (12.2)** for a Euclidean structure on `E` given by an injective linear map `ψ` into a
  real inner product space (an `Ad`-invariant inner product): if `K` is skew for
  `⟪ψ ·, ψ ·⟫` and `‖ψ (K v)‖ ≤ r ‖ψ v‖` with `0 ≤ r ≤ 1`, then
  `exp (-m r² / 12) ≤ det Φ (K) ≤ 1`, `m = dim E`. The matrix of `K` in a basis orthonormal for
  `⟪ψ ·, ψ ·⟫` is skew-symmetric with `L²` operator norm at most `r` (Parseval), and
  `Matrix.exp_neg_card_mul_sq_div_twelve_le_det_integral_exp_neg_smul` applies.
* `ContinuousLinearMap.exp_neg_finrank_mul_sq_div_twelve_le_det_integral_exp_neg_smul`: on an
  inner product space, for `K` skew-adjoint with `‖K‖ ≤ 1`,
  `exp (-m ‖K‖² / 12) ≤ det Φ (K) ≤ 1`.
-/

@[expose] public section

open NormedSpace Matrix MeasureTheory
open scoped InnerProductSpace Matrix.Norms.L2Operator

namespace ContinuousLinearMap

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- **The matrix of `∫₀¹ exp (-t K) dt`** in any basis is the entrywise integral of
`exp (-t M)`, `M` the matrix of `K`. -/
theorem toMatrix_integral_exp_neg_smul {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι ℝ E) (K : E →L[ℝ] E) :
    LinearMap.toMatrix b b
        ((∫ t in (0 : ℝ)..1, NormedSpace.exp (-(t • K)) : E →L[ℝ] E) : E →ₗ[ℝ] E) =
      Matrix.of fun i k ↦
        ∫ t in (0 : ℝ)..1, NormedSpace.exp (-(t • LinearMap.toMatrix b b (K : E →ₗ[ℝ] E))) i k := by
  let : NormedAlgebra ℚ (E →L[ℝ] E) := NormedAlgebra.restrictScalars ℚ ℝ _
  let Φ : (E →L[ℝ] E) →+* Matrix ι ι ℝ :=
    (LinearMap.toMatrixAlgEquiv b).toRingEquiv.toRingHom.comp toLinearMapRingHom
  have hΦ (T : E →L[ℝ] E) : Φ T = LinearMap.toMatrix b b (T : E →ₗ[ℝ] E) := rfl
  have hΦc : Continuous Φ :=
    ((LinearMap.toMatrix b b).toLinearMap.comp
      (ContinuousLinearMap.coeLM ℝ (M := E) (N₃ := E))).continuous_of_finiteDimensional
  have hc : Continuous fun t : ℝ ↦ NormedSpace.exp (-(t • K)) :=
    NormedSpace.exp_continuous.comp (continuous_id.smul continuous_const).neg
  have hexp (t : ℝ) : LinearMap.toMatrix b b ((NormedSpace.exp (-(t • K)) : E →L[ℝ] E) :
      E →ₗ[ℝ] E) = NormedSpace.exp (-(t • LinearMap.toMatrix b b (K : E →ₗ[ℝ] E))) := by
    rw [← hΦ, map_exp Φ hΦc, map_neg, hΦ, ContinuousLinearMap.toLinearMap_smul, map_smul]
  ext i k
  let ℓ : E →L[ℝ] ℝ := ⟨b.coord i, LinearMap.continuous_of_finiteDimensional _⟩
  have h := ℓ.intervalIntegral_comp_comm
    ((hc.clm_apply (continuous_const (y := b k))).intervalIntegrable (μ := volume) 0 1)
  calc LinearMap.toMatrix b b
        ((∫ t in (0 : ℝ)..1, NormedSpace.exp (-(t • K)) : E →L[ℝ] E) : E →ₗ[ℝ] E) i k
      = ℓ ((∫ t in (0 : ℝ)..1, NormedSpace.exp (-(t • K))) (b k)) := by
        rw [LinearMap.toMatrix_apply]
        rfl
    _ = ∫ t in (0 : ℝ)..1, ℓ (NormedSpace.exp (-(t • K)) (b k)) := by
        rw [ContinuousLinearMap.intervalIntegral_apply (hc.intervalIntegrable _ _), h]
    _ = _ := by
        rw [of_apply]
        refine intervalIntegral.integral_congr fun t _ ↦ ?_
        rw [← hexp t, LinearMap.toMatrix_apply]
        rfl

/-- **The determinant of `∫₀¹ exp (-t K) dt`** is that of the entrywise integral of `exp (-t M)`,
`M` the matrix of `K` in any basis. -/
theorem det_integral_exp_neg_smul_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι ℝ E) (K : E →L[ℝ] E) :
    (∫ t in (0 : ℝ)..1, NormedSpace.exp (-(t • K))).det =
      (Matrix.of fun i k ↦ ∫ t in (0 : ℝ)..1,
        NormedSpace.exp (-(t • LinearMap.toMatrix b b (K : E →ₗ[ℝ] E))) i k).det := by
  rw [← toMatrix_integral_exp_neg_smul, LinearMap.det_toMatrix]

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- **The Jacobian lower bound** (rs18 (12.2)) for a Euclidean structure `⟪ψ ·, ψ ·⟫` on `E`,
`ψ` injective into a real inner product space: if `K` is skew for it and
`‖ψ (K v)‖ ≤ r ‖ψ v‖` with `0 ≤ r ≤ 1`, then `exp (-m r² / 12) ≤ det (∫₀¹ exp (-t K) dt) ≤ 1`,
`m = dim E`. -/
theorem exp_neg_finrank_mul_sq_div_twelve_le_det_integral_exp_neg_smul_of_inner
    {ψ : E →ₗ[ℝ] F} (hψ : Function.Injective ψ) {K : E →L[ℝ] E}
    (hK : ∀ v w, ⟪ψ (K v), ψ w⟫_ℝ = -⟪ψ v, ψ (K w)⟫_ℝ) {r : ℝ} (hr0 : 0 ≤ r)
    (hr : ∀ v, ‖ψ (K v)‖ ≤ r * ‖ψ v‖) (hr1 : r ≤ 1) :
    Real.exp (-(Module.finrank ℝ E * r ^ 2) / 12) ≤
        (∫ t in (0 : ℝ)..1, NormedSpace.exp (-(t • K))).det ∧
      (∫ t in (0 : ℝ)..1, NormedSpace.exp (-(t • K))).det ≤ 1 := by
  set φ : E ≃ₗ[ℝ] LinearMap.range ψ := LinearEquiv.ofInjective ψ hψ with hφdef
  have hφ (v : E) : (φ v : F) = ψ v := rfl
  set b' := stdOrthonormalBasis ℝ (LinearMap.range ψ)
  set b := b'.toBasis.map φ.symm with hbdef
  have hb (i) : ψ (b i) = (b' i : F) := by
    rw [hbdef, Module.Basis.map_apply, ← hφ, LinearEquiv.apply_symm_apply,
      OrthonormalBasis.coe_toBasis]
  have hrepr (w : E) (i) : b.repr w i = b'.repr (φ w) i := by
    rw [hbdef, Module.Basis.map_repr, LinearEquiv.trans_apply, LinearEquiv.symm_symm,
      OrthonormalBasis.coe_toBasis_repr_apply]
  set M := LinearMap.toMatrix b b (K : E →ₗ[ℝ] E) with hMdef
  have hM (i k) : M i k = ⟪ψ (b i), ψ (K (b k))⟫_ℝ := by
    rw [hMdef, LinearMap.toMatrix_apply, hrepr, OrthonormalBasis.repr_apply_apply,
      Submodule.coe_inner, hφ, hb]
    rfl
  have hskew : Mᵀ = -M := by
    ext i k
    rw [transpose_apply, Matrix.neg_apply, hM, hM, real_inner_comm, hK]
  have hnorm : ‖M‖ ≤ r := by
    refine l2_opNorm_le_of_sum_norm_mulVec_sq_le hr0 fun v ↦ ?_
    set w := φ.symm (b'.repr.symm (WithLp.toLp 2 v))
    have hv : ⇑(b.repr w) = v := by
      ext i
      rw [hrepr, LinearEquiv.apply_symm_apply, LinearIsometryEquiv.apply_symm_apply]
    have hMv := LinearMap.toMatrix_mulVec_repr b b (K : E →ₗ[ℝ] E) w
    rw [hv] at hMv
    have h1 : ∑ i, ‖(M *ᵥ v) i‖ ^ 2 = ‖ψ (K w)‖ ^ 2 := by
      rw [hMdef, hMv, ← hφ, Submodule.norm_coe, ← b'.repr.norm_map (φ (K w)),
        EuclideanSpace.norm_sq_eq]
      simp [hrepr]
    have h2 : ∑ j, ‖v j‖ ^ 2 = ‖ψ w‖ ^ 2 := by
      rw [← hφ, Submodule.norm_coe, ← b'.repr.norm_map (φ w), LinearEquiv.apply_symm_apply,
        LinearIsometryEquiv.apply_symm_apply, EuclideanSpace.norm_sq_eq]
    rw [h1, h2, ← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (hr w) 2
  obtain ⟨h1, h2⟩ :=
    Matrix.exp_neg_card_mul_sq_div_twelve_le_det_integral_exp_neg_smul hskew (hnorm.trans hr1)
  rw [det_integral_exp_neg_smul_eq b K]
  refine ⟨le_trans (Real.exp_le_exp.2 ?_) h1, h2⟩
  have hdim : (Module.finrank ℝ (LinearMap.range ψ) : ℝ) = Module.finrank ℝ E := by
    rw [φ.finrank_eq]
  have h3 : ‖M‖ ^ 2 ≤ r ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hnorm 2
  have h4 := mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg (α := ℝ) (Module.finrank ℝ E))
  rw [Fintype.card_fin, hdim]
  linarith

/-- **The Jacobian lower bound** (rs18 (12.2), operator form): for a skew-adjoint operator `K`
on a finite-dimensional real inner product space with `‖K‖ ≤ 1`,
`exp (-m ‖K‖² / 12) ≤ det (∫₀¹ exp (-t K) dt) ≤ 1`, `m` the dimension. -/
theorem exp_neg_finrank_mul_sq_div_twelve_le_det_integral_exp_neg_smul {K : F →L[ℝ] F}
    [FiniteDimensional ℝ F] (hK : K ∈ skewAdjoint (F →L[ℝ] F)) (hK1 : ‖K‖ ≤ 1) :
    Real.exp (-(Module.finrank ℝ F * ‖K‖ ^ 2) / 12) ≤
        (∫ t in (0 : ℝ)..1, NormedSpace.exp (-(t • K))).det ∧
      (∫ t in (0 : ℝ)..1, NormedSpace.exp (-(t • K))).det ≤ 1 := by
  have h : star K = -K := skewAdjoint.mem_iff.1 hK
  refine exp_neg_finrank_mul_sq_div_twelve_le_det_integral_exp_neg_smul_of_inner
    (ψ := LinearMap.id) Function.injective_id (fun v w ↦ ?_) (norm_nonneg K)
    (fun v ↦ K.le_opNorm v) hK1
  simp only [LinearMap.id_apply]
  rw [← adjoint_inner_right, ← star_eq_adjoint, h, _root_.neg_apply, inner_neg_right]

end ContinuousLinearMap
