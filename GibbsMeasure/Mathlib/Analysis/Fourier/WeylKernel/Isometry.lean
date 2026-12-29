/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.Fourier.WeylAlgebra.Isometry
public import GibbsMeasure.Mathlib.Analysis.Fourier.WeylKernel
public import GibbsMeasure.Mathlib.Analysis.SpecialFunctions.Gaussian.FourierKernel.Symmetry

/-!
# The heat multiplier under antiunitary transport

The heat multiplier `e^{-s|E|²}` commutes with the transport `f ↦ a ∘ f ∘ e` by a real
isometry `e` of the potential space and an antiunitary `a` of the fibre: its symbol is a
real scalar depending only on `|ξ|` (`compLp_compMeasurePreserving_heat`). Conjugating a
regularized kernel at orthogonally transformed arguments gives the regularized kernel of the
transformed normal-form data (`arrowCongrSL_regularizedKernel`); conjugating the Gaussian symbol at
the reflected argument gives the Gaussian symbol of the same data
(`EuclideanSpace.conj_scaledGaussian_neg_mulVec`).
-/

@[expose] public section

noncomputable section

open Complex MeasureTheory
open scoped BoundedContinuousFunction Matrix

namespace Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Complex conjugation of the Gaussian Fourier kernel conjugates its linear parameter and
reflects its argument. -/
theorem conj_gaussianKernel (B : Matrix ι ι ℝ) (L : ι → ℂ) (x : ι → ℝ) :
    starRingEnd ℂ (gaussianKernel B L x) = gaussianKernel B (star L) (-x) := by
  have hv : star L + I • (ofReal ∘ (-x)) = star (L + I • (ofReal ∘ x)) := by
    ext i
    simp only [Pi.add_apply, Pi.smul_apply, Function.comp_apply, Pi.neg_apply, ofReal_neg,
      smul_eq_mul, Pi.star_apply, star_add, star_mul', Complex.star_def, Complex.conj_I,
      Complex.conj_ofReal]
    ring
  unfold gaussianKernel
  rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj, hv]
  congr 2
  rw [map_mul]
  congr 1
  · simp only [one_div, map_inv₀, map_ofNat]
  · simp only [dotProduct, mulVec, map_sum, map_mul, Pi.star_apply, Matrix.map_apply,
      Complex.conj_ofReal, Complex.star_def]

/-- The Gaussian Fourier kernel is invariant under an orthogonal change of coordinates of
its quadratic form, linear parameter and argument. -/
theorem gaussianKernel_mul_mul_transpose {O : Matrix ι ι ℝ} (hO : O * Oᵀ = 1)
    (B : Matrix ι ι ℝ) (L : ι → ℂ) (x : ι → ℝ) :
    gaussianKernel (O * B * Oᵀ) (O.map ofReal *ᵥ L) (O *ᵥ x) = gaussianKernel B L x := by
  have hO' : Oᵀ * O = 1 := mul_eq_one_comm.mp hO
  have h1 : O.det * O.det = 1 := by
    have := congrArg Matrix.det hO
    rwa [det_mul, det_transpose, det_one] at this
  have hdet : (O * B * Oᵀ).det = B.det := by
    rw [det_mul, det_mul, det_transpose]
    linear_combination B.det * h1
  have hinv : (O * B * Oᵀ)⁻¹ = O * B⁻¹ * Oᵀ := by
    rw [Matrix.mul_inv_rev, Matrix.mul_inv_rev, inv_eq_left_inv hO, inv_eq_left_inv hO',
      Matrix.mul_assoc]
  have hOc : (O.map ofReal)ᵀ * O.map ofReal = 1 := by
    have h := congrArg Complex.ofRealHom.mapMatrix hO'
    rw [map_mul, map_one, RingHom.mapMatrix_apply, RingHom.mapMatrix_apply, transpose_map] at h
    exact h
  have hvec : O.map ofReal *ᵥ L + I • (ofReal ∘ (O *ᵥ x)) =
      O.map ofReal *ᵥ (L + I • (ofReal ∘ x)) := by
    rw [mulVec_add, mulVec_smul]
    congr 2
    funext i
    exact RingHom.map_mulVec Complex.ofRealHom O x i
  have hmap : (O * B⁻¹ * Oᵀ).map ofReal =
      O.map ofReal * B⁻¹.map ofReal * (O.map ofReal)ᵀ := by
    have h := (map_mul Complex.ofRealHom.mapMatrix (O * B⁻¹) Oᵀ).trans
      (congrArg (· * Complex.ofRealHom.mapMatrix Oᵀ) (map_mul Complex.ofRealHom.mapMatrix O B⁻¹))
    rw [← transpose_map]
    exact h
  have hq (v : ι → ℂ) (M : Matrix ι ι ℂ) :
      (O.map ofReal *ᵥ v) ⬝ᵥ (O.map ofReal * M * (O.map ofReal)ᵀ) *ᵥ (O.map ofReal *ᵥ v) =
        v ⬝ᵥ M *ᵥ v := by
    rw [mulVec_mulVec, Matrix.mul_assoc, Matrix.mul_assoc, hOc, Matrix.mul_one,
      ← mulVec_mulVec, ← vecMul_transpose (O.map ofReal) v, dotProduct_mulVec, vecMul_vecMul,
      hOc, vecMul_one]
  unfold gaussianKernel
  rw [hdet, hinv, hvec, hmap, hq]

end Matrix

namespace EuclideanSpace

variable {ι : Type*} [Fintype ι]

open Matrix in
open scoped Real in
/-- Complex conjugation of the Gaussian symbol at the reflected argument `-O ξ` is the Gaussian
symbol of the transformed data: quadratic form `Oᵀ B O` and linear parameter `-Oᵀ conj L`. -/
theorem conj_scaledGaussian_neg_mulVec (O B : Matrix ι ι ℝ) (L : ι → ℂ)
    (ξ : EuclideanSpace ℝ ι) :
    starRingEnd ℂ (scaledGaussian B L (WithLp.toLp 2 (-(O *ᵥ ξ.ofLp)))) =
      scaledGaussian (Oᵀ * B * O) (-(Oᵀ.map ofReal *ᵥ star L)) ξ := by
  have h1 : (2 * π) • (WithLp.toLp 2 (-(O *ᵥ ξ.ofLp)) : EuclideanSpace ℝ ι).ofLp =
      -(O *ᵥ ((2 * π) • ξ.ofLp)) := by
    rw [WithLp.ofLp_toLp, mulVec_smul, smul_neg]
  have hq : (-(O *ᵥ ((2 * π) • ξ.ofLp))) ⬝ᵥ B *ᵥ (-(O *ᵥ ((2 * π) • ξ.ofLp))) =
      ((2 * π) • ξ.ofLp) ⬝ᵥ (Oᵀ * B * O) *ᵥ ((2 * π) • ξ.ofLp) := by
    rw [neg_dotProduct, mulVec_neg, dotProduct_neg, neg_neg, ← mulVec_mulVec,
      ← mulVec_mulVec, dotProduct_mulVec ((2 * π) • ξ.ofLp) Oᵀ, vecMul_transpose]
  have hl : starRingEnd ℂ (L ⬝ᵥ (ofReal ∘ (-(O *ᵥ ((2 * π) • ξ.ofLp))))) =
      (-(Oᵀ.map ofReal *ᵥ star L)) ⬝ᵥ (ofReal ∘ ((2 * π) • ξ.ofLp)) := by
    simp only [dotProduct, mulVec, map_sum, map_mul, Function.comp_apply, Pi.neg_apply,
      ofReal_neg, ofReal_sum, ofReal_mul, Complex.conj_ofReal, map_neg, Pi.star_apply,
      transpose_apply, Matrix.map_apply, Complex.star_def, Finset.mul_sum, Finset.sum_mul,
      neg_mul, mul_neg, Finset.sum_neg_distrib]
    rw [Finset.sum_comm]
    refine congrArg Neg.neg (Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_)
    ring
  unfold scaledGaussian
  rw [← Complex.exp_conj, map_add, map_neg, Complex.conj_ofReal, h1, hq, hl]

end EuclideanSpace

namespace MeasureTheory.Lp

variable {V W F K : Type*}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  [MeasurableSpace W] [BorelSpace W]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

/-- **The heat multiplier under pullback and antiunitary transport**:
`a ∘ (e^{-s|E|²} f) ∘ e = e^{-s|E|²} (a ∘ f ∘ e)`. -/
theorem compLp_compMeasurePreserving_heat (e : V ≃ₗᵢ[ℝ] W) (a : F ≃ₗᵢ⋆[ℂ] K) {s : ℝ}
    (hs : 0 ≤ s) (f : Lp F 2 (volume : Measure W)) :
    a.compLp 2 volume (compMeasurePreserving e e.measurePreserving
        (fourierMultiplierStarAlgHom F (heatSymbol F s hs) f)) =
      fourierMultiplierStarAlgHom K (heatSymbol K s hs)
        (a.compLp 2 volume (compMeasurePreserving e e.measurePreserving f)) := by
  have hsym : ((heatSymbol F s hs).compContinuous ⟨(LinearIsometryEquiv.neg ℝ).trans e,
      ((LinearIsometryEquiv.neg ℝ).trans e).continuous⟩).comp (a.arrowCongrSL a)
      (a.arrowCongrSL a).lipschitzWith = heatSymbol K s hs := by
    ext1 ξ
    rw [BoundedContinuousFunction.comp_apply, BoundedContinuousFunction.compContinuous_apply,
      heatSymbol_apply, heatSymbol_apply, map_smulₛₗ, LinearIsometryEquiv.arrowCongrSL_one,
      Complex.conj_ofReal]
    congr 3
    rw [ContinuousMap.coe_mk, norm_smul, norm_smul, LinearIsometryEquiv.norm_map]
  rw [compLp_compMeasurePreserving_fourierMultiplier, hsym]

omit [CompleteSpace F] [CompleteSpace K] in
open Matrix in
open scoped RealInnerProductSpace in
/-- **Regularized kernels under orthogonal coordinates and antiunitary fibre transport**:
`a k(O A', O A) a⁻¹` is the regularized kernel of the transformed normal-form term, with
quadratic form `Oᵀ Q O`, linear parameter `-Oᵀ conj λ`, constant `conj c`, exponent `-Oᵀ δ`
and Fock coefficient `a Υ a⁻¹`. -/
theorem arrowCongrSL_regularizedKernel {ι : Type*} [Fintype ι] [DecidableEq ι]
    (a : F ≃ₗᵢ⋆[ℂ] K) {O : Matrix ι ι ℝ} (hO : O * Oᵀ = 1) (s : ℝ) (Q : Matrix ι ι ℝ)
    (lam : ι → ℂ) (c : ℂ) (δ : EuclideanSpace ℝ ι) (Υ : F →L[ℂ] F)
    (x y : EuclideanSpace ℝ ι) :
    a.arrowCongrSL a (regularizedKernel s Q lam c δ Υ (WithLp.toLp 2 (O *ᵥ x.ofLp))
        (WithLp.toLp 2 (O *ᵥ y.ofLp))) =
      regularizedKernel s (Oᵀ * Q * O) (-(Oᵀ.map ofReal *ᵥ star lam)) (starRingEnd ℂ c)
        (WithLp.toLp 2 (-(Oᵀ *ᵥ δ.ofLp))) (a.arrowCongrSL a Υ) x y := by
  have hO' : Oᵀ * O = 1 := mul_eq_one_comm.mp hO
  have hin (u v : EuclideanSpace ℝ ι) : ⟪u, v⟫ = u.ofLp ⬝ᵥ v.ofLp := by
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, dotProduct]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  have hdot (v w : ι → ℝ) : (Oᵀ *ᵥ v) ⬝ᵥ (Oᵀ *ᵥ w) = v ⬝ᵥ w := by
    rw [← vecMul_transpose Oᵀ v, dotProduct_mulVec, vecMul_vecMul, Matrix.transpose_transpose,
      hO, vecMul_one]
  have hnorm : ‖(WithLp.toLp 2 (-(Oᵀ *ᵥ δ.ofLp)) : EuclideanSpace ℝ ι)‖ = ‖δ‖ := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← real_inner_self_eq_norm_sq,
      ← real_inner_self_eq_norm_sq, hin, hin, WithLp.ofLp_toLp, neg_dotProduct, dotProduct_neg,
      neg_neg]
    exact hdot _ _
  have hinner : (⟪δ, WithLp.toLp 2 (O *ᵥ x.ofLp)⟫ : ℝ) =
      -⟪(WithLp.toLp 2 (-(Oᵀ *ᵥ δ.ofLp)) : EuclideanSpace ℝ ι), x⟫ := by
    rw [hin, hin, WithLp.ofLp_toLp, WithLp.ofLp_toLp, neg_dotProduct, neg_neg,
      dotProduct_mulVec, ← vecMul_transpose Oᵀ δ.ofLp, Matrix.transpose_transpose]
  have hOc : O.map ofReal * (O.map ofReal)ᵀ = 1 := by
    have h := congrArg Complex.ofRealHom.mapMatrix hO
    rw [map_mul, map_one, RingHom.mapMatrix_apply, RingHom.mapMatrix_apply, transpose_map] at h
    exact h
  have hz : (WithLp.toLp 2 (O *ᵥ x.ofLp) - WithLp.toLp 2 (O *ᵥ y.ofLp) :
      EuclideanSpace ℝ ι).ofLp = O *ᵥ (x - y).ofLp := by
    rw [WithLp.ofLp_sub, WithLp.ofLp_toLp, WithLp.ofLp_toLp, WithLp.ofLp_sub, mulVec_sub]
  have hB : (2 * s) • (1 : Matrix ι ι ℝ) + Q =
      O * (Oᵀ * ((2 * s) • (1 : Matrix ι ι ℝ) + Q) * O) * Oᵀ := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hO, Matrix.one_mul, Matrix.mul_assoc, hO,
      Matrix.mul_one]
  have hL : -star (lam - (2 * s : ℂ) • (ofReal ∘ δ.ofLp)) = O.map ofReal *ᵥ
      ((O.map ofReal)ᵀ *ᵥ -star (lam - (2 * s : ℂ) • (ofReal ∘ δ.ofLp))) := by
    rw [mulVec_mulVec, hOc, one_mulVec]
  have hG : starRingEnd ℂ (Matrix.gaussianKernel ((2 * s) • 1 + Q)
      (lam - (2 * s : ℂ) • (ofReal ∘ δ.ofLp))
      (WithLp.toLp 2 (O *ᵥ x.ofLp) - WithLp.toLp 2 (O *ᵥ y.ofLp) :
        EuclideanSpace ℝ ι).ofLp) =
      Matrix.gaussianKernel ((2 * s) • 1 + Oᵀ * Q * O)
        (-(Oᵀ.map ofReal *ᵥ star lam) - (2 * s : ℂ) •
          (ofReal ∘ (WithLp.toLp 2 (-(Oᵀ *ᵥ δ.ofLp)) : EuclideanSpace ℝ ι).ofLp))
        (x - y).ofLp := by
    rw [hz, Matrix.conj_gaussianKernel,
      show star (lam - (2 * s : ℂ) • (ofReal ∘ δ.ofLp)) =
        -(-star (lam - (2 * s : ℂ) • (ofReal ∘ δ.ofLp))) by rw [neg_neg],
      Matrix.gaussianKernel_neg_neg, hB, hL, Matrix.gaussianKernel_mul_mul_transpose hO]
    congr 1
    · rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
        hO']
    · have hd : star (ofReal ∘ δ.ofLp : ι → ℂ) = ofReal ∘ δ.ofLp :=
        funext fun j ↦ by simp
      have hc : star (2 * s : ℂ) = 2 * s := by simp
      have hm : (O.map ofReal)ᵀ *ᵥ (ofReal ∘ δ.ofLp) = ofReal ∘ (Oᵀ *ᵥ δ.ofLp) :=
        funext fun j ↦ by
          rw [← transpose_map]
          exact (RingHom.map_mulVec Complex.ofRealHom Oᵀ δ.ofLp j).symm
      rw [star_sub, star_smul, hc, hd, mulVec_neg, mulVec_sub, mulVec_smul, hm, ← transpose_map]
      ext j
      simp only [Pi.neg_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Function.comp_apply,
        ofReal_neg]
      ring
  simp only [regularizedKernel]
  rw [map_smulₛₗ]
  congr 1
  rw [map_mul, map_mul, map_mul, ← Complex.exp_conj, Complex.conj_ofReal, hG, hnorm, hinner]
  rw [map_mul, Complex.conj_ofReal, Complex.conj_I, ofReal_neg, neg_mul_neg]

end MeasureTheory.Lp
