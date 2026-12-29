/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.MultiscaleHessianCorrectionFlat
public import GibbsMeasure.Model.LatticeGauge.BackgroundHessianDecay
public import GibbsMeasure.Model.LatticeGauge.MultiscaleOneFormRowLocality
public import GibbsMeasure.Model.LatticeGauge.MultiscaleGaugePlaquette
public import GibbsMeasure.Model.LatticeGauge.MultiscaleLocalSupForm
public import GibbsMeasure.Mathlib.Analysis.Matrix.SymmetricFormEntry

/-!
# The entries of the Hessian beyond the curl

T. Bałaban, CMP 99 (1985), 389. The source's operators are on the `1`-forms of a domain `Ω₀` with
Dirichlet conditions on its complement (p. 417); here all links of the torus, at unit spacing,
with the objects of `MultiscaleHessianCorrection` at the colour field `Ad W`.

* `isSymm_hessianCurlDefect`: `Δ' = H - ½ Cᴴ C` ((3.10), p. 392) is a symmetric matrix;
* `norm_hessianCurlDefect_apply_le_of_plaquette`: under the smallness of the plaquette defects of
  `W`, every entry satisfies `‖Δ'(r, r')‖ ≤ 4 (d - 1) L² κ₁ (ℓ(r)⁻² + ℓ(r')⁻²)`: polarisation
  (`Matrix.IsSymm.norm_apply_le_of_norm_star_dotProduct_mulVec_le`) of the complex form bound
  `norm_star_dotProduct_hessianCurlDefect_mulVec_le_sum_norm_sq`;
* `hessianCurlDefect_apply_eq_zero_of_two_lt_torusDist`: `Δ'` has range two: its entry between two
  links whose base sites are more than `2` apart (`ℓ¹` distance of the torus) is `0`;
* `norm_euclideanField_hessianCurlDefect_mulVec_le_iSup_of_plaquette`: hence
  (`norm_euclideanField_mulVec_le_iSup_of_local`) the sup form
  `‖(Δ' v)(x)‖ ≤ e_* ℓ(x)⁻² sup_{dist(y, x) ≤ R ℓ(x)} ‖v(y)‖` for every `R ≥ 2`, with
  `e_* = 4 (d - 1) L² (1 + L²) κ₁ · #κ · d · e 4^d 2^d`;
* `sum_norm_hessianCurlDefect_apply_mul_layerScale_sq_le_of_plaquette`,
  `layerDist_layerCorner_le_of_hessianCurlDefect_apply_ne_zero`: the two premises on the local
  part of `IsUniformAveragingFrame.exists_pointwise_inv_add_le_local` at the local part `Δ'`
  (`∑_{r'} ‖Δ'(r, r')‖ ℓ(r')² ≤ √#κ L² e_*`, range `2 L + 2 d` in the layer distance of the
  corners), from the sup form through `MultiscaleLocalSupForm`;
* `blockSchurNorm_scale_mul_hessianCurlDefect_mul_scale_le_of_plaquette`: the premise on the block
  Schur norm of the part in the same theorem at `Δ'` (`≤ L √#κ e_* e^{2 σ (2 L + 2 d)} κ_σ`).
-/

@[expose] public section

open Finset Matrix
open scoped ComplexOrder Matrix.Norms.L2Operator

namespace LatticeGauge.Multiscale

variable {ι A κ : Type*} [Fintype ι] [LinearOrder ι] [CStarAlgebra A] [Fintype κ] [DecidableEq κ]
  {n : ℕ} [NeZero n]

/-- The range of the Hessian minus the full curl energy is at most two, for every
plaquette set and colour family. Both terms only read links in a common square. -/
theorem torusHessianMatrixOfFamily_sub_curl_apply_eq_zero_of_two_lt_torusDist
    (b : κ → selfAdjoint A) (τ : A →L[ℝ] ℝ) (htr : ∀ x y, τ (x * y) = τ (y * x))
    (W : LatticeLink (ι → ZMod n) ι → unitary A) (P : Finset (LatticePlaquette (ι → ZMod n) ι))
    (U : LatticeLink (ι → ZMod n) ι →
      unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))
    (r r' : ((ι → ZMod n) × ι) × κ) (h : 2 < torusDist r.1.1 r'.1.1) :
    (torusHessianMatrixOfFamily b τ P W - ((1 / 2 : ℝ) : ℂ) •
      ((covariantCurlMatrix (Pi.single · 1) U)ᴴ * covariantCurlMatrix (Pi.single · 1) U))
        r r' = 0 := by
  have hH : torusHessianMatrixOfFamily b τ P W r r' = 0 := by
    have hz := backgroundHessianOp_apply_eq_zero_of_torusDist W τ htr P univ b
      (linkLinearCombination b univ) (fun u l ↦ by simp [linkLinearCombination_apply])
      (⟨⟨r.1.1, r.1.2⟩, mem_univ _⟩, r.2) (⟨⟨r'.1.1, r'.1.2⟩, mem_univ _⟩, r'.2) h
    have hz' := congrArg (algebraMap ℝ ℂ) hz
    rw [map_zero] at hz'
    rw [torusHessianMatrixOfFamily, Matrix.map_apply, Matrix.submatrix_apply]
    convert hz'
  have hC : ((covariantCurlMatrix (Pi.single · 1) U)ᴴ *
      covariantCurlMatrix (Pi.single · 1) U) r r' = 0 := by
    rw [Matrix.mul_apply]
    refine Finset.sum_eq_zero fun q _ ↦ ?_
    by_cases h1 : covariantCurlMatrix (Pi.single · 1) U q r = 0
    · rw [conjTranspose_apply, h1, star_zero, zero_mul]
    by_cases h2 : covariantCurlMatrix (Pi.single · 1) U q r' = 0
    · rw [h2, mul_zero]
    exfalso
    have hd (z : ι → ZMod n) (hz : z = q.1.1 ∨ z = q.1.1 + Pi.single q.1.2.1 1 ∨
        z = q.1.1 + Pi.single q.1.2.2 1) : torusDist q.1.1 z ≤ 1 := by
      rcases hz with rfl | rfl | rfl
      · rw [torusDist_self]
        norm_num
      · exact torusDist_add_single_le _ _
      · exact torusDist_add_single_le _ _
    have h1' := hd _ (eq_or_of_covariantCurlMatrix_apply_ne_zero _ _ h1)
    have h2' := hd _ (eq_or_of_covariantCurlMatrix_apply_ne_zero _ _ h2)
    have ht := torusDist_triangle r.1.1 q.1.1 r'.1.1
    rw [torusDist_comm r.1.1 q.1.1] at ht
    linarith
  rw [Matrix.sub_apply, Matrix.smul_apply, hH, hC, smul_zero, sub_zero]

section Subspace

variable [PartialOrder A] [StarOrderedRing A] (L k : ℕ) (Ω : ℕ → Finset (ι → ZMod n))
  {𝔤 : Submodule ℝ A} (b : Module.Basis κ ℝ 𝔤) (h𝔤 : 𝔤 ≤ selfAdjoint.submodule ℝ A)
  (τ : A →ₚ[ℂ] ℂ) (htr : ∀ x y, τ (x * y) = τ (y * x))

local notation "τᵣ" => Complex.reCLM.comp
  (ContinuousLinearMap.restrictScalars ℝ (PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ))

variable (hb : ∀ i j, Complex.reCLM.comp (ContinuousLinearMap.restrictScalars ℝ
    (PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ)) ((b i : A) * b j) =
      if i = j then 1 else 0)
  (W : LatticeLink (ι → ZMod n) ι → unitary A)
  (hAd : ∀ l, 𝔤 ≤ 𝔤.comap (Unitary.conjRep ℝ A (W l)))

local notation "𝒱" => fun l ↦
  LinearMap.toEuclideanUnitary (LinearMap.restrict (Unitary.conjRep ℝ A (W l)) (hAd l)) b
    (Unitary.transpose_toMatrix_restrict_conjRep_mul_self (τ := τᵣ)
      (fun x y ↦ congrArg Complex.re (htr x y)) hb (hAd l))

local notation "𝒞" => covariantCurlMatrix (Pi.single · 1) 𝒱
local notation "𝒟" =>
  (torusHessianMatrixOfFamily (fun i ↦ Submodule.inclusion h𝔤 (b i)) τᵣ univ W -
    ((1 / 2 : ℝ) : ℂ) • (𝒞ᴴ * 𝒞))

/-- The curvature correction is symmetric in the real coordinates of the invariant subspace. -/
theorem isSymm_torusHessianMatrixOfFamily_sub_half_curl : Matrix.IsSymm 𝒟 := by
  have hC : 𝒞ᴴ = 𝒞ᵀ := by
    ext i j
    rw [conjTranspose_apply, transpose_apply, Complex.star_def]
    exact Complex.conj_eq_iff_im.2 (im_covariantCurlMatrix_conjRep_apply b (τ := τᵣ)
      (fun x y ↦ congrArg Complex.re (htr x y)) hb (Pi.single · 1) W hAd j i)
  have hH : (torusHessianMatrixOfFamily (fun i ↦ Submodule.inclusion h𝔤 (b i)) τᵣ univ W).IsSymm :=
    Matrix.IsSymm.ext fun i j ↦ by
      rw [← (isHermitian_torusHessianMatrixOfFamily
        (fun i ↦ Submodule.inclusion h𝔤 (b i)) τᵣ univ W).apply i j, Complex.star_def]
      exact (Complex.conj_eq_iff_im.2 rfl).symm
  rw [hC]
  unfold Matrix.IsSymm
  rw [transpose_sub, hH.eq, transpose_smul, transpose_mul, transpose_transpose]

/-- Polarisation gives the entry bound with the scales of both links. -/
theorem norm_torusHessianMatrixOfFamily_sub_half_curl_apply_le
    {κ₁ ϱ : ℝ} (hκ₁ : 0 ≤ κ₁) (hL : 1 ≤ L)
    (hΩ : ∀ j, 1 ≤ j → j < k → Ω (j + 1) ⊆ Ω j)
    (hsep : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j <
      ((SimpleGraph.addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n))).dist x y :
        ℝ))
    (hϱ : 4 * (L : ℝ) ≤ ϱ)
    (hW : ∀ p : LatticePlaquette (ι → ZMod n) ι,
      ‖((plaquetteHolonomy (Pi.single · 1) W p : unitary A) : A) - 1‖ ≤
        κ₁ / layerScale L k Ω p.site ^ 2)
    (r r' : ((ι → ZMod n) × ι) × κ) :
    ‖𝒟 r r'‖ ≤
      4 * ((Fintype.card ι - 1 : ℕ) : ℝ) * (L : ℝ) ^ 2 * κ₁ *
        (1 / layerScale L k Ω r.1.1 ^ 2 + 1 / layerScale L k Ω r'.1.1 ^ 2) := by
  have hform (v : ((ι → ZMod n) × ι) × κ → ℂ) :
      ‖star v ⬝ᵥ (𝒟 *ᵥ v)‖ ≤
        ∑ p : ((ι → ZMod n) × ι) × κ, 8 * ((Fintype.card ι - 1 : ℕ) : ℝ) * (L : ℝ) ^ 2 * κ₁ /
          layerScale L k Ω p.1.1 ^ 2 * ‖v p‖ ^ 2 := by
    refine (norm_star_dotProduct_torusHessianMatrixOfFamily_sub_half_curl_mulVec_le
      L k Ω b h𝔤 τ htr hb W hAd
      hκ₁ hL hΩ hsep hϱ hW v).trans (le_of_eq ?_)
    rw [Finset.mul_sum, Fintype.sum_prod_type]
    refine Fintype.sum_equiv LatticeLink.equivProd _ _ fun l ↦ ?_
    simp only [LatticeLink.equivProd_apply, Finset.sum_div, Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    ring
  have hs := isSymm_torusHessianMatrixOfFamily_sub_half_curl b h𝔤 τ htr hb W hAd
  refine (hs.norm_apply_le_of_norm_star_dotProduct_mulVec_le
    (w := fun p : ((ι → ZMod n) × ι) × κ ↦ 8 * ((Fintype.card ι - 1 : ℕ) : ℝ) * (L : ℝ) ^ 2 *
      κ₁ / layerScale L k Ω p.1.1 ^ 2) hform r r').trans (le_of_eq ?_)
  ring

/-- Local supremum bound on the curvature term, uniform in the fine and coarse volumes. -/
theorem norm_euclideanField_torusHessianMatrixOfFamily_sub_half_curl_mulVec_le_iSup
    {κ₁ ϱ R : ℝ}
    (hκ₁ : 0 ≤ κ₁) (hL : 1 ≤ L) (hΩ : ∀ j, 1 ≤ j → j < k → Ω (j + 1) ⊆ Ω j)
    (hsep : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j <
      ((SimpleGraph.addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n))).dist x y :
        ℝ))
    (hϱ : 4 * (L : ℝ) ≤ ϱ) (hR : 2 ≤ R)
    (hW : ∀ p : LatticePlaquette (ι → ZMod n) ι,
      ‖((plaquetteHolonomy (Pi.single · 1) W p : unitary A) : A) - 1‖ ≤
        κ₁ / layerScale L k Ω p.site ^ 2)
    (v : ((ι → ZMod n) × ι) × κ → ℂ) (x : (ι → ZMod n) × ι) :
    ‖euclideanField (𝒟 *ᵥ v) x‖ ≤
      4 * ((Fintype.card ι - 1 : ℕ) : ℝ) * (L : ℝ) ^ 2 * (1 + (L : ℝ) ^ 2) * κ₁ *
          (Fintype.card κ * (Fintype.card ι * (Real.exp 1 * 4 ^ Fintype.card ι *
            2 ^ Fintype.card ι))) / layerScale L k Ω x.1 ^ 2 *
        ⨆ y : {y : (ι → ZMod n) × ι //
          ((SimpleGraph.addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n))).dist
            y.1 x.1 : ℝ) ≤ R * layerScale L k Ω x.1}, ‖euclideanField v y.1‖ := by
  have hloc := torusHessianMatrixOfFamily_sub_curl_apply_eq_zero_of_two_lt_torusDist
    (fun i ↦ Submodule.inclusion h𝔤 (b i)) τᵣ (fun x y ↦ congrArg Complex.re (htr x y)) W univ 𝒱
  have hx0 : 0 < layerScale L k Ω x.1 := layerScale_pos (by omega) x.1
  have hx1 : 1 ≤ layerScale L k Ω x.1 := one_le_layerScale hL x.1
  have hc : 0 ≤ 4 * ((Fintype.card ι - 1 : ℕ) : ℝ) * (L : ℝ) ^ 2 * (1 + (L : ℝ) ^ 2) * κ₁ /
      layerScale L k Ω x.1 ^ 2 :=
    div_nonneg (mul_nonneg (by positivity) hκ₁) (by positivity)
  have hent (y : (ι → ZMod n) × ι) (i j : κ) :
      ‖𝒟 (x, i) (y, j)‖ ≤
        4 * ((Fintype.card ι - 1 : ℕ) : ℝ) * (L : ℝ) ^ 2 * (1 + (L : ℝ) ^ 2) * κ₁ /
          layerScale L k Ω x.1 ^ 2 := by
    by_cases hy : torusDist x.1 y.1 ≤ 2
    · have h1 := norm_torusHessianMatrixOfFamily_sub_half_curl_apply_le L k Ω b h𝔤 τ htr hb W hAd
        hκ₁ hL hΩ hsep hϱ hW (x, i) (y, j)
      have h2 : 1 / layerScale L k Ω y.1 ^ 2 ≤ (L : ℝ) ^ 2 * 1 / layerScale L k Ω x.1 ^ 2 :=
        div_layerScale_sq_le_of_torusDist_le hL hΩ hsep (r := 2) (by norm_num)
          (by linarith only [hϱ]) (hy.trans (by linarith only [hx1])) zero_le_one
      refine h1.trans (le_of_le_of_eq (mul_le_mul_of_nonneg_left (add_le_add le_rfl h2)
        (mul_nonneg (by positivity) hκ₁)) ?_)
      ring
    · rw [hloc (x, i) (y, j) (not_le.1 hy), norm_zero]
      exact hc
  refine (norm_euclideanField_mulVec_le_iSup_of_local _ v x (ρ := 2) (by norm_num) hc
    (fun y hy i j ↦ hloc (x, i) (y, j) hy) hent
    (fun y ↦ ((SimpleGraph.addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n))).dist
      y.1 x.1 : ℝ) ≤ R * layerScale L k Ω x.1) fun y hy ↦ ?_).trans (le_of_eq ?_)
  · have h1 := dist_le_torusDist y.1 x.1
    rw [torusDist_comm] at h1
    have h2 : R ≤ R * layerScale L k Ω x.1 := le_mul_of_one_le_right (by linarith only [hR]) hx1
    linarith only [h1, hy, hR, h2]
  · ring

/-- Weighted row sum for the curvature term on the restricted colour space. -/
theorem sum_norm_torusHessianMatrixOfFamily_sub_half_curl_mul_layerScale_sq_le
    {κ₁ ϱ : ℝ}
    (hκ₁ : 0 ≤ κ₁) (hL : 1 ≤ L) (hΩ : ∀ j, 1 ≤ j → j < k → Ω (j + 1) ⊆ Ω j)
    (hsep : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j <
      ((SimpleGraph.addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n))).dist x y :
        ℝ))
    (hϱ : 4 * (L : ℝ) ≤ ϱ)
    (hW : ∀ p : LatticePlaquette (ι → ZMod n) ι,
      ‖((plaquetteHolonomy (Pi.single · 1) W p : unitary A) : A) - 1‖ ≤
        κ₁ / layerScale L k Ω p.site ^ 2)
    (r : ((ι → ZMod n) × ι) × κ) :
    ∑ r', ‖𝒟 r r'‖ * layerScale L k Ω r'.1.1 ^ 2 ≤
      √(Fintype.card κ) * (L : ℝ) ^ 2 *
        (4 * ((Fintype.card ι - 1 : ℕ) : ℝ) * (L : ℝ) ^ 2 * (1 + (L : ℝ) ^ 2) * κ₁ *
          (Fintype.card κ * (Fintype.card ι * (Real.exp 1 * 4 ^ Fintype.card ι *
            2 ^ Fintype.card ι)))) :=
  sum_norm_apply_mul_layerScale_sq_le_of_norm_euclideanField_mulVec_le_iSup hL hΩ hsep (R := 2)
    zero_le_two (by linarith only [hϱ]) (mul_nonneg (mul_nonneg (by positivity) hκ₁)
      (by positivity)) _
    (fun v x ↦ norm_euclideanField_torusHessianMatrixOfFamily_sub_half_curl_mulVec_le_iSup
      L k Ω b h𝔤 τ htr hb W hAd (R := 2) hκ₁ hL hΩ hsep
        hϱ le_rfl hW v x) r

/-- Nonzero entries couple only cells within bounded layer distance. -/
theorem layerDist_layerCorner_le_of_torusHessianMatrixOfFamily_sub_half_curl_ne_zero
    {κ₁ ϱ : ℝ}
    (hgeom : IsMultiscaleGeometry L k Ω) (hκ₁ : 0 ≤ κ₁)
    (hsep : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j <
      ((SimpleGraph.addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n))).dist x y :
        ℝ))
    (hϱ : 4 * (L : ℝ) ≤ ϱ)
    (hW : ∀ p : LatticePlaquette (ι → ZMod n) ι,
      ‖((plaquetteHolonomy (Pi.single · 1) W p : unitary A) : A) - 1‖ ≤
        κ₁ / layerScale L k Ω p.site ^ 2)
    (r r' : ((ι → ZMod n) × ι) × κ) (h : 𝒟 r r' ≠ 0) :
    layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n)))
      (L : ℝ) k Ω (layerCorner L k Ω r.1.1) (layerCorner L k Ω r'.1.1) ≤
        2 * L + 2 * Fintype.card ι :=
  layerDist_layerCorner_le_of_norm_euclideanField_mulVec_le_iSup hgeom hsep (R := 2) zero_le_two
    (by linarith only [hϱ]) _
    (fun v x ↦ norm_euclideanField_torusHessianMatrixOfFamily_sub_half_curl_mulVec_le_iSup
      L k Ω b h𝔤 τ htr hb W hAd (R := 2) hκ₁ hgeom.one_le hgeom.nested hsep
        hϱ le_rfl hW v x) r r' h

/-- Exponential block Schur bound for the scaled curvature term. -/
theorem blockSchurNorm_scale_torusHessianMatrixOfFamily_sub_half_curl_scale_le
    {κ₁ ϱ σ : ℝ}
    (hgeom : IsMultiscaleGeometry L k Ω) (hκ₁ : 0 ≤ κ₁) (hϱ1 : 1 < ϱ)
    (hsep : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j <
      ((SimpleGraph.addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n))).dist x y :
        ℝ))
    (hϱ : 4 * (L : ℝ) ≤ ϱ) (hσ : 0 < σ)
    (hcond : 2 * Fintype.card ι * Real.log L ≤ σ / 2 * (ϱ - 1))
    (hW : ∀ p : LatticePlaquette (ι → ZMod n) ι,
      ‖((plaquetteHolonomy (Pi.single · 1) W p : unitary A) : A) - 1‖ ≤
        κ₁ / layerScale L k Ω p.site ^ 2) :
    (blockSchurNorm (expWeight σ (layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
        (Pi.single μ 1 : ι → ZMod n))) (L : ℝ) k Ω))
      (fun q : ((ι → ZMod n) × ι) × κ ↦ layerCorner L k Ω q.1.1)
      (fun q : ((ι → ZMod n) × ι) × κ ↦ layerCorner L k Ω q.1.1)
      (diagonal (fun q : ((ι → ZMod n) × ι) × κ ↦ (layerScale L k Ω q.1.1 : ℂ)) *
        𝒟 *
          diagonal (fun q : ((ι → ZMod n) × ι) × κ ↦ (layerScale L k Ω q.1.1 : ℂ))) : ℝ) ≤
      L * √(Fintype.card κ) *
          (4 * ((Fintype.card ι - 1 : ℕ) : ℝ) * (L : ℝ) ^ 2 * (1 + (L : ℝ) ^ 2) * κ₁ *
            (Fintype.card κ * (Fintype.card ι * (Real.exp 1 * 4 ^ Fintype.card ι *
              2 ^ Fintype.card ι)))) *
        Real.exp (2 * σ * (2 * L + 2 * Fintype.card ι)) * layerSumConst (Fintype.card ι) L σ :=
  blockSchurNorm_scale_mul_scale_le_of_norm_euclideanField_mulVec_le_iSup hgeom hϱ1 hsep (R := 2)
    zero_le_two (by linarith only [hϱ])
    (mul_nonneg (mul_nonneg (by positivity) hκ₁) (by positivity)) hσ hcond _
    ((isHermitian_torusHessianMatrixOfFamily (fun i ↦ Submodule.inclusion h𝔤 (b i)) τᵣ univ W).sub
      ((isHermitian_conjTranspose_mul_self 𝒞).smul (show IsSelfAdjoint ((1 / 2 : ℝ) : ℂ) by
        rw [IsSelfAdjoint, Complex.star_def, Complex.conj_ofReal])))
    (fun v x ↦ norm_euclideanField_torusHessianMatrixOfFamily_sub_half_curl_mulVec_le_iSup
      L k Ω b h𝔤 τ htr hb W hAd (R := 2) hκ₁ hgeom.one_le hgeom.nested hsep
        hϱ le_rfl hW v x)

end Subspace

variable [PartialOrder A] [StarOrderedRing A] (L k : ℕ) (Ω : ℕ → Finset (ι → ZMod n))
  (b : Module.Basis κ ℝ (selfAdjoint A)) (τ : A →ₚ[ℂ] ℂ) (htr : ∀ x y, τ (x * y) = τ (y * x))
  (hb : ∀ c c', Complex.reCLM.comp (ContinuousLinearMap.restrictScalars ℝ
    (PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ)) ((b c : A) * b c') =
      if c = c' then 1 else 0)
  (W : LatticeLink (ι → ZMod n) ι → unitary A)

/-- **`Δ'` is symmetric** (the source's operator is on a domain with Dirichlet conditions,
T. Bałaban, CMP 99 (1985), 389, p. 417; here all links of the torus): it is Hermitian
(`isHermitian_hessianCurlDefect`) with real entries (`im_hessianCurlDefect_apply`). -/
theorem isSymm_hessianCurlDefect : (hessianCurlDefect b τ htr hb W).IsSymm :=
  isSymm_torusHessianMatrixOfFamily_sub_half_curl
    (𝔤 := selfAdjoint.submodule ℝ A) b le_rfl τ htr hb W
    (fun l ↦ Submodule.IsUnitaryConjInvariant.le_comap (W l))

/-- **The entries of `Δ'`** (the source's operator is on a domain with Dirichlet conditions,
T. Bałaban, CMP 99 (1985), 389, p. 417; here all links of the torus; the hypothesis is the
smallness of the plaquette defects of the field `W` itself, not the source's (3.35)): for `b`
orthonormal for the real part of `τ`, nested domains with separation `ϱ ≥ 4 L` and
`‖W(∂p) - 1‖ ≤ κ₁ ℓ(p)⁻²` for every plaquette, every entry of `Δ' = H - ½ Cᴴ C` ((3.10),
p. 392) satisfies `‖Δ'(r, r')‖ ≤ 4 (d - 1) L² κ₁ (ℓ(r)⁻² + ℓ(r')⁻²)`, `ℓ(r)` the scale of the
base site of the link of `r`. The diagonal is included (`r = r'`). Polarisation
(`Matrix.IsSymm.norm_apply_le_of_norm_star_dotProduct_mulVec_le`) of the complex form bound
`norm_star_dotProduct_hessianCurlDefect_mulVec_le_sum_norm_sq`, written over the coordinates
with the weights `8 (d - 1) L² κ₁ ℓ⁻²`; `Δ'` is symmetric (`isSymm_hessianCurlDefect`). -/
theorem norm_hessianCurlDefect_apply_le_of_plaquette {κ₁ ϱ : ℝ} (hκ₁ : 0 ≤ κ₁) (hL : 1 ≤ L)
    (hΩ : ∀ j, 1 ≤ j → j < k → Ω (j + 1) ⊆ Ω j)
    (hsep : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j <
      ((SimpleGraph.addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n))).dist x y :
        ℝ))
    (hϱ : 4 * (L : ℝ) ≤ ϱ)
    (hW : ∀ p : LatticePlaquette (ι → ZMod n) ι,
      ‖((plaquetteHolonomy (Pi.single · 1) W p : unitary A) : A) - 1‖ ≤
        κ₁ / layerScale L k Ω p.site ^ 2)
    (r r' : ((ι → ZMod n) × ι) × κ) :
    ‖hessianCurlDefect b τ htr hb W r r'‖ ≤
      4 * ((Fintype.card ι - 1 : ℕ) : ℝ) * (L : ℝ) ^ 2 * κ₁ *
        (1 / layerScale L k Ω r.1.1 ^ 2 + 1 / layerScale L k Ω r'.1.1 ^ 2) :=
  norm_torusHessianMatrixOfFamily_sub_half_curl_apply_le L k Ω
    (𝔤 := selfAdjoint.submodule ℝ A) b le_rfl τ htr hb W
    (fun l ↦ Submodule.IsUnitaryConjInvariant.le_comap (W l)) hκ₁ hL hΩ hsep hϱ hW r r'

/-- The real part of the trace. -/
local notation "τᵣ" => Complex.reCLM.comp
  (ContinuousLinearMap.restrictScalars ℝ (PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ))

/-- The colour field `Ad W` in the coordinates of `b`. -/
local notation "𝒰" W =>
  fun l ↦ selfAdjoint.adjointColour b τᵣ (fun x y ↦ congrArg Complex.re (htr x y)) hb (W l)

/-- **`Δ'` has range two** (the source's operator is on a domain with Dirichlet conditions,
T. Bałaban, CMP 99 (1985), 389, p. 417; here all links of the torus): at every background `W`,
the entry of `Δ' = H - ½ Cᴴ C` between two links whose base sites are more than `2` apart in the
`ℓ¹` distance of the torus is `0`. The Hessian `H` reads a plaquette only through the links based
within distance `1` of its base site (`backgroundHessianOp_apply_eq_zero_of_torusDist`); the row of
the curl `C` at `(x, μ, ν)` reads only links based at `x`, `x + e_μ`, `x + e_ν`
(`eq_or_of_covariantCurlMatrix_apply_ne_zero`). -/
theorem hessianCurlDefect_apply_eq_zero_of_two_lt_torusDist (r r' : ((ι → ZMod n) × ι) × κ)
    (h : 2 < torusDist r.1.1 r'.1.1) : hessianCurlDefect b τ htr hb W r r' = 0 :=
  torusHessianMatrixOfFamily_sub_curl_apply_eq_zero_of_two_lt_torusDist (⇑b) τᵣ
    (fun x y ↦ congrArg Complex.re (htr x y)) W univ (𝒰 W) r r' h

/-- **The sup form of `Δ'`: a row of `Δ'` is bounded by the supremum of the field near its link**
(the source's operator is on a domain with Dirichlet conditions, T. Bałaban, CMP 99 (1985), 389,
p. 417; here all links of the torus; the hypothesis is the smallness of the plaquette defects of
`W` itself, not the source's (3.35)): under the hypotheses of
`norm_hessianCurlDefect_apply_le_of_plaquette`, for every `R ≥ 2`, every vector `v` and every
link `x`, `‖(Δ' v)(x)‖ ≤ e_* ℓ(x)⁻² sup ‖v(y)‖` over the links `y` with
`dist(y, x) ≤ R ℓ(x)` (`dist` the graph distance of the torus, `ℓ` the scale of the base site),
`e_* = 4 (d - 1) L² (1 + L²) κ₁ · #κ · d · e 4^d 2^d`. The range of `Δ'` is `2`
(`hessianCurlDefect_apply_eq_zero_of_two_lt_torusDist`); on it `ℓ(y)⁻² ≤ L² ℓ(x)⁻²`
(`div_layerScale_sq_le_of_torusDist_le`, separation `ϱ ≥ 4 L`); the entries are bounded by
`norm_hessianCurlDefect_apply_le_of_plaquette`; the count is
`norm_euclideanField_mulVec_le_iSup_of_local` at `ρ = 2`. -/
theorem norm_euclideanField_hessianCurlDefect_mulVec_le_iSup_of_plaquette {κ₁ ϱ R : ℝ}
    (hκ₁ : 0 ≤ κ₁) (hL : 1 ≤ L) (hΩ : ∀ j, 1 ≤ j → j < k → Ω (j + 1) ⊆ Ω j)
    (hsep : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j <
      ((SimpleGraph.addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n))).dist x y :
        ℝ))
    (hϱ : 4 * (L : ℝ) ≤ ϱ) (hR : 2 ≤ R)
    (hW : ∀ p : LatticePlaquette (ι → ZMod n) ι,
      ‖((plaquetteHolonomy (Pi.single · 1) W p : unitary A) : A) - 1‖ ≤
        κ₁ / layerScale L k Ω p.site ^ 2)
    (v : ((ι → ZMod n) × ι) × κ → ℂ) (x : (ι → ZMod n) × ι) :
    ‖euclideanField (hessianCurlDefect b τ htr hb W *ᵥ v) x‖ ≤
      4 * ((Fintype.card ι - 1 : ℕ) : ℝ) * (L : ℝ) ^ 2 * (1 + (L : ℝ) ^ 2) * κ₁ *
          (Fintype.card κ * (Fintype.card ι * (Real.exp 1 * 4 ^ Fintype.card ι *
            2 ^ Fintype.card ι))) / layerScale L k Ω x.1 ^ 2 *
        ⨆ y : {y : (ι → ZMod n) × ι //
          ((SimpleGraph.addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n))).dist
            y.1 x.1 : ℝ) ≤ R * layerScale L k Ω x.1}, ‖euclideanField v y.1‖ :=
  norm_euclideanField_torusHessianMatrixOfFamily_sub_half_curl_mulVec_le_iSup L k Ω
    (𝔤 := selfAdjoint.submodule ℝ A) b le_rfl τ htr hb W
    (fun l ↦ Submodule.IsUnitaryConjInvariant.le_comap (W l)) hκ₁ hL hΩ hsep hϱ hR hW v x

/-- **The scale-weighted row sums of `Δ'`** (the premise on the scalar row sums of the local part
in `IsUniformAveragingFrame.exists_pointwise_inv_add_le_local`, at the local part `Δ'`; the
source's operator is on a domain with Dirichlet conditions, T. Bałaban, CMP 99 (1985), 389,
p. 417, here all links of the torus): under the hypotheses of
`norm_hessianCurlDefect_apply_le_of_plaquette`, `∑_{r'} ‖Δ'(r, r')‖ ℓ(r')² ≤ √#κ L² e_*` for every
row `r`, `e_*` the constant of `norm_euclideanField_hessianCurlDefect_mulVec_le_iSup_of_plaquette`:
that sup form at `R = 2` and
`sum_norm_apply_mul_layerScale_sq_le_of_norm_euclideanField_mulVec_le_iSup`. -/
theorem sum_norm_hessianCurlDefect_apply_mul_layerScale_sq_le_of_plaquette {κ₁ ϱ : ℝ}
    (hκ₁ : 0 ≤ κ₁) (hL : 1 ≤ L) (hΩ : ∀ j, 1 ≤ j → j < k → Ω (j + 1) ⊆ Ω j)
    (hsep : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j <
      ((SimpleGraph.addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n))).dist x y :
        ℝ))
    (hϱ : 4 * (L : ℝ) ≤ ϱ)
    (hW : ∀ p : LatticePlaquette (ι → ZMod n) ι,
      ‖((plaquetteHolonomy (Pi.single · 1) W p : unitary A) : A) - 1‖ ≤
        κ₁ / layerScale L k Ω p.site ^ 2)
    (r : ((ι → ZMod n) × ι) × κ) :
    ∑ r', ‖hessianCurlDefect b τ htr hb W r r'‖ * layerScale L k Ω r'.1.1 ^ 2 ≤
      √(Fintype.card κ) * (L : ℝ) ^ 2 *
        (4 * ((Fintype.card ι - 1 : ℕ) : ℝ) * (L : ℝ) ^ 2 * (1 + (L : ℝ) ^ 2) * κ₁ *
          (Fintype.card κ * (Fintype.card ι * (Real.exp 1 * 4 ^ Fintype.card ι *
            2 ^ Fintype.card ι)))) :=
  sum_norm_torusHessianMatrixOfFamily_sub_half_curl_mul_layerScale_sq_le L k Ω
    (𝔤 := selfAdjoint.submodule ℝ A) b le_rfl τ htr hb W
    (fun l ↦ Submodule.IsUnitaryConjInvariant.le_comap (W l)) hκ₁ hL hΩ hsep hϱ hW r

/-- **The range of `Δ'` in the layer distance of the corners** (the premise on the range of the
local part in `IsUniformAveragingFrame.exists_pointwise_inv_add_le_local`, at the local part `Δ'`;
the source's operator is on a domain with Dirichlet conditions, T. Bałaban, CMP 99 (1985), 389,
p. 417, here all links of the torus): on a multiscale geometry, under the hypotheses of
`norm_hessianCurlDefect_apply_le_of_plaquette`, `Δ'(r, r') ≠ 0` implies
`D(r(r), r(r')) ≤ 2 L + 2 d`: the sup form at `R = 2` and
`layerDist_layerCorner_le_of_norm_euclideanField_mulVec_le_iSup`. -/
theorem layerDist_layerCorner_le_of_hessianCurlDefect_apply_ne_zero {κ₁ ϱ : ℝ}
    (hgeom : IsMultiscaleGeometry L k Ω) (hκ₁ : 0 ≤ κ₁)
    (hsep : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j <
      ((SimpleGraph.addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n))).dist x y :
        ℝ))
    (hϱ : 4 * (L : ℝ) ≤ ϱ)
    (hW : ∀ p : LatticePlaquette (ι → ZMod n) ι,
      ‖((plaquetteHolonomy (Pi.single · 1) W p : unitary A) : A) - 1‖ ≤
        κ₁ / layerScale L k Ω p.site ^ 2)
    (r r' : ((ι → ZMod n) × ι) × κ) (h : hessianCurlDefect b τ htr hb W r r' ≠ 0) :
    layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n)))
      (L : ℝ) k Ω (layerCorner L k Ω r.1.1) (layerCorner L k Ω r'.1.1) ≤
        2 * L + 2 * Fintype.card ι :=
  layerDist_layerCorner_le_of_torusHessianMatrixOfFamily_sub_half_curl_ne_zero L k Ω
    (𝔤 := selfAdjoint.submodule ℝ A) b le_rfl τ htr hb W
    (fun l ↦ Submodule.IsUnitaryConjInvariant.le_comap (W l)) hgeom hκ₁ hsep hϱ hW r r' h

/-- **The block Schur norm of `S Δ' S`** (the premise on the block Schur norm of the part of the
operator in `IsUniformAveragingFrame.exists_pointwise_inv_add_le_local`, at the local part `Δ'`,
`S = diag ℓ`, labels the corners of the cells, weight `e^{σ D}`; the source's operator is on a
domain with Dirichlet conditions, T. Bałaban, CMP 99 (1985), 389, p. 417, here all links of the
torus): under the hypotheses of `norm_hessianCurlDefect_apply_le_of_plaquette` on a multiscale
geometry separated by `ϱ > 1`, at a rate `σ > 0` with the counting condition
`2 d log L ≤ (σ / 2) (ϱ - 1)` (the condition of the same form in that theorem), the block Schur norm
of `S Δ' S` is at most `L √#κ e_* e^{2 σ (2 L + 2 d)} κ_σ`, `e_*` the constant of
`norm_euclideanField_hessianCurlDefect_mulVec_le_iSup_of_plaquette`: that sup form at `R = 2`,
`Δ'` Hermitian (`isHermitian_hessianCurlDefect`), and
`blockSchurNorm_scale_mul_scale_le_of_norm_euclideanField_mulVec_le_iSup`. -/
theorem blockSchurNorm_scale_mul_hessianCurlDefect_mul_scale_le_of_plaquette {κ₁ ϱ σ : ℝ}
    (hgeom : IsMultiscaleGeometry L k Ω) (hκ₁ : 0 ≤ κ₁) (hϱ1 : 1 < ϱ)
    (hsep : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j <
      ((SimpleGraph.addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n))).dist x y :
        ℝ))
    (hϱ : 4 * (L : ℝ) ≤ ϱ) (hσ : 0 < σ)
    (hcond : 2 * Fintype.card ι * Real.log L ≤ σ / 2 * (ϱ - 1))
    (hW : ∀ p : LatticePlaquette (ι → ZMod n) ι,
      ‖((plaquetteHolonomy (Pi.single · 1) W p : unitary A) : A) - 1‖ ≤
        κ₁ / layerScale L k Ω p.site ^ 2) :
    (blockSchurNorm (expWeight σ (layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
        (Pi.single μ 1 : ι → ZMod n))) (L : ℝ) k Ω))
      (fun q : ((ι → ZMod n) × ι) × κ ↦ layerCorner L k Ω q.1.1)
      (fun q : ((ι → ZMod n) × ι) × κ ↦ layerCorner L k Ω q.1.1)
      (diagonal (fun q : ((ι → ZMod n) × ι) × κ ↦ (layerScale L k Ω q.1.1 : ℂ)) *
        hessianCurlDefect b τ htr hb W *
          diagonal (fun q : ((ι → ZMod n) × ι) × κ ↦ (layerScale L k Ω q.1.1 : ℂ))) : ℝ) ≤
      L * √(Fintype.card κ) *
          (4 * ((Fintype.card ι - 1 : ℕ) : ℝ) * (L : ℝ) ^ 2 * (1 + (L : ℝ) ^ 2) * κ₁ *
            (Fintype.card κ * (Fintype.card ι * (Real.exp 1 * 4 ^ Fintype.card ι *
              2 ^ Fintype.card ι)))) *
        Real.exp (2 * σ * (2 * L + 2 * Fintype.card ι)) * layerSumConst (Fintype.card ι) L σ :=
  blockSchurNorm_scale_torusHessianMatrixOfFamily_sub_half_curl_scale_le L k Ω
    (𝔤 := selfAdjoint.submodule ℝ A) b le_rfl τ htr hb W
    (fun l ↦ Submodule.IsUnitaryConjInvariant.le_comap (W l)) hgeom hκ₁ hϱ1 hsep hϱ hσ hcond hW

end LatticeGauge.Multiscale

/-- info:
'LatticeGauge.Multiscale.isSymm_hessianCurlDefect'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.isSymm_hessianCurlDefect

/-- info:
'LatticeGauge.Multiscale.norm_hessianCurlDefect_apply_le_of_plaquette'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.norm_hessianCurlDefect_apply_le_of_plaquette

/-- info:
'LatticeGauge.Multiscale.hessianCurlDefect_apply_eq_zero_of_two_lt_torusDist'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.hessianCurlDefect_apply_eq_zero_of_two_lt_torusDist

/-- info:
'LatticeGauge.Multiscale.norm_euclideanField_hessianCurlDefect_mulVec_le_iSup_of_plaquette'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.norm_euclideanField_hessianCurlDefect_mulVec_le_iSup_of_plaquette

/-- info:
'LatticeGauge.Multiscale.sum_norm_hessianCurlDefect_apply_mul_layerScale_sq_le_of_plaquette'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.sum_norm_hessianCurlDefect_apply_mul_layerScale_sq_le_of_plaquette

/-- info:
'LatticeGauge.Multiscale.layerDist_layerCorner_le_of_hessianCurlDefect_apply_ne_zero'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.layerDist_layerCorner_le_of_hessianCurlDefect_apply_ne_zero

/-- info:
'LatticeGauge.Multiscale.blockSchurNorm_scale_mul_hessianCurlDefect_mul_scale_le_of_plaquette'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.blockSchurNorm_scale_mul_hessianCurlDefect_mul_scale_le_of_plaquette
