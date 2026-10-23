/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.MultiscaleGreen

/-!
# The multiscale Green function with derivatives on both sides

The weighted `L²` decay of `G′(U) = (Ω₀ B Ω₀)⁻¹` (`multiscaleOperatorOn`) and of `D G′`
(`GibbsMeasure.Model.LatticeGauge.MultiscaleGreen`) extends to the derivatives on the right and
on both sides, `G′ D*` and `D G′ D*` (T. Bałaban, CMP 99 (1985), 389, (3.46), third and fifth
bounds, in `L²`, with Dirichlet conditions outside `S`):

* `norm_star_dotProduct_inv_multiscaleOperatorOn_conjTranspose_mulVec_le`:
  `‖⟨g, G′ D* h⟩‖ ≤ √(2 (1 + η²)) (1 - s)⁻¹ e^{-D₀} (∑ ℓ² ‖g‖² / γ)^{1/2} ‖h‖`;
* `norm_star_dotProduct_torusDiff_inv_multiscaleOperatorOn_conjTranspose_mulVec_le`:
  `‖⟨g, D G′ D* h⟩‖ ≤ (1 + η)² (1 - s)⁻¹ e^{-D₀} ‖g‖ ‖h‖`,

with `η² = 16 d m² ε² / γ`, `s = multiscaleError d m a γ ε`, `D₀` the layer distance (times `ε`)
between the supports, uniformly in `n`, `k`, the domains, `S` and the field. These are the
instances of the weighted Combes–Thomas estimates
`Matrix.norm_star_dotProduct_inv_mulVec_conjTranspose_mulVec_le_of_weighted` and
`Matrix.norm_star_dotProduct_mulVec_inv_mulVec_conjTranspose_mulVec_le_of_weighted`.
-/

@[expose] public section

open Finset Matrix

namespace LatticeGauge.Multiscale

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ} [NeZero n] {k : ℕ}
  {Ω : ℕ → Finset (ι → ZMod n)} {κ : Type*} [Fintype κ] [DecidableEq κ] {L : ℕ}
  {U : LatticeLink (ι → ZMod n) ι → unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)}
  {Q : Matrix ((ι → ZMod n) × κ) ((ι → ZMod n) × κ) ℂ} {a : ℝ}

theorem isHermitian_multiscaleOperatorOn (S : Finset (ι → ZMod n)) :
    (multiscaleOperatorOn S L k Ω U Q a).IsHermitian :=
  isHermitian_multiscaleOperator.submatrix _

/-- **The commutator with the inverse weights**: `e^{-ερ} D e^{ερ} - D` obeys the bound of
`sum_norm_torusDiff_exp_conj_sub_mulVec_sq_le_sqrt`. -/
theorem sum_norm_torusDiff_exp_conj_neg_sub_mulVec_sq_le_sqrt (hL : 1 ≤ L)
    (hΩ : ∀ j, 1 ≤ j → j < k → Ω (j + 1) ⊆ Ω j)
    (hblock : ∀ j, 1 ≤ j → j ≤ k → ∀ x y, blockCorner L j x = blockCorner L j y → x ∈ Ω j →
      y ∈ Ω j) {γ : ℝ} (hγ : 0 < γ) {F : Finset (ι → ZMod n)} (hF : F.Nonempty) {ε : ℝ}
    (hε : 0 ≤ ε) (hε1 : ε ≤ 1) (v : (ι → ZMod n) × κ → ℂ) :
    ∑ b, ‖((diagonal (fun b : ((ι → ZMod n) × ι) × κ ↦
          (Real.exp (-(ε * infLayerDist L k Ω F hF b.1.1)) : ℂ)) * torusDiffMatrix U *
        diagonal (fun x : (ι → ZMod n) × κ ↦
          (Real.exp (ε * infLayerDist L k Ω F hF x.1) : ℂ)) - torusDiffMatrix U) *ᵥ v) b‖ ^ 2 ≤
      Real.sqrt (16 * Fintype.card ι * Fintype.card κ ^ 2 * ε ^ 2 / γ) ^ 2 *
        ∑ x, γ / layerScale L k Ω x.1 ^ 2 * ‖v x‖ ^ 2 := by
  obtain ⟨hbond, -⟩ := weight_bounds hL hΩ hblock hF hε
  have hbond' : ∀ z μ, |-(ε * infLayerDist L k Ω F hF z) -
        -(ε * infLayerDist L k Ω F hF (z + Pi.single μ 1))| ≤ ε / layerScale L k Ω z ∧
      |-(ε * infLayerDist L k Ω F hF z) - -(ε * infLayerDist L k Ω F hF (z + Pi.single μ 1))| ≤
        ε / layerScale L k Ω (z + Pi.single μ 1) := fun z μ ↦ by
    rw [neg_sub_neg, abs_sub_comm]
    exact hbond z μ
  have h := sum_norm_torusDiff_exp_conj_sub_mulVec_sq_le (U := U) hL hε hε1 hbond' v
  simp only [neg_neg] at h
  rw [Real.sq_sqrt (by positivity)]
  refine h.trans (le_of_eq ?_)
  simp only [mul_sum]
  refine sum_congr rfl fun x _ ↦ ?_
  field_simp

/-- **Weighted `L²` decay of `G′ D*` with Dirichlet conditions** (CMP 99 (3.46), third bound, in
`L²`): for `g` on the sites of `F` and `h` on the bonds with `ε ρ_F ≥ D₀` at their initial sites,
`‖⟨g, G′ D* h⟩‖ ≤ √(2 (1 + η²)) (1 - s)⁻¹ e^{-D₀} (∑ ℓ² ‖g‖² / γ)^{1/2} ‖h‖`. -/
theorem norm_star_dotProduct_inv_multiscaleOperatorOn_conjTranspose_mulVec_le
    (hgeom : IsMultiscaleGeometry L k Ω) (ha : 0 ≤ a) {γ : ℝ} (hγ : 0 < γ)
    (hQ : IsCellAverage L k Ω U Q a γ)
    (S : Finset (ι → ZMod n)) {F : Finset (ι → ZMod n)} (hF : F.Nonempty) {ε : ℝ}
    (hε : 0 ≤ ε) (hε1 : ε ≤ 1)
    (hs : multiscaleError (Fintype.card ι) (Fintype.card κ) a γ ε < 1)
    {g : {x : (ι → ZMod n) × κ // x.1 ∈ S} → ℂ} {h : ((ι → ZMod n) × ι) × κ → ℂ}
    (hg : ∀ x, g x ≠ 0 → x.1.1 ∈ F) {D₀ : ℝ}
    (hh : ∀ b, h b ≠ 0 → D₀ ≤ ε * infLayerDist L k Ω F hF b.1.1) :
    ‖star g ⬝ᵥ ((multiscaleOperatorOn S L k Ω U Q a)⁻¹ *ᵥ
        (((torusDiffMatrix U).submatrix id Subtype.val)ᴴ *ᵥ h))‖ ≤
      Real.sqrt (2 * (1 + 16 * Fintype.card ι * Fintype.card κ ^ 2 * ε ^ 2 / γ)) *
        (1 - multiscaleError (Fintype.card ι) (Fintype.card κ) a γ ε)⁻¹ * Real.exp (-D₀) *
        (Real.sqrt (∑ x, ‖g x‖ ^ 2 / (γ / layerScale L k Ω x.1.1 ^ 2)) *
          Real.sqrt (∑ b, ‖h b‖ ^ 2)) := by
  obtain ⟨hL, hLn, hΩ, hblock⟩ := hgeom
  obtain ⟨hQsupp, hQent, hcell⟩ := hQ
  have hL0 : 0 < L := hL
  have he : Function.Injective
      (Subtype.val : {x : (ι → ZMod n) × κ // x.1 ∈ S} → (ι → ZMod n) × κ) :=
    Subtype.val_injective
  have hΓ : ∀ x : {x : (ι → ZMod n) × κ // x.1 ∈ S}, 0 < γ / layerScale L k Ω x.1.1 ^ 2 :=
    fun x ↦ by
      have := layerScale_pos (k := k) (Ω := Ω) hL0 x.1.1
      positivity
  have hA := Matrix.sum_mul_norm_sq_le_re_submatrix he
    (sum_div_mul_norm_sq_le_re_dotProduct_multiscaleOperator_mulVec hL0 hΩ hblock ha hcell)
  have hDm := Matrix.sum_norm_submatrix_mulVec_sq_le he
    (A := multiscaleOperator L k Ω U Q a) fun v ↦ sum_norm_torusDiffMatrix_mulVec_sq_le ha v
  have hconj := Matrix.re_submatrix_exp_conj he
    (re_dotProduct_multiscaleOperator_exp_conj (U := U) hL hLn hΩ hblock ha hQsupp hQent hγ hF hε)
  have hcomm := Matrix.sum_norm_submatrix_exp_conj_sub_mulVec_sq_le he
    (sum_norm_torusDiff_exp_conj_sub_mulVec_sq_le_sqrt (U := U) hL hΩ hblock hγ hF hε hε1)
  have hres := Matrix.norm_star_dotProduct_inv_mulVec_conjTranspose_mulVec_le_of_weighted
    (isHermitian_multiscaleOperatorOn S) hΓ hA hDm (multiscaleError_nonneg ha hγ) hs hconj
    hcomm (g := g) (fun z hz ↦ by simp only [infLayerDist_eq_zero hF (hg z hz), mul_zero]) hh
  rwa [Real.sq_sqrt (by positivity)] at hres

/-- **Weighted `L²` decay of `D G′ D*` with Dirichlet conditions** (CMP 99 (3.46), fifth bound,
in `L²`): for `h` on the bonds with initial sites in `F` and `g` on the bonds with `ε ρ_F ≥ D₀` at
their initial sites, `‖⟨g, D G′ D* h⟩‖ ≤ (1 + η)² (1 - s)⁻¹ e^{-D₀} ‖g‖ ‖h‖`. -/
theorem norm_star_dotProduct_torusDiff_inv_multiscaleOperatorOn_conjTranspose_mulVec_le
    (hgeom : IsMultiscaleGeometry L k Ω) (ha : 0 ≤ a) {γ : ℝ} (hγ : 0 < γ)
    (hQ : IsCellAverage L k Ω U Q a γ)
    (S : Finset (ι → ZMod n)) {F : Finset (ι → ZMod n)} (hF : F.Nonempty) {ε : ℝ}
    (hε : 0 ≤ ε) (hε1 : ε ≤ 1)
    (hs : multiscaleError (Fintype.card ι) (Fintype.card κ) a γ ε < 1)
    {g h : ((ι → ZMod n) × ι) × κ → ℂ} (hh : ∀ b, h b ≠ 0 → b.1.1 ∈ F) {D₀ : ℝ}
    (hg : ∀ b, g b ≠ 0 → D₀ ≤ ε * infLayerDist L k Ω F hF b.1.1) :
    ‖star g ⬝ᵥ ((torusDiffMatrix U).submatrix id Subtype.val *ᵥ
        ((multiscaleOperatorOn S L k Ω U Q a)⁻¹ *ᵥ
          (((torusDiffMatrix U).submatrix id Subtype.val)ᴴ *ᵥ h)))‖ ≤
      (1 + Real.sqrt (16 * Fintype.card ι * Fintype.card κ ^ 2 * ε ^ 2 / γ)) ^ 2 *
        (1 - multiscaleError (Fintype.card ι) (Fintype.card κ) a γ ε)⁻¹ * Real.exp (-D₀) *
        (Real.sqrt (∑ b, ‖g b‖ ^ 2) * Real.sqrt (∑ b, ‖h b‖ ^ 2)) := by
  obtain ⟨hL, hLn, hΩ, hblock⟩ := hgeom
  obtain ⟨hQsupp, hQent, hcell⟩ := hQ
  have hL0 : 0 < L := hL
  have he : Function.Injective
      (Subtype.val : {x : (ι → ZMod n) × κ // x.1 ∈ S} → (ι → ZMod n) × κ) :=
    Subtype.val_injective
  have hΓ : ∀ x : {x : (ι → ZMod n) × κ // x.1 ∈ S}, 0 < γ / layerScale L k Ω x.1.1 ^ 2 :=
    fun x ↦ by
      have := layerScale_pos (k := k) (Ω := Ω) hL0 x.1.1
      positivity
  have hA := Matrix.sum_mul_norm_sq_le_re_submatrix he
    (sum_div_mul_norm_sq_le_re_dotProduct_multiscaleOperator_mulVec hL0 hΩ hblock ha hcell)
  have hDm := Matrix.sum_norm_submatrix_mulVec_sq_le he
    (A := multiscaleOperator L k Ω U Q a) fun v ↦ sum_norm_torusDiffMatrix_mulVec_sq_le ha v
  have hconj := Matrix.re_submatrix_exp_conj he
    (re_dotProduct_multiscaleOperator_exp_conj (U := U) hL hLn hΩ hblock ha hQsupp hQent hγ hF hε)
  have hcomm := Matrix.sum_norm_submatrix_exp_conj_sub_mulVec_sq_le he
    (sum_norm_torusDiff_exp_conj_sub_mulVec_sq_le_sqrt (U := U) hL hΩ hblock hγ hF hε hε1)
  have hneg := sum_norm_torusDiff_exp_conj_neg_sub_mulVec_sq_le_sqrt (U := U) hL hΩ hblock hγ
    hF hε hε1
  have hneg' : ∀ v : (ι → ZMod n) × κ → ℂ, ∑ b, ‖((diagonal (fun b : ((ι → ZMod n) × ι) × κ ↦
        (Real.exp (-(ε * infLayerDist L k Ω F hF b.1.1)) : ℂ)) * torusDiffMatrix U *
      diagonal (fun x : (ι → ZMod n) × κ ↦
        (Real.exp (-(-(ε * infLayerDist L k Ω F hF x.1))) : ℂ)) - torusDiffMatrix U) *ᵥ v) b‖ ^ 2 ≤
      Real.sqrt (16 * Fintype.card ι * Fintype.card κ ^ 2 * ε ^ 2 / γ) ^ 2 *
        ∑ x, γ / layerScale L k Ω x.1 ^ 2 * ‖v x‖ ^ 2 := fun v ↦ by
    simpa only [neg_neg] using hneg v
  have hcomm'' := Matrix.sum_norm_submatrix_exp_conj_sub_mulVec_sq_le he hneg'
  exact Matrix.norm_star_dotProduct_mulVec_inv_mulVec_conjTranspose_mulVec_le_of_weighted hΓ hA hDm
    (multiscaleError_nonneg ha hγ) hs (Real.sqrt_nonneg _) hconj hcomm
    (fun v ↦ by simpa only [neg_neg] using hcomm'' v)
    (fun b hb ↦ by simp only [infLayerDist_eq_zero hF (hh b hb), mul_zero]) hg

end LatticeGauge.Multiscale
