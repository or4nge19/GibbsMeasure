/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.MultiscaleOneFormConjugationBackground
public import GibbsMeasure.Model.LatticeGauge.MultiscaleLineCovarianceDecay

/-!
# Exponential decay of the inverse of the `1`-form operator at a background

NO PRINTED COUNTERPART: an internal step toward the bounds of the propagators of the `1`-forms
at an external field (T. Bałaban, CMP 99 (1985), 389, Theorem 3.12, p. 423, and (3.133), p. 422),
which the
print obtains through the random walk expansions of its Sect. C. AGAINST THE PRINT'S SETTING,
FIRST: both statements are REDUCTIONS, on the lower bound `γ ‖S⁻¹ w‖² ≤ Re ⟨w, T w⟩` of the
operator `T = Δ₁(U) + M` (the premise named first) and on the block Schur bound `𝒩_ν(S M S) ≤ m₀`
of its part `M` other than the Hodge Laplacian `Δ₁(U) = ½ C(U)ᴴ C(U) + D(U) D(U)ᴴ`; the background
enters through its plaquettes only (`MultiscaleOneFormConjugationBackground`); `T` is the matrix
on the bonds of the torus read on `BondOn univ κ`, the index of `multiscaleOneFormOperator univ`.
`S` is the scale `ℓ` of the base site of a bond.

* `norm_star_dotProduct_inv_oneFormLaplacian_add_le`: for sources `f` in `F` and outputs `g`
  where `t · dist(·, F) ≥ D₀` (at the base sites), `|⟨g, T⁻¹ f⟩| ≤ (2/γ) e^{-D₀} ‖S g‖ ‖S f‖`,
  from the cost of the conjugated form (`abs_re_dotProduct_exp_conj_oneFormLaplacian_add_sub_le`)
  and `Matrix.norm_star_dotProduct_inv_submatrix_le_of_scaled`;
* `isUnit_and_blockNorm_scale_inv_mul_inv_oneFormLaplacian_add_le`: `T` is invertible and the
  blocks of `S⁻¹ T⁻¹ S⁻¹` between the cells of the corners `y`, `z` are at most
  `(2/γ) e^{2 d t} e^{-t D(y, z)}`, `D` the layer distance
  (`blockNorm_scale_inv_mul_scale_inv_le`).

The flat counterparts are `norm_star_dotProduct_inv_multiscaleOneFormOperator_le` and the first
estimate of the blocks of `A = S⁻¹ G S⁻¹` in `MultiscaleLineCovarianceDecay`.

## References

* T. Bałaban, *Propagators for lattice gauge theories in a background field*, Comm. Math. Phys.
  99 (1985), 389–434, Sect. C, (3.133), p. 422, Theorem 3.12, p. 423.
-/

@[expose] public section

open Finset Matrix
open scoped NNReal Matrix.Norms.L2Operator

namespace LatticeGauge.Multiscale

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {n : ℕ} [NeZero n] {κ : Type*} [Fintype κ]
  [DecidableEq κ] {L k : ℕ} {Ω : ℕ → Finset (ι → ZMod n)}

/-- The colour space. -/
local notation "𝔼" => EuclideanSpace ℂ κ

/-- The nearest-neighbour graph of the discrete torus `(ℤ/n)^ι`. -/
local notation "𝕋" => SimpleGraph.addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n))

/-- **Weighted decay of the inverse of the `1`-form operator at a background** (REDUCTION; the
premise named first is the lower bound `γ ‖S⁻¹ w‖² ≤ Re ⟨w, T w⟩` of `T = Δ₁(U) + M` on the
bonds of the torus; NO PRINTED COUNTERPART: toward T. Bałaban, CMP 99 (1985), 389,
Theorem 3.12, p. 423, (3.133), p. 422): under the hypotheses of
`re_dotProduct_exp_conj_oneFormLaplacian_add_ge`, for `f` supported (at the base sites) in `F`
and `t · dist(·, F) ≥ D₀` on the support of `g`, `|⟨g, T⁻¹ f⟩| ≤ (2/γ) e^{-D₀} ‖S g‖ ‖S f‖`, `T`
read on `BondOn univ κ`: the conjugation by `e^{t dist(·, F)}` costs at most `(γ/4) ‖S⁻¹ w‖²`
(`abs_re_dotProduct_exp_conj_oneFormLaplacian_add_sub_le`), and
`Matrix.norm_star_dotProduct_inv_submatrix_le_of_scaled`. The flat counterpart is
`norm_star_dotProduct_inv_multiscaleOneFormOperator_le`. -/
theorem norm_star_dotProduct_inv_oneFormLaplacian_add_le
    {U : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼)}
    {M : Matrix (((ι → ZMod n) × ι) × κ) (((ι → ZMod n) × ι) × κ) ℂ} {γ : ℝ}
    (hB : ∀ w : ((ι → ZMod n) × ι) × κ → ℂ,
      γ * ∑ b, ‖w b‖ ^ 2 / layerScale L k Ω b.1.1 ^ 2 ≤
        RCLike.re (star w ⬝ᵥ ((((1 / 2 : ℝ) : ℂ) • ((covariantCurlMatrix (Pi.single · 1) U)ᴴ *
          covariantCurlMatrix (Pi.single · 1) U) + torusDiffMatrix U * (torusDiffMatrix U)ᴴ +
          M) *ᵥ w)))
    (hγ : 0 < γ) (hgeom : IsMultiscaleGeometry L k Ω)
    (hadj : ∀ x μ, layer k Ω (x + Pi.single μ 1) ≤ layer k Ω x + 1)
    {κ₀ : ℝ} (hκ₀ : 0 ≤ κ₀)
    (hU : ∀ p : LatticePlaquette (ι → ZMod n) ι,
      ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary (𝔼 →L[ℂ] 𝔼)) : 𝔼 →L[ℂ] 𝔼) - 1‖ ≤
        κ₀ / layerScale L k Ω p.site ^ 2)
    {ν m₀ : ℝ} (hν : 0 < ν)
    (hM : (blockSchurNorm (expWeight ν (layerDist 𝕋 (L : ℝ) k Ω))
      (fun b : ((ι → ZMod n) × ι) × κ ↦ layerCorner L k Ω b.1.1)
      (fun b : ((ι → ZMod n) × ι) × κ ↦ layerCorner L k Ω b.1.1)
      (diagonal (fun b : ((ι → ZMod n) × ι) × κ ↦ (layerScale L k Ω b.1.1 : ℂ)) * M *
        diagonal (fun b : ((ι → ZMod n) × ι) × κ ↦ (layerScale L k Ω b.1.1 : ℂ))) : ℝ) ≤ m₀)
    {t : ℝ} (ht : 0 ≤ t) (ht1 : t ≤ 1 / 2) (htν : t ≤ ν / 2)
    (hbud : 2 * Fintype.card ι * Real.exp 1 * t ^ 2 + 4 * Fintype.card ι * (L : ℝ) ^ 2 * κ₀ * t +
        t * (Real.exp (2 * Fintype.card ι * ν) * (2 * Fintype.card ι + 2 / ν)) * m₀ ≤ γ / 4)
    {F : Finset (ι → ZMod n)} (hF : F.Nonempty) {D₀ : ℝ}
    {f g : BondOn (univ : Finset (ι → ZMod n)) κ → ℂ} (hf : ∀ i, f i ≠ 0 → i.1.1.1 ∈ F)
    (hg : ∀ i, g i ≠ 0 → D₀ ≤ t * infLayerDist L k Ω F hF i.1.1.1) :
    ‖star g ⬝ᵥ ((Matrix.submatrix (((1 / 2 : ℝ) : ℂ) •
          ((covariantCurlMatrix (Pi.single · 1) U)ᴴ * covariantCurlMatrix (Pi.single · 1) U) +
          torusDiffMatrix U * (torusDiffMatrix U)ᴴ + M)
        (Subtype.val : BondOn (univ : Finset (ι → ZMod n)) κ → ((ι → ZMod n) × ι) × κ)
        (Subtype.val : BondOn (univ : Finset (ι → ZMod n)) κ → ((ι → ZMod n) × ι) × κ))⁻¹ *ᵥ
        f)‖ ≤
      2 / γ * Real.exp (-D₀) * (√(∑ i, layerScale L k Ω i.1.1.1 ^ 2 * ‖g i‖ ^ 2) *
        √(∑ i, layerScale L k Ω i.1.1.1 ^ 2 * ‖f i‖ ^ 2)) := by
  have hL : 0 < L := hgeom.one_le
  have hconj : ∀ w : ((ι → ZMod n) × ι) × κ → ℂ,
      RCLike.re (star w ⬝ᵥ ((((1 / 2 : ℝ) : ℂ) • ((covariantCurlMatrix (Pi.single · 1) U)ᴴ *
          covariantCurlMatrix (Pi.single · 1) U) + torusDiffMatrix U * (torusDiffMatrix U)ᴴ +
          M) *ᵥ w)) - 1 / 4 * ∑ x, γ / layerScale L k Ω x.1.1 ^ 2 * ‖w x‖ ^ 2 ≤
      RCLike.re (star w ⬝ᵥ ((diagonal (fun x : ((ι → ZMod n) × ι) × κ ↦
          (Real.exp (t * infLayerDist L k Ω F hF x.1.1) : ℂ)) *
        (((1 / 2 : ℝ) : ℂ) • ((covariantCurlMatrix (Pi.single · 1) U)ᴴ *
          covariantCurlMatrix (Pi.single · 1) U) + torusDiffMatrix U * (torusDiffMatrix U)ᴴ + M) *
        diagonal (fun x : ((ι → ZMod n) × ι) × κ ↦
          (Real.exp (-(t * infLayerDist L k Ω F hF x.1.1)) : ℂ))) *ᵥ w)) := by
    intro w
    have h := abs_re_dotProduct_exp_conj_oneFormLaplacian_add_sub_le hgeom hadj hκ₀ hU M hν hM
      ht ht1 htν (abs_mul_infLayerDist_sub_mul_infLayerDist_le ht hF) w
    have hN : 0 ≤ ∑ b, ‖w b‖ ^ 2 / layerScale L k Ω b.1.1 ^ 2 :=
      sum_nonneg fun b _ ↦ by positivity
    have e : 1 / 4 * ∑ x, γ / layerScale L k Ω x.1.1 ^ 2 * ‖w x‖ ^ 2 =
        γ / 4 * ∑ b, ‖w b‖ ^ 2 / layerScale L k Ω b.1.1 ^ 2 := by
      rw [mul_sum, mul_sum]
      exact sum_congr rfl fun x _ ↦ by ring
    rw [e]
    linarith [(abs_le.1 h).1, mul_le_mul_of_nonneg_right hbud hN]
  exact Matrix.norm_star_dotProduct_inv_submatrix_le_of_scaled Subtype.val_injective hγ
    (σ := fun x : ((ι → ZMod n) × ι) × κ ↦ layerScale L k Ω x.1.1)
    (fun x ↦ layerScale_pos hL _)
    (fun w ↦ le_of_eq_of_le (by rw [mul_sum]; exact sum_congr rfl fun x _ ↦ by ring) (hB w))
    hconj (fun i hi ↦ by rw [infLayerDist_eq_zero hF (hf i hi), mul_zero]) hg

/-- **The `1`-form operator at a background is invertible and its inverse decays in block
norms** (REDUCTION; the premise named first is the lower bound `γ ‖S⁻¹ w‖² ≤ Re ⟨w, T w⟩` of
`T = Δ₁(U) + M`; NO PRINTED COUNTERPART: toward T. Bałaban, CMP 99 (1985), 389, Theorem 3.12,
p. 423, (3.133), p. 422): under the hypotheses of
`norm_star_dotProduct_inv_oneFormLaplacian_add_le`,
`T` read on `BondOn univ κ` is invertible and the blocks of `S⁻¹ T⁻¹ S⁻¹` between the cells of
the corners `y` and `z` (the bonds grouped by the cells of their base sites) are at most
`(2/γ) e^{2 d t} e^{-t D(y, z)}`, `D` the layer distance (`blockNorm_scale_inv_mul_scale_inv_le`
with the weighted decay `norm_star_dotProduct_inv_oneFormLaplacian_add_le`). -/
theorem isUnit_and_blockNorm_scale_inv_mul_inv_oneFormLaplacian_add_le
    {U : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼)}
    {M : Matrix (((ι → ZMod n) × ι) × κ) (((ι → ZMod n) × ι) × κ) ℂ} {γ : ℝ}
    (hB : ∀ w : ((ι → ZMod n) × ι) × κ → ℂ,
      γ * ∑ b, ‖w b‖ ^ 2 / layerScale L k Ω b.1.1 ^ 2 ≤
        RCLike.re (star w ⬝ᵥ ((((1 / 2 : ℝ) : ℂ) • ((covariantCurlMatrix (Pi.single · 1) U)ᴴ *
          covariantCurlMatrix (Pi.single · 1) U) + torusDiffMatrix U * (torusDiffMatrix U)ᴴ +
          M) *ᵥ w)))
    (hγ : 0 < γ) (hgeom : IsMultiscaleGeometry L k Ω)
    (hadj : ∀ x μ, layer k Ω (x + Pi.single μ 1) ≤ layer k Ω x + 1)
    {κ₀ : ℝ} (hκ₀ : 0 ≤ κ₀)
    (hU : ∀ p : LatticePlaquette (ι → ZMod n) ι,
      ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary (𝔼 →L[ℂ] 𝔼)) : 𝔼 →L[ℂ] 𝔼) - 1‖ ≤
        κ₀ / layerScale L k Ω p.site ^ 2)
    {ν m₀ : ℝ} (hν : 0 < ν)
    (hM : (blockSchurNorm (expWeight ν (layerDist 𝕋 (L : ℝ) k Ω))
      (fun b : ((ι → ZMod n) × ι) × κ ↦ layerCorner L k Ω b.1.1)
      (fun b : ((ι → ZMod n) × ι) × κ ↦ layerCorner L k Ω b.1.1)
      (diagonal (fun b : ((ι → ZMod n) × ι) × κ ↦ (layerScale L k Ω b.1.1 : ℂ)) * M *
        diagonal (fun b : ((ι → ZMod n) × ι) × κ ↦ (layerScale L k Ω b.1.1 : ℂ))) : ℝ) ≤ m₀)
    {t : ℝ} (ht : 0 ≤ t) (ht1 : t ≤ 1 / 2) (htν : t ≤ ν / 2)
    (hbud : 2 * Fintype.card ι * Real.exp 1 * t ^ 2 + 4 * Fintype.card ι * (L : ℝ) ^ 2 * κ₀ * t +
        t * (Real.exp (2 * Fintype.card ι * ν) * (2 * Fintype.card ι + 2 / ν)) * m₀ ≤ γ / 4) :
    IsUnit (Matrix.submatrix (((1 / 2 : ℝ) : ℂ) •
          ((covariantCurlMatrix (Pi.single · 1) U)ᴴ * covariantCurlMatrix (Pi.single · 1) U) +
          torusDiffMatrix U * (torusDiffMatrix U)ᴴ + M)
        (Subtype.val : BondOn (univ : Finset (ι → ZMod n)) κ → ((ι → ZMod n) × ι) × κ)
        (Subtype.val : BondOn (univ : Finset (ι → ZMod n)) κ → ((ι → ZMod n) × ι) × κ)) ∧
    ∀ y z : ι → ZMod n, layerCorner L k Ω z = z →
      blockNorm (fun i : BondOn (univ : Finset (ι → ZMod n)) κ ↦ layerCorner L k Ω i.1.1.1)
        (fun i : BondOn (univ : Finset (ι → ZMod n)) κ ↦ layerCorner L k Ω i.1.1.1)
        (diagonal (fun i : BondOn (univ : Finset (ι → ZMod n)) κ ↦
            (((layerScale L k Ω i.1.1.1)⁻¹ : ℝ) : ℂ)) *
          (Matrix.submatrix (((1 / 2 : ℝ) : ℂ) •
            ((covariantCurlMatrix (Pi.single · 1) U)ᴴ * covariantCurlMatrix (Pi.single · 1) U) +
            torusDiffMatrix U * (torusDiffMatrix U)ᴴ + M)
          (Subtype.val : BondOn (univ : Finset (ι → ZMod n)) κ → ((ι → ZMod n) × ι) × κ)
          (Subtype.val : BondOn (univ : Finset (ι → ZMod n)) κ → ((ι → ZMod n) × ι) × κ))⁻¹ *
          diagonal (fun i : BondOn (univ : Finset (ι → ZMod n)) κ ↦
            (((layerScale L k Ω i.1.1.1)⁻¹ : ℝ) : ℂ))) y z ≤
        2 / γ * Real.exp (2 * Fintype.card ι * t) *
          Real.exp (-(t * layerDist 𝕋 (L : ℝ) k Ω y z)) := by
  have hL : 0 < L := hgeom.one_le
  refine ⟨isUnit_of_sum_mul_norm_sq_le
    (Γ := fun i : BondOn (univ : Finset (ι → ZMod n)) κ ↦ γ / layerScale L k Ω i.1.1.1 ^ 2)
    (fun i ↦ div_pos hγ (pow_pos (layerScale_pos hL _) 2))
    (sum_mul_norm_sq_le_re_submatrix Subtype.val_injective
      (Γ := fun x : ((ι → ZMod n) × ι) × κ ↦ γ / layerScale L k Ω x.1.1 ^ 2)
      (fun w ↦ le_of_eq_of_le (by rw [mul_sum]; exact sum_congr rfl fun x _ ↦ by ring) (hB w))),
    fun y z hz ↦ blockNorm_scale_inv_mul_scale_inv_le hgeom (div_pos two_pos hγ).le ht
      (fun F hF D₀ f g hf hg ↦ norm_star_dotProduct_inv_oneFormLaplacian_add_le hB hγ hgeom hadj
        hκ₀ hU hν hM ht ht1 htν hbud hF hf hg) hz⟩

end LatticeGauge.Multiscale
