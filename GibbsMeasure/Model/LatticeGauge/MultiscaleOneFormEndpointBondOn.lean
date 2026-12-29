/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.MultiscaleOneFormEndpointBackground

/-!
# Hilbert endpoints of the `1`-form Green operator of a domain at a background

The weighted `L²` endpoints `∇_U T⁻¹`, `T⁻¹ ∇_U*` and `∇_U T⁻¹ ∇_U*` of
`MultiscaleOneFormEndpointBackground` for `T = Δ₁(U) + M` read on the bonds `BondOn S κ` of a set
`S` of sites (entries 2, 3 and 5 of T. Bałaban, CMP 99 (1985), 389, (3.46), p. 398, for a
compression of a torus operator). The premises are those of the torus forms: the lower bound of `T`
on all bonds, the plaquette bound on every plaquette, the block Schur bound of `M` and the
conjugation budget. The commutator of `∇_U` with the weights reads no plaquette; the plaquettes
enter through the Weitzenböck bound of `∇_U` by the energy and through the conjugation cost.

* `norm_star_dotProduct_componentwise_inv_oneFormLaplacian_add_le_bondOn`;
* `norm_star_dotProduct_inv_oneFormLaplacian_add_componentwise_le_bondOn`;
* `norm_star_dotProduct_componentwise_inv_oneFormLaplacian_mixed_le_bondOn`.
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

/-- **Weighted decay of `∇_U T⁻¹` compressed to the bonds of a domain** (REDUCTION; the premise
named first is the lower bound `γ ‖ℓ⁻¹ w‖² ≤ Re ⟨w, T w⟩` of `T = Δ₁(U) + M` on all bonds of the
torus): `norm_star_dotProduct_componentwise_inv_oneFormLaplacian_add_le` with `BondOn univ κ`
replaced by `BondOn S κ`; the abstract estimate restricts along every injection. -/
theorem norm_star_dotProduct_componentwise_inv_oneFormLaplacian_add_le_bondOn
    {S : Finset (ι → ZMod n)}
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
    {f : BondOn S κ → ℂ} {J : ι × (((ι → ZMod n) × ι) × κ) → ℂ}
    (hf : ∀ i, f i ≠ 0 → i.1.1.1 ∈ F)
    (hJ : ∀ r, J r ≠ 0 → D₀ ≤ t * infLayerDist L k Ω F hF r.2.1.1) :
    ‖star J ⬝ᵥ ((of fun (r : ι × (((ι → ZMod n) × ι) × κ)) (b : ((ι → ZMod n) × ι) × κ) ↦
          if r.1 = b.1.2 then torusDiffMatrix U r.2 (b.1.1, b.2) else 0 : Matrix _ _ ℂ).submatrix
          id (Subtype.val : BondOn S κ → ((ι → ZMod n) × ι) × κ) *ᵥ
        ((Matrix.submatrix (((1 / 2 : ℝ) : ℂ) •
          ((covariantCurlMatrix (Pi.single · 1) U)ᴴ * covariantCurlMatrix (Pi.single · 1) U) +
          torusDiffMatrix U * (torusDiffMatrix U)ᴴ + M)
        (Subtype.val : BondOn S κ → ((ι → ZMod n) × ι) × κ)
        (Subtype.val : BondOn S κ → ((ι → ZMod n) × ι) × κ))⁻¹ *ᵥ
        f))‖ ≤
      2 * (√(1 + (m₀ + Fintype.card ι * (L : ℝ) ^ 2 * κ₀) / γ) +
          √(Fintype.card ι) * Real.exp 1 * t / √γ) / √γ * Real.exp (-D₀) *
        (√(∑ r, ‖J r‖ ^ 2) * √(∑ i, layerScale L k Ω i.1.1.1 ^ 2 * ‖f i‖ ^ 2)) := by
  have hL : 0 < L := hgeom.one_le
  have hm₀ : 0 ≤ m₀ := (NNReal.coe_nonneg _).trans hM
  have hc : 0 ≤ m₀ + Fintype.card ι * (L : ℝ) ^ 2 * κ₀ := by positivity
  have hb : 0 < √(1 + (m₀ + Fintype.card ι * (L : ℝ) ^ 2 * κ₀) / γ) :=
    Real.sqrt_pos.2 (by have := div_nonneg hc hγ.le; linarith)
  have hη : 0 ≤ 2 * √(Fintype.card ι) * t /
      (√(1 + (m₀ + Fintype.card ι * (L : ℝ) ^ 2 * κ₀) / γ) * √γ) :=
    div_nonneg (mul_nonneg (mul_nonneg zero_le_two (Real.sqrt_nonneg _)) ht)
      (mul_nonneg hb.le (Real.sqrt_nonneg _))
  have hM' : ∀ w : ((ι → ZMod n) × ι) × κ → ℂ,
      -(m₀ * ∑ b, ‖w b‖ ^ 2 / layerScale L k Ω b.1.1 ^ 2) ≤ RCLike.re (star w ⬝ᵥ (M *ᵥ w)) :=
    fun w ↦ (neg_le_neg (mul_le_mul_of_nonneg_right hM (sum_nonneg fun b _ ↦ by positivity))).trans
      (abs_le.1 (abs_re_star_dotProduct_mulVec_le_blockSchurNorm_scale hgeom hν.le M w)).1
  exact Matrix.norm_star_dotProduct_mulVec_inv_submatrix_le_of_scaled Subtype.val_injective hγ
    (σ := fun x : ((ι → ZMod n) × ι) × κ ↦ layerScale L k Ω x.1.1)
    (fun x ↦ layerScale_pos hL _)
    (fun w ↦ le_of_eq_of_le (by rw [mul_sum]; exact sum_congr rfl fun x _ ↦ by ring) (hB w))
    (re_sub_le_re_exp_conj_oneFormLaplacian_add_of_le hgeom hadj hκ₀ hU hν hM ht ht1 htν hbud
      (abs_mul_infLayerDist_sub_mul_infLayerDist_le ht hF))
    hb (sum_norm_smul_componentwise_torusDiffMatrix_mulVec_sq_le_of_plaquette hgeom hadj hκ₀ hU
      hm₀ hM' hγ hB) hη
    (sum_norm_smul_componentwise_torusDiffMatrix_exp_conj_sub_mulVec_sq_le hgeom U ht
      (ht1.trans (by norm_num)) (abs_mul_infLayerDist_sub_mul_infLayerDist_le ht hF) hγ hb)
    (mul_one_add_le_add_sqrt_mul_exp_one hb ht hγ)
    (fun i hi ↦ by rw [infLayerDist_eq_zero hF (hf i hi), mul_zero]) hJ

/-- **Weighted decay of `T⁻¹ ∇_U*` compressed to the bonds of a domain** (REDUCTION; the premise
named first is the lower bound of `T = Δ₁(U) + M` on all bonds of the torus, and `T` read on
`BondOn S κ` is Hermitian): `norm_star_dotProduct_inv_oneFormLaplacian_add_componentwise_le` with
`BondOn univ κ` replaced by `BondOn S κ`. -/
theorem norm_star_dotProduct_inv_oneFormLaplacian_add_componentwise_le_bondOn
    {S : Finset (ι → ZMod n)}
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
    (hH : (Matrix.submatrix (((1 / 2 : ℝ) : ℂ) •
          ((covariantCurlMatrix (Pi.single · 1) U)ᴴ * covariantCurlMatrix (Pi.single · 1) U) +
          torusDiffMatrix U * (torusDiffMatrix U)ᴴ + M)
        (Subtype.val : BondOn S κ → ((ι → ZMod n) × ι) × κ)
        (Subtype.val : BondOn S κ → ((ι → ZMod n) × ι) × κ)).IsHermitian)
    {F : Finset (ι → ZMod n)} (hF : F.Nonempty) {D₀ : ℝ}
    {g : BondOn S κ → ℂ} {J : ι × (((ι → ZMod n) × ι) × κ) → ℂ}
    (hJ : ∀ r, J r ≠ 0 → r.2.1.1 ∈ F)
    (hg : ∀ i, g i ≠ 0 → D₀ ≤ t * infLayerDist L k Ω F hF i.1.1.1) :
    ‖star g ⬝ᵥ ((Matrix.submatrix (((1 / 2 : ℝ) : ℂ) •
          ((covariantCurlMatrix (Pi.single · 1) U)ᴴ * covariantCurlMatrix (Pi.single · 1) U) +
          torusDiffMatrix U * (torusDiffMatrix U)ᴴ + M)
        (Subtype.val : BondOn S κ → ((ι → ZMod n) × ι) × κ)
        (Subtype.val : BondOn S κ → ((ι → ZMod n) × ι) × κ))⁻¹ *ᵥ
        (((of fun (r : ι × (((ι → ZMod n) × ι) × κ)) (b : ((ι → ZMod n) × ι) × κ) ↦
          if r.1 = b.1.2 then torusDiffMatrix U r.2 (b.1.1, b.2) else 0 : Matrix _ _ ℂ).submatrix
          id (Subtype.val : BondOn S κ → ((ι → ZMod n) × ι) × κ))ᴴ *ᵥ
          J))‖ ≤
      2 * (√(1 + (m₀ + Fintype.card ι * (L : ℝ) ^ 2 * κ₀) / γ) +
          √(Fintype.card ι) * Real.exp 1 * t / √γ) / √γ * Real.exp (-D₀) *
        (√(∑ i, layerScale L k Ω i.1.1.1 ^ 2 * ‖g i‖ ^ 2) * √(∑ r, ‖J r‖ ^ 2)) := by
  have hm₀ : 0 ≤ m₀ := (NNReal.coe_nonneg _).trans hM
  have hc : 0 ≤ m₀ + Fintype.card ι * (L : ℝ) ^ 2 * κ₀ := by positivity
  have hb : 0 < √(1 + (m₀ + Fintype.card ι * (L : ℝ) ^ 2 * κ₀) / γ) :=
    Real.sqrt_pos.2 (by have := div_nonneg hc hγ.le; linarith)
  by_cases hg0 : g = 0
  · subst hg0
    simp only [star_zero, zero_dotProduct, norm_zero]
    have : 0 ≤ √(1 + (m₀ + Fintype.card ι * (L : ℝ) ^ 2 * κ₀) / γ) +
        √(Fintype.card ι) * Real.exp 1 * t / √γ :=
      add_nonneg hb.le (div_nonneg (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _)
        (Real.exp_pos _).le) ht) (Real.sqrt_nonneg _))
    positivity
  obtain ⟨i₀, hi₀⟩ : ∃ i, g i ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact hg0 (funext hcon)
  set E := (univ.filter fun i ↦ g i ≠ 0).image
    fun i : BondOn S κ ↦ i.1.1.1 with hEdef
  have hE : E.Nonempty := ⟨i₀.1.1.1, mem_image.2 ⟨i₀, mem_filter.2 ⟨mem_univ _, hi₀⟩, rfl⟩⟩
  have hgE : ∀ z, g z ≠ 0 → t * infLayerDist L k Ω E hE z.1.1.1 = 0 := fun z hz ↦ by
    rw [infLayerDist_eq_zero hE (mem_image.2 ⟨z, mem_filter.2 ⟨mem_univ _, hz⟩, rfl⟩), mul_zero]
  have hJE : ∀ r, J r ≠ 0 → D₀ ≤ t * infLayerDist L k Ω E hE r.2.1.1 := fun r hr ↦ by
    obtain ⟨z, hz, hzr⟩ := exists_mem_eq_inf' hE fun z ↦ layerDist 𝕋 (L : ℝ) k Ω z r.2.1.1
    obtain ⟨i, hi, rfl⟩ := mem_image.1 hz
    have hEr : infLayerDist L k Ω E hE r.2.1.1 = layerDist 𝕋 (L : ℝ) k Ω i.1.1.1 r.2.1.1 := hzr
    calc D₀ ≤ t * infLayerDist L k Ω F hF i.1.1.1 := hg i (mem_filter.1 hi).2
      _ ≤ t * infLayerDist L k Ω E hE r.2.1.1 := by
        refine mul_le_mul_of_nonneg_left ?_ ht
        rw [hEr]
        exact (inf'_le (fun z ↦ layerDist 𝕋 (L : ℝ) k Ω z i.1.1.1) (hJ r hr)).trans_eq
          (layerDist_comm (Nat.cast_nonneg L) _ _)
  have hL : 0 < L := hgeom.one_le
  have hη : 0 ≤ 2 * √(Fintype.card ι) * t /
      (√(1 + (m₀ + Fintype.card ι * (L : ℝ) ^ 2 * κ₀) / γ) * √γ) :=
    div_nonneg (mul_nonneg (mul_nonneg zero_le_two (Real.sqrt_nonneg _)) ht)
      (mul_nonneg hb.le (Real.sqrt_nonneg _))
  have hM' : ∀ w : ((ι → ZMod n) × ι) × κ → ℂ,
      -(m₀ * ∑ b, ‖w b‖ ^ 2 / layerScale L k Ω b.1.1 ^ 2) ≤ RCLike.re (star w ⬝ᵥ (M *ᵥ w)) :=
    fun w ↦ (neg_le_neg (mul_le_mul_of_nonneg_right hM (sum_nonneg fun b _ ↦ by positivity))).trans
      (abs_le.1 (abs_re_star_dotProduct_mulVec_le_blockSchurNorm_scale hgeom hν.le M w)).1
  exact Matrix.norm_star_dotProduct_inv_submatrix_conjTranspose_le_of_scaled Subtype.val_injective
    hγ (σ := fun x : ((ι → ZMod n) × ι) × κ ↦ layerScale L k Ω x.1.1)
    (fun x ↦ layerScale_pos hL _)
    (fun w ↦ le_of_eq_of_le (by rw [mul_sum]; exact sum_congr rfl fun x _ ↦ by ring) (hB w))
    (re_sub_le_re_exp_conj_oneFormLaplacian_add_of_le hgeom hadj hκ₀ hU hν hM ht ht1 htν hbud
      (abs_mul_infLayerDist_sub_mul_infLayerDist_le ht hE))
    hb (sum_norm_smul_componentwise_torusDiffMatrix_mulVec_sq_le_of_plaquette hgeom hadj hκ₀ hU
      hm₀ hM' hγ hB) hη
    (sum_norm_smul_componentwise_torusDiffMatrix_exp_conj_sub_mulVec_sq_le hgeom U ht
      (ht1.trans (by norm_num)) (abs_mul_infLayerDist_sub_mul_infLayerDist_le ht hE) hγ hb)
    (mul_one_add_le_add_sqrt_mul_exp_one hb ht hγ) hH hgE hJE

/-- **Weighted decay of `∇_U T⁻¹ ∇_U*` compressed to the bonds of a domain** (REDUCTION; the
premise named first is the lower bound of `T = Δ₁(U) + M` on all bonds of the torus):
`norm_star_dotProduct_componentwise_inv_oneFormLaplacian_add_mixed_le` with `BondOn univ κ`
replaced by `BondOn S κ`. -/
theorem norm_star_dotProduct_componentwise_inv_oneFormLaplacian_mixed_le_bondOn
    {S : Finset (ι → ZMod n)}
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
    {J₁ J₂ : ι × (((ι → ZMod n) × ι) × κ) → ℂ} (hJ₂ : ∀ r, J₂ r ≠ 0 → r.2.1.1 ∈ F)
    (hJ₁ : ∀ r, J₁ r ≠ 0 → D₀ ≤ t * infLayerDist L k Ω F hF r.2.1.1) :
    ‖star J₁ ⬝ᵥ ((of fun (r : ι × (((ι → ZMod n) × ι) × κ)) (b : ((ι → ZMod n) × ι) × κ) ↦
          if r.1 = b.1.2 then torusDiffMatrix U r.2 (b.1.1, b.2) else 0 : Matrix _ _ ℂ).submatrix
          id (Subtype.val : BondOn S κ → ((ι → ZMod n) × ι) × κ) *ᵥ
        ((Matrix.submatrix (((1 / 2 : ℝ) : ℂ) •
          ((covariantCurlMatrix (Pi.single · 1) U)ᴴ * covariantCurlMatrix (Pi.single · 1) U) +
          torusDiffMatrix U * (torusDiffMatrix U)ᴴ + M)
        (Subtype.val : BondOn S κ → ((ι → ZMod n) × ι) × κ)
        (Subtype.val : BondOn S κ → ((ι → ZMod n) × ι) × κ))⁻¹ *ᵥ
        (((of fun (r : ι × (((ι → ZMod n) × ι) × κ)) (b : ((ι → ZMod n) × ι) × κ) ↦
          if r.1 = b.1.2 then torusDiffMatrix U r.2 (b.1.1, b.2) else 0 : Matrix _ _ ℂ).submatrix
          id (Subtype.val : BondOn S κ → ((ι → ZMod n) × ι) × κ))ᴴ *ᵥ
          J₂)))‖ ≤
      2 * (√(1 + (m₀ + Fintype.card ι * (L : ℝ) ^ 2 * κ₀) / γ) +
          √(Fintype.card ι) * Real.exp 1 * t / √γ) ^ 2 * Real.exp (-D₀) *
        (√(∑ r, ‖J₁ r‖ ^ 2) * √(∑ r, ‖J₂ r‖ ^ 2)) := by
  have hL : 0 < L := hgeom.one_le
  have hm₀ : 0 ≤ m₀ := (NNReal.coe_nonneg _).trans hM
  have hc : 0 ≤ m₀ + Fintype.card ι * (L : ℝ) ^ 2 * κ₀ := by positivity
  have hb : 0 < √(1 + (m₀ + Fintype.card ι * (L : ℝ) ^ 2 * κ₀) / γ) :=
    Real.sqrt_pos.2 (by have := div_nonneg hc hγ.le; linarith)
  have hη : 0 ≤ 2 * √(Fintype.card ι) * t /
      (√(1 + (m₀ + Fintype.card ι * (L : ℝ) ^ 2 * κ₀) / γ) * √γ) :=
    div_nonneg (mul_nonneg (mul_nonneg zero_le_two (Real.sqrt_nonneg _)) ht)
      (mul_nonneg hb.le (Real.sqrt_nonneg _))
  have hM' : ∀ w : ((ι → ZMod n) × ι) × κ → ℂ,
      -(m₀ * ∑ b, ‖w b‖ ^ 2 / layerScale L k Ω b.1.1 ^ 2) ≤ RCLike.re (star w ⬝ᵥ (M *ᵥ w)) :=
    fun w ↦ (neg_le_neg (mul_le_mul_of_nonneg_right hM (sum_nonneg fun b _ ↦ by positivity))).trans
      (abs_le.1 (abs_re_star_dotProduct_mulVec_le_blockSchurNorm_scale hgeom hν.le M w)).1
  have hc' := sum_norm_smul_componentwise_torusDiffMatrix_exp_conj_sub_mulVec_sq_le (κ := κ) hgeom
    U ht (ht1.trans (by norm_num)) (φ := fun x ↦ -(t * infLayerDist L k Ω F hF x)) (fun x y ↦ by
      rw [neg_sub_neg, abs_sub_comm]
      exact abs_mul_infLayerDist_sub_mul_infLayerDist_le ht hF x y) hγ hb
  exact Matrix.norm_star_dotProduct_mulVec_inv_submatrix_conjTranspose_le_of_scaled
    Subtype.val_injective hγ (σ := fun x : ((ι → ZMod n) × ι) × κ ↦ layerScale L k Ω x.1.1)
    (fun x ↦ layerScale_pos hL _)
    (fun w ↦ le_of_eq_of_le (by rw [mul_sum]; exact sum_congr rfl fun x _ ↦ by ring) (hB w))
    (re_sub_le_re_exp_conj_oneFormLaplacian_add_of_le hgeom hadj hκ₀ hU hν hM ht ht1 htν hbud
      (abs_mul_infLayerDist_sub_mul_infLayerDist_le ht hF))
    hb (sum_norm_smul_componentwise_torusDiffMatrix_mulVec_sq_le_of_plaquette hgeom hadj hκ₀ hU
      hm₀ hM' hγ hB) hη
    (sum_norm_smul_componentwise_torusDiffMatrix_exp_conj_sub_mulVec_sq_le hgeom U ht
      (ht1.trans (by norm_num)) (abs_mul_infLayerDist_sub_mul_infLayerDist_le ht hF) hγ hb)
    (mul_one_add_le_add_sqrt_mul_exp_one hb ht hγ) (fun _ ↦ rfl) (fun _ ↦ rfl) hc'
    (fun r hr ↦ by rw [infLayerDist_eq_zero hF (hJ₂ r hr), mul_zero]) hJ₁

end LatticeGauge.Multiscale

/-- info:
'LatticeGauge.Multiscale.norm_star_dotProduct_componentwise_inv_oneFormLaplacian_add_le_bondOn'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.norm_star_dotProduct_componentwise_inv_oneFormLaplacian_add_le_bondOn

/-- info:
'LatticeGauge.Multiscale.norm_star_dotProduct_inv_oneFormLaplacian_add_componentwise_le_bondOn'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.norm_star_dotProduct_inv_oneFormLaplacian_add_componentwise_le_bondOn

/-- info:
'LatticeGauge.Multiscale.norm_star_dotProduct_componentwise_inv_oneFormLaplacian_mixed_le_bondOn'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.norm_star_dotProduct_componentwise_inv_oneFormLaplacian_mixed_le_bondOn
