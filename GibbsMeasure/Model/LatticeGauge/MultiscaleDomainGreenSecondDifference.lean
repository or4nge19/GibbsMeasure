/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.MultiscaleOneFormBlockCompletion
public import GibbsMeasure.Model.LatticeGauge.MultiscaleDomainGreenEndpoint
public import GibbsMeasure.Model.LatticeGauge.MultiscaleAveragingFrameSecondDifference

/-!
# The second covariant differences of the Green function of the `1`-forms of a domain

T. Bałaban, CMP 99 (1985), 389, (3.46), entries 4 and 6 (p. 398), `‖h ∇_U ∇_U G λ‖` and
`‖h G ∇_U* ∇_U* λ‖`, for `G = (Δ_a↾Ω₀)⁻¹` read as the compression to the bonds of `Ω₀` of the
torus operator `Δ₁(Ad U) + M + E_P`, through the block-diagonal completion of
`MultiscaleOneFormBlockCompletion`.

* `isUnit_and_secondDiff_inv_submatrix_le_of_le`: the two entries for the compressions of the
  operator of record, on the premises of the torus at the completion's mass;
* `exists_secondDiff_inv_torusHessianMatrixOn_add_le_of_mem`: the two entries for
  `G = (Δ_a↾Ω₀)⁻¹` at the print's operator under (3.35) on the plaquettes of `Ω₀` only;
* `exists_secondDiff_inv_torusHessianMatrixOn_add_le_hyperplane`: its hypotheses hold together at
  a box with a plaquette of holonomy `-1` outside it;
* `targetSplit_constants_le_of_le`, `isUnit_submatrix_of_mul_sum_div_le`,
  `two_mul_mul_le_div_two_mul_sub_one_of_le`: the constants, the invertibility and the counting
  condition at a large separation.
-/

@[expose] public section

open Finset Matrix
open scoped ComplexOrder

namespace LatticeGauge.Multiscale

/-- **The constants of the target splits are monotone in the rate**: for `0 ≤ s ≤ s'`, `X ≥ 0`,
`γ > 0` and `c, m ≥ 0`, the constants `A₂²` and `A₃²` of
`norm_star_dotProduct_covariantStep_mul_mulVec_le_of_plaquette` at the rate `s` are at most their
values at `s'`. -/
theorem targetSplit_constants_le_of_le {d X γ L c m s s' : ℝ} (hX : 0 ≤ X) (hγ : 0 < γ)
    (hc : 0 ≤ c) (hm : 0 ≤ m) (hs : 0 ≤ s) (hss : s ≤ s') :
    (1 + X / γ) * (2 * (1 + (2 * √d * s / (√(1 + X / γ) * √γ)) ^ 2) *
        ((4 / 3) ^ 2 * (L ^ 2 / γ))) ≤
      (1 + X / γ) * (2 * (1 + (2 * √d * s' / (√(1 + X / γ) * √γ)) ^ 2) *
        ((4 / 3) ^ 2 * (L ^ 2 / γ))) ∧
    ((1 + s * c) * m) ^ 2 * (4 / 3 * L / γ) ^ 2 ≤ ((1 + s' * c) * m * (4 / 3 * L / γ)) ^ 2 := by
  have hXγ : 0 ≤ X / γ := div_nonneg hX hγ.le
  have h0 : 0 ≤ 1 + X / γ := add_nonneg zero_le_one hXγ
  have hb : 0 < √(1 + X / γ) * √γ :=
    mul_pos (Real.sqrt_pos.2 (by linarith)) (Real.sqrt_pos.2 hγ)
  have hq0 : 0 ≤ 2 * √d * s / (√(1 + X / γ) * √γ) :=
    div_nonneg (mul_nonneg (by positivity) hs) hb.le
  have hq : 2 * √d * s / (√(1 + X / γ) * √γ) ≤ 2 * √d * s' / (√(1 + X / γ) * √γ) :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hss (by positivity)) hb.le
  have hK : (0 : ℝ) ≤ (4 / 3) ^ 2 * (L ^ 2 / γ) :=
    mul_nonneg (by norm_num) (div_nonneg (sq_nonneg L) hγ.le)
  refine ⟨mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (add_le_add le_rfl (pow_le_pow_left₀ hq0 hq 2)) zero_le_two) hK) h0, ?_⟩
  rw [mul_pow ((1 + s' * c) * m)]
  have hsc : 1 + s * c ≤ 1 + s' * c := add_le_add le_rfl (mul_le_mul_of_nonneg_right hss hc)
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀
    (mul_nonneg (add_nonneg zero_le_one (mul_nonneg hs hc)) hm)
    (mul_le_mul_of_nonneg_right hsc hm) 2) (sq_nonneg _)

/-- **The compressions of an operator with a scaled lower bound are invertible**: if
`γ ∑ ‖w‖² / ℓ² ≤ Re ⟨w, T w⟩` for every `w` and `γ > 0`, then `T_{e e}` is invertible for every
injection `e` (`Matrix.sum_mul_norm_sq_le_re_submatrix`, `isUnit_of_sum_mul_norm_sq_le`). -/
theorem isUnit_submatrix_of_mul_sum_div_le {ι κ : Type*} [Fintype ι] [LinearOrder ι] [Fintype κ]
    {n : ℕ} [NeZero n] {L k : ℕ} {Ω : ℕ → Finset (ι → ZMod n)} (hL : 0 < L)
    {T : Matrix (((ι → ZMod n) × ι) × κ) (((ι → ZMod n) × ι) × κ) ℂ} {γ : ℝ} (hγ : 0 < γ)
    (hB : ∀ w : ((ι → ZMod n) × ι) × κ → ℂ,
      γ * ∑ b, ‖w b‖ ^ 2 / layerScale L k Ω b.1.1 ^ 2 ≤ RCLike.re (star w ⬝ᵥ (T *ᵥ w)))
    {S' : Type*} [Fintype S'] [DecidableEq S'] {e : S' → ((ι → ZMod n) × ι) × κ}
    (he : Function.Injective e) :
    IsUnit (T.submatrix e e) := by
  have hA : ∀ w : ((ι → ZMod n) × ι) × κ → ℂ,
      ∑ x, γ / layerScale L k Ω x.1.1 ^ 2 * ‖w x‖ ^ 2 ≤ RCLike.re (star w ⬝ᵥ (T *ᵥ w)) := fun w ↦
    le_of_eq_of_le (by rw [mul_sum]; exact sum_congr rfl fun x _ ↦ by ring) (hB w)
  exact isUnit_of_sum_mul_norm_sq_le (fun i ↦ div_pos hγ (pow_pos (layerScale_pos hL _) 2))
    fun v ↦ Matrix.sum_mul_norm_sq_le_re_submatrix he hA v

/-- **The counting condition at a large separation**: for `ν > 0` and `ϱ ≥ 1 + 4 d l / ν`,
`2 d l ≤ (ν / 2) (ϱ - 1)`. -/
theorem two_mul_mul_le_div_two_mul_sub_one_of_le {d l ν ϱ : ℝ} (hν : 0 < ν)
    (h : 1 + 4 * d * l / ν ≤ ϱ) : 2 * d * l ≤ ν / 2 * (ϱ - 1) := by
  have h1 : 4 * d * l / ν ≤ ϱ - 1 := by linarith
  rw [div_le_iff₀ hν] at h1
  nlinarith

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {κ : Type*} [Fintype κ] [DecidableEq κ]

attribute [local instance] instDecidableEqLevelBondRows

section Generic

variable {n : ℕ} [NeZero n] {L k : ℕ} {Ω : ℕ → Finset (ι → ZMod n)}

/-- The colour space. -/
local notation "𝔼" => EuclideanSpace ℂ κ

/-- The nearest-neighbour graph of the discrete torus `(ℤ/n)^ι`. -/
local notation "𝕋" => SimpleGraph.addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n))

open scoped Matrix.Norms.L2Operator in
/-- **The second covariant differences of the compressions of the `1`-form operator of record**
(REDUCTION; the premises named first are those of
`isUnit_det_and_endpoints_inv_submatrix_le_of_le`, the rate conditions those of
`norm_star_dotProduct_covariantStep_mul_inv_submatrix_bondOn_le` at `γ = C⁻¹`, `E` Hermitian and
`a ≥ 0`): for a set `S` of sites with `Sᶜ` more than `2` from `Ω 1`, `T = (Δ₁(U) + M)↾S`,
`M = Qᴴ W Q - X (1 - R) Xᴴ + E`, is invertible and satisfies the bounds of entries 4 and 6 of
CMP 99 (3.46) (the componentwise second covariant differences of `T⁻¹ f`, extended by `0`, and
`T⁻¹ Nᴴ J`). -/
theorem isUnit_and_secondDiff_inv_submatrix_le_of_le
    {U : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼)}
    {Q' : Matrix ((ι → ZMod n) × κ) ((ι → ZMod n) × κ) ℂ}
    {Q : Matrix (LevelBond univ L k Ω × κ) (((ι → ZMod n) × ι) × κ) ℂ} {a : ℝ}
    {E : Matrix (((ι → ZMod n) × ι) × κ) (((ι → ZMod n) × ι) × κ) ℂ} {C : ℝ}
    (h3 : ∀ v : BondOn (univ : Finset (ι → ZMod n)) κ → ℂ,
      ∑ i, (layerScale L k Ω i.1.1.1 ^ 2)⁻¹ * ‖v i‖ ^ 2 ≤
        C * RCLike.re (star v ⬝ᵥ ((multiscaleOneFormOperator univ L k Ω U Q' Q a +
          E.submatrix Subtype.val Subtype.val) *ᵥ v)))
    (hC : 0 < C) (hgeom : IsMultiscaleGeometry L k Ω)
    (hadj : ∀ x μ, layer k Ω (x + Pi.single μ 1) ≤ layer k Ω x + 1) {κ₀ : ℝ} (hκ₀ : 0 ≤ κ₀)
    (hU : ∀ p : LatticePlaquette (ι → ZMod n) ι,
      ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary (𝔼 →L[ℂ] 𝔼)) : 𝔼 →L[ℂ] 𝔼) - 1‖ ≤
        κ₀ / layerScale L k Ω p.site ^ 2)
    {ν m₀ : ℝ} (hν : 0 < ν)
    (hM : (blockSchurNorm (expWeight ν (layerDist 𝕋 (L : ℝ) k Ω))
      (fun b : ((ι → ZMod n) × ι) × κ ↦ layerCorner L k Ω b.1.1)
      (fun b : ((ι → ZMod n) × ι) × κ ↦ layerCorner L k Ω b.1.1)
      (diagonal (fun b : ((ι → ZMod n) × ι) × κ ↦ (layerScale L k Ω b.1.1 : ℂ)) *
        (Qᴴ * diagonal (fun r : LevelBond univ L k Ω × κ ↦
            ((levelBondWeight (Fintype.card ι) L r.1.1.1.1 a : ℝ) : ℂ)) * Q -
          (torusDiffMatrix U).submatrix id
              (Subtype.val : {x : (ι → ZMod n) × κ // x.1 ∈ (univ : Finset (ι → ZMod n))} →
                (ι → ZMod n) × κ) *
            (1 - multiscaleLandauProjection univ L k Ω U Q' a) *
            ((torusDiffMatrix U).submatrix id
              (Subtype.val : {x : (ι → ZMod n) × κ // x.1 ∈ (univ : Finset (ι → ZMod n))} →
                (ι → ZMod n) × κ))ᴴ + E) *
        diagonal (fun b : ((ι → ZMod n) × ι) × κ ↦ (layerScale L k Ω b.1.1 : ℂ))) : ℝ) ≤ m₀)
    {ϱ : ℝ} (hϱ : 1 < ϱ)
    (hsep : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j < (𝕋).dist x y)
    {S : Finset (ι → ZMod n)} (hS : ∀ z ∉ S, ∀ y ∈ Ω 1, 2 < torusDist z y)
    (hϱL : 4 * (L : ℝ) ≤ ϱ) (hcond : 2 * Fintype.card ι * Real.log L ≤ ν / 2 * (ϱ - 1))
    {m₁ : ℝ} (hm₁ : 2 * m₀ + L * √(Fintype.card κ) * (Fintype.card κ * (Fintype.card ι *
          (Real.exp 1 * 4 ^ Fintype.card ι * 2 ^ Fintype.card ι)) *
            (8 * Fintype.card ι + 2 * (Fintype.card κ + 1))) *
        Real.exp (2 * ν * (2 * L + 2 * Fintype.card ι)) * layerSumConst (Fintype.card ι) L ν ≤
          m₁)
    {t₀ : ℝ} (ht₀ : 0 ≤ t₀) (ht1 : t₀ + Real.log L / (ϱ - 1) ≤ 1 / 2)
    (htν : t₀ + Real.log L / (ϱ - 1) ≤ ν / 2)
    (hbud : 2 * Fintype.card ι * Real.exp 1 * (t₀ + Real.log L / (ϱ - 1)) ^ 2 +
        4 * Fintype.card ι * (L : ℝ) ^ 2 * κ₀ * (t₀ + Real.log L / (ϱ - 1)) +
        (t₀ + Real.log L / (ϱ - 1)) *
          (Real.exp (2 * Fintype.card ι * ν) * (2 * Fintype.card ι + 2 / ν)) * m₁ ≤ C⁻¹ / 4)
    {A₁ A₂ A₃ : ℝ} (hA₁ : (4 / 3 * L / C⁻¹) ^ 2 ≤ A₁ ^ 2)
    (hA₂ : (1 + (m₁ + Fintype.card ι * (L : ℝ) ^ 2 * κ₀) / C⁻¹) *
          (2 * (1 + (2 * √(Fintype.card ι) * (t₀ + Real.log L / (ϱ - 1)) /
            (√(1 + (m₁ + Fintype.card ι * (L : ℝ) ^ 2 * κ₀) / C⁻¹) * √(C⁻¹))) ^ 2) *
            ((4 / 3) ^ 2 * ((L : ℝ) ^ 2 / C⁻¹))) ≤ A₂ ^ 2)
    (hA₃ : ((1 + (t₀ + Real.log L / (ϱ - 1)) *
          (Real.exp (2 * Fintype.card ι * ν) * (2 * Fintype.card ι + 2 / ν))) * m₁) ^ 2 *
          (4 / 3 * L / C⁻¹) ^ 2 ≤ A₃ ^ 2)
    (hE : E.IsHermitian) (ha : 0 ≤ a) :
    IsUnit (Matrix.submatrix (((1 / 2 : ℝ) : ℂ) •
          ((covariantCurlMatrix (Pi.single · 1) U)ᴴ * covariantCurlMatrix (Pi.single · 1) U) +
          torusDiffMatrix U * (torusDiffMatrix U)ᴴ +
        (Qᴴ * diagonal (fun r : LevelBond univ L k Ω × κ ↦
            ((levelBondWeight (Fintype.card ι) L r.1.1.1.1 a : ℝ) : ℂ)) * Q -
          (torusDiffMatrix U).submatrix id
              (Subtype.val : {x : (ι → ZMod n) × κ // x.1 ∈ (univ : Finset (ι → ZMod n))} →
                (ι → ZMod n) × κ) *
            (1 - multiscaleLandauProjection univ L k Ω U Q' a) *
            ((torusDiffMatrix U).submatrix id
              (Subtype.val : {x : (ι → ZMod n) × κ // x.1 ∈ (univ : Finset (ι → ZMod n))} →
                (ι → ZMod n) × κ))ᴴ + E))
        (Subtype.val : BondOn S κ → ((ι → ZMod n) × ι) × κ)
        (Subtype.val : BondOn S κ → ((ι → ZMod n) × ι) × κ)) ∧
    (∀ (F : Finset (ι → ZMod n)) (hF : F.Nonempty) (D₀ : ℝ) (f : BondOn S κ → ℂ)
      (J : ι × ((ι × ι) × ((ι → ZMod n) × κ)) → ℂ), (∀ i, f i ≠ 0 → i.1.1.1 ∈ F) →
      (∀ r, J r ≠ 0 → D₀ ≤ t₀ * infLayerDist L k Ω F hF r.2.2.1) →
      ‖star J ⬝ᵥ ((of fun (r : ι × ((ι × ι) × ((ι → ZMod n) × κ))) (b : ((ι → ZMod n) × ι) × κ) ↦
        if r.1 = b.1.2 then
          (covariantStep (Pi.single · 1) U r.2.1.1 * covariantStep (Pi.single · 1) U r.2.1.2)
            r.2.2 (b.1.1, b.2) else 0 :
          Matrix (ι × ((ι × ι) × ((ι → ZMod n) × κ))) (((ι → ZMod n) × ι) × κ) ℂ).submatrix id
          (Subtype.val : BondOn S κ → ((ι → ZMod n) × ι) × κ) *ᵥ
        ((Matrix.submatrix (((1 / 2 : ℝ) : ℂ) •
          ((covariantCurlMatrix (Pi.single · 1) U)ᴴ * covariantCurlMatrix (Pi.single · 1) U) +
          torusDiffMatrix U * (torusDiffMatrix U)ᴴ +
        (Qᴴ * diagonal (fun r : LevelBond univ L k Ω × κ ↦
            ((levelBondWeight (Fintype.card ι) L r.1.1.1.1 a : ℝ) : ℂ)) * Q -
          (torusDiffMatrix U).submatrix id
              (Subtype.val : {x : (ι → ZMod n) × κ // x.1 ∈ (univ : Finset (ι → ZMod n))} →
                (ι → ZMod n) × κ) *
            (1 - multiscaleLandauProjection univ L k Ω U Q' a) *
            ((torusDiffMatrix U).submatrix id
              (Subtype.val : {x : (ι → ZMod n) × κ // x.1 ∈ (univ : Finset (ι → ZMod n))} →
                (ι → ZMod n) × κ))ᴴ + E))
        (Subtype.val : BondOn S κ → ((ι → ZMod n) × ι) × κ)
        (Subtype.val : BondOn S κ → ((ι → ZMod n) × ι) × κ))⁻¹ *ᵥ f))‖ ≤
      √(2 * (1 + 4 * t₀ / 2 * Fintype.card ι) * (3 * (1 + A₃ ^ 2 +
          (Fintype.card ι : ℝ) ^ 2 * (κ₀ ^ 2 * Real.exp (2 * t₀) ^ 2 * (L : ℝ) ^ 4) * A₁ ^ 2)) +
        2 * (4 * t₀ / 2 + (4 * t₀ * L) ^ 2 * Fintype.card ι +
            (4 * t₀ * κ₀ + κ₀ + κ₀ * Real.exp (2 * t₀) ^ 2) * (L : ℝ) ^ 2 * Fintype.card ι / 2) *
          A₂ ^ 2 +
        2 * ((κ₀ ^ 2 + 4 * t₀ * κ₀ / 2) * Real.exp (2 * t₀) ^ 2 * (L : ℝ) ^ 8 *
          Fintype.card ι ^ 2) * A₁ ^ 2) *
        Real.exp (-D₀) * (√(∑ r, ‖J r‖ ^ 2) * √(∑ i, ‖f i‖ ^ 2))) ∧
    ∀ (F : Finset (ι → ZMod n)) (hF : F.Nonempty) (D₀ : ℝ) (g : BondOn S κ → ℂ)
      (J : ι × ((ι × ι) × ((ι → ZMod n) × κ)) → ℂ), (∀ i, g i ≠ 0 → i.1.1.1 ∈ F) →
      (∀ r, J r ≠ 0 → D₀ ≤ t₀ * infLayerDist L k Ω F hF r.2.2.1) →
      ‖star g ⬝ᵥ ((Matrix.submatrix (((1 / 2 : ℝ) : ℂ) •
          ((covariantCurlMatrix (Pi.single · 1) U)ᴴ * covariantCurlMatrix (Pi.single · 1) U) +
          torusDiffMatrix U * (torusDiffMatrix U)ᴴ +
        (Qᴴ * diagonal (fun r : LevelBond univ L k Ω × κ ↦
            ((levelBondWeight (Fintype.card ι) L r.1.1.1.1 a : ℝ) : ℂ)) * Q -
          (torusDiffMatrix U).submatrix id
              (Subtype.val : {x : (ι → ZMod n) × κ // x.1 ∈ (univ : Finset (ι → ZMod n))} →
                (ι → ZMod n) × κ) *
            (1 - multiscaleLandauProjection univ L k Ω U Q' a) *
            ((torusDiffMatrix U).submatrix id
              (Subtype.val : {x : (ι → ZMod n) × κ // x.1 ∈ (univ : Finset (ι → ZMod n))} →
                (ι → ZMod n) × κ))ᴴ + E))
        (Subtype.val : BondOn S κ → ((ι → ZMod n) × ι) × κ)
        (Subtype.val : BondOn S κ → ((ι → ZMod n) × ι) × κ))⁻¹ *ᵥ
        (((of fun (r : ι × ((ι × ι) × ((ι → ZMod n) × κ))) (b : ((ι → ZMod n) × ι) × κ) ↦
        if r.1 = b.1.2 then
          (covariantStep (Pi.single · 1) U r.2.1.1 * covariantStep (Pi.single · 1) U r.2.1.2)
            r.2.2 (b.1.1, b.2) else 0 :
          Matrix (ι × ((ι × ι) × ((ι → ZMod n) × κ))) (((ι → ZMod n) × ι) × κ) ℂ).submatrix id
          (Subtype.val : BondOn S κ → ((ι → ZMod n) × ι) × κ))ᴴ *ᵥ J))‖ ≤
      √(2 * (1 + 4 * t₀ / 2 * Fintype.card ι) * (3 * (1 + A₃ ^ 2 +
          (Fintype.card ι : ℝ) ^ 2 * (κ₀ ^ 2 * Real.exp (2 * t₀) ^ 2 * (L : ℝ) ^ 4) * A₁ ^ 2)) +
        2 * (4 * t₀ / 2 + (4 * t₀ * L) ^ 2 * Fintype.card ι +
            (4 * t₀ * κ₀ + κ₀ + κ₀ * Real.exp (2 * t₀) ^ 2) * (L : ℝ) ^ 2 * Fintype.card ι / 2) *
          A₂ ^ 2 +
        2 * ((κ₀ ^ 2 + 4 * t₀ * κ₀ / 2) * Real.exp (2 * t₀) ^ 2 * (L : ℝ) ^ 8 *
          Fintype.card ι ^ 2) * A₁ ^ 2) *
        Real.exp (-D₀) * (√(∑ i, ‖g i‖ ^ 2) * √(∑ r, ‖J r‖ ^ 2)) := by
  have hId := submatrix_oneFormLaplacian_add_oneFormMass_eq U Q' Q a E
  have hB := inv_mul_sum_le_re_oneFormLaplacian_add_of_le h3 hC hId
  have hK : (0 : ℝ) < C⁻¹ := inv_pos.2 hC
  have hH1 := (posSemidef_multiscaleOneFormOperator univ U Q' Q ha).isHermitian.add
    (hE.submatrix (Subtype.val : BondOn (univ : Finset (ι → ZMod n)) κ → ((ι → ZMod n) × ι) × κ))
  rw [← hId] at hH1
  have hH := hH1.submatrix fun i : BondOn S κ ↦
    (⟨i.1, Or.inl (mem_univ _)⟩ : BondOn (univ : Finset (ι → ZMod n)) κ)
  rw [Matrix.submatrix_submatrix] at hH
  refine ⟨isUnit_submatrix_of_mul_sum_div_le hgeom.one_le hK hB Subtype.val_injective,
    fun F hF D₀ f J hf hJ ↦ ?_, fun F hF D₀ g J hg hJ ↦ ?_⟩
  · exact norm_star_dotProduct_covariantStep_mul_inv_submatrix_bondOn_le hgeom hadj hϱ hsep hκ₀ hU
      hν hM hK hB hS hϱL hcond hm₁ ht₀ ht1 htν hbud hA₁ hA₂ hA₃ hF hf hJ
  · exact norm_star_dotProduct_inv_submatrix_bondOn_conjTranspose_covariantStep_le hgeom hadj hϱ
      hsep hκ₀ hU hν hM hK hB hS hϱL hcond hm₁ ht₀ ht1 htν hbud hA₁ hA₂ hA₃ hF hg hJ hH

end Generic

section Domain

variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  (b : Module.Basis κ ℝ (selfAdjoint A)) (τ : A →ₚ[ℂ] ℂ) (htr : ∀ x y, τ (x * y) = τ (y * x))
  (hb : ∀ c c', Complex.reCLM.comp (ContinuousLinearMap.restrictScalars ℝ
    (PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ)) ((b c : A) * b c') =
      if c = c' then 1 else 0)

/-- The real part of the trace. -/
local notation "τᵣ" => Complex.reCLM.comp
  (ContinuousLinearMap.restrictScalars ℝ (PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ))

/-- The colour field `Ad W` in the coordinates of `b`. -/
local notation "𝒰" W =>
  fun l ↦ selfAdjoint.adjointColour b τᵣ (fun x y ↦ congrArg Complex.re (htr x y)) hb (W l)

open scoped Matrix.Norms.L2Operator in
/-- THE PRINT'S HYPOTHESIS: (3.35) on the plaquettes of `S = Ω₀` only (T. Bałaban, CMP 99 (1985),
389, p. 396), with the readings of `exists_endpoints_inv_torusHessianMatrixOn_add_le_of_mem`.

**Entries 4 and 6 of (3.46) for the Green function of the `1`-forms of `Ω₀`** (p. 398, Theorem 3.3,
p. 399, for `G = T⁻¹`, `T = (H_P + D R Dᴴ + Qᴴ W Q)↾S` the operator of (3.27) at the Hessian of the
action of the plaquettes of `S`, named by an equation): there are `B ≥ 0`, `t > 0`, `ϱ₀`, `ε₁ > 0`
and `ν₀`, bound before `N`, `K`, `k`, `Ω`, `o`, `ϱ`, `F`, `U`, `S`, `Q`, such that `T` is
invertible, `|⟨J, ∇_U ∇_U G f⟩| ≤ B e^{-D₀} ‖J‖ ‖f‖` for `f` based in `Z` and `J` where
`t · dist(·, Z) ≥ D₀`, and `|⟨g, G ∇_U* ∇_U* J⟩| ≤ B e^{-D₀} ‖g‖ ‖J‖` for `g` based in `Z`
and `J` where `t · dist(·, Z) ≥ D₀` (the print's bound is symmetric in its two cubes);
`∇_U ∇_U` the componentwise second covariant differences of `G f` extended by `0`. -/
theorem exists_secondDiff_inv_torusHessianMatrixOn_add_le_of_mem [Nonempty ι] [Nonempty κ]
    {L : ℕ} [NeZero L] (hL : 3 ≤ L) {a : ℝ} (ha : 0 < a) :
    ∃ B t : ℝ, 0 ≤ B ∧ 0 < t ∧ ∃ ϱ₀ ε₁ : ℝ, ∃ ν₀ : ℕ, 0 < ε₁ ∧ ∀ (N K : ℕ) [NeZero N],
      2 * ((2 * Fintype.card ι + 3) * L + 1) ≤ L * N → 2 * (8 * Fintype.card ι + 6 + 1) ≤ N →
      ν₀ ≤ N →
      ∀ (k : ℕ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))) (o : List ι), k ≤ K →
      IsMultiscaleGeometry L k Ω → 4 * L ^ k ≤ towerSize L N K → o.Nodup → (∀ μ, μ ∈ o) →
      ∀ ϱ : ℝ, ϱ₀ ≤ ϱ →
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j <
        ((SimpleGraph.addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : (ι → ZMod (towerSize L N
            K))))).dist x y :
          ℝ)) →
      ∀ F : (ι → ℤ) → Finset (List (ι × Bool)), IsContourChoice F →
      ∀ U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A,
      ∀ S : Finset (ι → ZMod (towerSize L N K)), Ω 1 ⊆ S →
      (∀ x ∉ S, ∀ y ∈ Ω 1, ϱ < ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
        (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist x y : ℝ)) →
      (∀ p ∈ (univ.filter fun p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι ↦
          ∀ l ∈ pathLinks (Pi.single · 1) p.site (squareWord p),
            l.site ∈ S ∨ l.site + Pi.single l.dir 1 ∈ S),
        ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary A) : A) - 1‖ ≤
          ε₁ / layerScale L k Ω p.site ^ 2) →
      ∀ Q : Matrix (LevelBond S L k Ω × κ) (((ι → ZMod (towerSize L N K)) × ι) × κ) ℂ,
      (Q = Matrix.of fun r p ↦ ((((L : ℝ) ^ (Fintype.card ι * (r.1.1.1.1 : ℕ)) *
        LinearMap.toMatrix (levelBasis b K) (levelBasis b (K - r.1.1.1.1))
          (towerBlockSumAverage contourFamily U (K - r.1.1.1.1))
            (⟨towerIndex L N K (K - r.1.1.1.1) r.1.1.1.2, r.1.1.2⟩, r.2) (⟨p.1.1, p.1.2⟩, p.2) :
              ℝ) : ℂ))) →
      ∀ T : Matrix (BondOn S κ) (BondOn S κ) ℂ, T = (torusHessianMatrixOn b τᵣ
              (univ.filter fun p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι ↦
                ∀ l ∈ pathLinks (Pi.single · 1) p.site (squareWord p),
                  l.site ∈ S ∨ l.site + Pi.single l.dir 1 ∈ S) U +
            (torusDiffMatrix (𝒰 U)).submatrix id
                (Subtype.val : {x : (ι → ZMod (towerSize L N K)) × κ // x.1 ∈ S} → _) *
              multiscaleLandauProjection S L k Ω (𝒰 U)
                (cellKernelMatrix L k Ω (fun c z ↦ gaugeAverageKernel L N K F k Ω U c z
                  (selfAdjoint.adjointColour b τᵣ (fun x y ↦ congrArg Complex.re (htr x y)) hb)))
                a *
              ((torusDiffMatrix (𝒰 U)).submatrix id Subtype.val)ᴴ +
            Qᴴ * diagonal (fun r : LevelBond S L k Ω × κ ↦
              ((levelBondWeight (Fintype.card ι) L r.1.1.1.1 a : ℝ) : ℂ)) * Q).submatrix
            (Subtype.val : BondOn S κ → ((ι → ZMod (towerSize L N K)) × ι) × κ)
            (Subtype.val : BondOn S κ → ((ι → ZMod (towerSize L N K)) × ι) × κ) →
      IsUnit T ∧
      (∀ (Z : Finset (ι → ZMod (towerSize L N K))) (hZ : Z.Nonempty) (D₀ : ℝ) (f : BondOn S κ → ℂ)
        (J : ι × ((ι × ι) × ((ι → ZMod (towerSize L N K)) × κ)) → ℂ), (∀ i, f i ≠ 0 → i.1.1.1 ∈ Z) →
        (∀ r, J r ≠ 0 → D₀ ≤ t * infLayerDist L k Ω Z hZ r.2.2.1) →
        ‖star J ⬝ᵥ ((of fun (r : ι × ((ι × ι) × ((ι → ZMod (towerSize L N K)) × κ)))
            (b : ((ι → ZMod (towerSize L N K)) × ι) × κ) ↦
          if r.1 = b.1.2 then
            (covariantStep (Pi.single · 1) (𝒰 U) r.2.1.1 *
              covariantStep (Pi.single · 1) (𝒰 U) r.2.1.2) r.2.2 (b.1.1, b.2) else 0 :
            Matrix (ι × ((ι × ι) × ((ι → ZMod (towerSize L N K)) × κ)))
              (((ι → ZMod (towerSize L N K)) × ι) × κ) ℂ).submatrix id
            (Subtype.val : BondOn S κ → ((ι → ZMod (towerSize L N K)) × ι) × κ) *ᵥ (T⁻¹ *ᵥ f))‖ ≤
          B * Real.exp (-D₀) * (√(∑ r, ‖J r‖ ^ 2) * √(∑ i, ‖f i‖ ^ 2))) ∧
      ∀ (Z : Finset (ι → ZMod (towerSize L N K))) (hZ : Z.Nonempty) (D₀ : ℝ) (g : BondOn S κ → ℂ)
        (J : ι × ((ι × ι) × ((ι → ZMod (towerSize L N K)) × κ)) → ℂ), (∀ i, g i ≠ 0 → i.1.1.1 ∈ Z) →
        (∀ r, J r ≠ 0 → D₀ ≤ t * infLayerDist L k Ω Z hZ r.2.2.1) →
        ‖star g ⬝ᵥ (T⁻¹ *ᵥ (((of fun (r : ι × ((ι × ι) × ((ι → ZMod (towerSize L N K)) × κ)))
            (b : ((ι → ZMod (towerSize L N K)) × ι) × κ) ↦
          if r.1 = b.1.2 then
            (covariantStep (Pi.single · 1) (𝒰 U) r.2.1.1 *
              covariantStep (Pi.single · 1) (𝒰 U) r.2.1.2) r.2.2 (b.1.1, b.2) else 0 :
            Matrix (ι × ((ι × ι) × ((ι → ZMod (towerSize L N K)) × κ)))
              (((ι → ZMod (towerSize L N K)) × ι) × κ) ℂ).submatrix id
            (Subtype.val : BondOn S κ → ((ι → ZMod (towerSize L N K)) × ι) × κ))ᴴ *ᵥ J))‖ ≤
          B * Real.exp (-D₀) * (√(∑ i, ‖g i‖ ^ 2) * √(∑ r, ‖J r‖ ^ 2)) := by
  have hτ : ∀ x y : A, τᵣ (x * y) = τᵣ (y * x) := fun x y ↦ congrArg Complex.re (htr x y)
  have hCad : 0 ≤ 4 * ∑ i, ∑ j, ‖τᵣ‖ * ‖(b i : A)‖ * ‖(b j : A)‖ := by positivity
  obtain ⟨C₃, ϱ₃, ε₃, hC₃, hε₃, H3⟩ :=
    exists_sum_mul_norm_sq_le_re_multiscaleOneFormOperator_univ_add_of_mem b τ htr hb (ι := ι)
      (κ := κ) hL ha
  obtain ⟨ν, m₀, ϱ₄, ε₄, ν₄, hν, hm₀, hε₄, H4⟩ :=
    exists_blockSchurNorm_scale_oneFormMass_add_le_of_mem b τ htr hb (ι := ι) (κ := κ) hL ha
  obtain ⟨γ, _CK, ϱ₆, ε₆, hγ, -, hε₆, H6⟩ :=
    exists_isCellAverage_and_sum_mul_norm_inv_cornerGreenSq_gaugeAverage_of_near (ι := ι)
      (selfAdjoint.adjointColour b τᵣ (fun x y ↦ congrArg Complex.re (htr x y)) hb) hCad
      (selfAdjoint.norm_adjointColour_sub_one_le_mul_norm b hτ hb) (by omega : 2 ≤ L) ha
  obtain ⟨ε₁, hε₁def⟩ : ∃ ε₁ : ℝ, ε₁ = min ε₃ (min ε₄ ε₆) := ⟨_, rfl⟩
  have hε₁ : 0 < ε₁ := by rw [hε₁def]; exact lt_min hε₃ (lt_min hε₄ hε₆)
  have hε₁3 : ε₁ ≤ ε₃ := by rw [hε₁def]; exact min_le_left _ _
  have hε₁4 : ε₁ ≤ ε₄ := by rw [hε₁def]; exact (min_le_right _ _).trans (min_le_left _ _)
  have hε₁6 : ε₁ ≤ ε₆ := by rw [hε₁def]; exact (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨κ₀, hκ₀def⟩ : ∃ κ₀ : ℝ,
      κ₀ = (4 * ∑ i, ∑ j, ‖τᵣ‖ * ‖(b i : A)‖ * ‖(b j : A)‖) * (ε₁ + 2) := ⟨_, rfl⟩
  have hκ₀ : 0 ≤ κ₀ := by rw [hκ₀def]; exact mul_nonneg hCad (by linarith)
  obtain ⟨m₁, hm₁def⟩ : ∃ m₁ : ℝ, m₁ = 2 * m₀ + L * √(Fintype.card κ) * (Fintype.card κ *
      (Fintype.card ι * (Real.exp 1 * 4 ^ Fintype.card ι * 2 ^ Fintype.card ι)) *
        (8 * Fintype.card ι + 2 * (Fintype.card κ + 1))) *
      Real.exp (2 * ν * (2 * L + 2 * Fintype.card ι)) * layerSumConst (Fintype.card ι) L ν :=
    ⟨_, rfl⟩
  have hm₁ : 0 ≤ m₁ := by
    rw [hm₁def]
    exact add_nonneg (mul_nonneg zero_le_two hm₀)
      (mul_nonneg (by positivity) (layerSumConst_nonneg _ _ _))
  have hcν : 0 ≤ (Real.exp (2 * Fintype.card ι * ν) * (2 * Fintype.card ι + 2 / ν)) :=
    mul_nonneg (Real.exp_pos _).le (add_nonneg (by positivity) (div_nonneg zero_le_two hν.le))
  have hd : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.2 Fintype.card_pos
  obtain ⟨sB, hsBdef⟩ : ∃ sB : ℝ, sB = min (min (1 / 2) (ν / 2)) (C₃⁻¹ /
      (4 * (2 * Fintype.card ι * Real.exp 1 + 4 * Fintype.card ι * (L : ℝ) ^ 2 * (κ₀ * 1) +
        (Real.exp (2 * Fintype.card ι * ν) * (2 * Fintype.card ι + 2 / ν)) *
          (m₁ + C₃⁻¹)))) := ⟨_, rfl⟩
  have hsB : 0 < sB := by
    rw [hsBdef]
    exact conjugationBudget_rate_pos hd (sq_nonneg _) hκ₀ zero_le_one hcν hm₁ hC₃ hν
  have hX : 0 ≤ m₁ + Fintype.card ι * (L : ℝ) ^ 2 * κ₀ :=
    add_nonneg hm₁ (mul_nonneg (by positivity) hκ₀)
  have hnn : 0 ≤ (1 + (m₁ + Fintype.card ι * (L : ℝ) ^ 2 * κ₀) / C₃⁻¹) *
      (2 * (1 + (2 * √(Fintype.card ι) * (1 / 2) /
        (√(1 + (m₁ + Fintype.card ι * (L : ℝ) ^ 2 * κ₀) / C₃⁻¹) * √(C₃⁻¹))) ^ 2) *
        ((4 / 3) ^ 2 * ((L : ℝ) ^ 2 / C₃⁻¹))) :=
    mul_nonneg (add_nonneg zero_le_one (div_nonneg hX (inv_pos.2 hC₃).le))
      (mul_nonneg (mul_nonneg zero_le_two (by positivity))
        (mul_nonneg (by norm_num) (div_nonneg (sq_nonneg _) (inv_pos.2 hC₃).le)))
  obtain ⟨A₂, hA₂def⟩ : ∃ A₂ : ℝ, A₂ = √((1 + (m₁ + Fintype.card ι * (L : ℝ) ^ 2 * κ₀) / C₃⁻¹) *
      (2 * (1 + (2 * √(Fintype.card ι) * (1 / 2) /
        (√(1 + (m₁ + Fintype.card ι * (L : ℝ) ^ 2 * κ₀) / C₃⁻¹) * √(C₃⁻¹))) ^ 2) *
        ((4 / 3) ^ 2 * ((L : ℝ) ^ 2 / C₃⁻¹)))) := ⟨_, rfl⟩
  have hA₂sq : A₂ ^ 2 = (1 + (m₁ + Fintype.card ι * (L : ℝ) ^ 2 * κ₀) / C₃⁻¹) *
      (2 * (1 + (2 * √(Fintype.card ι) * (1 / 2) /
        (√(1 + (m₁ + Fintype.card ι * (L : ℝ) ^ 2 * κ₀) / C₃⁻¹) * √(C₃⁻¹))) ^ 2) *
        ((4 / 3) ^ 2 * ((L : ℝ) ^ 2 / C₃⁻¹))) := by rw [hA₂def, Real.sq_sqrt hnn]
  obtain ⟨rP, hrPdef⟩ : ∃ rP : ℝ, rP = 4 * ((Fintype.card ι : ℝ) + 1) * L := ⟨_, rfl⟩
  refine ⟨√(2 * (1 + 4 * (sB / 2) / 2 * Fintype.card ι) * (3 * (1 +
        ((1 + 1 / 2 * (Real.exp (2 * Fintype.card ι * ν) * (2 * Fintype.card ι + 2 / ν))) * m₁ *
          (4 / 3 * L / C₃⁻¹)) ^ 2 +
        (Fintype.card ι : ℝ) ^ 2 * (κ₀ ^ 2 * Real.exp (2 * (sB / 2)) ^ 2 * (L : ℝ) ^ 4) *
          (4 / 3 * L / C₃⁻¹) ^ 2)) +
      2 * (4 * (sB / 2) / 2 + (4 * (sB / 2) * L) ^ 2 * Fintype.card ι +
          (4 * (sB / 2) * κ₀ + κ₀ + κ₀ * Real.exp (2 * (sB / 2)) ^ 2) * (L : ℝ) ^ 2 *
            Fintype.card ι / 2) * A₂ ^ 2 +
      2 * ((κ₀ ^ 2 + 4 * (sB / 2) * κ₀ / 2) * Real.exp (2 * (sB / 2)) ^ 2 * (L : ℝ) ^ 8 *
        Fintype.card ι ^ 2) * (4 / 3 * L / C₃⁻¹) ^ 2), sB / 2, Real.sqrt_nonneg _, half_pos hsB,
    max (max (max ϱ₃ ϱ₄) (max ϱ₆ (rP * L + 4)))
      (max (4 * L) (max (1 + 4 * Fintype.card ι * Real.log L / ν) (1 + 2 * Real.log L / sB))),
    ε₁, ν₄, hε₁,
    fun N K _ hN hN2 hNν k Ω o hkK hgeom h4L ho ho' ϱ hϱ hsep F hF U S hS hsepS hU Q hQ T hT ↦ ?_⟩
  have hϱA : max (max ϱ₃ ϱ₄) (max ϱ₆ (rP * L + 4)) ≤ ϱ := (le_max_left _ _).trans hϱ
  have hϱB : max (4 * (L : ℝ)) (max (1 + 4 * Fintype.card ι * Real.log L / ν)
      (1 + 2 * Real.log L / sB)) ≤ ϱ := (le_max_right _ _).trans hϱ
  have hϱ3 : ϱ₃ ≤ ϱ := ((le_max_left _ _).trans (le_max_left _ _)).trans hϱA
  have hϱ4 : ϱ₄ ≤ ϱ := ((le_max_right _ _).trans (le_max_left _ _)).trans hϱA
  have hϱ6 : ϱ₆ ≤ ϱ := ((le_max_left _ _).trans (le_max_right _ _)).trans hϱA
  have hϱP : rP * L + 4 ≤ ϱ := ((le_max_right _ _).trans (le_max_right _ _)).trans hϱA
  have hϱL : 4 * (L : ℝ) ≤ ϱ := (le_max_left _ _).trans hϱB
  have hϱc : 1 + 4 * Fintype.card ι * Real.log L / ν ≤ ϱ :=
    ((le_max_left _ _).trans (le_max_right _ _)).trans hϱB
  have hϱs : 1 + 2 * Real.log L / sB ≤ ϱ :=
    ((le_max_right _ _).trans (le_max_right _ _)).trans hϱB
  have hrP0 : 0 ≤ rP * L := by rw [hrPdef]; positivity
  have hϱ1 : (1 : ℝ) < ϱ := by linarith only [hϱP, hrP0]
  have hsep6 : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ₆ * (L : ℝ) ^ j <
      ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
        (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist x y : ℝ) :=
    fun j hj hjk x hx y hy ↦
      (mul_le_mul_of_nonneg_right hϱ6 (by positivity)).trans_lt (hsep j hj hjk x hx y hy)
  obtain ⟨QT, hQT⟩ : ∃ QT : Matrix
      (LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ)
      (((ι → ZMod (towerSize L N K)) × ι) × κ) ℂ,
      QT = Matrix.of fun r p ↦ ((((L : ℝ) ^ (Fintype.card ι * (r.1.1.1.1 : ℕ)) *
        LinearMap.toMatrix (levelBasis b K) (levelBasis b (K - r.1.1.1.1))
          (towerBlockSumAverage contourFamily U (K - r.1.1.1.1))
            (⟨towerIndex L N K (K - r.1.1.1.1) r.1.1.1.2, r.1.1.2⟩, r.2) (⟨p.1.1, p.1.2⟩, p.2) :
              ℝ) : ℂ)) := ⟨_, rfl⟩
  have h3 := H3 N K hN hN2 k Ω o hkK hgeom h4L ho ho' ϱ hϱ3 hsep F hF U S hS hsepS
    (fun p hp ↦ (hU p hp).trans (div_le_div_of_nonneg_right hε₁3 (sq_nonneg _))) QT hQT
  have hM := H4 N K hNν k Ω o hkK hgeom ho ho' ϱ hϱ4 hsep F hF U S hS hsepS
    (fun p hp ↦ (hU p hp).trans (div_le_div_of_nonneg_right hε₁4 (sq_nonneg _))) QT hQT
  have hS1 : ∀ x ∉ S, ∀ y ∈ Ω 1, 1 < torusDist x y := fun x hx y hy ↦
    lt_of_lt_of_le (by linarith only [hϱ1, hsepS x hx y hy]) (dist_le_torusDist x y)
  have hUall : ∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
      ‖((plaquetteHolonomy (Pi.single · 1) (𝒰 U) p :
          unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)) :
        EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) - 1‖ ≤
        κ₀ / layerScale L k Ω p.site ^ 2 := fun p ↦ by
    rw [hκ₀def]
    exact norm_plaquetteHolonomy_adjointColour_comp_sub_one_le b hτ hb
      (norm_plaquetteHolonomy_sub_one_le_add_two_of_mem hgeom.nested hS1
        (fun p hp ↦ exists_mem_pathLinks_not_mem_of_not_mem_filter hp) hε₁.le hU) p
  have hnear : ∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
      (∃ y, 0 < layer k Ω y ∧ torusDist p.site y ≤ rP * layerScale L k Ω y) →
      ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary A) : A) - 1‖ ≤
        ε₁ / layerScale L k Ω p.site ^ 2 := fun p hp ↦
    hU p (mem_filter.2 ⟨mem_univ _, fun l hl ↦
      Or.inl (mem_of_mem_pathLinks_of_near hgeom hsep hS hsepS hϱP hp hl)⟩)
  have hK6 := H6 N K k Ω hgeom hkK hsep6 o ho ho' F hF U ε₁ hε₁.le hε₁6 rP hrPdef.ge hnear
  have e0 := torusHessianMatrixOn_sub_add_eq_submatrix_univ b τ htr hb hgeom F U ha.le hγ hK6.1
    (fun S' hS' ↦ (hK6.2 S' hS').1) S hS (fun x hx y hy ↦ by
      have h1 : (1 : ℝ) < ϱ := hϱ1
      exact_mod_cast h1.trans (hsepS x hx y hy))
    (univ.filter fun p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι ↦
        ∀ l ∈ pathLinks (Pi.single · 1) p.site (squareWord p),
          l.site ∈ S ∨ l.site + Pi.single l.dir 1 ∈ S) Q hQ QT hQT 0
  have hId := submatrix_oneFormLaplacian_add_oneFormMass_eq (𝒰 U)
    (cellKernelMatrix L k Ω (fun c z ↦ gaugeAverageKernel L N K F k Ω U c z
      (selfAdjoint.adjointColour b τᵣ (fun x y ↦ congrArg Complex.re (htr x y)) hb))) QT a
    (torusHessianMatrixOn b τᵣ
      (univ.filter fun p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι ↦
        ∀ l ∈ pathLinks (Pi.single · 1) p.site (squareWord p),
          l.site ∈ S ∨ l.site + Pi.single l.dir 1 ∈ S) U -
      ((1 / 2 : ℝ) : ℂ) • ((covariantCurlMatrix (Pi.single · 1) (𝒰 U))ᴴ *
        covariantCurlMatrix (Pi.single · 1) (𝒰 U)))
  simp only [sub_zero] at e0
  rw [e0, ← hId, Matrix.submatrix_submatrix] at hT
  subst hT
  have hL3 : (3 : ℝ) ≤ L := by exact_mod_cast hL
  have hS2 : ∀ x ∉ S, ∀ y ∈ Ω 1, 2 < torusDist x y := fun x hx y hy ↦
    lt_of_lt_of_le (by linarith only [hϱL, hL3, hsepS x hx y hy]) (dist_le_torusDist x y)
  have hlog : 0 < Real.log L := Real.log_pos (by linarith only [hL3])
  have hcond := two_mul_mul_le_div_two_mul_sub_one_of_le hν hϱc
  obtain ⟨ht1, htν, hbud0⟩ := conjugationBudget_le_of_one_add_le (d := Fintype.card ι)
    (L₂ := (L : ℝ) ^ 2) (Cρ := κ₀) (εK := 1) (K₃ := C₃)
    (c := (Real.exp (2 * Fintype.card ι * ν) * (2 * Fintype.card ι + 2 / ν)))
    (m₁ := m₁) (ν := ν) (ε := 1) (e₀ := 0) (t₀ := sB / 2) (x := Real.log L) (ϱ := ϱ) hd
    (sq_nonneg _) hκ₀ hcν hm₁ hC₃ hν hlog
    zero_le_one le_rfl (inv_nonneg.2 hC₃.le) (half_pos hsB).le (hsBdef ▸ le_rfl) (hsBdef ▸ hϱs)
  have hbud : 2 * Fintype.card ι * Real.exp 1 * (sB / 2 + Real.log L / (ϱ - 1)) ^ 2 +
      4 * Fintype.card ι * (L : ℝ) ^ 2 * κ₀ * (sB / 2 + Real.log L / (ϱ - 1)) +
      (sB / 2 + Real.log L / (ϱ - 1)) *
        (Real.exp (2 * Fintype.card ι * ν) * (2 * Fintype.card ι + 2 / ν)) * m₁ ≤
        C₃⁻¹ / 4 := by
    simpa only [mul_one, add_zero] using hbud0
  have hs0 : 0 ≤ sB / 2 + Real.log L / (ϱ - 1) :=
    add_nonneg (half_pos hsB).le (div_nonneg hlog.le (by linarith only [hϱ1]))
  have hC := targetSplit_constants_le_of_le (d := (Fintype.card ι : ℝ)) (L := (L : ℝ))
    (c := (Real.exp (2 * Fintype.card ι * ν) * (2 * Fintype.card ι + 2 / ν)))
    hX (inv_pos.2 hC₃) hcν hm₁ hs0 ht1
  have hA₂ := hC.1.trans hA₂sq.ge
  have hadj := layer_add_single_le hgeom hsep hϱ1.le
  exact isUnit_and_secondDiff_inv_submatrix_le_of_le h3 hC₃ hgeom hadj hκ₀ hUall hν hM hϱ1 hsep
    hS2 hϱL hcond hm₁def.ge (half_pos hsB).le ht1 htν hbud le_rfl hA₂ hC.2
    (isHermitian_torusHessianMatrixOn_sub_curl b τ htr hb U _) ha.le


open scoped Matrix.Norms.L2Operator in
/-- **A domain with a plaquette of holonomy `-1` outside it, at which entries 4 and 6 of (3.46)
hold**: with the constants `B`, `t` of `exists_secondDiff_inv_torusHessianMatrixOn_add_le_of_mem`,
for every half-width `r ≥ r₀` and torus of side `L N ≥ 2 r + 3 L`, `N ≥ n_v`, at the geometry of
depth `1` of the block of the origin, the box `S` of half-width `r` and the background `W = -1` on
the links transverse to `μ₀` based on `x μ₀ = r + 2 L`: `S ≠ univ`, a plaquette has holonomy `-1`,
the plaquettes of `S` have holonomy `1`, and the two second-difference bounds hold.
Exercises: (i) the hypotheses of the theorem jointly, at the print's averages; (iii) the holonomy
`-1` outside `S`, stated here. -/
theorem exists_secondDiff_inv_torusHessianMatrixOn_add_le_hyperplane
    [Nonempty ι] [Nonempty κ] {L : ℕ} [NeZero L] (hL : 3 ≤ L) {a : ℝ} (ha : 0 < a)
    {μ₀ ν₀ : ι} (hν₀ : ν₀ ≠ μ₀) :
    ∃ B t : ℝ, 0 ≤ B ∧ 0 < t ∧ ∃ r₀ nv : ℕ, ∀ r : ℕ, r₀ ≤ r → ∀ (N : ℕ) [NeZero N],
      2 * ((2 * Fintype.card ι + 3) * L + 1) ≤ L * N → 2 * (8 * Fintype.card ι + 6 + 1) ≤ N →
      nv ≤ N →
      2 * r + 3 * L ≤ L * N →
      let Ω : ℕ → Finset (ι → ZMod (towerSize L N 1)) := fun j ↦
        if j = 1 then univ.filter (fun x ↦ blockCorner L 1 x = 0) else univ
      let S : Finset (ι → ZMod (towerSize L N 1)) :=
        univ.filter fun x ↦ ∀ μ, (x μ + (r : ZMod (towerSize L N 1))).val < 2 * r + 2 * L
      let x₀ : ι → ZMod (towerSize L N 1) :=
        Pi.single μ₀ ((r + 2 * L - 1 : ℕ) : ZMod (towerSize L N 1))
      let W : LatticeLink (ι → ZMod (towerSize L N 1)) ι → unitary A := fun l ↦
        if l.dir ≠ μ₀ ∧ l.site μ₀ = x₀ μ₀ + 1 then (-1 : unitary A) else 1
      let P : Finset (LatticePlaquette (ι → ZMod (towerSize L N 1)) ι) :=
        univ.filter fun p ↦ ∀ l ∈ pathLinks (Pi.single · 1) p.site (squareWord p),
          l.site ∈ S ∨ l.site + Pi.single l.dir 1 ∈ S
      ∀ Q : Matrix (LevelBond S L 1 Ω × κ) (((ι → ZMod (towerSize L N 1)) × ι) × κ) ℂ,
      Q = Matrix.of (fun r p ↦ ((((L : ℝ) ^ (Fintype.card ι * (r.1.1.1.1 : ℕ)) *
        LinearMap.toMatrix (levelBasis b 1) (levelBasis b (1 - r.1.1.1.1))
          (towerBlockSumAverage contourFamily W (1 - r.1.1.1.1))
            (⟨towerIndex L N 1 (1 - r.1.1.1.1) r.1.1.1.2, r.1.1.2⟩, r.2)
              (⟨p.1.1, p.1.2⟩, p.2) : ℝ) : ℂ))) →
      S ≠ univ ∧ (∃ p, plaquetteHolonomy (Pi.single · 1) W p = -1) ∧
      (∀ p ∈ P, plaquetteHolonomy (Pi.single · 1) W p = 1) ∧
      ∀ T : Matrix (BondOn S κ) (BondOn S κ) ℂ, T = (torusHessianMatrixOn b τᵣ
              (univ.filter fun p : LatticePlaquette (ι → ZMod (towerSize L N 1)) ι ↦
                ∀ l ∈ pathLinks (Pi.single · 1) p.site (squareWord p),
                  l.site ∈ S ∨ l.site + Pi.single l.dir 1 ∈ S) W +
            (torusDiffMatrix (𝒰 W)).submatrix id
                (Subtype.val : {x : (ι → ZMod (towerSize L N 1)) × κ // x.1 ∈ S} → _) *
              multiscaleLandauProjection S L 1 Ω (𝒰 W)
                (cellKernelMatrix L 1 Ω (fun c z ↦ gaugeAverageKernel L N 1 contourFamily 1 Ω W c z
                  (selfAdjoint.adjointColour b τᵣ (fun x y ↦ congrArg Complex.re (htr x y)) hb)))
                a *
              ((torusDiffMatrix (𝒰 W)).submatrix id Subtype.val)ᴴ +
            Qᴴ * diagonal (fun r : LevelBond S L 1 Ω × κ ↦
              ((levelBondWeight (Fintype.card ι) L r.1.1.1.1 a : ℝ) : ℂ)) * Q).submatrix
            (Subtype.val : BondOn S κ → ((ι → ZMod (towerSize L N 1)) × ι) × κ)
            (Subtype.val : BondOn S κ → ((ι → ZMod (towerSize L N 1)) × ι) × κ) →
      IsUnit T ∧
      (∀ (Z : Finset (ι → ZMod (towerSize L N 1))) (hZ : Z.Nonempty) (D₀ : ℝ) (f : BondOn S κ → ℂ)
        (J : ι × ((ι × ι) × ((ι → ZMod (towerSize L N 1)) × κ)) → ℂ), (∀ i, f i ≠ 0 → i.1.1.1 ∈ Z) →
        (∀ r, J r ≠ 0 → D₀ ≤ t * infLayerDist L 1 Ω Z hZ r.2.2.1) →
        ‖star J ⬝ᵥ ((of fun (r : ι × ((ι × ι) × ((ι → ZMod (towerSize L N 1)) × κ)))
            (b : ((ι → ZMod (towerSize L N 1)) × ι) × κ) ↦
          if r.1 = b.1.2 then
            (covariantStep (Pi.single · 1) (𝒰 W) r.2.1.1 *
              covariantStep (Pi.single · 1) (𝒰 W) r.2.1.2) r.2.2 (b.1.1, b.2) else 0 :
            Matrix (ι × ((ι × ι) × ((ι → ZMod (towerSize L N 1)) × κ)))
              (((ι → ZMod (towerSize L N 1)) × ι) × κ) ℂ).submatrix id
            (Subtype.val : BondOn S κ → ((ι → ZMod (towerSize L N 1)) × ι) × κ) *ᵥ (T⁻¹ *ᵥ f))‖ ≤
          B * Real.exp (-D₀) * (√(∑ r, ‖J r‖ ^ 2) * √(∑ i, ‖f i‖ ^ 2))) ∧
      ∀ (Z : Finset (ι → ZMod (towerSize L N 1))) (hZ : Z.Nonempty) (D₀ : ℝ) (g : BondOn S κ → ℂ)
        (J : ι × ((ι × ι) × ((ι → ZMod (towerSize L N 1)) × κ)) → ℂ), (∀ i, g i ≠ 0 → i.1.1.1 ∈ Z) →
        (∀ r, J r ≠ 0 → D₀ ≤ t * infLayerDist L 1 Ω Z hZ r.2.2.1) →
        ‖star g ⬝ᵥ (T⁻¹ *ᵥ (((of fun (r : ι × ((ι × ι) × ((ι → ZMod (towerSize L N 1)) × κ)))
            (b : ((ι → ZMod (towerSize L N 1)) × ι) × κ) ↦
          if r.1 = b.1.2 then
            (covariantStep (Pi.single · 1) (𝒰 W) r.2.1.1 *
              covariantStep (Pi.single · 1) (𝒰 W) r.2.1.2) r.2.2 (b.1.1, b.2) else 0 :
            Matrix (ι × ((ι × ι) × ((ι → ZMod (towerSize L N 1)) × κ)))
              (((ι → ZMod (towerSize L N 1)) × ι) × κ) ℂ).submatrix id
            (Subtype.val : BondOn S κ → ((ι → ZMod (towerSize L N 1)) × ι) × κ))ᴴ *ᵥ J))‖ ≤
          B * Real.exp (-D₀) * (√(∑ i, ‖g i‖ ^ 2) * √(∑ r, ‖J r‖ ^ 2)) := by
  obtain ⟨B, t, hB, ht, ϱ₀, ε₁, nv, hε₁, H⟩ :=
    exists_secondDiff_inv_torusHessianMatrixOn_add_le_of_mem b τ htr hb (ι := ι) (κ := κ) hL ha
  refine ⟨B, t, hB, ht, ⌈ϱ₀⌉₊ + 1, nv, fun r hr N _ hN hN2 hNν hNr ↦ ?_⟩
  intro Ω S x₀ W P Q hQ
  have hL0 : 0 < L := by omega
  have hn : 2 * r + 3 * L ≤ towerSize L N 1 := by
    change 2 * r + 3 * L ≤ L * N
    exact hNr
  have hgeom : IsMultiscaleGeometry L 1 Ω :=
    isMultiscaleGeometry_blockOfOrigin (by omega) (by change L ∣ L * N; exact dvd_mul_right L N)
  have hv1 : (1 : ZMod (towerSize L N 1)).val = 1 := by
    rw [ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt (by omega)]
  have h1n : (1 : ZMod (towerSize L N 1)) ≠ 0 := fun h ↦ by
    have h' := congrArg ZMod.val h
    rw [hv1, ZMod.val_zero] at h'
    exact one_ne_zero h'
  have hx₀ : x₀ μ₀ + 1 = ((r + 2 * L : ℕ) : ZMod (towerSize L N 1)) := by
    change (Pi.single μ₀ ((r + 2 * L - 1 : ℕ) : ZMod (towerSize L N 1)) :
      ι → ZMod (towerSize L N 1)) μ₀ + 1 = _
    rw [Pi.single_eq_same, ← Nat.cast_add_one, Nat.sub_add_cancel (by omega)]
  have hS : ∀ z ∈ S, z μ₀ ≠ x₀ μ₀ + 1 := fun z hz hzμ ↦ by
    have h' := (mem_filter.1 hz).2 μ₀
    rw [hzμ, hx₀, ← Nat.cast_add, ZMod.val_natCast_of_lt (by omega)] at h'
    omega
  have hΩS : Ω 1 ⊆ S := fun y hy ↦ by
    have hy0 : blockCorner L 1 y = 0 := by simpa [Ω] using hy
    refine mem_filter.2 ⟨mem_univ _, fun μ ↦ ?_⟩
    have hyv := val_lt_of_blockCorner_one_eq_zero hL0 hy0 μ
    have hvr : ((r : ℕ) : ZMod (towerSize L N 1)).val = r := ZMod.val_natCast_of_lt (by omega)
    rw [ZMod.val_add, hvr, Nat.mod_eq_of_lt (by omega)]
    omega
  have hr0 : ϱ₀ < r := lt_of_le_of_lt (Nat.le_ceil ϱ₀)
    (by exact_mod_cast Nat.lt_of_lt_of_le (Nat.lt_succ_self _) hr)
  have hsepS : ∀ x ∉ S, ∀ y ∈ Ω 1, ϱ₀ < ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
      (Pi.single μ 1 : ι → ZMod (towerSize L N 1)))).dist x y : ℝ) := fun x hx y hy ↦ by
    have hy0 : blockCorner L 1 y = 0 := by simpa [Ω] using hy
    have h := lt_torusDist_of_not_forall_val_add_lt hL0 hn
      (fun h ↦ hx (mem_filter.2 ⟨mem_univ _, h⟩)) hy0
    rw [torusDist_eq_dist] at h
    exact hr0.trans h
  have hP1 : ∀ p ∈ P, plaquetteHolonomy (Pi.single · 1) W p = 1 := fun p hp ↦
    plaquetteHolonomy_eq_one_of_forall_mem_pathLinks p fun l hl ↦
      hyperplaneField_eq_one_of_mem x₀ μ₀ hS l ((mem_filter.1 hp).2 l hl)
  have hplaq : ∃ p, plaquetteHolonomy (Pi.single · 1) W p = -1 := by
    rcases lt_or_gt_of_ne hν₀ with h | h
    · exact ⟨⟨x₀, ν₀, μ₀, h⟩, plaquetteHolonomy_hyperplaneField_eq_neg_one h1n x₀ μ₀ _
        (by rw [pathLinks_squareWord]; simp)⟩
    · exact ⟨⟨x₀, μ₀, ν₀, h⟩, plaquetteHolonomy_hyperplaneField_eq_neg_one h1n x₀ μ₀ _
        (by rw [pathLinks_squareWord]; simp)⟩
  have hSne : S ≠ univ := fun h ↦ hS (x₀ + Pi.single μ₀ 1) (by rw [h]; exact mem_univ _)
    (by simp)
  exact ⟨hSne, hplaq, hP1, H N 1 hN hN2 hNν 1 Ω (univ : Finset ι).toList le_rfl hgeom
    (by change 4 * L ^ 1 ≤ L * N; nlinarith) (nodup_toList _)
    (fun μ ↦ mem_toList.2 (mem_univ μ)) ϱ₀ le_rfl (fun j hj hj1 ↦ absurd hj1 (by omega))
    contourFamily isContourChoice_contourFamily W S hΩS hsepS
    (fun p hp ↦ by
      rw [hP1 p hp, OneMemClass.coe_one, sub_self, norm_zero]
      exact div_nonneg hε₁.le (sq_nonneg _)) Q hQ⟩

end Domain

end LatticeGauge.Multiscale

/-- info:
'LatticeGauge.Multiscale.targetSplit_constants_le_of_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.targetSplit_constants_le_of_le

/-- info:
'LatticeGauge.Multiscale.isUnit_submatrix_of_mul_sum_div_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.isUnit_submatrix_of_mul_sum_div_le

/-- info:
'LatticeGauge.Multiscale.exists_secondDiff_inv_torusHessianMatrixOn_add_le_of_mem'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.exists_secondDiff_inv_torusHessianMatrixOn_add_le_of_mem

/-- info:
'LatticeGauge.Multiscale.two_mul_mul_le_div_two_mul_sub_one_of_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.two_mul_mul_le_div_two_mul_sub_one_of_le

/-- info:
'LatticeGauge.Multiscale.isUnit_and_secondDiff_inv_submatrix_le_of_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.isUnit_and_secondDiff_inv_submatrix_le_of_le

/-- info:
'LatticeGauge.Multiscale.exists_secondDiff_inv_torusHessianMatrixOn_add_le_hyperplane'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.exists_secondDiff_inv_torusHessianMatrixOn_add_le_hyperplane
