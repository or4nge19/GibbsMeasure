/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.LinearAlgebra.Matrix.GaugeCoerciveOn
public import GibbsMeasure.Model.LatticeGauge.MultiscaleCellAverageDefect
public import GibbsMeasure.Model.LatticeGauge.MultiscalePatchSlice

/-!
# Coercivity of the gauge-fixed form with the Landau projection of a second averaging

NO PRINTED COUNTERPART: an internal step toward the coercivity of the operator `Δ_a(U)` of
T. Bałaban, CMP 99 (1985), 389, (3.26), p. 395, with the print's averages `Q'_j(U)` of
(3.18)–(3.19), p. 393 (Theorem 3.11, p. 416, states the positivity without a bound). AGAINST THE
PRINT'S SETTING, FIRST: the print's operator is on `Ω₀` with Dirichlet conditions on its
complement, here the first domain is the whole torus; the line sums are the covariant model of
(3.16), p. 393 (`levelLineSumMatrix`), not the print's `Q_j(U)`; the background hypothesis is the
plaquettes only, `‖U(∂p) - 1‖ ≤ κ₀ ℓ(p)⁻²`, weaker than (3.35); one geometry, every analytic
input of the averaging a hypothesis.

The averaging `M` of the gauge functions is any averaging of the cells within `δ ∑_{cell} ‖v‖`
of a unitary rotation of the covariant cell sum on every cell (the print's `Q'_j(U)` is one:
`exists_norm_gaugeAverageKernel_mulVec_sub_layerCellSumMatrix_mulVec_le`), with the scale bounds
of its Green function `G'_M` and the weighted bound of `(M' G'_M² M'*)⁻¹` as hypotheses. With the
Landau projection `R_M` of `M` (`multiscaleLandauProjection`, onto `Δ_U N(M')`, (3.21)):

  `∑_b ℓ_b⁻² ‖A_b‖² ≤ K (‖C(U) A‖² + ‖R_M D_U* A‖² + lineAverageEnergy U a A)`

(`sum_mul_norm_sq_le_gaugeFixed_of_near_layerCellSum`), from
`Matrix.sum_mul_norm_sq_le_gaugeFixed_of_defect` on `N(M')`: the slice on `N(M')` is the covariant
slice (`exists_sum_euclideanField_eq_zero_and_sum_div_norm_sub_torusDiffMatrix_sq_le_of_plaquette`)
moved by the right inverse of `M'` (`Matrix.exists_mem_sum_mul_norm_sub_mulVec_sq_le_weak_of_shift`,
`exists_sub_mem_ker_averageOn_and_sum_norm_torusDiffMatrix_sq_le`) and absorbed
(`Matrix.exists_mem_sum_mul_norm_sub_mulVec_sq_le_of_weak`); the line sums see `N(M')` with the
defect `sum_levelBondWeight_mul_norm_levelLineSumMatrix_mulVec_sq_le_of_mem_ker_averageOn`.
-/

@[expose] public section

open Finset Matrix

namespace LatticeGauge.Multiscale

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {n : ℕ} [NeZero n] {κ : Type*} [Fintype κ]
  [DecidableEq κ] {L k : ℕ} {Ω : ℕ → Finset (ι → ZMod n)}

/-- The colour space. -/
local notation "𝔼" => EuclideanSpace ℂ κ

/-- The nearest-neighbour graph of the discrete torus `(ℤ/n)^ι`. -/
local notation "𝕋" => SimpleGraph.addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n))

/-- `sum_mul_norm_sq_le_gaugeFixed_of_near_layerCellSum` from the plaquettes within `rP ℓ(y)` of a
site `y` of positive layer, `rP ≥ 4 d L + 3`, for an averaging `M` whose gauge directions vanish
on the sites of layer `0` (the print's `Q'(U)` reads a site of layer `0` itself). -/
theorem sum_mul_norm_sq_le_gaugeFixed_of_near_layerCellSum_of_near [Nonempty ι]
    (hgeom : IsMultiscaleGeometry L k Ω) (hL2 : 2 ≤ L) (h4 : 4 * L ^ k ≤ n) {o : List ι}
    (ho : o.Nodup) (ho' : ∀ μ, μ ∈ o) {ϱ : ℝ}
    (hsep : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1),
      ϱ * (L : ℝ) ^ j < ((𝕋 : SimpleGraph (ι → ZMod n)).dist x y : ℝ))
    (hϱ : sliceSeparation (Fintype.card ι) L ≤ ϱ)
    (hϱ' : 2 * ((Fintype.card ι : ℝ) + 3) * L ≤ ϱ)
    {U : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼)} {κ₀ : ℝ} (hκ₀ : 0 ≤ κ₀)
    {rP : ℝ} (hrP : 4 * (Fintype.card ι : ℝ) * L + 3 ≤ rP)
    (hU : ∀ p : LatticePlaquette (ι → ZMod n) ι,
      (∃ y, 0 < layer k Ω y ∧ torusDist p.site y ≤ rP * layerScale L k Ω y) →
      ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary (𝔼 →L[ℂ] 𝔼)) : 𝔼 →L[ℂ] 𝔼) - 1‖ ≤
        κ₀ / layerScale L k Ω p.site ^ 2)
    (hsmall : 2 * (Fintype.card ι : ℝ) ^ 4 * (L : ℝ) ^ 4 * κ₀ ^ 2 ≤ 1 / 2)
    (habs : (32 * Fintype.card ι * (72 * 3 ^ Fintype.card ι *
          layerGlueConst (Fintype.card ι) L 4 (2 * 3 ^ Fintype.card ι) *
          (4 + 32 * (L : ℝ) ^ 2 * (1 + 6 * (Fintype.card ι : ℝ) ^ 2 * 36 ^ Fintype.card ι)) *
          (L : ℝ) ^ 2 * patchConst (Fintype.card ι) L) *
        ((Fintype.card ι : ℝ) ^ 2 * (L : ℝ) ^ 8 +
          24 * Fintype.card ι * ((Fintype.card ι + 1) ^ 2 * (L : ℝ) ^ 2) ^ 2) +
      12 * 3 ^ Fintype.card ι * layerGlueConst (Fintype.card ι) L 4 (2 * 3 ^ Fintype.card ι) *
        ((4 + 32 * (L : ℝ) ^ 2 * (1 + 6 * (Fintype.card ι : ℝ) ^ 2 * 36 ^ Fintype.card ι)) *
            (L : ℝ) ^ 2 * patchConst (Fintype.card ι) L *
            (256 * (Fintype.card ι : ℝ) ^ 3 * (L : ℝ) ^ 4 +
              192 * (Fintype.card ι : ℝ) ^ 2 * (Fintype.card ι + 1) ^ 2 * (L : ℝ) ^ 4) +
          256 * (Fintype.card ι : ℝ) ^ 4 * (L : ℝ) ^ 6 *
            (1 + 6 * (Fintype.card ι : ℝ) ^ 2 * 36 ^ Fintype.card ι))) * κ₀ ^ 2 ≤ 1 / 2)
    {a : ℝ} (ha : 0 < a)
    -- the covariant cell sum at the coupling `1`
    {CGc CKc : ℝ} (hCGc : 0 ≤ CGc) (hCKc : 0 ≤ CKc)
    (hBc : IsUnit (multiscaleOperatorOn univ L k Ω U (layerCellSumMatrix o L k Ω U) 1))
    (hKuc : IsUnit (cornerGreenSq univ L k Ω U (layerCellSumMatrix o L k Ω U) 1))
    (hG2c : ∀ f : {x : (ι → ZMod n) × κ // x.1 ∈ (univ : Finset (ι → ZMod n))} → ℂ,
      ∑ b, ‖((torusDiffMatrix U).submatrix id Subtype.val *ᵥ
          ((multiscaleOperatorOn univ L k Ω U (layerCellSumMatrix o L k Ω U) 1)⁻¹ *ᵥ f)) b‖ ^ 2 /
            layerScale L k Ω b.1.1 ^ 2 ≤ CGc * ∑ x, ‖f x‖ ^ 2)
    (hG1c : ∀ f : {x : (ι → ZMod n) × κ // x.1 ∈ (univ : Finset (ι → ZMod n))} → ℂ,
      ∑ x, ‖((multiscaleOperatorOn univ L k Ω U (layerCellSumMatrix o L k Ω U) 1)⁻¹ *ᵥ f) x‖ ^ 2 /
          layerScale L k Ω x.1.1 ^ 4 ≤ CGc * ∑ x, ‖f x‖ ^ 2)
    (hG3c : ∀ h : ((ι → ZMod n) × ι) × κ → ℂ,
      ∑ x, ‖((multiscaleOperatorOn univ L k Ω U (layerCellSumMatrix o L k Ω U) 1)⁻¹ *ᵥ
          (((torusDiffMatrix U).submatrix id Subtype.val)ᴴ *ᵥ h)) x‖ ^ 2 /
            layerScale L k Ω x.1.1 ^ 4 ≤ CGc * ∑ b, ‖h b‖ ^ 2 / layerScale L k Ω b.1.1 ^ 2)
    (hG5c : ∀ f : {x : (ι → ZMod n) × κ // x.1 ∈ (univ : Finset (ι → ZMod n))} → ℂ,
      ∑ x, ‖((multiscaleOperatorOn univ L k Ω U (layerCellSumMatrix o L k Ω U) 1)⁻¹ *ᵥ f) x‖ ^ 2 ≤
        CGc * ∑ x, layerScale L k Ω x.1.1 ^ 4 * ‖f x‖ ^ 2)
    (hKc : ∀ f : CornerIndex L k Ω univ κ → ℂ,
      ∑ i, layerScale L k Ω i.1.1 ^ (Fintype.card ι + 4) *
          ‖((cornerGreenSq univ L k Ω U (layerCellSumMatrix o L k Ω U) 1)⁻¹ *ᵥ f) i‖ ^ 2 ≤
        CKc * ∑ i, ‖f i‖ ^ 2 / layerScale L k Ω i.1.1 ^ (Fintype.card ι + 4))
    -- the averaging `M` at the coupling `1`
    {M : Matrix ((ι → ZMod n) × κ) ((ι → ZMod n) × κ) ℂ}
    (hMsupp : ∀ b y, M b y ≠ 0 → layerCorner L k Ω y.1 = b.1) (hMent : ∀ b y, ‖M b y‖ ≤ 1)
    {CGM CKM : ℝ} (hCGM : 0 ≤ CGM) (hCKM : 0 ≤ CKM)
    (hBM : IsUnit (multiscaleOperatorOn univ L k Ω U M 1))
    (hKuM : IsUnit (cornerGreenSq univ L k Ω U M 1))
    (hG2M : ∀ f : {x : (ι → ZMod n) × κ // x.1 ∈ (univ : Finset (ι → ZMod n))} → ℂ,
      ∑ b, ‖((torusDiffMatrix U).submatrix id Subtype.val *ᵥ
          ((multiscaleOperatorOn univ L k Ω U M 1)⁻¹ *ᵥ f)) b‖ ^ 2 /
            layerScale L k Ω b.1.1 ^ 2 ≤ CGM * ∑ x, ‖f x‖ ^ 2)
    (hG1M : ∀ f : {x : (ι → ZMod n) × κ // x.1 ∈ (univ : Finset (ι → ZMod n))} → ℂ,
      ∑ x, ‖((multiscaleOperatorOn univ L k Ω U M 1)⁻¹ *ᵥ f) x‖ ^ 2 /
          layerScale L k Ω x.1.1 ^ 4 ≤ CGM * ∑ x, ‖f x‖ ^ 2)
    (hG3M : ∀ h : ((ι → ZMod n) × ι) × κ → ℂ,
      ∑ x, ‖((multiscaleOperatorOn univ L k Ω U M 1)⁻¹ *ᵥ
          (((torusDiffMatrix U).submatrix id Subtype.val)ᴴ *ᵥ h)) x‖ ^ 2 /
            layerScale L k Ω x.1.1 ^ 4 ≤ CGM * ∑ b, ‖h b‖ ^ 2 / layerScale L k Ω b.1.1 ^ 2)
    (hG4M : ∀ h : ((ι → ZMod n) × ι) × κ → ℂ,
      ∑ b, ‖((torusDiffMatrix U).submatrix id Subtype.val *ᵥ
          ((multiscaleOperatorOn univ L k Ω U M 1)⁻¹ *ᵥ
            (((torusDiffMatrix U).submatrix id Subtype.val)ᴴ *ᵥ h))) b‖ ^ 2 /
              layerScale L k Ω b.1.1 ^ 2 ≤ CGM * ∑ b, ‖h b‖ ^ 2 / layerScale L k Ω b.1.1 ^ 2)
    (hG5M : ∀ f : {x : (ι → ZMod n) × κ // x.1 ∈ (univ : Finset (ι → ZMod n))} → ℂ,
      ∑ x, ‖((multiscaleOperatorOn univ L k Ω U M 1)⁻¹ *ᵥ f) x‖ ^ 2 ≤
        CGM * ∑ x, layerScale L k Ω x.1.1 ^ 4 * ‖f x‖ ^ 2)
    (hG6M : ∀ f : {x : (ι → ZMod n) × κ // x.1 ∈ (univ : Finset (ι → ZMod n))} → ℂ,
      ∑ b, layerScale L k Ω b.1.1 ^ 2 * ‖((torusDiffMatrix U).submatrix id Subtype.val *ᵥ
          ((multiscaleOperatorOn univ L k Ω U M 1)⁻¹ *ᵥ f)) b‖ ^ 2 ≤
        CGM * ∑ x, layerScale L k Ω x.1.1 ^ 4 * ‖f x‖ ^ 2)
    (hKM : ∀ f : CornerIndex L k Ω univ κ → ℂ,
      ∑ i, layerScale L k Ω i.1.1 ^ (Fintype.card ι + 4) *
          ‖((cornerGreenSq univ L k Ω U M 1)⁻¹ *ᵥ f) i‖ ^ 2 ≤
        CKM * ∑ i, ‖f i‖ ^ 2 / layerScale L k Ω i.1.1 ^ (Fintype.card ι + 4))
    {δ : ℝ}
    (hMQ : ∀ c, layerCorner L k Ω c = c → ∃ W : unitary (𝔼 →L[ℂ] 𝔼),
      ∀ v : (ι → ZMod n) × κ → ℂ,
        ‖euclideanField (M *ᵥ v) c -
            (W : 𝔼 →L[ℂ] 𝔼) (euclideanField (layerCellSumMatrix o L k Ω U *ᵥ v) c)‖ ≤
          δ * ∑ x ∈ univ.filter (fun x ↦ layerCorner L k Ω x = c), ‖euclideanField v x‖)
    (hM0 : ∀ μ : {x : (ι → ZMod n) × κ // x.1 ∈ (univ : Finset (ι → ZMod n))} → ℂ,
      averageOn univ L k Ω M *ᵥ μ = 0 → ∀ x, layer k Ω x.1.1 = 0 → μ x = 0) :
    let cP := 4 * (72 * 3 ^ Fintype.card ι *
      layerGlueConst (Fintype.card ι) L 4 (2 * 3 ^ Fintype.card ι) *
      (4 + 32 * (L : ℝ) ^ 2 * (1 + 6 * (Fintype.card ι : ℝ) ^ 2 * 36 ^ Fintype.card ι)) *
      (L : ℝ) ^ 2 * patchConst (Fintype.card ι) L) * max 1 a⁻¹
    let e := (Fintype.card ι : ℝ) ^ 2 * (L : ℝ) ^ 8 * κ₀ ^ 2
    let e'c := 24 * Fintype.card ι * a * ((Fintype.card ι + 1) ^ 2 * L ^ 2 * κ₀) ^ 2
    let η₁ := CGM ^ 2 * (Fintype.card κ : ℝ) ^ 2 * CKM * δ ^ 2
    let η₂ := CGc ^ 2 * (Fintype.card κ : ℝ) ^ 2 * CKc * δ ^ 2
    let K₂ := 4 * (2 + 4 * η₁ * CGc) * cP
    let δ₂ := 2 * (2 + 4 * η₁ * CGc) * (4 * cP * (e + e'c) * CGc) + 4 * η₁ * CGc
    let e'M := 4 * e'c * (1 + η₂) + 2 * (24 * Fintype.card ι * a) * η₂
    let c₁ := 2 * CGM + 2 * CGM ^ 3 * (Fintype.card κ : ℝ) ^ 4 * CKM
    4 * cP * (e + e'c) * CGc ≤ 1 / 2 →
    8 * K₂ * CGM * (e + e'M) + δ₂ ≤ 1 / 2 →
    3 * (4 * K₂) * (e + e'M) * c₁ ≤ 1 / 2 →
    ∀ A : ((ι → ZMod n) × ι) × κ → ℂ,
      ∑ b, (layerScale L k Ω b.1.1 ^ 2)⁻¹ * ‖A b‖ ^ 2 ≤
        (18 * (1 + c₁) * (4 * K₂) * (1 + (e + e'M) * CGM) + 3 * CGM) *
          (∑ p, ‖(covariantCurlMatrix (Pi.single · 1) U *ᵥ A) p‖ ^ 2 +
            ∑ x, ‖(multiscaleLandauProjection univ L k Ω U M 1 *ᵥ
              (((torusDiffMatrix U).submatrix id Subtype.val)ᴴ *ᵥ A)) x‖ ^ 2 +
            lineAverageEnergy univ o L k Ω U a A) := by
  intro cP e e'c η₁ η₂ K₂ δ₂ e'M c₁ hs1 hs2 hs3 A
  have hL1 : 1 ≤ L := hgeom.one_le
  have hLr : (2 : ℝ) ≤ L := by exact_mod_cast hL2
  have hd0r : (0 : ℝ) ≤ Fintype.card ι := Nat.cast_nonneg _
  have hdL : (Fintype.card ι : ℝ) * 2 ≤ Fintype.card ι * L := mul_le_mul_of_nonneg_left hLr hd0r
  have hrd3 : (Fintype.card ι : ℝ) + 3 ≤ 4 * (Fintype.card ι : ℝ) * L + 3 := by
    linarith only [hdL, hd0r]
  have hr2 : (2 : ℝ) ≤ 4 * (Fintype.card ι : ℝ) * L + 3 := by linarith only [hdL, hd0r]
  have hϱ1 : 1 ≤ ϱ := by
    have := le_sliceSeparation (Fintype.card ι) L
    have hd0 : (0 : ℝ) ≤ Fintype.card ι := Nat.cast_nonneg _
    linarith
  have hadj : ∀ x μ, layer k Ω (x + Pi.single μ 1) ≤ layer k Ω x + 1 := fun x μ ↦
    layer_add_single_le hgeom hsep hϱ1 x μ
  have hS : ∀ x ∈ (univ : Finset (ι → ZMod n)), layerCorner L k Ω x ∈ univ :=
    fun x _ ↦ mem_univ _
  -- the constants
  have hcP : 0 ≤ cP := by
    have h1 := layerGlueConst_nonneg (Fintype.card ι) L 4 (2 * 3 ^ Fintype.card ι)
    have h2 := patchConst_nonneg (Fintype.card ι) L
    have h3 : (0 : ℝ) ≤ max 1 a⁻¹ := le_max_of_le_left zero_le_one
    change 0 ≤ 4 * (72 * 3 ^ Fintype.card ι *
      layerGlueConst (Fintype.card ι) L 4 (2 * 3 ^ Fintype.card ι) *
      (4 + 32 * (L : ℝ) ^ 2 * (1 + 6 * (Fintype.card ι : ℝ) ^ 2 * 36 ^ Fintype.card ι)) *
      (L : ℝ) ^ 2 * patchConst (Fintype.card ι) L) * max 1 a⁻¹
    positivity
  have he : 0 ≤ e := by
    change 0 ≤ (Fintype.card ι : ℝ) ^ 2 * (L : ℝ) ^ 8 * κ₀ ^ 2
    positivity
  have he'c : 0 ≤ e'c := by
    change 0 ≤ 24 * Fintype.card ι * a * ((Fintype.card ι + 1) ^ 2 * L ^ 2 * κ₀) ^ 2
    positivity
  have hη₁ : 0 ≤ η₁ := by
    change 0 ≤ CGM ^ 2 * (Fintype.card κ : ℝ) ^ 2 * CKM * δ ^ 2
    positivity
  have hη₂ : 0 ≤ η₂ := by
    change 0 ≤ CGc ^ 2 * (Fintype.card κ : ℝ) ^ 2 * CKc * δ ^ 2
    positivity
  have hK₂ : 0 ≤ K₂ := by
    change 0 ≤ 4 * (2 + 4 * η₁ * CGc) * cP
    positivity
  have hδ₂ : 0 ≤ δ₂ := by
    change 0 ≤ 2 * (2 + 4 * η₁ * CGc) * (4 * cP * (e + e'c) * CGc) + 4 * η₁ * CGc
    positivity
  have he'M : 0 ≤ e'M := by
    change 0 ≤ 4 * e'c * (1 + η₂) + 2 * (24 * Fintype.card ι * a) * η₂
    positivity
  have hc₁ : 0 ≤ c₁ := by
    change 0 ≤ 2 * CGM + 2 * CGM ^ 3 * (Fintype.card κ : ℝ) ^ 4 * CKM
    positivity
  -- the sums on the fields of `univ` are the sums on the fields
  have hΛ : ∀ μ : {x : (ι → ZMod n) × κ // x.1 ∈ (univ : Finset (ι → ZMod n))} → ℂ,
      ∑ x, (layerScale L k Ω x.1.1 ^ 4)⁻¹ * ‖μ x‖ ^ 2 =
        ∑ x : (ι → ZMod n) × κ, (layerScale L k Ω x.1 ^ 4)⁻¹ * ‖μ ⟨x, mem_univ x.1⟩‖ ^ 2 :=
    fun μ ↦ Fintype.sum_equiv (Equiv.subtypeUnivEquiv fun x : (ι → ZMod n) × κ ↦ mem_univ x.1)
      _ _ fun _ ↦ rfl
  -- the kernel of `M'`
  obtain ⟨NM, hNM⟩ : ∃ N : Submodule ℂ
      ({x : (ι → ZMod n) × κ // x.1 ∈ (univ : Finset (ι → ZMod n))} → ℂ),
      ∀ l, l ∈ N ↔ averageOn univ L k Ω M *ᵥ l = 0 :=
    ⟨LinearMap.ker (Matrix.mulVecLin (averageOn univ L k Ω M)),
      fun l ↦ by rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]⟩
  -- the curvature of every gauge direction
  have hCX : ∀ μ : {x : (ι → ZMod n) × κ // x.1 ∈ (univ : Finset (ι → ZMod n))} → ℂ,
      (∀ y, layer k Ω y = 0 → euclideanField (fun x ↦ μ ⟨x, mem_univ x.1⟩) y = 0) →
      ∑ p, ‖(covariantCurlMatrix (Pi.single · 1) U *ᵥ
          ((torusDiffMatrix U).submatrix id Subtype.val *ᵥ μ)) p‖ ^ 2 ≤
        e * ∑ x, (layerScale L k Ω x.1.1 ^ 4)⁻¹ * ‖μ x‖ ^ 2 := by
    intro μ hμ0
    have h := sum_norm_covariantCurlMatrix_mulVec_torusDiffMatrix_mulVec_sq_le_of_near hL1 hadj
      hκ₀ (le_trans hr2 hrP) hU (fun x ↦ μ ⟨x, mem_univ x.1⟩) hμ0
    rw [submatrix_mulVec_univ]
    exact h.trans (le_of_eq (congrArg (fun s ↦ e * s) (hΛ μ).symm))
  -- the Poincaré inequalities on the two kernels
  have hpoinc : ∀ (Q₀ : Matrix ((ι → ZMod n) × κ) ((ι → ZMod n) × κ) ℂ) (CG : ℝ),
      (∀ b y, Q₀ b y ≠ 0 → layerCorner L k Ω y.1 = b.1) →
      IsUnit (multiscaleOperatorOn univ L k Ω U Q₀ 1) →
      (∀ h : ((ι → ZMod n) × ι) × κ → ℂ,
        ∑ x, ‖((multiscaleOperatorOn univ L k Ω U Q₀ 1)⁻¹ *ᵥ
            (((torusDiffMatrix U).submatrix id Subtype.val)ᴴ *ᵥ h)) x‖ ^ 2 /
              layerScale L k Ω x.1.1 ^ 4 ≤ CG * ∑ b, ‖h b‖ ^ 2 / layerScale L k Ω b.1.1 ^ 2) →
      ∀ μ, averageOn univ L k Ω Q₀ *ᵥ μ = 0 →
        ∑ x, (layerScale L k Ω x.1.1 ^ 4)⁻¹ * ‖μ x‖ ^ 2 ≤
          CG * ∑ b, (layerScale L k Ω b.1.1 ^ 2)⁻¹ *
            ‖((torusDiffMatrix U).submatrix id Subtype.val *ᵥ μ) b‖ ^ 2 := by
    intro Q₀ CG hsupp hB hG3 μ hμ
    have heq := eq_inv_multiscaleOperatorOn_mulVec hgeom hsupp univ hS hB hμ rfl
    have h := hG3 ((torusDiffMatrix U).submatrix id Subtype.val *ᵥ μ)
    rw [← heq] at h
    simp only [inv_mul_eq_div]
    exact h
  -- the weak slice on `N(M')`, from the covariant slice
  have hweak : ∀ A' : ((ι → ZMod n) × ι) × κ → ℂ, ∃ μ ∈ NM,
      ∑ b, (layerScale L k Ω b.1.1 ^ 2)⁻¹ *
          ‖(A' - (torusDiffMatrix U).submatrix id Subtype.val *ᵥ μ) b‖ ^ 2 ≤
        K₂ * (∑ p, ‖(covariantCurlMatrix (Pi.single · 1) U *ᵥ A') p‖ ^ 2 +
          ∑ b, levelBondWeight (Fintype.card ι) L b.1.1.1.1 a *
            ‖(levelLineSumMatrix univ o L k Ω U *ᵥ A') b‖ ^ 2) +
        δ₂ * ∑ b, (layerScale L k Ω b.1.1 ^ 2)⁻¹ * ‖A' b‖ ^ 2 := by
    intro A'
    exact Matrix.exists_mem_sum_mul_norm_sub_mulVec_sq_le_weak_of_shift
      ((torusDiffMatrix U).submatrix id Subtype.val) (covariantCurlMatrix (Pi.single · 1) U)
      (levelLineSumMatrix univ o L k Ω U)
      (fun b ↦ levelBondWeight (Fintype.card ι) L b.1.1.1.1 a)
      (fun b ↦ by unfold levelBondWeight; positivity)
      (fun b ↦ (layerScale L k Ω b.1.1 ^ 2)⁻¹) (fun b ↦ by positivity)
      (fun x ↦ (layerScale L k Ω x.1.1 ^ 4)⁻¹) (NM : Set _)
      {l | averageOn univ L k Ω (layerCellSumMatrix o L k Ω U) *ᵥ l = 0}
      (cP := cP) (cN := CGc) (e := e) (e' := e'c) (η := η₁) hcP hCGc he he'c hη₁
      (fun A'' ↦ by
        obtain ⟨w, hw, hbd⟩ :=
          exists_sum_euclideanField_eq_zero_and_sum_div_norm_sub_torusDiffMatrix_sq_le_of_near
            hgeom hL2 h4 ho ho' hsep hϱ hϱ' hκ₀ hrP hU hsmall habs ha A''
        refine ⟨fun x ↦ w x.1, (averageOn_univ_layerCellSumMatrix_mulVec_eq_zero_iff o U _).2 hw,
          ?_⟩
        rw [submatrix_mulVec_univ, sum_mul_norm_levelLineSumMatrix_mulVec_sq]
        exact hbd)
      (fun μ hμ ↦ hpoinc (layerCellSumMatrix o L k Ω U) CGc
        (fun b y h ↦ layerCellSumMatrix_apply_ne_zero h) hBc hG3c μ hμ)
      (fun μ hμ ↦ hCX μ fun y hy ↦ euclideanField_eq_zero_of_layer_eq_zero hgeom
        ((averageOn_univ_layerCellSumMatrix_mulVec_eq_zero_iff o U μ).1 hμ) hy)
      (fun μ hμ ↦ by
        have h :=
          sum_levelBondWeight_mul_norm_levelLineSumMatrix_mulVec_torusDiffMatrix_sq_le_of_near hgeom
            hL2 ho ho' hsep hϱ' hκ₀ (le_trans hrd3 hrP) hU ha.le
          ((averageOn_univ_layerCellSumMatrix_mulVec_eq_zero_iff o U μ).1 hμ)
        rw [submatrix_mulVec_univ]
        exact h.trans (le_of_eq (congrArg (fun s ↦ e'c * s) (hΛ μ).symm)))
      (fun μ hμ ↦ by
        obtain ⟨w, hw, hgrad, -⟩ := exists_sub_mem_ker_averageOn_and_sum_norm_torusDiffMatrix_sq_le
          hgeom hMsupp hMent hCGM hCKM hKuM hG2M hG1M hG5M hKM hMQ μ hμ
        exact ⟨w, (hNM _).2 hw, hgrad⟩)
      hs1 A'
  -- the line sums of the gauge directions of `N(M')`
  have hQXM : ∀ μ ∈ NM, ∑ b, levelBondWeight (Fintype.card ι) L b.1.1.1.1 a *
      ‖(levelLineSumMatrix univ o L k Ω U *ᵥ
        ((torusDiffMatrix U).submatrix id Subtype.val *ᵥ μ)) b‖ ^ 2 ≤
      e'M * ∑ x, (layerScale L k Ω x.1.1 ^ 4)⁻¹ * ‖μ x‖ ^ 2 := fun μ hμ ↦
    sum_levelBondWeight_mul_norm_levelLineSumMatrix_mulVec_sq_le_of_mem_ker_averageOn_of_near hgeom
      hL2 ho ho' hsep hϱ' hκ₀ (le_trans hrd3 hrP) hU ha.le hCGc hCKc hKuc hG2c hG1c hG5c hKc hMQ μ
      ((hNM μ).1 hμ)
  -- the gauge directions of `N(M')` vanish on the sites of layer `0`
  have hN0 : ∀ μ ∈ NM, ∀ y, layer k Ω y = 0 →
      euclideanField (fun x ↦ μ ⟨x, mem_univ x.1⟩) y = 0 := fun μ hμ y hy ↦ by
    ext i
    simpa [euclideanField] using hM0 μ ((hNM μ).1 hμ) ⟨(y, i), mem_univ _⟩ hy
  -- the slice on `N(M')`
  have hP : ∀ A' : ((ι → ZMod n) × ι) × κ → ℂ, ∃ μ ∈ NM,
      ∑ b, (layerScale L k Ω b.1.1 ^ 2)⁻¹ *
          ‖(A' - (torusDiffMatrix U).submatrix id Subtype.val *ᵥ μ) b‖ ^ 2 ≤
        4 * K₂ * (∑ p, ‖(covariantCurlMatrix (Pi.single · 1) U *ᵥ
            (A' - (torusDiffMatrix U).submatrix id Subtype.val *ᵥ μ)) p‖ ^ 2 +
          ∑ b, levelBondWeight (Fintype.card ι) L b.1.1.1.1 a *
            ‖(levelLineSumMatrix univ o L k Ω U *ᵥ
              (A' - (torusDiffMatrix U).submatrix id Subtype.val *ᵥ μ)) b‖ ^ 2) :=
    Matrix.exists_mem_sum_mul_norm_sub_mulVec_sq_le_of_weak
      ((torusDiffMatrix U).submatrix id Subtype.val) (covariantCurlMatrix (Pi.single · 1) U)
      (levelLineSumMatrix univ o L k Ω U)
      (fun b ↦ levelBondWeight (Fintype.card ι) L b.1.1.1.1 a)
      (fun b ↦ by unfold levelBondWeight; positivity)
      (fun b ↦ (layerScale L k Ω b.1.1 ^ 2)⁻¹) (fun b ↦ by positivity)
      (fun x ↦ (layerScale L k Ω x.1.1 ^ 4)⁻¹) NM (K := K₂) (δ := δ₂) (cN := CGM) (e := e)
      (e' := e'M) hK₂ hδ₂ hCGM he he'M hweak
      (fun μ hμ ↦ hpoinc M CGM hMsupp hBM hG3M μ ((hNM μ).1 hμ)) hQXM
      (fun μ hμ ↦ hCX μ (hN0 μ hμ)) hs2
  -- the gauge-fixed coercivity on `N(M')`
  have hRR := (isStarProjection_multiscaleLandauProjection univ hKuM).isIdempotentElem.eq
  refine (Matrix.sum_mul_norm_sq_le_gaugeFixed_of_defect_on
    ((torusDiffMatrix U).submatrix id
      (Subtype.val : {x : (ι → ZMod n) × κ // x.1 ∈ (univ : Finset (ι → ZMod n))} →
        (ι → ZMod n) × κ))
    (covariantCurlMatrix (Pi.single · 1) U)
    (levelLineSumMatrix univ o L k Ω U)
    (multiscaleLandauProjection univ L k Ω U M 1) hRR
    (fun b ↦ levelBondWeight (Fintype.card ι) L b.1.1.1.1 a)
    (fun b ↦ by simp only [levelBondWeight]; positivity)
    (fun v ↦ (layerScale L k Ω v.1.1 ^ 2)⁻¹) (fun v ↦ inv_nonneg.2 (by positivity))
    (fun x ↦ (layerScale L k Ω x.1.1 ^ 4)⁻¹) (NM : Set _)
    (c₁ := c₁) (c₂ := CGM) (c₃ := CGM) (c₄ := c₁) (cP := 4 * K₂) (e := e) (e' := e'M)
    hc₁ hCGM hCGM (by positivity) he he'M ?_ ?_ ?_ ?_ hQXM (fun μ hμ ↦ hCX μ (hN0 μ hμ)) hP hs3
    A).trans (le_of_eq ?_)
  · -- `R_M` fixes the Laplacians of `N(M')`
    intro μ hμ
    exact (multiscaleLandauProjection_mulVec_eq_self_iff hgeom hMsupp univ hS hBM hKuM _).2
      ⟨μ, (hNM μ).1 hμ, by rw [laplacianOn_eq_conjTranspose_mul, mulVec_mulVec]⟩
  · -- every `R_M f` is a Laplacian of `N(M')`
    intro f
    obtain ⟨l, hl, hΔ⟩ := (multiscaleLandauProjection_mulVec_eq_self_iff hgeom hMsupp univ hS hBM
      hKuM (multiscaleLandauProjection univ L k Ω U M 1 *ᵥ f)).1 (by rw [mulVec_mulVec, hRR])
    exact ⟨l, (hNM l).2 hl, by rw [mulVec_mulVec, ← laplacianOn_eq_conjTranspose_mul, hΔ]⟩
  · -- the solution operator on `R_M f`
    intro μ hμ f hf
    rw [eq_inv_multiscaleOperatorOn_mulVec hgeom hMsupp univ hS hBM ((hNM μ).1 hμ) hf]
    simp only [inv_mul_eq_div]
    exact ⟨hG2M _, hG1M _⟩
  · -- the solution operator on `R_M D_U* A'`
    intro μ hμ A' hA'
    rw [eq_inv_multiscaleOperatorOn_mulVec hgeom hMsupp univ hS hBM ((hNM μ).1 hμ) hA']
    simp only [inv_mul_eq_div]
    exact landauProjection_scale_bounds hgeom hMsupp hMent univ hCGM hCKM hG2M hG1M hG3M hG4M
      hG5M hG6M hKM A'
  · rw [sum_mul_norm_levelLineSumMatrix_mulVec_sq]

/-- **Coercivity of the gauge-fixed form with the Landau projection of an averaging close to the
covariant cell sum, on one geometry** (NO PRINTED COUNTERPART: an internal step toward
CMP 99 (1985), 389, (3.26), p. 395, with the averages (3.18)–(3.19), p. 393. AGAINST THE PRINT'S
SETTING, FIRST: the print's operator is on `Ω₀` with Dirichlet conditions, here the first domain is
the torus; the line sums are the covariant model of (3.16); the plaquettes only, weaker than
(3.35); every analytic input of `M` a hypothesis). Let `M` be an averaging of the cells within
`δ ∑_{cell c} ‖v‖` of a unitary rotation of the covariant cell sum on every cell, with
invertible `G'_M` and `K_M = M' G'_M² M'*`, the six scale bounds of `G'_M` with `C_GM` and the
weighted bound `C_KM` of `K_M⁻¹`; let the covariant cell sum have the scale bounds of its Green
function with `C_Gc` and the weighted bound `C_Kc`; let the hypotheses of the covariant slice hold.
Under the three smallness conditions displayed, with `R_M` the Landau projection of `M`,
`∑_b ℓ_b⁻² ‖A_b‖² ≤ (18 (1 + c₁) (4 K₂) (1 + (e + e'_M) C_GM) + 3 C_GM)
(‖C(U) A‖² + ‖R_M D_U* A‖² + lineAverageEnergy U a A)`. -/
theorem sum_mul_norm_sq_le_gaugeFixed_of_near_layerCellSum [Nonempty ι]
    (hgeom : IsMultiscaleGeometry L k Ω) (hL2 : 2 ≤ L) (h4 : 4 * L ^ k ≤ n) {o : List ι}
    (ho : o.Nodup) (ho' : ∀ μ, μ ∈ o) {ϱ : ℝ}
    (hsep : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1),
      ϱ * (L : ℝ) ^ j < ((𝕋 : SimpleGraph (ι → ZMod n)).dist x y : ℝ))
    (hϱ : sliceSeparation (Fintype.card ι) L ≤ ϱ)
    (hϱ' : 2 * ((Fintype.card ι : ℝ) + 3) * L ≤ ϱ)
    {U : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼)} {κ₀ : ℝ} (hκ₀ : 0 ≤ κ₀)
    (hU : ∀ p : LatticePlaquette (ι → ZMod n) ι,
      ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary (𝔼 →L[ℂ] 𝔼)) : 𝔼 →L[ℂ] 𝔼) - 1‖ ≤
        κ₀ / layerScale L k Ω p.site ^ 2)
    (hsmall : 2 * (Fintype.card ι : ℝ) ^ 4 * (L : ℝ) ^ 4 * κ₀ ^ 2 ≤ 1 / 2)
    (habs : (32 * Fintype.card ι * (72 * 3 ^ Fintype.card ι *
          layerGlueConst (Fintype.card ι) L 4 (2 * 3 ^ Fintype.card ι) *
          (4 + 32 * (L : ℝ) ^ 2 * (1 + 6 * (Fintype.card ι : ℝ) ^ 2 * 36 ^ Fintype.card ι)) *
          (L : ℝ) ^ 2 * patchConst (Fintype.card ι) L) *
        ((Fintype.card ι : ℝ) ^ 2 * (L : ℝ) ^ 8 +
          24 * Fintype.card ι * ((Fintype.card ι + 1) ^ 2 * (L : ℝ) ^ 2) ^ 2) +
      12 * 3 ^ Fintype.card ι * layerGlueConst (Fintype.card ι) L 4 (2 * 3 ^ Fintype.card ι) *
        ((4 + 32 * (L : ℝ) ^ 2 * (1 + 6 * (Fintype.card ι : ℝ) ^ 2 * 36 ^ Fintype.card ι)) *
            (L : ℝ) ^ 2 * patchConst (Fintype.card ι) L *
            (256 * (Fintype.card ι : ℝ) ^ 3 * (L : ℝ) ^ 4 +
              192 * (Fintype.card ι : ℝ) ^ 2 * (Fintype.card ι + 1) ^ 2 * (L : ℝ) ^ 4) +
          256 * (Fintype.card ι : ℝ) ^ 4 * (L : ℝ) ^ 6 *
            (1 + 6 * (Fintype.card ι : ℝ) ^ 2 * 36 ^ Fintype.card ι))) * κ₀ ^ 2 ≤ 1 / 2)
    {a : ℝ} (ha : 0 < a)
    -- the covariant cell sum at the coupling `1`
    {CGc CKc : ℝ} (hCGc : 0 ≤ CGc) (hCKc : 0 ≤ CKc)
    (hBc : IsUnit (multiscaleOperatorOn univ L k Ω U (layerCellSumMatrix o L k Ω U) 1))
    (hKuc : IsUnit (cornerGreenSq univ L k Ω U (layerCellSumMatrix o L k Ω U) 1))
    (hG2c : ∀ f : {x : (ι → ZMod n) × κ // x.1 ∈ (univ : Finset (ι → ZMod n))} → ℂ,
      ∑ b, ‖((torusDiffMatrix U).submatrix id Subtype.val *ᵥ
          ((multiscaleOperatorOn univ L k Ω U (layerCellSumMatrix o L k Ω U) 1)⁻¹ *ᵥ f)) b‖ ^ 2 /
            layerScale L k Ω b.1.1 ^ 2 ≤ CGc * ∑ x, ‖f x‖ ^ 2)
    (hG1c : ∀ f : {x : (ι → ZMod n) × κ // x.1 ∈ (univ : Finset (ι → ZMod n))} → ℂ,
      ∑ x, ‖((multiscaleOperatorOn univ L k Ω U (layerCellSumMatrix o L k Ω U) 1)⁻¹ *ᵥ f) x‖ ^ 2 /
          layerScale L k Ω x.1.1 ^ 4 ≤ CGc * ∑ x, ‖f x‖ ^ 2)
    (hG3c : ∀ h : ((ι → ZMod n) × ι) × κ → ℂ,
      ∑ x, ‖((multiscaleOperatorOn univ L k Ω U (layerCellSumMatrix o L k Ω U) 1)⁻¹ *ᵥ
          (((torusDiffMatrix U).submatrix id Subtype.val)ᴴ *ᵥ h)) x‖ ^ 2 /
            layerScale L k Ω x.1.1 ^ 4 ≤ CGc * ∑ b, ‖h b‖ ^ 2 / layerScale L k Ω b.1.1 ^ 2)
    (hG5c : ∀ f : {x : (ι → ZMod n) × κ // x.1 ∈ (univ : Finset (ι → ZMod n))} → ℂ,
      ∑ x, ‖((multiscaleOperatorOn univ L k Ω U (layerCellSumMatrix o L k Ω U) 1)⁻¹ *ᵥ f) x‖ ^ 2 ≤
        CGc * ∑ x, layerScale L k Ω x.1.1 ^ 4 * ‖f x‖ ^ 2)
    (hKc : ∀ f : CornerIndex L k Ω univ κ → ℂ,
      ∑ i, layerScale L k Ω i.1.1 ^ (Fintype.card ι + 4) *
          ‖((cornerGreenSq univ L k Ω U (layerCellSumMatrix o L k Ω U) 1)⁻¹ *ᵥ f) i‖ ^ 2 ≤
        CKc * ∑ i, ‖f i‖ ^ 2 / layerScale L k Ω i.1.1 ^ (Fintype.card ι + 4))
    -- the averaging `M` at the coupling `1`
    {M : Matrix ((ι → ZMod n) × κ) ((ι → ZMod n) × κ) ℂ}
    (hMsupp : ∀ b y, M b y ≠ 0 → layerCorner L k Ω y.1 = b.1) (hMent : ∀ b y, ‖M b y‖ ≤ 1)
    {CGM CKM : ℝ} (hCGM : 0 ≤ CGM) (hCKM : 0 ≤ CKM)
    (hBM : IsUnit (multiscaleOperatorOn univ L k Ω U M 1))
    (hKuM : IsUnit (cornerGreenSq univ L k Ω U M 1))
    (hG2M : ∀ f : {x : (ι → ZMod n) × κ // x.1 ∈ (univ : Finset (ι → ZMod n))} → ℂ,
      ∑ b, ‖((torusDiffMatrix U).submatrix id Subtype.val *ᵥ
          ((multiscaleOperatorOn univ L k Ω U M 1)⁻¹ *ᵥ f)) b‖ ^ 2 /
            layerScale L k Ω b.1.1 ^ 2 ≤ CGM * ∑ x, ‖f x‖ ^ 2)
    (hG1M : ∀ f : {x : (ι → ZMod n) × κ // x.1 ∈ (univ : Finset (ι → ZMod n))} → ℂ,
      ∑ x, ‖((multiscaleOperatorOn univ L k Ω U M 1)⁻¹ *ᵥ f) x‖ ^ 2 /
          layerScale L k Ω x.1.1 ^ 4 ≤ CGM * ∑ x, ‖f x‖ ^ 2)
    (hG3M : ∀ h : ((ι → ZMod n) × ι) × κ → ℂ,
      ∑ x, ‖((multiscaleOperatorOn univ L k Ω U M 1)⁻¹ *ᵥ
          (((torusDiffMatrix U).submatrix id Subtype.val)ᴴ *ᵥ h)) x‖ ^ 2 /
            layerScale L k Ω x.1.1 ^ 4 ≤ CGM * ∑ b, ‖h b‖ ^ 2 / layerScale L k Ω b.1.1 ^ 2)
    (hG4M : ∀ h : ((ι → ZMod n) × ι) × κ → ℂ,
      ∑ b, ‖((torusDiffMatrix U).submatrix id Subtype.val *ᵥ
          ((multiscaleOperatorOn univ L k Ω U M 1)⁻¹ *ᵥ
            (((torusDiffMatrix U).submatrix id Subtype.val)ᴴ *ᵥ h))) b‖ ^ 2 /
              layerScale L k Ω b.1.1 ^ 2 ≤ CGM * ∑ b, ‖h b‖ ^ 2 / layerScale L k Ω b.1.1 ^ 2)
    (hG5M : ∀ f : {x : (ι → ZMod n) × κ // x.1 ∈ (univ : Finset (ι → ZMod n))} → ℂ,
      ∑ x, ‖((multiscaleOperatorOn univ L k Ω U M 1)⁻¹ *ᵥ f) x‖ ^ 2 ≤
        CGM * ∑ x, layerScale L k Ω x.1.1 ^ 4 * ‖f x‖ ^ 2)
    (hG6M : ∀ f : {x : (ι → ZMod n) × κ // x.1 ∈ (univ : Finset (ι → ZMod n))} → ℂ,
      ∑ b, layerScale L k Ω b.1.1 ^ 2 * ‖((torusDiffMatrix U).submatrix id Subtype.val *ᵥ
          ((multiscaleOperatorOn univ L k Ω U M 1)⁻¹ *ᵥ f)) b‖ ^ 2 ≤
        CGM * ∑ x, layerScale L k Ω x.1.1 ^ 4 * ‖f x‖ ^ 2)
    (hKM : ∀ f : CornerIndex L k Ω univ κ → ℂ,
      ∑ i, layerScale L k Ω i.1.1 ^ (Fintype.card ι + 4) *
          ‖((cornerGreenSq univ L k Ω U M 1)⁻¹ *ᵥ f) i‖ ^ 2 ≤
        CKM * ∑ i, ‖f i‖ ^ 2 / layerScale L k Ω i.1.1 ^ (Fintype.card ι + 4))
    {δ : ℝ}
    (hMQ : ∀ c, layerCorner L k Ω c = c → ∃ W : unitary (𝔼 →L[ℂ] 𝔼),
      ∀ v : (ι → ZMod n) × κ → ℂ,
        ‖euclideanField (M *ᵥ v) c -
            (W : 𝔼 →L[ℂ] 𝔼) (euclideanField (layerCellSumMatrix o L k Ω U *ᵥ v) c)‖ ≤
          δ * ∑ x ∈ univ.filter (fun x ↦ layerCorner L k Ω x = c), ‖euclideanField v x‖) :
    let cP := 4 * (72 * 3 ^ Fintype.card ι *
      layerGlueConst (Fintype.card ι) L 4 (2 * 3 ^ Fintype.card ι) *
      (4 + 32 * (L : ℝ) ^ 2 * (1 + 6 * (Fintype.card ι : ℝ) ^ 2 * 36 ^ Fintype.card ι)) *
      (L : ℝ) ^ 2 * patchConst (Fintype.card ι) L) * max 1 a⁻¹
    let e := (Fintype.card ι : ℝ) ^ 2 * (L : ℝ) ^ 8 * κ₀ ^ 2
    let e'c := 24 * Fintype.card ι * a * ((Fintype.card ι + 1) ^ 2 * L ^ 2 * κ₀) ^ 2
    let η₁ := CGM ^ 2 * (Fintype.card κ : ℝ) ^ 2 * CKM * δ ^ 2
    let η₂ := CGc ^ 2 * (Fintype.card κ : ℝ) ^ 2 * CKc * δ ^ 2
    let K₂ := 4 * (2 + 4 * η₁ * CGc) * cP
    let δ₂ := 2 * (2 + 4 * η₁ * CGc) * (4 * cP * (e + e'c) * CGc) + 4 * η₁ * CGc
    let e'M := 4 * e'c * (1 + η₂) + 2 * (24 * Fintype.card ι * a) * η₂
    let c₁ := 2 * CGM + 2 * CGM ^ 3 * (Fintype.card κ : ℝ) ^ 4 * CKM
    4 * cP * (e + e'c) * CGc ≤ 1 / 2 →
    8 * K₂ * CGM * (e + e'M) + δ₂ ≤ 1 / 2 →
    3 * (4 * K₂) * (e + e'M) * c₁ ≤ 1 / 2 →
    ∀ A : ((ι → ZMod n) × ι) × κ → ℂ,
      ∑ b, (layerScale L k Ω b.1.1 ^ 2)⁻¹ * ‖A b‖ ^ 2 ≤
        (18 * (1 + c₁) * (4 * K₂) * (1 + (e + e'M) * CGM) + 3 * CGM) *
          (∑ p, ‖(covariantCurlMatrix (Pi.single · 1) U *ᵥ A) p‖ ^ 2 +
            ∑ x, ‖(multiscaleLandauProjection univ L k Ω U M 1 *ᵥ
              (((torusDiffMatrix U).submatrix id Subtype.val)ᴴ *ᵥ A)) x‖ ^ 2 +
            lineAverageEnergy univ o L k Ω U a A) := by
  intro cP e e'c η₁ η₂ K₂ δ₂ e'M c₁ hs1 hs2 hs3 A
  have hL1 : 1 ≤ L := hgeom.one_le
  have hϱ1 : 1 ≤ ϱ := by
    have := le_sliceSeparation (Fintype.card ι) L
    have hd0 : (0 : ℝ) ≤ Fintype.card ι := Nat.cast_nonneg _
    linarith
  have hadj : ∀ x μ, layer k Ω (x + Pi.single μ 1) ≤ layer k Ω x + 1 := fun x μ ↦
    layer_add_single_le hgeom hsep hϱ1 x μ
  have hS : ∀ x ∈ (univ : Finset (ι → ZMod n)), layerCorner L k Ω x ∈ univ :=
    fun x _ ↦ mem_univ _
  -- the constants
  have hcP : 0 ≤ cP := by
    have h1 := layerGlueConst_nonneg (Fintype.card ι) L 4 (2 * 3 ^ Fintype.card ι)
    have h2 := patchConst_nonneg (Fintype.card ι) L
    have h3 : (0 : ℝ) ≤ max 1 a⁻¹ := le_max_of_le_left zero_le_one
    change 0 ≤ 4 * (72 * 3 ^ Fintype.card ι *
      layerGlueConst (Fintype.card ι) L 4 (2 * 3 ^ Fintype.card ι) *
      (4 + 32 * (L : ℝ) ^ 2 * (1 + 6 * (Fintype.card ι : ℝ) ^ 2 * 36 ^ Fintype.card ι)) *
      (L : ℝ) ^ 2 * patchConst (Fintype.card ι) L) * max 1 a⁻¹
    positivity
  have he : 0 ≤ e := by
    change 0 ≤ (Fintype.card ι : ℝ) ^ 2 * (L : ℝ) ^ 8 * κ₀ ^ 2
    positivity
  have he'c : 0 ≤ e'c := by
    change 0 ≤ 24 * Fintype.card ι * a * ((Fintype.card ι + 1) ^ 2 * L ^ 2 * κ₀) ^ 2
    positivity
  have hη₁ : 0 ≤ η₁ := by
    change 0 ≤ CGM ^ 2 * (Fintype.card κ : ℝ) ^ 2 * CKM * δ ^ 2
    positivity
  have hη₂ : 0 ≤ η₂ := by
    change 0 ≤ CGc ^ 2 * (Fintype.card κ : ℝ) ^ 2 * CKc * δ ^ 2
    positivity
  have hK₂ : 0 ≤ K₂ := by
    change 0 ≤ 4 * (2 + 4 * η₁ * CGc) * cP
    positivity
  have hδ₂ : 0 ≤ δ₂ := by
    change 0 ≤ 2 * (2 + 4 * η₁ * CGc) * (4 * cP * (e + e'c) * CGc) + 4 * η₁ * CGc
    positivity
  have he'M : 0 ≤ e'M := by
    change 0 ≤ 4 * e'c * (1 + η₂) + 2 * (24 * Fintype.card ι * a) * η₂
    positivity
  have hc₁ : 0 ≤ c₁ := by
    change 0 ≤ 2 * CGM + 2 * CGM ^ 3 * (Fintype.card κ : ℝ) ^ 4 * CKM
    positivity
  -- the sums on the fields of `univ` are the sums on the fields
  have hΛ : ∀ μ : {x : (ι → ZMod n) × κ // x.1 ∈ (univ : Finset (ι → ZMod n))} → ℂ,
      ∑ x, (layerScale L k Ω x.1.1 ^ 4)⁻¹ * ‖μ x‖ ^ 2 =
        ∑ x : (ι → ZMod n) × κ, (layerScale L k Ω x.1 ^ 4)⁻¹ * ‖μ ⟨x, mem_univ x.1⟩‖ ^ 2 :=
    fun μ ↦ Fintype.sum_equiv (Equiv.subtypeUnivEquiv fun x : (ι → ZMod n) × κ ↦ mem_univ x.1)
      _ _ fun _ ↦ rfl
  -- the kernel of `M'`
  obtain ⟨NM, hNM⟩ : ∃ N : Submodule ℂ
      ({x : (ι → ZMod n) × κ // x.1 ∈ (univ : Finset (ι → ZMod n))} → ℂ),
      ∀ l, l ∈ N ↔ averageOn univ L k Ω M *ᵥ l = 0 :=
    ⟨LinearMap.ker (Matrix.mulVecLin (averageOn univ L k Ω M)),
      fun l ↦ by rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]⟩
  -- the curvature of every gauge direction
  have hCX : ∀ μ : {x : (ι → ZMod n) × κ // x.1 ∈ (univ : Finset (ι → ZMod n))} → ℂ,
      ∑ p, ‖(covariantCurlMatrix (Pi.single · 1) U *ᵥ
          ((torusDiffMatrix U).submatrix id Subtype.val *ᵥ μ)) p‖ ^ 2 ≤
        e * ∑ x, (layerScale L k Ω x.1.1 ^ 4)⁻¹ * ‖μ x‖ ^ 2 := by
    intro μ
    have h := sum_norm_covariantCurlMatrix_mulVec_torusDiffMatrix_mulVec_sq_le hL1 hadj hκ₀ hU
      (fun x ↦ μ ⟨x, mem_univ x.1⟩)
    rw [submatrix_mulVec_univ]
    exact h.trans (le_of_eq (congrArg (fun s ↦ e * s) (hΛ μ).symm))
  -- the Poincaré inequalities on the two kernels
  have hpoinc : ∀ (Q₀ : Matrix ((ι → ZMod n) × κ) ((ι → ZMod n) × κ) ℂ) (CG : ℝ),
      (∀ b y, Q₀ b y ≠ 0 → layerCorner L k Ω y.1 = b.1) →
      IsUnit (multiscaleOperatorOn univ L k Ω U Q₀ 1) →
      (∀ h : ((ι → ZMod n) × ι) × κ → ℂ,
        ∑ x, ‖((multiscaleOperatorOn univ L k Ω U Q₀ 1)⁻¹ *ᵥ
            (((torusDiffMatrix U).submatrix id Subtype.val)ᴴ *ᵥ h)) x‖ ^ 2 /
              layerScale L k Ω x.1.1 ^ 4 ≤ CG * ∑ b, ‖h b‖ ^ 2 / layerScale L k Ω b.1.1 ^ 2) →
      ∀ μ, averageOn univ L k Ω Q₀ *ᵥ μ = 0 →
        ∑ x, (layerScale L k Ω x.1.1 ^ 4)⁻¹ * ‖μ x‖ ^ 2 ≤
          CG * ∑ b, (layerScale L k Ω b.1.1 ^ 2)⁻¹ *
            ‖((torusDiffMatrix U).submatrix id Subtype.val *ᵥ μ) b‖ ^ 2 := by
    intro Q₀ CG hsupp hB hG3 μ hμ
    have heq := eq_inv_multiscaleOperatorOn_mulVec hgeom hsupp univ hS hB hμ rfl
    have h := hG3 ((torusDiffMatrix U).submatrix id Subtype.val *ᵥ μ)
    rw [← heq] at h
    simp only [inv_mul_eq_div]
    exact h
  -- the weak slice on `N(M')`, from the covariant slice
  have hweak : ∀ A' : ((ι → ZMod n) × ι) × κ → ℂ, ∃ μ ∈ NM,
      ∑ b, (layerScale L k Ω b.1.1 ^ 2)⁻¹ *
          ‖(A' - (torusDiffMatrix U).submatrix id Subtype.val *ᵥ μ) b‖ ^ 2 ≤
        K₂ * (∑ p, ‖(covariantCurlMatrix (Pi.single · 1) U *ᵥ A') p‖ ^ 2 +
          ∑ b, levelBondWeight (Fintype.card ι) L b.1.1.1.1 a *
            ‖(levelLineSumMatrix univ o L k Ω U *ᵥ A') b‖ ^ 2) +
        δ₂ * ∑ b, (layerScale L k Ω b.1.1 ^ 2)⁻¹ * ‖A' b‖ ^ 2 := by
    intro A'
    exact Matrix.exists_mem_sum_mul_norm_sub_mulVec_sq_le_weak_of_shift
      ((torusDiffMatrix U).submatrix id Subtype.val) (covariantCurlMatrix (Pi.single · 1) U)
      (levelLineSumMatrix univ o L k Ω U)
      (fun b ↦ levelBondWeight (Fintype.card ι) L b.1.1.1.1 a)
      (fun b ↦ by unfold levelBondWeight; positivity)
      (fun b ↦ (layerScale L k Ω b.1.1 ^ 2)⁻¹) (fun b ↦ by positivity)
      (fun x ↦ (layerScale L k Ω x.1.1 ^ 4)⁻¹) (NM : Set _)
      {l | averageOn univ L k Ω (layerCellSumMatrix o L k Ω U) *ᵥ l = 0}
      (cP := cP) (cN := CGc) (e := e) (e' := e'c) (η := η₁) hcP hCGc he he'c hη₁
      (fun A'' ↦ by
        obtain ⟨w, hw, hbd⟩ :=
          exists_sum_euclideanField_eq_zero_and_sum_div_norm_sub_torusDiffMatrix_sq_le_of_plaquette
            hgeom hL2 h4 ho ho' hsep hϱ hϱ' hκ₀ hU hsmall habs ha A''
        refine ⟨fun x ↦ w x.1, (averageOn_univ_layerCellSumMatrix_mulVec_eq_zero_iff o U _).2 hw,
          ?_⟩
        rw [submatrix_mulVec_univ, sum_mul_norm_levelLineSumMatrix_mulVec_sq]
        exact hbd)
      (fun μ hμ ↦ hpoinc (layerCellSumMatrix o L k Ω U) CGc
        (fun b y h ↦ layerCellSumMatrix_apply_ne_zero h) hBc hG3c μ hμ)
      (fun μ _ ↦ hCX μ)
      (fun μ hμ ↦ by
        have h := sum_levelBondWeight_mul_norm_levelLineSumMatrix_mulVec_torusDiffMatrix_sq_le
          hgeom hL2 ho ho' hsep hϱ' hκ₀ hU ha.le
          ((averageOn_univ_layerCellSumMatrix_mulVec_eq_zero_iff o U μ).1 hμ)
        rw [submatrix_mulVec_univ]
        exact h.trans (le_of_eq (congrArg (fun s ↦ e'c * s) (hΛ μ).symm)))
      (fun μ hμ ↦ by
        obtain ⟨w, hw, hgrad, -⟩ := exists_sub_mem_ker_averageOn_and_sum_norm_torusDiffMatrix_sq_le
          hgeom hMsupp hMent hCGM hCKM hKuM hG2M hG1M hG5M hKM hMQ μ hμ
        exact ⟨w, (hNM _).2 hw, hgrad⟩)
      hs1 A'
  -- the line sums of the gauge directions of `N(M')`
  have hQXM : ∀ μ ∈ NM, ∑ b, levelBondWeight (Fintype.card ι) L b.1.1.1.1 a *
      ‖(levelLineSumMatrix univ o L k Ω U *ᵥ
        ((torusDiffMatrix U).submatrix id Subtype.val *ᵥ μ)) b‖ ^ 2 ≤
      e'M * ∑ x, (layerScale L k Ω x.1.1 ^ 4)⁻¹ * ‖μ x‖ ^ 2 := fun μ hμ ↦
    sum_levelBondWeight_mul_norm_levelLineSumMatrix_mulVec_sq_le_of_mem_ker_averageOn hgeom hL2
      ho ho' hsep hϱ' hκ₀ hU ha.le hCGc hCKc hKuc hG2c hG1c hG5c hKc hMQ μ ((hNM μ).1 hμ)
  -- the slice on `N(M')`
  have hP : ∀ A' : ((ι → ZMod n) × ι) × κ → ℂ, ∃ μ ∈ NM,
      ∑ b, (layerScale L k Ω b.1.1 ^ 2)⁻¹ *
          ‖(A' - (torusDiffMatrix U).submatrix id Subtype.val *ᵥ μ) b‖ ^ 2 ≤
        4 * K₂ * (∑ p, ‖(covariantCurlMatrix (Pi.single · 1) U *ᵥ
            (A' - (torusDiffMatrix U).submatrix id Subtype.val *ᵥ μ)) p‖ ^ 2 +
          ∑ b, levelBondWeight (Fintype.card ι) L b.1.1.1.1 a *
            ‖(levelLineSumMatrix univ o L k Ω U *ᵥ
              (A' - (torusDiffMatrix U).submatrix id Subtype.val *ᵥ μ)) b‖ ^ 2) :=
    Matrix.exists_mem_sum_mul_norm_sub_mulVec_sq_le_of_weak
      ((torusDiffMatrix U).submatrix id Subtype.val) (covariantCurlMatrix (Pi.single · 1) U)
      (levelLineSumMatrix univ o L k Ω U)
      (fun b ↦ levelBondWeight (Fintype.card ι) L b.1.1.1.1 a)
      (fun b ↦ by unfold levelBondWeight; positivity)
      (fun b ↦ (layerScale L k Ω b.1.1 ^ 2)⁻¹) (fun b ↦ by positivity)
      (fun x ↦ (layerScale L k Ω x.1.1 ^ 4)⁻¹) NM (K := K₂) (δ := δ₂) (cN := CGM) (e := e)
      (e' := e'M) hK₂ hδ₂ hCGM he he'M hweak
      (fun μ hμ ↦ hpoinc M CGM hMsupp hBM hG3M μ ((hNM μ).1 hμ)) hQXM (fun μ _ ↦ hCX μ) hs2
  -- the gauge-fixed coercivity on `N(M')`
  have hRR := (isStarProjection_multiscaleLandauProjection univ hKuM).isIdempotentElem.eq
  refine (Matrix.sum_mul_norm_sq_le_gaugeFixed_of_defect
    ((torusDiffMatrix U).submatrix id
      (Subtype.val : {x : (ι → ZMod n) × κ // x.1 ∈ (univ : Finset (ι → ZMod n))} →
        (ι → ZMod n) × κ))
    (covariantCurlMatrix (Pi.single · 1) U)
    (levelLineSumMatrix univ o L k Ω U)
    (multiscaleLandauProjection univ L k Ω U M 1) hRR
    (fun b ↦ levelBondWeight (Fintype.card ι) L b.1.1.1.1 a)
    (fun b ↦ by simp only [levelBondWeight]; positivity)
    (fun v ↦ (layerScale L k Ω v.1.1 ^ 2)⁻¹) (fun v ↦ inv_nonneg.2 (by positivity))
    (fun x ↦ (layerScale L k Ω x.1.1 ^ 4)⁻¹) (NM : Set _)
    (c₁ := c₁) (c₂ := CGM) (c₃ := CGM) (c₄ := c₁) (cP := 4 * K₂) (e := e) (e' := e'M)
    hc₁ hCGM hCGM (by positivity) he he'M ?_ ?_ ?_ ?_ hQXM (fun μ ↦ hCX μ) hP hs3 A).trans
      (le_of_eq ?_)
  · -- `R_M` fixes the Laplacians of `N(M')`
    intro μ hμ
    exact (multiscaleLandauProjection_mulVec_eq_self_iff hgeom hMsupp univ hS hBM hKuM _).2
      ⟨μ, (hNM μ).1 hμ, by rw [laplacianOn_eq_conjTranspose_mul, mulVec_mulVec]⟩
  · -- every `R_M f` is a Laplacian of `N(M')`
    intro f
    obtain ⟨l, hl, hΔ⟩ := (multiscaleLandauProjection_mulVec_eq_self_iff hgeom hMsupp univ hS hBM
      hKuM (multiscaleLandauProjection univ L k Ω U M 1 *ᵥ f)).1 (by rw [mulVec_mulVec, hRR])
    exact ⟨l, (hNM l).2 hl, by rw [mulVec_mulVec, ← laplacianOn_eq_conjTranspose_mul, hΔ]⟩
  · -- the solution operator on `R_M f`
    intro μ hμ f hf
    rw [eq_inv_multiscaleOperatorOn_mulVec hgeom hMsupp univ hS hBM ((hNM μ).1 hμ) hf]
    simp only [inv_mul_eq_div]
    exact ⟨hG2M _, hG1M _⟩
  · -- the solution operator on `R_M D_U* A'`
    intro μ hμ A' hA'
    rw [eq_inv_multiscaleOperatorOn_mulVec hgeom hMsupp univ hS hBM ((hNM μ).1 hμ) hA']
    simp only [inv_mul_eq_div]
    exact landauProjection_scale_bounds hgeom hMsupp hMent univ hCGM hCKM hG2M hG1M hG3M hG4M
      hG5M hG6M hKM A'
  · rw [sum_mul_norm_levelLineSumMatrix_mulVec_sq]

end LatticeGauge.Multiscale
