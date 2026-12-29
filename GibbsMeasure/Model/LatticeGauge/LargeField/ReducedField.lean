/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.ResponseNorm

/-!
# Uniform estimates for the reduced response field

YM3/YM3_main.tex @5d883a6, I-87-32 and the five-term table, L26586–26622,
at the admissible weight `w = 1`, followed by the six-term sum I-87-29 with
exactly the printed `C_W` of I-86-46. The current term uses the previously proved
Schwarz amplitude gain; the remaining products use the two smallness absorptions.
The estimates concern the existing constraint correction and its derivative,
with the source's pairings and strong response norm.
The hypotheses below are the unweighted consequences of (i)–(iii) and I-86-50;
their verification at the localized source maps is a separate theorem.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

namespace LatticeGauge.LargeField

/-- **The printed `C_W` of I-86-46** (YM3 L26309–26311). -/
noncomputable def reducedFieldConstant (cflat C₂ C₃ Cᵥ cW e : ℝ) : ℝ :=
  72 * C₃ * e / cW + 32 * cflat * C₂ * e ^ 2 +
    30 * cflat * C₃ * e ^ 2 + 40 * Cᵥ * e

theorem reducedFieldConstant_nonneg {cflat C₂ C₃ Cᵥ cW e : ℝ}
    (hcflat : 0 ≤ cflat) (hC₂ : 0 ≤ C₂) (hC₃ : 0 ≤ C₃) (hCᵥ : 0 ≤ Cᵥ)
    (hcW : 0 ≤ cW) (he : 0 ≤ e) : 0 ≤ reducedFieldConstant cflat C₂ C₃ Cᵥ cW e := by
  unfold reducedFieldConstant
  positivity

/-- Increasing the weight-comparison factor from one increases the printed constant. -/
theorem reducedFieldConstant_one_le {cflat C₂ C₃ Cᵥ cW e : ℝ}
    (hcflat : 0 ≤ cflat) (hC₂ : 0 ≤ C₂) (hC₃ : 0 ≤ C₃) (hCᵥ : 0 ≤ Cᵥ)
    (hcW : 0 ≤ cW) (he : 1 ≤ e) :
    reducedFieldConstant cflat C₂ C₃ Cᵥ cW 1 ≤ reducedFieldConstant cflat C₂ C₃ Cᵥ cW e := by
  have he0 : 0 ≤ e := zero_le_one.trans he
  have he2 : 1 ≤ e ^ 2 := one_le_pow₀ he
  unfold reducedFieldConstant
  simp only [one_pow, mul_one]
  exact add_le_add (add_le_add (add_le_add
    (div_le_div_of_nonneg_right (by nlinarith) hcW)
    (le_mul_of_one_le_right (by positivity) he2))
    (le_mul_of_one_le_right (by positivity) he2))
    (le_mul_of_one_le_right (by positivity) he)

namespace ResponseMaps

variable {n β ρ τ : Type*} [Fintype n] [DecidableEq n] [Fintype β] [Fintype ρ]
  [Finite τ] (M : ResponseMaps n β ρ τ)
  (hξ : ∀ y, 0 ≤ M.topSpacing y) (hβw : ∀ x, M.bondWeight x ≠ 0)
  (hρw : ∀ c, M.rowWeight c ≠ 0)
  {H : (ρ → tracelessSubmodule n) →ₗ[ℂ] β → tracelessSubmodule n}
  {b C₂ C₃ c₄ : ℝ} (hb : 1 ≤ b) (hC₂ : 0 ≤ C₂) (hC₃ : 0 ≤ C₃) (hc₄ : 0 < c₄)
  (hCbd : ∀ A, M.supNorm A < c₄ → ‖M.meanRemainder A‖ ≤ C₂ * M.supNorm A ^ 2)
  (hClip : ∀ r ≤ c₄ / 4, ∀ A₁ A₂, M.supNorm A₁ ≤ r → M.supNorm A₂ ≤ r →
    ‖M.meanRemainder A₁ - M.meanRemainder A₂‖ ≤ 4 * C₂ * r * M.supNorm (A₁ - A₂))
  (hH : ∀ X, M.responseNorm (H X) ≤ b * ‖X‖)
  (hCd : DifferentiableOn ℂ M.meanRemainder {A | M.supNorm A < c₄})
  (hCT : ∀ A₁ A₂, M.supNorm A₁ ≤ c₄ / 2 → M.supNorm A₂ ≤ c₄ / 2 → ∀ X,
    M.sharpNorm (pairingTranspose M.bondWeight M.rowWeight
        (fderiv ℂ M.meanRemainder A₁).toLinearMap X -
      pairingTranspose M.bondWeight M.rowWeight (fderiv ℂ M.meanRemainder A₂).toLinearMap X) ≤
      C₃ * M.supNorm (A₁ - A₂) * ‖X‖)
  (hHT : ∀ f, ‖pairingTranspose M.rowWeight M.bondWeight H f‖ ≤ 8 * b * M.sharpNorm f)
  {ε a : ℝ} (hε : 0 ≤ ε) (hεc : 8 * ε ≤ c₄) (hεC : 32 * C₂ * b * ε ≤ 1)
  (hε3 : 32 * C₃ * b * ε ≤ 1) (ha : a < ε)
  {A₁ A₂ : β → tracelessSubmodule n} (h₁ : M.supNorm A₁ ≤ a) (h₂ : M.supNorm A₂ ≤ a)

local notation "Dᵀ" => (fun A ↦ pairingTranspose M.bondWeight M.rowWeight
  (ContinuousLinearMap.toLinearMap (M.constraintDeriv H (ε / b) A)))

include hξ hβw hρw hb hC₂ hC₃ hc₄ hCbd hClip hH hCd hCT hHT hε hεc hεC hε3 ha h₁ h₂ in
/-- **I-87-32 at `w = 1`** (YM3 L26588–26594): the product estimate allows both the
transposed derivative and its row argument to vary. -/
theorem sharpNorm_constraintDeriv_transpose_product_sub_le
    (φ₁ φ₂ : ρ → tracelessSubmodule n) :
    M.sharpNorm (Dᵀ A₁ φ₁ - Dᵀ A₂ φ₂) ≤
      8 * C₃ * M.supNorm (A₁ - A₂) * ‖φ₁‖ + 4 * C₃ * a * ‖φ₁ - φ₂‖ := by
  have hD := (M.constraintDeriv_transpose_bounds hξ hβw hρw hb hC₂ hC₃ hc₄ hCbd hClip hH
    hCd hCT hHT hε hεc hεC hε3 ha.le (h₁.trans_lt ha) (h₂.trans_lt ha) h₁ h₂ φ₁).2
  have hD₂ := (M.constraintDeriv_transpose_bounds hξ hβw hρw hb hC₂ hC₃ hc₄ hCbd hClip hH
    hCd hCT hHT hε hεc hεC hε3 ha.le (h₂.trans_lt ha) (h₁.trans_lt ha) h₂ h₁ (φ₁ - φ₂)).1
  have he : Dᵀ A₁ φ₁ - Dᵀ A₂ φ₂ =
      (Dᵀ A₁ φ₁ - Dᵀ A₂ φ₁) + Dᵀ A₂ (φ₁ - φ₂) := by rw [map_sub]; abel
  rw [he]
  exact (M.sharpNorm_add_le hξ _ _).trans (add_le_add hD hD₂)

variable {S : Module.End ℂ (ρ → tracelessSubmodule n)} {cflat : ℝ}
  (hcflat : 0 ≤ cflat)
  (hS : ∀ X, ‖(S - weightMul n (fun c ↦ (M.rowCoefficient c : ℂ))) X‖ ≤ 2 * b * ‖X‖)
  (hQ : ∀ A, ‖M.mean A‖ ≤ cflat * M.supNorm A)
  (hQT : ∀ X, M.sharpNorm (pairingTranspose M.bondWeight M.rowWeight M.mean X) ≤ cflat * ‖X‖)

local notation "R" => (S - weightMul n (fun c ↦ (M.rowCoefficient c : ℂ)))
local notation "D" => M.constraintCorrection H (ε / b)
local notation "T" => M.responseMap H (ε / b)

include hξ hb hC₂ hc₄ hCbd hClip hH hε hεc hεC ha h₁ h₂ hcflat hS hQT in
/-- The second term of I-86-62, the first row of the table at YM3 L26600–26615,
at `w = 1`: `32 cflat C₂ b a sup|A₁ - A₂|`. -/
theorem sharpNorm_mean_transpose_row_constraintCorrection_sub_le :
    M.sharpNorm (pairingTranspose M.bondWeight M.rowWeight M.mean (R (D A₁)) -
      pairingTranspose M.bondWeight M.rowWeight M.mean (R (D A₂))) ≤
      32 * cflat * C₂ * b * a * M.supNorm (A₁ - A₂) := by
  have ha0 : 0 ≤ a := (M.supNorm_nonneg hξ A₁).trans h₁
  have hb0 : 0 ≤ b := zero_le_one.trans hb
  have hD := M.norm_constraintCorrection_sub_le hξ hb hC₂ hc₄ hCbd hClip hH
    hε hεc hεC ha.le h₁ h₂
  rw [← map_sub, ← map_sub]
  calc M.sharpNorm (pairingTranspose M.bondWeight M.rowWeight M.mean (R (D A₁ - D A₂)))
      ≤ cflat * ‖R (D A₁ - D A₂)‖ := hQT _
    _ ≤ cflat * (2 * b * ‖D A₁ - D A₂‖) := mul_le_mul_of_nonneg_left (hS _) hcflat
    _ ≤ cflat * (2 * b * (16 * C₂ * a * M.supNorm (A₁ - A₂))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hD (by positivity)) hcflat
    _ = _ := by ring

include hξ hβw hρw hb hC₂ hC₃ hc₄ hCbd hClip hH hCd hCT hHT hε hεc hεC hε3 ha h₁ h₂
  hcflat hS hQ in
/-- The third term of I-86-62, second row of the table (YM3 L26600–26615),
at `w = 1`: `24 cflat C₃ b a sup|A₁ - A₂|`. -/
theorem sharpNorm_constraintDeriv_transpose_row_mean_sub_le :
    M.sharpNorm (Dᵀ A₁ (R (M.mean A₁)) - Dᵀ A₂ (R (M.mean A₂))) ≤
      24 * cflat * C₃ * b * a * M.supNorm (A₁ - A₂) := by
  have ha0 : 0 ≤ a := (M.supNorm_nonneg hξ A₁).trans h₁
  have hb0 : 0 ≤ b := zero_le_one.trans hb
  have hδ0 := M.supNorm_nonneg hξ (A₁ - A₂)
  have hφ : ‖R (M.mean A₁)‖ ≤ 2 * b * (cflat * a) :=
    (hS _).trans (mul_le_mul_of_nonneg_left
      ((hQ _).trans (mul_le_mul_of_nonneg_left h₁ hcflat)) (by positivity))
  have hδ : ‖R (M.mean A₁) - R (M.mean A₂)‖ ≤
      2 * b * (cflat * M.supNorm (A₁ - A₂)) := by
    rw [← map_sub, ← map_sub]
    exact (hS _).trans (mul_le_mul_of_nonneg_left (hQ _) (by positivity))
  refine (M.sharpNorm_constraintDeriv_transpose_product_sub_le hξ hβw hρw hb hC₂ hC₃ hc₄
    hCbd hClip hH hCd hCT hHT hε hεc hεC hε3 ha h₁ h₂ _ _).trans ?_
  calc 8 * C₃ * M.supNorm (A₁ - A₂) * ‖R (M.mean A₁)‖ +
        4 * C₃ * a * ‖R (M.mean A₁) - R (M.mean A₂)‖
      ≤ 8 * C₃ * M.supNorm (A₁ - A₂) * (2 * b * (cflat * a)) +
        4 * C₃ * a * (2 * b * (cflat * M.supNorm (A₁ - A₂))) :=
      add_le_add (mul_le_mul_of_nonneg_left hφ (by positivity))
        (mul_le_mul_of_nonneg_left hδ (by positivity))
    _ = _ := by ring

include hξ hβw hρw hb hC₂ hC₃ hc₄ hCbd hClip hH hCd hCT hHT hε hεc hεC hε3 ha h₁ h₂ hS in
/-- The fourth term of I-86-62, third row of the table (YM3 L26600–26620),
at `w = 1`: the quadratic product is absorbed using `32 C₂ b a ≤ 1`. -/
theorem sharpNorm_constraintDeriv_transpose_row_constraintCorrection_sub_le :
    M.sharpNorm (Dᵀ A₁ (R (D A₁)) - Dᵀ A₂ (R (D A₂))) ≤
      6 * C₃ * a * M.supNorm (A₁ - A₂) := by
  have ha0 : 0 ≤ a := (M.supNorm_nonneg hξ A₁).trans h₁
  have hb0 : 0 ≤ b := zero_le_one.trans hb
  have hδ0 := M.supNorm_nonneg hξ (A₁ - A₂)
  have hD := M.norm_constraintCorrection_le hξ hb hC₂ hc₄ hCbd hClip hH
    hε hεc hεC (h₁.trans ha.le)
  have hDδ := M.norm_constraintCorrection_sub_le hξ hb hC₂ hc₄ hCbd hClip hH
    hε hεc hεC ha.le h₁ h₂
  have hφ : ‖R (D A₁)‖ ≤ 8 * b * C₂ * a ^ 2 := by
    refine (hS _).trans ?_
    have hD' := hD.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (M.supNorm_nonneg hξ A₁) h₁ 2) (by positivity))
    exact (mul_le_mul_of_nonneg_left hD' (by positivity)).trans_eq (by ring)
  have hδ : ‖R (D A₁) - R (D A₂)‖ ≤ 32 * b * C₂ * a * M.supNorm (A₁ - A₂) := by
    rw [← map_sub]
    exact ((hS _).trans (mul_le_mul_of_nonneg_left hDδ (by positivity))).trans_eq (by ring)
  have hs : 32 * C₂ * b * a ≤ 1 :=
    (mul_le_mul_of_nonneg_left ha.le (by positivity)).trans hεC
  refine (M.sharpNorm_constraintDeriv_transpose_product_sub_le hξ hβw hρw hb hC₂ hC₃ hc₄
    hCbd hClip hH hCd hCT hHT hε hεc hεC hε3 ha h₁ h₂ _ _).trans ?_
  calc 8 * C₃ * M.supNorm (A₁ - A₂) * ‖R (D A₁)‖ +
        4 * C₃ * a * ‖R (D A₁) - R (D A₂)‖
      ≤ 8 * C₃ * M.supNorm (A₁ - A₂) * (8 * b * C₂ * a ^ 2) +
        4 * C₃ * a * (32 * b * C₂ * a * M.supNorm (A₁ - A₂)) :=
      add_le_add (mul_le_mul_of_nonneg_left hφ (by positivity))
        (mul_le_mul_of_nonneg_left hδ (by positivity))
    _ = (32 * C₂ * b * a) * (6 * C₃ * a * M.supNorm (A₁ - A₂)) := by ring
    _ ≤ 1 * (6 * C₃ * a * M.supNorm (A₁ - A₂)) :=
      mul_le_mul_of_nonneg_right hs (by positivity)
    _ = _ := one_mul _

omit [Fintype β] in
include hξ hb hC₂ hc₄ hCbd hClip hH hε hεc hεC in
/-- The strong bound `‖𝓛(A)‖ ≤ 2 ‖A‖` used in the five-term table
(YM3 L26543–26546), at `w = 1`. -/
theorem responseNorm_responseMap_le [Finite β] {A : β → tracelessSubmodule n}
    (hA : M.supNorm A ≤ ε) : M.responseNorm (T A) ≤ 2 * M.responseNorm A := by
  have h0 : T 0 = 0 := by
    rw [responseMap, M.constraintCorrection_zero hξ hb hC₂ hc₄ hCbd hClip hH hε hεc hεC,
      map_zero, sub_zero]
  have h := (M.responseMap_sub_bounds hξ hb hC₂ hc₄ hCbd hClip hH hε hεc hεC le_rfl hA
    (A₂ := 0) (by simpa using hε)).2.2
  simpa only [h0, sub_zero] using h

variable {Cᵥ ρ₁ : ℝ} (hCᵥ : 0 ≤ Cᵥ)
  (hVbd : ∀ A, M.supNorm A ≤ ρ₁ →
    M.sharpNorm (M.actionRemainder A) ≤ Cᵥ * M.supNorm A * M.responseNorm A)
  (hVlip : ∀ r ≤ ρ₁ / 4, ∀ A₁ A₂, M.responseNorm A₁ ≤ r → M.responseNorm A₂ ≤ r →
    M.sharpNorm (M.actionRemainder A₁ - M.actionRemainder A₂) ≤
      4 * Cᵥ * r * M.responseNorm (A₁ - A₂))
  (haρ : 8 * a ≤ ρ₁)
  (hA₁ : M.responseNorm A₁ ≤ a) (hA₂ : M.responseNorm A₂ ≤ a)

omit [Fintype β] in
include hξ hb hC₂ hc₄ hCbd hClip hH hε hεc hεC hCᵥ hVbd haρ in
/-- The action remainder at `T = 𝓛(A)` has sharp norm at most `4 Cᵥ a²`
(YM3 L26621–26622), using the two factors in the source quadratic estimate (iii). -/
theorem sharpNorm_actionRemainder_responseMap_le [Finite β] {A : β → tracelessSubmodule n}
    (hA : M.responseNorm A ≤ a) (haε : a ≤ ε) :
    M.sharpNorm (M.actionRemainder (T A)) ≤ 4 * Cᵥ * a ^ 2 := by
  have ha0 : 0 ≤ a := (M.responseNorm_nonneg hξ A).trans hA
  have hT := (M.responseNorm_responseMap_le hξ hb hC₂ hc₄ hCbd hClip hH hε hεc hεC
    ((M.supNorm_le_responseNorm A).trans (hA.trans haε))).trans
      (mul_le_mul_of_nonneg_left hA (by norm_num))
  have hTs := (M.supNorm_le_responseNorm (T A)).trans hT
  calc M.sharpNorm (M.actionRemainder (T A)) ≤ Cᵥ * M.supNorm (T A) * M.responseNorm (T A) :=
      hVbd _ (by linarith)
    _ ≤ Cᵥ * (2 * a) * (2 * a) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hTs hCᵥ) hT
        (M.responseNorm_nonneg hξ _) (by positivity)
    _ = _ := by ring

omit [Fintype β] in
include hξ hb hC₂ hc₄ hCbd hClip hH hε hεc hεC ha hCᵥ hVlip haρ hA₁ hA₂ in
/-- The fifth term of I-86-62, fourth row of the table (YM3 L26600–26622),
at `w = 1`: `16 Cᵥ a ‖A₁ - A₂‖`. -/
theorem sharpNorm_actionRemainder_responseMap_sub_le [Finite β] :
    M.sharpNorm (M.actionRemainder (T A₁) - M.actionRemainder (T A₂)) ≤
      16 * Cᵥ * a * M.responseNorm (A₁ - A₂) := by
  have ha0 : 0 ≤ a := (M.responseNorm_nonneg hξ A₁).trans hA₁
  have hTs (A : β → tracelessSubmodule n) (hA : M.responseNorm A ≤ a) :
      M.responseNorm (T A) ≤ 2 * a :=
    (M.responseNorm_responseMap_le hξ hb hC₂ hc₄ hCbd hClip hH hε hεc hεC
      ((M.supNorm_le_responseNorm A).trans (hA.trans ha.le))).trans
        (mul_le_mul_of_nonneg_left hA (by norm_num))
  have hTδ := (M.responseMap_sub_bounds hξ hb hC₂ hc₄ hCbd hClip hH hε hεc hεC ha.le
    ((M.supNorm_le_responseNorm A₁).trans hA₁)
    ((M.supNorm_le_responseNorm A₂).trans hA₂)).2.2
  calc M.sharpNorm (M.actionRemainder (T A₁) - M.actionRemainder (T A₂))
      ≤ 4 * Cᵥ * (2 * a) * M.responseNorm (T A₁ - T A₂) :=
        hVlip _ (by linarith) _ _ (hTs A₁ hA₁) (hTs A₂ hA₂)
    _ ≤ 4 * Cᵥ * (2 * a) * (2 * M.responseNorm (A₁ - A₂)) :=
      mul_le_mul_of_nonneg_left hTδ (by positivity)
    _ = _ := by ring

include hξ hβw hρw hb hC₂ hC₃ hc₄ hCbd hClip hH hCd hCT hHT hε hεc hεC hε3 ha
  hCᵥ hVbd hVlip haρ hA₁ hA₂ in
/-- The sixth term of I-86-62, fifth row of the table (YM3 L26600–26626),
at `w = 1`: the product bound is absorbed using `32 C₃ b a ≤ 1`. -/
theorem sharpNorm_constraintDeriv_transpose_lift_actionRemainder_sub_le :
    M.sharpNorm (Dᵀ A₁ (pairingTranspose M.rowWeight M.bondWeight H
        (M.actionRemainder (T A₁))) -
      Dᵀ A₂ (pairingTranspose M.rowWeight M.bondWeight H
        (M.actionRemainder (T A₂)))) ≤
      24 * Cᵥ * a * M.responseNorm (A₁ - A₂) := by
  have ha0 : 0 ≤ a := (M.responseNorm_nonneg hξ A₁).trans hA₁
  have hb0 : 0 ≤ b := zero_le_one.trans hb
  have hδ0 := M.supNorm_nonneg hξ (A₁ - A₂)
  have hδR := M.supNorm_le_responseNorm (A₁ - A₂)
  have hδN := M.responseNorm_nonneg hξ (A₁ - A₂)
  let Ht := pairingTranspose M.rowWeight M.bondWeight H
  let V := fun A ↦ M.actionRemainder (T A)
  have hφ : ‖Ht (V A₁)‖ ≤ 32 * b * Cᵥ * a ^ 2 := by
    exact ((hHT _).trans (mul_le_mul_of_nonneg_left
      (M.sharpNorm_actionRemainder_responseMap_le hξ hb hC₂ hc₄ hCbd hClip hH hε hεc hεC
        hCᵥ hVbd haρ hA₁ ha.le) (by positivity))).trans_eq (by ring)
  have hδ : ‖Ht (V A₁) - Ht (V A₂)‖ ≤
      128 * b * Cᵥ * a * M.responseNorm (A₁ - A₂) := by
    rw [← map_sub]
    exact ((hHT _).trans (mul_le_mul_of_nonneg_left
      (M.sharpNorm_actionRemainder_responseMap_sub_le hξ hb hC₂ hc₄ hCbd hClip hH hε hεc hεC
        ha hCᵥ hVlip haρ hA₁ hA₂) (by positivity))).trans_eq (by ring)
  have hs : 32 * C₃ * b * a ≤ 1 :=
    (mul_le_mul_of_nonneg_left ha.le (by positivity)).trans hε3
  refine (M.sharpNorm_constraintDeriv_transpose_product_sub_le hξ hβw hρw hb hC₂ hC₃ hc₄
    hCbd hClip hH hCd hCT hHT hε hεc hεC hε3 ha
    ((M.supNorm_le_responseNorm A₁).trans hA₁)
    ((M.supNorm_le_responseNorm A₂).trans hA₂) _ _).trans ?_
  calc 8 * C₃ * M.supNorm (A₁ - A₂) * ‖Ht (V A₁)‖ +
        4 * C₃ * a * ‖Ht (V A₁) - Ht (V A₂)‖
      ≤ 8 * C₃ * M.responseNorm (A₁ - A₂) * (32 * b * Cᵥ * a ^ 2) +
        4 * C₃ * a * (128 * b * Cᵥ * a * M.responseNorm (A₁ - A₂)) :=
      add_le_add (mul_le_mul (mul_le_mul_of_nonneg_left hδR (by positivity)) hφ
        (norm_nonneg _) (by positivity)) (mul_le_mul_of_nonneg_left hδ (by positivity))
    _ = (32 * C₃ * b * a) * (24 * Cᵥ * a * M.responseNorm (A₁ - A₂)) := by ring
    _ ≤ 1 * (24 * Cᵥ * a * M.responseNorm (A₁ - A₂)) :=
      mul_le_mul_of_nonneg_right hs (by positivity)
    _ = _ := one_mul _

include hξ hβw hρw hb hC₂ hC₃ hc₄ hCbd hClip hH hCd hCT hHT hε hεc hεC hε3 ha
  hcflat hS hQ hQT hCᵥ hVbd hVlip haρ hA₁ hA₂ in
/-- Summing all six terms of I-86-62, including the Schwarz gain in the current term
(YM3 L26551–26629), at `w = 1`, before collecting the coefficients into `C_W`. -/
theorem sharpNorm_reducedField_sub_le_sum :
    M.sharpNorm (M.reducedField H S (ε / b) A₁ - M.reducedField H S (ε / b) A₂) ≤
      (72 * C₃ / ε * b * M.sharpNorm M.current + 32 * cflat * C₂ * b +
        24 * cflat * C₃ * b + 6 * C₃ + 40 * Cᵥ) * a * M.responseNorm (A₁ - A₂) := by
  have ha0 : 0 ≤ a := (M.responseNorm_nonneg hξ A₁).trans hA₁
  have hε0 : 0 < ε := ha0.trans_lt ha
  have hb0 : 0 ≤ b := zero_le_one.trans hb
  have hδ0 := M.supNorm_nonneg hξ (A₁ - A₂)
  have hδN := M.responseNorm_nonneg hξ (A₁ - A₂)
  have hδR := M.supNorm_le_responseNorm (A₁ - A₂)
  have hs₁ := (M.supNorm_le_responseNorm A₁).trans hA₁
  have hs₂ := (M.supNorm_le_responseNorm A₂).trans hA₂
  let Ht := pairingTranspose M.rowWeight M.bondWeight H
  let f₁ := fun A ↦ Dᵀ A (Ht M.current) -
    pairingTranspose M.bondWeight M.rowWeight (M.meanRemainderSecond A).toLinearMap (Ht M.current)
  let f₂ := fun A ↦ pairingTranspose M.bondWeight M.rowWeight M.mean (R (D A))
  let f₃ := fun A ↦ Dᵀ A (R (M.mean A))
  let f₄ := fun A ↦ Dᵀ A (R (D A))
  let f₅ := fun A ↦ M.actionRemainder (T A)
  let f₆ := fun A ↦ Dᵀ A (Ht (f₅ A))
  have h₁' : M.sharpNorm (f₁ A₁ - f₁ A₂) ≤
      (72 * C₃ / ε * b * M.sharpNorm M.current) * a * M.responseNorm (A₁ - A₂) := by
    refine (M.sharpNorm_currentCancellation_sub_le hξ hβw hρw hb hC₂ hC₃ hc₄ hCbd hClip hH
      hCd hCT hHT hε0 hεc hεC hε3 ha hs₁ hs₂ (Ht M.current)).trans ?_
    calc 9 * C₃ * (a / ε) * M.supNorm (A₁ - A₂) * ‖Ht M.current‖
        ≤ 9 * C₃ * (a / ε) * M.responseNorm (A₁ - A₂) *
          (8 * b * M.sharpNorm M.current) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hδR (by positivity)) (hHT _)
          (norm_nonneg _) (by positivity)
      _ = _ := by ring
  have h₂' := M.sharpNorm_mean_transpose_row_constraintCorrection_sub_le hξ hb hC₂ hc₄ hCbd
    hClip hH hε hεc hεC ha hs₁ hs₂ hcflat hS hQT
  have h₃' := M.sharpNorm_constraintDeriv_transpose_row_mean_sub_le hξ hβw hρw hb hC₂ hC₃ hc₄
    hCbd hClip hH hCd hCT hHT hε hεc hεC hε3 ha hs₁ hs₂ hcflat hS hQ
  have h₄' := M.sharpNorm_constraintDeriv_transpose_row_constraintCorrection_sub_le hξ hβw hρw
    hb hC₂ hC₃ hc₄ hCbd hClip hH hCd hCT hHT hε hεc hεC hε3 ha hs₁ hs₂ hS
  have h₅' := M.sharpNorm_actionRemainder_responseMap_sub_le hξ hb hC₂ hc₄ hCbd hClip hH
    hε hεc hεC ha hCᵥ hVlip haρ hA₁ hA₂
  have h₆' := M.sharpNorm_constraintDeriv_transpose_lift_actionRemainder_sub_le hξ hβw hρw
    hb hC₂ hC₃ hc₄ hCbd hClip hH hCd hCT hHT hε hεc hεC hε3 ha hCᵥ hVbd hVlip haρ hA₁ hA₂
  have heq : M.reducedField H S (ε / b) A₁ - M.reducedField H S (ε / b) A₂ =
      -(f₁ A₁ - f₁ A₂) - (f₂ A₁ - f₂ A₂) - (f₃ A₁ - f₃ A₂) +
        (f₄ A₁ - f₄ A₂) + (f₅ A₁ - f₅ A₂) - (f₆ A₁ - f₆ A₂) := by
    simp only [reducedField, LinearMap.sub_apply, f₁, f₂, f₃, f₄, f₅, f₆, Ht]
    abel
  have hsum : M.sharpNorm (M.reducedField H S (ε / b) A₁ - M.reducedField H S (ε / b) A₂) ≤
      M.sharpNorm (f₁ A₁ - f₁ A₂) + M.sharpNorm (f₂ A₁ - f₂ A₂) +
        M.sharpNorm (f₃ A₁ - f₃ A₂) + M.sharpNorm (f₄ A₁ - f₄ A₂) +
        M.sharpNorm (f₅ A₁ - f₅ A₂) + M.sharpNorm (f₆ A₁ - f₆ A₂) := by
    rw [heq]
    have h12 := M.sharpNorm_sub_le hξ (-(f₁ A₁ - f₁ A₂)) (f₂ A₁ - f₂ A₂)
    rw [sharpNorm_neg] at h12
    have h123 := M.sharpNorm_sub_le hξ
      (-(f₁ A₁ - f₁ A₂) - (f₂ A₁ - f₂ A₂)) (f₃ A₁ - f₃ A₂)
    have h1234 := M.sharpNorm_add_le hξ
      (-(f₁ A₁ - f₁ A₂) - (f₂ A₁ - f₂ A₂) - (f₃ A₁ - f₃ A₂)) (f₄ A₁ - f₄ A₂)
    have h12345 := M.sharpNorm_add_le hξ
      (-(f₁ A₁ - f₁ A₂) - (f₂ A₁ - f₂ A₂) - (f₃ A₁ - f₃ A₂) + (f₄ A₁ - f₄ A₂))
      (f₅ A₁ - f₅ A₂)
    have h123456 := M.sharpNorm_sub_le hξ
      (-(f₁ A₁ - f₁ A₂) - (f₂ A₁ - f₂ A₂) - (f₃ A₁ - f₃ A₂) +
        (f₄ A₁ - f₄ A₂) + (f₅ A₁ - f₅ A₂)) (f₆ A₁ - f₆ A₂)
    linarith only [h12, h123, h1234, h12345, h123456]
  have h₂R := h₂'.trans (mul_le_mul_of_nonneg_left hδR (by positivity))
  have h₃R := h₃'.trans (mul_le_mul_of_nonneg_left hδR (by positivity))
  have h₄R := h₄'.trans (mul_le_mul_of_nonneg_left hδR (by positivity))
  exact hsum.trans ((add_le_add (add_le_add (add_le_add (add_le_add (add_le_add
    h₁' h₂R) h₃R) h₄R) h₅') h₆').trans_eq (by ring))

include hξ hβw hρw hb hC₂ hC₃ hc₄ hCbd hClip hH hCd hCT hHT hε hεc hεC hε3 ha
  hS hQ hQT hCᵥ hVbd hVlip haρ hA₁ hA₂ in
/-- **I-87-29 at `w = 1`, with the printed `C_W` of I-86-46**
(YM3 L26532–26536 and L26627–26629). Here `ε = c_W / b` is the full constraint
radius; `a < ε` bounds the strong norms of the two arguments. -/
theorem sharpNorm_reducedField_sub_le {cW e : ℝ} (hcW : 0 < cW) (he : 1 ≤ e)
    (hεeq : ε = cW / b) (hcflat1 : 1 ≤ cflat) :
    M.sharpNorm (M.reducedField H S (ε / b) A₁ - M.reducedField H S (ε / b) A₂) ≤
      reducedFieldConstant cflat C₂ C₃ Cᵥ cW e * b * (1 + M.sharpNorm M.current * b) *
        a * M.responseNorm (A₁ - A₂) := by
  have hb0 : 0 < b := zero_lt_one.trans_le hb
  have hcflat0 : 0 ≤ cflat := zero_le_one.trans hcflat1
  have ha0 : 0 ≤ a := (M.responseNorm_nonneg hξ A₁).trans hA₁
  have hJ0 := M.sharpNorm_nonneg hξ M.current
  have hδN := M.responseNorm_nonneg hξ (A₁ - A₂)
  have h := M.sharpNorm_reducedField_sub_le_sum hξ hβw hρw hb hC₂ hC₃ hc₄ hCbd hClip hH
    hCd hCT hHT hε hεc hεC hε3 ha hcflat0 hS hQ hQT hCᵥ hVbd hVlip haρ hA₁ hA₂
  let k := 72 * C₃ / cW
  let B := 32 * cflat * C₂ + 30 * cflat * C₃ + 40 * Cᵥ
  have hk : 0 ≤ k := by dsimp [k]; positivity
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hcb : 1 ≤ cflat * b := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hcflat1) (sub_nonneg.mpr hb)]
  have hbase : 32 * cflat * C₂ * b + 24 * cflat * C₃ * b + 6 * C₃ + 40 * Cᵥ ≤ B * b := by
    dsimp [B]
    nlinarith [mul_nonneg hC₃ (sub_nonneg.mpr hcb), mul_nonneg hCᵥ (sub_nonneg.mpr hb)]
  have hcur : 72 * C₃ / ε * b * M.sharpNorm M.current = k * M.sharpNorm M.current * b ^ 2 := by
    rw [hεeq]
    dsimp [k]
    field_simp
  have hc : 72 * C₃ / ε * b * M.sharpNorm M.current + 32 * cflat * C₂ * b +
      24 * cflat * C₃ * b + 6 * C₃ + 40 * Cᵥ ≤
        reducedFieldConstant cflat C₂ C₃ Cᵥ cW 1 * b * (1 + M.sharpNorm M.current * b) := by
    have hK1 : reducedFieldConstant cflat C₂ C₃ Cᵥ cW 1 = k + B := by
      dsimp [reducedFieldConstant, k, B]
      ring
    rw [hK1, hcur]
    nlinarith [mul_nonneg hk hb0.le, mul_nonneg hB (mul_nonneg hJ0 (sq_nonneg b))]
  have hK := reducedFieldConstant_one_le hcflat0 hC₂ hC₃ hCᵥ hcW.le he
  refine h.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (hc.trans ?_) ha0) hδN)
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hK hb0.le) (by positivity)

include hξ hb hC₂ hc₄ hCbd hClip hH hεc hεC in
/-- The reduced field vanishes at zero (YM3 L26526), using the source clause `𝒱(0) = 0`. -/
theorem reducedField_zero (hεpos : 0 < ε) (hV0 : M.actionRemainder 0 = 0)
    (S : Module.End ℂ (ρ → tracelessSubmodule n)) : M.reducedField H S (ε / b) 0 = 0 := by
  have hD0 : M.constraintDeriv H (ε / b) 0 = 0 :=
    (M.hasFDerivAt_constraintCorrection_zero hξ hb hC₂ hc₄ hCbd hClip hH hεpos hεc hεC).fderiv
  have hC0 := M.constraintCorrection_zero hξ hb hC₂ hc₄ hCbd hClip hH hεpos.le hεc hεC
  have h2 : M.meanRemainderSecond 0 = 0 := by
    simp only [meanRemainderSecond, smul_zero]
    exact deriv_const (0 : ℂ) (fderiv ℂ M.meanRemainder 0)
  simp [reducedField, hD0, hC0, h2, responseMap, hV0, pairingTranspose_zero]

end ResponseMaps

end LatticeGauge.LargeField
