/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.LayeredChart
public import GibbsMeasure.Model.LatticeGauge.LayerCurlNormBackground
public import GibbsMeasure.Model.LatticeGauge.RetainedConstraintC
public import GibbsMeasure.Mathlib.Analysis.Analytic.LinearizingMapComp
public import GibbsMeasure.Mathlib.Analysis.Analytic.LinearizingMapRange
public import GibbsMeasure.Model.LatticeGauge.LargeField.TowerNewCoordSecondJetLayer
public import GibbsMeasure.Model.LatticeGauge.LargeField.LayeredLinkKernel
public import GibbsMeasure.Model.LatticeGauge.MultiscaleRowLevelBond
public import GibbsMeasure.Model.LatticeGauge.LargeField.DomainPhysicalScale

/-!
# The premise of the linearising map on the covariant layered space

T. Bałaban, CMP 102 (1985) 277, (44)–(46) (PDF p. 285) and Proposition 3 (PDF p. 289): the
premise of the linearising map (the chart holomorphic and bounded on a ball, `Φ′(0) H = 1`,
`‖H‖ ≤ η`) is stated by `IsLayeredChart` in the flat layered norm `layerCurlScaling`; CMP 99
(1985) 389, (3.39) (PDF p. 397) bounds the covariant gradient at a background `U₀`, whose
curl-aware norm is `covariantCurlScaling (Pi.single · 1) U₀ ℓ⁻¹`. Said first: REDUCTIONS, the
premise named first and unpacked on the space where it is stated; no instance of it at a
background other than `1` is cited here.

* `linearizingMap_spec_structureNewCoordC_of_fderiv`: the clauses of Proposition 3 other than the
  bound (73), at the chart of every background, on the space of EVERY scaling `S` of the fields
  (the flat and the covariant layered spaces are instances), the premise on that space.
* `IsLayeredChart.of_norm_ofFun_le`: no printed counterpart; a layered chart from the premise on a
  scaled space whose norm is comparable with the flat layered one (constant `k` both ways), with
  the radius `ρ / k` and the bound `k η`.
* `IsLayeredChart.of_covariantCurlScaling`: its instance at backgrounds with
  `‖U₀(l) − 1‖ ≤ α ℓ(l)⁻¹` (`k = 1 + 32 L² α`): there, every statement on `IsLayeredChart`
  takes the premise on the covariant layered space.

The rows of the chart on a cylinder of fields (T. Bałaban, CMP 98 (1985), 17, (149); CMP 102
(1985), 277, (44)), at the carrier's continued row `towerNewCoordC`:

* `exists_norm_fderiv_towerNewCoordC_apply_sub_le_of_rect_plaquette`: under a plaquette bound on
  the rectangle of the two blocks of a row only, the row is differentiable on the cylinder
  `s ‖Z_c‖ < e₀` and its first derivative and the defect of the first derivative are bounded there.
* `exists_norm_fderiv_towerNewCoordC_apply_sub_le_of_layer`: the same at a row of a layer of a
  multiscale geometry (the layer bound on the plaquettes near a fine corner), and the row vanishes
  at `0`.
* `exists_analyticAt_and_norm_towerNewCoordC_apply_sub_fderiv_le_of_layer`: (44) at such a row:
  analytic on the cylinder, the linear part `O(s ‖Z_c‖)`, the remainder `O((s ‖Z_c‖)²)`.
* `exists_towerCorner_le_layer_of_mem_retainedBonds`: a retained row has a fine corner of its layer.
* `exists_analyticOnNhd_structureNewCoordC_retainedBonds_of_layer`: the chart of the retained rows
  at a background with the layer bound, on every scaled space whose link weights are at least the
  layer scale: holomorphic and bounded on a ball, zero at `0` (joint witness
  `structureNewCoordC_layer_witness`).
* `exists_eventually_towerNewCoordC_apply_eq_coe_of_layer`: at a row of a layer, the continued row
  is the real row near `0` on Hermitian fields.
* `exists_fderiv_structureNewCoordC_eq_towerBlockSumAverage_of_layer`: the derivative at `0` of
  that chart is the block-sum average (the linear part of (44), CMP 99 (3.14)–(3.15)).
* `exists_linearizingMap_spec_structureNewCoordC_of_layer`: REDUCTION of Proposition 3 without
  (73) at that chart to the properties (45), (46) of `H`, named first.
* `structureNewCoordC_layer_towerFlatVariationalH_witness`: its hypotheses hold together at the
  flat background `W = 1` with the flat variational `H` (the regime of the witness).

The configuration norm of the print (CMP 102 (1985), 277, (43), (115)) in the fine-field variable:

* `layerScale_le_pow_linkLayer`: the scale of the base site of a link is at most the scale
  `L^{j(l)}` of its layer.
* `norm_ofFun_covariantGradScaling_pow_ofReal_smul`,
  `norm_ofFun_covariantGradScaling_pow_ofReal_smul_le_iff`: `A ↦ η A` carries the configuration
  norm `X` at the spacing `η` isometrically to the covariant jet norm at the weights `L^j`,
  `L^{2j}`.
* `exists_linearizingMap_spec_structureNewCoordC_of_layer_covariantGrad`: the reduction of
  Proposition 3 on that space.

The construction of `D` with the printed constants (CMP 102 (1985), 277, (49)–(55)):

* `linearizingMap_spec_of_norm_le_mul_sq`: for a remainder `‖C z‖ ≤ C₂ ‖z‖²` analytic on the ball
  of radius `4 ε`, `‖h‖ ≤ B₀` and `18 C₂ B₀ ε ≤ 1`, the map `X ↦ C (B - h X)` is a
  `9 C₂ B₀ ε`-contraction of the ball of radius `ε / B₀`, `linearizingMap C h` is its unique fixed
  point there, analytic, with `‖D(B)‖ ≤ 2 C₂ ‖B‖²`.
* `sub_linearizingMap_bijOn_of_norm_le_mul_sq`: (57)–(62): `χ(B) = B - h D(B)` maps the ball of
  radius `ε` into the ball of radius `2 ε`, and for `4 ε₂ ≤ ε` every `A` with `‖A‖ < ε₂` is `χ(A′)`
  for exactly one `A′` with `‖A′‖ ≤ 2 ε₂`, and `‖A′‖ < 2 ε₂`.
* `exists_norm_structureNewCoordC_sub_fderiv_le_of_layer`: (44) for the whole chart at a background
  with the layer bound, on every scaled space whose link weights are at least the layer scale:
  `‖Φ(Z) - Φ′(0) Z‖ ≤ C₂ ‖Z‖²` on a ball where `Φ` is holomorphic.
* `exists_norm_linearizingMap_structureNewCoordC_le_sq_of_layer`: REDUCTION of (47)–(55) with the
  printed constants (`2 ε₃ ≤ c₄`, `ε₃ ≤ (18 C₂ B₀)⁻¹`, `‖D‖ ≤ 4 C₂ ‖A′‖²`, the contraction
  `9 C₂ B₀ ε₃`) at that chart to (45), (46) of `H`, named first.
* `exists_sub_linearizingMap_structureNewCoordC_bijOn_of_layer`: the same REDUCTION of (57)–(62):
  the image of the ball of radius `ε₃` in the ball of radius `2 ε₃`, (48) and the preservation of
  every linear map killing `H` on it, and the unique preimage in the ball of radius `2 ε₂` of every
  point of the ball of radius `ε₂`, `4 ε₂ ≤ ε₃`.
* `exists_linearizingMap_structureNewCoordC_last_eq_zero_of_layer`: the same REDUCTION of the
  clause `X = 0` on `Λ₀` of (50)–(52): `D(A′)` vanishes on the retained rows of the finest level.
-/

@[expose] public section

open Metric

/-- **The linearising map with the printed constants** (T. Bałaban, CMP 102 (1985), 277, Sect. C,
(49)–(55), PDF pp. 285–286). Let `C` be analytic on the ball of radius `4 ε` with
`‖C z‖ ≤ C₂ ‖z‖²` there (the bound of (44)), `‖h‖ ≤ B₀` with `B₀ > 0`, and `18 C₂ B₀ ε ≤ 1` (the
print's `ε₃ ≤ (18 C₂ B₀)⁻¹`). For every `B` with `‖B‖ < ε`: the map `X ↦ C (B - h X)` sends the
closed ball of radius `ε / B₀` into itself ((52): `4 C₂ ε² ≤ ε / B₀`) and is a contraction there
with constant `9 C₂ B₀ ε ≤ 1 / 2` ((54)); `D = linearizingMap C h` is its fixed point in that
ball and the only one ((49)); and `‖D(B)‖ ≤ 2 C₂ ‖B‖²`, stronger than the `4 C₂` of (55). `D` is
analytic on the ball of radius `ε`. The print asks `2 ε₃ ≤ c₄` for the domain of (44) (PDF
p. 286); its Cauchy estimate (54) evaluates `C` on the circle of radius `ε₃ (B₀ |X₁ - X₂|)⁻¹`, at
norms up to `3 ε₃`; here `C` is used on the ball of radius `4 ε` (the Cauchy estimate at half
radius, `norm_sub_le_of_ball_zero`). Proof: `exists_analyticOnNhd_fixedPoint` for
`(X, B) ↦ C (B - h X)` and `linearizingMap_eq_of_contraction`. -/
theorem linearizingMap_spec_of_norm_le_mul_sq {E Y : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [NormedAddCommGroup Y] [NormedSpace ℂ Y] [CompleteSpace Y]
    (h : Y →L[ℂ] E) {C : E → Y} {ε C₂ B₀ : ℝ} (hε : 0 < ε) (hC₂ : 0 ≤ C₂) (hB₀ : 0 < B₀)
    (hC : AnalyticOnNhd ℂ C (ball 0 (4 * ε)))
    (hCb : ∀ z ∈ ball (0 : E) (4 * ε), ‖C z‖ ≤ C₂ * ‖z‖ ^ 2) (hh : ‖h‖ ≤ B₀)
    (hεC : 18 * C₂ * B₀ * ε ≤ 1) :
    AnalyticOnNhd ℂ (linearizingMap C h) (ball 0 ε) ∧
    ∀ B ∈ ball (0 : E) ε,
      (∀ X ∈ closedBall (0 : Y) (ε / B₀), C (B - h X) ∈ closedBall (0 : Y) (ε / B₀)) ∧
      (∀ X ∈ closedBall (0 : Y) (ε / B₀), ∀ X' ∈ closedBall (0 : Y) (ε / B₀),
        ‖C (B - h X) - C (B - h X')‖ ≤ 9 * C₂ * B₀ * ε * ‖X - X'‖) ∧
      linearizingMap C h B ∈ closedBall (0 : Y) (ε / B₀) ∧
      linearizingMap C h B = C (B - h (linearizingMap C h B)) ∧
      ‖linearizingMap C h B‖ ≤ 2 * C₂ * ‖B‖ ^ 2 ∧
      ∀ D' ∈ closedBall (0 : Y) (ε / B₀), D' = C (B - h D') → D' = linearizingMap C h B := by
  have hm : 0 ≤ C₂ * B₀ * ε := mul_nonneg (mul_nonneg hC₂ hB₀.le) hε.le
  have hr : 0 ≤ ε / B₀ := div_nonneg hε.le hB₀.le
  have hθ0 : 0 ≤ 9 * C₂ * B₀ * ε := by linarith
  have hθ1 : 9 * C₂ * B₀ * ε < 1 := by linarith
  have h4ε : (0 : ℝ) < 4 * ε := by linarith
  -- `‖h X‖ ≤ ε` on the closed ball of radius `ε / B₀`, so `‖B - h X‖ < 2 ε`
  have hhX : ∀ X ∈ closedBall (0 : Y) (ε / B₀), ‖h X‖ ≤ ε := fun X hX ↦ by
    have h1 : ‖h X‖ ≤ B₀ * (ε / B₀) :=
      (h.le_opNorm X).trans (mul_le_mul hh (mem_closedBall_zero_iff.1 hX) (norm_nonneg _) hB₀.le)
    rwa [← mul_div_assoc, mul_div_cancel_left₀ ε hB₀.ne'] at h1
  have hsub : ∀ B ∈ ball (0 : E) ε, ∀ X ∈ closedBall (0 : Y) (ε / B₀), ‖B - h X‖ < 2 * ε :=
    fun B hB X hX ↦ (norm_sub_le _ _).trans_lt (by linarith [mem_ball_zero_iff.1 hB, hhX X hX])
  -- `C` on the ball of radius `4 ε`: its bound, and its Lipschitz constant on the radius `2 ε`
  have hM : ∀ z ∈ ball (0 : E) (4 * ε), ‖C z‖ ≤ C₂ * (4 * ε) ^ 2 := fun z hz ↦
    (hCb z hz).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg z) (mem_ball_zero_iff.1 hz).le 2) hC₂)
  have hlipC : ∀ x y : E, ‖x‖ ≤ 2 * ε → ‖y‖ ≤ 2 * ε → ‖C x - C y‖ ≤ 8 * C₂ * ε * ‖x - y‖ := by
    intro x y hx hy
    have h1 := norm_sub_le_of_ball_zero h4ε hC hM (by linarith : ‖x‖ ≤ 4 * ε / 2)
      (by linarith : ‖y‖ ≤ 4 * ε / 2)
    have e : 2 * (C₂ * (4 * ε) ^ 2) / (4 * ε) = 8 * C₂ * ε :=
      (div_eq_iff h4ε.ne').2 (by ring)
    rwa [e] at h1
  have hmaps : ∀ B ∈ ball (0 : E) ε, ∀ X ∈ closedBall (0 : Y) (ε / B₀),
      C (B - h X) ∈ closedBall (0 : Y) (ε / B₀) := fun B hB X hX ↦ by
    have hz := hsub B hB X hX
    have h1 : ‖C (B - h X)‖ ≤ C₂ * (2 * ε) ^ 2 :=
      (hCb _ (mem_ball_zero_iff.2 (by linarith))).trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (norm_nonneg _) hz.le 2) hC₂)
    rw [mem_closedBall_zero_iff, le_div_iff₀ hB₀]
    nlinarith [mul_le_mul_of_nonneg_right h1 hB₀.le, mul_le_mul_of_nonneg_left hεC hε.le,
      mul_nonneg hm hε.le]
  have hlip : ∀ B ∈ ball (0 : E) ε, ∀ X ∈ closedBall (0 : Y) (ε / B₀),
      ∀ X' ∈ closedBall (0 : Y) (ε / B₀),
      ‖C (B - h X) - C (B - h X')‖ ≤ 9 * C₂ * B₀ * ε * ‖X - X'‖ := fun B hB X hX X' hX' ↦ by
    have h1 := hlipC _ _ (hsub B hB X hX).le (hsub B hB X' hX').le
    have e : B - h X - (B - h X') = h (X' - X) := by rw [map_sub]; abel
    rw [e] at h1
    have h2 : ‖h (X' - X)‖ ≤ B₀ * ‖X - X'‖ := by
      rw [← norm_neg, ← map_neg, neg_sub]
      exact (h.le_opNorm _).trans (mul_le_mul_of_nonneg_right hh (norm_nonneg _))
    have h3 : 8 * C₂ * ε * ‖h (X' - X)‖ ≤ 8 * C₂ * ε * (B₀ * ‖X - X'‖) :=
      mul_le_mul_of_nonneg_left h2 (by positivity)
    have h4 : 0 ≤ C₂ * B₀ * ε * ‖X - X'‖ := mul_nonneg hm (norm_nonneg _)
    linarith
  -- the analytic fixed point
  have hTan : AnalyticOnNhd ℂ (fun p : Y × E ↦ C (p.2 - h p.1))
      (closedBall (0 : Y) (ε / B₀) ×ˢ ball (0 : E) ε) := by
    intro p hp
    have hlin : AnalyticAt ℂ (fun p : Y × E ↦ p.2 - h p.1) p :=
      ((ContinuousLinearMap.snd ℂ Y E) - h.comp (ContinuousLinearMap.fst ℂ Y E)).analyticAt p
    exact AnalyticAt.comp (g := C) (f := fun p : Y × E ↦ p.2 - h p.1)
      (hC _ (mem_ball_zero_iff.2 ((hsub p.2 hp.2 p.1 hp.1).trans (by linarith)))) hlin
  obtain ⟨D, hDfix, hDan, -⟩ := exists_analyticOnNhd_fixedPoint
    (T := fun p : Y × E ↦ C (p.2 - h p.1)) isOpen_ball hr hθ0 hθ1 hTan
    (fun B hB X hX ↦ hmaps B hB X hX) (fun B hB X hX X' hX' ↦ hlip B hB X hX X' hX')
  have heq : ∀ B ∈ ball (0 : E) ε, linearizingMap C h B = D B := fun B hB ↦ by
    obtain ⟨hDr, hDeq, -⟩ := hDfix B hB
    exact (linearizingMap_eq_of_contraction hr hθ0 hθ1 (hmaps B hB) (hlip B hB) hDr
      hDeq.symm).1
  refine ⟨hDan.congr isOpen_ball fun B hB ↦ (heq B hB).symm, fun B hB ↦ ?_⟩
  obtain ⟨hDr, hDeq, hDuniq⟩ := hDfix B hB
  have hfix : D B = C (B - h (D B)) := hDeq.symm
  have hCB : ‖C B‖ ≤ C₂ * ‖B‖ ^ 2 :=
    hCb B (mem_ball_zero_iff.2 (by linarith [mem_ball_zero_iff.1 hB]))
  have hl := hlip B hB (D B) hDr 0 (mem_closedBall_self hr)
  rw [map_zero, sub_zero, sub_zero, ← hfix] at hl
  have h1 := norm_sub_norm_le (D B) (C B)
  have h2 : 9 * C₂ * B₀ * ε * ‖D B‖ ≤ 1 / 2 * ‖D B‖ :=
    mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
  rw [heq B hB]
  exact ⟨hmaps B hB, hlip B hB, hDr, hfix, by linarith,
    fun D' hD' hD'eq ↦ hDuniq D' hD' hD'eq.symm⟩

/-- **The linearising change between balls, with the printed constants** (T. Bałaban, CMP 102
(1985), 277, (57)–(62), PDF pp. 286–287). Under the hypotheses of
`linearizingMap_spec_of_norm_le_mul_sq`, let `χ(B) = B - h D(B)`, `D = linearizingMap C h`.
(57), (58): for `‖B‖ < ε`, `‖χ(B)‖ ≤ ‖B‖ + 2 C₂ B₀ ‖B‖² < 2 ε`. (59)–(62): for every `ε₂ > 0` with
`4 ε₂ ≤ ε` (the print's `ε₂ ≤ ε₃ / 4`) and every `A` with `‖A‖ < ε₂` there is `A′` with
`‖A′‖ < 2 ε₂` and `χ(A′) = A`, and it is the only `A″` with `‖A″‖ ≤ 2 ε₂` and `χ(A″) = A`. Proof:
the fixed point `X` of `X ↦ D(A + h X)` ((61)) is `linearizingMap_spec_of_norm_le_mul_sq` again,
for `D`, `-h`, `ε₂` and `2 C₂` in place of `C`, `h`, `ε`, `C₂` (the print: "the constant `C₂` is
replaced by `4 C₂`"), and `A′ = A + h X`; a second preimage `A″` gives the fixed point `D(A″)` in
the same ball. -/
theorem sub_linearizingMap_bijOn_of_norm_le_mul_sq {E Y : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [NormedAddCommGroup Y] [NormedSpace ℂ Y] [CompleteSpace Y]
    (h : Y →L[ℂ] E) {C : E → Y} {ε C₂ B₀ : ℝ} (hε : 0 < ε) (hC₂ : 0 ≤ C₂) (hB₀ : 0 < B₀)
    (hC : AnalyticOnNhd ℂ C (ball 0 (4 * ε)))
    (hCb : ∀ z ∈ ball (0 : E) (4 * ε), ‖C z‖ ≤ C₂ * ‖z‖ ^ 2) (hh : ‖h‖ ≤ B₀)
    (hεC : 18 * C₂ * B₀ * ε ≤ 1) :
    (∀ B ∈ ball (0 : E) ε, ‖B - h (linearizingMap C h B)‖ ≤ ‖B‖ + 2 * C₂ * B₀ * ‖B‖ ^ 2 ∧
      ‖B - h (linearizingMap C h B)‖ < 2 * ε) ∧
    ∀ ε₂ : ℝ, 0 < ε₂ → 4 * ε₂ ≤ ε → ∀ A ∈ ball (0 : E) ε₂,
      ∃ A', ‖A'‖ < 2 * ε₂ ∧ A' - h (linearizingMap C h A') = A ∧
        ∀ A'' : E, ‖A''‖ ≤ 2 * ε₂ → A'' - h (linearizingMap C h A'') = A → A'' = A' := by
  obtain ⟨hDan, hD⟩ := linearizingMap_spec_of_norm_le_mul_sq h hε hC₂ hB₀ hC hCb hh hεC
  have hCB : 0 ≤ C₂ * B₀ := mul_nonneg hC₂ hB₀.le
  have hhD : ∀ B ∈ ball (0 : E) ε,
      ‖h (linearizingMap C h B)‖ ≤ B₀ * (2 * C₂ * ‖B‖ ^ 2) := fun B hB ↦
    (h.le_opNorm _).trans (mul_le_mul hh (hD B hB).2.2.2.2.1 (norm_nonneg _) hB₀.le)
  refine ⟨fun B hB ↦ ?_, fun ε₂ hε₂ h4 A hA ↦ ?_⟩
  · have hBn := mem_ball_zero_iff.1 hB
    have h1 : ‖B - h (linearizingMap C h B)‖ ≤ ‖B‖ + 2 * C₂ * B₀ * ‖B‖ ^ 2 :=
      (norm_sub_le _ _).trans (by linarith [hhD B hB])
    refine ⟨h1, h1.trans_lt ?_⟩
    have h2 : C₂ * B₀ * ‖B‖ * ‖B‖ ≤ C₂ * B₀ * ‖B‖ * ε :=
      mul_le_mul_of_nonneg_left hBn.le (mul_nonneg hCB (norm_nonneg B))
    have h3 : 18 * C₂ * B₀ * ε * ‖B‖ ≤ 1 * ‖B‖ := mul_le_mul_of_nonneg_right hεC (norm_nonneg B)
    nlinarith [norm_nonneg B]
  · have hAn := mem_ball_zero_iff.1 hA
    have h2C : 0 ≤ 2 * C₂ := by linarith
    have hc4 : C₂ * B₀ * (4 * ε₂) ≤ C₂ * B₀ * ε := mul_le_mul_of_nonneg_left h4 hCB
    have hc2 : 72 * (C₂ * B₀ * ε₂) ≤ 1 := by nlinarith
    have hDan' : AnalyticOnNhd ℂ (linearizingMap C h) (ball 0 (4 * ε₂)) :=
      hDan.mono (ball_subset_ball h4)
    have hDb' : ∀ z ∈ ball (0 : E) (4 * ε₂), ‖linearizingMap C h z‖ ≤ 2 * C₂ * ‖z‖ ^ 2 :=
      fun z hz ↦ (hD z (ball_subset_ball h4 hz)).2.2.2.2.1
    have hnh : ‖-h‖ ≤ B₀ := by rwa [norm_neg]
    have hεC' : 18 * (2 * C₂) * B₀ * ε₂ ≤ 1 := by nlinarith
    obtain ⟨-, hD2⟩ := linearizingMap_spec_of_norm_le_mul_sq (-h) hε₂ h2C hB₀ hDan' hDb' hnh hεC'
    obtain ⟨-, -, hXr, hXfix, hXn, hXuniq⟩ := hD2 A hA
    set X := linearizingMap (linearizingMap C h) (-h) A
    have hXfix' : X = linearizingMap C h (A + h X) := by
      rw [_root_.neg_apply, sub_neg_eq_add] at hXfix
      exact hXfix
    refine ⟨A + h X, ?_, ?_, fun A'' hA'' hA''eq ↦ ?_⟩
    · have hhX : ‖h X‖ ≤ B₀ * ‖X‖ :=
        (h.le_opNorm X).trans (mul_le_mul_of_nonneg_right hh (norm_nonneg _))
      have h1 : B₀ * ‖X‖ ≤ B₀ * (2 * (2 * C₂) * ‖A‖ ^ 2) := mul_le_mul_of_nonneg_left hXn hB₀.le
      have h2 : C₂ * B₀ * ‖A‖ * ‖A‖ ≤ C₂ * B₀ * ‖A‖ * ε₂ :=
        mul_le_mul_of_nonneg_left hAn.le (mul_nonneg hCB (norm_nonneg A))
      have h3 : 72 * (C₂ * B₀ * ε₂) * ‖A‖ ≤ 1 * ‖A‖ :=
        mul_le_mul_of_nonneg_right hc2 (norm_nonneg A)
      have h5 := norm_add_le A (h X)
      nlinarith [norm_nonneg A]
    · rw [← hXfix', add_sub_cancel_right]
    · have hA''b : A'' ∈ ball (0 : E) ε := mem_ball_zero_iff.2 (by linarith)
      have hX''n : ‖linearizingMap C h A''‖ ≤ 2 * C₂ * ‖A''‖ ^ 2 := (hD A'' hA''b).2.2.2.2.1
      have hA''A : A + h (linearizingMap C h A'') = A'' := by
        rw [← hA''eq, sub_add_cancel]
      have hmem : linearizingMap C h A'' ∈ closedBall (0 : Y) (ε₂ / B₀) := by
        rw [mem_closedBall_zero_iff, le_div_iff₀ hB₀]
        have h1 : ‖linearizingMap C h A''‖ * B₀ ≤ 2 * C₂ * ‖A''‖ ^ 2 * B₀ :=
          mul_le_mul_of_nonneg_right hX''n hB₀.le
        have h2 : 2 * C₂ * B₀ * ‖A''‖ ^ 2 ≤ 2 * C₂ * B₀ * (2 * ε₂) ^ 2 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hA'' 2) (by positivity)
        have h3 : 72 * (C₂ * B₀ * ε₂) * ε₂ ≤ 1 * ε₂ := mul_le_mul_of_nonneg_right hc2 hε₂.le
        nlinarith
      have hfixX'' : linearizingMap C h A'' =
          linearizingMap C h (A - (-h) (linearizingMap C h A'')) := by
        rw [_root_.neg_apply, sub_neg_eq_add, hA''A]
      have hXX := hXuniq _ hmem hfixX''
      calc A'' = A + h (linearizingMap C h A'') := hA''A.symm
        _ = A + h X := by rw [hXX]

namespace LatticeGauge

variable {ι A : Type*} [CStarAlgebra A] [Fintype ι] [LinearOrder ι] {L : ℕ} [NeZero L]

/-- Said first: a REDUCTION, the premise named first, on the space of the scaling `S`,
UNPACKED (the chart `Φ` at `U₀` holomorphic and bounded by `M` on the ball of radius `ρc`,
`Φ 0 = 0`, `Φ′(0) H = 1`, `‖H‖ ≤ η`: the first clause of CMP 102b (45) and the first bound of
(46), PDF p. 285, in the norm of `S`). `S` is every scaling of the fields on the links and the
plaquettes of the finest torus; the flat `layerCurlScaling` and the covariant
`covariantCurlScaling (Pi.single · 1) U₀ ℓ⁻¹` are instances. `H` is a binder. No hypothesis on
`U₀`: it enters through the chart and the premise only. WEAKER THAN THE PRINT: the bound (73) of
the derivative of `D`, the last sentence of Proposition 3, is not among the clauses; the radius
`b = min (ρc / 8) (1 / (4 K η + 1))`, `K = 24 M / ρc²`, stands for "`ε₃` sufficiently small";
the range is shown for the radii `9 c` and `36 c` with `36 c ≤ β / 2` (the ratio `¼` of the
print); the image clause holds under `2 K η ‖B‖ ≤ 1`.

**The linearising map at the chart of a background on every scaled space: defined, analytic,
the identity (48), the bound (55), its range and its image.** The clauses have the form of the
sentences of CMP 102b Proposition 3 (PDF p. 289) other than the last. With
`D = linearizingMap (Φ - Φ′(0)) H`: (i) `D` is holomorphic on the ball of radius `b`; (ii) for
`‖B‖ < b`: `Φ(B − H D(B)) = Φ′(0) B` ((48)), `‖D(B)‖ ≤ 2 K ‖B‖²` ((55)), `D(B)` is the only `X`
with `‖X‖ ≤ 4 K b²` and `Φ(B − H X) = Φ′(0) B`, and `‖B − H D(B)‖ ≤ 2 ‖B‖` when
`2 K η ‖B‖ ≤ 1`; (iii) for `36 c ≤ β / 2`, `β = min b (1 / (4 η (2 K) + 1))`, every `A₀` with
`‖A₀‖ < 9 c` is `A′ − H D(A′)` for exactly one `A′` with `‖A′‖ ≤ 36 c`, and `‖A′‖ < 36 c`.
Proof: `linearizingMap_spec_of_fderiv`, `norm_sub_linearizingMap_le_of_fderiv` and
`exists_unique_sub_linearizingMap_eq_of_fderiv`. -/
theorem linearizingMap_spec_structureNewCoordC_of_fderiv [FiniteDimensional ℂ A] {N K : ℕ}
    [NeZero N] (Ω : ℕ → Finset (ι → ZMod (towerSize L N K)))
    (S : ScaledSupData ℂ (LatticeLink (ι → ZMod (towerSize L N K)) ι)
      (LatticePlaquette (ι → ZMod (towerSize L N K)) ι) A)
    (U₀ : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) :
    let Φ : ScaledSup S → (j : Fin (K + 1)) → retainedBonds L N K Ω j → A := fun Z ↦
      structureNewCoordC contourFamily U₀ (retainedBonds L N K Ω) (ScaledSup.toFun Z)
    ∀ (H : ((j : Fin (K + 1)) → retainedBonds L N K Ω j → A) →L[ℂ] ScaledSup S) (ρc M η : ℝ),
      0 < ρc → AnalyticOnNhd ℂ Φ (ball 0 ρc) → (∀ z ∈ ball (0 : ScaledSup S) ρc, ‖Φ z‖ ≤ M) →
      Φ 0 = 0 → (∀ w, fderiv ℂ Φ 0 (H w) = w) → ‖H‖ ≤ η →
      let D := linearizingMap (fun z ↦ Φ z - fderiv ℂ Φ 0 z) H
      AnalyticOnNhd ℂ D (ball 0 (min (ρc / 8) (1 / (4 * (24 * M / ρc ^ 2) * η + 1)))) ∧
      (∀ B ∈ ball (0 : ScaledSup S) (min (ρc / 8) (1 / (4 * (24 * M / ρc ^ 2) * η + 1))),
        Φ (B - H (D B)) = fderiv ℂ Φ 0 B ∧ ‖D B‖ ≤ 2 * (24 * M / ρc ^ 2) * ‖B‖ ^ 2 ∧
        (∀ X : (j : Fin (K + 1)) → retainedBonds L N K Ω j → A,
          ‖X‖ ≤ 4 * (24 * M / ρc ^ 2) *
            min (ρc / 8) (1 / (4 * (24 * M / ρc ^ 2) * η + 1)) ^ 2 →
          Φ (B - H X) = fderiv ℂ Φ 0 B → X = D B) ∧
        (2 * (24 * M / ρc ^ 2) * η * ‖B‖ ≤ 1 → ‖B - H (D B)‖ ≤ 2 * ‖B‖)) ∧
      ∀ c : ℝ, 36 * c ≤ min (min (ρc / 8) (1 / (4 * (24 * M / ρc ^ 2) * η + 1)))
          (1 / (4 * η * (2 * (24 * M / ρc ^ 2)) + 1)) / 2 →
        ∀ A₀ : ScaledSup S, ‖A₀‖ < 9 * c →
        ∃ A', ‖A'‖ < 36 * c ∧ A' - H (D A') = A₀ ∧
          ∀ A'' : ScaledSup S, ‖A''‖ ≤ 36 * c → A'' - H (D A'') = A₀ → A'' = A' := by
  intro Φ H ρc M η hρ han hM h0 hH hη D
  obtain ⟨hDan, hD⟩ := linearizingMap_spec_of_fderiv H hρ han hM h0 hH hη
  exact ⟨hDan, fun B hB ↦ ⟨(hD B hB).1, (hD B hB).2.1,
    fun X hX hXe ↦ (hD B hB).2.2 X (mem_closedBall_zero_iff.2 hX) hXe,
    fun hBη ↦ norm_sub_linearizingMap_le_of_fderiv H hρ han hM h0 hH hη hB hBη⟩,
    fun c hc A₀ hA₀ ↦ exists_unique_sub_linearizingMap_eq_of_fderiv H hρ han hM h0 hH hη hc hA₀⟩

/-- Said first: no printed counterpart; a change of the norm of the premise of CMP 102b (45),
(46) (PDF p. 285), named first and unpacked on `ScaledSup S`. **A flat layered chart from a chart
on a comparable scaled space**: if the norm of `S` and the flat layered norm are each at most
`k > 0` times the other, `Φ` and `Φc` agree on every field, and `Φc` is holomorphic and bounded
by `M` on the ball of radius `ρ` of `ScaledSup S`, `Φc 0 = 0`, `Φc′(0) H = 1` and `‖H‖ ≤ η`,
then the same operator `H′` (`toFun (H′ w) = toFun (H w)`) makes `Φ` a layered chart with the
radius `ρ / k`, the bound `M` and the norm bound `k η`. -/
theorem IsLayeredChart.of_norm_ofFun_le {N K : ℕ} [NeZero N]
    {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))}
    {S : ScaledSupData ℂ (LatticeLink (ι → ZMod (towerSize L N K)) ι)
      (LatticePlaquette (ι → ZMod (towerSize L N K)) ι) A} {k : ℝ} (hk : 0 < k)
    (hS : ∀ Z, ‖ScaledSup.ofFun S Z‖ ≤ k * ‖ScaledSup.ofFun (layerCurlScaling A L K N Ω) Z‖)
    (hS' : ∀ Z, ‖ScaledSup.ofFun (layerCurlScaling A L K N Ω) Z‖ ≤ k * ‖ScaledSup.ofFun S Z‖)
    {Φc : ScaledSup S → (j : Fin (K + 1)) → retainedBonds L N K Ω j → A}
    {Φ : ScaledSup (layerCurlScaling A L K N Ω) → (j : Fin (K + 1)) → retainedBonds L N K Ω j → A}
    (hΦ : ∀ Z, Φ (ScaledSup.ofFun _ Z) = Φc (ScaledSup.ofFun S Z))
    {H : ((j : Fin (K + 1)) → retainedBonds L N K Ω j → A) →L[ℂ] ScaledSup S} {ρ M η : ℝ}
    (hρ : 0 < ρ) (han : AnalyticOnNhd ℂ Φc (ball 0 ρ))
    (hM : ∀ z ∈ ball (0 : ScaledSup S) ρ, ‖Φc z‖ ≤ M) (h0 : Φc 0 = 0)
    (hH : ∀ w, fderiv ℂ Φc 0 (H w) = w) (hη : ‖H‖ ≤ η) :
    ∃ H' : ((j : Fin (K + 1)) → retainedBonds L N K Ω j → A) →L[ℂ]
        ScaledSup (layerCurlScaling A L K N Ω),
      (∀ w, ScaledSup.toFun (H' w) = ScaledSup.toFun (H w)) ∧
      IsLayeredChart Φ H' (ρ / k) M (k * η) := by
  obtain ⟨f, hfto, hfn⟩ : ∃ f : ScaledSup (layerCurlScaling A L K N Ω) →L[ℂ] ScaledSup S,
      (∀ a, ScaledSup.toFun (f a) = ScaledSup.toFun a) ∧ ∀ a, ‖f a‖ ≤ k * ‖a‖ :=
    ⟨ScaledSup.mkCLM
      { toFun := fun a ↦ ScaledSup.ofFun S (ScaledSup.toFun a)
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl } k
      (fun a ↦ hS (ScaledSup.toFun a)), fun _ ↦ rfl, fun a ↦ hS (ScaledSup.toFun a)⟩
  obtain ⟨g, hgto, hgn⟩ : ∃ g : ScaledSup S →L[ℂ] ScaledSup (layerCurlScaling A L K N Ω),
      (∀ a, ScaledSup.toFun (g a) = ScaledSup.toFun a) ∧ ‖g‖ ≤ k :=
    ⟨ScaledSup.mkCLM
      { toFun := fun a ↦ ScaledSup.ofFun (layerCurlScaling A L K N Ω) (ScaledSup.toFun a)
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl } k
      (fun a ↦ hS' (ScaledSup.toFun a)), fun _ ↦ rfl,
      ScaledSup.norm_mkCLM_le _ hk.le fun a ↦ hS' (ScaledSup.toFun a)⟩
  have hfg : ∀ x, f (g x) = x := fun x ↦ by
    have h := congrArg (ScaledSup.ofFun S) ((hfto (g x)).trans (hgto x))
    simpa only [ScaledSup.ofFun_toFun] using h
  have hf : ∀ a, f a = ScaledSup.ofFun S (ScaledSup.toFun a) := fun a ↦ by
    rw [← hfto a, ScaledSup.ofFun_toFun]
  have hF' : ∀ z, Φ z = Φc (f z) := fun z ↦ by
    rw [hf z]
    simpa only [ScaledSup.ofFun_toFun] using hΦ (ScaledSup.toFun z)
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := analyticOnNhd_and_fderiv_apply_eq_of_comp_rightInverse H hρ
    han hM h0 hH hη f g hfg hk hfn hgn hF'
  exact ⟨g ∘L H, fun w ↦ hgto (H w), ⟨h1, h2, h3, h4, h5, h6⟩⟩

/-- Said first: no printed counterpart; AT BACKGROUNDS WITH SMALL LINKS ONLY
(`‖U₀(l) − 1‖ ≤ α ℓ(l)⁻¹`, `ℓ = layerScale`, on a domain sequence separated by `ϱ ≥ 4 L`); the
radius is divided and the norm bound multiplied by `1 + 32 L² α`. **The flat layered chart from
the premise on the covariant layered space**: if `Φc` is holomorphic and bounded by `M` on the
ball of radius `ρ` of `ScaledSup (covariantCurlScaling (Pi.single · 1) U₀ ℓ⁻¹)`, `Φc 0 = 0`,
`Φc′(0) H = 1` and `‖H‖ ≤ η` (the premise of CMP 102b (45), (46), PDF p. 285, in the curl-aware
covariant norm; CMP 99b (3.39), PDF p. 397, bounds the covariant gradient), and `Φ` agrees with
`Φc` on every field, then the same operator makes `Φ` a layered chart with the radius
`ρ / (1 + 32 L² α)` and the norm bound `(1 + 32 L² α) η`. -/
theorem IsLayeredChart.of_covariantCurlScaling {N K Mc : ℕ} [NeZero N] {ϱ : ℝ}
    {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))} (hΩ : IsDomainSequence L N K Mc ϱ Ω)
    (hϱ : 4 * (L : ℝ) ≤ ϱ) (U₀ : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A)
    {α : ℝ} (hα : 0 ≤ α)
    (hU₀ : ∀ l, ‖((U₀ l : unitary A) : A) - 1‖ ≤ α * (Multiscale.layerScale L K Ω l.site)⁻¹)
    {Φc : ScaledSup (covariantCurlScaling (Pi.single · 1) U₀
        (fun x ↦ (Multiscale.layerScale L K Ω x)⁻¹)
        fun x ↦ inv_pos.2 (Multiscale.layerScale_pos (Nat.pos_of_ne_zero (NeZero.ne L)) x)) →
      (j : Fin (K + 1)) → retainedBonds L N K Ω j → A}
    {Φ : ScaledSup (layerCurlScaling A L K N Ω) → (j : Fin (K + 1)) → retainedBonds L N K Ω j → A}
    (hΦ : ∀ Z, Φ (ScaledSup.ofFun _ Z) = Φc (ScaledSup.ofFun _ Z))
    {H : ((j : Fin (K + 1)) → retainedBonds L N K Ω j → A) →L[ℂ]
      ScaledSup (covariantCurlScaling (Pi.single · 1) U₀
        (fun x ↦ (Multiscale.layerScale L K Ω x)⁻¹)
        fun x ↦ inv_pos.2 (Multiscale.layerScale_pos (Nat.pos_of_ne_zero (NeZero.ne L)) x))}
    {ρ M η : ℝ} (hρ : 0 < ρ) (han : AnalyticOnNhd ℂ Φc (ball 0 ρ))
    (hM : ∀ z ∈ ball (0 : ScaledSup (covariantCurlScaling (Pi.single · 1) U₀
        (fun x ↦ (Multiscale.layerScale L K Ω x)⁻¹)
        fun x ↦ inv_pos.2 (Multiscale.layerScale_pos (Nat.pos_of_ne_zero (NeZero.ne L)) x))) ρ,
      ‖Φc z‖ ≤ M) (h0 : Φc 0 = 0) (hH : ∀ w, fderiv ℂ Φc 0 (H w) = w) (hη : ‖H‖ ≤ η) :
    ∃ H' : ((j : Fin (K + 1)) → retainedBonds L N K Ω j → A) →L[ℂ]
        ScaledSup (layerCurlScaling A L K N Ω),
      (∀ w, ScaledSup.toFun (H' w) = ScaledSup.toFun (H w)) ∧
      IsLayeredChart Φ H' (ρ / (1 + 32 * (L : ℝ) ^ 2 * α)) M
        ((1 + 32 * (L : ℝ) ^ 2 * α) * η) :=
  IsLayeredChart.of_norm_ofFun_le (by positivity)
    (norm_ofFun_covariantCurlScaling_layerScale_le_of_norm_sub_one_le hΩ hϱ U₀ hα hU₀)
    (norm_ofFun_layerCurlScaling_le_of_norm_sub_one_le hΩ hϱ U₀ hα hU₀) hΦ hρ han hM h0 hH hη

end LatticeGauge

namespace LatticeGauge

open LargeField Multiscale

variable {ι A : Type*} [CStarAlgebra A] [Fintype ι] [LinearOrder ι]

/-- Said first: a READING of T. Bałaban, CMP 98 (1985), 17, (149) (PDF p. 40: the derivative of
the remainder `C_j(U₀, A)` of `Q_j(U₀, A)` is bounded by `C₃ |A| Q″_j`) and of the members of
(156), (157) (PDF p. 42), at the carrier's continued row `towerNewCoordC` (the root average of
CMP 109 (0.4) with the mean over its contour family), under a plaquette bound on the rectangle of
the two blocks of the row ONLY, with the field bounded on the two blocks only; on the scope
`N ≥ ν₁`, with `F = contourFamily`; the constants depend on `d`, `L` and the algebra.

**The first derivative of a row and its defect on a cylinder of fields, under a plaquette bound on
the two blocks of the row.** For `2 ≤ L` there are `a₀ > 0`, `C₁, C₃ ≥ 0`, `e₀ > 0` and `ν₁` such
that for every torus base `N ≥ ν₁`, depth `K`, level `i ≤ K`, coarse link `c` of level `i`
(`s = L^{K-i}`) and field `U` whose plaquettes internal to the rectangle of the two blocks of `c`
are within `a s⁻²` of `1`, `0 ≤ a ≤ a₀`, and for every field `Z` with `s ‖Z_c‖ < e₀` (`Z_c` the
restriction of `Z` to the fine links with both end points in the two blocks): the row
`x ↦ Q_c(x)` is differentiable at `Z`, `‖Q_c′(Z) δ‖ ≤ C₁ s^{1-d} ∑_b ‖δ b‖` and
`‖(Q_c′(Z) - Q_c′(0)) δ‖ ≤ C₃ (s ‖Z_c‖) s^{1-d} ∑_b ‖δ b‖`, the sums over the fine links of the
two blocks (`blockPairSum`). The cylinder `‖Z_c‖ < e₀ / s` and the constants do not depend on
`N`, `K`, `i`, `c`, `U`; nothing is assumed on the plaquettes outside the rectangle or on the
field off the two blocks. The plaquette hypothesis is that of
`exists_norm_fderiv_fderiv_towerNewCoordC_apply_le_of_rect_plaquette` (joint witness
`towerNewCoordC_rect_plaquette_witness`). Proof: the fold onto the rectangle and the rebasing of
that theorem; on the rebased tower the bounds of
`exists_norm_fderiv_towerNewCoordC_apply_le_blockPairSum_of_fine_plaquette_of_doubleBlock` hold on
the cylinder of radius `e₀ / s`, and the chain rule along the restriction to the rebased torus
carries them back, `C₁ = 2 Γ`, `C₃ = C Γ²` with the constants of that theorem at `a₀`. -/
theorem exists_norm_fderiv_towerNewCoordC_apply_sub_le_of_rect_plaquette
    [FiniteDimensional ℂ A] {L : ℕ} [NeZero L] (hL : 2 ≤ L) :
    ∃ a₀ > 0, ∃ C₁ ≥ 0, ∃ C₃ ≥ 0, ∃ e₀ > 0, ∃ ν₁ : ℕ, ∀ (N K : ℕ) [NeZero N], ν₁ ≤ N →
      ∀ (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) (a : ℝ), 0 ≤ a → a ≤ a₀ →
      ∀ (i : ℕ), i ≤ K → ∀ c : LatticeLink (ι → ZMod (towerSize L N i)) ι,
      (∀ (j : ι → ℕ) (μ ν : ι) (h : μ < ν),
        (∀ κ, j κ ≤ if κ = c.dir then 2 * L ^ (K - i) - 1 else L ^ (K - i) - 1) →
        j μ < (if μ = c.dir then 2 * L ^ (K - i) - 1 else L ^ (K - i) - 1) →
        j ν < (if ν = c.dir then 2 * L ^ (K - i) - 1 else L ^ (K - i) - 1) →
        ‖((plaquetteHolonomy (Pi.single · 1) U
          ⟨towerCorner L N K i c.site + fun κ ↦ (j κ : ZMod (towerSize L N K)), μ, ν, h⟩ :
            unitary A) : A) - 1‖ ≤ a * (((L : ℝ) ^ (K - i))⁻¹) ^ 2) →
      ∀ Z : LatticeLink (ι → ZMod (towerSize L N K)) ι → A,
      (L : ℝ) ^ (K - i) * ‖fun l : LatticeLink (ι → ZMod (towerSize L N K)) ι ↦
          if towerIndex L N K i l.site ∈ ({c.site, c.site + Pi.single c.dir 1} : Finset _) ∧
            towerIndex L N K i (l.site + Pi.single l.dir 1) ∈
              ({c.site, c.site + Pi.single c.dir 1} : Finset _) then Z l else 0‖ < e₀ →
      DifferentiableAt ℂ (fun x ↦ towerNewCoordC contourFamily U i x c) Z ∧
      ∀ δ : LatticeLink (ι → ZMod (towerSize L N K)) ι → A,
        ‖fderiv ℂ (fun x ↦ towerNewCoordC contourFamily U i x c) Z δ‖ ≤
            C₁ * ((((L : ℝ) ^ Fintype.card ι) ^ (K - i))⁻¹ * (L : ℝ) ^ (K - i)) *
              blockPairSum (towerIndex L N K i) (fun b ↦ ‖δ b‖) c ∧
          ‖(fderiv ℂ (fun x ↦ towerNewCoordC contourFamily U i x c) Z -
              fderiv ℂ (fun x ↦ towerNewCoordC contourFamily U i x c) 0) δ‖ ≤
            C₃ * ((L : ℝ) ^ (K - i) *
              ‖fun l : LatticeLink (ι → ZMod (towerSize L N K)) ι ↦
                if towerIndex L N K i l.site ∈ ({c.site, c.site + Pi.single c.dir 1} : Finset _) ∧
                  towerIndex L N K i (l.site + Pi.single l.dir 1) ∈
                    ({c.site, c.site + Pi.single c.dir 1} : Finset _) then Z l else 0‖) *
              ((((L : ℝ) ^ Fintype.card ι) ^ (K - i))⁻¹ * (L : ℝ) ^ (K - i)) *
              blockPairSum (towerIndex L N K i) (fun b ↦ ‖δ b‖) c := by
  obtain ⟨r, hr, B, hB, C₁', hC₁', a₀, ha₀, ρ₁, hρ₁, H⟩ :=
    exists_norm_fderiv_towerNewCoordC_apply_le_blockPairSum_of_fine_plaquette_of_doubleBlock
      (ι := ι) A hL
  have hL0 : 0 < L := NeZero.pos L
  have hLr : (2 : ℝ) ≤ L := by exact_mod_cast hL
  have hL1 : (1 : ℝ) ≤ L := by linarith
  obtain ⟨M₀, hM₀⟩ : ∃ M₀ : ℕ, M₀ = 4 + 2 * (coarsePlaquetteRadius ι L + 1) := ⟨_, rfl⟩
  have hM₀1 : 2 * (coarsePlaquetteRadius ι L + 1) ≤ L * M₀ := by rw [hM₀]; nlinarith
  have hM₀4 : 4 ≤ M₀ := by omega
  obtain ⟨Γ₀, hΓ₀⟩ : ∃ Γ₀ : ℝ,
      Γ₀ = Real.exp (4 * Fintype.card ι * C₁' * a₀ / (L * ((L : ℝ) ^ 2 - 1))) := ⟨_, rfl⟩
  obtain ⟨Cs, hCs⟩ : ∃ Cs : ℝ, Cs = 16 * Fintype.card ι * (8 * B / r ^ 2) *
      (L : ℝ) ^ Fintype.card ι / (L : ℝ) ^ 2 := ⟨_, rfl⟩
  have hB8 : 0 ≤ 8 * B / r ^ 2 := div_nonneg (by linarith) (sq_nonneg r)
  have hCs0 : 0 ≤ Cs := by
    rw [hCs]
    exact div_nonneg (mul_nonneg (mul_nonneg (by positivity) hB8) (by positivity)) (by positivity)
  have hΓ₀0 : 0 ≤ Γ₀ := by rw [hΓ₀]; positivity
  have hmul : ∀ X Y e : ℝ, 0 ≤ X → 0 ≤ Y → 0 ≤ e → e ≤ Y / (X + 1) → X * e ≤ Y := by
    intro X Y e hX hY he h
    have h1 : e * (X + 1) ≤ Y := (le_div_iff₀ (by linarith)).1 h
    nlinarith
  obtain ⟨X₁, hX₁⟩ : ∃ X₁ : ℝ, X₁ = 8 * (8 * B / r ^ 2) * Γ₀ := ⟨_, rfl⟩
  obtain ⟨X₂, hX₂⟩ : ∃ X₂ : ℝ, X₂ = 2 * Γ₀ := ⟨_, rfl⟩
  obtain ⟨X₃, hX₃⟩ : ∃ X₃ : ℝ, X₃ = Cs * Γ₀ := ⟨_, rfl⟩
  have hX₁0 : 0 ≤ X₁ := by rw [hX₁]; exact mul_nonneg (mul_nonneg (by norm_num) hB8) hΓ₀0
  have hX₂0 : 0 ≤ X₂ := by rw [hX₂]; exact mul_nonneg (by norm_num) hΓ₀0
  have hX₃0 : 0 ≤ X₃ := by rw [hX₃]; exact mul_nonneg hCs0 hΓ₀0
  obtain ⟨e₀, he₀⟩ : ∃ e₀ : ℝ, e₀ = min ρ₁ (min ((L : ℝ) ^ 2 / (X₁ + 1))
      (min ((r / 4) / (X₂ + 1)) (1 / (X₃ + 1)))) := ⟨_, rfl⟩
  have he₀0 : 0 < e₀ := by
    rw [he₀]
    exact lt_min hρ₁ (lt_min (div_pos (by positivity) (by linarith))
      (lt_min (div_pos (by linarith) (by linarith)) (div_pos one_pos (by linarith))))
  have he₀ρ : e₀ ≤ ρ₁ := by rw [he₀]; exact min_le_left _ _
  have he₀1 : X₁ * e₀ ≤ (L : ℝ) ^ 2 := hmul _ _ _ hX₁0 (by positivity) he₀0.le
    (by rw [he₀]; exact (min_le_right _ _).trans (min_le_left _ _))
  have he₀2 : X₂ * e₀ ≤ r / 4 := hmul _ _ _ hX₂0 (by linarith) he₀0.le
    (by rw [he₀]; exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have he₀3 : X₃ * e₀ ≤ 1 := hmul _ _ _ hX₃0 zero_le_one he₀0.le
    (by rw [he₀]; exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  refine ⟨a₀, ha₀, 2 * Γ₀, mul_nonneg zero_le_two hΓ₀0, Cs * Γ₀ ^ 2,
    mul_nonneg hCs0 (sq_nonneg _), e₀, he₀0, M₀ + 2 * ((2 * Fintype.card ι + 3) * L + 1),
    fun N K _ hN U a ha haa₀ i hi c hloc Z hZ ↦ ?_⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hi
  simp only [Nat.add_sub_cancel_left] at hloc hZ ⊢
  obtain ⟨c', hc'⟩ : ∃ c' : LatticeLink (ι → ZMod (towerSize L (towerSize L N i) 0)) ι, c' = c :=
    ⟨c, rfl⟩
  have hNM : N ≤ towerSize L N i := by
    rw [towerSize_eq]
    exact Nat.le_mul_of_pos_left N (pow_pos hL0 i)
  have hM4 : 4 ≤ towerSize L N i := by omega
  have hn : towerSize L N (i + k) = L ^ k * towerSize L N i := by
    rw [towerSize_eq, towerSize_eq, pow_add]
    ring
  -- the fold of `U` onto the rectangle of the two blocks of `c`
  have hq : ∀ ν, 2 * (fun κ ↦ if κ = c.dir then 2 * L ^ k - 1 else L ^ k - 1) ν <
      towerSize L N (i + k) := by
    intro ν
    have hs : 0 < L ^ k := pow_pos hL0 k
    have h4 : 4 * L ^ k ≤ towerSize L N (i + k) :=
      hn ▸ (by rw [mul_comm 4]; exact Nat.mul_le_mul_left _ hM4)
    dsimp only
    split_ifs <;> omega
  obtain ⟨V, hV, hVU⟩ := exists_periodicExtension_norm_plaquette_le
    (a := towerCorner L N (i + k) i c.site)
    (q := fun κ ↦ if κ = c.dir then 2 * L ^ k - 1 else L ^ k - 1) hq
    (δ := a * (((L : ℝ) ^ k)⁻¹) ^ 2) (mul_nonneg ha (sq_nonneg _)) U hloc
  -- the row of `U` is the row of `V`
  have hrow : ∀ Z, towerNewCoordC contourFamily U i Z c =
      towerNewCoordC contourFamily V i Z c := by
    intro Z
    refine towerNewCoordC_apply_congr_of_towerIndex contourFamily isContourChoice_contourFamily
      (Nat.le_add_right i k) c fun l h1 h2 ↦ ⟨?_, rfl⟩
    have hj : ∀ κ, (l.site κ - towerCorner L N (i + k) i c.site κ).val ≤
        if κ = c.dir then 2 * L ^ k - 1 else L ^ k - 1 := fun κ ↦ by
      have := val_sub_towerCorner_le_of_towerIndex (Nat.le_add_right i k) (by omega) c h1 κ
      simpa only [Nat.add_sub_cancel_left] using this
    have hjl : (l.site l.dir - towerCorner L N (i + k) i c.site l.dir).val <
        if l.dir = c.dir then 2 * L ^ k - 1 else L ^ k - 1 := by
      have := val_sub_towerCorner_lt_of_towerIndex (Nat.le_add_right i k) (by omega) c l h1 h2
      simpa only [Nat.add_sub_cancel_left] using this
    have hl : l = ⟨towerCorner L N (i + k) i c.site + fun κ ↦
        (((l.site κ - towerCorner L N (i + k) i c.site κ).val : ℕ) :
          ZMod (towerSize L N (i + k))), l.dir⟩ := by
      refine LatticeLink.ext ?_ rfl
      funext κ
      simp
    rw [hl]
    exact (hVU _ l.dir hj hjl).symm
  -- the row of `V` at the level `i` is the row of level `0` of the tower over `towerSize L N i`
  have hreb : ∀ Z, towerNewCoordC contourFamily V i Z c =
      towerNewCoordC contourFamily
        (fun l' ↦ V (castLink (towerSize L (towerSize L N i) k) (towerSize L N (i + k)) l')) 0
        (fun l' ↦ Z (castLink (towerSize L (towerSize L N i) k) (towerSize L N (i + k)) l')) c' :=
    fun Z ↦ ((towerNewCoordC_towerSize_castLink contourFamily V Z 0 c').trans
      (congrArg (towerNewCoordC contourFamily V (i + 0) Z) ((castLink_self _ c').trans hc'))).symm
  have hV' : ∀ p, ‖((plaquetteHolonomy (Pi.single · 1)
      (fun l' ↦ V (castLink (towerSize L (towerSize L N i) k) (towerSize L N (i + k)) l')) p :
        unitary A) : A) - 1‖ ≤ a * (((L : ℝ) ^ k)⁻¹) ^ 2 := fun p ↦ by
    rw [plaquetteHolonomy_castLink (towerSize_add L N i k) V p]
    exact hV _
  -- the radius `e = e₀ / s` at the rebased tower
  obtain ⟨Γa, hΓa⟩ : ∃ Γa : ℝ,
      Γa = Real.exp (4 * Fintype.card ι * C₁' * a / (L * ((L : ℝ) ^ 2 - 1))) := ⟨_, rfl⟩
  have hΓa0 : 0 ≤ Γa := by rw [hΓa]; positivity
  have hL21 : 0 < (L : ℝ) * ((L : ℝ) ^ 2 - 1) := by nlinarith
  have hΓaΓ₀ : Γa ≤ Γ₀ := by
    rw [hΓa, hΓ₀, Real.exp_le_exp]
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left haa₀ (mul_nonneg (by positivity) hC₁')) hL21.le
  have hs0 : (0 : ℝ) < (L : ℝ) ^ k := by positivity
  obtain ⟨e, he⟩ : ∃ e : ℝ, e = e₀ / (L : ℝ) ^ k := ⟨_, rfl⟩
  have he0 : 0 < e := by rw [he]; exact div_pos he₀0 hs0
  have hLe : (L : ℝ) ^ k * e = e₀ := by rw [he]; exact mul_div_cancel₀ e₀ hs0.ne'
  have heρ : e ≤ ρ₁ := by
    rw [he]
    exact (div_le_self he₀0.le (one_le_pow₀ hL1)).trans he₀ρ
  have hkey : (L : ℝ) ^ (k - (0 + 1)) * Γa * e ≤ Γ₀ * e₀ := by
    have h1 : (L : ℝ) ^ (k - (0 + 1)) ≤ (L : ℝ) ^ k := pow_le_pow_right₀ hL1 (Nat.sub_le k _)
    calc (L : ℝ) ^ (k - (0 + 1)) * Γa * e ≤ (L : ℝ) ^ k * Γ₀ * e :=
          mul_le_mul_of_nonneg_right (mul_le_mul h1 hΓaΓ₀ hΓa0 hs0.le) he0.le
      _ = Γ₀ * ((L : ℝ) ^ k * e) := by ring
      _ = Γ₀ * e₀ := by rw [hLe]
  have hG1 : 8 * (8 * B / r ^ 2) * ((L : ℝ) ^ (k - 0) * Γa) * e ≤ (L : ℝ) ^ 2 := by
    calc 8 * (8 * B / r ^ 2) * ((L : ℝ) ^ (k - 0) * Γa) * e =
          8 * (8 * B / r ^ 2) * Γa * ((L : ℝ) ^ k * e) := by rw [Nat.sub_zero]; ring
      _ ≤ X₁ * e₀ := by
          rw [hLe, hX₁]
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hΓaΓ₀ (mul_nonneg (by norm_num) hB8)) he₀0.le
      _ ≤ (L : ℝ) ^ 2 := he₀1
  have hG2 : 2 * ((L : ℝ) ^ (k - (0 + 1)) * Γa) * e ≤ r / 4 := by
    calc 2 * ((L : ℝ) ^ (k - (0 + 1)) * Γa) * e = 2 * ((L : ℝ) ^ (k - (0 + 1)) * Γa * e) := by
          ring
      _ ≤ 2 * (Γ₀ * e₀) := mul_le_mul_of_nonneg_left hkey (by norm_num)
      _ = X₂ * e₀ := by rw [hX₂]; ring
      _ ≤ r / 4 := he₀2
  have hG3 : Cs * ((L : ℝ) ^ (k - (0 + 1)) * Γa * e) ≤ 1 := by
    calc Cs * ((L : ℝ) ^ (k - (0 + 1)) * Γa * e) ≤ Cs * (Γ₀ * e₀) :=
          mul_le_mul_of_nonneg_left hkey hCs0
      _ = X₃ * e₀ := by rw [hX₃]; ring
      _ ≤ 1 := he₀3
  have hLM : 2 * ((2 * Fintype.card ι + 3) * L + 1) ≤ L * towerSize L N i := by
    have : towerSize L N i ≤ L * towerSize L N i := Nat.le_mul_of_pos_left _ hL0
    omega
  have G := fun (Z' : LatticeLink (ι → ZMod (towerSize L (towerSize L N i) k)) ι → A) ↦
    H M₀ hM₀1 hM₀4 (towerSize L N i) k (by omega) hLM
      (fun l' ↦ V (castLink (towerSize L (towerSize L N i) k) (towerSize L N (i + k)) l')) a ha
      haa₀ hV' 0 e he0 heρ (by rw [← hΓa]; exact hG1) (by rw [← hΓa]; exact hG2)
      (by rw [← hΓa, ← hCs]; exact hG3) 0 le_rfl (Nat.zero_le k) c' Z'
  -- the restrictions to the two blocks
  let P : (LatticeLink (ι → ZMod (towerSize L N (i + k))) ι → A) →L[ℂ]
      (LatticeLink (ι → ZMod (towerSize L N (i + k))) ι → A) :=
    ContinuousLinearMap.pi fun l ↦
      if towerIndex L N (i + k) i l.site ∈ ({c.site, c.site + Pi.single c.dir 1} : Finset _) ∧
          towerIndex L N (i + k) i (l.site + Pi.single l.dir 1) ∈
            ({c.site, c.site + Pi.single c.dir 1} : Finset _)
      then ContinuousLinearMap.proj l else 0
  have hP : ∀ x l, P x l =
      if towerIndex L N (i + k) i l.site ∈ ({c.site, c.site + Pi.single c.dir 1} : Finset _) ∧
          towerIndex L N (i + k) i (l.site + Pi.single l.dir 1) ∈
            ({c.site, c.site + Pi.single c.dir 1} : Finset _) then x l else 0 := by
    intro x l
    simp only [P, ContinuousLinearMap.pi_apply]
    split_ifs <;> simp
  let P' : (LatticeLink (ι → ZMod (towerSize L (towerSize L N i) k)) ι → A) →L[ℂ]
      (LatticeLink (ι → ZMod (towerSize L (towerSize L N i) k)) ι → A) :=
    ContinuousLinearMap.pi fun l ↦
      if towerIndex L (towerSize L N i) k 0 l.site ∈
            ({c'.site, c'.site + Pi.single c'.dir 1} : Finset _) ∧
          towerIndex L (towerSize L N i) k 0 (l.site + Pi.single l.dir 1) ∈
            ({c'.site, c'.site + Pi.single c'.dir 1} : Finset _)
      then ContinuousLinearMap.proj l else 0
  have hP' : ∀ x l, P' x l =
      if towerIndex L (towerSize L N i) k 0 l.site ∈
            ({c'.site, c'.site + Pi.single c'.dir 1} : Finset _) ∧
          towerIndex L (towerSize L N i) k 0 (l.site + Pi.single l.dir 1) ∈
            ({c'.site, c'.site + Pi.single c'.dir 1} : Finset _) then x l else 0 := by
    intro x l
    simp only [P', ContinuousLinearMap.pi_apply]
    split_ifs <;> simp
  let T : (LatticeLink (ι → ZMod (towerSize L N (i + k))) ι → A) →L[ℂ]
      (LatticeLink (ι → ZMod (towerSize L (towerSize L N i) k)) ι → A) :=
    ContinuousLinearMap.pi fun l' ↦
      ContinuousLinearMap.proj
        (castLink (towerSize L (towerSize L N i) k) (towerSize L N (i + k)) l')
  have hT : ∀ x l', T x l' =
      x (castLink (towerSize L (towerSize L N i) k) (towerSize L N (i + k)) l') := fun _ _ ↦ rfl
  have hcond : ∀ l' : LatticeLink (ι → ZMod (towerSize L (towerSize L N i) k)) ι,
      (towerIndex L (towerSize L N i) k 0 l'.site ∈
            ({c'.site, c'.site + Pi.single c'.dir 1} : Finset _) ∧
          towerIndex L (towerSize L N i) k 0 (l'.site + Pi.single l'.dir 1) ∈
            ({c'.site, c'.site + Pi.single c'.dir 1} : Finset _)) ↔
        (towerIndex L N (i + k) i
            (castLink (towerSize L (towerSize L N i) k) (towerSize L N (i + k)) l').site ∈
            ({c.site, c.site + Pi.single c.dir 1} : Finset _) ∧
          towerIndex L N (i + k) i
            ((castLink (towerSize L (towerSize L N i) k) (towerSize L N (i + k)) l').site +
              Pi.single
                (castLink (towerSize L (towerSize L N i) k) (towerSize L N (i + k)) l').dir 1) ∈
              ({c.site, c.site + Pi.single c.dir 1} : Finset _)) := by
    intro l'
    simp only [castLink]
    rw [towerIndex_castSite_towerSize_add_of_castSite,
      ← castSite_add_single_of_eq (towerSize_add L N i k).symm,
      towerIndex_castSite_towerSize_add_of_castSite, hc']
    exact Iff.rfl
  have hPT : ∀ z, ‖P' (T z)‖ ≤ ‖P z‖ := by
    intro z
    refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun l' ↦ ?_
    rw [hP', hT]
    split_ifs with h
    · have h' := (hcond l').1 h
      have e1 : P z (castLink (towerSize L (towerSize L N i) k) (towerSize L N (i + k)) l') =
          z (castLink (towerSize L (towerSize L N i) k) (towerSize L N (i + k)) l') := by
        rw [hP, ite_eq_left h']
      rw [← e1]
      exact norm_le_pi_norm _ _
    · rw [norm_zero]
      exact norm_nonneg _
  have hPZ : ∀ z', P' z' = fun l ↦
      if towerIndex L (towerSize L N i) k 0 l.site ∈
            ({c'.site, c'.site + Pi.single c'.dir 1} : Finset _) ∧
          towerIndex L (towerSize L N i) k 0 (l.site + Pi.single l.dir 1) ∈
            ({c'.site, c'.site + Pi.single c'.dir 1} : Finset _) then z' l else 0 :=
    fun z' ↦ funext fun l ↦ hP' z' l
  have hd : ∀ z', ‖P' z'‖ < e → DifferentiableAt ℂ
      (fun x ↦ towerNewCoordC contourFamily
        (fun l' ↦ V (castLink (towerSize L (towerSize L N i) k) (towerSize L N (i + k)) l')) 0
        x c') z' := fun z' hz' ↦ (G z' (lt_of_eq_of_lt (congrArg norm (hPZ z')).symm hz')).1
  have hbps : ∀ δ : LatticeLink (ι → ZMod (towerSize L N (i + k))) ι → A,
      blockPairSum (towerIndex L (towerSize L N i) k 0) (fun b ↦ ‖T δ b‖) c' =
        blockPairSum (towerIndex L N (i + k) i) (fun b ↦ ‖δ b‖) c := fun δ ↦
    (congrArg (blockPairSum (towerIndex L (towerSize L N i) k 0) (fun b ↦ ‖T δ b‖)) hc').trans
      (blockPairSum_castLink_towerSize_add (fun b ↦ ‖δ b‖) c)
  have hfun : (fun Z ↦ towerNewCoordC contourFamily U i Z c) =
      (fun x ↦ towerNewCoordC contourFamily
        (fun l' ↦ V (castLink (towerSize L (towerSize L N i) k) (towerSize L N (i + k)) l')) 0
        x c') ∘ T := funext fun Z ↦ (hrow Z).trans (hreb Z)
  -- the derivative of the row on the cylinder `‖P z‖ < e`
  have e1 : ‖P Z‖ = ‖fun l : LatticeLink (ι → ZMod (towerSize L N (i + k))) ι ↦
      if towerIndex L N (i + k) i l.site ∈ ({c.site, c.site + Pi.single c.dir 1} : Finset _) ∧
        towerIndex L N (i + k) i (l.site + Pi.single l.dir 1) ∈
          ({c.site, c.site + Pi.single c.dir 1} : Finset _) then Z l else 0‖ :=
    congrArg norm (funext fun l ↦ hP Z l)
  have hq : (L : ℝ) ^ k * ‖P Z‖ < e₀ := by rw [e1]; exact hZ
  have hPZe : ‖P Z‖ < e := by
    rw [he, lt_div_iff₀ hs0, mul_comm]
    exact hq
  have hdz : ∀ z, ‖P z‖ < e → HasFDerivAt ((fun x ↦ towerNewCoordC contourFamily
      (fun l' ↦ V (castLink (towerSize L (towerSize L N i) k) (towerSize L N (i + k)) l')) 0
      x c') ∘ T) ((fderiv ℂ (fun x ↦ towerNewCoordC contourFamily
        (fun l' ↦ V (castLink (towerSize L (towerSize L N i) k) (towerSize L N (i + k)) l')) 0
        x c') (T z)).comp T) z := fun z hz ↦
    (hd (T z) ((hPT z).trans_lt hz)).hasFDerivAt.comp z T.hasFDerivAt
  have hP0 : ‖P 0‖ < e := by rw [map_zero, norm_zero]; exact he0
  rw [hfun]
  refine ⟨(hdz Z hPZe).differentiableAt, fun δ ↦ ?_⟩
  rw [(hdz Z hPZe).fderiv, (hdz 0 hP0).fderiv, map_zero T]
  have hG := (G (T Z) (lt_of_eq_of_lt (congrArg norm (hPZ (T Z))).symm
    ((hPT Z).trans_lt hPZe))).2 (T δ)
  rw [← hPZ (T Z), hbps, ← hΓa, ← hCs] at hG
  simp only [Nat.sub_zero] at hG
  have hSum : 0 ≤ blockPairSum (towerIndex L N (i + k) i) (fun b ↦ ‖δ b‖) c :=
    blockPairSum_nonneg _ (fun b ↦ norm_nonneg _) c
  have hX : 0 ≤ (((L : ℝ) ^ Fintype.card ι) ^ k)⁻¹ * (L : ℝ) ^ k := by positivity
  have hpq : (L : ℝ) ^ k * Γa * ‖P' (T Z)‖ ≤ Γ₀ * e₀ := by
    calc (L : ℝ) ^ k * Γa * ‖P' (T Z)‖ = Γa * ((L : ℝ) ^ k * ‖P' (T Z)‖) := by ring
      _ ≤ Γ₀ * e₀ := mul_le_mul hΓaΓ₀
          ((mul_le_mul_of_nonneg_left (hPT Z) hs0.le).trans hq.le)
          (mul_nonneg hs0.le (norm_nonneg _)) hΓ₀0
  have hc1 : Cs * ((L : ℝ) ^ k * Γa * ‖P' (T Z)‖) ≤ 1 :=
    (mul_le_mul_of_nonneg_left hpq hCs0).trans (by rw [← mul_assoc, ← hX₃]; exact he₀3)
  have hc10 : 0 ≤ Cs * ((L : ℝ) ^ k * Γa * ‖P' (T Z)‖) :=
    mul_nonneg hCs0 (mul_nonneg (mul_nonneg hs0.le hΓa0) (norm_nonneg _))
  have hΓ2 : Γa * Γa ≤ Γ₀ ^ 2 := by rw [sq]; exact mul_le_mul hΓaΓ₀ hΓaΓ₀ hΓa0 hΓ₀0
  refine ⟨?_, ?_⟩
  · refine hG.1.trans ?_
    calc (((L : ℝ) ^ Fintype.card ι) ^ k)⁻¹ * ((L : ℝ) ^ k * Γa) *
          (1 + Cs * ((L : ℝ) ^ k * Γa * ‖P' (T Z)‖)) *
          blockPairSum (towerIndex L N (i + k) i) (fun b ↦ ‖δ b‖) c
        = (Γa * (1 + Cs * ((L : ℝ) ^ k * Γa * ‖P' (T Z)‖))) *
          ((((L : ℝ) ^ Fintype.card ι) ^ k)⁻¹ * (L : ℝ) ^ k) *
          blockPairSum (towerIndex L N (i + k) i) (fun b ↦ ‖δ b‖) c := by ring
      _ ≤ (2 * Γ₀) * ((((L : ℝ) ^ Fintype.card ι) ^ k)⁻¹ * (L : ℝ) ^ k) *
          blockPairSum (towerIndex L N (i + k) i) (fun b ↦ ‖δ b‖) c := by
        refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ hX) hSum
        calc Γa * (1 + Cs * ((L : ℝ) ^ k * Γa * ‖P' (T Z)‖)) ≤ Γ₀ * 2 :=
              mul_le_mul hΓaΓ₀ (by linarith) (by linarith) hΓ₀0
          _ = 2 * Γ₀ := by ring
  · refine le_trans (le_of_eq rfl) (hG.2.trans ?_)
    calc Cs * ((L : ℝ) ^ k * Γa * ‖P' (T Z)‖) * ((((L : ℝ) ^ Fintype.card ι) ^ k)⁻¹ *
          ((L : ℝ) ^ k * Γa) * blockPairSum (towerIndex L N (i + k) i) (fun b ↦ ‖δ b‖) c)
        = Cs * (Γa * Γa) * ((L : ℝ) ^ k * ‖P' (T Z)‖) *
          ((((L : ℝ) ^ Fintype.card ι) ^ k)⁻¹ * (L : ℝ) ^ k) *
          blockPairSum (towerIndex L N (i + k) i) (fun b ↦ ‖δ b‖) c := by ring
      _ ≤ Cs * Γ₀ ^ 2 * ((L : ℝ) ^ k * ‖P Z‖) *
          ((((L : ℝ) ^ Fintype.card ι) ^ k)⁻¹ * (L : ℝ) ^ k) *
          blockPairSum (towerIndex L N (i + k) i) (fun b ↦ ‖δ b‖) c := by
        refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul (mul_le_mul_of_nonneg_left hΓ2 hCs0)
            (mul_le_mul_of_nonneg_left (hPT Z) hs0.le) (by positivity)
            (mul_nonneg hCs0 (sq_nonneg _))) hX) hSum
      _ = _ := by rw [e1]

/-- Said first: the layer form of
`exists_norm_fderiv_towerNewCoordC_apply_sub_le_of_rect_plaquette`, with the hypotheses of
`exists_norm_fderiv_fderiv_towerNewCoord_apply_le_of_layer` (joint witness
`towerNewCoord_layer_witness`): a READING of T. Bałaban, CMP 98 (1985), 17, (149) and the members
of (156), (157) (PDF pp. 40, 42) at a row of a layer of a multiscale geometry, the plaquette
hypothesis the layer bound `‖W(∂p) - 1‖ ≤ α ℓ(p)⁻²` on the ball of radius `(d + 1) s` about a fine
corner of the row of layer at least `K - i`; on the scope `N ≥ ν₁`, with `F = contourFamily`.

**The row of a layer vanishes at `0`, and its first derivative and the defect of the first
derivative are bounded on a cylinder of fields.** For `2 ≤ L` there are `α₀ > 0`, `C₁, C₃ ≥ 0`,
`e₀ > 0` and `ν₁`, depending on `d`, `L` and the algebra, such that for every torus base
`N ≥ ν₁`, depth `K`, nested domains `Ω` of depth `k` separated by `ϱ L^j`, `ϱ ≥ 2 (d + 1) L`,
field `W`, `0 ≤ α ≤ α₀`, level `i ≤ K` and coarse link `c` of level `i` (`s = L^{K-i}`) with a fine
corner `x₀` (of the block of `c.site` or of `c.site + e_c`) of layer at least `K - i`: if the
plaquettes of `W` based within `(d + 1) s` of `x₀` are within `α ℓ(p)⁻²` of `1`, then
`Q_c(0) = 0` (`Q_c = towerNewCoordC contourFamily W i · c`, the carrier's `Q_{K-i}(W, ·)` of
CMP 99 (1985), 389, (3.13) continued), and for every field `Z` with `s ‖Z_c‖ < e₀` the row is
differentiable at `Z`, `‖Q_c′(Z) δ‖ ≤ C₁ s^{1-d} ∑_b ‖δ b‖` and
`‖(Q_c′(Z) - Q_c′(0)) δ‖ ≤ C₃ (s ‖Z_c‖) s^{1-d} ∑_b ‖δ b‖`. Proof: the plaquettes of the rectangle
of the two blocks are within `L² α s⁻²` of `1` (`torusDist_towerCorner_add_le`,
`div_layerScale_sq_le_of_torusDist_le`), so the rectangle form applies with `a = L² α`; `Q_c(0)`
is the real row at `0` (`exists_eventually_towerNewCoordC_apply_eq_coe_of_rect_plaquette`,
`towerNewCoord_zero`). `α₀ = min (a₀, a₁) / L²`. -/
theorem exists_norm_fderiv_towerNewCoordC_apply_sub_le_of_layer
    [FiniteDimensional ℂ A] {L : ℕ} [NeZero L] (hL : 2 ≤ L) :
    ∃ α₀ > 0, ∃ C₁ ≥ 0, ∃ C₃ ≥ 0, ∃ e₀ > 0, ∃ ν₁ : ℕ, ∀ (N K : ℕ) [NeZero N], ν₁ ≤ N →
      ∀ (k : ℕ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))),
      (∀ j, 1 ≤ j → j < k → Ω (j + 1) ⊆ Ω j) → ∀ ϱ : ℝ, 2 * (Fintype.card ι + 1) * L ≤ ϱ →
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j <
        ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist x y : ℝ)) →
      ∀ (W : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) (α : ℝ), 0 ≤ α → α ≤ α₀ →
      ∀ (i : ℕ), i ≤ K → ∀ c : LatticeLink (ι → ZMod (towerSize L N i)) ι,
      ∀ x₀ : ι → ZMod (towerSize L N K), (x₀ = towerCorner L N K i c.site ∨
        x₀ = towerCorner L N K i (c.site + Pi.single c.dir 1)) → K - i ≤ layer k Ω x₀ →
      (∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
        torusDist x₀ p.site ≤ (Fintype.card ι + 1) * (L : ℝ) ^ (K - i) →
        ‖((plaquetteHolonomy (Pi.single · 1) W p : unitary A) : A) - 1‖ ≤
          α / layerScale L k Ω p.site ^ 2) →
      towerNewCoordC contourFamily W i 0 c = 0 ∧
      ∀ Z : LatticeLink (ι → ZMod (towerSize L N K)) ι → A,
      (L : ℝ) ^ (K - i) * ‖fun l : LatticeLink (ι → ZMod (towerSize L N K)) ι ↦
          if towerIndex L N K i l.site ∈ ({c.site, c.site + Pi.single c.dir 1} : Finset _) ∧
            towerIndex L N K i (l.site + Pi.single l.dir 1) ∈
              ({c.site, c.site + Pi.single c.dir 1} : Finset _) then Z l else 0‖ < e₀ →
      DifferentiableAt ℂ (fun x ↦ towerNewCoordC contourFamily W i x c) Z ∧
      ∀ δ : LatticeLink (ι → ZMod (towerSize L N K)) ι → A,
        ‖fderiv ℂ (fun x ↦ towerNewCoordC contourFamily W i x c) Z δ‖ ≤
            C₁ * ((((L : ℝ) ^ Fintype.card ι) ^ (K - i))⁻¹ * (L : ℝ) ^ (K - i)) *
              blockPairSum (towerIndex L N K i) (fun b ↦ ‖δ b‖) c ∧
          ‖(fderiv ℂ (fun x ↦ towerNewCoordC contourFamily W i x c) Z -
              fderiv ℂ (fun x ↦ towerNewCoordC contourFamily W i x c) 0) δ‖ ≤
            C₃ * ((L : ℝ) ^ (K - i) *
              ‖fun l : LatticeLink (ι → ZMod (towerSize L N K)) ι ↦
                if towerIndex L N K i l.site ∈ ({c.site, c.site + Pi.single c.dir 1} : Finset _) ∧
                  towerIndex L N K i (l.site + Pi.single l.dir 1) ∈
                    ({c.site, c.site + Pi.single c.dir 1} : Finset _) then Z l else 0‖) *
              ((((L : ℝ) ^ Fintype.card ι) ^ (K - i))⁻¹ * (L : ℝ) ^ (K - i)) *
              blockPairSum (towerIndex L N K i) (fun b ↦ ‖δ b‖) c := by
  obtain ⟨a₀, ha₀, C₁, hC₁, C₃, hC₃, e₀, he₀, ν₀, H1⟩ :=
    exists_norm_fderiv_towerNewCoordC_apply_sub_le_of_rect_plaquette (ι := ι) (A := A) hL
  obtain ⟨a₁, ha₁, ν₂, HR⟩ :=
    exists_eventually_towerNewCoordC_apply_eq_coe_of_rect_plaquette (ι := ι) (A := A) hL
  have hL0 : 0 < L := NeZero.pos L
  have hL1 : (1 : ℝ) ≤ L := Nat.one_le_cast.2 hL0
  refine ⟨min a₀ a₁ / (L : ℝ) ^ 2, div_pos (lt_min ha₀ ha₁) (by positivity), C₁, hC₁, C₃, hC₃,
    e₀, he₀, max ν₀ ν₂, fun N K _ hN k Ω hΩ ϱ hϱ hsep W α hα hαα i hi c x₀ hx₀ hlay hU ↦ ?_⟩
  have hLα : (L : ℝ) ^ 2 * α ≤ min a₀ a₁ := by
    rw [le_div_iff₀ (by positivity)] at hαα
    linarith
  -- the plaquettes of the rectangle of the two blocks are within `L² α s⁻²` of `1`
  have hs0 : (0 : ℝ) < (L : ℝ) ^ (K - i) := by positivity
  have hsx : (L : ℝ) ^ (K - i) ≤ layerScale L k Ω x₀ := pow_le_pow_right₀ hL1 hlay
  have hrect : ∀ (j : ι → ℕ) (μ ν : ι) (h : μ < ν),
      (∀ κ, j κ ≤ if κ = c.dir then 2 * L ^ (K - i) - 1 else L ^ (K - i) - 1) →
      j μ < (if μ = c.dir then 2 * L ^ (K - i) - 1 else L ^ (K - i) - 1) →
      j ν < (if ν = c.dir then 2 * L ^ (K - i) - 1 else L ^ (K - i) - 1) →
      ‖((plaquetteHolonomy (Pi.single · 1) W
        ⟨towerCorner L N K i c.site + fun κ ↦ (j κ : ZMod (towerSize L N K)), μ, ν, h⟩ :
          unitary A) : A) - 1‖ ≤ (L : ℝ) ^ 2 * α * (((L : ℝ) ^ (K - i))⁻¹) ^ 2 := by
    intro j μ ν h hj _ _
    have hd := torusDist_towerCorner_add_le hi c hx₀ j hj
    have hd' : torusDist x₀ (towerCorner L N K i c.site +
        fun κ ↦ (j κ : ZMod (towerSize L N K))) ≤
        ((Fintype.card ι : ℝ) + 1) * layerScale L k Ω x₀ :=
      hd.trans (mul_le_mul_of_nonneg_left hsx (by positivity))
    refine (hU ⟨towerCorner L N K i c.site + fun κ ↦ (j κ : ZMod (towerSize L N K)), μ, ν, h⟩
      hd).trans ?_
    have hg := div_layerScale_sq_le_of_torusDist_le (by omega) hΩ hsep
      (r := (Fintype.card ι : ℝ) + 1) (by positivity) (by linarith) hd' hα
    refine hg.trans ?_
    have h1 : (layerScale L k Ω x₀)⁻¹ ≤ ((L : ℝ) ^ (K - i))⁻¹ := inv_anti₀ hs0 hsx
    have h2 : ((layerScale L k Ω x₀)⁻¹) ^ 2 ≤ (((L : ℝ) ^ (K - i))⁻¹) ^ 2 :=
      pow_le_pow_left₀ (inv_nonneg.2 (hs0.le.trans hsx)) h1 2
    calc (L : ℝ) ^ 2 * α / layerScale L k Ω x₀ ^ 2 =
          (L : ℝ) ^ 2 * α * ((layerScale L k Ω x₀)⁻¹) ^ 2 := by rw [inv_pow, div_eq_mul_inv]
      _ ≤ _ := mul_le_mul_of_nonneg_left h2 (by positivity)
  have hev := HR N K (le_of_max_le_right hN) W ((L : ℝ) ^ 2 * α) (by positivity)
    (hLα.trans (min_le_right _ _)) i hi c hrect
  refine ⟨?_, H1 N K (le_of_max_le_left hN) W ((L : ℝ) ^ 2 * α) (by positivity)
    (hLα.trans (min_le_left _ _)) i hi c hrect⟩
  have h0 := hev.self_of_nhds
  have hz : (fun l ↦ (((0 : FineField ι A L N K) l : selfAdjoint A) : A)) = 0 :=
    funext fun l ↦ by simp
  rw [hz, towerNewCoord_zero] at h0
  exact h0.trans (by simp)

/-- Said first: a READING of T. Bałaban, CMP 102 (1985), 277, (44) (PDF p. 285:
`Q_j(ηA) = Lʲη Q_j A + C_j(Lʲη A)`, `|C_j(Lʲη A)| ≤ C₂ (Lʲη)² |A|²`, derived there from
Proposition 4 of its reference [4]) at the carrier's continued row
`Q_c = towerNewCoordC contourFamily W i · c` of a row of a layer (`j = K - i`, `s = L^{K-i}`, the
fine field `Z = ηA`), with the hypotheses of
`exists_norm_fderiv_towerNewCoordC_apply_sub_le_of_layer` (joint witness
`towerNewCoord_layer_witness`); `|A|` is read as the norm of the restriction `Z_c` of the field to
the fine links of the two blocks of the row, and the domain of `C_j` as the cylinder
`s ‖Z_c‖ < e₀`; the constants depend on `d`, `L` and the algebra.

**A row of a layer vanishes at `0`, is holomorphic on a cylinder of fields, its linear part is
bounded there and its remainder after the linear part is quadratic.** For `2 ≤ L` there are
`α₀ > 0`, `C₁, C₂ ≥ 0`, `e₀ > 0` and `ν₁` such that, under the hypotheses of
`exists_norm_fderiv_towerNewCoordC_apply_sub_le_of_layer`, `Q_c(0) = 0` and for every field `Z`
with `s ‖Z_c‖ < e₀` the row is analytic at `Z`, `‖Q_c′(0) Z‖ ≤ C₁ s ‖Z_c‖` and
`‖Q_c(Z) - Q_c′(0) Z‖ ≤ C₂ (s ‖Z_c‖)²`: the identity `Q_c(Z) = Q_c′(0) Z + C_c(Z)` with
`|C_c(Z)| ≤ C₂ s² ‖Z_c‖²`. Proof: the cylinder is open and the row is differentiable on it
(`DifferentiableOn.analyticAt_of_finiteDimensional`); the two blocks carry at most `2 d s^d` links
(`card_filter_towerCone_le`), so `∑_b ‖Z b‖ ≤ 2 d s^d ‖Z_c‖` and the bound of the first derivative
at `0` gives the linear part; along the segment `t ↦ t Z` the derivative of
`Q_c(t Z) - t Q_c′(0) Z` is `(Q_c′(t Z) - Q_c′(0)) Z`, of norm at most `2 d C₃ (s ‖Z_c‖)²`, and the
mean value inequality gives the remainder. `C₁ = 2 d C₁′`, `C₂ = 2 d C₃` with the constants
`C₁′`, `C₃` of that theorem. -/
theorem exists_analyticAt_and_norm_towerNewCoordC_apply_sub_fderiv_le_of_layer
    [FiniteDimensional ℂ A] {L : ℕ} [NeZero L] (hL : 2 ≤ L) :
    ∃ α₀ > 0, ∃ C₁ ≥ 0, ∃ C₂ ≥ 0, ∃ e₀ > 0, ∃ ν₁ : ℕ, ∀ (N K : ℕ) [NeZero N], ν₁ ≤ N →
      ∀ (k : ℕ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))),
      (∀ j, 1 ≤ j → j < k → Ω (j + 1) ⊆ Ω j) → ∀ ϱ : ℝ, 2 * (Fintype.card ι + 1) * L ≤ ϱ →
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j <
        ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist x y : ℝ)) →
      ∀ (W : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) (α : ℝ), 0 ≤ α → α ≤ α₀ →
      ∀ (i : ℕ), i ≤ K → ∀ c : LatticeLink (ι → ZMod (towerSize L N i)) ι,
      ∀ x₀ : ι → ZMod (towerSize L N K), (x₀ = towerCorner L N K i c.site ∨
        x₀ = towerCorner L N K i (c.site + Pi.single c.dir 1)) → K - i ≤ layer k Ω x₀ →
      (∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
        torusDist x₀ p.site ≤ (Fintype.card ι + 1) * (L : ℝ) ^ (K - i) →
        ‖((plaquetteHolonomy (Pi.single · 1) W p : unitary A) : A) - 1‖ ≤
          α / layerScale L k Ω p.site ^ 2) →
      towerNewCoordC contourFamily W i 0 c = 0 ∧
      ∀ Z : LatticeLink (ι → ZMod (towerSize L N K)) ι → A,
      (L : ℝ) ^ (K - i) * ‖fun l : LatticeLink (ι → ZMod (towerSize L N K)) ι ↦
          if towerIndex L N K i l.site ∈ ({c.site, c.site + Pi.single c.dir 1} : Finset _) ∧
            towerIndex L N K i (l.site + Pi.single l.dir 1) ∈
              ({c.site, c.site + Pi.single c.dir 1} : Finset _) then Z l else 0‖ < e₀ →
      AnalyticAt ℂ (fun x ↦ towerNewCoordC contourFamily W i x c) Z ∧
      ‖fderiv ℂ (fun x ↦ towerNewCoordC contourFamily W i x c) 0 Z‖ ≤
        C₁ * ((L : ℝ) ^ (K - i) *
          ‖fun l : LatticeLink (ι → ZMod (towerSize L N K)) ι ↦
            if towerIndex L N K i l.site ∈ ({c.site, c.site + Pi.single c.dir 1} : Finset _) ∧
              towerIndex L N K i (l.site + Pi.single l.dir 1) ∈
                ({c.site, c.site + Pi.single c.dir 1} : Finset _) then Z l else 0‖) ∧
      ‖towerNewCoordC contourFamily W i Z c -
          fderiv ℂ (fun x ↦ towerNewCoordC contourFamily W i x c) 0 Z‖ ≤
        C₂ * ((L : ℝ) ^ (K - i) *
          ‖fun l : LatticeLink (ι → ZMod (towerSize L N K)) ι ↦
            if towerIndex L N K i l.site ∈ ({c.site, c.site + Pi.single c.dir 1} : Finset _) ∧
              towerIndex L N K i (l.site + Pi.single l.dir 1) ∈
                ({c.site, c.site + Pi.single c.dir 1} : Finset _) then Z l else 0‖) ^ 2 := by
  obtain ⟨α₀, hα₀, C₁, hC₁, C₃, hC₃, e₀, he₀, ν₁, H⟩ :=
    exists_norm_fderiv_towerNewCoordC_apply_sub_le_of_layer (ι := ι) (A := A) hL
  refine ⟨α₀, hα₀, 2 * Fintype.card ι * C₁, mul_nonneg (by positivity) hC₁,
    2 * Fintype.card ι * C₃, mul_nonneg (by positivity) hC₃, e₀, he₀, ν₁,
    fun N K _ hN k Ω hΩ ϱ hϱ hsep W α hα hαα i hi c x₀ hx₀ hlay hU ↦ ?_⟩
  obtain ⟨h0, HZ⟩ := H N K hN k Ω hΩ ϱ hϱ hsep W α hα hαα i hi c x₀ hx₀ hlay hU
  refine ⟨h0, fun Z hZ ↦ ?_⟩
  -- the restriction to the two blocks as a continuous linear map
  let P : (LatticeLink (ι → ZMod (towerSize L N K)) ι → A) →L[ℂ]
      (LatticeLink (ι → ZMod (towerSize L N K)) ι → A) :=
    ContinuousLinearMap.pi fun l ↦
      if towerIndex L N K i l.site ∈ ({c.site, c.site + Pi.single c.dir 1} : Finset _) ∧
          towerIndex L N K i (l.site + Pi.single l.dir 1) ∈
            ({c.site, c.site + Pi.single c.dir 1} : Finset _)
      then ContinuousLinearMap.proj l else 0
  have hP : ∀ x, P x = fun l ↦
      if towerIndex L N K i l.site ∈ ({c.site, c.site + Pi.single c.dir 1} : Finset _) ∧
          towerIndex L N K i (l.site + Pi.single l.dir 1) ∈
            ({c.site, c.site + Pi.single c.dir 1} : Finset _) then x l else 0 := by
    intro x
    funext l
    simp only [P, ContinuousLinearMap.pi_apply]
    split_ifs <;> simp
  have hs0 : (0 : ℝ) < (L : ℝ) ^ (K - i) := pow_pos (Nat.cast_pos.2 (NeZero.pos L)) _
  have hdiff : ∀ x, (L : ℝ) ^ (K - i) * ‖P x‖ < e₀ →
      DifferentiableAt ℂ (fun x ↦ towerNewCoordC contourFamily W i x c) x :=
    fun x hx ↦ (HZ x (by rw [← hP x]; exact hx)).1
  have hZP : (L : ℝ) ^ (K - i) * ‖P Z‖ < e₀ := by rw [hP Z]; exact hZ
  -- analyticity on the open cylinder
  have hopen : IsOpen {x | (L : ℝ) ^ (K - i) * ‖P x‖ < e₀} :=
    isOpen_lt (continuous_const.mul (continuous_norm.comp P.continuous)) continuous_const
  refine ⟨DifferentiableOn.analyticAt_of_finiteDimensional
    (fun x hx ↦ (hdiff x hx).differentiableWithinAt) (hopen.mem_nhds hZP), ?_⟩
  -- the segment `t ↦ t Z` stays in the cylinder
  have hPt : ∀ t : ℝ, P (t • Z) = t • P Z := fun t ↦ P.map_smul_of_tower t Z
  have hseg : ∀ t ∈ Set.Icc (0 : ℝ) 1, (L : ℝ) ^ (K - i) * ‖P (t • Z)‖ ≤
      (L : ℝ) ^ (K - i) * ‖P Z‖ := by
    intro t ht
    rw [hPt, norm_smul, Real.norm_of_nonneg ht.1]
    exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (norm_nonneg _) ht.2) hs0.le
  -- the count of the links of the two blocks
  have hD0 : (0 : ℝ) < ((L : ℝ) ^ Fintype.card ι) ^ (K - i) := by positivity
  have hcount : blockPairSum (towerIndex L N K i) (fun b ↦ ‖Z b‖) c ≤
      2 * Fintype.card ι * ((L : ℝ) ^ Fintype.card ι) ^ (K - i) * ‖P Z‖ := by
    have hD : (L : ℝ) ^ ((K - i) * Fintype.card ι) = ((L : ℝ) ^ Fintype.card ι) ^ (K - i) := by
      rw [← pow_mul, mul_comm]
    rw [← hD, blockPairSum_apply]
    refine (Finset.sum_le_card_nsmul _ _ ‖P Z‖ fun b hb ↦ ?_).trans ?_
    · have hb' := (Finset.mem_filter.1 hb).2
      have e : P Z b = Z b := by rw [hP Z]; exact ite_eq_left hb'
      rw [← e]
      exact norm_le_pi_norm (P Z) b
    · rw [nsmul_eq_mul]
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      have hfil : (Finset.univ.filter fun b : LatticeLink (ι → ZMod (towerSize L N K)) ι ↦
          towerIndex L N K i b.site ∈ ({c.site, c.site + Pi.single c.dir 1} : Finset _) ∧
            towerIndex L N K i (b.site + Pi.single b.dir 1) ∈
              ({c.site, c.site + Pi.single c.dir 1} : Finset _)) =
          Finset.univ.filter fun l : LatticeLink (ι → ZMod (towerSize L N K)) ι ↦
            (towerIndex L N K i l.site = c.site ∨
              towerIndex L N K i l.site = c.site + Pi.single c.dir 1) ∧
            (towerIndex L N K i (l.site + Pi.single l.dir 1) = c.site ∨
              towerIndex L N K i (l.site + Pi.single l.dir 1) = c.site + Pi.single c.dir 1) :=
        Finset.filter_congr fun b _ ↦ by simp only [Finset.mem_insert, Finset.mem_singleton]
      rw [hfil]
      exact card_filter_towerCone_le hi c
  -- the linear part
  have hlin : ‖fderiv ℂ (fun x ↦ towerNewCoordC contourFamily W i x c) 0 Z‖ ≤
      2 * Fintype.card ι * C₁ * ((L : ℝ) ^ (K - i) * ‖P Z‖) := by
    have h1 := ((HZ 0 (by rw [← hP 0, map_zero, norm_zero, mul_zero]; exact he₀)).2 Z).1
    refine h1.trans ?_
    calc C₁ * ((((L : ℝ) ^ Fintype.card ι) ^ (K - i))⁻¹ * (L : ℝ) ^ (K - i)) *
          blockPairSum (towerIndex L N K i) (fun b ↦ ‖Z b‖) c
        ≤ C₁ * ((((L : ℝ) ^ Fintype.card ι) ^ (K - i))⁻¹ * (L : ℝ) ^ (K - i)) *
          (2 * Fintype.card ι * ((L : ℝ) ^ Fintype.card ι) ^ (K - i) * ‖P Z‖) :=
          mul_le_mul_of_nonneg_left hcount (mul_nonneg hC₁ (by positivity))
      _ = 2 * Fintype.card ι * C₁ * ((L : ℝ) ^ (K - i) * ‖P Z‖) *
          ((((L : ℝ) ^ Fintype.card ι) ^ (K - i))⁻¹ * ((L : ℝ) ^ Fintype.card ι) ^ (K - i)) := by
        ring
      _ = 2 * Fintype.card ι * C₁ * ((L : ℝ) ^ (K - i) * ‖P Z‖) := by
        rw [inv_mul_cancel₀ hD0.ne', mul_one]
  refine ⟨by rw [← hP Z]; exact hlin, ?_⟩
  -- the derivative along the segment
  have hderiv : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivWithinAt
      (fun t : ℝ ↦ towerNewCoordC contourFamily W i (t • Z) c -
        t • fderiv ℂ (fun x ↦ towerNewCoordC contourFamily W i x c) 0 Z)
      ((fderiv ℂ (fun x ↦ towerNewCoordC contourFamily W i x c) (t • Z) -
        fderiv ℂ (fun x ↦ towerNewCoordC contourFamily W i x c) 0) Z) (Set.Icc 0 1) t := by
    intro t ht
    have hd := (hdiff (t • Z) ((hseg t ht).trans_lt hZP)).hasFDerivAt.restrictScalars ℝ
    have hp : HasDerivAt (fun t : ℝ ↦ t • Z) ((1 : ℝ) • Z) t := (hasDerivAt_id' t).smul_const Z
    have h1 := hd.comp_hasDerivAt t hp
    have h2 := (hasDerivAt_id' t).smul_const
      (fderiv ℂ (fun x ↦ towerNewCoordC contourFamily W i x c) 0 Z)
    refine ((h1.sub h2).congr_deriv ?_).hasDerivWithinAt
    simp [one_smul]
  have hbound : ∀ t ∈ Set.Ico (0 : ℝ) 1,
      ‖(fderiv ℂ (fun x ↦ towerNewCoordC contourFamily W i x c) (t • Z) -
        fderiv ℂ (fun x ↦ towerNewCoordC contourFamily W i x c) 0) Z‖ ≤
      2 * Fintype.card ι * C₃ * ((L : ℝ) ^ (K - i) * ‖P Z‖) ^ 2 := by
    intro t ht
    have ht' : t ∈ Set.Icc (0 : ℝ) 1 := Set.Ico_subset_Icc_self ht
    have k := (HZ (t • Z) (by rw [← hP]; exact (hseg t ht').trans_lt hZP)).2 Z
    rw [← hP (t • Z)] at k
    refine k.2.trans ?_
    calc C₃ * ((L : ℝ) ^ (K - i) * ‖P (t • Z)‖) *
          ((((L : ℝ) ^ Fintype.card ι) ^ (K - i))⁻¹ * (L : ℝ) ^ (K - i)) *
          blockPairSum (towerIndex L N K i) (fun b ↦ ‖Z b‖) c
        ≤ C₃ * ((L : ℝ) ^ (K - i) * ‖P Z‖) *
          ((((L : ℝ) ^ Fintype.card ι) ^ (K - i))⁻¹ * (L : ℝ) ^ (K - i)) *
          (2 * Fintype.card ι * ((L : ℝ) ^ Fintype.card ι) ^ (K - i) * ‖P Z‖) :=
          mul_le_mul (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (hseg t ht') hC₃) (by positivity)) hcount
            (blockPairSum_nonneg _ (fun b ↦ norm_nonneg _) c)
            (mul_nonneg (mul_nonneg hC₃ (by positivity)) (by positivity))
      _ = 2 * Fintype.card ι * C₃ * ((L : ℝ) ^ (K - i) * ‖P Z‖) ^ 2 *
          ((((L : ℝ) ^ Fintype.card ι) ^ (K - i))⁻¹ * ((L : ℝ) ^ Fintype.card ι) ^ (K - i)) := by
        ring
      _ = 2 * Fintype.card ι * C₃ * ((L : ℝ) ^ (K - i) * ‖P Z‖) ^ 2 := by
        rw [inv_mul_cancel₀ hD0.ne', mul_one]
  have key := norm_image_sub_le_of_norm_deriv_le_segment_01' hderiv hbound
  simp only [one_smul, zero_smul, sub_zero, h0] at key
  rw [← hP Z]
  exact key

/-- **A retained row has a fine corner of its layer** (CMP 99 (1985), 75, (1.12)–(1.13): a retained
bond of level `i` has an end point in `Λ_{K-i}`): for a domain sequence, one of the fine corners of
the two end points of a retained bond `b` of level `i` has layer at least `K - i`
(`mem_retainedBonds`, `mem_levelSites_towerIndex_iff`, `towerIndex_towerCorner`). -/
theorem exists_towerCorner_le_layer_of_mem_retainedBonds {L N K Mc : ℕ} [NeZero L] [NeZero N]
    {ϱ : ℝ} {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))} (hΩ : IsDomainSequence L N K Mc ϱ Ω)
    {i : Fin (K + 1)} {b : LatticeLink (ι → ZMod (towerSize L N i)) ι}
    (hb : b ∈ retainedBonds L N K Ω i) :
    ∃ x₀ : ι → ZMod (towerSize L N K), (x₀ = towerCorner L N K i b.site ∨
      x₀ = towerCorner L N K i (b.site + Pi.single b.dir 1)) ∧ K - (i : ℕ) ≤ layer K Ω x₀ := by
  have hiK : (i : ℕ) ≤ K := Nat.le_of_lt_succ i.2
  rcases (mem_retainedBonds.1 hb).1 with hs | hs
  · refine ⟨towerCorner L N K i b.site, Or.inl rfl, ?_⟩
    exact ((mem_levelSites_towerIndex_iff hΩ hiK (towerCorner L N K i b.site)).1
      (by rw [towerIndex_towerCorner hiK]; exact hs)).2.ge
  · refine ⟨towerCorner L N K i (b.site + Pi.single b.dir 1), Or.inr rfl, ?_⟩
    exact ((mem_levelSites_towerIndex_iff hΩ hiK
      (towerCorner L N K i (b.site + Pi.single b.dir 1))).1
      (by rw [towerIndex_towerCorner hiK]; exact hs)).2.ge

/-- Said first: the clauses of field (1) of `IsLayeredChart` (T. Bałaban, CMP 102 (1985), 277,
(44), PDF p. 285, as read there: the chart of the retained rows holomorphic and bounded on a ball,
`Φ 0 = 0`) at a background `W`, on the space of EVERY scaling `S` of the fields whose link weights
are at least the layer scale (`layerCurlScaling` has equality); the hypothesis on `W` is the layer
bound `‖W(∂p) - 1‖ ≤ α ℓ(p)⁻²` on every plaquette (a READING of the regularity of the background);
on the scope `N ≥ ν₁`, with `F = contourFamily` and separation `ϱ ≥ 2 (d + 1) L`. It is not the
premise `hdom` of `exists_structureNewCoordC_star_of_domain` (every contour choice, backgrounds with
their loops near `1`). Beside
`exists_isLayeredLinkAveraging_structureNewCoordC_of_plaquette_le_ball` (differentiability on the
layered ball under a plaquette bound on a ball about each row) it adds the bound of the chart and
its value at `0`.

**The chart of the retained rows at a background with the layer bound: holomorphic and bounded on
a ball, zero at `0`.** For `2 ≤ L` there are `α₀ > 0`, `ρ > 0`, `M ≥ 0` and `ν₁`, depending on `d`,
`L` and the algebra, such that for every torus base `N ≥ ν₁`, depth `K`, domain sequence `Ω` with
separation `ϱ ≥ 2 (d + 1) L`, background `W` with `‖W(∂p) - 1‖ ≤ α ℓ(p)⁻²` on every plaquette,
`0 ≤ α ≤ α₀`, and every scaling `S` with `ℓ(l₋) ≤ S.weight l` on every link, the retained rows
`Φ = structureNewCoordC contourFamily W (retainedBonds …)` as a function on `ScaledSup S` are
holomorphic on the ball of radius `ρ`, `Φ 0 = 0`, and `‖Φ Z‖ ≤ M` there. These are the premises
of `linearizingMap_spec_structureNewCoordC_of_fderiv` other than those on `H`. Proof: every
retained row `(j, c)` has a fine corner of layer `K - j` (`mem_retainedBonds`,
`mem_levelSites_towerIndex_iff`); its read links have layer at least `K - j - 1`
(`sub_le_layer_add_one_of_towerIndex_mem_retainedBonds`), so `s ‖Z_c‖ ≤ L ‖Z‖` with `s = L^{K-j}`
and the ball of radius `ρ = e₀ / L` lies in the cylinder of every row;
`exists_analyticAt_and_norm_towerNewCoordC_apply_sub_fderiv_le_of_layer` gives each row analytic
there, zero at `0`, and `‖Φ Z (j, c)‖ ≤ C₁ e₀ + C₂ e₀² = M`. -/
theorem exists_analyticOnNhd_structureNewCoordC_retainedBonds_of_layer
    [FiniteDimensional ℂ A] {L : ℕ} [NeZero L] (hL : 2 ≤ L) :
    ∃ α₀ > 0, ∃ ρ > 0, ∃ M ≥ 0, ∃ ν₁ : ℕ, ∀ (N K Mc : ℕ) [NeZero N], ν₁ ≤ N →
      ∀ (ϱ : ℝ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))), IsDomainSequence L N K Mc ϱ Ω →
      2 * (Fintype.card ι + 1) * L ≤ ϱ →
      ∀ (W : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) (α : ℝ), 0 ≤ α → α ≤ α₀ →
      (∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
        ‖((plaquetteHolonomy (Pi.single · 1) W p : unitary A) : A) - 1‖ ≤
          α / layerScale L K Ω p.site ^ 2) →
      ∀ (κ : Type*) [Fintype κ]
        (S : ScaledSupData ℂ (LatticeLink (ι → ZMod (towerSize L N K)) ι) κ A),
      (∀ l, layerScale L K Ω l.site ≤ S.weight l) →
      AnalyticOnNhd ℂ (fun Z : ScaledSup S ↦
          structureNewCoordC contourFamily W (retainedBonds L N K Ω) (ScaledSup.toFun Z))
        (ball 0 ρ) ∧
      structureNewCoordC contourFamily W (retainedBonds L N K Ω) 0 = 0 ∧
      ∀ Z ∈ ball (0 : ScaledSup S) ρ,
        ‖structureNewCoordC contourFamily W (retainedBonds L N K Ω) (ScaledSup.toFun Z)‖ ≤
          M := by
  obtain ⟨α₀, hα₀, C₁, hC₁, C₂, hC₂, e₀, he₀, ν₁, H⟩ :=
    exists_analyticAt_and_norm_towerNewCoordC_apply_sub_fderiv_le_of_layer (ι := ι) (A := A) hL
  have hL0 : 0 < L := NeZero.pos L
  have hLr : (0 : ℝ) < L := Nat.cast_pos.2 hL0
  have hL1 : (1 : ℝ) ≤ L := Nat.one_le_cast.2 hL0
  have hM : 0 ≤ C₁ * e₀ + C₂ * e₀ ^ 2 :=
    add_nonneg (mul_nonneg hC₁ he₀.le) (mul_nonneg hC₂ (sq_nonneg _))
  refine ⟨α₀, hα₀, e₀ / L, div_pos he₀ hLr, C₁ * e₀ + C₂ * e₀ ^ 2, hM, ν₁,
    fun N K Mc _ hN ϱ Ω hΩ hϱ W α hα hαα hW κ _ S hS ↦ ?_⟩
  have hϱL : (L : ℝ) ≤ ϱ := by
    have hd : (0 : ℝ) ≤ Fintype.card ι := Nat.cast_nonneg _
    have h2 : (L : ℝ) ≤ 2 * (Fintype.card ι + 1) * L :=
      le_mul_of_one_le_left hLr.le (by linarith)
    exact h2.trans hϱ
  -- every retained row has a fine corner of layer `K - i`
  have hx₀ : ∀ (j : Fin (K + 1)) (b : retainedBonds L N K Ω j),
      ∃ x₀ : ι → ZMod (towerSize L N K), (x₀ = towerCorner L N K j b.1.site ∨
        x₀ = towerCorner L N K j (b.1.site + Pi.single b.1.dir 1)) ∧
        K - (j : ℕ) ≤ layer K Ω x₀ :=
    fun j b ↦ exists_towerCorner_le_layer_of_mem_retainedBonds hΩ b.2
  -- the ball of the scaled space lies in the cylinder of every retained row
  have hcyl : ∀ (j : Fin (K + 1)) (b : retainedBonds L N K Ω j) (Z : ScaledSup S),
      ‖Z‖ < e₀ / L →
      (L : ℝ) ^ (K - (j : ℕ)) * ‖fun l : LatticeLink (ι → ZMod (towerSize L N K)) ι ↦
          if towerIndex L N K j l.site ∈ ({b.1.site, b.1.site + Pi.single b.1.dir 1} : Finset _) ∧
            towerIndex L N K j (l.site + Pi.single l.dir 1) ∈
              ({b.1.site, b.1.site + Pi.single b.1.dir 1} : Finset _)
          then ScaledSup.toFun Z l else 0‖ < e₀ := by
    intro j b Z hZ
    have hs0 : (0 : ℝ) < (L : ℝ) ^ (K - (j : ℕ)) := pow_pos hLr _
    have hLZ : (L : ℝ) * ‖Z‖ < e₀ := by
      rw [lt_div_iff₀ hLr, mul_comm] at hZ
      exact hZ
    refine lt_of_le_of_lt ?_ hLZ
    refine (mul_le_mul_of_nonneg_left ?_ hs0.le).trans
      (mul_div_cancel₀ ((L : ℝ) * ‖Z‖) hs0.ne').le
    refine (pi_norm_le_iff_of_nonneg
      (div_nonneg (mul_nonneg hLr.le (norm_nonneg _)) hs0.le)).2 fun l ↦ ?_
    split_ifs with hl
    · have hsite : towerIndex L N K j l.site = b.1.site ∨
          towerIndex L N K j l.site = b.1.site + Pi.single b.1.dir 1 := by
        simpa only [Finset.mem_insert, Finset.mem_singleton] using hl.1
      have hlay := sub_le_layer_add_one_of_towerIndex_mem_retainedBonds hΩ hϱL b.2 hsite
      have hsl : (L : ℝ) ^ (K - (j : ℕ)) ≤ L * S.weight l := by
        calc (L : ℝ) ^ (K - (j : ℕ)) ≤ (L : ℝ) ^ (layer K Ω l.site + 1) :=
              pow_le_pow_right₀ hL1 hlay
          _ = L * layerScale L K Ω l.site := by
              rw [layerScale, pow_succ, mul_comm]
          _ ≤ L * S.weight l := mul_le_mul_of_nonneg_left (hS l) hLr.le
      rw [le_div_iff₀ hs0]
      calc ‖ScaledSup.toFun Z l‖ * (L : ℝ) ^ (K - (j : ℕ)) ≤
            ‖ScaledSup.toFun Z l‖ * (L * S.weight l) :=
            mul_le_mul_of_nonneg_left hsl (norm_nonneg _)
        _ = L * (S.weight l * ‖ScaledSup.toFun Z l‖) := by ring
        _ ≤ L * ‖Z‖ := mul_le_mul_of_nonneg_left (ScaledSup.weight_mul_norm_le Z l) hLr.le
    · rw [norm_zero]
      exact div_nonneg (mul_nonneg hLr.le (norm_nonneg _)) hs0.le
  -- the bound of a row from its linear part and its remainder
  have harith : ∀ (t : ℝ) (q d : A), t < e₀ → ‖d‖ ≤ C₁ * t → ‖q - d‖ ≤ C₂ * t ^ 2 → 0 ≤ t →
      ‖q‖ ≤ C₁ * e₀ + C₂ * e₀ ^ 2 := by
    intro t q d hte hd hqd ht0
    have h1 : C₁ * t ≤ C₁ * e₀ := mul_le_mul_of_nonneg_left hte.le hC₁
    have h2 : C₂ * t ^ 2 ≤ C₂ * e₀ ^ 2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht0 hte.le 2) hC₂
    have h3 : ‖q‖ ≤ ‖q - d‖ + ‖d‖ := by
      calc ‖q‖ = ‖(q - d) + d‖ := by rw [sub_add_cancel]
        _ ≤ ‖q - d‖ + ‖d‖ := norm_add_le _ _
    linarith
  have e : (⇑(ScaledSup.equiv S) : ScaledSup S →
      LatticeLink (ι → ZMod (towerSize L N K)) ι → A) = fun Z' ↦ ScaledSup.toFun Z' :=
    funext fun _ ↦ rfl
  refine ⟨fun Z hZ ↦ ?_, ?_, fun Z hZ ↦ ?_⟩
  · have h₂ := (ScaledSup.equiv S).analyticAt Z
    rw [e] at h₂
    unfold structureNewCoordC
    refine AnalyticAt.pi fun j ↦ AnalyticAt.pi fun b ↦ ?_
    obtain ⟨x₀, hx, hlay⟩ := hx₀ j b
    exact ((H N K hN K Ω (fun j _ hj ↦ hΩ.antitone j hj) ϱ hϱ hΩ.separated_of_one_le W α hα
      hαα j j.is_le b.1 x₀ hx hlay (fun p _ ↦ hW p)).2 (ScaledSup.toFun Z)
      (hcyl j b Z (mem_ball_zero_iff.1 hZ))).1.comp h₂
  · funext j b
    obtain ⟨x₀, hx, hlay⟩ := hx₀ j b
    exact (H N K hN K Ω (fun j _ hj ↦ hΩ.antitone j hj) ϱ hϱ hΩ.separated_of_one_le W α hα
      hαα j j.is_le b.1 x₀ hx hlay (fun p _ ↦ hW p)).1
  · have hZ' := mem_ball_zero_iff.1 hZ
    refine (pi_norm_le_iff_of_nonneg hM).2 fun j ↦ (pi_norm_le_iff_of_nonneg hM).2 fun b ↦ ?_
    obtain ⟨x₀, hx, hlay⟩ := hx₀ j b
    have hb := (H N K hN K Ω (fun j _ hj ↦ hΩ.antitone j hj) ϱ hϱ hΩ.separated_of_one_le W α hα
      hαα j j.is_le b.1 x₀ hx hlay (fun p _ ↦ hW p)).2 (ScaledSup.toFun Z) (hcyl j b Z hZ')
    exact harith _ (towerNewCoordC contourFamily W j (ScaledSup.toFun Z) b.1) _
      (hcyl j b Z hZ') hb.2.1 hb.2.2 (by positivity)

open scoped Matrix.Norms.L2Operator in
/-- **Joint witness of the hypotheses of
`exists_analyticOnNhd_structureNewCoordC_retainedBonds_of_layer`**: for every `α₀ > 0` (in
particular the theorem's), every torus base `N` (in particular `N ≥ ν₁`), depth `K`, side `Mc` and
separation `ϱ` (in particular `ϱ ≥ 2 (d + 1) L`): the geometry with every domain the whole torus (a
domain sequence; every site of layer `K`), a field `W` of `2 × 2` unitaries with every plaquette
within `α₀ ℓ(p)⁻² = α₀ L^{-2K}` of `1`, which is not flat (its plaquettes in the directions
`μ₀ < ν₀` are all `≠ 1`, `exists_const_plaquetteHolonomy_le_and_ne`), and the layered curl-aware
scaling `layerCurlScaling`, whose link weights are the layer scale.

Exercises: (i) premise satisfiability (all hypotheses jointly, at `α = α₀`, every `N`,
`S = layerCurlScaling`); (iii) the field is curved (the non-flatness conjunct). Not (ii). The
separation clause of the domain sequence holds vacuously here (one layer). -/
theorem structureNewCoordC_layer_witness {μ₀ ν₀ : ι} (hμν : μ₀ < ν₀) {L : ℕ} [NeZero L]
    (N K Mc : ℕ) [NeZero N] (ϱ : ℝ) {α₀ : ℝ} (hα₀ : 0 < α₀) :
    ∃ (Ω : ℕ → Finset (ι → ZMod (towerSize L N K)))
      (W : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary (Matrix (Fin 2) (Fin 2) ℂ)),
      IsDomainSequence L N K Mc ϱ Ω ∧
      (∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
        ‖((plaquetteHolonomy (Pi.single · 1) W p : unitary _) : Matrix (Fin 2) (Fin 2) ℂ) - 1‖ ≤
          α₀ / layerScale L K Ω p.site ^ 2) ∧
      (∀ l, layerScale L K Ω l.site ≤
        (layerCurlScaling (Matrix (Fin 2) (Fin 2) ℂ) L K N Ω).weight l) ∧
      ∀ x, plaquetteHolonomy (Pi.single · 1) W ⟨x, μ₀, ν₀, hμν⟩ ≠ 1 := by
  have hlay : ∀ x : ι → ZMod (towerSize L N K),
      layer K (fun _ ↦ (Finset.univ : Finset (ι → ZMod (towerSize L N K)))) x = K :=
    fun x ↦ Nat.findGreatest_eq (Finset.mem_univ x)
  have hls : ∀ x, layerScale L K
      (fun _ ↦ (Finset.univ : Finset (ι → ZMod (towerSize L N K)))) x = (L : ℝ) ^ K :=
    fun x ↦ by
      unfold layerScale
      rw [hlay]
  obtain ⟨W, h1, -, h3⟩ := exists_const_plaquetteHolonomy_le_and_ne
    (X := ι → ZMod (towerSize L N K)) (Pi.single · 1) hμν
    (η := α₀ / ((L : ℝ) ^ K) ^ 2)
    (div_pos hα₀ (pow_pos (pow_pos (Nat.cast_pos.2 (NeZero.pos L)) _) 2))
  refine ⟨fun _ ↦ Finset.univ, W,
    ⟨fun _ _ ↦ subset_rfl, fun _ _ _ y _ _ ↦ Finset.mem_univ y,
      fun _ _ x hx _ _ ↦ absurd (Finset.mem_univ x) hx⟩, fun p ↦ ?_,
    fun l ↦ (inv_inv (layerScale L K
      (fun _ ↦ (Finset.univ : Finset (ι → ZMod (towerSize L N K)))) l.site)).ge, h3⟩
  rw [hls]
  exact h1 p

open Filter Topology in
/-- Said first: the layer form of `exists_eventually_towerNewCoordC_apply_eq_coe_of_rect_plaquette`
(the carrier's continued row against its real row, CMP 99 (1985), 389, (3.13)), with the
hypotheses of `exists_norm_fderiv_towerNewCoordC_apply_sub_le_of_layer` (joint witness
`towerNewCoord_layer_witness`); on the scope `N ≥ ν₁`, with `F = contourFamily`.

**At a row of a layer the continued row is the real row near `0` on Hermitian fields.** For
`2 ≤ L` there are `α₀ > 0` and `ν₁`, depending on `d`, `L` and the algebra, such that under the
hypotheses of `exists_norm_fderiv_towerNewCoordC_apply_sub_le_of_layer` (the layer bound
`α ℓ(p)⁻²` on the plaquettes within `(d + 1) s` of a fine corner of layer at least `K - i`),
`towerNewCoordC … W i (fun l ↦ Y l) c = towerNewCoord … W i Y c` for the Hermitian fields `Y`
near `0`. Proof: the plaquettes of the rectangle of the two blocks are within `L² α s⁻²` of `1`
(`torusDist_towerCorner_add_le`, `div_layerScale_sq_le_of_torusDist_le`), and the rectangle form
applies with `a = L² α`. `α₀ = a₁ / L²`. -/
theorem exists_eventually_towerNewCoordC_apply_eq_coe_of_layer
    {L : ℕ} [NeZero L] (hL : 2 ≤ L) :
    ∃ α₀ > 0, ∃ ν₁ : ℕ, ∀ (N K : ℕ) [NeZero N], ν₁ ≤ N →
      ∀ (k : ℕ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))),
      (∀ j, 1 ≤ j → j < k → Ω (j + 1) ⊆ Ω j) → ∀ ϱ : ℝ, 2 * (Fintype.card ι + 1) * L ≤ ϱ →
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j <
        ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist x y : ℝ)) →
      ∀ (W : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) (α : ℝ), 0 ≤ α → α ≤ α₀ →
      ∀ (i : ℕ), i ≤ K → ∀ c : LatticeLink (ι → ZMod (towerSize L N i)) ι,
      ∀ x₀ : ι → ZMod (towerSize L N K), (x₀ = towerCorner L N K i c.site ∨
        x₀ = towerCorner L N K i (c.site + Pi.single c.dir 1)) → K - i ≤ layer k Ω x₀ →
      (∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
        torusDist x₀ p.site ≤ (Fintype.card ι + 1) * (L : ℝ) ^ (K - i) →
        ‖((plaquetteHolonomy (Pi.single · 1) W p : unitary A) : A) - 1‖ ≤
          α / layerScale L k Ω p.site ^ 2) →
      ∀ᶠ Y in 𝓝 (0 : FineField ι A L N K),
        towerNewCoordC contourFamily W i (fun l ↦ (Y l : A)) c =
          (towerNewCoord contourFamily W i Y c : A) := by
  obtain ⟨a₁, ha₁, ν₂, HR⟩ :=
    exists_eventually_towerNewCoordC_apply_eq_coe_of_rect_plaquette (ι := ι) (A := A) hL
  have hL0 : 0 < L := NeZero.pos L
  have hL1 : (1 : ℝ) ≤ L := Nat.one_le_cast.2 hL0
  refine ⟨a₁ / (L : ℝ) ^ 2, div_pos ha₁ (by positivity), ν₂,
    fun N K _ hN k Ω hΩ ϱ hϱ hsep W α hα hαα i hi c x₀ hx₀ hlay hU ↦ ?_⟩
  have hLα : (L : ℝ) ^ 2 * α ≤ a₁ := by
    rw [le_div_iff₀ (by positivity)] at hαα
    linarith
  -- the plaquettes of the rectangle of the two blocks are within `L² α s⁻²` of `1`
  have hs0 : (0 : ℝ) < (L : ℝ) ^ (K - i) := by positivity
  have hsx : (L : ℝ) ^ (K - i) ≤ layerScale L k Ω x₀ := pow_le_pow_right₀ hL1 hlay
  have hrect : ∀ (j : ι → ℕ) (μ ν : ι) (h : μ < ν),
      (∀ κ, j κ ≤ if κ = c.dir then 2 * L ^ (K - i) - 1 else L ^ (K - i) - 1) →
      j μ < (if μ = c.dir then 2 * L ^ (K - i) - 1 else L ^ (K - i) - 1) →
      j ν < (if ν = c.dir then 2 * L ^ (K - i) - 1 else L ^ (K - i) - 1) →
      ‖((plaquetteHolonomy (Pi.single · 1) W
        ⟨towerCorner L N K i c.site + fun κ ↦ (j κ : ZMod (towerSize L N K)), μ, ν, h⟩ :
          unitary A) : A) - 1‖ ≤ (L : ℝ) ^ 2 * α * (((L : ℝ) ^ (K - i))⁻¹) ^ 2 := by
    intro j μ ν h hj _ _
    have hd := torusDist_towerCorner_add_le hi c hx₀ j hj
    have hd' : torusDist x₀ (towerCorner L N K i c.site +
        fun κ ↦ (j κ : ZMod (towerSize L N K))) ≤
        ((Fintype.card ι : ℝ) + 1) * layerScale L k Ω x₀ :=
      hd.trans (mul_le_mul_of_nonneg_left hsx (by positivity))
    refine (hU ⟨towerCorner L N K i c.site + fun κ ↦ (j κ : ZMod (towerSize L N K)), μ, ν, h⟩
      hd).trans ?_
    have hg := div_layerScale_sq_le_of_torusDist_le (by omega) hΩ hsep
      (r := (Fintype.card ι : ℝ) + 1) (by positivity) (by linarith) hd' hα
    refine hg.trans ?_
    have h1 : (layerScale L k Ω x₀)⁻¹ ≤ ((L : ℝ) ^ (K - i))⁻¹ := inv_anti₀ hs0 hsx
    have h2 : ((layerScale L k Ω x₀)⁻¹) ^ 2 ≤ (((L : ℝ) ^ (K - i))⁻¹) ^ 2 :=
      pow_le_pow_left₀ (inv_nonneg.2 (hs0.le.trans hsx)) h1 2
    calc (L : ℝ) ^ 2 * α / layerScale L k Ω x₀ ^ 2 =
          (L : ℝ) ^ 2 * α * ((layerScale L k Ω x₀)⁻¹) ^ 2 := by rw [inv_pow, div_eq_mul_inv]
      _ ≤ _ := mul_le_mul_of_nonneg_left h2 (by positivity)
  exact HR N K hN W ((L : ℝ) ^ 2 * α) (by positivity) hLα i hi c hrect

open Filter Topology in
/-- Said first: a READING of T. Bałaban, CMP 102 (1985), 277, (44) (PDF p. 285: the linear part
of `Q_j(ηA)` is `Lʲη Q_j A`) with CMP 99 (1985), 389, (3.14)–(3.15) (p. 393: that linear part is
the block-sum average `Q^B_j(U₀)`, unnormalised here), at the carrier's continued rows of the
retained bonds of a domain sequence, at a background with the layer bound
`‖W(∂p) - 1‖ ≤ α ℓ(p)⁻²` on every plaquette, on the space of every scaling `S` of the fields; on the
scope `N ≥ ν₁` and separation `ϱ ≥ ϱ₀`, with `F = contourFamily`. The layered counterpart of
`exists_fderiv_structureNewCoordC_layer` (backgrounds whose loops of every level are near `1`).

**The derivative at `0` of the chart of the retained rows at a background with the layer bound is
the block-sum average.** For `2 ≤ L` there are `α₀ > 0`, `ν₁` and `ϱ₀`, depending on `d`, `L` and
the algebra, such that for every torus base `N ≥ ν₁`, depth `K`, domain sequence `Ω` with
separation `ϱ ≥ ϱ₀`, background `W` with `‖W(∂p) - 1‖ ≤ α ℓ(p)⁻²`, `0 ≤ α ≤ α₀`, scaling `S` and
field `B`: `Φ′(0) B (j, b) = Q^B_j(W)(ℜ B)(b) + i Q^B_j(W)(ℑ B)(b)`,
`Φ = structureNewCoordC contourFamily W (retainedBonds …)` on `ScaledSup S`. Proof: every row is
differentiable at `0` (`exists_norm_fderiv_towerNewCoordC_apply_sub_le_of_layer` at a fine corner of
its layer, `exists_towerCorner_le_layer_of_mem_retainedBonds`); near `0` it is the real row on
Hermitian fields (`exists_eventually_towerNewCoordC_apply_eq_coe_of_layer`), whose derivative at
`0` is the row of the block-sum average (`exists_hasFDerivAt_towerNewCoord_apply_of_isLevelBond` at
the bond of the levels of the row, `isLevelBond_towerCorner_of_mem_retainedBonds`); the two
derivatives agree on Hermitian directions (`HasFDerivAt.unique`) and `ℂ`-linearity gives every
direction. -/
theorem exists_fderiv_structureNewCoordC_eq_towerBlockSumAverage_of_layer
    [FiniteDimensional ℂ A] {L : ℕ} [NeZero L] (hL : 2 ≤ L) :
    ∃ α₀ > 0, ∃ ν₁ : ℕ, ∃ ϱ₀ : ℝ, ∀ (N K Mc : ℕ) [NeZero N], ν₁ ≤ N →
      ∀ (ϱ : ℝ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))), IsDomainSequence L N K Mc ϱ Ω →
      ϱ₀ ≤ ϱ →
      ∀ (W : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) (α : ℝ), 0 ≤ α → α ≤ α₀ →
      (∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
        ‖((plaquetteHolonomy (Pi.single · 1) W p : unitary A) : A) - 1‖ ≤
          α / layerScale L K Ω p.site ^ 2) →
      ∀ (κ : Type*) [Fintype κ]
        (S : ScaledSupData ℂ (LatticeLink (ι → ZMod (towerSize L N K)) ι) κ A)
        (B : ScaledSup S),
      fderiv ℂ (fun Z : ScaledSup S ↦
          structureNewCoordC contourFamily W (retainedBonds L N K Ω) (ScaledSup.toFun Z)) 0 B =
        fun (j : Fin (K + 1)) (b : retainedBonds L N K Ω j) ↦
          (towerBlockSumAverage contourFamily W j
              (fun l ↦ realPart (ScaledSup.toFun B l)) b.1 : A) +
            Complex.I • (towerBlockSumAverage contourFamily W j
              (fun l ↦ imaginaryPart (ScaledSup.toFun B l)) b.1 : A) := by
  obtain ⟨α₂, hα₂, _C₁, -, _C₃, -, e₀, he₀, ν₂, H2⟩ :=
    exists_norm_fderiv_towerNewCoordC_apply_sub_le_of_layer (ι := ι) (A := A) hL
  obtain ⟨α₃, hα₃, ν₃, H3⟩ :=
    exists_eventually_towerNewCoordC_apply_eq_coe_of_layer (ι := ι) (A := A) hL
  obtain ⟨r, hr, HD⟩ :=
    Multiscale.exists_hasFDerivAt_towerNewCoord_apply_of_isLevelBond (ι := ι) (A := A) hL
  have hL0 : 0 < L := NeZero.pos L
  obtain ⟨Cπ, hCπ⟩ : ∃ Cπ : ℝ,
      Cπ = 432 * (Real.pi * (Fintype.card ι + 1) * (2 * Fintype.card ι + 3)) ^ 2 := ⟨_, rfl⟩
  have hCπ0 : 0 ≤ Cπ := by rw [hCπ]; positivity
  obtain ⟨D8, hD8⟩ : ∃ D8 : ℝ, D8 = 8 * ((Fintype.card ι : ℝ) + 1) ^ 2 := ⟨_, rfl⟩
  have hD80 : 0 ≤ D8 := by rw [hD8]; positivity
  have hmul : ∀ X Y e : ℝ, 0 ≤ X → 0 ≤ Y → 0 ≤ e → e ≤ Y / (X + 1) → X * e ≤ Y := by
    intro X Y e hX hY he h
    have h1 : e * (X + 1) ≤ Y := (le_div_iff₀ (by linarith)).1 h
    nlinarith
  have hX1 : 0 ≤ Cπ * (L : ℝ) ^ 2 := mul_nonneg hCπ0 (sq_nonneg _)
  have hX2 : 0 ≤ D8 * (L : ℝ) ^ 2 := mul_nonneg hD80 (sq_nonneg _)
  have hpos1 : 0 < 1 / 3 / (Cπ * (L : ℝ) ^ 2 + 1) := div_pos (by norm_num) (by linarith)
  have hpos2 : 0 < r / 2 / (D8 * (L : ℝ) ^ 2 + 1) := div_pos (half_pos hr) (by linarith)
  refine ⟨min (min α₂ α₃) (min (1 / 3 / (Cπ * (L : ℝ) ^ 2 + 1)) (r / 2 / (D8 * (L : ℝ) ^ 2 + 1))),
    lt_min (lt_min hα₂ hα₃) (lt_min hpos1 hpos2),
    max (max ν₂ ν₃) (2 * ((2 * Fintype.card ι + 3) * L + 1)),
    max (2 * (Fintype.card ι + 1) * L)
      ((((Fintype.card ι : ℝ) + 1) * (3 * ((Fintype.card ι + 1 : ℕ) : ℝ) + 5 * L + 2) + 1) * L),
    fun N K Mc _ hN ϱ Ω hΩ hϱ W α hα hαα hW κ _ S B ↦ ?_⟩
  have hα2 : α ≤ α₂ := hαα.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hα3 : α ≤ α₃ := hαα.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hαC : α ≤ 1 / 3 / (Cπ * (L : ℝ) ^ 2 + 1) :=
    hαα.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hαD : α ≤ r / 2 / (D8 * (L : ℝ) ^ 2 + 1) :=
    hαα.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hC1 : 432 * (Real.pi * (Fintype.card ι + 1) * (2 * Fintype.card ι + 3)) ^ 2 *
      ((L : ℝ) ^ 2 * α) ≤ 1 / 3 := by
    rw [← hCπ, ← mul_assoc]
    exact hmul _ _ _ hX1 (by norm_num) hα hαC
  have hC2 : 8 * ((Fintype.card ι : ℝ) + 1) ^ 2 * ((L : ℝ) ^ 2 * α) < r := by
    rw [← hD8, ← mul_assoc]
    exact (hmul _ _ _ hX2 (by linarith) hα hαD).trans_lt (half_lt_self hr)
  have hvol : 2 * ((2 * Fintype.card ι + 3) * L + 1) ≤ L * N :=
    (le_of_max_le_right hN).trans (Nat.le_mul_of_pos_left N hL0)
  have hN2 : ν₂ ≤ N := (le_max_left _ _).trans ((le_max_left _ _).trans hN)
  have hN3 : ν₃ ≤ N := (le_max_right _ _).trans ((le_max_left _ _).trans hN)
  have hϱ1 : 2 * (Fintype.card ι + 1) * L ≤ ϱ := (le_max_left _ _).trans hϱ
  have hϱ2 : (((Fintype.card ι : ℝ) + 1) * (3 * ((Fintype.card ι + 1 : ℕ) : ℝ) + 5 * L + 2) +
      1) * L ≤ ϱ := (le_max_right _ _).trans hϱ
  have hnest : ∀ j, 1 ≤ j → j < K → Ω (j + 1) ⊆ Ω j := fun j _ hj ↦ hΩ.antitone j hj
  -- every retained row: differentiable at `0`, with the block-sum average as its derivative
  have hrow : ∀ (j : Fin (K + 1)) (b : retainedBonds L N K Ω j),
      DifferentiableAt ℂ (fun x ↦ towerNewCoordC contourFamily W j x b.1) 0 ∧
      ∀ Y : FineField ι A L N K,
        fderiv ℂ (fun x ↦ towerNewCoordC contourFamily W j x b.1) 0 (fun l ↦ (Y l : A)) =
          (towerBlockSumAverage contourFamily W j Y b.1 : A) := by
    intro j b
    have hjK : (j : ℕ) ≤ K := Nat.le_of_lt_succ j.2
    obtain ⟨x₀, hx, hlay⟩ := exists_towerCorner_le_layer_of_mem_retainedBonds hΩ b.2
    have hU : ∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
        torusDist x₀ p.site ≤ (Fintype.card ι + 1) * (L : ℝ) ^ (K - (j : ℕ)) →
        ‖((plaquetteHolonomy (Pi.single · 1) W p : unitary A) : A) - 1‖ ≤
          α / layerScale L K Ω p.site ^ 2 := fun p _ ↦ hW p
    have hz : (fun l : LatticeLink (ι → ZMod (towerSize L N K)) ι ↦
        if towerIndex L N K j l.site ∈ ({b.1.site, b.1.site + Pi.single b.1.dir 1} : Finset _) ∧
          towerIndex L N K j (l.site + Pi.single l.dir 1) ∈
            ({b.1.site, b.1.site + Pi.single b.1.dir 1} : Finset _)
        then (0 : LatticeLink (ι → ZMod (towerSize L N K)) ι → A) l else 0) = 0 :=
      funext fun l ↦ by simp
    have hd0 : DifferentiableAt ℂ (fun x ↦ towerNewCoordC contourFamily W j x b.1) 0 :=
      ((H2 N K hN2 K Ω hnest ϱ hϱ1 hΩ.separated_of_one_le W α hα hα2 j hjK b.1 x₀ hx hlay
        hU).2 0 (by rw [hz, norm_zero, mul_zero]; exact he₀)).1
    have hev := H3 N K hN3 K Ω hnest ϱ hϱ1 hΩ.separated_of_one_le W α hα hα3 j hjK b.1 x₀ hx
      hlay hU
    obtain ⟨f, hf, hfY⟩ := HD N K hvol hnest hΩ.separated_of_one_le W hα hW (le_refl _) hC1 hC2
      isContourChoice_contourFamily (le_refl _) hϱ2 (Nat.sub_le K j)
      (isLevelBond_towerCorner_of_mem_retainedBonds hΩ b.2)
    have hKj : K - (K - (j : ℕ)) = j := Nat.sub_sub_self hjK
    rw [hKj, towerIndex_towerCorner hjK] at hf hfY
    obtain ⟨ιF, hιF⟩ : ∃ ιF : FineField ι A L N K →L[ℝ]
        LatticeLink (ι → ZMod (towerSize L N K)) ι → A, ∀ Y l, ιF Y l = (Y l : A) :=
      ⟨ContinuousLinearMap.pi fun l ↦ ((selfAdjoint.submodule ℝ A).subtypeL :
        selfAdjoint A →L[ℝ] A).comp (ContinuousLinearMap.proj l), fun _ _ ↦ rfl⟩
    have hιF' : ∀ Y, ιF Y = fun l ↦ (Y l : A) := fun Y ↦ funext (hιF Y)
    have hQ : HasFDerivAt (fun x ↦ towerNewCoordC contourFamily W j x b.1)
        ((fderiv ℂ (fun x ↦ towerNewCoordC contourFamily W j x b.1) 0).restrictScalars ℝ)
        (ιF 0) := by
      rw [map_zero]
      exact hd0.hasFDerivAt.restrictScalars ℝ
    have h1 := hQ.comp (0 : FineField ι A L N K) ιF.hasFDerivAt
    have h2 : HasFDerivAt (fun Y : FineField ι A L N K ↦
        ((towerNewCoord contourFamily W j Y b.1 : selfAdjoint A) : A))
        (((selfAdjoint.submodule ℝ A).subtypeL : selfAdjoint A →L[ℝ] A).comp f) 0 :=
      ((selfAdjoint.submodule ℝ A).subtypeL : selfAdjoint A →L[ℝ] A).hasFDerivAt.comp
        (0 : FineField ι A L N K) hf
    have h3 : (fun Y : FineField ι A L N K ↦
        ((towerNewCoord contourFamily W j Y b.1 : selfAdjoint A) : A)) =ᶠ[𝓝 0]
        ((fun x ↦ towerNewCoordC contourFamily W j x b.1) ∘ ιF) :=
      hev.mono fun Y hY ↦ by
        simp only [Function.comp_apply, hιF' Y]
        exact hY.symm
    have huniq := (h2.congr_of_eventuallyEq h3.symm).unique h1
    refine ⟨hd0, fun Y ↦ ?_⟩
    rw [← hιF' Y]
    exact (DFunLike.congr_fun huniq Y).symm.trans (congrArg Subtype.val (hfY Y))
  -- the chart
  have hj : ∀ (j : Fin (K + 1)) (b : retainedBonds L N K Ω j), HasFDerivAt
      (fun Z : ScaledSup S ↦ towerNewCoordC contourFamily W j (ScaledSup.toFun Z) b.1)
      ((fderiv ℂ (fun x ↦ towerNewCoordC contourFamily W j x b.1) 0).comp
        (ScaledSup.equiv S : ScaledSup S →L[ℂ] LatticeLink (ι → ZMod (towerSize L N K)) ι → A))
      0 := by
    intro j b
    have h1 : HasFDerivAt (fun x ↦ towerNewCoordC contourFamily W j x b.1)
        (fderiv ℂ (fun x ↦ towerNewCoordC contourFamily W j x b.1) 0)
        ((ScaledSup.equiv S : ScaledSup S →L[ℂ]
          LatticeLink (ι → ZMod (towerSize L N K)) ι → A) 0) := by
      rw [map_zero]
      exact (hrow j b).1.hasFDerivAt
    exact h1.comp 0 (ScaledSup.equiv S : ScaledSup S →L[ℂ]
      LatticeLink (ι → ZMod (towerSize L N K)) ι → A).hasFDerivAt
  have hΦ := hasFDerivAt_pi.2 fun j ↦ hasFDerivAt_pi.2 fun b ↦ hj j b
  unfold structureNewCoordC
  rw [hΦ.fderiv]
  funext j b
  simp only [ContinuousLinearMap.pi_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.coe_coe, ScaledSup.equiv_apply]
  have hdec : ScaledSup.toFun B =
      (fun l ↦ ((realPart (ScaledSup.toFun B l) : selfAdjoint A) : A)) +
        Complex.I • fun l ↦ ((imaginaryPart (ScaledSup.toFun B l) : selfAdjoint A) : A) := by
    funext l
    simp only [Pi.add_apply, Pi.smul_apply, realPart_add_I_smul_imaginaryPart]
  conv_lhs => rw [hdec, map_add, map_smul]
  rw [(hrow j b).2, (hrow j b).2]

/-- Said first: a REDUCTION of the clauses of T. Bałaban, CMP 102 (1985), 277, Proposition 3
(PDF p. 289) other than the bound (73), at the chart of the retained rows at a background with the
layer bound `‖W(∂p) - 1‖ ≤ α ℓ(p)⁻²`, to the two properties of `H` named first: (45)
(`L^j η Q_j H B = B` on `Λ_j`, here in the carrier's unnormalised form: the block-sum average of the
real and imaginary parts of `H w` is `w` on every retained row) and (46) (`‖H‖ ≤ η`). No instance
of `H` at a background other than `1` is cited here: the operator `H` of the print (the minimiser
of `½ ⟨A, ΔA⟩` under the constraints, PDF p. 285) at `W` is owed by its construction. On every
scaled space whose link weights are at least the layer scale; on the scope `N ≥ ν₁`, separation
`ϱ ≥ ϱ₀`, with `F = contourFamily`. WEAKER THAN THE PRINT: the radius
`b = min (ρc / 8) (1 / (4 K η + 1))`, `K = 24 M / ρc²`, stands for "`ε₃` sufficiently small"; the
range is shown for the radii `9 c` and `36 c` with `36 c ≤ β / 2`.

**The linearising map at the chart of a background with the layer bound.** For `2 ≤ L` there are
`α₀ > 0`, `ρc > 0`, `M ≥ 0`, `ν₁` and `ϱ₀`, depending on `d`, `L` and the algebra, such that for
every tower, domain sequence, background and scaled space as in
`exists_analyticOnNhd_structureNewCoordC_retainedBonds_of_layer` and every `H` with (45) and (46)
as above, `D = linearizingMap (Φ - Φ′(0)) H` is holomorphic on the ball of radius `b`, there
`Φ(B − H D(B)) = Φ′(0) B` ((48)) and `‖D(B)‖ ≤ 2 K ‖B‖²` ((55)), and every `A₀` with
`‖A₀‖ < 9 c` is `A′ − H D(A′)` for exactly one `A′` with `‖A′‖ ≤ 36 c`. Proof: the chart is
holomorphic and bounded on a ball and zero at `0`
(`exists_analyticOnNhd_structureNewCoordC_retainedBonds_of_layer`), its derivative at `0` is the
block-sum average (`exists_fderiv_structureNewCoordC_eq_towerBlockSumAverage_of_layer`), so (45)
gives `Φ′(0) H = 1`; then `linearizingMap_spec_of_fderiv` and
`exists_unique_sub_linearizingMap_eq_of_fderiv`. -/
theorem exists_linearizingMap_spec_structureNewCoordC_of_layer
    [FiniteDimensional ℂ A] {L : ℕ} [NeZero L] (hL : 2 ≤ L) :
    ∃ α₀ > 0, ∃ ρc > 0, ∃ M ≥ 0, ∃ ν₁ : ℕ, ∃ ϱ₀ : ℝ, ∀ (N K Mc : ℕ) [NeZero N], ν₁ ≤ N →
      ∀ (ϱ : ℝ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))), IsDomainSequence L N K Mc ϱ Ω →
      ϱ₀ ≤ ϱ →
      ∀ (W : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) (α : ℝ), 0 ≤ α → α ≤ α₀ →
      (∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
        ‖((plaquetteHolonomy (Pi.single · 1) W p : unitary A) : A) - 1‖ ≤
          α / layerScale L K Ω p.site ^ 2) →
      ∀ (κ : Type*) [Fintype κ]
        (S : ScaledSupData ℂ (LatticeLink (ι → ZMod (towerSize L N K)) ι) κ A),
      (∀ l, layerScale L K Ω l.site ≤ S.weight l) →
      ∀ (H : ((j : Fin (K + 1)) → retainedBonds L N K Ω j → A) →L[ℂ] ScaledSup S) (η : ℝ),
      (∀ (w : (j : Fin (K + 1)) → retainedBonds L N K Ω j → A) (j : Fin (K + 1))
        (b : retainedBonds L N K Ω j),
        (towerBlockSumAverage contourFamily W j
            (fun l ↦ realPart (ScaledSup.toFun (H w) l)) b.1 : A) +
          Complex.I • (towerBlockSumAverage contourFamily W j
            (fun l ↦ imaginaryPart (ScaledSup.toFun (H w) l)) b.1 : A) = w j b) →
      ‖H‖ ≤ η →
      let Φ : ScaledSup S → (j : Fin (K + 1)) → retainedBonds L N K Ω j → A := fun Z ↦
        structureNewCoordC contourFamily W (retainedBonds L N K Ω) (ScaledSup.toFun Z)
      let D := linearizingMap (fun z ↦ Φ z - fderiv ℂ Φ 0 z) H
      AnalyticOnNhd ℂ D (ball 0 (min (ρc / 8) (1 / (4 * (24 * M / ρc ^ 2) * η + 1)))) ∧
      (∀ B ∈ ball (0 : ScaledSup S) (min (ρc / 8) (1 / (4 * (24 * M / ρc ^ 2) * η + 1))),
        Φ (B - H (D B)) = fderiv ℂ Φ 0 B ∧ ‖D B‖ ≤ 2 * (24 * M / ρc ^ 2) * ‖B‖ ^ 2) ∧
      ∀ c : ℝ, 36 * c ≤ min (min (ρc / 8) (1 / (4 * (24 * M / ρc ^ 2) * η + 1)))
          (1 / (4 * η * (2 * (24 * M / ρc ^ 2)) + 1)) / 2 →
        ∀ A₀ : ScaledSup S, ‖A₀‖ < 9 * c →
        ∃ A', ‖A'‖ < 36 * c ∧ A' - H (D A') = A₀ ∧
          ∀ A'' : ScaledSup S, ‖A''‖ ≤ 36 * c → A'' - H (D A'') = A₀ → A'' = A' := by
  obtain ⟨α₄, hα₄, ρ, hρ, M, hM, ν₄, H4⟩ :=
    exists_analyticOnNhd_structureNewCoordC_retainedBonds_of_layer (ι := ι) (A := A) hL
  obtain ⟨α₆, hα₆, ν₆, ϱ₆, H6⟩ :=
    exists_fderiv_structureNewCoordC_eq_towerBlockSumAverage_of_layer (ι := ι) (A := A) hL
  refine ⟨min α₄ α₆, lt_min hα₄ hα₆, ρ, hρ, M, hM, max ν₄ ν₆,
    max (2 * (Fintype.card ι + 1) * L) ϱ₆,
    fun N K Mc _ hN ϱ Ω hΩ hϱ W α hα hαα hW κ _ S hS H η hH hη ↦ ?_⟩
  intro Φ D
  obtain ⟨han, h0, hbd⟩ := H4 N K Mc (le_of_max_le_left hN) ϱ Ω hΩ ((le_max_left _ _).trans hϱ)
    W α hα (hαα.trans (min_le_left _ _)) hW κ S hS
  have hFh : ∀ w, fderiv ℂ Φ 0 (H w) = w := fun w ↦
    (H6 N K Mc (le_of_max_le_right hN) ϱ Ω hΩ ((le_max_right _ _).trans hϱ) W α hα
      (hαα.trans (min_le_right _ _)) hW κ S (H w)).trans
      (funext fun j ↦ funext fun b ↦ hH w j b)
  have hΦ0 : Φ 0 = 0 := h0
  obtain ⟨hDan, hD⟩ := linearizingMap_spec_of_fderiv (F := Φ) H hρ han hbd hΦ0 hFh hη
  exact ⟨hDan, fun B hB ↦ ⟨(hD B hB).1, (hD B hB).2.1⟩, fun c hc A₀ hA₀ ↦
    exists_unique_sub_linearizingMap_eq_of_fderiv (F := Φ) H hρ han hbd hΦ0 hFh hη hc hA₀⟩

/-- **Joint witness of the hypotheses of `exists_linearizingMap_spec_structureNewCoordC_of_layer`
at the flat background.** There are `η ≥ 0` and `ϱ₁`, depending on `d`, `L` and the algebra, such
that for every separation `ϱ ≥ ϱ₁` (in particular `ϱ ≥ max ϱ₀ ϱ₁` for the `ϱ₀` of that theorem),
every torus base `N` (in particular `N ≥ ν₁`), depth `K` and side `Mc`: the whole torus is a domain
sequence and a complete axial order exists; and for every domain sequence `Ω`, every `α ≥ 0` (in
particular `α = 0 ≤ α₀`) and every complete axial order `o`, the hypotheses of that theorem hold
together at the background `W = 1`, the space `S = layerCurlScaling` and the flat variational
`H = towerFlatVariationalH A L K N Ω o`: the layer bound of the plaquettes (every plaquette of `1`
is `1`), the link weights of `S` are the layer scale, the block-sum average of the real and
imaginary parts of `H w` is `w` on every retained row ((45), CMP 102b, PDF p. 285:
`exists_rightInverse_towerFlatVariationalH` with `fderiv_structureNewCoordC_one_layer`) and
`‖H‖ ≤ η` ((46)).

Exercises: (i) premise satisfiability, in the flat regime `W = 1` only (all hypotheses jointly, at
every `N`, every `α ≥ 0` and every `ϱ ≥ ϱ₁`; the regime-dependent hypotheses `N ≥ ν₁`, `ϱ ≥ ϱ₀`,
`α ≤ α₀` are covered by "every"). Not (ii). Not (iii): the background is flat. At a background
`W ≠ 1` the hypothesis on `H` is the property (45), (46) of the operator `H` of the print at `W`,
owed by its construction: no witness of it at `W ≠ 1` is given here. -/
theorem structureNewCoordC_layer_towerFlatVariationalH_witness [Nonempty ι]
    [FiniteDimensional ℂ A] {L : ℕ} [NeZero L] (hL : 2 ≤ L) :
    ∃ η ≥ 0, ∃ ϱ₁ : ℝ, ∀ ϱ : ℝ, ϱ₁ ≤ ϱ → ∀ (N K Mc : ℕ) [NeZero N],
      IsDomainSequence L N K Mc ϱ (fun _ ↦ (Finset.univ : Finset (ι → ZMod (towerSize L N K)))) ∧
      (∃ o : List ι, o.Nodup ∧ ∀ μ, μ ∈ o) ∧
      ∀ (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))), IsDomainSequence L N K Mc ϱ Ω →
      ∀ (α : ℝ), 0 ≤ α → ∀ o : List ι, o.Nodup → (∀ μ, μ ∈ o) →
      (∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
        ‖((plaquetteHolonomy (Pi.single · 1)
            (1 : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) p : unitary A) : A) -
            1‖ ≤ α / layerScale L K Ω p.site ^ 2) ∧
      (∀ l, layerScale L K Ω l.site ≤ (layerCurlScaling A L K N Ω).weight l) ∧
      (∀ (w : (j : Fin (K + 1)) → retainedBonds L N K Ω j → A) (j : Fin (K + 1))
        (b : retainedBonds L N K Ω j),
        (towerBlockSumAverage contourFamily
            (1 : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) j
            (fun l ↦ realPart (ScaledSup.toFun (towerFlatVariationalH A L K N Ω o w) l)) b.1 :
              A) +
          Complex.I • (towerBlockSumAverage contourFamily
            (1 : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) j
            (fun l ↦ imaginaryPart (ScaledSup.toFun (towerFlatVariationalH A L K N Ω o w) l))
              b.1 : A) = w j b) ∧
      ‖towerFlatVariationalH A L K N Ω o‖ ≤ η := by
  obtain ⟨η', ϱ₁, hη', Hri⟩ := exists_rightInverse_towerFlatVariationalH (ι := ι) A L hL
  refine ⟨η', hη', ϱ₁, fun ϱ hϱ N K Mc _ ↦ ⟨⟨fun _ _ ↦ subset_rfl,
    fun _ _ _ y _ _ ↦ Finset.mem_univ y, fun _ _ x hx _ _ ↦ absurd (Finset.mem_univ x) hx⟩,
    ⟨Finset.univ.toList, Finset.nodup_toList _, fun μ ↦ Finset.mem_toList.2 (Finset.mem_univ μ)⟩,
    fun Ω hΩ α hα o ho ho' ↦ ?_⟩⟩
  obtain ⟨hri, -, hHn⟩ := Hri ϱ hϱ N K Mc Ω hΩ o ho ho'
  refine ⟨fun p ↦ ?_, fun l ↦ (inv_inv (layerScale L K Ω l.site)).ge, fun w j b ↦ ?_, hHn⟩
  · have h1 : plaquetteHolonomy (Pi.single · 1)
        (1 : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) p = 1 := by
      simp [plaquetteHolonomy, squareHolonomy]
    rw [h1, OneMemClass.coe_one, sub_self, norm_zero]
    exact div_nonneg hα (sq_nonneg _)
  · exact congrFun (congrFun ((fderiv_structureNewCoordC_one_layer A contourFamily N K Ω
      (retainedBonds L N K Ω) (towerFlatVariationalH A L K N Ω o w)).symm.trans (hri w)) j) b

/-- **The scale of the base site of a link is at most the scale of its layer** (T. Bałaban, CMP 102
(1985), 277, PDF p. 286: `|A|_{(-1)} = sup_j L^j η sup_{Ω_j} |A|`, a bond lying in `Ω_j` iff it
has an end point in `Ω_j`, p. 277): `ℓ(l₋) = L^{j(l₋)} ≤ L^{j(l)}`, `j(l)` the layer of the link
(`linkLayer`, the larger layer of its end points). This is the hypothesis on the link weights of the
statements on every scaled space, at the weights `L^{j(l)}` of the configuration norm in the
fine-field variable. -/
theorem layerScale_le_pow_linkLayer {L n : ℕ} (hL : 0 < L) (k : ℕ)
    (Ω : ℕ → Finset (ι → ZMod n)) (l : LatticeLink (ι → ZMod n) ι) :
    layerScale L k Ω l.site ≤
      (L : ℝ) ^ linkLayer (fun μ ↦ (Pi.single μ 1 : ι → ZMod n)) k Ω l :=
  pow_le_pow_right₀ (Nat.one_le_cast.2 hL) (le_max_left _ _)

omit [LinearOrder ι] in
/-- **The configuration norm of the print in the fine-field variable** (T. Bałaban, CMP 102 (1985),
277, (43), PDF p. 285, and (115), p. 294: `max {|A|_{(-1)}, |∇A|_{(-2)}}` at the spacing `η`): for
`η > 0`, a layer function `j` on the links and a background `W`, the covariant jet norm
(`covariantGradScaling`, forward covariant differences at the unit step) of the fine field `η A` at
the weights `L^{j(l)}`, `L^{2 j(l)}` equals that of `A` at the weights `η L^{j(l)}`, `η L^{2 j(l)}`
of `norm_ofFun_covariantGradScaling_le_iff_spacing`: `A ↦ η A` carries the configuration norm at
the spacing `η` isometrically to the covariant jet norm at the weights `L^j`, `L^{2j}` on the fine
fields (`norm_smul`, `norm_ofFun_covariantGradScaling_const_mul`). -/
theorem norm_ofFun_covariantGradScaling_pow_ofReal_smul {X : Type*} [AddCommGroup X] [Fintype X]
    (e : ι → X) {L : ℕ} (hL : 0 < L) {η : ℝ} (hη : 0 < η) (j : LatticeLink X ι → ℕ)
    (W : LatticeLink X ι → unitary A) (Y : LatticeLink X ι → A) :
    ‖ScaledSup.ofFun (covariantGradScaling e W (fun l ↦ (L : ℝ) ^ j l)
        (fun _ ↦ pow_pos (Nat.cast_pos.2 hL) _) (fun d ↦ ((L : ℝ) ^ j d.1) ^ 2)
        (fun _ ↦ sq_nonneg _)) ((η : ℂ) • Y)‖ =
      ‖ScaledSup.ofFun (covariantGradScaling e W (fun l ↦ η * (L : ℝ) ^ j l)
        (fun _ ↦ mul_pos hη (pow_pos (Nat.cast_pos.2 hL) _))
        (fun d ↦ η * ((L : ℝ) ^ j d.1) ^ 2) (fun _ ↦ mul_nonneg hη.le (sq_nonneg _))) Y‖ := by
  have h := norm_smul (η : ℂ) (ScaledSup.ofFun (covariantGradScaling e W
    (fun l ↦ (L : ℝ) ^ j l) (fun _ ↦ pow_pos (Nat.cast_pos.2 hL) _)
    (fun d ↦ ((L : ℝ) ^ j d.1) ^ 2) (fun _ ↦ sq_nonneg _)) Y)
  rw [Complex.norm_of_nonneg hη.le] at h
  exact h.trans (norm_ofFun_covariantGradScaling_const_mul e W hη (w := fun l ↦ (L : ℝ) ^ j l)
    (w' := fun d ↦ ((L : ℝ) ^ j d.1) ^ 2) (fun _ ↦ pow_pos (Nat.cast_pos.2 hL) _)
    (fun _ ↦ sq_nonneg _) Y).symm

omit [LinearOrder ι] in
/-- **The balls of the configuration norm of the print in the fine-field variable** (T. Bałaban,
CMP 102 (1985), 277, (43), PDF p. 285, (115), p. 294): for `0 ≤ C`, the fine field `η A` has
covariant jet norm at most `C` at the weights `L^{j(l)}`, `L^{2 j(l)}` iff `L^{j(l)} η ‖A(l)‖ ≤ C`
and `(L^{j(l)} η)² ‖(∇^η_{W,ν} A)(l)‖ ≤ C` for every link `l` and direction `ν`, with
`∇^η = η⁻¹ ∇¹` the covariant difference at the spacing `η` (`covariantGrad`): the print's bound
`X(A) ≤ C` with the physical spacing `s_j = L^j η`
(`norm_ofFun_covariantGradScaling_pow_ofReal_smul`,
`norm_ofFun_covariantGradScaling_le_iff_spacing`). At `j = linkLayer` the difference at a link is
read at the layer of the link. -/
theorem norm_ofFun_covariantGradScaling_pow_ofReal_smul_le_iff {X : Type*} [AddCommGroup X]
    [Fintype X] (e : ι → X) {L : ℕ} (hL : 0 < L) {η : ℝ} (hη : 0 < η)
    (j : LatticeLink X ι → ℕ) (W : LatticeLink X ι → unitary A) (Y : LatticeLink X ι → A) {C : ℝ}
    (hC : 0 ≤ C) :
    ‖ScaledSup.ofFun (covariantGradScaling e W (fun l ↦ (L : ℝ) ^ j l)
        (fun _ ↦ pow_pos (Nat.cast_pos.2 hL) _) (fun d ↦ ((L : ℝ) ^ j d.1) ^ 2)
        (fun _ ↦ sq_nonneg _)) ((η : ℂ) • Y)‖ ≤ C ↔
      (∀ l, (L : ℝ) ^ j l * η * ‖Y l‖ ≤ C) ∧
        ∀ l ν, ((L : ℝ) ^ j l * η) ^ 2 * ‖covariantGrad e η W Y ν l‖ ≤ C := by
  rw [norm_ofFun_covariantGradScaling_pow_ofReal_smul e hL hη j W Y]
  exact norm_ofFun_covariantGradScaling_le_iff_spacing e hL hη j W Y hC

/-- Said first: the instance of `exists_linearizingMap_spec_structureNewCoordC_of_layer` (a
REDUCTION of the clauses of T. Bałaban, CMP 102 (1985), 277, Proposition 3 (PDF p. 289) other than
(73) to the properties (45), (46) of `H`, named first) on the space of the configuration norm of
the print in the fine-field variable: `S = covariantGradScaling` at the background `W` with the
weights `L^{j(l)}` on the values and `L^{2 j(l)}` on the forward covariant differences, `j(l)` the
layer of the link (`linkLayer`). Its balls are those of `X(A) = max {|A|_{(-1)}, |∇A|_{(-2)}}`
((43), PDF p. 285; (115), p. 294) under `A ↦ η A`
(`norm_ofFun_covariantGradScaling_pow_ofReal_smul_le_iff`). The hypothesis on the link weights is
discharged here (`layerScale_le_pow_linkLayer`). `H` is a binder with values in this space: the
operator `H` of the print at `W` (PDF p. 285, with its bounds on `H B` and `∇ H B`) is owed by its
construction. On the scope `N ≥ ν₁`, separation `ϱ ≥ ϱ₀`, with `F = contourFamily`. WEAKER THAN
THE PRINT: as `exists_linearizingMap_spec_structureNewCoordC_of_layer` (the radius
`b = min (ρc / 8) (1 / (4 K η + 1))`, `K = 24 M / ρc²`, for "`ε₃` sufficiently small"; the range
for the radii `9 c`, `36 c`).

**The linearising map at the chart of a background with the layer bound, in the configuration norm
of the print.** The conclusion of `exists_linearizingMap_spec_structureNewCoordC_of_layer` at
`S = covariantGradScaling (Pi.single · 1) W L^{j} L^{2j}`, with the same constants. -/
theorem exists_linearizingMap_spec_structureNewCoordC_of_layer_covariantGrad
    [FiniteDimensional ℂ A] {L : ℕ} [NeZero L] (hL : 2 ≤ L) :
    ∃ α₀ > 0, ∃ ρc > 0, ∃ M ≥ 0, ∃ ν₁ : ℕ, ∃ ϱ₀ : ℝ, ∀ (N K Mc : ℕ) [NeZero N], ν₁ ≤ N →
      ∀ (ϱ : ℝ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))), IsDomainSequence L N K Mc ϱ Ω →
      ϱ₀ ≤ ϱ →
      ∀ (W : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) (α : ℝ), 0 ≤ α → α ≤ α₀ →
      (∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
        ‖((plaquetteHolonomy (Pi.single · 1) W p : unitary A) : A) - 1‖ ≤
          α / layerScale L K Ω p.site ^ 2) →
      let S := covariantGradScaling (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K))) W
        (fun l ↦ (L : ℝ) ^ linkLayer (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K))) K Ω l)
        (fun _ ↦ pow_pos (Nat.cast_pos.2 (NeZero.pos L)) _)
        (fun d ↦ ((L : ℝ) ^ linkLayer (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K))) K Ω
          d.1) ^ 2) (fun _ ↦ sq_nonneg _)
      ∀ (H : ((j : Fin (K + 1)) → retainedBonds L N K Ω j → A) →L[ℂ] ScaledSup S) (η : ℝ),
      (∀ (w : (j : Fin (K + 1)) → retainedBonds L N K Ω j → A) (j : Fin (K + 1))
        (b : retainedBonds L N K Ω j),
        (towerBlockSumAverage contourFamily W j
            (fun l ↦ realPart (ScaledSup.toFun (H w) l)) b.1 : A) +
          Complex.I • (towerBlockSumAverage contourFamily W j
            (fun l ↦ imaginaryPart (ScaledSup.toFun (H w) l)) b.1 : A) = w j b) →
      ‖H‖ ≤ η →
      let Φ : ScaledSup S → (j : Fin (K + 1)) → retainedBonds L N K Ω j → A := fun Z ↦
        structureNewCoordC contourFamily W (retainedBonds L N K Ω) (ScaledSup.toFun Z)
      let D := linearizingMap (fun z ↦ Φ z - fderiv ℂ Φ 0 z) H
      AnalyticOnNhd ℂ D (ball 0 (min (ρc / 8) (1 / (4 * (24 * M / ρc ^ 2) * η + 1)))) ∧
      (∀ B ∈ ball (0 : ScaledSup S) (min (ρc / 8) (1 / (4 * (24 * M / ρc ^ 2) * η + 1))),
        Φ (B - H (D B)) = fderiv ℂ Φ 0 B ∧ ‖D B‖ ≤ 2 * (24 * M / ρc ^ 2) * ‖B‖ ^ 2) ∧
      ∀ c : ℝ, 36 * c ≤ min (min (ρc / 8) (1 / (4 * (24 * M / ρc ^ 2) * η + 1)))
          (1 / (4 * η * (2 * (24 * M / ρc ^ 2)) + 1)) / 2 →
        ∀ A₀ : ScaledSup S, ‖A₀‖ < 9 * c →
        ∃ A', ‖A'‖ < 36 * c ∧ A' - H (D A') = A₀ ∧
          ∀ A'' : ScaledSup S, ‖A''‖ ≤ 36 * c → A'' - H (D A'') = A₀ → A'' = A' := by
  obtain ⟨α₀, hα₀, ρc, hρc, M, hM, ν₁, ϱ₀, H7⟩ :=
    exists_linearizingMap_spec_structureNewCoordC_of_layer (ι := ι) (A := A) hL
  exact ⟨α₀, hα₀, ρc, hρc, M, hM, ν₁, ϱ₀, fun N K Mc _ hN ϱ Ω hΩ hϱ W α hα hαα hW H η hH hη ↦
    H7 N K Mc hN ϱ Ω hΩ hϱ W α hα hαα hW _ _
      (fun l ↦ by exact layerScale_le_pow_linkLayer (NeZero.pos L) K Ω l) H η hH hη⟩

/-- Said first: a READING of T. Bałaban, CMP 102 (1985), 277, (44) (PDF p. 285:
`Q_j(ηA) = Lʲη Q_j A + C_j(Lʲη A)`, `|C_j(Lʲη A)| ≤ C₂ (Lʲη)² |A|²`) for the whole chart of the
retained rows, on the space of every scaling `S` of the fields whose link weights are at least the
layer scale, at a background with the layer bound `‖W(∂p) - 1‖ ≤ α ℓ(p)⁻²`; on the scope `N ≥ ν₁`,
separation `ϱ ≥ ϱ₀`, with `F = contourFamily`. The constant is `L²` times the constant of the rows
of `exists_analyticAt_and_norm_towerNewCoordC_apply_sub_fderiv_le_of_layer`: the two blocks of a
retained row of level `j` read links of layer at least `K - j - 1`, so `s ‖Z_c‖ ≤ L ‖Z‖`.

**The chart of the retained rows is holomorphic on a ball, and its remainder after the linear part
is quadratic in the scaled norm.** For `2 ≤ L` there are `α₀ > 0`, `C₂ ≥ 0`, `ρ > 0`, `ν₁` and
`ϱ₀`, depending on `d`, `L` and the algebra, such that for every torus base `N ≥ ν₁`, depth `K`,
domain sequence `Ω` with separation `ϱ ≥ ϱ₀`, background `W` with `‖W(∂p) - 1‖ ≤ α ℓ(p)⁻²`,
`0 ≤ α ≤ α₀`, and every scaling `S` with `ℓ(l₋) ≤ S.weight l` on every link, the retained rows
`Φ = structureNewCoordC contourFamily W (retainedBonds …)` on `ScaledSup S` are holomorphic on the
ball of radius `ρ` and `‖Φ(Z) - Φ′(0) Z‖ ≤ C₂ ‖Z‖²` there. Proof: row by row, `Φ′(0) Z` is the
derivative at `0` of the row applied to `Z` (`hasFDerivAt_pi`), and the remainder of a row is at
most `C₂′ (s ‖Z_c‖)² ≤ C₂′ L² ‖Z‖²` on the ball of radius `e₀ / L`. -/
theorem exists_norm_structureNewCoordC_sub_fderiv_le_of_layer
    [FiniteDimensional ℂ A] {L : ℕ} [NeZero L] (hL : 2 ≤ L) :
    ∃ α₀ > 0, ∃ C₂ ≥ 0, ∃ ρ > 0, ∃ ν₁ : ℕ, ∃ ϱ₀ : ℝ, ∀ (N K Mc : ℕ) [NeZero N], ν₁ ≤ N →
      ∀ (ϱ : ℝ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))), IsDomainSequence L N K Mc ϱ Ω →
      ϱ₀ ≤ ϱ →
      ∀ (W : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) (α : ℝ), 0 ≤ α → α ≤ α₀ →
      (∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
        ‖((plaquetteHolonomy (Pi.single · 1) W p : unitary A) : A) - 1‖ ≤
          α / layerScale L K Ω p.site ^ 2) →
      ∀ (κ : Type*) [Fintype κ]
        (S : ScaledSupData ℂ (LatticeLink (ι → ZMod (towerSize L N K)) ι) κ A),
      (∀ l, layerScale L K Ω l.site ≤ S.weight l) →
      AnalyticOnNhd ℂ (fun Z : ScaledSup S ↦
          structureNewCoordC contourFamily W (retainedBonds L N K Ω) (ScaledSup.toFun Z))
        (ball 0 ρ) ∧
      ∀ Z ∈ ball (0 : ScaledSup S) ρ,
        ‖structureNewCoordC contourFamily W (retainedBonds L N K Ω) (ScaledSup.toFun Z) -
          fderiv ℂ (fun Z' : ScaledSup S ↦ structureNewCoordC contourFamily W
            (retainedBonds L N K Ω) (ScaledSup.toFun Z')) 0 Z‖ ≤ C₂ * ‖Z‖ ^ 2 := by
  obtain ⟨α₀, hα₀, C₁, -, C₂, hC₂, e₀, he₀, ν₁, H⟩ :=
    exists_analyticAt_and_norm_towerNewCoordC_apply_sub_fderiv_le_of_layer (ι := ι) (A := A) hL
  have hL0 : 0 < L := NeZero.pos L
  have hLr : (0 : ℝ) < L := Nat.cast_pos.2 hL0
  have hL1 : (1 : ℝ) ≤ L := Nat.one_le_cast.2 hL0
  refine ⟨α₀, hα₀, C₂ * (L : ℝ) ^ 2, by positivity, e₀ / L, div_pos he₀ hLr, ν₁,
    2 * (Fintype.card ι + 1) * L, fun N K Mc _ hN ϱ Ω hΩ hϱ W α hα hαα hW κ _ S hS ↦ ?_⟩
  have hϱL : (L : ℝ) ≤ ϱ := by
    have hd : (0 : ℝ) ≤ Fintype.card ι := Nat.cast_nonneg _
    have h2 : (L : ℝ) ≤ 2 * (Fintype.card ι + 1) * L :=
      le_mul_of_one_le_left hLr.le (by linarith)
    exact h2.trans hϱ
  -- every retained row: (44) on the cylinder of its two blocks
  have hrow : ∀ (j : Fin (K + 1)) (b : retainedBonds L N K Ω j)
      (Z : LatticeLink (ι → ZMod (towerSize L N K)) ι → A),
      (L : ℝ) ^ (K - (j : ℕ)) * ‖fun l : LatticeLink (ι → ZMod (towerSize L N K)) ι ↦
          if towerIndex L N K j l.site ∈ ({b.1.site, b.1.site + Pi.single b.1.dir 1} : Finset _) ∧
            towerIndex L N K j (l.site + Pi.single l.dir 1) ∈
              ({b.1.site, b.1.site + Pi.single b.1.dir 1} : Finset _) then Z l else 0‖ < e₀ →
      AnalyticAt ℂ (fun x ↦ towerNewCoordC contourFamily W j x b.1) Z ∧
      ‖towerNewCoordC contourFamily W j Z b.1 -
          fderiv ℂ (fun x ↦ towerNewCoordC contourFamily W j x b.1) 0 Z‖ ≤
        C₂ * ((L : ℝ) ^ (K - (j : ℕ)) *
          ‖fun l : LatticeLink (ι → ZMod (towerSize L N K)) ι ↦
            if towerIndex L N K j l.site ∈ ({b.1.site, b.1.site + Pi.single b.1.dir 1} : Finset _) ∧
              towerIndex L N K j (l.site + Pi.single l.dir 1) ∈
                ({b.1.site, b.1.site + Pi.single b.1.dir 1} : Finset _) then Z l else 0‖) ^ 2 := by
    intro j b Z hZ
    obtain ⟨x₀, hx, hlay⟩ := exists_towerCorner_le_layer_of_mem_retainedBonds hΩ b.2
    have h := (H N K hN K Ω (fun j _ hj ↦ hΩ.antitone j hj) ϱ hϱ hΩ.separated_of_one_le W α hα
      hαα j j.is_le b.1 x₀ hx hlay (fun p _ ↦ hW p)).2 Z hZ
    exact ⟨h.1, h.2.2⟩
  -- the cylinder of a retained row is controlled by the scaled norm
  have hcmp : ∀ (j : Fin (K + 1)) (b : retainedBonds L N K Ω j) (Z : ScaledSup S),
      (L : ℝ) ^ (K - (j : ℕ)) * ‖fun l : LatticeLink (ι → ZMod (towerSize L N K)) ι ↦
          if towerIndex L N K j l.site ∈ ({b.1.site, b.1.site + Pi.single b.1.dir 1} : Finset _) ∧
            towerIndex L N K j (l.site + Pi.single l.dir 1) ∈
              ({b.1.site, b.1.site + Pi.single b.1.dir 1} : Finset _)
          then ScaledSup.toFun Z l else 0‖ ≤ L * ‖Z‖ := by
    intro j b Z
    have hs0 : (0 : ℝ) < (L : ℝ) ^ (K - (j : ℕ)) := pow_pos hLr _
    refine (mul_le_mul_of_nonneg_left ?_ hs0.le).trans
      (mul_div_cancel₀ ((L : ℝ) * ‖Z‖) hs0.ne').le
    refine (pi_norm_le_iff_of_nonneg
      (div_nonneg (mul_nonneg hLr.le (norm_nonneg _)) hs0.le)).2 fun l ↦ ?_
    split_ifs with hl
    · have hsite : towerIndex L N K j l.site = b.1.site ∨
          towerIndex L N K j l.site = b.1.site + Pi.single b.1.dir 1 := by
        simpa only [Finset.mem_insert, Finset.mem_singleton] using hl.1
      have hlay := sub_le_layer_add_one_of_towerIndex_mem_retainedBonds hΩ hϱL b.2 hsite
      have hsl : (L : ℝ) ^ (K - (j : ℕ)) ≤ L * S.weight l := by
        calc (L : ℝ) ^ (K - (j : ℕ)) ≤ (L : ℝ) ^ (layer K Ω l.site + 1) :=
              pow_le_pow_right₀ hL1 hlay
          _ = L * layerScale L K Ω l.site := by
              rw [layerScale, pow_succ, mul_comm]
          _ ≤ L * S.weight l := mul_le_mul_of_nonneg_left (hS l) hLr.le
      rw [le_div_iff₀ hs0]
      calc ‖ScaledSup.toFun Z l‖ * (L : ℝ) ^ (K - (j : ℕ)) ≤
            ‖ScaledSup.toFun Z l‖ * (L * S.weight l) :=
            mul_le_mul_of_nonneg_left hsl (norm_nonneg _)
        _ = L * (S.weight l * ‖ScaledSup.toFun Z l‖) := by ring
        _ ≤ L * ‖Z‖ := mul_le_mul_of_nonneg_left (ScaledSup.weight_mul_norm_le Z l) hLr.le
    · rw [norm_zero]
      exact div_nonneg (mul_nonneg hLr.le (norm_nonneg _)) hs0.le
  have hcyl : ∀ (j : Fin (K + 1)) (b : retainedBonds L N K Ω j) (Z : ScaledSup S),
      ‖Z‖ < e₀ / L →
      (L : ℝ) ^ (K - (j : ℕ)) * ‖fun l : LatticeLink (ι → ZMod (towerSize L N K)) ι ↦
          if towerIndex L N K j l.site ∈ ({b.1.site, b.1.site + Pi.single b.1.dir 1} : Finset _) ∧
            towerIndex L N K j (l.site + Pi.single l.dir 1) ∈
              ({b.1.site, b.1.site + Pi.single b.1.dir 1} : Finset _)
          then ScaledSup.toFun Z l else 0‖ < e₀ := fun j b Z hZ ↦ by
    refine (hcmp j b Z).trans_lt ?_
    rw [lt_div_iff₀ hLr] at hZ
    linarith
  -- the derivative at `0`, row by row
  have hj : ∀ (j : Fin (K + 1)) (b : retainedBonds L N K Ω j), HasFDerivAt
      (fun Z : ScaledSup S ↦ towerNewCoordC contourFamily W j (ScaledSup.toFun Z) b.1)
      ((fderiv ℂ (fun x ↦ towerNewCoordC contourFamily W j x b.1) 0).comp
        (ScaledSup.equiv S : ScaledSup S →L[ℂ] LatticeLink (ι → ZMod (towerSize L N K)) ι → A))
      0 := by
    intro j b
    have hd0 : DifferentiableAt ℂ (fun x ↦ towerNewCoordC contourFamily W j x b.1) 0 :=
      (hrow j b (ScaledSup.toFun (0 : ScaledSup S))
        (hcyl j b 0 (by rw [norm_zero]; exact div_pos he₀ hLr))).1.differentiableAt
    have h1 : HasFDerivAt (fun x ↦ towerNewCoordC contourFamily W j x b.1)
        (fderiv ℂ (fun x ↦ towerNewCoordC contourFamily W j x b.1) 0)
        ((ScaledSup.equiv S : ScaledSup S →L[ℂ]
          LatticeLink (ι → ZMod (towerSize L N K)) ι → A) 0) := by
      rw [map_zero]
      exact hd0.hasFDerivAt
    exact h1.comp 0 (ScaledSup.equiv S : ScaledSup S →L[ℂ]
      LatticeLink (ι → ZMod (towerSize L N K)) ι → A).hasFDerivAt
  have hΦ := hasFDerivAt_pi.2 fun j ↦ hasFDerivAt_pi.2 fun b ↦ hj j b
  have e : (⇑(ScaledSup.equiv S) : ScaledSup S →
      LatticeLink (ι → ZMod (towerSize L N K)) ι → A) = fun Z' ↦ ScaledSup.toFun Z' :=
    funext fun _ ↦ rfl
  refine ⟨fun Z hZ ↦ ?_, fun Z hZ ↦ ?_⟩
  · have h₂ := (ScaledSup.equiv S).analyticAt Z
    rw [e] at h₂
    unfold structureNewCoordC
    refine AnalyticAt.pi fun j ↦ AnalyticAt.pi fun b ↦ ?_
    exact (hrow j b (ScaledSup.toFun Z) (hcyl j b Z (mem_ball_zero_iff.1 hZ))).1.comp h₂
  · have hZ' := mem_ball_zero_iff.1 hZ
    unfold structureNewCoordC
    rw [hΦ.fderiv]
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun j ↦
      (pi_norm_le_iff_of_nonneg (by positivity)).2 fun b ↦ ?_
    simp only [Pi.sub_apply, ContinuousLinearMap.pi_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearEquiv.coe_coe, ScaledSup.equiv_apply]
    exact (hrow j b (ScaledSup.toFun Z) (hcyl j b Z hZ')).2.trans
      ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (hcmp j b Z) 2)
        hC₂).trans_eq (by ring))

/-- Said first: a REDUCTION of T. Bałaban, CMP 102 (1985), 277, (47)–(55) (PDF pp. 285–286, the
construction of `D` in the proof of Proposition 3) with the printed constants, at the chart of the
retained rows at a background with the layer bound `‖W(∂p) - 1‖ ≤ α ℓ(p)⁻²`, to the properties of
`H` named first: (45) in the carrier's block-sum form and `‖H‖ ≤ B₀` ((46)); the operator `H` of
the print at `W` is owed by its construction
(`structureNewCoordC_layer_towerFlatVariationalH_witness` covers `W = 1`). On every scaled space
whose link weights are at least the layer scale (the configuration norm of the print is one:
`layerScale_le_pow_linkLayer`); on the scope `N ≥ ν₁`,
separation `ϱ ≥ ϱ₀`, with `F = contourFamily`. `C₂` is the constant of (44) for the whole chart in
the scaled norm (`exists_norm_structureNewCoordC_sub_fderiv_le_of_layer`) and `c₄` half the radius
on which it holds; the print's `2 ε₃ ≤ c₄`, `ε₃ ≤ (18 C₂ B₀)⁻¹` are the hypotheses on `ε₃`, and the
constants are chosen before `ε₃`, `B₀`, the volume, the depth and the domains.

**The linearising map with the printed constants at the chart of a background with the layer
bound.** For `2 ≤ L` there are `α₀ > 0`, `C₂ ≥ 0`, `c₄ > 0`, `ν₁` and `ϱ₀`, depending on `d`, `L`
and the algebra, such that for every tower, domain sequence, background and scaled space as in
`exists_norm_structureNewCoordC_sub_fderiv_le_of_layer`, every `H` with (45) and `‖H‖ ≤ B₀`,
`B₀ > 0`, and every `ε₃ > 0` with `2 ε₃ ≤ c₄` and `18 C₂ B₀ ε₃ ≤ 1`, the map
`D = linearizingMap (Φ - Φ′(0)) H` is holomorphic on the ball of radius `ε₃`, and for `‖A′‖ < ε₃`:
`Φ(A′ - H D(A′)) = Φ′(0) A′` ((48)); `D(A′) = C(A′ - H D(A′))`, `C = Φ - Φ′(0)` ((49));
`‖D(A′)‖ ≤ 4 C₂ ‖A′‖²` ((55)); `‖D(A′)‖ ≤ ε₃ / B₀`; the map `X ↦ C(A′ - H X)` of (50) is a
`9 C₂ B₀ ε₃`-contraction of the closed ball of radius `ε₃ / B₀` ((54)); and `D(A′)` is its only
fixed point there. Proof: `exists_norm_structureNewCoordC_sub_fderiv_le_of_layer`, (45) with
`exists_fderiv_structureNewCoordC_eq_towerBlockSumAverage_of_layer` (`Φ′(0) H = 1`) and
`linearizingMap_spec_of_norm_le_mul_sq`. -/
theorem exists_norm_linearizingMap_structureNewCoordC_le_sq_of_layer
    [FiniteDimensional ℂ A] {L : ℕ} [NeZero L] (hL : 2 ≤ L) :
    ∃ α₀ > 0, ∃ C₂ ≥ 0, ∃ c₄ > 0, ∃ ν₁ : ℕ, ∃ ϱ₀ : ℝ, ∀ (N K Mc : ℕ) [NeZero N], ν₁ ≤ N →
      ∀ (ϱ : ℝ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))), IsDomainSequence L N K Mc ϱ Ω →
      ϱ₀ ≤ ϱ →
      ∀ (W : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) (α : ℝ), 0 ≤ α → α ≤ α₀ →
      (∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
        ‖((plaquetteHolonomy (Pi.single · 1) W p : unitary A) : A) - 1‖ ≤
          α / layerScale L K Ω p.site ^ 2) →
      ∀ (κ : Type*) [Fintype κ]
        (S : ScaledSupData ℂ (LatticeLink (ι → ZMod (towerSize L N K)) ι) κ A),
      (∀ l, layerScale L K Ω l.site ≤ S.weight l) →
      ∀ (H : ((j : Fin (K + 1)) → retainedBonds L N K Ω j → A) →L[ℂ] ScaledSup S) (B₀ : ℝ),
      (∀ (w : (j : Fin (K + 1)) → retainedBonds L N K Ω j → A) (j : Fin (K + 1))
        (b : retainedBonds L N K Ω j),
        (towerBlockSumAverage contourFamily W j
            (fun l ↦ realPart (ScaledSup.toFun (H w) l)) b.1 : A) +
          Complex.I • (towerBlockSumAverage contourFamily W j
            (fun l ↦ imaginaryPart (ScaledSup.toFun (H w) l)) b.1 : A) = w j b) →
      ‖H‖ ≤ B₀ → 0 < B₀ → ∀ ε₃ : ℝ, 0 < ε₃ → 2 * ε₃ ≤ c₄ → 18 * C₂ * B₀ * ε₃ ≤ 1 →
      let Φ : ScaledSup S → (j : Fin (K + 1)) → retainedBonds L N K Ω j → A := fun Z ↦
        structureNewCoordC contourFamily W (retainedBonds L N K Ω) (ScaledSup.toFun Z)
      let D := linearizingMap (fun z ↦ Φ z - fderiv ℂ Φ 0 z) H
      AnalyticOnNhd ℂ D (ball 0 ε₃) ∧
      ∀ A' ∈ ball (0 : ScaledSup S) ε₃,
        Φ (A' - H (D A')) = fderiv ℂ Φ 0 A' ∧
        D A' = Φ (A' - H (D A')) - fderiv ℂ Φ 0 (A' - H (D A')) ∧
        ‖D A'‖ ≤ 4 * C₂ * ‖A'‖ ^ 2 ∧ ‖D A'‖ ≤ ε₃ / B₀ ∧
        (∀ X ∈ closedBall (0 : (j : Fin (K + 1)) → retainedBonds L N K Ω j → A) (ε₃ / B₀),
          ∀ X' ∈ closedBall (0 : (j : Fin (K + 1)) → retainedBonds L N K Ω j → A) (ε₃ / B₀),
          ‖(Φ (A' - H X) - fderiv ℂ Φ 0 (A' - H X)) -
              (Φ (A' - H X') - fderiv ℂ Φ 0 (A' - H X'))‖ ≤
            9 * C₂ * B₀ * ε₃ * ‖X - X'‖) ∧
        ∀ D' ∈ closedBall (0 : (j : Fin (K + 1)) → retainedBonds L N K Ω j → A) (ε₃ / B₀),
          D' = Φ (A' - H D') - fderiv ℂ Φ 0 (A' - H D') → D' = D A' := by
  obtain ⟨αR, hαR, C₂, hC₂, ρ, hρ, νR, ϱR, HR⟩ :=
    exists_norm_structureNewCoordC_sub_fderiv_le_of_layer (ι := ι) (A := A) hL
  obtain ⟨α₆, hα₆, ν₆, ϱ₆, H6⟩ :=
    exists_fderiv_structureNewCoordC_eq_towerBlockSumAverage_of_layer (ι := ι) (A := A) hL
  refine ⟨min αR α₆, lt_min hαR hα₆, C₂, hC₂, ρ / 2, half_pos hρ, max νR ν₆, max ϱR ϱ₆,
    fun N K Mc _ hN ϱ Ω hΩ hϱ W α hα hαα hW κ _ S hS H B₀ hH hHB hB₀ ε₃ hε₃ hc₄ hεC ↦ ?_⟩
  intro Φ D
  obtain ⟨hΦan, hrem⟩ := HR N K Mc (le_of_max_le_left hN) ϱ Ω hΩ ((le_max_left _ _).trans hϱ)
    W α hα (hαα.trans (min_le_left _ _)) hW κ S hS
  have hFh : ∀ w, fderiv ℂ Φ 0 (H w) = w := fun w ↦
    (H6 N K Mc (le_of_max_le_right hN) ϱ Ω hΩ ((le_max_right _ _).trans hϱ) W α hα
      (hαα.trans (min_le_right _ _)) hW κ S (H w)).trans
      (funext fun j ↦ funext fun b ↦ hH w j b)
  have h4 : 4 * ε₃ ≤ ρ := by linarith
  have hCan : AnalyticOnNhd ℂ (fun z ↦ Φ z - fderiv ℂ Φ 0 z) (ball 0 (4 * ε₃)) := fun z hz ↦
    (hΦan z (ball_subset_ball h4 hz)).sub ((fderiv ℂ Φ 0).analyticAt z)
  have hCb : ∀ z ∈ ball (0 : ScaledSup S) (4 * ε₃), ‖Φ z - fderiv ℂ Φ 0 z‖ ≤ C₂ * ‖z‖ ^ 2 :=
    fun z hz ↦ hrem z (ball_subset_ball h4 hz)
  obtain ⟨hDan, hD⟩ := linearizingMap_spec_of_norm_le_mul_sq H hε₃ hC₂ hB₀ hCan hCb hHB hεC
  refine ⟨hDan, fun A' hA' ↦ ?_⟩
  obtain ⟨-, hlip, hDr, hfix, hDn, huniq⟩ := hD A' hA'
  have hfix' : D A' = Φ (A' - H (D A')) - fderiv ℂ Φ 0 (A' - H (D A')) := hfix
  have e1 : fderiv ℂ Φ 0 (A' - H (D A')) = fderiv ℂ Φ 0 A' - D A' := by
    rw [map_sub, hFh]
  have h48 : Φ (A' - H (D A')) = fderiv ℂ Φ 0 A' := by
    calc Φ (A' - H (D A')) = (Φ (A' - H (D A')) - fderiv ℂ Φ 0 (A' - H (D A'))) +
          fderiv ℂ Φ 0 (A' - H (D A')) := (sub_add_cancel _ _).symm
      _ = D A' + (fderiv ℂ Φ 0 A' - D A') := by rw [← hfix', e1]
      _ = fderiv ℂ Φ 0 A' := by abel
  have hq : 0 ≤ C₂ * ‖A'‖ ^ 2 := mul_nonneg hC₂ (sq_nonneg _)
  exact ⟨h48, hfix', by linarith, mem_closedBall_zero_iff.1 hDr, hlip, huniq⟩

/-- Said first: a REDUCTION of T. Bałaban, CMP 102 (1985), 277, (57)–(62) (PDF pp. 286–287, the
range of the linearising change in the proof of Proposition 3) with the printed constants, at the
chart of `exists_norm_linearizingMap_structureNewCoordC_le_sq_of_layer` and under its hypotheses,
to the properties (45), (46) of `H` named first. On the configuration norm of the print
(`covariantGradScaling` at the weights `L^{j(l)}`, `L^{2 j(l)}`, `layerScale_le_pow_linkLayer`)
the first clause bounds the values and the covariant differences of `χ(A′)` together, as (57) and
(58) do. The preservation clause is stated for every linear map killing the range of `H` (the
print's `R D*`, with `R D* H = 0`, PDF p. 285); that property of `H` at `W` is owed with its
construction.

**The linearising change at the chart, between balls.** With the constants of
`exists_norm_linearizingMap_structureNewCoordC_le_sq_of_layer` and `χ(A′) = A′ - H D(A′)`: for
`‖A′‖ < ε₃`, `‖χ(A′)‖ ≤ ‖A′‖ + 2 C₂ B₀ ‖A′‖² < 2 ε₃` ((57), (58)), `Φ(χ(A′)) = Φ′(0) A′` ((48)),
and `P(χ(A′)) = P(A′)` for every linear `P` with `P H = 0`; for every `ε₂ > 0` with
`4 ε₂ ≤ ε₃` and every `A₀` with `‖A₀‖ < ε₂` there is `A′` with `‖A′‖ < 2 ε₂`, `χ(A′) = A₀` and
`Φ(A₀) = Φ′(0) A′`, the only `A″` with `‖A″‖ ≤ 2 ε₂` and `χ(A″) = A₀` ((59)–(62)). Proof:
`sub_linearizingMap_bijOn_of_norm_le_mul_sq` at `C = Φ - Φ′(0)`, with (48) as in
`exists_norm_linearizingMap_structureNewCoordC_le_sq_of_layer`. -/
theorem exists_sub_linearizingMap_structureNewCoordC_bijOn_of_layer
    [FiniteDimensional ℂ A] {L : ℕ} [NeZero L] (hL : 2 ≤ L) :
    ∃ α₀ > 0, ∃ C₂ ≥ 0, ∃ c₄ > 0, ∃ ν₁ : ℕ, ∃ ϱ₀ : ℝ, ∀ (N K Mc : ℕ) [NeZero N], ν₁ ≤ N →
      ∀ (ϱ : ℝ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))), IsDomainSequence L N K Mc ϱ Ω →
      ϱ₀ ≤ ϱ →
      ∀ (W : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) (α : ℝ), 0 ≤ α → α ≤ α₀ →
      (∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
        ‖((plaquetteHolonomy (Pi.single · 1) W p : unitary A) : A) - 1‖ ≤
          α / layerScale L K Ω p.site ^ 2) →
      ∀ (κ : Type*) [Fintype κ]
        (S : ScaledSupData ℂ (LatticeLink (ι → ZMod (towerSize L N K)) ι) κ A),
      (∀ l, layerScale L K Ω l.site ≤ S.weight l) →
      ∀ (H : ((j : Fin (K + 1)) → retainedBonds L N K Ω j → A) →L[ℂ] ScaledSup S) (B₀ : ℝ),
      (∀ (w : (j : Fin (K + 1)) → retainedBonds L N K Ω j → A) (j : Fin (K + 1))
        (b : retainedBonds L N K Ω j),
        (towerBlockSumAverage contourFamily W j
            (fun l ↦ realPart (ScaledSup.toFun (H w) l)) b.1 : A) +
          Complex.I • (towerBlockSumAverage contourFamily W j
            (fun l ↦ imaginaryPart (ScaledSup.toFun (H w) l)) b.1 : A) = w j b) →
      ‖H‖ ≤ B₀ → 0 < B₀ → ∀ ε₃ : ℝ, 0 < ε₃ → 2 * ε₃ ≤ c₄ → 18 * C₂ * B₀ * ε₃ ≤ 1 →
      let Φ : ScaledSup S → (j : Fin (K + 1)) → retainedBonds L N K Ω j → A := fun Z ↦
        structureNewCoordC contourFamily W (retainedBonds L N K Ω) (ScaledSup.toFun Z)
      let D := linearizingMap (fun z ↦ Φ z - fderiv ℂ Φ 0 z) H
      (∀ A' ∈ ball (0 : ScaledSup S) ε₃,
        ‖A' - H (D A')‖ ≤ ‖A'‖ + 2 * C₂ * B₀ * ‖A'‖ ^ 2 ∧ ‖A' - H (D A')‖ < 2 * ε₃ ∧
        Φ (A' - H (D A')) = fderiv ℂ Φ 0 A' ∧
        ∀ (V : Type*) [AddCommGroup V] [Module ℂ V] (P : ScaledSup S →ₗ[ℂ] V),
          (∀ w, P (H w) = 0) → P (A' - H (D A')) = P A') ∧
      ∀ ε₂ : ℝ, 0 < ε₂ → 4 * ε₂ ≤ ε₃ → ∀ A₀ ∈ ball (0 : ScaledSup S) ε₂,
        ∃ A', ‖A'‖ < 2 * ε₂ ∧ A' - H (D A') = A₀ ∧ Φ A₀ = fderiv ℂ Φ 0 A' ∧
          ∀ A'' : ScaledSup S, ‖A''‖ ≤ 2 * ε₂ → A'' - H (D A'') = A₀ → A'' = A' := by
  obtain ⟨αR, hαR, C₂, hC₂, ρ, hρ, νR, ϱR, HR⟩ :=
    exists_norm_structureNewCoordC_sub_fderiv_le_of_layer (ι := ι) (A := A) hL
  obtain ⟨α₆, hα₆, ν₆, ϱ₆, H6⟩ :=
    exists_fderiv_structureNewCoordC_eq_towerBlockSumAverage_of_layer (ι := ι) (A := A) hL
  refine ⟨min αR α₆, lt_min hαR hα₆, C₂, hC₂, ρ / 2, half_pos hρ, max νR ν₆, max ϱR ϱ₆,
    fun N K Mc _ hN ϱ Ω hΩ hϱ W α hα hαα hW κ _ S hS H B₀ hH hHB hB₀ ε₃ hε₃ hc₄ hεC ↦ ?_⟩
  intro Φ D
  obtain ⟨hΦan, hrem⟩ := HR N K Mc (le_of_max_le_left hN) ϱ Ω hΩ ((le_max_left _ _).trans hϱ)
    W α hα (hαα.trans (min_le_left _ _)) hW κ S hS
  have hFh : ∀ w, fderiv ℂ Φ 0 (H w) = w := fun w ↦
    (H6 N K Mc (le_of_max_le_right hN) ϱ Ω hΩ ((le_max_right _ _).trans hϱ) W α hα
      (hαα.trans (min_le_right _ _)) hW κ S (H w)).trans
      (funext fun j ↦ funext fun b ↦ hH w j b)
  have h4 : 4 * ε₃ ≤ ρ := by linarith
  have hCan : AnalyticOnNhd ℂ (fun z ↦ Φ z - fderiv ℂ Φ 0 z) (ball 0 (4 * ε₃)) := fun z hz ↦
    (hΦan z (ball_subset_ball h4 hz)).sub ((fderiv ℂ Φ 0).analyticAt z)
  have hCb : ∀ z ∈ ball (0 : ScaledSup S) (4 * ε₃), ‖Φ z - fderiv ℂ Φ 0 z‖ ≤ C₂ * ‖z‖ ^ 2 :=
    fun z hz ↦ hrem z (ball_subset_ball h4 hz)
  obtain ⟨h57, h59⟩ := sub_linearizingMap_bijOn_of_norm_le_mul_sq H hε₃ hC₂ hB₀ hCan hCb hHB hεC
  obtain ⟨-, hD⟩ := linearizingMap_spec_of_norm_le_mul_sq H hε₃ hC₂ hB₀ hCan hCb hHB hεC
  have h48 : ∀ A' ∈ ball (0 : ScaledSup S) ε₃, Φ (A' - H (D A')) = fderiv ℂ Φ 0 A' := by
    intro A' hA'
    have hfix' : D A' = Φ (A' - H (D A')) - fderiv ℂ Φ 0 (A' - H (D A')) := (hD A' hA').2.2.2.1
    have e1 : fderiv ℂ Φ 0 (A' - H (D A')) = fderiv ℂ Φ 0 A' - D A' := by
      rw [map_sub, hFh]
    calc Φ (A' - H (D A')) = (Φ (A' - H (D A')) - fderiv ℂ Φ 0 (A' - H (D A'))) +
          fderiv ℂ Φ 0 (A' - H (D A')) := (sub_add_cancel _ _).symm
      _ = D A' + (fderiv ℂ Φ 0 A' - D A') := by rw [← hfix', e1]
      _ = fderiv ℂ Φ 0 A' := by abel
  refine ⟨fun A' hA' ↦ ⟨(h57 A' hA').1, (h57 A' hA').2, h48 A' hA',
    fun V _ _ P hP ↦ by rw [map_sub, hP, sub_zero]⟩, fun ε₂ hε₂ h4' A₀ hA₀ ↦ ?_⟩
  obtain ⟨A', hA'n, hA'eq, hA'uniq⟩ := h59 ε₂ hε₂ h4' A₀ hA₀
  have hA'b : A' ∈ ball (0 : ScaledSup S) ε₃ := mem_ball_zero_iff.2 (by linarith)
  refine ⟨A', hA'n, hA'eq, ?_, hA'uniq⟩
  rw [← hA'eq]
  exact h48 A' hA'b

/-! ### Axiom guards -/

/-- info:
'LatticeGauge.exists_norm_fderiv_towerNewCoordC_apply_sub_le_of_rect_plaquette' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.exists_norm_fderiv_towerNewCoordC_apply_sub_le_of_rect_plaquette


/-- info:
'LatticeGauge.exists_norm_fderiv_towerNewCoordC_apply_sub_le_of_layer' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.exists_norm_fderiv_towerNewCoordC_apply_sub_le_of_layer

/-- info:
'LatticeGauge.exists_analyticAt_and_norm_towerNewCoordC_apply_sub_fderiv_le_of_layer' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.exists_analyticAt_and_norm_towerNewCoordC_apply_sub_fderiv_le_of_layer

/-- info:
'LatticeGauge.exists_towerCorner_le_layer_of_mem_retainedBonds' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.exists_towerCorner_le_layer_of_mem_retainedBonds

/-- info:
'LatticeGauge.exists_analyticOnNhd_structureNewCoordC_retainedBonds_of_layer' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.exists_analyticOnNhd_structureNewCoordC_retainedBonds_of_layer

/-- info:
'LatticeGauge.structureNewCoordC_layer_witness' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.structureNewCoordC_layer_witness

/-- info:
'LatticeGauge.exists_eventually_towerNewCoordC_apply_eq_coe_of_layer' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.exists_eventually_towerNewCoordC_apply_eq_coe_of_layer

/-- info:
'LatticeGauge.exists_fderiv_structureNewCoordC_eq_towerBlockSumAverage_of_layer' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.exists_fderiv_structureNewCoordC_eq_towerBlockSumAverage_of_layer

/-- info:
'LatticeGauge.exists_linearizingMap_spec_structureNewCoordC_of_layer' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.exists_linearizingMap_spec_structureNewCoordC_of_layer

/-- info:
'LatticeGauge.structureNewCoordC_layer_towerFlatVariationalH_witness' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.structureNewCoordC_layer_towerFlatVariationalH_witness

/-- info:
'LatticeGauge.layerScale_le_pow_linkLayer' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.layerScale_le_pow_linkLayer

/-- info:
'LatticeGauge.norm_ofFun_covariantGradScaling_pow_ofReal_smul' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.norm_ofFun_covariantGradScaling_pow_ofReal_smul

/-- info:
'LatticeGauge.norm_ofFun_covariantGradScaling_pow_ofReal_smul_le_iff' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.norm_ofFun_covariantGradScaling_pow_ofReal_smul_le_iff

/-- info:
'LatticeGauge.exists_linearizingMap_spec_structureNewCoordC_of_layer_covariantGrad' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.exists_linearizingMap_spec_structureNewCoordC_of_layer_covariantGrad

/-- info:
'linearizingMap_spec_of_norm_le_mul_sq' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms linearizingMap_spec_of_norm_le_mul_sq

/-- info:
'LatticeGauge.exists_norm_structureNewCoordC_sub_fderiv_le_of_layer' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.exists_norm_structureNewCoordC_sub_fderiv_le_of_layer

/-- info:
'LatticeGauge.exists_norm_linearizingMap_structureNewCoordC_le_sq_of_layer' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.exists_norm_linearizingMap_structureNewCoordC_le_sq_of_layer

/-- info:
'sub_linearizingMap_bijOn_of_norm_le_mul_sq' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms sub_linearizingMap_bijOn_of_norm_le_mul_sq

/-- info:
'LatticeGauge.exists_sub_linearizingMap_structureNewCoordC_bijOn_of_layer' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.exists_sub_linearizingMap_structureNewCoordC_bijOn_of_layer

/-- Said first: a REDUCTION of the clause `X = 0` on `Λ₀` of T. Bałaban, CMP 102 (1985), 277,
(50)–(52) (PDF p. 285: the fixed point `D(A′)` of (50) lies in the set of the `X` with `X = 0` on
`Λ₀` and `|X| < ε₃ / B₀`; on the finest layer the averaging is the identity and `C₀ = 0`), at the
chart of the retained rows at a background with the layer bound `‖W(∂p) - 1‖ ≤ α ℓ(p)⁻²`, to the
hypotheses of `exists_norm_linearizingMap_structureNewCoordC_le_sq_of_layer` ((45), (46) of `H`);
the finest layer `Λ₀` of the print is the level `K` of the tower (`Fin.last K`). The constant
`c₄` is at most the one of that statement and a radius on which `log (exp x) = x`; the other
constants are the larger or smaller of those of that statement and of
`exists_fderiv_structureNewCoordC_eq_towerBlockSumAverage_of_layer`. The operator `H` of the
print at `W` is owed by its construction; its hypotheses are those of
`exists_norm_linearizingMap_structureNewCoordC_le_sq_of_layer`, whose joint witness at `W = 1` is
`structureNewCoordC_layer_towerFlatVariationalH_witness`.

**The linearising map vanishes on the finest rows.** For `2 ≤ L` there are `α₀ > 0`, `C₂ ≥ 0`,
`c₄ > 0`, `ν₁` and `ϱ₀`, depending on `d`, `L` and the algebra, such that under the hypotheses of
`exists_norm_linearizingMap_structureNewCoordC_le_sq_of_layer`, `D(A′)` is `0` at every retained
row of the finest level, for `‖A′‖ < ε₃`. Proof: `D(A′) = Φ(Z) - Φ′(0) Z`, `Z = A′ - H D(A′)`,
`‖Z‖ < 2 ε₃`; the finest level of the chart is the field where `log (exp x) = x`
(`towerNewCoordC_self_of_localLog`; a link of `Z` is at most `‖Z‖`, the link weights being at
least `1`), and `Φ′(0)` there is the block-sum average of the finest level, the identity
(`exists_fderiv_structureNewCoordC_eq_towerBlockSumAverage_of_layer`,
`towerBlockSumAverage_self`). -/
theorem exists_linearizingMap_structureNewCoordC_last_eq_zero_of_layer
    [FiniteDimensional ℂ A] {L : ℕ} [NeZero L] (hL : 2 ≤ L) :
    ∃ α₀ > 0, ∃ C₂ ≥ 0, ∃ c₄ > 0, ∃ ν₁ : ℕ, ∃ ϱ₀ : ℝ, ∀ (N K Mc : ℕ) [NeZero N], ν₁ ≤ N →
      ∀ (ϱ : ℝ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))), IsDomainSequence L N K Mc ϱ Ω →
      ϱ₀ ≤ ϱ →
      ∀ (W : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) (α : ℝ), 0 ≤ α → α ≤ α₀ →
      (∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
        ‖((plaquetteHolonomy (Pi.single · 1) W p : unitary A) : A) - 1‖ ≤
          α / layerScale L K Ω p.site ^ 2) →
      ∀ (κ : Type*) [Fintype κ]
        (S : ScaledSupData ℂ (LatticeLink (ι → ZMod (towerSize L N K)) ι) κ A),
      (∀ l, layerScale L K Ω l.site ≤ S.weight l) →
      ∀ (H : ((j : Fin (K + 1)) → retainedBonds L N K Ω j → A) →L[ℂ] ScaledSup S) (B₀ : ℝ),
      (∀ (w : (j : Fin (K + 1)) → retainedBonds L N K Ω j → A) (j : Fin (K + 1))
        (b : retainedBonds L N K Ω j),
        (towerBlockSumAverage contourFamily W j
            (fun l ↦ realPart (ScaledSup.toFun (H w) l)) b.1 : A) +
          Complex.I • (towerBlockSumAverage contourFamily W j
            (fun l ↦ imaginaryPart (ScaledSup.toFun (H w) l)) b.1 : A) = w j b) →
      ‖H‖ ≤ B₀ → 0 < B₀ → ∀ ε₃ : ℝ, 0 < ε₃ → 2 * ε₃ ≤ c₄ → 18 * C₂ * B₀ * ε₃ ≤ 1 →
      let Φ : ScaledSup S → (j : Fin (K + 1)) → retainedBonds L N K Ω j → A := fun Z ↦
        structureNewCoordC contourFamily W (retainedBonds L N K Ω) (ScaledSup.toFun Z)
      let D := linearizingMap (fun z ↦ Φ z - fderiv ℂ Φ 0 z) H
      ∀ A' ∈ ball (0 : ScaledSup S) ε₃, ∀ c : retainedBonds L N K Ω (Fin.last K),
        D A' (Fin.last K) c = 0 := by
  obtain ⟨α₁, hα₁, C₂, hC₂, c₄, hc₄, ν₁, ϱ₁, H1⟩ :=
    exists_norm_linearizingMap_structureNewCoordC_le_sq_of_layer (ι := ι) (A := A) hL
  obtain ⟨α₆, hα₆, ν₆, ϱ₆, H6⟩ :=
    exists_fderiv_structureNewCoordC_eq_towerBlockSumAverage_of_layer (ι := ι) (A := A) hL
  obtain ⟨-, -, -, hleft, -⟩ := NormedSpace.localLog_spec ℂ A
  obtain ⟨ρ₁, hρ₁, hlog⟩ := Metric.eventually_nhds_iff.1 hleft
  have hlog' : ∀ x : A, ‖x‖ < ρ₁ → NormedSpace.localLog ℂ A (NormedSpace.exp x) = x :=
    fun x hx ↦ hlog (by rwa [dist_zero_right])
  refine ⟨min α₁ α₆, lt_min hα₁ hα₆, C₂, hC₂, min c₄ ρ₁, lt_min hc₄ hρ₁, max ν₁ ν₆,
    max ϱ₁ ϱ₆, fun N K Mc _ hN ϱ Ω hΩ hϱ W α hα hαα hW κ _ S hS H B₀ hH hHB hB₀ ε₃ hε₃ hc₄'
      hεC ↦ ?_⟩
  intro Φ D A' hA' c
  have h1 := H1 N K Mc (le_of_max_le_left hN) ϱ Ω hΩ ((le_max_left _ _).trans hϱ) W α hα
    (hαα.trans (min_le_left _ _)) hW κ S hS H B₀ hH hHB hB₀ ε₃ hε₃
    (hc₄'.trans (min_le_left _ _)) hεC
  have hfix : D A' = Φ (A' - H (D A')) - fderiv ℂ Φ 0 (A' - H (D A')) := (h1.2 A' hA').2.1
  have hDn : ‖D A'‖ ≤ ε₃ / B₀ := (h1.2 A' hA').2.2.2.1
  -- the point `Z = A′ - H D(A′)` of the chart is small, and so is each of its links
  have hHD : ‖H (D A')‖ ≤ ε₃ :=
    (H.le_opNorm _).trans ((mul_le_mul hHB hDn (norm_nonneg _) hB₀.le).trans_eq (by field_simp))
  have hA'n : ‖A'‖ < ε₃ := mem_ball_zero_iff.1 hA'
  have hρ2 : 2 * ε₃ ≤ ρ₁ := hc₄'.trans (min_le_right _ _)
  have hZn : ‖A' - H (D A')‖ < ρ₁ := (norm_sub_le _ _).trans_lt (by linarith)
  have hZl : ∀ l, ‖ScaledSup.toFun (A' - H (D A')) l‖ < ρ₁ := fun l ↦ by
    have hw := ScaledSup.weight_mul_norm_le (A' - H (D A')) l
    have h1l : 1 ≤ S.weight l := (Multiscale.one_le_layerScale NeZero.one_le _).trans (hS l)
    exact ((le_mul_of_one_le_left (norm_nonneg _) h1l).trans hw).trans_lt hZn
  -- the finest rows of the chart and of its derivative at `0` are the field
  have hΦl : Φ (A' - H (D A')) (Fin.last K) c = ScaledSup.toFun (A' - H (D A')) c.1 :=
    congrFun (towerNewCoordC_self_of_localLog contourFamily W fun l ↦ hlog' _ (by
      rw [norm_smul, Complex.norm_I, one_mul]
      exact hZl l)).1 c.1
  have hq : ∀ (Y : FineField ι A L N K) (c' : LatticeLink (ι → ZMod (towerSize L N K)) ι),
      towerBlockSumAverage contourFamily W K Y c' = Y c' := fun Y c' ↦ by
    rw [towerBlockSumAverage_self]
    rfl
  have hΦ'l : fderiv ℂ Φ 0 (A' - H (D A')) (Fin.last K) c =
      ScaledSup.toFun (A' - H (D A')) c.1 := by
    have h := congrFun (congrFun (H6 N K Mc (le_of_max_le_right hN) ϱ Ω hΩ
      ((le_max_right _ _).trans hϱ) W α hα (hαα.trans (min_le_right _ _)) hW κ S
      (A' - H (D A'))) (Fin.last K)) c
    refine h.trans ?_
    change (towerBlockSumAverage contourFamily W K
        (fun l ↦ realPart (ScaledSup.toFun (A' - H (D A')) l)) c.1 : A) +
      Complex.I • (towerBlockSumAverage contourFamily W K
        (fun l ↦ imaginaryPart (ScaledSup.toFun (A' - H (D A')) l)) c.1 : A) =
      ScaledSup.toFun (A' - H (D A')) c.1
    rw [hq, hq]
    exact realPart_add_I_smul_imaginaryPart _
  have e := congrFun (congrFun hfix (Fin.last K)) c
  rw [e, Pi.sub_apply, Pi.sub_apply, hΦl, hΦ'l, sub_self]

/-- info:
'LatticeGauge.exists_linearizingMap_structureNewCoordC_last_eq_zero_of_layer' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.exists_linearizingMap_structureNewCoordC_last_eq_zero_of_layer

end LatticeGauge
