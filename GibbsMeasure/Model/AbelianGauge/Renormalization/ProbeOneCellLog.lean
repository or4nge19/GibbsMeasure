/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.ProbeFlowMass
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ProbeMarkedPlacement
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ProbeCellCopies
public import GibbsMeasure.Model.AbelianGauge.Renormalization.CoarseTraceLog
public import GibbsMeasure.Model.AbelianGauge.Renormalization.TerminalDensityAnalytic
public import GibbsMeasure.Mathlib.Analysis.Complex.BranchLogRoot
public import GibbsMeasure.Mathlib.Analysis.Normed.Algebra.Spectrum

/-!
# The one-cell free logarithm is analytic on the printed disc

prop:interacting-one-cell (QED3.tex 31a47c5 l.18192–18200): the free ratio has the logarithm
`ℓ₀(t) = ∑_X 𝔓_*(X, t ĉ_c) + g_D^0(t)`, "analytic on `|t| < t_x^+`", with
`t_x^+ = e_*^{3ε}/(√h C_β)` (eq:interacting-mark-radii l.17919–17923) and the free coarse log
`g_D^θ(t) = tr log (1 + D_*(c_θ)⁻¹ [D_*(c_θ + t ĉ_c) - D_*(c_θ)])`, the logarithm the matrix power
series (eq:interacting-free-coarse-log l.18169–18172; its convergence and analyticity, proof
l.18220–18229, from "the real covariance and the integrated insertion bounds").

* `rpow_neg_one_add_three_mul_le_rpow_neg_one_add`, `div_mul_le_rpow_neg_one_add_three_mul`: the
  arithmetic of the radii.
* `exists_chargeCeiling_analyticOnNhd_sum_accumulatedDeterminant_markRadius`: T2 AT `t_x^+`, the
  determinant part analytic on the printed open disc, with the stop clause of the copy in the
  place of a hypothesis on the probe.
* `Matrix.analyticOnNhd_tsum_trace_log_comp`: the trace of the logarithmic series of an analytic
  matrix family of operator norm below one is analytic.
* `analyticOnNhd_tsum_trace_log_coarseOperatorC_mul_add`: the free coarse log at the coarse
  operator, a REDUCTION on the invertibility of the fine block operator and the insertion bound.
* `exists_chargeCeiling_analyticOnNhd_oneCellFreeLog`: `ℓ₀` analytic on `|t| < t_x^+`, a
  REDUCTION on the same two premises on the disc.

The analyticity of the trace-log series itself (`Matrix.analyticOnNhd_tsum_trace_log`) is on the
carrier head (`GibbsMeasure/Mathlib/Analysis/Matrix/TraceLogAnalytic`), not on this branch; the
composite form here is proved directly from `Complex.analyticOnNhd_of_exp_comp_eqOn`.
-/

@[expose] public section

noncomputable section

open Finset Set SimpleGraph EuclideanSpace CubicalCochain
open scoped ContDiff Matrix.Norms.L2Operator

namespace Matrix

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {n : Type*} [Fintype n]
  [DecidableEq n]

/-- **The trace of the logarithmic series of an analytic matrix family is analytic** (QED3.tex
31a47c5 l.18220–18229: "the series in eq:interacting-free-coarse-log converges, is analytic"):
for `X : E → Matrix n n ℂ` with analytic entries on an open set `U` and `‖X x‖ < 1` on `U`
(`L²` operator norm), `x ↦ ∑_k (-1)^{k+1} tr (X(x)^k) / k` is analytic on `U`. It is a continuous
logarithm of the analytic function `x ↦ det (1 + X x)` (`exp_tsum_trace_log`,
`continuousOn_tsum_trace_log`). -/
theorem analyticOnNhd_tsum_trace_log_comp {U : Set E} (hU : IsOpen U) {X : E → Matrix n n ℂ}
    (hX : ∀ i j, AnalyticOnNhd ℂ (fun x ↦ X x i j) U) (hX1 : ∀ x ∈ U, ‖X x‖ < 1) :
    AnalyticOnNhd ℂ (fun x ↦ ∑' k : ℕ, (-1) ^ (k + 1) * (X x ^ k).trace / k) U := by
  have hdet : AnalyticOnNhd ℂ (fun x ↦ (1 + X x).det) U :=
    analyticOnNhd_det fun i j ↦ by
      simp only [Matrix.add_apply]
      exact analyticOnNhd_const.add (hX i j)
  have hc : ContinuousOn X U :=
    continuousOn_iff_continuous_domRestrict.2
      (continuous_matrix fun i j ↦ (hX i j).continuousOn.domRestrict)
  have hg : ContinuousOn (fun x ↦ ∑' k : ℕ, (-1) ^ (k + 1) * (X x ^ k).trace / k) U :=
    continuousOn_tsum_trace_log.comp hc fun x hx ↦ mem_ball_zero_iff.2 (hX1 x hx)
  refine Complex.analyticOnNhd_of_exp_comp_eqOn hU hdet hg fun x hx ↦ ?_
  exact exp_tsum_trace_log (spectralRadius_lt_one_of_norm_lt_one (hX1 x hx))

end Matrix

namespace AbelianGauge

open LatticeGauge LatticeGauge.Abelian AffineSignedPerm Extraction Polymer

section OneCellLog

/-- **The radii of the printed disc lie in the balls of the determinant input**: for
`0 < x ≤ y ≤ 1` and `0 ≤ ε ≤ 1`, `y^{-1+3ε} ≤ x^{-1+ε}` (QED3.tex 31a47c5 l.17936–17943 at
`x = e_j ≤ y = e_*`). -/
theorem rpow_neg_one_add_three_mul_le_rpow_neg_one_add {x y ε : ℝ} (hx : 0 < x) (hxy : x ≤ y)
    (hy1 : y ≤ 1) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) : y ^ (-1 + 3 * ε) ≤ x ^ (-1 + ε) :=
  (Real.rpow_le_rpow_of_exponent_ge (hx.trans_le hxy) hy1 (by linarith)).trans
    (Real.rpow_le_rpow_of_nonpos hx hxy (by linarith))

/-- **The printed radius and the stop clause** (QED3.tex 31a47c5 eq:interacting-mark-radii
l.17919–17923, `t_x^+ = e_*^{3ε}/(√h C_β)`, with eq:interacting-external-probe-bound
l.17253–17254 and `e_* ≤ e √h`, l.17932–17933): for `0 < e_*`, `0 < h`, `0 < C_β`,
`e_* ≤ e √h` and `a ≤ C_β / e`: `t_x^+ a ≤ e_*^{-1+3ε}`. -/
theorem div_mul_le_rpow_neg_one_add_three_mul {e es h Cβ a ε : ℝ} (hes : 0 < es) (hh : 0 < h)
    (hCβ : 0 < Cβ) (hesh : es ≤ e * √h) (ha : a ≤ Cβ / e) :
    es ^ (3 * ε) / (√h * Cβ) * a ≤ es ^ (-1 + 3 * ε) := by
  have hs : 0 < √h := Real.sqrt_pos.2 hh
  have h0 : 0 ≤ es ^ (3 * ε) / (√h * Cβ) := div_nonneg (Real.rpow_nonneg hes.le _) (by positivity)
  calc es ^ (3 * ε) / (√h * Cβ) * a ≤ es ^ (3 * ε) / (√h * Cβ) * (Cβ / e) :=
        mul_le_mul_of_nonneg_left ha h0
    _ = es ^ (3 * ε) / (√h * e) := by
        rw [div_mul_div_comm, show √h * Cβ * e = √h * e * Cβ by ring,
          mul_div_mul_right _ _ hCβ.ne']
    _ ≤ es ^ (3 * ε) / es :=
        div_le_div_of_nonneg_left (Real.rpow_nonneg hes.le _) hes (by rw [mul_comm]; exact hesh)
    _ = es ^ (-1 + 3 * ε) := by
        rw [Real.rpow_add hes, Real.rpow_neg_one, div_eq_mul_inv, mul_comm]

/-- **T2 at the printed radius: the determinant part of the one-cell logarithm is analytic on
`|t| < t_x^+`** (QED3.tex 31a47c5 l.18198–18200 with l.17963–17969;
`t_x^+ = e_*^{3ε}/(√h C_β)`, eq:interacting-mark-radii l.17919–17923; the stop clause
eq:interacting-external-probe-bound l.17253–17254 of the copy at an admitted placement
l.17133–17138; the masses `μ_j = m̄ a_j` of l.13341), a THEOREM. WEAKER than the print, said
first: the determinant part only (the free coarse log is the REDUCTION
`exists_chargeCeiling_analyticOnNhd_oneCellFreeLog`); real characters; the existential `a'`,
`ē₀`; `e_* ≤ 1`, `ε ≤ 1`, `η ≤ 1`; one bound `B` of the first and second partials,
`C_β = 2 √h (1 + h + 3h²) B` (so `C_β > 0` and the print's `t_x^+ = ∞` at `C_β = 0` does not
arise); the charges below the stop by `e_j L^{(k-j)/2} = e_*`. For the copy
`ĉ_c = e⁻¹ L^{-k/2} S_c` (`S_c` the periodized source of `referenceCellForm p η v β c`):
`t ↦ ∑_{X ∈ 𝒫_k} 𝔓_k(X, t ĉ_c)` is analytic on the open disc `|t| < t_x^+`, hence on a complex
neighbourhood of the closed disc `|t| ≤ t_x`. Proof: the radii `rad_j = e_*^{-1+3ε}` and
`ρ_x = t_x^+` in `exists_chargeCeiling_analyticOnNhd_sum_accumulatedDeterminant_depthMass`, with
`L^k |ĉ_c| ≤ C_β / e` (`stopClauses_mul_periodizedSource_referenceCellForm`). BINDER ORDER:
`ρ L ε α_h`; `∃ a'`; `∃ ē₀`; `∀ m T K k` with the side data; `∀ m̄ e_j α_χ`; `∀ β z η r B`;
`∀ p v c` with the placement; `∀ h e e_*`; `∀ ĉ`: `a'` and `ē₀` do not depend on the cell, the
placement, the probe, the torus or the levels. -/
theorem exists_chargeCeiling_analyticOnNhd_sum_accumulatedDeterminant_markRadius {ρ : ℝ}
    (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (L : ℕ) [NeZero L] (hL : Odd L) (hL5 : 5 ≤ L) {ε : ℝ}
    (hε : 0 < ε) (hε1 : ε ≤ 1) {αh : ℝ} (hαh0 : 0 < αh) (hαh1 : αh < 1) :
    ∃ a' : ℝ, 0 ≤ a' ∧ ∃ ē₀ : ℝ, 0 < ē₀ ∧
      ∀ m T K k : ℕ, L ∣ L ^ m → Odd (L ^ m / L) → 4 * L < L ^ m →
      fermionThreshold L (2 * Real.exp 1 * (42 + 6 * 1)) a' 2 ≤ ((L ^ m : ℕ) : ℝ) →
      (∀ j, j < k → j + 1 ≤ K ∧ m + 2 ≤ T + (K - (j + 1))) →
      ∀ mbar : ℝ, 0 < mbar → ∀ (ej : ℕ → ℝ) (αχ : ℕ → Set.powersetCard (Fin 3) 1 → ℝ),
      (∀ j < k, 0 < ej j ∧ ej j ≤ ē₀ ∧ ∀ I, Complex.exp (Complex.I * ej j * αχ j I) ^ 2 = 1) →
      ∀ (β : Fin 3 → Fin 3 → ProbeSpace → ℝ) (z : ProbeSpace) (η r B : ℝ), 0 < η → η ≤ 1 →
      0 ≤ r → 0 < B → (∀ μ ν, ContDiff ℝ ∞ (β μ ν)) → (∀ μ ν y, β μ ν y ≠ 0 → ‖y - z‖ ≤ r) →
      (∀ i μ ν y, |partialDeriv i (β μ ν) y| ≤ B) →
      (∀ i i' μ ν y, |partialDeriv i (partialDeriv i' (β μ ν)) y| ≤ B) →
      ∀ (p : ℕ) (v : ProbeSpace) (c : Fin 3 → ℕ),
      L ^ k * (L * (L ^ m * chamberFlowSide L m T K k)) = L * p →
      (∀ y : ProbeSpace, ‖y - (z + v)‖ ≤ r + 2 →
        ∀ μ, (p : ℝ) * (η / 2) / 8 ≤ y μ ∧ y μ ≤ 7 * ((p : ℝ) * (η / 2)) / 8) →
      ∀ h e es : ℝ, 0 < e → 0 < es → es ≤ 1 → es ≤ e * √h → η * ((L ^ k : ℕ) : ℝ) ≤ h →
      (∀ j < k, ej j * (L : ℝ) ^ (((k - j : ℕ) : ℝ) / 2) = es) →
      ∀ ĉ : LatticeLink (Fin 3 → ZMod (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k))))
        (Fin 3) → ℝ,
      (∀ l, ĉ l = e⁻¹ * (√((L ^ k : ℕ) : ℝ))⁻¹ *
        periodizedSource (fun _ ↦ L ^ k * (L * (L ^ m * chamberFlowSide L m T K k))) η
          (referenceCellForm p η v β c) (LatticeLink.equivCubicalCell l)) →
      AnalyticOnNhd ℂ (fun t : ℂ ↦ ∑ X ∈ connectedPolymers (L * chamberFlowSide L m T K k),
        accumulatedDeterminant
          (C := fun j ↦ Fin 3 → ZMod (L * chamberFlowSide L m T K j))
          (A := fun j ↦ LatticeLink
            (Fin 3 → ZMod (L ^ j * (L * (L ^ m * chamberFlowSide L m T K j)))) (Fin 3) → ℂ)
          (fun j ↦ connectedPolymers (L * chamberFlowSide L m T K j))
          (fun j X ↦ if h : chamberFlowSide L m T K j = L * chamberFlowSide L m T K (j + 1) then
            (X.image (torusCoarse L (chamberFlowSide L m T K j))).map (siteCast h).toEmbedding
            else ∅)
          (fun j c ↦ if h : chamberFlowSide L m T K j = L * chamberFlowSide L m T K (j + 1) then
            (connectionScale L (L ^ j) (L ^ m * chamberFlowSide L m T K j)
              ((fun l : LatticeLink
                  (Fin 3 → ZMod (L * L ^ j * (L ^ m * chamberFlowSide L m T K j))) (Fin 3) ↦
                c (LatticeLink.congr (siteCast (outputSide_eq_of_eq_mul L j (L ^ m) h))
                  (Equiv.refl (Fin 3)) l)), 0)).1 else 0)
          (fun j ↦ chamberDeterminantTerm ρ L (L ^ m) (chamberFlowSide L m T K j) j
            (depthMass L mbar K) (ej j) (αχ j))
          k X (fun l ↦ t * (ĉ l : ℂ)))
        (Metric.ball 0 (es ^ (3 * ε) / (√h * (2 * √h * (1 + h + 3 * h ^ 2) * B)))) := by
  obtain ⟨a', ha', ē₀, hē₀, H⟩ :=
    exists_chargeCeiling_analyticOnNhd_sum_accumulatedDeterminant_depthMass hρ hρ1 L hL hL5 hε
      hαh0 hαh1
  refine ⟨a', ha', ē₀, hē₀, fun m T K k hLM hoddM h4 hthr hlev mbar hm ej αχ hdata β z η r B hη
    hη1 hr hB hβ hβz hB₁ hB₂ p v c hp hadm h e es he hes0 hes1 hesh hah hej ĉ hĉ ↦ ?_⟩
  have hN : 0 < L ^ k := pow_pos (NeZero.pos L) k
  have hh : 0 < h := lt_of_lt_of_le (mul_pos hη (Nat.cast_pos.2 hN)) hah
  have hsep := (separations_of_admittedPlacement hp (NeZero.pos L) hη1 hr
    (add_le_and_le_sub_of_admittedPlacement hr hadm)).1
  have hcl := (stopClauses_mul_periodizedSource_referenceCellForm (N := L ^ k) hη he hN hB hβ
    hβz hB₁ hB₂ hsep hah p v c ĉ hĉ).2.2.2
  have hCβ : 0 < 2 * √h * (1 + h + 3 * h ^ 2) * B := by
    have := Real.sqrt_pos.2 hh
    positivity
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne L)
  have hrad : ∀ j < k, es ^ (-1 + 3 * ε) ≤ ej j ^ (-1 + ε) := fun j hj ↦ by
    have hej0 := (hdata j hj).1
    have hle : ej j ≤ es := by
      rw [← hej j hj]
      exact le_mul_of_one_le_right hej0.le (Real.one_le_rpow hL1 (by positivity))
    exact rpow_neg_one_add_three_mul_le_rpow_neg_one_add hej0 hle hes1 hε.le hε1
  exact H m T K k hLM hoddM h4 hthr hlev mbar hm ej αχ hdata (fun _ ↦ es ^ (-1 + 3 * ε))
    (fun j hj ↦ ⟨hrad j hj, le_rfl⟩) (Real.rpow_pos_of_pos hes0 _) ĉ
    (es ^ (3 * ε) / (√h * (2 * √h * (1 + h + 3 * h ^ 2) * B)))
    fun l ↦ div_mul_le_rpow_neg_one_add_three_mul hes0 hh hCβ hesh (hcl l)

/-- **The free coarse log is analytic where the fine operator is invertible and the insertion
is small: a REDUCTION** (QED3.tex 31a47c5 eq:interacting-free-coarse-log l.18169–18172, proof
l.18220–18229: "the series … converges, is analytic"). PREMISES, named first: `hF`, the
invertibility of the fine block operator `F_∞` at `t ĉ + C₀` on `U` (the print's "real
covariance"), and `hop`, the insertion bound `‖D_k(C₀)⁻¹ (D_k(t ĉ + C₀) - D_k(C₀))‖ < 1` on `U`
(the print's `≤ 2 g_1 C_K e_*^{2ε} ≤ 1/2` from "the integrated insertion bounds", l.18221–18226;
`Renormalization/CoarseInsertionBounds`). WEAKER than the print, said first: those two premises.
At the coarse operator `D_k` of `norm_tsum_trace_log_coarseOperatorC_le_and_exp_eq` (level `k`,
`(ℤ/T)³`, `T = L^k N'`, any spin matrices, weights, regulator, mass and charge), a real probe `ĉ`
and a base connection `C₀` (`C₀ = A_χ`: `g_D^0`; `C₀ = A_χ + c_θ`: `g_D^θ`), on an open set
`U ⊆ ℂ`: `t ↦ ∑_i (-1)^{i+1} tr (X(t)^i) / i`, `X(t) = D_k(C₀)⁻¹ (D_k(t ĉ + C₀) - D_k(C₀))`, is
analytic on `U`. The entries of `D_k` are analytic where `F_∞` is invertible
(`analyticOnNhd_coarseOperatorC_apply`); the link and block phases are entire in `t`. -/
theorem analyticOnNhd_tsum_trace_log_coarseOperatorC_mul_add {s : Type*} [DecidableEq s]
    [Fintype s] (γ : Fin 3 → Matrix s s ℂ) (w : Fin 4 → ℝ) (ρ : ℝ) (L : ℕ) [NeZero L] (k : ℕ)
    {T N' : ℕ} [NeZero T] [NeZero N'] (hT : T = L ^ k * N') (μ q : ℝ)
    (ĉ : LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℝ) (C₀ : LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℂ)
    {U : Set ℂ} (hU : IsOpen U)
    (hF : ∀ t ∈ U, (blockedOperatorC (n := 2) (ZMod.torusCast T) γ w ρ
        (fun x ↦ torusBlockIndex (L ^ k) N' (siteCast hT x)) ((L ^ k : ℕ) : ℝ)⁻¹
        (blockPenaltyCoeff L k) μ (linkPhaseC q ((fun l ↦ t * (ĉ l : ℂ)) + C₀))
        (chamberSitePhase L k q ((fun l ↦ t * (ĉ l : ℂ)) + C₀))).det ≠ 0)
    (hop : ∀ t ∈ U, ‖(coarseOperatorC (n := 2) (ZMod.torusCast T) γ w ρ
        (fun x ↦ torusBlockIndex (L ^ k) N' (siteCast hT x)) ((L ^ k : ℕ) : ℝ)⁻¹
        (blockPenaltyCoeff L k) μ (linkPhaseC q (C₀))
        (chamberSitePhase L k q (C₀)))⁻¹ *
        ((coarseOperatorC (n := 2) (ZMod.torusCast T) γ w ρ
          (fun x ↦ torusBlockIndex (L ^ k) N' (siteCast hT x)) ((L ^ k : ℕ) : ℝ)⁻¹
          (blockPenaltyCoeff L k) μ (linkPhaseC q ((fun l ↦ t * (ĉ l : ℂ)) + C₀))
          (chamberSitePhase L k q ((fun l ↦ t * (ĉ l : ℂ)) + C₀))) -
          (coarseOperatorC (n := 2) (ZMod.torusCast T) γ w ρ
            (fun x ↦ torusBlockIndex (L ^ k) N' (siteCast hT x)) ((L ^ k : ℕ) : ℝ)⁻¹
            (blockPenaltyCoeff L k) μ (linkPhaseC q (C₀))
            (chamberSitePhase L k q (C₀))))‖ < 1) :
    AnalyticOnNhd ℂ (fun t : ℂ ↦
      ∑' i : ℕ, (-1) ^ (i + 1) *
        (((coarseOperatorC (n := 2) (ZMod.torusCast T) γ w ρ
          (fun x ↦ torusBlockIndex (L ^ k) N' (siteCast hT x)) ((L ^ k : ℕ) : ℝ)⁻¹
          (blockPenaltyCoeff L k) μ (linkPhaseC q (C₀))
          (chamberSitePhase L k q (C₀)))⁻¹ *
          ((coarseOperatorC (n := 2) (ZMod.torusCast T) γ w ρ
            (fun x ↦ torusBlockIndex (L ^ k) N' (siteCast hT x)) ((L ^ k : ℕ) : ℝ)⁻¹
            (blockPenaltyCoeff L k) μ (linkPhaseC q ((fun l ↦ t * (ĉ l : ℂ)) + C₀))
            (chamberSitePhase L k q ((fun l ↦ t * (ĉ l : ℂ)) + C₀))) -
            (coarseOperatorC (n := 2) (ZMod.torusCast T) γ w ρ
              (fun x ↦ torusBlockIndex (L ^ k) N' (siteCast hT x)) ((L ^ k : ℕ) : ℝ)⁻¹
              (blockPenaltyCoeff L k) μ (linkPhaseC q (C₀))
              (chamberSitePhase L k q (C₀))))) ^ i).trace / i) U := by
  have hz : ∀ l, AnalyticOnNhd ℂ (fun t : ℂ ↦
      linkPhaseC q ((fun l ↦ t * (ĉ l : ℂ)) + C₀) l) U := fun l t _ ↦ by
    have hd : Differentiable ℂ fun t : ℂ ↦ linkPhaseC q ((fun l ↦ t * (ĉ l : ℂ)) + C₀) l := by
      simp only [linkPhaseC, Pi.add_apply]
      fun_prop
    exact hd.analyticAt t
  have hz0 : ∀ t ∈ U, ∀ l, linkPhaseC q ((fun l ↦ t * (ĉ l : ℂ)) + C₀) l ≠ 0 :=
    fun _ _ _ ↦ Complex.exp_ne_zero _
  have hψ : ∀ x, AnalyticOnNhd ℂ (fun t : ℂ ↦
      (chamberSitePhase L k q ((fun l ↦ t * (ĉ l : ℂ)) + C₀) x : ℂ)) U := fun x t _ ↦ by
    have he : (fun t : ℂ ↦ (chamberSitePhase L k q ((fun l ↦ t * (ĉ l : ℂ)) + C₀) x : ℂ)) =
        fun t : ℂ ↦ (expPhaseC q (nestedPhaseMap (ZMod.torusCast T) L k ZMod.torusLift)
          (t • (fun b ↦ (ĉ (LatticeLink.equivCubicalCell.symm b) : ℂ)) +
            fun b ↦ C₀ (LatticeLink.equivCubicalCell.symm b)) (x, 1) : ℂ) := rfl
    rw [he]
    exact (differentiable_coe_expPhaseC_affine q _ _ _ _).analyticAt t
  have hD := analyticOnNhd_coarseOperatorC_apply (n := 2) (ZMod.torusCast T) γ w ρ
    (fun x ↦ torusBlockIndex (L ^ k) N' (siteCast hT x)) ((L ^ k : ℕ) : ℝ)⁻¹
    (blockPenaltyCoeff L k) μ hz hz0 hψ hF
  refine Matrix.analyticOnNhd_tsum_trace_log_comp hU ?_ hop
  intro i j
  refine Matrix.analyticOnNhd_mul_apply ?_ ?_ i j
  · exact fun _ _ ↦ analyticOnNhd_const
  · intro a c
    simp only [Matrix.sub_apply]
    exact (hD a c).sub analyticOnNhd_const

/-- **`ℓ₀` is analytic on the printed disc `|t| < t_x^+`: a REDUCTION** (QED3.tex 31a47c5
prop:interacting-one-cell l.18197–18200, `ℓ₀(t) = ∑_X 𝔓_*(X, t ĉ_c) + g_D^0(t)`, "analytic on
`|t| < t_x^+`"). PREMISES, named first: on the disc, the invertibility of the fine block operator
at `t ĉ_c + C₀` (`hF`) and the insertion bound below one (`hop`), as in
`analyticOnNhd_tsum_trace_log_coarseOperatorC_mul_add`. WEAKER than the print, said first: those
premises, and as `exists_chargeCeiling_analyticOnNhd_sum_accumulatedDeterminant_markRadius` for the
determinant part. The base connection `C₀` of the stop operator is a binder (`C₀ = A_χ` gives
`g_D^0`). Evenness and reality on the real axis: `oneCellFreeLog_neg_eq_and_conj_ofReal_eq` (at
`C₀ = A_χ`, the chamber data; `χ² = 1` of the coarse character for the evenness). Not stated:
independence of the cell and of the placement (l.18200–18202). BINDER ORDER: as `…_markRadius`
up to `∀ ĉ`; then the coarse data `∀ s γ w μ q C₀`: `a'` and `ē₀` do not depend on them. -/
theorem exists_chargeCeiling_analyticOnNhd_oneCellFreeLog {ρ : ℝ}
    (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (L : ℕ) [NeZero L] (hL : Odd L) (hL5 : 5 ≤ L) {ε : ℝ}
    (hε : 0 < ε) (hε1 : ε ≤ 1) {αh : ℝ} (hαh0 : 0 < αh) (hαh1 : αh < 1) :
    ∃ a' : ℝ, 0 ≤ a' ∧ ∃ ē₀ : ℝ, 0 < ē₀ ∧
      ∀ m T K k : ℕ, L ∣ L ^ m → Odd (L ^ m / L) → 4 * L < L ^ m →
      fermionThreshold L (2 * Real.exp 1 * (42 + 6 * 1)) a' 2 ≤ ((L ^ m : ℕ) : ℝ) →
      (∀ j, j < k → j + 1 ≤ K ∧ m + 2 ≤ T + (K - (j + 1))) →
      ∀ mbar : ℝ, 0 < mbar → ∀ (ej : ℕ → ℝ) (αχ : ℕ → Set.powersetCard (Fin 3) 1 → ℝ),
      (∀ j < k, 0 < ej j ∧ ej j ≤ ē₀ ∧ ∀ I, Complex.exp (Complex.I * ej j * αχ j I) ^ 2 = 1) →
      ∀ (β : Fin 3 → Fin 3 → ProbeSpace → ℝ) (z : ProbeSpace) (η r B : ℝ), 0 < η → η ≤ 1 →
      0 ≤ r → 0 < B → (∀ μ ν, ContDiff ℝ ∞ (β μ ν)) → (∀ μ ν y, β μ ν y ≠ 0 → ‖y - z‖ ≤ r) →
      (∀ i μ ν y, |partialDeriv i (β μ ν) y| ≤ B) →
      (∀ i i' μ ν y, |partialDeriv i (partialDeriv i' (β μ ν)) y| ≤ B) →
      ∀ (p : ℕ) (v : ProbeSpace) (c : Fin 3 → ℕ),
      L ^ k * (L * (L ^ m * chamberFlowSide L m T K k)) = L * p →
      (∀ y : ProbeSpace, ‖y - (z + v)‖ ≤ r + 2 →
        ∀ μ, (p : ℝ) * (η / 2) / 8 ≤ y μ ∧ y μ ≤ 7 * ((p : ℝ) * (η / 2)) / 8) →
      ∀ h e es : ℝ, 0 < e → 0 < es → es ≤ 1 → es ≤ e * √h → η * ((L ^ k : ℕ) : ℝ) ≤ h →
      (∀ j < k, ej j * (L : ℝ) ^ (((k - j : ℕ) : ℝ) / 2) = es) →
      ∀ ĉ : LatticeLink (Fin 3 → ZMod (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k))))
        (Fin 3) → ℝ,
      (∀ l, ĉ l = e⁻¹ * (√((L ^ k : ℕ) : ℝ))⁻¹ *
        periodizedSource (fun _ ↦ L ^ k * (L * (L ^ m * chamberFlowSide L m T K k))) η
          (referenceCellForm p η v β c) (LatticeLink.equivCubicalCell l)) →
      ∀ (s : Type) [DecidableEq s] [Fintype s] (γ : Fin 3 → Matrix s s ℂ) (w : Fin 4 → ℝ)
        (μ q : ℝ) (C₀ : LatticeLink
          (Fin 3 → ZMod (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k)))) (Fin 3) → ℂ),
      (∀ t ∈ Metric.ball (0 : ℂ) (es ^ (3 * ε) / (√h * (2 * √h * (1 + h + 3 * h ^ 2) * B))),
        (blockedOperatorC (n := 2)
          (ZMod.torusCast (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k)))) γ w ρ
          (fun x ↦ torusBlockIndex (L ^ k) (L * (L ^ m * chamberFlowSide L m T K k))
            (siteCast rfl x)) ((L ^ k : ℕ) : ℝ)⁻¹
          (blockPenaltyCoeff L k) μ (linkPhaseC q ((fun l ↦ t * (ĉ l : ℂ)) + C₀))
          (chamberSitePhase L k q ((fun l ↦ t * (ĉ l : ℂ)) + C₀))).det ≠ 0) →
      (∀ t ∈ Metric.ball (0 : ℂ) (es ^ (3 * ε) / (√h * (2 * √h * (1 + h + 3 * h ^ 2) * B))),
        ‖(coarseOperatorC (n := 2)
          (ZMod.torusCast (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k)))) γ w ρ
          (fun x ↦ torusBlockIndex (L ^ k) (L * (L ^ m * chamberFlowSide L m T K k))
            (siteCast rfl x)) ((L ^ k : ℕ) : ℝ)⁻¹
          (blockPenaltyCoeff L k) μ (linkPhaseC q (C₀))
          (chamberSitePhase L k q (C₀)))⁻¹ *
          ((coarseOperatorC (n := 2)
            (ZMod.torusCast (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k)))) γ w ρ
            (fun x ↦ torusBlockIndex (L ^ k) (L * (L ^ m * chamberFlowSide L m T K k))
              (siteCast rfl x)) ((L ^ k : ℕ) : ℝ)⁻¹
            (blockPenaltyCoeff L k) μ (linkPhaseC q ((fun l ↦ t * (ĉ l : ℂ)) + C₀))
            (chamberSitePhase L k q ((fun l ↦ t * (ĉ l : ℂ)) + C₀))) -
            (coarseOperatorC (n := 2)
              (ZMod.torusCast (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k)))) γ w ρ
              (fun x ↦ torusBlockIndex (L ^ k) (L * (L ^ m * chamberFlowSide L m T K k))
                (siteCast rfl x)) ((L ^ k : ℕ) : ℝ)⁻¹
              (blockPenaltyCoeff L k) μ (linkPhaseC q (C₀))
              (chamberSitePhase L k q (C₀))))‖ < 1) →
      AnalyticOnNhd ℂ (fun t : ℂ ↦ (∑ X ∈ connectedPolymers (L * chamberFlowSide L m T K k),
        accumulatedDeterminant
          (C := fun j ↦ Fin 3 → ZMod (L * chamberFlowSide L m T K j))
          (A := fun j ↦ LatticeLink
            (Fin 3 → ZMod (L ^ j * (L * (L ^ m * chamberFlowSide L m T K j)))) (Fin 3) → ℂ)
          (fun j ↦ connectedPolymers (L * chamberFlowSide L m T K j))
          (fun j X ↦ if h : chamberFlowSide L m T K j = L * chamberFlowSide L m T K (j + 1) then
            (X.image (torusCoarse L (chamberFlowSide L m T K j))).map (siteCast h).toEmbedding
            else ∅)
          (fun j c ↦ if h : chamberFlowSide L m T K j = L * chamberFlowSide L m T K (j + 1) then
            (connectionScale L (L ^ j) (L ^ m * chamberFlowSide L m T K j)
              ((fun l : LatticeLink
                  (Fin 3 → ZMod (L * L ^ j * (L ^ m * chamberFlowSide L m T K j))) (Fin 3) ↦
                c (LatticeLink.congr (siteCast (outputSide_eq_of_eq_mul L j (L ^ m) h))
                  (Equiv.refl (Fin 3)) l)), 0)).1 else 0)
          (fun j ↦ chamberDeterminantTerm ρ L (L ^ m) (chamberFlowSide L m T K j) j
            (depthMass L mbar K) (ej j) (αχ j))
          k X (fun l ↦ t * (ĉ l : ℂ))) +
        ∑' i : ℕ, (-1) ^ (i + 1) *
          (((coarseOperatorC (n := 2)
            (ZMod.torusCast (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k)))) γ w ρ
            (fun x ↦ torusBlockIndex (L ^ k) (L * (L ^ m * chamberFlowSide L m T K k))
              (siteCast rfl x)) ((L ^ k : ℕ) : ℝ)⁻¹
            (blockPenaltyCoeff L k) μ (linkPhaseC q (C₀))
            (chamberSitePhase L k q (C₀)))⁻¹ *
            ((coarseOperatorC (n := 2)
              (ZMod.torusCast (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k)))) γ w ρ
              (fun x ↦ torusBlockIndex (L ^ k) (L * (L ^ m * chamberFlowSide L m T K k))
                (siteCast rfl x)) ((L ^ k : ℕ) : ℝ)⁻¹
              (blockPenaltyCoeff L k) μ (linkPhaseC q ((fun l ↦ t * (ĉ l : ℂ)) + C₀))
              (chamberSitePhase L k q ((fun l ↦ t * (ĉ l : ℂ)) + C₀))) -
              (coarseOperatorC (n := 2)
                (ZMod.torusCast (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k)))) γ w ρ
                (fun x ↦ torusBlockIndex (L ^ k) (L * (L ^ m * chamberFlowSide L m T K k))
                  (siteCast rfl x)) ((L ^ k : ℕ) : ℝ)⁻¹
                (blockPenaltyCoeff L k) μ (linkPhaseC q (C₀))
                (chamberSitePhase L k q (C₀))))) ^ i).trace / i)
        (Metric.ball (0 : ℂ) (es ^ (3 * ε) / (√h * (2 * √h * (1 + h + 3 * h ^ 2) * B)))) := by
  obtain ⟨a', ha', ē₀, hē₀, H⟩ :=
    exists_chargeCeiling_analyticOnNhd_sum_accumulatedDeterminant_markRadius hρ hρ1 L hL hL5 hε hε1
      hαh0 hαh1
  refine ⟨a', ha', ē₀, hē₀, fun m T K k hLM hoddM h4 hthr hlev mbar hm ej αχ hdata β z η r B hη
    hη1 hr hB hβ hβz hB₁ hB₂ p v c hp hadm h e es he hes0 hes1 hesh hah hej ĉ hĉ s _ _ γ w μ q C₀ hF
    hop ↦ ?_⟩
  exact (H m T K k hLM hoddM h4 hthr hlev mbar hm ej αχ hdata β z η r B hη hη1 hr hB hβ hβz hB₁ hB₂
    p v c hp hadm h e es he hes0 hes1 hesh hah hej ĉ hĉ).add
    (analyticOnNhd_tsum_trace_log_coarseOperatorC_mul_add γ w ρ L k rfl μ q ĉ C₀
      Metric.isOpen_ball hF hop)

end OneCellLog

end AbelianGauge
