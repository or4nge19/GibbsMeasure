/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberStepHolomorphic
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ProbeOneCellSeamFlowStop
public import GibbsMeasure.Model.AbelianGauge.Renormalization.TerminalPhasesTwistSeam
public import GibbsMeasure.Model.AbelianGauge.Renormalization.StopTerminalInputPhotonBase
public import GibbsMeasure.Model.AbelianGauge.Renormalization.TerminalFieldRowsPhotonSegment
public import GibbsMeasure.Model.AbelianGauge.Renormalization.SeamTerminalInput
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberFlowPairPhotonAdmission
public import GibbsMeasure.Model.AbelianGauge.Renormalization.FamilyTrajectoryStopActivity
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberTerminalDensityGauge
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberTunedInteractionField
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ReferenceStopObjects

/-!
# The one-cell logarithm at the zero-mean photon base and its field data

QED3.tex 31a47c5 prop:interacting-one-cell (l.18185–18216) is used at a field `x = (θ, A)` with
`|curl A| ≤ p_t` and `A` of mean zero by the print's route (l.18132–18136): the stop density is
gauge invariant in its photon argument
(`chamberTerminalDensity_sub_gradient_of_mem_chamberActivitySpace`),
and at the base-point gauge `A^g = A - ∇λ₀` the photon field minus the constant is small,
`|e_* H_*^ph A^g| ≤ L^{-k} ε_B` (`photonBound_terminalCalibConst`), so the one-cell statement along
the real segment from the seam applies at `(θ, A^g)`. This file proves the field premises of that
statement at such a field, each in the form in which the statement asks it:

* `AbelianGauge.exists_det_ne_zero_chamberPhotonField_probe`: the invertibility along one probe at
  the photon base in the field order of the one-cell statement.
* `AbelianGauge.exists_blockMajorantNorm_inv_seamTwist_pm_le`: the seam inputs at `±(θ + π)/q`.
* `AbelianGauge.rowsWindow_of_lt`, `AbelianGauge.two_mul_two_mul_exp_le_max`: the window and the
  row constant.
* `AbelianGauge.exists_rows_chamberPhotonField_probe_of_small`: the field rows along one probe at a
  small photon field.

* `AbelianGauge.mul_le_half_of_mul_max_le`: one smallness at a maximum of two constants.
* `AbelianGauge.photonBound_basePoint_add_dirConst`: the base-point gauge of a mean-zero field of
  small curvature, twisted by a constant: its curvature and the smallness of its photon field.
* `AbelianGauge.chamberTerminalDensity_probeRatio_sub_gradient`: the probe ratio of the stop
  density is that at the base-point gauge.
* `AbelianGauge.mul_sq_le_sq_four_mul_of_four_mul_le`: the rows constant dominates the one-cell
  constant.
* `AbelianGauge.eventually_oneCellLog_photonBase_chargeConditions` (with a witness): the charge
  conditions of the one-cell logarithm hold for all small stop charges.
* `AbelianGauge.exists_oneCellLog_referenceStop_photonBase`: the one-cell logarithm of the
  reference stop at every twist and every mean-zero field of small curvature (the frame's
  premises `hgc`, `hge`, `hg0`, `hgM`), the interaction along the probe from
  `exists_analyticOnNhd_chamberStepInteraction_probe`.

## References

* QED3.tex 31a47c5: l.14140–14152, l.14864–14877, l.17416–17431, l.17686–17699, l.18030–18107,
  l.18132–18136, l.18185–18216.
-/

@[expose] public section

noncomputable section

open Finset Matrix ChamberDirac AffineSignedPerm LatticeGauge LatticeGauge.Abelian CubicalCell
open AbelianGauge.Extraction ExteriorAlgebra Filter Topology
open scoped NNReal ContDiff Matrix.Norms.L2Operator

namespace AbelianGauge

open SimpleGraph EuclideanSpace Polymer CubicalCochain

/-- **The fine block operator along one probe at the photon base is invertible** (QED3.tex
31a47c5 eq:interacting-enlarged-inverse l.17686–17699 at the real base `H_k^ph(A + c) + A_χ` of
eq:terminal-common-gauge l.14871–14875, one mark, the antiperiodic seam `α_χ = π/q`): the
single-mark form of `exists_terminalInput_expWeight_sum_mark_chamberPhotonField` (WEAKER than the
print as that statement: `𝒮`, `M₀`, `c_δ` existential, the kernel clause a hypothesis, the fourth
stop condition with `≤`, the carrier's window) in the field order `𝒜 + t ĉ + A_χ` of the
one-cell statement, with the photon argument `A + c` written pointwise. For every probe `ĉ` with
`L^k |ĉ| ≤ C_β/e`, every real `A` with `|curl A| ≤ P` and every constant `c`, the fine block
operator at `H_k^ph(A + c) + t ĉ + A_χ` is invertible for `|t| < e_*^{3ε}/(√h C_β)`. -/
theorem exists_det_ne_zero_chamberPhotonField_probe {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) :
    ∃ 𝒮 : ℝ, 1 ≤ 𝒮 ∧ ∃ M₀ : ℝ, ∃ cδ : ℝ, 0 < cδ ∧
      ∀ {CP γP : ℝ}, 0 ≤ CP → 0 < γP →
      (∀ (n N : ℕ) [NeZero n] [NeZero N], Odd n →
        ∀ (z' : Fin 3 → ZMod N) (ν : Fin 3) (y : Fin 3 → ZMod (n * N)) (μ : Fin 3),
          |(lineLandauMinimizer n N 1 (Pi.single ⟨z', ν⟩ 1) :
              LatticeLink (Fin 3 → ZMod (n * N)) (Fin 3) → ℝ) ⟨y, μ⟩| ≤
            CP * (n : ℝ)⁻¹ *
              Real.exp (-(γP * ‖fun σ ↦ (torusBlockIndex n N y σ - z' σ).valMinAbs‖))) →
      ∀ (CF γF : ℝ) (L : ℕ) [NeZero L], Odd L → 1 < L → ∀ k : ℕ, 1 ≤ k →
      ∀ (N : ℕ) [NeZero N] [NeZero (L ^ k * N)], ∀ μ μm : ℝ, 0 < μm → μm ≤ μ → μ ≤ 1 →
      ∀ (sc K' : ℕ) [NeZero K'], sc * K' = L ^ k * N → L ^ k ∣ sc → Odd (sc / L ^ k) →
      3 * sc + L ^ k ≤ L ^ k * N → 4 * L ^ k < sc → M₀ * ((L ^ k : ℕ) : ℝ) ≤ sc →
      ∀ (q P : ℝ) (ĉ : LatticeLink (Fin 3 → ZMod (L ^ k * N)) (Fin 3) → ℝ) (e h Cβ ε : ℝ),
      0 < q → q ≤ 1 → 0 < h → 0 < Cβ → q ≤ e * √h → 0 ≤ ε →
      (∀ l, ((L ^ k : ℕ) : ℝ) * |ĉ l| ≤ Cβ / e) →
      2 * ((1 - (L : ℝ)⁻¹)⁻¹ + 4 / μm) * (1328 * 𝒮 ^ 2) * q ^ (2 * ε) ≤ 1 / 2 →
      0 ≤ P → 4 * terminalCalibConst CP γP CF γF * (N : ℝ) ^ 2 * P ≤ q ^ (-ε) →
      q ^ (1 - ε) ≤ 2 * cδ →
      ∀ (f : Fin 3 → ℝ), ∀ A ∈ terminalSmall (Fin 3) N P,
      ∀ t ∈ Metric.ball (0 : ℂ) (q ^ (3 * ε) / (√h * Cβ)),
      (blockedOperatorC (n := 2) (ZMod.torusCast (L ^ k * N)) chamberGamma
        ![6, 6 * √2, 6 * √2, 6] ρ (fun x ↦ torusBlockIndex (L ^ k) N (siteCast rfl x))
        ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μ
        (linkPhaseC q (chamberPhotonField L k N rfl (fun l ↦ A l + f l.dir) +
          (fun l ↦ t * (ĉ l : ℂ)) + chamberSeamField (L ^ k * N) fun _ ↦ Real.pi / q))
        (chamberSitePhase L k q (chamberPhotonField L k N rfl (fun l ↦ A l + f l.dir) +
          (fun l ↦ t * (ĉ l : ℂ)) + chamberSeamField (L ^ k * N) fun _ ↦ Real.pi / q))).det ≠
        0 := by
  obtain ⟨aF, -, -, 𝒮, h𝒮, M₀, cδ, hcδ, H⟩ :=
    exists_terminalInput_expWeight_sum_mark_chamberPhotonField hρ hρ1
  refine ⟨𝒮, h𝒮, M₀, cδ, hcδ, fun {CP γP} hCP hγP hker CF γF L _ hLo hL1 k hk N _ _ μ μm hμm0
    hμm hμ1 sc K' _ hNK hdvd hodd hN3 h4 hM q P ĉ e h Cβ ε hq hq1 hh hCβ hqe hε hĉ hcond hP hs₄
    hecδ f A hA t ht ↦ ?_⟩
  have hĉS : ∀ (t' : Unit → ℂ) l, ((L ^ k : ℕ) : ℝ) *
      ‖(∑ u, t' u • (fun l ↦ (((fun _ : Unit ↦ ĉ) u l : ℝ) : ℂ))) l‖ ≤ ‖t'‖ * (Cβ / e) := by
    intro t' l
    rw [Fintype.sum_unique, Pi.smul_apply, smul_eq_mul, norm_mul, Complex.norm_real,
      Real.norm_eq_abs]
    calc ((L ^ k : ℕ) : ℝ) * (‖t' default‖ * |ĉ l|) =
        ‖t' default‖ * (((L ^ k : ℕ) : ℝ) * |ĉ l|) := by ring
      _ ≤ ‖t'‖ * (Cβ / e) :=
          mul_le_mul (norm_le_pi_norm t' default) (hĉ l) (by positivity) (norm_nonneg _)
  have hU := (H hCP hγP hker CF γF L hLo hL1 k hk N μ μm hμm0 hμm hμ1 sc K' hNK hdvd hodd hN3 h4
    hM q P Unit (fun _ ↦ ĉ) e q h Cβ ε hq hq1 hh hCβ hqe hε (le_of_eq (abs_of_pos hq)) hĉS hcond hP
    hs₄ hecδ f (fun _ ↦ Real.pi / q) A hA (fun _ ↦ t) (Set.mem_univ_pi.2 fun _ ↦ ht)).1
  have hA' : (fun l ↦ A l + f l.dir) = A + fun l ↦ f l.dir := rfl
  rw [hA']
  have hfield : (∑ _u : Unit, t • (fun l ↦ (ĉ l : ℂ))) +
      (chamberPhotonField L k N rfl (A + fun l ↦ f l.dir) +
        chamberSeamField (L ^ k * N) fun _ ↦ Real.pi / q) =
      chamberPhotonField L k N rfl (A + fun l ↦ f l.dir) + (fun l ↦ t * (ĉ l : ℂ)) +
        chamberSeamField (L ^ k * N) fun _ ↦ Real.pi / q := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_unit, one_smul]
    funext l
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  rw [← hfield]
  exact hU.ne_zero

/-- **The terminal input at the two shifted seams of a twist** (QED3.tex 31a47c5
eq:interacting-terminal-input l.17383–17413 at the characters `±(θ + π)/q`, from
`exists_blockMajorantNorm_inv_blockedOperatorC_chamberSeamField_le`): the two weight-one bounds
that `exists_sum_norm_evalMatrix_chamberPairQuotient_photon_segment_le` takes, at the torus
`(ℤ/L^k L M K'')³`. WEAKER than the print as that statement. -/
theorem exists_blockMajorantNorm_inv_seamTwist_pm_le {ρ : ℝ} (hρ : 0 < ρ) (L : ℕ) [NeZero L]
    (hL : Odd L) (hL1 : 1 < L) :
    ∃ 𝒮s : ℝ, 1 ≤ 𝒮s ∧ ∃ M₀s : ℝ,
      ∀ k : ℕ, 1 ≤ k → ∀ (M K'' : ℕ) [NeZero M] [NeZero K''] {T : ℕ} [NeZero T],
      ∀ hT : T = L ^ k * (L * (M * K'')), L ∣ M → Odd (M / L) → 4 * L < M →
      M₀s ≤ M → 2 ≤ K'' → ∀ μ : ℝ, 0 < μ → μ ≤ 1 → ∀ (q : ℝ) (θ : Fin 3 → ℝ),
      (blockMajorantNorm (fun _ _ ↦ (1 : ℝ≥0))
        (fun a : ((Fin 3 → ZMod T) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2) ↦
          torusBlockIndex (L ^ k) (L * (M * K'')) (siteCast hT a.1.1))
        (fun a : ((Fin 3 → ZMod T) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2) ↦
          torusBlockIndex (L ^ k) (L * (M * K'')) (siteCast hT a.1.1))
        (blockedOperatorC (n := 2) (ZMod.torusCast T) chamberGamma
          ![6, 6 * √2, 6 * √2, 6] ρ (fun x ↦ torusBlockIndex (L ^ k) (L * (M * K'')) (siteCast hT
              x))
          ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μ
          (linkPhaseC q (chamberSeamField T
            fun I ↦ (θ (Set.powersetCard.ofSingleton.symm I) + Real.pi) / q))
          (chamberSitePhase L k q (chamberSeamField T
            fun I ↦ (θ (Set.powersetCard.ofSingleton.symm I) + Real.pi) / q)))⁻¹ : ℝ) ≤ 𝒮s ∧
      (blockMajorantNorm (fun _ _ ↦ (1 : ℝ≥0))
        (fun a : ((Fin 3 → ZMod T) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2) ↦
          torusBlockIndex (L ^ k) (L * (M * K'')) (siteCast hT a.1.1))
        (fun a : ((Fin 3 → ZMod T) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2) ↦
          torusBlockIndex (L ^ k) (L * (M * K'')) (siteCast hT a.1.1))
        (blockedOperatorC (n := 2) (ZMod.torusCast T) chamberGamma
          ![6, 6 * √2, 6 * √2, 6] ρ (fun x ↦ torusBlockIndex (L ^ k) (L * (M * K'')) (siteCast hT
              x))
          ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μ
          (linkPhaseC q (chamberSeamField T
            (-fun I ↦ (θ (Set.powersetCard.ofSingleton.symm I) + Real.pi) / q)))
          (chamberSitePhase L k q (chamberSeamField T
            (-fun I ↦ (θ (Set.powersetCard.ofSingleton.symm I) + Real.pi) / q))))⁻¹ : ℝ) ≤ 𝒮s := by
  obtain ⟨ϑs, -, 𝒮s, h𝒮s, M₀s, HS⟩ :=
    exists_blockMajorantNorm_inv_blockedOperatorC_chamberSeamField_le hρ L hL hL1
  refine ⟨𝒮s, h𝒮s, M₀s, ?_⟩
  intro k hk M K'' _ _ T _ hT hLM hoddM h4L hM₀ hK2 μ hμ0 hμ1 q θ
  subst hT
  exact ⟨(HS k hk M K'' hLM hoddM h4L hM₀ hK2 μ hμ0 hμ1 q
      (fun I ↦ (θ (Set.powersetCard.ofSingleton.symm I) + Real.pi) / q)).2.2,
     (HS k hk M K'' hLM hoddM h4L hM₀ hK2 μ hμ0 hμ1 q
      (-fun I ↦ (θ (Set.powersetCard.ofSingleton.symm I) + Real.pi) / q)).2.2⟩

/-- **The carrier's window at the sides of the field rows** (the window hypotheses of
`exists_sum_norm_evalMatrix_chamberPairQuotient_photon_segment_le` at `sc = L^k M`, `K' = L K''`,
`N = L (M K'')`): for `L > 1`, odd `M` with `4L < M` and `K'' ≥ 2`. -/
theorem rowsWindow_of_lt {L k M K'' : ℕ} (hL : 1 < L) (hoddM : Odd M) (h4L : 4 * L < M)
    (hK2 : 2 ≤ K'') :
    L ^ k * M * (L * K'') = L ^ k * (L * (M * K'')) ∧ L ^ k ∣ L ^ k * M ∧
      Odd (L ^ k * M / L ^ k) ∧ 3 * (L ^ k * M) + L ^ k ≤ L ^ k * (L * (M * K'')) ∧
      4 * L ^ k < L ^ k * M := by
  have hLpos : 0 < L := by omega
  have hM4 : 4 < M := by omega
  refine ⟨by ring, Dvd.intro _ rfl, ?_, ?_, ?_⟩
  · rw [Nat.mul_div_cancel_left _ (pow_pos hLpos _)]
    exact hoddM
  · have h1 : 3 * M + 1 ≤ L * (M * K'') := by
      have h2 : 2 * M ≤ M * K'' := by
        rw [mul_comm 2]
        exact Nat.mul_le_mul_left _ hK2
      have h5 : 2 * (M * K'') ≤ L * (M * K'') := Nat.mul_le_mul_right _ (by omega)
      omega
    calc 3 * (L ^ k * M) + L ^ k = L ^ k * (3 * M + 1) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ h1
  · exact (mul_comm 4 _).trans_lt ((Nat.mul_lt_mul_left (pow_pos hLpos k)).2 hM4)

/-- **The row constant dominates the transported seam bound**: `2 (2 𝒮) e^{3x/2} ≤
max(𝒮_H, 4 𝒮 e^{3/8})` for `x ≤ 1/4` and `𝒮 ≥ 0` (the constant `C ≥ 2𝒮 e^{3𝔦/2}` of
`exists_sum_norm_evalMatrix_chamberPairQuotient_photon_segment_le` at `𝔦 ≤ 1/4`). -/
theorem two_mul_two_mul_exp_le_max {S H x : ℝ} (hS : 0 ≤ S) (hx : x ≤ 1 / 4) :
    2 * (2 * S) * Real.exp (3 * x / 2) ≤ max H (4 * S * Real.exp (3 / 8)) := by
  refine le_trans ?_ (le_max_right _ _)
  have he : Real.exp (3 * x / 2) ≤ Real.exp (3 / 8) := Real.exp_le_exp.2 (by linarith)
  calc 2 * (2 * S) * Real.exp (3 * x / 2) ≤ 2 * (2 * S) * Real.exp (3 / 8) := by gcongr
    _ = 4 * S * Real.exp (3 / 8) := by ring

/-- **The field rows at a small photon field along one probe** (QED3.tex 31a47c5
eq:interacting-global-field-rows l.17424–17431 at the point `B = H_k^ph A + t ĉ + A_χ` of the
domain `𝒲`, l.17416–17423, with the real part `W = H_k^ph A - c_θ` small, `|q W| ≤ L^{-k} ε_B`, as
at the base-point gauge, l.14864–14877): the premises `hH`, `hHb` of the one-cell statement at
`C_r = 4 C_R`, from `exists_sum_norm_evalMatrix_chamberPairQuotient_photon_segment_le` at the
gradient form with `g = 0`, the seam inputs of
`exists_blockMajorantNorm_inv_blockedOperatorC_chamberSeamField_le` at the two characters
`±(θ + π)/q` and the charges of `norm_charges_chamberPhotonField_sub_ofReal_le`. WEAKER than the
print as those statements (`C_R`, `𝒮_s`, `M₀`, `c_δ` existential after `L`; the carrier's window
at `sc = L^k M`, `K' = L K''`, `N = L (M K'')`). -/
theorem exists_rows_chamberPhotonField_probe_of_small {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) {α : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α < 1) (L : ℕ) [NeZero L] (hL : Odd L) (hL1 : 1 < L) :
    ∃ CR : ℝ, 1 ≤ CR ∧ ∃ 𝒮s : ℝ, 1 ≤ 𝒮s ∧ ∃ M₀ cδ : ℝ, 0 < cδ ∧
      ∀ k : ℕ, 1 ≤ k → ∀ (M K'' : ℕ) [NeZero M] [NeZero K''] {T : ℕ} [NeZero T],
      ∀ hT : T = L ^ k * (L * (M * K'')), L ∣ M → Odd (M / L) → Odd M →
      4 * L < M → M₀ ≤ (M : ℝ) → 2 ≤ K'' → ∀ μ : ℝ, 0 < μ → μ ≤ 1 → ∀ q : ℝ, 0 < q →
      ∀ (θ : Fin 3 → ℝ) (A : LatticeLink (Fin 3 → ZMod (L * (M * K''))) (Fin 3) → ℝ) (εB : ℝ),
      0 ≤ εB →
      (∀ l, |q * ((chamberPhotonField L k (L * (M * K'')) hT A l).re -
        θ l.dir / (q * (T : ℝ)))| ≤ ((L ^ k : ℕ) : ℝ)⁻¹ * εB) →
      (∀ x, ‖bondChargeC (ZMod.torusCast T) (fun l ↦ Complex.I * q *
        (chamberPhotonField L k (L * (M * K'')) hT A -
          fun l' : LatticeLink (Fin 3 → ZMod T) (Fin 3) ↦
            ((θ l'.dir / (q * (T : ℝ)) : ℝ) : ℂ))
          (LatticeLink.equivCubicalCell.symm l)) x (Fin.last 3)‖ ≤
        ((L ^ k : ℕ) : ℝ)⁻¹ * εB) →
      εB ≤ cδ → 146 * εB * (2 * 𝒮s) ≤ 1 / 2 →
      ∀ (ĉ : LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℝ) (τ Mc : ℝ),
      0 ≤ τ → (∀ l, |ĉ l| ≤ Mc) → (L : ℝ) ^ k * q * (τ * Mc) ≤ cδ →
      (L : ℝ) ^ k * q * (τ * Mc) ≤ 1 / 4 → 146 * ((L : ℝ) ^ k * q * (τ * Mc)) * 𝒮s ≤ 1 / 2 →
      3 * (M : ℝ) * ((L : ℝ) ^ k * q * (τ * Mc)) ≤ 1 →
      ∀ t ∈ Metric.ball (0 : ℂ) τ,
      (∀ j, ∑ i, ‖evalMatrix (meanFieldC (n := 2) (ZMod.torusCast T)
        chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
        (fun x ↦ torusBlockIndex (L ^ k) (L * (M * K'')) (siteCast hT x))
        ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μ
        (linkPhaseC q (chamberPhotonField L k (L * (M * K'')) hT A + (fun l ↦ t * (ĉ l : ℂ)) +
          chamberSeamField T fun _ ↦ Real.pi / q))
        (chamberSitePhase L k q (chamberPhotonField L k (L * (M * K'')) hT A +
          (fun l ↦ t * (ĉ l : ℂ)) + chamberSeamField T fun _ ↦
            Real.pi / q)))
        (chamberPairQuotient L k (L ^ k * M) q α (chamberPhotonField L k (L * (M * K'')) hT A +
          (fun l ↦ t * (ĉ l : ℂ)) + chamberSeamField T fun _ ↦
            Real.pi / q)) i j‖ ≤ 4 * CR) ∧
      (∀ j, ∑ i, ‖evalMatrix (barMeanFieldC (n := 2) (ZMod.torusCast T)
        chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
        (fun x ↦ torusBlockIndex (L ^ k) (L * (M * K'')) (siteCast hT x))
        ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μ
        (linkPhaseC q (chamberPhotonField L k (L * (M * K'')) hT A + (fun l ↦ t * (ĉ l : ℂ)) +
          chamberSeamField T fun _ ↦ Real.pi / q))
        (chamberSitePhase L k q (chamberPhotonField L k (L * (M * K'')) hT A +
          (fun l ↦ t * (ĉ l : ℂ)) + chamberSeamField T fun _ ↦
            Real.pi / q)))
        (chamberPairQuotient L k (L ^ k * M) q α (-(chamberPhotonField L k (L * (M * K'')) hT A +
          (fun l ↦ t * (ĉ l : ℂ)) + chamberSeamField T fun _ ↦
            Real.pi / q))) i j‖ ≤ 4 * CR) := by
  obtain ⟨𝒮H, h𝒮H, M₀H, cδH, hcδH, HR⟩ :=
    exists_sum_norm_evalMatrix_chamberPairQuotient_photon_segment_le hρ hρ1 hα0 hα1
  obtain ⟨𝒮s, h𝒮s, M₀s, HS⟩ := exists_blockMajorantNorm_inv_seamTwist_pm_le hρ L hL hL1
  refine ⟨max 𝒮H (4 * 𝒮s * Real.exp (3 / 8)), h𝒮H.trans (le_max_left _ _), 𝒮s, h𝒮s,
    max M₀H M₀s, cδH, hcδH, ?_⟩
  intro k hk M K'' _ _ T _ hT hLM hoddM' hoddM h4L hM₀ hK2 μ hμ0 hμ1 q hq θ A εB hεB0 hqW hcε hεBc
    hsmallB ĉ τ Mc hτ hĉM hqM h𝔦 hsm₀ h3m t ht
  obtain ⟨hNK, hdvd, hodd, hN3, h4⟩ := rowsWindow_of_lt (k := k) hL1 hoddM h4L hK2
  have hLk : (0 : ℝ) < ((L ^ k : ℕ) : ℝ) := by positivity
  have hMsc : M₀H * ((L ^ k : ℕ) : ℝ) ≤ ((L ^ k * M : ℕ) : ℝ) := by
    calc M₀H * ((L ^ k : ℕ) : ℝ) ≤ (M : ℝ) * ((L ^ k : ℕ) : ℝ) :=
          mul_le_mul_of_nonneg_right ((le_max_left _ _).trans hM₀) hLk.le
      _ = _ := by push_cast; ring
  have hS := HS k hk M K'' hT hLM hoddM' h4L ((le_max_right _ _).trans hM₀) hK2 μ hμ0 hμ1 q θ
  have hδℓ : ((L ^ k : ℕ) : ℝ)⁻¹ * εB * ((L ^ k : ℕ) : ℝ) ≤ cδH := by
    rw [mul_comm, ← mul_assoc, mul_inv_cancel₀ hLk.ne', one_mul]
    exact hεBc
  have hCM : ∀ l, ‖(fun l ↦ t * (ĉ l : ℂ)) l‖ ≤ τ * Mc := fun l ↦ by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul (mem_ball_zero_iff.1 ht).le (hĉM l) (abs_nonneg _) hτ
  have hq' : |q| = q := abs_of_pos hq
  have hCr := two_mul_two_mul_exp_le_max (H := 𝒮H) (zero_le_one.trans h𝒮s)
    (show (L : ℝ) ^ k * |q| * (τ * Mc) ≤ 1 / 4 by rw [hq']; exact h𝔦)
  have hWdef : ∀ l, (((chamberPhotonField L k (L * (M * K'')) hT A l).re -
      θ l.dir / (q * (T : ℝ)) : ℝ) : ℂ) =
      chamberPhotonField L k (L * (M * K'')) hT A l -
        ((θ l.dir / (q * (T : ℝ)) : ℝ) : ℂ) := fun l ↦ by
    have him : (chamberPhotonField L k (L * (M * K'')) hT A l).im = 0 := by
      simp only [chamberPhotonField, Complex.ofReal_im]
    apply Complex.ext
    · simp only [Complex.ofReal_re, Complex.sub_re]
    · simp only [Complex.ofReal_im, Complex.sub_im, him, sub_zero]
  have hW : ∀ (j : Fin 3 → ZMod (L * K'')) (y : Fin 3 → ZMod T)
      (ν : Fin 3), y ∈ cubeSites (L ^ k * M) (L * K'') (cubeNeighbours j) →
      |q * ((chamberPhotonField L k (L * (M * K'')) hT A ⟨y, ν⟩).re -
        θ (⟨y, ν⟩ : LatticeLink (Fin 3 → ZMod T) (Fin 3)).dir /
          (q * (T : ℝ))) -
        ((fun (_ : Fin 3 → ZMod (L * K'')) (_ : Fin 3 → ZMod T) ↦
          (0 : ℝ)) j (y + Pi.single ν 1) -
        (fun (_ : Fin 3 → ZMod (L * K'')) (_ : Fin 3 → ZMod T) ↦
          (0 : ℝ)) j y)| ≤ ((L ^ k : ℕ) : ℝ)⁻¹ * εB := fun _ y ν _ ↦ by
    rw [sub_self, sub_zero]
    exact hqW ⟨y, ν⟩
  have hqM' : |q| * (τ * Mc) * ((L ^ k : ℕ) : ℝ) ≤ cδH := by
    have e1 : |q| * (τ * Mc) * ((L ^ k : ℕ) : ℝ) = (L : ℝ) ^ k * q * (τ * Mc) := by
      rw [hq']
      push_cast
      ring
    rw [e1]
    exact hqM
  have h𝔦' : (L : ℝ) ^ k * |q| * (τ * Mc) ≤ 1 / 4 := by rw [hq']; exact h𝔦
  have hsm₀' : 146 * ((L : ℝ) ^ k * |q| * (τ * Mc)) * 𝒮s ≤ 1 / 2 := by rw [hq']; exact hsm₀
  have htr : |q| * (3 * ((L ^ k * M : ℕ) : ℝ) * (τ * Mc)) ≤ 1 := by
    have e1 : |q| * (3 * ((L ^ k * M : ℕ) : ℝ) * (τ * Mc)) =
        3 * (M : ℝ) * ((L : ℝ) ^ k * q * (τ * Mc)) := by
      rw [hq']
      push_cast
      ring
    rw [e1]
    exact h3m
  have hCim : ∀ l, |((fun l ↦ t * (ĉ l : ℂ)) l).im| ≤ τ * Mc := fun l ↦
    (Complex.abs_im_le_norm _).trans (hCM l)
  have hδ0 : 0 ≤ ((L ^ k : ℕ) : ℝ)⁻¹ * εB := by positivity
  exact HR L hL hL1 k hk (L * (M * K'')) hT μ hμ0 hμ1 q hq.ne' θ
    (L ^ k * M) (L * K'') hNK hdvd hodd hN3 h4 hMsc A _ hWdef (fun _ _ ↦ 0)
    (((L ^ k : ℕ) : ℝ)⁻¹ * εB) hδ0 hδℓ hW (fun l ↦ t * (ĉ l : ℂ)) (τ * Mc) hCM hqM' εB hcε 𝒮s
    (zero_le_one.trans h𝒮s) hS.1 hS.2 h𝔦' hsm₀' (2 * 𝒮s) le_rfl hsmallB (τ * Mc) hCim h𝔦' htr
    (max 𝒮H (4 * 𝒮s * Real.exp (3 / 8))) (le_max_left _ _) hCr

/-- **One smallness at a maximum gives it at both constants**: `146 x max(S, S') ≤ 1/2` and
`0 ≤ ε_B ≤ x` give `146 ε_B S ≤ 1/2` and `146 ε_B S' ≤ 1/2` for `S, S' ≥ 0` (the smallness
`146 ε_B 𝒮 ≤ 1/2` of the one-cell statement and `146 ε_B (2 𝒮_s) ≤ 1/2` of the field rows from
`146 (e_*^{1-ε}/2) max(𝒮, 2 𝒮_s) ≤ 1/2`). -/
theorem mul_le_half_of_mul_max_le {εB x S S' : ℝ} (hεB : 0 ≤ εB) (hS : 0 ≤ S) (hS' : 0 ≤ S')
    (hx : εB ≤ x) (h : 146 * x * max S S' ≤ 1 / 2) :
    146 * εB * S ≤ 1 / 2 ∧ 146 * εB * S' ≤ 1 / 2 := by
  have h1 : 146 * εB ≤ 146 * x := by linarith
  have h0 : 0 ≤ 146 * εB := by linarith
  exact ⟨le_trans (mul_le_mul h1 (le_max_left _ _) hS (h0.trans h1)) h,
    le_trans (mul_le_mul h1 (le_max_right _ _) hS' (h0.trans h1)) h⟩

/-- **The base-point gauge of a mean-zero field of small curvature, twisted by a constant**
(QED3.tex 31a47c5 l.14864–14877, eq:terminal-common-gauge l.14871–14875): for a real `A` of mean
zero with `|curl A| ≤ p_t` on `(ℤ/N)³`, its base-point gauge `A^g = A - ∇λ₀` and every twist
`c_θ = θ/(q N)`: the curvature of `A^g + c_θ` is at most `p_t`, `A^g` lies in the small-field
set, and the photon field of `A^g + c_θ` minus the constant `θ/(q L^k N)` is small,
`|q (Re H_k^ph(A^g + c_θ) - θ/(q L^k N))| ≤ L^{-k} ε_B` with `ε_B = 2 |q| C₀ N² p_t`, under the
fourth stop condition `4 C₀ N² p_t ≤ q^{-ε}` (`photonBound_terminalCalibConst`; the constant
`c_θ` passes through the photon minimizer, `chamberPhotonField_add_dirConst`). -/
theorem photonBound_basePoint_add_dirConst {CP γP : ℝ} (hCP : 0 ≤ CP) (hγP : 0 < γP)
    (hP : ∀ (n N : ℕ) [NeZero n] [NeZero N], Odd n →
      ∀ (z' : Fin 3 → ZMod N) (ν : Fin 3) (y : Fin 3 → ZMod (n * N)) (μ : Fin 3),
        |(lineLandauMinimizer n N 1 (Pi.single ⟨z', ν⟩ 1) :
            LatticeLink (Fin 3 → ZMod (n * N)) (Fin 3) → ℝ) ⟨y, μ⟩| ≤
          CP * (n : ℝ)⁻¹ *
            Real.exp (-(γP * ‖fun σ ↦ (torusBlockIndex n N y σ - z' σ).valMinAbs‖)))
    {L : ℕ} [NeZero L] (hL : Odd L) (k N : ℕ) [NeZero N] {T : ℕ} [NeZero T]
    (hT : T = L ^ k * N) {q ε pt : ℝ} (hq : 0 < q) (hpt : 0 ≤ pt)
    (hs₄ : 4 * terminalCalibConst CP γP 1 1 * (N : ℝ) ^ 2 * pt ≤ q ^ (-ε)) (θ : Fin 3 → ℝ)
    {A : LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ} (hA : A ∈ terminalSmall (Fin 3) N pt)
    (hmean : dirMean A = 0) :
    A - gradient (Pi.single · 1) (basePointPotential A 0) ∈ terminalSmall (Fin 3) N pt ∧
      (∀ Q, |Abelian.curl (Pi.single · 1) (fun l ↦
        (A - gradient (Pi.single · 1) (basePointPotential A 0)) l + θ l.dir / (q * (N : ℝ))) Q| ≤
          pt) ∧
      ∀ l, |q * ((chamberPhotonField L k N hT (fun l ↦
        (A - gradient (Pi.single · 1) (basePointPotential A 0)) l + θ l.dir / (q * (N : ℝ))) l).re -
          θ l.dir / (q * (T : ℝ)))| ≤
        ((L ^ k : ℕ) : ℝ)⁻¹ * (2 * |q| * terminalCalibConst CP γP 1 1 * (N : ℝ) ^ 2 * pt) := by
  obtain ⟨hAg, -, -⟩ := sub_gradient_basePointPotential_mem_terminalSmall hpt hA hmean
  have e1 : (fun l : LatticeLink (Fin 3 → ZMod N) (Fin 3) ↦
      (A - gradient (Pi.single · 1) (basePointPotential A 0)) l + θ l.dir / (q * (N : ℝ))) =
      (A - gradient (Pi.single · 1) (basePointPotential A 0)) +
        fun l ↦ (fun ν ↦ θ ν / (q * (N : ℝ))) l.dir := rfl
  have hph := (photonBound_terminalCalibConst hCP hγP hP 1 1 hL k N hT q pt q ε pt hpt hq
    (by rw [abs_of_pos hq]) hs₄).1 A hA hmean
  refine ⟨hAg, fun Q ↦ ?_, fun l ↦ ?_⟩
  · rw [e1, map_add, curl_dirConst _ (fun ν ↦ θ ν / (q * (N : ℝ))), add_zero]
    exact hAg Q
  · have e2 := congrFun (chamberPhotonField_add_dirConst L k N hT
      (A - gradient (Pi.single · 1) (basePointPotential A 0)) (fun ν ↦ θ ν / (q * (N : ℝ)))) l
    have hre : (chamberPhotonField L k N hT
        (A - gradient (Pi.single · 1) (basePointPotential A 0)) l).re =
        linkTransport ((towerSize_eq k).trans hT.symm) (lineLandauMinimizer L N k
          (A - gradient (Pi.single · 1) (basePointPotential A 0))) l := by
      simp only [chamberPhotonField, Complex.ofReal_re]
    have hTr : (T : ℝ) = (L : ℝ) ^ k * N := by
      rw [hT]
      push_cast
      ring
    have hq0 : q ≠ 0 := hq.ne'
    have hL0 : (L : ℝ) ^ k ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 (NeZero.ne L))
    have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne N)
    have hval : (chamberPhotonField L k N hT (fun l ↦
        (A - gradient (Pi.single · 1) (basePointPotential A 0)) l + θ l.dir / (q * (N : ℝ))) l).re -
          θ l.dir / (q * (T : ℝ)) =
        linkTransport ((towerSize_eq k).trans hT.symm) (lineLandauMinimizer L N k
          (A - gradient (Pi.single · 1) (basePointPotential A 0))) l := by
      rw [e1, e2, Pi.add_apply, Complex.add_re, hre, Complex.ofReal_re, hTr]
      field_simp
      ring
    rw [hval]
    exact hph l

/-- **The probe ratio of the stop density at a twisted field is that at its base-point gauge**
(QED3.tex 31a47c5 l.18130–18134: thm:term-density permits replacing `A` by `A^g`; division at
`C = 𝒞(t)` and `C = 0` gives the ratio independently of the gauge representative): for a member
`𝓔` of `K_k^{x,ℂ}`, the ratio `Y(A + c; s ĉ_c) / Y(A + c; 0)` of the terminal densities at the
one-mark probe `∑_u (s δ_c)_u ĉ_u` equals the ratio at `(A - ∇λ) + c` along the line `s ĉ_c`, for
every real potential `λ` and constant `c`
(`chamberTerminalDensity_sub_gradient_of_mem_chamberActivitySpace`). -/
theorem chamberTerminalDensity_probeRatio_sub_gradient {ρ μk : ℝ} {L : ℕ} [NeZero L] {k N : ℕ}
    [NeZero N] {M K : ℕ} [NeZero M] [NeZero K]
    [LinearOrder ((Fin 3 → ZMod (L * N)) × (Fin 2 ⊕ Fin 2))]
    [LinearOrder (ActivityLeg (L ^ k * (L * N)) (L ^ k * M) (Fin 2 ⊕ Fin 2))]
    {cube : ChamberSite (L ^ k * (L * N)) → Fin 3 → ZMod K} {e ε α κ R₀ : ℝ}
    {𝓔 : Finset (Fin 3 → ZMod K) →
      connectionDomain (ι := Fin 3) (L ^ k) (L * N) M R₀ α (connectionThreshold e ε 1)
        (connectionThreshold e ε 2) (connectionThreshold e ε 3) (e ^ (-1 + 2 * ε))
        (e ^ (-1 + 3 * ε)) →
      ExteriorAlgebra ℂ (ActivityLeg (L ^ k * (L * N)) (L ^ k * M) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 → ℂ)}
    (hE : 𝓔 ∈ chamberActivitySpace (L ^ k) (L * N) M K e ε α κ R₀) {αd : ℝ}
    {αχ : Set.powersetCard (Fin 3) 1 → ℝ} {εv m : ℂ} {Pol : Finset (Finset (Fin 3 → ZMod K))}
    {𝔓 : Finset (Fin 3 → ZMod K) → (LatticeLink (Fin 3 → ZMod (L ^ k * (L * N))) (Fin 3) → ℂ) →
      ℂ}
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ĉ : ι → LatticeLink (Fin 3 → ZMod (L ^ k * (L * N))) (Fin 3) → ℝ) (c : ι) (s : ℂ)
    (A : LatticeLink (Fin 3 → ZMod (L * N)) (Fin 3) → ℝ) (lam : (Fin 3 → ZMod (L * N)) → ℝ)
    (f : Fin 3 → ℝ) :
    chamberTerminalDensity ρ μk L k (L * N) (L ^ k * M) rfl cube e αd αχ εv m Pol 𝔓
        (extendFamily _ 𝓔) (extendFamily_mem_even_of_mem_chamberActivitySpace hE)
        (A + fun l ↦ f l.dir) (fun l ↦ ∑ u, (Pi.single c s : ι → ℂ) u * (ĉ u l : ℂ)) /
      chamberTerminalDensity ρ μk L k (L * N) (L ^ k * M) rfl cube e αd αχ εv m Pol 𝔓
        (extendFamily _ 𝓔) (extendFamily_mem_even_of_mem_chamberActivitySpace hE)
        (A + fun l ↦ f l.dir) (fun l ↦ ∑ u, (0 : ι → ℂ) u * (ĉ u l : ℂ)) =
    chamberTerminalDensity ρ μk L k (L * N) (L ^ k * M) rfl cube e αd αχ εv m Pol 𝔓
        (extendFamily _ 𝓔) (extendFamily_mem_even_of_mem_chamberActivitySpace hE)
        (fun l ↦ (A - gradient (Pi.single · 1) lam) l + f l.dir) (fun l ↦ s * (ĉ c l : ℂ)) /
      chamberTerminalDensity ρ μk L k (L * N) (L ^ k * M) rfl cube e αd αχ εv m Pol 𝔓
        (extendFamily _ 𝓔) (extendFamily_mem_even_of_mem_chamberActivitySpace hE)
        (fun l ↦ (A - gradient (Pi.single · 1) lam) l + f l.dir) (fun l ↦ 0 * (ĉ c l : ℂ)) := by
  have hP : (fun l : LatticeLink (Fin 3 → ZMod (L * N)) (Fin 3) ↦
      (A - gradient (Pi.single · 1) lam) l + f l.dir) =
      (A + fun l ↦ f l.dir) - gradient (Pi.single · 1) lam := by
    funext l
    simp only [Pi.add_apply, Pi.sub_apply]
    ring
  have hs : (fun l ↦ ∑ u, (Pi.single c s : ι → ℂ) u * (ĉ u l : ℂ)) =
      fun l ↦ s * (ĉ c l : ℂ) := by
    funext l
    rw [Finset.sum_eq_single c (fun u _ hu ↦ by rw [Pi.single_eq_of_ne hu, zero_mul])
      (fun h ↦ absurd (Finset.mem_univ c) h), Pi.single_eq_same]
  have h0 : (fun l ↦ ∑ u, (0 : ι → ℂ) u * (ĉ u l : ℂ)) = fun l ↦ 0 * (ĉ c l : ℂ) := by
    funext l
    simp
  rw [hP, hs, h0, chamberTerminalDensity_sub_gradient_of_mem_chamberActivitySpace hE,
    chamberTerminalDensity_sub_gradient_of_mem_chamberActivitySpace hE]

/-- **The rows constant dominates the one-cell constant**: `4 𝒮 ≤ C` gives `226 𝒮² ≤ (4 C)²` for
`𝒮 ≥ 0` (the comparison `226 𝒮² ≤ C_r²` of the one-cell statement at `C_r = 4 C_R`). -/
theorem mul_sq_le_sq_four_mul_of_four_mul_le {S C : ℝ} (hS : 0 ≤ S) (hC : 4 * S ≤ C) :
    226 * S ^ 2 ≤ (4 * C) ^ 2 := by
  nlinarith

/-- **The charge conditions of the one-cell logarithm at the photon base hold eventually** (the
REGIME-DEPENDENT hypotheses of `exists_oneCellLog_referenceStop_photonBase` that read only the stop
charge `e_*` and the constants, ruling 454; QED3.tex 31a47c5 eq:interacting-one-cell-conditions
l.18188–18192 and the smallness of l.17418): at fixed `𝒮`, `𝒮_s`, `M`, `c_δ > 0` and
`0 < ε < 1/36`, for all small `e_* > 0`: `e_*^{1/4-9ε} ≤ 1/8`, `e_*^{1-ε} ≤ 2 c_δ`,
`e_*^{3ε} ≤ c_δ`, `146 e_*^{3ε} 𝒮_s ≤ 1/2`, `3 M e_*^{3ε} ≤ 1` and
`146 (e_*^{1-ε}/2) max(𝒮, 2 𝒮_s) ≤ 1/2` (each power has a positive exponent). The smallness at
`𝒮_F` and `e_*^{1-ε} ≤ 2 c_δ` at the one-cell constant are `eventually_stopCharge_ceilings`. -/
theorem eventually_oneCellLog_photonBase_chargeConditions {S Ss M cδ ε : ℝ} (hcδ : 0 < cδ)
    (hε : 0 < ε) (hε36 : ε < 1 / 36) :
    ∀ᶠ es in 𝓝[>] (0 : ℝ), es ^ (1 / 4 - 9 * ε) ≤ 1 / 8 ∧ es ^ (1 - ε) ≤ 2 * cδ ∧
      es ^ (3 * ε) ≤ cδ ∧ 146 * es ^ (3 * ε) * Ss ≤ 1 / 2 ∧ 3 * M * es ^ (3 * ε) ≤ 1 ∧
      146 * (es ^ (1 - ε) / 2) * max S (2 * Ss) ≤ 1 / 2 := by
  have key : ∀ {p : ℝ}, 0 < p → ∀ c b : ℝ, 0 < b → ∀ᶠ es in 𝓝 (0 : ℝ), c * es ^ p ≤ b := by
    intro p hp c b hb
    have h1 : Tendsto (fun es : ℝ ↦ c * es ^ p) (𝓝 0) (𝓝 (c * 0)) := by
      have h0 := (Real.continuous_rpow_const hp.le).tendsto 0
      rw [Real.zero_rpow hp.ne'] at h0
      exact h0.const_mul c
    rw [mul_zero] at h1
    exact h1.eventually (eventually_le_nhds hb)
  have hp1 : 0 < 1 / 4 - 9 * ε := by linarith
  have hp2 : 0 < 1 - ε := by linarith
  have hp3 : 0 < 3 * ε := by linarith
  refine nhdsWithin_le_nhds ?_
  filter_upwards [key hp1 1 (1 / 8) (by norm_num), key hp2 1 (2 * cδ) (by positivity),
    key hp3 1 cδ hcδ, key hp3 (146 * Ss) (1 / 2) (by norm_num), key hp3 (3 * M) 1 one_pos,
    key hp2 (146 / 2 * max S (2 * Ss)) (1 / 2) (by norm_num)] with es h1 h2 h3 h4 h5 h6
  refine ⟨by simpa using h1, by simpa using h2, by simpa using h3, ?_, h5, ?_⟩
  · calc 146 * es ^ (3 * ε) * Ss = 146 * Ss * es ^ (3 * ε) := by ring
      _ ≤ 1 / 2 := h4
  · calc 146 * (es ^ (1 - ε) / 2) * max S (2 * Ss) =
        146 / 2 * max S (2 * Ss) * es ^ (1 - ε) := by ring
      _ ≤ 1 / 2 := h6

/-- **Witness** for `eventually_oneCellLog_photonBase_chargeConditions`: at `𝒮 = 𝒮_s = 2`,
`M = 5`, `c_δ = 1/3`, `ε = 1/100` there is a stop charge `e_* > 0` at which the six charge
conditions hold together. -/
theorem eventually_oneCellLog_photonBase_chargeConditions_witness :
    ∃ es : ℝ, 0 < es ∧ es ^ (1 / 4 - 9 * (1 / 100 : ℝ)) ≤ 1 / 8 ∧
      es ^ (1 - (1 / 100 : ℝ)) ≤ 2 * (1 / 3) ∧ es ^ (3 * (1 / 100 : ℝ)) ≤ 1 / 3 ∧
      146 * es ^ (3 * (1 / 100 : ℝ)) * 2 ≤ 1 / 2 ∧ 3 * 5 * es ^ (3 * (1 / 100 : ℝ)) ≤ 1 ∧
      146 * (es ^ (1 - (1 / 100 : ℝ)) / 2) * max 2 (2 * 2) ≤ 1 / 2 := by
  obtain ⟨es, h, hes⟩ := ((eventually_oneCellLog_photonBase_chargeConditions (S := 2) (Ss := 2)
    (M := 5) (cδ := 1 / 3) (ε := 1 / 100) (by norm_num) (by norm_num) (by norm_num)).and
      self_mem_nhdsWithin).exists
  exact ⟨es, hes, h⟩

/-- WEAKER THAN THE PRINT, said first: the constants `𝒮` (of the one-cell statement), `𝒮_F`
(the enlarged inverse at the photon base), `𝒮_s` (the seam inputs), `C_R` (the field rows),
`C₀` (the photon calibration), `(C_d, γ_d)` (the photon domain) and the smallness `c_δ` are
existential (not the calibrated `C^F (24/γ^F)³`; the window threshold is absorbed into `∀ᶠ m`),
with `𝒮 ≥ 1`, `c_δ > 0`, `226 𝒮² ≤ (4 C_R)²`, `C_R ≥ 1`, `C₀ ≥ 1`, `C_d ≥ 0` and `γ_d > 0`
exported (the signs that the leaf's regime theorem reads); the closed conditions below are
hypotheses at the stop data. **prop:interacting-one-cell, the
one-cell logarithm at the photon base of the reference stop, at every twist and every mean-zero
field** (QED3.tex 31a47c5
l.18185–18216 with prop:interacting-factor l.18094–18107), a statement whose premises are closed
scalar conditions only: no premise is another statement's conclusion.
THE FIELDS: `x = (θ, A)` with `θ ∈ ℝ³`, `|curl A| ≤ p_t` and `A` of mean zero, the print's set of
l.14864 (a mean-zero real `A` with `‖dA‖_∞ ≤ p_*`, gradient parts included); the rows are read
through `P x.1 x.2 = A + c_θ`. The proof reads only `|curl A| ≤ p_t` and the mean zero of `A`,
never `θ ∈ [-π, π]³`: in `θ` the frame's box `[-π, π]³` is an instance by restriction; a field of
nonzero mean is not covered here and is reached by the twist re-indexing
`(θ, A) ↦ (θ + e_* ℓ_* Ā, A - Ā)` (`Ā` the directional mean), which keeps `P x.1 x.2` and
`|curl A| ≤ p_t` and lands at mean zero (`add_div_dirConst_eq_sub_add`,
`sub_dirConst_dirMean_mem_terminalSmall`). The mean-zero field `A^g` at which the one-cell
statement is applied is reached by the gauge invariance of the stop density (l.18131–18132:
thm:term-density permits replacing `A` by `A^g`; `chamberTerminalDensity_probeRatio_sub_gradient`).
FRAME: that of `exists_oneCellFreeLog_and_oneCellError_of_activityBound_flowStop` (binder order
kept, with the reflection eigenbasis `b_E` of the projected family and `2400 ≤ L^{1/8-3/400}`),
except the binders that the conclusion does not read, fixed in the proof: the rate
`κ = 2 (κ₀ + 1)` (`two_mul_decay₀_add_one_le_mul`) with its ceiling `ē₀`, the constants
`C_F = 32 a e^{27(κ+2)}`, `C_P^ph = γ_w = 0`, `C_d` at them, and `α_h = 1/2`;
`∀ᶠ m` also gives `m ≥ 2` and the window `M₀ ≤ L^m` of the field statements. HYPOTHESES after
its last one (`48 e_*^{2ε} ≤ μ_m`):
the strip constants `(h, h', c_s)` of that statement, `e_*^{1/4-9ε} ≤ 1/8` and the `τ_s` condition
`52 B_1 e^{-c_s ℓ_*} ≤ e_*^{1/4-9ε}` (eq:interacting-one-cell-conditions l.18188–18192); the rows
constant `C_r = 4 C_R` (with `226 𝒮² ≤ C_r²` a conclusion: `C_R ≥ 4 𝒮`) and two side rows: the
first factor condition of eq:interacting-factor-conditions (l.18080–18083) and a row in the shape
of the stop condition l.14836 (`4 (2 C_0 + c_κ + 5 c_fl + 6) ℓ_*³ ≤ e_*^{-ε}`, the print's `C_0`
read as `4 C_R`, `c_fl = 0`); `e_*^{1-ε} ≤ 2 c_δ`,
`e_*^{3ε} ≤ c_δ`; the smallness at `𝒮_F` (l.18188) and at `𝒮_s`; `3 L^m e_*^{3ε} ≤ 1`;
`146 (e_*^{1-ε}/2) max(𝒮, 2𝒮_s) ≤ 1/2`; the cube fit `13 (2L+1) L^m ≤ 3 ℓ_*`; the curvature bound
`p_t ≥ 0` with the fourth stop condition `4 C₀ ℓ_*² p_t ≤ e_*^{-ε}` (l.14838) and the
photon-domain condition `8 C_B(L^m) p_t ≤ t_3(e_*)` (l.6245); the mass window of the produced
masses of the reference trajectory up to the stop (eq:rgfl-common-bounds l.13756–13762). Every one
of them is REGIME-DEPENDENT (ruling 454): each holds below a charge ceiling at the leaf's data
(`e_* → 0` with `ℓ_*` polylogarithmic in `e_*^{-1}` at the reference stop,
`exists_chargeCeiling_stopSmallness_referenceStop`; the mass window
`eventually_exists_chargeCeiling_projectedScalarBounds`); their compiled implications at the leaf
are `eventually_exists_chargeCeiling_oneCellLog_photonBase_stopRows_leafData` (the mass window and
the rows that read the stop data) and
`exists_chargeCeiling_topPairFrame_closedConditions_leafData` (the regime, level, side, mesh,
cell-fit and stop-charge rows).
CONCLUSION: for every finite set `F` of cells, every vacuum input `ε_in` and every initial mass
`m_t`, a function `g` with `hgc`, `hge`, `hg0` and `hgM` of the frame (with `ℓ_0(ĉ_{c₁})` for
every `c₁`; the frame's premise is the instance `c₁ = 0`, `p_t = v_*^{19}`, the tuned initial
pair), the density `Y_*` the stop density of the reference trajectory in the frame's text.
Proof: at `x = (θ, A)` the one-cell statement at `(θ, A^g)` (its field premises from
`photonBound_basePoint_add_dirConst`, `exists_det_ne_zero_chamberPhotonField_probe`,
`exists_rows_chamberPhotonField_probe_of_small`, the photon domain, charges and phases, and the
interaction `V` from `exists_analyticOnNhd_chamberStepInteraction_probe`); its logarithm is
`g_{c,x}`, the ratio is transported to `A + c_θ` by the gauge invariance, and the free logarithm
of `c` agrees with that of `c₁` on the disc. No mass gap is claimed. -/
theorem exists_oneCellLog_referenceStop_photonBase {ρ : ℝ} (hρ : 0 < ρ)
    (hρ1 : ρ ≤ 1) (L : ℕ) [NeZero L] (hL : Odd L) (hL8 : 4 ^ 8 ≤ L)
    (hL2400 : 2400 ≤ (L : ℝ) ^ ((1 : ℝ) / 8 - 3 / 400)) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1)
    {κb : Type*} [Fintype κb] (bE : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L))
    (hbE : IsReflectionEigenbasis bE)
    (hLfl : 61 * (sizeConst * count₀) * (L : ℝ) ^ (-(3 / 8 : ℝ) + 6 / 200) ≤ 1 / 16)
    [∀ a b : ℕ, LinearOrder (ActivityLeg a b (Fin 2 ⊕ Fin 2))]
    [∀ a b c : ℕ, LinearOrder (FirstLeg a b (Fin 2 ⊕ Fin 2) (Fin 3 → ZMod c))]
    [∀ c : ℕ, LinearOrder ((Fin 3 → ZMod c) × (Fin 2 ⊕ Fin 2))]
    [∀ c : ℕ, LinearOrder (ChamberSite c × (Fin 2 ⊕ Fin 2))]
    {ε : ℝ} (hε : 0 < ε) (hε200 : ε ≤ 1 / 200) (hεα : 1 - ε < α) :
    ∃ 𝒮 : ℝ, 1 ≤ 𝒮 ∧ ∃ 𝒮F 𝒮s CR C₀ Cdm γdm cδ : ℝ, 0 < cδ ∧
      226 * 𝒮 ^ 2 ≤ (4 * CR) ^ 2 ∧ 1 ≤ CR ∧ 1 ≤ C₀ ∧ 0 ≤ Cdm ∧ 0 < γdm ∧
      ∀ κd : ℝ, 7 * decay₀ + 7 ≤ κd → κd ≤ L * (κd - 6 * decay₀ - 4) - 1 →
      ∀ᶠ m in atTop, ∀ p0 : ℝ, ∃ ē : ℝ, 0 < ē ∧
      ∀ (rf T K : ℕ) (vK mbar cf : ℝ),
      (cf + 2) * Real.exp (-depthLogCharge L vK (K - stopLevel L m rf T K vK)) ^ ε ≤
        (1 - (L : ℝ) ^ (-ε / 2)) / 16 →
      15 ≤ vK → 2 ≤ rf → (∀ v ≥ vK, (1 + 3 * Real.log L / (2 * v)) ^ rf < L) →
      (31 * L + 16 : ℝ) < vK ^ rf → depthSizeIndex L m rf T vK 0 ≤ 0 →
      stopDepth L m rf T vK < K → 61 * (sizeConst * count₀) ≤ cf → 1 ≤ p0 → 0 < mbar →
      Real.exp (-depthLogCharge L vK (K - stopLevel L m rf T K vK)) ≤ ē →
      ∀ k₀ : ℕ, k₀ + 1 = stopLevel L m rf T K vK →
      (∀ j, j < (k₀ + 1) → j + 1 ≤ K ∧ m + 2 ≤ T + (K - (j + 1))) →
      2 ≤ chamberFlowSide L m T K (k₀ + 1) →
      31 * (L : ℝ) + 16 < ((L * chamberFlowSide L m T K (k₀ + 1) : ℕ) : ℝ) →
      (∀ j ≤ (k₀ + 1), (L : ℝ) ^ j * depthMass L mbar K ≤ 1) →
      ∀ q : ℕ → ℝ, (∀ i, q i = Real.exp (-depthLogCharge L vK (K - i))) →
      ∀ αχ : ℕ → Set.powersetCard (Fin 3) 1 → ℝ, (∀ i, αχ i = fun _ ↦ Real.pi / q i) →
      ∀ (β : Fin 3 → Fin 3 → ProbeSpace → ℝ) (z : ProbeSpace) (η r B : ℝ), 0 < η → η ≤ 1 →
      0 ≤ r → 0 < B → (∀ μ ν, ContDiff ℝ ∞ (β μ ν)) → (∀ μ ν y, β μ ν y ≠ 0 → ‖y - z‖ ≤ r) →
      (∀ i μ ν y, |partialDeriv i (β μ ν) y| ≤ B) →
      (∀ i i' μ ν y, |partialDeriv i (partialDeriv i' (β μ ν)) y| ≤ B) →
      2 * (r + 3 * η / 2 + η) <
        ((L ^ (k₀ + 1) * (L * (L ^ m * chamberFlowSide L m T K (k₀ + 1))) : ℕ) : ℝ) * η →
      ∀ (p : ℕ) (v : ProbeSpace),
      L ^ (k₀ + 1) * (L * (L ^ m * chamberFlowSide L m T K (k₀ + 1))) = L * p →
      (∀ y : ProbeSpace, ‖y - (z + v)‖ ≤ r + 2 →
        ∀ μ, (p : ℝ) * (η / 2) / 8 ≤ y μ ∧ y μ ≤ 7 * ((p : ℝ) * (η / 2)) / 8) →
      ∀ h e Cβ D : ℝ, 0 < h → 0 < e → q (k₀ + 1) ≤ 1 → q (k₀ + 1) = e * √(η * ((L ^ (k₀ + 1) : ℕ) :
          ℝ)) →
      (η * ((L ^ (k₀ + 1) : ℕ) : ℝ) = h / L ∨ η * ((L ^ (k₀ + 1) : ℕ) : ℝ) = h / L ^ 2) →
      Cβ = 2 * √h * (1 + h + 3 * h ^ 2) * B → 2 * r + 4 ≤ D →
      ∀ ĉ : (Fin 3 → ℕ) → LatticeLink
        (Fin 3 → ZMod (L ^ (k₀ + 1) * (L * (L ^ m * chamberFlowSide L m T K (k₀ + 1))))) (Fin 3) →
            ℝ,
      (∀ c l, ĉ c l = e⁻¹ * (√((L ^ (k₀ + 1) : ℕ) : ℝ))⁻¹ *
        periodizedSource (fun _ ↦ L ^ (k₀ + 1) * (L * (L ^ m * chamberFlowSide L m T K (k₀ + 1)))) η
          (referenceCellForm p η v β c) (LatticeLink.equivCubicalCell l)) →
      ∀ μm : ℝ, 0 < μm → μm ≤ (L : ℝ) ^ (k₀ + 1) * depthMass L mbar K →
      2 * ((1 - (L : ℝ)⁻¹)⁻¹ + 4 / μm) * (1328 * 𝒮 ^ 2) * q (k₀ + 1) ^ (2 * ε) ≤ 1 / 2 →
      48 * q (k₀ + 1) ^ (2 * ε) ≤ μm →
      ∀ {hop hop' cs : ℝ}, 0 ≤ hop → 0 ≤ hop' →
      (∀ (r : SignedPerm (Fin 3)) (α : Fin 2 ⊕ Fin 2),
        ∑ α', ‖bondHopping chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ r (Fin.last 3) α α'‖ ≤ hop) →
      (∀ (r : SignedPerm (Fin 3)) (α : Fin 2 ⊕ Fin 2),
        ∑ α', ‖bondHopping (fun ν ↦ -(chamberGamma ν)ᵀ) ![6, 6 * √2, 6 * √2, 6] ρ r
          (Fin.last 3) α α'‖ ≤ hop') →
      0 < cs → cs ≤ 1 / 8 →
      cs * (2 * √(hop * hop') + 6) ≤ (L : ℝ) ^ (k₀ + 1) * depthMass L mbar K / 2 →
      cs + q (k₀ + 1) ^ (3 * ε) ≤ 1 / 4 → Real.exp (cs + q (k₀ + 1) ^ (3 * ε)) * hop ≤ 8 →
      146 * (cs + q (k₀ + 1) ^ (3 * ε)) * 𝒮 ≤ 1 / 2 →
      1 ≤ cs * ((L * (L ^ m * chamberFlowSide L m T K (k₀ + 1)) : ℕ) : ℝ) →
      q (k₀ + 1) ^ (1 / 4 - 9 * ε) ≤ 1 / 8 →
      52 * (16 * ((1 - (L : ℝ)⁻¹)⁻¹ + 4 / μm) * (1328 * 𝒮 ^ 2) *
          (D / (η * ((L ^ (k₀ + 1) : ℕ) : ℝ)) + 2 * ((L ^ m : ℕ) : ℝ) + 4) ^ 3 *
          q (k₀ + 1) ^ (2 * ε)) *
        Real.exp (-(cs * ((L * (L ^ m * chamberFlowSide L m T K (k₀ + 1)) : ℕ) : ℝ))) ≤
        q (k₀ + 1) ^ (1 / 4 - 9 * ε) →
      4 * (4 * CR) * ((L * (L ^ m * chamberFlowSide L m T K (k₀ + 1)) : ℕ) : ℝ) ^ 3 *
          ((1 - (L : ℝ)⁻¹)⁻¹ + 4 / μm) ≤ q (k₀ + 1) ^ (-(1 / 4) + ε) →
      4 * (2 * (4 * CR) + Polymer.count₀ + 5 * 0 + 6) *
          ((L * (L ^ m * chamberFlowSide L m T K (k₀ + 1)) : ℕ) : ℝ) ^ 3 ≤ q (k₀ + 1) ^ (-ε) →
      q (k₀ + 1) ^ (1 - ε) ≤ 2 * cδ → q (k₀ + 1) ^ (3 * ε) ≤ cδ →
      2 * ((1 - (L : ℝ)⁻¹)⁻¹ + 4 / μm) * (1328 * 𝒮F ^ 2) * q (k₀ + 1) ^ (2 * ε) ≤ 1 / 2 →
      146 * q (k₀ + 1) ^ (3 * ε) * 𝒮s ≤ 1 / 2 →
      3 * ((L ^ m : ℕ) : ℝ) * q (k₀ + 1) ^ (3 * ε) ≤ 1 →
      146 * (q (k₀ + 1) ^ (1 - ε) / 2) * max 𝒮 (2 * 𝒮s) ≤ 1 / 2 →
      13 * ((2 * L + 1) * L ^ m) ≤ 3 * (L * (L ^ m * chamberFlowSide L m T K (k₀ + 1))) →
      ∀ pt : ℝ, 0 ≤ pt →
      4 * C₀ * ((L * (L ^ m * chamberFlowSide L m T K (k₀ + 1)) : ℕ) : ℝ) ^ 2 * pt ≤
        q (k₀ + 1) ^ (-ε) →
      8 * (photonLocalConst Cdm γdm L ((L ^ m : ℕ) : ℝ) * pt) ≤
        connectionThreshold (q (k₀ + 1)) ε 3 →
      ∀ mt : ℝ, (∀ i ≤ k₀ + 1, |(chamberFlowPairProducedOf ρ L m T K vK ε α κd mbar p0
          (chamberFlowProjectedFamily L hL m T K bE) mt i).1| ≤ q i ^ (3 / 4 - 8 * ε)) →
      ∀ (εin : ℝ) (F : Finset (Fin 3 → ℕ)),
      let Ystop : (LatticeLink (Fin 3 → ZMod (L * (L ^ m *
          chamberFlowSide L m T K (k₀ + 1)))) (Fin 3) → ℝ) →
          (LatticeLink (Fin 3 → ZMod (L ^ (k₀ + 1) *
            (L * (L ^ m * chamberFlowSide L m T K (k₀ + 1))))) (Fin 3) → ℂ) → ℂ :=
        fun A ζ ↦
        chamberTerminalDensity ρ ((L : ℝ) ^ (k₀ + 1) * depthMass L mbar K) L (k₀ + 1)
          (L * (L ^ m * chamberFlowSide L m T K (k₀ + 1))) (L ^ (k₀ + 1) * L ^ m) rfl
          (fun x ↦ cubeIndex (L ^ (k₀ + 1) * L ^ m) (L * chamberFlowSide L m T K (k₀ + 1)) x.1)
          (Real.exp (-depthLogCharge L vK (K - (k₀ + 1)))) α
          (fun _ ↦ Real.pi / Real.exp (-depthLogCharge L vK (K - (k₀ + 1))))
          (chamberFlowPairVacuumOf ρ L m T K vK ε α κd mbar p0
            (chamberFlowProjectedFamily L hL m T K bE) mt εin (k₀ + 1) : ℂ)
          ((chamberFlowPairProducedOf ρ L m T K vK ε α κd mbar p0
            (chamberFlowProjectedFamily L hL m T K bE) mt (k₀ + 1)).1 : ℂ)
          (connectedPolymers (L * chamberFlowSide L m T K (k₀ + 1)))
          (accumulatedDeterminant
            (C := fun n ↦ Fin 3 → ZMod (L * chamberFlowSide L m T K n))
            (A := fun n ↦ LatticeLink
              (Fin 3 → ZMod (L ^ n * (L * (L ^ m * chamberFlowSide L m T K n)))) (Fin 3) → ℂ)
            (fun n ↦ connectedPolymers (L * chamberFlowSide L m T K n))
            (fun n Y ↦ if h : chamberFlowSide L m T K n = L * chamberFlowSide L m T K (n + 1) then
              (Y.image (torusCoarse L (chamberFlowSide L m T K n))).map (siteCast h).toEmbedding
              else ∅)
            (fun n Cn ↦ if h : chamberFlowSide L m T K n = L * chamberFlowSide L m T K (n + 1) then
              (connectionScale L (L ^ n) (L ^ m * chamberFlowSide L m T K n)
                ((fun l : LatticeLink
                    (Fin 3 → ZMod (L * L ^ n * (L ^ m * chamberFlowSide L m T K n))) (Fin 3) ↦
                  Cn (LatticeLink.congr (siteCast (outputSide_eq_of_eq_mul L n (L ^ m) h))
                    (Equiv.refl (Fin 3)) l)), 0)).1 else 0)
            (fun n ↦ chamberDeterminantTerm ρ L (L ^ m) (chamberFlowSide L m T K n) n
              (depthMass L mbar K) (Real.exp (-depthLogCharge L vK (K - n)))
              (fun _ ↦ Real.pi / Real.exp (-depthLogCharge L vK (K - n))))
            (k₀ + 1))
          (extendFamily _ (chamberFlowPairActivityOf ρ L m T K vK ε α κd mbar p0
            (chamberFlowProjectedFamily L hL m T K bE)
            (fun n ↦ (chamberFlowPairProducedOf ρ L m T K vK ε α κd mbar p0
              (chamberFlowProjectedFamily L hL m T K bE) mt n).1)
            (k₀ + 1)).1.1)
          (extendFamily_mem_even_of_mem_chamberActivitySpace
            (chamberRealActivitySpace.val_mem_chamberActivitySpace _))
          A ζ
      let P : (Fin 3 → ℝ) → (LatticeLink (Fin 3 → ZMod (L * (L ^ m *
          chamberFlowSide L m T K (k₀ + 1)))) (Fin 3) → ℝ) → LatticeLink (Fin 3 → ZMod (L * (L ^ m *
          chamberFlowSide L m T K (k₀ + 1)))) (Fin 3) → ℝ := fun θ A ↦ A +
        fun l : LatticeLink (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m T K (k₀ + 1))))
            (Fin 3) ↦ θ l.dir / (Real.exp (-depthLogCharge L vK (K - (k₀ + 1))) *
              ((L * (L ^ m * chamberFlowSide L m T K (k₀ + 1)) : ℕ) : ℝ))
      let Ωsf : Set ((Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod (L * (L ^ m *
          chamberFlowSide L m T K (k₀ + 1)))) (Fin 3) → ℝ)) :=
        (Set.univ : Set (Fin 3 → ℝ)) ×ˢ
          terminalSmall (Fin 3) (L * (L ^ m * chamberFlowSide L m T K (k₀ + 1))) pt
      ∃ g : ↥F → (Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod (L * (L ^ m *
          chamberFlowSide L m T K (k₀ + 1)))) (Fin 3) → ℝ) → ℂ → ℂ,
        (∀ x ∈ Ωsf, dirMean x.2 = 0 → ∀ c,
          ContinuousOn (g c x) (Metric.ball 0 (q (k₀ + 1) ^ (3 * ε) / (√h * Cβ)))) ∧
        (∀ x ∈ Ωsf, dirMean x.2 = 0 → ∀ c,
          Set.EqOn (Complex.exp ∘ g c x) (fun s ↦ Ystop (P x.1 x.2) (fun l ↦ ∑ u : ↥F,
            (Pi.single c s : ↥F → ℂ) u * (ĉ u l : ℂ)) / Ystop (P x.1 x.2) (fun l ↦ ∑ u : ↥F,
            (0 : ↥F → ℂ) u * (ĉ u l : ℂ))) (Metric.ball 0 (q (k₀ + 1) ^ (3 * ε) / (√h * Cβ)))) ∧
        (∀ x ∈ Ωsf, dirMean x.2 = 0 → ∀ c, g c x 0 = 0) ∧
        (∀ x ∈ Ωsf, dirMean x.2 = 0 → ∀ c (c₁ : Fin 3 → ℕ),
          ∀ s ∈ Metric.ball (0 : ℂ) (q (k₀ + 1) ^ (3 * ε) / (√h * Cβ)),
            ‖g c x s - chamberStopFreeLog ρ L m T K (k₀ + 1) (depthMass L mbar K) q αχ (ĉ c₁) s‖ ≤
              3 * q (k₀ + 1) ^ (1 / 4 - 9 * ε)) := by
  have hL13 : 13 ≤ L := le_trans (by norm_num) hL8
  have hL1 : 1 < L := by omega
  refine (exists_oneCellFreeLog_and_oneCellError_of_activityBound_flowStop hρ hρ1 L hL hL8 hα1 hε
    hε200 hεα (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)).elim
    fun 𝒮 h𝒮' ↦ h𝒮'.2.elim fun a ha' ↦ ?_
  refine (exists_det_ne_zero_chamberPhotonField_probe hρ hρ1).elim fun 𝒮F hF₁ ↦
    hF₁.2.elim fun M₀F hF₂ ↦ hF₂.elim fun cδF hF ↦ ?_
  refine (exists_rows_chamberPhotonField_probe_of_small hρ hρ1 hα0 hα1 L hL hL1).elim
    fun CR₀ hR₁ ↦ hR₁.2.elim fun 𝒮s hR₂ ↦ hR₂.2.elim fun M₀R hR₃ ↦ hR₃.elim fun cδR hR ↦ ?_
  refine (exists_photonConstants (ι := Fin 3) hα0 hα1 L hL bE).elim fun CP hP₁ ↦
    hP₁.elim fun γP hP ↦ ?_
  refine (exists_photonConstants_mem_chamberPhotonDomain_of_abs_curl_le hα0 hα1 L hL bE).elim
    fun Cdm hD₁ ↦ hD₁.elim fun γdm hD ↦ ?_
  have h𝒮 := h𝒮'.1
  have H0 := ha'.2
  have hCR₀ := hR₁.1
  have h𝒮s := hR₂.1
  have HR := hR.2
  have hγP := hP.2.1
  have hker := hP.2.2.2.1
  have HD := hD.2.2.2
  have hCP : 0 ≤ CP := (by positivity : (0 : ℝ) ≤ 4 * Real.exp 2).trans hP.1
  obtain ⟨CR, hCR₁, hCR₂⟩ : ∃ CR : ℝ, CR₀ ≤ CR ∧ 4 * 𝒮 ≤ CR :=
    ⟨max CR₀ (4 * 𝒮), le_max_left _ _, le_max_right _ _⟩
  have hCR : 1 ≤ CR := hCR₀.trans hCR₁
  have hCR4 : 4 * CR₀ ≤ 4 * CR := by linarith only [hCR₁]
  have hCR226 := mul_sq_le_sq_four_mul_of_four_mul_le (zero_le_one.trans h𝒮) hCR₂
  refine ⟨𝒮, h𝒮, 𝒮F, 𝒮s, CR, terminalCalibConst CP γP 1 1, Cdm, γdm,
    min cδF cδR, lt_min hF.1 hR.1, hCR226, hCR, one_le_terminalCalibConst CP γP zero_le_one one_pos,
    (by positivity : (0 : ℝ) ≤ 4 * Real.exp 2).trans hD.1, hD.2.1, fun κd hκd1 hκd2 ↦ ?_⟩
  refine (H0 (2 * (decay₀ + 1)) (two_mul_decay₀_add_one_le_mul (by omega))).elim fun _ h1 ↦ ?_
  have H1 := h1.2 (32 * a * Real.exp (27 * (2 * (decay₀ + 1) + 2))) 0 0 le_rfl le_rfl
  have hL1r : (1 : ℝ) < L := by exact_mod_cast hL1
  have hLm : Tendsto (fun m : ℕ ↦ (L : ℝ) ^ m) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt hL1r
  filter_upwards [H1 κd hκd1 hκd2,
    exists_chargeCeiling_activityNorm_chamberFlowPairActivityOf_projected_le_of_rate hρ hρ1 L hL
      hL8 hL2400 hα0 hα1 bE hbE hLfl κd hκd1 hκd2 ε hε hε200 hεα,
    eventually_ge_atTop 2, hLm.eventually_ge_atTop (max M₀F M₀R)] with m Hm Fm hm2 hM₀'
  have hM₀ : max M₀F M₀R ≤ ((L ^ m : ℕ) : ℝ) := by rw [Nat.cast_pow]; exact hM₀'
  intro p0
  refine (Hm p0).elim fun ē₁ h3 ↦ (Fm p0).elim fun ē₂ f3 ↦ ⟨min ē₁ ē₂, lt_min h3.1 f3.1, fun rf T K
      vK mbar cf hcharge hvK hr2 hscale h31 hT hK hcf
    hp0 hmbar hstop k₀ hks hlev hK2 hrs hm1 q hq αχ hαχ β z η r B hη hη1 hr hB hβ hβz hB₁
    hB₂ hsep p v hp hpv h e Cβ D hh he hqk1 hes hash hCβ hD ĉ hĉ μm hμm0 hμm hcond hμ48 ↦ ?_⟩
  have H3 := h3.2
  have F3 := f3.2
  have hqf : q = fun i ↦ Real.exp (-depthLogCharge L vK (K - i)) := funext hq
  subst hqf
  have hαf : αχ = fun i _ ↦ Real.pi / Real.exp (-depthLogCharge L vK (K - i)) := funext hαχ
  subst hαf
  beta_reduce
  beta_reduce at hqk1 hes hcond hμ48
  have H4 := H3 rf T K vK mbar cf hcharge hvK hr2 hscale h31 hT hK hcf hp0 hmbar
    (hstop.trans (min_le_left _ _)) k₀ hks hlev hK2 hrs hm1
    (fun i ↦ Real.exp (-depthLogCharge L vK (K - i))) (fun _ ↦ rfl)
    (fun i _ ↦ Real.pi / Real.exp (-depthLogCharge L vK (K - i))) (fun _ ↦ rfl) _ rfl β z η r
    B hη hη1 hr hB hβ hβz hB₁ hB₂ hsep p v hp hpv h e Cβ D hh he hqk1 hes hash hCβ hD ĉ hĉ μm hμm0
    hμm hcond hμ48
  intro hop hop' cs hhop0 hhop0' hhop hhop' hcs hcs8 hcsμ hcsε hexpcs h146 hτ h18 hcδE
    hCRg hCRe hcδ1 hcδ2 h𝒮F2 hsm𝒮s h3m hεB𝒮 h13 pt hpt hs₄ h8 mt hmt εin F Ystop P Ωsf
  have hqk : 0 < Real.exp (-depthLogCharge L vK (K - (k₀ + 1))) := Real.exp_pos _
  have hLpos : 0 < L := by omega
  have hμ1 : (L : ℝ) ^ (k₀ + 1) * depthMass L mbar K ≤ 1 := hm1 (k₀ + 1) le_rfl
  have hμ0 : 0 < (L : ℝ) ^ (k₀ + 1) * depthMass L mbar K := hμm0.trans_le hμm
  have hsh : 0 < √h := Real.sqrt_pos.2 hh
  have hah : η * ((L ^ (k₀ + 1) : ℕ) : ℝ) ≤ h := by
    have hL1r : (1 : ℝ) ≤ L := by exact_mod_cast hL1.le
    rcases hash with h1 | h1 <;> rw [h1]
    · exact div_le_self hh.le hL1r
    · exact div_le_self hh.le (one_le_pow₀ hL1r)
  have hesh : Real.exp (-depthLogCharge L vK (K - (k₀ + 1))) ≤ e * √h := by
    rw [hes]
    exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hah) he.le
  have hCβ0 : 0 < Cβ := by
    rw [hCβ]
    positivity
  have hLk : (0 : ℝ) < ((L ^ (k₀ + 1) : ℕ) : ℝ) := by positivity
  have hsup : ∀ (c : Fin 3 → ℕ) l, ((L ^ (k₀ + 1) : ℕ) : ℝ) * |ĉ c l| ≤ Cβ / e := fun c ↦ by
    have hc := (stopClauses_mul_periodizedSource_referenceCellForm
      (n := L ^ (k₀ + 1) * (L * (L ^ m * chamberFlowSide L m T K (k₀ + 1))))
      (N := L ^ (k₀ + 1)) hη he (pow_pos hLpos _) hB hβ hβz hB₁ hB₂ hsep hah p v c (ĉ c)
      (hĉ c)).2.2.2
    rw [hCβ]
    exact hc
  have hĉM : ∀ (c : Fin 3 → ℕ) l, |ĉ c l| ≤ Cβ / (e * ((L ^ (k₀ + 1) : ℕ) : ℝ)) :=
    fun c l ↦ by
      rw [← div_div, le_div_iff₀ hLk, mul_comm]
      exact hsup c l
  have htx0 : 0 < Real.exp (-depthLogCharge L vK (K - (k₀ + 1))) ^ (3 * ε) / (√h * Cβ) := by
    positivity
  have hkey : (L : ℝ) ^ (k₀ + 1) * |Real.exp (-depthLogCharge L vK (K - (k₀ + 1)))| *
      (Real.exp (-depthLogCharge L vK (K - (k₀ + 1))) ^ (3 * ε) / (√h * Cβ) *
        (Cβ / (e * ((L ^ (k₀ + 1) : ℕ) : ℝ)))) ≤
      Real.exp (-depthLogCharge L vK (K - (k₀ + 1))) ^ (3 * ε) := by
    rw [abs_of_pos hqk]
    have hne : e * √h ≠ 0 := (mul_pos he hsh).ne'
    have e1 : (L : ℝ) ^ (k₀ + 1) * Real.exp (-depthLogCharge L vK (K - (k₀ + 1))) *
        (Real.exp (-depthLogCharge L vK (K - (k₀ + 1))) ^ (3 * ε) / (√h * Cβ) *
          (Cβ / (e * ((L ^ (k₀ + 1) : ℕ) : ℝ)))) =
        Real.exp (-depthLogCharge L vK (K - (k₀ + 1))) ^ (3 * ε) *
          (Real.exp (-depthLogCharge L vK (K - (k₀ + 1))) / (e * √h)) := by
      push_cast
      field_simp
    rw [e1]
    have h1 : Real.exp (-depthLogCharge L vK (K - (k₀ + 1))) / (e * √h) ≤ 1 :=
      (div_le_one (mul_pos he hsh)).2 hesh
    calc _ ≤ Real.exp (-depthLogCharge L vK (K - (k₀ + 1))) ^ (3 * ε) * 1 :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = _ := mul_one _
  have hm2' : m ≠ 0 := by omega
  have hLm4 : 4 < L ^ m := lt_of_lt_of_le (by omega : 4 < L) (le_self_pow₀ (by omega) hm2')
  have hNK : L ^ (k₀ + 1) * L ^ m * (L * chamberFlowSide L m T K (k₀ + 1)) =
      L ^ (k₀ + 1) * (L * (L ^ m * chamberFlowSide L m T K (k₀ + 1))) := by ring
  have hdvd : L ^ (k₀ + 1) ∣ L ^ (k₀ + 1) * L ^ m := Dvd.intro _ rfl
  have hodd : Odd (L ^ (k₀ + 1) * L ^ m / L ^ (k₀ + 1)) := by
    rw [Nat.mul_div_cancel_left _ (pow_pos hLpos _)]
    exact hL.pow
  have hN3 : 3 * (L ^ (k₀ + 1) * L ^ m) + L ^ (k₀ + 1) ≤
      L ^ (k₀ + 1) * (L * (L ^ m * chamberFlowSide L m T K (k₀ + 1))) := by
    have h1 : 3 * L ^ m + 1 ≤ L * (L ^ m * chamberFlowSide L m T K (k₀ + 1)) := by
      have h2 : 2 * L ^ m ≤ L ^ m * chamberFlowSide L m T K (k₀ + 1) := by
        rw [mul_comm 2]
        exact Nat.mul_le_mul_left _ hK2
      have h3 : 1 ≤ L ^ m := Nat.one_le_pow _ _ hLpos
      have h5 : 13 * (L ^ m * chamberFlowSide L m T K (k₀ + 1)) ≤
          L * (L ^ m * chamberFlowSide L m T K (k₀ + 1)) := Nat.mul_le_mul_right _ hL13
      omega
    calc 3 * (L ^ (k₀ + 1) * L ^ m) + L ^ (k₀ + 1) = L ^ (k₀ + 1) * (3 * L ^ m + 1) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ h1
  have h4 : 4 * L ^ (k₀ + 1) < L ^ (k₀ + 1) * L ^ m := by
    exact (mul_comm 4 _).trans_lt ((Nat.mul_lt_mul_left (pow_pos hLpos (k₀ + 1))).2 hLm4)
  have hMsc : ∀ M₀' : ℝ, M₀' ≤ max M₀F M₀R →
      M₀' * ((L ^ (k₀ + 1) : ℕ) : ℝ) ≤ ((L ^ (k₀ + 1) * L ^ m : ℕ) : ℝ) := fun M₀' h ↦ by
    calc M₀' * ((L ^ (k₀ + 1) : ℕ) : ℝ) ≤ ((L ^ m : ℕ) : ℝ) * ((L ^ (k₀ + 1) : ℕ) : ℝ) :=
          mul_le_mul_of_nonneg_right (h.trans hM₀) hLk.le
      _ = _ := by push_cast; ring
  have hεBq : 2 * |Real.exp (-depthLogCharge L vK (K - (k₀ + 1)))| *
      terminalCalibConst CP γP 1 1 *
        ((L * (L ^ m * chamberFlowSide L m T K (k₀ + 1)) : ℕ) : ℝ) ^ 2 * pt ≤
      Real.exp (-depthLogCharge L vK (K - (k₀ + 1))) ^ (1 - ε) / 2 :=
    (photonBound_terminalCalibConst hCP hγP hker 1 1 hL (k₀ + 1)
      (L * (L ^ m * chamberFlowSide L m T K (k₀ + 1))) rfl
      (Real.exp (-depthLogCharge L vK (K - (k₀ + 1)))) pt
      (Real.exp (-depthLogCharge L vK (K - (k₀ + 1)))) ε pt hpt hqk
      (by rw [abs_of_pos hqk]) hs₄).2
  have hεB0 : 0 ≤ 2 * |Real.exp (-depthLogCharge L vK (K - (k₀ + 1)))| *
      terminalCalibConst CP γP 1 1 *
        ((L * (L ^ m * chamberFlowSide L m T K (k₀ + 1)) : ℕ) : ℝ) ^ 2 * pt := by
    have hc := (mul_nonneg (mul_nonneg (by norm_num) hCP)
      (zero_le_one.trans (one_le_latticeExpSum hγP))).trans
      (three_mul_mul_latticeExpSum_le_terminalCalibConst hCP hγP.le 1 1)
    exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg zero_le_two (abs_nonneg _)) hc)
      (sq_nonneg _)) hpt
  have hq1e : Real.exp (-depthLogCharge L vK (K - (k₀ + 1))) ^ (1 - ε) / 2 ≤ min cδF cδR := by
    linarith only [hcδ1]
  have hsm := mul_le_half_of_mul_max_le hεB0 (zero_le_one.trans h𝒮)
    (mul_nonneg zero_le_two (zero_le_one.trans h𝒮s)) hεBq hεB𝒮
  let Es := chamberFlowPairActivityOf ρ L m T K vK ε α κd mbar p0
    (chamberFlowProjectedFamily L hL m T K bE)
    (fun n ↦ (chamberFlowPairProducedOf ρ L m T K vK ε α κd mbar p0
      (chamberFlowProjectedFamily L hL m T K bE) mt n).1) (k₀ + 1)
  have hFE := F3 rf T K vK mbar (by linarith only [hvK]) hr2 hscale h31 hT hK hmbar
    (hstop.trans (min_le_right _ _))
    (fun n ↦ (chamberFlowPairProducedOf ρ L m T K vK ε α κd mbar p0
      (chamberFlowProjectedFamily L hL m T K bE) mt n).1)
    (fun i hi ↦ hmt i (le_of_le_of_eq hi hks.symm)) k₀ hks.le (e := (Real.exp (-depthLogCharge L vK
        (K - (k₀ + 1))))) rfl
  have hc3 := H4.2.2.1
  have key : ∀ (c : ↥F) (x : (Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide
      L m T K (k₀ + 1)))) (Fin 3) → ℝ)),
      x ∈ Ωsf → dirMean x.2 = 0 →
      ∃ G : ℂ → ℂ, ContinuousOn G (Metric.ball 0 ((Real.exp (-depthLogCharge L vK (K - (k₀ + 1))))
          ^ (3 * ε) / (√h * Cβ))) ∧
        Set.EqOn (Complex.exp ∘ G) (fun s ↦ Ystop (P x.1 x.2) (fun l ↦ ∑ u : ↥F,
          (Pi.single c s : ↥F → ℂ) u * (ĉ u l : ℂ)) / Ystop (P x.1 x.2) (fun l ↦ ∑ u : ↥F,
          (0 : ↥F → ℂ) u * (ĉ u l : ℂ))) (Metric.ball 0 ((Real.exp (-depthLogCharge L vK (K - (k₀ +
              1)))) ^ (3 * ε) / (√h * Cβ))) ∧
        G 0 = 0 ∧ ∀ c₁ : Fin 3 → ℕ, ∀ s ∈ Metric.ball (0 : ℂ) ((Real.exp (-depthLogCharge L vK (K -
            (k₀ + 1)))) ^ (3 * ε) / (√h * Cβ)),
          ‖G s - chamberStopFreeLog ρ L m T K (k₀ + 1) (depthMass L mbar K)
            (fun i ↦ Real.exp (-depthLogCharge L vK (K - i)))
            (fun i _ ↦ Real.pi / Real.exp (-depthLogCharge L vK (K - i))) (ĉ c₁) s‖ ≤
            3 * (Real.exp (-depthLogCharge L vK (K - (k₀ + 1)))) ^ (1 / 4 - 9 * ε) := by
    intro c x hx hx0
    have hA : x.2 ∈ terminalSmall (Fin 3) (L * (L ^ m * chamberFlowSide L m T K (k₀ + 1))) pt :=
        hx.2
    obtain ⟨hAgS, hcurl, hqW⟩ := photonBound_basePoint_add_dirConst hCP hγP hker hL (k₀ + 1)
      (L * (L ^ m * chamberFlowSide L m T K (k₀ + 1))) rfl hqk hpt hs₄ x.1 hA hx0
    have hdom := HD (k₀ + 1) (L * (L ^ m * chamberFlowSide L m T K (k₀ + 1))) (L ^ m) (pow_pos
        hLpos _) h13 (Real.exp (-depthLogCharge L vK (K - (k₀ + 1)))) ε pt hqk hqk1 hε.le hpt h8
      (fun l ↦ (x.2 - gradient (Pi.single · 1) (basePointPotential x.2 0)) l + x.1 l.dir /
          ((Real.exp (-depthLogCharge L vK (K - (k₀ + 1)))) * ((L * (L ^ m * chamberFlowSide L m T
          K (k₀ + 1)) : ℕ) : ℝ))) hcurl
    have hch := norm_charges_chamberPhotonField_sub_ofReal_le hL (k₀ + 1) (L * (L ^ m *
        chamberFlowSide L m T K (k₀ + 1))) (T := L ^ (k₀ + 1) * (L * (L ^ m * chamberFlowSide L m T
        K (k₀ + 1)))) rfl (Real.exp (-depthLogCharge L vK (K - (k₀ + 1))))
      (fun l ↦ x.1 l.dir / ((Real.exp (-depthLogCharge L vK (K - (k₀ + 1)))) * ((L ^ (k₀ + 1) * (L
          * (L ^ m * chamberFlowSide L m T K (k₀ + 1))) : ℕ) : ℝ))) (fun l ↦ (x.2 - gradient
          (Pi.single · 1) (basePointPotential x.2 0)) l + x.1 l.dir / ((Real.exp (-depthLogCharge L
          vK (K - (k₀ + 1)))) * ((L * (L ^ m * chamberFlowSide L m T K (k₀ + 1)) : ℕ) : ℝ))) hεB0
          hqW
    have hph2 := norm_phases_chamberProbe_seam_chamberPhotonField_segment_le hL (k₀ + 1) (L * (L ^
        m * chamberFlowSide L m T K (k₀ + 1)))
      (T := L ^ (k₀ + 1) * (L * (L ^ m * chamberFlowSide L m T K (k₀ + 1)))) rfl (Real.exp
          (-depthLogCharge L vK (K - (k₀ + 1)))) (fun _ ↦ Real.pi / (Real.exp (-depthLogCharge L vK
          (K - (k₀ + 1))))) (fun l ↦ x.1 l.dir / ((Real.exp (-depthLogCharge L vK (K - (k₀ + 1))))
          * ((L ^ (k₀ + 1) * (L * (L ^ m * chamberFlowSide L m T K (k₀ + 1))) : ℕ) : ℝ))) (fun l ↦
          (x.2 - gradient (Pi.single · 1) (basePointPotential x.2 0)) l + x.1 l.dir / ((Real.exp
          (-depthLogCharge L vK (K - (k₀ + 1)))) * ((L * (L ^ m * chamberFlowSide L m T K (k₀ + 1))
          : ℕ) : ℝ))) (hĉM c) ((Real.exp (-depthLogCharge L vK (K - (k₀ + 1)))) ^ (3 * ε) / (√h *
          Cβ))
    have hk1 : 1 ≤ k₀ + 1 := by omega
    have hLk1 : (1 : ℝ) ≤ (L : ℝ) ^ (k₀ + 1) := one_le_pow₀ (by exact_mod_cast hL1.le)
    have hkey' : |(Real.exp (-depthLogCharge L vK (K - (k₀ + 1))))| * (((Real.exp (-depthLogCharge
        L vK (K - (k₀ + 1)))) ^ (3 * ε) / (√h * Cβ)) * (Cβ / (e * ((L ^ (k₀ + 1) : ℕ) : ℝ)))) ≤
        (Real.exp (-depthLogCharge L vK (K - (k₀ + 1)))) ^ (3 * ε) := by
      refine le_trans ?_ hkey
      rw [mul_assoc]
      exact le_mul_of_one_le_left (by positivity) hLk1
    have hq3 : (Real.exp (-depthLogCharge L vK (K - (k₀ + 1)))) ^ (3 * ε) ≤ 1 / 4 := by linarith
        only [hcsε, hcs]
    have hdet := fun (t : ℂ) (ht : t ∈ Metric.ball (0 : ℂ) ((Real.exp (-depthLogCharge L vK (K -
        (k₀ + 1)))) ^ (3 * ε) / (√h * Cβ))) ↦ hF.2 hCP hγP hker 1 1 L hL hL1
      (k₀ + 1) hk1 (L * (L ^ m * chamberFlowSide L m T K (k₀ + 1))) ((L : ℝ) ^ (k₀ + 1) * depthMass
          L mbar K) μm hμm0 hμm hμ1
      (L ^ (k₀ + 1) * L ^ m) (L * chamberFlowSide L m T K (k₀ + 1)) hNK hdvd hodd hN3 h4
      (hMsc M₀F (le_max_left _ _)) (Real.exp (-depthLogCharge L vK (K - (k₀ + 1)))) pt (ĉ c) e h Cβ
          ε hqk hqk1 hh hCβ0 hesh hε.le (hsup c)
      h𝒮F2 hpt hs₄ (hcδ1.trans (mul_le_mul_of_nonneg_left (min_le_left _ _) zero_le_two)) (fun ν ↦
          x.1 ν / ((Real.exp (-depthLogCharge L vK (K - (k₀ + 1)))) * ((L * (L ^ m *
          chamberFlowSide L m T K (k₀ + 1)) : ℕ) : ℝ)))
      (x.2 - gradient (Pi.single · 1) (basePointPotential x.2 0)) hAgS t ht
    have hk : 1 ≤ k₀ + 1 := hk1
    have hLdvd : L ∣ L ^ m := dvd_pow_self L hm2'
    have hoddm : Odd (L ^ m / L) := by
      have e1 := Nat.pow_div (show 1 ≤ m by omega) hLpos
      rw [pow_one] at e1
      rw [e1]
      exact hL.pow
    have h4L : 4 * L < L ^ m :=
      calc 4 * L < L * L := (Nat.mul_lt_mul_right hLpos).2 (by omega)
        _ = L ^ 2 := by ring
        _ ≤ L ^ m := Nat.pow_le_pow_right hLpos hm2
    have hkq : (L : ℝ) ^ (k₀ + 1) * (Real.exp (-depthLogCharge L vK (K - (k₀ + 1)))) * (((Real.exp
        (-depthLogCharge L vK (K - (k₀ + 1)))) ^ (3 * ε) / (√h * Cβ)) * (Cβ / (e * ((L ^ (k₀ + 1) :
        ℕ) : ℝ)))) ≤ (Real.exp (-depthLogCharge L vK (K - (k₀ + 1)))) ^ (3 * ε) := by
      have h1 := hkey
      rwa [abs_of_pos hqk] at h1
    have h𝔦 : (L : ℝ) ^ (k₀ + 1) * |(Real.exp (-depthLogCharge L vK (K - (k₀ + 1))))| * (((Real.exp
        (-depthLogCharge L vK (K - (k₀ + 1)))) ^ (3 * ε) / (√h * Cβ)) * (Cβ / (e * ((L ^ (k₀ + 1) :
        ℕ) : ℝ)))) ≤ 1 / 4 := hkey.trans hq3
    have hrows := fun (t : ℂ) (ht : t ∈ Metric.ball (0 : ℂ) ((Real.exp (-depthLogCharge L vK (K -
        (k₀ + 1)))) ^ (3 * ε) / (√h * Cβ))) ↦ HR (k₀ + 1) hk1 (L ^ m)
      (chamberFlowSide L m T K (k₀ + 1)) rfl hLdvd hoddm hL.pow h4L ((le_max_right _ _).trans hM₀)
          hK2
      ((L : ℝ) ^ (k₀ + 1) * depthMass L mbar K) hμ0 hμ1 (Real.exp (-depthLogCharge L vK (K - (k₀ +
          1)))) hqk x.1 (fun l ↦ (x.2 - gradient (Pi.single · 1) (basePointPotential x.2 0)) l +
          x.1 l.dir / ((Real.exp (-depthLogCharge L vK (K - (k₀ + 1)))) * ((L * (L ^ m *
          chamberFlowSide L m T K (k₀ + 1)) : ℕ) : ℝ))) (2 * |(Real.exp (-depthLogCharge L vK (K -
          (k₀ + 1))))| * terminalCalibConst CP γP 1 1 * ((L * (L ^ m * chamberFlowSide L m T K (k₀
          + 1)) : ℕ) : ℝ) ^ 2 * pt) hεB0 hqW hch.2.1
      (hεBq.trans (hq1e.trans (min_le_right _ _))) hsm.2 (ĉ c) ((Real.exp (-depthLogCharge L vK (K
          - (k₀ + 1)))) ^ (3 * ε) / (√h * Cβ)) (Cβ / (e * ((L ^ (k₀ + 1) : ℕ) : ℝ))) htx0.le (hĉM c)
      (hkq.trans (hcδ2.trans (min_le_right _ _))) (hkq.trans hq3)
      ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hkq (by norm_num))
        (zero_le_one.trans h𝒮s)).trans hsm𝒮s)
      ((mul_le_mul_of_nonneg_left hkq (by positivity)).trans h3m) t ht
    have hmem : ∀ t ∈ Metric.ball (0 : ℂ) ((Real.exp (-depthLogCharge L vK (K - (k₀ + 1)))) ^ (3 *
        ε) / (√h * Cβ)),
        (chamberPhotonField L (k₀ + 1) (L * (L ^ m * chamberFlowSide L m T K (k₀ + 1))) rfl (fun l
            ↦ (x.2 - gradient (Pi.single · 1) (basePointPotential x.2 0)) l + x.1 l.dir /
            ((Real.exp (-depthLogCharge L vK (K - (k₀ + 1)))) * ((L * (L ^ m * chamberFlowSide L m
            T K (k₀ + 1)) : ℕ) : ℝ))), fun l ↦ t * (ĉ c l : ℂ)) ∈
          connectionDomain (ι := Fin 3) (L ^ (k₀ + 1)) (L * (L ^ m * chamberFlowSide L m T K (k₀ +
              1))) (L ^ m)
            ((L : ℝ) * ((L ^ m : ℕ) : ℝ)) α (connectionThreshold (Real.exp (-depthLogCharge L vK (K
                - (k₀ + 1)))) ε 1)
            (connectionThreshold (Real.exp (-depthLogCharge L vK (K - (k₀ + 1)))) ε 2)
                (connectionThreshold (Real.exp (-depthLogCharge L vK (K - (k₀ + 1)))) ε 3)
                ((Real.exp (-depthLogCharge L vK (K - (k₀ + 1)))) ^ (-1 + 2 * ε))
            ((Real.exp (-depthLogCharge L vK (K - (k₀ + 1)))) ^ (-1 + 3 * ε)) := fun t ht ↦ by
      refine prod_mem_connectionDomain_chamberPhotonField_mul_probe L (k₀ + 1) (L * (L ^ m *
          chamberFlowSide L m T K (k₀ + 1))) (L ^ m) hη he
        hB hβ hβz hB₁ hB₂ hsep hah p v c (ĉ c) (hĉ c) hqk hqk1 hesh hε.le hh hdom ?_
      rw [← hCβ]
      have h1 := mem_ball_zero_iff.1 ht
      rw [lt_div_iff₀ (mul_pos hsh hCβ0)] at h1
      exact h1
    obtain ⟨V, hVal, hV⟩ := exists_analyticOnNhd_chamberStepInteraction_probe ρ
      ((L : ℝ) ^ (k₀ + 1) * depthMass L mbar K) L (k₀ + 1)
      (L * (L ^ m * chamberFlowSide L m T K (k₀ + 1))) (L ^ (k₀ + 1) * L ^ m) rfl
      (fun x ↦ cubeIndex (L ^ (k₀ + 1) * L ^ m) (L * chamberFlowSide L m T K (k₀ + 1)) x.1)
      (Real.exp (-depthLogCharge L vK (K - (k₀ + 1)))) α (fun _ ↦ Real.pi / (Real.exp
          (-depthLogCharge L vK (K - (k₀ + 1)))))
      (((chamberFlowPairProducedOf ρ L m T K vK ε α κd mbar p0
        (chamberFlowProjectedFamily L hL m T K bE) mt (k₀ + 1)).1 : ℝ) : ℂ)
      (connectedPolymers (L * chamberFlowSide L m T K (k₀ + 1)))
      (extendFamily_mem_even_of_mem_chamberActivitySpace
        (chamberRealActivitySpace.val_mem_chamberActivitySpace Es))
      (isAnalyticOn_extendFamily_of_mem_chamberActivitySpace hα0
        (chamberRealActivitySpace.val_mem_chamberActivitySpace Es))
      (chamberPhotonField L (k₀ + 1) (L * (L ^ m * chamberFlowSide L m T K (k₀ + 1))) rfl (fun l ↦
          (x.2 - gradient (Pi.single · 1) (basePointPotential x.2 0)) l + x.1 l.dir / ((Real.exp
          (-depthLogCharge L vK (K - (k₀ + 1)))) * ((L * (L ^ m * chamberFlowSide L m T K (k₀ + 1))
          : ℕ) : ℝ)))) (ĉ c) hmem hdet
    have hwt : Fact (∀ g : ((Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m T K (k₀ + 1)))) × (Fin
        2 ⊕ Fin 2)) ×ₗ Fin 2,
        0 < (fun _ ↦ (4 * CR)⁻¹ *
          (Real.exp (-depthLogCharge L vK (K - (k₀ + 1)))) ^ (-(1 / 4) + ε)) g) := ⟨fun _ ↦ by
              positivity⟩
    have hϑh : Real.exp (|(Real.exp (-depthLogCharge L vK (K - (k₀ + 1))))| * (((Real.exp
        (-depthLogCharge L vK (K - (k₀ + 1)))) ^ (3 * ε) / (√h * Cβ)) * (Cβ / (e * ((L ^ (k₀ + 1) :
        ℕ) : ℝ))))) * hop ≤ 8 :=
      le_trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (by linarith only [hkey', hcs]))
        hhop0) hexpcs
    obtain ⟨-, -, G, hGa, hG0, hGe, -, -, -, hGb, -⟩ := H4.2.2.2.2.2.2.2.2.2.2.2 hhop0 hhop0'
      hhop hhop' hcs hcs8
      hcsμ hcsε hexpcs h146 hτ (c : Fin 3 → ℕ) x.1
      (chamberFlowPairVacuumOf ρ L m T K vK ε α κd mbar p0
        (chamberFlowProjectedFamily L hL m T K bE) mt εin (k₀ + 1) : ℂ) (x.2 - gradient (Pi.single
            · 1) (basePointPotential x.2 0)) V (Es)
      (((chamberFlowPairProducedOf ρ L m T K vK ε α κd mbar p0
        (chamberFlowProjectedFamily L hL m T K bE) mt (k₀ + 1)).1 : ℝ) : ℂ) hFE.1 hFE.2
      (Cr := 4 * CR) (cfl := 0) (εB := (2 * |(Real.exp (-depthLogCharge L vK (K - (k₀ + 1))))| *
          terminalCalibConst CP γP 1 1 * ((L * (L ^ m * chamberFlowSide L m T K (k₀ + 1)) : ℕ) : ℝ)
          ^ 2 * pt))
      (ϑ := Real.exp (|(Real.exp (-depthLogCharge L vK (K - (k₀ + 1))))| * (((Real.exp
          (-depthLogCharge L vK (K - (k₀ + 1)))) ^ (3 * ε) / (√h * Cβ)) * (Cβ / (e * ((L ^ (k₀ + 1)
          : ℕ) : ℝ)))))) (𝔦 := (L : ℝ) ^ (k₀ + 1) * |(Real.exp (-depthLogCharge L vK (K - (k₀ +
          1))))| * (((Real.exp (-depthLogCharge L vK (K - (k₀ + 1)))) ^ (3 * ε) / (√h * Cβ)) * (Cβ
          / (e * ((L ^ (k₀ + 1) : ℕ) : ℝ)))))
      (wt := fun _ ↦ (4 * CR)⁻¹ * (Real.exp (-depthLogCharge L vK (K - (k₀ + 1)))) ^ (-(1 / 4) + ε))
      hdom (fun t ht j ↦ ((hrows t ht).1 j).trans hCR4) (fun t ht j ↦ ((hrows t ht).2 j).trans hCR4)
      hεB0 (Real.exp_pos _).le hϑh
      h𝔦 hch.1 hch.2.1 hch.2.2 hph2.1 hph2.2.1 hph2.2.2 hsm.1
      (by linarith only [hCR]) hCR226 le_rfl hCRg hCRe hεBq
      (fun _ ↦ rfl) hVal hV hdet h18 hcδE
    refine ⟨G, hGa.continuousOn, fun s hs ↦ (hGe hs).trans
      (chamberTerminalDensity_probeRatio_sub_gradient
        (chamberRealActivitySpace.val_mem_chamberActivitySpace Es) (fun u : ↥F ↦ ĉ u) c s x.2
        (basePointPotential x.2 0) (fun ν ↦ x.1 ν / (Real.exp (-depthLogCharge L vK (K - (k₀ + 1)))
            *
          ((L * (L ^ m * chamberFlowSide L m T K (k₀ + 1)) : ℕ) : ℝ)))).symm, hG0,
      fun c₁ s hs ↦ ?_⟩
    · have h2 := hc3 (c : Fin 3 → ℕ) c₁ s hs
      have h3 : chamberStopFreeLog ρ L m T K (k₀ + 1) (depthMass L mbar K)
          (fun i ↦ Real.exp (-depthLogCharge L vK (K - i)))
          (fun i _ ↦ Real.pi / Real.exp (-depthLogCharge L vK (K - i))) (ĉ c₁) s =
          chamberStopFreeLog ρ L m T K (k₀ + 1) (depthMass L mbar K)
          (fun i ↦ Real.exp (-depthLogCharge L vK (K - i)))
          (fun i _ ↦ Real.pi / Real.exp (-depthLogCharge L vK (K - i))) (ĉ c) s := h2.symm
      rw [h3]
      exact hGb s hs
  choose! g hg using key
  exact ⟨g, fun x hx h0 c ↦ (hg c x hx h0).1, fun x hx h0 c ↦ (hg c x hx h0).2.1,
    fun x hx h0 c ↦ (hg c x hx h0).2.2.1, fun x hx h0 c c₁ ↦ (hg c x hx h0).2.2.2 c₁⟩

end AbelianGauge

/-- info: 'AbelianGauge.exists_det_ne_zero_chamberPhotonField_probe' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.exists_det_ne_zero_chamberPhotonField_probe

/-- info: 'AbelianGauge.exists_rows_chamberPhotonField_probe_of_small' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.exists_rows_chamberPhotonField_probe_of_small

/-- info: 'AbelianGauge.exists_blockMajorantNorm_inv_seamTwist_pm_le' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.exists_blockMajorantNorm_inv_seamTwist_pm_le

/-- info: 'AbelianGauge.rowsWindow_of_lt' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.rowsWindow_of_lt

/-- info: 'AbelianGauge.two_mul_two_mul_exp_le_max' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.two_mul_two_mul_exp_le_max

/-- info: 'AbelianGauge.mul_le_half_of_mul_max_le' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.mul_le_half_of_mul_max_le

/-- info: 'AbelianGauge.photonBound_basePoint_add_dirConst' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.photonBound_basePoint_add_dirConst

/-- info: 'AbelianGauge.chamberTerminalDensity_probeRatio_sub_gradient' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.chamberTerminalDensity_probeRatio_sub_gradient

/-- info: 'AbelianGauge.exists_oneCellLog_referenceStop_photonBase' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.exists_oneCellLog_referenceStop_photonBase

/-- info: 'AbelianGauge.mul_sq_le_sq_four_mul_of_four_mul_le' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.mul_sq_le_sq_four_mul_of_four_mul_le

/-- info: 'AbelianGauge.eventually_oneCellLog_photonBase_chargeConditions' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.eventually_oneCellLog_photonBase_chargeConditions

/-- info: 'AbelianGauge.eventually_oneCellLog_photonBase_chargeConditions_witness'
depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.eventually_oneCellLog_photonBase_chargeConditions_witness
