/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.ReferenceCellResponse
public import GibbsMeasure.Model.AbelianGauge.FluxSectorTail
public import GibbsMeasure.Model.AbelianGauge.Renormalization.Constants
public import GibbsMeasure.Mathlib.AlgebraicTopology.CubicalCochain.ReducedDetScaling

/-!
# The two-volume defect and the transferred Wick bounds of the reference tori

The volume transfer of [VT] bounds products of translated Wick polynomials on every large torus
by the numbers `u_m = e^δ T_m` formed on the two reference tori `C(n)` and `C(Ln)`
([VT] `eq:transfer-Wick-data`):

* `δ = D_L / ((L - 1)³ N_*)`, `D_L = L³ log Z_n - log Z_{Ln}` the two-volume defect of the chamber
  partition functions, `N_* = 8L³` (`referenceTransferExponent`);
* `T_m = Θ_m⁽⁰⁾ + 2 e⁶ M_m`, `M_4 = 600 N_*² v² e⁻⁴ + |c_4|`, `M_2 = 12 N_* v e⁻² + |c_2|`
  (`wickMoment`, `referenceWickBound`).

## Main results

* `photonDefect_le_reducedLogDetScaleConst` ([VT] `eq:transfer-photon-defect`): the photon part of
  the defect is at most `(j³ - 1) log(2π/(q²n)) + K_j`, with the scaling bound of the reduced
  Laplacian determinant (`CubicalCochain.reducedLogDet_scale_le`) in place of a hypothesis.
* `partitionDefect_chamberPartition_le` ([VT] Proposition 4.1 and the first step of
  Proposition 5.1, `eq:transfer-delta`): under the small-charge condition `eq:transfer-W3`,
  `6 N_* q²n log(1/e) ≤ π²`, the chamber defect is at most
  `(L³ - 1) log(2π/(q²n)) + K_L + D^mat + 1`.
* `exp_referenceTransferExponent_le` ([VT] `eq:transfer-Gamma-loss`): for `q²n = e²R` with
  `R ≥ 1`, `e^δ ≤ C_Γ e^{-2a_L/N_*}`.
* `referenceWickBound_le` (**[VT] Theorem A (8) = `eq:vtm-main-errors`, Proposition 6.1
  `eq:transfer-small-Wick`**): under the reference hypotheses (ii) of [VT] Theorem A, the
  transferred bounds satisfy `u_4 ≤ C_U e^σ`, `(1 + |c_2|) u_2 ≤ C_U e^σ` and
  `|c_4 - 3c_2² - b| ≤ C_U(e^σ + η^{1/4})`, `σ = 𝔢 - 2a_L/N_*`, with the explicit constant
  `C_U = referenceTransferConst L C_mat C_ref S` independent of the charge, the mesh, the
  placement and the outer volume.

## References

* [VT] *Volume transfer and component cumulants for lattice QED in three dimensions*
  (`QED3/Submanuscripts/Volume transfer (VT1)/VTM1.tex`), Theorem A L248–331, Proposition 4.1
  L839–931, Proposition 5.1 L933–1089, Proposition 6.1 L1180–1336.
-/

@[expose] public section

noncomputable section

open MeasureTheory CubicalCochain Matrix Real

namespace AbelianGauge

/-! ### The photon defect -/

/-- **The photon defect** ([VT] `eq:transfer-photon-defect`, L858–864):
`D_j^ph ≤ (j³ - 1) log(2π/(q²n)) + K_j`. -/
theorem photonDefect_le_reducedLogDetScaleConst (n j : ℕ) [NeZero n] [NeZero j] {q : ℝ}
    (hq : 0 < q) :
    photonDefect j (photonPartition n q) (photonPartition (j * n) q) ≤
      ((j : ℝ) ^ 3 - 1) * Real.log (2 * π / (q ^ 2 * n)) + reducedLogDetScaleConst j :=
  photonDefect_le hq (reducedLogDet_scale_le n j)

/-! ### The two-volume defect of the chamber partition function -/

/-- `-log(1 - s) ≤ 8s/7` for `0 ≤ s < 1/8`. -/
theorem neg_log_one_sub_le {s : ℝ} (hs0 : 0 ≤ s) (hs : s < 1 / 8) :
    -Real.log (1 - s) ≤ 8 / 7 * s := by
  have hpos : 0 < 1 - s := by linarith
  have h := Real.one_sub_inv_le_log_of_pos hpos
  have hinv : (1 - s)⁻¹ ≤ 1 + 8 / 7 * s := by
    rw [inv_le_iff_one_le_mul₀ hpos]
    nlinarith
  linarith

/-- `N (1/3)^{12N} ≤ 1`. -/
theorem mul_one_div_three_pow_le_one (N : ℕ) : (N : ℝ) * (1 / 3) ^ (12 * N) ≤ 1 := by
  have h1 : (N : ℝ) < 3 ^ (12 * N) := by
    have : 12 * N < 3 ^ (12 * N) := Nat.lt_pow_self (by norm_num)
    exact_mod_cast (Nat.le_mul_of_pos_left N (by norm_num)).trans_lt this
  rw [one_div, inv_pow, ← div_eq_mul_inv, div_le_one (by positivity)]
  exact h1.le

/-- **The flux part of the defect is at most one** ([VT] L1000–1011): under `eq:transfer-W3`,
`6 N_* q²n log(1/e) ≤ π²` with `N_* = 8L³ ≥ 1000` and `e ≤ 1/3`, one has `q²n < 1` and
`-L³ log(1 - ς_n) ≤ 1`. -/
theorem fluxTail_bounds {L n : ℕ} [NeZero n] (hL : 5 ≤ L) {q e : ℝ} (hq : 0 < q) (he : 0 < e)
    (he3 : e ≤ 1 / 3)
    (hW3 : 6 * (8 * (L : ℝ) ^ 3) * (q ^ 2 * n) * Real.log (1 / e) ≤ π ^ 2) :
    q ^ 2 * n ≤ 1 ∧ fluxGaussianTail n q < 1 / 8 ∧
      -(L : ℝ) ^ 3 * Real.log (1 - fluxGaussianTail n q) ≤ 1 := by
  have hn : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  have hqn : 0 < q ^ 2 * n := by positivity
  have hL5 : (5 : ℝ) ≤ L := by exact_mod_cast hL
  have hN : (1000 : ℝ) ≤ 8 * (L : ℝ) ^ 3 := by
    have := pow_le_pow_left₀ (by norm_num) hL5 3
    norm_num at this
    linarith
  have hlog3 : 1 < Real.log (1 / e) := by
    have h3 : (3 : ℝ) ≤ 1 / e := by rw [le_div_iff₀ he]; linarith
    have he1 : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    rw [Real.lt_log_iff_exp_lt (by positivity)]
    linarith
  have hsmall : q ^ 2 * n ≤ 1 := by
    by_contra h
    push Not at h
    have : 6 * 1000 * 1 * 1 ≤ 6 * (8 * (L : ℝ) ^ 3) * (q ^ 2 * n) * Real.log (1 / e) := by
      gcongr
    have hpi : π ^ 2 < 10 := by nlinarith [Real.pi_lt_d2, Real.pi_pos]
    linarith
  have htail8 := fluxGaussianTail_lt_one_div_eight hq hsmall
  refine ⟨hsmall, htail8, ?_⟩
  set x := Real.exp (-(2 * π ^ 2 / (q ^ 2 * n)))
  have htail := fluxGaussianTail_le hq hsmall
  have htail0 : 0 ≤ fluxGaussianTail n q := by
    rw [fluxGaussianTail]
    exact tsum_nonneg fun _ ↦ by positivity
  -- `x ≤ e^{12 N_*} ≤ (1/3)^{12 N_*}`
  set N : ℕ := 8 * L ^ 3
  have hNR : ((N : ℕ) : ℝ) = 8 * (L : ℝ) ^ 3 := by simp [N]
  have hx : x ≤ (1 / 3) ^ (12 * N) := by
    have hexp : 12 * (N : ℝ) * Real.log (1 / e) ≤ 2 * π ^ 2 / (q ^ 2 * n) := by
      rw [le_div_iff₀ hqn, hNR]
      nlinarith
    calc x ≤ Real.exp (-(12 * (N : ℝ) * Real.log (1 / e))) :=
          Real.exp_le_exp.2 (neg_le_neg hexp)
      _ = e ^ (12 * N) := by
          rw [Real.log_div one_ne_zero he.ne', Real.log_one, zero_sub, mul_neg, neg_neg,
            show 12 * (N : ℝ) * Real.log e = ((12 * N : ℕ) : ℝ) * Real.log e by push_cast; ring,
            ← Real.log_pow, Real.exp_log (by positivity)]
      _ ≤ (1 / 3) ^ (12 * N) := pow_le_pow_left₀ he.le he3 _
  have hlog := neg_log_one_sub_le htail0 htail8
  have hNx := mul_one_div_three_pow_le_one N
  rw [hNR] at hNx
  have hL3 : (0 : ℝ) ≤ (L : ℝ) ^ 3 := by positivity
  have h1 : -(L : ℝ) ^ 3 * Real.log (1 - fluxGaussianTail n q) ≤
      (L : ℝ) ^ 3 * (8 / 7 * (7 * x)) := by
    have := mul_le_mul_of_nonneg_left (hlog.trans (mul_le_mul_of_nonneg_left htail
      (by norm_num))) hL3
    linarith
  have h2 : (L : ℝ) ^ 3 * (8 / 7 * (7 * x)) ≤ 8 * (L : ℝ) ^ 3 * (1 / 3) ^ (12 * N) := by
    nlinarith
  linarith

variable {w : Fin 4 → ℝ} {ρ : ℝ}

/-- **The two-volume defect of the chamber partition function** ([VT] Proposition 4.1 and
`eq:transfer-delta`, L839–931, L1000–1015): with `M = μ + (ρ/2) ∑ᵢ wᵢ` and under
`eq:transfer-W3`,
`D_L ≤ (L³ - 1) log(2π/(q²n)) + K_L + D^mat + 1`, `D^mat = L³ log z_{r,n} - log z_{r,Ln}`. -/
theorem partitionDefect_chamberPartition_le {L n : ℕ} [NeZero L] [NeZero n] (hL : 5 ≤ L)
    (hn : 2 ≤ n) (hw : ∀ i, w i ≠ 0) (hw0 : 0 ≤ w 0) (hw3 : 0 ≤ w (Fin.last 3)) (hρ : |ρ| < 1)
    (μ : ℝ) {q e : ℝ} (hq : 0 < q) (he : 0 < e) (he3 : e ≤ 1 / 3)
    (hW3 : 6 * (8 * (L : ℝ) ^ 3) * (q ^ 2 * n) * Real.log (1 / e) ≤ π ^ 2) :
    partitionDefect L (chamberPartition n q pauli w ρ (μ + ρ / 2 * ∑ i, w i))
        (chamberPartition (L * n) q pauli w ρ (μ + ρ / 2 * ∑ i, w i)) ≤
      ((L : ℝ) ^ 3 - 1) * Real.log (2 * π / (q ^ 2 * n)) + reducedLogDetScaleConst L +
        matterDefect L (matterPartition n q pauli w ρ (μ + ρ / 2 * ∑ i, w i))
          (matterPartition (L * n) q pauli w ρ (μ + ρ / 2 * ∑ i, w i)) + 1 := by
  set M := μ + ρ / 2 * ∑ i, w i
  have hρ2 : ρ ^ 2 ≠ 1 := by
    intro h
    have := abs_lt.1 hρ
    nlinarith
  have hσσ := pauli_mul_add_pauli_mul
  have hr : 0 < 2 * π / q := div_pos (mul_pos two_pos pi_pos) hq
  obtain ⟨-, htail8, hflux⟩ := fluxTail_bounds (L := L) (n := n) hL hq he he3 hW3
  have hZn := chamberPartition_eq_photon_mul_matter_div_zeroFluxProbability n hq hσσ hw hρ2 M
  have hZLn := chamberPartition_eq_photon_mul_matter_div_zeroFluxProbability (L * n) hq hσσ hw
    hρ2 M
  -- the zero-flux probabilities
  have hP : ∀ (m : ℕ) [NeZero m], 0 < zeroFluxProbability
      (chamberLaw (cubicProjHom fun _ : Fin 3 ↦ m) pauli w ρ M
        (cubicBackground (fun _ : Fin 3 ↦ m) 1) (2 * π / q)) ∧
      zeroFluxProbability (chamberLaw (cubicProjHom fun _ : Fin 3 ↦ m) pauli w ρ M
        (cubicBackground (fun _ : Fin 3 ↦ m) 1) (2 * π / q)) ≤ 1 := by
    intro m _
    have hZ0 := zeroFluxChamberPartition_pos m hq hσσ hw hρ2 M
    have hZ : 0 < chamberPartition m q pauli w ρ M := by
      rw [chamberPartition_eq_integral]
      exact integral_photonFermionWeight_pos _ _ _ _ _ _ hr hσσ hw hρ2
    have := isProbabilityMeasure_chamberLaw (cubicProjHom fun _ : Fin 3 ↦ m) pauli w ρ M
      (cubicBackground (fun _ : Fin 3 ↦ m) 1) hr hσσ hw hρ2
    refine ⟨?_, ?_⟩
    · rw [zeroFluxProbability_chamberLaw_eq_div]
      exact div_pos hZ0 hZ
    · rw [zeroFluxProbability]
      exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one)
  have hPn := chamberLaw_one_sub_zeroFluxProbability_le_fluxGaussianTail n hn hq isHermitian_pauli
    hσσ hw hw0 hw3 hρ M
  rw [fluxSectorProbability_zero] at hPn
  have hdef := partitionDefect_le (j := L) (photonPartition_pos n hq).ne'
    (photonPartition_pos (L * n) hq).ne' (matterPartition_pos n hq hσσ hw hρ2 M).ne'
    (matterPartition_pos (L * n) hq hσσ hw hρ2 M).ne' (hP n).1.ne' (hP (L * n)).1 hZn hZLn
    (photonDefect_le_reducedLogDetScaleConst n L hq) le_rfl
    (htail8.trans (by norm_num)) (by linarith) (hP (L * n)).2
  linarith

/-! ### The transferred Wick bounds -/

/-- **The transfer exponent** `δ = D_L / ((L - 1)³ N_*)`, `N_* = 8L³` ([VT] L937–942): the
two-volume defect of the chamber partition functions on `(ℤ/n)³` and `(ℤ/Ln)³` per cell. -/
def referenceTransferExponent (n L : ℕ) [NeZero n] [NeZero L] (w : Fin 4 → ℝ) (ρ μ q : ℝ) :
    ℝ :=
  partitionDefect L (chamberPartition n q pauli w ρ (μ + ρ / 2 * ∑ i, w i))
    (chamberPartition (L * n) q pauli w ρ (μ + ρ / 2 * ∑ i, w i)) /
      (((L : ℝ) - 1) ^ 3 * (8 * (L : ℝ) ^ 3))

/-- The moment part of `M_k` ([VT] `eq:transfer-Wick-data`): `600 N² v² e⁻⁴` for `k = 4`,
`12 N v e⁻²` for `k = 2` (`0` otherwise), from `‖H_k(X; v)‖_{2N} ≤ M_k - |c_k|`. -/
def wickMoment (N v e : ℝ) : ℕ → ℝ
  | 2 => 12 * N * v * e⁻¹ ^ 2
  | 4 => 600 * N ^ 2 * v ^ 2 * e⁻¹ ^ 4
  | _ => 0

/-- **The transferred Wick bound** `u_k = e^δ (Θ_k⁽⁰⁾ + 2e⁶ M_k)`, `M_k = wickMoment + |c|`
([VT] `eq:transfer-Wick-data`, L953–965), on the reference tori `(ℤ/n)³`, `(ℤ/Ln)³` with
`(2L)³` cells of side `pη/2`. -/
def referenceWickBound (n p L : ℕ) [NeZero n] [NeZero L] (w : Fin 4 → ℝ) (ρ μ q η e c : ℝ)
    (v : ProbeSpace) (β : Fin 3 → Fin 3 → ProbeSpace → ℝ) (k : ℕ) : ℝ :=
  Real.exp (referenceTransferExponent n L w ρ μ q) *
    (referenceRoot n p L w ρ μ q η e c v β k +
      2 * e ^ 6 * (wickMoment (8 * (L : ℝ) ^ 3) (latticeVariance η β) e k + |c|))

/-- `C_Γ = (2π)^{a_L/N_*} exp((K_L + C_mat + 1)/((L - 1)³ N_*))` ([VT] L1219–1221), with
`a_L/N_* = orderedTransferLoss L / 2`. -/
def referenceGammaConst (L : ℕ) (Cmat : ℝ) : ℝ :=
  (2 * π) ^ (orderedTransferLoss L / 2) *
    Real.exp ((reducedLogDetScaleConst L + Cmat + 1) / (((L : ℝ) - 1) ^ 3 * (8 * (L : ℝ) ^ 3)))

/-- **The transfer constant** `C_U` ([VT] `eq:transfer-CU`, L1247–1254), with a bound `S` of the
probe variance `v_η` in place of `s_β²`; the entry `60 s_β⁴` of [VT] serves the smooth-test
cumulant `eq:transfer-smooth-cumulant` and is not needed for `eq:transfer-small-Wick`. -/
def referenceTransferConst (L : ℕ) (Cmat Cref S : ℝ) : ℝ :=
  max (referenceGammaConst L Cmat * (Cref + 1200 * (8 * (L : ℝ) ^ 3) ^ 2 * S ^ 2 + 2 * Cref ^ 2))
    (max (referenceGammaConst L Cmat * (Cref + 2 * (12 * (8 * (L : ℝ) ^ 3) * S + Cref) *
      (1 + Cref))) Cref)

theorem orderedTransferLoss_nonneg {L : ℕ} (hL : 2 ≤ L) : 0 ≤ orderedTransferLoss L := by
  have hL' : (2 : ℝ) ≤ L := by exact_mod_cast hL
  have h1 : (0 : ℝ) ≤ (L : ℝ) ^ 3 - 1 := by
    have : (1 : ℝ) ≤ (L : ℝ) ^ 3 := one_le_pow₀ (by linarith)
    linarith
  have h2 : (0 : ℝ) < (L : ℝ) - 1 := by linarith
  rw [orderedTransferLoss]
  positivity

/-- **The normalization loses only `e^{-2a_L/N_*}`** ([VT] `eq:transfer-delta`,
`eq:transfer-Gamma-loss`, L1000–1015, L1223–1226): at the charge `q = e√η` on the reference
torus of physical side `R = nη ≥ 1`, under `eq:transfer-W3` and `D^mat ≤ C_mat`,
`e^δ ≤ C_Γ e^{-2a_L/N_*}`. -/
theorem exp_referenceTransferExponent_le {L n : ℕ} [NeZero L] [NeZero n] (hL : 5 ≤ L)
    (hn : 2 ≤ n) (hw : ∀ i, w i ≠ 0) (hw0 : 0 ≤ w 0) (hw3 : 0 ≤ w (Fin.last 3)) (hρ : |ρ| < 1)
    (μ : ℝ) {e η : ℝ} (he : 0 < e) (he3 : e ≤ 1 / 3) (hη : 0 < η) (hR : 1 ≤ n * η)
    (hW3 : 6 * (8 * (L : ℝ) ^ 3) * (e ^ 2 * (n * η)) * Real.log (1 / e) ≤ π ^ 2) {Cmat : ℝ}
    (hmat : matterDefect L (matterPartition n (e * √η) pauli w ρ (μ + ρ / 2 * ∑ i, w i))
      (matterPartition (L * n) (e * √η) pauli w ρ (μ + ρ / 2 * ∑ i, w i)) ≤ Cmat) :
    Real.exp (referenceTransferExponent n L w ρ μ (e * √η)) ≤
      referenceGammaConst L Cmat * e ^ (-orderedTransferLoss L) := by
  have hq : 0 < e * √η := mul_pos he (Real.sqrt_pos.2 hη)
  have hqn : (e * √η) ^ 2 * n = e ^ 2 * (n * η) := by
    rw [mul_pow, Real.sq_sqrt hη.le]; ring
  have hD := partitionDefect_chamberPartition_le hL hn hw hw0 hw3 hρ μ hq he he3
    (by rwa [hqn])
  rw [hqn] at hD
  have hL2 : (2 : ℝ) ≤ L := by exact_mod_cast (by omega : 2 ≤ L)
  have hden : 0 < ((L : ℝ) - 1) ^ 3 * (8 * (L : ℝ) ^ 3) := by
    have : (0 : ℝ) < (L : ℝ) - 1 := by linarith
    positivity
  have hL3 : (0 : ℝ) ≤ (L : ℝ) ^ 3 - 1 := by
    have : (1 : ℝ) ≤ (L : ℝ) ^ 3 := one_le_pow₀ (by linarith)
    linarith
  -- `log(2π/(e²R)) ≤ log 2π - 2 log e`
  have hlog : Real.log (2 * π / (e ^ 2 * (n * η))) ≤ Real.log (2 * π) - 2 * Real.log e := by
    have h1 : Real.log (2 * π / (e ^ 2 * (n * η))) =
        Real.log (2 * π) - (2 * Real.log e + Real.log (n * η)) := by
      rw [Real.log_div (by positivity) (by positivity),
        Real.log_mul (x := e ^ 2) (y := n * η) (by positivity) (by positivity), Real.log_pow]
      push_cast
      ring
    have : 0 ≤ Real.log (n * η) := Real.log_nonneg hR
    rw [h1]
    linarith
  have hnum : partitionDefect L (chamberPartition n (e * √η) pauli w ρ (μ + ρ / 2 * ∑ i, w i))
      (chamberPartition (L * n) (e * √η) pauli w ρ (μ + ρ / 2 * ∑ i, w i)) ≤
        ((L : ℝ) ^ 3 - 1) * (Real.log (2 * π) - 2 * Real.log e) +
          (reducedLogDetScaleConst L + Cmat + 1) := by
    have h1 := mul_le_mul_of_nonneg_left hlog hL3
    linarith
  have hA : orderedTransferLoss L / 2 =
      ((L : ℝ) ^ 3 - 1) / (((L : ℝ) - 1) ^ 3 * (8 * (L : ℝ) ^ 3)) := by
    rw [orderedTransferLoss]
    field_simp
  have hδ : referenceTransferExponent n L w ρ μ (e * √η) ≤
      orderedTransferLoss L / 2 * (Real.log (2 * π) - 2 * Real.log e) +
        (reducedLogDetScaleConst L + Cmat + 1) / (((L : ℝ) - 1) ^ 3 * (8 * (L : ℝ) ^ 3)) := by
    have hfrac : orderedTransferLoss L / 2 * (Real.log (2 * π) - 2 * Real.log e) +
        (reducedLogDetScaleConst L + Cmat + 1) / (((L : ℝ) - 1) ^ 3 * (8 * (L : ℝ) ^ 3)) =
          (((L : ℝ) ^ 3 - 1) * (Real.log (2 * π) - 2 * Real.log e) +
            (reducedLogDetScaleConst L + Cmat + 1)) /
              (((L : ℝ) - 1) ^ 3 * (8 * (L : ℝ) ^ 3)) := by
      rw [hA, div_mul_eq_mul_div, ← add_div]
    rw [hfrac, referenceTransferExponent]
    exact div_le_div_of_nonneg_right hnum hden.le
  calc Real.exp (referenceTransferExponent n L w ρ μ (e * √η))
      ≤ Real.exp (orderedTransferLoss L / 2 * (Real.log (2 * π) - 2 * Real.log e) +
        (reducedLogDetScaleConst L + Cmat + 1) / (((L : ℝ) - 1) ^ 3 * (8 * (L : ℝ) ^ 3))) :=
        Real.exp_le_exp.2 hδ
    _ = referenceGammaConst L Cmat * e ^ (-orderedTransferLoss L) := by
        rw [referenceGammaConst, Real.rpow_def_of_pos (by positivity),
          Real.rpow_def_of_pos he, show orderedTransferLoss L / 2 *
            (Real.log (2 * π) - 2 * Real.log e) = Real.log (2 * π) * (orderedTransferLoss L / 2) +
              Real.log e * -orderedTransferLoss L by ring, Real.exp_add, Real.exp_add]
        ring

/-- **[VT] Theorem A (8)** (`eq:vtm-main-errors`; Proposition 6.1, `eq:transfer-small-Wick`,
L1180–1258): fix the reference tori `(ℤ/n)³`, `(ℤ/Ln)³` (`n` the reference side `n_*`, `2L` cells
of side `pη/2` per direction), the charge `0 < e ≤ 1/3` at mesh `η` (lattice charge `q = e√η`,
physical side `R = nη ≥ 1`) under `eq:transfer-W3`, and the reference hypotheses (ii) of [VT]
Theorem A: `D^mat ≤ C_mat`, `Θ_4⁽⁰⁾ ≤ C_ref e^𝔢`, `(1 + |c_2|) Θ_2⁽⁰⁾ ≤ C_ref e^𝔢`,
`|c_2| + |c_4|^{1/2} ≤ C_ref`, `|c_4 - 3c_2² - b| ≤ C_ref(e + η^{1/4})`, with `𝔢 ≤ 1`
(`σ = 𝔢 - 2a_L/N_*`; its positivity, [VT] (ii), is not needed for these bounds, only for their
smallness), and a bound `v_η ≤ S` of the probe variance. Then the transferred
bounds `u_k = referenceWickBound … k` satisfy
`u_4 ≤ C_U e^σ`, `(1 + |c_2|) u_2 ≤ C_U e^σ`, `|c_4 - 3c_2² - b| ≤ C_U(e^σ + η^{1/4})`,
with `C_U = referenceTransferConst L C_mat C_ref S`, independent of `e`, `η`, the placement and
the outer volume. The coefficients `c_k` are arbitrary reals here; [VT] takes the free
coefficients `referenceFreeCoeff`. -/
theorem referenceWickBound_le {L n : ℕ} [NeZero L] [NeZero n] (p : ℕ) (hL : 5 ≤ L)
    (hn : 2 ≤ n) (hw : ∀ i, w i ≠ 0) (hw0 : 0 ≤ w 0) (hw3 : 0 ≤ w (Fin.last 3)) (hρ : |ρ| < 1)
    (μ : ℝ) {e η : ℝ} (he : 0 < e) (he3 : e ≤ 1 / 3) (hη : 0 < η) (hR : 1 ≤ n * η)
    (hW3 : 6 * (8 * (L : ℝ) ^ 3) * (e ^ 2 * (n * η)) * Real.log (1 / e) ≤ π ^ 2)
    {𝔢 : ℝ} (h𝔢 : 𝔢 ≤ 1) {Cmat Cref S : ℝ}
    (v : ProbeSpace) (β : Fin 3 → Fin 3 → ProbeSpace → ℝ) {c₂ c₄ b : ℝ}
    (hmat : matterDefect L (matterPartition n (e * √η) pauli w ρ (μ + ρ / 2 * ∑ i, w i))
      (matterPartition (L * n) (e * √η) pauli w ρ (μ + ρ / 2 * ∑ i, w i)) ≤ Cmat)
    (hΘ₄ : referenceRoot n p L w ρ μ (e * √η) η e c₄ v β 4 ≤ Cref * e ^ 𝔢)
    (hΘ₂ : (1 + |c₂|) * referenceRoot n p L w ρ μ (e * √η) η e c₂ v β 2 ≤ Cref * e ^ 𝔢)
    (hc : |c₂| + √|c₄| ≤ Cref) (hcb : |c₄ - 3 * c₂ ^ 2 - b| ≤ Cref * (e + η ^ (1 / 4 : ℝ)))
    (hv0 : 0 ≤ latticeVariance η β) (hv : latticeVariance η β ≤ S) :
    referenceWickBound n p L w ρ μ (e * √η) η e c₄ v β 4 ≤
        referenceTransferConst L Cmat Cref S * e ^ (𝔢 - orderedTransferLoss L) ∧
      (1 + |c₂|) * referenceWickBound n p L w ρ μ (e * √η) η e c₂ v β 2 ≤
        referenceTransferConst L Cmat Cref S * e ^ (𝔢 - orderedTransferLoss L) ∧
      |c₄ - 3 * c₂ ^ 2 - b| ≤
        referenceTransferConst L Cmat Cref S * (e ^ (𝔢 - orderedTransferLoss L) +
          η ^ (1 / 4 : ℝ)) := by
  set ℓ := orderedTransferLoss L
  set N : ℝ := 8 * (L : ℝ) ^ 3
  set vη := latticeVariance η β
  set CΓ := referenceGammaConst L Cmat
  have he1 : e ≤ 1 := by linarith
  have hℓ0 : 0 ≤ ℓ := orderedTransferLoss_nonneg (L := L) (by omega)
  have hCΓ : 0 ≤ CΓ := by
    simp only [CΓ, referenceGammaConst]
    exact mul_nonneg (Real.rpow_nonneg (by positivity) _) (Real.exp_pos _).le
  have hCref : 0 ≤ Cref := le_trans (by positivity) hc
  have hc₂ : |c₂| ≤ Cref := by linarith [Real.sqrt_nonneg |c₄|]
  have hc₄ : |c₄| ≤ Cref ^ 2 := by
    have h1 : √|c₄| ≤ Cref := by linarith [abs_nonneg c₂]
    calc |c₄| = √|c₄| ^ 2 := (Real.sq_sqrt (abs_nonneg _)).symm
      _ ≤ Cref ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) h1 2
  have hS : 0 ≤ S := hv0.trans hv
  have hN : 0 ≤ N := by positivity
  -- powers of `e` below `e^𝔢`
  have hpow : ∀ k : ℕ, 1 ≤ k → e ^ k ≤ e ^ 𝔢 := fun k hk ↦ by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_ge he he1 (by
      have : (1 : ℝ) ≤ k := by exact_mod_cast hk
      linarith)
  have he𝔢 : 0 ≤ e ^ 𝔢 := Real.rpow_nonneg he.le _
  have hΓ := exp_referenceTransferExponent_le hL hn hw hw0 hw3 hρ μ he he3 hη hR hW3 hmat
  have hmul : ∀ T : ℝ, 0 ≤ T → ∀ A : ℝ, T ≤ A * e ^ 𝔢 →
      Real.exp (referenceTransferExponent n L w ρ μ (e * √η)) * T ≤ CΓ * A * e ^ (𝔢 - ℓ) := by
    intro T hT A hTA
    calc Real.exp (referenceTransferExponent n L w ρ μ (e * √η)) * T
        ≤ CΓ * e ^ (-ℓ) * T := mul_le_mul_of_nonneg_right hΓ hT
      _ ≤ CΓ * e ^ (-ℓ) * (A * e ^ 𝔢) :=
          mul_le_mul_of_nonneg_left hTA (mul_nonneg hCΓ (Real.rpow_nonneg he.le _))
      _ = CΓ * A * e ^ (𝔢 - ℓ) := by
          rw [sub_eq_add_neg, Real.rpow_add he]; ring
  have hΘ0 : ∀ c k, 0 ≤ referenceRoot n p L w ρ μ (e * √η) η e c v β k :=
    fun c k ↦ referenceRoot_nonneg _ _ _ _ _ _ _ _ _ _ _ _ _
  refine ⟨?_, ?_, ?_⟩
  · -- `T_4 = Θ_4 + 1200 N² v² e² + 2 e⁶ |c_4| ≤ (C_ref + 1200 N² S² + 2 C_ref²) e^𝔢`
    have hT : referenceRoot n p L w ρ μ (e * √η) η e c₄ v β 4 +
        2 * e ^ 6 * (wickMoment N vη e 4 + |c₄|) ≤
          (Cref + 1200 * N ^ 2 * S ^ 2 + 2 * Cref ^ 2) * e ^ 𝔢 := by
      have hid : 2 * e ^ 6 * (wickMoment N vη e 4 + |c₄|) =
          1200 * N ^ 2 * vη ^ 2 * e ^ 2 + 2 * e ^ 6 * |c₄| := by
        simp only [wickMoment]
        field_simp
        ring
      rw [hid]
      have h1 : N ^ 2 * vη ^ 2 ≤ N ^ 2 * S ^ 2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hv0 hv 2) (sq_nonneg _)
      have h2 := hpow 2 (by norm_num)
      have h6 := hpow 6 (by norm_num)
      have he2 : 0 ≤ e ^ 2 := by positivity
      have he6 : 0 ≤ e ^ 6 := by positivity
      nlinarith [mul_le_mul h1 h2 he2 (by positivity), mul_le_mul hc₄ h6 he6 (by positivity)]
    refine (hmul _ (add_nonneg (hΘ0 _ _) (by
      simp only [wickMoment]; positivity)) _ hT).trans ?_
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg he.le _)
  · -- `(1 + |c_2|) T_2 ≤ (C_ref + 2(12 N S + C_ref)(1 + C_ref)) e^𝔢`
    have hT : (1 + |c₂|) * (referenceRoot n p L w ρ μ (e * √η) η e c₂ v β 2 +
        2 * e ^ 6 * (wickMoment N vη e 2 + |c₂|)) ≤
          (Cref + 2 * (12 * N * S + Cref) * (1 + Cref)) * e ^ 𝔢 := by
      have hid : 2 * e ^ 6 * (wickMoment N vη e 2 + |c₂|) =
          24 * N * vη * e ^ 4 + 2 * e ^ 6 * |c₂| := by
        simp only [wickMoment]
        field_simp
        ring
      rw [hid, mul_add]
      have h4 := hpow 4 (by norm_num)
      have h6 := hpow 6 (by norm_num)
      have hX : 24 * N * vη * e ^ 4 + 2 * e ^ 6 * |c₂| ≤ (24 * N * S + 2 * Cref) * e ^ 𝔢 := by
        have a1 : N * vη * e ^ 4 ≤ N * S * e ^ 𝔢 :=
          mul_le_mul (mul_le_mul_of_nonneg_left hv hN) h4 (by positivity) (by positivity)
        have a2 : e ^ 6 * |c₂| ≤ e ^ 𝔢 * Cref :=
          mul_le_mul h6 hc₂ (abs_nonneg _) he𝔢
        nlinarith
      have hX0 : 0 ≤ 24 * N * vη * e ^ 4 + 2 * e ^ 6 * |c₂| := by positivity
      have h1c : 1 + |c₂| ≤ 1 + Cref := by linarith
      have hY : (1 + |c₂|) * (24 * N * vη * e ^ 4 + 2 * e ^ 6 * |c₂|) ≤
          (1 + Cref) * ((24 * N * S + 2 * Cref) * e ^ 𝔢) :=
        mul_le_mul h1c hX hX0 (by linarith)
      nlinarith
    have hT0 : 0 ≤ (1 + |c₂|) * (referenceRoot n p L w ρ μ (e * √η) η e c₂ v β 2 +
        2 * e ^ 6 * (wickMoment N vη e 2 + |c₂|)) := by
      have := hΘ0 c₂ 2
      simp only [wickMoment]
      positivity
    have h := hmul _ hT0 _ hT
    rw [referenceWickBound]
    calc (1 + |c₂|) * (Real.exp (referenceTransferExponent n L w ρ μ (e * √η)) *
          (referenceRoot n p L w ρ μ (e * √η) η e c₂ v β 2 +
            2 * e ^ 6 * (wickMoment (8 * (L : ℝ) ^ 3) (latticeVariance η β) e 2 + |c₂|)))
        = Real.exp (referenceTransferExponent n L w ρ μ (e * √η)) *
          ((1 + |c₂|) * (referenceRoot n p L w ρ μ (e * √η) η e c₂ v β 2 +
            2 * e ^ 6 * (wickMoment N vη e 2 + |c₂|))) := by ring
      _ ≤ CΓ * (Cref + 2 * (12 * N * S + Cref) * (1 + Cref)) * e ^ (𝔢 - ℓ) := h
      _ ≤ referenceTransferConst L Cmat Cref S * e ^ (𝔢 - ℓ) :=
          mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _))
            (Real.rpow_nonneg he.le _)
  · -- `C_ref (e + η^{1/4}) ≤ C_U (e^σ + η^{1/4})`
    have hσ1 : 𝔢 - ℓ ≤ 1 := by linarith
    have hee : e ≤ e ^ (𝔢 - ℓ) := by
      have := Real.rpow_le_rpow_of_exponent_ge he he1 hσ1
      rwa [Real.rpow_one] at this
    have hCU : Cref ≤ referenceTransferConst L Cmat Cref S :=
      (le_max_right _ _).trans (le_max_right _ _)
    have hη4 : 0 ≤ η ^ (1 / 4 : ℝ) := Real.rpow_nonneg hη.le _
    refine hcb.trans (mul_le_mul hCU (by linarith) (by positivity) (hCref.trans hCU))

end AbelianGauge
