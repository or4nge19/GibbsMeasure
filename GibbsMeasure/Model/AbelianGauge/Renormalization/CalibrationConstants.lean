/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.PhotonDomainPreservation
public import GibbsMeasure.Model.AbelianGauge.Renormalization.Constants
public import GibbsMeasure.Mathlib.Analysis.PSeries.LatticeExp
public import GibbsMeasure.Mathlib.Analysis.Matrix.CommonRate
public import Mathlib.Analysis.SpecialFunctions.Log.PosLog
public import GibbsMeasure.Mathlib.Analysis.Fourier.AddCircleMulti.PolystripOscillation

/-!
# The calibration of the primitive and terminal bounds

[QED3] §`sec:ordered-constants`, "Calibration of the primitive and terminal bounds" (QED3.tex
31a47c5 L20948–21047), at the source's `b = 1`, `b_- = 1 - L⁻¹`, `b_+ = 1` (L20963), `α₀ = 1/54`
and `c_X = 54`. The constants are data (their printed formulas); each is consumed by a theorem
stating the source's claim about it.

* `latticeExpSum` (`c(γ) = ∑_{z ∈ ℤ³} e^{-γ|z|_∞}`, L20958–20959): finite and `≥ 1` for `γ > 0`
  (`summable_latticeExpSum`, `one_le_latticeExpSum`).
* `coarseResolventConst` (`C_By`), `coarseGammaConst` (`C_Γ`), `fermionCalibConst₁` (`C_1`),
  `fermionCalibConst` (`C^F`) (L20965–20984, eq:constants-fermion-calibration): the walk and
  coarse-family rows are bounded by `C^F` (`fermionRows_le_fermionCalibConst`, L20985–20989), as
  are the unweakened all-pair field bound `608 e a'` and the level-zero constant `4`
  (`mul_le_fermionCalibConst`, `four_le_fermionCalibConst`, L20994–20997).
* `photonCalibConst` (`C^P`, L21001), `determinantCalibConst` (`C_d`, L21016–21018),
  `sliceSumConst` (`c_C`, L21015): `C_d` is the determinant constant of
  `exists_chargeCeiling_localDeterminantExpansion_add_seam_forall_level`
  (`determinantCalibConst_eq`); `c_C` is the slice bound of
  `sum_abs_sliceCoordinate_mul_sliceBasis_apply_le_fin_three`; both enter the running inventory.
* `boundaryDecayConst` (`c_bd`), `responseScaleConst` (`𝒮`), `terminalCalibConst` (`C_0`)
  (eq:constants-terminal-calibration L21028–21035, L21045): `C_0² ≥ C_K = 226 𝒮²` (L21036,
  `responseConst_le_sq_terminalCalibConst`) and `C_0 ≥ 1` (L21041, `one_le_terminalCalibConst`).
* `tailThreshold` (`V(A, d, λ; b)`, eq:constants-tail-threshold L21066–21075) with
  eq:constants-tail-bound (L21076–21080): `tailBound_of_tailThreshold_le` (the printed chain, for
  `A_i ≥ 0`) and `sum_mul_rpow_mul_exp_le_of_tailThreshold_le` (any sign of `A_i`), from
  `Real.log_le_sqrt` (`CommonRate`), `rpow_mul_exp_neg_le_exp_half` and
  `mul_exp_neg_half_le_div`.
* `runningChargeThreshold`: **the printed `V₀`** (L21143–21146), the maximum of `15`, `√(10L)`,
  `9` and the tail thresholds of the 26 conditions of eq:constants-running-inventory
  (L21092–21120); `runningInventory_of_runningChargeThreshold_le`: **every `v ≥ V₀` satisfies the
  26 conditions and the three restrictions (L21138–21142)**, with the coefficients as arguments
  (`exists_calibratedOrderedConstants` takes them at the calibrated `C_w`, `c_γ`, `c_C`, `C_T`,
  `C_B`, `C_V`, `C_d`).
* `superlinearTail_le`, `twistTail_le` (L21181–21202) and `exists_terminalInventory_calibrated`:
  **the terminal-charge inventory eq:constants-terminal-inventory (L21151–21212) at the
  calibrated `C_0`**, with the printed superlinear and twist tails (the older list's
  `C_Σ e^{-v} ≤ 1`, `v ≥ 2/(γ_Σ M)` do not imply the twist tail).

* `smallConnectionConst` (`C_V = 2e(42 + 6b)`, L7167), `kernelSumConst` (`c_γ`, L21021–21022,
  `one_le_kernelSumConst`; it bounds the two kernel sums of L6228–6235:
  `sum_exp_neg_mul_setTorusSupDist_sliceBasisSites_le_kernelSumConst`,
  `sum_exp_neg_mul_setTorusSupDist_link_le_kernelSumConst` and the site form
  `sum_exp_neg_mul_norm_valMinAbs_site_le_kernelSumConst`), `photonBondDecayConst` (the photon
  section's `c_bd`, L5942) and `photonLocalConst` (`C_B`, L5962–5964): the remaining
  coefficients of the running inventory, consumed by `exists_calibratedOrderedConstants`
  (`OrderedChoice`). `C_T` is `AffineSignedPerm.reconstructionRowConstant L (1 - L⁻¹)`.

* `wFieldRowConst` (`C_W = 28 C_w² c_γ`, L11781): eq:rgnl-W-bound at it
  (`sum_norm_mul_le_wFieldRowConst`) and its hypothesis `C_w c_γ ≥ 1` at the calibrated constants
  (`one_le_topConst_mul_kernelSumConst`).
* `enlargedDerivConst` (`C_K' = 1328 𝒮²`), `legDerivConst` (`C_H = 203 M (C^F)²`),
  `insertionConst` (`C_V^ins = 10³ C_H² s_F⁴ K_pol`) (L21045–21056, L18532–18533):
  `blockMajorantNorm_terminalCoarseMapsDeriv_le_enlargedDerivConst`, `legDerivConst_bounds` (the
  leg and mixed coefficients at `C^F`), `insertionConst_eq` (the calibration's form). The
  insertion bounds eq:interacting-differentiated-norms are owed.
* `polymerSumConst` (`c_κ`, L14826–14828): `one_le_polymerSumConst`, `polymerSumConst_le_count₀`
  (`1 ≤ c_κ ≤ K_pol`, L21042).
* `freePressureError` (`ε₅`, L14539–14543), `twistDetConst` (`C_D`, L14794), `twistPenaltyRate`
  (`γ_Σ`), `twistPenaltyConst` (`C_Σ`) (L14805–14810): `two_mul_freePressureError_le` and the
  triangle step `abs_sub_le_twistPenaltyConst`. The coarse Fourier bound
  `|log R^tw_θ| ≤ C_D ℓ² e^{-c_τ ℓ}` and the identification of `g_1`, `c_τ`, `C_6`, `κ_{(0)}`
  with carrier objects are owed.
-/

@[expose] public section

noncomputable section

open Real

namespace AbelianGauge

/-! ### Lattice exponential sums -/

/-- **The lattice exponential sum** `c(γ) = ∑_{z ∈ ℤ³} exp(-γ|z|_∞)` (QED3.tex 31a47c5
L20958–20959). -/
def latticeExpSum (γ : ℝ) : ℝ :=
  ∑' n : Fin 3 → ℤ, Real.exp (-(γ * ‖n‖))

/-- `c(γ)` is a convergent sum for `γ > 0` (L20958–20959: "finite for `γ > 0`"). -/
theorem summable_latticeExpSum {γ : ℝ} (hγ : 0 < γ) :
    Summable fun n : Fin 3 → ℤ ↦ Real.exp (-(γ * ‖n‖)) :=
  summable_exp_neg_mul_norm_int hγ

/-- `c(γ) ≥ 1` for `γ > 0`: the term at `z = 0` is `1`. -/
theorem one_le_latticeExpSum {γ : ℝ} (hγ : 0 < γ) : 1 ≤ latticeExpSum γ := by
  have h := (summable_latticeExpSum hγ).le_tsum 0 fun n _ ↦ (Real.exp_pos _).le
  simpa [latticeExpSum] using h

/-! ### The fermion calibration -/

/-- **The coarse-resolvent constant** `C_By = (1 + 2e)√2 max(1, b_-⁻¹)`, `b_- = 1 - L⁻¹`
(QED3.tex 31a47c5 L20965–20967). -/
def coarseResolventConst (L : ℕ) : ℝ :=
  (1 + 2 * Real.exp 1) * √2 * max 1 (1 - (L : ℝ)⁻¹)⁻¹

/-- **The coarse covariance constant** `C_Γ = 2(1 + 2e)/b_- + 128 e (1 + 2e)² a'` of
eq:weakened-Gamma-bound (QED3.tex 31a47c5 L20969–20973). -/
def coarseGammaConst (L : ℕ) (a' : ℝ) : ℝ :=
  2 * (1 + 2 * Real.exp 1) / (1 - (L : ℝ)⁻¹) +
    128 * Real.exp 1 * (1 + 2 * Real.exp 1) ^ 2 * a'

/-- **`C_1`** of eq:constants-fermion-calibration (QED3.tex 31a47c5 L20976–20979) at `b = 1`:
`max{304 e a' M^{27α₀}, C_Γ M^{27α₀}, 32 e a' e^{27κ'}}`. -/
def fermionCalibConst₁ (L : ℕ) (a' κ' M : ℝ) : ℝ :=
  max (304 * Real.exp 1 * a' * M ^ (27 / 54 : ℝ))
    (max (coarseGammaConst L a' * M ^ (27 / 54 : ℝ)) (32 * Real.exp 1 * a' * Real.exp (27 * κ')))

/-- **The fermion constant** `C^F = 2 max{C_1, C_By, 304 e a', C_Γ, e (32 a')²}` of
eq:constants-fermion-calibration (QED3.tex 31a47c5 L20980–20982) at `b = 1`. -/
def fermionCalibConst (L : ℕ) (a' κ' M : ℝ) : ℝ :=
  2 * max (fermionCalibConst₁ L a' κ' M) (max (coarseResolventConst L)
    (max (304 * Real.exp 1 * a') (max (coarseGammaConst L a') (Real.exp 1 * (32 * a') ^ 2))))

/-- **The unweakened all-pair field bound is below `C^F`** (QED3.tex 31a47c5 L20994–20996, at
`b = 1`): `608 e a' ≤ C^F`. -/
theorem mul_le_fermionCalibConst (L : ℕ) (a' κ' M : ℝ) :
    608 * Real.exp 1 * a' ≤ fermionCalibConst L a' κ' M := by
  have h : 304 * Real.exp 1 * a' ≤ max (fermionCalibConst₁ L a' κ' M) (max
      (coarseResolventConst L) (max (304 * Real.exp 1 * a')
        (max (coarseGammaConst L a') (Real.exp 1 * (32 * a') ^ 2)))) :=
    (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  rw [fermionCalibConst]
  linarith

/-- **The level-zero constant `4` is below `C^F`** (QED3.tex 31a47c5 L20996–20997): `C^F ≥ 2 C_By`
and `C_By ≥ (1 + 2e)√2 ≥ 2`. -/
theorem four_le_fermionCalibConst (L : ℕ) (a' κ' M : ℝ) : 4 ≤ fermionCalibConst L a' κ' M := by
  have h : coarseResolventConst L ≤ max (fermionCalibConst₁ L a' κ' M) (max
      (coarseResolventConst L) (max (304 * Real.exp 1 * a')
        (max (coarseGammaConst L a') (Real.exp 1 * (32 * a') ^ 2)))) :=
    (le_max_left _ _).trans (le_max_right _ _)
  have he : 1 ≤ Real.exp 1 := Real.one_le_exp zero_le_one
  have hs : 1 ≤ √2 := Real.one_le_sqrt.2 (by norm_num)
  have hm : 1 ≤ max 1 (1 - (L : ℝ)⁻¹)⁻¹ := le_max_left _ _
  have hB : 2 ≤ coarseResolventConst L := by
    rw [coarseResolventConst]
    have h3 : 3 ≤ 1 + 2 * Real.exp 1 := by linarith
    calc (2 : ℝ) ≤ 3 * 1 * 1 := by norm_num
      _ ≤ (1 + 2 * Real.exp 1) * √2 * max 1 (1 - (L : ℝ)⁻¹)⁻¹ := by gcongr
  rw [fermionCalibConst]
  linarith

/-- **The walk and coarse-family rows are bounded by `C^F`** (QED3.tex 31a47c5 L20985–20989):
`fermionRows_le_printedFermionConstant` at the source's `b = 1`, `r = M^{α₀}`, with the printed
`C_Γ` and `C^F`; for `C ≤ a'`, `M ≥ 1` and the rate conditions `ϑ D_c ≥ 0`,
`ϑ (D_c + 2R_π) ≤ 1`, `ϑ D_c ≤ W`, at every `b' ∈ [b_-, 1]`. The identification of the carrier's
row constant `C` with the printed `a'` (QED3.tex 31a47c5 L7151–7154) is owed (Divergences
DEF-CHAMBER-HK-PHASE), as in `fermionRows_le_printedFermionConstant`. -/
theorem fermionRows_le_fermionCalibConst {L : ℕ} (hL : 2 ≤ L) {C a' M ϑ Dc Rπ W κ' : ℝ}
    (hC : 0 ≤ C) (hCa : C ≤ a') (hM : 1 ≤ M) (hDc : 0 ≤ ϑ * Dc) (hD : ϑ * (Dc + 2 * Rπ) ≤ 1)
    (hW : ϑ * Dc ≤ W) :
    Real.exp (1 / 2) * M ^ (27 / 54 : ℝ) * (640 + 32 * π) * C ≤ fermionCalibConst L a' κ' M ∧
      ∀ b' : ℝ, 1 - (L : ℝ)⁻¹ ≤ b' → b' ≤ 1 →
        b' * Real.exp 1 * (2 ^ 6 * M ^ (27 / 54 : ℝ) * C) * Real.exp (ϑ * Dc) *
            (Real.exp W)⁻¹ ≤ fermionCalibConst L a' κ' M ∧
        2 / b' * Real.exp (ϑ * Rπ) + 1 / b' * 4 * (Real.exp 1 * (2 ^ 6 * M ^ (27 / 54 : ℝ) * C)) *
            Real.exp (ϑ * Dc) * Real.exp (ϑ * (Rπ + Rπ)) ≤ fermionCalibConst L a' κ' M := by
  have hM0 : 0 ≤ M := zero_le_one.trans hM
  have hr : 1 ≤ M ^ (1 / 54 : ℝ) := Real.one_le_rpow hM (by norm_num)
  have hr27 : (M ^ (1 / 54 : ℝ)) ^ 27 = M ^ (27 / 54 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hM0]
    norm_num
  have h := fermionRows_le_printedFermionConstant (b := 1) (CBy := coarseResolventConst L)
    (κ' := κ') hL zero_le_one le_rfl hC hCa hr hDc hD hW (coarseGammaConst L a')
    (fermionCalibConst L a' κ' M) rfl (by
      simp only [fermionCalibConst, fermionCalibConst₁, max_self, one_pow, mul_one, hr27])
  simp only [hr27, one_mul] at h
  exact h

/-! ### The photon and determinant constants -/

/-- **The photon kernel constant** `C^P = 116 C_P^{ph} M^{402α₀}` (QED3.tex 31a47c5 L21001). -/
def photonCalibConst (CPph M : ℝ) : ℝ :=
  116 * CPph * M ^ (402 / 54 : ℝ)

/-- **The slice constant** `c_C = 3 L^{9/2}` (QED3.tex 31a47c5 L21015), the bound of
`sum_abs_sliceCoordinate_mul_sliceBasis_apply_le_fin_three`. -/
def sliceSumConst (L : ℕ) : ℝ :=
  3 * (L : ℝ) ^ (9 / 2 : ℝ)

/-- **The determinant constant** `C_d = 16 c_X C_w max{(π/2) b e (1 + 2e), 2 + 58e + b e}`
(QED3.tex 31a47c5 L21016–21018) at `b = 1`, `c_X = 54`, with
`C_w = 64 K_pol max{C^F, C^P, 4 e^{2γ_w} M^{27α₀}}` (`topConst`). -/
def determinantCalibConst (CF CPph γw M : ℝ) : ℝ :=
  16 * orderedVolumeConstant * topConst CF (photonCalibConst CPph M) γw M *
    max (π / 2 * Real.exp 1 * (1 + 2 * Real.exp 1)) (2 + 58 * Real.exp 1 + Real.exp 1)

/-- `K_pol = e^{κ₀}/36 = 72^{54}/36` (QED3.tex 31a47c5 L20875). -/
theorem Polymer.count₀_eq : Polymer.count₀ = 72 ^ 54 / 36 := by
  rw [Polymer.count₀, Polymer.decay₀,
    show (54 : ℝ) * Real.log 72 = ((54 : ℕ) : ℝ) * Real.log 72 by norm_num,
    Real.exp_nat_mul, Real.exp_log (by norm_num)]

/-- **`C_d` is the constant of the determinant expansion** at the block scale `M`:
`exists_chargeCeiling_localDeterminantExpansion_add_seam_forall_level` bounds the localized
determinant terms by this display times `M³ e^{-(κ+1)|X|}`. -/
theorem determinantCalibConst_eq (CF CPph γw M : ℝ) :
    determinantCalibConst CF CPph γw M =
      16 * 54 * (64 * (72 ^ 54 / 36) * max CF
        (max (116 * CPph * M ^ (402 * (1 / 54 : ℝ)))
          (4 * Real.exp (2 * γw) * M ^ (27 * (1 / 54 : ℝ))))) *
        max (π / 2 * Real.exp 1 * (1 + 2 * Real.exp 1)) (2 + 58 * Real.exp 1 + Real.exp 1) := by
  rw [determinantCalibConst, topConst, topConst₁, photonCalibConst, Polymer.count₀_eq,
    orderedVolumeConstant, max_assoc]
  norm_num

/-! ### The terminal calibration -/

/-- `c_bd(γ) = 3 e^{3γ} c(γ)` (eq:constants-terminal-calibration, QED3.tex 31a47c5 L21033). -/
def boundaryDecayConst (γ : ℝ) : ℝ :=
  3 * Real.exp (3 * γ) * latticeExpSum γ

/-- The differentiated-response scale `𝒮 = C^F (24/γ^F)³` (QED3.tex 31a47c5 L21045). -/
def responseScaleConst (CF γF : ℝ) : ℝ :=
  CF * (24 / γF) ^ 3

/-- **The terminal constant** `C_0 = max{C_P^{ph} c_bd(γ_P), C^F, 4b_+ + 16 C^F c(γ^F),
√226 C^F (24/γ^F)³}` of eq:constants-terminal-calibration (QED3.tex 31a47c5 L21028–21035) at
`b_+ = 1`. -/
def terminalCalibConst (CPph γP CF γF : ℝ) : ℝ :=
  max (max (CPph * boundaryDecayConst γP) CF)
    (max (4 + 16 * CF * latticeExpSum γF) (√226 * responseScaleConst CF γF))

/-- **`C_0² ≥ C_K`** (QED3.tex 31a47c5 L21036): the last entry of `C_0` gives
`C_0² ≥ 226 𝒮² = C_K`, for `C^F ≥ 0`, `γ^F > 0`. -/
theorem responseConst_le_sq_terminalCalibConst (CPph γP : ℝ) {CF γF : ℝ} (hCF : 0 ≤ CF)
    (hγF : 0 < γF) :
    226 * responseScaleConst CF γF ^ 2 ≤ terminalCalibConst CPph γP CF γF ^ 2 := by
  have hS : 0 ≤ √226 * responseScaleConst CF γF :=
    mul_nonneg (Real.sqrt_nonneg _) (mul_nonneg hCF (by positivity))
  have hle : √226 * responseScaleConst CF γF ≤ terminalCalibConst CPph γP CF γF :=
    (le_max_right _ _).trans (le_max_right _ _)
  have h := pow_le_pow_left₀ hS hle 2
  rwa [mul_pow, Real.sq_sqrt (by norm_num)] at h

/-- **`C_0 ≥ 1`** (QED3.tex 31a47c5 L21041): `C_0 ≥ 4b_+ + 16 C^F c(γ^F) ≥ 4`. -/
theorem one_le_terminalCalibConst (CPph γP : ℝ) {CF γF : ℝ} (hCF : 0 ≤ CF) (hγF : 0 < γF) :
    1 ≤ terminalCalibConst CPph γP CF γF := by
  have hc := one_le_latticeExpSum hγF
  have hle : 4 + 16 * CF * latticeExpSum γF ≤ terminalCalibConst CPph γP CF γF :=
    (le_max_left _ _).trans (le_max_right _ _)
  have : 0 ≤ 16 * CF * latticeExpSum γF := by positivity
  linarith

/-! ### The explicit tail threshold -/

/-- **The explicit tail threshold** `V(A, d, λ; b) = max_i {1, (2d_i/λ_i)², (2/λ_i) log⁺(nA_i/b)}`
(eq:constants-tail-threshold, QED3.tex 31a47c5 L21066–21075) of the `n` polynomial-exponential
terms `A_i v^{d_i} e^{-λ_i v}` against the target `b` (`log⁺ = Real.posLog`, `log⁺ 0 = 0`; the
empty family has `V = 1`). -/
def tailThreshold {n : ℕ} (A d r : Fin n → ℝ) (b : ℝ) : ℝ :=
  max 1 (⨆ i, max ((2 * d i / r i) ^ 2) (2 / r i * Real.posLog (n * A i / b)))

/-- **The polynomial factor costs half the rate** (QED3.tex 31a47c5 L21076–21078): for `d ≥ 0`,
`λ > 0` and `v ≥ max{1, (2d/λ)²}`, `v^d e^{-λv} ≤ e^{-λv/2}` (`log v ≤ √v`). -/
theorem rpow_mul_exp_neg_le_exp_half {d r v : ℝ} (hd : 0 ≤ d) (hr : 0 < r) (h1 : 1 ≤ v)
    (h2 : (2 * d / r) ^ 2 ≤ v) : v ^ d * Real.exp (-r * v) ≤ Real.exp (-r * v / 2) := by
  have hv0 : 0 < v := by linarith
  have hlog := Real.log_le_sqrt hv0
  have hs : 2 * d / r ≤ √v := by
    rw [← Real.sqrt_sq (by positivity : 0 ≤ 2 * d / r)]
    exact Real.sqrt_le_sqrt h2
  rw [div_le_iff₀ hr] at hs
  have h6 : r * √v * √v = r * v := by rw [mul_assoc, Real.mul_self_sqrt hv0.le]
  have h4 := mul_le_mul_of_nonneg_left hlog hd
  have h5 := mul_le_mul_of_nonneg_right hs (Real.sqrt_nonneg v)
  rw [Real.rpow_def_of_pos hv0, ← Real.exp_add]
  exact Real.exp_le_exp.2 (by nlinarith)

/-- **The logarithmic threshold term** (QED3.tex 31a47c5 L21079–21080): for `n > 0`, `λ > 0`,
`b > 0` and `v ≥ (2/λ) log⁺(nA/b)`, `A e^{-λv/2} ≤ b/n`. -/
theorem mul_exp_neg_half_le_div {n A r b v : ℝ} (hn : 0 < n) (hr : 0 < r) (hb : 0 < b)
    (h3 : 2 / r * Real.posLog (n * A / b) ≤ v) : A * Real.exp (-r * v / 2) ≤ b / n := by
  rcases le_or_gt A 0 with hA | hA
  · exact (mul_nonpos_of_nonpos_of_nonneg hA (Real.exp_pos _).le).trans (by positivity)
  have hx : 0 < n * A / b := by positivity
  rw [div_mul_eq_mul_div, div_le_iff₀ hr] at h3
  have hlp : Real.log (n * A / b) ≤ Real.posLog (n * A / b) := le_max_right _ _
  calc A * Real.exp (-r * v / 2) ≤ A * Real.exp (-Real.log (n * A / b)) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith)) hA.le
    _ = b / n := by
        rw [Real.exp_neg, Real.exp_log hx, inv_div, mul_div_assoc', mul_comm n A,
          mul_div_mul_left _ _ hA.ne']

/-- **One term below its threshold** (QED3.tex 31a47c5 L21076–21080): for `n > 0`, `d ≥ 0`,
`λ > 0`, `b > 0` and `v ≥ max{1, (2d/λ)², (2/λ) log⁺(nA/b)}`, `A v^d e^{-λv} ≤ b/n` (for `A ≤ 0`
the left side is `≤ 0`). -/
theorem mul_rpow_mul_exp_le_div_of_le {n A d r b v : ℝ} (hn : 0 < n) (hd : 0 ≤ d) (hr : 0 < r)
    (hb : 0 < b) (h1 : 1 ≤ v) (h2 : (2 * d / r) ^ 2 ≤ v)
    (h3 : 2 / r * Real.posLog (n * A / b) ≤ v) : A * v ^ d * Real.exp (-r * v) ≤ b / n := by
  rcases le_or_gt A 0 with hA | hA
  · exact (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg hA
      (Real.rpow_nonneg (by linarith) _)) (Real.exp_pos _).le).trans (by positivity)
  calc A * v ^ d * Real.exp (-r * v) = A * (v ^ d * Real.exp (-r * v)) := by ring
    _ ≤ A * Real.exp (-r * v / 2) :=
        mul_le_mul_of_nonneg_left (rpow_mul_exp_neg_le_exp_half hd hr h1 h2) hA.le
    _ ≤ b / n := mul_exp_neg_half_le_div hn hr hb h3

/-- The three threshold terms of each member of the family are below `v ≥ V(A, d, λ; b)`. -/
theorem le_of_tailThreshold_le {n : ℕ} {A d r : Fin n → ℝ} {b v : ℝ}
    (hv : tailThreshold A d r b ≤ v) (i : Fin n) :
    1 ≤ v ∧ (2 * d i / r i) ^ 2 ≤ v ∧ 2 / r i * Real.posLog (n * A i / b) ≤ v := by
  have hi := ((le_ciSup (Set.finite_range fun i ↦ max ((2 * d i / r i) ^ 2)
    (2 / r i * Real.posLog (n * A i / b))).bddAbove i).trans (le_max_right _ _)).trans hv
  exact ⟨(le_max_left _ _).trans hv, (le_max_left _ _).trans hi, (le_max_right _ _).trans hi⟩

/-- **eq:constants-tail-bound** (QED3.tex 31a47c5 L21076–21080): for `A_i, d_i ≥ 0`, `λ_i > 0`,
`b > 0` and `v ≥ V(A, d, λ; b)`, `∑_i A_i v^{d_i} e^{-λ_i v} ≤ ∑_i A_i e^{-λ_i v/2} ≤ b`. -/
theorem tailBound_of_tailThreshold_le {n : ℕ} {A d r : Fin n → ℝ} {b v : ℝ}
    (hA : ∀ i, 0 ≤ A i) (hd : ∀ i, 0 ≤ d i) (hr : ∀ i, 0 < r i) (hb : 0 < b)
    (hv : tailThreshold A d r b ≤ v) :
    ∑ i, A i * v ^ d i * Real.exp (-r i * v) ≤ ∑ i, A i * Real.exp (-r i * v / 2) ∧
      ∑ i, A i * Real.exp (-r i * v / 2) ≤ b := by
  refine ⟨Finset.sum_le_sum fun i _ ↦ ?_, ?_⟩
  · obtain ⟨h1, h2, -⟩ := le_of_tailThreshold_le hv i
    calc A i * v ^ d i * Real.exp (-r i * v) = A i * (v ^ d i * Real.exp (-r i * v)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (rpow_mul_exp_neg_le_exp_half (hd i) (hr i) h1 h2) (hA i)
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simpa using hb.le
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  calc ∑ i, A i * Real.exp (-r i * v / 2) ≤ ∑ _i : Fin n, b / n := Finset.sum_le_sum fun i _ ↦
        mul_exp_neg_half_le_div hn' (hr i) hb (le_of_tailThreshold_le hv i).2.2
    _ = b := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp

/-- **eq:constants-tail-bound without the sign of `A`**: for `d_i ≥ 0`, `λ_i > 0`, `b > 0` and
`v ≥ V(A, d, λ; b)`, `∑_i A_i v^{d_i} e^{-λ_i v} ≤ b` for real `A_i` (`A_i ≤ 0` terms are
`≤ 0`). -/
theorem sum_mul_rpow_mul_exp_le_of_tailThreshold_le {n : ℕ} {A d r : Fin n → ℝ} {b v : ℝ}
    (hd : ∀ i, 0 ≤ d i) (hr : ∀ i, 0 < r i) (hb : 0 < b) (hv : tailThreshold A d r b ≤ v) :
    ∑ i, A i * v ^ d i * Real.exp (-r i * v) ≤ b := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simpa using hb.le
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  calc ∑ i, A i * v ^ d i * Real.exp (-r i * v) ≤ ∑ _i : Fin n, b / n :=
        Finset.sum_le_sum fun i _ ↦ by
          obtain ⟨h1, h2, h3⟩ := le_of_tailThreshold_le hv i
          exact mul_rpow_mul_exp_le_div_of_le hn' (hd i) (hr i) hb h1 h2 h3
    _ = b := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp

/-- One polynomial-exponential term at its threshold: `A v^d e^{-λv} ≤ b`. -/
theorem mul_rpow_mul_exp_le_of_tailThreshold_le {A d r b v : ℝ} (hd : 0 ≤ d) (hr : 0 < r)
    (hb : 0 < b) (hv : tailThreshold ![A] ![d] ![r] b ≤ v) :
    A * v ^ d * Real.exp (-r * v) ≤ b := by
  simpa using sum_mul_rpow_mul_exp_le_of_tailThreshold_le (A := ![A]) (d := ![d]) (r := ![r])
    (fun _ ↦ by simpa using hd) (fun _ ↦ by simpa using hr) hb hv

/-- One exponential term at its threshold: `A e^{-λv} ≤ b`. -/
theorem mul_exp_le_of_tailThreshold_le {A r b v : ℝ} (hr : 0 < r) (hb : 0 < b)
    (hv : tailThreshold ![A] ![0] ![r] b ≤ v) : A * Real.exp (-r * v) ≤ b := by
  simpa using mul_rpow_mul_exp_le_of_tailThreshold_le le_rfl hr hb hv

/-- Two polynomial-exponential terms at their threshold:
`A₁ v^{d₁} e^{-λ₁v} + A₂ v^{d₂} e^{-λ₂v} ≤ b`. -/
theorem mul_rpow_mul_exp_add_le_of_tailThreshold_le {A₁ A₂ d₁ d₂ r₁ r₂ b v : ℝ} (hd₁ : 0 ≤ d₁)
    (hd₂ : 0 ≤ d₂) (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) (hb : 0 < b)
    (hv : tailThreshold ![A₁, A₂] ![d₁, d₂] ![r₁, r₂] b ≤ v) :
    A₁ * v ^ d₁ * Real.exp (-r₁ * v) + A₂ * v ^ d₂ * Real.exp (-r₂ * v) ≤ b := by
  have h := sum_mul_rpow_mul_exp_le_of_tailThreshold_le (A := ![A₁, A₂]) (d := ![d₁, d₂])
    (r := ![r₁, r₂]) (fun i ↦ by fin_cases i <;> simpa) (fun i ↦ by fin_cases i <;> simpa) hb hv
  simpa [Fin.sum_univ_two] using h

/-! ### The printed running-charge threshold `V₀` -/

/-- An element of a list of reals is at most the `max`-fold of the list. -/
theorem le_foldr_max_of_mem {l : List ℝ} {a : ℝ} (b : ℝ) (h : a ∈ l) : a ≤ l.foldr max b := by
  induction l with
  | nil => simp at h
  | cons x l ih =>
    rcases List.mem_cons.1 h with rfl | h
    · exact le_max_left _ _
    · exact (ih h).trans (le_max_right _ _)

/-- **The printed running-charge threshold** `V₀` (QED3.tex 31a47c5 L21143–21146: "Taking the
maximum of these thresholds and the finitely many values in eq:constants-tail-threshold gives a
finite `V₀`"): the maximum of `15`, `√(10L)`, `9` (the thresholds of the three restrictions,
L21138–21142) and the tail thresholds `tailThreshold` of the 26 conditions of
eq:constants-running-inventory (L21092–21120), each condition one family at its own target, at
`p₀ = 9`, `p = 19`, with the coefficients `C_w`, `c_γ`, `c_C`, `C_T`, `C_B`, `C_V`, `a'`, `κ`,
`C_d` as arguments. -/
def runningChargeThreshold (ε : ℝ) (L : ℕ) (M Cw cγ cC CT CB CV a' κ Cd : ℝ) : ℝ :=
  List.foldr max 0 [15, √(10 * L), 9,
    tailThreshold ![1] ![9] ![ε / 4] 1,
    tailThreshold ![1] ![0] ![5 * ε / 2] (1 / 2),
    tailThreshold ![orderedFluctuationConstant] ![0] ![ε] 1,
    tailThreshold ![3 * M] ![0] ![ε] 1,
    tailThreshold ![2 * Cw ^ 2 * cγ ^ 2 * cC] ![0] ![ε / 4] 1,
    tailThreshold ![16 * orderedVolumeConstant * cγ * Cw * CT ^ 2 * M ^ 3] ![0] ![ε / 2] 1,
    tailThreshold ![96 * M ^ 3] ![0] ![1 / 4] 1,
    tailThreshold ![32 * Cw * CT] ![0] ![3 * ε / 2] 1,
    tailThreshold ![88 * M ^ 3] ![0] ![1 / 4 - 6 * ε] 1,
    tailThreshold ![112 * Cw ^ 2 * cγ] ![0] ![2 * ε] 3,
    tailThreshold ![orderedConnectedLogConstant κ] ![0] ![1 / 4 - 5 * ε] 1,
    tailThreshold ![orderedConnectedLogConstant κ * (L : ℝ) ^ 3] ![0] ![ε] 1,
    tailThreshold ![36 * orderedVolumeConstant ^ 2 * orderedKZero ^ 2] ![0] ![1 / 4 - 5 * ε] 1,
    tailThreshold ![1] ![0] ![ε] (1 / 4),
    tailThreshold ![3 * M, 3 * M] ![0, 0] ![1 / 4 + ε, 2 * ε] 1,
    tailThreshold ![1, 1] ![0, 0] ![1 / 4, ε] 1,
    tailThreshold ![160 * (L : ℝ) ^ (1 + 3 * ε / 2) * M] ![0] ![ε] 1,
    tailThreshold ![90 * orderedVolumeConstant * L * M] ![0] ![ε] 1,
    tailThreshold ![9 * M * (L : ℝ) ^ ε] ![0] ![2 * ε] 1,
    tailThreshold ![2 * M, 32 * M] ![1, 0] ![ε, ε] 1,
    tailThreshold ![8 * CB] ![19] ![3 / 4 - 3 * ε] 1,
    tailThreshold ![8] ![0] ![3 / 4 - 7 * ε / 2] 1,
    tailThreshold ![6 * L] ![0] ![ε] 1,
    tailThreshold ![4 * CV * a'] ![0] ![ε] 1,
    tailThreshold ![4, 2] ![0, 0] ![1 / 4 + 2 * ε, 3 * ε] 1,
    tailThreshold ![8 * orderedReblockingConstant * (L : ℝ) ^ 3 * Cd * M ^ 3] ![0] ![2 * ε] 1]

/-- `V₀ ≥ 15`. -/
theorem fifteen_le_runningChargeThreshold (ε : ℝ) (L : ℕ) (M Cw cγ cC CT CB CV a' κ Cd : ℝ) :
    15 ≤ runningChargeThreshold ε L M Cw cγ cC CT CB CV a' κ Cd :=
  le_foldr_max_of_mem 0 (by simp)

/-- **eq:constants-running-inventory at every `v ≥ V₀`** (QED3.tex 31a47c5 L21092–21120 with
the restrictions L21138–21142, at the printed `V₀ = runningChargeThreshold`, L21143–21146): for
`0 < ε ≤ 1/200` and every `v` at least the printed maximum, all 26 polynomial-exponential
conditions and `v^{2p₀}/2 - 7v ≥ log 12`, `v² ≥ 10L`, `v ≥ 9` (`p₀ = 9`, `p = 19`) hold, by
eq:constants-tail-bound for each condition (`sum_mul_rpow_mul_exp_le_of_tailThreshold_le`). -/
theorem runningInventory_of_runningChargeThreshold_le {ε : ℝ} (hε : 0 < ε)
    (hεmax : ε ≤ orderedEpsilon) (L : ℕ) (M Cw cγ cC CT CB CV a' κ Cd : ℝ) {v : ℝ}
    (hv : runningChargeThreshold ε L M Cw cγ cC CT CB CV a' κ Cd ≤ v) :
    v ^ (9 : ℝ) * Real.exp (-(ε / 4) * v) ≤ 1 ∧
    Real.exp (-(5 * ε / 2) * v) ≤ 1 / 2 ∧
    orderedFluctuationConstant * Real.exp (-ε * v) ≤ 1 ∧
    3 * M * Real.exp (-ε * v) ≤ 1 ∧
    2 * Cw ^ 2 * cγ ^ 2 * cC * Real.exp (-(ε / 4) * v) ≤ 1 ∧
    16 * orderedVolumeConstant * cγ * Cw * CT ^ 2 * M ^ 3 * Real.exp (-(ε / 2) * v) ≤ 1 ∧
    96 * M ^ 3 * Real.exp (-(1 / 4) * v) ≤ 1 ∧
    32 * Cw * CT * Real.exp (-(3 * ε / 2) * v) ≤ 1 ∧
    88 * M ^ 3 * Real.exp (-(1 / 4 - 6 * ε) * v) ≤ 1 ∧
    112 * Cw ^ 2 * cγ * Real.exp (-(2 * ε) * v) ≤ 3 ∧
    orderedConnectedLogConstant κ * Real.exp (-(1 / 4 - 5 * ε) * v) ≤ 1 ∧
    orderedConnectedLogConstant κ * (L : ℝ) ^ 3 * Real.exp (-ε * v) ≤ 1 ∧
    36 * orderedVolumeConstant ^ 2 * orderedKZero ^ 2 * Real.exp (-(1 / 4 - 5 * ε) * v) ≤ 1 ∧
    Real.exp (-ε * v) ≤ 1 / 4 ∧
    3 * M * Real.exp (-(1 / 4 + ε) * v) + 3 * M * Real.exp (-(2 * ε) * v) ≤ 1 ∧
    Real.exp (-(1 / 4) * v) + Real.exp (-ε * v) ≤ 1 ∧
    160 * (L : ℝ) ^ (1 + 3 * ε / 2) * M * Real.exp (-ε * v) ≤ 1 ∧
    90 * orderedVolumeConstant * L * M * Real.exp (-ε * v) ≤ 1 ∧
    9 * M * (L : ℝ) ^ ε * Real.exp (-(2 * ε) * v) ≤ 1 ∧
    2 * M * v * Real.exp (-ε * v) + 32 * M * Real.exp (-ε * v) ≤ 1 ∧
    8 * CB * v ^ (19 : ℝ) * Real.exp (-(3 / 4 - 3 * ε) * v) ≤ 1 ∧
    8 * Real.exp (-(3 / 4 - 7 * ε / 2) * v) ≤ 1 ∧
    6 * L * Real.exp (-ε * v) ≤ 1 ∧
    4 * CV * a' * Real.exp (-ε * v) ≤ 1 ∧
    4 * Real.exp (-(1 / 4 + 2 * ε) * v) + 2 * Real.exp (-(3 * ε) * v) ≤ 1 ∧
    8 * orderedReblockingConstant * (L : ℝ) ^ 3 * Cd * M ^ 3 * Real.exp (-(2 * ε) * v) ≤ 1 ∧
    Real.log 12 ≤ v ^ 18 / 2 - 7 * v ∧ 10 * (L : ℝ) ≤ v ^ 2 ∧ 9 ≤ v := by
  have he : ε ≤ 1 / 200 := hεmax
  rw [runningChargeThreshold] at hv
  have hT : ∀ t, t ∈ _ → t ≤ v := fun t ht ↦ (le_foldr_max_of_mem 0 ht).trans hv
  have h1 : (0 : ℝ) < 1 := one_pos
  have h15 : 15 ≤ v := hT _ (by simp)
  have hvs : √(10 * L) ≤ v := hT _ (by simp)
  have hlog : Real.log 12 ≤ 11 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 12)
    linarith
  have hp3 : v ^ 3 ≤ v ^ 18 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have hv2 : (15 : ℝ) ^ 2 ≤ v ^ 2 := pow_le_pow_left₀ (by norm_num) h15 2
  have h225 : 225 * v ≤ v ^ 3 := by
    calc 225 * v = 15 ^ 2 * v := by norm_num
      _ ≤ v ^ 2 * v := mul_le_mul_of_nonneg_right hv2 (by linarith)
      _ = v ^ 3 := by ring
  have hsq : 10 * (L : ℝ) ≤ v ^ 2 := by
    have := pow_le_pow_left₀ (Real.sqrt_nonneg _) hvs 2
    rwa [Real.sq_sqrt (by positivity)] at this
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, by linarith, hsq, by linarith⟩
  · simpa using mul_rpow_mul_exp_le_of_tailThreshold_le (A := 1) (d := 9) (r := ε / 4) (b := 1)
      (by norm_num) (by linarith) h1 (hT _ (by simp))
  · simpa using mul_exp_le_of_tailThreshold_le (A := 1) (r := 5 * ε / 2) (b := 1 / 2)
      (by linarith) (by norm_num) (hT _ (by simp))
  · exact mul_exp_le_of_tailThreshold_le (by linarith) h1 (hT _ (by simp))
  · exact mul_exp_le_of_tailThreshold_le (by linarith) h1 (hT _ (by simp))
  · exact mul_exp_le_of_tailThreshold_le (by linarith) h1 (hT _ (by simp))
  · exact mul_exp_le_of_tailThreshold_le (by linarith) h1 (hT _ (by simp))
  · exact mul_exp_le_of_tailThreshold_le (by norm_num) h1 (hT _ (by simp))
  · exact mul_exp_le_of_tailThreshold_le (by linarith) h1 (hT _ (by simp))
  · exact mul_exp_le_of_tailThreshold_le (by linarith) h1 (hT _ (by simp))
  · exact mul_exp_le_of_tailThreshold_le (by linarith) (by norm_num) (hT _ (by simp))
  · exact mul_exp_le_of_tailThreshold_le (by linarith) h1 (hT _ (by simp))
  · exact mul_exp_le_of_tailThreshold_le (by linarith) h1 (hT _ (by simp))
  · exact mul_exp_le_of_tailThreshold_le (by linarith) h1 (hT _ (by simp))
  · simpa using mul_exp_le_of_tailThreshold_le (A := 1) (r := ε) (b := 1 / 4)
      (by linarith) (by norm_num) (hT _ (by simp))
  · simpa using mul_rpow_mul_exp_add_le_of_tailThreshold_le (A₁ := 3 * M) (A₂ := 3 * M)
      (d₁ := 0) (d₂ := 0) (r₁ := 1 / 4 + ε) (r₂ := 2 * ε) (b := 1) le_rfl le_rfl
      (by linarith) (by linarith) h1 (hT _ (by simp))
  · simpa using mul_rpow_mul_exp_add_le_of_tailThreshold_le (A₁ := 1) (A₂ := 1)
      (d₁ := 0) (d₂ := 0) (r₁ := 1 / 4) (r₂ := ε) (b := 1) le_rfl le_rfl
      (by norm_num) hε h1 (hT _ (by simp))
  · exact mul_exp_le_of_tailThreshold_le hε h1 (hT _ (by simp))
  · exact mul_exp_le_of_tailThreshold_le hε h1 (hT _ (by simp))
  · exact mul_exp_le_of_tailThreshold_le (by linarith) h1 (hT _ (by simp))
  · simpa using mul_rpow_mul_exp_add_le_of_tailThreshold_le (A₁ := 2 * M) (A₂ := 32 * M)
      (d₁ := 1) (d₂ := 0) (r₁ := ε) (r₂ := ε) (b := 1) zero_le_one le_rfl
      hε hε h1 (hT _ (by simp))
  · exact mul_rpow_mul_exp_le_of_tailThreshold_le (by norm_num) (by linarith) h1
      (hT _ (by simp))
  · exact mul_exp_le_of_tailThreshold_le (by linarith) h1 (hT _ (by simp))
  · exact mul_exp_le_of_tailThreshold_le hε h1 (hT _ (by simp))
  · exact mul_exp_le_of_tailThreshold_le hε h1 (hT _ (by simp))
  · simpa using mul_rpow_mul_exp_add_le_of_tailThreshold_le (A₁ := 4) (A₂ := 2)
      (d₁ := 0) (d₂ := 0) (r₁ := 1 / 4 + 2 * ε) (r₂ := 3 * ε) (b := 1) le_rfl le_rfl
      (by linarith) (by linarith) h1 (hT _ (by simp))
  · exact mul_exp_le_of_tailThreshold_le (by linarith) h1 (hT _ (by simp))

/-! ### The terminal-charge inventory -/

/-- **The superlinear tails** (QED3.tex 31a47c5 L21181–21186, `p₀ = 9`, `p = 19`): for
`v ≥ max(4, 4C_0²)`, `v - v^{p₀}/2 ≤ -v` and `v - v^{2p}/(2C_0²) ≤ -v` (`C_0 ≠ 0`; the source's
`C_0 ≥ 1`, `one_le_terminalCalibConst`). -/
theorem superlinearTail_le {C v : ℝ} (hC : C ≠ 0) (hv4 : 4 ≤ v) (hvC : 4 * C ^ 2 ≤ v) :
    v - v ^ 9 / 2 ≤ -v ∧ v - v ^ 38 / (2 * C ^ 2) ≤ -v := by
  have hv1 : 1 ≤ v := by linarith
  have hC2 : 0 < C ^ 2 := pow_pos (abs_pos.2 hC) 2 |>.trans_eq (sq_abs C)
  refine ⟨?_, ?_⟩
  · have h8 : (4 : ℝ) ^ 8 ≤ v ^ 8 := pow_le_pow_left₀ (by norm_num) hv4 8
    have h9 : 4 * v ≤ v ^ 9 := by
      calc 4 * v ≤ v ^ 8 * v := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
        _ = v ^ 9 := by ring
    linarith
  · have h37 : v ≤ v ^ 37 := by
      calc v = v ^ 1 := (pow_one v).symm
        _ ≤ v ^ 37 := pow_le_pow_right₀ hv1 (by norm_num)
    have h38 : 4 * C ^ 2 * v ≤ v ^ 38 := by
      calc 4 * C ^ 2 * v ≤ v ^ 37 * v := mul_le_mul_of_nonneg_right (hvC.trans h37) (by linarith)
        _ = v ^ 38 := by ring
    have : 2 * v ≤ v ^ 38 / (2 * C ^ 2) := by
      rw [le_div_iff₀ (by positivity)]
      linarith
    linarith

/-- **The twist tail** (QED3.tex 31a47c5 L21194–21202, `r = 2`): with `A = log⁺ C_Σ + 2 log(LM)`
and `B = 2r + 1 = 5`, for `γ_Σ M > 0`, `LM ≥ 1` and `v ≥ max{1, 2B/(γ_Σ M), √(2A/(γ_Σ M))}`,
`C_Σ ℓ(v)² e^{-γ_Σ M v^r} ≤ e^{-v}`, `ℓ(v) = L M v^r`. -/
theorem twistTail_le {CSigma gammaSigma L M v : ℝ} (hγ : 0 < gammaSigma * M) (hLM : 1 ≤ L * M)
    (hv1 : 1 ≤ v)
    (hvB : 2 * (2 * 2 + 1) / (gammaSigma * M) ≤ v)
    (hvA : √(2 * (Real.posLog CSigma + 2 * Real.log (L * M)) / (gammaSigma * M)) ≤ v) :
    CSigma * (L * M * v ^ 2) ^ 2 * Real.exp (-(gammaSigma * M * v ^ 2)) ≤ Real.exp (-v) := by
  set A := Real.posLog CSigma + 2 * Real.log (L * M) with hAdef
  have hA0 : 0 ≤ A := add_nonneg Real.posLog_nonneg (by have := Real.log_nonneg hLM; linarith)
  have hA : 2 * A ≤ gammaSigma * M * v ^ 2 := by
    have h := pow_le_pow_left₀ (Real.sqrt_nonneg _) hvA 2
    rw [Real.sq_sqrt (div_nonneg (by linarith) hγ.le), div_le_iff₀ hγ] at h
    linarith
  have hB : 10 * v ≤ gammaSigma * M * v ^ 2 := by
    rw [div_le_iff₀ hγ] at hvB
    nlinarith
  have hC : CSigma ≤ Real.exp (Real.posLog CSigma) := by
    rcases le_or_gt CSigma 0 with h | h
    · exact h.trans (Real.exp_pos _).le
    · calc CSigma = Real.exp (Real.log CSigma) := (Real.exp_log h).symm
        _ ≤ Real.exp (Real.posLog CSigma) := Real.exp_le_exp.2 (le_max_right _ _)
  have hLM2 : (L * M) ^ 2 = Real.exp (2 * Real.log (L * M)) := by
    rw [show 2 * Real.log (L * M) = Real.log (L * M) + Real.log (L * M) by ring, Real.exp_add,
      Real.exp_log (by linarith), sq]
  have hv4 : v ^ 4 ≤ Real.exp (4 * v) := by
    have hve : v ≤ Real.exp v := by linarith [Real.add_one_le_exp v]
    calc v ^ 4 ≤ Real.exp v ^ 4 := pow_le_pow_left₀ (by linarith) hve 4
      _ = Real.exp (4 * v) := by rw [← Real.exp_nat_mul]; norm_num
  have hX : (L * M * v ^ 2) ^ 2 * Real.exp (-(gammaSigma * M * v ^ 2)) ≤
      Real.exp (2 * Real.log (L * M)) * Real.exp (4 * v) *
        Real.exp (-(gammaSigma * M * v ^ 2)) := by
    rw [show (L * M * v ^ 2) ^ 2 = (L * M) ^ 2 * v ^ 4 by ring, hLM2]
    gcongr
  calc CSigma * (L * M * v ^ 2) ^ 2 * Real.exp (-(gammaSigma * M * v ^ 2))
      = CSigma * ((L * M * v ^ 2) ^ 2 * Real.exp (-(gammaSigma * M * v ^ 2))) := by ring
    _ ≤ Real.exp (Real.posLog CSigma) *
          ((L * M * v ^ 2) ^ 2 * Real.exp (-(gammaSigma * M * v ^ 2))) :=
        mul_le_mul_of_nonneg_right hC (by positivity)
    _ ≤ Real.exp (Real.posLog CSigma) * (Real.exp (2 * Real.log (L * M)) * Real.exp (4 * v) *
          Real.exp (-(gammaSigma * M * v ^ 2))) :=
        mul_le_mul_of_nonneg_left hX (Real.exp_pos _).le
    _ = Real.exp (A + 4 * v - gammaSigma * M * v ^ 2) := by
        rw [hAdef, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
        ring_nf
    _ ≤ Real.exp (-v) := Real.exp_le_exp.2 (by linarith)

/-- **The terminal-charge inventory at the calibrated `C_0`** (QED3.tex 31a47c5
eq:constants-terminal-inventory L21151–21212, `r = 2`, `p₀ = 9`, `p = 19`, `ℓ(v) = LMv²`,
`b_- = 1 - L⁻¹`): for `L ≥ 2`, `M ≥ 1`, `γ^F > 0`, `γ_Σ > 0`, `0 < ε ≤ 1/200` and
`C_0` = `terminalCalibConst` at `C^F` = `fermionCalibConst`, there is `V₁ > 0` such that every
`v ≥ V₁` satisfies the entries of `exists_terminalChargeThreshold` (the printed displays with
`ℓ` expanded and multiplied by the exponential, and the flux condition expanded as in
L21177–21180; `v ≥ 8`, `v ≥ 31L + 17`, `p₀ v^{p₀-1} ≥ 28`, `v ≥ 4C_0²`) and, as printed, the
superlinear tail `12 ℓ³ (e^{-v^{p₀}/2} + e^{-v^{2p}/(2C_0²)}) ≤ e^{-v}` and the twist tail
`C_Σ ℓ² e^{-γ_Σ M v^r} ≤ e^{-v}`. The older list has `C_Σ e^{-v} ≤ 1` and `v ≥ 2/(γ_Σ M)` in
place of the twist tail, which do not imply it; the twist tail is proved here by the source's
reduction (`twistTail_le`). The remaining coefficients `c_κ`, `C_Σ`, `γ_Σ`, `N_*` are the
source's earlier constants (not carrier definitions). -/
theorem exists_terminalInventory_calibrated {ε : ℝ} (hε : 0 < ε) (hεmax : ε ≤ orderedEpsilon)
    {L : ℕ} (hL : 2 ≤ L) {M : ℝ} (hM : 1 ≤ M) (a' κ' CPph γP : ℝ) {γF : ℝ} (hγF : 0 < γF)
    (cKappa CSigma : ℝ) {gammaSigma : ℝ} (hγS : 0 < gammaSigma) (NStar : ℝ) :
    ∃ V > 0, ∀ v ≥ V,
      8 ≤ v ∧ 31 * (L : ℝ) + 17 ≤ v ∧ 28 ≤ 9 * v ^ (8 : ℕ) ∧
      4 * (terminalCalibConst CPph γP (fermionCalibConst L a' κ' M) γF) ^ 2 ≤ v ∧
      2 / (gammaSigma * M) ≤ v ∧
      (orderedFluctuationConstant + 2) * Real.exp (-ε * v) ≤
        (1 / 16) * (1 - (L : ℝ) ^ (-ε / 2)) ∧
      8 * (terminalCalibConst CPph γP (fermionCalibConst L a' κ' M) γF) ^ 2 * ((L : ℝ) * M) ^ 6 *
          (1 - (L : ℝ)⁻¹)⁻¹ * v ^ (12 : ℝ) * Real.exp (-(ε / 2) * v) +
        8 * (terminalCalibConst CPph γP (fermionCalibConst L a' κ' M) γF) ^ 2 * L *
          ((L : ℝ) * M) ^ 7 *
          v ^ (14 : ℝ) * Real.exp (-(ε / 2) * v) ≤ 1 ∧
      4 * (2 * (terminalCalibConst CPph γP (fermionCalibConst L a' κ' M) γF) + cKappa +
          5 * orderedFluctuationConstant + 6) *
          ((L : ℝ) * M) ^ 3 * v ^ (6 : ℝ) * Real.exp (-ε * v) ≤ 1 ∧
      Real.exp (-(1 / 4 - 9 * ε) * v) ≤ 1 / 8 ∧
      4 * (terminalCalibConst CPph γP (fermionCalibConst L a' κ' M) γF) * ((L : ℝ) * M) ^ 2 *
          v ^ (23 : ℝ) *
          Real.exp (-ε * v) ≤ 1 / 2 ∧
      24 * ((L : ℝ) * M) ^ 3 * v ^ (6 : ℝ) * Real.exp (-v) ≤ 1 ∧
      CSigma * Real.exp (-v) ≤ 1 ∧
      (L : ℝ) ^ 3 * M * v ^ (2 : ℝ) * Real.exp (-(2 * v)) ≤ 1 ∧
      6 * NStar * M * v ^ (3 : ℝ) * Real.exp (-(2 * v)) +
          3 * NStar * M * v ^ (2 : ℝ) * Real.exp (-v) ≤ Real.pi ^ 2 ∧
      12 * ((L : ℝ) * M * v ^ 2) ^ 3 * (Real.exp (-(v ^ 9 / 2)) +
          Real.exp (-(v ^ 38 /
            (2 * (terminalCalibConst CPph γP (fermionCalibConst L a' κ' M) γF) ^ 2)))) ≤
        Real.exp (-v) ∧
      CSigma * ((L : ℝ) * M * v ^ 2) ^ 2 * Real.exp (-(gammaSigma * M * v ^ 2)) ≤
        Real.exp (-v) := by
  set C0 := terminalCalibConst CPph γP (fermionCalibConst L a' κ' M) γF with hC0def
  have hL1 : (1 : ℝ) < L := by exact_mod_cast hL
  have hM0 : 0 ≤ M := by linarith
  obtain ⟨V, hV, h⟩ := exists_terminalChargeThreshold (ε := ε) (L := (L : ℝ)) (M := M)
    (C0 := C0) (bMinus := 1 - (L : ℝ)⁻¹) (cKappa := cKappa) (CSigma := CSigma)
    (gammaSigma := gammaSigma) (NStar := NStar) hε hεmax hL1
  have hγM : 0 < gammaSigma * M := mul_pos hγS (by linarith)
  have hLM : 1 ≤ (L : ℝ) * M := one_le_mul_of_one_le_of_one_le hL1.le hM
  refine ⟨max V (max (2 * (2 * 2 + 1) / (gammaSigma * M))
    √(2 * (Real.posLog CSigma + 2 * Real.log ((L : ℝ) * M)) / (gammaSigma * M))),
    lt_max_of_lt_left hV, fun v hv ↦ ?_⟩
  have hvV : V ≤ v := (le_max_left _ _).trans hv
  have hvB := ((le_max_left _ _).trans (le_max_right _ _)).trans hv
  have hvA := ((le_max_right _ _).trans (le_max_right _ _)).trans hv
  obtain ⟨h8, h31, h28, hC0v, hSv, t1, t2, t3, t4, t5, t6, t7, t8, t9⟩ := h v hvV
  have hC0 : 1 ≤ C0 := one_le_terminalCalibConst CPph γP
    (by linarith [four_le_fermionCalibConst L a' κ' M]) hγF
  obtain ⟨s1, s2⟩ := superlinearTail_le (C := C0) (by linarith : (0 : ℝ) < C0).ne' (by linarith)
    hC0v
  have e1 : Real.exp (-(v ^ 9 / 2)) ≤ Real.exp (-(2 * v)) := Real.exp_le_exp.2 (by linarith)
  have e2 : Real.exp (-(v ^ 38 / (2 * C0 ^ 2))) ≤ Real.exp (-(2 * v)) :=
    Real.exp_le_exp.2 (by linarith)
  have h6 : v ^ (6 : ℝ) = v ^ 6 := by exact_mod_cast Real.rpow_natCast v 6
  have hℓ : 0 ≤ (L : ℝ) * M * v ^ 2 := mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hM0) (sq_nonneg v)
  have T6 : 12 * ((L : ℝ) * M * v ^ 2) ^ 3 * (Real.exp (-(v ^ 9 / 2)) +
      Real.exp (-(v ^ 38 / (2 * C0 ^ 2)))) ≤ Real.exp (-v) := by
    calc 12 * ((L : ℝ) * M * v ^ 2) ^ 3 * (Real.exp (-(v ^ 9 / 2)) +
          Real.exp (-(v ^ 38 / (2 * C0 ^ 2))))
        ≤ 12 * ((L : ℝ) * M * v ^ 2) ^ 3 * (Real.exp (-(2 * v)) + Real.exp (-(2 * v))) :=
          mul_le_mul_of_nonneg_left (add_le_add e1 e2) (mul_nonneg (by norm_num) (pow_nonneg hℓ 3))
      _ = (24 * ((L : ℝ) * M) ^ 3 * v ^ 6 * Real.exp (-v)) * Real.exp (-v) := by
          rw [show -(2 * v) = -v + -v by ring, Real.exp_add]
          ring
      _ ≤ 1 * Real.exp (-v) := mul_le_mul_of_nonneg_right (h6 ▸ t6) (Real.exp_pos _).le
      _ = Real.exp (-v) := one_mul _
  exact ⟨h8, h31, h28, hC0v, hSv, t1, t2, t3, t4, t5, t6, t7, t8, t9, T6,
    twistTail_le hγM hLM (by linarith) hvB hvA⟩

/-! ### Constants fixed after `L` and after `M` -/

/-- **The small-connection constant** `C_V = 2e(42 + 6b)` of `prop:small-connection-inverse`
(QED3.tex 31a47c5 L7165–7167); the source's `b = 1` gives the constant fixed after `L`
(L20900–20902) and used in `M_F` (L20907–20910). -/
def smallConnectionConst (b : ℝ) : ℝ :=
  2 * Real.exp 1 * (42 + 6 * b)

/-- `C_V > 0` for `b ≥ 0` (QED3.tex 31a47c5 L20901: "with `a', C_V > 0`"). -/
theorem smallConnectionConst_pos {b : ℝ} (hb : 0 ≤ b) : 0 < smallConnectionConst b := by
  unfold smallConnectionConst
  positivity

/-- **The kernel-sum constant** `c_γ = 2L³ e^{(2L+1)γ_w} c(γ_w)` (QED3.tex 31a47c5 L21021–21022:
"The kernel-sum constant `c_γ` is bounded by `2L³exp((2L+1)γ_w)c(γ_w)`"), the source's
admissible choice of a bound for the two kernel sums of L6228–6235: it bounds them
(`sum_exp_neg_mul_setTorusSupDist_sliceBasisSites_le_kernelSumConst`,
`sum_exp_neg_mul_setTorusSupDist_link_le_kernelSumConst`, and the site form
`sum_exp_neg_mul_norm_valMinAbs_site_le_kernelSumConst` taken by the photon fluctuation
clause). -/
def kernelSumConst (L : ℕ) (γw : ℝ) : ℝ :=
  2 * (L : ℝ) ^ 3 * Real.exp ((2 * L + 1) * γw) * latticeExpSum γw

/-- **`c_γ ≥ 1`** (QED3.tex 31a47c5 L11241: "`C_w, c_γ ≥ 1`"), for `L ≥ 1` and `γ_w > 0`. -/
theorem one_le_kernelSumConst {L : ℕ} (hL : 1 ≤ L) {γw : ℝ} (hγ : 0 < γw) :
    1 ≤ kernelSumConst L γw := by
  have hc := one_le_latticeExpSum hγ
  have hL3 : (1 : ℝ) ≤ (L : ℝ) ^ 3 := one_le_pow₀ (by exact_mod_cast hL)
  have he : 1 ≤ Real.exp ((2 * L + 1) * γw) := Real.one_le_exp (by positivity)
  unfold kernelSumConst
  calc (1 : ℝ) ≤ 2 * 1 * 1 * 1 := by norm_num
    _ ≤ 2 * (L : ℝ) ^ 3 * Real.exp ((2 * L + 1) * γw) * latticeExpSum γw := by gcongr

/-! ### The two kernel sums at `c_γ` -/

section KernelSums

open LatticeGauge LatticeGauge.Abelian ZMod Finset

/-- **The torus sum of `e^{-γ|z - z'|_∞}` is at most `c(γ)`** (`γ > 0`), in the displacement
form: the shortest displacements `((z μ - z' μ).valMinAbs)_μ` inject the torus `(ℤ/n)³` into
`ℤ³` (`ZMod.coe_valMinAbs`). -/
theorem sum_exp_neg_mul_norm_valMinAbs_le_latticeExpSum {n : ℕ} [NeZero n]
    (z : Fin 3 → ZMod n) {γ : ℝ} (hγ : 0 < γ) :
    ∑ z' : Fin 3 → ZMod n, Real.exp (-(γ * ‖fun μ ↦ (z μ - z' μ).valMinAbs‖)) ≤
      latticeExpSum γ := by
  have hinj : Function.Injective fun z' : Fin 3 → ZMod n ↦ fun μ ↦ (z μ - z' μ).valMinAbs := by
    intro a b h
    funext μ
    have h' := congrArg (fun v : Fin 3 → ℤ ↦ ((v μ : ℤ) : ZMod n)) h
    simp only [coe_valMinAbs] at h'
    exact sub_right_injective h'
  rw [← tsum_fintype (L := SummationFilter.unconditional _)]
  exact Summable.tsum_le_tsum_of_inj _ hinj (fun _ _ ↦ (Real.exp_pos _).le) (fun _ ↦ le_rfl)
    Summable.of_finite (summable_latticeExpSum hγ)

/-- `3 e^{2γ} c(γ) ≤ c_γ` for `L ≥ 2`, `γ > 0`: `2L³ ≥ 16` and `(2L + 1)γ ≥ 2γ`. -/
theorem three_mul_exp_mul_latticeExpSum_le_kernelSumConst {L : ℕ} (hL : 2 ≤ L) {γ : ℝ}
    (hγ : 0 < γ) : 3 * Real.exp (2 * γ) * latticeExpSum γ ≤ kernelSumConst L γ := by
  have hc := (zero_le_one.trans (one_le_latticeExpSum hγ))
  have hL' : (2 : ℝ) ≤ L := by exact_mod_cast hL
  have hL8 : (2 : ℝ) ^ 3 ≤ (L : ℝ) ^ 3 := pow_le_pow_left₀ (by norm_num) hL' 3
  have hL3 : (3 : ℝ) ≤ 2 * (L : ℝ) ^ 3 := by linarith
  have he : Real.exp (2 * γ) ≤ Real.exp ((2 * L + 1) * γ) := Real.exp_le_exp.2 (by nlinarith)
  unfold kernelSumConst
  exact mul_le_mul_of_nonneg_right (mul_le_mul hL3 he (Real.exp_pos _).le (by positivity)) hc

/-- **`c_γ` bounds the unit-bond row sum, site form** (QED3.tex 31a47c5 L6228–6235, the second
supremum, at the printed `c_γ = 2L³e^{(2L+1)γ}c(γ)` of L21021–21022): for `L ≥ 2`, `γ > 0` and
every site `x` of a torus `(ℤ/m)³`, `∑_b e^{-γ|x - x_b|_∞} ≤ c_γ`, the form in which
`exists_photonConstants_isLocallyRegular_weakenedBasisFluctuation` takes the hypothesis. -/
theorem sum_exp_neg_mul_norm_valMinAbs_site_le_kernelSumConst {L : ℕ} (hL : 2 ≤ L) {m : ℕ}
    [NeZero m] (x : Fin 3 → ZMod m) {γ : ℝ} (hγ : 0 < γ) :
    ∑ l : LatticeLink (Fin 3 → ZMod m) (Fin 3),
        Real.exp (-(γ * ‖fun σ ↦ (x σ - l.site σ).valMinAbs‖)) ≤ kernelSumConst L γ := by
  have hS := sum_exp_neg_mul_norm_valMinAbs_le_latticeExpSum x hγ
  have h1 : (1 : ℝ) ≤ Real.exp (2 * γ) := Real.one_le_exp (by positivity)
  have hc := one_le_latticeExpSum hγ
  rw [sum_latticeLink_eq (fun l : LatticeLink (Fin 3 → ZMod m) (Fin 3) ↦
    Real.exp (-(γ * ‖fun σ ↦ (x σ - l.site σ).valMinAbs‖)))]
  dsimp only
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
  refine le_trans ?_ (three_mul_exp_mul_latticeExpSum_le_kernelSumConst hL hγ)
  nlinarith

/-- **`c_γ` bounds the unit-bond row sum** (QED3.tex 31a47c5 L6233, the second supremum
`sup_b ∑_{b'} e^{-γ d(b, b')}` over unit bonds, `d` the sup distance of the INITIAL points,
L4262–4266, at the printed `c_γ` of L21021–21022): for `L ≥ 2`, `γ > 0`, every bond of every
torus `(ℤ/m)³` (the site form `sum_exp_neg_mul_norm_valMinAbs_site_le_kernelSumConst` at the
initial point). -/
theorem sum_exp_neg_mul_norm_valMinAbs_bond_le_kernelSumConst {L : ℕ} (hL : 2 ≤ L) {m : ℕ}
    [NeZero m] (l : LatticeLink (Fin 3 → ZMod m) (Fin 3)) {γ : ℝ} (hγ : 0 < γ) :
    ∑ l' : LatticeLink (Fin 3 → ZMod m) (Fin 3),
        Real.exp (-(γ * ‖fun σ ↦ (l.site σ - l'.site σ).valMinAbs‖)) ≤ kernelSumConst L γ :=
  sum_exp_neg_mul_norm_valMinAbs_site_le_kernelSumConst hL l.site hγ

/-- **`c_γ` bounds the unit-bond row sum in the endpoint-set metric** (a STRENGTHENING of the
second supremum of QED3.tex 31a47c5 L6233 in a different metric, NOT the printed display): with
`d` the sup distance of the end sets `{x_b, x_b + e_b}` (at most the initial-point distance of
L4262–4266, so each term is larger), the sum is still at most the printed `c_γ` of L21021–21022,
for `L ≥ 2`, `γ > 0`, on every torus `(ℤ/m)³`. The printed display (initial points) is
`sum_exp_neg_mul_norm_valMinAbs_bond_le_kernelSumConst`. -/
theorem sum_exp_neg_mul_setTorusSupDist_link_le_kernelSumConst {L : ℕ} (hL : 2 ≤ L) {m : ℕ}
    [NeZero m] (l : LatticeLink (Fin 3 → ZMod m) (Fin 3)) {γ : ℝ} (hγ : 0 < γ) :
    ∑ l' : LatticeLink (Fin 3 → ZMod m) (Fin 3),
        Real.exp (-γ * setTorusSupDist {l.site, l.site + Pi.single l.dir 1}
          {l'.site, l'.site + Pi.single l'.dir 1}) ≤ kernelSumConst L γ := by
  have hS := sum_exp_neg_mul_norm_valMinAbs_le_latticeExpSum l.site hγ
  have hc := one_le_latticeExpSum hγ
  have hend : ∀ (s : Fin 3 → ZMod m) (μ : Fin 3) a,
      a ∈ ({s, s + Pi.single μ 1} : Finset (Fin 3 → ZMod m)) → torusSupDist s a ≤ 1 := by
    intro s μ a ha
    rcases mem_insert.1 ha with rfl | ha
    · simp
    · rw [mem_singleton.1 ha]
      exact torusSupDist_add_single_le s μ
  have hpt : ∀ l' : LatticeLink (Fin 3 → ZMod m) (Fin 3),
      Real.exp (-γ * setTorusSupDist {l.site, l.site + Pi.single l.dir 1}
        {l'.site, l'.site + Pi.single l'.dir 1}) ≤
      Real.exp (2 * γ) * Real.exp (-(γ * ‖fun σ ↦ (l.site σ - l'.site σ).valMinAbs‖)) := by
    intro l'
    have h := torusSupDist_le_setTorusSupDist_add (D := 1) (mem_insert_self _ _)
      (mem_insert_self _ _) (hend l.site l.dir)
      (fun c hc ↦ (torusSupDist_comm c l'.site).trans_le (hend l'.site l'.dir c hc))
    have hn : ‖fun σ ↦ (l.site σ - l'.site σ).valMinAbs‖ ≤ (torusSupDist l.site l'.site : ℝ) := by
      refine (pi_norm_le_iff_of_nonneg (Nat.cast_nonneg _)).2 fun μ ↦ ?_
      rw [Int.norm_eq_abs, ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
      exact_mod_cast natAbs_valMinAbs_le_torusSupDist l.site l'.site μ
    have h' : (torusSupDist l.site l'.site : ℝ) ≤
        setTorusSupDist {l.site, l.site + Pi.single l.dir 1}
          {l'.site, l'.site + Pi.single l'.dir 1} + 2 * 1 := by exact_mod_cast h
    have hγn := mul_le_mul_of_nonneg_left (hn.trans h') hγ.le
    rw [← Real.exp_add]
    exact Real.exp_le_exp.2 (by linarith)
  refine (sum_le_sum fun l' _ ↦ hpt l').trans ?_
  rw [← mul_sum, sum_latticeLink_eq (fun l' : LatticeLink (Fin 3 → ZMod m) (Fin 3) ↦
    Real.exp (-(γ * ‖fun σ ↦ (l.site σ - l'.site σ).valMinAbs‖)))]
  dsimp only
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
  refine le_trans ?_ (three_mul_exp_mul_latticeExpSum_le_kernelSumConst hL hγ)
  have he := (Real.exp_pos (2 * γ)).le
  have := mul_le_mul_of_nonneg_left hS he
  linarith

/-- **Two sites of a basis vector are within sup distance `L`**: `St(Υ)` lies in a window of
`L + 1` sites in every direction (`exists_window_sliceBasisSites`). -/
theorem torusSupDist_le_side_of_mem_sliceBasisSites {ι : Type*} [Fintype ι] [LinearOrder ι]
    {L N : ℕ} [NeZero L] [NeZero N] {κ : Type*} (Υ : (ι → ZMod N) × κ ⊕ NoncentralFace ι L N)
    {x x' : ι → ZMod (L * N)} (hx : x ∈ sliceBasisSites L N Υ)
    (hx' : x' ∈ sliceBasisSites L N Υ) : torusSupDist x x' ≤ L := by
  obtain ⟨x₀, h⟩ := exists_window_sliceBasisSites Υ
  refine torusSupDist_le_iff.2 fun μ ↦ ?_
  obtain ⟨j, hj, hxj⟩ := h x hx μ
  obtain ⟨j', hj', hxj'⟩ := h x' hx' μ
  have e : (((j : ℤ) - j' : ℤ) : ZMod (L * N)) = x μ - x' μ := by
    rw [hxj, hxj']
    push_cast
    ring
  exact (natAbs_valMinAbs_le_natAbs_of_intCast_eq e).trans (by omega)

/-- **`c_γ` bounds the basis row sum** (QED3.tex 31a47c5 L6228–6235, the first supremum
`sup_Υ ∑_{Υ'} e^{-γ_w d(Υ, Υ')}` over the basis vectors of `V_k`, `d` the sup distance of the
supports `St(Υ)`, at the printed `c_γ = 2L³e^{(2L+1)γ}c(γ)` of L21021–21022): for odd `L ≥ 2`,
`γ > 0`, every orthonormal basis of `ker τ_0` and every torus. The proof is the source's count
(L5700–5708): a basis vector is assigned to its block centre or to the first end of its face
bond, at most `dim ker τ_0 + 3 = 2L³ - 3L² + 4 ≤ 2L³` vectors per site
(`finrank_blockAxialKernel_fin_three`), and the support distance falls short of the point
distance by at most `2L` (`torusSupDist_le_side_of_mem_sliceBasisSites`). -/
theorem sum_exp_neg_mul_setTorusSupDist_sliceBasisSites_le_kernelSumConst {L N : ℕ} [NeZero L]
    [NeZero N] (hL : Odd L) (hL2 : 2 ≤ L) {κ : Type*} [Fintype κ]
    (b : OrthonormalBasis κ ℝ (blockAxialKernel (Fin 3) L))
    (Υ : (Fin 3 → ZMod N) × κ ⊕ NoncentralFace (Fin 3) L N) {γ : ℝ} (hγ : 0 < γ) :
    ∑ Υ' : (Fin 3 → ZMod N) × κ ⊕ NoncentralFace (Fin 3) L N,
        Real.exp (-γ * setTorusSupDist (sliceBasisSites L N Υ) (sliceBasisSites L N Υ')) ≤
      kernelSumConst L γ := by
  classical
  obtain ⟨x, hx⟩ := sliceBasisPoints_nonempty (L := L) Υ
  have hxS := sliceBasisPoints_subset_sliceBasisSites Υ hx
  set E := Real.exp (2 * γ * L)
  set g : (Fin 3 → ZMod (L * N)) → ℝ :=
    fun x' ↦ Real.exp (-(γ * ‖fun μ ↦ (x μ - x' μ).valMinAbs‖))
  have hpt : ∀ (Υ' : (Fin 3 → ZMod N) × κ ⊕ NoncentralFace (Fin 3) L N) x',
      x' ∈ sliceBasisSites L N Υ' →
      Real.exp (-γ * setTorusSupDist (sliceBasisSites L N Υ) (sliceBasisSites L N Υ')) ≤
        E * g x' := by
    intro Υ' x' hx'
    have h := torusSupDist_le_setTorusSupDist_add hxS hx'
      (fun a ha ↦ torusSupDist_le_side_of_mem_sliceBasisSites Υ hxS ha)
      (fun c hc ↦ torusSupDist_le_side_of_mem_sliceBasisSites Υ' hc hx')
    have hn : ‖fun μ ↦ (x μ - x' μ).valMinAbs‖ ≤ (torusSupDist x x' : ℝ) := by
      refine (pi_norm_le_iff_of_nonneg (Nat.cast_nonneg _)).2 fun μ ↦ ?_
      rw [Int.norm_eq_abs, ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
      exact_mod_cast natAbs_valMinAbs_le_torusSupDist x x' μ
    have h' : (torusSupDist x x' : ℝ) ≤ setTorusSupDist (sliceBasisSites L N Υ)
        (sliceBasisSites L N Υ') + 2 * L := by exact_mod_cast h
    have hγn := mul_le_mul_of_nonneg_left (hn.trans h') hγ.le
    simp only [E, g]
    rw [← Real.exp_add]
    exact Real.exp_le_exp.2 (by linarith)
  have hS : ∑ x', g x' ≤ latticeExpSum γ := sum_exp_neg_mul_norm_valMinAbs_le_latticeExpSum x hγ
  have hg0 : ∀ x', 0 ≤ g x' := fun _ ↦ (Real.exp_pos _).le
  have hc : ∑ c : Fin 3 → ZMod N, g (torusBlockCenter L N c) ≤ ∑ x', g x' := by
    exact (sum_map univ ⟨_, torusBlockCenter_injective⟩ g).symm.trans_le
      (sum_le_univ_sum_of_nonneg hg0)
  have hf : ∑ f : NoncentralFace (Fin 3) L N, g f.1.site ≤ 3 * ∑ x', g x' := by
    calc ∑ f : NoncentralFace (Fin 3) L N, g f.1.site
        = ∑ l ∈ univ.map (Function.Embedding.subtype _), g (LatticeLink.site l) :=
          (sum_map univ (Function.Embedding.subtype _)
            (fun l : LatticeLink (Fin 3 → ZMod (L * N)) (Fin 3) ↦ g l.site)).symm
      _ ≤ ∑ l : LatticeLink (Fin 3 → ZMod (L * N)) (Fin 3), g l.site :=
          sum_le_univ_sum_of_nonneg fun _ ↦ hg0 _
      _ = 3 * ∑ x', g x' := by
          rw [sum_latticeLink_eq (fun l : LatticeLink (Fin 3 → ZMod (L * N)) (Fin 3) ↦ g l.site)]
          simp
  have hk := finrank_blockAxialKernel_fin_three hL
  rw [Module.finrank_eq_card_basis b.toBasis] at hk
  have hk' : (Fintype.card κ : ℝ) + 3 * (L : ℝ) ^ 2 = 2 * (L : ℝ) ^ 3 + 1 := by
    exact_mod_cast hk
  have hL' : (2 : ℝ) ≤ L := by exact_mod_cast hL2
  have hκ : (Fintype.card κ : ℝ) + 3 ≤ 2 * (L : ℝ) ^ 3 := by nlinarith
  have hc0 := zero_le_one.trans (one_le_latticeExpSum hγ)
  have hE' : E ≤ Real.exp ((2 * L + 1) * γ) := Real.exp_le_exp.2 (by nlinarith)
  have hin : 0 ≤ (Fintype.card κ : ℝ) * ∑ c : Fin 3 → ZMod N, g (torusBlockCenter L N c) +
      ∑ f : NoncentralFace (Fin 3) L N, g f.1.site :=
    add_nonneg (mul_nonneg (Nat.cast_nonneg _) (sum_nonneg fun _ _ ↦ hg0 _))
      (sum_nonneg fun _ _ ↦ hg0 _)
  have h1 := mul_le_mul_of_nonneg_left (hc.trans hS) (Nat.cast_nonneg (Fintype.card κ))
  have h2 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hκ hc0)
    (Real.exp_pos ((2 * (L : ℝ) + 1) * γ)).le
  rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
  calc _ ≤ ∑ c : Fin 3 → ZMod N, ∑ _κ' : κ, E * g (torusBlockCenter L N c) +
        ∑ f : NoncentralFace (Fin 3) L N, E * g f.1.site :=
        add_le_add (sum_le_sum fun c _ ↦ sum_le_sum fun κ' _ ↦ hpt _ _
          (sliceBasisPoints_subset_sliceBasisSites (Sum.inl (c, κ'))
            (by simp [sliceBasisPoints])))
          (sum_le_sum fun f _ ↦ hpt _ _ (by simp [sliceBasisSites]))
    _ = E * (Fintype.card κ * ∑ c : Fin 3 → ZMod N, g (torusBlockCenter L N c) +
        ∑ f : NoncentralFace (Fin 3) L N, g f.1.site) := by
        simp only [sum_const, card_univ, nsmul_eq_mul, mul_add, mul_sum]
        congr 1
        exact sum_congr rfl fun _ _ ↦ by ring
    _ ≤ Real.exp ((2 * L + 1) * γ) * ((Fintype.card κ + 3) * latticeExpSum γ) :=
        mul_le_mul hE' (by linarith) hin (Real.exp_pos _).le
    _ ≤ kernelSumConst L γ := by
        unfold kernelSumConst
        linarith

end KernelSums

/-- **The photon bond-sum bound** `c_bd(g) = 3e^{3g}(1 + 6/g)³` of the local-regularity proof
(QED3.tex 31a47c5 L5941–5943). The calibration reuses the symbol `c_bd` for
`3e^{3γ}c(γ)` (L21033, `boundaryDecayConst`); both bound the unit-bond sum of `e^{-g d(b,b')}`. -/
def photonBondDecayConst (g : ℝ) : ℝ :=
  3 * Real.exp (3 * g) * (1 + 6 / g) ^ 3

/-- **The local-gauge constant** `C_B = C_P^ph[(s_d + 4)c_bd(γ_P) + (2/γ_P + 62/γ_P²)c_bd(γ_P/2)]`
with `s_d = (2L+1)M` (eq:photon-local-regularity-constant, QED3.tex 31a47c5 L5962–5964, L5863),
which "depends only on `C_P^ph, γ_P, L, M`" (L21022–21023). The photon local-regularity
proposition is proved at it: `isLocallyRegular_lineLandauMinimizer_sub_gradient_photonLocalConst`
and, at the photon constants,
`exists_photonConstants_isLocallyRegular_lineLandauMinimizer_photonLocalConst`
(`PhotonLocalGauge`). -/
def photonLocalConst (CPph γP : ℝ) (L : ℕ) (M : ℝ) : ℝ :=
  CPph * (((2 * L + 1) * M + 4) * photonBondDecayConst γP +
    (2 / γP + 62 / γP ^ 2) * photonBondDecayConst (γP / 2))

/-- `C_B ≥ 0` for `C_P^ph ≥ 0`, `γ_P > 0`, `M ≥ 0`. -/
theorem photonLocalConst_nonneg {CPph γP : ℝ} (hC : 0 ≤ CPph) (hγ : 0 < γP) (L : ℕ) {M : ℝ}
    (hM : 0 ≤ M) : 0 ≤ photonLocalConst CPph γP L M := by
  unfold photonLocalConst photonBondDecayConst
  positivity

/-! ### The photon constants at the calibration -/

/-- **The calibrated constants discharge the constant hypotheses of the photon fluctuation
clause** (QED3.tex 31a47c5 L6228–6243, at the calibration L21001–21004 and the photon entry of
eq:constants-M, L20903–20921): for photon constants `γ_P > 0`, `C_P^ph` (the carrier's are the
`∃` constants of `exists_photonConstants_isLocallyRegular_weakenedBasisFluctuation`), `γ^F > 0`
and `M ≥ 1` with `804 α₀ log M ≤ γ_P M`, the calibrated `γ_w = min(γ^F, γ_P/2)`,
`C_w = topConst C^F C^P γ_w M` (`C^P = 116 C_P^ph M^{402 α₀}`) and `R = M^{α₀}`, `α₀ = 1/54`,
satisfy `1 ≤ R`, `2 · 402 log R ≤ γ_P M`, `116 C_P^ph R^{402} ≤ C_w` and `0 < γ_w ≤ γ_P/2`. The
two `c_γ` hypotheses hold at `c_γ = kernelSumConst L γ_w`
(`sum_exp_neg_mul_norm_valMinAbs_site_le_kernelSumConst`,
`sum_exp_neg_mul_setTorusSupDist_sliceBasisSites_le_kernelSumConst`) and the small-charge ones by
`photonSmallCharge_of_runningInventory`. -/
theorem photonClauseConstants_of_calibrated {CPph γP CF γF M : ℝ} (hγP : 0 < γP)
    (hγF : 0 < γF) (hM : 1 ≤ M) (hMγ : 804 * (1 / 54 : ℝ) * Real.log M ≤ γP * M) :
    1 ≤ M ^ (1 / 54 : ℝ) ∧ 2 * 402 * Real.log (M ^ (1 / 54 : ℝ)) ≤ γP * M ∧
      116 * CPph * (M ^ (1 / 54 : ℝ)) ^ 402 ≤
        topConst CF (photonCalibConst CPph M) (topRate γF γP) M ∧
      0 < topRate γF γP ∧ topRate γF γP ≤ γP / 2 := by
  have hM0 : 0 ≤ M := by linarith
  have hlog : Real.log (M ^ (1 / 54 : ℝ)) = 1 / 54 * Real.log M := Real.log_rpow (by linarith) _
  have hpow : (M ^ (1 / 54 : ℝ)) ^ 402 = M ^ (402 / 54 : ℝ) := by
    rw [← Real.rpow_mul_natCast hM0]
    norm_num
  have hγw : 0 < topRate γF γP := lt_min hγF (half_pos hγP)
  refine ⟨Real.one_le_rpow hM (by norm_num), by rw [hlog]; linarith, ?_, hγw,
    topRate_le_right _ _⟩
  rw [hpow]
  exact le_topConst_of_le_topConst₁ hγw.le hM (le_topConst₁_right _ _ _ _)

/-- **The two fluctuation clauses of eq:photon-domain-small-charge from the running inventory**
(QED3.tex 31a47c5 L6243–6244, from the first and fifth conditions of
eq:constants-running-inventory, L21094 and L21097, at `v = -log e`): `p_0 = v^9 ≤ e^{-ε/4}` and
`2 C_w² c_γ² c_C e^{ε/4} ≤ 1` (`c_C = 3 L^{9/2}`). NOT the full display; the full five-clause
display is `photonDomainSmallCharge_of_runningInventory`. -/
theorem photonSmallCharge_of_runningInventory {L : ℕ} {Cw cγ e ε : ℝ} (he : 0 < e)
    (h1 : (-Real.log e) ^ (9 : ℝ) * Real.exp (-(ε / 4) * -Real.log e) ≤ 1)
    (h5 : 2 * Cw ^ 2 * cγ ^ 2 * sliceSumConst L * Real.exp (-(ε / 4) * -Real.log e) ≤ 1) :
    (-Real.log e) ^ (9 : ℝ) ≤ e ^ (-ε / 4) ∧
      2 * Cw ^ 2 * cγ ^ 2 * (3 * (L : ℝ) ^ (9 / 2 : ℝ)) * e ^ (ε / 4) ≤ 1 := by
  have hA : Real.exp (-(ε / 4) * -Real.log e) = e ^ (ε / 4) := by
    rw [Real.rpow_def_of_pos he]
    congr 1
    ring
  have hB : e ^ (-ε / 4) = Real.exp (ε / 4 * -Real.log e) := by
    rw [Real.rpow_def_of_pos he]
    congr 1
    ring
  refine ⟨?_, by rw [← hA]; exact h5⟩
  have h := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (ε / 4 * -Real.log e)).le
  rw [mul_assoc, ← Real.exp_add, show -(ε / 4) * -Real.log e + ε / 4 * -Real.log e = 0 by ring,
    Real.exp_zero, mul_one, one_mul] at h
  rw [hB]
  exact h

/-- **eq:photon-domain-small-charge from the running inventory, all five clauses** (QED3.tex
31a47c5 L6241–6247, at the printed exponents `p₀ = 9`, `p = 19` of L20933 and `t_{3,k} =
e_k^{-3/4+3ε}` of L6211): at `v = -log e`, the inventory entries `T(1, 9, ε/4) ≤ 1`,
`T(2C_w²c_γ²c_C, 0, ε/4) ≤ 1`, `T(8C_B, 19, 3/4 - 3ε) ≤ 1` and `T(8, 0, 3/4 - 7ε/2) ≤ 1` of
eq:constants-running-inventory (L21093–21118, `T(A, d, λ) = A v^d e^{-λ v}`) and the odd
`L ≥ 5` of eq:constants-L (L20882) give `p_{0,k} ≤ e^{-ε/4}`, `2C_w²c_γ²c_C e^{ε/4} ≤ 1`
(`c_C = 3L^{9/2}`), `8 C_B p_k ≤ t_{3,k}`, `8 e^{3/4 - 7ε/2} ≤ 1` and `L^{3/4} ≥ 8/3`. -/
theorem photonDomainSmallCharge_of_runningInventory {L : ℕ} {Cw cγ CB e ε : ℝ} (he : 0 < e)
    (hL : 5 ≤ L)
    (h1 : (-Real.log e) ^ (9 : ℝ) * Real.exp (-(ε / 4) * -Real.log e) ≤ 1)
    (h5 : 2 * Cw ^ 2 * cγ ^ 2 * sliceSumConst L * Real.exp (-(ε / 4) * -Real.log e) ≤ 1)
    (hB : 8 * CB * (-Real.log e) ^ (19 : ℝ) * Real.exp (-(3 / 4 - 3 * ε) * -Real.log e) ≤ 1)
    (h8 : 8 * Real.exp (-(3 / 4 - 7 * ε / 2) * -Real.log e) ≤ 1) :
    (-Real.log e) ^ (9 : ℝ) ≤ e ^ (-ε / 4) ∧
      2 * Cw ^ 2 * cγ ^ 2 * (3 * (L : ℝ) ^ (9 / 2 : ℝ)) * e ^ (ε / 4) ≤ 1 ∧
      8 * CB * (-Real.log e) ^ (19 : ℝ) ≤ e ^ (-(3 / 4 : ℝ) + 3 * ε) ∧
      8 * e ^ (3 / 4 - 7 * ε / 2) ≤ 1 ∧ (8 / 3 : ℝ) ≤ (L : ℝ) ^ (3 / 4 : ℝ) := by
  obtain ⟨hc1, hc2⟩ := photonSmallCharge_of_runningInventory (L := L) he h1 h5
  refine ⟨hc1, hc2, ?_, ?_, ?_⟩
  · have hT : e ^ (-(3 / 4 : ℝ) + 3 * ε) = Real.exp ((3 / 4 - 3 * ε) * -Real.log e) := by
      rw [Real.rpow_def_of_pos he]
      congr 1
      ring
    have h := mul_le_mul_of_nonneg_right hB (Real.exp_pos ((3 / 4 - 3 * ε) * -Real.log e)).le
    rw [mul_assoc, ← Real.exp_add,
      show -(3 / 4 - 3 * ε) * -Real.log e + (3 / 4 - 3 * ε) * -Real.log e = 0 by ring,
      Real.exp_zero, mul_one, one_mul] at h
    rw [hT]
    exact h
  · have hT : e ^ (3 / 4 - 7 * ε / 2) = Real.exp (-(3 / 4 - 7 * ε / 2) * -Real.log e) := by
      rw [Real.rpow_def_of_pos he]
      congr 1
      ring
    rw [hT]
    exact h8
  · have hL5 : (5 : ℝ) ≤ L := by exact_mod_cast hL
    have hL0 : (0 : ℝ) ≤ L := by positivity
    have key : ((L : ℝ) ^ (3 / 4 : ℝ)) ^ (4 : ℕ) = (L : ℝ) ^ (3 : ℕ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hL0]
      norm_num
    refine le_of_pow_le_pow_left₀ (by norm_num : (4 : ℕ) ≠ 0) (by positivity) ?_
    rw [key]
    have h125 := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 5) hL5 3
    norm_num at h125 ⊢
    linarith

/-! ### The field-row constant `C_W` -/

/-- **The field-row constant** `C_W = 28 C_w² c_γ` (QED3.tex 31a47c5 L11781, L21014). -/
def wFieldRowConst (Cw cγ : ℝ) : ℝ :=
  28 * Cw ^ 2 * cγ

/-- **Scalar matrix-row reduction of eq:rgnl-W-bound at `C_W`** (QED3.tex 31a47c5 L11779–11781,
L11795–11796, L11812–11814; NOT the source instance at the weakened families `H`, `Γ`): rows
`4C_w` of `H`, `H̄` and `C_w c_γ` of `Γ`, with `C_w c_γ ≥ 1` and `w_W ≤ 7`, give rows at most
`C_W` of `w_W (HΓ)` and `w_W H̄` (`sum_norm_mul_le_of_rows`). -/
theorem sum_norm_mul_le_wFieldRowConst {m K K' n : Type*} [Fintype K] [Fintype K'] [Fintype n]
    (H : Matrix m K ℂ) (Γ : Matrix K K' ℂ) (Hb : Matrix m n ℂ) {Cw cγ wW : ℝ} (hwW7 : wW ≤ 7)
    (hone : 1 ≤ Cw * cγ) (hH : ∀ a, ∑ j, ‖H a j‖ ≤ 4 * Cw) (hΓ : ∀ k, ∑ j, ‖Γ k j‖ ≤ Cw * cγ)
    (hHb : ∀ a, ∑ j, ‖Hb a j‖ ≤ 4 * Cw) (a : m) :
    wW * ∑ j, ‖(H * Γ) a j‖ ≤ wFieldRowConst Cw cγ ∧
      wW * ∑ j, ‖Hb a j‖ ≤ wFieldRowConst Cw cγ :=
  sum_norm_mul_le_of_rows H Γ Hb hwW7 hone hH hΓ hHb a

/-- **`C_w c_γ ≥ 1` at the calibrated constants** (QED3.tex 31a47c5 L11241, the hypothesis of
eq:rgnl-W-bound): `C_w = 64 K_pol C_w^{(1)} ≥ 256` for `M ≥ 1`, and `c_γ ≥ 1`. -/
theorem one_le_topConst_mul_kernelSumConst {L : ℕ} (hL : 1 ≤ L) {γw : ℝ} (hγ : 0 < γw)
    (CF CP : ℝ) {M : ℝ} (hM : 1 ≤ M) : 1 ≤ topConst CF CP γw M * kernelSumConst L γw := by
  have hc := one_le_kernelSumConst hL hγ
  have hK := Polymer.one_le_count₀
  have hr : 1 ≤ M ^ (27 / 54 : ℝ) := Real.one_le_rpow hM (by norm_num)
  have he : 1 ≤ Real.exp (2 * γw) := Real.one_le_exp (by positivity)
  have h1 : 4 * 1 * 1 ≤ 4 * Real.exp (2 * γw) * M ^ (27 / 54 : ℝ) := by gcongr
  have h2 : 4 * Real.exp (2 * γw) * M ^ (27 / 54 : ℝ) ≤ topConst₁ CF CP γw M := le_max_right _ _
  have hw : 1 ≤ topConst CF CP γw M := by
    rw [topConst]
    nlinarith
  nlinarith

/-! ### The terminal response constants `C_K'`, `C_H`, `C_V^ins` -/

/-- **The enlarged-derivative constant** `C_K' = 1328 𝒮²` (QED3.tex 31a47c5 L21046). -/
def enlargedDerivConst (𝒮 : ℝ) : ℝ :=
  1328 * 𝒮 ^ 2

/-- **The weighted clause of `‖∂_B D‖_w ≤ C_K' ε`, as a reduction** ([TP1]
(interacting-enlarged-derivative); QED3.tex 31a47c5 L17714–17716, L21046; the unweighted
support-sum clause of L17714–17716 is NOT stated):
`ChamberDirac.blockMajorantNorm_terminalCoarseMapsDeriv_le` at `C_K' = 1328 𝒮²`. -/
theorem blockMajorantNorm_terminalCoarseMapsDeriv_le_enlargedDerivConst {Y ι κ : Type*}
    [Fintype Y] [DecidableEq Y] [Fintype ι] [Fintype κ] [DecidableEq ι] (p : ι → Y)
    (p' : κ → Y) {w : Y → Y → NNReal} (hw : ∀ i j k, w i k ≤ w i j * w j k)
    {R R₁ : Matrix ι ι ℂ} {Q Q₁ : Matrix κ ι ℂ} {Q' Q'₁ : Matrix ι κ ℂ} {b : ℝ} (hb0 : 0 ≤ b)
    (hb1 : b ≤ 1) {𝒮 ε : ℝ} (h𝒮 : 1 ≤ 𝒮) (hε : 0 ≤ ε)
    (hS : (Matrix.blockMajorantNorm w p p (ChamberDirac.terminalPropagatorMaps R Q Q' b) : ℝ) ≤
      2 * 𝒮)
    (hFB : (Matrix.blockMajorantNorm w p p
      (ChamberDirac.terminalFineMapsDeriv b Q Q' R₁ Q₁ Q'₁) : ℝ) ≤ 146 * ε)
    (hQ : (Matrix.blockMajorantNorm w p' p Q : ℝ) ≤ 3 / 2)
    (hQ' : (Matrix.blockMajorantNorm w p p' Q' : ℝ) ≤ 3 / 2)
    (hQ₁ : (Matrix.blockMajorantNorm w p' p Q₁ : ℝ) ≤ 9 / 4 * ε)
    (hQ'₁ : (Matrix.blockMajorantNorm w p p' Q'₁ : ℝ) ≤ 9 / 4 * ε) :
    (Matrix.blockMajorantNorm w p' p'
      (ChamberDirac.terminalCoarseMapsDeriv b R Q Q' R₁ Q₁ Q'₁) : ℝ) ≤ enlargedDerivConst 𝒮 * ε :=
  ChamberDirac.blockMajorantNorm_terminalCoarseMapsDeriv_le p p' hw hb0 hb1 h𝒮 hε
    hS hFB hQ hQ' hQ₁ hQ'₁

/-- **The leg-derivative constant** `C_H = 203 M (C^F)²` (QED3.tex 31a47c5 L21047). -/
def legDerivConst (M CF : ℝ) : ℝ :=
  203 * M * CF ^ 2

/-- **The leg and mixed coefficients are below `C_H` at the calibrated `C^F`** (QED3.tex 31a47c5
L21044–21047, the constants of [TP1] (interacting-leg-first) and the mixed coarse derivative):
for `M ≥ 1`, `C = C^F` (`≥ 4`), `149C² + 11C ≤ C_H`, `(4/3)149C² + 4MC ≤ C_H` and
`(1341/4)C² + (64935/2)C³ ≤ C_H²`. -/
theorem legDerivConst_bounds (L : ℕ) (a' κ' : ℝ) {M : ℝ} (hM : 1 ≤ M) :
    149 * fermionCalibConst L a' κ' M ^ 2 + 11 * fermionCalibConst L a' κ' M ≤
        legDerivConst M (fermionCalibConst L a' κ' M) ∧
      4 / 3 * (149 * fermionCalibConst L a' κ' M ^ 2) + 4 * M * fermionCalibConst L a' κ' M ≤
        legDerivConst M (fermionCalibConst L a' κ' M) ∧
      1341 / 4 * fermionCalibConst L a' κ' M ^ 2 + 64935 / 2 * fermionCalibConst L a' κ' M ^ 3 ≤
        legDerivConst M (fermionCalibConst L a' κ' M) ^ 2 := by
  have hC : 1 ≤ fermionCalibConst L a' κ' M := by
    linarith [four_le_fermionCalibConst L a' κ' M]
  exact ⟨ChamberDirac.terminalLegDerivativeShortConstant_le hM hC,
    ChamberDirac.terminalLegDerivativeLongConstant_le hM hC,
    ChamberDirac.terminalCoarseMixedConstant_le hM hC⟩

/-- **The insertion constant** `C_V^ins = 10³ C_H² s_F⁴ K_pol`, `s_F = (24/γ^F)³` (QED3.tex
31a47c5 L18532–18533). The insertion bounds eq:interacting-differentiated-norms it serves are
owed (Divergences QED3-ORDERED-CALIBRATION). -/
def insertionConst (CH γF : ℝ) : ℝ :=
  10 ^ 3 * CH ^ 2 * ((24 / γF) ^ 3) ^ 4 * Polymer.count₀

/-- **The calibration's form of `C_V^ins`** (QED3.tex 31a47c5 L21056:
`C_V^ins = 10³ C_H² (24/γ^F)^{12} K_pol`, `K_pol = 72^{54}/36`). -/
theorem insertionConst_eq (CH γF : ℝ) :
    insertionConst CH γF = 10 ^ 3 * CH ^ 2 * (24 / γF) ^ 12 * (72 ^ 54 / 36) := by
  rw [insertionConst, Polymer.count₀_eq, ← pow_mul]

/-! ### The polymer sum `c_κ` -/

open Classical in
/-- **The polymer sum** `c_κ = sup_□ ∑_{X ⊃ □} e^{-κ d_M(X)}` over the wall-connected polymers of
the torus `(ℤ/N)³` (QED3.tex 31a47c5 L14826–14828). -/
def polymerSumConst (N : ℕ) [NeZero N] (κ : ℝ) : ℝ :=
  ⨆ q : Fin 3 → ZMod N, ∑ X ∈ Finset.univ.filter (fun X : Finset (Fin 3 → ZMod N) ↦ q ∈ X ∧
    ((SimpleGraph.cubeWallGraph (Fin 3) (ZMod N)).induce (X : Set (Fin 3 → ZMod N))).Connected),
      Real.exp (-κ * Polymer.size N X)

/-- **`c_κ ≤ K_pol`** (QED3.tex 31a47c5 L14827–14828, L21042) for `κ ≥ κ₀`
(`Polymer.sum_exp_neg_mul_size_le`, [RN1, eq:polymer-counting]). -/
theorem polymerSumConst_le_count₀ (N : ℕ) [NeZero N] {κ : ℝ} (hκ : Polymer.decay₀ ≤ κ) :
    polymerSumConst N κ ≤ Polymer.count₀ := by
  unfold polymerSumConst
  exact ciSup_le fun q ↦
    Polymer.sum_exp_neg_mul_size_le q _ (fun X hX ↦ (Finset.mem_filter.1 hX).2) hκ

/-- **`c_κ ≥ 1`** (QED3.tex 31a47c5 L21042): the single cube contributes `e^{-κ·0} = 1`. -/
theorem one_le_polymerSumConst (N : ℕ) [NeZero N] (κ : ℝ) : 1 ≤ polymerSumConst N κ := by
  unfold polymerSumConst
  refine le_ciSup_of_le (Set.finite_range _).bddAbove 0 ?_
  refine le_trans (le_of_eq ?_) (Finset.single_le_sum
    (f := fun X ↦ Real.exp (-κ * Polymer.size N X)) (fun X _ ↦ (Real.exp_pos _).le)
    (a := ({0} : Finset (Fin 3 → ZMod N))) ?_)
  · simp [Polymer.size_singleton]
  · rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, Finset.mem_singleton_self _, ?_⟩
    rw [Finset.coe_singleton, SimpleGraph.induce_singleton_eq_top]
    exact SimpleGraph.connected_top

/-! ### The twist constants `C_Σ`, `γ_Σ` -/

/-- **The free pressure error** `ε₅(x) = C_6 log(1/(1 - e^{-κ_{(0)} x}))` (eq:term-epsilon-five,
QED3.tex 31a47c5 L14539–14543). -/
def freePressureError (C6 κ0 x : ℝ) : ℝ :=
  C6 * Real.log (1 / (1 - Real.exp (-(κ0 * x))))

/-- **The fine ratio bound** (QED3.tex 31a47c5 L14796–14803): for `μ ≥ μ_- > 0`, `ℓ ≥ 1`,
`C_6 ≥ 0`, `κ_{(0)} > 0`, `2ε₅(μℓ) ≤ 2C_6/(1 - e^{-κ_{(0)}μ_-}) e^{-κ_{(0)}μ_-ℓ}`. -/
theorem two_mul_freePressureError_le {C6 κ0 μ μm ℓ : ℝ} (hC6 : 0 ≤ C6) (hκ : 0 < κ0)
    (hμm : 0 < μm) (hμ : μm ≤ μ) (hℓ : 1 ≤ ℓ) :
    2 * freePressureError C6 κ0 (μ * ℓ) ≤
      2 * C6 / (1 - Real.exp (-(κ0 * μm))) * Real.exp (-(κ0 * μm * ℓ)) := by
  have hℓ0 : (0 : ℝ) ≤ ℓ := by linarith
  have hκμ : 0 < κ0 * μm := mul_pos hκ hμm
  have hmono : κ0 * μm * ℓ ≤ κ0 * (μ * ℓ) := by
    have h := mul_le_mul_of_nonneg_left hμ (mul_nonneg hκ.le hℓ0)
    calc κ0 * μm * ℓ = κ0 * ℓ * μm := by ring
      _ ≤ κ0 * ℓ * μ := h
      _ = κ0 * (μ * ℓ) := by ring
  have hone : κ0 * μm ≤ κ0 * μm * ℓ := le_mul_of_one_le_right hκμ.le hℓ
  set t := Real.exp (-(κ0 * (μ * ℓ))) with ht
  set s := Real.exp (-(κ0 * μm * ℓ)) with hs
  have hd : 0 < 1 - Real.exp (-(κ0 * μm)) := by
    rw [sub_pos]; exact Real.exp_lt_one_iff.2 (by linarith)
  have hts : t ≤ s := Real.exp_le_exp.2 (by linarith)
  have hd' : 1 - Real.exp (-(κ0 * μm)) ≤ 1 - t := by
    have : t ≤ Real.exp (-(κ0 * μm)) := Real.exp_le_exp.2 (by linarith)
    linarith
  have h1t : 0 < 1 - t := hd.trans_le hd'
  have hlog : Real.log (1 / (1 - t)) ≤ t / (1 - t) := by
    have h := Real.one_sub_inv_le_log_of_pos h1t
    rw [one_div, Real.log_inv]
    have : 1 - (1 - t)⁻¹ = -(t / (1 - t)) := by field_simp; ring
    linarith
  have hfrac : t / (1 - t) ≤ s / (1 - Real.exp (-(κ0 * μm))) :=
    div_le_div₀ (Real.exp_pos _).le hts hd hd'
  unfold freePressureError
  rw [← ht]
  calc 2 * (C6 * Real.log (1 / (1 - t))) ≤ 2 * (C6 * (s / (1 - Real.exp (-(κ0 * μm))))) := by
        gcongr
        exact hlog.trans hfrac
    _ = 2 * C6 / (1 - Real.exp (-(κ0 * μm))) * s := by ring

/-- **The coarse twist constant** `C_D = 128 g_1 C_K' / (1 - e^{-c_τ})³` (QED3.tex 31a47c5
L14793–14794). The Fourier bound `|log R^tw_θ| ≤ C_D ℓ² e^{-c_τ ℓ}` it serves is
`AffineSignedPerm.abs_log_det_div_le_twistDetConst` (CoarseTwist), a reduction to the operator
inputs (owed at `D_k(c_θ)`: Divergences QED3-ORDERED-CALIBRATION); its Fourier summation step is
`norm_tsum_le_twistDetConst`. -/
def twistDetConst (g1 CK' cτ : ℝ) : ℝ :=
  128 * g1 * CK' / (1 - Real.exp (-cτ)) ^ 3

/-- **The `ℓ¹` exponential sum over `ℤ³ \ 0`** (QED3.tex 31a47c5 L14786–14787, the equality):
`∑_{m ≠ 0} e^{-τ|m|₁} = ((1 + e^{-τ}) / (1 - e^{-τ}))³ - 1` for `τ > 0`. -/
theorem hasSum_exp_neg_mul_sum_natAbs_ne_zero {τ : ℝ} (hτ : 0 < τ) :
    HasSum (fun m : ({m : Fin 3 → ℤ | m ≠ 0} : Set (Fin 3 → ℤ)) ↦
        Real.exp (-(τ * ∑ ν, ((m.1 ν).natAbs : ℝ))))
      (((1 + Real.exp (-τ)) / (1 - Real.exp (-τ))) ^ 3 - 1) := by
  set q := Real.exp (-τ)
  have hq1 : q < 1 := Real.exp_lt_one_iff.2 (by linarith)
  have hfull := hasSum_fin_prod (hasSum_pow_natAbs (Real.exp_pos (-τ)).le hq1)
    (fun k ↦ pow_nonneg (Real.exp_pos (-τ)).le _) 3
  have hf : (fun x : Fin 3 → ℤ ↦ ∏ i, q ^ (x i).natAbs) =
      fun m ↦ Real.exp (-(τ * ∑ ν, ((m ν).natAbs : ℝ))) := by
    funext m
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib, Real.exp_sum]
    refine Finset.prod_congr rfl fun ν _ ↦ ?_
    rw [← Real.exp_nat_mul]
    ring_nf
  rw [hf] at hfull
  have h0 := hasSum_ite_eq (0 : Fin 3 → ℤ) (1 : ℝ)
  have key : HasSum (({m : Fin 3 → ℤ | m ≠ 0} : Set (Fin 3 → ℤ)).indicator
      fun m : Fin 3 → ℤ ↦ Real.exp (-(τ * ∑ ν, ((m ν).natAbs : ℝ))))
      (((1 + q) / (1 - q)) ^ 3 - 1) := by
    convert hfull.sub h0 using 1
    funext m
    by_cases hm : m = 0
    · subst hm
      simp
    · simp [Set.indicator, hm]
  exact (hasSum_subtype_iff_indicator).2 key

/-- **The twist Fourier summation** (QED3.tex 31a47c5 L14784–14789): for `0 < c_τ ≤ τ`,
`∑_{m ≠ 0} e^{-τ|m|₁} = ((1 + e^{-τ}) / (1 - e^{-τ}))³ - 1 ≤ 8e^{-τ} / (1 - e^{-c_τ})³`. -/
theorem tsum_exp_neg_mul_sum_natAbs_ne_zero_le {τ cτ : ℝ} (hc : 0 < cτ) (hcτ : cτ ≤ τ) :
    ∑' m : ({m : Fin 3 → ℤ | m ≠ 0} : Set (Fin 3 → ℤ)),
        Real.exp (-(τ * ∑ ν, ((m.1 ν).natAbs : ℝ))) =
      ((1 + Real.exp (-τ)) / (1 - Real.exp (-τ))) ^ 3 - 1 ∧
    ((1 + Real.exp (-τ)) / (1 - Real.exp (-τ))) ^ 3 - 1 ≤
      8 * Real.exp (-τ) / (1 - Real.exp (-cτ)) ^ 3 := by
  refine ⟨(hasSum_exp_neg_mul_sum_natAbs_ne_zero (hc.trans_le hcτ)).tsum_eq, ?_⟩
  set q := Real.exp (-τ)
  have hq0 : 0 ≤ q := (Real.exp_pos _).le
  have hqc : q ≤ Real.exp (-cτ) := Real.exp_le_exp.2 (by linarith)
  have hc1 : Real.exp (-cτ) < 1 := Real.exp_lt_one_iff.2 (by linarith)
  have hd : 0 < 1 - Real.exp (-cτ) := by linarith
  have hd' : 0 < 1 - q := by linarith
  have hq1 : q ≤ 1 := by linarith
  have e : ((1 + q) / (1 - q)) ^ 3 - 1 = (6 * q + 2 * q ^ 3) / (1 - q) ^ 3 := by
    field_simp
    ring
  rw [e]
  have hq3 : q ^ 3 ≤ q := by
    calc q ^ 3 = q * q ^ 2 := by ring
      _ ≤ q * 1 := mul_le_mul_of_nonneg_left (pow_le_one₀ hq0 hq1) hq0
      _ = q := mul_one q
  calc (6 * q + 2 * q ^ 3) / (1 - q) ^ 3 ≤ 8 * q / (1 - q) ^ 3 :=
        div_le_div_of_nonneg_right (by linarith) (by positivity)
    _ ≤ 8 * q / (1 - Real.exp (-cτ)) ^ 3 :=
        div_le_div_of_nonneg_left (by positivity) (by positivity)
          (pow_le_pow_left₀ hd.le (by linarith) 3)

/-- **The Fourier summation step of the coarse twist bound, as a reduction** (QED3.tex 31a47c5
L14776–14794): if the Fourier coefficients of `F(θ) = log det D_k(c_θ)` obey
`|F̂(m)| ≤ 8 g_1 C_K' ℓ² e^{-c_τ ℓ |m|₁}`, any family `b_m` with `‖b_m‖ ≤ 2|F̂(m)|` bound (the
terms `F̂(m)(e^{2πi m·θ} - 1)` of `F(θ) - F(0)`) sums to at most `C_D ℓ² e^{-c_τ ℓ}` for
`ℓ ≥ 1`, `c_τ > 0`. NOT the source bound `|log R^tw_θ| ≤ C_D ℓ² e^{-c_τ ℓ}`: the coefficient
bound is `AffineSignedPerm.norm_mFourierCoeff_log_det_le_twist` (CoarseTwist) from the operator
inputs (`4ℓ³` components, `‖D⁻¹‖ ≤ g₁`, `‖∂_θ D‖ ≤ 2C_K'/ℓ`, analyticity and periodicity on the
strip), whose instance at `D_k(c_θ)` is owed in part (Divergences QED3-ORDERED-CALIBRATION). -/
theorem norm_tsum_le_twistDetConst {E : Type*} [NormedAddCommGroup E] [CompleteSpace E]
    {g1 CK' cτ ℓ : ℝ} (hg1 : 0 ≤ g1) (hCK : 0 ≤ CK') (hc : 0 < cτ) (hℓ : 1 ≤ ℓ)
    (b : ({m : Fin 3 → ℤ | m ≠ 0} : Set (Fin 3 → ℤ)) → E)
    (hb : ∀ m, ‖b m‖ ≤ 2 * (8 * g1 * CK' * ℓ ^ 2 *
      Real.exp (-(cτ * ℓ * ∑ ν, ((m.1 ν).natAbs : ℝ))))) :
    ‖∑' m, b m‖ ≤ twistDetConst g1 CK' cτ * ℓ ^ 2 * Real.exp (-(cτ * ℓ)) := by
  have hτ : cτ ≤ cτ * ℓ := le_mul_of_one_le_right hc.le hℓ
  have hS := hasSum_exp_neg_mul_sum_natAbs_ne_zero (hc.trans_le hτ)
  obtain ⟨-, hle⟩ := tsum_exp_neg_mul_sum_natAbs_ne_zero_le hc hτ
  have hK : 0 ≤ 16 * g1 * CK' * ℓ ^ 2 := by positivity
  have hsum : Summable fun m : ({m : Fin 3 → ℤ | m ≠ 0} : Set (Fin 3 → ℤ)) ↦
      16 * g1 * CK' * ℓ ^ 2 * Real.exp (-(cτ * ℓ * ∑ ν, ((m.1 ν).natAbs : ℝ))) :=
    hS.summable.mul_left _
  have hb' : ∀ m, ‖b m‖ ≤ 16 * g1 * CK' * ℓ ^ 2 *
      Real.exp (-(cτ * ℓ * ∑ ν, ((m.1 ν).natAbs : ℝ))) := fun m ↦ (hb m).trans (le_of_eq (by ring))
  have hd : 0 < 1 - Real.exp (-cτ) := by
    have := Real.exp_lt_one_iff.2 (neg_lt_zero.2 hc)
    linarith
  calc ‖∑' m, b m‖ ≤ ∑' m : ({m : Fin 3 → ℤ | m ≠ 0} : Set (Fin 3 → ℤ)),
        16 * g1 * CK' * ℓ ^ 2 * Real.exp (-(cτ * ℓ * ∑ ν, ((m.1 ν).natAbs : ℝ))) :=
        tsum_of_norm_bounded hsum.hasSum hb'
    _ = 16 * g1 * CK' * ℓ ^ 2 * (((1 + Real.exp (-(cτ * ℓ))) /
        (1 - Real.exp (-(cτ * ℓ)))) ^ 3 - 1) := by rw [tsum_mul_left, hS.tsum_eq]
    _ ≤ 16 * g1 * CK' * ℓ ^ 2 * (8 * Real.exp (-(cτ * ℓ)) / (1 - Real.exp (-cτ)) ^ 3) :=
        mul_le_mul_of_nonneg_left hle hK
    _ = twistDetConst g1 CK' cτ * ℓ ^ 2 * Real.exp (-(cτ * ℓ)) := by
        unfold twistDetConst
        field_simp
        ring

/-- **The twist rate** `γ_Σ = min{c_τ, κ_{(0)} μ_-}` (QED3.tex 31a47c5 L14808; `μ_- = L^{-3}`,
L21051–21052). -/
def twistPenaltyRate (cτ κ0 μm : ℝ) : ℝ :=
  min cτ (κ0 * μm)

/-- **The twist constant** `C_Σ = C_D + 2C_6/(1 - e^{-κ_{(0)} μ_-})` (QED3.tex 31a47c5 L14809). -/
def twistPenaltyConst (CD C6 κ0 μm : ℝ) : ℝ :=
  CD + 2 * C6 / (1 - Real.exp (-(κ0 * μm)))

/-- **The triangle inequality of `prop:term-block-twist`** (QED3.tex 31a47c5 L14805–14810): for
`ℓ ≥ 1`, `μ ≥ μ_- > 0`, `C_D, C_6 ≥ 0`, `κ_{(0)} > 0`, if `|a| ≤ C_D ℓ² e^{-c_τ ℓ}` (the coarse
twist) and `|b| ≤ 2ε₅(μℓ)` (the fine ratio), then `|a - b| ≤ C_Σ ℓ² e^{-γ_Σ ℓ}`. -/
theorem abs_sub_le_twistPenaltyConst {CD C6 κ0 cτ μ μm ℓ a b : ℝ} (hCD : 0 ≤ CD) (hC6 : 0 ≤ C6)
    (hκ : 0 < κ0) (hμm : 0 < μm) (hμ : μm ≤ μ) (hℓ : 1 ≤ ℓ)
    (ha : |a| ≤ CD * ℓ ^ 2 * Real.exp (-(cτ * ℓ)))
    (hb : |b| ≤ 2 * freePressureError C6 κ0 (μ * ℓ)) :
    |a - b| ≤
      twistPenaltyConst CD C6 κ0 μm * ℓ ^ 2 * Real.exp (-(twistPenaltyRate cτ κ0 μm * ℓ)) := by
  have hb' := hb.trans (two_mul_freePressureError_le hC6 hκ hμm hμ hℓ)
  have hd : 0 < 1 - Real.exp (-(κ0 * μm)) := by
    rw [sub_pos]; exact Real.exp_lt_one_iff.2 (by linarith [mul_pos hκ hμm])
  have hA : 0 ≤ 2 * C6 / (1 - Real.exp (-(κ0 * μm))) := by positivity
  have hℓ0 : 0 ≤ ℓ := by linarith
  have hℓ2 : 1 ≤ ℓ ^ 2 := one_le_pow₀ hℓ
  have e1 : Real.exp (-(cτ * ℓ)) ≤ Real.exp (-(twistPenaltyRate cτ κ0 μm * ℓ)) :=
    Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_right (min_le_left _ _) hℓ0))
  have e2 : Real.exp (-(κ0 * μm * ℓ)) ≤ Real.exp (-(twistPenaltyRate cτ κ0 μm * ℓ)) :=
    Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_right (min_le_right _ _) hℓ0))
  have hE : 0 ≤ Real.exp (-(twistPenaltyRate cτ κ0 μm * ℓ)) := (Real.exp_pos _).le
  have hX : Real.exp (-(twistPenaltyRate cτ κ0 μm * ℓ)) ≤
      ℓ ^ 2 * Real.exp (-(twistPenaltyRate cτ κ0 μm * ℓ)) := le_mul_of_one_le_left hE hℓ2
  calc |a - b| ≤ |a| + |b| := abs_sub _ _
    _ ≤ CD * ℓ ^ 2 * Real.exp (-(cτ * ℓ)) +
        2 * C6 / (1 - Real.exp (-(κ0 * μm))) * Real.exp (-(κ0 * μm * ℓ)) := add_le_add ha hb'
    _ ≤ CD * ℓ ^ 2 * Real.exp (-(twistPenaltyRate cτ κ0 μm * ℓ)) +
        2 * C6 / (1 - Real.exp (-(κ0 * μm))) *
          (ℓ ^ 2 * Real.exp (-(twistPenaltyRate cτ κ0 μm * ℓ))) := by
        gcongr
        exact e2.trans hX
    _ = twistPenaltyConst CD C6 κ0 μm * ℓ ^ 2 *
        Real.exp (-(twistPenaltyRate cτ κ0 μm * ℓ)) := by
        unfold twistPenaltyConst
        ring

end AbelianGauge
