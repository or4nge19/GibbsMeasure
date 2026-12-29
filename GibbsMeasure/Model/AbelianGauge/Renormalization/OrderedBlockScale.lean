/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.Constants
public import GibbsMeasure.Model.ChamberDirac.ZeroRowBounds
public import GibbsMeasure.Mathlib.Analysis.Matrix.CommonRate

/-!
# The block scale of `prop:ordered-constants` at the printed constants

[QED3] `prop:ordered-constants`, proof (QED3.tex 31a47c5 L20900–20929): "After `L` is fixed, the
photon and fermion estimates fix `a'`, `C_V`, `γ_w` and `γ_P` … Put `N_c = (2L+1)³` and
`κ̂ = N_c κ + log(6c_X) > 0` … Put `α₀ = 1/54`, `κ' = κ_w + κ₀` and
`M_F = max {4L+1, (108π C_V a')², 108π C_V a' exp(27κ')}`. Choose `M` to be a power of `L`
satisfying eq:constants-M … All these conditions hold for every sufficiently large power of `L`.
For the last one, `log x ≤ √x` on `x ≥ 1` gives the sufficient lower bound
`M ≥ (804α₀/γ_P)²`. The definition of `M_F` gives the two fermion conditions in
eq:weakened-walk-contraction, because `27α₀ = 1/2`."

Here `κ_w = κ + κ₀ + 3` (L11220, L11779), so `κ' = κ + 2κ₀ + 3`; `M_F` is the carrier's
`AffineSignedPerm.fermionThreshold`.

## Main results

* `orderedCellCount`, `orderedKappaHat`: the printed `N_c` and `κ̂`; `orderedKappaHat_pos`.
* `eventually_blockScale_power`: the six conditions of eq:constants-M at free constants hold for
  every sufficiently large power of `L` (the eventual form of `exists_blockScale_power`).
* `eventually_blockScale_constantsM`: eq:constants-M at the printed `α₀ = 1/54`, `κ̂` and `M_F`
  holds for every sufficiently large power of `L` (L20913–20921).
* `mul_log_le_of_sq_le`: `M ≥ (804α₀/γ_P)²` is sufficient for the last condition (L20921–20923).
* `weakenedWalkContraction_of_fermionThreshold_le`: `M ≥ M_F` gives eq:weakened-walk-contraction
  (L7516–7519) at `α₀ = 1/54` (L20924–20926).
-/

@[expose] public section

noncomputable section

open Filter
open scoped Topology

namespace AbelianGauge

/-- **The cell count** `N_c = (2L+1)³` of `prop:ordered-constants` (QED3.tex 31a47c5 L20903). -/
def orderedCellCount (L : ℕ) : ℕ := (2 * L + 1) ^ 3

/-- **The exponent** `κ̂ = N_c κ + log(6c_X)` of eq:constants-M (QED3.tex 31a47c5 L20903–20904),
`c_X = 54`. -/
def orderedKappaHat (L : ℕ) (κ : ℝ) : ℝ :=
  orderedCellCount L * κ + Real.log (6 * orderedVolumeConstant)

/-- **`κ̂ > 0`** (QED3.tex 31a47c5 L20904), for `κ ≥ 0` (the source's `κ ≥ 7κ₀ + 7` is a case). -/
theorem orderedKappaHat_pos (L : ℕ) {κ : ℝ} (hκ : 0 ≤ κ) : 0 < orderedKappaHat L κ := by
  have h : 0 < Real.log (6 * orderedVolumeConstant) :=
    Real.log_pos (by norm_num [orderedVolumeConstant])
  unfold orderedKappaHat
  positivity

/-- **The block-scale conditions hold for every sufficiently large power of `L`**: for a natural
base `L ≥ 2`, positive rates `γ_w, γ_P` and a positive exponent `α₀`, eventually in `m` the power
`M = L^m` satisfies the six conditions of eq:constants-M (QED3.tex 31a47c5 L20913–20919). -/
theorem eventually_blockScale_power {L : ℕ} (hL : 2 ≤ L) {γ_w γ_P α₀ κHat M_F : ℝ}
    (hγw : 0 < γ_w) (hγP : 0 < γ_P) (hα₀ : 0 < α₀) :
    ∀ᶠ m : ℕ in atTop, (L : ℝ) ^ 2 ≤ (L : ℝ) ^ m ∧ 4 * (L : ℝ) < (L : ℝ) ^ m ∧
      16 ≤ γ_w * (L : ℝ) ^ m ∧ 1 + Real.exp κHat ≤ ((L : ℝ) ^ m) ^ α₀ ∧ M_F ≤ (L : ℝ) ^ m ∧
        804 * α₀ * Real.log ((L : ℝ) ^ m) ≤ γ_P * (L : ℝ) ^ m := by
  have hL' : (1 : ℝ) < L := by exact_mod_cast (lt_of_lt_of_le one_lt_two hL)
  have hMtop : Tendsto (fun n : ℕ ↦ ((L : ℝ) ^ n)) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt hL'
  have hratio : Tendsto (fun x : ℝ ↦ (804 * α₀) * Real.log x / x) atTop (𝓝 0) := by
    simpa only [id_eq] using
      (Real.isLittleO_log_id_atTop.const_mul_left (804 * α₀)).tendsto_div_nhds_zero
  have hlog := (hratio.comp hMtop).eventually (Iic_mem_nhds hγP)
  filter_upwards [hMtop.eventually_ge_atTop ((L : ℝ) ^ 2),
    hMtop.eventually_gt_atTop (4 * (L : ℝ)),
    (hMtop.const_mul_atTop hγw).eventually_ge_atTop 16,
    ((tendsto_rpow_atTop hα₀).comp hMtop).eventually_ge_atTop (1 + Real.exp κHat),
    hMtop.eventually_ge_atTop M_F, hlog] with n hnL2 hn4L hnγw hnα hnMF hnlog
  have hMpos : 0 < ((L : ℝ) ^ n) := pow_pos (zero_lt_one.trans hL') _
  have hnlog' := (div_le_iff₀ hMpos).1 hnlog
  exact ⟨hnL2, hn4L, hnγw, hnα, hnMF, by simpa [mul_assoc] using hnlog'⟩

/-- **[QED3] eq:constants-M at the printed constants** (QED3.tex 31a47c5 L20903–20921: "Put
`N_c = (2L+1)³` and `κ̂ = N_c κ + log(6c_X)` … Put `α₀ = 1/54`, `κ' = κ_w + κ₀` and
`M_F = max{4L+1, (108πC_V a')², 108πC_V a' exp(27κ')}` … All these conditions hold for every
sufficiently large power of `L`"): for a natural `L ≥ 2` (the source's odd `L ≥ 5` is a case),
every `κ, C_V, a'` and positive `γ_w, γ_P`, eventually in `m` the power `M = L^m` satisfies
`M ≥ L²`, `M > 4L`, `γ_w M ≥ 16`, `M^{α₀} ≥ 1 + exp κ̂`, `M ≥ M_F`, `804 α₀ log M ≤ γ_P M` at
`α₀ = 1/54`, `κ' = (κ + κ₀ + 3) + κ₀`. -/
theorem eventually_blockScale_constantsM {L : ℕ} (hL : 2 ≤ L) (κ C_V a' : ℝ) {γ_w γ_P : ℝ}
    (hγw : 0 < γ_w) (hγP : 0 < γ_P) :
    ∀ᶠ m : ℕ in atTop, (L : ℝ) ^ 2 ≤ (L : ℝ) ^ m ∧ 4 * (L : ℝ) < (L : ℝ) ^ m ∧
      16 ≤ γ_w * (L : ℝ) ^ m ∧
      1 + Real.exp (orderedKappaHat L κ) ≤ ((L : ℝ) ^ m) ^ (1 / 54 : ℝ) ∧
      AffineSignedPerm.fermionThreshold L C_V a'
          (κ + orderedKappaZero + 3 + orderedKappaZero) ≤ (L : ℝ) ^ m ∧
      804 * (1 / 54 : ℝ) * Real.log ((L : ℝ) ^ m) ≤ γ_P * (L : ℝ) ^ m :=
  eventually_blockScale_power hL hγw hγP (by norm_num)

/-- **The sufficient lower bound for the last condition of eq:constants-M** (QED3.tex 31a47c5
L20921–20923: "`log x ≤ √x` on `x ≥ 1` gives the sufficient lower bound `M ≥ (804α₀/γ_P)²`"). -/
theorem mul_log_le_of_sq_le {α₀ γ_P M : ℝ} (hα₀ : 0 ≤ α₀) (hγP : 0 < γ_P) (hM1 : 1 ≤ M)
    (hM : (804 * α₀ / γ_P) ^ 2 ≤ M) : 804 * α₀ * Real.log M ≤ γ_P * M := by
  have hM0 : 0 < M := one_pos.trans_le hM1
  have hs : 804 * α₀ / γ_P ≤ √M := by
    have := Real.sqrt_le_sqrt hM
    rwa [Real.sqrt_sq (by positivity)] at this
  have hs' : 804 * α₀ ≤ γ_P * √M := by
    rw [div_le_iff₀ hγP] at hs
    linarith
  have hlog := Real.log_le_sqrt hM0
  have hMs : M = √M * √M := (Real.mul_self_sqrt hM0.le).symm
  calc 804 * α₀ * Real.log M ≤ 804 * α₀ * √M := mul_le_mul_of_nonneg_left hlog (by positivity)
    _ ≤ γ_P * √M * √M := mul_le_mul_of_nonneg_right hs' (Real.sqrt_nonneg M)
    _ = γ_P * M := by rw [mul_assoc, ← hMs]

/-- **`M ≥ M_F` gives eq:weakened-walk-contraction** (QED3.tex 31a47c5 L20924–20926: "The
definition of `M_F` gives the two fermion conditions in eq:weakened-walk-contraction, because
`27α₀ = 1/2`"; eq:weakened-walk-contraction L7516–7519: `q(M^{27α₀}) ≤ 1/2`,
`q(e^{27κ'}) ≤ 1/2`, `q(p) = 54π C_V a' p / M`), at `α₀ = 1/54`, for `C_V, a' ≥ 0`, `L ≥ 0`. -/
theorem weakenedWalkContraction_of_fermionThreshold_le {L C_V a' κ' M : ℝ} (hL : 0 ≤ L)
    (hCV : 0 ≤ C_V) (ha : 0 ≤ a') (hM : AffineSignedPerm.fermionThreshold L C_V a' κ' ≤ M) :
    54 * Real.pi * C_V * a' * M ^ (27 * (1 / 54 : ℝ)) / M ≤ 1 / 2 ∧
      54 * Real.pi * C_V * a' * Real.exp (27 * κ') / M ≤ 1 / 2 := by
  unfold AffineSignedPerm.fermionThreshold at hM
  have h1 : 4 * L + 1 ≤ M := (le_max_left _ _).trans hM
  have h2 : (108 * Real.pi * C_V * a') ^ 2 ≤ M :=
    ((le_max_left _ _).trans (le_max_right _ _)).trans hM
  have h3 : 108 * Real.pi * C_V * a' * Real.exp (27 * κ') ≤ M :=
    ((le_max_right _ _).trans (le_max_right _ _)).trans hM
  have hM0 : 0 < M := by linarith
  have hs0 : 0 < √M := Real.sqrt_pos.2 hM0
  have hs : 108 * Real.pi * C_V * a' ≤ √M := by
    have := Real.sqrt_le_sqrt h2
    rwa [Real.sqrt_sq (by positivity)] at this
  have hpow : M ^ (27 * (1 / 54 : ℝ)) = √M := by
    rw [Real.sqrt_eq_rpow]
    norm_num
  refine ⟨?_, ?_⟩
  · rw [hpow, div_le_iff₀ hM0]
    have h4 : 108 * Real.pi * C_V * a' * √M ≤ √M * √M := mul_le_mul_of_nonneg_right hs hs0.le
    rw [Real.mul_self_sqrt hM0.le] at h4
    linarith
  · rw [div_le_iff₀ hM0]
    linarith

end AbelianGauge
