/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Data.Int.DiscreteIntermediateValue
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Int.Log
public import Mathlib.Data.Nat.Log

/-!
# Stopping scales of the block renormalization

The block renormalization of [CV1] §6 runs on tori of side `R = h L^T` (odd block factor `L`,
mass scale `h = L^{⌊log_L m̄⁻¹⌋}`) at levels `j ≤ K`, and stops at the first level where the unit
side `ℓ_j` reaches `M r_j`, `M = L^m`, where `r_j` is the least power of `L` with `r_j ≥ v_j^r`
and `v_j = -log e_j` is the logarithmic running charge. Counted by the **depth** `s = K - j`
below the top level, every quantity is independent of the cutoff: `v̂_s = v_K + (s/2) log L`,
`ℓ = L^{T+s}`, `μ̂_s = m̄ h L^{-s}`. The definitions:

* `depthLogCharge L vK s = v̂_s`; `depthSizeExp L r vK s`, the exponent `i_s` of the least power
  `L^{i_s} ≥ v̂_s^r` (`Nat.clog`); `depthMass L m̄ s = μ̂_s`;
* `depthSizeIndex L m r T vK s = 𝔫 = T + s - m - i_s`, so that `L^𝔫 = ℓ/(M r)`;
* `stopDepth L m r T vK`, the greatest depth with `𝔫 = 0`; `stopLevel L m r T K vK`, the first
  level `j ≤ K` with `𝔫_j = 0` ([CV1] Proposition 6.1, [TP1] §1).

Under the scale condition `(1 + 3 log L/(2v))^r < L` for `v ≥ v_K > 0`
(`exists_forall_ge_one_add_three_mul_log_div_pow_lt`: it holds below a charge ceiling), `i_s` is
monotone with `i_{s+3} ≤ i_s + 1`, so `𝔫` is monotone with unit up-steps and grows by `2` every
three depths. Hence, for `R ≤ R_top = h M r_K` (`𝔫_0 ≤ 0`):

* `stopDepth_spec`: `s_*` is the greatest zero of `𝔫`, with `𝔫 ≤ 0` before and `𝔫 ≥ 1` after
  (`Monotone.exists_isGreatest_eq_of_map_succ_le_add_one`);
* `stopLevel_eq`: for `K > s_*` the first stopping level is `k_* = K - s_*`, and `k_* ≥ 1`;
* **the stop inventory** ([TP1] `eq:tpm-stop-scales`, [CV1] `eq:rgfl-terminal-scales`):
  `ℓ_* = M r_*` (`stopSide_eq`), `M v_*^r ≤ ℓ_* < L M v_*^r` (`stopSide_bounds`),
  `v_* ≥ v_K` (`le_depthLogCharge`), `0 < μ_* ≤ 1` and `μ_*⁻¹ < L ℓ_*` (`depthMass_pos`,
  `depthMass_le_one`, `inv_depthMass_lt`);
* **the reference stop** ([CV1] `eq:rgfl-reference-stop`): on `R^* = R_top/L` the stop depth is
  `1` or `2` and `r_* ∈ {r_K, L r_K}` (`stopDepth_reference`); on `R_top` it is `0` or `1`
  (`stopDepth_top`); `L^{-(s+1)} < μ̂_s ≤ L^{-s}` (`depthMass_bounds`).

## References

* [CV1] *Cover agreement and common tuning* (`QED3/Submanuscripts/Cover agreement and common
  tuning (CV1)/CVM1.tex`), §6.1, Proposition 6.1 `prop:rgfl-scales`.
* [TP1] *Terminal measure and pressure* (`QED3/Submanuscripts/Terminal measure and pressure
  (TP1)/TPM1.tex`), §1 (`eq:tpm-stop-scales`).

## Searches

The carrier has the stopping arithmetic of an integer sequence with unit up-steps
(`Monotone.exists_isGreatest_eq_of_map_succ_le_add_one`) and the terminal threshold
`AbelianGauge.exists_terminalInteractionThreshold`, whose premises `ℓ ≤ L M v²` and
`μ⁻¹ ≤ L (L M v²)` this file derives; no stopping-scale definition (searched `stop`, `kStar`,
`stopLevel`, `stoppingScale` in the carrier and `wave-d`). Mathlib's `Nat.clog`, `Int.log` give
the rounded powers.
-/

@[expose] public section

noncomputable section

open Filter
open scoped Topology

namespace AbelianGauge

variable {L m r T : ℕ} {vK : ℝ}

/-! ### Depth quantities -/

/-- The logarithmic charge `v̂_s = v_K + (s/2) log L` at depth `s` below the top level: the
charge `e_{K-s} = e_K L^{-s/2}` has `-log e_{K-s} = v̂_s` when `-log e_K = v_K`. -/
def depthLogCharge (L : ℕ) (vK : ℝ) (s : ℕ) : ℝ := vK + s / 2 * Real.log L

/-- The exponent `i_s` of the least power `L^{i_s}` of `L` with `L^{i_s} ≥ v̂_s^r`. -/
def depthSizeExp (L r : ℕ) (vK : ℝ) (s : ℕ) : ℕ := Nat.clog L ⌈depthLogCharge L vK s ^ r⌉₊

/-- The size index `𝔫 = T + s - m - i_s` at depth `s` on the torus of side `h L^T`: the unit side
`ℓ = L^{T+s}` is `L^𝔫` times `M r`, with `M = L^m` and `r = L^{i_s}`. -/
def depthSizeIndex (L m r T : ℕ) (vK : ℝ) (s : ℕ) : ℤ :=
  ((T + s : ℕ) : ℤ) - ((m + depthSizeExp L r vK s : ℕ) : ℤ)

/-- The running mass `μ̂_s = m̄ h L^{-s}` at depth `s`, with `h = L^{⌊log_L m̄⁻¹⌋}`. -/
def depthMass (L : ℕ) (mbar : ℝ) (s : ℕ) : ℝ := mbar * (L : ℝ) ^ (Int.log L mbar⁻¹ - s)

/-- **The stopping depth** `s_*`: the greatest depth at which the unit side equals `M r`. -/
def stopDepth (L m r T : ℕ) (vK : ℝ) : ℕ := sSup {s | depthSizeIndex L m r T vK s = 0}

/-- **The stopping level** `k_*`: the first level `j ≤ K` at which the unit side `ℓ_j` equals
`M r_j` (depth `K - j`). -/
def stopLevel (L m r T K : ℕ) (vK : ℝ) : ℕ :=
  sInf {j | j ≤ K ∧ depthSizeIndex L m r T vK (K - j) = 0}

theorem depthLogCharge_zero : depthLogCharge L vK 0 = vK := by simp [depthLogCharge]

theorem depthLogCharge_add (s t : ℕ) :
    depthLogCharge L vK (s + t) = depthLogCharge L vK s + t / 2 * Real.log L := by
  simp only [depthLogCharge]
  push_cast
  ring

theorem depthLogCharge_mono (hL : 1 ≤ L) : Monotone (depthLogCharge L vK) := fun s t hst ↦ by
  have hlog : 0 ≤ Real.log L := Real.log_nonneg (by exact_mod_cast hL)
  have hst' : (s : ℝ) ≤ t := by exact_mod_cast hst
  simp only [depthLogCharge]
  nlinarith

theorem le_depthLogCharge (hL : 1 ≤ L) (s : ℕ) : vK ≤ depthLogCharge L vK s := by
  simpa [depthLogCharge_zero] using depthLogCharge_mono (vK := vK) hL (Nat.zero_le s)

/-- `i_s ≤ i` if and only if `v̂_s^r ≤ L^i`: `L^{i_s}` is the least power of `L` above `v̂_s^r`. -/
theorem depthSizeExp_le_iff (hL : 1 < L) {s i : ℕ} :
    depthSizeExp L r vK s ≤ i ↔ depthLogCharge L vK s ^ r ≤ (L : ℝ) ^ i := by
  rw [depthSizeExp, Nat.clog_le_iff_le_pow hL, Nat.ceil_le, Nat.cast_pow]

theorem pow_le_pow_depthSizeExp (hL : 1 < L) (s : ℕ) :
    depthLogCharge L vK s ^ r ≤ (L : ℝ) ^ depthSizeExp L r vK s :=
  (depthSizeExp_le_iff hL).1 le_rfl

/-- Minimality of the rounded power: `L^{i_s} < L v̂_s^r` when `v̂_s^r ≥ 1`. -/
theorem pow_depthSizeExp_lt (hL : 1 < L) {s : ℕ} (hv : 1 ≤ depthLogCharge L vK s ^ r) :
    (L : ℝ) ^ depthSizeExp L r vK s < L * depthLogCharge L vK s ^ r := by
  have hL' : (1 : ℝ) < L := by exact_mod_cast hL
  rcases h : depthSizeExp L r vK s with _ | i
  · rw [pow_zero]
    nlinarith
  · have hi : ¬depthSizeExp L r vK s ≤ i := by omega
    rw [depthSizeExp_le_iff hL, not_le] at hi
    rw [pow_succ']
    exact mul_lt_mul_of_pos_left hi (by positivity)

theorem depthSizeExp_mono (hL : 1 < L) (hvK : 0 ≤ vK) : Monotone (depthSizeExp L r vK) := by
  intro s t hst
  rw [depthSizeExp_le_iff hL]
  exact (pow_le_pow_left₀ (hvK.trans (le_depthLogCharge hL.le s))
    (depthLogCharge_mono hL.le hst) r).trans (pow_le_pow_depthSizeExp hL t)

/-- Under the scale condition, three depths raise the rounded power by at most one factor `L`. -/
theorem depthSizeExp_add_three_le (hL : 1 < L) (hvK : 0 < vK)
    (hscale : ∀ v ≥ vK, (1 + 3 * Real.log L / (2 * v)) ^ r < L) (s : ℕ) :
    depthSizeExp L r vK (s + 3) ≤ depthSizeExp L r vK s + 1 := by
  rw [depthSizeExp_le_iff hL]
  have hv : vK ≤ depthLogCharge L vK s := le_depthLogCharge hL.le s
  have hv0 : 0 < depthLogCharge L vK s := hvK.trans_le hv
  have hlog : 0 ≤ Real.log L := Real.log_nonneg (by exact_mod_cast hL.le)
  have h3 : depthLogCharge L vK (s + 3) =
      depthLogCharge L vK s * (1 + 3 * Real.log L / (2 * depthLogCharge L vK s)) := by
    rw [depthLogCharge_add]
    field_simp
    push_cast
    ring
  have hfac : 0 ≤ 1 + 3 * Real.log L / (2 * depthLogCharge L vK s) := by positivity
  rw [h3, mul_pow, pow_succ]
  exact mul_le_mul (pow_le_pow_depthSizeExp hL s) (hscale _ hv).le (pow_nonneg hfac r)
    (by positivity)

/-! ### The size index and the stopping depth -/

theorem depthSizeIndex_succ_le (hL : 1 < L) (hvK : 0 ≤ vK) (s : ℕ) :
    depthSizeIndex L m r T vK (s + 1) ≤ depthSizeIndex L m r T vK s + 1 := by
  have := depthSizeExp_mono (r := r) hL hvK (show s ≤ s + 1 by omega)
  simp only [depthSizeIndex]
  push_cast
  omega

theorem depthSizeIndex_mono (hL : 1 < L) (hvK : 0 < vK)
    (hscale : ∀ v ≥ vK, (1 + 3 * Real.log L / (2 * v)) ^ r < L) :
    Monotone (depthSizeIndex L m r T vK) := by
  refine monotone_nat_of_le_succ fun s ↦ ?_
  have h1 := depthSizeExp_mono (r := r) hL hvK.le (show s + 1 ≤ s + 3 by omega)
  have h2 := depthSizeExp_add_three_le hL hvK hscale s
  simp only [depthSizeIndex]
  push_cast
  omega

theorem depthSizeIndex_add_three (hL : 1 < L) (hvK : 0 < vK)
    (hscale : ∀ v ≥ vK, (1 + 3 * Real.log L / (2 * v)) ^ r < L) (s : ℕ) :
    depthSizeIndex L m r T vK s + 2 ≤ depthSizeIndex L m r T vK (s + 3) := by
  have h2 := depthSizeExp_add_three_le hL hvK hscale s
  simp only [depthSizeIndex]
  push_cast
  omega

theorem depthSizeIndex_add_three_mul (hL : 1 < L) (hvK : 0 < vK)
    (hscale : ∀ v ≥ vK, (1 + 3 * Real.log L / (2 * v)) ^ r < L) (s t : ℕ) :
    depthSizeIndex L m r T vK s + 2 * t ≤ depthSizeIndex L m r T vK (s + 3 * t) := by
  induction t with
  | zero => simp
  | succ t ih =>
    have := depthSizeIndex_add_three (m := m) (T := T) hL hvK hscale (s + 3 * t)
    rw [show s + 3 * (t + 1) = s + 3 * t + 3 by ring]
    push_cast
    linarith

/-- **The stopping depth** ([CV1] Proposition 6.1): under the scale condition and `𝔫_0 ≤ 0`
(`R ≤ R_top`), `s_*` is the greatest zero of the size index, which is `≤ 0` up to `s_*` and
`≥ 1` beyond. -/
theorem stopDepth_spec (hL : 1 < L) (hvK : 0 < vK)
    (hscale : ∀ v ≥ vK, (1 + 3 * Real.log L / (2 * v)) ^ r < L)
    (hT : depthSizeIndex L m r T vK 0 ≤ 0) :
    IsGreatest {s | depthSizeIndex L m r T vK s = 0} (stopDepth L m r T vK) ∧
      (∀ s ≤ stopDepth L m r T vK, depthSizeIndex L m r T vK s ≤ 0) ∧
      ∀ s, stopDepth L m r T vK < s → 1 ≤ depthSizeIndex L m r T vK s := by
  have htop : ∃ S, 0 < depthSizeIndex L m r T vK S := by
    refine ⟨0 + 3 * (m + depthSizeExp L r vK 0 + 1), ?_⟩
    have := depthSizeIndex_add_three_mul (m := m) (T := T) hL hvK hscale 0
      (m + depthSizeExp L r vK 0 + 1)
    simp only [depthSizeIndex] at this ⊢
    push_cast at this ⊢
    omega
  obtain ⟨s₀, hg, hle, hgt⟩ :=
    (depthSizeIndex_mono hL hvK hscale).exists_isGreatest_eq_of_map_succ_le_add_one
      (depthSizeIndex_succ_le hL hvK.le) hT htop
  have hs : stopDepth L m r T vK = s₀ := hg.csSup_eq
  rw [hs]
  exact ⟨hg, hle, fun s h ↦ by simpa using hgt s h⟩

/-- At the stopping depth `ℓ_* = M r_*`: `T + s_* = m + i_{s_*}`. -/
theorem stopSide_eq (hL : 1 < L) (hvK : 0 < vK)
    (hscale : ∀ v ≥ vK, (1 + 3 * Real.log L / (2 * v)) ^ r < L)
    (hT : depthSizeIndex L m r T vK 0 ≤ 0) :
    T + stopDepth L m r T vK = m + depthSizeExp L r vK (stopDepth L m r T vK) := by
  have h := (stopDepth_spec hL hvK hscale hT).1.1
  simp only [Set.mem_ofPred_eq, depthSizeIndex] at h
  omega

/-- **The first stopping level** ([CV1] Proposition 6.1, (52)): when the cutoff level `K`
exceeds `s_*`, the first level `j ≤ K` with `ℓ_j = M r_j` is `k_* = K - s_*`, and `k_* ≥ 1`. -/
theorem stopLevel_eq (hL : 1 < L) (hvK : 0 < vK)
    (hscale : ∀ v ≥ vK, (1 + 3 * Real.log L / (2 * v)) ^ r < L)
    (hT : depthSizeIndex L m r T vK 0 ≤ 0) {K : ℕ} (hK : stopDepth L m r T vK < K) :
    stopLevel L m r T K vK = K - stopDepth L m r T vK ∧ 1 ≤ stopLevel L m r T K vK := by
  obtain ⟨hg, -, hgt⟩ := stopDepth_spec hL hvK hscale hT
  have hmem : K - stopDepth L m r T vK ∈
      {j | j ≤ K ∧ depthSizeIndex L m r T vK (K - j) = 0} :=
    ⟨Nat.sub_le _ _, by rw [Nat.sub_sub_self hK.le]; exact hg.1⟩
  have heq : stopLevel L m r T K vK = K - stopDepth L m r T vK := by
    refine le_antisymm (Nat.sInf_le hmem) (le_csInf ⟨_, hmem⟩ ?_)
    rintro j ⟨hjK, hj⟩
    by_contra hlt
    have := hgt (K - j) (by omega)
    omega
  exact ⟨heq, by omega⟩

/-! ### The stop inventory -/

/-- **The terminal side** ([TP1] `eq:tpm-stop-scales`): `M v_*^r ≤ ℓ_* < L M v_*^r`, where
`ℓ_* = L^{T+s_*}`, `M = L^m` and `v_* = v̂_{s_*}`, for `v_K ≥ 1`. -/
theorem stopSide_bounds (hL : 1 < L) (hvK : 1 ≤ vK)
    (hscale : ∀ v ≥ vK, (1 + 3 * Real.log L / (2 * v)) ^ r < L)
    (hT : depthSizeIndex L m r T vK 0 ≤ 0) :
    (L : ℝ) ^ m * depthLogCharge L vK (stopDepth L m r T vK) ^ r ≤
        (L : ℝ) ^ (T + stopDepth L m r T vK) ∧
      (L : ℝ) ^ (T + stopDepth L m r T vK) <
        L * (L : ℝ) ^ m * depthLogCharge L vK (stopDepth L m r T vK) ^ r := by
  have hvK0 : 0 < vK := zero_lt_one.trans_le hvK
  rw [stopSide_eq hL hvK0 hscale hT, pow_add]
  have hv1 : 1 ≤ depthLogCharge L vK (stopDepth L m r T vK) ^ r :=
    one_le_pow₀ (hvK.trans (le_depthLogCharge hL.le _))
  have hLm : (0 : ℝ) < (L : ℝ) ^ m := by
    have : (0 : ℝ) < L := by exact_mod_cast zero_lt_one.trans hL
    positivity
  refine ⟨mul_le_mul_of_nonneg_left (pow_le_pow_depthSizeExp hL _) hLm.le, ?_⟩
  calc (L : ℝ) ^ m * (L : ℝ) ^ depthSizeExp L r vK (stopDepth L m r T vK)
      < (L : ℝ) ^ m * (L * depthLogCharge L vK (stopDepth L m r T vK) ^ r) :=
        mul_lt_mul_of_pos_left (pow_depthSizeExp_lt hL hv1) hLm
    _ = _ := by ring

/-- The running mass is positive. -/
theorem depthMass_pos (hL : 1 < L) {mbar : ℝ} (hm : 0 < mbar) (s : ℕ) :
    0 < depthMass L mbar s := by
  have : (0 : ℝ) < L := by exact_mod_cast zero_lt_one.trans hL
  unfold depthMass
  positivity

/-- `L^{-(s+1)} < μ̂_s ≤ L^{-s}`: `m̄ h ∈ (1/L, 1]` for `h = L^{⌊log_L m̄⁻¹⌋}`. -/
theorem depthMass_bounds (hL : 1 < L) {mbar : ℝ} (hm : 0 < mbar) (s : ℕ) :
    (L : ℝ)⁻¹ ^ (s + 1) < depthMass L mbar s ∧ depthMass L mbar s ≤ (L : ℝ)⁻¹ ^ s := by
  have hL0 : (0 : ℝ) < L := by exact_mod_cast zero_lt_one.trans hL
  have hlow : mbar⁻¹ < (L : ℝ) ^ (Int.log L mbar⁻¹ + 1) := Int.lt_zpow_succ_log_self hL _
  have hup : (L : ℝ) ^ Int.log L mbar⁻¹ ≤ mbar⁻¹ := Int.zpow_log_le_self hL (inv_pos.2 hm)
  have hsplit : depthMass L mbar s = mbar * (L : ℝ) ^ Int.log L mbar⁻¹ * (L : ℝ)⁻¹ ^ s := by
    rw [depthMass, zpow_sub₀ hL0.ne', zpow_natCast, inv_pow, div_eq_mul_inv, mul_assoc]
  have hpos : (0 : ℝ) < (L : ℝ)⁻¹ ^ s := by positivity
  rw [hsplit]
  constructor
  · have h1 : (L : ℝ)⁻¹ < mbar * (L : ℝ) ^ Int.log L mbar⁻¹ := by
      rw [zpow_add_one₀ hL0.ne'] at hlow
      rw [inv_lt_iff_one_lt_mul₀ hL0]
      calc (1 : ℝ) = mbar * mbar⁻¹ := (mul_inv_cancel₀ hm.ne').symm
        _ < mbar * ((L : ℝ) ^ Int.log L mbar⁻¹ * L) := mul_lt_mul_of_pos_left hlow hm
        _ = _ := by ring
    rw [pow_succ']
    exact mul_lt_mul_of_pos_right h1 hpos
  · have h1 : mbar * (L : ℝ) ^ Int.log L mbar⁻¹ ≤ 1 := by
      calc mbar * (L : ℝ) ^ Int.log L mbar⁻¹ ≤ mbar * mbar⁻¹ :=
            mul_le_mul_of_nonneg_left hup hm.le
        _ = 1 := mul_inv_cancel₀ hm.ne'
    calc mbar * (L : ℝ) ^ Int.log L mbar⁻¹ * (L : ℝ)⁻¹ ^ s ≤ 1 * (L : ℝ)⁻¹ ^ s :=
          mul_le_mul_of_nonneg_right h1 hpos.le
      _ = _ := one_mul _

/-- The running mass is at most one. -/
theorem depthMass_le_one (hL : 1 < L) {mbar : ℝ} (hm : 0 < mbar) (s : ℕ) :
    depthMass L mbar s ≤ 1 :=
  (depthMass_bounds hL hm s).2.trans (pow_le_one₀ (by positivity)
    (inv_le_one_of_one_le₀ (by exact_mod_cast hL.le)))

/-- **The inverse terminal mass** ([TP1] `eq:tpm-stop-scales`): `μ̂_s⁻¹ < L ℓ` for the side
`ℓ = L^{T+s}`, since `μ̂_s ℓ = m̄ h L^T > 1/L`. -/
theorem inv_depthMass_lt (hL : 1 < L) {mbar : ℝ} (hm : 0 < mbar) (T s : ℕ) :
    (depthMass L mbar s)⁻¹ < L * (L : ℝ) ^ (T + s) := by
  have hL0 : (0 : ℝ) < L := by exact_mod_cast zero_lt_one.trans hL
  have hμ := depthMass_pos hL hm s
  have hlow := (depthMass_bounds hL hm s).1
  rw [inv_lt_iff_one_lt_mul₀ hμ]
  have h1 : (1 : ℝ) ≤ (L : ℝ) ^ T := one_le_pow₀ (by exact_mod_cast hL.le)
  have h2 : (1 : ℝ) < depthMass L mbar s * (L * (L : ℝ) ^ s) := by
    have := mul_lt_mul_of_pos_right hlow (show (0 : ℝ) < L * (L : ℝ) ^ s by positivity)
    calc (1 : ℝ) = (L : ℝ)⁻¹ ^ (s + 1) * (L * (L : ℝ) ^ s) := by
          rw [inv_pow, pow_succ']
          field_simp
      _ < _ := this
  calc (1 : ℝ) < depthMass L mbar s * (L * (L : ℝ) ^ s) := h2
    _ ≤ depthMass L mbar s * (L * (L : ℝ) ^ s) * (L : ℝ) ^ T :=
        le_mul_of_one_le_right (by positivity) h1
    _ = _ := by rw [pow_add]; ring

/-! ### The reference and top stops -/

/-- **The reference stop** ([CV1] `eq:rgfl-reference-stop`): on `R^* = R_top/L`, i.e.
`T + 1 = m + i_0`, the stopping depth is `1` or `2` and `r_* ∈ {r_K, L r_K}`. -/
theorem stopDepth_reference (hL : 1 < L) (hvK : 0 < vK)
    (hscale : ∀ v ≥ vK, (1 + 3 * Real.log L / (2 * v)) ^ r < L)
    (hT : T + 1 = m + depthSizeExp L r vK 0) :
    (stopDepth L m r T vK = 1 ∨ stopDepth L m r T vK = 2) ∧
      (depthSizeExp L r vK (stopDepth L m r T vK) = depthSizeExp L r vK 0 ∨
        depthSizeExp L r vK (stopDepth L m r T vK) = depthSizeExp L r vK 0 + 1) := by
  have h0 : depthSizeIndex L m r T vK 0 ≤ 0 := by simp only [depthSizeIndex]; push_cast; omega
  obtain ⟨hg, -, -⟩ := stopDepth_spec hL hvK hscale h0
  have hz := hg.1
  have h3 : depthSizeExp L r vK 3 ≤ depthSizeExp L r vK 0 + 1 :=
    depthSizeExp_add_three_le hL hvK hscale 0
  have hmono := depthSizeExp_mono (r := r) hL hvK.le
  have hlt : stopDepth L m r T vK < 3 := by
    by_contra hge
    have := depthSizeIndex_mono (m := m) (T := T) hL hvK hscale (not_lt.1 hge)
    simp only [Set.mem_ofPred_eq] at hz
    rw [hz] at this
    simp only [depthSizeIndex] at this
    push_cast at this
    omega
  have hs0 := hmono (Nat.zero_le (stopDepth L m r T vK))
  have hs3 := hmono (show stopDepth L m r T vK ≤ 3 by omega)
  simp only [Set.mem_ofPred_eq, depthSizeIndex] at hz
  push_cast at hz
  omega

/-- **The top stop**: on `R_top = h M r_K`, i.e. `T = m + i_0`, the stopping depth is `0` or `1`. -/
theorem stopDepth_top (hL : 1 < L) (hvK : 0 < vK)
    (hscale : ∀ v ≥ vK, (1 + 3 * Real.log L / (2 * v)) ^ r < L)
    (hT : T = m + depthSizeExp L r vK 0) :
    stopDepth L m r T vK = 0 ∨ stopDepth L m r T vK = 1 := by
  have h0 : depthSizeIndex L m r T vK 0 ≤ 0 := by simp only [depthSizeIndex]; push_cast; omega
  obtain ⟨hg, -, -⟩ := stopDepth_spec hL hvK hscale h0
  have hz := hg.1
  have h3 : depthSizeExp L r vK 3 ≤ depthSizeExp L r vK 0 + 1 :=
    depthSizeExp_add_three_le hL hvK hscale 0
  have hmono := depthSizeExp_mono (r := r) hL hvK.le
  have h2 := hmono (show 2 ≤ 3 by omega)
  by_contra hne
  have hge : 2 ≤ stopDepth L m r T vK := by omega
  have := depthSizeIndex_mono (m := m) (T := T) hL hvK hscale hge
  simp only [Set.mem_ofPred_eq] at hz
  rw [hz] at this
  simp only [depthSizeIndex] at this
  push_cast at this
  omega

/-! ### The scale condition below a charge ceiling -/

/-- The scale condition `(1 + 3 log L/(2v))^r < L` holds for all large `v`, for every `L > 1`. -/
theorem exists_forall_ge_one_add_three_mul_log_div_pow_lt (hL : 1 < L) (r : ℕ) :
    ∃ V > 0, ∀ v ≥ V, (1 + 3 * Real.log L / (2 * v)) ^ r < L := by
  have h0 : Tendsto (fun v : ℝ ↦ 3 * Real.log L / (2 * v)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_id.const_mul_atTop (by norm_num : (0 : ℝ) < 2))
  have h : Tendsto (fun v : ℝ ↦ (1 + 3 * Real.log L / (2 * v)) ^ r) atTop (𝓝 1) := by
    have := ((tendsto_const_nhds (x := (1 : ℝ))).add h0).pow r
    rwa [add_zero, one_pow] at this
  obtain ⟨V, hV⟩ := eventually_atTop.1 (h.eventually (gt_mem_nhds
    (show (1 : ℝ) < L by exact_mod_cast hL)))
  exact ⟨max V 1, by positivity, fun v hv ↦ hV v (le_of_max_le_left hv)⟩

end AbelianGauge
