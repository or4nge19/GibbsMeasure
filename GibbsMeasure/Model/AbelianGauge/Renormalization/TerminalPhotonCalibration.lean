/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.TerminalPhotonBound
public import GibbsMeasure.Model.AbelianGauge.Renormalization.CalibrationConstants
public import GibbsMeasure.Model.AbelianGauge.Renormalization.StoppingScaleRanges
public import GibbsMeasure.Model.AbelianGauge.Renormalization.TunedPair
public import GibbsMeasure.Model.AbelianGauge.Renormalization.PhotonWeakenedBounds
public import GibbsMeasure.Model.LatticeGauge.Abelian.LineTowerComplement

/-!
# The photon bound at the calibrated constant and the charge in lattice units

QED3.tex 31a47c5 l.14864–14877: the photon background `𝒜⁰ = H_k^ph A^g` obeys
`‖𝒜⁰‖ ≤ 2 C₀ ℓ_*² p_*`, with the print's one `C₀` of l.14420–14422, fixed by
eq:constants-terminal-calibration (l.21030–21041), whose first entry `C_P^ph c_bd(γ_P)` dominates
the photon reconstruction row sums ("The photon row sums … are then bounded by this `C_0`",
l.21037–21040). And the charge of the stop in lattice units, `e_* = q c_k`: `e_j = e √a_j`,
`a_j = L^{j-N}` (eq:rgfl-physical-scales l.13340), `q = e √η` at level zero (l.13342–13343),
`e_{j+1} = √L e_j` (l.13421), `c_k = L^{k/2}` the curvature scale of the carrier's terminal set.

* `abs_lineLandauMinimizer_single_le_of_odd`: the kernel clause of the photon constants at the
  odd side `L^k` is the kernel bound of `H_k`.
* `mul_abs_lineLandauMinimizer_le_photonRow`: the photon row bound with its constant written
  out, `L^k |H_k B| ≤ 3 C_P c(γ_P) ‖B‖_∞`.
* `three_mul_mul_latticeExpSum_le_terminalCalibConst`: `3 C_P c(γ_P) ≤ C_P c_bd(γ_P) ≤ C₀`.
* `photonBound_terminalCalibConst`: the photon bound in the form of the step-data reductions at
  the calibrated `C₀`, the comparison of the row constant with `C₀` proved.
* `towerCurlScale_fin_three`, `exp_neg_depthLogCharge_mul_towerCurlScale`,
  `abs_mul_towerCurlScale_eq_of_stop`, `abs_mul_towerCurlScale_eq_of_bareCharge`:
  `|q| c_k = e_*` at the stop.
* `photonBound_terminalCalibConst_of_stop`: the photon bound at the stop, both tokens discharged.
* `exists_photonBound_terminalCalibConst_of_stop`: the kernel clause at the carrier's photon
  constants (a WITNESS).

## References

* QED3.tex 31a47c5: l.4557–4563, l.13338–13343, l.13404–13421, l.14420–14422, l.14838,
  l.14864–14877, l.21028–21041.
-/

@[expose] public section

noncomputable section

open Finset LatticeGauge LatticeGauge.Abelian

namespace AbelianGauge

/-! ### The photon rows at the calibrated constant -/

/-- **The kernel clause of the photon constants gives the kernel of `H_k`** (QED3.tex 31a47c5
eq:photon-kernel-regularity l.4557–4563, its first clause): if the one-step straight-line
minimiser of every odd side `n` has kernel `|H^{(n)} δ_{(z', ν)}(y, μ)| ≤ C_P n⁻¹ e^{-γ_P d}`,
then for odd `L` the `k`-step minimiser has `|H_k δ_{(z', ν)}(x, μ)| ≤ C_P L^{-k} e^{-γ_P d}`
(`H_k` is the one-step minimiser of side `L^k` relabelled, and `L^k` is odd). -/
theorem abs_lineLandauMinimizer_single_le_of_odd {CP γP : ℝ}
    (hP : ∀ (n N : ℕ) [NeZero n] [NeZero N], Odd n →
      ∀ (z' : Fin 3 → ZMod N) (ν : Fin 3) (y : Fin 3 → ZMod (n * N)) (μ : Fin 3),
        |(lineLandauMinimizer n N 1 (Pi.single ⟨z', ν⟩ 1) :
            LatticeLink (Fin 3 → ZMod (n * N)) (Fin 3) → ℝ) ⟨y, μ⟩| ≤
          CP * (n : ℝ)⁻¹ *
            Real.exp (-(γP * ‖fun σ ↦ (torusBlockIndex n N y σ - z' σ).valMinAbs‖)))
    {L : ℕ} [NeZero L] (hL : Odd L) (k N : ℕ) [NeZero N] (z' : Fin 3 → ZMod N) (ν : Fin 3)
    (x : Fin 3 → ZMod (towerSize L N k)) (μ : Fin 3) :
    have : NeZero (L ^ k) := ⟨pow_ne_zero _ (NeZero.ne L)⟩
    |lineLandauMinimizer L N k (Pi.single ⟨z', ν⟩ 1) ⟨x, μ⟩| ≤
      CP * ((L : ℝ) ^ k)⁻¹ * Real.exp (-(γP * ‖fun σ ↦ (torusBlockIndex (L ^ k) N
        (fun τ ↦ ZMod.ringEquivCongr (towerSize_eq_towerSize_pow k) (x τ)) σ -
          z' σ).valMinAbs‖)) := by
  have : NeZero (L ^ k) := ⟨pow_ne_zero _ (NeZero.ne L)⟩
  rw [lineLandauMinimizer_apply_eq (L := L) k]
  have h := hP (L ^ k) N hL.pow z' ν
    (fun τ ↦ ZMod.ringEquivCongr (towerSize_eq_towerSize_pow k) (x τ)) μ
  push_cast at h
  exact h

/-- **The photon row bound with its constant written out** (QED3.tex 31a47c5 l.14420–14422, the
photon reconstruction row sums, with `c(γ)` of l.20958–20959): if the kernel of `H_k` at
`(L, k, N)` is at most `C_P L^{-k} e^{-γ_P d}` (`C_P ≥ 0`, `γ_P > 0`), then every coarse field `B`
on `(ℤ/N)³` with `|B| ≤ b` has `L^k |H_k B| ≤ 3 C_P c(γ_P) b` on every fine link: three
directions, and the torus sum of `e^{-γ_P d}` is at most `c(γ_P) = ∑_{n ∈ ℤ³} e^{-γ_P |n|_∞}`. -/
theorem mul_abs_lineLandauMinimizer_le_photonRow {L : ℕ} [NeZero L] {k N : ℕ} [NeZero N]
    {CP γP : ℝ} (hCP : 0 ≤ CP) (hγP : 0 < γP)
    (hker : ∀ (z' : Fin 3 → ZMod N) (ν : Fin 3) (x : Fin 3 → ZMod (towerSize L N k))
      (μ : Fin 3),
      have : NeZero (L ^ k) := ⟨pow_ne_zero _ (NeZero.ne L)⟩
      |lineLandauMinimizer L N k (Pi.single ⟨z', ν⟩ 1) ⟨x, μ⟩| ≤
        CP * ((L : ℝ) ^ k)⁻¹ * Real.exp (-(γP * ‖fun σ ↦ (torusBlockIndex (L ^ k) N
          (fun τ ↦ ZMod.ringEquivCongr (towerSize_eq_towerSize_pow k) (x τ)) σ -
            z' σ).valMinAbs‖)))
    (B : LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ) {b : ℝ} (hB : ∀ c, |B c| ≤ b)
    (l : LatticeLink (Fin 3 → ZMod (towerSize L N k)) (Fin 3)) :
    (L : ℝ) ^ k * |lineLandauMinimizer L N k B l| ≤ 3 * CP * latticeExpSum γP * b := by
  have : NeZero (L ^ k) := ⟨pow_ne_zero _ (NeZero.ne L)⟩
  have hLk : (0 : ℝ) < (L : ℝ) ^ k := pow_pos (Nat.cast_pos.2 (NeZero.pos L)) k
  have hb : 0 ≤ b := (abs_nonneg _).trans (hB ⟨0, 0⟩)
  obtain ⟨x, μ⟩ := l
  set xt : Fin 3 → ZMod (L ^ k * N) :=
    fun τ ↦ ZMod.ringEquivCongr (towerSize_eq_towerSize_pow k) (x τ)
  set z := torusBlockIndex (L ^ k) N xt
  rw [linearMap_apply_eq_sum, sum_latticeLink_eq]
  have hterm : ∀ (ν : Fin 3) (z' : Fin 3 → ZMod N),
      |B ⟨z', ν⟩ * lineLandauMinimizer L N k (Pi.single ⟨z', ν⟩ 1) ⟨x, μ⟩| ≤
        b * (CP * ((L : ℝ) ^ k)⁻¹ *
          Real.exp (-(γP * ‖fun σ ↦ (z σ - z' σ).valMinAbs‖))) := fun ν z' ↦ by
    rw [abs_mul]
    exact mul_le_mul (hB _) (hker z' ν x μ) (abs_nonneg _) hb
  calc (L : ℝ) ^ k * |∑ ν, ∑ z', B ⟨z', ν⟩ *
        lineLandauMinimizer L N k (Pi.single ⟨z', ν⟩ 1) ⟨x, μ⟩|
      ≤ (L : ℝ) ^ k * ∑ ν : Fin 3, ∑ z' : Fin 3 → ZMod N, b * (CP * ((L : ℝ) ^ k)⁻¹ *
          Real.exp (-(γP * ‖fun σ ↦ (z σ - z' σ).valMinAbs‖))) := by
        refine mul_le_mul_of_nonneg_left ((abs_sum_le_sum_abs _ _).trans
          (sum_le_sum fun ν _ ↦ (abs_sum_le_sum_abs _ _).trans
            (sum_le_sum fun z' _ ↦ hterm ν z'))) hLk.le
    _ = b * CP * ∑ _ν : Fin 3, ∑ z' : Fin 3 → ZMod N,
          Real.exp (-(γP * ‖fun σ ↦ (z σ - z' σ).valMinAbs‖)) := by
        simp only [← mul_sum]
        field_simp
    _ ≤ b * CP * ∑ _ν : Fin 3, latticeExpSum γP :=
        mul_le_mul_of_nonneg_left (sum_le_sum fun _ _ ↦
          sum_exp_neg_mul_norm_valMinAbs_le_latticeExpSum z hγP) (mul_nonneg hb hCP)
    _ = 3 * CP * latticeExpSum γP * b := by
        simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
        ring

/-- **The calibrated `C₀` dominates the photon rows** (QED3.tex 31a47c5 l.14420–14422 and
eq:constants-terminal-calibration l.21030–21041, its first entry `C_P^ph c_bd(γ_P)`): for
`C_P ≥ 0` and `γ_P ≥ 0`, `3 C_P c(γ_P) ≤ C_P c_bd(γ_P) ≤ C₀ = terminalCalibConst C_P γ_P C^F γ^F`
for every `C^F`, `γ^F` (`c_bd(γ) = 3 e^{3γ} c(γ)`, l.21033, and `e^{3γ} ≥ 1`). -/
theorem three_mul_mul_latticeExpSum_le_terminalCalibConst {CP γP : ℝ} (hCP : 0 ≤ CP)
    (hγP : 0 ≤ γP) (CF γF : ℝ) :
    3 * CP * latticeExpSum γP ≤ terminalCalibConst CP γP CF γF := by
  have hc : 0 ≤ latticeExpSum γP := by
    unfold latticeExpSum
    exact tsum_nonneg fun _ ↦ (Real.exp_pos _).le
  have he : (1 : ℝ) ≤ Real.exp (3 * γP) := Real.one_le_exp (by linarith)
  have h3 : 3 * 1 * latticeExpSum γP ≤ 3 * Real.exp (3 * γP) * latticeExpSum γP :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he (by norm_num)) hc
  have h1 : 3 * CP * latticeExpSum γP ≤ CP * boundaryDecayConst γP := by
    unfold boundaryDecayConst
    calc 3 * CP * latticeExpSum γP = CP * (3 * 1 * latticeExpSum γP) := by ring
      _ ≤ CP * (3 * Real.exp (3 * γP) * latticeExpSum γP) := mul_le_mul_of_nonneg_left h3 hCP
  unfold terminalCalibConst
  exact h1.trans ((le_max_left _ _).trans (le_max_left _ _))

/-- **The photon bound at the trajectory at the calibrated `C₀`** (QED3.tex 31a47c5
l.14864–14877 and l.14926, with the fourth stop condition l.14838, at the `C₀` of
eq:constants-terminal-calibration l.21030–21041). Weaker than the print, first: the kernel
clause of the photon constants is a hypothesis (the first clause of `exists_photonConstants`;
`exists_photonBound_terminalCalibConst_of_stop` takes it from there); `|q| t ≤ e p` is a
hypothesis (`photonBound_terminalCalibConst_of_stop` discharges it at the stop); the fourth stop
condition is `≤` here and strict in the print. The form of `exists_photonBound_of_le` with the
photon row constant written out (`C_ph = 3 C_P c(γ_P)`) and `C_ph ≤ C₀` proved
(`three_mul_mul_latticeExpSum_le_terminalCalibConst`), at `C₀ = terminalCalibConst C_P γ_P C^F γ^F`:
for odd `L` (the print's `L` is odd, l.13355), all `k`, `N`, a charge `q`, `t ≥ 0` and `e > 0`,
every real coarse field `A` of mean zero with `|curl A| ≤ t` has, at the base-point gauge
`A^g = A - ∇λ₀`, `|q H_k A^g| ≤ L^{-k} ε_B` on every fine link with `ε_B = 2 |q| C₀ N² t`, and
`ε_B ≤ e^{1-ε}/2`. -/
theorem photonBound_terminalCalibConst {CP γP : ℝ} (hCP : 0 ≤ CP) (hγP : 0 < γP)
    (hP : ∀ (n N : ℕ) [NeZero n] [NeZero N], Odd n →
      ∀ (z' : Fin 3 → ZMod N) (ν : Fin 3) (y : Fin 3 → ZMod (n * N)) (μ : Fin 3),
        |(lineLandauMinimizer n N 1 (Pi.single ⟨z', ν⟩ 1) :
            LatticeLink (Fin 3 → ZMod (n * N)) (Fin 3) → ℝ) ⟨y, μ⟩| ≤
          CP * (n : ℝ)⁻¹ *
            Real.exp (-(γP * ‖fun σ ↦ (torusBlockIndex n N y σ - z' σ).valMinAbs‖)))
    (CF γF : ℝ) {L : ℕ} [NeZero L] (hL : Odd L) (k N : ℕ) [NeZero N] {T : ℕ}
    (hT : T = L ^ k * N) (q t e ε p : ℝ) (ht : 0 ≤ t) (he0 : 0 < e) (hqt : |q| * t ≤ e * p)
    (hs₄ : 4 * terminalCalibConst CP γP CF γF * (N : ℝ) ^ 2 * p ≤ e ^ (-ε)) :
    (∀ A ∈ terminalSmall (Fin 3) N t, dirMean A = 0 →
      ∀ l, |q * linkTransport ((towerSize_eq k).trans hT.symm) (lineLandauMinimizer L N k
        (A - gradient (Pi.single · 1) (basePointPotential A 0))) l| ≤
        ((L ^ k : ℕ) : ℝ)⁻¹ * (2 * |q| * terminalCalibConst CP γP CF γF * (N : ℝ) ^ 2 * t)) ∧
      2 * |q| * terminalCalibConst CP γP CF γF * (N : ℝ) ^ 2 * t ≤ e ^ (1 - ε) / 2 := by
  have hCph := three_mul_mul_latticeExpSum_le_terminalCalibConst hCP hγP.le CF γF
  have hc : 0 ≤ latticeExpSum γP := zero_le_one.trans (one_le_latticeExpSum hγP)
  have hC₀ : 0 ≤ terminalCalibConst CP γP CF γF :=
    (mul_nonneg (mul_nonneg (by norm_num) hCP) hc).trans hCph
  refine ⟨fun A hA hmean l ↦ ?_, two_mul_abs_mul_le_rpow_one_sub_div_two hC₀ (sq_nonneg _) he0
    hqt hs₄⟩
  have hsum : ∀ μ, ∑ z, A ⟨z, μ⟩ = 0 := fun μ ↦ by
    have h := congrFun hmean μ
    simp only [dirMean, Pi.zero_apply, mul_eq_zero, inv_eq_zero, Nat.cast_eq_zero] at h
    exact h.resolve_left Fintype.card_ne_zero
  have hLk : (0 : ℝ) < ((L ^ k : ℕ) : ℝ) := by exact_mod_cast pow_pos (NeZero.pos L) k
  have hc2 : ((Fintype.card (Fin 3) - 1 : ℕ) : ℝ) = 2 := by simp
  have h2t : (0 : ℝ) ≤ 2 * (N : ℝ) ^ 2 * t := mul_nonneg (by positivity) ht
  have hb : ∀ l', |lineLandauMinimizer L N k
      (A - gradient (Pi.single · 1) (basePointPotential A 0)) l'| ≤
      ((L ^ k : ℕ) : ℝ)⁻¹ * (terminalCalibConst CP γP CF γF * (2 * (N : ℝ) ^ 2 * t)) := by
    intro l'
    have h1 := mul_abs_lineLandauMinimizer_le_photonRow hCP hγP
      (abs_lineLandauMinimizer_single_le_of_odd hP hL k N) _
      (fun c ↦ abs_sub_gradient_basePointPotential_le_card_sub_one_mul_sq A 0 (p := t) hA ht
        hsum c) l'
    rw [hc2] at h1
    calc |lineLandauMinimizer L N k (A - gradient (Pi.single · 1) (basePointPotential A 0)) l'|
        = ((L ^ k : ℕ) : ℝ)⁻¹ * (((L ^ k : ℕ) : ℝ) * |lineLandauMinimizer L N k
          (A - gradient (Pi.single · 1) (basePointPotential A 0)) l'|) := by
          rw [← mul_assoc, inv_mul_cancel₀ hLk.ne', one_mul]
      _ ≤ ((L ^ k : ℕ) : ℝ)⁻¹ * (terminalCalibConst CP γP CF γF * (2 * (N : ℝ) ^ 2 * t)) := by
          refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 hLk.le)
          rw [Nat.cast_pow]
          exact h1.trans (mul_le_mul_of_nonneg_right hCph h2t)
  rw [abs_mul]
  calc |q| * |linkTransport ((towerSize_eq k).trans hT.symm) (lineLandauMinimizer L N k
        (A - gradient (Pi.single · 1) (basePointPotential A 0))) l|
      ≤ |q| * (((L ^ k : ℕ) : ℝ)⁻¹ *
          (terminalCalibConst CP γP CF γF * (2 * (N : ℝ) ^ 2 * t))) :=
        mul_le_mul_of_nonneg_left (abs_linkTransport_le _ _ hb l) (abs_nonneg q)
    _ = ((L ^ k : ℕ) : ℝ)⁻¹ * (2 * |q| * terminalCalibConst CP γP CF γF * (N : ℝ) ^ 2 * t) := by
        ring

/-! ### The charge in lattice units at the stop -/

/-- **The curvature scale at `d = 3`** (`c_k = L^{k/2}`): `towerCurlScale L (Fin 3) k = √L^k`. -/
theorem towerCurlScale_fin_three {L : ℕ} [NeZero L] (k : ℕ) :
    towerCurlScale L (Fin 3) k = √(L : ℝ) ^ k := by
  have hL0 : (0 : ℝ) < L := Nat.cast_pos.2 (NeZero.pos L)
  have h1 : (L : ℝ) ^ (4 * k) / (L : ℝ) ^ (Fintype.card (Fin 3) * k) = (L : ℝ) ^ k := by
    rw [Fintype.card_fin, show 4 * k = k + 3 * k by ring, pow_add, mul_div_assoc,
      div_self (pow_ne_zero _ hL0.ne'), mul_one]
  have h2 : (L : ℝ) ^ k = (√(L : ℝ) ^ k) ^ 2 := by
    rw [← pow_mul, mul_comm, pow_mul, Real.sq_sqrt hL0.le]
  unfold towerCurlScale
  rw [h1, h2, Real.sqrt_sq (pow_nonneg (Real.sqrt_nonneg _) _)]

/-- **The charge of depth `s` is the level-zero charge times the curvature scale of `K - s`
levels** (QED3.tex 31a47c5 eq:rgfl-physical-scales l.13340, `e_j = e √a_j`, and l.13421,
`e_{j+1} = √L e_j`): `e^{-v̂_K} c_{K-s} = e^{-v̂_s}` for `s ≤ K`, `v̂_s = v_K + (s/2) log L`. -/
theorem exp_neg_depthLogCharge_mul_towerCurlScale {L : ℕ} [NeZero L] {vK : ℝ} {K s : ℕ}
    (hs : s ≤ K) :
    Real.exp (-depthLogCharge L vK K) * towerCurlScale L (Fin 3) (K - s) =
      Real.exp (-depthLogCharge L vK s) := by
  have hr : 0 < √(L : ℝ) := Real.sqrt_pos.2 (Nat.cast_pos.2 (NeZero.pos L))
  have h1 := exp_neg_depthLogCharge_mul_sqrt_pow (vK := vK) (NeZero.pos L) K
  have h2 := exp_neg_depthLogCharge_mul_sqrt_pow (vK := vK) (NeZero.pos L) s
  rw [towerCurlScale_fin_three]
  refine mul_right_cancel₀ (pow_ne_zero s hr.ne') ?_
  rw [mul_assoc, ← pow_add, Nat.sub_add_cancel hs, h1, h2]

/-- **The charge in lattice units at the stop: `|q| c_k = e_*`** (QED3.tex 31a47c5
eq:rgfl-physical-scales l.13340 and l.13342–13343, `q = e √η`, l.13408–13409, the stop's `e_*`,
and l.13421): at the level-zero charge `q = e^{-v̂_K}` (the depth `K` of level `0`), the charge
`e = e^{-v̂_s}` of the stop depth `s ≤ K` and the level count `k = K - s` of the stop,
`|q| c_k = e`. In particular `|q| (c_k p) ≤ e p`, the hypothesis `|q| t ≤ e p` of the photon
bound at the curvature scale `t = c_k p` of the carrier's terminal set. -/
theorem abs_mul_towerCurlScale_eq_of_stop {L : ℕ} [NeZero L] {vK q e : ℝ} {K s k : ℕ}
    (hs : s ≤ K) (hk : k = K - s) (hq : q = Real.exp (-depthLogCharge L vK K))
    (he : e = Real.exp (-depthLogCharge L vK s)) :
    |q| * towerCurlScale L (Fin 3) k = e := by
  rw [hq, he, hk, abs_of_pos (Real.exp_pos _)]
  exact exp_neg_depthLogCharge_mul_towerCurlScale hs

/-- **`|q| c_k = e_*` at the print's bare charge** (QED3.tex 31a47c5 l.13338–13343: `K = N + H`,
`v_K = -log(e √h)`, `h = L^H`, and the level-zero charge `q = e √η`, `η = L^{-N}`): for `e > 0`,
`q = e √(L^{-N})`, a stop depth `s ≤ N + H` with charge `e_* = e^{-v̂_s}` and `k = N + H - s`,
`|q| c_k = e_*`. -/
theorem abs_mul_towerCurlScale_eq_of_bareCharge {L : ℕ} [NeZero L] {e q eS : ℝ} (he : 0 < e)
    {Nm H s k : ℕ} (hs : s ≤ Nm + H) (hk : k = Nm + H - s)
    (hq : q = e * √((L : ℝ) ^ (-(Nm : ℤ))))
    (heS : eS = Real.exp (-depthLogCharge L (-Real.log (e * √((L ^ H : ℕ) : ℝ))) s)) :
    |q| * towerCurlScale L (Fin 3) k = eS :=
  abs_mul_towerCurlScale_eq_of_stop hs hk
    (hq.trans (exp_neg_depthLogCharge_eq_bareCharge Nm H he).symm) heS

/-- **The photon bound at the stop, both tokens discharged** (QED3.tex 31a47c5 l.14864–14877,
l.14926, the fourth stop condition l.14838, the calibration l.21030–21041 and the charges
l.13340–13343, l.13421). Weaker than the print, first: the kernel clause of the photon constants
is a hypothesis; the fourth stop condition is `≤` here and strict in the print. At the
calibrated `C₀ = terminalCalibConst C_P γ_P C^F γ^F`, odd `L`, a stop depth `s ≤ K` with level
count `k = K - s`, the level-zero charge `q = e^{-v̂_K}` and the stop charge `e = e^{-v̂_s}`, and
`p ≥ 0`: every real coarse field `A` of mean zero with `|curl A| ≤ c_k p` has
`|q H_k A^g| ≤ L^{-k} ε_B` with `ε_B = 2 |q| C₀ N² (c_k p)`, and `ε_B ≤ e^{1-ε}/2`. These are the
premise on the photon field and `ε_B ≤ e^{1-ε}/2` of the composition into prop:term-remainder at
the gauge map `A ↦ A - ∇λ₀` and the curvature bound `c_k p` of its terminal set. -/
theorem photonBound_terminalCalibConst_of_stop {CP γP : ℝ} (hCP : 0 ≤ CP) (hγP : 0 < γP)
    (hP : ∀ (n N : ℕ) [NeZero n] [NeZero N], Odd n →
      ∀ (z' : Fin 3 → ZMod N) (ν : Fin 3) (y : Fin 3 → ZMod (n * N)) (μ : Fin 3),
        |(lineLandauMinimizer n N 1 (Pi.single ⟨z', ν⟩ 1) :
            LatticeLink (Fin 3 → ZMod (n * N)) (Fin 3) → ℝ) ⟨y, μ⟩| ≤
          CP * (n : ℝ)⁻¹ *
            Real.exp (-(γP * ‖fun σ ↦ (torusBlockIndex n N y σ - z' σ).valMinAbs‖)))
    (CF γF : ℝ) {L : ℕ} [NeZero L] (hL : Odd L) {K s k : ℕ} (hs : s ≤ K) (hk : k = K - s)
    (N : ℕ) [NeZero N] {T : ℕ} (hT : T = L ^ k * N) {vK q e : ℝ}
    (hq : q = Real.exp (-depthLogCharge L vK K)) (he : e = Real.exp (-depthLogCharge L vK s))
    (ε p : ℝ) (hp : 0 ≤ p)
    (hs₄ : 4 * terminalCalibConst CP γP CF γF * (N : ℝ) ^ 2 * p ≤ e ^ (-ε)) :
    (∀ A ∈ terminalSmall (Fin 3) N (towerCurlScale L (Fin 3) k * p), dirMean A = 0 →
      ∀ l, |q * linkTransport ((towerSize_eq k).trans hT.symm) (lineLandauMinimizer L N k
        (A - gradient (Pi.single · 1) (basePointPotential A 0))) l| ≤
        ((L ^ k : ℕ) : ℝ)⁻¹ * (2 * |q| * terminalCalibConst CP γP CF γF * (N : ℝ) ^ 2 *
          (towerCurlScale L (Fin 3) k * p))) ∧
      2 * |q| * terminalCalibConst CP γP CF γF * (N : ℝ) ^ 2 *
        (towerCurlScale L (Fin 3) k * p) ≤ e ^ (1 - ε) / 2 := by
  have he0 : 0 < e := by
    rw [he]
    exact Real.exp_pos _
  have hqt : |q| * (towerCurlScale L (Fin 3) k * p) ≤ e * p := by
    rw [← mul_assoc, abs_mul_towerCurlScale_eq_of_stop hs hk hq he]
  exact photonBound_terminalCalibConst hCP hγP hP CF γF hL k N hT q _ e ε p
    (mul_nonneg (towerCurlScale_pos (L := L) (ι := Fin 3) k).le hp) he0 hqt hs₄

/-- **The kernel clause is met at the carrier's photon constants** (a WITNESS of the hypothesis
`hP` of `photonBound_terminalCalibConst_of_stop`; QED3.tex 31a47c5
eq:photon-kernel-regularity l.4557–4563): for every odd `L` there are photon constants
`C_P ≥ 4 e²`, `0 < γ_P ≤ 1` (those of `exists_photonConstants` at the Hölder exponent `0` and the
standard orthonormal basis of the block axial kernel) at which the conclusions of
`photonBound_terminalCalibConst_of_stop` hold for every `C^F`, `γ^F` and all stop data. NOT
SHOWN: that these are the constants `C_P^ph`, `γ_P` that the calibration of the flow reads (the
identification of the arguments of `terminalCalibConst` in `exists_calibratedOrderedConstants`
with carrier objects is owed by row QED3-ORDERED-CALIBRATION); the fourth stop condition at them;
a non-zero field `A`. -/
theorem exists_photonBound_terminalCalibConst_of_stop {L : ℕ} [NeZero L] (hL : Odd L) :
    ∃ CP γP : ℝ, 4 * Real.exp 2 ≤ CP ∧ 0 < γP ∧ γP ≤ 1 ∧
      ∀ (CF γF : ℝ) {K s k : ℕ}, s ≤ K → k = K - s → ∀ (N : ℕ) [NeZero N] {T : ℕ}
        (hT : T = L ^ k * N) {vK q e : ℝ}, q = Real.exp (-depthLogCharge L vK K) →
        e = Real.exp (-depthLogCharge L vK s) → ∀ ε p : ℝ, 0 ≤ p →
        4 * terminalCalibConst CP γP CF γF * (N : ℝ) ^ 2 * p ≤ e ^ (-ε) →
        (∀ A ∈ terminalSmall (Fin 3) N (towerCurlScale L (Fin 3) k * p), dirMean A = 0 →
          ∀ l, |q * linkTransport ((towerSize_eq k).trans hT.symm) (lineLandauMinimizer L N k
            (A - gradient (Pi.single · 1) (basePointPotential A 0))) l| ≤
            ((L ^ k : ℕ) : ℝ)⁻¹ * (2 * |q| * terminalCalibConst CP γP CF γF * (N : ℝ) ^ 2 *
              (towerCurlScale L (Fin 3) k * p))) ∧
          2 * |q| * terminalCalibConst CP γP CF γF * (N : ℝ) ^ 2 *
            (towerCurlScale L (Fin 3) k * p) ≤ e ^ (1 - ε) / 2 := by
  obtain ⟨C, γ, hC, hγ, hγ1, hP, -⟩ := exists_photonConstants (ι := Fin 3) (θ := 0) le_rfl
    zero_lt_one L hL (stdOrthonormalBasis ℝ (blockAxialKernel (Fin 3) L))
  have hC0 : 0 ≤ C := le_trans (by positivity) hC
  exact ⟨C, γ, hC, hγ, hγ1, fun CF γF K s k hs hk N _ T hT vK q e hq he ε p hp hs₄ ↦
    photonBound_terminalCalibConst_of_stop hC0 hγ hP CF γF hL hs hk N hT hq he ε p hp hs₄⟩

end AbelianGauge
