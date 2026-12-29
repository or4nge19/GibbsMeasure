/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.TowerTunedModeReading
public import GibbsMeasure.Model.AbelianGauge.Renormalization.GoodSetMassBoundNative
public import GibbsMeasure.Model.AbelianGauge.Renormalization.TerminalStopConditionsUniform
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberTunedPairLowerNative

/-!
# The anchor of Proposition 6.2 (a) at the tuned stop, with Step 8 discharged

QED3_supplement.tex 4c4750b, proof of Proposition 6.2 (l.5130–5377), at the native law of the
tuned pair of `P_N(e)` and its stop level `k_⋆`. This file owns

* `AbelianGauge.mul_sq_div_add_sq_le_sub_sq_div_inv_add_inv`: `c_- ≤ c_⋆` (l.5133–5136), the map
  `b ↦ μ b² (b + μ)⁻²` being increasing and `c_⋆ = d_⋆ - d_⋆²/b_⋆` its value at `b_⋆`;
* `AbelianGauge.eventually_cutoff_smallness_depthLogCharge`: the cutoff clause `2 j_1 ≤ k_⋆`, the
  smallness clause of Step 5 and the clauses `12 ρ c_b⁻¹ L^{-k_⋆} ≤ c_⋆/8`,
  `4 L^{-2k_⋆} ≤ 60 κ_1² q²` of Step 10 hold for large `N` (l.5218, l.5244, l.5367–5373);
* `AbelianGauge.eventually_cutoff_smallness_stopLevel`: the same at the stop level of the tuned
  flow on the top torus, whose stop depth does not depend on the cutoff;
* `AbelianGauge.exists_constants_forall_neg_mul_sq_le_chamberTunedPair_of_towerLandauGood`: the
  anchor at the tuned pair at the print's radius `r_1` and every pair of a superset of the
  print's set `𝖭` (`|θ_i - π| ≤ r_1` against `θ ∈ [π - r_1, π]³`, l.5292), with
  Step 8, the choice of `r_1`, the kernel bound, the terminal smallness clauses of Step 10 and
  the side and box data discharged: a REDUCTION to Steps 7 and 9 and the large-`N` clauses;
* `AbelianGauge.eventually_exists_neg_mul_sq_le_chamberTunedPair_of_goodPair`: the premise
  `hanchor` of `eventually_exists_chamberTunedPair_half_le_of_anchor_junction`, in its form, as a
  REDUCTION to the good pair of Steps 7 and 9 alone (the ceilings, the large-`N` clauses and
  the mass clause discharged);
* `AbelianGauge.eventually_exists_chamberTunedPair_half_le_of_goodPair_junction`: the lower half
  of Theorem 6.1 (a) at the native pair as a REDUCTION to that good pair and (J);
* a WITNESS of the Step 8 statement
  (`exists_constants_forall_chamberTunedFlowPair_stop_half_le_modeReading`): inside its stop frame
  its premises hold together at a NONZERO coclosed field (a shear field), with the kernel bound and
  the first terminal smallness clause at the terminal constant, and the statement applies there.

## References

* QED3_supplement.tex 4c4750b: l.4843, l.4879–4886, l.4895–4925, l.5130–5377,
  l.8276–8280.
-/

@[expose] public section

noncomputable section

open Finset Filter Topology MeasureTheory ProbabilityTheory ExteriorAlgebra LatticeGauge
  LatticeGauge.Abelian AffineSignedPerm EuclideanSpace
open scoped ComplexOrder

namespace AbelianGauge

open Extraction Polymer CubicalCell Parametrix ChamberDirac Localization SimpleGraph Matrix
  ExteriorAlgebra.WeightedEven

/-- **`c_- ≤ c_⋆`** (QED3_supplement.tex 4c4750b l.5133–5136, `c_- = μ_⋆ b_-² (b_- + μ_⋆)⁻²`:
since `b_- ≤ b_⋆` and `b ↦ μ b² (b + μ)⁻²` is increasing, `c_- ≤ c_⋆`): for `0 < b' ≤ b` and
`μ > 0`, `0 ≤ μ b'² (b' + μ)⁻² ≤ μ` and `μ b'² (b' + μ)⁻² ≤ d - d²/b` with
`d = (b⁻¹ + μ⁻¹)⁻¹`, whose right side is `μ b² (b + μ)⁻²`. -/
theorem mul_sq_div_add_sq_le_sub_sq_div_inv_add_inv {b' b μ : ℝ} (hb' : 0 < b') (hbb : b' ≤ b)
    (hμ : 0 < μ) :
    0 ≤ μ * b' ^ 2 / (b' + μ) ^ 2 ∧ μ * b' ^ 2 / (b' + μ) ^ 2 ≤ μ ∧
      μ * b' ^ 2 / (b' + μ) ^ 2 ≤ (b⁻¹ + μ⁻¹)⁻¹ - (b⁻¹ + μ⁻¹)⁻¹ ^ 2 / b := by
  have hb : 0 < b := hb'.trans_le hbb
  have hb0 : b ≠ 0 := hb.ne'
  have hbμ : 0 < b + μ := add_pos hb hμ
  have hbμ0 : b + μ ≠ 0 := hbμ.ne'
  have hb'μ : 0 < b' + μ := add_pos hb' hμ
  have hd : (b⁻¹ + μ⁻¹)⁻¹ = b * μ / (b + μ) := by rw [inv_add_inv hb0 hμ.ne', inv_div]
  have hc : (b⁻¹ + μ⁻¹)⁻¹ - (b⁻¹ + μ⁻¹)⁻¹ ^ 2 / b = μ * (b / (b + μ)) ^ 2 := by
    rw [hd]
    field_simp
    ring
  have hq : μ * b' ^ 2 / (b' + μ) ^ 2 = μ * (b' / (b' + μ)) ^ 2 := by
    rw [div_pow, mul_div_assoc]
  have h0 : 0 ≤ b' / (b' + μ) := div_nonneg hb'.le hb'μ.le
  have h1 : b' / (b' + μ) ≤ b / (b + μ) := by
    rw [div_le_div_iff₀ hb'μ hbμ]
    nlinarith [mul_le_mul_of_nonneg_right hbb hμ.le]
  have h2 : b' / (b' + μ) ≤ 1 := (div_le_one hb'μ).2 (by linarith)
  rw [hq, hc]
  refine ⟨mul_nonneg hμ.le (sq_nonneg _), ?_, ?_⟩
  · calc μ * (b' / (b' + μ)) ^ 2 ≤ μ * 1 :=
          mul_le_mul_of_nonneg_left (pow_le_one₀ h0 h2) hμ.le
      _ = μ := mul_one μ
  · exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h0 h1 2) hμ.le

/-- **The cutoff clause and the smallness clauses of Steps 4, 5 and 10 hold for large `N`**
(QED3_supplement.tex 4c4750b l.5218, "for large `N` one has `2 j_1 ≤ k_⋆`"; l.5244 and l.5373, the
smallness clause of Step 5; l.5367–5370, `12 ρ c_b⁻¹ L^{-k_⋆} ≤ c_⋆/8` and
`4 L^{-2k_⋆} ≤ 60 κ_1² q²`): at the cutoff `K = N + i`, a stop depth `s` that does not depend on
`N` and the level `k = K - s`, with `v_0 = v̂_K = v + (K/2) log L` and `q = e^{-v_0}`, for `L > 1`,
`p_0 ≥ 1` and constants `a`, `c₁ > 0`, `c₂ > 0`: eventually in `N`,
`2 ⌈2 p_0 log_L v_0⌉ ≤ k`, `a q² v_0^{10 p_0} ≤ 1`, `a L^{-k} ≤ c₁` and `4 L^{-2k} ≤ c₂ q²`. -/
theorem eventually_cutoff_smallness_depthLogCharge {L : ℕ} (hL : 1 < L) (v : ℝ) (i s : ℕ)
    {p0 : ℝ} (hp0 : 1 ≤ p0) (a : ℝ) {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) :
    ∀ᶠ N : ℕ in atTop,
      2 * ⌈2 * p0 * Real.logb L (depthLogCharge L v (N + i))⌉₊ ≤ N + i - s ∧
      a * Real.exp (-depthLogCharge L v (N + i)) ^ 2 *
        depthLogCharge L v (N + i) ^ (10 * p0) ≤ 1 ∧
      a / (L : ℝ) ^ (N + i - s) ≤ c₁ ∧
      4 * ((L : ℝ) ^ (N + i - s))⁻¹ ^ 2 ≤ c₂ * Real.exp (-depthLogCharge L v (N + i)) ^ 2 := by
  have hL1 : (1 : ℝ) < L := by exact_mod_cast hL
  have hL0 : (0 : ℝ) < L := by linarith
  have hlog : 0 < Real.log L := Real.log_pos hL1
  have hp : 0 < p0 := by linarith
  have hp0' : p0 ≠ 0 := hp.ne'
  have hlog' : Real.log L ≠ 0 := hlog.ne'
  -- `v_0 = v + ((N + i)/2) log L → ∞` and `L^{N + i - t} → ∞`
  have hv0 : Tendsto (fun N : ℕ ↦ depthLogCharge L v (N + i)) atTop atTop := by
    have h : Tendsto (fun N : ℕ ↦ v + (N : ℝ) * (Real.log L / 2)) atTop atTop :=
      tendsto_atTop_add_const_left _ v
        (tendsto_natCast_atTop_atTop.atTop_mul_const (half_pos hlog))
    refine tendsto_atTop_mono (fun N ↦ ?_) h
    have hi : (0 : ℝ) ≤ i := Nat.cast_nonneg i
    simp only [depthLogCharge]
    push_cast
    nlinarith [mul_nonneg hi hlog.le]
  have hpow : ∀ t : ℕ, Tendsto (fun N : ℕ ↦ (L : ℝ) ^ (N + i - t)) atTop atTop := fun t ↦
    (tendsto_pow_atTop_atTop_of_one_lt hL1).comp
      ((tendsto_sub_atTop_nat t).comp (tendsto_add_atTop_nat i))
  have hc2 : 0 < c₂ * Real.exp (-v) ^ 2 := mul_pos hc₂ (pow_pos (Real.exp_pos _) 2)
  filter_upwards [hv0.eventually (Real.isLittleO_log_id_atTop.bound
      (show 0 < 1 / (4 * p0) from div_pos one_pos (by linarith))),
    hv0.eventually (eventually_ge_atTop 1),
    ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (10 * p0) 2 two_pos).comp hv0).eventually
      (gt_mem_nhds (show (0 : ℝ) < 1 / (|a| + 1) by positivity)),
    (tendsto_const_nhds.div_atTop (hpow s)).eventually (gt_mem_nhds hc₁),
    (hpow (2 * s)).eventually (eventually_ge_atTop (4 / (c₂ * Real.exp (-v) ^ 2))),
    eventually_ge_atTop (2 * s + 4 + ⌈v / Real.log L⌉₊ * 2)] with N hb h1 h2 h3 h4 hN
  set v₀ := depthLogCharge L v (N + i) with hv₀
  have hv₀0 : 0 ≤ Real.log v₀ := Real.log_nonneg h1
  refine ⟨?_, ?_, h3.le, ?_⟩
  · -- `2 ⌈2 p_0 log_L v_0⌉ ≤ 2 (2 p_0 log_L v_0) + 2 ≤ k`
    rw [Real.norm_of_nonneg hv₀0, id_eq, Real.norm_of_nonneg (show (0 : ℝ) ≤ v₀ by linarith)] at hb
    have hy : 0 ≤ 2 * p0 * Real.logb L v₀ :=
      mul_nonneg (by linarith) (Real.logb_nonneg hL1 h1)
    have hc := Nat.ceil_lt_add_one hy
    have hlb : 2 * p0 * Real.logb L v₀ ≤ v / (2 * Real.log L) + ((N : ℝ) + i) / 4 := by
      rw [Real.logb, mul_div_assoc', div_le_iff₀ hlog]
      have hv' : v₀ = v + ((N : ℝ) + i) / 2 * Real.log L := by
        rw [hv₀, depthLogCharge]
        push_cast
        ring
      have hb' : 2 * p0 * Real.log v₀ ≤ v₀ / 2 := by
        have := mul_le_mul_of_nonneg_left hb (by linarith : (0 : ℝ) ≤ 2 * p0)
        calc 2 * p0 * Real.log v₀ ≤ 2 * p0 * (1 / (4 * p0) * v₀) := this
          _ = v₀ / 2 := by
            rw [show 2 * p0 * (1 / (4 * p0) * v₀) = v₀ / 2 * (p0 / p0) by ring, div_self hp0',
              mul_one]
      calc 2 * p0 * Real.log v₀ ≤ v₀ / 2 := hb'
        _ = (v / (2 * Real.log L) + ((N : ℝ) + i) / 4) * Real.log L := by
          have hcancel : v / (2 * Real.log L) * Real.log L = v / 2 := by
            rw [div_mul_eq_mul_div, mul_div_mul_right _ _ hlog']
          rw [add_mul, hcancel, hv']
          ring
    have hvl : v / Real.log L ≤ ⌈v / Real.log L⌉₊ := Nat.le_ceil _
    have hNr : (2 * s + 4 + ⌈v / Real.log L⌉₊ * 2 : ℝ) ≤ N := by exact_mod_cast hN
    have hsub : ((N + i - s : ℕ) : ℝ) = (N : ℝ) + i - s := by
      rw [Nat.cast_sub (show s ≤ N + i by omega)]
      push_cast
      ring
    have hi : (0 : ℝ) ≤ i := Nat.cast_nonneg i
    have hvd : v / (2 * Real.log L) = v / Real.log L / 2 := by ring
    exact_mod_cast (show ((2 * ⌈2 * p0 * Real.logb L v₀⌉₊ : ℕ) : ℝ) ≤ ((N + i - s : ℕ) : ℝ) by
      rw [hsub]
      push_cast
      linarith)
  · -- `a q² v_0^{10 p_0} ≤ |a| v_0^{10 p_0} e^{-2 v_0} < 1`
    have he : Real.exp (-v₀) ^ 2 = Real.exp (-2 * v₀) := by
      rw [sq, ← Real.exp_add]
      congr 1
      ring
    have hx : 0 ≤ v₀ ^ (10 * p0) * Real.exp (-2 * v₀) :=
      mul_nonneg (Real.rpow_nonneg (by linarith) _) (Real.exp_pos _).le
    have ha : a ≤ |a| := le_abs_self a
    calc a * Real.exp (-v₀) ^ 2 * v₀ ^ (10 * p0) = a * (v₀ ^ (10 * p0) * Real.exp (-2 * v₀)) := by
          rw [he]
          ring
      _ ≤ |a| * (v₀ ^ (10 * p0) * Real.exp (-2 * v₀)) := mul_le_mul_of_nonneg_right ha hx
      _ ≤ |a| * (1 / (|a| + 1)) := mul_le_mul_of_nonneg_left h2.le (abs_nonneg a)
      _ ≤ 1 := by
          rw [mul_one_div, div_le_one (show (0 : ℝ) < |a| + 1 by positivity)]
          linarith
  · -- `4 L^{-2k} ≤ c₂ q²`, with `q² L^{N+i} = e^{-2v}` and `L^{N+i-2s} ≥ 4/(c₂ e^{-2v})`
    have hsq : Real.exp (-v₀) ^ 2 * (L : ℝ) ^ (N + i) = Real.exp (-v) ^ 2 := by
      have h := exp_neg_depthLogCharge_mul_sqrt_pow (vK := v) (L := L) (by omega) (N + i)
      have hs2 : (Real.sqrt L ^ (N + i)) ^ 2 = (L : ℝ) ^ (N + i) := by
        rw [← pow_mul, mul_comm, pow_mul, Real.sq_sqrt hL0.le]
      calc Real.exp (-v₀) ^ 2 * (L : ℝ) ^ (N + i) =
            (Real.exp (-v₀) * Real.sqrt L ^ (N + i)) ^ 2 := by
            rw [mul_pow, hs2]
        _ = Real.exp (-v) ^ 2 := by rw [hv₀, h]
    have hP : (0 : ℝ) < (L : ℝ) ^ (N + i - 2 * s) := pow_pos hL0 _
    have e1 : (L : ℝ) ^ (N + i - s) = (L : ℝ) ^ (N + i - 2 * s) * (L : ℝ) ^ s := by
      rw [← pow_add]
      congr 1
      omega
    have e2 : (L : ℝ) ^ (N + i) = (L : ℝ) ^ (N + i - 2 * s) * (L : ℝ) ^ s * (L : ℝ) ^ s := by
      rw [← pow_add, ← pow_add]
      congr 1
      omega
    have h4' : 4 ≤ c₂ * Real.exp (-v) ^ 2 * (L : ℝ) ^ (N + i - 2 * s) :=
      (div_le_iff₀' hc2).1 h4
    have hq : Real.exp (-v₀) ^ 2 = Real.exp (-v) ^ 2 /
        ((L : ℝ) ^ (N + i - 2 * s) * (L : ℝ) ^ s * (L : ℝ) ^ s) := by
      rw [← e2, ← hsq, mul_div_assoc, div_self (pow_pos hL0 _).ne', mul_one]
    rw [hq, e1]
    have key : 4 * ((L : ℝ) ^ (N + i - 2 * s))⁻¹ ≤ c₂ * Real.exp (-v) ^ 2 := by
      rw [← div_eq_mul_inv, div_le_iff₀ hP]
      linarith
    calc 4 * (((L : ℝ) ^ (N + i - 2 * s) * (L : ℝ) ^ s)⁻¹) ^ 2 =
          4 * ((L : ℝ) ^ (N + i - 2 * s))⁻¹ *
            (((L : ℝ) ^ (N + i - 2 * s))⁻¹ * ((L : ℝ) ^ s)⁻¹ ^ 2) := by
          rw [mul_inv]
          ring
      _ ≤ c₂ * Real.exp (-v) ^ 2 *
            (((L : ℝ) ^ (N + i - 2 * s))⁻¹ * ((L : ℝ) ^ s)⁻¹ ^ 2) :=
          mul_le_mul_of_nonneg_right key (by positivity)
      _ = c₂ * (Real.exp (-v) ^ 2 /
            ((L : ℝ) ^ (N + i - 2 * s) * (L : ℝ) ^ s * (L : ℝ) ^ s)) := by
          rw [div_eq_mul_inv, mul_inv, mul_inv]
          ring

/-- **The cutoff clause and the smallness clauses at the stop level of the tuned flow, for large
`N`** (QED3_supplement.tex 4c4750b l.5218, l.5244, l.5367–5373): on the top torus
`T = n + i_0` of the charge `v_K = v` (the scale condition and `v > 0`), the stop depth `s_⋆` does
not depend on the cutoff `K = N + i`, and for `K ≥ 3` the stop level is `k_⋆ = K - s_⋆`
(`stopLevel_eq`); so `eventually_cutoff_smallness_depthLogCharge` gives, for all large `N` and
the stop level `k_⋆ = j + 1`: `2 ⌈2 p_0 log_L v_0⌉ ≤ k_⋆`, `a q² v_0^{10 p_0} ≤ 1`,
`b' L^{-k_⋆} ≤ c₁` and `4 L^{-2k_⋆} ≤ c₂ q²`, with `v_0 = v̂_K` and `q = e^{-v_0}`. -/
theorem eventually_cutoff_smallness_stopLevel {L : ℕ} (hL : 1 < L) {v : ℝ} (hv : 0 < v)
    (hscale : ∀ x ≥ v, (1 + 3 * Real.log L / (2 * x)) ^ 2 < L) (n i : ℕ) {p0 : ℝ}
    (hp0 : 1 ≤ p0) (a b' : ℝ) {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) :
    ∀ᶠ N : ℕ in atTop, ∀ j : ℕ, j + 1 = stopLevel L n 2 (n + depthSizeExp L 2 v 0) (N + i) v →
      2 * ⌈2 * p0 * Real.logb L (depthLogCharge L v (N + i))⌉₊ ≤ j + 1 ∧
      a * Real.exp (-depthLogCharge L v (N + i)) ^ 2 *
        depthLogCharge L v (N + i) ^ (10 * p0) ≤ 1 ∧
      b' / (L : ℝ) ^ (j + 1) ≤ c₁ ∧
      4 * ((L : ℝ) ^ (j + 1))⁻¹ ^ 2 ≤ c₂ * Real.exp (-depthLogCharge L v (N + i)) ^ 2 := by
  have hT : depthSizeIndex L n 2 (n + depthSizeExp L 2 v 0) v 0 ≤ 0 := by
    simp only [depthSizeIndex]
    omega
  filter_upwards [eventually_cutoff_smallness_depthLogCharge hL v i
      (stopDepth L n 2 (n + depthSizeExp L 2 v 0) v) hp0 a hc₁ hc₂,
    eventually_cutoff_smallness_depthLogCharge hL v i
      (stopDepth L n 2 (n + depthSizeExp L 2 v 0) v) hp0 b' hc₁ hc₂,
    eventually_ge_atTop 3] with N h h' hN j hj
  have hk : j + 1 = N + i - stopDepth L n 2 (n + depthSizeExp L 2 v 0) v :=
    hj.trans (stopLevel_eq hL hv hscale hT
      (stopDepth_lt_of_three_le hL hv hscale (Or.inl rfl) (by omega))).1
  rw [hk]
  exact ⟨h.1, h.2.1, h'.2.2.1, h.2.2.2⟩

/-- **The anchor of Proposition 6.2 (a) at the tuned pair, with Step 8 discharged**
(QED3_supplement.tex 4c4750b l.4911–4912, proof l.5130–5377; a REDUCTION, NOT the source
statement: Steps 7 and 9 and the large-`N` clauses are premises). In the frame of
`exists_constants_forall_chamberTunedFlowPair_stop_half_le_modeReading`, with `𝒮` raised to
dominate the kernel constant of `exists_mul_abs_lineLandauMinimizer_le` (so that the terminal
constant `C_0 = terminalCalibConst C_P γ_P C^F γ^F ≥ C^F` carries the kernel bound of l.5329),
at the data of `P_N(e)` at the class top `x = L^{-i}` (`v_K = -log(e L^{i/2})`, `K = N + i ≥ 3`,
`T = n + i_0`, `m̄ = x`), with a ceiling `e'` of the terminal ceiling set at `C_0` and the
charge at the stop below the frame's `ē`, at the stop level `k_⋆ = j + 1` and the print's
radius `r_1 = μ_⋆²/24 min{ϰ_D, c_- / 28}` (l.5133–5136: `b_- = 1 - L⁻¹`,
`g_- = b_-⁻¹ + μ_⋆⁻¹`, `c_- = μ_⋆ b_-² (b_- + μ_⋆)⁻²`, `ϰ_D = (16 ℓ_⋆³ g_-)⁻¹`), for every pair
`(θ, A)` of a superset of the print's set `𝖭` (`|θ_i - π| ≤ r_1` against the print's
`θ ∈ [π - r_1, π]³`, `A` coclosed of mean zero with `|dA|_∞ ≤ r_1`, l.5292). PREMISES, named
first: the cutoff clause `2 j_1 ≤ k_⋆` (l.4908, l.5218), the
smallness clause of Step 5 (l.5244, l.5373), the large-`N` clauses `12 ρ c_b⁻¹ L^{-k_⋆} ≤ c_⋆/8`,
`(3/4) ϖ μ̄(𝒢ᶜ) ≤ c_⋆/16`, `6 ρ c_b⁻¹ |𝛍| ≤ ½` when `𝛍 < 0` and `4 L^{-2k_⋆} ≤ 60 κ_1² q²`
(l.5367–5370), Step 9 (`𝖯^{A'}(𝒢ᶜ) ≤ e_⋆^{5/4-12ε} + 3 P_0`, l.5358) and Step 7
(`P_0 ≤ ϖ μ̄(𝒢ᶜ)`, l.5304), at the terminal field `A' = A + c_θ` in the carrier's units
(`c_{k_⋆} A + c_{k_⋆} θ/(e_⋆ ℓ_⋆)`). PROVED here: Step 8 (`c(A') ≥ c_⋆/2` and
`𝖤^{A'}‖Φ‖² ≤ 2`, l.5338–5341) at the normalised constant mode of the first unit spinor; `c_- ≤ c_⋆`
and the choice of `r_1` (`24 r_1 ≤ μ_⋆² c_⋆/28`, `r_1 ≤ 1`); the kernel bound at `C_0`; the first
terminal smallness clause `8 C_0² ℓ_⋆⁶ g_- ≤ e_⋆^{-ε/2}` and `e_⋆^{1/4-9ε} ≤ 1/8` from the ceiling
set at the stop (l.8276–8280), whence `c_⋆ ≥ d_⋆/3 ≥ (8/3) e_⋆^{ε/2}` and
`e_⋆^{5/4-12.5ε} ≤ 1/8` (l.5366); `|q| c_{k_⋆} = e_⋆ ≤ 1`; the side `ℓ_⋆ = L M K'` with `K'` odd
and at least `13`; the box radii `v_j^{p_0} ≤ v_0^{p_0}` (l.5221). CONCLUSION:
`φ_N(L^{-i}) ≥ -C_W e²`, `C_W = 1200 ρ C_5 κ_1²` (l.4843). -/
theorem exists_constants_forall_neg_mul_sq_le_chamberTunedPair_of_towerLandauGood {ρ : ℝ}
    (hρ : 0 < ρ) (hρ1 : ρ < 1) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1)
    [∀ a b : ℕ, LinearOrder (ActivityLeg a b (Fin 2 ⊕ Fin 2))]
    [∀ a b c : ℕ, LinearOrder (FirstLeg a b (Fin 2 ⊕ Fin 2) (Fin 3 → ZMod c))]
    [∀ c : ℕ, LinearOrder ((Fin 3 → ZMod c) × (Fin 2 ⊕ Fin 2))]
    [∀ c : ℕ, LinearOrder (ChamberSite c × (Fin 2 ⊕ Fin 2))] :
    ∃ CP γP : ℝ, 0 ≤ CP ∧ 0 < γP ∧ ∃ 𝒮 : ℝ, 1 ≤ 𝒮 ∧
    ∀ (L : ℕ) [NeZero L], Odd L →
    ∀ {κb : Type} [Fintype κb] (bE : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L)),
    IsReflectionEigenbasis bE →
    61 * (sizeConst * count₀) * (L : ℝ) ^ (-(3 / 8 : ℝ) + 6 / 200) ≤ 1 / 16 →
    ∀ κd : ℝ, 7 * decay₀ + 7 ≤ κd → κd ≤ L * (κd - 6 * decay₀ - 4) - 1 →
    ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 200 → 1 - ε < α →
    ∀ p0 : ℝ, 1 ≤ p0 → ∀ᶠ n in atTop,
    ∃ ē : ℝ, 0 < ē ∧
      ∀ {CF γF : ℝ}, 𝒮 ≤ CF → 0 < γF → γF ≤ 24 →
      ∀ (e : ℝ) (i N : ℕ) (eBar0 CSigma gammaSigma e' : ℝ), 0 < e → 3 ≤ N + i →
        0 ≤ CSigma → 0 ≤ gammaSigma →
      let x : ℝ := ((L : ℝ) ^ i)⁻¹
      let v : ℝ := -Real.log (e * √((L ^ i : ℕ) : ℝ))
      let T := n + depthSizeExp L 2 v 0
      e' ∈ terminalCeilingSet eBar0 ε L ((L : ℝ) ^ n) (terminalCalibConst CP γP CF γF)
        orderedKZero CSigma gammaSigma →
      Real.exp (-v) ≤ e' →
      Real.exp (-depthLogCharge L v (N + i - stopLevel L n 2 T (N + i) v)) ≤ ē →
      ∀ j : ℕ, j + 1 = stopLevel L n 2 T (N + i) v →
      let k := j + 1
      let Ns := L * (L ^ n * chamberFlowSide L n T (N + i) k)
      let q := Real.exp (-depthLogCharge L v (N + i))
      let es := Real.exp (-depthLogCharge L v (N + i - k))
      let μs := depthMass L x (N + i - k)
      let b := blockPenaltyCoeff (L : ℝ) k
      let d := (b⁻¹ + μs⁻¹)⁻¹
      let cs := d - d ^ 2 / b
      let bm := 1 - (L : ℝ)⁻¹
      let cm := μs * bm ^ 2 / (bm + μs) ^ 2
      let κD := (16 * (Ns : ℝ) ^ 3 * (bm⁻¹ + μs⁻¹))⁻¹
      let r₁ := μs ^ 2 / 24 * min κD (cm / 28)
      ∀ θ : Fin 3 → ℝ, (∀ a, |θ a - Real.pi| ≤ r₁) →
      ∀ A : LatticeLink (Fin 3 → ZMod Ns) (Fin 3) → ℝ,
        LatticeGauge.Abelian.divergence (Pi.single · 1) A = 0 → (∀ μ, ∑ z, A ⟨z, μ⟩ = 0) →
        (∀ Q, |LatticeGauge.Abelian.curl (Pi.single · 1) A Q| ≤ r₁) →
      let v₀ := depthLogCharge L v (N + i)
      ∀ hcut : 2 * ⌈2 * p0 * Real.logb L v₀⌉₊ ≤ k,
      let tw := fun a : Fin 3 ↦ θ a / (es * (Ns : ℝ))
      let μN := depthMass L x (N + i) +
        (chamberTunedFlowPair L n T (N + i) v ε α κd ρ bE x p0 2).1
      let w := (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ)
      let cb := freeCoercivityConst w ρ
      let C₅ := 108 / cb + 6
      let R := (lineFluctuationRowSup (Fin 3) L (L * L ^ n) bE).toReal
      let J := ⌈2 * p0 * Real.logb L v₀⌉₊
      let ℓ := L ^ (2 * J)
      let C := 1 / (8 * (min (w (Fin.last 3)) (internalGap w) / (6 * (3 : ℝ)))) +
        (internalGap w)⁻¹
      let G := towerLandauGood L bE k Ns J ℓ (by omega) R
      let S := towerBox (Fin 3) L (κ := κb) k Ns
        (fun t : Fin k ↦ depthLogCharge L v (N + i - (j - (t : ℕ))) ^ p0)
      let ν := Measure.pi fun _ : TowerBasisIndex (Fin 3) L κb Ns k ↦ gaussianReal 0 1
      let ζ : (TowerBasisIndex (Fin 3) L κb Ns k → ℝ) → TowerFluct (Fin 3) L Ns k :=
        fun z a l ↦ towerFluctOfBasis (Fin 3) L bE k Ns z ⟨a, l⟩
      let B := fun z ↦ towerBlockedOperator L chamberGamma w ρ k Ns q
        (fun _ : Set.powersetCard (Fin 3) 1 ↦ Real.pi / q) μN
        (towerCurlScale L (Fin 3) k • A + fun l : LatticeLink (Fin 3 → ZMod Ns) (Fin 3) ↦
          (towerCurlScale L (Fin 3) k • tw) l.dir) (ζ z)
      let I := ∫ z in S, ‖(B z).det‖ ∂ν
      let Pc := (∫ z in S \ G, ‖(B z).det‖ ∂ν) / I
      ∀ ϖμ P₀ : ℝ,
      64 * C₅ * C * R ^ 2 * (L : ℝ) ^ 4 * q ^ 2 * v₀ ^ (10 * p0) ≤ 1 →
      12 * (ρ / cb) / (L : ℝ) ^ k ≤ cs / 8 → 3 / 4 * ϖμ ≤ cs / 16 →
      (μN < 0 → 6 * ρ / cb * |μN| ≤ 1 / 2) → 4 * ((L : ℝ) ^ k)⁻¹ ^ 2 ≤ 60 * R ^ 2 * q ^ 2 →
      Pc ≤ es ^ (5 / 4 - 12 * ε) + 3 * P₀ → P₀ ≤ ϖμ →
        -(1200 * ρ * C₅ * R ^ 2 * e ^ 2) ≤
          x + (L : ℝ) ^ N * (chamberTunedPair ρ L n 2 ε α κd bE x p0 N e).1 := by
  obtain ⟨CP, γP, hCP, hγP, 𝒮, h𝒮, H8⟩ :=
    exists_constants_forall_chamberTunedFlowPair_stop_half_le_modeReading hρ hρ1 hα0 hα1
  obtain ⟨Cu, -, hCu⟩ := exists_mul_abs_lineLandauMinimizer_le (Fin 3)
  refine ⟨CP, γP, hCP, hγP, max 𝒮 Cu, le_max_of_le_left h𝒮, fun L _ hL κb _ bE hbE hLfl ↦ ?_⟩
  intro κd hκd1 hκd2 ε hε hεbar hα p0 hp0
  filter_upwards [H8 L hL bE hbE hLfl κd hκd1 hκd2 ε hε hεbar hα p0] with n hn
  refine hn.elim fun ē hē ↦ ⟨ē, hē.1, ?_⟩
  intro CF γF hCF hγF hγF24 e i N eBar0 CSigma gammaSigma e' he hNi hCS hgS x v T he' hvK hstop
    j hj k Ns q es μs b d cs bm cm κD r₁ θ hθ A hdiv hmean hcurl v₀ hcut tw μN w cb C₅ R J ℓ C G
    S ν ζ B I Pc ϖμ P₀ hsm h1 h3 hmu hd h9 h7
  -- the constants: `𝒮 ≤ C^F`, `C_u ≤ C^F ≤ C₀` and `C₀ ≥ 1`
  have hCF𝒮 : 𝒮 ≤ CF := (le_max_left _ _).trans hCF
  have hC0 : 1 ≤ terminalCalibConst CP γP CF γF :=
    one_le_terminalCalibConst CP γP (zero_le_one.trans (h𝒮.trans hCF𝒮)) hγF
  have hCuT : Cu ≤ terminalCalibConst CP γP CF γF :=
    ((le_max_right _ _).trans hCF).trans ((le_max_right _ _).trans (le_max_left _ _))
  have hcK : 0 ≤ orderedKZero := by
    unfold orderedKZero
    positivity
  -- the scales of the stop: `k_⋆ = K - s_⋆`, `ℓ_⋆ = L^{T + s_⋆} = L M K'`
  have hL13 : 13 ≤ L := le_trans (by norm_num) (four_pow_le_and_le_rpow_of_flowParameter hLfl).1
  have hL1 : 1 < L := by omega
  have hL0 : (0 : ℝ) < L := Nat.cast_pos.2 (NeZero.pos L)
  have hL1r : (1 : ℝ) < L := by exact_mod_cast hL1
  have hx0 : 0 < x := inv_pos.2 (pow_pos hL0 i)
  obtain ⟨-, h8K, hlogK, hscale⟩ := scale_of_mem_terminalCeilingSet he' hvK
  have hv0 : 0 < v := by linarith only [h8K]
  have h31 : (31 * L + 16 : ℝ) < v ^ 2 := by
    have h1' := (he'.2.2 v hlogK).2.2.1
    have h2' : v ≤ v ^ 2 := le_self_pow₀ (by linarith only [h8K]) two_ne_zero
    linarith only [h1', h2']
  have hT : depthSizeIndex L n 2 T v 0 ≤ 0 := by
    change depthSizeIndex L n 2 (n + depthSizeExp L 2 v 0) v 0 ≤ 0
    simp only [depthSizeIndex]
    omega
  have hK : stopDepth L n 2 T v < N + i :=
    stopDepth_lt_of_three_le hL1 hv0 hscale (Or.inl rfl) hNi
  obtain ⟨hk1, -⟩ := stopLevel_eq hL1 hv0 hscale hT hK
  have hks : N + i - k = stopDepth L n 2 T v := by
    change N + i - (j + 1) = _
    rw [hj, hk1]
    omega
  have hkK : k ≤ N + i := by
    change j + 1 ≤ N + i
    rw [hj, hk1]
    omega
  have hk1' : 1 ≤ k := Nat.succ_le_succ (Nat.zero_le j)
  have hside := unitSide_eq_chamberFlowSide hL13 hL hv0 hscale h31 hT (j := k) hks.ge
  have hNeq : Ns = L ^ (T + stopDepth L n 2 T v) := by
    change L * (L ^ n * chamberFlowSide L n T (N + i) k) = _
    rw [← mul_assoc, ← hside.1, hks]
  -- the terminal smallness at the stop, from the ceiling set (l.8276–8280)
  obtain ⟨hs1, -, hs3, -, -, -, -, -, -, hes0, hes1, -, -, -, hμs0, hNs1⟩ :=
    stopConditions_of_mem_terminalCeilingSet he' hvK hT hx0 (zero_le_one.trans hC0) hcK hCS hgS
      (p₀ := 9) (N := Ns) (v := depthLogCharge L v (N + i - k)) (e := es)
      (p := depthLogCharge L v (N + i - k) ^ 19) (μ := μs) (congrArg (depthLogCharge L v) hks)
      rfl rfl rfl hNeq (congrArg (depthMass L x) hks)
  have hqe : |q| * towerCurlScale L (Fin 3) k = es :=
    abs_mul_towerCurlScale_eq_of_stop (vK := v) (Nat.sub_le (N + i) k) (by omega) rfl rfl
  -- `c_- ≤ c_⋆`, `c_⋆ ≥ d_⋆/3 ≥ (8/3) e_⋆^{ε/2}` and `e_⋆^{5/4-12.5ε} ≤ 1/8`
  have hb0 : 1 - (L : ℝ)⁻¹ ≤ b := sub_le_blockPenaltyCoeff hL1r hk1'
  have hLi : (L : ℝ)⁻¹ ≤ 2⁻¹ := inv_anti₀ two_pos (by exact_mod_cast hL1)
  have hbm0 : 0 < 1 - (L : ℝ)⁻¹ := sub_pos.2 (inv_lt_one_of_one_lt₀ hL1r)
  have hbm1 : 1 - (L : ℝ)⁻¹ ≤ 1 := sub_le_self _ (inv_nonneg.2 hL0.le)
  have hbpos : 0 < b := hbm0.trans_le hb0
  have hμs1 : μs ≤ 1 := depthMass_le_one hL1 hx0 _
  have hμb : μs ≤ 2 * b := by linarith only [hμs1, hb0, hLi]
  obtain ⟨hcm0, hcmμ, hcmcs⟩ := mul_sq_div_add_sq_le_sub_sq_div_inv_add_inv hbm0 hb0 hμs0
  obtain ⟨-, -, hcs3⟩ := div_three_le_sub_sq_div_inv_add_inv hbpos hμs0 hμb
  have hX : 0 < es ^ (ε / 2) := Real.rpow_pos_of_pos hes0 _
  have hg : 0 < (1 - (L : ℝ)⁻¹)⁻¹ + μs⁻¹ := add_pos (inv_pos.2 hbm0) (inv_pos.2 hμs0)
  have h8g : 8 * ((1 - (L : ℝ)⁻¹)⁻¹ + μs⁻¹) ≤ es ^ (-ε / 2) := by
    have hCN : 1 ≤ terminalCalibConst CP γP CF γF ^ 2 * (Ns : ℝ) ^ 6 :=
      one_le_mul_of_one_le_of_one_le (one_le_pow₀ hC0) (one_le_pow₀ hNs1)
    refine le_trans ?_ hs1
    calc 8 * ((1 - (L : ℝ)⁻¹)⁻¹ + μs⁻¹) = 8 * 1 * ((1 - (L : ℝ)⁻¹)⁻¹ + μs⁻¹) := by ring
      _ ≤ 8 * (terminalCalibConst CP γP CF γF ^ 2 * (Ns : ℝ) ^ 6) *
          ((1 - (L : ℝ)⁻¹)⁻¹ + μs⁻¹) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hCN (by norm_num)) hg.le
      _ = 8 * terminalCalibConst CP γP CF γF ^ 2 * (Ns : ℝ) ^ 6 *
          ((1 - (L : ℝ)⁻¹)⁻¹ + μs⁻¹) := by ring
  have hE : es ^ (-ε / 2) = (es ^ (ε / 2))⁻¹ := by rw [neg_div, Real.rpow_neg hes0.le]
  have hgd : 8 * es ^ (ε / 2) ≤ ((1 - (L : ℝ)⁻¹)⁻¹ + μs⁻¹)⁻¹ := by
    rw [le_inv_comm₀ (mul_pos (by norm_num : (0 : ℝ) < 8) hX) hg, mul_inv, ← hE]
    linarith only [h8g]
  have hdg : ((1 - (L : ℝ)⁻¹)⁻¹ + μs⁻¹)⁻¹ ≤ (b⁻¹ + μs⁻¹)⁻¹ :=
    inv_anti₀ (add_pos (inv_pos.2 hbpos) (inv_pos.2 hμs0))
      (add_le_add (inv_anti₀ hbm0 hb0) le_rfl)
  have hcs : 8 / 3 * es ^ (ε / 2) ≤ cs := by
    change 8 / 3 * es ^ (ε / 2) ≤ (b⁻¹ + μs⁻¹)⁻¹ - (b⁻¹ + μs⁻¹)⁻¹ ^ 2 / b
    linarith only [hgd, hdg, hcs3]
  have he8 : es ^ (5 / 4 - 25 / 2 * ε) ≤ 1 / 8 :=
    (Real.rpow_le_rpow_of_exponent_ge hes0 hes1 (by linarith only [hεbar, hε])).trans hs3
  -- the radius `r_1 = μ_⋆²/24 min{ϰ_D, c_- / 28}`: `0 ≤ r_1 ≤ 1` and `24 r_1 ≤ μ_⋆² c_⋆/28`
  have hκD : 0 < κD := inv_pos.2 (mul_pos (mul_pos (by norm_num)
    (pow_pos (zero_lt_one.trans_le hNs1) 3)) hg)
  have hmin0 : 0 ≤ min κD (cm / 28) := le_min hκD.le (div_nonneg hcm0 (by norm_num))
  have hmin1 : min κD (cm / 28) ≤ cm / 28 := min_le_right _ _
  have hr0 : 0 ≤ r₁ := mul_nonneg (div_nonneg (sq_nonneg _) (by norm_num)) hmin0
  have hr1 : r₁ ≤ 1 := by
    have hμ2 : μs ^ 2 ≤ 1 := pow_le_one₀ hμs0.le hμs1
    have hcm1 : μs * (1 - (L : ℝ)⁻¹) ^ 2 / (1 - (L : ℝ)⁻¹ + μs) ^ 2 / 28 ≤ 1 := by
      linarith only [hcmμ, hμs1]
    calc r₁ = μs ^ 2 / 24 * min κD (cm / 28) := rfl
      _ ≤ 1 / 24 * 1 := mul_le_mul (by linarith only [hμ2]) (hmin1.trans hcm1) hmin0
          (by norm_num)
      _ ≤ 1 := by norm_num
  have hrc : 24 * r₁ ≤ depthMass L x (N + i - k) ^ 2 * (cs / 28) := by
    have h := mul_le_mul_of_nonneg_left
      (hmin1.trans (div_le_div_of_nonneg_right hcmcs (by norm_num))) (sq_nonneg μs)
    calc 24 * r₁ = μs ^ 2 * min κD (cm / 28) := by
          change 24 * (μs ^ 2 / 24 * min κD (cm / 28)) = _
          ring
      _ ≤ μs ^ 2 * (cs / 28) := h
  -- the kernel bound at `C₀` and the first clause of the terminal smallness
  have hker : ∀ (B' : LatticeLink (Fin 3 → ZMod Ns) (Fin 3) → ℝ) (β : ℝ),
      (∀ c, |B' c| ≤ β) → ∀ l, (L : ℝ) ^ k * |lineLandauMinimizer L Ns k B' l| ≤
        terminalCalibConst CP γP CF γF * β := fun B' β hB l ↦
    (hCu L k Ns B' β hB l).trans
      (mul_le_mul_of_nonneg_right hCuT ((abs_nonneg _).trans (hB ⟨0, 0⟩)))
  have hsm349 : 8 * terminalCalibConst CP γP CF γF ^ 2 * (Ns : ℝ) ^ 6 *
      ((1 - (L : ℝ)⁻¹)⁻¹ + μs⁻¹) ≤ (|q| * towerCurlScale L (Fin 3) k) ^ (-ε / 2) := by
    rw [hqe]
    exact hs1
  -- Step 8 at the normalised constant mode of the first unit spinor
  have hu0 : ∀ a, (Pi.single (Sum.inl 0) 1 : Fin 2 ⊕ Fin 2 → ℂ) (Sum.inr a) = 0 :=
    fun a ↦ by simp
  have hu1 : ∑ σ, ‖(Pi.single (Sum.inl 0) 1 : Fin 2 ⊕ Fin 2 → ℂ) σ‖ ^ 2 = 1 := by simp
  have H := hē.2 hCF𝒮 hγF hγF24 T (N + i) v x eBar0 CSigma gammaSigma e' hCS hgS he' hvK hT hK
    hp0 hx0 hstop j hj r₁ hr0 hr1 θ hθ A hdiv hmean hcurl (Pi.single (Sum.inl 0) 1) hu0 hu1
    (terminalCalibConst CP γP CF γF) (1 - (L : ℝ)⁻¹) μs hbm0 hbm1 hμs0.le hker hs1 hrc
  -- the field `c_k (A + c_θ) = c_k A + c_k c_θ` and the data of the anchor reduction
  have hF : towerCurlScale L (Fin 3) k •
      (A + fun l : LatticeLink (Fin 3 → ZMod Ns) (Fin 3) ↦ tw l.dir) =
      towerCurlScale L (Fin 3) k • A + fun l : LatticeLink (Fin 3 → ZMod Ns) (Fin 3) ↦
        (towerCurlScale L (Fin 3) k • tw) l.dir :=
    smul_add _ _ _
  have hck : 0 < towerCurlScale L (Fin 3) k := towerCurlScale_pos k
  have hdivc : LatticeGauge.Abelian.divergence (Pi.single · 1)
      (towerCurlScale L (Fin 3) k • A) = 0 := by
    rw [map_smul, hdiv, smul_zero]
  have hmeanc : ∀ a, ∑ z, (towerCurlScale L (Fin 3) k • A) ⟨z, a⟩ = 0 := fun a ↦ by
    simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, hmean a, mul_zero]
  have hcurlc : ∀ Q, |LatticeGauge.Abelian.curl (Pi.single · 1)
      (towerCurlScale L (Fin 3) k • A) Q| ≤ towerCurlScale L (Fin 3) k * r₁ := fun Q ↦ by
    rw [map_smul, Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_pos hck]
    exact mul_le_mul_of_nonneg_left (hcurl Q) hck.le
  have hNt : ∃ t : ℕ, Odd t ∧ 13 ≤ t ∧ Ns = L * L ^ n * t :=
    ⟨chamberFlowSide L n T (N + i) k, hside.2.1, hside.2.2, (mul_assoc _ _ _).symm⟩
  have hv01 : 1 ≤ depthLogCharge L v (N + i) := by
    linarith only [le_depthLogCharge (vK := v) hL1.le (N + i), h8K]
  have hqb : ∀ t : Fin k, depthLogCharge L v (N + i - (j - (t : ℕ))) ^ p0 ≤
      depthLogCharge L v (N + i) ^ p0 := fun t ↦
    Real.rpow_le_rpow
      (by linarith only [le_depthLogCharge (vK := v) hL1.le (N + i - (j - (t : ℕ))), h8K])
      (depthLogCharge_mono hL1.le (Nat.sub_le _ _)) (by linarith only [hp0])
  have hvc := sum_norm_sq_rpow_smul_towerConstantMode Ns (fun _ ↦ Real.pi)
    (Pi.single (Sum.inl 0) 1 : Fin 2 ⊕ Fin 2 → ℂ) hu1
  exact neg_mul_sq_le_chamberTunedPair_of_towerLandauGood hρ hρ1.le L (L * L ^ n) hL
    (by omega) n (ε := ε) (α := α) (κd := κd) bE p0 he i N hNi (k := k) hk1' Ns hNt
    (fun t : Fin k ↦ depthLogCharge L v (N + i - (j - (t : ℕ))) ^ p0) hv01
    (by linarith only [hp0]) hqb hcut (fun _ ↦ Real.pi / q) (towerCurlScale L (Fin 3) k • A)
    (towerCurlScale L (Fin 3) k • tw) hker hdivc hmeanc hcurlc hbm0 hbm1 hμs0.le
    (by linarith only [hεbar]) hr1
    ((Ns : ℝ) ^ (-(3 / 2 : ℝ)) • towerConstantMode Ns (fun _ ↦ Real.pi) (Pi.single (Sum.inl 0) 1))
    hvc (cs := cs) (es := es) (ϖμ := ϖμ) (P₀ := P₀) (hqe.trans_le hes1) hsm349 hsm hes0 hcs he8 h1
    h3 hmu hd (hF ▸ H.1) (hF ▸ H.2) h9 h7

/-- WEAKER than the print, said first: the class tops `m̄ = L^{-i}` only, eventually in the block
exponent `n`, `r = 2` (Proposition 6.2 (a), l.4911–4912, states the anchor at every
`m̄ ∈ (0, 1]` with `e h(m̄)^{1/2} ≤ e₁`). **The anchor of Proposition 6.2 (a) at the tuned pair,
from the good pair of Steps 7 and 9** (QED3_supplement.tex 4c4750b l.4911–4912, proof
l.5130–5377; a REDUCTION, NOT the source statement). The conclusion is the premise `hanchor` of
`eventually_exists_chamberTunedPair_half_le_of_anchor_junction`, in its form: eventually in `n`,
one ceiling `ē`, one `C_W ≥ 0` and thresholds `N_A(e, i)` with `φ_N(L^{-i}) ≥ -C_W e²` for
`e L^{i/2} ≤ ē` and `N ≥ N_A(e, i)`. PREMISE `hgood`, named first, eventually in `n` below its
own ceiling and for large `N`: at the stop level `k_⋆ = j + 1` of `P_N(e)` at the class top,
whenever the cutoff clause `2 j_1 ≤ k_⋆` holds, some pair `(θ, A)` of a superset of the print's
set `𝖭` (`|θ_i - π| ≤ r_1`, the print has `θ ∈ [π - r_1, π]³`; `A` coclosed of mean zero with
`|dA|_∞ ≤ r_1`, l.5292, at the print's radius
`r_1`, l.5133–5136) and numbers `ϖμ`, `P₀` satisfy the clause `(3/4) ϖμ ≤ c_⋆/16` (l.5367),
Step 9, `𝖯^{A'}(𝒢ᶜ) ≤ e_⋆^{5/4-12ε} + 3 P₀` (l.5358), and Step 7, `P₀ ≤ ϖμ` (l.5304; there
`P₀ = 𝖯^{0,A'}(𝒢ᶜ)` and `ϖμ = ϖ μ̄(𝒢ᶜ)`), at the native law `𝖯^{A'} ∝ det B` on the box at
`A' = A + c_θ`. PROVED here, beyond
`exists_constants_forall_neg_mul_sq_le_chamberTunedPair_of_towerLandauGood` (Step 8, the choice of
`r_1`, the kernel bound, the terminal smallness): a ceiling of the terminal ceiling set at the
terminal constant (`exists_min_mem_terminalCeilingSet_of_one_le`); the stop below the frame's
ceiling (`e_⋆ ≤ e L^{i/2}`); the large-`N` clauses of l.5218, l.5244 and l.5367–5373
(`eventually_cutoff_smallness_stopLevel`, with `c_- ≤ c_⋆` for `12 ρ c_b⁻¹ L^{-k_⋆} ≤ c_⋆/8` and
`κ_1 > 0` for `4 L^{-2k_⋆} ≤ 60 κ_1² q²`); the mass clause `6 ρ c_b⁻¹ |𝛍| ≤ ½`
(`eventually_exists_chargeCeiling_mul_abs_depthMass_add_chamberTunedFlowPair_fst_le`). -/
theorem eventually_exists_neg_mul_sq_le_chamberTunedPair_of_goodPair {ρ : ℝ} (hρ : 0 < ρ)
    (hρ1 : ρ < 1) (L : ℕ) [NeZero L] (hL : Odd L)
    (hLfl : 61 * (sizeConst * count₀) * (L : ℝ) ^ (-(3 / 8 : ℝ) + 6 / 200) ≤ 1 / 16)
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) {κb : Type} [Fintype κb]
    (bE : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L)) (hbE : IsReflectionEigenbasis bE)
    [∀ a b : ℕ, LinearOrder (ActivityLeg a b (Fin 2 ⊕ Fin 2))]
    [∀ a b c : ℕ, LinearOrder (FirstLeg a b (Fin 2 ⊕ Fin 2) (Fin 3 → ZMod c))]
    [∀ c : ℕ, LinearOrder ((Fin 3 → ZMod c) × (Fin 2 ⊕ Fin 2))]
    [∀ c : ℕ, LinearOrder (ChamberSite c × (Fin 2 ⊕ Fin 2))]
    (κd : ℝ) (hκd1 : 7 * decay₀ + 7 ≤ κd) (hκd2 : κd ≤ L * (κd - 6 * decay₀ - 4) - 1)
    (ε : ℝ) (hε : 0 < ε) (hε1 : ε ≤ 1 / 200) (hεα : 1 - ε < α) (p0 : ℝ) (hp0 : 1 ≤ p0)
    (hgood : ∀ᶠ n in atTop, ∃ ē : ℝ, 0 < ē ∧
      ∀ e : ℝ, 0 < e → ∀ i : ℕ, e * √((L : ℝ) ^ i) ≤ ē → ∀ᶠ N : ℕ in atTop,
      let x : ℝ := ((L : ℝ) ^ i)⁻¹
      let v : ℝ := -Real.log (e * √((L ^ i : ℕ) : ℝ))
      let T := n + depthSizeExp L 2 v 0
      ∀ j : ℕ, j + 1 = stopLevel L n 2 T (N + i) v →
      let k := j + 1
      let Ns := L * (L ^ n * chamberFlowSide L n T (N + i) k)
      let q := Real.exp (-depthLogCharge L v (N + i))
      let es := Real.exp (-depthLogCharge L v (N + i - k))
      let μs := depthMass L x (N + i - k)
      let b := blockPenaltyCoeff (L : ℝ) k
      let d := (b⁻¹ + μs⁻¹)⁻¹
      let cs := d - d ^ 2 / b
      let bm := 1 - (L : ℝ)⁻¹
      let cm := μs * bm ^ 2 / (bm + μs) ^ 2
      let κD := (16 * (Ns : ℝ) ^ 3 * (bm⁻¹ + μs⁻¹))⁻¹
      let r₁ := μs ^ 2 / 24 * min κD (cm / 28)
      let v₀ := depthLogCharge L v (N + i)
      ∀ hcut : 2 * ⌈2 * p0 * Real.logb L v₀⌉₊ ≤ k,
      let μN := depthMass L x (N + i) +
        (chamberTunedFlowPair L n T (N + i) v ε α κd ρ bE x p0 2).1
      let w := (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ)
      let R := (lineFluctuationRowSup (Fin 3) L (L * L ^ n) bE).toReal
      let J := ⌈2 * p0 * Real.logb L v₀⌉₊
      let ℓ := L ^ (2 * J)
      let G := towerLandauGood L bE k Ns J ℓ (by omega) R
      let S := towerBox (Fin 3) L (κ := κb) k Ns
        (fun t : Fin k ↦ depthLogCharge L v (N + i - (j - (t : ℕ))) ^ p0)
      let ν := Measure.pi fun _ : TowerBasisIndex (Fin 3) L κb Ns k ↦ gaussianReal 0 1
      let ζ : (TowerBasisIndex (Fin 3) L κb Ns k → ℝ) → TowerFluct (Fin 3) L Ns k :=
        fun z a l ↦ towerFluctOfBasis (Fin 3) L bE k Ns z ⟨a, l⟩
      ∃ θ : Fin 3 → ℝ, (∀ a, |θ a - Real.pi| ≤ r₁) ∧
      ∃ A : LatticeLink (Fin 3 → ZMod Ns) (Fin 3) → ℝ,
        LatticeGauge.Abelian.divergence (Pi.single · 1) A = 0 ∧ (∀ μ, ∑ z, A ⟨z, μ⟩ = 0) ∧
        (∀ Q, |LatticeGauge.Abelian.curl (Pi.single · 1) A Q| ≤ r₁) ∧
      ∃ ϖμ P₀ : ℝ,
        let tw := fun a : Fin 3 ↦ θ a / (es * (Ns : ℝ))
        let B := fun z ↦ towerBlockedOperator L chamberGamma w ρ k Ns q
          (fun _ : Set.powersetCard (Fin 3) 1 ↦ Real.pi / q) μN
          (towerCurlScale L (Fin 3) k • A + fun l : LatticeLink (Fin 3 → ZMod Ns) (Fin 3) ↦
            (towerCurlScale L (Fin 3) k • tw) l.dir) (ζ z)
        3 / 4 * ϖμ ≤ cs / 16 ∧
          (∫ z in S \ G, ‖(B z).det‖ ∂ν) / (∫ z in S, ‖(B z).det‖ ∂ν) ≤
            es ^ (5 / 4 - 12 * ε) + 3 * P₀ ∧ P₀ ≤ ϖμ) :
    ∀ᶠ n in atTop, ∃ (ē CW : ℝ) (NA : ℝ → ℕ → ℕ), 0 < ē ∧ 0 ≤ CW ∧
      ∀ e : ℝ, 0 < e → ∀ i : ℕ, e * Real.sqrt ((L : ℝ) ^ i) ≤ ē → ∀ N : ℕ, NA e i ≤ N →
        -(CW * e ^ 2) ≤ ((L : ℝ) ^ i)⁻¹ +
          (L : ℝ) ^ N * (chamberTunedPair ρ L n 2 ε α κd bE ((L : ℝ) ^ i)⁻¹ p0 N e).1 := by
  obtain ⟨CP, γP, -, -, 𝒮, h𝒮, HA⟩ :=
    exists_constants_forall_neg_mul_sq_le_chamberTunedPair_of_towerLandauGood hρ hρ1 hα0 hα1
  have hL1n : 1 < L :=
    lt_of_lt_of_le (by norm_num) (four_pow_le_and_le_rpow_of_flowParameter hLfl).1
  have hL0 : (0 : ℝ) < L := Nat.cast_pos.2 (NeZero.pos L)
  have hL4 : 4 ≤ L := le_trans (by norm_num) (four_pow_le_and_le_rpow_of_flowParameter hLfl).1
  have hL1 : (1 : ℝ) < L := by exact_mod_cast hL1n
  have hbm0 : 0 < 1 - (L : ℝ)⁻¹ := sub_pos.2 (inv_lt_one_of_one_lt₀ hL1)
  have hC0 : 1 ≤ terminalCalibConst CP γP 𝒮 1 :=
    one_le_terminalCalibConst CP γP (zero_le_one.trans h𝒮) one_pos
  filter_upwards [HA L hL bE hbE hLfl κd hκd1 hκd2 ε hε hε1 hεα p0 hp0, hgood,
    eventually_exists_chargeCeiling_mul_abs_depthMass_add_chamberTunedFlowPair_fst_le hρ hρ1.le L
      hL hLfl hα0 hα1 bE hbE κd hκd1 hκd2 ε hε hε1 hεα p0 hp0] with n hA hG hM
  obtain ⟨ē₁, hē₁, HA⟩ := hA
  obtain ⟨ē₂, hē₂, HG⟩ := hG
  obtain ⟨ē₃, hē₃, HM⟩ := hM
  -- a ceiling of the terminal ceiling set at `C₀ = terminalCalibConst C_P γ_P 𝒮 1`
  obtain ⟨V₁, -, he'⟩ := exists_min_mem_terminalCeilingSet_of_one_le hε
    (show ε ≤ orderedEpsilon from hε1) (by omega : 2 ≤ L) (M := (L : ℝ) ^ n)
    (one_le_pow₀ hL1.le) hC0 orderedKZero 0 (gammaSigma := 1) one_pos (eBar0 := 1) one_pos
  -- the constants `c_b > 0` and `κ_1 > 0`
  set cb : ℝ := freeCoercivityConst (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) ρ
  have hcb : 0 < cb := freeCoercivityConst_standard_pos hρ
  set R : ℝ := (lineFluctuationRowSup (Fin 3) L (L * L ^ n) bE).toReal
  have hR : 0 < R := by
    let sides := {m : ℕ+ | ∃ t : ℕ, Odd t ∧ 13 ≤ t ∧ (m : ℕ) = L * L ^ n * t}
    let N₀ : ℕ+ := ⟨L * L ^ n * 13, Nat.mul_pos (NeZero.pos _) (by norm_num)⟩
    have hS : N₀ ∈ sides := ⟨13, by decide, le_rfl, rfl⟩
    have h2 : 2 ≤ (N₀ : ℕ) :=
      (by norm_num : 2 ≤ 13).trans (Nat.le_mul_of_pos_left _ (NeZero.pos (L * L ^ n)))
    obtain ⟨-, -, hpos, -⟩ := isLUB_landauSchurSums_pos L hL (by omega) bE hS h2
    have eR : sSup (landauRowSums L bE sides) = R :=
      (lineFluctuationRowSup_toReal_eq_sSup hL (by omega) (L * L ^ n) bE).symm
    rw [← eR]
    exact hpos
  set C : ℝ := 1 / (8 * (min ((![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) (Fin.last 3))
    (internalGap (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ)) / (6 * (3 : ℝ)))) +
    (internalGap (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ))⁻¹
  have hCW : 0 ≤ 1200 * ρ * (108 / cb + 6) * R ^ 2 :=
    mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hρ.le)
      (add_nonneg (div_nonneg (by norm_num) hcb.le) (by norm_num))) (sq_nonneg _)
  -- the common ceiling
  obtain ⟨ē, hēd⟩ : ∃ ē : ℝ,
      ē = min (min ē₁ ē₂) (min ē₃ (min 1 (min (1 / 3) (Real.exp (-V₁))))) := ⟨_, rfl⟩
  have hē : 0 < ē := by rw [hēd]; exact lt_min (lt_min hē₁ hē₂) (lt_min hē₃ he'.1)
  have h1 : ē ≤ ē₁ := by rw [hēd]; exact (min_le_left _ _).trans (min_le_left _ _)
  have h2 : ē ≤ ē₂ := by rw [hēd]; exact (min_le_left _ _).trans (min_le_right _ _)
  have h3 : ē ≤ ē₃ := by rw [hēd]; exact (min_le_right _ _).trans (min_le_left _ _)
  have h4 : ē ≤ min 1 (min (1 / 3) (Real.exp (-V₁))) := by
    rw [hēd]
    exact (min_le_right _ _).trans (min_le_right _ _)
  -- the anchor at every class top below `ē`, for large `N`
  have key : ∀ e : ℝ, 0 < e → ∀ i : ℕ, e * √((L : ℝ) ^ i) ≤ ē → ∀ᶠ N : ℕ in atTop,
      -(1200 * ρ * (108 / cb + 6) * R ^ 2 * e ^ 2) ≤ ((L : ℝ) ^ i)⁻¹ +
        (L : ℝ) ^ N * (chamberTunedPair ρ L n 2 ε α κd bE ((L : ℝ) ^ i)⁻¹ p0 N e).1 := by
    intro e he i hei
    have hx0 : (0 : ℝ) < ((L : ℝ) ^ i)⁻¹ := inv_pos.2 (pow_pos hL0 i)
    set v : ℝ := -Real.log (e * √((L ^ i : ℕ) : ℝ)) with hvd
    have hev : Real.exp (-v) = e * √((L : ℝ) ^ i) := by
      rw [hvd, neg_neg, Real.exp_log (mul_pos he (Real.sqrt_pos.2
        (Nat.cast_pos.2 (pow_pos (NeZero.pos L) i)))), Nat.cast_pow]
    have hvK : Real.exp (-v) ≤ min 1 (min (1 / 3) (Real.exp (-V₁))) :=
      hev.trans_le (hei.trans h4)
    obtain ⟨-, h8K, -, hscale⟩ := scale_of_mem_terminalCeilingSet he' hvK
    have hv0 : 0 < v := by linarith only [h8K]
    have hT : depthSizeIndex L n 2 (n + depthSizeExp L 2 v 0) v 0 ≤ 0 := by
      simp only [depthSizeIndex]
      omega
    have hμ0 : 0 < depthMass L ((L : ℝ) ^ i)⁻¹ (stopDepth L n 2 (n + depthSizeExp L 2 v 0) v) :=
      depthMass_pos hL1n hx0 _
    have hc₁ : 0 < depthMass L ((L : ℝ) ^ i)⁻¹ (stopDepth L n 2 (n + depthSizeExp L 2 v 0) v) *
        (1 - (L : ℝ)⁻¹) ^ 2 / (1 - (L : ℝ)⁻¹ +
          depthMass L ((L : ℝ) ^ i)⁻¹ (stopDepth L n 2 (n + depthSizeExp L 2 v 0) v)) ^ 2 / 8 :=
      div_pos (div_pos (mul_pos hμ0 (pow_pos hbm0 2)) (pow_pos (add_pos hbm0 hμ0) 2))
        (by norm_num)
    have hc₂ : 0 < 60 * R ^ 2 := mul_pos (by norm_num) (pow_pos hR 2)
    filter_upwards [HG e he i (hei.trans h2), HM e he i (hei.trans h3),
      eventually_cutoff_smallness_stopLevel hL1n hv0 hscale n i hp0
        (64 * (108 / cb + 6) * C * R ^ 2 * (L : ℝ) ^ 4) (12 * (ρ / cb)) hc₁ hc₂,
      eventually_ge_atTop 3] with N hgN hmN hcN hN3
    have hK : stopDepth L n 2 (n + depthSizeExp L 2 v 0) v < N + i :=
      stopDepth_lt_of_three_le hL1n hv0 hscale (Or.inl rfl) (by omega)
    obtain ⟨hk1, hk1'⟩ := stopLevel_eq hL1n hv0 hscale hT hK
    obtain ⟨j, hj⟩ : ∃ j : ℕ, j + 1 = stopLevel L n 2 (n + depthSizeExp L 2 v 0) (N + i) v :=
      ⟨stopLevel L n 2 (n + depthSizeExp L 2 v 0) (N + i) v - 1, by omega⟩
    have hks : N + i - (j + 1) = stopDepth L n 2 (n + depthSizeExp L 2 v 0) v := by
      rw [hj, hk1]
      omega
    have hstop : Real.exp (-depthLogCharge L v
        (N + i - stopLevel L n 2 (n + depthSizeExp L 2 v 0) (N + i) v)) ≤ ē₁ :=
      (Real.exp_le_exp.2 (neg_le_neg (le_depthLogCharge hL1n.le _))).trans
        (hev.trans_le (hei.trans h1))
    obtain ⟨hcut, hsm, hc1, hd⟩ := hcN j hj
    obtain ⟨θ, hθ, A, hdiv, hmean, hcurl, ϖμ, P₀, hh3, h9, h7⟩ := hgN j hj hcut
    -- `12 ρ c_b⁻¹ L^{-k_⋆} ≤ c_- / 8 ≤ c_⋆ / 8`
    have hb0 : 1 - (L : ℝ)⁻¹ ≤ blockPenaltyCoeff (L : ℝ) (j + 1) :=
      sub_le_blockPenaltyCoeff hL1 (by omega)
    have hμs0 : 0 < depthMass L ((L : ℝ) ^ i)⁻¹ (N + i - (j + 1)) := depthMass_pos hL1n hx0 _
    obtain ⟨-, -, hcmcs⟩ := mul_sq_div_add_sq_le_sub_sq_div_inv_add_inv hbm0 hb0 hμs0
    rw [← hks] at hc1
    exact HA (CF := 𝒮) (γF := 1) le_rfl one_pos (by norm_num) e i N 1 0 1 _ he (by omega) le_rfl
      zero_le_one he' hvK hstop j hj θ hθ A hdiv hmean hcurl hcut ϖμ P₀ hsm
      (hc1.trans (div_le_div_of_nonneg_right hcmcs (by norm_num))) hh3 (fun _ ↦ hmN) hd h9 h7
  -- the thresholds `N_A(e, i)`
  have key' : ∀ (e : ℝ) (i : ℕ), ∃ N₀ : ℕ, 0 < e → e * √((L : ℝ) ^ i) ≤ ē →
      ∀ N : ℕ, N₀ ≤ N → -(1200 * ρ * (108 / cb + 6) * R ^ 2 * e ^ 2) ≤ ((L : ℝ) ^ i)⁻¹ +
        (L : ℝ) ^ N * (chamberTunedPair ρ L n 2 ε α κd bE ((L : ℝ) ^ i)⁻¹ p0 N e).1 := by
    intro e i
    by_cases h : 0 < e ∧ e * √((L : ℝ) ^ i) ≤ ē
    · obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 (key e h.1 i h.2)
      exact ⟨N₀, fun _ _ N hN ↦ hN₀ N hN⟩
    · exact ⟨0, fun he hi ↦ absurd ⟨he, hi⟩ h⟩
  choose NA hNA using key'
  exact ⟨ē, 1200 * ρ * (108 / cb + 6) * R ^ 2, NA, hē, hCW,
    fun e he i hi N hN ↦ hNA e i he hi N hN⟩

/-- WEAKER than the print, said first: the frame of
`eventually_exists_chamberTunedPair_half_le_of_anchor_junction`. **The lower half of QCM1
Theorem 6.1 (a) at the native pair, a REDUCTION on the good pair of Steps 7 and 9 and on
Proposition 6.3 (d) only** (QED3_supplement.tex 4c4750b l.4879–4886, proof l.5379–5413; NOT the
source statement): the premise `hanchor` of
`eventually_exists_chamberTunedPair_half_le_of_anchor_junction` is
`eventually_exists_neg_mul_sq_le_chamberTunedPair_of_goodPair` at the premise `hgood` (the good
pair of Steps 7 and 9 with the clause `(3/4) ϖ μ̄(𝒢ᶜ) ≤ c_⋆/16`, l.5304, l.5358, l.5367).
PREMISES, named first: `hgood`, as there; `hjunction`, (J) of Proposition 6.3 (d)
(l.4957–4964), as in `eventually_exists_chamberTunedPair_half_le_of_anchor_junction`. CONCLUSION,
the constant-free form of l.4886: eventually in `n`, one `C > 0` and one `N₁(e)` with
`½ m̄ L^{-N} ≤ m̄ L^{-N} + m_{0,N}(e)` for `0 < m̄ ≤ 1`, `0 < e ≤ (m̄/(4C))^{1/2}` and
`N ≥ N₁(e)`. -/
theorem eventually_exists_chamberTunedPair_half_le_of_goodPair_junction {ρ : ℝ} (hρ : 0 < ρ)
    (hρ1 : ρ < 1) (L : ℕ) [NeZero L] (hL : Odd L)
    (hLfl : 61 * (sizeConst * count₀) * (L : ℝ) ^ (-(3 / 8 : ℝ) + 6 / 200) ≤ 1 / 16)
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) {κb : Type} [Fintype κb]
    (bE : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L)) (hbE : IsReflectionEigenbasis bE)
    [∀ a b : ℕ, LinearOrder (ActivityLeg a b (Fin 2 ⊕ Fin 2))]
    [∀ a b c : ℕ, LinearOrder (FirstLeg a b (Fin 2 ⊕ Fin 2) (Fin 3 → ZMod c))]
    [∀ c : ℕ, LinearOrder ((Fin 3 → ZMod c) × (Fin 2 ⊕ Fin 2))]
    [∀ c : ℕ, LinearOrder (ChamberSite c × (Fin 2 ⊕ Fin 2))]
    (κd : ℝ) (hκd1 : 7 * decay₀ + 7 ≤ κd) (hκd2 : κd ≤ L * (κd - 6 * decay₀ - 4) - 1)
    (ε : ℝ) (hε : 0 < ε) (hε1 : ε ≤ 1 / 200) (hεα : 1 - ε < α) (p0 : ℝ) (hp0 : 1 ≤ p0)
    (hgood : ∀ᶠ n in atTop, ∃ ē : ℝ, 0 < ē ∧
      ∀ e : ℝ, 0 < e → ∀ i : ℕ, e * √((L : ℝ) ^ i) ≤ ē → ∀ᶠ N : ℕ in atTop,
      let x : ℝ := ((L : ℝ) ^ i)⁻¹
      let v : ℝ := -Real.log (e * √((L ^ i : ℕ) : ℝ))
      let T := n + depthSizeExp L 2 v 0
      ∀ j : ℕ, j + 1 = stopLevel L n 2 T (N + i) v →
      let k := j + 1
      let Ns := L * (L ^ n * chamberFlowSide L n T (N + i) k)
      let q := Real.exp (-depthLogCharge L v (N + i))
      let es := Real.exp (-depthLogCharge L v (N + i - k))
      let μs := depthMass L x (N + i - k)
      let b := blockPenaltyCoeff (L : ℝ) k
      let d := (b⁻¹ + μs⁻¹)⁻¹
      let cs := d - d ^ 2 / b
      let bm := 1 - (L : ℝ)⁻¹
      let cm := μs * bm ^ 2 / (bm + μs) ^ 2
      let κD := (16 * (Ns : ℝ) ^ 3 * (bm⁻¹ + μs⁻¹))⁻¹
      let r₁ := μs ^ 2 / 24 * min κD (cm / 28)
      let v₀ := depthLogCharge L v (N + i)
      ∀ hcut : 2 * ⌈2 * p0 * Real.logb L v₀⌉₊ ≤ k,
      let μN := depthMass L x (N + i) +
        (chamberTunedFlowPair L n T (N + i) v ε α κd ρ bE x p0 2).1
      let w := (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ)
      let R := (lineFluctuationRowSup (Fin 3) L (L * L ^ n) bE).toReal
      let J := ⌈2 * p0 * Real.logb L v₀⌉₊
      let ℓ := L ^ (2 * J)
      let G := towerLandauGood L bE k Ns J ℓ (by omega) R
      let S := towerBox (Fin 3) L (κ := κb) k Ns
        (fun t : Fin k ↦ depthLogCharge L v (N + i - (j - (t : ℕ))) ^ p0)
      let ν := Measure.pi fun _ : TowerBasisIndex (Fin 3) L κb Ns k ↦ gaussianReal 0 1
      let ζ : (TowerBasisIndex (Fin 3) L κb Ns k → ℝ) → TowerFluct (Fin 3) L Ns k :=
        fun z a l ↦ towerFluctOfBasis (Fin 3) L bE k Ns z ⟨a, l⟩
      ∃ θ : Fin 3 → ℝ, (∀ a, |θ a - Real.pi| ≤ r₁) ∧
      ∃ A : LatticeLink (Fin 3 → ZMod Ns) (Fin 3) → ℝ,
        LatticeGauge.Abelian.divergence (Pi.single · 1) A = 0 ∧ (∀ μ, ∑ z, A ⟨z, μ⟩ = 0) ∧
        (∀ Q, |LatticeGauge.Abelian.curl (Pi.single · 1) A Q| ≤ r₁) ∧
      ∃ ϖμ P₀ : ℝ,
        let tw := fun a : Fin 3 ↦ θ a / (es * (Ns : ℝ))
        let B := fun z ↦ towerBlockedOperator L chamberGamma w ρ k Ns q
          (fun _ : Set.powersetCard (Fin 3) 1 ↦ Real.pi / q) μN
          (towerCurlScale L (Fin 3) k • A + fun l : LatticeLink (Fin 3 → ZMod Ns) (Fin 3) ↦
            (towerCurlScale L (Fin 3) k • tw) l.dir) (ζ z)
        3 / 4 * ϖμ ≤ cs / 16 ∧
          (∫ z in S \ G, ‖(B z).det‖ ∂ν) / (∫ z in S, ‖(B z).det‖ ∂ν) ≤
            es ^ (5 / 4 - 12 * ε) + 3 * P₀ ∧ P₀ ≤ ϖμ)
    (hjunction : ∀ᶠ n in atTop, ∃ (ē : ℝ) (NJ : ℝ → ℕ → ℕ), 0 < ē ∧
      ∀ e : ℝ, 0 < e → ∀ i : ℕ, e * Real.sqrt ((L : ℝ) ^ (i + 1)) ≤ ē → ∀ N : ℕ, NJ e i ≤ N →
      let v : ℝ := -Real.log (e * Real.sqrt ((L : ℝ) ^ i))
      let s : ℕ := stopDepth L n 2 (n + depthSizeExp L 2 v 0) v
      let es : ℝ := Real.exp (-depthLogCharge L v s)
      let φ : ℝ → ℝ := fun x ↦
        x + (L : ℝ) ^ N * (chamberTunedPair ρ L n 2 ε α κd bE x p0 N e).1
      ∀ x, ((L : ℝ) ^ (i + 1))⁻¹ < x → x ≤ ((L : ℝ) ^ i)⁻¹ →
        x - ((L : ℝ) ^ (i + 1))⁻¹ ≤ es ^ (3 / 4 - 8 * ε) * (L : ℝ) ^ s / (L : ℝ) ^ i / 2 →
        -(es ^ (3 / 4 - 8 * ε) * (L : ℝ) ^ s / (L : ℝ) ^ i / 6) ≤
          φ x - φ ((L : ℝ) ^ (i + 1))⁻¹) :
    ∀ᶠ n in atTop, ∃ (C : ℝ) (N₁ : ℝ → ℕ), 0 < C ∧
      ∀ mbar : ℝ, 0 < mbar → mbar ≤ 1 → ∀ e : ℝ, 0 < e → e ≤ √(mbar / (4 * C)) →
      ∀ N, N₁ e ≤ N →
        mbar * (L : ℝ) ^ (-(N : ℤ)) / 2 ≤
          mbar * (L : ℝ) ^ (-(N : ℤ)) + (chamberTunedPair ρ L n 2 ε α κd bE mbar p0 N e).1 :=
  eventually_exists_chamberTunedPair_half_le_of_anchor_junction hρ hρ1 L hL hLfl hα0 hα1 bE hbE κd
    hκd1 hκd2 ε hε hε1 hεα p0 hp0
    (eventually_exists_neg_mul_sq_le_chamberTunedPair_of_goodPair hρ hρ1 L hL hLfl hα0 hα1 bE hbE
      κd hκd1 hκd2 ε hε hε1 hεα p0 hp0 hgood) hjunction

end AbelianGauge

/-! ### Witnesses -/

/-- WITNESS (the hypotheses of `AbelianGauge.mul_sq_div_add_sq_le_sub_sq_div_inv_add_inv` at
non-constant data): at `b' = 1/2`, `b = 1`, `μ = 1`, `c_- = 1/9 ≤ c_⋆ = 1/4`. -/
example : (1 : ℝ) * (1 / 2) ^ 2 / (1 / 2 + 1) ^ 2 ≤ ((1 : ℝ)⁻¹ + (1 : ℝ)⁻¹)⁻¹ -
    ((1 : ℝ)⁻¹ + (1 : ℝ)⁻¹)⁻¹ ^ 2 / 1 :=
  (AbelianGauge.mul_sq_div_add_sq_le_sub_sq_div_inv_add_inv (by norm_num) (by norm_num)
    one_pos).2.2

namespace AbelianGauge

open Extraction Polymer CubicalCell Parametrix ChamberDirac Localization SimpleGraph Matrix
  ExteriorAlgebra.WeightedEven

/-- WITNESS (the Step 8 premises of
`exists_constants_forall_chamberTunedFlowPair_stop_half_le_modeReading` met together at a
NONZERO coclosed field, inside its stop frame; ruling 411): at every frame datum (general odd
`L`, eigenbasis `bE`, `κ_d`, `ε`, `p₀`, large `m`, and after the ceiling `ē` every `T`, `K`,
`v_K`, `m̄`, `ē₀`, `C_Σ`, `γ_Σ`, `e'` with the frame's hypotheses and the stop level `k = j + 1`),
with `𝒮` enlarged to dominate the kernel constant of `exists_mul_abs_lineLandauMinimizer_le`,
there are `r_1 = min(1, μ_⋆² c_⋆/672) > 0` (the choice `24 r_1 ≤ μ_⋆² c_⋆/28`), a NONZERO
coclosed field `A` of mean zero with `|dA|_∞ ≤ r_1` (the shear field
`A(z, 0) = r_1/4 ([z_1 = 0] - [z_1 = -1])`, zero in the other directions), the terminal constant
`C_0 = terminalCalibConst C_P γ_P C^F γ^F` of the frame's ceiling set, `b_- = 1 - L⁻¹` and the
stop mass `μ_⋆`, at which the kernel bound `L^k |H_k B| ≤ C_0 |B|_∞` (from `C_0 ≥ C^F`) and the
first terminal smallness clause `8 C_0² ℓ_⋆⁶ (b_-⁻¹ + μ_⋆⁻¹) ≤ e_⋆^{-ε/2}` (the ceiling set at
the stop, `stopConditions_of_mem_terminalCeilingSet`, with `ℓ_⋆ = L^{T+s_⋆}`) hold, and the
statement applies: its conclusion holds for every `θ` within `r_1` of `π` and every unit spinor
on the first block. -/
example {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ < 1) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1)
    [∀ a b : ℕ, LinearOrder (ActivityLeg a b (Fin 2 ⊕ Fin 2))]
    [∀ a b c : ℕ, LinearOrder (FirstLeg a b (Fin 2 ⊕ Fin 2) (Fin 3 → ZMod c))]
    [∀ c : ℕ, LinearOrder ((Fin 3 → ZMod c) × (Fin 2 ⊕ Fin 2))]
    [∀ c : ℕ, LinearOrder (ChamberSite c × (Fin 2 ⊕ Fin 2))] :
    ∃ CP γP : ℝ, 0 ≤ CP ∧ 0 < γP ∧ ∃ 𝒮 : ℝ, 1 ≤ 𝒮 ∧
    ∀ (L : ℕ) [NeZero L], Odd L →
    ∀ {κb : Type} [Fintype κb] (bE : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L)),
    IsReflectionEigenbasis bE →
    61 * (sizeConst * count₀) * (L : ℝ) ^ (-(3 / 8 : ℝ) + 6 / 200) ≤ 1 / 16 →
    ∀ κd : ℝ, 7 * decay₀ + 7 ≤ κd → κd ≤ L * (κd - 6 * decay₀ - 4) - 1 →
    ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 200 → 1 - ε < α →
    ∀ p0 : ℝ, ∀ᶠ m in atTop,
    ∃ ē : ℝ, 0 < ē ∧
      ∀ {CF γF : ℝ}, 𝒮 ≤ CF → 0 < γF → γF ≤ 24 →
      ∀ (T K : ℕ) (vK mbar eBar0 CSigma gammaSigma e' : ℝ), 0 ≤ CSigma → 0 ≤ gammaSigma →
      e' ∈ terminalCeilingSet eBar0 ε L ((L : ℝ) ^ m) (terminalCalibConst CP γP CF γF)
        orderedKZero CSigma gammaSigma →
      Real.exp (-vK) ≤ e' → depthSizeIndex L m 2 T vK 0 ≤ 0 →
      stopDepth L m 2 T vK < K → 1 ≤ p0 → 0 < mbar →
      Real.exp (-depthLogCharge L vK (K - stopLevel L m 2 T K vK)) ≤ ē →
      ∀ j : ℕ, j + 1 = stopLevel L m 2 T K vK →
        let k := j + 1
        let N := L * (L ^ m * chamberFlowSide L m T K k)
        let e := Real.exp (-depthLogCharge L vK (K - k))
        let b := blockPenaltyCoeff (L : ℝ) k
        let d := (b⁻¹ + (depthMass L mbar (K - k))⁻¹)⁻¹
        let cs := d - d ^ 2 / b
        ∃ r₁ : ℝ, 0 < r₁ ∧ r₁ ≤ 1 ∧ 24 * r₁ ≤ depthMass L mbar (K - k) ^ 2 * (cs / 28) ∧
        ∃ A : LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ, A ≠ 0 ∧
          LatticeGauge.Abelian.divergence (Pi.single · 1) A = 0 ∧ (∀ μ, ∑ z, A ⟨z, μ⟩ = 0) ∧
          (∀ Q, |LatticeGauge.Abelian.curl (Pi.single · 1) A Q| ≤ r₁) ∧
        ∃ C₀' bm μs : ℝ, 0 < bm ∧ bm ≤ 1 ∧ 0 ≤ μs ∧
          (∀ (B' : LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ) (β : ℝ), (∀ c, |B' c| ≤ β) →
            ∀ l, (L : ℝ) ^ k * |lineLandauMinimizer L N k B' l| ≤ C₀' * β) ∧
          8 * C₀' ^ 2 * (N : ℝ) ^ 6 * (bm⁻¹ + μs⁻¹) ≤ e ^ (-ε / 2) ∧
        ∀ θ : Fin 3 → ℝ, (∀ i, |θ i - Real.pi| ≤ r₁) →
        ∀ u : Fin 2 ⊕ Fin 2 → ℂ, (∀ i, u (Sum.inr i) = 0) → ∑ σ, ‖u σ‖ ^ 2 = 1 →
          let q := Real.exp (-depthLogCharge L vK K)
          let tw := fun i : Fin 3 ↦ θ i / (e * (N : ℝ))
          let A' := A + fun l : LatticeLink (Fin 3 → ZMod N) (Fin 3) ↦ tw l.dir
          let μ := depthMass L mbar K
          let incoming := chamberTunedFlowPair L m T K vK ε α κd ρ bE mbar p0 2
          let χ := fun _ : Set.powersetCard (Fin 3) 1 ↦ Real.pi / q
          let ζ := fun (z : TowerBasisIndex (Fin 3) L κb N k → ℝ) i l ↦
            towerFluctOfBasis (Fin 3) L bE k N z ⟨i, l⟩
          let Ac := towerCurlScale L (Fin 3) k • A'
          let B := fun z ↦ (towerBlockedOperator L chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ k N q
            χ (μ + incoming.1) Ac (ζ z)).det
          let D := fun z ↦ towerCoarseOperator L chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ k N q χ
            (μ + incoming.1) Ac (ζ z)
          let s := towerBox (Fin 3) L (κ := κb) k N
            (fun i : Fin k ↦ depthLogCharge L vK (K - (j - (i : ℕ))) ^ p0)
          let ν := Measure.pi fun _ : TowerBasisIndex (Fin 3) L κb N k ↦ gaussianReal 0 1
          let I := ∫ z in s, ‖B z‖ ∂ν
          let v := (N : ℝ) ^ (-(3 / 2 : ℝ)) • towerConstantMode N (fun _ ↦ Real.pi) u
          cs / 2 ≤ (∫ z in s, ‖B z‖ * ((star v ⬝ᵥ (D z *ᵥ v)).re -
              b⁻¹ * ∑ i, ‖(D z *ᵥ v) i‖ ^ 2) ∂ν) / I ∧
            (∫ z in s, ‖B z‖ * ∑ i, ‖(D z *ᵥ v) i‖ ^ 2 ∂ν) / I ≤ 2 := by
  -- a nonzero coclosed field of mean zero with `|dA|_∞ ≤ t` on `(ℤ/N)³`, `N ≥ 2`
  have hshear : ∀ (N : ℕ) [NeZero N], 1 < N → ∀ t : ℝ, 0 < t →
      ∃ A : LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ, A ≠ 0 ∧
        LatticeGauge.Abelian.divergence (Pi.single · 1) A = 0 ∧ (∀ μ, ∑ z, A ⟨z, μ⟩ = 0) ∧
        ∀ Q, |LatticeGauge.Abelian.curl (Pi.single · 1) A Q| ≤ t :=
    fun N _ hN _ ht ↦ exists_ne_zero_divergence_eq_zero_abs_curl_le N hN ht
  obtain ⟨CP, γP, hCP, hγP, 𝒮, h𝒮, H⟩ :=
    exists_constants_forall_chamberTunedFlowPair_stop_half_le_modeReading hρ hρ1 hα0 hα1
  obtain ⟨Cu, -, hCu⟩ := exists_mul_abs_lineLandauMinimizer_le (Fin 3)
  refine ⟨CP, γP, hCP, hγP, max 𝒮 Cu, le_max_of_le_left h𝒮, fun L _ hL κb _ bE hbE hLfl ↦ ?_⟩
  intro κd hκd1 hκd2 ε hε hεbar hα p0
  filter_upwards [H L hL bE hbE hLfl κd hκd1 hκd2 ε hε hεbar hα p0] with m hm
  refine hm.elim fun ē hē ↦ ⟨ē, hē.1, ?_⟩
  intro CF γF hCF hγF hγF24 T K vK mbar eBar0 CSigma gammaSigma e' hCS hgS he' hvK hT hK hp0
    hmbar hstop j hj k N e b d cs
  have hCF𝒮 : 𝒮 ≤ CF := (le_max_left _ _).trans hCF
  have hCFu : Cu ≤ CF := (le_max_right _ _).trans hCF
  -- the stop: `k = K - s_⋆` and `N = L^{T + s_⋆}`
  obtain ⟨hL1, h8K, -, hscale⟩ := scale_of_mem_terminalCeilingSet he' hvK
  have hvK0 : 0 < vK := by linarith only [h8K]
  obtain ⟨hk1, -⟩ := stopLevel_eq hL1 hvK0 hscale hT hK
  have hks : K - (j + 1) = stopDepth L m 2 T vK := by
    rw [hj, hk1]
    omega
  have hTs := stopSide_eq hL1 hvK0 hscale hT
  have hi1 : 1 ≤ depthSizeExp L 2 vK (stopDepth L m 2 T vK) := by
    by_contra h0
    have h1 := (depthSizeExp_le_iff (r := 2) (vK := vK) hL1 (s := stopDepth L m 2 T vK)
      (i := 0)).1 (by omega)
    have hv8 : 8 ≤ depthLogCharge L vK (stopDepth L m 2 T vK) :=
      h8K.trans (le_depthLogCharge hL1.le _)
    have h64 : (8 : ℝ) ^ 2 ≤ depthLogCharge L vK (stopDepth L m 2 T vK) ^ 2 :=
      pow_le_pow_left₀ (by norm_num) hv8 2
    rw [pow_zero] at h1
    linarith only [h1, h64]
  have hNeq : N = L ^ (T + stopDepth L m 2 T vK) := by
    change L * (L ^ m * L ^ (T + (K - (j + 1)) - m - 1)) = _
    rw [← pow_add, ← pow_succ']
    congr 1
    omega
  have hN2 : 1 < N := by
    have h1 : 1 ≤ L ^ m * chamberFlowSide L m T K (j + 1) := Nat.one_le_iff_ne_zero.2
      (mul_ne_zero (pow_ne_zero _ (NeZero.ne L)) (NeZero.ne (chamberFlowSide L m T K (j + 1))))
    change 1 < L * (L ^ m * chamberFlowSide L m T K (j + 1))
    calc 1 < L := hL1
      _ = L * 1 := (mul_one L).symm
      _ ≤ L * (L ^ m * chamberFlowSide L m T K (j + 1)) := Nat.mul_le_mul_left L h1
  -- the kernel bound and the terminal smallness at `C₀ = terminalCalibConst`
  have hC0 : 1 ≤ terminalCalibConst CP γP CF γF :=
    one_le_terminalCalibConst CP γP (zero_le_one.trans (h𝒮.trans hCF𝒮)) hγF
  have hCFT : CF ≤ terminalCalibConst CP γP CF γF := (le_max_right _ _).trans (le_max_left _ _)
  have hcK : 0 ≤ orderedKZero := by
    unfold orderedKZero
    positivity
  have hks' : K - k = stopDepth L m 2 T vK := hks
  have hsm := (stopConditions_of_mem_terminalCeilingSet he' hvK hT hmbar (zero_le_one.trans hC0)
    hcK hCS hgS (p₀ := 9) (N := N) (v := depthLogCharge L vK (K - k)) (e := e)
    (p := depthLogCharge L vK (K - k) ^ 19) (μ := depthMass L mbar (K - k))
    (congrArg _ hks') rfl rfl rfl hNeq (congrArg _ hks')).1
  have hker : ∀ (B' : LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ) (β : ℝ), (∀ c, |B' c| ≤ β) →
      ∀ l, (L : ℝ) ^ k * |lineLandauMinimizer L N k B' l| ≤
        terminalCalibConst CP γP CF γF * β := fun B' β hB l ↦
    (hCu L k N B' β hB l).trans (mul_le_mul_of_nonneg_right (hCFu.trans hCFT)
      ((abs_nonneg _).trans (hB ⟨0, 0⟩)))
  -- the choice `r₁ = min(1, μ_⋆² c_⋆/672)`, positive since `c_⋆ ≥ d_⋆/3 > 0`
  have hL1r : (1 : ℝ) < L := by exact_mod_cast hL1
  have hk1' : 1 ≤ k := Nat.succ_le_succ (Nat.zero_le j)
  have hb0 : 1 - (L : ℝ)⁻¹ ≤ b := sub_le_blockPenaltyCoeff hL1r hk1'
  have hL2 : (2 : ℝ) ≤ L := by exact_mod_cast hL1
  have hLi : (L : ℝ)⁻¹ ≤ 2⁻¹ := inv_anti₀ two_pos hL2
  have hbpos : 0 < b := by linarith only [hb0, hLi]
  have hμ0 : 0 < depthMass L mbar (K - k) := depthMass_pos hL1 hmbar _
  have hμb : depthMass L mbar (K - k) ≤ 2 * b := by
    linarith only [depthMass_le_one hL1 hmbar (K - k), hb0, hLi]
  obtain ⟨-, -, hcs⟩ := div_three_le_sub_sq_div_inv_add_inv hbpos hμ0 hμb
  have hd : 0 < d := inv_pos.2 (add_pos (inv_pos.2 hbpos) (inv_pos.2 hμ0))
  have hcs0 : 0 < cs := lt_of_lt_of_le (div_pos hd three_pos) hcs
  have hX : 0 < depthMass L mbar (K - k) ^ 2 * (cs / 28) / 24 :=
    div_pos (mul_pos (pow_pos hμ0 2) (div_pos hcs0 (by norm_num))) (by norm_num)
  obtain ⟨r₁, hr₁⟩ : ∃ r₁ : ℝ, r₁ = min 1 (depthMass L mbar (K - k) ^ 2 * (cs / 28) / 24) :=
    ⟨_, rfl⟩
  have hr0 : 0 < r₁ := by
    rw [hr₁]
    exact lt_min one_pos hX
  have hr1 : r₁ ≤ 1 := by
    rw [hr₁]
    exact min_le_left _ _
  have hrc : 24 * r₁ ≤ depthMass L mbar (K - k) ^ 2 * (cs / 28) := by
    have h := min_le_right 1 (depthMass L mbar (K - k) ^ 2 * (cs / 28) / 24)
    rw [← hr₁] at h
    linarith only [h]
  have hbm : 0 < 1 - (L : ℝ)⁻¹ := sub_pos.2 (inv_lt_one_of_one_lt₀ hL1r)
  have hbm1 : 1 - (L : ℝ)⁻¹ ≤ 1 := sub_le_self _ (inv_nonneg.2 (Nat.cast_nonneg _))
  obtain ⟨A, hA0, hdiv, hmean, hcurl⟩ := hshear N hN2 r₁ hr0
  refine ⟨r₁, hr0, hr1, hrc, A, hA0, hdiv, hmean, hcurl, terminalCalibConst CP γP CF γF,
    1 - (L : ℝ)⁻¹, depthMass L mbar (K - k), hbm, hbm1, hμ0.le, hker, hsm,
    fun θ hθ u hu0 hu ↦ ?_⟩
  exact hē.2 hCF𝒮 hγF hγF24 T K vK mbar eBar0 CSigma gammaSigma e' hCS hgS he' hvK hT hK hp0
    hmbar hstop j hj r₁ hr0.le hr1 θ hθ A hdiv hmean hcurl u hu0 hu
    (terminalCalibConst CP γP CF γF) (1 - (L : ℝ)⁻¹) (depthMass L mbar (K - k)) hbm hbm1 hμ0.le
    hker hsm hrc

end AbelianGauge

/-- WITNESS (the hypotheses of `AbelianGauge.eventually_cutoff_smallness_depthLogCharge` at
non-constant data): `L = 3`, `v = 1`, `i = 2`, `s = 1`, `p_0 = 2`, `a = 5`, `c₁ = 1/2`,
`c₂ = 1/3`. -/
example := AbelianGauge.eventually_cutoff_smallness_depthLogCharge (L := 3) (by norm_num) 1 2 1
  (p0 := 2) (by norm_num) 5 (c₁ := 1 / 2) (c₂ := 1 / 3) (by norm_num) (by norm_num)

/-- WITNESS (the hypotheses of `AbelianGauge.eventually_cutoff_smallness_stopLevel` at
non-constant data): `L = 3`, `v = 40` (above the scale threshold, `(1 + 3 log 3/80)² < 3`),
`n = 2`, `i = 1`, `p_0 = 2`, `a = 5`, `b' = 7`, `c₁ = 1/2`, `c₂ = 1/3`. -/
example := AbelianGauge.eventually_cutoff_smallness_stopLevel (L := 3) (by norm_num)
  (v := 40) (by norm_num) (fun x hx ↦ by
    have hx0 : (0 : ℝ) < x := by linarith
    have hl : Real.log 3 < 2 := by
      have := Real.log_lt_sub_one_of_pos (by norm_num : (0 : ℝ) < 3) (by norm_num)
      linarith
    have hl0 : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
    have hq : 3 * Real.log 3 / (2 * x) ≤ 1 / 2 := by
      rw [div_le_iff₀ (by linarith : (0 : ℝ) < 2 * x)]
      linarith
    have hq0 : 0 ≤ 3 * Real.log 3 / (2 * x) := div_nonneg (by linarith) (by linarith)
    have h2 : (1 + 3 * Real.log 3 / (2 * x)) ^ 2 ≤ (1 + 1 / 2) ^ 2 :=
      pow_le_pow_left₀ (by linarith) (by linarith) 2
    have h3 : ((3 : ℕ) : ℝ) = 3 := by norm_num
    rw [h3]
    linarith) 2 1 (p0 := 2) (by norm_num) 5 7 (c₁ := 1 / 2) (c₂ := 1 / 3) (by norm_num)
  (by norm_num)

/-! ### Axiom guards -/

/-- info:
'AbelianGauge.mul_sq_div_add_sq_le_sub_sq_div_inv_add_inv'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.mul_sq_div_add_sq_le_sub_sq_div_inv_add_inv

/-- info:
'AbelianGauge.exists_constants_forall_neg_mul_sq_le_chamberTunedPair_of_towerLandauGood'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.exists_constants_forall_neg_mul_sq_le_chamberTunedPair_of_towerLandauGood

/-- info:
'AbelianGauge.eventually_cutoff_smallness_depthLogCharge'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.eventually_cutoff_smallness_depthLogCharge

/-- info:
'AbelianGauge.eventually_cutoff_smallness_stopLevel'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.eventually_cutoff_smallness_stopLevel

/-- info:
'AbelianGauge.eventually_exists_neg_mul_sq_le_chamberTunedPair_of_goodPair'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.eventually_exists_neg_mul_sq_le_chamberTunedPair_of_goodPair

/-- info:
'AbelianGauge.eventually_exists_chamberTunedPair_half_le_of_goodPair_junction'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.eventually_exists_chamberTunedPair_half_le_of_goodPair_junction
