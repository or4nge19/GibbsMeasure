/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.StoppingScale
public import GibbsMeasure.Model.AbelianGauge.ProbeSource
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Algebra.Order.Floor.Semiring

/-!
# The charge condition and the placements of the leaf at the reference side

The owed leaf of lgt (`Challenge/AbelianGauge/ChamberLimitInputs.lean`,
`exists_commonPair_referenceWick_le`) carries, at the odd spacing `ℓ` with `L ℓ = R^* = h L^{T^*}`
(QED3.tex 31a47c5 eq:transfer-scale-choice l.19771–19776: `e_K = e √h`, `v_K = -log e_K`,
`r_K = min{L^i : L^i ≥ v_K^r}`, `R^* = h M r_K / L`, here `M = L^m`, `r = 2`), the charge
condition eq:transfer-W3 `6 N_* e² R^* log(1/e) ≤ π²` (`N_* = 8L³`) and the placements of the
probe in the half cells. This file proves both closed conditions from a ceiling on the charge.

* `exists_chargeCeiling_referenceSide_le_pi_sq`: for every `L ≥ 2` and block exponent `m` there is
  a ceiling `ē > 0` on `e √h` such that `e √h ≤ ē`, `e √h log h ≤ 1` (the second consequence of
  the physical ceiling, `physicalChargeCeiling_spec`) and `h ≥ 1` give the charge condition at
  the side `L^{T_r} h`, `T_r + 1 = m + depthSizeExp L 2 v_K 0`: the print's computation
  l.19790–19795 (`e² R^* log(1/e) < M v_K^r e^{-2v_K}(v_K + ½ log h)`);
* `le_natCast_of_mul_eq_pow_depthSizeExp`: `v_K ≤ ℓ` (the print's `ℓ_c → ∞`, l.19786);
* `placement_ceil_mul_pow_add_three`: the placement `x_i = ⌈r⌉ L^N + 3` of a probe supported in
  the ball of radius `r` about `0` satisfies the leaf's half-cell clauses once `ℓ ≥ 4r + 14`;
* `natCast_mul_mul_pow_mul_zpow_neg`: `n η = L ℓ` at `n = L ℓ L^N`, `η = L^{-N}`;
* `exists_forall_le_of_forall_ge_le_nat`: a sequence bounded from an index on is bounded.

## References

* QED3.tex (31a47c5): l.19766–19800, l.19808–19822.
-/

@[expose] public section

open Filter Topology
open scoped Real

namespace AbelianGauge

/-- **A sequence bounded from an index on is bounded**: below the index the finite sum of the
absolute values bounds it. -/
theorem exists_forall_le_of_forall_ge_le_nat {f : ℕ → ℝ} {N₀ : ℕ} {B₀ : ℝ}
    (h : ∀ N, N₀ ≤ N → f N ≤ B₀) : ∃ B, ∀ N, f N ≤ B := by
  refine ⟨∑ N ∈ Finset.range N₀, |f N| + |B₀|, fun N ↦ ?_⟩
  have hs : 0 ≤ ∑ N ∈ Finset.range N₀, |f N| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  rcases lt_or_ge N N₀ with hN | hN
  · have h1 : |f N| ≤ ∑ N ∈ Finset.range N₀, |f N| :=
      Finset.single_le_sum (f := fun N ↦ |f N|) (fun _ _ ↦ abs_nonneg _)
        (Finset.mem_range.2 hN)
    linarith [le_abs_self (f N), abs_nonneg B₀]
  · linarith [h N hN, le_abs_self B₀]

/-- **The spacing is at least `r_K`**: from `L ℓ = L^{T_r + H}` and `T_r + 1 = m + i_0`, `m ≥ 2`,
`i_0 = depthSizeExp L 2 v_K 0`, the spacing `ℓ = L^{T_r + H - 1}` is at least `L^{i_0}`. -/
theorem pow_depthSizeExp_le_of_mul_eq_pow {L m Tr H ℓ : ℕ} (hL : 0 < L) (hm : 2 ≤ m)
    {vK : ℝ} (hTr : Tr + 1 = m + depthSizeExp L 2 vK 0) (hℓ : L * ℓ = L ^ (Tr + H)) :
    L ^ depthSizeExp L 2 vK 0 ≤ ℓ := by
  have h1 : Tr + H = Tr + H - 1 + 1 := by omega
  rw [h1, pow_succ'] at hℓ
  rw [Nat.eq_of_mul_eq_mul_left hL hℓ]
  exact Nat.pow_le_pow_right hL (by omega)

/-- **The spacing dominates the logarithmic charge** (QED3.tex 31a47c5 l.19786, `ℓ_c → ∞` as
`e → 0`): under the relations of `pow_depthSizeExp_le_of_mul_eq_pow`, `v_K ≤ ℓ` for
`v_K ≥ 1`. -/
theorem le_natCast_of_mul_eq_pow_depthSizeExp {L m Tr H ℓ : ℕ} (hL : 1 < L) (hm : 2 ≤ m)
    {vK : ℝ} (hv : 1 ≤ vK) (hTr : Tr + 1 = m + depthSizeExp L 2 vK 0)
    (hℓ : L * ℓ = L ^ (Tr + H)) : vK ≤ ℓ := by
  have h1 := pow_depthSizeExp_le_of_mul_eq_pow (by omega) hm hTr hℓ
  have h2 : ⌈vK ^ 2⌉₊ ≤ L ^ depthSizeExp L 2 vK 0 := by
    rw [depthSizeExp, depthLogCharge_zero]
    exact Nat.le_pow_clog hL _
  have h3 : vK ≤ vK ^ 2 := by nlinarith
  calc vK ≤ vK ^ 2 := h3
    _ ≤ ⌈vK ^ 2⌉₊ := Nat.le_ceil _
    _ ≤ ℓ := by exact_mod_cast h2.trans h1

/-- **eq:transfer-W3 at the reference side below one charge ceiling** (QED3.tex 31a47c5
l.19778–19797: "These conditions hold on a sufficiently small charge interval", and
`e² R^* log(1/e) < M v_K^r exp(-2v_K)(v_K + ½ log h) ≤ M v_K^r exp(-v_K)(v_K exp(-v_K) + ½)`
by `e_K log h ≤ 1`): for `L ≥ 2` and every block exponent `m` there is `ē > 0` such that for
every charge `e > 0` and scale `h ≥ 1` with `e √h ≤ ē` and `e √h log h ≤ 1`, at
`v_K = -log(e √h)` and `T_r + 1 = m + depthSizeExp L 2 v_K 0`:
`6 (8 L³) (e² (L^{T_r} h)) log(1/e) ≤ π²`. The ceiling depends on `L` and `m` only; the
dependence on `h` is absorbed by `e √h log h ≤ 1`, which `e ≤ e_G` gives. -/
theorem exists_chargeCeiling_referenceSide_le_pi_sq {L : ℕ} (hL : 2 ≤ L) (m : ℕ) :
    ∃ ē : ℝ, 0 < ē ∧ ∀ (e h : ℝ), 0 < e → 1 ≤ h → e * √h ≤ ē → e * √h * Real.log h ≤ 1 →
      ∀ (vK : ℝ) (Tr : ℕ), vK = -Real.log (e * √h) → Tr + 1 = m + depthSizeExp L 2 vK 0 →
      6 * (8 * (L : ℝ) ^ 3) * (e ^ 2 * ((L : ℝ) ^ Tr * h)) * Real.log (1 / e) ≤ π ^ 2 := by
  have hL0 : (0 : ℝ) < L := Nat.cast_pos.2 (by omega)
  have hA : (0 : ℝ) < 192 * (L : ℝ) ^ (m + 3) := by positivity
  obtain ⟨V, hV⟩ := Filter.eventually_atTop.1
    ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 3).eventually (Iic_mem_nhds (inv_pos.2 hA)))
  refine ⟨Real.exp (-max V 2), Real.exp_pos _, ?_⟩
  intro e h he hh hce hlog vK Tr hvK hTr
  have hs : 0 < √h := Real.sqrt_pos.2 (by linarith)
  have hx : 0 < e * √h := mul_pos he hs
  have hv : max V 2 ≤ vK := by
    have h1 := Real.log_le_log hx hce
    rw [Real.log_exp] at h1
    linarith
  have hv2 : (2 : ℝ) ≤ vK := (le_max_right _ _).trans hv
  have hexp : Real.exp (-vK) = e * √h := by rw [hvK, neg_neg, Real.exp_log hx]
  have hx1 : e * √h ≤ 1 := by
    rw [← hexp]
    exact Real.exp_le_one_iff.2 (by linarith)
  have hc : depthSizeExp L 2 vK 0 = Nat.clog L ⌈vK ^ 2⌉₊ := by
    rw [depthSizeExp, depthLogCharge_zero]
  have hc1 : 1 < ⌈vK ^ 2⌉₊ :=
    Nat.lt_ceil.2 (by exact_mod_cast (show (1 : ℝ) < vK ^ 2 by nlinarith))
  have hpos := Nat.clog_pos (by omega : 1 < L) hc1
  have hlt := Nat.pow_pred_clog_lt_self L hc1
  rw [Nat.pred_eq_sub_one] at hlt
  have hTr' : Tr = m + (Nat.clog L ⌈vK ^ 2⌉₊ - 1) := by
    rw [hc] at hTr
    omega
  have hnat : L ^ Tr ≤ L ^ m * ⌈vK ^ 2⌉₊ := by
    rw [hTr', pow_add]
    exact Nat.mul_le_mul le_rfl hlt.le
  have hLTr : (L : ℝ) ^ Tr ≤ (L : ℝ) ^ m * (vK ^ 2 + 1) := by
    have hcast : ((L ^ Tr : ℕ) : ℝ) ≤ ((L ^ m * ⌈vK ^ 2⌉₊ : ℕ) : ℝ) := by exact_mod_cast hnat
    push_cast at hcast
    exact hcast.trans (mul_le_mul_of_nonneg_left (Nat.ceil_lt_add_one (by positivity)).le
      (by positivity))
  have hlog1 : Real.log (1 / e) = vK + Real.log h / 2 := by
    rw [hvK, Real.log_mul he.ne' hs.ne', Real.log_sqrt (by linarith), one_div, Real.log_inv]
    ring
  have hx2 : e ^ 2 * h = (e * √h) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by linarith)]
  have key1 : (e * √h) ^ 2 * (vK + Real.log h / 2) ≤ e * √h * (vK + 1 / 2) := by
    have h1 : (e * √h) ^ 2 * vK ≤ e * √h * vK := by
      have h0 : (e * √h) ^ 2 ≤ e * √h := by
        nlinarith [mul_le_mul_of_nonneg_left hx1 hx.le]
      exact mul_le_mul_of_nonneg_right h0 (by linarith)
    have h2 : (e * √h) ^ 2 * (Real.log h / 2) ≤ e * √h * (1 / 2) := by
      have h3 : e * √h * (e * √h * Real.log h) ≤ e * √h * 1 :=
        mul_le_mul_of_nonneg_left hlog hx.le
      nlinarith [h3]
    nlinarith [h1, h2]
  have key2 : (vK ^ 2 + 1) * (vK + 1 / 2) ≤ 4 * vK ^ 3 := by
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ vK - 2) (sq_nonneg vK),
      mul_nonneg (by linarith : (0 : ℝ) ≤ vK - 2) (by linarith : (0 : ℝ) ≤ vK)]
  have hV' : vK ^ 3 * Real.exp (-vK) ≤ (192 * (L : ℝ) ^ (m + 3))⁻¹ :=
    hV vK ((le_max_left _ _).trans hv)
  have hpi : (1 : ℝ) ≤ π ^ 2 := by nlinarith [Real.two_le_pi]
  have hX : 0 ≤ e * √h * (vK + 1 / 2) := mul_nonneg hx.le (by linarith)
  calc 6 * (8 * (L : ℝ) ^ 3) * (e ^ 2 * ((L : ℝ) ^ Tr * h)) * Real.log (1 / e)
      = 48 * (L : ℝ) ^ 3 * (L : ℝ) ^ Tr * ((e * √h) ^ 2 * (vK + Real.log h / 2)) := by
        rw [hlog1, ← hx2]
        ring
    _ ≤ 48 * (L : ℝ) ^ 3 * (L : ℝ) ^ Tr * (e * √h * (vK + 1 / 2)) :=
        mul_le_mul_of_nonneg_left key1 (by positivity)
    _ ≤ 48 * (L : ℝ) ^ 3 * ((L : ℝ) ^ m * (vK ^ 2 + 1)) * (e * √h * (vK + 1 / 2)) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hLTr (by positivity)) hX
    _ = 48 * (L : ℝ) ^ 3 * (L : ℝ) ^ m * (e * √h) * ((vK ^ 2 + 1) * (vK + 1 / 2)) := by ring
    _ ≤ 48 * (L : ℝ) ^ 3 * (L : ℝ) ^ m * (e * √h) * (4 * vK ^ 3) :=
        mul_le_mul_of_nonneg_left key2 (mul_nonneg (by positivity) hx.le)
    _ = 192 * (L : ℝ) ^ (m + 3) * (vK ^ 3 * Real.exp (-vK)) := by
        rw [hexp, pow_add]
        ring
    _ ≤ 192 * (L : ℝ) ^ (m + 3) * (192 * (L : ℝ) ^ (m + 3))⁻¹ :=
        mul_le_mul_of_nonneg_left hV' hA.le
    _ = 1 := mul_inv_cancel₀ hA.ne'
    _ ≤ π ^ 2 := hpi

/-- **`n η = L ℓ` on the reference torus**: `(L ℓ L^N) L^{-N} = L ℓ`. -/
theorem natCast_mul_mul_pow_mul_zpow_neg {L ℓ : ℕ} [NeZero L] (N : ℕ) :
    ((L * (ℓ * L ^ N) : ℕ) : ℝ) * (L : ℝ) ^ (-(N : ℤ)) = (L : ℝ) * ℓ := by
  have hL : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne L)
  rw [zpow_neg, zpow_natCast, Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, mul_assoc, mul_assoc,
    mul_inv_cancel₀ (pow_ne_zero N hL), mul_one]

/-- **The placement of the probe in the half cell** (the leaf's clauses
`r + 2η < z_i + η x_i`, `2(z_i + η x_i + r + 3η) ≤ ℓ` at `z = 0`, `η = L^{-N}`): the lattice point
`x_i = ⌈r⌉ L^N + 3` satisfies both once `ℓ ≥ 4r + 14`, `r ≥ 0`. -/
theorem placement_ceil_mul_pow_add_three {L : ℕ} [NeZero L] (N : ℕ) {r ℓ : ℝ} (hr : 0 ≤ r)
    (hℓ : 4 * r + 14 ≤ ℓ) (i : Fin 3) :
    r + 2 * (L : ℝ) ^ (-(N : ℤ)) < (0 : ProbeSpace) i + latticePoint ((L : ℝ) ^ (-(N : ℤ)))
        (fun _ ↦ ((⌈r⌉₊ * L ^ N + 3 : ℕ) : ℤ)) i ∧
      2 * ((0 : ProbeSpace) i + latticePoint ((L : ℝ) ^ (-(N : ℤ)))
        (fun _ ↦ ((⌈r⌉₊ * L ^ N + 3 : ℕ) : ℤ)) i + r + 3 * (L : ℝ) ^ (-(N : ℤ))) ≤ ℓ := by
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne L)
  have hη : 0 < (L : ℝ) ^ (-(N : ℤ)) := zpow_pos (by linarith) _
  have hη1 : (L : ℝ) ^ (-(N : ℤ)) ≤ 1 := zpow_le_one_of_nonpos₀ hL1 (by simp)
  have hmul : (L : ℝ) ^ (-(N : ℤ)) * (L : ℝ) ^ N = 1 := by
    rw [zpow_neg, zpow_natCast, inv_mul_cancel₀ (pow_ne_zero _ (by linarith : (0 : ℝ) < L).ne')]
  have hpt : (0 : ProbeSpace) i + latticePoint ((L : ℝ) ^ (-(N : ℤ)))
      (fun _ ↦ ((⌈r⌉₊ * L ^ N + 3 : ℕ) : ℤ)) i = ⌈r⌉₊ + 3 * (L : ℝ) ^ (-(N : ℤ)) := by
    simp only [latticePoint, Pi.zero_apply, zero_add]
    push_cast
    linear_combination (⌈r⌉₊ : ℝ) * hmul
  have hc1 := Nat.le_ceil r
  have hc2 := Nat.ceil_lt_add_one hr
  rw [hpt]
  constructor <;> linarith

end AbelianGauge
