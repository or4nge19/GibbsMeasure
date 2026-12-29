/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.SetTheory.Cardinal.Order
public import GibbsMeasure.Model.LatticeGauge.Abelian.LineSliceDimension
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberFlowPairControlled

/-!
# The frame of the controlled-trajectory statement at a displayed datum

QED3.tex 31a47c5: the parameter choice (l.13374–13378, the constants l.20872–20880) and the data
of prop:rgfl-scales (l.13403–13431) at displayed values:

* `flowParameter_le_at_three_pow_eight_hundred`: `c_fl L^{-3/8+6/200} ≤ 1/16` at `L = 3^800`;
* `flowScales_of_logChargeCeiling`: the hypotheses of prop:rgfl-scales at `r = 2`,
  `v_K = 31 L + 17 + |log w|`, `T = m + i_0`, `K = s_* + 1`, with `e_{k_*} ≤ w` and `k_* ≥ 1`;
* `chamberFlowPairControlled_frame_at_datum`: every hypothesis of
  `exists_chargeCeiling_chamberFlowPairProduced_controlled_of_rate` at a displayed datum, for
  every exponent `m` and every charge ceiling `ē > 0`.

No carrier statement is edited.

## References

* QED3.tex (31a47c5): l.13374–13378, prop:rgfl-scales (l.13403–13431),
  thm:rgfl-terminal-zero-pair (l.13646–13667), the constants (l.20872–20880).
-/

@[expose] public section

noncomputable section

open Finset ExteriorAlgebra LatticeGauge LatticeGauge.Abelian AffineSignedPerm EuclideanSpace
  Filter Topology

namespace AbelianGauge

open Extraction Polymer

/-- **The print's parameter choice holds at `L = 3^800`** (QED3.tex 31a47c5 l.13377 at
`c_fl = 61 c_X K_pol`, `c_X = 54`, `K_pol = 72^{54}/36`, l.20874–20876):
`(3^800)^{69/200} = 3^{276}` and `61 · 54 · 72^{54}/36 · 3^{-276} ≤ 1/16`, that is
`61 · 2^{165} ≤ 3^{167}`. -/
theorem flowParameter_le_at_three_pow_eight_hundred :
    61 * (sizeConst * count₀) * ((3 ^ 800 : ℕ) : ℝ) ^ (-(3 / 8 : ℝ) + 6 / 200) ≤ 1 / 16 := by
  have h3 : ((3 ^ 800 : ℕ) : ℝ) ^ ((69 : ℝ) / 200) = (3 : ℝ) ^ (276 : ℕ) := by
    rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast,
      ← Real.rpow_mul (show (0 : ℝ) ≤ 3 by norm_num), ← Real.rpow_natCast]
    norm_num
  rw [show (-(3 / 8 : ℝ) + 6 / 200) = -((69 : ℝ) / 200) by norm_num,
    Real.rpow_neg (Nat.cast_nonneg _), h3, count₀_eq, sizeConst,
    show (3 : ℝ) ^ (276 : ℕ) = ((3 : ℝ) ^ (138 : ℕ)) ^ 2 by rw [← pow_mul]]
  norm_num

/-- **The hypotheses of prop:rgfl-scales at displayed data below a charge level** (QED3.tex
31a47c5 l.13403–13431): for odd `L ≥ 13`, every exponent `m` and every `w > 0`, at `r = 2`,
`v_K = 31 L + 17 + |log w|`, `T = m + i_0` (`𝔫_0 = 0`) and `K = s_* + 1`: `v_K ≥ 15`, the scale
condition `(1 + 3 log L/(2v))² < L` for `v ≥ v_K`, `v_K² > 31 L + 16`, `𝔫_0 ≤ 0`, `K > s_*`,
`e_{k_*} = exp(-v̂_{K-k_*}) ≤ w` and `k_* ≥ 1`. The displayed form of
`exists_scales_exp_neg_depthLogCharge_stopLevel_le`; this choice of the data is not the
print's. -/
theorem flowScales_of_logChargeCeiling {L : ℕ} (hL : 13 ≤ L) (hLo : Odd L) (m : ℕ) {w : ℝ}
    (hw : 0 < w) :
    let vK : ℝ := 31 * L + 17 + |Real.log w|
    let T : ℕ := m + depthSizeExp L 2 vK 0
    let K : ℕ := stopDepth L m 2 T vK + 1
    15 ≤ vK ∧ (∀ v ≥ vK, (1 + 3 * Real.log L / (2 * v)) ^ 2 < L) ∧ (31 * L + 16 : ℝ) < vK ^ 2 ∧
      depthSizeIndex L m 2 T vK 0 ≤ 0 ∧ stopDepth L m 2 T vK < K ∧
      Real.exp (-depthLogCharge L vK (K - stopLevel L m 2 T K vK)) ≤ w ∧
      1 ≤ stopLevel L m 2 T K vK := by
  intro vK T K
  have hv : vK = 31 * L + 17 + |Real.log w| := rfl
  have hTd : T = m + depthSizeExp L 2 vK 0 := rfl
  have hL0 : (13 : ℝ) ≤ L := by exact_mod_cast hL
  have hlog : Real.log L ≤ L - 1 := Real.log_le_sub_one_of_pos (by linarith)
  have ha := abs_nonneg (Real.log w)
  have hvK : (15 : ℝ) ≤ vK := by linarith
  have hscale : ∀ v ≥ vK, (1 + 3 * Real.log L / (2 * v)) ^ 2 < L := by
    intro v hv'
    have hv0 : 0 < v := by linarith
    have hx : 3 * Real.log L / (2 * v) ≤ 1 := by
      rw [div_le_one (by positivity)]
      linarith
    have hx0 : 0 ≤ 3 * Real.log L / (2 * v) := by positivity
    nlinarith [mul_le_mul hx hx hx0 zero_le_one]
  have h31 : (31 * L + 16 : ℝ) < vK ^ 2 := by
    nlinarith [mul_le_mul_of_nonneg_left (show (1 : ℝ) ≤ vK by linarith)
      (show (0 : ℝ) ≤ vK by linarith)]
  have hT : depthSizeIndex L m 2 T vK 0 ≤ 0 := by
    simp only [depthSizeIndex]
    omega
  have hK : stopDepth L m 2 T vK < K := Nat.lt_add_one _
  have hdat := chamberFlowSide_data_of_stopDepth_lt hL hLo (by linarith) hscale h31 hT hK
  refine ⟨hvK, hscale, h31, hT, hK, ?_, hdat.1⟩
  refine (Real.exp_le_exp.2 (neg_le_neg (le_depthLogCharge (by omega) _))).trans ?_
  exact (Real.exp_le_exp.2 (by linarith [neg_abs_le (Real.log w)])).trans_eq (Real.exp_log hw)

/-- NOT shown, said first: a value of the conclusion of
`exists_chargeCeiling_chamberFlowPairProduced_controlled_of_rate` different from zero (no produced
mass, activity or vacuum is shown non-zero), and that the print's data are of this form (the
choice of `v_K`, `r`, `T`, `K`, `m̄` and `c` here is not the print's). The four order families are
binders of that statement that its hypotheses do not read: they are shown inhabited (a
well-ordering of every type) and enter no other conjunct.

**WITNESS of the frame of the composed statement** (QED3.tex 31a47c5 l.13646–13667, with the
parameter choice l.13374–13378 and prop:rgfl-scales l.13403–13431). Every binder instantiated,
the non-arithmetic ones first: the index type `Fin (dim ker τ_0)` of the basis is non-empty
(`dim ker τ_0 + 3 L² = 2 L³ + 1`, `finrank_blockAxialKernel_fin_three`); the basis is a common
eigenbasis of the coordinate reflections, by choice (`exists_isReflectionEigenbasis`); the four
order families are inhabited. Then `ρ = 1`; `L = 3^800`, odd and non-zero, with the parameter
choice `c_fl L^{-3/8+6/200} ≤ 1/16` (`(3^800)^{69/200} = 3^{276}`; the choice admits only `L` of
size about `10^{300}` and above); `α = 399/400`; `κ_d = 7 κ_0 + 7`, in the window as `L ≥ 13`;
`ε = 1/200`, so `1 - ε < α`; `p₀ = 1`; `r = 2`; `c = c_fl = 61 c_X K_pol`; `m̄ = 1`; and for
every exponent `m` and every ceiling `ē > 0`: `q = (1 - L^{-ε/2})/16/(c + 2)`,
`w = min(ē, q^{200})`, `v_K = 31 L + 17 + |log w|`, `T = m + i_0`, `K = s_* + 1`,
`e_j = exp(-v̂_{K-j})`. Every hypothesis of the frame is a conjunct, the charge condition
`(c + 2) e_{k_*}^ε ≤ (1 - L^{-ε/2})/16` and `e_{k_*} ≤ ē` among them, and the datum has a level
below the stop (`k_* ≥ 1`). Stated at every `m` and every `ē`, it holds at the exponent threshold
and the charge ceiling that the composed statement chooses. -/
theorem chamberFlowPairControlled_frame_at_datum (m : ℕ) {ē : ℝ} (hē : 0 < ē) :
    let ρ : ℝ := 1
    let L : ℕ := 3 ^ 800
    let α : ℝ := 399 / 400
    let bE := Classical.choose (exists_isReflectionEigenbasis (ι := Fin 3) (L := L)
      (Odd.pow (⟨1, rfl⟩ : Odd (3 : ℕ))))
    let κd : ℝ := 7 * decay₀ + 7
    let ε : ℝ := 1 / 200
    let p0 : ℝ := 1
    let r : ℕ := 2
    let c : ℝ := 61 * (sizeConst * count₀)
    let q : ℝ := (1 - (L : ℝ) ^ (-ε / 2)) / 16 / (c + 2)
    let w : ℝ := min ē (q ^ 200)
    let vK : ℝ := 31 * L + 17 + |Real.log w|
    let T : ℕ := m + depthSizeExp L r vK 0
    let K : ℕ := stopDepth L m r T vK + 1
    let mbar : ℝ := 1
    let e : ℕ → ℝ := fun j ↦ Real.exp (-depthLogCharge L vK (K - j))
    (0 < ρ ∧ ρ ≤ 1) ∧ (NeZero L ∧ Odd L) ∧ (0 ≤ α ∧ α < 1) ∧
      0 < Module.finrank ℝ (blockAxialKernel (Fin 3) L) ∧ IsReflectionEigenbasis bE ∧
      61 * (sizeConst * count₀) * (L : ℝ) ^ (-(3 / 8 : ℝ) + 6 / 200) ≤ 1 / 16 ∧
      Nonempty (∀ a b : ℕ, LinearOrder (ActivityLeg a b (Fin 2 ⊕ Fin 2))) ∧
      Nonempty (∀ a b c : ℕ, LinearOrder (FirstLeg a b (Fin 2 ⊕ Fin 2) (Fin 3 → ZMod c))) ∧
      Nonempty (∀ c : ℕ, LinearOrder ((Fin 3 → ZMod c) × (Fin 2 ⊕ Fin 2))) ∧
      Nonempty (∀ c : ℕ, LinearOrder (ChamberSite c × (Fin 2 ⊕ Fin 2))) ∧
      (7 * decay₀ + 7 ≤ κd ∧ κd ≤ L * (κd - 6 * decay₀ - 4) - 1) ∧
      (0 < ε ∧ ε ≤ 1 / 200 ∧ 1 - ε < α) ∧
      e = (fun j ↦ Real.exp (-depthLogCharge L vK (K - j))) ∧
      (c + 2) * e (stopLevel L m r T K vK) ^ ε ≤ (1 - (L : ℝ) ^ (-ε / 2)) / 16 ∧
      15 ≤ vK ∧ 2 ≤ r ∧ (∀ v ≥ vK, (1 + 3 * Real.log L / (2 * v)) ^ r < L) ∧
      (31 * L + 16 : ℝ) < vK ^ r ∧ depthSizeIndex L m r T vK 0 ≤ 0 ∧
      stopDepth L m r T vK < K ∧ 61 * (sizeConst * count₀) ≤ c ∧ 1 ≤ p0 ∧ 0 < mbar ∧
      e (stopLevel L m r T K vK) ≤ ē ∧ 1 ≤ stopLevel L m r T K vK := by
  have key1 : ∀ x : ℝ, 13 ≤ x → 7 * decay₀ + 7 ≤ x * (7 * decay₀ + 7 - 6 * decay₀ - 4) - 1 := by
    intro x hx
    have hd := decay₀_nonneg
    nlinarith [mul_le_mul_of_nonneg_right hx (show (0 : ℝ) ≤ decay₀ + 3 by linarith)]
  have key2 : ∀ n f : ℕ, 13 ≤ n → f + 3 * n ^ 2 = 2 * n ^ 3 + 1 → 0 < f := by
    intro n f hn hf
    rcases Nat.eq_zero_or_pos f with h0 | h0
    · subst h0
      nlinarith [Nat.mul_le_mul_right (n ^ 2) hn]
    · exact h0
  have h800 : ∀ k, 3 ≤ k → 13 ≤ 3 ^ k := fun k hk ↦
    le_trans (by norm_num : 13 ≤ 3 ^ 3) (Nat.pow_le_pow_right (by norm_num) hk)
  intro ρ L α bE κd ε p0 r c q w vK T K mbar e
  have hLodd : Odd L := Odd.pow ⟨1, rfl⟩
  have hL13 : 13 ≤ L := h800 800 (by norm_num)
  have hL0 : (13 : ℝ) ≤ L := by exact_mod_cast hL13
  have hL1 : (1 : ℝ) < L := by linarith
  have hεdef : ε = 1 / 200 := rfl
  have hε0 : 0 < ε := by rw [hεdef]; norm_num
  have hε' : ε = ((200 : ℕ) : ℝ)⁻¹ := by rw [hεdef]; norm_num
  have hcdef : c = 61 * (sizeConst * count₀) := rfl
  have hc1 : 1 ≤ sizeConst * count₀ := one_le_sizeConst_mul_count₀
  have hc2 : 0 < c + 2 := by rw [hcdef]; linarith
  have hLε : (L : ℝ) ^ (-ε / 2) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg hL1 (by rw [hεdef]; norm_num)
  have hq : 0 < q := div_pos (div_pos (sub_pos.2 hLε) (by norm_num)) hc2
  have hw : 0 < w := lt_min hē (pow_pos hq 200)
  have hB := flowScales_of_logChargeCeiling hL13 hLodd m hw
  have hstop : e (stopLevel L m r T K vK) ≤ w := hB.2.2.2.2.2.1
  have hxq : e (stopLevel L m r T K vK) ^ ε ≤ q := by
    calc e (stopLevel L m r T K vK) ^ ε ≤ (q ^ 200) ^ ε :=
          Real.rpow_le_rpow (Real.exp_pos _).le (hstop.trans (min_le_right _ _)) hε0.le
      _ = q := by rw [hε', Real.pow_rpow_inv_natCast hq.le (by norm_num)]
  have hcharge : (c + 2) * e (stopLevel L m r T K vK) ^ ε ≤ (1 - (L : ℝ) ^ (-ε / 2)) / 16 :=
    (le_div_iff₀' hc2).1 hxq
  have hκd2 : κd ≤ L * (κd - 6 * decay₀ - 4) - 1 := key1 _ hL0
  have hfin : 0 < Module.finrank ℝ (blockAxialKernel (Fin 3) L) :=
    key2 _ _ hL13 (finrank_blockAxialKernel_fin_three (L := L) hLodd)
  refine ⟨⟨one_pos, le_rfl⟩, ⟨⟨pow_ne_zero _ (by norm_num)⟩, hLodd⟩,
    ⟨by change (0 : ℝ) ≤ 399 / 400; norm_num, by change (399 / 400 : ℝ) < 1; norm_num⟩, hfin,
    Classical.choose_spec (exists_isReflectionEigenbasis (ι := Fin 3) (L := L) hLodd),
    flowParameter_le_at_three_pow_eight_hundred,
    ⟨fun _ _ ↦ IsWellOrder.linearOrder WellOrderingRel⟩,
    ⟨fun _ _ _ ↦ IsWellOrder.linearOrder WellOrderingRel⟩,
    ⟨fun _ ↦ IsWellOrder.linearOrder WellOrderingRel⟩,
    ⟨fun _ ↦ IsWellOrder.linearOrder WellOrderingRel⟩, ⟨le_rfl, hκd2⟩,
    ⟨hε0, hεdef.le, by change (1 : ℝ) - 1 / 200 < 399 / 400; norm_num⟩, rfl, hcharge, hB.1,
    le_rfl, hB.2.1, hB.2.2.1, hB.2.2.2.1, hB.2.2.2.2.1, le_rfl, le_rfl, one_pos,
    hstop.trans (min_le_left _ _), hB.2.2.2.2.2.2⟩

end AbelianGauge
