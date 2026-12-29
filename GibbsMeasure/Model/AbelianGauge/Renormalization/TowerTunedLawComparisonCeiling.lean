/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.TowerTunedLawComparison

/-!
# The two determinant laws at the tuned stop: the numerical clauses from the ceiling set

QED3_supplement.tex 4c4750b, proof of Proposition 6.2, Step 9 (l.5343–5358), uses two numerical
clauses: `ℓ_⋆³ δ_⋆ ≤ ϰ_D/2` (l.5353, the bound `‖K_E‖ ≤ ϰ_D/2`) and
`8 ϰ_D⁻² ℓ_⋆³ δ_2 ≤ e_⋆^{5/4-12ε}` (l.5356), with `ϰ_D = (16 ℓ_⋆³ g_-)⁻¹`,
`g_- = b_-⁻¹ + μ_⋆⁻¹` (l.5134). Here both are derived from the first two clauses of the terminal
smallness (l.8276–8284), `8 C_0² ℓ_⋆⁶ g_- ≤ e_⋆^{-ε/2}` and
`4 (2 C_0 + c_κ + 5 c_fl + 6) ℓ_⋆³ ≤ e_⋆^{-ε}`, at the carrier's sizes
`δ_⋆ = 4 C_0² K_pol M⁻³ e_⋆^{3/4-8ε}`, `δ_2 = 4 C_0⁴ K_pol M⁻³ e_⋆^{5/4-10ε}`, and then at the
tuned stop from the terminal ceiling set. This file owns

* `AbelianGauge.pow_mul_le_inv_div_two_of_terminalSmallness`,
  `AbelianGauge.four_div_sq_mul_le_rpow_of_terminalSmallness`: the two clauses for real letters;
* `AbelianGauge.terminalLawCalibrations_of_mem_terminalCeilingSet`: the two clauses and the
  first clause of the terminal smallness at a stop, from the terminal ceiling set.

Nothing here is a claim about a mass gap.

## References

* QED3_supplement.tex 4c4750b: l.5130–5136, l.5343–5358, l.8276–8284.
-/

@[expose] public section

noncomputable section

open Finset Matrix MeasureTheory LatticeGauge LatticeGauge.Abelian AffineSignedPerm
open scoped Matrix.Norms.L2Operator

namespace AbelianGauge

open Polymer

/-- **`ℓ³ δ_⋆ ≤ ϰ_D/2` for real letters** (QED3_supplement.tex 4c4750b l.5353, with
`ϰ_D = (16 ℓ³ g)⁻¹`, l.5134): from the first two clauses of the terminal smallness (l.8276–8284),
`8 C_0² ℓ⁶ g ≤ e^{-ε/2}` and `4 (2 C_0 + c_κ + 5 c_fl + 6) ℓ³ ≤ e^{-ε}` at `c_fl = 3294 K`, for
`0 < e ≤ 1`, `ε ≤ 3/38`, `ℓ ≥ 1`, `M ≥ 1` and `g > 0`, the size
`δ_⋆ = 4 C_0² K M⁻³ e^{3/4-8ε}` satisfies `ℓ³ δ_⋆ ≤ (16 ℓ³ g)⁻¹/2`. The product of the two
clauses is `527040 C_0² K g ℓ⁹ ≤ e^{-3ε/2}`, and `e^{3/4-19ε/2} ≤ 1`. The print obtains the same
bound from the first clause and its condition on the charges (l.8269–8271). -/
theorem pow_mul_le_inv_div_two_of_terminalSmallness {e ε C₀ K cκ ℓ M g : ℝ} (he : 0 < e)
    (he1 : e ≤ 1) (hε : ε ≤ 3 / 38) (hC : 0 ≤ C₀) (hK : 0 ≤ K) (hcκ : 0 ≤ cκ) (hℓ : 1 ≤ ℓ)
    (hM : 1 ≤ M) (hg : 0 < g) (hT1 : 8 * C₀ ^ 2 * ℓ ^ 6 * g ≤ e ^ (-ε / 2))
    (hT2 : 4 * (2 * C₀ + cκ + 5 * (3294 * K) + 6) * ℓ ^ 3 ≤ e ^ (-ε)) :
    ℓ ^ 3 * (4 * C₀ ^ 2 * K * M⁻¹ ^ 3 * e ^ (3 / 4 - 8 * ε)) ≤ (16 * ℓ ^ 3 * g)⁻¹ / 2 := by
  have hℓ0 : 0 < ℓ := zero_lt_one.trans_le hℓ
  have ht : 0 ≤ e ^ (3 / 4 - 8 * ε) := (Real.rpow_pos_of_pos he _).le
  have h1' : 65880 * K ≤ 4 * (2 * C₀ + cκ + 5 * (3294 * K) + 6) := by linarith only [hC, hcκ]
  have h2 : 65880 * K * ℓ ^ 3 ≤ e ^ (-ε) :=
    (mul_le_mul_of_nonneg_right h1' (pow_nonneg hℓ0.le 3)).trans hT2
  have h := mul_le_mul hT1 h2
    (mul_nonneg (mul_nonneg (by norm_num) hK) (pow_nonneg hℓ0.le 3))
    (Real.rpow_pos_of_pos he _).le
  have hp : e ^ (-ε / 2) * e ^ (-ε) * e ^ (3 / 4 - 8 * ε) = e ^ (3 / 4 - 19 / 2 * ε) := by
    rw [← Real.rpow_add he, ← Real.rpow_add he]
    congr 1
    ring
  have h1 : e ^ (3 / 4 - 19 / 2 * ε) ≤ 1 :=
    Real.rpow_le_one he.le he1 (by linarith only [hε])
  have H : 8 * C₀ ^ 2 * ℓ ^ 6 * g * (65880 * K * ℓ ^ 3) * e ^ (3 / 4 - 8 * ε) ≤ 1 :=
    ((mul_le_mul_of_nonneg_right h ht).trans_eq hp).trans h1
  have hMi : M⁻¹ ^ 3 ≤ 1 :=
    pow_le_one₀ (inv_nonneg.2 (zero_le_one.trans hM)) (inv_le_one_of_one_le₀ hM)
  have hA : 0 ≤ C₀ ^ 2 * K * g * e ^ (3 / 4 - 8 * ε) :=
    mul_nonneg (mul_nonneg (mul_nonneg (sq_nonneg C₀) hK) hg.le) ht
  have hc : 0 < 32 * ℓ ^ 3 * g := mul_pos (mul_pos (by norm_num) (pow_pos hℓ0 3)) hg
  have hκ : (16 * ℓ ^ 3 * g)⁻¹ / 2 = (32 * ℓ ^ 3 * g)⁻¹ := by
    rw [div_eq_mul_inv, ← mul_inv]
    congr 1
    ring
  have hX : ℓ ^ 3 * (4 * C₀ ^ 2 * K * M⁻¹ ^ 3 * e ^ (3 / 4 - 8 * ε)) * (32 * ℓ ^ 3 * g) ≤ 1 :=
    calc ℓ ^ 3 * (4 * C₀ ^ 2 * K * M⁻¹ ^ 3 * e ^ (3 / 4 - 8 * ε)) * (32 * ℓ ^ 3 * g)
        = 128 * (C₀ ^ 2 * K * g * e ^ (3 / 4 - 8 * ε)) * ℓ ^ 6 * M⁻¹ ^ 3 := by ring
      _ ≤ 128 * (C₀ ^ 2 * K * g * e ^ (3 / 4 - 8 * ε)) * ℓ ^ 6 :=
        mul_le_of_le_one_right (mul_nonneg (mul_nonneg (by norm_num) hA)
          (pow_nonneg hℓ0.le 6)) hMi
      _ ≤ 527040 * (C₀ ^ 2 * K * g * e ^ (3 / 4 - 8 * ε)) * ℓ ^ 9 :=
        mul_le_mul (by linarith only [hA]) (pow_le_pow_right₀ hℓ (by norm_num))
          (pow_nonneg hℓ0.le 6) (mul_nonneg (by norm_num) hA)
      _ = 8 * C₀ ^ 2 * ℓ ^ 6 * g * (65880 * K * ℓ ^ 3) * e ^ (3 / 4 - 8 * ε) := by ring
      _ ≤ 1 := H
  rw [hκ]
  calc ℓ ^ 3 * (4 * C₀ ^ 2 * K * M⁻¹ ^ 3 * e ^ (3 / 4 - 8 * ε))
      = ℓ ^ 3 * (4 * C₀ ^ 2 * K * M⁻¹ ^ 3 * e ^ (3 / 4 - 8 * ε)) * (32 * ℓ ^ 3 * g) *
          (32 * ℓ ^ 3 * g)⁻¹ := (mul_inv_cancel_right₀ hc.ne' _).symm
    _ ≤ 1 * (32 * ℓ ^ 3 * g)⁻¹ := mul_le_mul_of_nonneg_right hX (inv_nonneg.2 hc.le)
    _ = (32 * ℓ ^ 3 * g)⁻¹ := one_mul _

/-- **`8 ϰ_D⁻² ℓ³ δ_2 ≤ e^{5/4-12ε}` for real letters** (QED3_supplement.tex 4c4750b l.5356,
with `ϰ_D = (16 ℓ³ g)⁻¹`, l.5134): from the first two clauses of the terminal smallness
(l.8276–8284) at `c_fl = 3294 K`, for `e > 0`, `ℓ ≥ 1`, `M ≥ 1` and `g > 0`, the size
`δ_2 = 4 C_0⁴ K M⁻³ e^{5/4-10ε}` satisfies `4 ϰ_D⁻² · 2 ℓ³ δ_2 ≤ e^{5/4-12ε}`. The square of the
first clause times the second is `4216320 C_0⁴ K g² ℓ¹⁵ ≤ e^{-2ε}`. -/
theorem four_div_sq_mul_le_rpow_of_terminalSmallness {e ε C₀ K cκ ℓ M g : ℝ} (he : 0 < e)
    (hC : 0 ≤ C₀) (hK : 0 ≤ K) (hcκ : 0 ≤ cκ) (hℓ : 1 ≤ ℓ) (hM : 1 ≤ M) (hg : 0 < g)
    (hT1 : 8 * C₀ ^ 2 * ℓ ^ 6 * g ≤ e ^ (-ε / 2))
    (hT2 : 4 * (2 * C₀ + cκ + 5 * (3294 * K) + 6) * ℓ ^ 3 ≤ e ^ (-ε)) :
    4 / (16 * ℓ ^ 3 * g)⁻¹ ^ 2 *
        (2 * ℓ ^ 3 * (4 * C₀ ^ 4 * K * M⁻¹ ^ 3 * e ^ (5 / 4 - 10 * ε))) ≤
      e ^ (5 / 4 - 12 * ε) := by
  have hℓ0 : 0 < ℓ := zero_lt_one.trans_le hℓ
  have ht : 0 ≤ e ^ (5 / 4 - 10 * ε) := (Real.rpow_pos_of_pos he _).le
  have h1' : 65880 * K ≤ 4 * (2 * C₀ + cκ + 5 * (3294 * K) + 6) := by linarith only [hC, hcκ]
  have h2 : 65880 * K * ℓ ^ 3 ≤ e ^ (-ε) :=
    (mul_le_mul_of_nonneg_right h1' (pow_nonneg hℓ0.le 3)).trans hT2
  have h0 : 0 ≤ 8 * C₀ ^ 2 * ℓ ^ 6 * g :=
    mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg C₀)) (pow_nonneg hℓ0.le 6))
      hg.le
  have h := mul_le_mul (pow_le_pow_left₀ h0 hT1 2) h2
    (mul_nonneg (mul_nonneg (by norm_num) hK) (pow_nonneg hℓ0.le 3)) (sq_nonneg _)
  have hp : (e ^ (-ε / 2)) ^ (2 : ℕ) * e ^ (-ε) * e ^ (5 / 4 - 10 * ε) =
      e ^ (5 / 4 - 12 * ε) := by
    rw [sq, ← Real.rpow_add he, ← Real.rpow_add he, ← Real.rpow_add he]
    congr 1
    ring
  have H : (8 * C₀ ^ 2 * ℓ ^ 6 * g) ^ 2 * (65880 * K * ℓ ^ 3) * e ^ (5 / 4 - 10 * ε) ≤
      e ^ (5 / 4 - 12 * ε) := (mul_le_mul_of_nonneg_right h ht).trans_eq hp
  have hMi : M⁻¹ ^ 3 ≤ 1 :=
    pow_le_one₀ (inv_nonneg.2 (zero_le_one.trans hM)) (inv_le_one_of_one_le₀ hM)
  have hA : 0 ≤ C₀ ^ 4 * K * g ^ 2 * e ^ (5 / 4 - 10 * ε) :=
    mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg hC 4) hK) (sq_nonneg g)) ht
  have hinv : 4 / (16 * ℓ ^ 3 * g)⁻¹ ^ 2 = 4 * (16 * ℓ ^ 3 * g) ^ 2 := by
    rw [inv_pow, div_inv_eq_mul]
  rw [hinv]
  calc 4 * (16 * ℓ ^ 3 * g) ^ 2 *
        (2 * ℓ ^ 3 * (4 * C₀ ^ 4 * K * M⁻¹ ^ 3 * e ^ (5 / 4 - 10 * ε)))
      = 8192 * (C₀ ^ 4 * K * g ^ 2 * e ^ (5 / 4 - 10 * ε)) * ℓ ^ 9 * M⁻¹ ^ 3 := by ring
    _ ≤ 8192 * (C₀ ^ 4 * K * g ^ 2 * e ^ (5 / 4 - 10 * ε)) * ℓ ^ 9 :=
      mul_le_of_le_one_right (mul_nonneg (mul_nonneg (by norm_num) hA)
        (pow_nonneg hℓ0.le 9)) hMi
    _ ≤ 4216320 * (C₀ ^ 4 * K * g ^ 2 * e ^ (5 / 4 - 10 * ε)) * ℓ ^ 15 :=
      mul_le_mul (by linarith only [hA]) (pow_le_pow_right₀ hℓ (by norm_num))
        (pow_nonneg hℓ0.le 9) (mul_nonneg (by norm_num) hA)
    _ = (8 * C₀ ^ 2 * ℓ ^ 6 * g) ^ 2 * (65880 * K * ℓ ^ 3) * e ^ (5 / 4 - 10 * ε) := by ring
    _ ≤ e ^ (5 / 4 - 12 * ε) := H

/-- **The two numerical clauses of Step 9 and the first clause of the terminal smallness at a
stop, from the terminal ceiling set** (QED3_supplement.tex 4c4750b l.5353, l.5356, from
l.8276–8284). Weaker than the print, first: the integers `r = 2`, `p₀ = 9`, `p = 19` and
`b_- = 1 - L⁻¹` of the carrier's terminal ceiling set, whose membership and `e^{-v_K} ≤ e'` are
hypotheses (as in `stopConditions_of_mem_terminalCeilingSet`); `ε ≤ 3/38`. At the stop depth
`s_⋆`, with the charge `e_⋆ = e^{-v̂_{s⋆}}`, the side `ℓ_⋆ = L^{T+s⋆}`, the mass `μ̂_{s⋆}`,
`g_- = (1 - L⁻¹)⁻¹ + μ̂_{s⋆}⁻¹`, `ϰ_D = (16 ℓ_⋆³ g_-)⁻¹` and the sizes
`δ_⋆ = 4 C_0² K_pol M⁻³ e_⋆^{3/4-8ε}`, `δ_2 = 4 C_0⁴ K_pol M⁻³ e_⋆^{5/4-10ε}`:
`ℓ_⋆³ δ_⋆ ≤ ϰ_D/2`, `4 ϰ_D⁻² · 2 ℓ_⋆³ δ_2 ≤ e_⋆^{5/4-12ε}` and
`8 C_0² ℓ_⋆⁶ g_- ≤ e_⋆^{-ε/2}`. -/
theorem terminalLawCalibrations_of_mem_terminalCeilingSet {eBar0 ε : ℝ} {L m T : ℕ}
    {C₀ CS γS e' vK mbar : ℝ}
    (he' : e' ∈ terminalCeilingSet eBar0 ε L ((L : ℝ) ^ m) C₀ orderedKZero CS γS)
    (hvK : Real.exp (-vK) ≤ e') (hT : depthSizeIndex L m 2 T vK 0 ≤ 0) (hm : 0 < mbar)
    (hC : 0 ≤ C₀) (hCS : 0 ≤ CS) (hγS : 0 ≤ γS) (hε : ε ≤ 3 / 38) :
    let s := stopDepth L m 2 T vK
    let e := Real.exp (-depthLogCharge L vK s)
    let ℓ := ((L ^ (T + s) : ℕ) : ℝ)
    let M := (L : ℝ) ^ m
    let g := (1 - (L : ℝ)⁻¹)⁻¹ + (depthMass L mbar s)⁻¹
    ℓ ^ 3 * (4 * C₀ ^ 2 * count₀ * M⁻¹ ^ 3 * e ^ (3 / 4 - 8 * ε)) ≤ (16 * ℓ ^ 3 * g)⁻¹ / 2 ∧
      4 / (16 * ℓ ^ 3 * g)⁻¹ ^ 2 *
          (2 * ℓ ^ 3 * (4 * C₀ ^ 4 * count₀ * M⁻¹ ^ 3 * e ^ (5 / 4 - 10 * ε))) ≤
        e ^ (5 / 4 - 12 * ε) ∧
      8 * C₀ ^ 2 * ℓ ^ 6 * g ≤ e ^ (-ε / 2) := by
  intro s e ℓ M g
  have hL := (scale_of_mem_terminalCeilingSet he' hvK).1
  have hLr : (1 : ℝ) < L := by exact_mod_cast hL
  have hM : 1 ≤ M := one_le_pow₀ hLr.le
  have hK : 0 ≤ orderedKZero := by norm_num [orderedKZero]
  have hck : count₀ = orderedKZero := by rw [count₀_eq, orderedKZero]
  obtain ⟨t1, t2, _, _, _, _, _, _, _, he, he1, _, _, _, hμ, hℓ⟩ :=
    stopConditions_of_mem_terminalCeilingSet he' hvK hT hm hC hK hCS hγS rfl rfl rfl rfl rfl rfl
  have hb : 0 < 1 - (L : ℝ)⁻¹ := sub_pos.2 (inv_lt_one_of_one_lt₀ hLr)
  have hg : 0 < g := add_pos (inv_pos.2 hb) (inv_pos.2 hμ)
  have H2 : 4 * (2 * C₀ + orderedKZero + 5 * (3294 * orderedKZero) + 6) * ℓ ^ 3 ≤ e ^ (-ε) := by
    simpa only [orderedFluctuationConstant, orderedVolumeConstant,
      show (61 : ℝ) * 54 = 3294 by norm_num] using t2
  rw [hck]
  exact ⟨pow_mul_le_inv_div_two_of_terminalSmallness he he1 hε hC hK hK hℓ hM hg t1 H2,
    four_div_sq_mul_le_rpow_of_terminalSmallness he hC hK hK hℓ hM hg t1 H2, t1⟩

end AbelianGauge

/-! ### Axiom guards -/

/-- info:
'AbelianGauge.pow_mul_le_inv_div_two_of_terminalSmallness'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.pow_mul_le_inv_div_two_of_terminalSmallness

/-- info:
'AbelianGauge.four_div_sq_mul_le_rpow_of_terminalSmallness'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.four_div_sq_mul_le_rpow_of_terminalSmallness

/-- info:
'AbelianGauge.terminalLawCalibrations_of_mem_terminalCeilingSet'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.terminalLawCalibrations_of_mem_terminalCeilingSet
