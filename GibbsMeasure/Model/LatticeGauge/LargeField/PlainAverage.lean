/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.PlainAverageFrame
public import GibbsMeasure.Model.LatticeGauge.LargeField.PlainAverageComb
public import GibbsMeasure.Model.LatticeGauge.LargeField.StepGauge
public import GibbsMeasure.Model.LatticeGauge.LargeField.ColourConjugation
public import GibbsMeasure.Model.LatticeGauge.BlockSumMajorantTower
public import GibbsMeasure.Model.LatticeGauge.TowerAxialSlice

/-!
# Proposition I-27-78: the plain average of a perturbed real base

YM3/YM3_main.tex @5d883a6, Proposition I-27-78 (L38786–38800): "There are positive
`a_plain, c_plain` and `C_Q ≥ 8`, depending only on `L`, such that, on a tower of height `j` over a
box, (I-27-82) `ϖ(U₀) ≤ a_plain L^{-2j}`, `τ = L^j sup|a₀| < c_plain` ⟹
`|(1/i) log[𝓜^j(e^{ia₀} U₀) (𝓜^j U₀)⁻¹]| ≤ C_Q τ`. The averages and logarithm are holomorphic in
`a₀`, local to the endpoint double-block tower, and real for real `a₀`. Here and below a local
supremum in this assertion is taken on that tower." Proof L38802–38820.

* `norm_frame_relative_sub_one_le`: the relative product `v₋ e^{ia_j} W_j v₊⁻¹ W_j⁻¹` in the comb
  frame, `W_j = g₋ e^{iβ_j} g₊⁻¹`: within `e^{3 x_w + 2 s} - 1` of `1` (L38816–38818, "Since `W_j`
  is unitary, the relative product differs from `1` by at most `e^{(2 + 2 C_v) τ} - 1`"; here the
  flat gauges `g` are within `e^{x_g} - 1` of `1` and their conjugations cost at most a factor
  `2`, absorbed by `L ≤ 4 κ_st`);
* `plainAverage_budgets_real`, `plainAverage_budgets`: the budgets of the centered iteration at
  `a_plain`, `c_plain` (the source's "Decreasing `a_plain, c_plain`", L38802–38805, made explicit);
* `plainAverage_frame`: **(I-27-82) in the comb frame**: for flat global forms `β` (the base,
  `‖β‖_∞ ≤ 16 a_plain L^{-j}`) and `a` (`L^j ‖a‖_∞ ≤ τ < c_plain`), the complex iterates of
  `e^{ia} e^{iβ}` and `e^{iβ}` are defined at every link and their relative product is within
  `C_Q τ/2` of `1` (the factorization of `complexLevelAverage_frame` with the flat reference
  bases of prop:flat-complex-averaging, `complexLevelAverage_gaugeTransform_expField`);
* `exists_form_combGauge_eq_expField`: the comb gauge of a special unitary base of curvature
  `≤ α L^{-2j}` on the box of the endpoint double-block tower of `c` makes it `e^{iB}` on `𝖣_j(c)`
  with `‖B‖_∞ ≤ 16 α L^{-j}` (Lemma I-10-51 on the finest level);
* `plainAverage_relative_eq_frame`: the relative product of the actual iterates at `c` is the
  conjugate by the unitary `h_j(c₋)⁻¹` of that of the comb frame, at the perturbation
  `1_{𝖣_j(c)} Ad(h) a₀` (`colourConj`), the iterates reading only `𝖣_j(c)`
  (`complexLevelAverage_congr`) and being covariant under `h`
  (`complexLevelAverage_gaugeTransform_unitary`);
* `plainAverage_relative_bound`: **Proposition I-27-78 (I-27-82)** at the source's hypotheses,
  local on the endpoint double-block tower `𝖣_j(c)`: the curvature of `U₀` on the plaquettes of the
  box of the pair of blocks `B^j(c₋) ∪ B^j(c₊)` is at most `a_plain L^{-2j}` and
  `L^j |a₀(l)| ≤ τ < c_plain` on the links of `𝖣_j(c)`; then the complex iterates of `U₀` and
  `e^{ia₀} U₀` are defined at `c`, the relative product is within `C_Q τ/2` of `1`, and
  `|(1/i) log[𝓜^j(e^{ia₀} U₀)(c) (𝓜^j U₀)(c)⁻¹]| ≤ C_Q τ`; **reality** (L38797, L38819–38820):
  `𝓜^j U₀(c)` is unitary, and `𝓜^j(e^{ia₀} U₀)(c)` is unitary when `a₀` is Hermitian on `𝖣_j(c)`;
* `coe_mem_unitary_of_toUnits_mul_mul_inv`: a unit conjugated by unitaries into a unitary is
  unitary;
* `analyticAt_plainAverage_log`: **holomorphy in `a₀`** at every `a₀` of the local ball;
* `gaugeTransform_expField_mul_eq_frame`: on `𝖣_j(c)` the comb gauge `h` makes `e^{ia₀} U₀` the
  comb frame `e^{iã} e^{iB}`;
* `complexLevelAverage_gaugeTransform_expField_mul`: **covariance at a non-flat base** (YM3
  L2556–2562 at complex data near a real base): under the hypotheses of
  `plainAverage_relative_bound` with `2 τ < c_plain`, for a complex gauge `v` within `e^s - 1` of
  `1` on the blocks, `8 s ≤ r_st`, `𝓜^j((e^{ia₀} U₀)^v)(c) = v(x₋) 𝓜^j(e^{ia₀} U₀)(c) v(x₊)⁻¹`
  (the comb frame conjugates `v` to a gauge as close to `1`,
  `complexLevelAverage_gaugeTransform_frame`);
  `complexLevelAverage_gaugeTransform_unitary_mul_expField_mul`: the same for `g = h₀ v`, `h₀`
  unitary.

The locality clause is `complexLevelAverage_congr` (the hypotheses and the conclusions read only
`𝖣_j(c)`). The reality clause is proved in the comb frame: the frame field `e^{iã} e^{iB}` is
unitary for Hermitian `a₀` (`ã = 1_{𝖣_j(c)} Ad(h) a₀`), and the complex branch keeps unitary fields
near the identity unitary at every stage of the factorization (`complexLevelAverage_frame`, by
YM3-REAL's `Θ`-equivariance `complexBlockAverage_unitsConjHom`); the actual iterates are its
unitary conjugates (`plainAverage_relative_eq_frame`).
-/

@[expose] public section

open NormedSpace Finset Real Filter Topology

namespace LatticeGauge.LargeField

open scoped Matrix.Norms.L2Operator

variable {ι n : Type*} [Fintype ι] [LinearOrder ι] [Fintype n] [DecidableEq n] [Nonempty n]

/-! ### The relative product in the comb frame -/

section Relative

omit [Fintype ι] [LinearOrder ι] in
/-- **The relative product in the comb frame** (YM3 L38816–38818): for units `w₁, w₂` within
`e^{x_w} - 1` of `1` (`w₁` and `w₂⁻¹`), `g₁, g₂` within `e^{x_g} - 1` of `1` (with their
inverses), `Ea` within `e^s - 1` of `1` and `Eb, Eb⁻¹` of norm `≤ e^ρ`, with `e^{2 x_g} ≤ 2` and
`e^{4 x_g + 2ρ} ≤ 2`, the relative product
`(w₁ g₁) (Ea Eb) (w₂ g₂)⁻¹ (g₁ Eb g₂⁻¹)⁻¹ = w₁ · g₁ Ea g₁⁻¹ · T w₂⁻¹ T⁻¹` (`T = g₁ Eb g₂⁻¹`) is
within `e^{3 x_w + 2 s} - 1` of `1`. -/
theorem norm_frame_relative_sub_one_le {w₁ w₂ g₁ g₂ Ea Eb : (Matrix n n ℂ)ˣ} {xw xg s ρ : ℝ}
    (hxw : 0 ≤ xw) (hs : 0 ≤ s)
    (hw₁ : ‖(w₁ : Matrix n n ℂ) - 1‖ ≤ Real.exp xw - 1)
    (hw₂ : ‖(↑w₂⁻¹ : Matrix n n ℂ) - 1‖ ≤ Real.exp xw - 1)
    (hg₁ : ‖(g₁ : Matrix n n ℂ) - 1‖ ≤ Real.exp xg - 1 ∧
      ‖(↑g₁⁻¹ : Matrix n n ℂ) - 1‖ ≤ Real.exp xg - 1)
    (hg₂ : ‖(g₂ : Matrix n n ℂ) - 1‖ ≤ Real.exp xg - 1 ∧
      ‖(↑g₂⁻¹ : Matrix n n ℂ) - 1‖ ≤ Real.exp xg - 1)
    (hEa : ‖(Ea : Matrix n n ℂ) - 1‖ ≤ Real.exp s - 1)
    (hEb : ‖(Eb : Matrix n n ℂ)‖ ≤ Real.exp ρ ∧ ‖(↑Eb⁻¹ : Matrix n n ℂ)‖ ≤ Real.exp ρ)
    (h1 : Real.exp (2 * xg) ≤ 2) (h2 : Real.exp (4 * xg + 2 * ρ) ≤ 2) :
    ‖(((w₁ * g₁) * (Ea * Eb) * (w₂ * g₂)⁻¹ * (g₁ * Eb * g₂⁻¹)⁻¹ : (Matrix n n ℂ)ˣ) :
      Matrix n n ℂ) - 1‖ ≤ Real.exp (3 * xw + 2 * s) - 1 := by
  have hprod : (w₁ * g₁) * (Ea * Eb) * (w₂ * g₂)⁻¹ * (g₁ * Eb * g₂⁻¹)⁻¹ =
      w₁ * (g₁ * Ea * g₁⁻¹) * ((g₁ * Eb * g₂⁻¹) * w₂⁻¹ * (g₁ * Eb * g₂⁻¹)⁻¹) := by
    group
  rw [hprod]
  have hn₁ := norm_le_exp_of_norm_sub_one_le hg₁.1
  have hn₁' := norm_le_exp_of_norm_sub_one_le hg₁.2
  have hn₂ := norm_le_exp_of_norm_sub_one_le hg₂.1
  have hn₂' := norm_le_exp_of_norm_sub_one_le hg₂.2
  have hexp2 {x : ℝ} (hx : 0 ≤ x) : 2 * (Real.exp x - 1) ≤ Real.exp (2 * x) - 1 := by
    have e : Real.exp (2 * x) = Real.exp x * Real.exp x := by rw [← Real.exp_add]; ring_nf
    have : 1 ≤ Real.exp x := Real.one_le_exp hx
    rw [e]
    nlinarith
  -- the conjugated perturbation
  have hA : ‖((g₁ * Ea * g₁⁻¹ : (Matrix n n ℂ)ˣ) : Matrix n n ℂ) - 1‖ ≤
      Real.exp (2 * s) - 1 := by
    rw [Units.val_mul, Units.val_mul]
    refine (Units.norm_mul_mul_inv_sub_one_le g₁ Ea).trans ?_
    have hk : ‖(g₁ : Matrix n n ℂ)‖ * ‖((g₁⁻¹ : (Matrix n n ℂ)ˣ) : Matrix n n ℂ)‖ ≤ 2 := by
      refine (mul_le_mul hn₁ hn₁' (norm_nonneg _) (Real.exp_pos _).le).trans ?_
      rw [← Real.exp_add, ← two_mul]
      exact h1
    exact (mul_le_mul hk hEa (norm_nonneg _) zero_le_two).trans (hexp2 hs)
  -- the conjugated gauge factor
  have hT : ‖((g₁ * Eb * g₂⁻¹ : (Matrix n n ℂ)ˣ) : Matrix n n ℂ)‖ *
      ‖(((g₁ * Eb * g₂⁻¹)⁻¹ : (Matrix n n ℂ)ˣ) : Matrix n n ℂ)‖ ≤ 2 := by
    have e1 : ‖((g₁ * Eb * g₂⁻¹ : (Matrix n n ℂ)ˣ) : Matrix n n ℂ)‖ ≤
        Real.exp xg * Real.exp ρ * Real.exp xg := by
      rw [Units.val_mul, Units.val_mul]
      refine (norm_mul_le _ _).trans (mul_le_mul ((norm_mul_le _ _).trans
        (mul_le_mul hn₁ hEb.1 (norm_nonneg _) (Real.exp_pos _).le)) hn₂' (norm_nonneg _)
          (by positivity))
    have e2 : ‖(((g₁ * Eb * g₂⁻¹)⁻¹ : (Matrix n n ℂ)ˣ) : Matrix n n ℂ)‖ ≤
        Real.exp xg * Real.exp ρ * Real.exp xg := by
      rw [mul_inv_rev, mul_inv_rev, inv_inv, ← mul_assoc, Units.val_mul, Units.val_mul]
      refine (norm_mul_le _ _).trans (mul_le_mul ((norm_mul_le _ _).trans
        (mul_le_mul hn₂ hEb.2 (norm_nonneg _) (Real.exp_pos _).le)) hn₁' (norm_nonneg _)
          (by positivity))
    have e3 : Real.exp xg * Real.exp ρ * Real.exp xg * (Real.exp xg * Real.exp ρ * Real.exp xg) =
        Real.exp (4 * xg + 2 * ρ) := by
      simp only [← Real.exp_add]
      ring_nf
    calc _ ≤ Real.exp xg * Real.exp ρ * Real.exp xg * (Real.exp xg * Real.exp ρ * Real.exp xg) :=
          mul_le_mul e1 e2 (norm_nonneg _) (by positivity)
      _ ≤ 2 := e3 ▸ h2
  have hB : ‖(((g₁ * Eb * g₂⁻¹) * w₂⁻¹ * (g₁ * Eb * g₂⁻¹)⁻¹ : (Matrix n n ℂ)ˣ) :
      Matrix n n ℂ) - 1‖ ≤ Real.exp (2 * xw) - 1 := by
    rw [Units.val_mul, Units.val_mul]
    refine (Units.norm_mul_mul_inv_sub_one_le _ _).trans ?_
    exact (mul_le_mul hT hw₂ (norm_nonneg _) zero_le_two).trans (hexp2 hxw)
  have hprod2 := norm_mul_sub_one_le_mul_one_add (norm_mul_sub_one_le_mul_one_add hw₁ hA) hB
  rw [Units.val_mul, Units.val_mul]
  refine hprod2.trans (le_of_eq ?_)
  simp only [add_sub_cancel]
  rw [← Real.exp_add, ← Real.exp_add]
  ring_nf

end Relative

/-! ### The budgets -/

section Budgets

/-- **The budgets of the centered iteration, as real arithmetic** (YM3 L38802–38818): for
`r ≤ 1/16`, `H > 0`, `K ≥ 0`, `κ > 0` with `L ≤ 4κ`, `a ≤ r/64`, `64 H a ≤ L² log 2`,
`512 κ a ≤ r L`, `256 (K + 1) a ≤ L² log 2`, `0 ≤ τ < r/4`, `8 H τ ≤ L² log 2`, `32 κ τ ≤ r L`,
`C = 8 (1 + 16 κ/L)`, `C τ ≤ 1` and `0 ≤ S ≤ 2/L`: the domain, base, gauge, perturbation and
factor budgets, the condition numbers and the final `e^{3 x_w + 4τ} - 1 ≤ C τ/2 ≤ 1/2`. -/
theorem plainAverage_budgets_real {L r H K κ a τ S C : ℝ} (hL0 : 0 < L) (hr0 : 0 < r)
    (hr16 : r ≤ 1 / 16) (hH : 0 < H) (hK : 0 ≤ K) (hκ : 0 < κ) (hκL : L ≤ 4 * κ) (ha0 : 0 ≤ a)
    (ha1 : a ≤ r / 64) (ha2 : 64 * H * a ≤ L ^ 2 * Real.log 2) (ha3 : 512 * κ * a ≤ r * L)
    (ha4 : 256 * (K + 1) * a ≤ L ^ 2 * Real.log 2) (hτ0 : 0 ≤ τ) (hτ2 : τ < r / 4)
    (hτ3 : 8 * H * τ ≤ L ^ 2 * Real.log 2) (hτ4 : 32 * κ * τ ≤ r * L)
    (hC : C = 8 * (1 + 16 * κ / L)) (hCτ : C * τ ≤ 1) (hS0 : 0 ≤ S) (hS : S ≤ 2 / L) :
    2 * (16 * a) + 2 * τ < r ∧ 4 * a ≤ 1 / 4 ∧
    0 + 2 * H * (16 * a) / L * S ≤ Real.log 2 ∧
    0 + (4 * κ * (16 * a) + 2 * K * (16 * a) / L + 2 * H * τ / L) * S ≤ Real.log 2 ∧
    4 * (0 + κ * (2 * (16 * a)) * S) ≤ r ∧
    4 * (0 + κ * (4 * τ) * S) ≤ r ∧
    Real.exp (2 * (κ * (2 * (16 * a)) * S)) ≤ 2 ∧
    Real.exp (4 * (κ * (2 * (16 * a)) * S) + 2 * (2 * (16 * a))) ≤ 2 ∧
    Real.exp (3 * (κ * (4 * τ) * S) + 2 * (2 * τ)) - 1 ≤ C * τ / 2 ∧
    C * τ / 2 ≤ 1 / 2 := by
  have hlog := Real.log_two_gt_d9
  have hL2 : (0 : ℝ) < L ^ 2 := by positivity
  -- the products with `S ≤ 2/L`
  have hm {X : ℝ} (hX : 0 ≤ X) : X * S ≤ X * (2 / L) := mul_le_mul_of_nonneg_left hS hX
  have hκa0 : 0 ≤ κ * a := by positivity
  have hκτ0 : 0 ≤ κ * τ := by positivity
  -- the elementary quotients
  have q1 : κ * a / L ≤ r / 512 := by
    rw [div_le_iff₀ hL0]; linarith
  have q2 : κ * τ / L ≤ r / 32 := by
    rw [div_le_iff₀ hL0]; linarith
  have q3 : H * a / L ^ 2 ≤ Real.log 2 / 64 := by
    rw [div_le_iff₀ hL2]; linarith
  have q4 : K * a / L ^ 2 ≤ Real.log 2 / 256 := by
    rw [div_le_iff₀ hL2]; nlinarith
  have q5 : H * τ / L ^ 2 ≤ Real.log 2 / 8 := by
    rw [div_le_iff₀ hL2]; linarith
  have q6 : τ ≤ 4 * (κ * τ / L) := by
    rw [mul_div_assoc', le_div_iff₀ hL0]; nlinarith
  have hexp1 {x : ℝ} (hx : x ≤ 1 / 8) : Real.exp x ≤ 2 := by
    have := Real.exp_le_exp.2 (show x ≤ Real.log 2 by linarith)
    rwa [Real.exp_log two_pos] at this
  -- the bounds at `S = 2/L`
  have b1 : 2 * H * (16 * a) / L * S ≤ 64 * (H * a / L ^ 2) := by
    refine (hm (by positivity)).trans (le_of_eq ?_)
    field_simp
    ring
  have b2 : (4 * κ * (16 * a) + 2 * K * (16 * a) / L + 2 * H * τ / L) * S ≤
      128 * (κ * a / L) + 64 * (K * a / L ^ 2) + 4 * (H * τ / L ^ 2) := by
    refine (hm (by positivity)).trans (le_of_eq ?_)
    field_simp
    ring
  have b3 : κ * (2 * (16 * a)) * S ≤ 64 * (κ * a / L) := by
    refine (hm (by positivity)).trans (le_of_eq ?_)
    field_simp
    ring
  have b4 : κ * (4 * τ) * S ≤ 8 * (κ * τ / L) := by
    refine (hm (by positivity)).trans (le_of_eq ?_)
    field_simp
    ring
  have hCτ' : C * τ / 2 = 4 * τ + 64 * (κ * τ / L) := by
    rw [hC]
    field_simp
    ring
  -- the final bound
  have hY0 : 0 ≤ 3 * (κ * (4 * τ) * S) + 2 * (2 * τ) := by positivity
  have hY : 2 * (3 * (κ * (4 * τ) * S) + 2 * (2 * τ)) ≤ C * τ / 2 := by
    rw [hCτ']; linarith
  have hY1 : 3 * (κ * (4 * τ) * S) + 2 * (2 * τ) ≤ 1 := by linarith
  have hq := Real.abs_exp_sub_one_sub_id_le (x := 3 * (κ * (4 * τ) * S) + 2 * (2 * τ))
    (by rw [abs_of_nonneg hY0]; exact hY1)
  have hq' := (abs_le.1 hq).2
  have hsq : (3 * (κ * (4 * τ) * S) + 2 * (2 * τ)) ^ 2 ≤
      3 * (κ * (4 * τ) * S) + 2 * (2 * τ) := by nlinarith
  refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith,
    hexp1 (by linarith), hexp1 (by linarith), by linarith,
    div_le_div_of_nonneg_right hCτ zero_le_two⟩

/-- **The budgets of the centered iteration at `a_plain`, `c_plain`** (YM3 L38802–38818): with
`a = a_plain`, `S` the tower sum `L^{-j} ∑_{i<j} L^i ≤ 2/L` and `0 ≤ τ < c_plain`, the
conclusions of `plainAverage_budgets_real` at the constants of lem:one-step-straightening. -/
theorem plainAverage_budgets (d L : ℕ) [NeZero L] {τ S : ℝ} (hS0 : 0 ≤ S)
    (hS : S ≤ 2 / L) (hτ0 : 0 ≤ τ) (hτc : τ < plainAveragePerturbationRadius d L) :
    2 * (16 * plainAverageCurvatureRadius d L) + 2 * τ < straighteningRadius d L ∧
    4 * plainAverageCurvatureRadius d L ≤ 1 / 4 ∧
    0 + 2 * straighteningRemainderConstant d L * (16 * plainAverageCurvatureRadius d L) / L * S ≤
      Real.log 2 ∧
    0 + (4 * straighteningKappa d L * (16 * plainAverageCurvatureRadius d L) +
      2 * straighteningKernelConstant d L * (16 * plainAverageCurvatureRadius d L) / L +
        2 * straighteningRemainderConstant d L * τ / L) * S ≤ Real.log 2 ∧
    4 * (0 + straighteningKappa d L * (2 * (16 * plainAverageCurvatureRadius d L)) * S) ≤
      straighteningRadius d L ∧
    4 * (0 + straighteningKappa d L * (4 * τ) * S) ≤ straighteningRadius d L ∧
    Real.exp (2 * (straighteningKappa d L * (2 * (16 * plainAverageCurvatureRadius d L)) * S)) ≤
      2 ∧
    Real.exp (4 * (straighteningKappa d L * (2 * (16 * plainAverageCurvatureRadius d L)) * S) +
      2 * (2 * (16 * plainAverageCurvatureRadius d L))) ≤ 2 ∧
    Real.exp (3 * (straighteningKappa d L * (4 * τ) * S) + 2 * (2 * τ)) - 1 ≤
      plainAverageConstant d L * τ / 2 ∧
    plainAverageConstant d L * τ / 2 ≤ 1 / 2 := by
  have hr0 := straighteningRadius_pos d L
  have hH : 0 < straighteningRemainderConstant d L := by
    unfold straighteningRemainderConstant; positivity
  have hκ : 0 < straighteningKappa d L := inv_pos.2 hr0
  have hK : 0 ≤ straighteningKernelConstant d L := by
    unfold straighteningKernelConstant; positivity
  have ha0 := (plainAverageCurvatureRadius_pos d L).le
  have h2 : plainAverageCurvatureRadius d L ≤
      (L : ℝ) ^ 2 * Real.log 2 / (64 * straighteningRemainderConstant d L) :=
    (min_le_right _ _).trans (min_le_left _ _)
  have h3 : plainAverageCurvatureRadius d L ≤
      straighteningRadius d L * L / (512 * straighteningKappa d L) :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have h4 : plainAverageCurvatureRadius d L ≤
      (L : ℝ) ^ 2 * Real.log 2 / (256 * (straighteningKernelConstant d L + 1)) :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  rw [le_div_iff₀ (by positivity)] at h2 h3 h4
  have c3 : τ ≤ (L : ℝ) ^ 2 * Real.log 2 / (8 * straighteningRemainderConstant d L) :=
    hτc.le.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have c4 : τ ≤ straighteningRadius d L * L / (32 * straighteningKappa d L) :=
    hτc.le.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  rw [le_div_iff₀ (by positivity)] at c3 c4
  have hCQ0 := plainAverageConstant_pos d L
  have hCτ : plainAverageConstant d L * τ ≤ 1 := by
    have h := mul_le_mul_of_nonneg_left (hτc.le.trans (plainAveragePerturbationRadius_le_inv d L))
      hCQ0.le
    rwa [mul_inv_cancel₀ hCQ0.ne'] at h
  exact plainAverage_budgets_real (Nat.cast_pos.2 (NeZero.pos L)) hr0
    ((straighteningRadius_le_min d L).1.trans (averageLogRadius_le d L)) hH hK hκ
    (le_four_mul_straighteningKappa d L) ha0 (min_le_left _ _) (by linarith) (by linarith)
    (by linarith) hτ0 (hτc.trans_le ((min_le_right _ _).trans (min_le_left _ _)))
    (by linarith) (by linarith) rfl hCτ hS0 hS

end Budgets

/-! ### (I-27-82) in the comb frame -/

/-- `e^x - 1 ≤ C_v τ` for `0 ≤ x ≤ 8 κ_st τ/L` and `x ≤ 1` (`e^x - 1 ≤ 2x`). -/
theorem exp_sub_one_le_plainAverageVertexConstant_mul {d L : ℕ} {x τ : ℝ} (hx0 : 0 ≤ x)
    (hx : x ≤ 8 * straighteningKappa d L * τ / L) (hx1 : x ≤ 1) :
    Real.exp x - 1 ≤ plainAverageVertexConstant d L * τ := by
  have e : plainAverageVertexConstant d L * τ = 2 * (8 * straighteningKappa d L * τ / L) := by
    unfold plainAverageVertexConstant
    ring
  rw [e]
  linarith [Real.exp_sub_one_le_two_mul hx0 hx1]

section Frame

variable (L : ℕ) [NeZero L]

/-- **(I-27-82) in the comb frame** (YM3 L38802–38818; `#n ≤ 3`, `L ≥ 2`): for flat global forms
`β` (the base) with `‖β‖_∞ ≤ 16 a_plain L^{-j}` and `a` (the perturbation) with
`‖a‖_∞ ≤ τ L^{-j}`, `0 ≤ τ < c_plain`, on the level `m + j`: the complex iterates of
`e^{ia} e^{iβ}` and of `e^{iβ}` are defined at every link of level `m`, and at every such link the
relative product `𝓜^j(e^{ia} e^{iβ})(c) 𝓜^j(e^{iβ})(c)⁻¹` is within `C_Q τ/2` of `1`; the
factorization `𝓜^j(e^{ia} e^{iβ}) = (e^{ia_j} e^{iβ_j})^{w_j g_j}` holds with the centered estimates
`‖a_j‖_∞ ≤ 2τ` and `|w_j^{±1} - 1| ≤ C_v τ` (L38813–38815); if `e^{ia} e^{iβ}` is unitary at every
link, so is its iterate at every link of level `m` (L38819–38820). Proof: the
induction in the factorization (`complexLevelAverage_frame`: `|a_j| ≤ 2τ`,
`|w_j^{±1} - 1| ≤ e^{4 κ_st τ L^{-j} ∑_{i<j} L^i} - 1`) with the flat reference bases
(`complexLevelAverage_gaugeTransform_expField`), and the relative product
(`norm_frame_relative_sub_one_le`) at the budgets of `plainAverage_budgets`. -/
theorem plainAverage_frame (hn : Fintype.card n < 4) (hL : 2 ≤ L) (N : ℕ) [NeZero N] (m j : ℕ)
    {a β : Form ι n (ι → ZMod (towerSize L N (m + j)))} {τ : ℝ}
    (hβ : ‖β‖ ≤ ((L : ℝ) ^ j)⁻¹ * (16 * plainAverageCurvatureRadius (Fintype.card ι) L))
    (ha : ‖a‖ ≤ ((L : ℝ) ^ j)⁻¹ * τ) (hτ0 : 0 ≤ τ)
    (hτc : τ < plainAveragePerturbationRadius (Fintype.card ι) L) :
    (∀ c, complexLevelAverageDefined (Matrix n n ℂ) L N m j
      (expField (fun l ↦ (a l : Matrix n n ℂ)) * expField fun l ↦ (β l : Matrix n n ℂ)) c) ∧
    (∀ c, complexLevelAverageDefined (Matrix n n ℂ) L N m j
      (expField fun l ↦ (β l : Matrix n n ℂ)) c) ∧
    (∀ c, ‖((complexLevelAverage L N m j (expField (fun l ↦ (a l : Matrix n n ℂ)) *
        expField fun l ↦ (β l : Matrix n n ℂ)) c * (complexLevelAverage L N m j
          (expField fun l ↦ (β l : Matrix n n ℂ)) c)⁻¹ : (Matrix n n ℂ)ˣ) : Matrix n n ℂ) - 1‖ ≤
      plainAverageConstant (Fintype.card ι) L * τ / 2) ∧
    ((∀ l, (((expField (fun l ↦ (a l : Matrix n n ℂ)) * expField fun l ↦ (β l : Matrix n n ℂ)) l :
        (Matrix n n ℂ)ˣ) : Matrix n n ℂ) ∈ unitary (Matrix n n ℂ)) →
      ∀ c, ((complexLevelAverage L N m j (expField (fun l ↦ (a l : Matrix n n ℂ)) *
        expField fun l ↦ (β l : Matrix n n ℂ)) c : (Matrix n n ℂ)ˣ) : Matrix n n ℂ) ∈
          unitary (Matrix n n ℂ)) ∧
    ∃ (a' : Form ι n (ι → ZMod (towerSize L N m)))
      (w' : (ι → ZMod (towerSize L N m)) → (Matrix n n ℂ)ˣ),
      complexLevelAverage L N m j (expField (fun l ↦ (a l : Matrix n n ℂ)) *
          expField fun l ↦ (β l : Matrix n n ℂ)) =
        gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1))
          (w' * straighteningGauge L N m j β 1)
          (expField (fun l ↦ (a' l : Matrix n n ℂ)) *
            expField fun l ↦ (straightenedIterate L N m j 1 β l : Matrix n n ℂ)) ∧
      ‖a'‖ ≤ 2 * τ ∧
      ∀ y, ‖(w' y : Matrix n n ℂ) - 1‖ ≤ plainAverageVertexConstant (Fintype.card ι) L * τ ∧
        ‖(↑(w' y)⁻¹ : Matrix n n ℂ) - 1‖ ≤ plainAverageVertexConstant (Fintype.card ι) L * τ := by
  -- the tower sum
  have hL0 : (0 : ℝ) < L := Nat.cast_pos.2 (NeZero.pos L)
  have hLj : (0 : ℝ) < (L : ℝ) ^ j := by positivity
  obtain ⟨S, hSd⟩ : ∃ S, S = ((L : ℝ) ^ j)⁻¹ * ∑ i ∈ range j, (L : ℝ) ^ i := ⟨_, rfl⟩
  have hS0 : 0 ≤ S := by
    rw [hSd]
    have : 0 ≤ ∑ i ∈ range j, (L : ℝ) ^ i := sum_nonneg fun i _ ↦ by positivity
    positivity
  have hS : S ≤ 2 / L := by
    rw [hSd]
    calc ((L : ℝ) ^ j)⁻¹ * ∑ i ∈ range j, (L : ℝ) ^ i
        ≤ ((L : ℝ) ^ j)⁻¹ * (2 / L * (L : ℝ) ^ j) :=
          mul_le_mul_of_nonneg_left (sum_range_pow_le_of_two_le L hL j) (by positivity)
      _ = 2 / L := by field_simp
  have hθS (X : ℝ) : X * ((L : ℝ) ^ j)⁻¹ * ∑ i ∈ range j, (L : ℝ) ^ i = X * S := by
    rw [hSd, mul_assoc]
  obtain ⟨hdom, -, hbβ, hba, hbg, hbw, hκg, hκb, hfin, -⟩ :=
    plainAverage_budgets (Fintype.card ι) L hS0 hS hτ0 hτc
  obtain ⟨α, hαd⟩ : ∃ α, α = plainAverageCurvatureRadius (Fintype.card ι) L := ⟨_, rfl⟩
  rw [← hαd] at hβ hdom hbβ hba hbg hκg hκb
  have hα0 : 0 ≤ α := hαd ▸ (plainAverageCurvatureRadius_pos _ L).le
  have hκ0 : 0 ≤ straighteningKappa (Fintype.card ι) L :=
    inv_nonneg.2 (straighteningRadius_pos _ L).le
  have hθk : ((L : ℝ) ^ j)⁻¹ * (L : ℝ) ^ j ≤ 1 := by rw [inv_mul_cancel₀ hLj.ne']
  have hxg0 : 0 ≤ straighteningKappa (Fintype.card ι) L * (2 * (16 * α)) * S := by positivity
  have hxw0 : 0 ≤ straighteningKappa (Fintype.card ι) L * (4 * τ) * S := by positivity
  -- the factorization along the tower
  obtain ⟨hdefY, hunitY, a', w', hidY, ha', hw', hβj, hgj⟩ := complexLevelAverage_frame L hn N m
    rfl rfl rfl rfl (by positivity : (0 : ℝ) ≤ 16 * α) hτ0 (by linarith) j ((L : ℝ) ^ j)⁻¹
    (16 * α) 0 τ
    0 0 0 a β 1 1 (by positivity) hθk (by positivity) hβ (by rw [Real.exp_zero, mul_one])
    (by rw [hθS]; exact hbβ) hτ0 ha (by rw [Real.exp_zero, mul_one]) (by rw [hθS]; exact hba)
    le_rfl le_rfl (fun y ↦ by simp) (fun y ↦ by simp) (by rw [hθS]; exact hbg)
    (by rw [hθS]; exact hbw)
  rw [hθS] at ha' hw' hβj hgj
  -- the flat reference bases
  obtain ⟨hdefZ, hidZ, -, -⟩ := complexLevelAverage_gaugeTransform_expField L hn N m
    (u₀ := 16 * α) (by linarith) j ((L : ℝ) ^ j)⁻¹ (16 * α) 0 0 β 1 (by positivity) hθk
    (by positivity) hβ (by rw [Real.exp_zero, mul_one]) (by rw [hθS]; exact hbβ) le_rfl
    (fun y ↦ by simp) (fun y ↦ by simp) (by rw [hθS]; linarith)
  have hone : ∀ X : LatticeLink (ι → ZMod (towerSize L N (m + j))) ι → (Matrix n n ℂ)ˣ,
      gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1))
        ((1 : (ι → ZMod (towerSize L N (m + j))) → (Matrix n n ℂ)ˣ) * 1) X = X := fun X ↦ by
    rw [mul_one, gaugeTransform_one]
  rw [hone] at hdefY hidY hunitY
  rw [gaugeTransform_one] at hdefZ hidZ
  -- the bounds of the factorization
  simp only [zero_add] at ha' hw' hβj hgj
  have hexp2 {x : ℝ} (hx : x ≤ Real.log 2) : Real.exp x ≤ 2 := by
    have := Real.exp_le_exp.2 hx
    rwa [Real.exp_log two_pos] at this
  have ha2 : ‖a'‖ ≤ 2 * τ := by
    refine ha'.trans ?_
    rw [inv_mul_cancel₀ hLj.ne', one_mul]
    have := hexp2 (by linarith : (4 * straighteningKappa (Fintype.card ι) L * (16 * α) +
      2 * straighteningKernelConstant (Fintype.card ι) L * (16 * α) / L +
        2 * straighteningRemainderConstant (Fintype.card ι) L * τ / L) * S ≤ Real.log 2)
    nlinarith
  have hβ2 : ‖straightenedIterate L N m j 1 β‖ ≤ 2 * (16 * α) := by
    refine hβj.trans ?_
    rw [inv_mul_cancel₀ hLj.ne', one_mul]
    have := hexp2 (by linarith : 2 * straighteningRemainderConstant (Fintype.card ι) L *
      (16 * α) / L * S ≤ Real.log 2)
    nlinarith
  -- the centered estimates (L38813–38815)
  have hxw : straighteningKappa (Fintype.card ι) L * (4 * τ) * S ≤
      8 * straighteningKappa (Fintype.card ι) L * τ / L := by
    have h1 := mul_le_mul_of_nonneg_left hS (by positivity :
      (0 : ℝ) ≤ straighteningKappa (Fintype.card ι) L * (4 * τ))
    have e : straighteningKappa (Fintype.card ι) L * (4 * τ) * (2 / L) =
        8 * straighteningKappa (Fintype.card ι) L * τ / L := by ring
    linarith
  have hxw1 : straighteningKappa (Fintype.card ι) L * (4 * τ) * S ≤ 1 := by
    have := (straighteningRadius_le_min (Fintype.card ι) L).1.trans
      (averageLogRadius_le (Fintype.card ι) L)
    linarith
  have hcv := exp_sub_one_le_plainAverageVertexConstant_mul hxw0 hxw hxw1
  refine ⟨hdefY, hdefZ, fun c ↦ ?_, hunitY, a', w', hidY, ha2, fun y ↦
    ⟨(hw' y).1.trans hcv, (hw' y).2.trans hcv⟩⟩
  have hEa := (norm_coe_expField_sub_one_le (Z := fun l ↦ (a' l : Matrix n n ℂ))
    (fun l ↦ (norm_le_pi_norm a' l).trans ha2) c).1
  have hEb := norm_coe_expField_sub_one_le
    (Z := fun l ↦ (straightenedIterate L N m j 1 β l : Matrix n n ℂ))
    (fun l ↦ (norm_le_pi_norm _ l).trans hβ2) c
  rw [hidY, hidZ]
  simp only [gaugeTransform_apply, Pi.mul_apply]
  exact (norm_frame_relative_sub_one_le hxw0 (by positivity) (hw' c.site).1
    (hw' (LatticeLink.target (Pi.single · 1) c)).2 (hgj c.site)
    (hgj (LatticeLink.target (Pi.single · 1) c)) hEa
    ⟨norm_le_exp_of_norm_sub_one_le hEb.1, norm_le_exp_of_norm_sub_one_le hEb.2⟩ hκg
    hκb).trans hfin

end Frame

/-! ### The comb frame of a real base and Proposition I-27-78 -/

section Source

variable {L N : ℕ} [NeZero L] [NeZero N]

omit [Fintype ι] [Fintype n] [DecidableEq n] [Nonempty n] in
/-- The link at the iterated block centre of `c₋` in the direction of `c` lies in `𝖣_j(c)`. -/
theorem levelEmbedN_link_mem_determiningLinks (m j : ℕ)
    (c : LatticeLink (ι → ZMod (towerSize L N m)) ι) :
    (⟨levelEmbedN L N (m + j) m c.site, c.dir⟩ :
      LatticeLink (ι → ZMod (towerSize L N (m + j))) ι) ∈ determiningLinks L N m j c := by
  refine mem_determiningLinks.2 ⟨Or.inl (towerIndex_levelEmbedN (by omega) c.site), ?_⟩
  have := towerIndex_add_single_eq_or (L := L) (N := N) (Nat.le_add_right m j)
    (levelEmbedN L N (m + j) m c.site) c.dir
  rwa [towerIndex_levelEmbedN (by omega)] at this

omit [Nonempty n] in
/-- **The comb frame of a real base on the finest level of a double-block tower** (Lemma I-10-51
on the box of `B^j(c₋) ∪ B^j(c₊)`; `#n ≤ 3`, three directions, `N ≥ 3`): for a special unitary
field `U₀` whose plaquettes in that box are within `α L^{-2j}` of `1`, `16 α ≤ 1`, there is a flat
form `B` with `‖B‖_∞ ≤ 16 α L^{-j}` such that the comb gauge `h` of `U₀` from the centre of
`B^j(c₋)` gives `U₀^h = e^{iB}` on every bond of `𝖣_j(c)` (`|U₀^h - 1| ≤ 4 α L^{-j}` there,
`norm_gaugeTransform_combGauge_sub_one_le_of_mem_determiningLinks`, and the special logarithm of
`exists_form_expField_eq_of_det_eq_one`, the field set to `1` off `𝖣_j(c)`); the flat field
`e^{iB}` is unitary at every link (it is `U₀^h` on `𝖣_j(c)` and `1` elsewhere). -/
theorem exists_form_combGauge_eq_expField (hN : 3 ≤ N) (hd : Fintype.card ι = 3)
    (hn : Fintype.card n < 4) {m j : ℕ}
    {U₀ : LatticeLink (ι → ZMod (towerSize L N (m + j))) ι → Matrix.specialUnitaryGroup n ℂ}
    {c : LatticeLink (ι → ZMod (towerSize L N m)) ι} {α : ℝ} (hα : 0 ≤ α) (hα4 : 4 * α ≤ 1 / 4)
    (hU₀ : ∀ p : LatticePlaquette (ι → ℤ) ι,
      p.site ∈ integerBox (blockBoxLow (L ^ j) c.site)
        (blockBoxHigh (L ^ j) c.site c.dir (L ^ j)) →
      p.site + Pi.single p.dir1 1 + Pi.single p.dir2 1 ∈
        integerBox (blockBoxLow (L ^ j) c.site) (blockBoxHigh (L ^ j) c.site c.dir (L ^ j)) →
        ‖((plaquetteHolonomy (Pi.single · 1)
          (fun l ↦ Matrix.specialUnitaryGroup.toUnitary (U₀ l))
          ⟨ZMod.torusCast (towerSize L N (m + j)) p.site, p.dir1, p.dir2, p.dir1_lt_dir2⟩ :
            unitary (Matrix n n ℂ)) : Matrix n n ℂ) - 1‖ ≤ α / (L : ℝ) ^ (2 * j)) :
    ∃ B : Form ι n (ι → ZMod (towerSize L N (m + j))),
      ‖B‖ ≤ ((L : ℝ) ^ j)⁻¹ * (16 * α) ∧
      (∀ l ∈ determiningLinks L N m j c,
        Unitary.toUnits (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1))
          (combGauge Finset.univ.toList
            (ZMod.torusCast (towerSize L N (m + j)) (blockCentreLift (L ^ j) c.site))
            (fun l ↦ Matrix.specialUnitaryGroup.toUnitary (U₀ l)))
          (fun l ↦ Matrix.specialUnitaryGroup.toUnitary (U₀ l)) l) =
        expField (fun l ↦ (B l : Matrix n n ℂ)) l) ∧
      ∀ l, ((expField (fun l ↦ (B l : Matrix n n ℂ)) l : (Matrix n n ℂ)ˣ) : Matrix n n ℂ) ∈
        unitary (Matrix n n ℂ) := by
  classical
  have hL0 : (0 : ℝ) < L := Nat.cast_pos.2 (NeZero.pos L)
  have hLj : (0 : ℝ) < (L : ℝ) ^ j := by positivity
  have hL1j : (1 : ℝ) ≤ (L : ℝ) ^ j :=
    one_le_pow₀ (by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne L))
  obtain ⟨δ, hδd⟩ : ∃ δ, δ = ((L : ℝ) ^ j)⁻¹ * (4 * α) := ⟨_, rfl⟩
  have hδ0 : 0 ≤ δ := by rw [hδd]; positivity
  have hδ14 : δ ≤ 1 / 4 := by
    rw [hδd, inv_mul_le_iff₀ hLj]
    nlinarith
  -- the comb gauge
  obtain ⟨W', hW'⟩ : ∃ W' : LatticeLink (ι → ZMod (towerSize L N (m + j))) ι →
      unitary (Matrix n n ℂ), W' = gaugeTransform LatticeLink.site
        (LatticeLink.target (Pi.single · 1)) (combGauge Finset.univ.toList
          (ZMod.torusCast (towerSize L N (m + j)) (blockCentreLift (L ^ j) c.site))
          (fun l ↦ Matrix.specialUnitaryGroup.toUnitary (U₀ l)))
        (fun l ↦ Matrix.specialUnitaryGroup.toUnitary (U₀ l)) := ⟨_, rfl⟩
  have hϖ0 : 0 ≤ α / (L : ℝ) ^ (2 * j) := by positivity
  have hcomb (l : LatticeLink (ι → ZMod (towerSize L N (m + j))) ι)
      (hl : l ∈ determiningLinks L N m j c) : ‖(W' l : Matrix n n ℂ) - 1‖ ≤ δ := by
    rw [hW']
    refine (norm_gaugeTransform_combGauge_sub_one_le_of_mem_determiningLinks hN hd hϖ0 hU₀
      hl).trans (le_of_eq ?_)
    rw [hδd, pow_mul']
    field_simp
  have hdetW (l : LatticeLink (ι → ZMod (towerSize L N (m + j))) ι) :
      ((W' l : unitary (Matrix n n ℂ)) : Matrix n n ℂ).det = 1 := by
    have e : combGauge Finset.univ.toList
        (ZMod.torusCast (towerSize L N (m + j)) (blockCentreLift (L ^ j) c.site))
        (fun l ↦ Matrix.specialUnitaryGroup.toUnitary (U₀ l)) =
          Matrix.specialUnitaryGroup.toUnitary ∘ combGauge Finset.univ.toList
            (ZMod.torusCast (towerSize L N (m + j)) (blockCentreLift (L ^ j) c.site)) U₀ :=
      funext fun x ↦ (map_pathHolonomy U₀ Matrix.specialUnitaryGroup.toUnitary _ _).symm
    rw [hW', e]
    simp only [gaugeTransform_apply, Function.comp_apply, ← map_inv, ← map_mul,
      Matrix.specialUnitaryGroup.coe_toUnitary]
    exact (Matrix.mem_specialUnitaryGroup_iff.1 (SetLike.coe_mem _)).2
  -- the global flat field
  obtain ⟨Z, hZd⟩ : ∃ Z : LatticeLink (ι → ZMod (towerSize L N (m + j))) ι → (Matrix n n ℂ)ˣ,
      Z = fun l ↦ if l ∈ determiningLinks L N m j c then Unitary.toUnits (W' l) else 1 :=
    ⟨_, rfl⟩
  have hδe : δ ≤ Real.exp δ - 1 := by linarith [Real.add_one_le_exp δ]
  have hZ (l : LatticeLink (ι → ZMod (towerSize L N (m + j))) ι) :
      ‖(Z l : Matrix n n ℂ) - 1‖ ≤ Real.exp δ - 1 := by
    rw [hZd]
    by_cases hl : l ∈ determiningLinks L N m j c
    · simp only [hl, ↓reduceIte]
      exact (hcomb l hl).trans hδe
    · simp only [hl, ↓reduceIte, Units.val_one, sub_self, norm_zero]
      linarith
  have hZdet (l : LatticeLink (ι → ZMod (towerSize L N (m + j))) ι) :
      (Z l : Matrix n n ℂ).det = 1 := by
    rw [hZd]
    by_cases hl : l ∈ determiningLinks L N m j c
    · simp only [hl, ↓reduceIte]
      exact hdetW l
    · simp only [hl, ↓reduceIte, Units.val_one, Matrix.det_one]
  obtain ⟨B, -, hZB, hB⟩ := exists_form_expField_eq_of_det_eq_one hn hδ0 hδ14 hZ hZdet
  refine ⟨B, hB.trans (le_of_eq (by rw [hδd]; ring)), fun l hl ↦ ?_, fun l ↦ ?_⟩
  · have h := congrFun hZB l
    rw [hZd] at h
    simp only [hl, ↓reduceIte] at h
    rw [hW'] at h
    exact h
  · rw [← congrFun hZB l, hZd]
    by_cases hl : l ∈ determiningLinks L N m j c
    · simp only [hl, ↓reduceIte, Unitary.val_toUnits_apply]
      exact SetLike.coe_mem _
    · simp only [hl, ↓reduceIte, Units.val_one]
      exact one_mem _

omit [Fintype ι] [Nonempty n] [NeZero L] [NeZero N] in
/-- **The comb frame of `e^{ia₀} U₀` on `𝖣_j(c)`** (YM3 L38810–38812): for a unitary gauge `h`
with `U₀^h = e^{iB}` on `𝖣_j(c)` and any perturbation `a₀`, on `𝖣_j(c)` the gauge transform by `h`
of `U` is `e^{iB}` and that of `e^{ia₀} U` is the comb frame `e^{iã} e^{iB}`,
`ã = 1_{𝖣_j(c)} Ad(h) a₀` (`colourConj`): `h e^{ia₀} h⁻¹ = e^{i h a₀ h⁻¹}`. -/
theorem gaugeTransform_expField_mul_eq_frame {m j : ℕ}
    {U₀ : LatticeLink (ι → ZMod (towerSize L N (m + j))) ι → Matrix.specialUnitaryGroup n ℂ}
    {U : LatticeLink (ι → ZMod (towerSize L N (m + j))) ι → (Matrix n n ℂ)ˣ}
    (hU : ∀ l, U l = Unitary.toUnits (Matrix.specialUnitaryGroup.toUnitary (U₀ l)))
    {c : LatticeLink (ι → ZMod (towerSize L N m)) ι}
    {h : (ι → ZMod (towerSize L N (m + j))) → unitary (Matrix n n ℂ)}
    {B : Form ι n (ι → ZMod (towerSize L N (m + j)))}
    (hB : ∀ l ∈ determiningLinks L N m j c,
      Unitary.toUnits (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) h
        (fun l ↦ Matrix.specialUnitaryGroup.toUnitary (U₀ l)) l) =
      expField (fun l ↦ (B l : Matrix n n ℂ)) l)
    (a₀ : Form ι n (ι → ZMod (towerSize L N (m + j)))) :
    (∀ l ∈ determiningLinks L N m j c,
      gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1))
        (Unitary.toUnits ∘ h) U l = expField (fun l ↦ (B l : Matrix n n ℂ)) l) ∧
    ∀ l ∈ determiningLinks L N m j c,
      gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1))
        (Unitary.toUnits ∘ h) (expField (fun l ↦ (a₀ l : Matrix n n ℂ)) * U) l =
      (expField (fun l ↦ (((determiningLinks L N m j c).indicator
        (colourConj n (fun l ↦ h l.site) a₀) l : tracelessSubmodule n) : Matrix n n ℂ)) *
          expField fun l ↦ (B l : Matrix n n ℂ)) l := by
  classical
  have hX1 : ∀ l ∈ determiningLinks L N m j c,
      gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1))
        (Unitary.toUnits ∘ h) U l = expField (fun l ↦ (B l : Matrix n n ℂ)) l := by
    intro l hl
    rw [← hB l hl, gaugeTransform_apply, gaugeTransform_apply, hU]
    simp only [Function.comp_apply, map_mul, map_inv]
  refine ⟨hX1, fun l hl ↦ ?_⟩
  rw [Pi.mul_apply, ← hX1 l hl]
  let +nondep : NormedAlgebra ℚ (Matrix n n ℂ) := .restrictScalars ℚ ℂ (Matrix n n ℂ)
  obtain ⟨u, hu⟩ : ∃ u : (Matrix n n ℂ)ˣ, u = Unitary.toUnits (h l.site) := ⟨_, rfl⟩
  have hal : (((determiningLinks L N m j c).indicator (colourConj n (fun l ↦ h l.site) a₀) l :
      tracelessSubmodule n) : Matrix n n ℂ) =
      (u : Matrix n n ℂ) * (a₀ l : Matrix n n ℂ) * ((u⁻¹ : (Matrix n n ℂ)ˣ) : Matrix n n ℂ) := by
    rw [Set.indicator_of_mem hl, colourConj_apply, coe_tracelessConj_apply, hu]
    change ((Unitary.toUnits (h l.site) : (Matrix n n ℂ)ˣ) : Matrix n n ℂ) *
        ((a₀ l : Matrix n n ℂ) * Ring.inverse
          ((Unitary.toUnits (h l.site) : (Matrix n n ℂ)ˣ) : Matrix n n ℂ)) = _
    rw [Ring.inverse_unit, mul_assoc]
  have hE : expField (fun l ↦ (((determiningLinks L N m j c).indicator
      (colourConj n (fun l ↦ h l.site) a₀) l : tracelessSubmodule n) : Matrix n n ℂ)) l =
      u * expField (fun l ↦ (a₀ l : Matrix n n ℂ)) l * u⁻¹ := by
    refine Units.ext ?_
    simp only [coe_expField, Units.val_mul]
    rw [hal, show Complex.I • ((u : Matrix n n ℂ) * (a₀ l : Matrix n n ℂ) *
        ((u⁻¹ : (Matrix n n ℂ)ˣ) : Matrix n n ℂ)) = (u : Matrix n n ℂ) *
          (Complex.I • (a₀ l : Matrix n n ℂ)) * ((u⁻¹ : (Matrix n n ℂ)ˣ) : Matrix n n ℂ) by
        rw [mul_smul_comm, smul_mul_assoc], NormedSpace.exp_units_conj]
  rw [hE, hu]
  simp only [gaugeTransform_apply, Pi.mul_apply, Function.comp_apply]
  group

/-- **The relative product of the actual iterates is conjugate to that of the comb frame** (the
identity behind (I-27-82) and its holomorphy; YM3 L38810–38820): for a unitary gauge `h` with
`U₀^h = e^{iB}` on `𝖣_j(c)` and any perturbation `a₀`, with the comb-frame perturbation
`ã = 1_{𝖣_j(c)} Ad(h) a₀` (`colourConj`): if the complex iterates of `e^{iã} e^{iB}` and `e^{iB}`
are defined at `c`, so are those of `U₀` and `e^{ia₀} U₀`, and
`𝓜^j(e^{ia₀} U₀)(c) (𝓜^j U₀)(c)⁻¹ = h_j(c₋)⁻¹ 𝓜^j(e^{iã} e^{iB})(c) 𝓜^j(e^{iB})(c)⁻¹ h_j(c₋)`
(`h_j` the restriction of `h` to the iterated block centres, `levelGaugeN`): the iterates at `c`
read only `𝖣_j(c)` (`complexLevelAverage_congr`) and are covariant under `h`
(`complexLevelAverage_gaugeTransform_unitary`): `𝓜^j(U₀)^h(c) = 𝓜^j(e^{iB})(c)` and
`𝓜^j(e^{ia₀} U₀)^h(c) = 𝓜^j(e^{iã} e^{iB})(c)` (`h_j` at the end points of `c`). -/
theorem plainAverage_relative_eq_frame {m j : ℕ}
    {U₀ : LatticeLink (ι → ZMod (towerSize L N (m + j))) ι → Matrix.specialUnitaryGroup n ℂ}
    {U : LatticeLink (ι → ZMod (towerSize L N (m + j))) ι → (Matrix n n ℂ)ˣ}
    (hU : ∀ l, U l = Unitary.toUnits (Matrix.specialUnitaryGroup.toUnitary (U₀ l)))
    {c : LatticeLink (ι → ZMod (towerSize L N m)) ι}
    {h : (ι → ZMod (towerSize L N (m + j))) → unitary (Matrix n n ℂ)}
    {B : Form ι n (ι → ZMod (towerSize L N (m + j)))}
    (hB : ∀ l ∈ determiningLinks L N m j c,
      Unitary.toUnits (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) h
        (fun l ↦ Matrix.specialUnitaryGroup.toUnitary (U₀ l)) l) =
      expField (fun l ↦ (B l : Matrix n n ℂ)) l)
    (a₀ : Form ι n (ι → ZMod (towerSize L N (m + j))))
    (hdY : complexLevelAverageDefined (Matrix n n ℂ) L N m j
      (expField (fun l ↦ (((determiningLinks L N m j c).indicator
        (colourConj n (fun l ↦ h l.site) a₀) l : tracelessSubmodule n) : Matrix n n ℂ)) *
        expField fun l ↦ (B l : Matrix n n ℂ)) c)
    (hdZ : complexLevelAverageDefined (Matrix n n ℂ) L N m j
      (expField fun l ↦ (B l : Matrix n n ℂ)) c) :
    complexLevelAverageDefined (Matrix n n ℂ) L N m j U c ∧
    complexLevelAverageDefined (Matrix n n ℂ) L N m j
      (expField (fun l ↦ (a₀ l : Matrix n n ℂ)) * U) c ∧
    complexLevelAverage L N m j (expField (fun l ↦ (a₀ l : Matrix n n ℂ)) * U) c *
        (complexLevelAverage L N m j U c)⁻¹ =
      Unitary.toUnits (levelGaugeN (Matrix n n ℂ) L N (m + j) h m c.site)⁻¹ *
        (complexLevelAverage L N m j (expField (fun l ↦ (((determiningLinks L N m j c).indicator
          (colourConj n (fun l ↦ h l.site) a₀) l : tracelessSubmodule n) : Matrix n n ℂ)) *
            expField fun l ↦ (B l : Matrix n n ℂ)) c *
          (complexLevelAverage L N m j (expField fun l ↦ (B l : Matrix n n ℂ)) c)⁻¹) *
        (Unitary.toUnits (levelGaugeN (Matrix n n ℂ) L N (m + j) h m c.site)⁻¹)⁻¹ ∧
    gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1))
        (Unitary.toUnits ∘ levelGaugeN (Matrix n n ℂ) L N (m + j) h m)
        (complexLevelAverage L N m j U) c =
      complexLevelAverage L N m j (expField fun l ↦ (B l : Matrix n n ℂ)) c ∧
    gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1))
        (Unitary.toUnits ∘ levelGaugeN (Matrix n n ℂ) L N (m + j) h m)
        (complexLevelAverage L N m j (expField (fun l ↦ (a₀ l : Matrix n n ℂ)) * U)) c =
      complexLevelAverage L N m j (expField (fun l ↦ (((determiningLinks L N m j c).indicator
        (colourConj n (fun l ↦ h l.site) a₀) l : tracelessSubmodule n) : Matrix n n ℂ)) *
          expField fun l ↦ (B l : Matrix n n ℂ)) c := by
  classical
  -- the gauged fields are the comb frame on `𝖣_j(c)`
  obtain ⟨hX1, hX2⟩ := gaugeTransform_expField_mul_eq_frame hU hB a₀
  obtain ⟨hcY, hdY'⟩ := complexLevelAverage_congr m j hX2
  obtain ⟨hcZ, hdZ'⟩ := complexLevelAverage_congr m j hX1
  -- the definedness of the actual iterates
  have hdU := (complexLevelAverageDefined_gaugeTransform_unitary_iff m j h).1 (hdZ'.2 hdZ)
  have hdA := (complexLevelAverageDefined_gaugeTransform_unitary_iff m j h).1 (hdY'.2 hdY)
  -- the relative product is conjugated by a unitary
  have hvU := (complexLevelAverage_gaugeTransform_unitary m j h hdU).2
  have hvA := (complexLevelAverage_gaugeTransform_unitary m j h hdA).2
  refine ⟨hdU, hdA, ?_, hvU.symm.trans hcZ, hvA.symm.trans hcY⟩
  rw [← hcY, ← hcZ, hvA, hvU]
  simp only [gaugeTransform_apply, Function.comp_apply, map_inv]
  group

/-- **A unit conjugated by unitaries into a unitary is unitary**: if `u x v⁻¹ = y` with `u, v`
unitary and `y` unitary, then `x = u⁻¹ y v` is unitary. -/
theorem coe_mem_unitary_of_toUnits_mul_mul_inv {A : Type*} [Monoid A] [StarMul A]
    {u v : unitary A} {x y : Aˣ} (h : Unitary.toUnits u * x * (Unitary.toUnits v)⁻¹ = y)
    (hy : (y : A) ∈ unitary A) : (x : A) ∈ unitary A := by
  have e : x = (Unitary.toUnits u)⁻¹ * y * Unitary.toUnits v := by
    rw [← h]
    group
  rw [e, Units.val_mul, Units.val_mul, ← map_inv, Unitary.val_toUnits_apply,
    Unitary.val_toUnits_apply]
  exact mul_mem (mul_mem (SetLike.coe_mem _) hy) (SetLike.coe_mem _)

/-- **Proposition I-27-78 (I-27-82)** (YM3_main.tex @5d883a6, L38786–38820; three directions,
`#n ≤ 3` (YM3's `G = SU(2)`), `L ≥ 2`, `N ≥ 3`), at the source's hypotheses on the endpoint
double-block tower of a coarse bond `c` of level `m` ("a local supremum in this assertion is taken
on that tower"): for a real (special unitary) base `U₀` on the level `m + j` whose plaquettes in
the box of the pair of blocks `B^j(c₋) ∪ B^j(c₊)` are within `a_plain L^{-2j}` of `1`
(`ϖ(U₀) ≤ a_plain L^{-2j}`) and a perturbation with `L^j |a₀(l)| ≤ τ` on the links of `𝖣_j(c)`,
`τ < c_plain`: the complex iterates of `U₀` and of `e^{ia₀} U₀` are defined at `c`, the relative
product `𝓜^j(e^{ia₀} U₀)(c) (𝓜^j U₀)(c)⁻¹` is within `C_Q τ/2` of `1` (L38816–38818), and
`|(1/i) log[𝓜^j(e^{ia₀} U₀)(c) (𝓜^j U₀)(c)⁻¹]| ≤ C_Q τ` (I-27-82); "real for real `a₀`" (L38797,
L38819–38820): `𝓜^j U₀(c)` is unitary, and so is `𝓜^j(e^{ia₀} U₀)(c)` when `a₀` is Hermitian on
`𝖣_j(c)` (the comb frame `e^{iã} e^{iB}` is then unitary and the complex branch keeps unitary
fields near the identity unitary, `complexLevelAverage_frame`). The constants are the
constructed `a_plain`, `c_plain`, `C_Q = 8 (1 + C_v) ≥ 8` (`PlainAverageConstants`). Proof: the comb
gauge of `U₀` on the tower (`exists_form_combGauge_eq_expField`) puts the base and the
perturbation in the comb frame on `𝖣_j(c)` (`plainAverage_relative_eq_frame`), where (I-27-82) is
`plainAverage_frame`; the conjugation by a unitary preserves the distance to `1` and the norm of
the logarithm. -/
theorem plainAverage_relative_bound (hN : 3 ≤ N) (hd : Fintype.card ι = 3)
    (hn : Fintype.card n < 4) (hL : 2 ≤ L) (m j : ℕ)
    {U₀ : LatticeLink (ι → ZMod (towerSize L N (m + j))) ι → Matrix.specialUnitaryGroup n ℂ}
    {U : LatticeLink (ι → ZMod (towerSize L N (m + j))) ι → (Matrix n n ℂ)ˣ}
    (hU : ∀ l, U l = Unitary.toUnits (Matrix.specialUnitaryGroup.toUnitary (U₀ l)))
    {c : LatticeLink (ι → ZMod (towerSize L N m)) ι}
    (hϖ : ∀ p : LatticePlaquette (ι → ℤ) ι,
      p.site ∈ integerBox (blockBoxLow (L ^ j) c.site)
        (blockBoxHigh (L ^ j) c.site c.dir (L ^ j)) →
      p.site + Pi.single p.dir1 1 + Pi.single p.dir2 1 ∈
        integerBox (blockBoxLow (L ^ j) c.site) (blockBoxHigh (L ^ j) c.site c.dir (L ^ j)) →
        ‖((plaquetteHolonomy (Pi.single · 1)
          (fun l ↦ Matrix.specialUnitaryGroup.toUnitary (U₀ l))
          ⟨ZMod.torusCast (towerSize L N (m + j)) p.site, p.dir1, p.dir2, p.dir1_lt_dir2⟩ :
            unitary (Matrix n n ℂ)) : Matrix n n ℂ) - 1‖ ≤
          plainAverageCurvatureRadius (Fintype.card ι) L / (L : ℝ) ^ (2 * j))
    {a₀ : Form ι n (ι → ZMod (towerSize L N (m + j)))} {τ : ℝ}
    (hτ : ∀ l ∈ determiningLinks L N m j c, (L : ℝ) ^ j * ‖a₀ l‖ ≤ τ)
    (hτc : τ < plainAveragePerturbationRadius (Fintype.card ι) L) :
    complexLevelAverageDefined (Matrix n n ℂ) L N m j U c ∧
    complexLevelAverageDefined (Matrix n n ℂ) L N m j
      (expField (fun l ↦ (a₀ l : Matrix n n ℂ)) * U) c ∧
    ‖((complexLevelAverage L N m j (expField (fun l ↦ (a₀ l : Matrix n n ℂ)) * U) c *
        (complexLevelAverage L N m j U c)⁻¹ : (Matrix n n ℂ)ˣ) : Matrix n n ℂ) - 1‖ ≤
      plainAverageConstant (Fintype.card ι) L * τ / 2 ∧
    ‖(-Complex.I) • seriesLog ℂ (((complexLevelAverage L N m j
      (expField (fun l ↦ (a₀ l : Matrix n n ℂ)) * U) c *
        (complexLevelAverage L N m j U c)⁻¹ : (Matrix n n ℂ)ˣ) : Matrix n n ℂ))‖ ≤
      plainAverageConstant (Fintype.card ι) L * τ ∧
    ((complexLevelAverage L N m j U c : (Matrix n n ℂ)ˣ) : Matrix n n ℂ) ∈
      unitary (Matrix n n ℂ) ∧
    ((∀ l ∈ determiningLinks L N m j c, IsSelfAdjoint (a₀ l : Matrix n n ℂ)) →
      ((complexLevelAverage L N m j (expField (fun l ↦ (a₀ l : Matrix n n ℂ)) * U) c :
        (Matrix n n ℂ)ˣ) : Matrix n n ℂ) ∈ unitary (Matrix n n ℂ)) := by
  classical
  have hL0 : (0 : ℝ) < L := Nat.cast_pos.2 (NeZero.pos L)
  have hLj : (0 : ℝ) < (L : ℝ) ^ j := by positivity
  have hτ0 : 0 ≤ τ :=
    le_trans (by positivity) (hτ _ (levelEmbedN_link_mem_determiningLinks m j c))
  have hα := plainAverageCurvatureRadius_pos (Fintype.card ι) L
  have hα4 : 4 * plainAverageCurvatureRadius (Fintype.card ι) L ≤ 1 / 4 := by
    have h1 : plainAverageCurvatureRadius (Fintype.card ι) L ≤
        straighteningRadius (Fintype.card ι) L / 64 := min_le_left _ _
    have h2 := (straighteningRadius_le_min (Fintype.card ι) L).1.trans
      (averageLogRadius_le (Fintype.card ι) L)
    linarith
  -- the comb frame
  obtain ⟨B, hB, hBeq, hBu⟩ := exists_form_combGauge_eq_expField hN hd hn hα.le hα4 hϖ
  obtain ⟨h, hhd⟩ : ∃ h : (ι → ZMod (towerSize L N (m + j))) → unitary (Matrix n n ℂ),
      h = combGauge Finset.univ.toList
        (ZMod.torusCast (towerSize L N (m + j)) (blockCentreLift (L ^ j) c.site))
        (fun l ↦ Matrix.specialUnitaryGroup.toUnitary (U₀ l)) := ⟨_, rfl⟩
  rw [← hhd] at hBeq
  have ha : ‖(determiningLinks L N m j c).indicator (colourConj n (fun l ↦ h l.site) a₀)‖ ≤
      ((L : ℝ) ^ j)⁻¹ * τ := by
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun l ↦ ?_
    by_cases hl : l ∈ determiningLinks L N m j c
    · rw [Set.indicator_of_mem hl, colourConj_apply, norm_tracelessConj_unitary,
        le_inv_mul_iff₀ hLj]
      exact hτ l hl
    · rw [Set.indicator_of_notMem hl, norm_zero]
      positivity
  obtain ⟨hdefY, hdefZ, hR, hunitY, -⟩ := plainAverage_frame L hn hL N m j hB ha hτ0 hτc
  obtain ⟨-, -, -, hunitZ, -⟩ := plainAverage_frame L hn hL N m j hB (a := 0)
    (by rw [norm_zero]; exact mul_nonneg (by positivity) hτ0) hτ0 hτc
  obtain ⟨hdU, hdA, hrel, hcovU, hcovA⟩ :=
    plainAverage_relative_eq_frame hU hBeq a₀ (hdefY c) (hdefZ c)
  -- the bounds
  obtain ⟨g, hgd⟩ : ∃ g : unitary (Matrix n n ℂ),
      g = (levelGaugeN (Matrix n n ℂ) L N (m + j) h m c.site)⁻¹ := ⟨_, rfl⟩
  rw [← hgd] at hrel
  obtain ⟨X, hXd⟩ : ∃ X : (Matrix n n ℂ)ˣ, X = complexLevelAverage L N m j
      (expField (fun l ↦ (((determiningLinks L N m j c).indicator
        (colourConj n (fun l ↦ h l.site) a₀) l : tracelessSubmodule n) : Matrix n n ℂ)) *
          expField fun l ↦ (B l : Matrix n n ℂ)) c *
        (complexLevelAverage L N m j (expField fun l ↦ (B l : Matrix n n ℂ)) c)⁻¹ := ⟨_, rfl⟩
  rw [← hXd] at hrel
  have hX := hR c
  rw [← hXd] at hX
  have hCQ0 := plainAverageConstant_pos (Fintype.card ι) L
  have hτCQ : plainAverageConstant (Fintype.card ι) L * τ ≤ 1 := by
    have h1 := mul_le_mul_of_nonneg_right
      (hτc.le.trans (plainAveragePerturbationRadius_le_inv _ L)) hCQ0.le
    rw [inv_mul_cancel₀ hCQ0.ne'] at h1
    linarith
  have hlt : ‖(X : Matrix n n ℂ) - 1‖ < 1 := by linarith
  have hconj : ((Unitary.toUnits g * X * (Unitary.toUnits g)⁻¹ : (Matrix n n ℂ)ˣ) :
      Matrix n n ℂ) = ((Unitary.toUnits g : (Matrix n n ℂ)ˣ) : Matrix n n ℂ) * (X : Matrix n n ℂ) *
        (((Unitary.toUnits g)⁻¹ : (Matrix n n ℂ)ˣ) : Matrix n n ℂ) := by
    rw [Units.val_mul, Units.val_mul]
  refine ⟨hdU, hdA, ?_, ?_, ?_, fun hreal ↦ ?_⟩
  · rw [hrel, hconj, norm_coe_toUnits_mul_mul_inv_sub_one]
    exact hX
  · rw [hrel, hconj, seriesLog_units_conj (𝕂 := ℂ)]
    have hs : (-Complex.I) • (((Unitary.toUnits g : (Matrix n n ℂ)ˣ) : Matrix n n ℂ) *
        seriesLog ℂ (X : Matrix n n ℂ) *
          (((Unitary.toUnits g)⁻¹ : (Matrix n n ℂ)ˣ) : Matrix n n ℂ)) =
        (g : Matrix n n ℂ) * ((-Complex.I) • seriesLog ℂ (X : Matrix n n ℂ)) *
          ((star g : unitary (Matrix n n ℂ)) : Matrix n n ℂ) := by
      change (-Complex.I) • ((g : Matrix n n ℂ) * seriesLog ℂ (X : Matrix n n ℂ) *
          ((star g : unitary (Matrix n n ℂ)) : Matrix n n ℂ)) = _
      rw [mul_smul_comm, smul_mul_assoc]
    rw [hs, CStarRing.norm_mul_coe_unitary, CStarRing.norm_coe_unitary_mul, norm_smul, norm_neg,
      Complex.norm_I, one_mul]
    refine (norm_seriesLog_le hlt).trans ?_
    rw [div_le_iff₀ (by linarith)]
    have h1 : plainAverageConstant (Fintype.card ι) L * τ * (1 / 2) ≤
        plainAverageConstant (Fintype.card ι) L * τ * (1 - ‖(X : Matrix n n ℂ) - 1‖) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    linarith
  -- the reality clause (L38797, L38819–38820): the comb frame is unitary
  · have h1 : (expField fun l ↦ (((0 : Form ι n (ι → ZMod (towerSize L N (m + j)))) l :
        tracelessSubmodule n) : Matrix n n ℂ)) = 1 := by
      funext l
      refine Units.ext ?_
      simp [coe_expField]
    rw [h1, one_mul] at hunitZ
    simp only [gaugeTransform_apply, Function.comp_apply] at hcovU
    exact coe_mem_unitary_of_toUnits_mul_mul_inv hcovU (hunitZ hBu c)
  · have hYu : ∀ l, (((expField (fun l ↦ (((determiningLinks L N m j c).indicator
        (colourConj n (fun l ↦ h l.site) a₀) l : tracelessSubmodule n) : Matrix n n ℂ)) *
          expField fun l ↦ (B l : Matrix n n ℂ)) l : (Matrix n n ℂ)ˣ) : Matrix n n ℂ) ∈
            unitary (Matrix n n ℂ) := by
      intro l
      rw [Pi.mul_apply, Units.val_mul]
      refine mul_mem ?_ (hBu l)
      rw [coe_expField]
      have hsa : IsSelfAdjoint (((determiningLinks L N m j c).indicator
          (colourConj n (fun l ↦ h l.site) a₀) l : tracelessSubmodule n) : Matrix n n ℂ) := by
        by_cases hl : l ∈ determiningLinks L N m j c
        · rw [Set.indicator_of_mem hl, colourConj_apply, coe_tracelessConj_apply]
          obtain ⟨u, hu⟩ : ∃ u : (Matrix n n ℂ)ˣ, u = Unitary.toUnits (h l.site) := ⟨_, rfl⟩
          have hinv : (↑u⁻¹ : Matrix n n ℂ) = star (u : Matrix n n ℂ) :=
            Units.inv_eq_of_mul_eq_one_left (by
              rw [hu, Unitary.val_toUnits_apply]
              exact Unitary.star_mul_self_of_mem (h l.site).2)
          change IsSelfAdjoint (((Unitary.toUnits (h l.site) : (Matrix n n ℂ)ˣ) :
            Matrix n n ℂ) * ((a₀ l : Matrix n n ℂ) * Ring.inverse
              ((Unitary.toUnits (h l.site) : (Matrix n n ℂ)ˣ) : Matrix n n ℂ)))
          rw [← hu, Ring.inverse_unit, hinv, ← mul_assoc]
          exact (hreal l hl).conjugate _
        · rw [Set.indicator_of_notMem hl, ZeroMemClass.coe_zero]
          exact IsSelfAdjoint.zero _
      exact (selfAdjoint.expUnitary ⟨_, hsa⟩).2
    simp only [gaugeTransform_apply, Function.comp_apply] at hcovA
    exact coe_mem_unitary_of_toUnits_mul_mul_inv hcovA (hunitY hYu c)


omit [Nonempty n] in
/-- The coordinates of `1_D Ad(g) a` (`colourConj` restricted to a set of links) are holomorphic
functions of the form `a`. -/
theorem analyticAt_coe_indicator_colourConj {N' : ℕ} [NeZero N']
    (D : Set (LatticeLink (ι → ZMod N') ι)) (g : (ι → ZMod N') → unitary (Matrix n n ℂ))
    (p : Form ι n (ι → ZMod N')) (l : LatticeLink (ι → ZMod N') ι) :
    AnalyticAt ℂ (fun a : Form ι n (ι → ZMod N') ↦
      ((D.indicator (colourConj n (fun l ↦ g l.site) a) l : tracelessSubmodule n) :
        Matrix n n ℂ)) p := by
  classical
  by_cases hl : l ∈ D
  · simp only [Set.indicator_of_mem hl, colourConj_apply, coe_tracelessConj_apply]
    exact analyticAt_const.mul ((analyticAt_coe_apply l p).mul analyticAt_const)
  · simp only [Set.indicator_of_notMem hl, ZeroMemClass.coe_zero]
    exact analyticAt_const

/-- **The comb-frame logarithm is holomorphic** in the perturbation: if the complex iterates of
`e^{iã} e^{iB}`, `ã = 1_{𝖣_j(c)} Ad(h) a₀`, are defined at every link and the relative product at
`c` is within `1` of `1`, then `a ↦ u (1/i) log[𝓜^j(e^{iã(a)} e^{iB})(c) 𝓜^j(e^{iB})(c)⁻¹] u⁻¹` is
holomorphic at `a₀` (`analyticAt_coe_complexLevelAverage`, the series logarithm on the ball). -/
theorem analyticAt_frame_log {m j : ℕ} (c : LatticeLink (ι → ZMod (towerSize L N m)) ι)
    (h : (ι → ZMod (towerSize L N (m + j))) → unitary (Matrix n n ℂ))
    (B a₀ : Form ι n (ι → ZMod (towerSize L N (m + j)))) (u : (Matrix n n ℂ)ˣ)
    (hdef : ∀ c', complexLevelAverageDefined (Matrix n n ℂ) L N m j
      (expField (fun l ↦ (((determiningLinks L N m j c).indicator
        (colourConj n (fun l ↦ h l.site) a₀) l : tracelessSubmodule n) : Matrix n n ℂ)) *
          expField fun l ↦ (B l : Matrix n n ℂ)) c')
    (hball : ‖((complexLevelAverage L N m j
      (expField (fun l ↦ (((determiningLinks L N m j c).indicator
        (colourConj n (fun l ↦ h l.site) a₀) l : tracelessSubmodule n) : Matrix n n ℂ)) *
          expField fun l ↦ (B l : Matrix n n ℂ)) c : (Matrix n n ℂ)ˣ) : Matrix n n ℂ) *
      (((complexLevelAverage L N m j (expField fun l ↦ (B l : Matrix n n ℂ)) c)⁻¹ :
        (Matrix n n ℂ)ˣ) : Matrix n n ℂ) - 1‖ < 1) :
    AnalyticAt ℂ (fun a : Form ι n (ι → ZMod (towerSize L N (m + j))) ↦
      (u : Matrix n n ℂ) * ((-Complex.I) • seriesLog ℂ (((complexLevelAverage L N m j
        (expField (fun l ↦ (((determiningLinks L N m j c).indicator
          (colourConj n (fun l ↦ h l.site) a) l : tracelessSubmodule n) : Matrix n n ℂ)) *
            expField fun l ↦ (B l : Matrix n n ℂ)) c : (Matrix n n ℂ)ˣ) : Matrix n n ℂ) *
          (((complexLevelAverage L N m j (expField fun l ↦ (B l : Matrix n n ℂ)) c)⁻¹ :
            (Matrix n n ℂ)ˣ) : Matrix n n ℂ))) * ((u⁻¹ : (Matrix n n ℂ)ˣ) : Matrix n n ℂ)) a₀ := by
  have hG : ∀ l, AnalyticAt ℂ (fun a : Form ι n (ι → ZMod (towerSize L N (m + j))) ↦
      ((expField (fun l ↦ (((determiningLinks L N m j c).indicator
        (colourConj n (fun l ↦ h l.site) a) l : tracelessSubmodule n) : Matrix n n ℂ)) *
          expField fun l ↦ (B l : Matrix n n ℂ)) l : Matrix n n ℂ)) a₀ := fun l ↦ by
    have h1 := (analyticAt_coe_expField_of _ (fun l' ↦ analyticAt_coe_indicator_colourConj
      (determiningLinks L N m j c) h a₀ l') l).fun_mul
      (analyticAt_const (v := ((expField (fun l ↦ (B l : Matrix n n ℂ)) l : (Matrix n n ℂ)ˣ) :
        Matrix n n ℂ)))
    simpa only [Pi.mul_apply, Units.val_mul] using h1
  have hM := analyticAt_coe_complexLevelAverage (L := L) (N := N) m j _ hG hdef c
  have hlog := (analyticOnNhd_seriesLog ℂ _
    (by rw [Metric.mem_ball, dist_eq_norm]; exact hball)).comp (hM.fun_mul analyticAt_const)
  exact (analyticAt_const.fun_mul (hlog.fun_const_smul (c := -Complex.I))).fun_mul
    analyticAt_const

/-- **Holomorphy in `a₀`** (YM3 L38796–38797, L38819–38820: "The averages and logarithm are
holomorphic in `a₀` … The factorization also proves holomorphy"): under the hypotheses of
`plainAverage_relative_bound`, the map `a ↦ (1/i) log[𝓜^j(e^{ia} U₀)(c) (𝓜^j U₀)(c)⁻¹]` is
holomorphic at `a₀`. On the open set of perturbations whose local supremum is `< τ'`
(`τ < τ' < c_plain`) it is the conjugate by `h_j(c₋)⁻¹` of the comb-frame logarithm at the linear
image `1_{𝖣_j(c)} Ad(h) a` (`plainAverage_relative_eq_frame`), whose complex iterates are defined
at every link (`plainAverage_frame`) and hence holomorphic (`analyticAt_coe_complexLevelAverage`);
the series logarithm is holomorphic on `‖X - 1‖ < 1`. -/
theorem analyticAt_plainAverage_log (hN : 3 ≤ N) (hd : Fintype.card ι = 3)
    (hn : Fintype.card n < 4) (hL : 2 ≤ L) (m j : ℕ)
    {U₀ : LatticeLink (ι → ZMod (towerSize L N (m + j))) ι → Matrix.specialUnitaryGroup n ℂ}
    {U : LatticeLink (ι → ZMod (towerSize L N (m + j))) ι → (Matrix n n ℂ)ˣ}
    (hU : ∀ l, U l = Unitary.toUnits (Matrix.specialUnitaryGroup.toUnitary (U₀ l)))
    {c : LatticeLink (ι → ZMod (towerSize L N m)) ι}
    (hϖ : ∀ p : LatticePlaquette (ι → ℤ) ι,
      p.site ∈ integerBox (blockBoxLow (L ^ j) c.site)
        (blockBoxHigh (L ^ j) c.site c.dir (L ^ j)) →
      p.site + Pi.single p.dir1 1 + Pi.single p.dir2 1 ∈
        integerBox (blockBoxLow (L ^ j) c.site) (blockBoxHigh (L ^ j) c.site c.dir (L ^ j)) →
        ‖((plaquetteHolonomy (Pi.single · 1)
          (fun l ↦ Matrix.specialUnitaryGroup.toUnitary (U₀ l))
          ⟨ZMod.torusCast (towerSize L N (m + j)) p.site, p.dir1, p.dir2, p.dir1_lt_dir2⟩ :
            unitary (Matrix n n ℂ)) : Matrix n n ℂ) - 1‖ ≤
          plainAverageCurvatureRadius (Fintype.card ι) L / (L : ℝ) ^ (2 * j))
    {a₀ : Form ι n (ι → ZMod (towerSize L N (m + j)))} {τ : ℝ}
    (hτ : ∀ l ∈ determiningLinks L N m j c, (L : ℝ) ^ j * ‖a₀ l‖ ≤ τ)
    (hτc : τ < plainAveragePerturbationRadius (Fintype.card ι) L) :
    AnalyticAt ℂ (fun a : Form ι n (ι → ZMod (towerSize L N (m + j))) ↦
      (-Complex.I) • seriesLog ℂ (((complexLevelAverage L N m j
        (expField (fun l ↦ (a l : Matrix n n ℂ)) * U) c *
          (complexLevelAverage L N m j U c)⁻¹ : (Matrix n n ℂ)ˣ) : Matrix n n ℂ))) a₀ := by
  classical
  have hL0 : (0 : ℝ) < L := Nat.cast_pos.2 (NeZero.pos L)
  have hLj : (0 : ℝ) < (L : ℝ) ^ j := by positivity
  have hτ0 : 0 ≤ τ :=
    le_trans (by positivity) (hτ _ (levelEmbedN_link_mem_determiningLinks m j c))
  have hα := plainAverageCurvatureRadius_pos (Fintype.card ι) L
  have hα4 : 4 * plainAverageCurvatureRadius (Fintype.card ι) L ≤ 1 / 4 := by
    have h1 : plainAverageCurvatureRadius (Fintype.card ι) L ≤
        straighteningRadius (Fintype.card ι) L / 64 := min_le_left _ _
    have h2 := (straighteningRadius_le_min (Fintype.card ι) L).1.trans
      (averageLogRadius_le (Fintype.card ι) L)
    linarith
  -- the comb frame
  obtain ⟨B, hB, hBeq, -⟩ := exists_form_combGauge_eq_expField hN hd hn hα.le hα4 hϖ
  obtain ⟨h, hhd⟩ : ∃ h : (ι → ZMod (towerSize L N (m + j))) → unitary (Matrix n n ℂ),
      h = combGauge Finset.univ.toList
        (ZMod.torusCast (towerSize L N (m + j)) (blockCentreLift (L ^ j) c.site))
        (fun l ↦ Matrix.specialUnitaryGroup.toUnitary (U₀ l)) := ⟨_, rfl⟩
  rw [← hhd] at hBeq
  -- a radius `τ < τ' < c_plain`
  obtain ⟨τ', hτ'd⟩ : ∃ τ', τ' = (τ + plainAveragePerturbationRadius (Fintype.card ι) L) / 2 :=
    ⟨_, rfl⟩
  have hττ' : τ < τ' := by rw [hτ'd]; linarith
  have hτ'c : τ' < plainAveragePerturbationRadius (Fintype.card ι) L := by rw [hτ'd]; linarith
  have hTn (a : Form ι n (ι → ZMod (towerSize L N (m + j))))
      (ha : ∀ l ∈ determiningLinks L N m j c, (L : ℝ) ^ j * ‖a l‖ ≤ τ') :
      ‖(determiningLinks L N m j c).indicator (colourConj n (fun l ↦ h l.site) a)‖ ≤
        ((L : ℝ) ^ j)⁻¹ * τ' := by
    have hτ'0 : 0 ≤ τ' := by linarith
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun l ↦ ?_
    by_cases hl : l ∈ determiningLinks L N m j c
    · rw [Set.indicator_of_mem hl, colourConj_apply, norm_tracelessConj_unitary,
        le_inv_mul_iff₀ hLj]
      exact ha l hl
    · rw [Set.indicator_of_notMem hl, norm_zero]
      positivity
  obtain ⟨hdefY0, hdefZ, hR0, -⟩ := plainAverage_frame L hn hL N m j hB
    (hTn a₀ fun l hl ↦ (hτ l hl).trans hττ'.le) (by linarith) hτ'c
  -- the neighbourhood of `a₀`
  have hV : (⋂ l ∈ determiningLinks L N m j c,
      {a : Form ι n (ι → ZMod (towerSize L N (m + j))) | (L : ℝ) ^ j * ‖a l‖ < τ'}) ∈ 𝓝 a₀ := by
    refine IsOpen.mem_nhds ((Set.toFinite _).isOpen_biInter fun l _ ↦ isOpen_lt
      (continuous_const.mul (continuous_apply l).norm) continuous_const) ?_
    exact Set.mem_iInter₂.2 fun l hl ↦ (hτ l hl).trans_lt hττ'
  -- the identity near `a₀`
  have heq : (fun a : Form ι n (ι → ZMod (towerSize L N (m + j))) ↦
      (-Complex.I) • seriesLog ℂ (((complexLevelAverage L N m j
        (expField (fun l ↦ (a l : Matrix n n ℂ)) * U) c *
          (complexLevelAverage L N m j U c)⁻¹ : (Matrix n n ℂ)ˣ) : Matrix n n ℂ))) =ᶠ[𝓝 a₀]
      fun a ↦ ((Unitary.toUnits (levelGaugeN (Matrix n n ℂ) L N (m + j) h m c.site)⁻¹ :
          (Matrix n n ℂ)ˣ) : Matrix n n ℂ) *
        ((-Complex.I) • seriesLog ℂ (((complexLevelAverage L N m j
          (expField (fun l ↦ (((determiningLinks L N m j c).indicator
            (colourConj n (fun l ↦ h l.site) a) l : tracelessSubmodule n) : Matrix n n ℂ)) *
              expField fun l ↦ (B l : Matrix n n ℂ)) c : (Matrix n n ℂ)ˣ) : Matrix n n ℂ) *
            (((complexLevelAverage L N m j (expField fun l ↦ (B l : Matrix n n ℂ)) c)⁻¹ :
              (Matrix n n ℂ)ˣ) : Matrix n n ℂ))) *
        (((Unitary.toUnits (levelGaugeN (Matrix n n ℂ) L N (m + j) h m c.site)⁻¹)⁻¹ :
          (Matrix n n ℂ)ˣ) : Matrix n n ℂ) := by
    filter_upwards [hV] with a ha
    have ha' : ∀ l ∈ determiningLinks L N m j c, (L : ℝ) ^ j * ‖a l‖ ≤ τ' :=
      fun l hl ↦ (Set.mem_iInter₂.1 ha l hl).le
    obtain ⟨hdY, -, -, -⟩ := plainAverage_frame L hn hL N m j hB (hTn a ha') (by linarith)
      hτ'c
    obtain ⟨-, -, hrel, -⟩ := plainAverage_relative_eq_frame hU hBeq a (hdY c) (hdefZ c)
    rw [hrel]
    simp only [Units.val_mul]
    rw [seriesLog_units_conj (𝕂 := ℂ), mul_smul_comm, smul_mul_assoc]
  have hCQ0 := plainAverageConstant_pos (Fintype.card ι) L
  have hτCQ : plainAverageConstant (Fintype.card ι) L * τ' ≤ 1 := by
    have h1 := mul_le_mul_of_nonneg_right
      (hτ'c.le.trans (plainAveragePerturbationRadius_le_inv _ L)) hCQ0.le
    rw [inv_mul_cancel₀ hCQ0.ne'] at h1
    linarith
  have hXa := hR0 c
  rw [Units.val_mul] at hXa
  exact (analyticAt_frame_log c h B a₀
    (Unitary.toUnits (levelGaugeN (Matrix n n ℂ) L N (m + j) h m c.site)⁻¹) hdefY0
    (by linarith)).congr heq.symm

/-- **The complex iterate at a non-flat real base is covariant under a complex gauge near the
identity** (YM3 L2556–2562: "Gauge covariance and cancellation of the factors at internal vertices
give `(𝓜^n(U^v))(Γ_{z,x}) = v(z) (𝓜^n U)(Γ_{z,x}) v(x)⁻¹`", here at complex data near a real base;
L38806–38812 and I-3-55 for complex gauges along `𝓜^j`; three directions, `#n ≤ 3`, `L ≥ 2`,
`N ≥ 3`): under the hypotheses of `plainAverage_relative_bound` with `2 τ < c_plain`, for a complex
gauge `v` within `e^s - 1` of `1` (with its inverse) on the blocks `B^j(c₋) ∪ B^j(c₊)`,
`0 ≤ s`, `8 s ≤ r_st`, the `j`-fold complex average of `(e^{ia₀} U₀)^v` is defined at `c` and
`𝓜^j((e^{ia₀} U₀)^v)(c) = v(x₋) 𝓜^j(e^{ia₀} U₀)(c) v(x₊)⁻¹`, `x_±` the iterated block centres of
`c_±` (`levelEmbedN`). Proof: in the comb frame `h` of `U₀` (`exists_form_combGauge_eq_expField`)
`e^{ia₀} U₀ = (e^{iã} e^{iB})^{h⁻¹}` on `𝖣_j(c)` (`gaugeTransform_expField_mul_eq_frame`), and
`v h⁻¹ = h⁻¹ w` for `w = h v h⁻¹`, as close to `1` as `v` (a unitary conjugation,
`norm_coe_toUnits_mul_mul_inv_sub_one`); the frame iterate is covariant under `w`
(`complexLevelAverage_gaugeTransform_frame`, the gauge set to `1` off the blocks; the room for `w`
is the budget at `2 τ`) and the iterates are covariant under the unitary `h⁻¹`
(`complexLevelAverage_gaugeTransform_unitary`). -/
theorem complexLevelAverage_gaugeTransform_expField_mul (hN : 3 ≤ N) (hd : Fintype.card ι = 3)
    (hn : Fintype.card n < 4) (hL : 2 ≤ L) (m j : ℕ)
    {U₀ : LatticeLink (ι → ZMod (towerSize L N (m + j))) ι → Matrix.specialUnitaryGroup n ℂ}
    {U : LatticeLink (ι → ZMod (towerSize L N (m + j))) ι → (Matrix n n ℂ)ˣ}
    (hU : ∀ l, U l = Unitary.toUnits (Matrix.specialUnitaryGroup.toUnitary (U₀ l)))
    {c : LatticeLink (ι → ZMod (towerSize L N m)) ι}
    (hϖ : ∀ p : LatticePlaquette (ι → ℤ) ι,
      p.site ∈ integerBox (blockBoxLow (L ^ j) c.site)
        (blockBoxHigh (L ^ j) c.site c.dir (L ^ j)) →
      p.site + Pi.single p.dir1 1 + Pi.single p.dir2 1 ∈
        integerBox (blockBoxLow (L ^ j) c.site) (blockBoxHigh (L ^ j) c.site c.dir (L ^ j)) →
        ‖((plaquetteHolonomy (Pi.single · 1)
          (fun l ↦ Matrix.specialUnitaryGroup.toUnitary (U₀ l))
          ⟨ZMod.torusCast (towerSize L N (m + j)) p.site, p.dir1, p.dir2, p.dir1_lt_dir2⟩ :
            unitary (Matrix n n ℂ)) : Matrix n n ℂ) - 1‖ ≤
          plainAverageCurvatureRadius (Fintype.card ι) L / (L : ℝ) ^ (2 * j))
    {a₀ : Form ι n (ι → ZMod (towerSize L N (m + j)))} {τ : ℝ}
    (hτ : ∀ l ∈ determiningLinks L N m j c, (L : ℝ) ^ j * ‖a₀ l‖ ≤ τ)
    (hτc : 2 * τ < plainAveragePerturbationRadius (Fintype.card ι) L)
    {v : (ι → ZMod (towerSize L N (m + j))) → (Matrix n n ℂ)ˣ} {s : ℝ} (hs : 0 ≤ s)
    (hv : ∀ y, (towerIndex L N (m + j) m y = c.site ∨
        towerIndex L N (m + j) m y = c.site + Pi.single c.dir 1) →
      ‖(v y : Matrix n n ℂ) - 1‖ ≤ Real.exp s - 1 ∧
        ‖(↑(v y)⁻¹ : Matrix n n ℂ) - 1‖ ≤ Real.exp s - 1)
    (hsr : 8 * s ≤ straighteningRadius (Fintype.card ι) L) :
    complexLevelAverageDefined (Matrix n n ℂ) L N m j
        (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) v
          (expField (fun l ↦ (a₀ l : Matrix n n ℂ)) * U)) c ∧
      complexLevelAverage L N m j
          (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) v
            (expField (fun l ↦ (a₀ l : Matrix n n ℂ)) * U)) c =
        gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1))
          (fun y ↦ v (levelEmbedN L N (m + j) m y))
          (complexLevelAverage L N m j (expField (fun l ↦ (a₀ l : Matrix n n ℂ)) * U)) c := by
  classical
  have hL0 : (0 : ℝ) < L := Nat.cast_pos.2 (NeZero.pos L)
  have hLj : (0 : ℝ) < (L : ℝ) ^ j := by positivity
  have hτ0 : 0 ≤ τ :=
    le_trans (by positivity) (hτ _ (levelEmbedN_link_mem_determiningLinks m j c))
  have hτc' : τ < plainAveragePerturbationRadius (Fintype.card ι) L := by
    have := plainAveragePerturbationRadius_pos (Fintype.card ι) L
    linarith
  have hα := plainAverageCurvatureRadius_pos (Fintype.card ι) L
  have hα4 : 4 * plainAverageCurvatureRadius (Fintype.card ι) L ≤ 1 / 4 := by
    have h1 : plainAverageCurvatureRadius (Fintype.card ι) L ≤
        straighteningRadius (Fintype.card ι) L / 64 := min_le_left _ _
    have h2 := (straighteningRadius_le_min (Fintype.card ι) L).1.trans
      (averageLogRadius_le (Fintype.card ι) L)
    linarith
  -- the comb frame
  obtain ⟨B, hB, hBeq, -⟩ := exists_form_combGauge_eq_expField hN hd hn hα.le hα4 hϖ
  obtain ⟨h, hhd⟩ : ∃ h : (ι → ZMod (towerSize L N (m + j))) → unitary (Matrix n n ℂ),
      h = combGauge Finset.univ.toList
        (ZMod.torusCast (towerSize L N (m + j)) (blockCentreLift (L ^ j) c.site))
        (fun l ↦ Matrix.specialUnitaryGroup.toUnitary (U₀ l)) := ⟨_, rfl⟩
  rw [← hhd] at hBeq
  have ha : ‖(determiningLinks L N m j c).indicator (colourConj n (fun l ↦ h l.site) a₀)‖ ≤
      ((L : ℝ) ^ j)⁻¹ * τ := by
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun l ↦ ?_
    by_cases hl : l ∈ determiningLinks L N m j c
    · rw [Set.indicator_of_mem hl, colourConj_apply, norm_tracelessConj_unitary,
        le_inv_mul_iff₀ hLj]
      exact hτ l hl
    · rw [Set.indicator_of_notMem hl, norm_zero]
      positivity
  obtain ⟨-, hX2⟩ := gaugeTransform_expField_mul_eq_frame hU hBeq a₀
  obtain ⟨Y, hYd⟩ : ∃ Y : LatticeLink (ι → ZMod (towerSize L N (m + j))) ι → (Matrix n n ℂ)ˣ,
      Y = expField (fun l ↦ (((determiningLinks L N m j c).indicator
        (colourConj n (fun l ↦ h l.site) a₀) l : tracelessSubmodule n) : Matrix n n ℂ)) *
          expField fun l ↦ (B l : Matrix n n ℂ) := ⟨_, rfl⟩
  rw [← hYd] at hX2
  -- the budgets of the frame (`plainAverage_frame`), at `τ` and at `2 τ`
  obtain ⟨S, hSd⟩ : ∃ S, S = ((L : ℝ) ^ j)⁻¹ * ∑ i ∈ range j, (L : ℝ) ^ i := ⟨_, rfl⟩
  have hS0 : 0 ≤ S := by
    rw [hSd]
    have : 0 ≤ ∑ i ∈ range j, (L : ℝ) ^ i := sum_nonneg fun i _ ↦ by positivity
    positivity
  have hS : S ≤ 2 / L := by
    rw [hSd]
    calc ((L : ℝ) ^ j)⁻¹ * ∑ i ∈ range j, (L : ℝ) ^ i
        ≤ ((L : ℝ) ^ j)⁻¹ * (2 / L * (L : ℝ) ^ j) :=
          mul_le_mul_of_nonneg_left (sum_range_pow_le_of_two_le L hL j) (by positivity)
      _ = 2 / L := by field_simp
  have hθS (X : ℝ) : X * ((L : ℝ) ^ j)⁻¹ * ∑ i ∈ range j, (L : ℝ) ^ i = X * S := by
    rw [hSd, mul_assoc]
  obtain ⟨hdom, -, hbβ, hba, hbg, -⟩ :=
    plainAverage_budgets (Fintype.card ι) L hS0 hS hτ0 hτc'
  obtain ⟨-, -, -, -, -, hbw2, -⟩ :=
    plainAverage_budgets (Fintype.card ι) L hS0 hS (by linarith : (0 : ℝ) ≤ 2 * τ) hτc
  have hθk : ((L : ℝ) ^ j)⁻¹ * (L : ℝ) ^ j ≤ 1 := by rw [inv_mul_cancel₀ hLj.ne']
  have hα16 : (0 : ℝ) ≤ 16 * plainAverageCurvatureRadius (Fintype.card ι) L := by linarith
  have hbws : 4 * (s + straighteningKappa (Fintype.card ι) L * (4 * τ) * S) ≤
      straighteningRadius (Fintype.card ι) L := by
    linarith
  have hbv : 4 * (s + 0 + straighteningKappa (Fintype.card ι) L * (4 * τ) * S) ≤
      straighteningRadius (Fintype.card ι) L := by
    linarith
  -- the gauge set to `1` off the blocks, and its conjugate by the comb frame
  obtain ⟨v', hv'd⟩ : ∃ v' : (ι → ZMod (towerSize L N (m + j))) → (Matrix n n ℂ)ˣ,
      v' = fun y ↦ if towerIndex L N (m + j) m y = c.site ∨
        towerIndex L N (m + j) m y = c.site + Pi.single c.dir 1 then v y else 1 := ⟨_, rfl⟩
  have hv'1 (y : ι → ZMod (towerSize L N (m + j))) :
      ‖(v' y : Matrix n n ℂ) - 1‖ ≤ Real.exp s - 1 ∧
        ‖(↑(v' y)⁻¹ : Matrix n n ℂ) - 1‖ ≤ Real.exp s - 1 := by
    rw [hv'd]
    by_cases hy : towerIndex L N (m + j) m y = c.site ∨
        towerIndex L N (m + j) m y = c.site + Pi.single c.dir 1
    · simp only [hy, ↓reduceIte]
      exact hv y hy
    · simp only [hy, ↓reduceIte, inv_one, Units.val_one, sub_self, norm_zero, sub_nonneg,
        and_self]
      exact Real.one_le_exp hs
  obtain ⟨w, hwd⟩ : ∃ w : (ι → ZMod (towerSize L N (m + j))) → (Matrix n n ℂ)ˣ,
      w = fun y ↦ Unitary.toUnits (h y) * v' y * (Unitary.toUnits (h y))⁻¹ := ⟨_, rfl⟩
  have hw1 (y : ι → ZMod (towerSize L N (m + j))) :
      ‖(w y : Matrix n n ℂ) - 1‖ ≤ Real.exp s - 1 ∧
        ‖(↑(w y)⁻¹ : Matrix n n ℂ) - 1‖ ≤ Real.exp s - 1 := by
    have e : (w y)⁻¹ = Unitary.toUnits (h y) * (v' y)⁻¹ * (Unitary.toUnits (h y))⁻¹ := by
      rw [hwd]
      group
    refine ⟨?_, ?_⟩
    · rw [hwd, Units.val_mul, Units.val_mul, norm_coe_toUnits_mul_mul_inv_sub_one]
      exact (hv'1 y).1
    · rw [e, Units.val_mul, Units.val_mul, norm_coe_toUnits_mul_mul_inv_sub_one]
      exact (hv'1 y).2
  have h1g (y : ι → ZMod (towerSize L N (m + j))) :
      ‖(((1 : (ι → ZMod (towerSize L N (m + j))) → (Matrix n n ℂ)ˣ) y : (Matrix n n ℂ)ˣ) :
        Matrix n n ℂ) - 1‖ ≤ Real.exp 0 - 1 ∧
      ‖(↑((1 : (ι → ZMod (towerSize L N (m + j))) → (Matrix n n ℂ)ˣ) y)⁻¹ : Matrix n n ℂ) - 1‖ ≤
        Real.exp 0 - 1 := by
    simp
  -- the frame iterates: definedness and covariance under `w`
  have hdefY := (plainAverage_frame L hn hL N m j hB ha hτ0 hτc').1 c
  rw [← hYd] at hdefY
  have hdefYw := (complexLevelAverage_frame L hn N m rfl rfl rfl rfl hα16 hτ0 (by linarith) j
    ((L : ℝ) ^ j)⁻¹ (16 * plainAverageCurvatureRadius (Fintype.card ι) L) 0 τ 0 s 0 _ B w 1
    (by positivity) hθk hα16 hB (by rw [Real.exp_zero, mul_one]) (by rw [hθS]; exact hbβ) hτ0
    ha (by rw [Real.exp_zero, mul_one]) (by rw [hθS]; exact hba) hs le_rfl hw1 h1g
    (by rw [hθS]; exact hbg) (by rw [hθS]; exact hbws)).1 c
  have hcov := complexLevelAverage_gaugeTransform_frame L hn N m rfl rfl rfl rfl hα16 hτ0
    (by linarith) j ((L : ℝ) ^ j)⁻¹ (16 * plainAverageCurvatureRadius (Fintype.card ι) L) 0 τ 0
    0 0 s _ B 1 1 w (by positivity) hθk hα16 hB (by rw [Real.exp_zero, mul_one])
    (by rw [hθS]; exact hbβ) hτ0 ha (by rw [Real.exp_zero, mul_one]) (by rw [hθS]; exact hba)
    le_rfl le_rfl hs h1g h1g hw1 (by rw [hθS]; exact hbg) (by rw [hθS]; exact hbv) c
  have hone : ∀ X : LatticeLink (ι → ZMod (towerSize L N (m + j))) ι → (Matrix n n ℂ)ˣ,
      gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1))
        ((1 : (ι → ZMod (towerSize L N (m + j))) → (Matrix n n ℂ)ˣ) * 1) X = X := fun X ↦ by
    rw [mul_one, gaugeTransform_one]
  rw [hone, ← hYd] at hcov
  rw [mul_one, ← hYd] at hdefYw
  -- back to `e^{ia₀} U` and `v`: on `𝖣_j(c)` the fields are frame fields gauged by `h⁻¹`
  have hX : ∀ l ∈ determiningLinks L N m j c, (expField (fun l ↦ (a₀ l : Matrix n n ℂ)) * U) l =
      gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1))
        (Unitary.toUnits ∘ h⁻¹) Y l := by
    intro l hl
    have e := hX2 l hl
    rw [gaugeTransform_apply] at e
    rw [gaugeTransform_apply, ← e]
    simp only [Function.comp_apply, Pi.inv_apply, map_inv]
    group
  have hXv : ∀ l ∈ determiningLinks L N m j c,
      gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) v
        (expField (fun l ↦ (a₀ l : Matrix n n ℂ)) * U) l =
      gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1))
        (Unitary.toUnits ∘ h⁻¹)
        (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) w Y) l := by
    intro l hl
    obtain ⟨h1, h2⟩ := mem_determiningLinks.1 hl
    have e1 : v l.site = v' l.site := by
      rw [hv'd]
      simp only [h1, ↓reduceIte]
    have e2 : v (LatticeLink.target (Pi.single · 1) l) =
        v' (LatticeLink.target (Pi.single · 1) l) := by
      rw [hv'd]
      simp only [LatticeLink.target, h2, ↓reduceIte]
    rw [gaugeTransform_apply, e1, e2, hX l hl]
    simp only [gaugeTransform_apply, Function.comp_apply, Pi.inv_apply, map_inv, hwd]
    group
  obtain ⟨hcX, -⟩ := complexLevelAverage_congr (A := Matrix n n ℂ) m j hX
  obtain ⟨hcXv, hdXv⟩ := complexLevelAverage_congr (A := Matrix n n ℂ) m j hXv
  obtain ⟨-, hcovY⟩ := complexLevelAverage_gaugeTransform_unitary m j h⁻¹ hdefY
  obtain ⟨hdYw, hcovYw⟩ := complexLevelAverage_gaugeTransform_unitary m j h⁻¹ hdefYw
  have he1 : v' (levelEmbedN L N (m + j) m c.site) = v (levelEmbedN L N (m + j) m c.site) := by
    rw [hv'd]
    simp only [towerIndex_levelEmbedN (Nat.le_add_right m j), true_or, ↓reduceIte]
  have he2 : v' (levelEmbedN L N (m + j) m (c.site + Pi.single c.dir 1)) =
      v (levelEmbedN L N (m + j) m (c.site + Pi.single c.dir 1)) := by
    rw [hv'd]
    simp only [towerIndex_levelEmbedN (Nat.le_add_right m j), or_true, ↓reduceIte]
  refine ⟨hdXv.2 hdYw, ?_⟩
  rw [hcXv, hcovYw, gaugeTransform_apply, hcov]
  simp only [gaugeTransform_apply]
  rw [hcX, hcovY]
  simp only [gaugeTransform_apply, Function.comp_apply, LatticeLink.target,
    levelGaugeN_eq _ (Nat.le_add_right m j), Pi.inv_apply, map_inv, hwd, he1, he2]
  group

/-- **The complex iterate at a non-flat real base is covariant under a complex gauge near the
real gauges** (YM3 L2556–2562 at complex data; `complexLevelAverage_gaugeTransform_expField_mul`
and I-3-55): under its hypotheses, for a gauge `g = h₀ v` with `h₀` unitary (any real gauge) and
`v` within `e^s - 1` of `1` on the blocks `B^j(c₋) ∪ B^j(c₊)`, the `j`-fold complex average of
`(e^{ia₀} U₀)^g` is defined at `c` and `𝓜^j((e^{ia₀} U₀)^g)(c) = g(x₋) 𝓜^j(e^{ia₀} U₀)(c) g(x₊)⁻¹`
(`g^{h₀ v} = (g^v)^{h₀}`, `complexLevelAverage_gaugeTransform_unitary`). -/
theorem complexLevelAverage_gaugeTransform_unitary_mul_expField_mul (hN : 3 ≤ N)
    (hd : Fintype.card ι = 3) (hn : Fintype.card n < 4) (hL : 2 ≤ L) (m j : ℕ)
    {U₀ : LatticeLink (ι → ZMod (towerSize L N (m + j))) ι → Matrix.specialUnitaryGroup n ℂ}
    {U : LatticeLink (ι → ZMod (towerSize L N (m + j))) ι → (Matrix n n ℂ)ˣ}
    (hU : ∀ l, U l = Unitary.toUnits (Matrix.specialUnitaryGroup.toUnitary (U₀ l)))
    {c : LatticeLink (ι → ZMod (towerSize L N m)) ι}
    (hϖ : ∀ p : LatticePlaquette (ι → ℤ) ι,
      p.site ∈ integerBox (blockBoxLow (L ^ j) c.site)
        (blockBoxHigh (L ^ j) c.site c.dir (L ^ j)) →
      p.site + Pi.single p.dir1 1 + Pi.single p.dir2 1 ∈
        integerBox (blockBoxLow (L ^ j) c.site) (blockBoxHigh (L ^ j) c.site c.dir (L ^ j)) →
        ‖((plaquetteHolonomy (Pi.single · 1)
          (fun l ↦ Matrix.specialUnitaryGroup.toUnitary (U₀ l))
          ⟨ZMod.torusCast (towerSize L N (m + j)) p.site, p.dir1, p.dir2, p.dir1_lt_dir2⟩ :
            unitary (Matrix n n ℂ)) : Matrix n n ℂ) - 1‖ ≤
          plainAverageCurvatureRadius (Fintype.card ι) L / (L : ℝ) ^ (2 * j))
    {a₀ : Form ι n (ι → ZMod (towerSize L N (m + j)))} {τ : ℝ}
    (hτ : ∀ l ∈ determiningLinks L N m j c, (L : ℝ) ^ j * ‖a₀ l‖ ≤ τ)
    (hτc : 2 * τ < plainAveragePerturbationRadius (Fintype.card ι) L)
    (h₀ : (ι → ZMod (towerSize L N (m + j))) → unitary (Matrix n n ℂ))
    {v : (ι → ZMod (towerSize L N (m + j))) → (Matrix n n ℂ)ˣ} {s : ℝ} (hs : 0 ≤ s)
    (hv : ∀ y, (towerIndex L N (m + j) m y = c.site ∨
        towerIndex L N (m + j) m y = c.site + Pi.single c.dir 1) →
      ‖(v y : Matrix n n ℂ) - 1‖ ≤ Real.exp s - 1 ∧
        ‖(↑(v y)⁻¹ : Matrix n n ℂ) - 1‖ ≤ Real.exp s - 1)
    (hsr : 8 * s ≤ straighteningRadius (Fintype.card ι) L) :
    complexLevelAverageDefined (Matrix n n ℂ) L N m j
        (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1))
          ((Unitary.toUnits ∘ h₀) * v) (expField (fun l ↦ (a₀ l : Matrix n n ℂ)) * U)) c ∧
      complexLevelAverage L N m j
          (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1))
            ((Unitary.toUnits ∘ h₀) * v) (expField (fun l ↦ (a₀ l : Matrix n n ℂ)) * U)) c =
        gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1))
          (fun y ↦ ((Unitary.toUnits ∘ h₀) * v) (levelEmbedN L N (m + j) m y))
          (complexLevelAverage L N m j (expField (fun l ↦ (a₀ l : Matrix n n ℂ)) * U)) c := by
  obtain ⟨hd₁, hc₁⟩ :=
    complexLevelAverage_gaugeTransform_expField_mul hN hd hn hL m j hU hϖ hτ hτc hs hv hsr
  obtain ⟨hd₂, hc₂⟩ := complexLevelAverage_gaugeTransform_unitary m j h₀ hd₁
  rw [gaugeTransform_mul]
  refine ⟨hd₂, ?_⟩
  rw [hc₂, gaugeTransform_apply, hc₁]
  simp only [gaugeTransform_apply, Function.comp_apply, Pi.mul_apply,
    levelGaugeN_eq _ (Nat.le_add_right m j), mul_inv_rev]
  group

end Source

end LatticeGauge.LargeField
