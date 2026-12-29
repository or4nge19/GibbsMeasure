/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.Complex.PeriodicContourShift
public import GibbsMeasure.Model.LatticeGauge.Abelian.LineFourierSystem

/-!
# The covering reconstruction kernel `H^∞` and its exponential decay

For the straight-line reconstruction of block side `n` (fine spacing `η = 1/n`), the kernel
symbol `K_{μν}(p; x) = ∑_m e^{i q_m · x} h_{μν}(p, m)` (`lineLandauKernelSymbol`, `q_m = p + 2π m`,
`m ∈ blockOffsets n`, `h = lineLandauSymbol`) defines the kernel on the covering lattice

  `H^∞_{μν}(x) = (2π)^{-d} ∫_{[-π, π]^d} K_{μν}(p; x) dp`   (`lineCoveringKernel`),

QED3 `31a47c5`, L5082–5087, for `x ∈ η ℤ^ι`. The coefficients `h_{μν}(p, m)` are the source's:
`lineLandauMinimizer_one_planeWave_eq_candidate` (Proposition `prop:fourier-block-solution`) and
`lineLandauSymbol_eq` identify them with `U^* V^*_μ Λ_{μν} / D + d_μ U^* ω_ν / D²` at every alias,
and the zero alias is the pole-free form of `lineLandauSymbol_zero_alias_regularization`
(Proposition `prop:zero-alias-regularization`).

## Main statements

* `fineLapSymbol_ne_zero_of_abs_re_eq_pi`: `D ≠ 0` on the faces `|Re w_σ| = π` of the contour
  region.
* `lineLandau_strip_regular_of_bound`, `lineLandau_seam_regular_of_bound`: on the printed strip
  `|Im w_τ| < g = c / (16 B)` of `prop:uniform-analytic-alias-bounds`, over `|Re w_τ| ≤ π`, the
  symbols are analytic with `N_μ, N_G, Π ≠ 0`, and `D ≠ 0` at both ends of a seam step.
* `lineLandauKernelSymbol_seam_of_bound`, `lineLandauDiffKernelSymbol_seam_of_bound`: the face
  cancellation `K(w + 2π e_σ; x) = K(w; x)` at `Re w_σ = -π` for `x ∈ η ℤ^ι` (the alias box is
  permuted modulo `n` and every summand is `2π n`-periodic in the alias point).
* `norm_inv_two_pi_pow_mul_integral_le_of_seam`: the contour shift over `[-π, π]^ι` across the
  seam bounds `(2π)^{-d} ∫ F` by the supremum of `F` on the shifted contour
  (`Complex.norm_integral_pi_Icc_le_of_seam`).
* `covering_reconstruction_locality`: QED3 `31a47c5`, Proposition
  `prop:covering-reconstruction-locality` (L5097–5116) at the printed rate `γ_H = g / 2`.
-/

@[expose] public section

open Finset Function Complex MeasureTheory
open scoped Real Interval

namespace LatticeGauge.Abelian

variable {ι : Type*} [Fintype ι] [LinearOrder ι]

variable (n : ℕ) in
/-- **The covering reconstruction kernel** (QED3 `31a47c5`, L5082–5087):
`H^∞_{μν}(x) = (2π)^{-d} ∫_{[-π, π]^d} K_{μν}(p; x) dp` with the kernel symbol
`K_{μν}(p; x) = ∑_{m ∈ blockOffsets n} e^{i (p + 2π m) · x} h_{μν}(p, m)`
(`lineLandauKernelSymbol`), `d = #ι`. The source evaluates it at `x ∈ η ℤ^ι`, `η = 1/n`. -/
noncomputable def lineCoveringKernel (x : ι → ℝ) (μ ν : ι) : ℂ :=
  ((2 * π : ℂ) ^ Fintype.card ι)⁻¹ *
    ∫ p in Set.univ.pi fun _ : ι ↦ Set.Icc (-π) π,
      lineLandauKernelSymbol n (fun σ ↦ (p σ : ℂ)) x μ ν

/-! ### The denominators on the contour region -/

omit [LinearOrder ι] in
/-- **`D ≠ 0` on the seam faces of the contour region**: for `n ≠ 0`, at `w` with `|Re w_τ| ≤ π`,
`∑_τ (Im w_τ)² < 1` and `|Re w_σ| = π` for one `σ`, `Re D(w) ≥ 4 - 4 ∑_τ (Im w_τ)² > 0`
(`re_fineSineSymbol_sq_ge` with `a = 2/π` on `[0, π/2]`). -/
theorem fineLapSymbol_ne_zero_of_abs_re_eq_pi {n : ℕ} (hn : n ≠ 0) {w : ι → ℂ}
    (hre : ∀ τ, |(w τ).re| ≤ π) (him : ∑ τ, (w τ).im ^ 2 < 1) {σ : ι} (hσ : |(w σ).re| = π) :
    fineLapSymbol n w ≠ 0 := by
  have hn1 : (1 : ℝ) ≤ n := Nat.one_le_cast.2 (Nat.pos_of_ne_zero hn)
  have hπ := Real.pi_pos
  have hτ : ∀ τ, (2 / π) ^ 2 * (w τ).re ^ 2 - 4 * (w τ).im ^ 2 ≤
      (fineSineSymbol n (w τ) ^ 2).re := fun τ ↦ by
    have him1 : (w τ).im ^ 2 ≤ 1 :=
      (single_le_sum (fun τ _ ↦ sq_nonneg ((w τ).im)) (mem_univ τ)).trans him.le
    refine re_fineSineSymbol_sq_ge hn (by positivity) (fun x hx0 hx1 ↦ Real.mul_le_sin hx0 hx1)
      ((hre τ).trans (by nlinarith)) ?_
    exact ((sq_le_one_iff_abs_le_one _).1 him1).trans (by linarith)
  have h1 : (2 / π) ^ 2 * (w σ).re ^ 2 ≤ ∑ τ, (2 / π) ^ 2 * (w τ).re ^ 2 :=
    single_le_sum (f := fun τ ↦ (2 / π) ^ 2 * (w τ).re ^ 2) (fun τ _ ↦ by positivity)
      (mem_univ σ)
  have h2 : (2 / π) ^ 2 * (w σ).re ^ 2 = 4 := by
    rw [← sq_abs ((w σ).re), hσ, div_pow, div_mul_cancel₀ _ (pow_ne_zero 2 hπ.ne')]
    norm_num
  have hsum : 4 - 4 * ∑ τ, (w τ).im ^ 2 ≤ (fineLapSymbol n w).re := by
    calc 4 - 4 * ∑ τ, (w τ).im ^ 2
        ≤ ∑ τ, ((2 / π) ^ 2 * (w τ).re ^ 2 - 4 * (w τ).im ^ 2) := by
          have h3 : ∑ τ, 4 * (w τ).im ^ 2 = 4 * ∑ τ, (w τ).im ^ 2 := by rw [mul_sum]
          rw [sum_sub_distrib]
          linarith
      _ ≤ ∑ τ, (fineSineSymbol n (w τ) ^ 2).re := sum_le_sum fun τ _ ↦ hτ τ
      _ = (fineLapSymbol n w).re := by rw [fineLapSymbol, re_sum]
  intro h0
  rw [h0, zero_re] at hsum
  linarith

/-- **Regularity on the printed strip over `|Re| ≤ π`** (odd `n`, `d ≤ 3`): for every common
bound `B ≥ 1` of `N_μ, N_G, Π` on the rectangle and `w` with `|Re w_τ| ≤ π`,
`|Im w_τ| < g = c / (16 B)`: `N_μ, N_G, Π ≠ 0`, every `h_{μν}(·, m)` is analytic at `w`
(`uniform_analytic_alias_bounds_of_bound`), and `D(w) ≠ 0` when some `|Re w_σ| = π`. -/
theorem lineLandau_strip_regular_of_bound (hd : Fintype.card ι ≤ 3) {B : ℝ} (hB1 : 1 ≤ B)
    (hB : ∀ n : ℕ, Odd n → ∀ p : ι → ℂ, (∀ τ, |(p τ).re| < 5 * π / 4) →
      (∀ τ, |(p τ).im| < 1 / 4) →
        (∀ μ, ‖aliasN n p μ‖ ≤ B) ∧ ‖aliasNG n p‖ ≤ B ∧ ‖aliasPi n p‖ ≤ B)
    {n : ℕ} (hn : Odd n) {w : ι → ℂ} (hwr : ∀ τ, |(w τ).re| ≤ π)
    (hwi : ∀ τ, |(w τ).im| < (Real.sin (5 * π / 8) / (5 * π / 8)) ^
      ((2 * Fintype.card ι + 2) * Fintype.card ι) / (16 * B)) :
    (∀ τ, aliasN n w τ ≠ 0) ∧ aliasNG n w ≠ 0 ∧ aliasPi n w ≠ 0 ∧
      (∀ m ∈ blockOffsets (ι := ι) n, ∀ μ ν,
        AnalyticAt ℂ (fun q ↦ lineLandauSymbol n q m μ ν) w) ∧
      ∀ σ, |(w σ).re| = π → fineLapSymbol n w ≠ 0 := by
  have hθ : (0 : ℝ) < 5 * π / 8 := by positivity
  obtain ⟨hN, hG, hP, han⟩ := uniform_analytic_alias_bounds_of_bound hd hB1 hB hn
    (fun τ ↦ (hwr τ).trans_lt (by linarith [Real.pi_gt_three])) hwi
  set κ : ℝ := Real.sin (5 * π / 8) / (5 * π / 8) with hκ
  set c : ℝ := κ ^ ((2 * Fintype.card ι + 2) * Fintype.card ι) with hc
  have hκ0 : 0 < κ := div_pos (Real.sin_pos_of_pos_of_lt_pi hθ (by linarith [Real.pi_pos])) hθ
  have hκ1 : κ ≤ 1 := by rw [hκ, div_le_one hθ]; exact Real.sin_le hθ.le
  have hc0 : 0 < c := by positivity
  have hc1 : c ≤ 1 := pow_le_one₀ hκ0.le hκ1
  have hg : c / (16 * B) ≤ 1 / 16 := by rw [div_le_iff₀ (by positivity)]; nlinarith
  have hc2 : 0 < c / 2 := by positivity
  refine ⟨fun τ ↦ norm_pos_iff.1 (hc2.trans_le (hN τ)), norm_pos_iff.1 (hc2.trans_le hG),
    norm_pos_iff.1 (hc2.trans_le hP), han, fun σ hσ ↦ ?_⟩
  have h1 : ∀ τ, (w τ).im ^ 2 ≤ (1 / 16) ^ 2 := fun τ ↦ by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) ((hwi τ).le.trans hg) 2
  have hd' : (Fintype.card ι : ℝ) ≤ 3 := by exact_mod_cast hd
  refine fineLapSymbol_ne_zero_of_abs_re_eq_pi hn.pos.ne' hwr ?_ hσ
  calc ∑ τ, (w τ).im ^ 2 ≤ ∑ _τ : ι, ((1 : ℝ) / 16) ^ 2 := sum_le_sum fun τ _ ↦ h1 τ
    _ = Fintype.card ι * ((1 : ℝ) / 16) ^ 2 := by rw [sum_const, card_univ, nsmul_eq_mul]
    _ < 1 := by nlinarith

/-- **Both ends of a seam step on the printed strip**: for `w` as in
`lineLandau_strip_regular_of_bound` with `Re w_σ = -π`, the point `w + 2π e_σ` lies in the same
region and `D ≠ 0` at both. -/
theorem lineLandau_seam_regular_of_bound (hd : Fintype.card ι ≤ 3) {B : ℝ} (hB1 : 1 ≤ B)
    (hB : ∀ n : ℕ, Odd n → ∀ p : ι → ℂ, (∀ τ, |(p τ).re| < 5 * π / 4) →
      (∀ τ, |(p τ).im| < 1 / 4) →
        (∀ μ, ‖aliasN n p μ‖ ≤ B) ∧ ‖aliasNG n p‖ ≤ B ∧ ‖aliasPi n p‖ ≤ B)
    {n : ℕ} (hn : Odd n) {w : ι → ℂ} (hwr : ∀ τ, |(w τ).re| ≤ π)
    (hwi : ∀ τ, |(w τ).im| < (Real.sin (5 * π / 8) / (5 * π / 8)) ^
      ((2 * Fintype.card ι + 2) * Fintype.card ι) / (16 * B)) {σ : ι}
    (hσ : (w σ).re = -π) :
    (∀ τ, |(update w σ (w σ + 2 * π) τ).re| ≤ π) ∧
      (∀ τ, |(update w σ (w σ + 2 * π) τ).im| < (Real.sin (5 * π / 8) / (5 * π / 8)) ^
      ((2 * Fintype.card ι + 2) * Fintype.card ι) / (16 * B)) ∧
      fineLapSymbol n w ≠ 0 ∧ fineLapSymbol n (update w σ (w σ + 2 * π)) ≠ 0 := by
  have hre : (update w σ (w σ + 2 * π) σ).re = (w σ).re + 2 * π := by simp
  have hπ : |(update w σ (w σ + 2 * π) σ).re| = π := by
    rw [hre, hσ, show -π + 2 * π = π by ring, abs_of_pos Real.pi_pos]
  have hwr' : ∀ τ, |(update w σ (w σ + 2 * π) τ).re| ≤ π := fun τ ↦ by
    rcases eq_or_ne τ σ with rfl | hτ
    · exact hπ.le
    · rw [update_of_ne hτ]; exact hwr τ
  have hwi' : ∀ τ, |(update w σ (w σ + 2 * π) τ).im| < (Real.sin (5 * π / 8) / (5 * π / 8)) ^
      ((2 * Fintype.card ι + 2) * Fintype.card ι) / (16 * B) := fun τ ↦ by
    rcases eq_or_ne τ σ with rfl | hτ
    · simpa using hwi τ
    · rw [update_of_ne hτ]; exact hwi τ
  refine ⟨hwr', hwi', (lineLandau_strip_regular_of_bound hd hB1 hB hn hwr hwi).2.2.2.2 σ ?_,
    (lineLandau_strip_regular_of_bound hd hB1 hB hn hwr' hwi').2.2.2.2 σ hπ⟩
  rw [hσ, abs_neg, abs_of_pos Real.pi_pos]

/-! ### Face cancellation and holomorphy on the contour region -/

/-- **Face cancellation for the kernel symbol** (QED3 `31a47c5`, proof of
`prop:covering-reconstruction-locality`, L5119–5135): on the printed strip over `|Re w_τ| ≤ π`,
at `Re w_σ = -π` and for `x ∈ η ℤ^ι`, `K(w + 2π e_σ; x) = K(w; x)`
(`lineLandauKernelSymbol_update_add_two_pi`). -/
theorem lineLandauKernelSymbol_seam_of_bound (hd : Fintype.card ι ≤ 3) {B : ℝ} (hB1 : 1 ≤ B)
    (hB : ∀ n : ℕ, Odd n → ∀ p : ι → ℂ, (∀ τ, |(p τ).re| < 5 * π / 4) →
      (∀ τ, |(p τ).im| < 1 / 4) →
        (∀ μ, ‖aliasN n p μ‖ ≤ B) ∧ ‖aliasNG n p‖ ≤ B ∧ ‖aliasPi n p‖ ≤ B)
    {n : ℕ} (hn : Odd n) {x : ι → ℝ} (hx : ∀ τ, ∃ k : ℤ, (n : ℝ) * x τ = k) {w : ι → ℂ}
    (hwr : ∀ τ, |(w τ).re| ≤ π)
    (hwi : ∀ τ, |(w τ).im| < (Real.sin (5 * π / 8) / (5 * π / 8)) ^
      ((2 * Fintype.card ι + 2) * Fintype.card ι) / (16 * B)) {σ : ι}
    (hσ : (w σ).re = -π) (μ ν : ι) :
    lineLandauKernelSymbol n (update w σ (w σ + 2 * π)) x μ ν =
      lineLandauKernelSymbol n w x μ ν := by
  obtain ⟨hwr', hwi', hD, hD'⟩ := lineLandau_seam_regular_of_bound hd hB1 hB hn hwr hwi hσ
  obtain ⟨hN, hG, hP, -, -⟩ := lineLandau_strip_regular_of_bound hd hB1 hB hn hwr hwi
  obtain ⟨hN', hG', hP', -, -⟩ := lineLandau_strip_regular_of_bound hd hB1 hB hn hwr' hwi'
  exact lineLandauKernelSymbol_update_add_two_pi hn.pos.ne' hx hD hN hG hP hD' hN' hG' hP' μ ν

/-- **Face cancellation for the derivative kernel symbol**: as
`lineLandauKernelSymbol_seam_of_bound` for `K^∂_l(·; x)` (`lineLandauDiffKernelSymbol`), which
inserts `d_l(q_m)` into every alias. -/
theorem lineLandauDiffKernelSymbol_seam_of_bound (hd : Fintype.card ι ≤ 3) {B : ℝ}
    (hB1 : 1 ≤ B)
    (hB : ∀ n : ℕ, Odd n → ∀ p : ι → ℂ, (∀ τ, |(p τ).re| < 5 * π / 4) →
      (∀ τ, |(p τ).im| < 1 / 4) →
        (∀ μ, ‖aliasN n p μ‖ ≤ B) ∧ ‖aliasNG n p‖ ≤ B ∧ ‖aliasPi n p‖ ≤ B)
    {n : ℕ} (hn : Odd n) {x : ι → ℝ} (hx : ∀ τ, ∃ k : ℤ, (n : ℝ) * x τ = k) {w : ι → ℂ}
    (hwr : ∀ τ, |(w τ).re| ≤ π)
    (hwi : ∀ τ, |(w τ).im| < (Real.sin (5 * π / 8) / (5 * π / 8)) ^
      ((2 * Fintype.card ι + 2) * Fintype.card ι) / (16 * B)) {σ : ι}
    (hσ : (w σ).re = -π) (l μ ν : ι) :
    lineLandauDiffKernelSymbol n (update w σ (w σ + 2 * π)) x l μ ν =
      lineLandauDiffKernelSymbol n w x l μ ν := by
  obtain ⟨hwr', hwi', hD, hD'⟩ := lineLandau_seam_regular_of_bound hd hB1 hB hn hwr hwi hσ
  obtain ⟨hN, hG, hP, -, -⟩ := lineLandau_strip_regular_of_bound hd hB1 hB hn hwr hwi
  obtain ⟨hN', hG', hP', -, -⟩ := lineLandau_strip_regular_of_bound hd hB1 hB hn hwr' hwi'
  exact lineLandauDiffKernelSymbol_update_add_two_pi hN hG hP hn.pos.ne' hx hD hD' hN' hG' hP'
    l μ ν

/-- The kernel symbol is holomorphic at `w` when every `h_{μν}(·, m)` is analytic there. -/
theorem differentiableAt_lineLandauKernelSymbol_of_analyticAt {n : ℕ} {w : ι → ℂ} {μ ν : ι}
    (hh : ∀ m ∈ blockOffsets (ι := ι) n, AnalyticAt ℂ (fun q ↦ lineLandauSymbol n q m μ ν) w)
    (r : ι → ℝ) : DifferentiableAt ℂ (fun q ↦ lineLandauKernelSymbol n q r μ ν) w := by
  unfold lineLandauKernelSymbol
  refine DifferentiableAt.fun_sum fun m hm ↦ ?_
  have := (hh m hm).differentiableAt
  fun_prop

/-- The derivative kernel symbol is holomorphic at `w` when every `h_{μν}(·, m)` is analytic
there. -/
theorem differentiableAt_lineLandauDiffKernelSymbol_of_analyticAt {n : ℕ} {w : ι → ℂ}
    {μ ν : ι}
    (hh : ∀ m ∈ blockOffsets (ι := ι) n, AnalyticAt ℂ (fun q ↦ lineLandauSymbol n q m μ ν) w)
    (r : ι → ℝ) (l : ι) :
    DifferentiableAt ℂ (fun q ↦ lineLandauDiffKernelSymbol n q r l μ ν) w := by
  unfold lineLandauDiffKernelSymbol
  refine DifferentiableAt.fun_sum fun m hm ↦ ?_
  have := (hh m hm).differentiableAt
  fun_prop

/-! ### Bounds on a shifted contour -/

omit [LinearOrder ι] in
/-- `|e^{i q_m · x}| = e^{-∑_σ Im w_σ x_σ}` for the aliases `q_m = w + 2π m` of `w`. -/
theorem norm_cexp_I_mul_sum_aliasPoint (w : ι → ℂ) (m : ι → ℤ) (x : ι → ℝ) :
    ‖cexp (I * ∑ σ, aliasPoint w m σ * x σ)‖ = Real.exp (-∑ σ, (w σ).im * x σ) := by
  rw [Complex.norm_exp, mul_re, I_re, I_im, zero_mul, one_mul, zero_sub, im_sum]
  simp only [mul_im, ofReal_re, ofReal_im, mul_zero, zero_add, aliasPoint_im]

omit [LinearOrder ι] in
/-- **The increment factor on a shifted contour**: when `|∑_σ Im w_σ z_σ| ≤ 1`,
`|e^{i q_m · z} - 1| ≤ 2 e |z|_∞^α |q_m|_1^α` for `0 ≤ α ≤ 1`. -/
theorem norm_cexp_I_mul_sum_aliasPoint_sub_one_le {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (w : ι → ℂ) (m : ι → ℤ) (z : ι → ℝ) (hwz : |∑ σ, (w σ).im * z σ| ≤ 1) :
    ‖cexp (I * ∑ σ, aliasPoint w m σ * z σ) - 1‖ ≤
      2 * Real.exp 1 * (‖z‖ ^ α * (∑ j, ‖aliasPoint w m j‖) ^ α) := by
  have hre : (I * ∑ σ, aliasPoint w m σ * z σ).re = -∑ σ, (w σ).im * z σ := by
    rw [mul_re, I_re, I_im, zero_mul, one_mul, zero_sub, im_sum]
    simp only [mul_im, ofReal_re, ofReal_im, mul_zero, zero_add, aliasPoint_im]
  have hnorm : ‖I * ∑ σ, aliasPoint w m σ * z σ‖ ≤ ‖z‖ * ∑ j, ‖aliasPoint w m j‖ := by
    rw [norm_mul, norm_I, one_mul, mul_sum]
    refine (norm_sum_le _ _).trans (sum_le_sum fun σ _ ↦ ?_)
    rw [norm_mul, Complex.norm_real, mul_comm]
    exact mul_le_mul_of_nonneg_right (norm_le_pi_norm z σ) (norm_nonneg _)
  refine (norm_exp_sub_one_le_rpow _ hα0 hα1).trans ?_
  calc 2 * Real.exp |(I * ∑ σ, aliasPoint w m σ * z σ).re| *
        ‖I * ∑ σ, aliasPoint w m σ * z σ‖ ^ α
      ≤ 2 * Real.exp 1 * (‖z‖ * ∑ j, ‖aliasPoint w m j‖) ^ α := by
        rw [hre, abs_neg]
        exact mul_le_mul (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 hwz) zero_le_two)
          (Real.rpow_le_rpow (norm_nonneg _) hnorm hα0) (Real.rpow_nonneg (norm_nonneg _) _)
          (by positivity)
    _ = 2 * Real.exp 1 * (‖z‖ ^ α * (∑ j, ‖aliasPoint w m j‖) ^ α) := by
        rw [Real.mul_rpow (norm_nonneg _) (sum_nonneg fun j _ ↦ norm_nonneg _)]

/-- **The kernel symbol on a shifted contour**: `|K(w; x)| ≤ e^{-∑_σ Im w_σ x_σ} S` whenever the
weighted alias sum of `prop:reconstruction-summability` at `w` is at most `S`. -/
theorem norm_lineLandauKernelSymbol_le_of_weight {n : ℕ} (w : ι → ℂ) (x : ι → ℝ) {α S : ℝ}
    {μ ν l : ι}
    (hS : ∑ m ∈ blockOffsets (ι := ι) n, ‖lineLandauSymbol n w m μ ν‖ *
      max (max 1 ‖fineDiffSymbol n (aliasPoint w m l)‖)
        (‖fineDiffSymbol n (aliasPoint w m l)‖ * (∑ j, ‖aliasPoint w m j‖) ^ α) ≤ S) :
    ‖lineLandauKernelSymbol n w x μ ν‖ ≤ Real.exp (-∑ σ, (w σ).im * x σ) * S := by
  have he := (Real.exp_pos (-∑ σ, (w σ).im * x σ)).le
  calc ‖lineLandauKernelSymbol n w x μ ν‖
      ≤ ∑ m ∈ blockOffsets (ι := ι) n, Real.exp (-∑ σ, (w σ).im * x σ) *
          (‖lineLandauSymbol n w m μ ν‖ * max (max 1 ‖fineDiffSymbol n (aliasPoint w m l)‖)
            (‖fineDiffSymbol n (aliasPoint w m l)‖ * (∑ j, ‖aliasPoint w m j‖) ^ α)) := by
        unfold lineLandauKernelSymbol
        refine (norm_sum_le _ _).trans (sum_le_sum fun m _ ↦ ?_)
        rw [norm_mul, norm_cexp_I_mul_sum_aliasPoint]
        exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_right (norm_nonneg _)
          (le_max_of_le_left (le_max_left _ _))) he
    _ ≤ Real.exp (-∑ σ, (w σ).im * x σ) * S := by
        rw [← mul_sum]
        exact mul_le_mul_of_nonneg_left hS he

/-- **The derivative kernel symbol on a shifted contour**: `|K^∂_l(w; x)| ≤ e^{-∑_σ Im w_σ x_σ} S`
under the weighted alias bound at `w` (weight `|d_l(q_m)|`). -/
theorem norm_lineLandauDiffKernelSymbol_le_of_weight {n : ℕ} (w : ι → ℂ) (x : ι → ℝ)
    {α S : ℝ} {μ ν l : ι}
    (hS : ∑ m ∈ blockOffsets (ι := ι) n, ‖lineLandauSymbol n w m μ ν‖ *
      max (max 1 ‖fineDiffSymbol n (aliasPoint w m l)‖)
        (‖fineDiffSymbol n (aliasPoint w m l)‖ * (∑ j, ‖aliasPoint w m j‖) ^ α) ≤ S) :
    ‖lineLandauDiffKernelSymbol n w x l μ ν‖ ≤ Real.exp (-∑ σ, (w σ).im * x σ) * S := by
  have he := (Real.exp_pos (-∑ σ, (w σ).im * x σ)).le
  calc ‖lineLandauDiffKernelSymbol n w x l μ ν‖
      ≤ ∑ m ∈ blockOffsets (ι := ι) n, Real.exp (-∑ σ, (w σ).im * x σ) *
          (‖lineLandauSymbol n w m μ ν‖ * max (max 1 ‖fineDiffSymbol n (aliasPoint w m l)‖)
            (‖fineDiffSymbol n (aliasPoint w m l)‖ * (∑ j, ‖aliasPoint w m j‖) ^ α)) := by
        unfold lineLandauDiffKernelSymbol
        refine (norm_sum_le _ _).trans (sum_le_sum fun m _ ↦ ?_)
        rw [norm_mul, norm_cexp_I_mul_sum_aliasPoint, norm_mul,
          mul_comm ‖fineDiffSymbol n (aliasPoint w m l)‖]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (le_max_of_le_left (le_max_right _ _)) (norm_nonneg _)) he
    _ ≤ Real.exp (-∑ σ, (w σ).im * x σ) * S := by
        rw [← mul_sum]
        exact mul_le_mul_of_nonneg_left hS he

/-- **The Hölder kernel symbol on a shifted contour**: when `|∑_σ Im w_σ z_σ| ≤ 1` and
`0 ≤ α ≤ 1`, `|K^∂_l(w; x + z) - K^∂_l(w; x)| ≤ e^{-∑_σ Im w_σ x_σ} 2 e |z|_∞^α S` under the
weighted alias bound at `w` (weight `|d_l(q_m)| |q_m|_1^α`). -/
theorem norm_lineLandauHolderKernelSymbol_le_of_weight {n : ℕ} (w : ι → ℂ) (x z : ι → ℝ)
    {α S : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) {μ ν l : ι} (hwz : |∑ σ, (w σ).im * z σ| ≤ 1)
    (hS : ∑ m ∈ blockOffsets (ι := ι) n, ‖lineLandauSymbol n w m μ ν‖ *
      max (max 1 ‖fineDiffSymbol n (aliasPoint w m l)‖)
        (‖fineDiffSymbol n (aliasPoint w m l)‖ * (∑ j, ‖aliasPoint w m j‖) ^ α) ≤ S) :
    ‖lineLandauHolderKernelSymbol n w x z l μ ν‖ ≤
      Real.exp (-∑ σ, (w σ).im * x σ) * (2 * Real.exp 1 * ‖z‖ ^ α * S) := by
  have he := (Real.exp_pos (-∑ σ, (w σ).im * x σ)).le
  have hc : 0 ≤ 2 * Real.exp 1 * ‖z‖ ^ α := by positivity
  calc ‖lineLandauHolderKernelSymbol n w x z l μ ν‖
      ≤ ∑ m ∈ blockOffsets (ι := ι) n, Real.exp (-∑ σ, (w σ).im * x σ) *
          (2 * Real.exp 1 * ‖z‖ ^ α * (‖lineLandauSymbol n w m μ ν‖ *
            max (max 1 ‖fineDiffSymbol n (aliasPoint w m l)‖)
              (‖fineDiffSymbol n (aliasPoint w m l)‖ * (∑ j, ‖aliasPoint w m j‖) ^ α))) := by
        unfold lineLandauHolderKernelSymbol
        refine (norm_sum_le _ _).trans (sum_le_sum fun m _ ↦ ?_)
        rw [norm_mul, norm_cexp_I_mul_sum_aliasPoint, norm_mul, norm_mul]
        refine mul_le_mul_of_nonneg_left ?_ he
        have h1 := norm_cexp_I_mul_sum_aliasPoint_sub_one_le hα0 hα1 w m z hwz
        have h2 : ‖fineDiffSymbol n (aliasPoint w m l)‖ * (∑ j, ‖aliasPoint w m j‖) ^ α ≤
            max (max 1 ‖fineDiffSymbol n (aliasPoint w m l)‖)
              (‖fineDiffSymbol n (aliasPoint w m l)‖ * (∑ j, ‖aliasPoint w m j‖) ^ α) :=
          le_max_right _ _
        have hd0 := norm_nonneg (fineDiffSymbol n (aliasPoint w m l))
        have hh0 := norm_nonneg (lineLandauSymbol n w m μ ν)
        calc ‖cexp (I * ∑ σ, aliasPoint w m σ * z σ) - 1‖ *
              (‖fineDiffSymbol n (aliasPoint w m l)‖ * ‖lineLandauSymbol n w m μ ν‖)
            ≤ 2 * Real.exp 1 * (‖z‖ ^ α * (∑ j, ‖aliasPoint w m j‖) ^ α) *
              (‖fineDiffSymbol n (aliasPoint w m l)‖ * ‖lineLandauSymbol n w m μ ν‖) :=
              mul_le_mul_of_nonneg_right h1 (mul_nonneg hd0 hh0)
          _ = 2 * Real.exp 1 * ‖z‖ ^ α * (‖lineLandauSymbol n w m μ ν‖ *
              (‖fineDiffSymbol n (aliasPoint w m l)‖ * (∑ j, ‖aliasPoint w m j‖) ^ α)) := by
              ring
          _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2 hh0) hc
    _ = Real.exp (-∑ σ, (w σ).im * x σ) * (2 * Real.exp 1 * ‖z‖ ^ α *
          ∑ m ∈ blockOffsets (ι := ι) n, ‖lineLandauSymbol n w m μ ν‖ *
            max (max 1 ‖fineDiffSymbol n (aliasPoint w m l)‖)
              (‖fineDiffSymbol n (aliasPoint w m l)‖ * (∑ j, ‖aliasPoint w m j‖) ^ α)) := by
        rw [mul_sum, mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hS hc) he

/-! ### The contour shift over `[-π, π]^ι` -/

/-- **The contour shift over `[-π, π]^ι` across the seam**: for `F` holomorphic on the region
`|Re w_τ| ≤ π`, `Im w_τ` between `0` and `s_τ`, with `F (w + 2π e_σ) = F w` at `Re w_σ = -π`,
and `‖F (p + i s)‖ ≤ M` on the real box, `‖(2π)^{-d} ∫_{[-π, π]^d} F‖ ≤ M`
(`Complex.norm_integral_pi_Icc_le_of_seam`). -/
theorem norm_inv_two_pi_pow_mul_integral_le_of_seam {F : (ι → ℂ) → ℂ} (s : ι → ℝ) {M : ℝ}
    (hd : ∀ w : ι → ℂ, (∀ τ, (w τ).re ∈ Set.Icc (-π) π) →
      (∀ τ, (w τ).im ∈ [[(0 : ℝ), s τ]]) → DifferentiableAt ℂ F w)
    (hseam : ∀ w : ι → ℂ, (∀ τ, (w τ).re ∈ Set.Icc (-π) π) →
      (∀ τ, (w τ).im ∈ [[(0 : ℝ), s τ]]) → ∀ σ, (w σ).re = -π →
        F (update w σ (w σ + 2 * π)) = F w)
    (hM : ∀ p : ι → ℝ, (∀ τ, p τ ∈ Set.Icc (-π) π) →
      ‖F (fun τ ↦ (p τ : ℂ) + (s τ : ℂ) * I)‖ ≤ M) :
    ‖((2 * π : ℂ) ^ Fintype.card ι)⁻¹ *
        ∫ p in Set.univ.pi fun _ : ι ↦ Set.Icc (-π) π, F (fun τ ↦ (p τ : ℂ))‖ ≤ M := by
  have h2π : (π : ℂ) - ((-π : ℝ) : ℂ) = 2 * π := by push_cast; ring
  have h := Complex.norm_integral_pi_Icc_le_of_seam (neg_le_self Real.pi_pos.le) s hd
    (fun w hre him σ hσ ↦ by rw [h2π]; exact hseam w hre him σ hσ) hM
  have hpos : (0 : ℝ) < (2 * π) ^ Fintype.card ι := by positivity
  rw [show π - -π = 2 * π by ring] at h
  have hn2 : ‖(2 * π : ℂ)‖ = 2 * π := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_two]
  rw [norm_mul, norm_inv, norm_pow, hn2, inv_mul_le_iff₀ hpos]
  linarith

omit [LinearOrder ι] in
/-- A function holomorphic at the real points of `[-π, π]^ι` is integrable on that box. -/
theorem integrableOn_pi_Icc_of_differentiableAt {F : (ι → ℂ) → ℂ}
    (hF : ∀ p : ι → ℝ, (∀ τ, p τ ∈ Set.Icc (-π) π) →
      DifferentiableAt ℂ F (fun τ ↦ (p τ : ℂ))) :
    IntegrableOn (fun p : ι → ℝ ↦ F (fun τ ↦ (p τ : ℂ)))
      (Set.univ.pi fun _ ↦ Set.Icc (-π) π) := by
  refine ContinuousOn.integrableOn_compact (isCompact_univ_pi fun _ ↦ isCompact_Icc)
    fun p hp ↦ ?_
  exact ((hF p fun τ ↦ Set.mem_univ_pi.1 hp τ).continuousAt.comp
    (f := fun p : ι → ℝ ↦ fun τ ↦ (p τ : ℂ))
    (continuous_pi fun τ ↦ continuous_ofReal.comp (continuous_apply τ)).continuousAt)
    |>.continuousWithinAt

/-- **The difference of `H^∞` is the integral of the derivative kernel symbol**:
`n (H^∞(x + η e_l) - H^∞(x)) = (2π)^{-d} ∫ K^∂_l(p; x) dp`
(`lineLandauKernelSymbol_add_single_sub`). -/
theorem mul_lineCoveringKernel_add_single_sub {n : ℕ} [NeZero n] {x : ι → ℝ} {l μ ν : ι}
    (h1 : IntegrableOn (fun p : ι → ℝ ↦ lineLandauKernelSymbol n (fun σ ↦ (p σ : ℂ))
      (x + Pi.single l (n : ℝ)⁻¹) μ ν) (Set.univ.pi fun _ ↦ Set.Icc (-π) π))
    (h0 : IntegrableOn (fun p : ι → ℝ ↦ lineLandauKernelSymbol n (fun σ ↦ (p σ : ℂ)) x μ ν)
      (Set.univ.pi fun _ ↦ Set.Icc (-π) π)) :
    (n : ℂ) * (lineCoveringKernel n (x + Pi.single l (n : ℝ)⁻¹) μ ν -
        lineCoveringKernel n x μ ν) =
      ((2 * π : ℂ) ^ Fintype.card ι)⁻¹ * ∫ p in Set.univ.pi fun _ : ι ↦ Set.Icc (-π) π,
        lineLandauDiffKernelSymbol n (fun σ ↦ (p σ : ℂ)) x l μ ν := by
  have hn : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne n)
  rw [lineCoveringKernel, lineCoveringKernel, ← mul_sub, ← integral_sub h1 h0]
  simp only [lineLandauKernelSymbol_add_single_sub]
  rw [integral_const_mul, mul_left_comm, mul_inv_cancel_left₀ hn]

/-- **The Hölder difference of `∂H^∞` is the integral of the Hölder kernel symbol**:
`∂_l H^∞(x + z) - ∂_l H^∞(x) = (2π)^{-d} ∫ (K^∂_l(p; x + z) - K^∂_l(p; x)) dp`. -/
theorem lineCoveringKernel_holder_eq {n : ℕ} [NeZero n] {x z : ι → ℝ} {l μ ν : ι}
    (hK : ∀ r : ι → ℝ, IntegrableOn
      (fun p : ι → ℝ ↦ lineLandauKernelSymbol n (fun σ ↦ (p σ : ℂ)) r μ ν)
      (Set.univ.pi fun _ ↦ Set.Icc (-π) π))
    (hK' : ∀ r : ι → ℝ, IntegrableOn
      (fun p : ι → ℝ ↦ lineLandauDiffKernelSymbol n (fun σ ↦ (p σ : ℂ)) r l μ ν)
      (Set.univ.pi fun _ ↦ Set.Icc (-π) π)) :
    (n : ℂ) * (lineCoveringKernel n (x + z + Pi.single l (n : ℝ)⁻¹) μ ν -
          lineCoveringKernel n (x + z) μ ν) -
        (n : ℂ) * (lineCoveringKernel n (x + Pi.single l (n : ℝ)⁻¹) μ ν -
          lineCoveringKernel n x μ ν) =
      ((2 * π : ℂ) ^ Fintype.card ι)⁻¹ * ∫ p in Set.univ.pi fun _ : ι ↦ Set.Icc (-π) π,
        lineLandauHolderKernelSymbol n (fun σ ↦ (p σ : ℂ)) x z l μ ν := by
  rw [mul_lineCoveringKernel_add_single_sub (hK _) (hK _),
    mul_lineCoveringKernel_add_single_sub (hK _) (hK _), ← mul_sub,
    ← integral_sub (hK' _) (hK' _)]
  simp only [lineLandauHolderKernelSymbol_eq_sub]

/-! ### Decay of `H^∞` -/

/-- **The three bounds on `H^∞` for one common bound and one summability constant** (the proof of
QED3 `31a47c5`, Proposition `prop:covering-reconstruction-locality`, L5119–5171): for odd `n`,
`d ≤ 3`, a common bound `B ≥ 1`, `0 ≤ α ≤ 1` and `S` bounding the weighted alias sums of
`prop:reconstruction-summability` on the strip `|Im p_τ| < g = c / (16 B)`, at every `x ∈ η ℤ^ι`
(`η = 1/n`), with `γ_H = g / 2`: `|H^∞(x)| + |∂_l H^∞(x)| ≤ 2 S e^{-γ_H |x|_1}` and, for
`z ∈ η ℤ^ι` with `|z|_∞ ≤ 1`, `|∂_l H^∞(x + z) - ∂_l H^∞(x)| ≤ 2 e S |z|_∞^α e^{-γ_H |x|_1}`.
Every coordinate of `[-π, π]^ι` is moved to `Im = γ_H sgn x_τ`; the faces cancel by
`lineLandauKernelSymbol_seam_of_bound`. -/
theorem covering_reconstruction_bounds_of_bound (hd : Fintype.card ι ≤ 3) {B : ℝ}
    (hB1 : 1 ≤ B)
    (hB : ∀ n : ℕ, Odd n → ∀ p : ι → ℂ, (∀ τ, |(p τ).re| < 5 * π / 4) →
      (∀ τ, |(p τ).im| < 1 / 4) →
        (∀ μ, ‖aliasN n p μ‖ ≤ B) ∧ ‖aliasNG n p‖ ≤ B ∧ ‖aliasPi n p‖ ≤ B)
    {α S : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (hS : ∀ n : ℕ, Odd n → ∀ p : ι → ℂ, (∀ τ, |(p τ).re| < 5 * π / 4 - 1 / 4) →
      (∀ τ, |(p τ).im| < (Real.sin (5 * π / 8) / (5 * π / 8)) ^
        ((2 * Fintype.card ι + 2) * Fintype.card ι) / (16 * B)) → ∀ μ ν l : ι,
        ∑ m ∈ blockOffsets (ι := ι) n, ‖lineLandauSymbol n p m μ ν‖ *
          max (max 1 ‖fineDiffSymbol n (aliasPoint p m l)‖)
            (‖fineDiffSymbol n (aliasPoint p m l)‖ * (∑ j, ‖aliasPoint p m j‖) ^ α) ≤ S)
    {n : ℕ} (hn : Odd n) {x : ι → ℝ} (hx : ∀ τ, ∃ k : ℤ, (n : ℝ) * x τ = k) (μ ν l : ι) :
    ‖lineCoveringKernel n x μ ν‖ +
        ‖(n : ℂ) * (lineCoveringKernel n (x + Pi.single l (n : ℝ)⁻¹) μ ν -
          lineCoveringKernel n x μ ν)‖ ≤
      2 * S * Real.exp (-((Real.sin (5 * π / 8) / (5 * π / 8)) ^
        ((2 * Fintype.card ι + 2) * Fintype.card ι) / (16 * B) / 2 * ∑ τ, |x τ|)) ∧
      ∀ z : ι → ℝ, (∀ τ, ∃ k : ℤ, (n : ℝ) * z τ = k) → ‖z‖ ≤ 1 →
        ‖(n : ℂ) * (lineCoveringKernel n (x + z + Pi.single l (n : ℝ)⁻¹) μ ν -
              lineCoveringKernel n (x + z) μ ν) -
            (n : ℂ) * (lineCoveringKernel n (x + Pi.single l (n : ℝ)⁻¹) μ ν -
              lineCoveringKernel n x μ ν)‖ ≤
          2 * Real.exp 1 * S * ‖z‖ ^ α * Real.exp (-((Real.sin (5 * π / 8) / (5 * π / 8)) ^
            ((2 * Fintype.card ι + 2) * Fintype.card ι) / (16 * B) / 2 * ∑ τ, |x τ|)) := by
  have : NeZero n := ⟨hn.pos.ne'⟩
  have hθ : (0 : ℝ) < 5 * π / 8 := by positivity
  set κ : ℝ := Real.sin (5 * π / 8) / (5 * π / 8) with hκ
  set c : ℝ := κ ^ ((2 * Fintype.card ι + 2) * Fintype.card ι) with hc
  have hκ0 : 0 < κ := div_pos (Real.sin_pos_of_pos_of_lt_pi hθ (by linarith [Real.pi_pos])) hθ
  have hκ1 : κ ≤ 1 := by rw [hκ, div_le_one hθ]; exact Real.sin_le hθ.le
  have hc0 : 0 < c := by positivity
  have hc1 : c ≤ 1 := pow_le_one₀ hκ0.le hκ1
  set g : ℝ := c / (16 * B) with hg_def
  have hg0 : 0 < g := by positivity
  have hg : g ≤ 1 / 16 := by rw [hg_def, div_le_iff₀ (by positivity)]; nlinarith
  set γ : ℝ := g / 2 with hγ_def
  have hγ0 : 0 < γ := by positivity
  have hγg : γ < g := by rw [hγ_def]; linarith
  have hγ : γ ≤ 1 / 32 := by rw [hγ_def]; linarith
  -- the contour of `x`: `Im p_τ = γ sgn x_τ`
  set s : ι → ℝ := fun τ ↦ γ * (SignType.sign (x τ) : ℝ) with hs_def
  have hs : ∀ τ, |s τ| ≤ γ := fun τ ↦ by
    rcases lt_trichotomy (x τ) 0 with h | h | h <;> simp [hs_def, h, abs_of_pos hγ0, hγ0.le]
  have hsx : ∑ τ, s τ * x τ = γ * ∑ τ, |x τ| := by
    rw [mul_sum]
    refine sum_congr rfl fun τ _ ↦ ?_
    rcases lt_trichotomy (x τ) 0 with h | h | h
    · simp [hs_def, h, abs_of_neg h]
    · simp [hs_def, h]
    · simp [hs_def, h, abs_of_pos h]
  have hreg : ∀ w : ι → ℂ, (∀ τ, (w τ).re ∈ Set.Icc (-π) π) →
      (∀ τ, (w τ).im ∈ [[(0 : ℝ), s τ]]) → (∀ τ, |(w τ).re| ≤ π) ∧ ∀ τ, |(w τ).im| < g :=
    fun w hre him ↦ ⟨fun τ ↦ abs_le.2 (hre τ), fun τ ↦ by
      have h := Set.abs_sub_left_of_mem_uIcc (him τ)
      rw [sub_zero, sub_zero] at h
      exact h.trans_lt ((hs τ).trans_lt hγg)⟩
  have hreal : ∀ p : ι → ℝ, (∀ τ, p τ ∈ Set.Icc (-π) π) →
      (∀ τ, |(p τ : ℂ).re| ≤ π) ∧ ∀ τ, |(p τ : ℂ).im| < g :=
    fun p hp ↦ ⟨fun τ ↦ by simpa using abs_le.2 (hp τ), fun τ ↦ by simpa using hg0⟩
  have han : ∀ w : ι → ℂ, (∀ τ, |(w τ).re| ≤ π) → (∀ τ, |(w τ).im| < g) →
      ∀ m ∈ blockOffsets (ι := ι) n, AnalyticAt ℂ (fun q ↦ lineLandauSymbol n q m μ ν) w :=
    fun w hwr hwi m hm ↦ (lineLandau_strip_regular_of_bound hd hB1 hB hn hwr hwi).2.2.2.1 m hm μ ν
  have hK : ∀ r : ι → ℝ, IntegrableOn
      (fun p : ι → ℝ ↦ lineLandauKernelSymbol n (fun σ ↦ (p σ : ℂ)) r μ ν)
      (Set.univ.pi fun _ ↦ Set.Icc (-π) π) := fun r ↦
    integrableOn_pi_Icc_of_differentiableAt fun p hp ↦
      differentiableAt_lineLandauKernelSymbol_of_analyticAt
        (han _ (hreal p hp).1 (hreal p hp).2) r
  have hK' : ∀ r : ι → ℝ, IntegrableOn
      (fun p : ι → ℝ ↦ lineLandauDiffKernelSymbol n (fun σ ↦ (p σ : ℂ)) r l μ ν)
      (Set.univ.pi fun _ ↦ Set.Icc (-π) π) := fun r ↦
    integrableOn_pi_Icc_of_differentiableAt fun p hp ↦
      differentiableAt_lineLandauDiffKernelSymbol_of_analyticAt
        (han _ (hreal p hp).1 (hreal p hp).2) r l
  have hdK : ∀ r : ι → ℝ, ∀ w : ι → ℂ, (∀ τ, (w τ).re ∈ Set.Icc (-π) π) →
      (∀ τ, (w τ).im ∈ [[(0 : ℝ), s τ]]) →
        DifferentiableAt ℂ (fun q ↦ lineLandauDiffKernelSymbol n q r l μ ν) w :=
    fun r w hre him ↦ differentiableAt_lineLandauDiffKernelSymbol_of_analyticAt
      (han w (hreg w hre him).1 (hreg w hre him).2) r l
  -- the points of the shifted contour
  have hcont : ∀ p : ι → ℝ, (∀ τ, p τ ∈ Set.Icc (-π) π) →
      (∀ τ, |((p τ : ℂ) + (s τ : ℂ) * I).re| < 5 * π / 4 - 1 / 4) ∧
        (∀ τ, |((p τ : ℂ) + (s τ : ℂ) * I).im| < g) ∧
        (∀ τ, ((p τ : ℂ) + (s τ : ℂ) * I).im = s τ) := fun p hp ↦ by
    have him : ∀ τ, ((p τ : ℂ) + (s τ : ℂ) * I).im = s τ := fun τ ↦ by simp
    refine ⟨fun τ ↦ ?_, fun τ ↦ by rw [him]; exact (hs τ).trans_lt hγg, him⟩
    have h : |p τ| < 5 * π / 4 - 1 / 4 :=
      (abs_le.2 (hp τ)).trans_lt (by linarith [Real.pi_gt_three])
    simpa using h
  have hE : ∀ p : ι → ℝ, (∀ τ, p τ ∈ Set.Icc (-π) π) →
      ∑ σ, ((p σ : ℂ) + (s σ : ℂ) * I).im * x σ = γ * ∑ τ, |x τ| := fun p hp ↦ by
    simp only [(hcont p hp).2.2]
    exact hsx
  have b1 : ‖lineCoveringKernel n x μ ν‖ ≤ S * Real.exp (-(γ * ∑ τ, |x τ|)) := by
    unfold lineCoveringKernel
    refine norm_inv_two_pi_pow_mul_integral_le_of_seam
      (F := fun q ↦ lineLandauKernelSymbol n q x μ ν) s
      (fun w hre him ↦ differentiableAt_lineLandauKernelSymbol_of_analyticAt
        (han w (hreg w hre him).1 (hreg w hre him).2) x)
      (fun w hre him σ hσ ↦ lineLandauKernelSymbol_seam_of_bound hd hB1 hB hn hx
        (hreg w hre him).1 (hreg w hre him).2 hσ μ ν) fun p hp ↦ ?_
    obtain ⟨h1, h2, -⟩ := hcont p hp
    refine (norm_lineLandauKernelSymbol_le_of_weight _ x (hS n hn _ h1 h2 μ ν l)).trans_eq ?_
    rw [hE p hp, mul_comm]
  have b2 : ‖(n : ℂ) * (lineCoveringKernel n (x + Pi.single l (n : ℝ)⁻¹) μ ν -
      lineCoveringKernel n x μ ν)‖ ≤ S * Real.exp (-(γ * ∑ τ, |x τ|)) := by
    rw [mul_lineCoveringKernel_add_single_sub (hK _) (hK _)]
    refine norm_inv_two_pi_pow_mul_integral_le_of_seam
      (F := fun q ↦ lineLandauDiffKernelSymbol n q x l μ ν) s (hdK x)
      (fun w hre him σ hσ ↦ lineLandauDiffKernelSymbol_seam_of_bound hd hB1 hB hn hx
        (hreg w hre him).1 (hreg w hre him).2 hσ l μ ν) fun p hp ↦ ?_
    obtain ⟨h1, h2, -⟩ := hcont p hp
    refine (norm_lineLandauDiffKernelSymbol_le_of_weight _ x (hS n hn _ h1 h2 μ ν l)).trans_eq ?_
    rw [hE p hp, mul_comm]
  refine ⟨(add_le_add b1 b2).trans_eq (by ring), fun z hz hz1 ↦ ?_⟩
  have hxz : ∀ τ, ∃ k : ℤ, (n : ℝ) * (x + z) τ = k := fun τ ↦ by
    obtain ⟨k1, hk1⟩ := hx τ
    obtain ⟨k2, hk2⟩ := hz τ
    exact ⟨k1 + k2, by rw [Pi.add_apply, mul_add, hk1, hk2]; push_cast; ring⟩
  rw [lineCoveringKernel_holder_eq hK hK']
  have hFeq : (fun q ↦ lineLandauHolderKernelSymbol n q x z l μ ν) = fun q ↦
      lineLandauDiffKernelSymbol n q (x + z) l μ ν - lineLandauDiffKernelSymbol n q x l μ ν :=
    funext fun q ↦ lineLandauHolderKernelSymbol_eq_sub q x z l μ ν
  refine norm_inv_two_pi_pow_mul_integral_le_of_seam
    (F := fun q ↦ lineLandauHolderKernelSymbol n q x z l μ ν) s
    (fun w hre him ↦ by rw [hFeq]; exact (hdK (x + z) w hre him).sub (hdK x w hre him))
    (fun w hre him σ hσ ↦ by
      simp only [lineLandauHolderKernelSymbol_eq_sub]
      rw [lineLandauDiffKernelSymbol_seam_of_bound hd hB1 hB hn hxz (hreg w hre him).1
          (hreg w hre him).2 hσ l μ ν,
        lineLandauDiffKernelSymbol_seam_of_bound hd hB1 hB hn hx (hreg w hre him).1
          (hreg w hre him).2 hσ l μ ν]) fun p hp ↦ ?_
  obtain ⟨h1, h2, h3⟩ := hcont p hp
  have hwz : |∑ σ, ((p σ : ℂ) + (s σ : ℂ) * I).im * z σ| ≤ 1 := by
    simp only [h3]
    have hd' : (Fintype.card ι : ℝ) ≤ 3 := by exact_mod_cast hd
    calc |∑ σ, s σ * z σ| ≤ ∑ σ, |s σ * z σ| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ _σ : ι, γ := sum_le_sum fun σ _ ↦ by
          have hzσ : |z σ| ≤ 1 := by
            have := norm_le_pi_norm z σ
            rw [Real.norm_eq_abs] at this
            linarith
          rw [abs_mul]
          simpa using mul_le_mul (hs σ) hzσ (abs_nonneg _) hγ0.le
      _ = Fintype.card ι * γ := by rw [sum_const, card_univ, nsmul_eq_mul]
      _ ≤ 1 := by nlinarith
  refine (norm_lineLandauHolderKernelSymbol_le_of_weight _ x z hα0 hα1 hwz
    (hS n hn _ h1 h2 μ ν l)).trans_eq ?_
  rw [hE p hp]
  ring

/-- **Decay of `H^∞`** (QED3 `31a47c5`, Proposition `prop:covering-reconstruction-locality`,
L5097–5116; odd block side `n`, `d = #ι ≤ 3`, as in the source): there is a common bound `B > 0`
of `N_μ, N_G, Π` on the rectangle `|Re p_μ| < 5π/4`, `|Im p_μ| < 1/4`, fixing the strip
`g = c / (16 B)` of `prop:uniform-analytic-alias-bounds` (`uniform_analytic_alias_bounds_of_bound`),
such that with `γ_H = g / 2`, for every `0 < α < 1` there is `C_α`, independent of `n`, with
`|H^∞_{μν}(x)| + |∂_λ H^∞_{μν}(x)| ≤ C_α e^{-γ_H |x|_1}` and, for `z ∈ η ℤ^ι` with
`0 < |z|_∞ ≤ 1`, `|∂_λ H^∞_{μν}(x + z) - ∂_λ H^∞_{μν}(x)| ≤ C_α |z|_∞^α e^{-γ_H |x|_1}`, at every
`x ∈ η ℤ^ι` (`η = 1/n`) and all `μ, ν, λ`. Here `∂_λ H^∞(x) = (H^∞(x + η e_λ) - H^∞(x)) / η`
is written `n (H^∞(x + η e_λ) - H^∞(x))`. -/
theorem covering_reconstruction_locality (hd : Fintype.card ι ≤ 3) :
    ∃ B : ℝ, 0 < B ∧
      (∀ n : ℕ, Odd n → ∀ p : ι → ℂ, (∀ τ, |(p τ).re| < 5 * π / 4) →
        (∀ τ, |(p τ).im| < 1 / 4) →
          (∀ μ, ‖aliasN n p μ‖ ≤ B) ∧ ‖aliasNG n p‖ ≤ B ∧ ‖aliasPi n p‖ ≤ B) ∧
      ∀ α : ℝ, 0 < α → α < 1 → ∃ C : ℝ, ∀ n : ℕ, Odd n → ∀ x : ι → ℝ,
        (∀ τ, ∃ k : ℤ, (n : ℝ) * x τ = k) → ∀ μ ν l : ι,
        ‖lineCoveringKernel n x μ ν‖ +
            ‖(n : ℂ) * (lineCoveringKernel n (x + Pi.single l (n : ℝ)⁻¹) μ ν -
              lineCoveringKernel n x μ ν)‖ ≤
          C * Real.exp (-((Real.sin (5 * π / 8) / (5 * π / 8)) ^
            ((2 * Fintype.card ι + 2) * Fintype.card ι) / (16 * B) / 2 * ∑ τ, |x τ|)) ∧
        ∀ z : ι → ℝ, (∀ τ, ∃ k : ℤ, (n : ℝ) * z τ = k) → 0 < ‖z‖ → ‖z‖ ≤ 1 →
          ‖(n : ℂ) * (lineCoveringKernel n (x + z + Pi.single l (n : ℝ)⁻¹) μ ν -
                lineCoveringKernel n (x + z) μ ν) -
              (n : ℂ) * (lineCoveringKernel n (x + Pi.single l (n : ℝ)⁻¹) μ ν -
                lineCoveringKernel n x μ ν)‖ ≤
            C * ‖z‖ ^ α * Real.exp (-((Real.sin (5 * π / 8) / (5 * π / 8)) ^
              ((2 * Fintype.card ι + 2) * Fintype.card ι) / (16 * B) / 2 * ∑ τ, |x τ|)) := by
  obtain ⟨B, hB1, hB⟩ := exists_common_bound_of_odd ι hd
  refine ⟨B, by linarith, hB, fun α hα0 hα1 ↦ ?_⟩
  obtain ⟨S, hS⟩ := reconstruction_summability_of_bound hd hB1 hB hα0.le hα1
  have hS0 : 0 ≤ max S 0 := le_max_right _ _
  have he := Real.exp_pos 1
  refine ⟨2 * max S 0 + 2 * Real.exp 1 * max S 0, fun n hn x hx μ ν l ↦ ?_⟩
  obtain ⟨b12, b3⟩ := covering_reconstruction_bounds_of_bound hd hB1 hB hα0.le hα1.le
    (fun n hn p hpr hpi μ ν l ↦ (hS n hn p hpr hpi μ ν l).trans (le_max_left S 0)) hn hx μ ν l
  refine ⟨b12.trans (mul_le_mul_of_nonneg_right (by nlinarith) (Real.exp_pos _).le),
    fun z hz _ hz1 ↦ (b3 z hz hz1).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by nlinarith) (Real.rpow_nonneg (norm_nonneg _) _))
      (Real.exp_pos _).le)⟩

end LatticeGauge.Abelian
