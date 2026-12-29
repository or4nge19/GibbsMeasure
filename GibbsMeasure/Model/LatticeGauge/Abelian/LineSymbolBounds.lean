/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.Complex.Polydisc
public import GibbsMeasure.Mathlib.Analysis.Complex.TrigonometricBounds
public import GibbsMeasure.Mathlib.Analysis.PSeries.LatticeExp
public import GibbsMeasure.Model.LatticeGauge.Abelian.LineSymbol
public import Mathlib.Analysis.PSeries
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Bounds, holomorphy and seam periodicity of the straight-line minimiser symbols

The symbols of `GibbsMeasure.Model.LatticeGauge.Abelian.LineSymbol` satisfy bounds uniform in
the block side `n` (`d = #ι`, `⟨k⟩ = max 1 |k|`, `β = 1 + 2 / (d + 1)`).

* **One direction.** `lineMeanSymbol_mul_fineSineSymbol_eq` (every `n ≠ 0`):
  `u(s) s_n(s) = e^{i s (n - 2⌊n/2⌋ - 1) / 2n} 2 sin (s / 2)`;
  `fineDiffSymbol_eq`: `d(s) = i e^{i s / 2n} s_n(s)`; the `2π n`-periodicity of `u`, `d`, `V`,
  `s_n²`; on strips `norm_lineMeanSymbol_le` (`|u(s)| ≤ e^{|Im s| / 2}`),
  `re_fineSineSymbol_sq_ge` (`Re s_n(s)² ≥ a² (Re s)² - 4 (Im s)²`), `norm_fineDiffSymbol_le`,
  `norm_pathMeanSymbol_neg_le`, `norm_coarseDiffSymbol_le`.
* **Real positivity** on the real cube `|p_σ| ≤ π`, for every block side `n ≠ 0`, in the order
  of `ComplexOrder` (`u(x) u(-x) = |u(x)|²`, `U(q) U(-q) = |U(q)|²` on the real axis):
  `|u(p_σ)| ≥ 2/π` (`two_div_pi_le_norm_lineMeanSymbol`), `u u^* ≥ (2/π)²`
  (`le_lineMeanSymbol_mul_neg`), `|U(p)| ≥ (2/π)^d` (`le_norm_boxMeanSymbol`), `U U^* ≥ (2/π)^{2d}`
  (`le_boxMeanSymbol_mul_neg`), `D(q_m) > 0` for the nonzero aliases
  (`fineLapSymbol_aliasPoint_pos`), `D_0 > 0` for `p ≠ 0` (`fineLapSymbol_ofReal_pos_of_ne_zero`),
  `N_μ ≥ (2/π)^{2d+2}` (`le_aliasN`), `N_G ≥ (2/π)^{2d}` (`le_aliasNG`),
  `Π ≥ (2/π)^{(2d+2)d}` (`le_aliasPi`, by the `Π` identity when `D_0 ≠ 0`). These are the case
  `a = 2/π` of the bounds at a real point with `|p_σ| < 2π`, `|u(p_σ)| ≥ a ≥ 0`: `N_μ ≥ a^{2d+2}`,
  `N_G ≥ a^{2d}`, `Π ≥ a^{(2d+2)d}` (`pow_le_aliasN`, `pow_le_aliasNG`, `pow_le_aliasPi`), with
  `|u| ≥ sin θ / θ` on `|x| ≤ 2θ` (`sin_div_le_norm_lineMeanSymbol`).
* **Alias bounds** on `|Re p_σ| ≤ 5π/4`, `|Im p_σ| ≤ 1/2`, for every `n ≠ 0` (the aliases have
  `|Re q / 2n| ≤ 13π/16`, `abs_re_aliasPoint_le`; `‖u‖ ‖s_n‖ ≤ 2 e^{|Im s|}`,
  `norm_lineMeanSymbol_mul_norm_fineSineSymbol_le_exp`): `|u(±q_{m,σ})| ≤ C / ⟨m_σ⟩`
  (`norm_lineMeanSymbol_aliasPoint_le`, `norm_lineMeanSymbol_neg_aliasPoint_le`),
  `|d(q_{m,σ})| ≤ C ⟨m_σ⟩`
  (`norm_fineDiffSymbol_aliasPoint_le`), and `Re D(q_m) ≥ c |m|²` for `m ≠ 0` when `|Im p|` is
  small (`re_fineLapSymbol_aliasPoint_ge`). The alias sums are dominated by the summable product
  weights `∏_σ ⟨m_σ⟩^{-β}` (`sum_prod_max_one_abs_rpow_le`, `prod_inv_div_sum_sq_rpow_le`,
  `prod_inv_div_sum_sq_le`, `mul_prod_inv_div_sum_sq_sq_le`, `add_mul_sum_sq_rpow_le`), whence
  `exists_rectangle_bounds` (every `n ≠ 0`):
  `|X_μ|, |Y|, |D_0|, |N_μ|, |N_G|, |Π| ≤ B` (`exists_bound_of_alias_bounds`). For odd `n` and
  `d ≤ 3`, on `|Re p_σ| ≤ 5π/4`, `|Im p_σ| ≤ 1/4`: `Re D(q_m) ≥ |m|²`
  (`sum_sq_le_re_fineLapSymbol_aliasPoint_of_odd`), whence `exists_rectangle_bounds_of_odd`.
* **The strip of fixed width.** `exists_strip_bounds`: `c ≤ |N_μ|, |N_G|, |Π|` on
  `|Re p_σ| ≤ π + δ`, `|Im p_σ| ≤ κ`, carried from the real cube by Schwarz's lemma on polydiscs
  (`half_le_norm_of_le_norm_ofReal`); along the imaginary directions with the height
  `c h / (4 B)` (`half_le_norm_of_le_norm_re`). Holomorphy where the nonzero aliases have
  `D ≠ 0` and `N_μ, N_G, Π ≠ 0` (`differentiableAt_aliasN`, …,
  `differentiableAt_lineLandauKernelSymbol`); bounds `norm_lineFormSymbol_le`,
  `norm_lineGaugeSymbol_le`, `norm_lineLandauSymbol_zero_le`, `norm_lineLandauSymbol_le`
  (`|h(p, m)| ≤ C ∏_σ ⟨m_σ⟩^{-β}`, from the sharper `norm_lineLandauSymbol_le_inv_mul`:
  `|h(p, m)| ≤ C (⟨m_μ⟩⁻¹ |m|⁻² + ⟨m_μ⟩ |m|⁻⁴) ∏_σ ⟨m_σ⟩⁻¹`), `norm_lineLandauKernelSymbol_le`;
  with the Hölder weight `max {1, |d_l(q_m)|, |d_l(q_m)| |q_m|_1^α}` (`sum_norm_aliasPoint_le`,
  `max_max_mul_rpow_le`), `norm_lineLandauSymbol_mul_max_le`.
* **Periodicity across the seam.** The all-alias forms `N_μ / D_0 = ∑_m U U^* u_μ u_μ^* / D`
  (`aliasN_div_fineLapSymbol`), `N_G / D_0² = ∑_m U U^* / D²` (`aliasNG_div_fineLapSymbol_sq`),
  `Λ = δ / E_μ - ρ_μ ρ*_ν ∏ E / (E_μ E_ν r)` (`lineFormSymbol_eq_div`) and
  `ω_ν = ρ*_ν ∏ E / (E_ν G r)` (`lineGaugeSymbol_eq_div`). Shifting `p_σ` by `2π` permutes the
  alias box modulo `n` (`sum_blockOffsets_update_add_one`, every `n`) and the summands are
  `2π n`-periodic in the alias point, so `Λ`, `ω` and (for `n r ∈ ℤ^ι`) the kernel symbol `K`
  are `2π`-periodic wherever `D_0, N_μ, N_G, Π ≠ 0` at both ends
  (`lineFormSymbol_update_add_two_pi`, `lineGaugeSymbol_update_add_two_pi`,
  `lineLandauKernelSymbol_update_add_two_pi`).

## Main results

* `exists_lineLandauKernelSymbol_strip`: there are `κ, δ > 0`, `M` such that for every `n ≠ 0`,
  `|r_σ| ≤ 1/2`, on `|Re p_σ| ≤ π + δ`, `|Im p_σ| ≤ κ` the kernel symbol `K_{μν}(·; r)` is
  holomorphic, `|K| ≤ M`, and `K(p + 2π e_σ; r) = K(p; r)` when `|Re p_σ + π| ≤ δ`, `n r ∈ ℤ^ι`.
  `exists_lineLandauKernelSymbol_update_strip` is its form along one coordinate through a real
  base point of `[-π, π]^ι`.
* `exists_lineFormSymbol_strip`, `exists_lineFormSymbol_update_strip`: the same for the coarse
  form symbol `Λ`.
* `exists_lineLandauDiffKernelSymbol_strip`, `exists_lineLandauDiffKernelSymbol_update_strip`:
  the same for the derivative kernel symbol `lineLandauDiffKernelSymbol`
  (`K^α_{μν}(p; r) = ∑_m e^{i q_m · r} d(q_{m,α}) h_{μν}(p, m)`), whose nonzero aliases are
  dominated by `∏_σ ⟨m_σ⟩^{-β'}`, `β' = 1 + 2 / (d + 1) / 4`, since
  `|m|² ≥ ⟨m_α⟩^{3/2} ∏_σ ⟨m_σ⟩^{2/(d+1)/4}` (`mul_prod_inv_div_sum_sq_le_rpow`).

The seam form is the one needed for the contour shift over `[-π, π]`. The literal symbols use
`x / 0 = 0` on the aliases with `D(q_m) = 0`, which occur at points of `2π ℤ^ι \ {0}`; no
periodicity is asserted there.

## References

* MBM1 (QED3, Maxwell block analysis), §"The minimizer symbol and uniform regularity".
-/

@[expose] public section

open Finset Complex Function
open scoped Real ComplexOrder

namespace LatticeGauge.Abelian

section OneDirection

variable {n : ℕ}

/-- **The segment mean times the fine sine**, for every `n ≠ 0`:
`u(s) s_n(s) = e^{i s (n - 2⌊n/2⌋ - 1) / 2n} 2 sin (s / 2)`. -/
theorem lineMeanSymbol_mul_fineSineSymbol_eq (hn : n ≠ 0) (s : ℂ) :
    lineMeanSymbol n s * fineSineSymbol n s =
      cexp (I * s * ((n : ℂ) - 2 * ((n / 2 : ℕ) : ℂ) - 1) / (2 * n)) *
        (2 * Complex.sin (s / 2)) := by
  have : NeZero n := ⟨hn⟩
  have key := lineMeanSymbol_mul_sub (n := n) s
  have hN0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hn
  rw [fineSineSymbol]
  set u := lineMeanSymbol n s
  set h : ℂ := ((n / 2 : ℕ) : ℂ)
  set e1 := cexp (I * s / (2 * n))
  set e2 := cexp (I * s / 2)
  set E := cexp (I * s * h / n)
  have he1 : e1 ≠ 0 := Complex.exp_ne_zero _
  have he2 : e2 ≠ 0 := Complex.exp_ne_zero _
  have hE : E ≠ 0 := Complex.exp_ne_zero _
  have h1 : cexp (I * s / n) = e1 ^ 2 := by
    rw [← Complex.exp_nat_mul]; congr 1; push_cast; field_simp
  have h2 : cexp (I * s * ((n : ℂ) - h) / n) = e2 ^ 2 * E⁻¹ := by
    rw [← Complex.exp_nat_mul, ← Complex.exp_neg, ← Complex.exp_add]; congr 1; push_cast
    field_simp; ring
  have h3 : cexp (I * s * (0 - h) / n) = E⁻¹ := by rw [← Complex.exp_neg]; congr 1; ring
  have h4 : cexp (I * s * ((n : ℂ) - 2 * h - 1) / (2 * n)) = e2 * E⁻¹ * e1⁻¹ := by
    rw [← Complex.exp_neg, ← Complex.exp_neg, ← Complex.exp_add, ← Complex.exp_add]
    congr 1; field_simp; ring
  have hs1 : Complex.sin (s / (2 * n)) = (e1⁻¹ - e1) * I / 2 := by
    have a1 : -(s / (2 * n)) * I = -(I * s / (2 * n)) := by ring
    have a2 : s / (2 * n) * I = I * s / (2 * n) := by ring
    rw [Complex.sin, a1, a2, Complex.exp_neg]
  have hs2 : Complex.sin (s / 2) = (e2⁻¹ - e2) * I / 2 := by
    have a1 : -(s / 2) * I = -(I * s / 2) := by ring
    have a2 : s / 2 * I = I * s / 2 := by ring
    rw [Complex.sin, a1, a2, Complex.exp_neg]
  rw [h1, h2, h3] at key
  rw [h4, hs1, hs2, ← sub_eq_zero]
  have : u * (2 * n * ((e1⁻¹ - e1) * I / 2)) - e2 * E⁻¹ * e1⁻¹ * (2 * ((e2⁻¹ - e2) * I / 2)) =
      -I * (n * u * (e1 ^ 2 - 1) - (e2 ^ 2 * E⁻¹ - E⁻¹)) / e1 := by
    field_simp
    ring
  rw [this, key, sub_self, mul_zero, zero_div]

/-- `d(s) = i e^{i s / 2n} s_n(s)`. -/
theorem fineDiffSymbol_eq (hn : n ≠ 0) (s : ℂ) :
    fineDiffSymbol n s = I * cexp (I * s / (2 * n)) * fineSineSymbol n s := by
  have hn' : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hn
  set w := cexp (I * s / (2 * n))
  have hw : w ≠ 0 := Complex.exp_ne_zero _
  have h1 : cexp (I * s / n) = w ^ 2 := by
    rw [← Complex.exp_nat_mul]; congr 1; push_cast; field_simp
  have h3 : Complex.sin (s / (2 * n)) = (w⁻¹ - w) * I / 2 := by
    have e1 : -(s / (2 * n)) * I = -(I * s / (2 * n)) := by ring
    have e2 : s / (2 * n) * I = I * s / (2 * n) := by ring
    rw [Complex.sin, e1, e2, Complex.exp_neg]
  rw [fineDiffSymbol, fineSineSymbol, h1, h3]
  field_simp
  ring_nf
  rw [Complex.I_sq]
  ring

/-- `u` is `2π n`-periodic. -/
theorem lineMeanSymbol_add_two_pi_mul (hn : n ≠ 0) (s : ℂ) (k : ℤ) :
    lineMeanSymbol n (s + 2 * π * n * k) = lineMeanSymbol n s := by
  have hn' : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hn
  simp only [lineMeanSymbol]
  congr 1
  refine sum_congr rfl fun j _ ↦ ?_
  have : I * (s + 2 * π * n * k) * ((j : ℂ) - (n / 2 : ℕ)) / n =
      I * s * ((j : ℂ) - (n / 2 : ℕ)) / n +
        ((k * ((j : ℤ) - (n / 2 : ℕ)) : ℤ) : ℂ) * (2 * π * I) := by
    simp only [Int.cast_mul, Int.cast_sub, Int.cast_natCast]; field_simp
  rw [this, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- `d` is `2π n`-periodic. -/
theorem fineDiffSymbol_add_two_pi_mul (hn : n ≠ 0) (s : ℂ) (k : ℤ) :
    fineDiffSymbol n (s + 2 * π * n * k) = fineDiffSymbol n s := by
  have hn' : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hn
  have : I * (s + 2 * π * n * k) / n = I * s / n + k * (2 * π * I) := by field_simp
  rw [fineDiffSymbol, fineDiffSymbol, this, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I,
    mul_one]

/-- `V` is `2π n`-periodic. -/
theorem pathMeanSymbol_add_two_pi_mul (hn : n ≠ 0) (s : ℂ) (k : ℤ) :
    pathMeanSymbol n (s + 2 * π * n * k) = pathMeanSymbol n s := by
  have hn' : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hn
  have : I * (n / 2 : ℕ) * (s + 2 * π * n * k) / n =
      I * (n / 2 : ℕ) * s / n + ((k * (n / 2 : ℕ) : ℤ) : ℂ) * (2 * π * I) := by
    simp only [Int.cast_mul, Int.cast_natCast]; field_simp
  rw [pathMeanSymbol, pathMeanSymbol, lineMeanSymbol_add_two_pi_mul hn, this, Complex.exp_add,
    Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- `s_n²` is `2π n`-periodic. -/
theorem fineSineSymbol_sq_add_two_pi_mul (hn : n ≠ 0) (s : ℂ) (k : ℤ) :
    fineSineSymbol n (s + 2 * π * n * k) ^ 2 = fineSineSymbol n s ^ 2 := by
  have : NeZero n := ⟨hn⟩
  rw [← fineDiffSymbol_mul_neg, ← fineDiffSymbol_mul_neg, fineDiffSymbol_add_two_pi_mul hn,
    show -(s + 2 * π * n * k) = -s + 2 * π * n * ((-k : ℤ) : ℂ) by push_cast; ring,
    fineDiffSymbol_add_two_pi_mul hn]

/-- The complex conjugate of `u(s)` is `u(-s̄)`. -/
theorem conj_lineMeanSymbol (s : ℂ) :
    (starRingEnd ℂ) (lineMeanSymbol n s) = lineMeanSymbol n (-(starRingEnd ℂ) s) := by
  simp only [lineMeanSymbol, map_mul, map_inv₀, map_natCast, map_sum, ← Complex.exp_conj,
    map_div₀, map_sub, Complex.conj_I]
  congr 1
  refine sum_congr rfl fun j _ ↦ ?_
  congr 1
  ring

theorem fineSineSymbol_ofReal (x : ℝ) :
    fineSineSymbol n x = ((2 * n * Real.sin (x / (2 * n)) : ℝ) : ℂ) := by
  rw [fineSineSymbol]; push_cast; ring

theorem lineMeanSymbol_zero (hn : n ≠ 0) : lineMeanSymbol n 0 = 1 := by
  have hn' : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hn
  simp [lineMeanSymbol, hn']

/-- `sin (x / 2n) ≠ 0` for `0 < |x| < 2π n`. -/
theorem sin_div_ne_zero (hn : n ≠ 0) {x : ℝ} (hx0 : x ≠ 0) (hx : |x| < 2 * π * n) :
    Real.sin (x / (2 * n)) ≠ 0 := by
  have hnR : (0 : ℝ) < n := Nat.cast_pos.2 (Nat.pos_of_ne_zero hn)
  have h2n : (0 : ℝ) < 2 * n := by positivity
  rw [Ne, Real.sin_eq_zero_iff_of_lt_of_lt]
  · exact div_ne_zero hx0 h2n.ne'
  · rw [lt_div_iff₀ h2n]; linarith [neg_abs_le x]
  · rw [div_lt_iff₀ h2n]; linarith [le_abs_self x]

/-- A slope bound for `sin` on `[0, θ]` gives `a |x| ≤ |sin x|` on `|x| ≤ θ`. -/
theorem mul_abs_le_abs_sin {a θ : ℝ} (ha : ∀ x, 0 ≤ x → x ≤ θ → a * x ≤ Real.sin x) {x : ℝ}
    (hx : |x| ≤ θ) : a * |x| ≤ |Real.sin x| := by
  rcases le_total 0 x with h | h
  · rw [abs_of_nonneg h] at hx ⊢
    exact (ha x h hx).trans (le_abs_self _)
  · rw [abs_of_nonpos h] at hx ⊢
    have := ha (-x) (by linarith) hx
    rw [Real.sin_neg] at this
    exact this.trans (neg_le_abs _)

/-- **On `|x| ≤ 2θ`, `|u| ≥ sin θ / θ`** for every `n ≠ 0` and `0 < θ ≤ π`
(`|u(x)| |s_n(x)| = 2 |sin (x / 2)|`, `|s_n(x)| ≤ |x|` and the concavity of `sin`). -/
theorem sin_div_le_norm_lineMeanSymbol (hn : n ≠ 0) {θ : ℝ} (hθ : 0 < θ) (hθπ : θ ≤ π)
    {x : ℝ} (hx : |x| ≤ 2 * θ) : Real.sin θ / θ ≤ ‖lineMeanSymbol n x‖ := by
  have : NeZero n := ⟨hn⟩
  rcases eq_or_ne x 0 with rfl | hx0
  · rw [Complex.ofReal_zero, lineMeanSymbol_zero hn, norm_one, div_le_one hθ]
    exact Real.sin_le hθ.le
  have hnR : (0 : ℝ) < n := Nat.cast_pos.2 (Nat.pos_of_ne_zero hn)
  have hE : I * (x : ℂ) * ((n : ℂ) - 2 * ((n / 2 : ℕ) : ℂ) - 1) / (2 * n) =
      ((x * ((n : ℝ) - 2 * ((n / 2 : ℕ) : ℝ) - 1) / (2 * n) : ℝ) : ℂ) * I := by
    push_cast; ring
  have hS : Complex.sin ((x : ℂ) / 2) = ((Real.sin (x / 2) : ℝ) : ℂ) := by
    rw [Complex.ofReal_sin]; push_cast; ring_nf
  have key : ‖lineMeanSymbol n x‖ * |2 * n * Real.sin (x / (2 * n))| =
      2 * |Real.sin (x / 2)| := by
    have k := congrArg norm (lineMeanSymbol_mul_fineSineSymbol_eq hn (x : ℂ))
    rw [norm_mul, norm_mul, hE, Complex.norm_exp_ofReal_mul_I, one_mul, hS,
      fineSineSymbol_ofReal] at k
    rw [← Real.norm_eq_abs, ← Complex.norm_real, k, norm_mul, Complex.norm_two,
      Complex.norm_real, Real.norm_eq_abs]
  have h1 : |2 * n * Real.sin (x / (2 * n))| ≤ |x| := by
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * n)]
    calc 2 * n * |Real.sin (x / (2 * n))| ≤ 2 * n * |x / (2 * n)| :=
          mul_le_mul_of_nonneg_left Real.abs_sin_le_abs (by positivity)
      _ = |x| := by rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 * n)]; field_simp
  have h2 : Real.sin θ / θ * |x / 2| ≤ |Real.sin (x / 2)| :=
    mul_abs_le_abs_sin (fun y hy hyθ ↦ Real.div_mul_le_sin hθ hθπ hy hyθ)
      (by rw [abs_div, abs_two]; linarith)
  have hxpos : 0 < |x| := abs_pos.2 hx0
  refine le_of_mul_le_mul_right ?_ hxpos
  calc Real.sin θ / θ * |x| = 2 * (Real.sin θ / θ * |x / 2|) := by rw [abs_div, abs_two]; ring
    _ ≤ 2 * |Real.sin (x / 2)| := by linarith
    _ = ‖lineMeanSymbol n x‖ * |2 * n * Real.sin (x / (2 * n))| := key.symm
    _ ≤ ‖lineMeanSymbol n x‖ * |x| := mul_le_mul_of_nonneg_left h1 (norm_nonneg _)

/-- **On `[-π, π]`, `|u| ≥ 2 / π`** for every `n ≠ 0` (`θ = π / 2`). -/
theorem two_div_pi_le_norm_lineMeanSymbol (hn : n ≠ 0) {x : ℝ} (hx : |x| ≤ π) :
    2 / π ≤ ‖lineMeanSymbol n x‖ := by
  have h := sin_div_le_norm_lineMeanSymbol hn (θ := π / 2) (x := x) (by positivity)
    (by linarith [Real.pi_pos]) (by linarith)
  rwa [Real.sin_pi_div_two, one_div_div] at h

end OneDirection

/-! ### Real positivity on the real cube -/

section Reflection

variable {n : ℕ} {ι : Type*} [Fintype ι]

/-- On the real axis `U(-q)` is the complex conjugate of `U(q)`, for every `n`. -/
theorem boxMeanSymbol_neg_ofReal (q : ι → ℝ) :
    boxMeanSymbol n (-fun σ ↦ (q σ : ℂ)) =
      (starRingEnd ℂ) (boxMeanSymbol n (fun σ ↦ (q σ : ℂ))) := by
  rw [boxMeanSymbol, boxMeanSymbol, map_prod]
  refine prod_congr rfl fun σ _ ↦ ?_
  rw [conj_lineMeanSymbol, Complex.conj_ofReal]
  rfl

/-- `u(x) u(-x) = |u(x)|²` on the real axis, for every `n`. -/
theorem lineMeanSymbol_mul_neg_ofReal (x : ℝ) :
    lineMeanSymbol n x * lineMeanSymbol n (-x) = ((‖lineMeanSymbol n x‖ ^ 2 : ℝ) : ℂ) := by
  have h := conj_lineMeanSymbol (n := n) (x : ℂ)
  rw [Complex.conj_ofReal] at h
  rw [← h, Complex.mul_conj, Complex.normSq_eq_norm_sq]

/-- `U(q) U(-q) = |U(q)|²` on the real axis, for every `n`. -/
theorem boxMeanSymbol_mul_neg_ofReal (q : ι → ℝ) :
    boxMeanSymbol n (fun σ ↦ (q σ : ℂ)) * boxMeanSymbol n (-fun σ ↦ (q σ : ℂ)) =
      ((‖boxMeanSymbol n (fun σ ↦ (q σ : ℂ))‖ ^ 2 : ℝ) : ℂ) := by
  rw [boxMeanSymbol_neg_ofReal, Complex.mul_conj, Complex.normSq_eq_norm_sq]

end Reflection

section RealPositivity

variable {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [Fintype ι] [DecidableEq ι] in
theorem aliasPoint_ofReal (p : ι → ℝ) (m : ι → ℤ) :
    aliasPoint (fun σ ↦ (p σ : ℂ)) m = fun σ ↦ ((p σ + 2 * π * m σ : ℝ) : ℂ) := by
  funext σ; simp [aliasPoint]

omit [DecidableEq ι] in
theorem fineLapSymbol_ofReal (q : ι → ℝ) :
    fineLapSymbol n (fun σ ↦ (q σ : ℂ)) =
      ((∑ σ, (2 * n * Real.sin (q σ / (2 * n))) ^ 2 : ℝ) : ℂ) := by
  simp only [fineLapSymbol, fineSineSymbol_ofReal]
  push_cast
  rfl

omit [DecidableEq ι] in
theorem fineLapSymbol_ofReal_nonneg (q : ι → ℝ) : 0 ≤ fineLapSymbol n (fun σ ↦ (q σ : ℂ)) := by
  rw [fineLapSymbol_ofReal]
  exact Complex.zero_le_real.2 (sum_nonneg fun _ _ ↦ sq_nonneg _)

omit [DecidableEq ι] in
/-- `D(q) > 0` at a real point with a coordinate `0 < |q_σ| < 2π n`. -/
theorem fineLapSymbol_ofReal_pos (hn : n ≠ 0) {q : ι → ℝ} {σ : ι} (hσ0 : q σ ≠ 0)
    (hσ : |q σ| < 2 * π * n) : 0 < fineLapSymbol n (fun σ ↦ (q σ : ℂ)) := by
  rw [fineLapSymbol_ofReal]
  refine Complex.zero_lt_real.2 (lt_of_lt_of_le ?_
    (single_le_sum (f := fun τ ↦ (2 * n * Real.sin (q τ / (2 * n))) ^ 2)
      (fun τ _ ↦ sq_nonneg _) (mem_univ σ)))
  have hnR : (0 : ℝ) < n := Nat.cast_pos.2 (Nat.pos_of_ne_zero hn)
  have : 2 * n * Real.sin (q σ / (2 * n)) ≠ 0 :=
    mul_ne_zero (by positivity) (sin_div_ne_zero hn hσ0 hσ)
  exact lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 this))

/-- A nonzero alias of a real point with `|p_σ| < 2π` has a coordinate `0 < |q_σ| < 2π n`. -/
theorem exists_aliasPoint_ofReal_of_abs_lt {p : ι → ℝ} (hp : ∀ σ, |p σ| < 2 * π)
    {m : ι → ℤ} (hm : m ∈ nonzeroAliases (ι := ι) n) :
    ∃ σ, p σ + 2 * π * m σ ≠ 0 ∧ |p σ + 2 * π * m σ| < 2 * π * n := by
  obtain ⟨hm0, hmb⟩ := Finset.mem_erase.1 hm
  obtain ⟨σ, hσ⟩ : ∃ σ, m σ ≠ 0 := by
    by_contra! h
    exact hm0 (funext h)
  have hb := mem_blockOffsets.1 hmb σ
  have i1 : 2 * m σ ≤ (n : ℤ) - 1 := by omega
  have i2 : -(2 * m σ) ≤ (n : ℤ) := by omega
  have i3 : (2 : ℤ) ≤ n := by omega
  have r1 : 2 * (m σ : ℝ) ≤ n - 1 := by exact_mod_cast i1
  have r2 : -(2 * (m σ : ℝ)) ≤ n := by exact_mod_cast i2
  have r3 : (2 : ℝ) ≤ n := by exact_mod_cast i3
  have hpσ := abs_lt.1 (hp σ)
  have hπ := Real.pi_pos
  refine ⟨σ, ?_, ?_⟩
  · rcases lt_or_gt_of_ne hσ with hneg | hpos
    · have : (m σ : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hneg
      nlinarith
    · have : (1 : ℝ) ≤ m σ := by exact_mod_cast hpos
      nlinarith
  · rw [abs_lt]
    constructor <;> nlinarith

/-- A nonzero alias of a point of the real cube has a coordinate `0 < |q_σ| < 2π n`. -/
theorem exists_aliasPoint_ofReal {p : ι → ℝ} (hp : ∀ σ, |p σ| ≤ π) {m : ι → ℤ}
    (hm : m ∈ nonzeroAliases (ι := ι) n) :
    ∃ σ, p σ + 2 * π * m σ ≠ 0 ∧ |p σ + 2 * π * m σ| < 2 * π * n :=
  exists_aliasPoint_ofReal_of_abs_lt (fun σ ↦ (hp σ).trans_lt (by linarith [Real.pi_pos])) hm

/-- **`D(q_m) > 0`** for the nonzero aliases of a real point with `|p_σ| < 2π`. -/
theorem fineLapSymbol_aliasPoint_pos_of_abs_lt {p : ι → ℝ} (hp : ∀ σ, |p σ| < 2 * π)
    {m : ι → ℤ} (hm : m ∈ nonzeroAliases (ι := ι) n) :
    0 < fineLapSymbol n (aliasPoint (fun σ ↦ (p σ : ℂ)) m) := by
  obtain ⟨σ, h0, hlt⟩ := exists_aliasPoint_ofReal_of_abs_lt hp hm
  have hn0 : n ≠ 0 := by
    rintro rfl
    rw [Nat.cast_zero, mul_zero] at hlt
    exact absurd hlt (not_lt.2 (abs_nonneg _))
  rw [aliasPoint_ofReal]
  exact fineLapSymbol_ofReal_pos (q := fun σ ↦ p σ + 2 * π * m σ) hn0 h0 hlt

/-- **`D(q_m) > 0`** for the nonzero aliases of a point of the real cube. -/
theorem fineLapSymbol_aliasPoint_pos {p : ι → ℝ} (hp : ∀ σ, |p σ| ≤ π)
    {m : ι → ℤ} (hm : m ∈ nonzeroAliases (ι := ι) n) :
    0 < fineLapSymbol n (aliasPoint (fun σ ↦ (p σ : ℂ)) m) :=
  fineLapSymbol_aliasPoint_pos_of_abs_lt (fun σ ↦ (hp σ).trans_lt (by linarith [Real.pi_pos])) hm

omit [DecidableEq ι] in
/-- **`D_0 > 0`** at a nonzero point of the real cube. -/
theorem fineLapSymbol_ofReal_pos_of_ne_zero (hn : n ≠ 0) {p : ι → ℝ} (hp : ∀ σ, |p σ| ≤ π)
    (hp0 : p ≠ 0) :
    0 < fineLapSymbol n (fun σ ↦ (p σ : ℂ)) := by
  obtain ⟨σ, hσ⟩ : ∃ σ, p σ ≠ 0 := by
    by_contra! h
    exact hp0 (funext h)
  have hnR : (1 : ℝ) ≤ n := Nat.one_le_cast.2 (Nat.pos_of_ne_zero hn)
  refine fineLapSymbol_ofReal_pos hn hσ ((hp σ).trans_lt ?_)
  nlinarith [Real.pi_pos]

omit [DecidableEq ι] in
/-- `|U(p)| ≥ a^d` at a real point with `|u(p_σ)| ≥ a ≥ 0`, for every `n`. -/
theorem pow_card_le_norm_boxMeanSymbol {p : ι → ℝ} {a : ℝ} (ha : 0 ≤ a)
    (hu : ∀ σ, a ≤ ‖lineMeanSymbol n (p σ)‖) :
    a ^ Fintype.card ι ≤ ‖boxMeanSymbol n (fun σ ↦ (p σ : ℂ))‖ := by
  rw [boxMeanSymbol, norm_prod, ← Finset.card_univ, ← Finset.prod_const]
  exact Finset.prod_le_prod₀ (fun _ _ ↦ ha) fun σ _ ↦ hu σ

omit [DecidableEq ι] in
/-- **On the real cube, `|U| ≥ (2/π)^d`** for every `n ≠ 0`. -/
theorem le_norm_boxMeanSymbol (hn : n ≠ 0) {p : ι → ℝ} (hp : ∀ σ, |p σ| ≤ π) :
    (2 / π) ^ Fintype.card ι ≤ ‖boxMeanSymbol n (fun σ ↦ (p σ : ℂ))‖ :=
  pow_card_le_norm_boxMeanSymbol (by positivity) fun σ ↦
    two_div_pi_le_norm_lineMeanSymbol hn (hp σ)

/-- `X_μ ≥ 0` at a real point with `|p_σ| < 2π`, for every `n`. -/
theorem aliasX_nonneg_of_abs_lt {p : ι → ℝ} (hp : ∀ σ, |p σ| < 2 * π) (μ : ι) :
    0 ≤ aliasX n (fun σ ↦ (p σ : ℂ)) μ := by
  refine sum_nonneg fun m hm ↦ div_nonneg (mul_nonneg ?_ ?_)
    (fineLapSymbol_aliasPoint_pos_of_abs_lt hp hm).le
  · rw [aliasPoint_ofReal, boxMeanSymbol_mul_neg_ofReal]
    exact Complex.zero_le_real.2 (by positivity)
  · rw [show aliasPoint (fun σ ↦ (p σ : ℂ)) m μ = ((p μ + 2 * π * m μ : ℝ) : ℂ) from
      congrFun (aliasPoint_ofReal p m) μ, lineMeanSymbol_mul_neg_ofReal]
    exact Complex.zero_le_real.2 (by positivity)

/-- `X_μ ≥ 0` on the real cube, for every `n`. -/
theorem aliasX_nonneg {p : ι → ℝ} (hp : ∀ σ, |p σ| ≤ π) (μ : ι) :
    0 ≤ aliasX n (fun σ ↦ (p σ : ℂ)) μ :=
  aliasX_nonneg_of_abs_lt (fun σ ↦ (hp σ).trans_lt (by linarith [Real.pi_pos])) μ

/-- `Y ≥ 0` at a real point with `|p_σ| < 2π`, for every `n`. -/
theorem aliasY_nonneg_of_abs_lt {p : ι → ℝ} (hp : ∀ σ, |p σ| < 2 * π) :
    0 ≤ aliasY n (fun σ ↦ (p σ : ℂ)) := by
  refine sum_nonneg fun m hm ↦ div_nonneg ?_
    (pow_pos (fineLapSymbol_aliasPoint_pos_of_abs_lt hp hm) 2).le
  rw [aliasPoint_ofReal, boxMeanSymbol_mul_neg_ofReal]
  exact Complex.zero_le_real.2 (by positivity)

/-- `Y ≥ 0` on the real cube, for every `n`. -/
theorem aliasY_nonneg {p : ι → ℝ} (hp : ∀ σ, |p σ| ≤ π) :
    0 ≤ aliasY n (fun σ ↦ (p σ : ℂ)) :=
  aliasY_nonneg_of_abs_lt (fun σ ↦ (hp σ).trans_lt (by linarith [Real.pi_pos]))

omit [Fintype ι] [DecidableEq ι] in
/-- `u(x) u(-x) ≥ a²` at a real `x` with `|u(x)| ≥ a ≥ 0`, for every `n`. -/
theorem sq_le_lineMeanSymbol_mul_neg {a x : ℝ} (ha : 0 ≤ a) (hu : a ≤ ‖lineMeanSymbol n x‖) :
    ((a : ℝ) : ℂ) ^ 2 ≤ lineMeanSymbol n x * lineMeanSymbol n (-x) := by
  rw [lineMeanSymbol_mul_neg_ofReal, ← Complex.ofReal_pow]
  exact Complex.real_le_real.2 (pow_le_pow_left₀ ha hu 2)

omit [Fintype ι] [DecidableEq ι] in
/-- `u(x) u(-x) ≥ (2 / π)²` for `|x| ≤ π`, for every `n ≠ 0`. -/
theorem le_lineMeanSymbol_mul_neg (hn : n ≠ 0) {x : ℝ} (hx : |x| ≤ π) :
    ((2 / π : ℝ) : ℂ) ^ 2 ≤ lineMeanSymbol n x * lineMeanSymbol n (-x) :=
  sq_le_lineMeanSymbol_mul_neg (by positivity) (two_div_pi_le_norm_lineMeanSymbol hn hx)

omit [DecidableEq ι] in
/-- `U(p) U(-p) ≥ a^{2d}` at a real point with `|u(p_σ)| ≥ a ≥ 0`, for every `n`. -/
theorem pow_card_sq_le_boxMeanSymbol_mul_neg {p : ι → ℝ} {a : ℝ} (ha : 0 ≤ a)
    (hu : ∀ σ, a ≤ ‖lineMeanSymbol n (p σ)‖) :
    (((a : ℝ) : ℂ) ^ Fintype.card ι) ^ 2 ≤
      boxMeanSymbol n (fun σ ↦ (p σ : ℂ)) * boxMeanSymbol n (-fun σ ↦ (p σ : ℂ)) := by
  rw [boxMeanSymbol_mul_neg_ofReal, ← Complex.ofReal_pow, ← Complex.ofReal_pow]
  exact Complex.real_le_real.2
    (pow_le_pow_left₀ (pow_nonneg ha _) (pow_card_le_norm_boxMeanSymbol ha hu) 2)

omit [DecidableEq ι] in
/-- `U(p) U(-p) ≥ (2 / π)^{2d}` on the real cube, for every `n ≠ 0`. -/
theorem le_boxMeanSymbol_mul_neg (hn : n ≠ 0) {p : ι → ℝ} (hp : ∀ σ, |p σ| ≤ π) :
    (((2 / π : ℝ) : ℂ) ^ Fintype.card ι) ^ 2 ≤
      boxMeanSymbol n (fun σ ↦ (p σ : ℂ)) * boxMeanSymbol n (-fun σ ↦ (p σ : ℂ)) :=
  pow_card_sq_le_boxMeanSymbol_mul_neg (by positivity) fun σ ↦
    two_div_pi_le_norm_lineMeanSymbol hn (hp σ)

/-- **`N_μ ≥ a^{2d + 2}`** at a real point with `|p_σ| < 2π` and `|u(p_σ)| ≥ a ≥ 0`, for every
`n`. -/
theorem pow_le_aliasN {p : ι → ℝ} (hp : ∀ σ, |p σ| < 2 * π) {a : ℝ} (ha : 0 ≤ a)
    (hu : ∀ σ, a ≤ ‖lineMeanSymbol n (p σ)‖) (μ : ι) :
    ((a : ℝ) : ℂ) ^ (2 * Fintype.card ι + 2) ≤ aliasN n (fun σ ↦ (p σ : ℂ)) μ := by
  have h0 : (0 : ℂ) ≤ ((a : ℝ) : ℂ) := Complex.zero_le_real.2 ha
  have hU := pow_card_sq_le_boxMeanSymbol_mul_neg (n := n) ha hu
  have hu' := sq_le_lineMeanSymbol_mul_neg (n := n) ha (hu μ)
  rw [aliasN]
  refine le_add_of_le_of_nonneg ?_
    (mul_nonneg (fineLapSymbol_ofReal_nonneg p) (aliasX_nonneg_of_abs_lt hp μ))
  calc ((a : ℝ) : ℂ) ^ (2 * Fintype.card ι + 2)
      = (((a : ℝ) : ℂ) ^ Fintype.card ι) ^ 2 * ((a : ℝ) : ℂ) ^ 2 := by ring
    _ ≤ _ := mul_le_mul hU hu' (pow_nonneg h0 _) ((pow_nonneg (pow_nonneg h0 _) _).trans hU)

/-- **`N_μ ≥ (2 / π)^{2d + 2}`** on the real cube, for every `n ≠ 0`. -/
theorem le_aliasN (hn : n ≠ 0) {p : ι → ℝ} (hp : ∀ σ, |p σ| ≤ π) (μ : ι) :
    ((2 / π : ℝ) : ℂ) ^ (2 * Fintype.card ι + 2) ≤ aliasN n (fun σ ↦ (p σ : ℂ)) μ :=
  pow_le_aliasN (fun σ ↦ (hp σ).trans_lt (by linarith [Real.pi_pos])) (by positivity)
    (fun σ ↦ two_div_pi_le_norm_lineMeanSymbol hn (hp σ)) μ

/-- **`N_G ≥ a^{2d}`** at a real point with `|p_σ| < 2π` and `|u(p_σ)| ≥ a ≥ 0`, for every `n`. -/
theorem pow_le_aliasNG {p : ι → ℝ} (hp : ∀ σ, |p σ| < 2 * π) {a : ℝ} (ha : 0 ≤ a)
    (hu : ∀ σ, a ≤ ‖lineMeanSymbol n (p σ)‖) :
    ((a : ℝ) : ℂ) ^ (2 * Fintype.card ι) ≤ aliasNG n (fun σ ↦ (p σ : ℂ)) := by
  have hU := pow_card_sq_le_boxMeanSymbol_mul_neg (n := n) ha hu
  rw [aliasNG, mul_comm 2, pow_mul]
  exact le_add_of_le_of_nonneg hU (mul_nonneg
    (pow_nonneg (fineLapSymbol_ofReal_nonneg p) 2) (aliasY_nonneg_of_abs_lt hp))

/-- **`N_G ≥ (2 / π)^{2d}`** on the real cube, for every `n ≠ 0`. -/
theorem le_aliasNG (hn : n ≠ 0) {p : ι → ℝ} (hp : ∀ σ, |p σ| ≤ π) :
    ((2 / π : ℝ) : ℂ) ^ (2 * Fintype.card ι) ≤ aliasNG n (fun σ ↦ (p σ : ℂ)) :=
  pow_le_aliasNG (fun σ ↦ (hp σ).trans_lt (by linarith [Real.pi_pos])) (by positivity) fun σ ↦
    two_div_pi_le_norm_lineMeanSymbol hn (hp σ)

/-- **`Π ≥ a^{(2d + 2) d}`** at a real point with `|p_σ| < 2π` and `|u(p_σ)| ≥ a ≥ 0`: at
`D_0 = 0`, `Π = ∏ N`; otherwise by the `Π` identity
`D_0 Π = U_0 U_0^* ∑_μ u_μ u_μ^* s_μ² ∏_{ν ≠ μ} N_ν`; for every `n`. -/
theorem pow_le_aliasPi {p : ι → ℝ} (hp : ∀ σ, |p σ| < 2 * π) {a : ℝ} (ha : 0 ≤ a)
    (hu : ∀ σ, a ≤ ‖lineMeanSymbol n (p σ)‖) :
    ((a : ℝ) : ℂ) ^ ((2 * Fintype.card ι + 2) * Fintype.card ι) ≤
      aliasPi n (fun σ ↦ (p σ : ℂ)) := by
  set p' : ι → ℂ := fun σ ↦ (p σ : ℂ) with hp'
  set b : ℂ := ((a : ℝ) : ℂ)
  set A : ℂ := b ^ (2 * Fintype.card ι + 2) with hA
  have h0 : (0 : ℂ) ≤ b := Complex.zero_le_real.2 ha
  have hA0 : 0 ≤ A := pow_nonneg h0 _
  have hN : ∀ μ, A ≤ aliasN n p' μ := pow_le_aliasN hp ha hu
  have hs : ∀ σ, 0 ≤ fineSineSymbol n (p' σ) ^ 2 := fun σ ↦ by
    rw [hp', fineSineSymbol_ofReal, ← Complex.ofReal_pow]
    exact Complex.zero_le_real.2 (sq_nonneg _)
  rw [pow_mul]
  by_cases hD : fineLapSymbol n p' = 0
  · have hs0 : ∀ σ, fineSineSymbol n (p' σ) ^ 2 = 0 := fun σ ↦
      (Finset.sum_eq_zero_iff_of_nonneg (fun σ _ ↦ hs σ)).1 hD σ (mem_univ σ)
    simp only [aliasPi, hs0, zero_mul, sum_const_zero, sub_zero]
    rw [← card_univ, ← prod_const]
    exact Finset.prod_le_prod₀ (fun _ _ ↦ hA0) fun μ _ ↦ hN μ
  have hDpos : 0 < fineLapSymbol n p' := lt_of_le_of_ne (fineLapSymbol_ofReal_nonneg p) (Ne.symm hD)
  obtain ⟨μ₀⟩ : Nonempty ι := by
    by_contra hι
    rw [not_nonempty_iff] at hι
    exact hD (by simp [fineLapSymbol])
  obtain ⟨k, hk⟩ : ∃ k, Fintype.card ι = k + 1 :=
    ⟨Fintype.card ι - 1, by have := Fintype.card_pos_iff.2 ⟨μ₀⟩; omega⟩
  have key := boxMeanSymbol_mul_neg_mul_sum_eq (n := n) p'
  -- termwise lower bound of the `Π` identity
  have hterm : ∀ μ, b ^ 2 * A ^ (Fintype.card ι - 1) * fineSineSymbol n (p' μ) ^ 2 ≤
      lineMeanSymbol n (p' μ) * lineMeanSymbol n (-p' μ) * fineSineSymbol n (p' μ) ^ 2 *
        ∏ ν ∈ univ.erase μ, aliasN n p' ν := fun μ ↦ by
    have hu' : b ^ 2 ≤ lineMeanSymbol n (p' μ) * lineMeanSymbol n (-p' μ) :=
      sq_le_lineMeanSymbol_mul_neg ha (hu μ)
    have hP : A ^ (Fintype.card ι - 1) ≤ ∏ ν ∈ univ.erase μ, aliasN n p' ν := by
      rw [← card_univ, ← card_erase_of_mem (mem_univ μ), ← prod_const]
      exact Finset.prod_le_prod₀ (fun _ _ ↦ hA0) fun ν _ ↦ hN ν
    calc b ^ 2 * A ^ (Fintype.card ι - 1) * fineSineSymbol n (p' μ) ^ 2
        = b ^ 2 * fineSineSymbol n (p' μ) ^ 2 * A ^ (Fintype.card ι - 1) := by ring
      _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_right hu' (hs μ)) hP (pow_nonneg hA0 _)
          (mul_nonneg ((pow_nonneg h0 2).trans hu') (hs μ))
  have hsum : b ^ 2 * A ^ (Fintype.card ι - 1) * fineLapSymbol n p' ≤
      ∑ μ, lineMeanSymbol n (p' μ) * lineMeanSymbol n (-p' μ) * fineSineSymbol n (p' μ) ^ 2 *
        ∏ ν ∈ univ.erase μ, aliasN n p' ν := by
    rw [fineLapSymbol, mul_sum]
    exact sum_le_sum fun μ _ ↦ hterm μ
  have hU : (b ^ Fintype.card ι) ^ 2 ≤ boxMeanSymbol n p' * boxMeanSymbol n (-p') :=
    pow_card_sq_le_boxMeanSymbol_mul_neg ha hu
  have hlow : A ^ Fintype.card ι * fineLapSymbol n p' ≤ fineLapSymbol n p' * aliasPi n p' := by
    rw [← key]
    have hid : A ^ Fintype.card ι * fineLapSymbol n p' =
        (b ^ Fintype.card ι) ^ 2 * (b ^ 2 * A ^ (Fintype.card ι - 1) * fineLapSymbol n p') := by
      rw [hA, hk, Nat.add_sub_cancel]; ring
    rw [hid]
    exact mul_le_mul hU hsum
      (mul_nonneg (mul_nonneg (pow_nonneg h0 _) (pow_nonneg hA0 _)) hDpos.le)
      ((pow_nonneg (pow_nonneg h0 _) _).trans hU)
  have hinv : 0 ≤ (fineLapSymbol n p')⁻¹ := inv_nonneg.2 hDpos.le
  calc A ^ Fintype.card ι = (fineLapSymbol n p')⁻¹ * (A ^ Fintype.card ι * fineLapSymbol n p') := by
        field_simp
    _ ≤ (fineLapSymbol n p')⁻¹ * (fineLapSymbol n p' * aliasPi n p') :=
        mul_le_mul_of_nonneg_left hlow hinv
    _ = aliasPi n p' := by field_simp

/-- **`Π ≥ (2 / π)^{(2d + 2) d}`** on the real cube, for every `n ≠ 0`. -/
theorem le_aliasPi (hn : n ≠ 0) {p : ι → ℝ} (hp : ∀ σ, |p σ| ≤ π) :
    ((2 / π : ℝ) : ℂ) ^ ((2 * Fintype.card ι + 2) * Fintype.card ι) ≤
      aliasPi n (fun σ ↦ (p σ : ℂ)) :=
  pow_le_aliasPi (fun σ ↦ (hp σ).trans_lt (by linarith [Real.pi_pos])) (by positivity) fun σ ↦
    two_div_pi_le_norm_lineMeanSymbol hn (hp σ)

theorem aliasN_ofReal_ne_zero (hn : n ≠ 0) {p : ι → ℝ} (hp : ∀ σ, |p σ| ≤ π) (μ : ι) :
    aliasN n (fun σ ↦ (p σ : ℂ)) μ ≠ 0 :=
  (lt_of_lt_of_le (pow_pos (Complex.zero_lt_real.2 (by positivity)) _) (le_aliasN hn hp μ)).ne'

theorem aliasNG_ofReal_ne_zero (hn : n ≠ 0) {p : ι → ℝ} (hp : ∀ σ, |p σ| ≤ π) :
    aliasNG n (fun σ ↦ (p σ : ℂ)) ≠ 0 :=
  (lt_of_lt_of_le (pow_pos (Complex.zero_lt_real.2 (by positivity)) _) (le_aliasNG hn hp)).ne'

theorem aliasPi_ofReal_ne_zero (hn : n ≠ 0) {p : ι → ℝ} (hp : ∀ σ, |p σ| ≤ π) :
    aliasPi n (fun σ ↦ (p σ : ℂ)) ≠ 0 :=
  (lt_of_lt_of_le (pow_pos (Complex.zero_lt_real.2 (by positivity)) _) (le_aliasPi hn hp)).ne'

end RealPositivity

/-! ### One direction on a complex strip -/

section StripOneDirection

variable {n : ℕ}

/-- `‖u(s)‖ ≤ e^{|Im s| / 2}`. -/
theorem norm_lineMeanSymbol_le (hn : n ≠ 0) (s : ℂ) :
    ‖lineMeanSymbol n s‖ ≤ Real.exp (|s.im| / 2) := by
  have hnR : (0 : ℝ) < n := Nat.cast_pos.2 (Nat.pos_of_ne_zero hn)
  have hterm : ∀ k ∈ range n,
      ‖cexp (I * s * ((k : ℂ) - (n / 2 : ℕ)) / n)‖ ≤ Real.exp (|s.im| / 2) := by
    intro k hk
    have hk' : (k : ℝ) + 1 ≤ n := by exact_mod_cast mem_range.1 hk
    have h1 : ((n / 2 : ℕ) : ℝ) * 2 ≤ n := by exact_mod_cast Nat.div_mul_le_self n 2
    have h2 : (n : ℝ) ≤ ((n / 2 : ℕ) : ℝ) * 2 + 1 := by
      exact_mod_cast (by omega : n ≤ n / 2 * 2 + 1)
    have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    set c : ℝ := ((k : ℝ) - (n / 2 : ℕ)) / n with hc_def
    have hc : |c| ≤ 1 / 2 := by
      rw [hc_def, abs_div, abs_of_pos hnR, div_le_iff₀ hnR, abs_le]
      constructor <;> linarith
    have he : I * s * ((k : ℂ) - (n / 2 : ℕ)) / n = I * s * (c : ℂ) := by
      rw [hc_def]; push_cast; ring
    have hre : (I * s * (c : ℂ)).re = -(s.im * c) := by
      rw [mul_comm _ (c : ℂ), Complex.re_ofReal_mul, Complex.I_mul_re]; ring
    rw [he, Complex.norm_exp, Real.exp_le_exp, hre]
    calc -(s.im * c) ≤ |s.im * c| := neg_le_abs _
      _ = |s.im| * |c| := abs_mul _ _
      _ ≤ |s.im| * (1 / 2) := mul_le_mul_of_nonneg_left hc (abs_nonneg _)
      _ = |s.im| / 2 := by ring
  rw [lineMeanSymbol, norm_mul, norm_inv, Complex.norm_natCast]
  calc (n : ℝ)⁻¹ * ‖∑ k ∈ range n, cexp (I * s * ((k : ℂ) - (n / 2 : ℕ)) / n)‖
      ≤ (n : ℝ)⁻¹ * ∑ _k ∈ range n, Real.exp (|s.im| / 2) :=
        mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (sum_le_sum hterm)) (by positivity)
    _ = Real.exp (|s.im| / 2) := by
        rw [sum_const, card_range, nsmul_eq_mul]; field_simp

/-- `‖u(s)‖ ‖s_n(s)‖ ≤ 2 e^{|Im s|}` for every `n ≠ 0`: the phase of
`lineMeanSymbol_mul_fineSineSymbol_eq` has modulus at most `e^{|Im s| / 2}`. -/
theorem norm_lineMeanSymbol_mul_norm_fineSineSymbol_le_exp (hn : n ≠ 0) (s : ℂ) :
    ‖lineMeanSymbol n s‖ * ‖fineSineSymbol n s‖ ≤ 2 * Real.exp |s.im| := by
  have hnR : (1 : ℝ) ≤ n := Nat.one_le_cast.2 (Nat.pos_of_ne_zero hn)
  have h0 : (0 : ℝ) ≤ ((n / 2 : ℕ) : ℝ) := Nat.cast_nonneg _
  have h1 : ((n / 2 : ℕ) : ℝ) * 2 ≤ n := by exact_mod_cast Nat.div_mul_le_self n 2
  set c : ℝ := ((n : ℝ) - 2 * ((n / 2 : ℕ) : ℝ) - 1) / (2 * n) with hc_def
  have hc : |c| ≤ 1 / 2 := by
    rw [hc_def, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 * n),
      div_le_iff₀ (by positivity), abs_le]
    constructor <;> linarith
  have he : I * s * ((n : ℂ) - 2 * ((n / 2 : ℕ) : ℂ) - 1) / (2 * n) = I * s * (c : ℂ) := by
    rw [hc_def]; push_cast; ring
  have hre : (I * s * (c : ℂ)).re = -(s.im * c) := by
    rw [mul_comm _ (c : ℂ), Complex.re_ofReal_mul, Complex.I_mul_re]; ring
  have hE : Real.exp (I * s * (c : ℂ)).re ≤ Real.exp (|s.im| / 2) := by
    rw [hre, Real.exp_le_exp]
    calc -(s.im * c) ≤ |s.im * c| := neg_le_abs _
      _ = |s.im| * |c| := abs_mul _ _
      _ ≤ |s.im| * (1 / 2) := mul_le_mul_of_nonneg_left hc (abs_nonneg _)
      _ = |s.im| / 2 := by ring
  have hS : ‖Complex.sin (s / 2)‖ ≤ Real.exp (|s.im| / 2) := by
    refine (Complex.norm_sin_le_exp_abs_im _).trans_eq ?_
    congr 1
    simp [abs_div]
  rw [← norm_mul, lineMeanSymbol_mul_fineSineSymbol_eq hn, he, norm_mul, norm_mul,
    Complex.norm_two, Complex.norm_exp]
  calc Real.exp (I * s * (c : ℂ)).re * (2 * ‖Complex.sin (s / 2)‖)
      ≤ Real.exp (|s.im| / 2) * (2 * Real.exp (|s.im| / 2)) := by gcongr
    _ = 2 * Real.exp |s.im| := by rw [mul_left_comm, ← Real.exp_add, add_halves]

theorem two_mul_abs_sin_le_norm_fineSineSymbol (hn : n ≠ 0) (s : ℂ) :
    2 * n * |Real.sin (s.re / (2 * n))| ≤ ‖fineSineSymbol n s‖ := by
  have e : s / (2 * (n : ℂ)) = s / ((2 * n : ℝ) : ℂ) := by push_cast; ring
  have h := Complex.abs_sin_re_le_norm_sin (s / ((2 * n : ℝ) : ℂ))
  rw [Complex.div_ofReal_re] at h
  rw [fineSineSymbol, e, norm_mul, norm_mul, Complex.norm_two, Complex.norm_natCast]
  gcongr

/-- `a |Re s| ≤ ‖s_n(s)‖` when `|Re s| ≤ 2 n θ` and `sin` has slope `a` on `[0, θ]`. -/
theorem mul_abs_re_le_norm_fineSineSymbol (hn : n ≠ 0) {a θ : ℝ}
    (ha : ∀ x, 0 ≤ x → x ≤ θ → a * x ≤ Real.sin x) {s : ℂ} (hs : |s.re| ≤ 2 * n * θ) :
    a * |s.re| ≤ ‖fineSineSymbol n s‖ := by
  have hnR : (0 : ℝ) < n := Nat.cast_pos.2 (Nat.pos_of_ne_zero hn)
  have h2n : (0 : ℝ) < 2 * n := by positivity
  have ht : |s.re / (2 * n)| ≤ θ := by
    rw [abs_div, abs_of_pos h2n, div_le_iff₀ h2n]; linarith
  have hsin := mul_abs_le_abs_sin ha ht
  refine le_trans ?_ (two_mul_abs_sin_le_norm_fineSineSymbol hn s)
  rw [abs_div, abs_of_pos h2n] at hsin
  calc a * |s.re| = 2 * n * (a * (|s.re| / (2 * n))) := by field_simp
    _ ≤ 2 * n * |Real.sin (s.re / (2 * n))| := by gcongr

/-- `Re s_n(s)² ≥ a² (Re s)² - (1 + (Im s / 2n)²) (Im s)²` when `|Re s| ≤ 2 n θ`, `|Im s| ≤ 2 n`
and `sin` has slope `a` on `[0, θ]` (`sinh² y ≤ y² (1 + y²)`). -/
theorem sub_mul_sq_le_re_fineSineSymbol_sq (hn : n ≠ 0) {a θ : ℝ} (ha0 : 0 ≤ a)
    (ha : ∀ x, 0 ≤ x → x ≤ θ → a * x ≤ Real.sin x) {s : ℂ} (hs : |s.re| ≤ 2 * n * θ)
    (hsi : |s.im| ≤ 2 * n) :
    a ^ 2 * s.re ^ 2 - (1 + (s.im / (2 * n)) ^ 2) * s.im ^ 2 ≤ (fineSineSymbol n s ^ 2).re := by
  have hnR : (0 : ℝ) < n := Nat.cast_pos.2 (Nat.pos_of_ne_zero hn)
  have h2n : (0 : ℝ) < 2 * n := by positivity
  set z : ℂ := s / ((2 * n : ℝ) : ℂ) with hz_def
  have hzr : z.re = s.re / (2 * n) := by rw [hz_def, Complex.div_ofReal_re]
  have hzi : z.im = s.im / (2 * n) := by rw [hz_def, Complex.div_ofReal_im]
  have hsq : fineSineSymbol n s ^ 2 = ((4 * n ^ 2 : ℝ) : ℂ) * Complex.sin z ^ 2 := by
    rw [fineSineSymbol, hz_def]; push_cast; ring
  rw [hsq, Complex.re_ofReal_mul]
  have hsin : a * |z.re| ≤ |Real.sin z.re| := mul_abs_le_abs_sin ha (by
    rw [hzr, abs_div, abs_of_pos h2n, div_le_iff₀ h2n]; linarith)
  have h2 : Real.sinh z.im ^ 2 ≤ z.im ^ 2 * (1 + z.im ^ 2) :=
    Real.sinh_sq_le_sq_mul_one_add_sq (by
      rw [hzi, abs_div, abs_of_pos h2n, div_le_iff₀ h2n]; linarith)
  have h1 : a ^ 2 * z.re ^ 2 ≤ Real.sin z.re ^ 2 := by
    have := pow_le_pow_left₀ (by positivity) hsin 2
    rwa [mul_pow, sq_abs, sq_abs] at this
  have h3 := Complex.sin_sq_sub_sinh_sq_le_re_sin_sq z
  calc a ^ 2 * s.re ^ 2 - (1 + (s.im / (2 * n)) ^ 2) * s.im ^ 2 =
        4 * n ^ 2 * (a ^ 2 * z.re ^ 2 - z.im ^ 2 * (1 + z.im ^ 2)) := by
        rw [hzr, hzi]; field_simp; ring
    _ ≤ 4 * n ^ 2 * (Complex.sin z ^ 2).re :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)

/-- `Re s_n(s)² ≥ a² (Re s)² - 4 (Im s)²` when `|Re s| ≤ 2 n θ`, `|Im s| ≤ 2 n`. -/
theorem re_fineSineSymbol_sq_ge (hn : n ≠ 0) {a θ : ℝ} (ha0 : 0 ≤ a)
    (ha : ∀ x, 0 ≤ x → x ≤ θ → a * x ≤ Real.sin x) {s : ℂ} (hs : |s.re| ≤ 2 * n * θ)
    (hsi : |s.im| ≤ 2 * n) :
    a ^ 2 * s.re ^ 2 - 4 * s.im ^ 2 ≤ (fineSineSymbol n s ^ 2).re := by
  refine le_trans ?_ (sub_mul_sq_le_re_fineSineSymbol_sq hn ha0 ha hs hsi)
  have h2n : (0 : ℝ) < 2 * n := by have := Nat.pos_of_ne_zero hn; positivity
  have h1 : (s.im / (2 * n)) ^ 2 ≤ 1 := (sq_le_one_iff_abs_le_one _).2 (by
    rw [abs_div, abs_of_pos h2n, div_le_one h2n]; exact hsi)
  nlinarith [sq_nonneg s.im]

/-- `‖d(s)‖ ≤ ‖s‖ e^{‖s‖ / n}`. -/
theorem norm_fineDiffSymbol_le (hn : n ≠ 0) (s : ℂ) :
    ‖fineDiffSymbol n s‖ ≤ ‖s‖ * Real.exp (‖s‖ / n) := by
  have hnR : (0 : ℝ) < n := Nat.cast_pos.2 (Nat.pos_of_ne_zero hn)
  have h := Complex.norm_exp_sub_one_le_mul_exp (I * s / n)
  have e : ‖I * s / n‖ = ‖s‖ / n := by
    rw [norm_div, norm_mul, Complex.norm_I, one_mul, Complex.norm_natCast]
  rw [e] at h
  rw [fineDiffSymbol, norm_mul, Complex.norm_natCast]
  calc (n : ℝ) * ‖cexp (I * s / n) - 1‖ ≤ n * (‖s‖ / n * Real.exp (‖s‖ / n)) := by gcongr
    _ = ‖s‖ * Real.exp (‖s‖ / n) := by field_simp

/-- `‖V(-s)‖ ≤ e^{|Im s| / 2} ‖u(-s)‖`, for every `n ≠ 0`. -/
theorem norm_pathMeanSymbol_neg_le (hn : n ≠ 0) (s : ℂ) :
    ‖pathMeanSymbol n (-s)‖ ≤ Real.exp (|s.im| / 2) * ‖lineMeanSymbol n (-s)‖ := by
  have hnR : (0 : ℝ) < n := Nat.cast_pos.2 (Nat.pos_of_ne_zero hn)
  rw [pathMeanSymbol, norm_mul]
  gcongr
  set c : ℝ := ((n / 2 : ℕ) : ℝ) / n with hc_def
  have he : I * ((n / 2 : ℕ) : ℂ) * -s / n = I * s * ((-c : ℝ) : ℂ) := by
    rw [hc_def]; push_cast; ring
  have hc0 : 0 ≤ c := by positivity
  have hc1 : c ≤ 1 / 2 := by
    rw [hc_def, div_le_iff₀ hnR]
    have : ((n / 2 : ℕ) : ℝ) * 2 ≤ n := by exact_mod_cast Nat.div_mul_le_self n 2
    linarith
  rw [he, Complex.norm_exp, Real.exp_le_exp, mul_comm _ ((-c : ℝ) : ℂ), Complex.re_ofReal_mul,
    Complex.I_mul_re]
  calc -c * -s.im = s.im * c := by ring
    _ ≤ |s.im| * c := mul_le_mul_of_nonneg_right (le_abs_self _) hc0
    _ ≤ |s.im| * (1 / 2) := mul_le_mul_of_nonneg_left hc1 (abs_nonneg _)
    _ = |s.im| / 2 := by ring

/-- `‖ρ(s)‖ ≤ e^{|Im s|} + 1`. -/
theorem norm_coarseDiffSymbol_le (s : ℂ) : ‖coarseDiffSymbol s‖ ≤ Real.exp |s.im| + 1 := by
  rw [coarseDiffSymbol]
  refine (norm_sub_le _ _).trans ?_
  rw [Complex.norm_exp, norm_one, Complex.I_mul_re]
  gcongr
  exact neg_le_abs _

end StripOneDirection

/-! ### The aliases on a complex rectangle -/

section AliasBounds

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [Fintype ι] [DecidableEq ι] in
theorem aliasPoint_re (p : ι → ℂ) (m : ι → ℤ) (σ : ι) :
    (aliasPoint p m σ).re = (p σ).re + 2 * π * m σ := by
  simp [aliasPoint]

omit [Fintype ι] [DecidableEq ι] in
theorem aliasPoint_im (p : ι → ℂ) (m : ι → ℤ) (σ : ι) : (aliasPoint p m σ).im = (p σ).im := by
  simp [aliasPoint]

omit [Fintype ι] [DecidableEq ι] in
theorem aliasPoint_zero (p : ι → ℂ) : aliasPoint p 0 = p := by
  funext σ; simp [aliasPoint]

/-- A block offset has `|m_σ| ≤ ⌊n/2⌋`, for every `n`. -/
theorem abs_le_of_mem_blockOffsets {n : ℕ} {m : ι → ℤ}
    (hm : m ∈ blockOffsets (ι := ι) n) (σ : ι) : |(m σ : ℝ)| ≤ ((n / 2 : ℕ) : ℝ) := by
  have hb := mem_blockOffsets.1 hm σ
  have h1 : -((n / 2 : ℕ) : ℤ) ≤ m σ := hb.1
  have h2 : m σ ≤ ((n / 2 : ℕ) : ℤ) := by have := hb.2; omega
  have h1' : ((-((n / 2 : ℕ) : ℤ) : ℤ) : ℝ) ≤ (m σ : ℝ) := Int.cast_le.2 h1
  have h2' : ((m σ : ℤ) : ℝ) ≤ (((n / 2 : ℕ) : ℤ) : ℝ) := Int.cast_le.2 h2
  rw [Int.cast_neg, Int.cast_natCast] at h1'
  rw [Int.cast_natCast] at h2'
  exact abs_le.2 ⟨h1', h2'⟩

omit [Fintype ι] [DecidableEq ι] in
theorem abs_re_aliasPoint_le_add (p : ι → ℂ) (m : ι → ℤ) (σ : ι) :
    |(aliasPoint p m σ).re| ≤ |(p σ).re| + 2 * π * |(m σ : ℝ)| := by
  rw [aliasPoint_re]
  calc |(p σ).re + 2 * π * m σ| ≤ |(p σ).re| + |2 * π * m σ| := abs_add_le _ _
    _ = |(p σ).re| + 2 * π * |(m σ : ℝ)| := by
        rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * π)]

omit [DecidableEq ι] in
/-- `|q_m|_1 = ∑_j |q_{m,j}| ≤ d (a + b + 2π) r` when `|Re p_j| ≤ a`, `|Im p_j| ≤ b`,
`|m_j| ≤ r` and `1 ≤ r`. -/
theorem sum_norm_aliasPoint_le {p : ι → ℂ} {a b r : ℝ} (hp : ∀ j, |(p j).re| ≤ a)
    (hpi : ∀ j, |(p j).im| ≤ b) {m : ι → ℤ} (hr : 1 ≤ r) (hm : ∀ j, |(m j : ℝ)| ≤ r) :
    ∑ j, ‖aliasPoint p m j‖ ≤ Fintype.card ι * ((a + b + 2 * π) * r) := by
  calc ∑ j, ‖aliasPoint p m j‖ ≤ ∑ _j : ι, (a + b + 2 * π) * r := sum_le_sum fun j _ ↦ by
        have h1 := Complex.norm_le_abs_re_add_abs_im (aliasPoint p m j)
        have h2 := abs_re_aliasPoint_le_add p m j
        rw [aliasPoint_im] at h1
        have hab : a + b ≤ (a + b) * r := le_mul_of_one_le_right
          (add_nonneg ((abs_nonneg _).trans (hp j)) ((abs_nonneg _).trans (hpi j))) hr
        have hmr : 2 * π * |(m j : ℝ)| ≤ 2 * π * r :=
          mul_le_mul_of_nonneg_left (hm j) (by positivity)
        linarith [hp j, hpi j]
    _ = _ := by rw [sum_const, card_univ, nsmul_eq_mul]

/-- The aliases of the rectangle `|Re p_σ| ≤ 5π/4` stay in `|Re q / 2n| ≤ 13π/16`, for every
`n ≠ 0` (`|Re q| ≤ 5π/4 + 2π⌊n/2⌋`; `n = 1` has only `m = 0`). -/
theorem abs_re_aliasPoint_le {n : ℕ} (hn : n ≠ 0) {p : ι → ℂ}
    (hp : ∀ σ, |(p σ).re| ≤ 5 * π / 4) {m : ι → ℤ} (hm : m ∈ blockOffsets (ι := ι) n)
    (σ : ι) : |(aliasPoint p m σ).re| ≤ 2 * n * (13 * π / 16) := by
  have h1 := abs_le_of_mem_blockOffsets hm σ
  have h2 := hp σ
  have h3 := abs_re_aliasPoint_le_add p m σ
  have h4 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 2 * π)
  have hk : (10 : ℝ) + 16 * ((n / 2 : ℕ) : ℝ) ≤ 13 * n := by
    exact_mod_cast (by omega : 10 + 16 * (n / 2) ≤ 13 * n)
  have h5 := mul_le_mul_of_nonneg_left hk Real.pi_pos.le
  linarith

/-- For odd `n` the aliases of the rectangle `|Re p_σ| ≤ 5π/4` stay in `|Re q / 2n| ≤ 5π/8`
(`|m_σ| ≤ (n - 1)/2`, `|Re q| ≤ 5π/4 + π (n - 1)`). -/
theorem abs_re_aliasPoint_le_of_odd {n : ℕ} (hn : Odd n) {p : ι → ℂ}
    (hp : ∀ σ, |(p σ).re| ≤ 5 * π / 4) {m : ι → ℤ} (hm : m ∈ blockOffsets (ι := ι) n)
    (σ : ι) : |(aliasPoint p m σ).re| ≤ 2 * n * (5 * π / 8) := by
  have h1 := abs_le_of_mem_blockOffsets hm σ
  have h2 := hp σ
  have h3 := abs_re_aliasPoint_le_add p m σ
  have h4 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 2 * π)
  obtain ⟨k, rfl⟩ := hn
  have hk : (2 * k + 1) / 2 = k := by omega
  rw [hk] at h4
  have h5 : (0 : ℝ) ≤ π * k := by positivity
  push_cast
  linarith

omit [Fintype ι] [DecidableEq ι] in
/-- A nonzero alias coordinate moves the real part by at least `3π/4 |m_σ|`. -/
theorem mul_abs_le_abs_re_aliasPoint {p : ι → ℂ} (hp : ∀ σ, |(p σ).re| ≤ 5 * π / 4)
    (m : ι → ℤ) {σ : ι} (hmσ : m σ ≠ 0) :
    3 * π / 4 * |(m σ : ℝ)| ≤ |(aliasPoint p m σ).re| := by
  rw [aliasPoint_re]
  have h1 : (1 : ℝ) ≤ |(m σ : ℝ)| := by exact_mod_cast Int.one_le_abs hmσ
  have h2 := hp σ
  have h3 := abs_sub ((p σ).re + 2 * π * m σ) ((p σ).re)
  rw [add_sub_cancel_left, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * π)] at h3
  have h4 := mul_le_mul_of_nonneg_left h1 Real.pi_pos.le
  linarith

omit [DecidableEq ι] in
theorem one_le_sum_sq {m : ι → ℤ} (hm : m ≠ 0) : (1 : ℝ) ≤ ∑ σ, (m σ : ℝ) ^ 2 := by
  obtain ⟨σ, hσ⟩ : ∃ σ, m σ ≠ 0 := by
    by_contra! h
    exact hm (funext h)
  have h1 : (1 : ℝ) ≤ (m σ : ℝ) ^ 2 :=
    (one_le_sq_iff_one_le_abs _).2 (by exact_mod_cast Int.one_le_abs hσ)
  exact h1.trans (single_le_sum (f := fun τ ↦ (m τ : ℝ) ^ 2) (fun _ _ ↦ sq_nonneg _)
    (mem_univ σ))

/-- **`|u(s)| ≤ C / ⟨k⟩`** at a point with `|Im s| ≤ 1/2`, `|Re s| ≤ 2n (13π/16)` and
`|Re s| ≥ (3π/4) |k|` when `k ≠ 0`, for every `n ≠ 0`, with `C = e (1 + 8 / (3π a))`, `a` a slope
of `sin` on `[0, 13π/16]`. -/
theorem norm_lineMeanSymbol_le_div_max {n : ℕ} (hn0 : n ≠ 0) {a : ℝ} (ha0 : 0 < a)
    (ha : ∀ x, 0 ≤ x → x ≤ 13 * π / 16 → a * x ≤ Real.sin x) {s : ℂ} {k : ℤ}
    (hsi : |s.im| ≤ 1 / 2) (hsr : |s.re| ≤ 2 * n * (13 * π / 16))
    (hk : k ≠ 0 → 3 * π / 4 * |(k : ℝ)| ≤ |s.re|) :
    ‖lineMeanSymbol n s‖ ≤ Real.exp 1 * (1 + 8 / (3 * π * a)) / max 1 |(k : ℝ)| := by
  have hu := (norm_lineMeanSymbol_le hn0 s).trans
    (Real.exp_le_exp.2 (by linarith : |s.im| / 2 ≤ 1))
  by_cases hk0 : k = 0
  · rw [hk0, Int.cast_zero, abs_zero, max_eq_left zero_le_one, div_one]
    exact hu.trans (le_mul_of_one_le_right (Real.exp_pos 1).le
      (le_add_of_nonneg_right (by positivity)))
  have h1 : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hk0
  rw [max_eq_right h1]
  have hus := norm_lineMeanSymbol_mul_norm_fineSineSymbol_le_exp hn0 s
  have hs := mul_abs_re_le_norm_fineSineSymbol hn0 ha hsr
  have hL : 0 < a * (3 * π / 4 * |(k : ℝ)|) := by positivity
  have hsL : a * (3 * π / 4 * |(k : ℝ)|) ≤ ‖fineSineSymbol n s‖ :=
    (mul_le_mul_of_nonneg_left (hk hk0) ha0.le).trans hs
  have hub : ‖lineMeanSymbol n s‖ ≤ 2 * Real.exp 1 / (a * (3 * π / 4 * |(k : ℝ)|)) := by
    rw [le_div_iff₀ hL]
    calc _ ≤ ‖lineMeanSymbol n s‖ * ‖fineSineSymbol n s‖ :=
          mul_le_mul_of_nonneg_left hsL (norm_nonneg _)
      _ ≤ 2 * Real.exp |s.im| := hus
      _ ≤ 2 * Real.exp 1 := by gcongr; linarith
  calc _ ≤ 2 * Real.exp 1 / (a * (3 * π / 4 * |(k : ℝ)|)) := hub
    _ = Real.exp 1 * (8 / (3 * π * a)) / |(k : ℝ)| := by field_simp; ring
    _ ≤ Real.exp 1 * (1 + 8 / (3 * π * a)) / |(k : ℝ)| := by gcongr; linarith

/-- **`|u(q_{m,σ})| ≤ C / ⟨m_σ⟩`** on the rectangle `|Re p| ≤ 5π/4`, `|Im p| ≤ 1/2`, for every
`n ≠ 0`, with `C = e (1 + 8 / (3π a))`, `a` a slope of `sin` on `[0, 13π/16]`. -/
theorem norm_lineMeanSymbol_aliasPoint_le {n : ℕ} (hn0 : n ≠ 0) {a : ℝ} (ha0 : 0 < a)
    (ha : ∀ x, 0 ≤ x → x ≤ 13 * π / 16 → a * x ≤ Real.sin x) {p : ι → ℂ}
    (hp : ∀ σ, |(p σ).re| ≤ 5 * π / 4) (hpi : ∀ σ, |(p σ).im| ≤ 1 / 2) {m : ι → ℤ}
    (hm : m ∈ blockOffsets (ι := ι) n) (σ : ι) :
    ‖lineMeanSymbol n (aliasPoint p m σ)‖ ≤
      Real.exp 1 * (1 + 8 / (3 * π * a)) / max 1 |(m σ : ℝ)| :=
  norm_lineMeanSymbol_le_div_max hn0 ha0 ha (by rw [aliasPoint_im]; exact hpi σ)
    (abs_re_aliasPoint_le hn0 hp hm σ) fun hk ↦ mul_abs_le_abs_re_aliasPoint hp m hk

/-- **`|u(-q_{m,σ})| ≤ C / ⟨m_σ⟩`**: the bound of `norm_lineMeanSymbol_aliasPoint_le` at the
reflected alias point, for every `n ≠ 0`. -/
theorem norm_lineMeanSymbol_neg_aliasPoint_le {n : ℕ} (hn0 : n ≠ 0) {a : ℝ} (ha0 : 0 < a)
    (ha : ∀ x, 0 ≤ x → x ≤ 13 * π / 16 → a * x ≤ Real.sin x) {p : ι → ℂ}
    (hp : ∀ σ, |(p σ).re| ≤ 5 * π / 4) (hpi : ∀ σ, |(p σ).im| ≤ 1 / 2) {m : ι → ℤ}
    (hm : m ∈ blockOffsets (ι := ι) n) (σ : ι) :
    ‖lineMeanSymbol n (-aliasPoint p m σ)‖ ≤
      Real.exp 1 * (1 + 8 / (3 * π * a)) / max 1 |(m σ : ℝ)| :=
  norm_lineMeanSymbol_le_div_max hn0 ha0 ha
    (by rw [Complex.neg_im, abs_neg, aliasPoint_im]; exact hpi σ)
    (by rw [Complex.neg_re, abs_neg]; exact abs_re_aliasPoint_le hn0 hp hm σ)
    fun hk ↦ by rw [Complex.neg_re, abs_neg]; exact mul_abs_le_abs_re_aliasPoint hp m hk

/-- **`|d(q_{m,σ})| ≤ C ⟨m_σ⟩`** on the rectangle, with `C = (4π + 1) e^{2π}`. -/
theorem norm_fineDiffSymbol_aliasPoint_le {n : ℕ} (hn0 : n ≠ 0) {p : ι → ℂ}
    (hp : ∀ σ, |(p σ).re| ≤ 5 * π / 4) (hpi : ∀ σ, |(p σ).im| ≤ 1 / 2) {m : ι → ℤ}
    (hm : m ∈ blockOffsets (ι := ι) n) (σ : ι) :
    ‖fineDiffSymbol n (aliasPoint p m σ)‖ ≤
      (4 * π + 1) * Real.exp (2 * π) * max 1 |(m σ : ℝ)| := by
  have hnR : (1 : ℝ) ≤ n := Nat.one_le_cast.2 (Nat.pos_of_ne_zero hn0)
  have hre := abs_re_aliasPoint_le hn0 hp hm σ
  have hre' := abs_re_aliasPoint_le_add p m σ
  have him : |(aliasPoint p m σ).im| ≤ 1 / 2 := by rw [aliasPoint_im]; exact hpi σ
  have hq := Complex.norm_le_abs_re_add_abs_im (aliasPoint p m σ)
  have hq1 : ‖aliasPoint p m σ‖ ≤ (4 * π + 1) * max 1 |(m σ : ℝ)| := by
    have := hp σ
    have hw1 := le_max_left 1 |(m σ : ℝ)|
    have hw2 := le_max_right 1 |(m σ : ℝ)|
    have h4 := mul_le_mul_of_nonneg_left hw1 (by positivity : (0 : ℝ) ≤ 2 * π + 1)
    have h5 := mul_le_mul_of_nonneg_left hw2 (by positivity : (0 : ℝ) ≤ 2 * π)
    nlinarith [Real.pi_gt_three]
  have hq2 : ‖aliasPoint p m σ‖ / (n : ℝ) ≤ 2 * π := by
    rw [div_le_iff₀ (by positivity)]
    have := mul_le_mul_of_nonneg_left hnR Real.pi_pos.le
    nlinarith [Real.pi_gt_three]
  refine (norm_fineDiffSymbol_le hn0 _).trans ?_
  calc ‖aliasPoint p m σ‖ * Real.exp (‖aliasPoint p m σ‖ / (n : ℝ))
      ≤ (4 * π + 1) * max 1 |(m σ : ℝ)| * Real.exp (2 * π) := by gcongr
    _ = _ := by ring

/-- **`Re D(q_m) ≥ c |m|²`** for the nonzero aliases of the rectangle `|Re p| ≤ 5π/4`,
`|Im p| ≤ c'`, when `4 d c'² ≤ a² (3π/4)² / 2`; `c = a² (3π/4)² / 2`. -/
theorem re_fineLapSymbol_aliasPoint_ge {n : ℕ} (hn0 : n ≠ 0) {a c : ℝ} (ha0 : 0 ≤ a)
    (ha : ∀ x, 0 ≤ x → x ≤ 13 * π / 16 → a * x ≤ Real.sin x) {p : ι → ℂ}
    (hp : ∀ σ, |(p σ).re| ≤ 5 * π / 4) (hpi : ∀ σ, |(p σ).im| ≤ c) (hc : c ≤ 1 / 2)
    (hcd : 4 * Fintype.card ι * c ^ 2 ≤ a ^ 2 * (3 * π / 4) ^ 2 / 2) {m : ι → ℤ}
    (hm : m ∈ nonzeroAliases (ι := ι) n) :
    a ^ 2 * (3 * π / 4) ^ 2 / 2 * ∑ σ, (m σ : ℝ) ^ 2 ≤
      (fineLapSymbol n (aliasPoint p m)).re := by
  obtain ⟨hm0, hmb⟩ := Finset.mem_erase.1 hm
  have hnR : (1 : ℝ) ≤ n := Nat.one_le_cast.2 (Nat.pos_of_ne_zero hn0)
  have hterm : ∀ σ, a ^ 2 * (3 * π / 4) ^ 2 * (m σ : ℝ) ^ 2 - 4 * c ^ 2 ≤
      (fineSineSymbol n (aliasPoint p m σ) ^ 2).re := by
    intro σ
    have h1 := re_fineSineSymbol_sq_ge hn0 ha0 ha (abs_re_aliasPoint_le hn0 hp hmb σ) (by
      rw [aliasPoint_im]; linarith [hpi σ])
    have h2 : (3 * π / 4) ^ 2 * (m σ : ℝ) ^ 2 ≤ (aliasPoint p m σ).re ^ 2 := by
      by_cases hmσ : m σ = 0
      · rw [hmσ, Int.cast_zero]; simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
          zero_pow, mul_zero]; positivity
      · have := pow_le_pow_left₀ (by positivity) (mul_abs_le_abs_re_aliasPoint hp m hmσ) 2
        rwa [mul_pow, sq_abs, sq_abs] at this
    have h3 : (aliasPoint p m σ).im ^ 2 ≤ c ^ 2 := by
      rw [aliasPoint_im, ← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hpi σ) 2
    have h4 := mul_le_mul_of_nonneg_left h2 (sq_nonneg a)
    linarith
  have hm1 : (1 : ℝ) ≤ ∑ σ, (m σ : ℝ) ^ 2 := one_le_sum_sq hm0
  have hK := mul_le_mul_of_nonneg_left hm1 (by positivity : (0 : ℝ) ≤ a ^ 2 * (3 * π / 4) ^ 2)
  rw [fineLapSymbol, Complex.re_sum]
  calc a ^ 2 * (3 * π / 4) ^ 2 / 2 * ∑ σ, (m σ : ℝ) ^ 2
      ≤ a ^ 2 * (3 * π / 4) ^ 2 * ∑ σ, (m σ : ℝ) ^ 2 - 4 * Fintype.card ι * c ^ 2 := by
        linarith
    _ = ∑ σ, (a ^ 2 * (3 * π / 4) ^ 2 * (m σ : ℝ) ^ 2 - 4 * c ^ 2) := by
        rw [sum_sub_distrib, ← mul_sum, sum_const, card_univ, nsmul_eq_mul]; ring
    _ ≤ _ := sum_le_sum fun σ _ ↦ hterm σ

/-- **`Re D(q_m) ≥ |m|²`** for the nonzero aliases of the rectangle `|Re p| ≤ 5π/4`,
`|Im p| ≤ 1/4`, for odd `n` and `d ≤ 3`: with `κ = sin (5π/8) / (5π/8)`,
`Re s_n(q)² ≥ κ² (Re q)² - (65/64) (Im q)²` and `κ² (3π/4)² ≥ (138/125)² ≥ 1 + 3 · 65/1024`. -/
theorem sum_sq_le_re_fineLapSymbol_aliasPoint_of_odd {n : ℕ} (hn : Odd n)
    (hd : Fintype.card ι ≤ 3) {p : ι → ℂ} (hp : ∀ σ, |(p σ).re| ≤ 5 * π / 4)
    (hpi : ∀ σ, |(p σ).im| ≤ 1 / 4) {m : ι → ℤ} (hm : m ∈ nonzeroAliases (ι := ι) n) :
    ∑ σ, (m σ : ℝ) ^ 2 ≤ (fineLapSymbol n (aliasPoint p m)).re := by
  obtain ⟨hm0, hmb⟩ := Finset.mem_erase.1 hm
  have hn0 : n ≠ 0 := hn.pos.ne'
  have hnR : (1 : ℝ) ≤ n := Nat.one_le_cast.2 hn.pos
  have hθ : (0 : ℝ) < 5 * π / 8 := by positivity
  have hθπ : 5 * π / 8 ≤ π := by linarith [Real.pi_pos]
  set κ : ℝ := Real.sin (5 * π / 8) / (5 * π / 8) with hκ
  have hκ0 : 0 ≤ κ :=
    (div_pos (Real.sin_pos_of_pos_of_lt_pi hθ (by linarith [Real.pi_pos])) hθ).le
  have ha : ∀ x, 0 ≤ x → x ≤ 5 * π / 8 → κ * x ≤ Real.sin x :=
    fun x hx hx' ↦ Real.div_mul_le_sin hθ hθπ hx hx'
  -- `κ (3π/4) = (6/5) cos (π/8) ≥ (6/5) (1 - π²/128) ≥ 138/125`
  have hK : (138 / 125 : ℝ) ≤ κ * (3 * π / 4) := by
    have e : κ * (3 * π / 4) = 6 / 5 * Real.cos (π / 8) := by
      rw [hκ, show 5 * π / 8 = π / 8 + π / 2 by ring, Real.sin_add_pi_div_two,
        div_mul_eq_mul_div, div_eq_iff (by positivity)]
      ring
    have hc := Real.one_sub_sq_div_two_le_cos (x := π / 8)
    have hπ := Real.pi_lt_d2
    have hπ0 := Real.pi_pos
    have hπ2 : π ^ 2 < 3.15 ^ 2 := pow_lt_pow_left₀ hπ hπ0.le two_ne_zero
    rw [e]
    linarith
  have hK2 : (138 / 125 : ℝ) ^ 2 ≤ κ ^ 2 * (3 * π / 4) ^ 2 := by
    rw [← mul_pow]; exact pow_le_pow_left₀ (by norm_num) hK 2
  have hterm : ∀ σ, κ ^ 2 * (3 * π / 4) ^ 2 * (m σ : ℝ) ^ 2 - 65 / 1024 ≤
      (fineSineSymbol n (aliasPoint p m σ) ^ 2).re := by
    intro σ
    have him : |(aliasPoint p m σ).im| ≤ 1 / 4 := by rw [aliasPoint_im]; exact hpi σ
    have h1 := sub_mul_sq_le_re_fineSineSymbol_sq hn0 hκ0 ha
      (abs_re_aliasPoint_le_of_odd hn hp hmb σ) (by linarith)
    have h2 : (3 * π / 4) ^ 2 * (m σ : ℝ) ^ 2 ≤ (aliasPoint p m σ).re ^ 2 := by
      by_cases hmσ : m σ = 0
      · rw [hmσ, Int.cast_zero]; simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
          zero_pow, mul_zero]; positivity
      · have := pow_le_pow_left₀ (by positivity) (mul_abs_le_abs_re_aliasPoint hp m hmσ) 2
        rwa [mul_pow, sq_abs, sq_abs] at this
    have h3 : (aliasPoint p m σ).im ^ 2 ≤ 1 / 16 := by
      rw [← sq_abs]; nlinarith [abs_nonneg (aliasPoint p m σ).im]
    have h4 : ((aliasPoint p m σ).im / (2 * n)) ^ 2 ≤ 1 / 64 := by
      rw [div_pow, div_le_iff₀ (by positivity)]; nlinarith
    have h5 := mul_le_mul_of_nonneg_left h2 (sq_nonneg κ)
    have h6 : (1 + ((aliasPoint p m σ).im / (2 * n)) ^ 2) * (aliasPoint p m σ).im ^ 2 ≤
        65 / 64 * (1 / 16) := mul_le_mul (by linarith) h3 (sq_nonneg _) (by norm_num)
    linarith
  have hm1 : (1 : ℝ) ≤ ∑ σ, (m σ : ℝ) ^ 2 := one_le_sum_sq hm0
  have hd' : (Fintype.card ι : ℝ) ≤ 3 := by exact_mod_cast hd
  have h7 := mul_le_mul_of_nonneg_right hK2 (by positivity : (0 : ℝ) ≤ ∑ σ, (m σ : ℝ) ^ 2)
  rw [fineLapSymbol, Complex.re_sum]
  calc ∑ σ, (m σ : ℝ) ^ 2
      ≤ κ ^ 2 * (3 * π / 4) ^ 2 * ∑ σ, (m σ : ℝ) ^ 2 - Fintype.card ι * (65 / 1024) := by
        linarith
    _ = ∑ σ, (κ ^ 2 * (3 * π / 4) ^ 2 * (m σ : ℝ) ^ 2 - 65 / 1024) := by
        rw [sum_sub_distrib, ← mul_sum, sum_const, card_univ, nsmul_eq_mul]
    _ ≤ _ := sum_le_sum fun σ _ ↦ hterm σ

end AliasBounds

/-! ### Summable weights on the aliases -/

section Weights

variable {ι : Type*} [Fintype ι]

/-- `∑_{k ∈ ℤ} ⟨k⟩^{-b} < ∞` for `b > 1`, `⟨k⟩ = max 1 |k|`. -/
theorem summable_max_one_abs_rpow {b : ℝ} (hb : 1 < b) :
    Summable fun k : ℤ ↦ max 1 |(k : ℝ)| ^ (-b) := by
  refine Summable.of_norm_bounded_eventually (g := fun k : ℤ ↦ |(k : ℝ)| ^ (-b))
    (Real.summable_abs_int_rpow hb) ?_
  rw [Filter.eventually_cofinite]
  refine (Set.finite_singleton (0 : ℤ)).subset fun k hk ↦ ?_
  simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff] at hk ⊢
  by_contra hk0
  refine hk ?_
  have h1 : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hk0
  rw [max_eq_right h1, Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]

/-- Every finite sum of `∏_σ ⟨m_σ⟩^{-b}` is at most `(∑_k ⟨k⟩^{-b})^d`. -/
theorem sum_prod_max_one_abs_rpow_le {b : ℝ} (hb : 1 < b) (s : Finset (ι → ℤ)) :
    ∑ m ∈ s, ∏ σ, max 1 |(m σ : ℝ)| ^ (-b) ≤
      (∑' k : ℤ, max 1 |(k : ℝ)| ^ (-b)) ^ Fintype.card ι :=
  sum_pi_prod_le_pow_tsum (g := fun k : ℤ ↦ max 1 |(k : ℝ)| ^ (-b))
    (fun _ ↦ Real.rpow_nonneg (zero_le_one.trans (le_max_left _ _)) _)
    (summable_max_one_abs_rpow hb) s

theorem max_one_abs_le_sqrt {m : ι → ℤ} (hm : m ≠ 0) (σ : ι) :
    max 1 |(m σ : ℝ)| ≤ Real.sqrt (∑ τ, (m τ : ℝ) ^ 2) := by
  refine max_le ?_ ?_
  · rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (one_le_sum_sq hm)
  · rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (single_le_sum (f := fun τ ↦ (m τ : ℝ) ^ 2)
      (fun _ _ ↦ sq_nonneg _) (mem_univ σ))

/-- `∏_σ ⟨m_σ⟩^{2/(d+1)} ≤ |m|²` for `m ≠ 0`. -/
theorem prod_max_one_abs_rpow_le {m : ι → ℤ} (hm : m ≠ 0) :
    ∏ σ, max 1 |(m σ : ℝ)| ^ (2 / (Fintype.card ι + 1 : ℝ)) ≤ ∑ σ, (m σ : ℝ) ^ 2 := by
  set S := ∑ σ, (m σ : ℝ) ^ 2
  set e : ℝ := 2 / (Fintype.card ι + 1 : ℝ)
  have he : 0 ≤ e := by positivity
  have hS1 : 1 ≤ S := one_le_sum_sq hm
  have hR1 : 1 ≤ Real.sqrt S := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hS1
  calc ∏ σ, max 1 |(m σ : ℝ)| ^ e ≤ ∏ _σ : ι, Real.sqrt S ^ e :=
        Finset.prod_le_prod₀ (fun _ _ ↦ Real.rpow_nonneg (zero_le_one.trans (le_max_left _ _)) _)
          fun σ _ ↦ Real.rpow_le_rpow (zero_le_one.trans (le_max_left _ _))
            (max_one_abs_le_sqrt hm σ) he
    _ = Real.sqrt S ^ (e * Fintype.card ι) := by
        rw [prod_const, card_univ, ← Real.rpow_natCast, ← Real.rpow_mul (Real.sqrt_nonneg _)]
    _ ≤ Real.sqrt S ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hR1 (by
        rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]; linarith)
    _ = S := by rw [Real.rpow_two, Real.sq_sqrt (by linarith)]

theorem inv_div_rpow_eq {x e : ℝ} (hx : 0 < x) : x⁻¹ / x ^ e = x ^ (-(1 + e)) := by
  rw [Real.rpow_neg hx.le, Real.rpow_add hx, Real.rpow_one, div_eq_mul_inv, mul_inv]

/-- `(∏_σ ⟨m_σ⟩⁻¹) / (|m|²)^t ≤ ∏_σ ⟨m_σ⟩^{-(1 + 2t/(d+1))}` for `m ≠ 0`, `t ≥ 0`
(`∏_σ ⟨m_σ⟩^{2/(d+1)} ≤ |m|²`). -/
theorem prod_inv_div_sum_sq_rpow_le {m : ι → ℤ} (hm : m ≠ 0) {t : ℝ} (ht : 0 ≤ t) :
    (∏ σ, (max 1 |(m σ : ℝ)|)⁻¹) / (∑ σ, (m σ : ℝ) ^ 2) ^ t ≤
      ∏ σ, max 1 |(m σ : ℝ)| ^ (-(1 + 2 / (Fintype.card ι + 1 : ℝ) * t)) := by
  have hw : ∀ σ, 0 < max 1 |(m σ : ℝ)| := fun σ ↦ zero_lt_one.trans_le (le_max_left _ _)
  have hQ : 0 < ∏ σ, max 1 |(m σ : ℝ)| ^ (2 / (Fintype.card ι + 1 : ℝ) * t) :=
    prod_pos fun σ _ ↦ Real.rpow_pos_of_pos (hw σ) _
  have hle : ∏ σ, max 1 |(m σ : ℝ)| ^ (2 / (Fintype.card ι + 1 : ℝ) * t) ≤
      (∑ σ, (m σ : ℝ) ^ 2) ^ t := by
    calc ∏ σ, max 1 |(m σ : ℝ)| ^ (2 / (Fintype.card ι + 1 : ℝ) * t)
        = (∏ σ, max 1 |(m σ : ℝ)| ^ (2 / (Fintype.card ι + 1 : ℝ))) ^ t := by
          rw [← Real.finsetProd_rpow _ _ (fun σ _ ↦ Real.rpow_nonneg (hw σ).le _)]
          exact prod_congr rfl fun σ _ ↦ Real.rpow_mul (hw σ).le _ _
      _ ≤ _ := Real.rpow_le_rpow (prod_nonneg fun σ _ ↦ Real.rpow_nonneg (hw σ).le _)
          (prod_max_one_abs_rpow_le hm) ht
  calc (∏ σ, (max 1 |(m σ : ℝ)|)⁻¹) / (∑ σ, (m σ : ℝ) ^ 2) ^ t
      ≤ (∏ σ, (max 1 |(m σ : ℝ)|)⁻¹) /
          ∏ σ, max 1 |(m σ : ℝ)| ^ (2 / (Fintype.card ι + 1 : ℝ) * t) :=
        div_le_div_of_nonneg_left (prod_nonneg fun σ _ ↦ (inv_pos.2 (hw σ)).le) hQ hle
    _ = _ := by
        rw [← prod_div_distrib]
        exact prod_congr rfl fun σ _ ↦ inv_div_rpow_eq (hw σ)

/-- `(∏_σ ⟨m_σ⟩⁻¹) / |m|² ≤ ∏_σ ⟨m_σ⟩^{-β}`, `β = 1 + 2/(d+1)`, for `m ≠ 0`. -/
theorem prod_inv_div_sum_sq_le {m : ι → ℤ} (hm : m ≠ 0) :
    (∏ σ, (max 1 |(m σ : ℝ)|)⁻¹) / ∑ σ, (m σ : ℝ) ^ 2 ≤
      ∏ σ, max 1 |(m σ : ℝ)| ^ (-(1 + 2 / (Fintype.card ι + 1 : ℝ))) := by
  have h := prod_inv_div_sum_sq_rpow_le hm zero_le_one
  rwa [Real.rpow_one, mul_one] at h

/-- `⟨m_μ⟩ (∏_σ ⟨m_σ⟩⁻¹) / |m|⁴ ≤ ∏_σ ⟨m_σ⟩^{-β}` for `m ≠ 0`. -/
theorem mul_prod_inv_div_sum_sq_sq_le {m : ι → ℤ} (hm : m ≠ 0) (μ : ι) :
    max 1 |(m μ : ℝ)| * (∏ σ, (max 1 |(m σ : ℝ)|)⁻¹) / (∑ σ, (m σ : ℝ) ^ 2) ^ 2 ≤
      ∏ σ, max 1 |(m σ : ℝ)| ^ (-(1 + 2 / (Fintype.card ι + 1 : ℝ))) := by
  set S := ∑ σ, (m σ : ℝ) ^ 2
  set w := max 1 |(m μ : ℝ)|
  set P := ∏ σ, (max 1 |(m σ : ℝ)|)⁻¹
  have hS1 : 1 ≤ S := one_le_sum_sq hm
  have hw1 : 1 ≤ w := le_max_left _ _
  have hwS : w ≤ S := by
    have h1 := max_one_abs_le_sqrt hm μ
    have h2 := pow_le_pow_left₀ (by linarith) h1 2
    rw [Real.sq_sqrt (by linarith)] at h2
    nlinarith
  have hP : 0 ≤ P := prod_nonneg fun σ _ ↦ inv_nonneg.2 (zero_le_one.trans (le_max_left _ _))
  refine le_trans ?_ (prod_inv_div_sum_sq_le hm)
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  calc w * P * S ≤ S * P * S := by gcongr
    _ = P * S ^ 2 := by ring

/-- `(∏_σ ⟨m_σ⟩⁻¹)² ≤ ∏_σ ⟨m_σ⟩^{-β}`. -/
theorem prod_inv_sq_le (m : ι → ℤ) :
    (∏ σ, (max 1 |(m σ : ℝ)|)⁻¹) ^ 2 ≤
      ∏ σ, max 1 |(m σ : ℝ)| ^ (-(1 + 2 / (Fintype.card ι + 1 : ℝ))) := by
  rw [← prod_pow]
  refine Finset.prod_le_prod₀ (fun σ _ ↦ by positivity) fun σ _ ↦ ?_
  have hw : 1 ≤ max 1 |(m σ : ℝ)| := le_max_left _ _
  have hd : (1 : ℝ) ≤ Fintype.card ι := by exact_mod_cast Fintype.card_pos_iff.2 ⟨σ⟩
  rw [inv_pow, ← Real.rpow_natCast, ← Real.rpow_neg (by linarith)]
  refine Real.rpow_le_rpow_of_exponent_le hw ?_
  have : 2 / ((Fintype.card ι : ℝ) + 1) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
  push_cast
  linarith

/-- **The weighted alias summand**: with `P = ∏_σ ⟨m_σ⟩⁻¹`, for `m ≠ 0`, `α ≤ 1`,
`(A₁ ⟨m_μ⟩⁻¹ P / |m|² + A₂ ⟨m_μ⟩ P / |m|⁴) |m|^{1+α} ≤ (A₁ + A₂) ∏_σ ⟨m_σ⟩^{-b}`,
`b = 1 + (1 - α)/(d + 1)`: both terms are at most `P |m|^{-(1-α)}`. -/
theorem add_mul_sum_sq_rpow_le {m : ι → ℤ} (hm : m ≠ 0) (μ : ι) {A₁ A₂ α : ℝ} (hA₁ : 0 ≤ A₁)
    (hA₂ : 0 ≤ A₂) (hα : α ≤ 1) :
    (A₁ * ((max 1 |(m μ : ℝ)|)⁻¹ * (∏ σ, (max 1 |(m σ : ℝ)|)⁻¹) / ∑ σ, (m σ : ℝ) ^ 2) +
      A₂ * (max 1 |(m μ : ℝ)| * (∏ σ, (max 1 |(m σ : ℝ)|)⁻¹) / (∑ σ, (m σ : ℝ) ^ 2) ^ 2)) *
        (∑ σ, (m σ : ℝ) ^ 2) ^ ((1 + α) / 2) ≤
      (A₁ + A₂) *
        ∏ σ, max 1 |(m σ : ℝ)| ^ (-(1 + 2 / (Fintype.card ι + 1 : ℝ) * ((1 - α) / 2))) := by
  have hb := prod_inv_div_sum_sq_rpow_le hm (t := (1 - α) / 2) (by linarith)
  generalize hS_def : ∑ σ, (m σ : ℝ) ^ 2 = S at hb ⊢
  generalize hP_def : ∏ σ, (max 1 |(m σ : ℝ)|)⁻¹ = P at hb ⊢
  have hS1 : 1 ≤ S := hS_def ▸ one_le_sum_sq hm
  have hS0 : 0 < S := by linarith
  have hw1 : 1 ≤ max 1 |(m μ : ℝ)| := le_max_left _ _
  have hwS : max 1 |(m μ : ℝ)| ≤ S := by
    have h1 := max_one_abs_le_sqrt hm μ
    have h2 := pow_le_pow_left₀ (by linarith) h1 2
    rw [Real.sq_sqrt (zero_le_one.trans (one_le_sum_sq hm)), hS_def] at h2
    nlinarith
  have hP : 0 ≤ P := hP_def ▸
    prod_nonneg fun σ _ ↦ inv_nonneg.2 (zero_le_one.trans (le_max_left _ _))
  have hSb : 0 < S ^ ((1 - α) / 2) := Real.rpow_pos_of_pos hS0 _
  have hSS : S ^ ((1 + α) / 2) * S ^ ((1 - α) / 2) = S := by
    rw [← Real.rpow_add hS0, show (1 + α) / 2 + (1 - α) / 2 = (1 : ℝ) by ring, Real.rpow_one]
  have h1 : (max 1 |(m μ : ℝ)|)⁻¹ * P / S * S ^ ((1 + α) / 2) ≤ P / S ^ ((1 - α) / 2) := by
    rw [div_mul_eq_mul_div, div_le_div_iff₀ hS0 hSb, mul_assoc ((max 1 |(m μ : ℝ)|)⁻¹ * P), hSS]
    exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_left hP (inv_le_one_of_one_le₀ hw1))
      hS0.le
  have h2 : max 1 |(m μ : ℝ)| * P / S ^ 2 * S ^ ((1 + α) / 2) ≤ P / S ^ ((1 - α) / 2) := by
    rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) hSb,
      mul_assoc (max 1 |(m μ : ℝ)| * P), hSS]
    calc max 1 |(m μ : ℝ)| * P * S ≤ S * P * S := by gcongr
      _ = P * S ^ 2 := by ring
  calc (A₁ * ((max 1 |(m μ : ℝ)|)⁻¹ * P / S) + A₂ * (max 1 |(m μ : ℝ)| * P / S ^ 2)) *
        S ^ ((1 + α) / 2)
      = A₁ * ((max 1 |(m μ : ℝ)|)⁻¹ * P / S * S ^ ((1 + α) / 2)) +
          A₂ * (max 1 |(m μ : ℝ)| * P / S ^ 2 * S ^ ((1 + α) / 2)) := by ring
    _ ≤ A₁ * (P / S ^ ((1 - α) / 2)) + A₂ * (P / S ^ ((1 - α) / 2)) := by gcongr
    _ = (A₁ + A₂) * (P / S ^ ((1 - α) / 2)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hb (add_nonneg hA₁ hA₂)

/-- `max {1, x, x y^α} ≤ (1 + C_x + C_x C_y^α) r^{1+α}` when `0 ≤ x ≤ C_x r`, `0 ≤ y ≤ C_y r`,
`1 ≤ r`, `0 ≤ α`. -/
theorem max_max_mul_rpow_le {x y r Cx Cy α : ℝ} (hx0 : 0 ≤ x) (hy0 : 0 ≤ y) (hr : 1 ≤ r)
    (hα : 0 ≤ α) (hx : x ≤ Cx * r) (hy : y ≤ Cy * r) :
    max (max 1 x) (x * y ^ α) ≤ (1 + Cx + Cx * Cy ^ α) * r ^ (1 + α) := by
  have hr0 : 0 < r := zero_lt_one.trans_le hr
  have hCx : 0 ≤ Cx := by nlinarith
  have hCy : 0 ≤ Cy := by nlinarith
  have hrα : 1 ≤ r ^ α := Real.one_le_rpow hr hα
  have hr1α : r ^ (1 + α) = r * r ^ α := by rw [Real.rpow_add hr0, Real.rpow_one]
  have hyα : y ^ α ≤ Cy ^ α * r ^ α := by
    rw [← Real.mul_rpow hCy hr0.le]; exact Real.rpow_le_rpow hy0 hy hα
  have hR1 : 1 ≤ r ^ (1 + α) := by rw [hr1α]; exact one_le_mul_of_one_le_of_one_le hr hrα
  have hR0 : 0 ≤ r ^ (1 + α) := by linarith
  have hCyα : 0 ≤ Cy ^ α := Real.rpow_nonneg hCy _
  have h2 : x ≤ Cx * r ^ (1 + α) := hx.trans (by
    rw [hr1α]; exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_right hr0.le hrα) hCx)
  have h3 : x * y ^ α ≤ Cx * Cy ^ α * r ^ (1 + α) := by
    calc x * y ^ α ≤ (Cx * r) * (Cy ^ α * r ^ α) :=
          mul_le_mul hx hyα (Real.rpow_nonneg hy0 _) (by positivity)
      _ = Cx * Cy ^ α * r ^ (1 + α) := by rw [hr1α]; ring
  have h4 : 0 ≤ Cx * r ^ (1 + α) := mul_nonneg hCx hR0
  have h5 : 0 ≤ Cx * Cy ^ α * r ^ (1 + α) := mul_nonneg (mul_nonneg hCx hCyα) hR0
  refine max_le (max_le ?_ ?_) ?_ <;> nlinarith

end Weights

/-! ### Alias sums on the rectangle -/

section AliasSums

variable {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
theorem norm_boxMeanSymbol_le {Cu : ℝ} {q : ι → ℂ} {m : ι → ℤ}
    (hu : ∀ σ, ‖lineMeanSymbol n (q σ)‖ ≤ Cu / max 1 |(m σ : ℝ)|) :
    ‖boxMeanSymbol n q‖ ≤ Cu ^ Fintype.card ι * ∏ σ, (max 1 |(m σ : ℝ)|)⁻¹ := by
  rw [boxMeanSymbol, ← card_univ, ← prod_const, ← prod_mul_distrib]
  refine (Finset.norm_prod_le _ _).trans
    (Finset.prod_le_prod₀ (fun σ _ ↦ norm_nonneg _) fun σ _ ↦ ?_)
  rw [← div_eq_mul_inv]
  exact hu σ

/-- **`|X_μ| ≤ C^{2d+2} / c · (∑_k ⟨k⟩^{-β})^d`** from the alias bounds
`|u(±q_{m,σ})| ≤ C/⟨m_σ⟩` and `Re D(q_m) ≥ c |m|²`. -/
theorem norm_aliasX_le {p : ι → ℂ} {Cu cD : ℝ} (hCu : 0 ≤ Cu) (hcD : 0 < cD)
    (hu : ∀ m ∈ blockOffsets (ι := ι) n, ∀ σ,
      ‖lineMeanSymbol n (aliasPoint p m σ)‖ ≤ Cu / max 1 |(m σ : ℝ)|)
    (hu' : ∀ m ∈ blockOffsets (ι := ι) n, ∀ σ,
      ‖lineMeanSymbol n (-aliasPoint p m σ)‖ ≤ Cu / max 1 |(m σ : ℝ)|)
    (hD : ∀ m ∈ nonzeroAliases (ι := ι) n,
      cD * ∑ σ, (m σ : ℝ) ^ 2 ≤ (fineLapSymbol n (aliasPoint p m)).re) (μ : ι) :
    ‖aliasX n p μ‖ ≤ Cu ^ (2 * Fintype.card ι + 2) / cD *
      (∑' k : ℤ, max 1 |(k : ℝ)| ^ (-(1 + 2 / (Fintype.card ι + 1 : ℝ)))) ^
        Fintype.card ι := by
  have hβ : 1 < 1 + 2 / (Fintype.card ι + 1 : ℝ) := by
    have : 0 < 2 / ((Fintype.card ι : ℝ) + 1) := by positivity
    linarith
  refine (norm_sum_le _ _).trans ?_
  calc ∑ m ∈ nonzeroAliases (ι := ι) n, ‖boxMeanSymbol n (aliasPoint p m) *
          boxMeanSymbol n (-aliasPoint p m) * (lineMeanSymbol n (aliasPoint p m μ) *
            lineMeanSymbol n (-aliasPoint p m μ)) / fineLapSymbol n (aliasPoint p m)‖
      ≤ ∑ m ∈ nonzeroAliases (ι := ι) n, Cu ^ (2 * Fintype.card ι + 2) / cD *
          ∏ σ, max 1 |(m σ : ℝ)| ^ (-(1 + 2 / (Fintype.card ι + 1 : ℝ))) := by
        refine sum_le_sum fun m hm ↦ ?_
        obtain ⟨hm0, hmb⟩ := mem_erase.1 hm
        have hU := norm_boxMeanSymbol_le (hu m hmb)
        have hU' := norm_boxMeanSymbol_le (q := -aliasPoint p m) (hu' m hmb)
        have huμ : ‖lineMeanSymbol n (aliasPoint p m μ)‖ ≤ Cu :=
          (hu m hmb μ).trans (div_le_self hCu (le_max_left _ _))
        have huμ' : ‖lineMeanSymbol n (-aliasPoint p m μ)‖ ≤ Cu :=
          (hu' m hmb μ).trans (div_le_self hCu (le_max_left _ _))
        have hDm : cD ≤ ‖fineLapSymbol n (aliasPoint p m)‖ :=
          (le_mul_of_one_le_right hcD.le (one_le_sum_sq hm0)).trans
            ((hD m hm).trans (Complex.re_le_norm _))
        rw [norm_div, norm_mul, norm_mul, norm_mul]
        calc ‖boxMeanSymbol n (aliasPoint p m)‖ * ‖boxMeanSymbol n (-aliasPoint p m)‖ *
              (‖lineMeanSymbol n (aliasPoint p m μ)‖ * ‖lineMeanSymbol n (-aliasPoint p m μ)‖) /
                ‖fineLapSymbol n (aliasPoint p m)‖
            ≤ (Cu ^ Fintype.card ι * ∏ σ, (max 1 |(m σ : ℝ)|)⁻¹) *
                (Cu ^ Fintype.card ι * ∏ σ, (max 1 |(m σ : ℝ)|)⁻¹) * (Cu * Cu) / cD := by
              gcongr
          _ = Cu ^ (2 * Fintype.card ι + 2) / cD * (∏ σ, (max 1 |(m σ : ℝ)|)⁻¹) ^ 2 := by ring
          _ ≤ _ := by gcongr; exact prod_inv_sq_le m
    _ = Cu ^ (2 * Fintype.card ι + 2) / cD * ∑ m ∈ nonzeroAliases (ι := ι) n,
          ∏ σ, max 1 |(m σ : ℝ)| ^ (-(1 + 2 / (Fintype.card ι + 1 : ℝ))) := by rw [mul_sum]
    _ ≤ _ := by gcongr; exact sum_prod_max_one_abs_rpow_le hβ _

/-- **`|Y| ≤ C^{2d} / c² · (∑_k ⟨k⟩^{-β})^d`**. -/
theorem norm_aliasY_le {p : ι → ℂ} {Cu cD : ℝ} (hCu : 0 ≤ Cu) (hcD : 0 < cD)
    (hu : ∀ m ∈ blockOffsets (ι := ι) n, ∀ σ,
      ‖lineMeanSymbol n (aliasPoint p m σ)‖ ≤ Cu / max 1 |(m σ : ℝ)|)
    (hu' : ∀ m ∈ blockOffsets (ι := ι) n, ∀ σ,
      ‖lineMeanSymbol n (-aliasPoint p m σ)‖ ≤ Cu / max 1 |(m σ : ℝ)|)
    (hD : ∀ m ∈ nonzeroAliases (ι := ι) n,
      cD * ∑ σ, (m σ : ℝ) ^ 2 ≤ (fineLapSymbol n (aliasPoint p m)).re) :
    ‖aliasY n p‖ ≤ Cu ^ (2 * Fintype.card ι) / cD ^ 2 *
      (∑' k : ℤ, max 1 |(k : ℝ)| ^ (-(1 + 2 / (Fintype.card ι + 1 : ℝ)))) ^
        Fintype.card ι := by
  have hβ : 1 < 1 + 2 / (Fintype.card ι + 1 : ℝ) := by
    have : 0 < 2 / ((Fintype.card ι : ℝ) + 1) := by positivity
    linarith
  refine (norm_sum_le _ _).trans ?_
  calc ∑ m ∈ nonzeroAliases (ι := ι) n, ‖boxMeanSymbol n (aliasPoint p m) *
          boxMeanSymbol n (-aliasPoint p m) / fineLapSymbol n (aliasPoint p m) ^ 2‖
      ≤ ∑ m ∈ nonzeroAliases (ι := ι) n, Cu ^ (2 * Fintype.card ι) / cD ^ 2 *
          ∏ σ, max 1 |(m σ : ℝ)| ^ (-(1 + 2 / (Fintype.card ι + 1 : ℝ))) := by
        refine sum_le_sum fun m hm ↦ ?_
        obtain ⟨hm0, hmb⟩ := mem_erase.1 hm
        have hU := norm_boxMeanSymbol_le (hu m hmb)
        have hU' := norm_boxMeanSymbol_le (q := -aliasPoint p m) (hu' m hmb)
        have hDm : cD ≤ ‖fineLapSymbol n (aliasPoint p m)‖ :=
          (le_mul_of_one_le_right hcD.le (one_le_sum_sq hm0)).trans
            ((hD m hm).trans (Complex.re_le_norm _))
        rw [norm_div, norm_mul, norm_pow]
        calc ‖boxMeanSymbol n (aliasPoint p m)‖ * ‖boxMeanSymbol n (-aliasPoint p m)‖ /
              ‖fineLapSymbol n (aliasPoint p m)‖ ^ 2
            ≤ (Cu ^ Fintype.card ι * ∏ σ, (max 1 |(m σ : ℝ)|)⁻¹) *
                (Cu ^ Fintype.card ι * ∏ σ, (max 1 |(m σ : ℝ)|)⁻¹) / cD ^ 2 := by gcongr
          _ = Cu ^ (2 * Fintype.card ι) / cD ^ 2 * (∏ σ, (max 1 |(m σ : ℝ)|)⁻¹) ^ 2 := by ring
          _ ≤ _ := by gcongr; exact prod_inv_sq_le m
    _ = Cu ^ (2 * Fintype.card ι) / cD ^ 2 * ∑ m ∈ nonzeroAliases (ι := ι) n,
          ∏ σ, max 1 |(m σ : ℝ)| ^ (-(1 + 2 / (Fintype.card ι + 1 : ℝ))) := by rw [mul_sum]
    _ ≤ _ := by gcongr; exact sum_prod_max_one_abs_rpow_le hβ _

omit [Fintype ι] in
theorem norm_aliasN_le [Fintype ι] {p : ι → ℂ} {BU Bu BD BX : ℝ} {μ : ι}
    (hU : ‖boxMeanSymbol n p‖ ≤ BU) (hU' : ‖boxMeanSymbol n (-p)‖ ≤ BU)
    (hu : ‖lineMeanSymbol n (p μ)‖ ≤ Bu) (hu' : ‖lineMeanSymbol n (-p μ)‖ ≤ Bu)
    (hD : ‖fineLapSymbol n p‖ ≤ BD) (hX : ‖aliasX n p μ‖ ≤ BX) :
    ‖aliasN n p μ‖ ≤ BU ^ 2 * Bu ^ 2 + BD * BX := by
  have hBD : 0 ≤ BD := (norm_nonneg _).trans hD
  have hBU : 0 ≤ BU := (norm_nonneg _).trans hU
  have hBu : 0 ≤ Bu := (norm_nonneg _).trans hu
  rw [aliasN]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_mul, norm_mul, norm_mul, sq, sq]
    exact mul_le_mul (mul_le_mul hU hU' (norm_nonneg _) hBU) (mul_le_mul hu hu' (norm_nonneg _) hBu)
      (by positivity) (by positivity)
  · rw [norm_mul]
    exact mul_le_mul hD hX (norm_nonneg _) hBD

theorem norm_aliasNG_le {p : ι → ℂ} {BU BD BY : ℝ} (hU : ‖boxMeanSymbol n p‖ ≤ BU)
    (hU' : ‖boxMeanSymbol n (-p)‖ ≤ BU) (hD : ‖fineLapSymbol n p‖ ≤ BD)
    (hY : ‖aliasY n p‖ ≤ BY) :
    ‖aliasNG n p‖ ≤ BU ^ 2 + BD ^ 2 * BY := by
  rw [aliasNG]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_mul, sq]; exact mul_le_mul hU hU' (norm_nonneg _) ((norm_nonneg _).trans hU)
  · rw [norm_mul, norm_pow]
    exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hD 2) hY (norm_nonneg _) (by positivity)

theorem norm_aliasPi_le {p : ι → ℂ} {BN Cs BX : ℝ} (hN : ∀ μ, ‖aliasN n p μ‖ ≤ BN)
    (hs : ∀ μ, ‖fineSineSymbol n (p μ) ^ 2‖ ≤ Cs) (hX : ∀ μ, ‖aliasX n p μ‖ ≤ BX) :
    ‖aliasPi n p‖ ≤ BN ^ Fintype.card ι +
      Fintype.card ι * (Cs * BX * BN ^ (Fintype.card ι - 1)) := by
  rw [aliasPi]
  refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
  · refine (Finset.norm_prod_le _ _).trans ?_
    rw [← card_univ, ← prod_const]
    exact Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun μ _ ↦ hN μ
  · refine (norm_sum_le _ _).trans ?_
    rw [← card_univ, ← nsmul_eq_mul, ← sum_const]
    refine sum_le_sum fun μ _ ↦ ?_
    rw [norm_mul, norm_mul]
    have hP : ‖∏ ν ∈ univ.erase μ, aliasN n p ν‖ ≤ BN ^ (#(univ : Finset ι) - 1) := by
      refine (Finset.norm_prod_le _ _).trans ?_
      rw [← card_erase_of_mem (mem_univ μ), ← prod_const]
      exact Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun ν _ ↦ hN ν
    have hCs : 0 ≤ Cs := (norm_nonneg _).trans (hs μ)
    have hBX : 0 ≤ BX := (norm_nonneg _).trans (hX μ)
    exact mul_le_mul (mul_le_mul (hs μ) (hX μ) (norm_nonneg _) hCs) hP (norm_nonneg _)
      (mul_nonneg hCs hBX)

end AliasSums

/-! ### Uniform bounds on the rectangle `|Re p| ≤ 5π/4`, `|Im p| ≤ c₂` -/

section Rectangle

/-- A slope of `sin` on `[0, 13π/16]`. -/
theorem exists_sin_slope :
    ∃ a : ℝ, 0 < a ∧ ∀ x, 0 ≤ x → x ≤ 13 * π / 16 → a * x ≤ Real.sin x := by
  have hθ : 0 < 13 * π / 16 := by positivity
  have hθπ : 13 * π / 16 ≤ π := by linarith [Real.pi_pos]
  exact ⟨Real.sin (13 * π / 16) / (13 * π / 16),
    div_pos (Real.sin_pos_of_pos_of_lt_pi hθ (by linarith [Real.pi_pos])) hθ,
    fun x hx hx' ↦ Real.div_mul_le_sin hθ hθπ hx hx'⟩

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

variable (ι) in
/-- **The bound of the alias sums** from the alias bounds, uniformly in `n ≠ 0`: if
`|u(±q_{m,σ})| ≤ C_u / ⟨m_σ⟩`, `|d(±p_σ)| ≤ C_d` and `Re D(q_m) ≥ c_D |m|²` (`m ≠ 0`), then
`|X_μ|, |Y|, |D_0|, |N_μ|, |N_G|, |Π| ≤ B`, with `B` depending only on `C_u, C_d, c_D, d`. -/
theorem exists_bound_of_alias_bounds {Cu Cd cD : ℝ} (hCu : 0 ≤ Cu) (hCd : 0 ≤ Cd)
    (hcD : 0 < cD) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ n, n ≠ 0 → ∀ p : ι → ℂ,
      (∀ m ∈ blockOffsets (ι := ι) n, ∀ σ,
        ‖lineMeanSymbol n (aliasPoint p m σ)‖ ≤ Cu / max 1 |(m σ : ℝ)|) →
      (∀ m ∈ blockOffsets (ι := ι) n, ∀ σ,
        ‖lineMeanSymbol n (-aliasPoint p m σ)‖ ≤ Cu / max 1 |(m σ : ℝ)|) →
      (∀ σ, ‖fineDiffSymbol n (p σ)‖ ≤ Cd) → (∀ σ, ‖fineDiffSymbol n (-p σ)‖ ≤ Cd) →
      (∀ m ∈ nonzeroAliases (ι := ι) n,
        cD * ∑ σ, (m σ : ℝ) ^ 2 ≤ (fineLapSymbol n (aliasPoint p m)).re) →
      (∀ μ, ‖aliasX n p μ‖ ≤ B) ∧ ‖aliasY n p‖ ≤ B ∧ ‖fineLapSymbol n p‖ ≤ B ∧
        (∀ μ, ‖aliasN n p μ‖ ≤ B) ∧ ‖aliasNG n p‖ ≤ B ∧ ‖aliasPi n p‖ ≤ B := by
  set d : ℕ := Fintype.card ι with hd_def
  set T : ℝ := ∑' k : ℤ, max 1 |(k : ℝ)| ^ (-(1 + 2 / (d + 1 : ℝ)))
  have hT : 0 ≤ T := tsum_nonneg fun k ↦ Real.rpow_nonneg (zero_le_one.trans (le_max_left _ _)) _
  set BX : ℝ := Cu ^ (2 * d + 2) / cD * T ^ d
  set BY : ℝ := Cu ^ (2 * d) / cD ^ 2 * T ^ d
  set BD : ℝ := d * Cd ^ 2
  set BN : ℝ := (Cu ^ d) ^ 2 * Cu ^ 2 + BD * BX
  set BG : ℝ := (Cu ^ d) ^ 2 + BD ^ 2 * BY
  set BP : ℝ := BN ^ d + d * (Cd ^ 2 * BX * BN ^ (d - 1))
  have hBX : 0 ≤ BX := by positivity
  have hBY : 0 ≤ BY := by positivity
  have hBD : 0 ≤ BD := by positivity
  have hBN : 0 ≤ BN := by positivity
  have hBG : 0 ≤ BG := by positivity
  have hBP : 0 ≤ BP := by positivity
  refine ⟨BX + BY + BD + BN + BG + BP, by positivity, fun n hn0 p hu hu' hd0 hd0' hD ↦ ?_⟩
  have h0 := zero_mem_blockOffsets (ι := ι) hn0
  have hu0 : ∀ σ, ‖lineMeanSymbol n (p σ)‖ ≤ Cu := fun σ ↦ by
    simpa [aliasPoint_zero] using hu 0 h0 σ
  have hu0' : ∀ σ, ‖lineMeanSymbol n (-p σ)‖ ≤ Cu := fun σ ↦ by
    simpa [aliasPoint_zero] using hu' 0 h0 σ
  have hU0 : ‖boxMeanSymbol n p‖ ≤ Cu ^ d := by
    have := norm_boxMeanSymbol_le (n := n) (q := p) (m := 0) (Cu := Cu)
      (fun σ ↦ by simpa using hu0 σ)
    simpa using this
  have hU0' : ‖boxMeanSymbol n (-p)‖ ≤ Cu ^ d := by
    have := norm_boxMeanSymbol_le (n := n) (q := -p) (m := 0) (Cu := Cu)
      (fun σ ↦ by simpa using hu0' σ)
    simpa using this
  have hs : ∀ σ, ‖fineSineSymbol n (p σ) ^ 2‖ ≤ Cd ^ 2 := fun σ ↦ by
    have : NeZero n := ⟨hn0⟩
    rw [← fineDiffSymbol_mul_neg, norm_mul, sq]
    exact mul_le_mul (hd0 σ) (hd0' σ) (norm_nonneg _) hCd
  have hD0 : ‖fineLapSymbol n p‖ ≤ BD := by
    rw [fineLapSymbol]
    refine (norm_sum_le _ _).trans ?_
    calc ∑ σ, ‖fineSineSymbol n (p σ) ^ 2‖ ≤ ∑ _σ : ι, Cd ^ 2 := sum_le_sum fun σ _ ↦ hs σ
      _ = BD := by rw [sum_const, card_univ, nsmul_eq_mul]
  have hX : ∀ μ, ‖aliasX n p μ‖ ≤ BX := norm_aliasX_le hCu hcD hu hu' hD
  have hY : ‖aliasY n p‖ ≤ BY := norm_aliasY_le hCu hcD hu hu' hD
  have hN : ∀ μ, ‖aliasN n p μ‖ ≤ BN := fun μ ↦
    norm_aliasN_le hU0 hU0' (hu0 μ) (hu0' μ) hD0 (hX μ)
  have hG : ‖aliasNG n p‖ ≤ BG := norm_aliasNG_le hU0 hU0' hD0 hY
  have hP : ‖aliasPi n p‖ ≤ BP := norm_aliasPi_le hN hs hX
  exact ⟨fun μ ↦ (hX μ).trans (by linarith), hY.trans (by linarith),
    hD0.trans (by linarith), fun μ ↦ (hN μ).trans (by linarith), hG.trans (by linarith),
    hP.trans (by linarith)⟩

variable (ι) in
/-- **Uniform bounds on a complex rectangle**, for every `n ≠ 0`: on `|Re p_τ| ≤ 5π/4`,
`|Im p_τ| ≤ c₂`, the alias bounds `|u(q_{m,σ})| ≤ C_u / ⟨m_σ⟩`, `|d(q_{m,σ})| ≤ C_d ⟨m_σ⟩`,
`Re D(q_m) ≥ c_D |m|²` (`m ≠ 0`), `Re D_0 ≥ c_D` when some `|Re p_σ| ≥ 3π/4`, and the bound `B`
for `X_μ, Y, D_0, N_μ, N_G, Π`. -/
theorem exists_rectangle_bounds :
    ∃ c₂ > 0, c₂ ≤ 1 / 2 ∧ ∃ Cu Cd cD B : ℝ, 0 ≤ Cu ∧ 0 ≤ Cd ∧ 0 < cD ∧ 0 ≤ B ∧
      ∀ n, n ≠ 0 → ∀ p : ι → ℂ, (∀ τ, |(p τ).re| ≤ 5 * π / 4) → (∀ τ, |(p τ).im| ≤ c₂) →
        (∀ m ∈ blockOffsets (ι := ι) n, ∀ σ,
          ‖lineMeanSymbol n (aliasPoint p m σ)‖ ≤ Cu / max 1 |(m σ : ℝ)|) ∧
        (∀ m ∈ blockOffsets (ι := ι) n, ∀ σ,
          ‖lineMeanSymbol n (-aliasPoint p m σ)‖ ≤ Cu / max 1 |(m σ : ℝ)|) ∧
        (∀ m ∈ blockOffsets (ι := ι) n, ∀ σ,
          ‖fineDiffSymbol n (aliasPoint p m σ)‖ ≤ Cd * max 1 |(m σ : ℝ)|) ∧
        (∀ m ∈ nonzeroAliases (ι := ι) n,
          cD * ∑ σ, (m σ : ℝ) ^ 2 ≤ (fineLapSymbol n (aliasPoint p m)).re) ∧
        (∀ σ, 3 * π / 4 ≤ |(p σ).re| → cD ≤ (fineLapSymbol n p).re) ∧
        (∀ μ, ‖aliasX n p μ‖ ≤ B) ∧ ‖aliasY n p‖ ≤ B ∧ ‖fineLapSymbol n p‖ ≤ B ∧
        (∀ μ, ‖aliasN n p μ‖ ≤ B) ∧ ‖aliasNG n p‖ ≤ B ∧ ‖aliasPi n p‖ ≤ B := by
  obtain ⟨a, ha0, ha⟩ := exists_sin_slope
  set d : ℕ := Fintype.card ι with hd_def
  set K : ℝ := a ^ 2 * (3 * π / 4) ^ 2 with hK
  have hK0 : 0 < K := by positivity
  set c₂ : ℝ := min (1 / 2) (K / (8 * (d + 1))) with hc₂
  have hc₂0 : 0 < c₂ := lt_min (by norm_num) (by positivity)
  have hc₂1 : c₂ ≤ 1 / 2 := min_le_left _ _
  have hc₂2 : c₂ ≤ K / (8 * (d + 1)) := min_le_right _ _
  have hcd : 4 * (d : ℝ) * c₂ ^ 2 ≤ K / 2 := by
    have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg _
    have h1 : c₂ ^ 2 ≤ c₂ / 2 := by nlinarith
    have h2 : (d : ℝ) * c₂ ≤ K / 8 := by
      calc (d : ℝ) * c₂ ≤ d * (K / (8 * (d + 1))) := mul_le_mul_of_nonneg_left hc₂2 hd0
        _ ≤ K / 8 := by
          rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
    calc 4 * (d : ℝ) * c₂ ^ 2 ≤ 4 * d * (c₂ / 2) := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = 2 * (d * c₂) := by ring
      _ ≤ 2 * (K / 8) := by gcongr
      _ ≤ K / 2 := by linarith
  set Cu : ℝ := Real.exp 1 * (1 + 8 / (3 * π * a))
  set Cd : ℝ := (4 * π + 1) * Real.exp (2 * π)
  set cD : ℝ := K / 2 with hcD_def
  have hCu : 0 ≤ Cu := by positivity
  have hCd : 0 ≤ Cd := by positivity
  have hcD : 0 < cD := by positivity
  obtain ⟨B, hB, hbd⟩ := exists_bound_of_alias_bounds ι hCu hCd hcD
  refine ⟨c₂, hc₂0, hc₂1, Cu, Cd, cD, B, hCu, hCd, hcD, hB, ?_⟩
  intro n hn0 p hp hpi
  have hpi' : ∀ σ, |(p σ).im| ≤ 1 / 2 := fun σ ↦ (hpi σ).trans hc₂1
  -- the alias package at `p` and at `-p`
  have pack : ∀ q : ι → ℂ, (∀ τ, |(q τ).re| ≤ 5 * π / 4) → (∀ τ, |(q τ).im| ≤ c₂) →
      (∀ m ∈ blockOffsets (ι := ι) n, ∀ σ,
        ‖lineMeanSymbol n (aliasPoint q m σ)‖ ≤ Cu / max 1 |(m σ : ℝ)|) ∧
      (∀ m ∈ blockOffsets (ι := ι) n, ∀ σ,
        ‖lineMeanSymbol n (-aliasPoint q m σ)‖ ≤ Cu / max 1 |(m σ : ℝ)|) ∧
      (∀ m ∈ blockOffsets (ι := ι) n, ∀ σ,
        ‖fineDiffSymbol n (aliasPoint q m σ)‖ ≤ Cd * max 1 |(m σ : ℝ)|) ∧
      ∀ m ∈ nonzeroAliases (ι := ι) n,
        cD * ∑ σ, (m σ : ℝ) ^ 2 ≤ (fineLapSymbol n (aliasPoint q m)).re := by
    intro q hq hqi
    have hqi' : ∀ σ, |(q σ).im| ≤ 1 / 2 := fun σ ↦ (hqi σ).trans hc₂1
    exact ⟨fun m hm σ ↦ norm_lineMeanSymbol_aliasPoint_le hn0 ha0 ha hq hqi' hm σ,
      fun m hm σ ↦ norm_lineMeanSymbol_neg_aliasPoint_le hn0 ha0 ha hq hqi' hm σ,
      fun m hm σ ↦ norm_fineDiffSymbol_aliasPoint_le hn0 hq hqi' hm σ,
      fun m hm ↦ re_fineLapSymbol_aliasPoint_ge hn0 ha0.le ha hq hqi hc₂1 hcd hm⟩
  obtain ⟨hu, hu', hdd, hD⟩ := pack p hp hpi
  obtain ⟨-, -, hdd', -⟩ := pack (-p) (fun τ ↦ by simpa using hp τ) (fun τ ↦ by simpa using hpi τ)
  have h0 := zero_mem_blockOffsets (ι := ι) hn0
  have hd0 : ∀ σ, ‖fineDiffSymbol n (p σ)‖ ≤ Cd := fun σ ↦ by
    simpa [aliasPoint_zero] using hdd 0 h0 σ
  have hd0' : ∀ σ, ‖fineDiffSymbol n (-p σ)‖ ≤ Cd := fun σ ↦ by
    simpa [aliasPoint_zero] using hdd' 0 h0 σ
  obtain ⟨hX, hY, hD0n, hN, hG, hP⟩ := hbd n hn0 p hu hu' hd0 hd0' hD
  refine ⟨hu, hu', hdd, hD, ?_, hX, hY, hD0n, hN, hG, hP⟩
  -- `Re D_0 ≥ c_D` away from the origin
  intro σ hσ
  have hterm : ∀ τ, a ^ 2 * (p τ).re ^ 2 - 4 * c₂ ^ 2 ≤ (fineSineSymbol n (p τ) ^ 2).re := by
    intro τ
    have hnR : (1 : ℝ) ≤ n := Nat.one_le_cast.2 (Nat.pos_of_ne_zero hn0)
    have h1 := re_fineSineSymbol_sq_ge hn0 ha0.le ha (s := p τ)
      (by have := hp τ; nlinarith [Real.pi_pos]) (by have := hpi' τ; linarith)
    have h2 : (p τ).im ^ 2 ≤ c₂ ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hpi τ) 2
    linarith
  have hσ2 : (3 * π / 4) ^ 2 ≤ (p σ).re ^ 2 := by
    have := pow_le_pow_left₀ (by positivity) hσ 2
    rwa [sq_abs] at this
  rw [fineLapSymbol, Complex.re_sum]
  calc cD = K - K / 2 := by ring
    _ ≤ a ^ 2 * (p σ).re ^ 2 - 4 * d * c₂ ^ 2 := by
        have := mul_le_mul_of_nonneg_left hσ2 (sq_nonneg a)
        rw [hcD_def] at hcd
        linarith
    _ ≤ ∑ τ, (a ^ 2 * (p τ).re ^ 2 - 4 * c₂ ^ 2) := by
        rw [sum_sub_distrib, ← mul_sum, sum_const, card_univ, nsmul_eq_mul]
        have := single_le_sum (f := fun τ ↦ (p τ).re ^ 2) (fun _ _ ↦ sq_nonneg _) (mem_univ σ)
        have := mul_le_mul_of_nonneg_left this (sq_nonneg a)
        linarith
    _ ≤ _ := sum_le_sum fun τ _ ↦ hterm τ

variable (ι) in
/-- **Uniform bounds on the rectangle `|Re p_τ| ≤ 5π/4`, `|Im p_τ| ≤ 1/4`** for odd `n` and
`d ≤ 3`: `Re D(q_m) ≥ |m|²` for `m ≠ 0`, `|u(±q_{m,σ})| ≤ C_u / ⟨m_σ⟩`,
`|d(q_{m,σ})| ≤ C_d ⟨m_σ⟩`, and the bound `B` of `X_μ, Y, D_0, N_μ, N_G, Π`, with `C_u, C_d, B`
independent of `n`. -/
theorem exists_rectangle_bounds_of_odd (hd : Fintype.card ι ≤ 3) :
    ∃ Cu Cd B : ℝ, 0 ≤ Cu ∧ 0 ≤ Cd ∧ 0 ≤ B ∧ ∀ n, Odd n → ∀ p : ι → ℂ,
      (∀ τ, |(p τ).re| ≤ 5 * π / 4) → (∀ τ, |(p τ).im| ≤ 1 / 4) →
        (∀ m ∈ nonzeroAliases (ι := ι) n,
          ∑ σ, (m σ : ℝ) ^ 2 ≤ (fineLapSymbol n (aliasPoint p m)).re) ∧
        (∀ m ∈ blockOffsets (ι := ι) n, ∀ σ,
          ‖lineMeanSymbol n (aliasPoint p m σ)‖ ≤ Cu / max 1 |(m σ : ℝ)|) ∧
        (∀ m ∈ blockOffsets (ι := ι) n, ∀ σ,
          ‖lineMeanSymbol n (-aliasPoint p m σ)‖ ≤ Cu / max 1 |(m σ : ℝ)|) ∧
        (∀ m ∈ blockOffsets (ι := ι) n, ∀ σ,
          ‖fineDiffSymbol n (aliasPoint p m σ)‖ ≤ Cd * max 1 |(m σ : ℝ)|) ∧
        (∀ μ, ‖aliasX n p μ‖ ≤ B) ∧ ‖aliasY n p‖ ≤ B ∧ ‖fineLapSymbol n p‖ ≤ B ∧
        (∀ μ, ‖aliasN n p μ‖ ≤ B) ∧ ‖aliasNG n p‖ ≤ B ∧ ‖aliasPi n p‖ ≤ B := by
  obtain ⟨a, ha0, ha⟩ := exists_sin_slope
  have hCu : 0 ≤ Real.exp 1 * (1 + 8 / (3 * π * a)) := by positivity
  have hCd : 0 ≤ (4 * π + 1) * Real.exp (2 * π) := by positivity
  obtain ⟨B, hB, hbd⟩ := exists_bound_of_alias_bounds ι hCu hCd one_pos
  refine ⟨_, _, B, hCu, hCd, hB, fun n hn p hp hpi ↦ ?_⟩
  have hn0 : n ≠ 0 := hn.pos.ne'
  have hpi' : ∀ σ, |(p σ).im| ≤ 1 / 2 := fun σ ↦ (hpi σ).trans (by norm_num)
  have hD : ∀ m ∈ nonzeroAliases (ι := ι) n,
      ∑ σ, (m σ : ℝ) ^ 2 ≤ (fineLapSymbol n (aliasPoint p m)).re := fun m hm ↦
    sum_sq_le_re_fineLapSymbol_aliasPoint_of_odd hn hd hp hpi hm
  have hu : ∀ m ∈ blockOffsets (ι := ι) n, ∀ σ,
      ‖lineMeanSymbol n (aliasPoint p m σ)‖ ≤
        Real.exp 1 * (1 + 8 / (3 * π * a)) / max 1 |(m σ : ℝ)| := fun m hm σ ↦
    norm_lineMeanSymbol_aliasPoint_le hn0 ha0 ha hp hpi' hm σ
  have hu' : ∀ m ∈ blockOffsets (ι := ι) n, ∀ σ,
      ‖lineMeanSymbol n (-aliasPoint p m σ)‖ ≤
        Real.exp 1 * (1 + 8 / (3 * π * a)) / max 1 |(m σ : ℝ)| := fun m hm σ ↦
    norm_lineMeanSymbol_neg_aliasPoint_le hn0 ha0 ha hp hpi' hm σ
  have h0 := zero_mem_blockOffsets (ι := ι) hn0
  have hd0 : ∀ σ, ‖fineDiffSymbol n (p σ)‖ ≤ (4 * π + 1) * Real.exp (2 * π) := fun σ ↦ by
    simpa [aliasPoint_zero] using norm_fineDiffSymbol_aliasPoint_le hn0 hp hpi' h0 σ
  have hd0' : ∀ σ, ‖fineDiffSymbol n (-p σ)‖ ≤ (4 * π + 1) * Real.exp (2 * π) := fun σ ↦ by
    simpa [aliasPoint_zero] using norm_fineDiffSymbol_aliasPoint_le hn0 (p := -p)
      (fun τ ↦ by simpa using hp τ) (fun τ ↦ by simpa using hpi' τ) h0 σ
  exact ⟨hD, hu, hu', fun m hm σ ↦ norm_fineDiffSymbol_aliasPoint_le hn0 hp hpi' hm σ,
    hbd n hn0 p hu hu' hd0 hd0' fun m hm ↦ by rw [one_mul]; exact hD m hm⟩

end Rectangle

/-! ### Analyticity -/

section Differentiability

variable (n : ℕ)

@[fun_prop]
theorem differentiable_lineMeanSymbol : Differentiable ℂ (lineMeanSymbol n) := by
  unfold lineMeanSymbol; fun_prop

@[fun_prop]
theorem differentiable_fineSineSymbol : Differentiable ℂ (fineSineSymbol n) := by
  unfold fineSineSymbol; fun_prop

@[fun_prop]
theorem differentiable_fineDiffSymbol : Differentiable ℂ (fineDiffSymbol n) := by
  unfold fineDiffSymbol; fun_prop

@[fun_prop]
theorem differentiable_pathMeanSymbol : Differentiable ℂ (pathMeanSymbol n) := by
  unfold pathMeanSymbol; fun_prop

@[fun_prop]
theorem differentiable_coarseDiffSymbol : Differentiable ℂ coarseDiffSymbol := by
  unfold coarseDiffSymbol; fun_prop

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [Fintype ι] [DecidableEq ι] in
@[fun_prop]
theorem differentiable_aliasPoint [Finite ι] (m : ι → ℤ) (σ : ι) :
    Differentiable ℂ (fun q : ι → ℂ ↦ aliasPoint q m σ) := by
  have := Fintype.ofFinite ι
  change Differentiable ℂ (fun q : ι → ℂ ↦ q σ + 2 * π * m σ)
  fun_prop

omit [DecidableEq ι] in
theorem differentiable_boxMeanSymbol :
    Differentiable ℂ (fun q : ι → ℂ ↦ boxMeanSymbol n q) := by
  unfold boxMeanSymbol; fun_prop

omit [DecidableEq ι] in
theorem differentiable_boxMeanSymbol_neg :
    Differentiable ℂ (fun q : ι → ℂ ↦ boxMeanSymbol n (-q)) := by
  change Differentiable ℂ (fun q : ι → ℂ ↦ ∏ μ, lineMeanSymbol n (-q μ))
  fun_prop

omit [DecidableEq ι] in
theorem differentiable_fineLapSymbol :
    Differentiable ℂ (fun q : ι → ℂ ↦ fineLapSymbol n q) := by
  unfold fineLapSymbol; fun_prop

omit [DecidableEq ι] in
theorem differentiable_boxMeanSymbol_aliasPoint (m : ι → ℤ) :
    Differentiable ℂ (fun q : ι → ℂ ↦ boxMeanSymbol n (aliasPoint q m)) := by
  unfold boxMeanSymbol; fun_prop

omit [DecidableEq ι] in
theorem differentiable_boxMeanSymbol_neg_aliasPoint (m : ι → ℤ) :
    Differentiable ℂ (fun q : ι → ℂ ↦ boxMeanSymbol n (-aliasPoint q m)) := by
  change Differentiable ℂ (fun q : ι → ℂ ↦ ∏ μ, lineMeanSymbol n (-aliasPoint q m μ))
  fun_prop

omit [DecidableEq ι] in
theorem differentiable_fineLapSymbol_aliasPoint (m : ι → ℤ) :
    Differentiable ℂ (fun q : ι → ℂ ↦ fineLapSymbol n (aliasPoint q m)) := by
  unfold fineLapSymbol; fun_prop

variable {n} {p : ι → ℂ}
  (hD : ∀ m ∈ nonzeroAliases (ι := ι) n, fineLapSymbol n (aliasPoint p m) ≠ 0)
include hD

theorem differentiableAt_aliasX (μ : ι) : DifferentiableAt ℂ (fun q ↦ aliasX n q μ) p := by
  unfold aliasX
  refine DifferentiableAt.fun_sum fun m hm ↦ ?_
  have h1 := (differentiable_boxMeanSymbol_aliasPoint n m).differentiableAt (x := p)
  have h2 := (differentiable_boxMeanSymbol_neg_aliasPoint n m).differentiableAt (x := p)
  have h3 := (differentiable_fineLapSymbol_aliasPoint n m).differentiableAt (x := p)
  have h := hD m hm
  fun_prop (disch := exact h)

theorem differentiableAt_aliasY : DifferentiableAt ℂ (fun q ↦ aliasY n q) p := by
  unfold aliasY
  refine DifferentiableAt.fun_sum fun m hm ↦ ?_
  have h1 := (differentiable_boxMeanSymbol_aliasPoint n m).differentiableAt (x := p)
  have h2 := (differentiable_boxMeanSymbol_neg_aliasPoint n m).differentiableAt (x := p)
  have h3 := (differentiable_fineLapSymbol_aliasPoint n m).differentiableAt (x := p)
  have h := pow_ne_zero 2 (hD m hm)
  fun_prop (disch := exact h)

theorem differentiableAt_aliasN (μ : ι) : DifferentiableAt ℂ (fun q ↦ aliasN n q μ) p := by
  unfold aliasN
  have hX := differentiableAt_aliasX hD μ
  have hU := (differentiable_boxMeanSymbol n (ι := ι)).differentiableAt (x := p)
  have hU' := (differentiable_boxMeanSymbol_neg n (ι := ι)).differentiableAt (x := p)
  have hL := (differentiable_fineLapSymbol n (ι := ι)).differentiableAt (x := p)
  fun_prop

theorem differentiableAt_aliasNG : DifferentiableAt ℂ (fun q ↦ aliasNG n q) p := by
  unfold aliasNG
  have hY := differentiableAt_aliasY hD
  have hU := (differentiable_boxMeanSymbol n (ι := ι)).differentiableAt (x := p)
  have hU' := (differentiable_boxMeanSymbol_neg n (ι := ι)).differentiableAt (x := p)
  have hL := (differentiable_fineLapSymbol n (ι := ι)).differentiableAt (x := p)
  fun_prop

theorem differentiableAt_aliasPi : DifferentiableAt ℂ (fun q ↦ aliasPi n q) p := by
  unfold aliasPi
  have hN : ∀ μ, DifferentiableAt ℂ (fun q ↦ aliasN n q μ) p := differentiableAt_aliasN hD
  have hX : ∀ μ, DifferentiableAt ℂ (fun q ↦ aliasX n q μ) p := differentiableAt_aliasX hD
  fun_prop

end Differentiability

/-! ### The denominators on a strip of fixed width -/

section Strip

variable {ι : Type*} [Finite ι]

/-- **Schwarz's lemma on a polydisc**: a holomorphic `G` bounded by `B` on the rectangle
`|Re q| < 5π/4`, `|Im q| < c₂`, with `|G| ≥ c` on the real cube `[-π, π]^ι`, has `|G| ≥ c/2` at
every point within `ε` of the cube, `ε ≤ c₂/2`, `ε ≤ 3 c c₂ / (8 (B + 1))`. -/
theorem half_le_norm_of_le_norm_ofReal {G : (ι → ℂ) → ℂ} {c₂ B c ε : ℝ} (hc₂ : 0 < c₂)
    (hc₂' : c₂ ≤ π / 4) (hc : 0 < c) (hB : 0 ≤ B) (hε0 : 0 ≤ ε) (hε1 : ε ≤ c₂ / 2)
    (hε2 : ε ≤ 3 * c * c₂ / (8 * (B + 1)))
    (hG : ∀ q : ι → ℂ, (∀ τ, |(q τ).re| < 5 * π / 4 ∧ |(q τ).im| < c₂) →
      DifferentiableAt ℂ G q)
    (hGB : ∀ q : ι → ℂ, (∀ τ, |(q τ).re| ≤ 5 * π / 4 ∧ |(q τ).im| ≤ c₂) → ‖G q‖ ≤ B)
    (hGc : ∀ x : ι → ℝ, (∀ τ, |x τ| ≤ π) → c ≤ ‖G (fun τ ↦ (x τ : ℂ))‖)
    {p : ι → ℂ} {x : ι → ℝ} (hx : ∀ τ, |x τ| ≤ π) (hpx : ∀ τ, ‖p τ - x τ‖ ≤ ε) :
    c / 2 ≤ ‖G p‖ := by
  classical
  have := Fintype.ofFinite ι
  set p' : ι → ℂ := fun τ ↦ (x τ : ℂ) with hp'
  set P : Set (ι → ℂ) := Set.univ.pi fun _ : ι ↦ Metric.ball (0 : ℂ) c₂
  have hball : ∀ z ∈ P, ∀ τ, |(p' τ + z τ).re| < 5 * π / 4 ∧ |(p' τ + z τ).im| < c₂ := by
    intro z hz τ
    have hzτ : ‖z τ‖ < c₂ := mem_ball_zero_iff.1 (hz τ (Set.mem_univ τ))
    have h1 := Complex.abs_re_le_norm (z τ)
    have h2 := Complex.abs_im_le_norm (z τ)
    simp only [hp', Complex.add_re, Complex.ofReal_re, Complex.add_im, Complex.ofReal_im,
      zero_add]
    refine ⟨?_, by linarith⟩
    calc |x τ + (z τ).re| ≤ |x τ| + |(z τ).re| := abs_add_le _ _
      _ < 5 * π / 4 := by linarith [hx τ, Real.pi_pos]
  have hdiff : DifferentiableOn ℂ (fun z ↦ G (p' + z)) P := by
    intro z hz
    have h := hG _ (hball z hz)
    have h' : DifferentiableAt ℂ (fun z : ι → ℂ ↦ p' + z) z := by fun_prop
    exact (h.comp z h').differentiableWithinAt
  have hbd : ∀ z ∈ P, ‖G (p' + z)‖ ≤ B := fun z hz ↦
    hGB _ fun τ ↦ ⟨(hball z hz τ).1.le, (hball z hz τ).2.le⟩
  have key := norm_sub_le_of_halfPolydisc (f := fun z ↦ G (p' + z)) (d := fun _ ↦ c₂)
    (fun _ ↦ hc₂) hdiff hbd (ξ := p - p') (ξ' := 0)
    (fun τ ↦ (hpx τ).trans hε1) (fun τ ↦ by simp only [Pi.zero_apply, norm_zero]; positivity)
    (δ := ε / c₂) (by positivity)
    (fun τ ↦ by
      rw [div_mul_cancel₀ _ hc₂.ne']
      simpa using hpx τ)
  simp only [add_sub_cancel, add_zero] at key
  have hGp' := hGc x hx
  have hε3 : 4 / 3 * B * (ε / c₂) ≤ c / 2 := by
    have h1 : ε / c₂ ≤ 3 * c / (8 * (B + 1)) := by
      rw [div_le_iff₀ hc₂]
      calc ε ≤ 3 * c * c₂ / (8 * (B + 1)) := hε2
        _ = 3 * c / (8 * (B + 1)) * c₂ := by ring
    calc 4 / 3 * B * (ε / c₂) ≤ 4 / 3 * B * (3 * c / (8 * (B + 1))) := by gcongr
      _ = c / 2 * (B / (B + 1)) := by field_simp; ring
      _ ≤ c / 2 := mul_le_of_le_one_right (by positivity)
          (by rw [div_le_one (by positivity)]; linarith)
  have h4 := norm_sub_norm_le (G p') (G p)
  rw [norm_sub_rev] at h4
  linarith

/-- **Schwarz's lemma along the imaginary directions**: a holomorphic `G` bounded by `B` on the
rectangle `|Re q| < W`, `|Im q| < h`, with `|G| ≥ c > 0` at the real points of `|x| < W - h`, has
`|G| ≥ c/2` on `|Re p| < W - h`, `|Im p| < c h / (4 B)`: `t ↦ G(Re p + i t Im p)` maps the disc
`|t| < 4B/c` into the rectangle, and Schwarz's lemma bounds its change on `[0, 1]` by `c/2`. -/
theorem half_le_norm_of_le_norm_re {G : (ι → ℂ) → ℂ} {W h B c : ℝ} (hh : 0 < h) (hc : 0 < c)
    (hG : ∀ q : ι → ℂ, (∀ τ, |(q τ).re| < W ∧ |(q τ).im| < h) → DifferentiableAt ℂ G q)
    (hGB : ∀ q : ι → ℂ, (∀ τ, |(q τ).re| < W ∧ |(q τ).im| < h) → ‖G q‖ ≤ B)
    (hGc : ∀ x : ι → ℝ, (∀ τ, |x τ| < W - h) → c ≤ ‖G (fun τ ↦ (x τ : ℂ))‖)
    {p : ι → ℂ} (hpr : ∀ τ, |(p τ).re| < W - h) (hpi : ∀ τ, |(p τ).im| < c * h / (4 * B)) :
    c / 2 ≤ ‖G p‖ := by
  have := Fintype.ofFinite ι
  have hx0 : ∀ τ, |((p τ).re : ℂ).re| < W ∧ |((p τ).re : ℂ).im| < h := fun τ ↦
    ⟨by rw [Complex.ofReal_re]; linarith [hpr τ], by rw [Complex.ofReal_im, abs_zero]; exact hh⟩
  have hGx := hGc (fun τ ↦ (p τ).re) hpr
  have hB : 0 < B := hc.trans_le (hGx.trans (hGB _ hx0))
  have hB0 := hB.ne'
  have hc0 := hc.ne'
  set g : ℂ → ℂ := fun t ↦ G (fun τ ↦ ((p τ).re : ℂ) + t * (I * (p τ).im)) with hg
  have hR : 1 < 4 * B / c := by
    rw [lt_div_iff₀ hc]; linarith [hGx.trans (hGB _ hx0)]
  have hmem : ∀ t ∈ Metric.ball (0 : ℂ) (4 * B / c), ∀ τ,
      |(((p τ).re : ℂ) + t * (I * (p τ).im)).re| < W ∧
        |(((p τ).re : ℂ) + t * (I * (p τ).im)).im| < h := by
    intro t ht τ
    have ht' : ‖t‖ < 4 * B / c := mem_ball_zero_iff.1 ht
    have hty : ‖t‖ * |(p τ).im| < h := by
      calc ‖t‖ * |(p τ).im| ≤ ‖t‖ * (c * h / (4 * B)) :=
            mul_le_mul_of_nonneg_left (hpi τ).le (norm_nonneg _)
        _ < 4 * B / c * (c * h / (4 * B)) := mul_lt_mul_of_pos_right ht' (by positivity)
        _ = h := by field_simp
    have h1 := mul_le_mul_of_nonneg_right (Complex.abs_im_le_norm t) (abs_nonneg (p τ).im)
    have h2 := mul_le_mul_of_nonneg_right (Complex.abs_re_le_norm t) (abs_nonneg (p τ).im)
    have hre : (((p τ).re : ℂ) + t * (I * (p τ).im)).re = (p τ).re - t.im * (p τ).im := by
      simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
        Complex.ofReal_im, Complex.mul_im]
      ring
    have him : (((p τ).re : ℂ) + t * (I * (p τ).im)).im = t.re * (p τ).im := by
      simp only [Complex.add_im, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
        Complex.ofReal_im, Complex.mul_im]
      ring
    rw [hre, him]
    constructor
    · calc |(p τ).re - t.im * (p τ).im| ≤ |(p τ).re| + |t.im * (p τ).im| := abs_sub _ _
        _ = |(p τ).re| + |t.im| * |(p τ).im| := by rw [abs_mul]
        _ < W := by linarith [hpr τ]
    · rw [abs_mul]; linarith
  have hdiff : DifferentiableOn ℂ g (Metric.ball 0 (4 * B / c)) := fun t ht ↦ by
    have hq : DifferentiableAt ℂ (fun t : ℂ ↦ fun τ ↦ ((p τ).re : ℂ) + t * (I * (p τ).im)) t := by
      fun_prop
    exact ((hG _ (hmem t ht)).comp t hq).differentiableWithinAt
  have key := norm_sub_le_mul_two_div_of_ball hR hdiff fun t ht ↦ hGB _ (hmem t ht)
  have hg1 : g 1 = G p := by
    simp only [hg, one_mul]
    congr 1
    funext τ
    rw [mul_comm]
    exact Complex.re_add_im (p τ)
  have hg0 : g 0 = G (fun τ ↦ ((p τ).re : ℂ)) := by simp [hg]
  have hR2 : B * (2 / (4 * B / c)) = c / 2 := by field_simp; ring
  rw [hg1, hg0, hR2] at key
  have h4 := norm_sub_norm_le (G (fun τ ↦ ((p τ).re : ℂ))) (G p)
  rw [norm_sub_rev] at h4
  linarith

end Strip

section StripBounds

variable (ι : Type*) [Fintype ι] [DecidableEq ι]

/-- **The denominators on a strip of fixed width**, uniformly in `n ≠ 0`: there are `κ, δ > 0`,
`c > 0` and `C_u, C_d, c_D, B` such that on `|Re p_τ| ≤ π + δ`, `|Im p_τ| ≤ κ` the alias bounds
of `exists_rectangle_bounds` (for `u(q_{m,σ})` and `u(-q_{m,σ})`) hold, `D_0 ≠ 0` when some
`|Re p_σ| ≥ π - δ`, and `c ≤ |N_μ|, |N_G|, |Π| ≤ B`, `|X_μ|, |Y|, |D_0| ≤ B`. The lower bounds
come from the real cube (`le_aliasN`, `le_aliasNG`, `le_aliasPi`) by Schwarz's lemma on polydiscs
of fixed radius. -/
theorem exists_strip_bounds :
    ∃ κ > 0, ∃ δ > 0, ∃ c > 0, ∃ Cu Cd cD B : ℝ, 0 ≤ Cu ∧ 0 ≤ Cd ∧ 0 < cD ∧ 0 ≤ B ∧
      δ ≤ π / 4 ∧ κ ≤ 1 / 2 ∧
      ∀ n, n ≠ 0 → ∀ p : ι → ℂ, (∀ τ, |(p τ).re| ≤ π + δ) → (∀ τ, |(p τ).im| ≤ κ) →
        (∀ m ∈ blockOffsets (ι := ι) n, ∀ σ,
          ‖lineMeanSymbol n (aliasPoint p m σ)‖ ≤ Cu / max 1 |(m σ : ℝ)|) ∧
        (∀ m ∈ blockOffsets (ι := ι) n, ∀ σ,
          ‖lineMeanSymbol n (-aliasPoint p m σ)‖ ≤ Cu / max 1 |(m σ : ℝ)|) ∧
        (∀ m ∈ blockOffsets (ι := ι) n, ∀ σ,
          ‖fineDiffSymbol n (aliasPoint p m σ)‖ ≤ Cd * max 1 |(m σ : ℝ)|) ∧
        (∀ m ∈ nonzeroAliases (ι := ι) n,
          cD * ∑ σ, (m σ : ℝ) ^ 2 ≤ (fineLapSymbol n (aliasPoint p m)).re) ∧
        (∀ σ, π - δ ≤ |(p σ).re| → fineLapSymbol n p ≠ 0) ∧
        (∀ μ, ‖aliasX n p μ‖ ≤ B) ∧ ‖aliasY n p‖ ≤ B ∧ ‖fineLapSymbol n p‖ ≤ B ∧
        (∀ μ, c ≤ ‖aliasN n p μ‖ ∧ ‖aliasN n p μ‖ ≤ B) ∧
        (c ≤ ‖aliasNG n p‖ ∧ ‖aliasNG n p‖ ≤ B) ∧ (c ≤ ‖aliasPi n p‖ ∧ ‖aliasPi n p‖ ≤ B) := by
  obtain ⟨c₂, hc₂0, hc₂1, Cu, Cd, cD, B, hCu, hCd, hcD, hB, hrect⟩ := exists_rectangle_bounds ι
  set d : ℕ := Fintype.card ι with hd_def
  set c₀ : ℝ := (2 / π) ^ ((2 * d + 2) * (d + 1)) with hc₀
  have h2π0 : (0 : ℝ) < 2 / π := by positivity
  have h2π1 : 2 / π ≤ (1 : ℝ) := by rw [div_le_one Real.pi_pos]; linarith [Real.pi_gt_three]
  have hc₀0 : 0 < c₀ := by positivity
  set ε : ℝ := min (c₂ / 2) (3 * c₀ * c₂ / (8 * (B + 1))) with hε
  have hε0 : 0 < ε := lt_min (by positivity) (by positivity)
  have hε1 : ε ≤ c₂ / 2 := min_le_left _ _
  have hε2 : ε ≤ 3 * c₀ * c₂ / (8 * (B + 1)) := min_le_right _ _
  have hc₂π : c₂ ≤ π / 4 := hc₂1.trans (by linarith [Real.pi_gt_three])
  refine ⟨ε / 2, by positivity, ε / 2, by positivity, c₀ / 2, by positivity, Cu, Cd, cD, B,
    hCu, hCd, hcD, hB, by linarith, by linarith, ?_⟩
  intro n hn p hpr hpi
  have hp5 : ∀ τ, |(p τ).re| ≤ 5 * π / 4 := fun τ ↦ by linarith [hpr τ, Real.pi_gt_three]
  have hpc : ∀ τ, |(p τ).im| ≤ c₂ := fun τ ↦ by linarith [hpi τ]
  obtain ⟨hu, hu', hdd, hD, hD0, hX, hY, hDn, hN, hG, hP⟩ := hrect n hn p hp5 hpc
  -- the Schwarz hypotheses
  have hopen : ∀ q : ι → ℂ, (∀ τ, |(q τ).re| < 5 * π / 4 ∧ |(q τ).im| < c₂) →
      ∀ m ∈ nonzeroAliases (ι := ι) n, fineLapSymbol n (aliasPoint q m) ≠ 0 := by
    intro q hq m hm h0
    obtain ⟨-, -, -, hq3, -⟩ := hrect n hn q (fun τ ↦ (hq τ).1.le) (fun τ ↦ (hq τ).2.le)
    have h1 := hq3 m hm
    have h2 := one_le_sum_sq (Finset.mem_erase.1 hm).1
    rw [h0, Complex.zero_re] at h1
    nlinarith
  have hreal : ∀ k, k ≤ (2 * d + 2) * (d + 1) → ∀ z : ℂ, ((2 / π : ℝ) : ℂ) ^ k ≤ z →
      c₀ ≤ ‖z‖ := by
    intro k hk z hz
    have h1 : (2 / π : ℝ) ^ k ≤ z.re := by
      have := (Complex.le_def.1 hz).1
      rwa [← Complex.ofReal_pow, Complex.ofReal_re] at this
    calc c₀ ≤ (2 / π) ^ k := pow_le_pow_of_le_one h2π0.le h2π1 hk
      _ ≤ z.re := h1
      _ ≤ ‖z‖ := Complex.re_le_norm z
  -- the real centre
  set x : ι → ℝ := fun τ ↦ max (-π) (min π (p τ).re) with hx_def
  have hx : ∀ τ, |x τ| ≤ π := fun τ ↦
    abs_le.2 ⟨le_max_left _ _, max_le (by linarith [Real.pi_pos]) (min_le_left _ _)⟩
  have hpx : ∀ τ, ‖p τ - x τ‖ ≤ ε := by
    intro τ
    have h1 := abs_le.1 (hpr τ)
    have h2 : |(p τ).re - x τ| ≤ ε / 2 := by
      simp only [hx_def]
      rcases le_total (p τ).re π with h | h
      · rw [min_eq_right h]
        rcases le_total (-π) (p τ).re with h' | h'
        · rw [max_eq_right h', sub_self, abs_zero]; positivity
        · rw [max_eq_left h', abs_le]; constructor <;> linarith
      · rw [min_eq_left h, max_eq_right (by linarith [Real.pi_pos]), abs_le]
        constructor <;> linarith
    calc ‖p τ - x τ‖ ≤ |(p τ - x τ).re| + |(p τ - x τ).im| :=
          Complex.norm_le_abs_re_add_abs_im _
      _ = |(p τ).re - x τ| + |(p τ).im| := by simp
      _ ≤ ε / 2 + ε / 2 := add_le_add h2 (hpi τ)
      _ = ε := by ring
  have hbox : ∀ q : ι → ℂ, (∀ τ, |(q τ).re| ≤ 5 * π / 4 ∧ |(q τ).im| ≤ c₂) →
      (∀ μ, ‖aliasN n q μ‖ ≤ B) ∧ ‖aliasNG n q‖ ≤ B ∧ ‖aliasPi n q‖ ≤ B := by
    intro q hq
    obtain ⟨-, -, -, -, -, -, -, -, hNq, hGq, hPq⟩ :=
      hrect n hn q (fun τ ↦ (hq τ).1) (fun τ ↦ (hq τ).2)
    exact ⟨hNq, hGq, hPq⟩
  have hNlow : ∀ μ, c₀ / 2 ≤ ‖aliasN n p μ‖ := fun μ ↦
    half_le_norm_of_le_norm_ofReal hc₂0 hc₂π hc₀0 hB hε0.le hε1 hε2
      (fun q hq ↦ differentiableAt_aliasN (hopen q hq) μ) (fun q hq ↦ (hbox q hq).1 μ)
      (fun y hy ↦ hreal _ (Nat.le_mul_of_pos_right _ (by omega)) _ (le_aliasN hn hy μ)) hx hpx
  have hGlow : c₀ / 2 ≤ ‖aliasNG n p‖ :=
    half_le_norm_of_le_norm_ofReal hc₂0 hc₂π hc₀0 hB hε0.le hε1 hε2
      (fun q hq ↦ differentiableAt_aliasNG (hopen q hq)) (fun q hq ↦ (hbox q hq).2.1)
      (fun y hy ↦ hreal _ (by nlinarith) _ (le_aliasNG hn hy)) hx hpx
  have hPlow : c₀ / 2 ≤ ‖aliasPi n p‖ :=
    half_le_norm_of_le_norm_ofReal hc₂0 hc₂π hc₀0 hB hε0.le hε1 hε2
      (fun q hq ↦ differentiableAt_aliasPi (hopen q hq)) (fun q hq ↦ (hbox q hq).2.2)
      (fun y hy ↦ hreal _ (Nat.mul_le_mul_left _ (by omega)) _ (le_aliasPi hn hy)) hx hpx
  refine ⟨hu, hu', hdd, hD, fun σ hσ ↦ ?_, hX, hY, hDn, fun μ ↦ ⟨hNlow μ, hN μ⟩, ⟨hGlow, hG⟩,
    ⟨hPlow, hP⟩⟩
  have h1 := hD0 σ (by linarith [Real.pi_gt_three])
  intro h0
  rw [h0, Complex.zero_re] at h1
  linarith

end StripBounds

/-! ### Bounds and analyticity of the minimiser symbol -/

section KernelBounds

variable {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι] {p : ι → ℂ}

theorem norm_prod_aliasN_le {B : ℝ} (hN : ∀ τ, ‖aliasN n p τ‖ ≤ B) :
    ‖∏ τ, aliasN n p τ‖ ≤ B ^ Fintype.card ι := by
  refine (Finset.norm_prod_le _ _).trans ?_
  rw [← card_univ, ← prod_const]
  exact Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun τ _ ↦ hN τ

/-- `|Λ_{μν}| ≤ B/c + Bρ² BU² B^d / c³` from `c ≤ |N|, |Π|`, `|N|, |D_0| ≤ B`,
`|U_0|, |U_0^*| ≤ BU`, `|ρ| ≤ Bρ`. -/
theorem norm_lineFormSymbol_le {c B BU Bρ : ℝ} (hc : 0 < c) (hBρ : 0 ≤ Bρ)
    (hN : ∀ τ, c ≤ ‖aliasN n p τ‖ ∧ ‖aliasN n p τ‖ ≤ B) (hPi : c ≤ ‖aliasPi n p‖)
    (hD : ‖fineLapSymbol n p‖ ≤ B) (hU : ‖boxMeanSymbol n p‖ ≤ BU)
    (hU' : ‖boxMeanSymbol n (-p)‖ ≤ BU)
    (hρ : ∀ τ, ‖coarseDiffSymbol (p τ)‖ ≤ Bρ ∧ ‖coarseDiffSymbol (-p τ)‖ ≤ Bρ) (μ ν : ι) :
    ‖lineFormSymbol n p μ ν‖ ≤ B / c + Bρ ^ 2 * BU ^ 2 * B ^ Fintype.card ι / c ^ 3 := by
  have hB : 0 ≤ B := (norm_nonneg _).trans hD
  have hprod := norm_prod_aliasN_le fun τ ↦ (hN τ).2
  have hNμ := (hN μ).1
  have hNν := (hN ν).1
  have hρμ := (hρ μ).1
  have hρν := (hρ ν).2
  rw [lineFormSymbol]
  refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
  · split_ifs
    · rw [norm_div]; exact div_le_div₀ hB hD hc hNμ
    · rw [norm_zero]; positivity
  · have hBU : 0 ≤ BU := (norm_nonneg _).trans hU
    simp only [norm_div, norm_mul]
    calc _ ≤ Bρ * Bρ * (BU * BU) * B ^ Fintype.card ι / (c * c * c) := by
          gcongr
      _ = _ := by ring

/-- `|ω_ν| ≤ Bρ B BU² B^d / c³` from `c ≤ |N|, |N_G|, |Π|`. -/
theorem norm_lineGaugeSymbol_le {c B BU Bρ : ℝ} (hc : 0 < c) (hBρ : 0 ≤ Bρ)
    (hN : ∀ τ, c ≤ ‖aliasN n p τ‖ ∧ ‖aliasN n p τ‖ ≤ B) (hG : c ≤ ‖aliasNG n p‖)
    (hPi : c ≤ ‖aliasPi n p‖) (hD : ‖fineLapSymbol n p‖ ≤ B) (hU : ‖boxMeanSymbol n p‖ ≤ BU)
    (hU' : ‖boxMeanSymbol n (-p)‖ ≤ BU) (hρ : ∀ τ, ‖coarseDiffSymbol (-p τ)‖ ≤ Bρ) (ν : ι) :
    ‖lineGaugeSymbol n p ν‖ ≤ Bρ * B * BU ^ 2 * B ^ Fintype.card ι / c ^ 3 := by
  have hB : 0 ≤ B := (norm_nonneg _).trans hD
  have hBU : 0 ≤ BU := (norm_nonneg _).trans hU
  have hprod := norm_prod_aliasN_le fun τ ↦ (hN τ).2
  have hNν := (hN ν).1
  have hρν := hρ ν
  rw [lineGaugeSymbol]
  simp only [norm_div, norm_mul]
  calc _ ≤ Bρ * B * (BU * BU) * B ^ Fintype.card ι / (c * c * c) := by gcongr
    _ = _ := by ring

/-- The zero-alias minimiser symbol is bounded by its numerators over `c⁴`. -/
theorem norm_lineLandauSymbol_zero_le {c B BU BV Bd Bρ Bu : ℝ} (hc : 0 < c) (hBU : 0 ≤ BU)
    (hBV : 0 ≤ BV) (hBd : 0 ≤ Bd) (hBρ : 0 ≤ Bρ)
    (hN : ∀ τ, c ≤ ‖aliasN n p τ‖ ∧ ‖aliasN n p τ‖ ≤ B) (hG : c ≤ ‖aliasNG n p‖)
    (hPi : c ≤ ‖aliasPi n p‖) (hD : ‖fineLapSymbol n p‖ ≤ B) (hX : ∀ τ, ‖aliasX n p τ‖ ≤ B)
    (hY : ‖aliasY n p‖ ≤ B) (hU : ‖boxMeanSymbol n p‖ ≤ BU) (hU' : ‖boxMeanSymbol n (-p)‖ ≤ BU)
    (hV : ∀ τ, ‖pathMeanSymbol n (-p τ)‖ ≤ BV) (hd : ∀ τ, ‖fineDiffSymbol n (p τ)‖ ≤ Bd)
    (hρ : ∀ τ, ‖coarseDiffSymbol (-p τ)‖ ≤ Bρ) (hu : ∀ τ, ‖lineMeanSymbol n (p τ)‖ ≤ Bu)
    (hu' : ∀ τ, ‖lineMeanSymbol n (-p τ)‖ ≤ Bu) (μ ν : ι) :
    ‖lineLandauSymbol n p 0 μ ν‖ ≤
      BU * BV / c + Bd * Bρ * BU ^ 3 * (B + Bu ^ 2 * B * B) * B ^ Fintype.card ι / c ^ 4 := by
  have hB : 0 ≤ B := (norm_nonneg _).trans hD
  have hprod := norm_prod_aliasN_le fun τ ↦ (hN τ).2
  have hNμ := (hN μ).1
  have hNν := (hN ν).1
  have hVμ := hV μ
  have hdμ := hd μ
  have hρν := hρ ν
  have hXY : ‖aliasX n p μ - lineMeanSymbol n (p μ) * lineMeanSymbol n (-p μ) *
      fineLapSymbol n p * aliasY n p‖ ≤ B + Bu ^ 2 * B * B := by
    refine (norm_sub_le _ _).trans (add_le_add (hX μ) ?_)
    rw [norm_mul, norm_mul, norm_mul, sq]
    have huμ := hu μ
    have huμ' := hu' μ
    have hBu : 0 ≤ Bu := (norm_nonneg _).trans huμ
    gcongr
  simp only [lineLandauSymbol, eq_self, ↓reduceIte]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · split_ifs
    · rw [norm_div, norm_mul]
      exact div_le_div₀ (by positivity) (mul_le_mul hU' hVμ (norm_nonneg _) hBU) hc hNμ
    · rw [norm_zero]; positivity
  · simp only [norm_div, norm_mul]
    calc _ ≤ Bd * Bρ * BU * (BU * BU) * (B + Bu ^ 2 * B * B) * B ^ Fintype.card ι /
          (c * c * c * c) := by
          gcongr
      _ = _ := by ring

/-- **The alias bound for the minimiser symbol** (`m ≠ 0`), with `P = ∏_σ ⟨m_σ⟩⁻¹`:
`|h(p, m)| ≤ C_u^d C_v L / c_D · ⟨m_μ⟩⁻¹ P / |m|² + C_d C_u^d L / c_D² · ⟨m_μ⟩ P / |m|⁴` from the
alias bounds and `|Λ|, |ω| ≤ L` (the first term is `U V*_μ Λ / D`, the second `d_μ U ω / D²`). -/
theorem norm_lineLandauSymbol_le_inv_mul {m : ι → ℤ} (hm : m ≠ 0) {Cu Cv Cd cD L : ℝ}
    (hCu : 0 ≤ Cu) (hCv : 0 ≤ Cv) (hCd : 0 ≤ Cd) (hcD : 0 < cD) (hL : 0 ≤ L)
    (hu : ∀ σ, ‖lineMeanSymbol n (-aliasPoint p m σ)‖ ≤ Cu / max 1 |(m σ : ℝ)|)
    (hV : ∀ σ, ‖pathMeanSymbol n (-aliasPoint p m σ)‖ ≤ Cv / max 1 |(m σ : ℝ)|)
    (hdm : ∀ σ, ‖fineDiffSymbol n (aliasPoint p m σ)‖ ≤ Cd * max 1 |(m σ : ℝ)|)
    (hDm : cD * ∑ σ, (m σ : ℝ) ^ 2 ≤ (fineLapSymbol n (aliasPoint p m)).re) {μ ν : ι}
    (hΛ : ‖lineFormSymbol n p μ ν‖ ≤ L) (hω : ‖lineGaugeSymbol n p ν‖ ≤ L) :
    ‖lineLandauSymbol n p m μ ν‖ ≤
      Cu ^ Fintype.card ι * Cv * L / cD *
          ((max 1 |(m μ : ℝ)|)⁻¹ * (∏ σ, (max 1 |(m σ : ℝ)|)⁻¹) / ∑ σ, (m σ : ℝ) ^ 2) +
        Cd * Cu ^ Fintype.card ι * L / cD ^ 2 *
          (max 1 |(m μ : ℝ)| * (∏ σ, (max 1 |(m σ : ℝ)|)⁻¹) / (∑ σ, (m σ : ℝ) ^ 2) ^ 2) := by
  set S : ℝ := ∑ σ, (m σ : ℝ) ^ 2 with hS_def
  set P : ℝ := ∏ σ, (max 1 |(m σ : ℝ)|)⁻¹ with hP_def
  set w : ℝ := max 1 |(m μ : ℝ)| with hw_def
  have hS1 : 1 ≤ S := one_le_sum_sq hm
  have hw1 : 1 ≤ w := le_max_left _ _
  have hP0 : 0 ≤ P := prod_nonneg fun σ _ ↦ inv_nonneg.2 (zero_le_one.trans (le_max_left _ _))
  have hU := norm_boxMeanSymbol_le (q := -aliasPoint p m) hu
  have hDn : cD * S ≤ ‖fineLapSymbol n (aliasPoint p m)‖ := hDm.trans (Complex.re_le_norm _)
  have hVμ := hV μ
  have hdμ := hdm μ
  have hcS : 0 < cD * S := by positivity
  have hw0 : w ≠ 0 := (zero_lt_one.trans_le hw1).ne'
  have hS0 : S ≠ 0 := (zero_lt_one.trans_le hS1).ne'
  have hcD0 : cD ≠ 0 := hcD.ne'
  simp only [lineLandauSymbol, hm, ↓reduceIte]
  refine (norm_add_le _ _).trans ?_
  rw [norm_div, norm_mul, norm_mul, norm_div, norm_mul, norm_mul, norm_pow]
  have t1 : ‖boxMeanSymbol n (-aliasPoint p m)‖ * ‖pathMeanSymbol n (-aliasPoint p m μ)‖ *
      ‖lineFormSymbol n p μ ν‖ / ‖fineLapSymbol n (aliasPoint p m)‖ ≤
      Cu ^ Fintype.card ι * Cv * L / cD * (w⁻¹ * P / S) := by
    calc _ ≤ Cu ^ Fintype.card ι * P * (Cv / w) * L / (cD * S) := by gcongr
      _ = _ := by field_simp
  have t2 : ‖fineDiffSymbol n (aliasPoint p m μ)‖ * ‖boxMeanSymbol n (-aliasPoint p m)‖ *
      ‖lineGaugeSymbol n p ν‖ / ‖fineLapSymbol n (aliasPoint p m)‖ ^ 2 ≤
      Cd * Cu ^ Fintype.card ι * L / cD ^ 2 * (w * P / S ^ 2) := by
    calc _ ≤ Cd * w * (Cu ^ Fintype.card ι * P) * L / (cD * S) ^ 2 := by gcongr
      _ = _ := by field_simp
  exact add_le_add t1 t2

/-- **The alias bound for the minimiser symbol** (`m ≠ 0`):
`|h(p, m)| ≤ (C_u^d C_v L / c_D + C_d C_u^d L / c_D²) ∏_σ ⟨m_σ⟩^{-β}` from the alias bounds and
`|Λ|, |ω| ≤ L`. -/
theorem norm_lineLandauSymbol_le {m : ι → ℤ} (hm : m ≠ 0) {Cu Cv Cd cD L : ℝ} (hCu : 0 ≤ Cu)
    (hCv : 0 ≤ Cv) (hCd : 0 ≤ Cd) (hcD : 0 < cD) (hL : 0 ≤ L)
    (hu : ∀ σ, ‖lineMeanSymbol n (-aliasPoint p m σ)‖ ≤ Cu / max 1 |(m σ : ℝ)|)
    (hV : ∀ σ, ‖pathMeanSymbol n (-aliasPoint p m σ)‖ ≤ Cv / max 1 |(m σ : ℝ)|)
    (hdm : ∀ σ, ‖fineDiffSymbol n (aliasPoint p m σ)‖ ≤ Cd * max 1 |(m σ : ℝ)|)
    (hDm : cD * ∑ σ, (m σ : ℝ) ^ 2 ≤ (fineLapSymbol n (aliasPoint p m)).re) {μ ν : ι}
    (hΛ : ‖lineFormSymbol n p μ ν‖ ≤ L) (hω : ‖lineGaugeSymbol n p ν‖ ≤ L) :
    ‖lineLandauSymbol n p m μ ν‖ ≤
      (Cu ^ Fintype.card ι * Cv * L / cD + Cd * Cu ^ Fintype.card ι * L / cD ^ 2) *
        ∏ σ, max 1 |(m σ : ℝ)| ^ (-(1 + 2 / (Fintype.card ι + 1 : ℝ))) := by
  have hP0 : 0 ≤ ∏ σ, (max 1 |(m σ : ℝ)|)⁻¹ :=
    prod_nonneg fun σ _ ↦ inv_nonneg.2 (zero_le_one.trans (le_max_left _ _))
  have hS0 : 0 ≤ ∑ σ, (m σ : ℝ) ^ 2 := zero_le_one.trans (one_le_sum_sq hm)
  have k1 : (max 1 |(m μ : ℝ)|)⁻¹ * (∏ σ, (max 1 |(m σ : ℝ)|)⁻¹) / ∑ σ, (m σ : ℝ) ^ 2 ≤
      ∏ σ, max 1 |(m σ : ℝ)| ^ (-(1 + 2 / (Fintype.card ι + 1 : ℝ))) :=
    (div_le_div_of_nonneg_right (mul_le_of_le_one_left hP0
      (inv_le_one_of_one_le₀ (le_max_left _ _))) hS0).trans (prod_inv_div_sum_sq_le hm)
  have k2 := mul_prod_inv_div_sum_sq_sq_le hm μ
  refine (norm_lineLandauSymbol_le_inv_mul hm hCu hCv hCd hcD hL hu hV hdm hDm hΛ hω).trans ?_
  rw [add_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left k1 (by positivity))
    (mul_le_mul_of_nonneg_left k2 (by positivity))

/-- **The weighted alias summand** (`m ≠ 0`, `0 ≤ α ≤ 1`): on `|Re p_j| ≤ a`, `|Im p_j| ≤ b`,
with the weight `max {1, |d_l(q_m)|, |d_l(q_m)| |q_m|_1^α}` (`|q|_1 = ∑_j |q_j|`),
`|h(p, m)| max {…} ≤ (A₁ + A₂) K ∏_σ ⟨m_σ⟩^{-(1 + (1 - α)/(d + 1))}`, where
`A₁ = C_u^d C_v L / c_D`, `A₂ = C_d C_u^d L / c_D²`, `K = 1 + C_d + C_d (d (a + b + 2π))^α`. -/
theorem norm_lineLandauSymbol_mul_max_le {m : ι → ℤ} (hm : m ≠ 0) {Cu Cv Cd cD L a b α : ℝ}
    (hCu : 0 ≤ Cu) (hCv : 0 ≤ Cv) (hCd : 0 ≤ Cd) (hcD : 0 < cD) (hL : 0 ≤ L) (ha : 0 ≤ a)
    (hb : 0 ≤ b) (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hp : ∀ j, |(p j).re| ≤ a)
    (hpi : ∀ j, |(p j).im| ≤ b)
    (hu : ∀ σ, ‖lineMeanSymbol n (-aliasPoint p m σ)‖ ≤ Cu / max 1 |(m σ : ℝ)|)
    (hV : ∀ σ, ‖pathMeanSymbol n (-aliasPoint p m σ)‖ ≤ Cv / max 1 |(m σ : ℝ)|)
    (hdm : ∀ σ, ‖fineDiffSymbol n (aliasPoint p m σ)‖ ≤ Cd * max 1 |(m σ : ℝ)|)
    (hDm : cD * ∑ σ, (m σ : ℝ) ^ 2 ≤ (fineLapSymbol n (aliasPoint p m)).re) {μ ν l : ι}
    (hΛ : ‖lineFormSymbol n p μ ν‖ ≤ L) (hω : ‖lineGaugeSymbol n p ν‖ ≤ L) :
    ‖lineLandauSymbol n p m μ ν‖ * max (max 1 ‖fineDiffSymbol n (aliasPoint p m l)‖)
        (‖fineDiffSymbol n (aliasPoint p m l)‖ * (∑ j, ‖aliasPoint p m j‖) ^ α) ≤
      (Cu ^ Fintype.card ι * Cv * L / cD + Cd * Cu ^ Fintype.card ι * L / cD ^ 2) *
        (1 + Cd + Cd * (Fintype.card ι * (a + b + 2 * π)) ^ α) *
        ∏ σ, max 1 |(m σ : ℝ)| ^ (-(1 + 2 / (Fintype.card ι + 1 : ℝ) * ((1 - α) / 2))) := by
  have hS1 : 1 ≤ ∑ σ, (m σ : ℝ) ^ 2 := one_le_sum_sq hm
  have hr1 : 1 ≤ Real.sqrt (∑ σ, (m σ : ℝ) ^ 2) := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hS1
  have hx : ‖fineDiffSymbol n (aliasPoint p m l)‖ ≤ Cd * Real.sqrt (∑ σ, (m σ : ℝ) ^ 2) :=
    (hdm l).trans (mul_le_mul_of_nonneg_left (max_one_abs_le_sqrt hm l) hCd)
  have hy : ∑ j, ‖aliasPoint p m j‖ ≤
      Fintype.card ι * (a + b + 2 * π) * Real.sqrt (∑ σ, (m σ : ℝ) ^ 2) := by
    rw [mul_assoc]
    exact sum_norm_aliasPoint_le hp hpi hr1 fun j ↦
      (le_max_right _ _).trans (max_one_abs_le_sqrt hm j)
  have hw := max_max_mul_rpow_le (norm_nonneg _) (sum_nonneg fun j _ ↦ norm_nonneg _) hr1 hα0
    hx hy
  have hsq : Real.sqrt (∑ σ, (m σ : ℝ) ^ 2) ^ (1 + α) =
      (∑ σ, (m σ : ℝ) ^ 2) ^ ((1 + α) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (zero_le_one.trans hS1)]
    congr 1
    ring
  rw [hsq] at hw
  have hh := norm_lineLandauSymbol_le_inv_mul hm hCu hCv hCd hcD hL hu hV hdm hDm hΛ hω
  have hA := add_mul_sum_sq_rpow_le hm μ
    (A₁ := Cu ^ Fintype.card ι * Cv * L / cD) (A₂ := Cd * Cu ^ Fintype.card ι * L / cD ^ 2)
    (by positivity) (by positivity) hα1
  have hK : 0 ≤ 1 + Cd + Cd * (Fintype.card ι * (a + b + 2 * π)) ^ α := by positivity
  have hwt : 0 ≤ max (max 1 ‖fineDiffSymbol n (aliasPoint p m l)‖)
      (‖fineDiffSymbol n (aliasPoint p m l)‖ * (∑ j, ‖aliasPoint p m j‖) ^ α) :=
    (zero_le_one.trans (le_max_left _ _)).trans (le_max_left _ _)
  have key := mul_le_mul_of_nonneg_left hA hK
  refine (mul_le_mul hh hw hwt ((norm_nonneg _).trans hh)).trans
    (Eq.trans_le ?_ (key.trans_eq ?_)) <;> ring

/-- **The kernel symbol is bounded** by `e^d (H_0 + C_h (∑_k ⟨k⟩^{-β})^d)` when the zero alias is
bounded by `H_0` and the nonzero aliases by `C_h ∏_σ ⟨m_σ⟩^{-β}`. -/
theorem norm_lineLandauKernelSymbol_le (hn : n ≠ 0) {r : ι → ℝ} (hr : ∀ σ, |r σ| ≤ 1 / 2)
    (hpi : ∀ σ, |(p σ).im| ≤ 1 / 2) {H0 Ch : ℝ} (hCh : 0 ≤ Ch) {μ ν : ι}
    (h0 : ‖lineLandauSymbol n p 0 μ ν‖ ≤ H0)
    (hm : ∀ m ∈ nonzeroAliases (ι := ι) n, ‖lineLandauSymbol n p m μ ν‖ ≤
      Ch * ∏ σ, max 1 |(m σ : ℝ)| ^ (-(1 + 2 / (Fintype.card ι + 1 : ℝ)))) :
    ‖lineLandauKernelSymbol n p r μ ν‖ ≤ Real.exp (Fintype.card ι) * (H0 + Ch *
      (∑' k : ℤ, max 1 |(k : ℝ)| ^ (-(1 + 2 / (Fintype.card ι + 1 : ℝ)))) ^
        Fintype.card ι) := by
  have hβ : 1 < 1 + 2 / (Fintype.card ι + 1 : ℝ) := by
    have : 0 < 2 / ((Fintype.card ι : ℝ) + 1) := by positivity
    linarith
  have he : ∀ m : ι → ℤ,
      ‖cexp (I * ∑ σ, aliasPoint p m σ * r σ)‖ ≤ Real.exp (Fintype.card ι) := by
    intro m
    rw [Complex.norm_exp, Real.exp_le_exp, Complex.I_mul_re, Complex.im_sum, ← sum_neg_distrib]
    have hσ : ∀ σ, -(aliasPoint p m σ * (r σ : ℂ)).im ≤ 1 := fun σ ↦ by
      rw [mul_comm, Complex.im_ofReal_mul, aliasPoint_im]
      calc -(r σ * (p σ).im) ≤ |r σ * (p σ).im| := neg_le_abs _
        _ = |r σ| * |(p σ).im| := abs_mul _ _
        _ ≤ 1 / 2 * (1 / 2) := mul_le_mul (hr σ) (hpi σ) (abs_nonneg _) (by norm_num)
        _ ≤ 1 := by norm_num
    calc ∑ σ, -(aliasPoint p m σ * (r σ : ℂ)).im ≤ ∑ _σ : ι, (1 : ℝ) :=
          sum_le_sum fun σ _ ↦ hσ σ
      _ = Fintype.card ι := by simp
  have hH0 : 0 ≤ H0 := (norm_nonneg _).trans h0
  rw [lineLandauKernelSymbol]
  calc ‖∑ m ∈ blockOffsets (ι := ι) n,
        cexp (I * ∑ σ, aliasPoint p m σ * r σ) * lineLandauSymbol n p m μ ν‖
      ≤ ∑ m ∈ blockOffsets (ι := ι) n,
        ‖cexp (I * ∑ σ, aliasPoint p m σ * r σ) * lineLandauSymbol n p m μ ν‖ := norm_sum_le _ _
    _ ≤ ∑ m ∈ blockOffsets (ι := ι) n,
        Real.exp (Fintype.card ι) * ‖lineLandauSymbol n p m μ ν‖ :=
        sum_le_sum fun m _ ↦ by rw [norm_mul]; gcongr; exact he m
    _ = Real.exp (Fintype.card ι) * (‖lineLandauSymbol n p 0 μ ν‖ +
        ∑ m ∈ nonzeroAliases (ι := ι) n, ‖lineLandauSymbol n p m μ ν‖) := by
        rw [← mul_sum]
        congr 1
        exact (add_sum_erase _ _ (zero_mem_blockOffsets hn)).symm
    _ ≤ Real.exp (Fintype.card ι) * (H0 + ∑ m ∈ nonzeroAliases (ι := ι) n,
        Ch * ∏ σ, max 1 |(m σ : ℝ)| ^ (-(1 + 2 / (Fintype.card ι + 1 : ℝ)))) := by
        gcongr with m hm'
        exact hm m hm'
    _ ≤ _ := by
        rw [← mul_sum]
        gcongr
        exact sum_prod_max_one_abs_rpow_le hβ _

variable (hD : ∀ m ∈ nonzeroAliases (ι := ι) n, fineLapSymbol n (aliasPoint p m) ≠ 0)
  (hN : ∀ τ, aliasN n p τ ≠ 0) (hG : aliasNG n p ≠ 0) (hPi : aliasPi n p ≠ 0)
include hD hN hPi

theorem differentiableAt_lineFormSymbol (μ ν : ι) :
    DifferentiableAt ℂ (fun q ↦ lineFormSymbol n q μ ν) p := by
  have hNd : ∀ τ, DifferentiableAt ℂ (fun q ↦ aliasN n q τ) p := differentiableAt_aliasN hD
  have hPd : DifferentiableAt ℂ (fun q ↦ aliasPi n q) p := differentiableAt_aliasPi hD
  have hU := (differentiable_boxMeanSymbol n (ι := ι)).differentiableAt (x := p)
  have hU' := (differentiable_boxMeanSymbol_neg n (ι := ι)).differentiableAt (x := p)
  have hL := (differentiable_fineLapSymbol n (ι := ι)).differentiableAt (x := p)
  have h2 : aliasN n p μ * aliasN n p ν * aliasPi n p ≠ 0 :=
    mul_ne_zero (mul_ne_zero (hN μ) (hN ν)) hPi
  have h1 := hN μ
  unfold lineFormSymbol
  by_cases hμν : μ = ν
  · simp only [hμν, ↓reduceIte]
    subst hμν
    fun_prop (disch := assumption)
  · simp only [hμν, ↓reduceIte]
    fun_prop (disch := assumption)

include hG in
theorem differentiableAt_lineGaugeSymbol (ν : ι) :
    DifferentiableAt ℂ (fun q ↦ lineGaugeSymbol n q ν) p := by
  have hNd : ∀ τ, DifferentiableAt ℂ (fun q ↦ aliasN n q τ) p := differentiableAt_aliasN hD
  have hPd : DifferentiableAt ℂ (fun q ↦ aliasPi n q) p := differentiableAt_aliasPi hD
  have hGd : DifferentiableAt ℂ (fun q ↦ aliasNG n q) p := differentiableAt_aliasNG hD
  have hU := (differentiable_boxMeanSymbol n (ι := ι)).differentiableAt (x := p)
  have hU' := (differentiable_boxMeanSymbol_neg n (ι := ι)).differentiableAt (x := p)
  have hL := (differentiable_fineLapSymbol n (ι := ι)).differentiableAt (x := p)
  have h2 : aliasN n p ν * aliasNG n p * aliasPi n p ≠ 0 :=
    mul_ne_zero (mul_ne_zero (hN ν) hG) hPi
  unfold lineGaugeSymbol
  fun_prop (disch := assumption)

include hG in
theorem differentiableAt_lineLandauSymbol {m : ι → ℤ}
    (hDm : m ≠ 0 → fineLapSymbol n (aliasPoint p m) ≠ 0) (μ ν : ι) :
    DifferentiableAt ℂ (fun q ↦ lineLandauSymbol n q m μ ν) p := by
  by_cases hm : m = 0
  · have hNd : ∀ τ, DifferentiableAt ℂ (fun q ↦ aliasN n q τ) p := differentiableAt_aliasN hD
    have hPd : DifferentiableAt ℂ (fun q ↦ aliasPi n q) p := differentiableAt_aliasPi hD
    have hGd : DifferentiableAt ℂ (fun q ↦ aliasNG n q) p := differentiableAt_aliasNG hD
    have hXd : ∀ τ, DifferentiableAt ℂ (fun q ↦ aliasX n q τ) p := differentiableAt_aliasX hD
    have hYd : DifferentiableAt ℂ (fun q ↦ aliasY n q) p := differentiableAt_aliasY hD
    have hU := (differentiable_boxMeanSymbol n (ι := ι)).differentiableAt (x := p)
    have hU' := (differentiable_boxMeanSymbol_neg n (ι := ι)).differentiableAt (x := p)
    have hL := (differentiable_fineLapSymbol n (ι := ι)).differentiableAt (x := p)
    have h2 : aliasN n p μ * aliasN n p ν * aliasNG n p * aliasPi n p ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero (hN μ) (hN ν)) hG) hPi
    have h1 := hN μ
    simp only [lineLandauSymbol, hm, ↓reduceIte]
    by_cases hμν : μ = ν
    · simp only [hμν, ↓reduceIte]
      subst hμν
      fun_prop (disch := assumption)
    · simp only [hμν, ↓reduceIte]
      fun_prop (disch := assumption)
  · have hΛ := differentiableAt_lineFormSymbol hD hN hPi μ ν
    have hω := differentiableAt_lineGaugeSymbol hD hN hG hPi ν
    have hU := (differentiable_boxMeanSymbol_neg_aliasPoint n m).differentiableAt (x := p)
    have hL := (differentiable_fineLapSymbol_aliasPoint n m).differentiableAt (x := p)
    have h1 := hDm hm
    have h2 := pow_ne_zero 2 (hDm hm)
    simp only [lineLandauSymbol, hm, ↓reduceIte]
    fun_prop (disch := assumption)

include hG in
/-- **The kernel symbol is holomorphic** (in all coordinates) at every point where the nonzero
aliases have `D(q_m) ≠ 0` and `N_μ, N_G, Π ≠ 0`. -/
theorem differentiableAt_lineLandauKernelSymbol (r : ι → ℝ) (μ ν : ι) :
    DifferentiableAt ℂ (fun q ↦ lineLandauKernelSymbol n q r μ ν) p := by
  unfold lineLandauKernelSymbol
  refine DifferentiableAt.fun_sum fun m hm ↦ ?_
  have hh := differentiableAt_lineLandauSymbol hD hN hG hPi
    (fun hm0 ↦ hD m (mem_erase.2 ⟨hm0, hm⟩)) μ ν
  fun_prop

end KernelBounds

/-! ### Periodicity across the seam -/

section Periodicity

variable {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [Fintype ι] in
/-- **Shifting the alias box by one step in a direction** permutes it modulo `n`. -/
theorem sum_blockOffsets_update_add_one {M : Type*} [AddCommMonoid M] [Fintype ι]
    (f : (ι → ℤ) → M) (σ : ι) (hf : ∀ m, f (update m σ (m σ + n)) = f m) :
    ∑ m ∈ blockOffsets (ι := ι) n, f (update m σ (m σ + 1)) =
      ∑ m ∈ blockOffsets (ι := ι) n, f m := by
  set h : ℤ := ((n / 2 : ℕ) : ℤ) with hh
  set t : ℤ := (n : ℤ) - h - 1 with ht
  set g : ℤ → ℤ := fun k ↦ if k = t then -h else k + 1 with hg
  set g' : ℤ → ℤ := fun k ↦ if k = -h then t else k - 1 with hg'
  have hmem : ∀ m : ι → ℤ, m ∈ blockOffsets (ι := ι) n ↔ ∀ τ, -h ≤ m τ ∧ m τ ≤ t := by
    intro m
    rw [mem_blockOffsets]
    exact forall_congr' fun τ ↦ ⟨fun ⟨h1, h2⟩ ↦ ⟨by omega, by omega⟩,
      fun ⟨h1, h2⟩ ↦ ⟨by omega, by omega⟩⟩
  have hupd : ∀ (m : ι → ℤ) (v : ℤ), -h ≤ v → v ≤ t →
      m ∈ blockOffsets (ι := ι) n → update m σ v ∈ blockOffsets (ι := ι) n := by
    intro m v hv1 hv2 hm
    rw [hmem] at hm ⊢
    intro τ
    by_cases hτ : τ = σ
    · subst hτ; rw [update_self]; exact ⟨hv1, hv2⟩
    · rw [update_of_ne hτ]; exact hm τ
  refine Finset.sum_nbij' (fun m ↦ update m σ (g (m σ))) (fun m ↦ update m σ (g' (m σ)))
    ?_ ?_ ?_ ?_ ?_
  · intro m hm
    have hb := (hmem m).1 hm σ
    refine hupd m _ ?_ ?_ hm <;> simp only [hg] <;> split_ifs <;> omega
  · intro m hm
    have hb := (hmem m).1 hm σ
    refine hupd m _ ?_ ?_ hm <;> simp only [hg'] <;> split_ifs <;> omega
  · intro m hm
    have hb := (hmem m).1 hm σ
    have : g' (g (m σ)) = m σ := by simp only [hg, hg']; split_ifs <;> omega
    simp only [update_self, update_idem, this, update_eq_self]
  · intro m hm
    have hb := (hmem m).1 hm σ
    have : g (g' (m σ)) = m σ := by simp only [hg, hg']; split_ifs <;> omega
    simp only [update_self, update_idem, this, update_eq_self]
  · intro m hm
    simp only [hg]
    split_ifs with h1
    · rw [← hf (update m σ (-h)), update_idem, update_self]
      congr 2
      omega
    · rfl

omit [Fintype ι] in
theorem aliasPoint_update_add_two_pi (p : ι → ℂ) (m : ι → ℤ) (σ : ι) :
    aliasPoint (update p σ (p σ + 2 * π)) m = aliasPoint p (update m σ (m σ + 1)) := by
  funext τ
  by_cases hτ : τ = σ
  · subst hτ
    simp only [aliasPoint, update_self]
    push_cast
    ring
  · simp only [aliasPoint, update_of_ne hτ]

omit [Fintype ι] in
theorem aliasPoint_update_add (p : ι → ℂ) (m : ι → ℤ) (σ : ι) (k : ℤ) :
    aliasPoint p (update m σ (m σ + k)) =
      update (aliasPoint p m) σ (aliasPoint p m σ + 2 * π * k) := by
  funext τ
  by_cases hτ : τ = σ
  · subst hτ
    simp only [aliasPoint, update_self]
    push_cast
    ring
  · simp only [aliasPoint, update_of_ne hτ]

omit [Fintype ι] in
theorem comp_update_add_two_pi_mul {φ : ℂ → ℂ} (hφ : ∀ s, φ (s + 2 * π * n) = φ s)
    (q : ι → ℂ) (σ τ : ι) : φ (update q σ (q σ + 2 * π * n) τ) = φ (q τ) := by
  by_cases h : τ = σ
  · subst h; rw [update_self, hφ]
  · rw [update_of_ne h]

omit [DecidableEq ι] in
theorem boxMeanSymbol_update_add (hn : n ≠ 0) [DecidableEq ι] (q : ι → ℂ) (σ : ι) :
    boxMeanSymbol n (update q σ (q σ + 2 * π * n)) = boxMeanSymbol n q :=
  prod_congr rfl fun τ _ ↦ comp_update_add_two_pi_mul
    (fun s ↦ by simpa using lineMeanSymbol_add_two_pi_mul hn s 1) q σ τ

omit [DecidableEq ι] in
theorem boxMeanSymbol_neg_update_add (hn : n ≠ 0) [DecidableEq ι] (q : ι → ℂ) (σ : ι) :
    boxMeanSymbol n (-update q σ (q σ + 2 * π * n)) = boxMeanSymbol n (-q) :=
  prod_congr rfl fun τ _ ↦ comp_update_add_two_pi_mul (φ := fun s ↦ lineMeanSymbol n (-s))
    (fun s ↦ by
      rw [show -(s + 2 * π * n) = -s + 2 * π * n * ((-1 : ℤ) : ℂ) by push_cast; ring]
      exact lineMeanSymbol_add_two_pi_mul hn (-s) (-1)) q σ τ

omit [DecidableEq ι] in
theorem fineLapSymbol_update_add (hn : n ≠ 0) [DecidableEq ι] (q : ι → ℂ) (σ : ι) :
    fineLapSymbol n (update q σ (q σ + 2 * π * n)) = fineLapSymbol n q :=
  sum_congr rfl fun τ _ ↦ comp_update_add_two_pi_mul (φ := fun s ↦ fineSineSymbol n s ^ 2)
    (fun s ↦ by simpa using fineSineSymbol_sq_add_two_pi_mul hn s 1) q σ τ

omit [DecidableEq ι] in
/-- `e^{i q · r}` is invariant under `q_σ ↦ q_σ + 2π n` when `n r_σ ∈ ℤ`. -/
theorem cexp_sum_update_add [DecidableEq ι] {r : ι → ℝ} {σ : ι}
    (hr : ∃ k : ℤ, (n : ℝ) * r σ = k) (q : ι → ℂ) :
    cexp (I * ∑ τ, update q σ (q σ + 2 * π * n) τ * r τ) = cexp (I * ∑ τ, q τ * r τ) := by
  obtain ⟨k, hk⟩ := hr
  have hterm : ∀ τ, update q σ (q σ + 2 * π * n) τ * (r τ : ℂ) =
      q τ * r τ + if τ = σ then 2 * (π : ℂ) * n * (r τ : ℂ) else 0 := by
    intro τ
    by_cases hτ : τ = σ
    · subst hτ; simp only [update_self, eq_self, ↓reduceIte]; ring
    · simp only [update_of_ne hτ, hτ, ↓reduceIte, add_zero]
  have hsum : ∑ τ, update q σ (q σ + 2 * π * n) τ * (r τ : ℂ) =
      ∑ τ, q τ * r τ + 2 * π * n * r σ := by
    rw [sum_congr rfl fun τ _ ↦ hterm τ, sum_add_distrib, sum_ite_eq']
    simp only [mem_univ, ↓reduceIte]
  have hk' : (n : ℂ) * (r σ : ℂ) = (k : ℂ) := by exact_mod_cast hk
  have e : I * (2 * π * n * r σ) = (k : ℂ) * (2 * π * I) := by
    rw [← hk']; ring
  rw [hsum, mul_add, Complex.exp_add, e, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- An alias sum of a `2π n`-periodic function of the alias point is `2π`-periodic in each
coordinate of the base point. -/
theorem sum_aliasPoint_update_add_two_pi {M : Type*} [AddCommMonoid M]
    {f : (ι → ℂ) → M} {σ : ι} (hf : ∀ q, f (update q σ (q σ + 2 * π * n)) = f q) (p : ι → ℂ) :
    ∑ m ∈ blockOffsets (ι := ι) n, f (aliasPoint (update p σ (p σ + 2 * π)) m) =
      ∑ m ∈ blockOffsets (ι := ι) n, f (aliasPoint p m) := by
  simp only [aliasPoint_update_add_two_pi]
  refine sum_blockOffsets_update_add_one (fun m ↦ f (aliasPoint p m)) σ fun m ↦ ?_
  rw [aliasPoint_update_add]
  push_cast
  exact hf _

/-- **The all-alias form of `N_μ`**:
`N_μ / D_0 = ∑_m U(q_m) U(-q_m) u(q_{m,μ}) u(-q_{m,μ}) / D(q_m)`. -/
theorem aliasN_div_fineLapSymbol (hn : n ≠ 0) {p : ι → ℂ} (hD : fineLapSymbol n p ≠ 0)
    (μ : ι) :
    aliasN n p μ / fineLapSymbol n p = ∑ m ∈ blockOffsets (ι := ι) n,
      boxMeanSymbol n (aliasPoint p m) * boxMeanSymbol n (-aliasPoint p m) *
        (lineMeanSymbol n (aliasPoint p m μ) * lineMeanSymbol n (-aliasPoint p m μ)) /
          fineLapSymbol n (aliasPoint p m) := by
  rw [aliasN, add_div, mul_div_cancel_left₀ _ hD, aliasX,
    ← add_sum_erase _ _ (zero_mem_blockOffsets hn)]
  simp only [aliasPoint_zero, nonzeroAliases]

/-- **The all-alias form of `N_G`**: `N_G / D_0² = ∑_m U(q_m) U(-q_m) / D(q_m)²`. -/
theorem aliasNG_div_fineLapSymbol_sq (hn : n ≠ 0) {p : ι → ℂ} (hD : fineLapSymbol n p ≠ 0) :
    aliasNG n p / fineLapSymbol n p ^ 2 = ∑ m ∈ blockOffsets (ι := ι) n,
      boxMeanSymbol n (aliasPoint p m) * boxMeanSymbol n (-aliasPoint p m) /
        fineLapSymbol n (aliasPoint p m) ^ 2 := by
  rw [aliasNG, add_div, mul_div_cancel_left₀ _ (pow_ne_zero 2 hD), aliasY,
    ← add_sum_erase _ _ (zero_mem_blockOffsets hn)]
  simp only [aliasPoint_zero, nonzeroAliases]

theorem aliasN_div_fineLapSymbol_update (hn : n ≠ 0) {p : ι → ℂ} {σ : ι}
    (hD : fineLapSymbol n p ≠ 0) (hD' : fineLapSymbol n (update p σ (p σ + 2 * π)) ≠ 0)
    (μ : ι) :
    aliasN n (update p σ (p σ + 2 * π)) μ / fineLapSymbol n (update p σ (p σ + 2 * π)) =
      aliasN n p μ / fineLapSymbol n p := by
  rw [aliasN_div_fineLapSymbol hn hD, aliasN_div_fineLapSymbol hn hD']
  refine sum_aliasPoint_update_add_two_pi (f := fun q ↦ boxMeanSymbol n q * boxMeanSymbol n (-q) *
    (lineMeanSymbol n (q μ) * lineMeanSymbol n (-q μ)) / fineLapSymbol n q) (fun q ↦ ?_) p
  rw [boxMeanSymbol_update_add hn, boxMeanSymbol_neg_update_add hn, fineLapSymbol_update_add hn,
    comp_update_add_two_pi_mul (φ := lineMeanSymbol n)
      (fun s ↦ by simpa using lineMeanSymbol_add_two_pi_mul hn s 1),
    comp_update_add_two_pi_mul (φ := fun s ↦ lineMeanSymbol n (-s)) (fun s ↦ by
      rw [show -(s + 2 * π * n) = -s + 2 * π * n * ((-1 : ℤ) : ℂ) by push_cast; ring]
      exact lineMeanSymbol_add_two_pi_mul hn (-s) (-1))]

theorem aliasNG_div_fineLapSymbol_sq_update (hn : n ≠ 0) {p : ι → ℂ} {σ : ι}
    (hD : fineLapSymbol n p ≠ 0) (hD' : fineLapSymbol n (update p σ (p σ + 2 * π)) ≠ 0) :
    aliasNG n (update p σ (p σ + 2 * π)) / fineLapSymbol n (update p σ (p σ + 2 * π)) ^ 2 =
      aliasNG n p / fineLapSymbol n p ^ 2 := by
  rw [aliasNG_div_fineLapSymbol_sq hn hD, aliasNG_div_fineLapSymbol_sq hn hD']
  refine sum_aliasPoint_update_add_two_pi
    (f := fun q ↦ boxMeanSymbol n q * boxMeanSymbol n (-q) / fineLapSymbol n q ^ 2)
    (fun q ↦ ?_) p
  rw [boxMeanSymbol_update_add hn, boxMeanSymbol_neg_update_add hn, fineLapSymbol_update_add hn]

/-- `U_0 U_0^* ≠ 0` where `D_0 Π ≠ 0`, by the `Π` identity. -/
theorem boxMeanSymbol_mul_neg_ne_zero {p : ι → ℂ} (hD : fineLapSymbol n p ≠ 0)
    (hPi : aliasPi n p ≠ 0) : boxMeanSymbol n p * boxMeanSymbol n (-p) ≠ 0 := by
  intro hU
  apply mul_ne_zero hD hPi
  rw [← boxMeanSymbol_mul_neg_mul_sum_eq, hU, zero_mul]

/-- `∑_τ ρ_τ ρ*_τ ∏_{τ' ≠ τ} E_τ' = D_0 Π / (U_0 U_0^* D_0^{d-1})` with `E = N / D_0`. -/
theorem sum_coarseDiffSymbol_mul_prod_div (hn : n ≠ 0) {p : ι → ℂ}
    (hD : fineLapSymbol n p ≠ 0) (hPi : aliasPi n p ≠ 0) {k : ℕ}
    (hk : Fintype.card ι = k + 1) :
    ∑ τ, coarseDiffSymbol (p τ) * coarseDiffSymbol (-p τ) *
        ∏ τ' ∈ univ.erase τ, aliasN n p τ' / fineLapSymbol n p =
      fineLapSymbol n p * aliasPi n p /
        (boxMeanSymbol n p * boxMeanSymbol n (-p) * fineLapSymbol n p ^ k) := by
  have : NeZero n := ⟨hn⟩
  have hU := boxMeanSymbol_mul_neg_ne_zero hD hPi
  have hU1 := left_ne_zero_of_mul hU
  have hU2 := right_ne_zero_of_mul hU
  have e1 : ∀ τ, coarseDiffSymbol (p τ) * coarseDiffSymbol (-p τ) *
      ∏ τ' ∈ univ.erase τ, aliasN n p τ' / fineLapSymbol n p =
      lineMeanSymbol n (p τ) * lineMeanSymbol n (-p τ) * fineSineSymbol n (p τ) ^ 2 *
        (∏ τ' ∈ univ.erase τ, aliasN n p τ') / fineLapSymbol n p ^ k := by
    intro τ
    rw [prod_div_distrib, prod_const, card_erase_of_mem (mem_univ τ), card_univ, hk,
      Nat.add_sub_cancel, coarseDiffSymbol_mul_neg (n := n), mul_div_assoc]
  rw [sum_congr rfl fun τ _ ↦ e1 τ, ← sum_div, ← boxMeanSymbol_mul_neg_mul_sum_eq]
  field_simp

/-- **The coarse form symbol in the all-alias form** `Λ = δ / E_μ - ρ_μ ρ*_ν ∏E / (E_μ E_ν r)`,
`E = N / D_0`, `r = ∑_τ ρ_τ ρ*_τ ∏_{τ' ≠ τ} E_τ'`. -/
theorem lineFormSymbol_eq_div (hn : n ≠ 0) {p : ι → ℂ} (hD : fineLapSymbol n p ≠ 0)
    (hN : ∀ τ, aliasN n p τ ≠ 0) (hPi : aliasPi n p ≠ 0) (μ ν : ι) :
    lineFormSymbol n p μ ν =
      (if μ = ν then (aliasN n p μ / fineLapSymbol n p)⁻¹ else 0) -
        coarseDiffSymbol (p μ) * coarseDiffSymbol (-p ν) *
          (∏ τ, aliasN n p τ / fineLapSymbol n p) /
          (aliasN n p μ / fineLapSymbol n p * (aliasN n p ν / fineLapSymbol n p) *
            ∑ τ, coarseDiffSymbol (p τ) * coarseDiffSymbol (-p τ) *
              ∏ τ' ∈ univ.erase τ, aliasN n p τ' / fineLapSymbol n p) := by
  obtain ⟨k, hk⟩ : ∃ k, Fintype.card ι = k + 1 :=
    ⟨Fintype.card ι - 1, by have := Fintype.card_pos_iff.2 ⟨μ⟩; omega⟩
  have hU := boxMeanSymbol_mul_neg_ne_zero hD hPi
  have hU1 := left_ne_zero_of_mul hU
  have hU2 := right_ne_zero_of_mul hU
  have hNμ := hN μ
  have hNν := hN ν
  rw [sum_coarseDiffSymbol_mul_prod_div hn hD hPi hk, prod_div_distrib, prod_const, card_univ, hk,
    lineFormSymbol]
  split_ifs with h
  · subst h; field_simp; ring
  · field_simp; ring

/-- **The gauge multiplier in the all-alias form** `ω_ν = ρ*_ν ∏E / (E_ν G r)`,
`G = N_G / D_0²`. -/
theorem lineGaugeSymbol_eq_div (hn : n ≠ 0) {p : ι → ℂ} (hD : fineLapSymbol n p ≠ 0)
    (hN : ∀ τ, aliasN n p τ ≠ 0) (hG : aliasNG n p ≠ 0) (hPi : aliasPi n p ≠ 0) (ν : ι) :
    lineGaugeSymbol n p ν =
      coarseDiffSymbol (-p ν) * (∏ τ, aliasN n p τ / fineLapSymbol n p) /
        (aliasN n p ν / fineLapSymbol n p * (aliasNG n p / fineLapSymbol n p ^ 2) *
          ∑ τ, coarseDiffSymbol (p τ) * coarseDiffSymbol (-p τ) *
            ∏ τ' ∈ univ.erase τ, aliasN n p τ' / fineLapSymbol n p) := by
  obtain ⟨k, hk⟩ : ∃ k, Fintype.card ι = k + 1 :=
    ⟨Fintype.card ι - 1, by have := Fintype.card_pos_iff.2 ⟨ν⟩; omega⟩
  have hU := boxMeanSymbol_mul_neg_ne_zero hD hPi
  have hU1 := left_ne_zero_of_mul hU
  have hU2 := right_ne_zero_of_mul hU
  have hNν := hN ν
  rw [sum_coarseDiffSymbol_mul_prod_div hn hD hPi hk, prod_div_distrib, prod_const, card_univ, hk,
    lineGaugeSymbol]
  field_simp
  ring

omit [Fintype ι] [DecidableEq ι] in
theorem coarseDiffSymbol_update_add_two_pi [DecidableEq ι] (p : ι → ℂ) (σ τ : ι) :
    coarseDiffSymbol (update p σ (p σ + 2 * π) τ) = coarseDiffSymbol (p τ) ∧
      coarseDiffSymbol (-update p σ (p σ + 2 * π) τ) = coarseDiffSymbol (-p τ) := by
  by_cases h : τ = σ
  · subst h
    rw [update_self]
    refine ⟨by simpa using coarseDiffSymbol_add_two_pi_mul (p τ) 1, ?_⟩
    rw [neg_add]
    simpa using coarseDiffSymbol_add_two_pi_mul (-p τ) (-1)
  · rw [update_of_ne h]
    exact ⟨rfl, rfl⟩

/-- **`Λ` is `2π`-periodic across the seam** where `D_0, N_μ, Π` do not vanish at both ends. -/
theorem lineFormSymbol_update_add_two_pi (hn : n ≠ 0) {p : ι → ℂ} {σ : ι}
    (hD : fineLapSymbol n p ≠ 0) (hN : ∀ τ, aliasN n p τ ≠ 0) (hPi : aliasPi n p ≠ 0)
    (hD' : fineLapSymbol n (update p σ (p σ + 2 * π)) ≠ 0)
    (hN' : ∀ τ, aliasN n (update p σ (p σ + 2 * π)) τ ≠ 0)
    (hPi' : aliasPi n (update p σ (p σ + 2 * π)) ≠ 0) (μ ν : ι) :
    lineFormSymbol n (update p σ (p σ + 2 * π)) μ ν = lineFormSymbol n p μ ν := by
  have hρ := fun τ ↦ (coarseDiffSymbol_update_add_two_pi p σ τ).1
  have hρ' := fun τ ↦ (coarseDiffSymbol_update_add_two_pi p σ τ).2
  rw [lineFormSymbol_eq_div hn hD' hN' hPi', lineFormSymbol_eq_div hn hD hN hPi]
  simp only [aliasN_div_fineLapSymbol_update hn hD hD', hρ, hρ']

/-- **`ω` is `2π`-periodic across the seam** where `D_0, N_μ, N_G, Π` do not vanish at both
ends. -/
theorem lineGaugeSymbol_update_add_two_pi (hn : n ≠ 0) {p : ι → ℂ} {σ : ι}
    (hD : fineLapSymbol n p ≠ 0) (hN : ∀ τ, aliasN n p τ ≠ 0) (hG : aliasNG n p ≠ 0)
    (hPi : aliasPi n p ≠ 0) (hD' : fineLapSymbol n (update p σ (p σ + 2 * π)) ≠ 0)
    (hN' : ∀ τ, aliasN n (update p σ (p σ + 2 * π)) τ ≠ 0)
    (hG' : aliasNG n (update p σ (p σ + 2 * π)) ≠ 0)
    (hPi' : aliasPi n (update p σ (p σ + 2 * π)) ≠ 0) (ν : ι) :
    lineGaugeSymbol n (update p σ (p σ + 2 * π)) ν = lineGaugeSymbol n p ν := by
  have hρ := fun τ ↦ (coarseDiffSymbol_update_add_two_pi p σ τ).1
  have hρ' := fun τ ↦ (coarseDiffSymbol_update_add_two_pi p σ τ).2
  rw [lineGaugeSymbol_eq_div hn hD' hN' hG' hPi', lineGaugeSymbol_eq_div hn hD hN hG hPi]
  simp only [aliasN_div_fineLapSymbol_update hn hD hD',
    aliasNG_div_fineLapSymbol_sq_update hn hD hD', hρ, hρ']

/-- **The kernel symbol is `2π`-periodic across the seam** (MBM1's all-alias argument): where
`D_0, N_μ, N_G, Π` do not vanish at `p` and at `p + 2π e_σ`, and `n r_τ ∈ ℤ`,
`K(p + 2π e_σ; r) = K(p; r)`. Shifting `p_σ` by `2π` permutes the alias box modulo `n` and
every summand of the all-alias form of `h` is `2π n`-periodic in the alias point. -/
theorem lineLandauKernelSymbol_update_add_two_pi (hn : n ≠ 0) {r : ι → ℝ}
    (hr : ∀ τ, ∃ k : ℤ, (n : ℝ) * r τ = k) {p : ι → ℂ} {σ : ι}
    (hD : fineLapSymbol n p ≠ 0) (hN : ∀ τ, aliasN n p τ ≠ 0) (hG : aliasNG n p ≠ 0)
    (hPi : aliasPi n p ≠ 0) (hD' : fineLapSymbol n (update p σ (p σ + 2 * π)) ≠ 0)
    (hN' : ∀ τ, aliasN n (update p σ (p σ + 2 * π)) τ ≠ 0)
    (hG' : aliasNG n (update p σ (p σ + 2 * π)) ≠ 0)
    (hPi' : aliasPi n (update p σ (p σ + 2 * π)) ≠ 0) (μ ν : ι) :
    lineLandauKernelSymbol n (update p σ (p σ + 2 * π)) r μ ν =
      lineLandauKernelSymbol n p r μ ν := by
  have hn0 : n ≠ 0 := hn
  have : NeZero n := ⟨hn0⟩
  set Φ : ℂ → ℂ → (ι → ℂ) → ℂ := fun Λ ω q ↦ cexp (I * ∑ τ, q τ * r τ) *
    (boxMeanSymbol n (-q) * pathMeanSymbol n (-q μ) * Λ / fineLapSymbol n q +
      fineDiffSymbol n (q μ) * boxMeanSymbol n (-q) * ω / fineLapSymbol n q ^ 2) with hΦ
  have hK : ∀ q : ι → ℂ, fineLapSymbol n q ≠ 0 → (∀ τ, aliasN n q τ ≠ 0) → aliasNG n q ≠ 0 →
      aliasPi n q ≠ 0 → lineLandauKernelSymbol n q r μ ν = ∑ m ∈ blockOffsets (ι := ι) n,
        Φ (lineFormSymbol n q μ ν) (lineGaugeSymbol n q ν) (aliasPoint q m) :=
    fun q h1 h2 h3 h4 ↦ sum_congr rfl fun m _ ↦ by
      rw [lineLandauSymbol_eq q h1 h2 h3 h4 m μ ν]
  have hper : ∀ Λ ω q, Φ Λ ω (update q σ (q σ + 2 * π * n)) = Φ Λ ω q := by
    intro Λ ω q
    simp only [hΦ]
    rw [cexp_sum_update_add (hr σ), boxMeanSymbol_neg_update_add hn0, fineLapSymbol_update_add hn0,
      comp_update_add_two_pi_mul (φ := fun s ↦ pathMeanSymbol n (-s)) (fun s ↦ by
        rw [neg_add]; simpa using pathMeanSymbol_add_two_pi_mul hn0 (-s) (-1)),
      comp_update_add_two_pi_mul (φ := fineDiffSymbol n) (fun s ↦ by
        simpa using fineDiffSymbol_add_two_pi_mul hn0 s 1)]
  rw [hK _ hD' hN' hG' hPi', hK p hD hN hG hPi,
    lineFormSymbol_update_add_two_pi hn hD hN hPi hD' hN' hPi',
    lineGaugeSymbol_update_add_two_pi hn hD hN hG hPi hD' hN' hG' hPi']
  exact sum_aliasPoint_update_add_two_pi (hper _ _) p

end Periodicity

/-! ### The derivative kernel symbol -/

section DiffKernel

variable {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]

variable (n) in
/-- **The derivative kernel symbol** `K^α_{μν}(p; r) = ∑_m e^{i q_m · r} d(q_{m,α}) h_{μν}(p, m)`:
the kernel symbol with the extra fine-difference factor `d(q_{m,α})` in the direction `α`. -/
noncomputable def lineLandauDiffKernelSymbol (p : ι → ℂ) (r : ι → ℝ) (α μ ν : ι) : ℂ :=
  ∑ m ∈ blockOffsets (ι := ι) n, cexp (I * ∑ σ, aliasPoint p m σ * r σ) *
    (fineDiffSymbol n (aliasPoint p m α) * lineLandauSymbol n p m μ ν)

omit [DecidableEq ι] in
/-- `⟨m_α⟩ (∏_σ ⟨m_σ⟩⁻¹) / |m|² ≤ ∏_σ ⟨m_σ⟩^{-β'}`, `β' = 1 + 2/(d+1)/4`, for `m ≠ 0`:
`|m|² ≥ ⟨m_α⟩^{3/2} ∏_σ ⟨m_σ⟩^{2/(d+1)/4}`. -/
theorem mul_prod_inv_div_sum_sq_le_rpow {m : ι → ℤ} (hm : m ≠ 0) (α : ι) :
    max 1 |(m α : ℝ)| * (∏ σ, (max 1 |(m σ : ℝ)|)⁻¹) / ∑ σ, (m σ : ℝ) ^ 2 ≤
      ∏ σ, max 1 |(m σ : ℝ)| ^ (-(1 + 2 / (Fintype.card ι + 1 : ℝ) / 4)) := by
  set S : ℝ := ∑ σ, (m σ : ℝ) ^ 2 with hS_def
  set e : ℝ := 2 / (Fintype.card ι + 1 : ℝ) with he_def
  set w : ℝ := max 1 |(m α : ℝ)| with hw_def
  have hS1 : 1 ≤ S := one_le_sum_sq hm
  have hS0 : 0 < S := by linarith
  have hw1 : 1 ≤ w := le_max_left _ _
  have hwpos : ∀ σ, 0 < max 1 |(m σ : ℝ)| := fun σ ↦ zero_lt_one.trans_le (le_max_left _ _)
  have hwS : w ^ 2 ≤ S := by
    have h1 := max_one_abs_le_sqrt hm α
    have h2 := pow_le_pow_left₀ (by linarith) h1 2
    rwa [Real.sq_sqrt hS0.le] at h2
  have hPS : ∏ σ, max 1 |(m σ : ℝ)| ^ e ≤ S := prod_max_one_abs_rpow_le hm
  have h34 : w ^ ((3 : ℝ) / 2) ≤ S ^ ((3 : ℝ) / 4) := by
    calc w ^ ((3 : ℝ) / 2) = (w ^ 2) ^ ((3 : ℝ) / 4) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]; norm_num
      _ ≤ S ^ ((3 : ℝ) / 4) := Real.rpow_le_rpow (by positivity) hwS (by norm_num)
  have hprod0 : 0 ≤ ∏ σ, max 1 |(m σ : ℝ)| ^ e :=
    prod_nonneg fun σ _ ↦ Real.rpow_nonneg (hwpos σ).le _
  have h14 : ∏ σ, max 1 |(m σ : ℝ)| ^ (e / 4) ≤ S ^ ((1 : ℝ) / 4) := by
    calc ∏ σ, max 1 |(m σ : ℝ)| ^ (e / 4) = (∏ σ, max 1 |(m σ : ℝ)| ^ e) ^ ((1 : ℝ) / 4) := by
          rw [← Real.finsetProd_rpow _ _ (fun σ _ ↦ Real.rpow_nonneg (hwpos σ).le _)]
          exact prod_congr rfl fun σ _ ↦ by rw [← Real.rpow_mul (hwpos σ).le]; ring_nf
      _ ≤ S ^ ((1 : ℝ) / 4) := Real.rpow_le_rpow hprod0 hPS (by norm_num)
  have hlow : w ^ ((3 : ℝ) / 2) * ∏ σ, max 1 |(m σ : ℝ)| ^ (e / 4) ≤ S := by
    calc w ^ ((3 : ℝ) / 2) * ∏ σ, max 1 |(m σ : ℝ)| ^ (e / 4)
        ≤ S ^ ((3 : ℝ) / 4) * S ^ ((1 : ℝ) / 4) :=
          mul_le_mul h34 h14 (prod_nonneg fun σ _ ↦ Real.rpow_nonneg (hwpos σ).le _)
            (Real.rpow_nonneg hS0.le _)
      _ = S := by rw [← Real.rpow_add hS0]; norm_num
  have hQ : 0 < ∏ σ, max 1 |(m σ : ℝ)| ^ (e / 4) :=
    prod_pos fun σ _ ↦ Real.rpow_pos_of_pos (hwpos σ) _
  have hP0 : 0 ≤ ∏ σ, (max 1 |(m σ : ℝ)|)⁻¹ :=
    prod_nonneg fun σ _ ↦ inv_nonneg.2 (hwpos σ).le
  have hw32 : w ≤ w ^ ((3 : ℝ) / 2) := by
    calc w = w ^ (1 : ℝ) := (Real.rpow_one w).symm
      _ ≤ w ^ ((3 : ℝ) / 2) := Real.rpow_le_rpow_of_exponent_le hw1 (by norm_num)
  have hw32pos : 0 < w ^ ((3 : ℝ) / 2) := Real.rpow_pos_of_pos (by linarith) _
  calc w * (∏ σ, (max 1 |(m σ : ℝ)|)⁻¹) / S
      ≤ w * (∏ σ, (max 1 |(m σ : ℝ)|)⁻¹) /
          (w ^ ((3 : ℝ) / 2) * ∏ σ, max 1 |(m σ : ℝ)| ^ (e / 4)) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hlow
    _ = w / w ^ ((3 : ℝ) / 2) *
          ((∏ σ, (max 1 |(m σ : ℝ)|)⁻¹) / ∏ σ, max 1 |(m σ : ℝ)| ^ (e / 4)) := by
        field_simp
    _ ≤ 1 * ((∏ σ, (max 1 |(m σ : ℝ)|)⁻¹) / ∏ σ, max 1 |(m σ : ℝ)| ^ (e / 4)) := by
        gcongr
        rw [div_le_one hw32pos]
        exact hw32
    _ = ∏ σ, max 1 |(m σ : ℝ)| ^ (-(1 + e / 4)) := by
        rw [one_mul, ← prod_div_distrib]
        exact prod_congr rfl fun σ _ ↦ inv_div_rpow_eq (hwpos σ)

omit [DecidableEq ι] in
theorem prod_rpow_neg_le_prod_rpow_neg (m : ι → ℤ) {b b' : ℝ} (hbb : b' ≤ b) :
    ∏ σ, max 1 |(m σ : ℝ)| ^ (-b) ≤ ∏ σ, max 1 |(m σ : ℝ)| ^ (-b') :=
  Finset.prod_le_prod₀ (fun σ _ ↦ Real.rpow_nonneg (zero_le_one.trans (le_max_left _ _)) _)
    fun σ _ ↦ Real.rpow_le_rpow_of_exponent_le (le_max_left _ _) (by linarith)

/-- **The alias bound for the derivative summand** (`m ≠ 0`):
`|d(q_{m,α}) h(p, m)| ≤ (C_d C_u^d C_v L / c_D + C_d² C_u^d L / c_D²) ∏_σ ⟨m_σ⟩^{-β'}`. -/
theorem norm_fineDiffSymbol_mul_lineLandauSymbol_le {p : ι → ℂ} {m : ι → ℤ} (hm : m ≠ 0)
    {Cu Cv Cd cD L : ℝ} (hCu : 0 ≤ Cu) (hCv : 0 ≤ Cv) (hCd : 0 ≤ Cd) (hcD : 0 < cD) (hL : 0 ≤ L)
    (hu : ∀ σ, ‖lineMeanSymbol n (-aliasPoint p m σ)‖ ≤ Cu / max 1 |(m σ : ℝ)|)
    (hV : ∀ σ, ‖pathMeanSymbol n (-aliasPoint p m σ)‖ ≤ Cv / max 1 |(m σ : ℝ)|)
    (hdm : ∀ σ, ‖fineDiffSymbol n (aliasPoint p m σ)‖ ≤ Cd * max 1 |(m σ : ℝ)|)
    (hDm : cD * ∑ σ, (m σ : ℝ) ^ 2 ≤ (fineLapSymbol n (aliasPoint p m)).re) {α μ ν : ι}
    (hΛ : ‖lineFormSymbol n p μ ν‖ ≤ L) (hω : ‖lineGaugeSymbol n p ν‖ ≤ L) :
    ‖fineDiffSymbol n (aliasPoint p m α) * lineLandauSymbol n p m μ ν‖ ≤
      (Cd * Cu ^ Fintype.card ι * Cv * L / cD + Cd ^ 2 * Cu ^ Fintype.card ι * L / cD ^ 2) *
        ∏ σ, max 1 |(m σ : ℝ)| ^ (-(1 + 2 / (Fintype.card ι + 1 : ℝ) / 4)) := by
  set S : ℝ := ∑ σ, (m σ : ℝ) ^ 2 with hS_def
  set P : ℝ := ∏ σ, (max 1 |(m σ : ℝ)|)⁻¹ with hP_def
  set wμ : ℝ := max 1 |(m μ : ℝ)| with hwμ_def
  set wα : ℝ := max 1 |(m α : ℝ)| with hwα_def
  set W' : ℝ := ∏ σ, max 1 |(m σ : ℝ)| ^ (-(1 + 2 / (Fintype.card ι + 1 : ℝ) / 4))
  have hS1 : 1 ≤ S := one_le_sum_sq hm
  have hwμ1 : 1 ≤ wμ := le_max_left _ _
  have hwα1 : 1 ≤ wα := le_max_left _ _
  have hP0 : 0 ≤ P := prod_nonneg fun σ _ ↦ inv_nonneg.2 (zero_le_one.trans (le_max_left _ _))
  have hsq : ∀ σ, max 1 |(m σ : ℝ)| ^ 2 ≤ S := fun σ ↦ by
    have h1 := max_one_abs_le_sqrt hm σ
    have h2 := pow_le_pow_left₀ (zero_le_one.trans (le_max_left _ _)) h1 2
    rwa [Real.sq_sqrt (by linarith)] at h2
  have hαμ : wα * wμ ≤ S := by
    have h := mul_le_mul (hsq α) (hsq μ) (by positivity) (by linarith)
    rw [← mul_pow, ← sq] at h
    exact (pow_le_pow_iff_left₀ (by positivity) (by linarith) two_ne_zero).1 h
  have hU := norm_boxMeanSymbol_le (q := -aliasPoint p m) hu
  have hDn : cD * S ≤ ‖fineLapSymbol n (aliasPoint p m)‖ := hDm.trans (Complex.re_le_norm _)
  have hVμ : ‖pathMeanSymbol n (-aliasPoint p m μ)‖ ≤ Cv := (hV μ).trans (div_le_self hCv hwμ1)
  have hdμ := hdm μ
  have hdα := hdm α
  have hcS : 0 < cD * S := by positivity
  have k3 : wα * P / S ≤ W' := mul_prod_inv_div_sum_sq_le_rpow hm α
  have k1 : P / S ≤ W' := (prod_inv_div_sum_sq_le hm).trans
    (prod_rpow_neg_le_prod_rpow_neg m (by
      have : 0 ≤ 2 / ((Fintype.card ι : ℝ) + 1) := by positivity
      linarith))
  have hβ : (0 : ℝ) ≤ Cd * Cu ^ Fintype.card ι * Cv * L / cD := by positivity
  have hβ' : (0 : ℝ) ≤ Cd ^ 2 * Cu ^ Fintype.card ι * L / cD ^ 2 := by positivity
  simp only [lineLandauSymbol, hm, ↓reduceIte]
  rw [norm_mul]
  refine (mul_le_mul_of_nonneg_left (norm_add_le _ _) (norm_nonneg _)).trans ?_
  rw [norm_div, norm_mul, norm_mul, norm_div, norm_mul, norm_mul, norm_pow, mul_add]
  have t1 : ‖fineDiffSymbol n (aliasPoint p m α)‖ * (‖boxMeanSymbol n (-aliasPoint p m)‖ *
      ‖pathMeanSymbol n (-aliasPoint p m μ)‖ * ‖lineFormSymbol n p μ ν‖ /
        ‖fineLapSymbol n (aliasPoint p m)‖) ≤
      Cd * Cu ^ Fintype.card ι * Cv * L / cD * (wα * P / S) := by
    calc _ ≤ Cd * wα * (Cu ^ Fintype.card ι * P * Cv * L / (cD * S)) := by gcongr
      _ = _ := by field_simp
  have t2 : ‖fineDiffSymbol n (aliasPoint p m α)‖ * (‖fineDiffSymbol n (aliasPoint p m μ)‖ *
      ‖boxMeanSymbol n (-aliasPoint p m)‖ * ‖lineGaugeSymbol n p ν‖ /
        ‖fineLapSymbol n (aliasPoint p m)‖ ^ 2) ≤
      Cd ^ 2 * Cu ^ Fintype.card ι * L / cD ^ 2 * (P / S) := by
    calc _ ≤ Cd * wα * (Cd * wμ * (Cu ^ Fintype.card ι * P) * L / (cD * S) ^ 2) := by gcongr
      _ = Cd ^ 2 * Cu ^ Fintype.card ι * L / cD ^ 2 * (wα * wμ * P / S ^ 2) := by field_simp
      _ ≤ Cd ^ 2 * Cu ^ Fintype.card ι * L / cD ^ 2 * (S * P / S ^ 2) := by gcongr
      _ = Cd ^ 2 * Cu ^ Fintype.card ι * L / cD ^ 2 * (P / S) := by
          congr 1; field_simp
  calc _ ≤ Cd * Cu ^ Fintype.card ι * Cv * L / cD * (wα * P / S) +
        Cd ^ 2 * Cu ^ Fintype.card ι * L / cD ^ 2 * (P / S) := add_le_add t1 t2
    _ ≤ Cd * Cu ^ Fintype.card ι * Cv * L / cD * W' +
          Cd ^ 2 * Cu ^ Fintype.card ι * L / cD ^ 2 * W' := by
        gcongr
    _ = _ := by ring

/-- A sum over the alias box against `e^{i q_m · r}` is bounded by `e^d (H_0 + C (∑_k ⟨k⟩^{-b})^d)`
when the zero alias is bounded by `H_0` and the nonzero aliases by `C ∏_σ ⟨m_σ⟩^{-b}`. -/
theorem norm_sum_blockOffsets_cexp_mul_le (hn : n ≠ 0) {r : ι → ℝ} (hr : ∀ σ, |r σ| ≤ 1 / 2)
    {p : ι → ℂ} (hpi : ∀ σ, |(p σ).im| ≤ 1 / 2) {g : (ι → ℤ) → ℂ} {b H0 Ch : ℝ} (hb : 1 < b)
    (hCh : 0 ≤ Ch) (h0 : ‖g 0‖ ≤ H0)
    (hm : ∀ m ∈ nonzeroAliases (ι := ι) n, ‖g m‖ ≤ Ch * ∏ σ, max 1 |(m σ : ℝ)| ^ (-b)) :
    ‖∑ m ∈ blockOffsets (ι := ι) n, cexp (I * ∑ σ, aliasPoint p m σ * r σ) * g m‖ ≤
      Real.exp (Fintype.card ι) *
        (H0 + Ch * (∑' k : ℤ, max 1 |(k : ℝ)| ^ (-b)) ^ Fintype.card ι) := by
  have he : ∀ m : ι → ℤ,
      ‖cexp (I * ∑ σ, aliasPoint p m σ * r σ)‖ ≤ Real.exp (Fintype.card ι) := by
    intro m
    rw [Complex.norm_exp, Real.exp_le_exp, Complex.I_mul_re, Complex.im_sum, ← sum_neg_distrib]
    have hσ : ∀ σ, -(aliasPoint p m σ * (r σ : ℂ)).im ≤ 1 := fun σ ↦ by
      rw [mul_comm, Complex.im_ofReal_mul, aliasPoint_im]
      calc -(r σ * (p σ).im) ≤ |r σ * (p σ).im| := neg_le_abs _
        _ = |r σ| * |(p σ).im| := abs_mul _ _
        _ ≤ 1 / 2 * (1 / 2) := mul_le_mul (hr σ) (hpi σ) (abs_nonneg _) (by norm_num)
        _ ≤ 1 := by norm_num
    calc ∑ σ, -(aliasPoint p m σ * (r σ : ℂ)).im ≤ ∑ _σ : ι, (1 : ℝ) :=
          sum_le_sum fun σ _ ↦ hσ σ
      _ = Fintype.card ι := by simp
  calc ‖∑ m ∈ blockOffsets (ι := ι) n, cexp (I * ∑ σ, aliasPoint p m σ * r σ) * g m‖
      ≤ ∑ m ∈ blockOffsets (ι := ι) n, ‖cexp (I * ∑ σ, aliasPoint p m σ * r σ) * g m‖ :=
        norm_sum_le _ _
    _ ≤ ∑ m ∈ blockOffsets (ι := ι) n, Real.exp (Fintype.card ι) * ‖g m‖ :=
        sum_le_sum fun m _ ↦ by rw [norm_mul]; gcongr; exact he m
    _ = Real.exp (Fintype.card ι) * (‖g 0‖ + ∑ m ∈ nonzeroAliases (ι := ι) n, ‖g m‖) := by
        rw [← mul_sum]
        congr 1
        exact (add_sum_erase _ _ (zero_mem_blockOffsets hn)).symm
    _ ≤ Real.exp (Fintype.card ι) * (H0 + ∑ m ∈ nonzeroAliases (ι := ι) n,
        Ch * ∏ σ, max 1 |(m σ : ℝ)| ^ (-b)) := by
        gcongr with m hm'
        exact hm m hm'
    _ ≤ _ := by
        rw [← mul_sum]
        gcongr
        exact sum_prod_max_one_abs_rpow_le hb _

variable {p : ι → ℂ}
  (hD : ∀ m ∈ nonzeroAliases (ι := ι) n, fineLapSymbol n (aliasPoint p m) ≠ 0)
  (hN : ∀ τ, aliasN n p τ ≠ 0) (hG : aliasNG n p ≠ 0) (hPi : aliasPi n p ≠ 0)
include hD hN hG hPi

/-- **The derivative kernel symbol is holomorphic** where the nonzero aliases have
`D(q_m) ≠ 0` and `N_μ, N_G, Π ≠ 0`. -/
theorem differentiableAt_lineLandauDiffKernelSymbol (r : ι → ℝ) (α μ ν : ι) :
    DifferentiableAt ℂ (fun q ↦ lineLandauDiffKernelSymbol n q r α μ ν) p := by
  unfold lineLandauDiffKernelSymbol
  refine DifferentiableAt.fun_sum fun m hm ↦ ?_
  have hh := differentiableAt_lineLandauSymbol hD hN hG hPi
    (fun hm0 ↦ hD m (mem_erase.2 ⟨hm0, hm⟩)) μ ν
  fun_prop

omit hD in
/-- **The derivative kernel symbol is `2π`-periodic across the seam** where `D_0, N_μ, N_G, Π`
do not vanish at both ends and `n r_τ ∈ ℤ`. -/
theorem lineLandauDiffKernelSymbol_update_add_two_pi (hn : n ≠ 0) {r : ι → ℝ}
    (hr : ∀ τ, ∃ k : ℤ, (n : ℝ) * r τ = k) {σ : ι} (hD0 : fineLapSymbol n p ≠ 0)
    (hD' : fineLapSymbol n (update p σ (p σ + 2 * π)) ≠ 0)
    (hN' : ∀ τ, aliasN n (update p σ (p σ + 2 * π)) τ ≠ 0)
    (hG' : aliasNG n (update p σ (p σ + 2 * π)) ≠ 0)
    (hPi' : aliasPi n (update p σ (p σ + 2 * π)) ≠ 0) (α μ ν : ι) :
    lineLandauDiffKernelSymbol n (update p σ (p σ + 2 * π)) r α μ ν =
      lineLandauDiffKernelSymbol n p r α μ ν := by
  have hn0 : n ≠ 0 := hn
  have : NeZero n := ⟨hn0⟩
  set Φ : ℂ → ℂ → (ι → ℂ) → ℂ := fun Λ ω q ↦ cexp (I * ∑ τ, q τ * r τ) *
    (fineDiffSymbol n (q α) * (boxMeanSymbol n (-q) * pathMeanSymbol n (-q μ) * Λ /
      fineLapSymbol n q + fineDiffSymbol n (q μ) * boxMeanSymbol n (-q) * ω /
        fineLapSymbol n q ^ 2)) with hΦ
  have hK : ∀ q : ι → ℂ, fineLapSymbol n q ≠ 0 → (∀ τ, aliasN n q τ ≠ 0) → aliasNG n q ≠ 0 →
      aliasPi n q ≠ 0 → lineLandauDiffKernelSymbol n q r α μ ν =
        ∑ m ∈ blockOffsets (ι := ι) n,
          Φ (lineFormSymbol n q μ ν) (lineGaugeSymbol n q ν) (aliasPoint q m) :=
    fun q h1 h2 h3 h4 ↦ sum_congr rfl fun m _ ↦ by
      rw [lineLandauSymbol_eq q h1 h2 h3 h4 m μ ν]
  have hd : ∀ q : ι → ℂ, ∀ τ,
      fineDiffSymbol n (update q σ (q σ + 2 * π * n) τ) = fineDiffSymbol n (q τ) :=
    fun q τ ↦ comp_update_add_two_pi_mul (φ := fineDiffSymbol n) (fun s ↦ by
      simpa using fineDiffSymbol_add_two_pi_mul hn0 s 1) q σ τ
  have hper : ∀ Λ ω q, Φ Λ ω (update q σ (q σ + 2 * π * n)) = Φ Λ ω q := by
    intro Λ ω q
    simp only [hΦ]
    rw [cexp_sum_update_add (hr σ), boxMeanSymbol_neg_update_add hn0, fineLapSymbol_update_add hn0,
      comp_update_add_two_pi_mul (φ := fun s ↦ pathMeanSymbol n (-s)) (fun s ↦ by
        rw [neg_add]; simpa using pathMeanSymbol_add_two_pi_mul hn0 (-s) (-1)), hd, hd]
  rw [hK _ hD' hN' hG' hPi', hK p hD0 hN hG hPi,
    lineFormSymbol_update_add_two_pi hn hD0 hN hPi hD' hN' hPi',
    lineGaugeSymbol_update_add_two_pi hn hD0 hN hG hPi hD' hN' hG' hPi']
  exact sum_aliasPoint_update_add_two_pi (hper _ _) p

end DiffKernel

/-! ### The strip packages -/

section StripPackage

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [Fintype ι] in
/-- A seam point of the strip `|Re| ≤ π + δ`, `|Im| ≤ κ` (`|Re p_σ + π| ≤ δ ≤ π/4`) and its
shift by `2π e_σ` both lie in the strip, with `|Re p_σ|, |Re p_σ + 2π| ≥ π - δ`. -/
theorem update_add_two_pi_mem_strip {δ κ : ℝ} (hδ : δ ≤ π / 4) {p : ι → ℂ}
    (hpr : ∀ τ, |(p τ).re| ≤ π + δ) (hpi : ∀ τ, |(p τ).im| ≤ κ) {σ : ι}
    (hσ : |(p σ).re + π| ≤ δ) :
    (∀ τ, |(update p σ (p σ + 2 * π) τ).re| ≤ π + δ) ∧
      (∀ τ, |(update p σ (p σ + 2 * π) τ).im| ≤ κ) ∧
      π - δ ≤ |(p σ).re| ∧ π - δ ≤ |(update p σ (p σ + 2 * π) σ).re| := by
  have h1 := abs_le.1 hσ
  have hre : (update p σ (p σ + 2 * π) σ).re = (p σ).re + 2 * π := by simp
  refine ⟨fun τ ↦ ?_, fun τ ↦ ?_, ?_, ?_⟩
  · by_cases hτ : τ = σ
    · rw [hτ, hre, abs_le]; constructor <;> linarith
    · rw [update_of_ne hτ]; exact hpr τ
  · by_cases hτ : τ = σ
    · rw [hτ, update_self]; simpa using hpi σ
    · rw [update_of_ne hτ]; exact hpi τ
  · rw [abs_of_neg (by linarith [Real.pi_gt_three])]; linarith
  · rw [hre, abs_of_pos (by linarith [Real.pi_gt_three])]; linarith

variable (ι)

/-- **The kernel symbol on a strip of fixed width**, uniformly in `n ≠ 0`: there are `κ, δ > 0`
and `M` such that for every `n ≠ 0`, every `r` with `|r_σ| ≤ 1/2`, all `μ ν`, at every point
`p` of `|Re p_τ| ≤ π + δ`, `|Im p_τ| ≤ κ`, the kernel symbol `K_{μν}(·; r)` is holomorphic (in all
coordinates), `|K_{μν}(p; r)| ≤ M`, and, if `n r_τ ∈ ℤ`, it is `2π`-periodic across the seam:
`K(p + 2π e_σ; r) = K(p; r)` when `|Re p_σ + π| ≤ δ`. -/
theorem exists_lineLandauKernelSymbol_strip :
    ∃ κ > 0, ∃ δ > 0, ∃ M : ℝ, ∀ n : ℕ, n ≠ 0 → ∀ r : ι → ℝ, (∀ σ, |r σ| ≤ 1 / 2) →
      ∀ μ ν : ι,
      ∀ p : ι → ℂ, (∀ τ, |(p τ).re| ≤ π + δ) → (∀ τ, |(p τ).im| ≤ κ) →
        DifferentiableAt ℂ (fun q ↦ lineLandauKernelSymbol n q r μ ν) p ∧
        ‖lineLandauKernelSymbol n p r μ ν‖ ≤ M ∧
        ((∀ τ, ∃ k : ℤ, (n : ℝ) * r τ = k) → ∀ σ, |(p σ).re + π| ≤ δ →
          lineLandauKernelSymbol n (update p σ (p σ + 2 * π)) r μ ν =
            lineLandauKernelSymbol n p r μ ν) := by
  obtain ⟨κ, hκ, δ, hδ, c, hc, Cu, Cd, cD, B, hCu, hCd, hcD, hB, hδπ, hκ1, hstrip⟩ :=
    exists_strip_bounds ι
  set d : ℕ := Fintype.card ι with hd
  set T : ℝ := ∑' k : ℤ, max 1 |(k : ℝ)| ^ (-(1 + 2 / (d + 1 : ℝ))) with hT_def
  have hT : 0 ≤ T :=
    tsum_nonneg fun k ↦ Real.rpow_nonneg (zero_le_one.trans (le_max_left _ _)) _
  have he : 0 ≤ Real.exp 1 := (Real.exp_pos 1).le
  set BU : ℝ := Cu ^ d with hBU_def
  set Bρ : ℝ := Real.exp 1 + 1 with hBρ_def
  set Cv : ℝ := Real.exp 1 * Cu with hCv_def
  have hBU : 0 ≤ BU := pow_nonneg hCu _
  have hBρ : 0 ≤ Bρ := add_nonneg he zero_le_one
  have hCv : 0 ≤ Cv := mul_nonneg he hCu
  set LΛ : ℝ := B / c + Bρ ^ 2 * BU ^ 2 * B ^ d / c ^ 3 with hLΛ_def
  set Lω : ℝ := Bρ * B * BU ^ 2 * B ^ d / c ^ 3 with hLω_def
  have hLΛ : 0 ≤ LΛ := add_nonneg (div_nonneg hB hc.le) (div_nonneg (mul_nonneg (mul_nonneg
    (pow_nonneg hBρ 2) (pow_nonneg hBU 2)) (pow_nonneg hB _)) (pow_nonneg hc.le 3))
  have hLω : 0 ≤ Lω := div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hBρ hB)
    (pow_nonneg hBU 2)) (pow_nonneg hB _)) (pow_nonneg hc.le 3)
  set L : ℝ := LΛ + Lω with hL_def
  have hL : 0 ≤ L := add_nonneg hLΛ hLω
  set H0 : ℝ := BU * Cv / c + Cd * Bρ * BU ^ 3 * (B + Cu ^ 2 * B * B) * B ^ d / c ^ 4
  set Ch : ℝ := Cu ^ d * Cv * L / cD + Cd * Cu ^ d * L / cD ^ 2 with hCh_def
  have hCh : 0 ≤ Ch := add_nonneg
    (div_nonneg (mul_nonneg (mul_nonneg (pow_nonneg hCu _) hCv) hL) hcD.le)
    (div_nonneg (mul_nonneg (mul_nonneg hCd (pow_nonneg hCu _)) hL) (pow_nonneg hcD.le 2))
  refine ⟨κ, hκ, δ, hδ, Real.exp d * (H0 + Ch * T ^ d), ?_⟩
  intro n hn r hr μ ν p hpr hpi
  have hn0 : n ≠ 0 := hn
  have reg : ∀ q : ι → ℂ, (∀ τ, |(q τ).re| ≤ π + δ) → (∀ τ, |(q τ).im| ≤ κ) →
      (∀ m ∈ nonzeroAliases (ι := ι) n, fineLapSymbol n (aliasPoint q m) ≠ 0) ∧
      (∀ τ, aliasN n q τ ≠ 0) ∧ aliasNG n q ≠ 0 ∧ aliasPi n q ≠ 0 := by
    intro q hqr hqi
    obtain ⟨-, -, -, hDq, -, -, -, -, hNq, hGq, hPq⟩ := hstrip n hn q hqr hqi
    refine ⟨fun m hm h0 ↦ ?_, fun τ ↦ norm_pos_iff.1 (hc.trans_le (hNq τ).1),
      norm_pos_iff.1 (hc.trans_le hGq.1), norm_pos_iff.1 (hc.trans_le hPq.1)⟩
    have h1 := hDq m hm
    have h2 := one_le_sum_sq (mem_erase.1 hm).1
    rw [h0, Complex.zero_re] at h1
    nlinarith
  obtain ⟨hDreg, hNreg, hGreg, hPreg⟩ := reg p hpr hpi
  obtain ⟨hu, hu', hdd, hDm, hD0, hX, hY, hDn, hN, hG, hP⟩ := hstrip n hn p hpr hpi
  refine ⟨differentiableAt_lineLandauKernelSymbol hDreg hNreg hGreg hPreg r μ ν, ?_, ?_⟩
  · have h0 := zero_mem_blockOffsets (ι := ι) hn0
    have hpi' : ∀ τ, |(p τ).im| ≤ 1 / 2 := fun τ ↦ (hpi τ).trans hκ1
    have hexp : ∀ s : ℂ, |s.im| ≤ 1 / 2 → Real.exp (|s.im| / 2) ≤ Real.exp 1 :=
      fun s hs ↦ Real.exp_le_exp.2 (by linarith)
    have hu0 : ∀ τ, ‖lineMeanSymbol n (p τ)‖ ≤ Cu := fun τ ↦ by
      simpa [aliasPoint_zero] using hu 0 h0 τ
    have hu0' : ∀ τ, ‖lineMeanSymbol n (-p τ)‖ ≤ Cu := fun τ ↦ by
      simpa [aliasPoint_zero] using hu' 0 h0 τ
    have hd0 : ∀ τ, ‖fineDiffSymbol n (p τ)‖ ≤ Cd := fun τ ↦ by
      simpa [aliasPoint_zero] using hdd 0 h0 τ
    have hU0 : ‖boxMeanSymbol n p‖ ≤ BU := by
      simpa using norm_boxMeanSymbol_le (n := n) (q := p) (m := 0) (Cu := Cu)
        (fun σ ↦ by simpa using hu0 σ)
    have hU0' : ‖boxMeanSymbol n (-p)‖ ≤ BU := by
      simpa using norm_boxMeanSymbol_le (n := n) (q := -p) (m := 0) (Cu := Cu)
        (fun σ ↦ by simpa using hu0' σ)
    have hV0 : ∀ τ, ‖pathMeanSymbol n (-p τ)‖ ≤ Cv := fun τ ↦
      (norm_pathMeanSymbol_neg_le hn (p τ)).trans
        (mul_le_mul (hexp _ (hpi' τ)) (hu0' τ) (norm_nonneg _) he)
    have hρ : ∀ τ, ‖coarseDiffSymbol (p τ)‖ ≤ Bρ ∧ ‖coarseDiffSymbol (-p τ)‖ ≤ Bρ := by
      intro τ
      have h1 : Real.exp |(p τ).im| ≤ Real.exp 1 := Real.exp_le_exp.2 (by linarith [hpi' τ])
      refine ⟨(norm_coarseDiffSymbol_le _).trans (by linarith),
        (norm_coarseDiffSymbol_le _).trans ?_⟩
      rw [Complex.neg_im, abs_neg]
      linarith
    have hΛ : ‖lineFormSymbol n p μ ν‖ ≤ L :=
      (norm_lineFormSymbol_le hc hBρ hN hP.1 hDn hU0 hU0' hρ μ ν).trans (le_add_of_nonneg_right hLω)
    have hω : ‖lineGaugeSymbol n p ν‖ ≤ L :=
      (norm_lineGaugeSymbol_le hc hBρ hN hG.1 hP.1 hDn hU0 hU0' (fun τ ↦ (hρ τ).2) ν).trans
        (le_add_of_nonneg_left hLΛ)
    have hz : ‖lineLandauSymbol n p 0 μ ν‖ ≤ H0 :=
      norm_lineLandauSymbol_zero_le hc hBU hCv hCd hBρ hN hG.1 hP.1 hDn hX hY hU0 hU0' hV0 hd0
        (fun τ ↦ (hρ τ).2) hu0 hu0' μ ν
    have hmb : ∀ m ∈ nonzeroAliases (ι := ι) n, ‖lineLandauSymbol n p m μ ν‖ ≤
        Ch * ∏ σ, max 1 |(m σ : ℝ)| ^ (-(1 + 2 / (Fintype.card ι + 1 : ℝ))) := by
      intro m hm
      obtain ⟨hm0, hmb⟩ := mem_erase.1 hm
      refine norm_lineLandauSymbol_le hm0 hCu hCv hCd hcD hL (hu' m hmb) (fun σ ↦ ?_) (hdd m hmb)
        (hDm m hm) hΛ hω
      rw [hCv_def, mul_div_assoc]
      exact (norm_pathMeanSymbol_neg_le hn _).trans (mul_le_mul
        (hexp _ (by rw [aliasPoint_im]; exact hpi' σ)) (hu' m hmb σ) (norm_nonneg _) he)
    exact norm_lineLandauKernelSymbol_le hn0 hr hpi' hCh hz hmb
  · intro hrZ σ hσ
    obtain ⟨hp'r, hp'i, hσ1, hσ2⟩ := update_add_two_pi_mem_strip hδπ hpr hpi hσ
    obtain ⟨-, -, -, -, hD0', -, -, -, -, -, -⟩ := hstrip n hn _ hp'r hp'i
    obtain ⟨-, hN', hG', hP'⟩ := reg _ hp'r hp'i
    exact lineLandauKernelSymbol_update_add_two_pi hn hrZ (hD0 σ hσ1) hNreg hGreg hPreg
      (hD0' σ hσ2) hN' hG' hP' μ ν

/-- **The kernel symbol along one coordinate through a real base point** (the form used for the
contour shift): with the constants of `exists_lineLandauKernelSymbol_strip`, for every `n ≠ 0`,
`r` with `|r_σ| ≤ 1/2`, `n r_σ ∈ ℤ`, real `p ∈ [-π, π]^ι` and every `σ, μ, ν`, the function
`f z = K_{μν}(p + (z - p_σ) e_σ; r)` is holomorphic and bounded by `M` at every `z` with
`|Re z| ≤ π + δ`, `|Im z| ≤ κ`, and `f (z + 2π) = f z` for `|Re z + π| ≤ δ`, `|Im z| ≤ κ`. -/
theorem exists_lineLandauKernelSymbol_update_strip :
    ∃ κ > 0, ∃ δ > 0, ∃ M : ℝ, ∀ n : ℕ, n ≠ 0 → ∀ r : ι → ℝ, (∀ σ, |r σ| ≤ 1 / 2) →
      (∀ σ, ∃ k : ℤ, (n : ℝ) * r σ = k) → ∀ μ ν σ : ι, ∀ p : ι → ℝ, (∀ τ, |p τ| ≤ π) →
        (∀ z : ℂ, |z.re| ≤ π + δ → |z.im| ≤ κ →
          DifferentiableAt ℂ
            (fun w ↦ lineLandauKernelSymbol n (update (fun τ ↦ (p τ : ℂ)) σ w) r μ ν) z ∧
          ‖lineLandauKernelSymbol n (update (fun τ ↦ (p τ : ℂ)) σ z) r μ ν‖ ≤ M) ∧
        ∀ z : ℂ, |z.re + π| ≤ δ → |z.im| ≤ κ →
          lineLandauKernelSymbol n (update (fun τ ↦ (p τ : ℂ)) σ (z + 2 * π)) r μ ν =
            lineLandauKernelSymbol n (update (fun τ ↦ (p τ : ℂ)) σ z) r μ ν := by
  obtain ⟨κ, hκ, δ, hδ, M, hK⟩ := exists_lineLandauKernelSymbol_strip ι
  refine ⟨κ, hκ, δ, hδ, M, fun n hn r hr hrZ μ ν σ p hp ↦ ?_⟩
  have hq : ∀ z : ℂ, |z.re| ≤ π + δ → |z.im| ≤ κ → ∀ τ,
      |(update (fun τ ↦ (p τ : ℂ)) σ z τ).re| ≤ π + δ ∧
        |(update (fun τ ↦ (p τ : ℂ)) σ z τ).im| ≤ κ := by
    intro z hzr hzi τ
    by_cases hτ : τ = σ
    · rw [hτ, update_self]; exact ⟨hzr, hzi⟩
    · rw [update_of_ne hτ, Complex.ofReal_re, Complex.ofReal_im, abs_zero]
      exact ⟨by linarith [hp τ], hκ.le⟩
  refine ⟨fun z hzr hzi ↦ ?_, fun z hzr hzi ↦ ?_⟩
  · obtain ⟨hdiff, hbd, -⟩ :=
      hK n hn r hr μ ν _ (fun τ ↦ (hq z hzr hzi τ).1) (fun τ ↦ (hq z hzr hzi τ).2)
    exact ⟨hdiff.comp z (hasFDerivAt_update (fun τ ↦ (p τ : ℂ)) (i := σ) z).differentiableAt,
      hbd⟩
  · have hzr' : |z.re| ≤ π + δ := by
      have := abs_le.1 hzr
      rw [abs_le]; constructor <;> linarith [Real.pi_pos]
    obtain ⟨-, -, hseam⟩ :=
      hK n hn r hr μ ν _ (fun τ ↦ (hq z hzr' hzi τ).1) (fun τ ↦ (hq z hzr' hzi τ).2)
    have := hseam hrZ σ (by rw [update_self]; exact hzr)
    rwa [update_self, update_idem] at this

/-- **The coarse form symbol on a strip of fixed width**, uniformly in `n ≠ 0`: there are
`κ, δ > 0` and `M` such that `Λ_{μν}` is holomorphic and bounded by `M` on `|Re p_τ| ≤ π + δ`,
`|Im p_τ| ≤ κ`, and `Λ(p + 2π e_σ) = Λ(p)` when `|Re p_σ + π| ≤ δ`. -/
theorem exists_lineFormSymbol_strip :
    ∃ κ > 0, ∃ δ > 0, ∃ M : ℝ, ∀ n, n ≠ 0 → ∀ μ ν : ι, ∀ p : ι → ℂ,
      (∀ τ, |(p τ).re| ≤ π + δ) → (∀ τ, |(p τ).im| ≤ κ) →
        DifferentiableAt ℂ (fun q ↦ lineFormSymbol n q μ ν) p ∧
        ‖lineFormSymbol n p μ ν‖ ≤ M ∧
        ∀ σ, |(p σ).re + π| ≤ δ →
          lineFormSymbol n (update p σ (p σ + 2 * π)) μ ν = lineFormSymbol n p μ ν := by
  obtain ⟨κ, hκ, δ, hδ, c, hc, Cu, Cd, cD, B, hCu, hCd, hcD, hB, hδπ, hκ1, hstrip⟩ :=
    exists_strip_bounds ι
  have hBρ : 0 ≤ Real.exp 1 + 1 := by positivity
  refine ⟨κ, hκ, δ, hδ, B / c + (Real.exp 1 + 1) ^ 2 * (Cu ^ Fintype.card ι) ^ 2 *
    B ^ Fintype.card ι / c ^ 3, fun n hn μ ν p hpr hpi ↦ ?_⟩
  have hn0 : n ≠ 0 := hn
  have reg : ∀ q : ι → ℂ, (∀ τ, |(q τ).re| ≤ π + δ) → (∀ τ, |(q τ).im| ≤ κ) →
      (∀ m ∈ nonzeroAliases (ι := ι) n, fineLapSymbol n (aliasPoint q m) ≠ 0) ∧
      (∀ τ, aliasN n q τ ≠ 0) ∧ aliasPi n q ≠ 0 := by
    intro q hqr hqi
    obtain ⟨-, -, -, hDq, -, -, -, -, hNq, -, hPq⟩ := hstrip n hn q hqr hqi
    refine ⟨fun m hm h0 ↦ ?_, fun τ ↦ norm_pos_iff.1 (hc.trans_le (hNq τ).1),
      norm_pos_iff.1 (hc.trans_le hPq.1)⟩
    have h1 := hDq m hm
    have h2 := one_le_sum_sq (mem_erase.1 hm).1
    rw [h0, Complex.zero_re] at h1
    nlinarith
  obtain ⟨hDreg, hNreg, hPreg⟩ := reg p hpr hpi
  obtain ⟨hu, hu', -, -, hD0, -, -, hDn, hN, -, hP⟩ := hstrip n hn p hpr hpi
  refine ⟨differentiableAt_lineFormSymbol hDreg hNreg hPreg μ ν, ?_, fun σ hσ ↦ ?_⟩
  · have h0 := zero_mem_blockOffsets (ι := ι) hn0
    have hpi' : ∀ τ, |(p τ).im| ≤ 1 / 2 := fun τ ↦ (hpi τ).trans hκ1
    have hu0 : ∀ τ, ‖lineMeanSymbol n (p τ)‖ ≤ Cu := fun τ ↦ by
      simpa [aliasPoint_zero] using hu 0 h0 τ
    have hu0' : ∀ τ, ‖lineMeanSymbol n (-p τ)‖ ≤ Cu := fun τ ↦ by
      simpa [aliasPoint_zero] using hu' 0 h0 τ
    have hU0 : ‖boxMeanSymbol n p‖ ≤ Cu ^ Fintype.card ι := by
      simpa using norm_boxMeanSymbol_le (n := n) (q := p) (m := 0) (Cu := Cu)
        (fun σ ↦ by simpa using hu0 σ)
    have hU0' : ‖boxMeanSymbol n (-p)‖ ≤ Cu ^ Fintype.card ι := by
      simpa using norm_boxMeanSymbol_le (n := n) (q := -p) (m := 0) (Cu := Cu)
        (fun σ ↦ by simpa using hu0' σ)
    have hρ : ∀ τ, ‖coarseDiffSymbol (p τ)‖ ≤ Real.exp 1 + 1 ∧
        ‖coarseDiffSymbol (-p τ)‖ ≤ Real.exp 1 + 1 := by
      intro τ
      have h1 : Real.exp |(p τ).im| ≤ Real.exp 1 := Real.exp_le_exp.2 (by linarith [hpi' τ])
      refine ⟨(norm_coarseDiffSymbol_le _).trans (by linarith),
        (norm_coarseDiffSymbol_le _).trans ?_⟩
      rw [Complex.neg_im, abs_neg]
      linarith
    exact norm_lineFormSymbol_le hc hBρ hN hP.1 hDn hU0 hU0' hρ μ ν
  · obtain ⟨hp'r, hp'i, hσ1, hσ2⟩ := update_add_two_pi_mem_strip hδπ hpr hpi hσ
    obtain ⟨-, -, -, -, hD0', -, -, -, -, -, -⟩ := hstrip n hn _ hp'r hp'i
    obtain ⟨-, hN', hP'⟩ := reg _ hp'r hp'i
    exact lineFormSymbol_update_add_two_pi hn (hD0 σ hσ1) hNreg hPreg (hD0' σ hσ2) hN' hP' μ ν

/-- **The coarse form symbol along one coordinate through a real base point**: the form of
`exists_lineFormSymbol_strip` used for the contour shift. -/
theorem exists_lineFormSymbol_update_strip :
    ∃ κ > 0, ∃ δ > 0, ∃ M : ℝ, ∀ n : ℕ, n ≠ 0 → ∀ μ ν σ : ι, ∀ p : ι → ℝ, (∀ τ, |p τ| ≤ π) →
      (∀ z : ℂ, |z.re| ≤ π + δ → |z.im| ≤ κ →
        DifferentiableAt ℂ (fun w ↦ lineFormSymbol n (update (fun τ ↦ (p τ : ℂ)) σ w) μ ν) z ∧
        ‖lineFormSymbol n (update (fun τ ↦ (p τ : ℂ)) σ z) μ ν‖ ≤ M) ∧
      ∀ z : ℂ, |z.re + π| ≤ δ → |z.im| ≤ κ →
        lineFormSymbol n (update (fun τ ↦ (p τ : ℂ)) σ (z + 2 * π)) μ ν =
          lineFormSymbol n (update (fun τ ↦ (p τ : ℂ)) σ z) μ ν := by
  obtain ⟨κ, hκ, δ, hδ, M, hK⟩ := exists_lineFormSymbol_strip ι
  refine ⟨κ, hκ, δ, hδ, M, fun n hn μ ν σ p hp ↦ ?_⟩
  have hq : ∀ z : ℂ, |z.re| ≤ π + δ → |z.im| ≤ κ → ∀ τ,
      |(update (fun τ ↦ (p τ : ℂ)) σ z τ).re| ≤ π + δ ∧
        |(update (fun τ ↦ (p τ : ℂ)) σ z τ).im| ≤ κ := by
    intro z hzr hzi τ
    by_cases hτ : τ = σ
    · rw [hτ, update_self]; exact ⟨hzr, hzi⟩
    · rw [update_of_ne hτ, Complex.ofReal_re, Complex.ofReal_im, abs_zero]
      exact ⟨by linarith [hp τ], hκ.le⟩
  refine ⟨fun z hzr hzi ↦ ?_, fun z hzr hzi ↦ ?_⟩
  · obtain ⟨hdiff, hbd, -⟩ :=
      hK n hn μ ν _ (fun τ ↦ (hq z hzr hzi τ).1) (fun τ ↦ (hq z hzr hzi τ).2)
    exact ⟨hdiff.comp z (hasFDerivAt_update (fun τ ↦ (p τ : ℂ)) (i := σ) z).differentiableAt,
      hbd⟩
  · have hzr' : |z.re| ≤ π + δ := by
      have := abs_le.1 hzr
      rw [abs_le]; constructor <;> linarith [Real.pi_pos]
    obtain ⟨-, -, hseam⟩ :=
      hK n hn μ ν _ (fun τ ↦ (hq z hzr' hzi τ).1) (fun τ ↦ (hq z hzr' hzi τ).2)
    have := hseam σ (by rw [update_self]; exact hzr)
    rwa [update_self, update_idem] at this

/-- **The derivative kernel symbol on a strip of fixed width**, uniformly in `n ≠ 0`: there are
`κ, δ > 0` and `M` such that for every `n ≠ 0`, `|r_σ| ≤ 1/2`, all `α μ ν`, on
`|Re p_τ| ≤ π + δ`, `|Im p_τ| ≤ κ` the symbol `K^α_{μν}(·; r)` is holomorphic, bounded by `M`,
and `2π`-periodic across the seam `|Re p_σ + π| ≤ δ` when `n r ∈ ℤ^ι`. -/
theorem exists_lineLandauDiffKernelSymbol_strip :
    ∃ κ > 0, ∃ δ > 0, ∃ M : ℝ, ∀ n : ℕ, n ≠ 0 → ∀ r : ι → ℝ, (∀ σ, |r σ| ≤ 1 / 2) →
      ∀ α μ ν : ι, ∀ p : ι → ℂ, (∀ τ, |(p τ).re| ≤ π + δ) → (∀ τ, |(p τ).im| ≤ κ) →
        DifferentiableAt ℂ (fun q ↦ lineLandauDiffKernelSymbol n q r α μ ν) p ∧
        ‖lineLandauDiffKernelSymbol n p r α μ ν‖ ≤ M ∧
        ((∀ τ, ∃ k : ℤ, (n : ℝ) * r τ = k) → ∀ σ, |(p σ).re + π| ≤ δ →
          lineLandauDiffKernelSymbol n (update p σ (p σ + 2 * π)) r α μ ν =
            lineLandauDiffKernelSymbol n p r α μ ν) := by
  obtain ⟨κ, hκ, δ, hδ, c, hc, Cu, Cd, cD, B, hCu, hCd, hcD, hB, hδπ, hκ1, hstrip⟩ :=
    exists_strip_bounds ι
  set d : ℕ := Fintype.card ι with hd
  set b : ℝ := 1 + 2 / (d + 1 : ℝ) / 4 with hb_def
  have hb : 1 < b := by
    have : 0 < 2 / ((d : ℝ) + 1) / 4 := by positivity
    linarith
  set T : ℝ := ∑' k : ℤ, max 1 |(k : ℝ)| ^ (-b) with hT_def
  have he : 0 ≤ Real.exp 1 := (Real.exp_pos 1).le
  set BU : ℝ := Cu ^ d with hBU_def
  set Bρ : ℝ := Real.exp 1 + 1 with hBρ_def
  set Cv : ℝ := Real.exp 1 * Cu with hCv_def
  have hBU : 0 ≤ BU := pow_nonneg hCu _
  have hBρ : 0 ≤ Bρ := add_nonneg he zero_le_one
  have hCv : 0 ≤ Cv := mul_nonneg he hCu
  set LΛ : ℝ := B / c + Bρ ^ 2 * BU ^ 2 * B ^ d / c ^ 3 with hLΛ_def
  set Lω : ℝ := Bρ * B * BU ^ 2 * B ^ d / c ^ 3 with hLω_def
  have hLΛ : 0 ≤ LΛ := add_nonneg (div_nonneg hB hc.le) (div_nonneg (mul_nonneg (mul_nonneg
    (pow_nonneg hBρ 2) (pow_nonneg hBU 2)) (pow_nonneg hB _)) (pow_nonneg hc.le 3))
  have hLω : 0 ≤ Lω := div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hBρ hB)
    (pow_nonneg hBU 2)) (pow_nonneg hB _)) (pow_nonneg hc.le 3)
  set L : ℝ := LΛ + Lω with hL_def
  have hL : 0 ≤ L := add_nonneg hLΛ hLω
  set H0 : ℝ := BU * Cv / c + Cd * Bρ * BU ^ 3 * (B + Cu ^ 2 * B * B) * B ^ d / c ^ 4
  set Ch : ℝ := Cd * Cu ^ d * Cv * L / cD + Cd ^ 2 * Cu ^ d * L / cD ^ 2 with hCh_def
  have hCh : 0 ≤ Ch := add_nonneg
    (div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hCd (pow_nonneg hCu _)) hCv) hL) hcD.le)
    (div_nonneg (mul_nonneg (mul_nonneg (pow_nonneg hCd 2) (pow_nonneg hCu _)) hL)
      (pow_nonneg hcD.le 2))
  refine ⟨κ, hκ, δ, hδ, Real.exp d * (Cd * H0 + Ch * T ^ d), ?_⟩
  intro n hn r hr α μ ν p hpr hpi
  have hn0 : n ≠ 0 := hn
  have reg : ∀ q : ι → ℂ, (∀ τ, |(q τ).re| ≤ π + δ) → (∀ τ, |(q τ).im| ≤ κ) →
      (∀ m ∈ nonzeroAliases (ι := ι) n, fineLapSymbol n (aliasPoint q m) ≠ 0) ∧
      (∀ τ, aliasN n q τ ≠ 0) ∧ aliasNG n q ≠ 0 ∧ aliasPi n q ≠ 0 := by
    intro q hqr hqi
    obtain ⟨-, -, -, hDq, -, -, -, -, hNq, hGq, hPq⟩ := hstrip n hn q hqr hqi
    refine ⟨fun m hm h0 ↦ ?_, fun τ ↦ norm_pos_iff.1 (hc.trans_le (hNq τ).1),
      norm_pos_iff.1 (hc.trans_le hGq.1), norm_pos_iff.1 (hc.trans_le hPq.1)⟩
    have h1 := hDq m hm
    have h2 := one_le_sum_sq (mem_erase.1 hm).1
    rw [h0, Complex.zero_re] at h1
    nlinarith
  obtain ⟨hDreg, hNreg, hGreg, hPreg⟩ := reg p hpr hpi
  obtain ⟨hu, hu', hdd, hDm, hD0, hX, hY, hDn, hN, hG, hP⟩ := hstrip n hn p hpr hpi
  refine ⟨differentiableAt_lineLandauDiffKernelSymbol hDreg hNreg hGreg hPreg r α μ ν, ?_, ?_⟩
  · have h0 := zero_mem_blockOffsets (ι := ι) hn0
    have hpi' : ∀ τ, |(p τ).im| ≤ 1 / 2 := fun τ ↦ (hpi τ).trans hκ1
    have hexp : ∀ s : ℂ, |s.im| ≤ 1 / 2 → Real.exp (|s.im| / 2) ≤ Real.exp 1 :=
      fun s hs ↦ Real.exp_le_exp.2 (by linarith)
    have hu0 : ∀ τ, ‖lineMeanSymbol n (p τ)‖ ≤ Cu := fun τ ↦ by
      simpa [aliasPoint_zero] using hu 0 h0 τ
    have hu0' : ∀ τ, ‖lineMeanSymbol n (-p τ)‖ ≤ Cu := fun τ ↦ by
      simpa [aliasPoint_zero] using hu' 0 h0 τ
    have hd0 : ∀ τ, ‖fineDiffSymbol n (p τ)‖ ≤ Cd := fun τ ↦ by
      simpa [aliasPoint_zero] using hdd 0 h0 τ
    have hU0 : ‖boxMeanSymbol n p‖ ≤ BU := by
      simpa using norm_boxMeanSymbol_le (n := n) (q := p) (m := 0) (Cu := Cu)
        (fun σ ↦ by simpa using hu0 σ)
    have hU0' : ‖boxMeanSymbol n (-p)‖ ≤ BU := by
      simpa using norm_boxMeanSymbol_le (n := n) (q := -p) (m := 0) (Cu := Cu)
        (fun σ ↦ by simpa using hu0' σ)
    have hV0 : ∀ τ, ‖pathMeanSymbol n (-p τ)‖ ≤ Cv := fun τ ↦
      (norm_pathMeanSymbol_neg_le hn (p τ)).trans
        (mul_le_mul (hexp _ (hpi' τ)) (hu0' τ) (norm_nonneg _) he)
    have hρ : ∀ τ, ‖coarseDiffSymbol (p τ)‖ ≤ Bρ ∧ ‖coarseDiffSymbol (-p τ)‖ ≤ Bρ := by
      intro τ
      have h1 : Real.exp |(p τ).im| ≤ Real.exp 1 := Real.exp_le_exp.2 (by linarith [hpi' τ])
      refine ⟨(norm_coarseDiffSymbol_le _).trans (by linarith),
        (norm_coarseDiffSymbol_le _).trans ?_⟩
      rw [Complex.neg_im, abs_neg]
      linarith
    have hΛ : ‖lineFormSymbol n p μ ν‖ ≤ L :=
      (norm_lineFormSymbol_le hc hBρ hN hP.1 hDn hU0 hU0' hρ μ ν).trans (le_add_of_nonneg_right hLω)
    have hω : ‖lineGaugeSymbol n p ν‖ ≤ L :=
      (norm_lineGaugeSymbol_le hc hBρ hN hG.1 hP.1 hDn hU0 hU0' (fun τ ↦ (hρ τ).2) ν).trans
        (le_add_of_nonneg_left hLΛ)
    have hz : ‖fineDiffSymbol n (aliasPoint p 0 α) * lineLandauSymbol n p 0 μ ν‖ ≤ Cd * H0 := by
      rw [norm_mul, aliasPoint_zero]
      exact mul_le_mul (hd0 α) (norm_lineLandauSymbol_zero_le hc hBU hCv hCd hBρ hN hG.1 hP.1 hDn
        hX hY hU0 hU0' hV0 hd0 (fun τ ↦ (hρ τ).2) hu0 hu0' μ ν) (norm_nonneg _) hCd
    have hmb : ∀ m ∈ nonzeroAliases (ι := ι) n,
        ‖fineDiffSymbol n (aliasPoint p m α) * lineLandauSymbol n p m μ ν‖ ≤
          Ch * ∏ σ, max 1 |(m σ : ℝ)| ^ (-b) := by
      intro m hm
      obtain ⟨hm0, hmb⟩ := mem_erase.1 hm
      refine norm_fineDiffSymbol_mul_lineLandauSymbol_le hm0 hCu hCv hCd hcD hL (hu' m hmb)
        (fun σ ↦ ?_) (hdd m hmb) (hDm m hm) hΛ hω
      rw [hCv_def, mul_div_assoc]
      exact (norm_pathMeanSymbol_neg_le hn _).trans (mul_le_mul
        (hexp _ (by rw [aliasPoint_im]; exact hpi' σ)) (hu' m hmb σ) (norm_nonneg _) he)
    exact norm_sum_blockOffsets_cexp_mul_le hn0 hr hpi' hb hCh hz hmb
  · intro hrZ σ hσ
    obtain ⟨hp'r, hp'i, hσ1, hσ2⟩ := update_add_two_pi_mem_strip hδπ hpr hpi hσ
    obtain ⟨-, -, -, -, hD0', -, -, -, -, -, -⟩ := hstrip n hn _ hp'r hp'i
    obtain ⟨-, hN', hG', hP'⟩ := reg _ hp'r hp'i
    exact lineLandauDiffKernelSymbol_update_add_two_pi hNreg hGreg hPreg hn hrZ (hD0 σ hσ1)
      (hD0' σ hσ2) hN' hG' hP' α μ ν

/-- **The derivative kernel symbol along one coordinate through a real base point**: the form of
`exists_lineLandauDiffKernelSymbol_strip` used for the contour shift. -/
theorem exists_lineLandauDiffKernelSymbol_update_strip :
    ∃ κ > 0, ∃ δ > 0, ∃ M : ℝ, ∀ n : ℕ, n ≠ 0 → ∀ r : ι → ℝ, (∀ σ, |r σ| ≤ 1 / 2) →
      (∀ σ, ∃ k : ℤ, (n : ℝ) * r σ = k) → ∀ α μ ν σ : ι, ∀ p : ι → ℝ, (∀ τ, |p τ| ≤ π) →
        (∀ z : ℂ, |z.re| ≤ π + δ → |z.im| ≤ κ →
          DifferentiableAt ℂ
            (fun w ↦ lineLandauDiffKernelSymbol n (update (fun τ ↦ (p τ : ℂ)) σ w) r α μ ν) z ∧
          ‖lineLandauDiffKernelSymbol n (update (fun τ ↦ (p τ : ℂ)) σ z) r α μ ν‖ ≤ M) ∧
        ∀ z : ℂ, |z.re + π| ≤ δ → |z.im| ≤ κ →
          lineLandauDiffKernelSymbol n (update (fun τ ↦ (p τ : ℂ)) σ (z + 2 * π)) r α μ ν =
            lineLandauDiffKernelSymbol n (update (fun τ ↦ (p τ : ℂ)) σ z) r α μ ν := by
  obtain ⟨κ, hκ, δ, hδ, M, hK⟩ := exists_lineLandauDiffKernelSymbol_strip ι
  refine ⟨κ, hκ, δ, hδ, M, fun n hn r hr hrZ α μ ν σ p hp ↦ ?_⟩
  have hq : ∀ z : ℂ, |z.re| ≤ π + δ → |z.im| ≤ κ → ∀ τ,
      |(update (fun τ ↦ (p τ : ℂ)) σ z τ).re| ≤ π + δ ∧
        |(update (fun τ ↦ (p τ : ℂ)) σ z τ).im| ≤ κ := by
    intro z hzr hzi τ
    by_cases hτ : τ = σ
    · rw [hτ, update_self]; exact ⟨hzr, hzi⟩
    · rw [update_of_ne hτ, Complex.ofReal_re, Complex.ofReal_im, abs_zero]
      exact ⟨by linarith [hp τ], hκ.le⟩
  refine ⟨fun z hzr hzi ↦ ?_, fun z hzr hzi ↦ ?_⟩
  · obtain ⟨hdiff, hbd, -⟩ :=
      hK n hn r hr α μ ν _ (fun τ ↦ (hq z hzr hzi τ).1) (fun τ ↦ (hq z hzr hzi τ).2)
    exact ⟨hdiff.comp z (hasFDerivAt_update (fun τ ↦ (p τ : ℂ)) (i := σ) z).differentiableAt,
      hbd⟩
  · have hzr' : |z.re| ≤ π + δ := by
      have := abs_le.1 hzr
      rw [abs_le]; constructor <;> linarith [Real.pi_pos]
    obtain ⟨-, -, hseam⟩ :=
      hK n hn r hr α μ ν _ (fun τ ↦ (hq z hzr' hzi τ).1) (fun τ ↦ (hq z hzr' hzi τ).2)
    have := hseam hrZ σ (by rw [update_self]; exact hzr)
    rwa [update_self, update_idem] at this

end StripPackage

end LatticeGauge.Abelian
