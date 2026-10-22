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

For odd block side `n`, the symbols of `GibbsMeasure.Model.LatticeGauge.Abelian.LineSymbol`
satisfy bounds uniform in `n` (`d = #ι`, `⟨k⟩ = max 1 |k|`, `β = 1 + 2 / (d + 1)`).

* **One direction.** `lineMeanSymbol_mul_fineSineSymbol`: `u(s) s_n(s) = 2 sin (s / 2)`;
  `fineDiffSymbol_eq`: `d(s) = i e^{i s / 2n} s_n(s)`; the `2π n`-periodicity of `u`, `d`, `V`,
  `s_n²`; on strips `norm_lineMeanSymbol_le` (`|u(s)| ≤ e^{|Im s| / 2}`),
  `re_fineSineSymbol_sq_ge` (`Re s_n(s)² ≥ a² (Re s)² - 4 (Im s)²`), `norm_fineDiffSymbol_le`,
  `norm_pathMeanSymbol_neg_le`, `norm_coarseDiffSymbol_le`.
* **Real positivity** on the real cube `|p_σ| ≤ π`, in the order of `ComplexOrder` (the symbols
  are real there): `u(p_σ) ≥ 2/π` (`le_lineMeanSymbol`), `D(q_m) > 0` for the nonzero aliases
  (`fineLapSymbol_aliasPoint_pos`), `N_μ ≥ (2/π)^{2d+2}` (`le_aliasN`), `N_G ≥ (2/π)^{2d}`
  (`le_aliasNG`), `Π ≥ (2/π)^{(2d+2)d}` (`le_aliasPi`, by the `Π` identity when `D_0 ≠ 0`), and
  `D_0 > 0` for `p ≠ 0` (`fineLapSymbol_ofReal_pos_of_ne_zero`).
* **Alias bounds** on `|Re p_σ| ≤ 5π/4`, `|Im p_σ| ≤ 1/2`: `|u(q_{m,σ})| ≤ C / ⟨m_σ⟩`
  (`norm_lineMeanSymbol_aliasPoint_le`), `|d(q_{m,σ})| ≤ C ⟨m_σ⟩`
  (`norm_fineDiffSymbol_aliasPoint_le`), and `Re D(q_m) ≥ c |m|²` for `m ≠ 0` when `|Im p|` is
  small (`re_fineLapSymbol_aliasPoint_ge`). The alias sums are dominated by the summable product
  weights `∏_σ ⟨m_σ⟩^{-β}` (`sum_prod_max_one_abs_rpow_le`, `prod_inv_div_sum_sq_le`,
  `mul_prod_inv_div_sum_sq_sq_le`), whence `exists_rectangle_bounds`:
  `|X_μ|, |Y|, |D_0|, |N_μ|, |N_G|, |Π| ≤ B`.
* **The strip of fixed width.** `exists_strip_bounds`: `c ≤ |N_μ|, |N_G|, |Π|` on
  `|Re p_σ| ≤ π + δ`, `|Im p_σ| ≤ κ`, carried from the real cube by Schwarz's lemma on polydiscs
  (`half_le_norm_of_le_norm_ofReal`). Holomorphy where the nonzero aliases have `D ≠ 0` and
  `N_μ, N_G, Π ≠ 0` (`differentiableAt_aliasN`, …, `differentiableAt_lineLandauKernelSymbol`);
  bounds `norm_lineFormSymbol_le`, `norm_lineGaugeSymbol_le`, `norm_lineLandauSymbol_zero_le`,
  `norm_lineLandauSymbol_le` (`|h(p, m)| ≤ C ∏_σ ⟨m_σ⟩^{-β}`), `norm_lineLandauKernelSymbol_le`.
* **Periodicity across the seam.** The all-alias forms `N_μ / D_0 = ∑_m U² u_μ² / D`
  (`aliasN_div_fineLapSymbol`), `N_G / D_0² = ∑_m U² / D²` (`aliasNG_div_fineLapSymbol_sq`),
  `Λ = δ / E_μ - ρ_μ ρ*_ν ∏ E / (E_μ E_ν r)` (`lineFormSymbol_eq_div`) and
  `ω_ν = ρ*_ν ∏ E / (E_ν G r)` (`lineGaugeSymbol_eq_div`). Shifting `p_σ` by `2π` permutes the
  alias box modulo `n` (`sum_blockOffsets_update_add_one`) and the summands are `2π n`-periodic
  in the alias point, so `Λ`, `ω` and (for `n r ∈ ℤ^ι`) the kernel symbol `K` are `2π`-periodic
  wherever `D_0, N_μ, N_G, Π ≠ 0` at both ends (`lineFormSymbol_update_add_two_pi`,
  `lineGaugeSymbol_update_add_two_pi`, `lineLandauKernelSymbol_update_add_two_pi`).

## Main results

* `exists_lineLandauKernelSymbol_strip`: there are `κ, δ > 0`, `M` such that for every odd `n`,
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

/-- `u(s) s_n(s) = 2 sin (s / 2)` for odd `n`: the segment mean is the ratio of the coarse and
the fine sine. -/
theorem lineMeanSymbol_mul_fineSineSymbol (hn : Odd n) (s : ℂ) :
    lineMeanSymbol n s * fineSineSymbol n s = 2 * Complex.sin (s / 2) := by
  obtain ⟨h, rfl⟩ := hn
  have : NeZero (2 * h + 1) := ⟨by omega⟩
  have key := lineMeanSymbol_mul_sub (n := 2 * h + 1) s
  rw [show (2 * h + 1) / 2 = h by omega] at key
  have hN0 : (2 * h + 1 : ℂ) ≠ 0 := by
    have : ((2 * h + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
    push_cast at this; exact this
  rw [fineSineSymbol]
  push_cast at key ⊢
  set u := lineMeanSymbol (2 * h + 1) s
  set e1 := cexp (I * s / (2 * (2 * h + 1)))
  set e2 := cexp (I * s / 2)
  have he1 : e1 ≠ 0 := Complex.exp_ne_zero _
  have he2 : e2 ≠ 0 := Complex.exp_ne_zero _
  have h1 : cexp (I * s / (2 * h + 1)) = e1 ^ 2 := by
    rw [← Complex.exp_nat_mul]; congr 1; push_cast; field_simp
  have h2 : cexp (I * s * ((2 * h + 1) - (h : ℕ)) / (2 * h + 1)) = e2 * e1 := by
    rw [← Complex.exp_add]; congr 1; field_simp; ring
  have h3 : cexp (I * s * (0 - (h : ℕ)) / (2 * h + 1)) = e1 / e2 := by
    rw [← Complex.exp_sub]; congr 1; field_simp; ring
  have hs1 : Complex.sin (s / (2 * (2 * h + 1))) = (e1⁻¹ - e1) * I / 2 := by
    have a1 : -(s / (2 * (2 * h + 1))) * I = -(I * s / (2 * (2 * h + 1))) := by ring
    have a2 : s / (2 * (2 * h + 1)) * I = I * s / (2 * (2 * h + 1)) := by ring
    rw [Complex.sin, a1, a2, Complex.exp_neg]
  have hs2 : Complex.sin (s / 2) = (e2⁻¹ - e2) * I / 2 := by
    have a1 : -(s / 2) * I = -(I * s / 2) := by ring
    have a2 : s / 2 * I = I * s / 2 := by ring
    rw [Complex.sin, a1, a2, Complex.exp_neg]
  rw [h1, h2, h3] at key
  rw [hs1, hs2, ← sub_eq_zero]
  have : u * (2 * (2 * h + 1) * ((e1⁻¹ - e1) * I / 2)) - 2 * ((e2⁻¹ - e2) * I / 2) =
      -I * e2 * ((2 * h + 1) * u * (e1 ^ 2 - 1) - (e2 * e1 - e1 / e2)) / (e1 * e2) := by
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

/-- `u` is real on the real axis for odd `n`. -/
theorem lineMeanSymbol_ofReal_im (hn : Odd n) (x : ℝ) : (lineMeanSymbol n x).im = 0 := by
  have : NeZero n := ⟨hn.pos.ne'⟩
  have h := conj_lineMeanSymbol (n := n) (x : ℂ)
  rw [Complex.conj_ofReal, lineMeanSymbol_neg hn] at h
  exact Complex.conj_eq_iff_im.1 h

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

/-- On `[-π, π]`, `u ≥ 2 / π`. -/
theorem two_div_pi_le_re_lineMeanSymbol (hn : Odd n) {x : ℝ} (hx : |x| ≤ π) :
    2 / π ≤ (lineMeanSymbol n x).re := by
  have hn0 : n ≠ 0 := hn.pos.ne'
  have : NeZero n := ⟨hn0⟩
  wlog hx0 : 0 ≤ x generalizing x
  · have := this (x := -x) (by rwa [abs_neg]) (by linarith)
    rwa [Complex.ofReal_neg, lineMeanSymbol_neg hn] at this
  rcases hx0.eq_or_lt with rfl | hxpos
  · rw [Complex.ofReal_zero, lineMeanSymbol_zero hn0, Complex.one_re,
      div_le_one Real.pi_pos]
    linarith [Real.pi_gt_three]
  have hnR : (0 : ℝ) < n := Nat.cast_pos.2 hn.pos
  have hxπ : x ≤ π := (le_abs_self x).trans hx
  have hre : lineMeanSymbol n x = ((lineMeanSymbol n x).re : ℂ) :=
    Complex.ext (by simp) (by simp [lineMeanSymbol_ofReal_im hn])
  have key := lineMeanSymbol_mul_fineSineSymbol hn (x : ℂ)
  rw [hre, fineSineSymbol_ofReal] at key
  have key' : (lineMeanSymbol n x).re * (2 * n * Real.sin (x / (2 * n))) =
      2 * Real.sin (x / 2) := by exact_mod_cast key
  have hy0 : 0 < x / (2 * n) := by positivity
  have hyx : 2 * n * (x / (2 * n)) = x := by field_simp
  have hsin : 0 < Real.sin (x / (2 * n)) := by
    refine Real.sin_pos_of_pos_of_lt_pi hy0 ?_
    rw [div_lt_iff₀ (by positivity)]
    have : (1 : ℝ) ≤ n := Nat.one_le_cast.2 hn.pos
    nlinarith [Real.pi_pos]
  have hsle : 2 * n * Real.sin (x / (2 * n)) ≤ x := by
    calc 2 * n * Real.sin (x / (2 * n)) ≤ 2 * n * (x / (2 * n)) :=
          mul_le_mul_of_nonneg_left (Real.sin_le hy0.le) (by positivity)
      _ = x := hyx
  have hjordan : 2 / π * (x / 2) ≤ Real.sin (x / 2) :=
    Real.mul_le_sin (by positivity) (by linarith)
  refine le_of_mul_le_mul_right (a := 2 * n * Real.sin (x / (2 * n))) ?_ (by positivity)
  rw [key']
  calc 2 / π * (2 * n * Real.sin (x / (2 * n))) ≤ 2 / π * x :=
        mul_le_mul_of_nonneg_left hsle (by positivity)
    _ = 2 * (2 / π * (x / 2)) := by ring
    _ ≤ 2 * Real.sin (x / 2) := by linarith

/-- On `[-π, π]`, `u ≥ 2 / π` in the order of `ℂ` (`u` is real there). -/
theorem le_lineMeanSymbol (hn : Odd n) {x : ℝ} (hx : |x| ≤ π) :
    ((2 / π : ℝ) : ℂ) ≤ lineMeanSymbol n x :=
  Complex.le_def.2 ⟨by simpa using two_div_pi_le_re_lineMeanSymbol hn hx,
    by simp [lineMeanSymbol_ofReal_im hn]⟩

end OneDirection

/-- A real complex number has a nonnegative square. -/
theorem _root_.Complex.sq_nonneg_of_im_eq_zero {z : ℂ} (hz : z.im = 0) : 0 ≤ z ^ 2 := by
  have : z = (z.re : ℂ) := Complex.ext (by simp) (by simp [hz])
  rw [this, ← Complex.ofReal_pow]
  exact Complex.zero_le_real.2 (sq_nonneg _)

/-! ### Real positivity on the real cube -/

section RealPositivity

variable {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [Fintype ι] [DecidableEq ι] in
theorem aliasPoint_ofReal (p : ι → ℝ) (m : ι → ℤ) :
    aliasPoint (fun σ ↦ (p σ : ℂ)) m = fun σ ↦ ((p σ + 2 * π * m σ : ℝ) : ℂ) := by
  funext σ; simp [aliasPoint]

omit [DecidableEq ι] in
theorem boxMeanSymbol_ofReal_im (hn : Odd n) (q : ι → ℝ) :
    (boxMeanSymbol n (fun σ ↦ (q σ : ℂ))).im = 0 := by
  have : boxMeanSymbol n (fun σ ↦ (q σ : ℂ)) = ((∏ σ, (lineMeanSymbol n (q σ)).re : ℝ) : ℂ) := by
    rw [boxMeanSymbol, Complex.ofReal_prod]
    exact prod_congr rfl fun σ _ ↦ Complex.ext (by simp) (by simp [lineMeanSymbol_ofReal_im hn])
  rw [this, Complex.ofReal_im]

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

/-- A nonzero alias of a point of the real cube has a coordinate `0 < |q_σ| < 2π n`. -/
theorem exists_aliasPoint_ofReal (hn : Odd n) {p : ι → ℝ} (hp : ∀ σ, |p σ| ≤ π) {m : ι → ℤ}
    (hm : m ∈ nonzeroAliases (ι := ι) n) :
    ∃ σ, p σ + 2 * π * m σ ≠ 0 ∧ |p σ + 2 * π * m σ| < 2 * π * n := by
  obtain ⟨hm0, hmb⟩ := Finset.mem_erase.1 hm
  obtain ⟨σ, hσ⟩ : ∃ σ, m σ ≠ 0 := by
    by_contra! h
    exact hm0 (funext h)
  obtain ⟨h, rfl⟩ := hn
  have hb := (mem_blockOffsets.1 hmb σ)
  rw [show (2 * h + 1) / 2 = h by omega] at hb
  have hlo : -(h : ℝ) ≤ m σ := by exact_mod_cast hb.1
  have hhi : (m σ : ℝ) ≤ h := by
    have : m σ ≤ h := by push_cast at hb; omega
    exact_mod_cast this
  have hpσ := abs_le.1 (hp σ)
  refine ⟨σ, ?_, ?_⟩
  · rcases lt_or_gt_of_ne hσ with hneg | hpos
    · have : (m σ : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hneg
      nlinarith [Real.pi_pos]
    · have : (1 : ℝ) ≤ m σ := by exact_mod_cast hpos
      nlinarith [Real.pi_pos]
  · rw [abs_lt]
    push_cast
    constructor <;> nlinarith [Real.pi_pos]

/-- **`D(q_m) > 0`** for the nonzero aliases of a point of the real cube. -/
theorem fineLapSymbol_aliasPoint_pos (hn : Odd n) {p : ι → ℝ} (hp : ∀ σ, |p σ| ≤ π)
    {m : ι → ℤ} (hm : m ∈ nonzeroAliases (ι := ι) n) :
    0 < fineLapSymbol n (aliasPoint (fun σ ↦ (p σ : ℂ)) m) := by
  obtain ⟨σ, h0, hlt⟩ := exists_aliasPoint_ofReal hn hp hm
  rw [aliasPoint_ofReal]
  exact fineLapSymbol_ofReal_pos (q := fun σ ↦ p σ + 2 * π * m σ) hn.pos.ne' h0 hlt

omit [DecidableEq ι] in
/-- **`D_0 > 0`** at a nonzero point of the real cube. -/
theorem fineLapSymbol_ofReal_pos_of_ne_zero (hn : Odd n) {p : ι → ℝ} (hp : ∀ σ, |p σ| ≤ π)
    (hp0 : p ≠ 0) :
    0 < fineLapSymbol n (fun σ ↦ (p σ : ℂ)) := by
  obtain ⟨σ, hσ⟩ : ∃ σ, p σ ≠ 0 := by
    by_contra! h
    exact hp0 (funext h)
  have hnR : (1 : ℝ) ≤ n := Nat.one_le_cast.2 hn.pos
  refine fineLapSymbol_ofReal_pos hn.pos.ne' hσ ((hp σ).trans_lt ?_)
  nlinarith [Real.pi_pos]

theorem aliasX_nonneg (hn : Odd n) {p : ι → ℝ} (hp : ∀ σ, |p σ| ≤ π) (μ : ι) :
    0 ≤ aliasX n (fun σ ↦ (p σ : ℂ)) μ := by
  refine sum_nonneg fun m hm ↦ div_nonneg (mul_nonneg ?_ ?_)
    (fineLapSymbol_aliasPoint_pos hn hp hm).le
  · rw [aliasPoint_ofReal]
    exact Complex.sq_nonneg_of_im_eq_zero (boxMeanSymbol_ofReal_im hn _)
  · rw [aliasPoint_ofReal]
    exact Complex.sq_nonneg_of_im_eq_zero (lineMeanSymbol_ofReal_im hn _)

theorem aliasY_nonneg (hn : Odd n) {p : ι → ℝ} (hp : ∀ σ, |p σ| ≤ π) :
    0 ≤ aliasY n (fun σ ↦ (p σ : ℂ)) := by
  refine sum_nonneg fun m hm ↦ div_nonneg ?_
    (pow_pos (fineLapSymbol_aliasPoint_pos hn hp hm) 2).le
  rw [aliasPoint_ofReal]
  exact Complex.sq_nonneg_of_im_eq_zero (boxMeanSymbol_ofReal_im hn _)

omit [DecidableEq ι] in
/-- `U_0 ≥ (2 / π)^d` on the real cube. -/
theorem le_boxMeanSymbol (hn : Odd n) {p : ι → ℝ} (hp : ∀ σ, |p σ| ≤ π) :
    ((2 / π : ℝ) : ℂ) ^ Fintype.card ι ≤ boxMeanSymbol n (fun σ ↦ (p σ : ℂ)) := by
  have h0 : (0 : ℂ) ≤ ((2 / π : ℝ) : ℂ) := Complex.zero_le_real.2 (by positivity)
  rw [← card_univ, ← prod_const, boxMeanSymbol]
  exact Finset.prod_le_prod₀ (fun _ _ ↦ h0) fun σ _ ↦ le_lineMeanSymbol hn (hp σ)

/-- **`N_μ ≥ (2 / π)^{2d + 2}`** on the real cube. -/
theorem le_aliasN (hn : Odd n) {p : ι → ℝ} (hp : ∀ σ, |p σ| ≤ π) (μ : ι) :
    ((2 / π : ℝ) : ℂ) ^ (2 * Fintype.card ι + 2) ≤ aliasN n (fun σ ↦ (p σ : ℂ)) μ := by
  have h0 : (0 : ℂ) ≤ ((2 / π : ℝ) : ℂ) := Complex.zero_le_real.2 (by positivity)
  have hU := pow_le_pow_left₀ (pow_nonneg h0 _) (le_boxMeanSymbol hn hp) 2
  have hu := pow_le_pow_left₀ h0 (le_lineMeanSymbol hn (hp μ)) 2
  rw [aliasN]
  refine le_add_of_le_of_nonneg ?_
    (mul_nonneg (fineLapSymbol_ofReal_nonneg p) (aliasX_nonneg hn hp μ))
  calc ((2 / π : ℝ) : ℂ) ^ (2 * Fintype.card ι + 2)
      = (((2 / π : ℝ) : ℂ) ^ Fintype.card ι) ^ 2 * ((2 / π : ℝ) : ℂ) ^ 2 := by ring
    _ ≤ _ := mul_le_mul hU hu (pow_nonneg h0 _) ((pow_nonneg (pow_nonneg h0 _) _).trans hU)

/-- **`N_G ≥ (2 / π)^{2d}`** on the real cube. -/
theorem le_aliasNG (hn : Odd n) {p : ι → ℝ} (hp : ∀ σ, |p σ| ≤ π) :
    ((2 / π : ℝ) : ℂ) ^ (2 * Fintype.card ι) ≤ aliasNG n (fun σ ↦ (p σ : ℂ)) := by
  have h0 : (0 : ℂ) ≤ ((2 / π : ℝ) : ℂ) := Complex.zero_le_real.2 (by positivity)
  have hU := pow_le_pow_left₀ (pow_nonneg h0 _) (le_boxMeanSymbol hn hp) 2
  rw [aliasNG, mul_comm 2, pow_mul]
  exact le_add_of_le_of_nonneg hU (mul_nonneg
    (pow_nonneg (fineLapSymbol_ofReal_nonneg p) 2) (aliasY_nonneg hn hp))

/-- **`Π ≥ (2 / π)^{(2d + 2) d}`** on the real cube: at `D_0 = 0`, `Π = ∏ N`; otherwise by the
`Π` identity `D_0 Π = U_0² ∑_μ u_μ² s_μ² ∏_{ν ≠ μ} N_ν`. -/
theorem le_aliasPi (hn : Odd n) {p : ι → ℝ} (hp : ∀ σ, |p σ| ≤ π) :
    ((2 / π : ℝ) : ℂ) ^ ((2 * Fintype.card ι + 2) * Fintype.card ι) ≤
      aliasPi n (fun σ ↦ (p σ : ℂ)) := by
  set p' : ι → ℂ := fun σ ↦ (p σ : ℂ) with hp'
  set a : ℂ := ((2 / π : ℝ) : ℂ)
  set A : ℂ := a ^ (2 * Fintype.card ι + 2) with hA
  have h0 : (0 : ℂ) ≤ a := Complex.zero_le_real.2 (by positivity)
  have hA0 : 0 ≤ A := pow_nonneg h0 _
  have hN : ∀ μ, A ≤ aliasN n p' μ := le_aliasN hn hp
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
  have key := boxMeanSymbol_sq_mul_sum_eq (n := n) p'
  -- termwise lower bound of the `Π` identity
  have hterm : ∀ μ, a ^ 2 * A ^ (Fintype.card ι - 1) * fineSineSymbol n (p' μ) ^ 2 ≤
      lineMeanSymbol n (p' μ) ^ 2 * fineSineSymbol n (p' μ) ^ 2 *
        ∏ ν ∈ univ.erase μ, aliasN n p' ν := fun μ ↦ by
    have hu := pow_le_pow_left₀ h0 (le_lineMeanSymbol hn (hp μ)) 2
    have hP : A ^ (Fintype.card ι - 1) ≤ ∏ ν ∈ univ.erase μ, aliasN n p' ν := by
      rw [← card_univ, ← card_erase_of_mem (mem_univ μ), ← prod_const]
      exact Finset.prod_le_prod₀ (fun _ _ ↦ hA0) fun ν _ ↦ hN ν
    calc a ^ 2 * A ^ (Fintype.card ι - 1) * fineSineSymbol n (p' μ) ^ 2
        = a ^ 2 * fineSineSymbol n (p' μ) ^ 2 * A ^ (Fintype.card ι - 1) := by ring
      _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_right hu (hs μ)) hP (pow_nonneg hA0 _)
          (mul_nonneg ((pow_nonneg h0 2).trans hu) (hs μ))
  have hsum : a ^ 2 * A ^ (Fintype.card ι - 1) * fineLapSymbol n p' ≤
      ∑ μ, lineMeanSymbol n (p' μ) ^ 2 * fineSineSymbol n (p' μ) ^ 2 *
        ∏ ν ∈ univ.erase μ, aliasN n p' ν := by
    rw [fineLapSymbol, mul_sum]
    exact sum_le_sum fun μ _ ↦ hterm μ
  have hU := pow_le_pow_left₀ (pow_nonneg h0 _) (le_boxMeanSymbol hn hp) 2
  have hlow : A ^ Fintype.card ι * fineLapSymbol n p' ≤ fineLapSymbol n p' * aliasPi n p' := by
    rw [← key]
    have hid : A ^ Fintype.card ι * fineLapSymbol n p' =
        (a ^ Fintype.card ι) ^ 2 * (a ^ 2 * A ^ (Fintype.card ι - 1) * fineLapSymbol n p') := by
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

theorem aliasN_ofReal_ne_zero (hn : Odd n) {p : ι → ℝ} (hp : ∀ σ, |p σ| ≤ π) (μ : ι) :
    aliasN n (fun σ ↦ (p σ : ℂ)) μ ≠ 0 :=
  (lt_of_lt_of_le (pow_pos (Complex.zero_lt_real.2 (by positivity)) _) (le_aliasN hn hp μ)).ne'

theorem aliasNG_ofReal_ne_zero (hn : Odd n) {p : ι → ℝ} (hp : ∀ σ, |p σ| ≤ π) :
    aliasNG n (fun σ ↦ (p σ : ℂ)) ≠ 0 :=
  (lt_of_lt_of_le (pow_pos (Complex.zero_lt_real.2 (by positivity)) _) (le_aliasNG hn hp)).ne'

theorem aliasPi_ofReal_ne_zero (hn : Odd n) {p : ι → ℝ} (hp : ∀ σ, |p σ| ≤ π) :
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

/-- `‖u(s)‖ ‖s_n(s)‖ ≤ 2 e^{|Im s| / 2}`. -/
theorem norm_lineMeanSymbol_mul_norm_fineSineSymbol_le (hn : Odd n) (s : ℂ) :
    ‖lineMeanSymbol n s‖ * ‖fineSineSymbol n s‖ ≤ 2 * Real.exp (|s.im| / 2) := by
  rw [← norm_mul, lineMeanSymbol_mul_fineSineSymbol hn, norm_mul, Complex.norm_two]
  gcongr
  refine (Complex.norm_sin_le_exp_abs_im _).trans_eq ?_
  congr 1
  simp [abs_div]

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

/-- `Re s_n(s)² ≥ a² (Re s)² - 4 (Im s)²` when `|Re s| ≤ 2 n θ`, `|Im s| ≤ 2 n`. -/
theorem re_fineSineSymbol_sq_ge (hn : n ≠ 0) {a θ : ℝ} (ha0 : 0 ≤ a)
    (ha : ∀ x, 0 ≤ x → x ≤ θ → a * x ≤ Real.sin x) {s : ℂ} (hs : |s.re| ≤ 2 * n * θ)
    (hsi : |s.im| ≤ 2 * n) :
    a ^ 2 * s.re ^ 2 - 4 * s.im ^ 2 ≤ (fineSineSymbol n s ^ 2).re := by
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
  have hsinh : |Real.sinh z.im| ≤ 2 * |z.im| := Real.abs_sinh_le_two_mul_abs (by
    rw [hzi, abs_div, abs_of_pos h2n, div_le_iff₀ h2n]; linarith)
  have h1 : a ^ 2 * z.re ^ 2 ≤ Real.sin z.re ^ 2 := by
    have := pow_le_pow_left₀ (by positivity) hsin 2
    rwa [mul_pow, sq_abs, sq_abs] at this
  have h2 : Real.sinh z.im ^ 2 ≤ 4 * z.im ^ 2 := by
    have := pow_le_pow_left₀ (abs_nonneg _) hsinh 2
    rw [mul_pow, sq_abs, sq_abs] at this
    linarith
  have h3 := Complex.sin_sq_sub_sinh_sq_le_re_sin_sq z
  calc a ^ 2 * s.re ^ 2 - 4 * s.im ^ 2 = 4 * n ^ 2 * (a ^ 2 * z.re ^ 2 - 4 * z.im ^ 2) := by
        rw [hzr, hzi]; field_simp; ring
    _ ≤ 4 * n ^ 2 * (Complex.sin z ^ 2).re :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)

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

/-- `‖V(-s)‖ ≤ e^{|Im s| / 2} ‖u(s)‖`. -/
theorem norm_pathMeanSymbol_neg_le (hn : Odd n) (s : ℂ) :
    ‖pathMeanSymbol n (-s)‖ ≤ Real.exp (|s.im| / 2) * ‖lineMeanSymbol n s‖ := by
  have : NeZero n := ⟨hn.pos.ne'⟩
  have hnR : (0 : ℝ) < n := Nat.cast_pos.2 hn.pos
  rw [pathMeanSymbol, norm_mul, lineMeanSymbol_neg hn]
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

theorem abs_le_of_mem_blockOffsets {h : ℕ} {m : ι → ℤ}
    (hm : m ∈ blockOffsets (ι := ι) (2 * h + 1)) (σ : ι) : |(m σ : ℝ)| ≤ h := by
  have hb := mem_blockOffsets.1 hm σ
  rw [show (2 * h + 1) / 2 = h by omega] at hb
  have h1 : -(h : ℤ) ≤ m σ := hb.1
  have h2 : m σ ≤ h := by push_cast at hb; omega
  exact abs_le.2 ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩

omit [Fintype ι] [DecidableEq ι] in
theorem abs_re_aliasPoint_le_add (p : ι → ℂ) (m : ι → ℤ) (σ : ι) :
    |(aliasPoint p m σ).re| ≤ |(p σ).re| + 2 * π * |(m σ : ℝ)| := by
  rw [aliasPoint_re]
  calc |(p σ).re + 2 * π * m σ| ≤ |(p σ).re| + |2 * π * m σ| := abs_add_le _ _
    _ = |(p σ).re| + 2 * π * |(m σ : ℝ)| := by
        rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * π)]

/-- The aliases of the rectangle `|Re p_σ| ≤ 5π/4` stay in `|Re q / 2n| ≤ 5π/8`. -/
theorem abs_re_aliasPoint_le {h : ℕ} {p : ι → ℂ} (hp : ∀ σ, |(p σ).re| ≤ 5 * π / 4)
    {m : ι → ℤ} (hm : m ∈ blockOffsets (ι := ι) (2 * h + 1)) (σ : ι) :
    |(aliasPoint p m σ).re| ≤ 2 * ((2 * h + 1 : ℕ) : ℝ) * (5 * π / 8) := by
  have h1 := abs_le_of_mem_blockOffsets hm σ
  have h2 := hp σ
  have h3 := abs_re_aliasPoint_le_add p m σ
  have h4 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 2 * π)
  have h5 := mul_nonneg Real.pi_pos.le (Nat.cast_nonneg (α := ℝ) h)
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

/-- **`|u(q_{m,σ})| ≤ C / ⟨m_σ⟩`** on the rectangle `|Re p| ≤ 5π/4`, `|Im p| ≤ 1/2`, for every
odd `n`, with `C = e (1 + 8 / (3π a))`, `a` a slope of `sin` on `[0, 5π/8]`. -/
theorem norm_lineMeanSymbol_aliasPoint_le {h : ℕ} {a : ℝ} (ha0 : 0 < a)
    (ha : ∀ x, 0 ≤ x → x ≤ 5 * π / 8 → a * x ≤ Real.sin x) {p : ι → ℂ}
    (hp : ∀ σ, |(p σ).re| ≤ 5 * π / 4) (hpi : ∀ σ, |(p σ).im| ≤ 1 / 2) {m : ι → ℤ}
    (hm : m ∈ blockOffsets (ι := ι) (2 * h + 1)) (σ : ι) :
    ‖lineMeanSymbol (2 * h + 1) (aliasPoint p m σ)‖ ≤
      Real.exp 1 * (1 + 8 / (3 * π * a)) / max 1 |(m σ : ℝ)| := by
  have hodd : Odd (2 * h + 1) := odd_two_mul_add_one h
  have hn0 : 2 * h + 1 ≠ 0 := by omega
  have him : |(aliasPoint p m σ).im| ≤ 1 / 2 := by rw [aliasPoint_im]; exact hpi σ
  have hu := (norm_lineMeanSymbol_le hn0 (aliasPoint p m σ)).trans
    (Real.exp_le_exp.2 (by linarith : |(aliasPoint p m σ).im| / 2 ≤ 1))
  by_cases hmσ : m σ = 0
  · rw [hmσ, Int.cast_zero, abs_zero, max_eq_left zero_le_one, div_one]
    exact hu.trans (le_mul_of_one_le_right (Real.exp_pos 1).le
      (le_add_of_nonneg_right (by positivity)))
  have h1 : (1 : ℝ) ≤ |(m σ : ℝ)| := by exact_mod_cast Int.one_le_abs hmσ
  rw [max_eq_right h1]
  have hus := norm_lineMeanSymbol_mul_norm_fineSineSymbol_le hodd (aliasPoint p m σ)
  have hs := mul_abs_re_le_norm_fineSineSymbol hn0 ha (abs_re_aliasPoint_le hp hm σ)
  have hr := mul_abs_le_abs_re_aliasPoint hp m hmσ
  have hL : 0 < a * (3 * π / 4 * |(m σ : ℝ)|) := by positivity
  have hsL : a * (3 * π / 4 * |(m σ : ℝ)|) ≤
      ‖fineSineSymbol (2 * h + 1) (aliasPoint p m σ)‖ :=
    (mul_le_mul_of_nonneg_left hr ha0.le).trans hs
  have hub : ‖lineMeanSymbol (2 * h + 1) (aliasPoint p m σ)‖ ≤
      2 * Real.exp 1 / (a * (3 * π / 4 * |(m σ : ℝ)|)) := by
    rw [le_div_iff₀ hL]
    calc _ ≤ ‖lineMeanSymbol (2 * h + 1) (aliasPoint p m σ)‖ *
          ‖fineSineSymbol (2 * h + 1) (aliasPoint p m σ)‖ :=
          mul_le_mul_of_nonneg_left hsL (norm_nonneg _)
      _ ≤ 2 * Real.exp (|(aliasPoint p m σ).im| / 2) := hus
      _ ≤ 2 * Real.exp 1 := by gcongr; linarith
  calc _ ≤ 2 * Real.exp 1 / (a * (3 * π / 4 * |(m σ : ℝ)|)) := hub
    _ = Real.exp 1 * (8 / (3 * π * a)) / |(m σ : ℝ)| := by field_simp; ring
    _ ≤ Real.exp 1 * (1 + 8 / (3 * π * a)) / |(m σ : ℝ)| := by gcongr; linarith

/-- **`|d(q_{m,σ})| ≤ C ⟨m_σ⟩`** on the rectangle, with `C = (4π + 1) e^{2π}`. -/
theorem norm_fineDiffSymbol_aliasPoint_le {h : ℕ} {p : ι → ℂ}
    (hp : ∀ σ, |(p σ).re| ≤ 5 * π / 4) (hpi : ∀ σ, |(p σ).im| ≤ 1 / 2) {m : ι → ℤ}
    (hm : m ∈ blockOffsets (ι := ι) (2 * h + 1)) (σ : ι) :
    ‖fineDiffSymbol (2 * h + 1) (aliasPoint p m σ)‖ ≤
      (4 * π + 1) * Real.exp (2 * π) * max 1 |(m σ : ℝ)| := by
  have hn0 : 2 * h + 1 ≠ 0 := by omega
  have hnR : (1 : ℝ) ≤ ((2 * h + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ 2 * h + 1)
  have hre := abs_re_aliasPoint_le hp hm σ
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
  have hq2 : ‖aliasPoint p m σ‖ / ((2 * h + 1 : ℕ) : ℝ) ≤ 2 * π := by
    rw [div_le_iff₀ (by positivity)]
    have := mul_le_mul_of_nonneg_left hnR Real.pi_pos.le
    nlinarith [Real.pi_gt_three]
  refine (norm_fineDiffSymbol_le hn0 _).trans ?_
  calc ‖aliasPoint p m σ‖ * Real.exp (‖aliasPoint p m σ‖ / ((2 * h + 1 : ℕ) : ℝ))
      ≤ (4 * π + 1) * max 1 |(m σ : ℝ)| * Real.exp (2 * π) := by gcongr
    _ = _ := by ring

/-- **`Re D(q_m) ≥ c |m|²`** for the nonzero aliases of the rectangle `|Re p| ≤ 5π/4`,
`|Im p| ≤ c'`, when `4 d c'² ≤ a² (3π/4)² / 2`; `c = a² (3π/4)² / 2`. -/
theorem re_fineLapSymbol_aliasPoint_ge {h : ℕ} {a c : ℝ} (ha0 : 0 ≤ a)
    (ha : ∀ x, 0 ≤ x → x ≤ 5 * π / 8 → a * x ≤ Real.sin x) {p : ι → ℂ}
    (hp : ∀ σ, |(p σ).re| ≤ 5 * π / 4) (hpi : ∀ σ, |(p σ).im| ≤ c) (hc : c ≤ 1 / 2)
    (hcd : 4 * Fintype.card ι * c ^ 2 ≤ a ^ 2 * (3 * π / 4) ^ 2 / 2) {m : ι → ℤ}
    (hm : m ∈ nonzeroAliases (ι := ι) (2 * h + 1)) :
    a ^ 2 * (3 * π / 4) ^ 2 / 2 * ∑ σ, (m σ : ℝ) ^ 2 ≤
      (fineLapSymbol (2 * h + 1) (aliasPoint p m)).re := by
  obtain ⟨hm0, hmb⟩ := Finset.mem_erase.1 hm
  have hn0 : 2 * h + 1 ≠ 0 := by omega
  have hnR : (1 : ℝ) ≤ ((2 * h + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ 2 * h + 1)
  have hterm : ∀ σ, a ^ 2 * (3 * π / 4) ^ 2 * (m σ : ℝ) ^ 2 - 4 * c ^ 2 ≤
      (fineSineSymbol (2 * h + 1) (aliasPoint p m σ) ^ 2).re := by
    intro σ
    have h1 := re_fineSineSymbol_sq_ge hn0 ha0 ha (abs_re_aliasPoint_le hp hmb σ) (by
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

/-- `(∏_σ ⟨m_σ⟩⁻¹) / |m|² ≤ ∏_σ ⟨m_σ⟩^{-β}`, `β = 1 + 2/(d+1)`, for `m ≠ 0`. -/
theorem prod_inv_div_sum_sq_le {m : ι → ℤ} (hm : m ≠ 0) :
    (∏ σ, (max 1 |(m σ : ℝ)|)⁻¹) / ∑ σ, (m σ : ℝ) ^ 2 ≤
      ∏ σ, max 1 |(m σ : ℝ)| ^ (-(1 + 2 / (Fintype.card ι + 1 : ℝ))) := by
  have hw : ∀ σ, 0 < max 1 |(m σ : ℝ)| := fun σ ↦ zero_lt_one.trans_le (le_max_left _ _)
  have hP : 0 < ∏ σ, max 1 |(m σ : ℝ)| ^ (2 / (Fintype.card ι + 1 : ℝ)) :=
    prod_pos fun σ _ ↦ Real.rpow_pos_of_pos (hw σ) _
  calc (∏ σ, (max 1 |(m σ : ℝ)|)⁻¹) / ∑ σ, (m σ : ℝ) ^ 2
      ≤ (∏ σ, (max 1 |(m σ : ℝ)|)⁻¹) /
          ∏ σ, max 1 |(m σ : ℝ)| ^ (2 / (Fintype.card ι + 1 : ℝ)) :=
        div_le_div_of_nonneg_left (prod_nonneg fun σ _ ↦ (inv_pos.2 (hw σ)).le) hP
          (prod_max_one_abs_rpow_le hm)
    _ = _ := by
        rw [← prod_div_distrib]
        exact prod_congr rfl fun σ _ ↦ inv_div_rpow_eq (hw σ)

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

theorem zero_mem_blockOffsets (hn : n ≠ 0) : (0 : ι → ℤ) ∈ blockOffsets (ι := ι) n := by
  rw [mem_blockOffsets]
  intro σ
  simp only [Pi.zero_apply]
  constructor <;> omega

/-- **`|X_μ| ≤ C^{2d+2} / c · (∑_k ⟨k⟩^{-β})^d`** from the alias bounds `|u(q_{m,σ})| ≤ C/⟨m_σ⟩`
and `Re D(q_m) ≥ c |m|²`. -/
theorem norm_aliasX_le {p : ι → ℂ} {Cu cD : ℝ} (hCu : 0 ≤ Cu) (hcD : 0 < cD)
    (hu : ∀ m ∈ blockOffsets (ι := ι) n, ∀ σ,
      ‖lineMeanSymbol n (aliasPoint p m σ)‖ ≤ Cu / max 1 |(m σ : ℝ)|)
    (hD : ∀ m ∈ nonzeroAliases (ι := ι) n,
      cD * ∑ σ, (m σ : ℝ) ^ 2 ≤ (fineLapSymbol n (aliasPoint p m)).re) (μ : ι) :
    ‖aliasX n p μ‖ ≤ Cu ^ (2 * Fintype.card ι + 2) / cD *
      (∑' k : ℤ, max 1 |(k : ℝ)| ^ (-(1 + 2 / (Fintype.card ι + 1 : ℝ)))) ^
        Fintype.card ι := by
  have hβ : 1 < 1 + 2 / (Fintype.card ι + 1 : ℝ) := by
    have : 0 < 2 / ((Fintype.card ι : ℝ) + 1) := by positivity
    linarith
  refine (norm_sum_le _ _).trans ?_
  calc ∑ m ∈ nonzeroAliases (ι := ι) n, ‖boxMeanSymbol n (aliasPoint p m) ^ 2 *
          lineMeanSymbol n (aliasPoint p m μ) ^ 2 / fineLapSymbol n (aliasPoint p m)‖
      ≤ ∑ m ∈ nonzeroAliases (ι := ι) n, Cu ^ (2 * Fintype.card ι + 2) / cD *
          ∏ σ, max 1 |(m σ : ℝ)| ^ (-(1 + 2 / (Fintype.card ι + 1 : ℝ))) := by
        refine sum_le_sum fun m hm ↦ ?_
        obtain ⟨hm0, hmb⟩ := mem_erase.1 hm
        have hU := norm_boxMeanSymbol_le (hu m hmb)
        have huμ : ‖lineMeanSymbol n (aliasPoint p m μ)‖ ≤ Cu :=
          (hu m hmb μ).trans (div_le_self hCu (le_max_left _ _))
        have hDm : cD ≤ ‖fineLapSymbol n (aliasPoint p m)‖ :=
          (le_mul_of_one_le_right hcD.le (one_le_sum_sq hm0)).trans
            ((hD m hm).trans (Complex.re_le_norm _))
        rw [norm_div, norm_mul, norm_pow, norm_pow]
        calc ‖boxMeanSymbol n (aliasPoint p m)‖ ^ 2 * ‖lineMeanSymbol n (aliasPoint p m μ)‖ ^ 2 /
              ‖fineLapSymbol n (aliasPoint p m)‖
            ≤ (Cu ^ Fintype.card ι * ∏ σ, (max 1 |(m σ : ℝ)|)⁻¹) ^ 2 * Cu ^ 2 / cD := by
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
    (hD : ∀ m ∈ nonzeroAliases (ι := ι) n,
      cD * ∑ σ, (m σ : ℝ) ^ 2 ≤ (fineLapSymbol n (aliasPoint p m)).re) :
    ‖aliasY n p‖ ≤ Cu ^ (2 * Fintype.card ι) / cD ^ 2 *
      (∑' k : ℤ, max 1 |(k : ℝ)| ^ (-(1 + 2 / (Fintype.card ι + 1 : ℝ)))) ^
        Fintype.card ι := by
  have hβ : 1 < 1 + 2 / (Fintype.card ι + 1 : ℝ) := by
    have : 0 < 2 / ((Fintype.card ι : ℝ) + 1) := by positivity
    linarith
  refine (norm_sum_le _ _).trans ?_
  calc ∑ m ∈ nonzeroAliases (ι := ι) n, ‖boxMeanSymbol n (aliasPoint p m) ^ 2 /
          fineLapSymbol n (aliasPoint p m) ^ 2‖
      ≤ ∑ m ∈ nonzeroAliases (ι := ι) n, Cu ^ (2 * Fintype.card ι) / cD ^ 2 *
          ∏ σ, max 1 |(m σ : ℝ)| ^ (-(1 + 2 / (Fintype.card ι + 1 : ℝ))) := by
        refine sum_le_sum fun m hm ↦ ?_
        obtain ⟨hm0, hmb⟩ := mem_erase.1 hm
        have hU := norm_boxMeanSymbol_le (hu m hmb)
        have hDm : cD ≤ ‖fineLapSymbol n (aliasPoint p m)‖ :=
          (le_mul_of_one_le_right hcD.le (one_le_sum_sq hm0)).trans
            ((hD m hm).trans (Complex.re_le_norm _))
        rw [norm_div, norm_pow, norm_pow]
        calc ‖boxMeanSymbol n (aliasPoint p m)‖ ^ 2 / ‖fineLapSymbol n (aliasPoint p m)‖ ^ 2
            ≤ (Cu ^ Fintype.card ι * ∏ σ, (max 1 |(m σ : ℝ)|)⁻¹) ^ 2 / cD ^ 2 := by gcongr
          _ = Cu ^ (2 * Fintype.card ι) / cD ^ 2 * (∏ σ, (max 1 |(m σ : ℝ)|)⁻¹) ^ 2 := by ring
          _ ≤ _ := by gcongr; exact prod_inv_sq_le m
    _ = Cu ^ (2 * Fintype.card ι) / cD ^ 2 * ∑ m ∈ nonzeroAliases (ι := ι) n,
          ∏ σ, max 1 |(m σ : ℝ)| ^ (-(1 + 2 / (Fintype.card ι + 1 : ℝ))) := by rw [mul_sum]
    _ ≤ _ := by gcongr; exact sum_prod_max_one_abs_rpow_le hβ _

omit [Fintype ι] in
theorem norm_aliasN_le [Fintype ι] {p : ι → ℂ} {BU Bu BD BX : ℝ} {μ : ι}
    (hU : ‖boxMeanSymbol n p‖ ≤ BU) (hu : ‖lineMeanSymbol n (p μ)‖ ≤ Bu)
    (hD : ‖fineLapSymbol n p‖ ≤ BD) (hX : ‖aliasX n p μ‖ ≤ BX) :
    ‖aliasN n p μ‖ ≤ BU ^ 2 * Bu ^ 2 + BD * BX := by
  have hBD : 0 ≤ BD := (norm_nonneg _).trans hD
  rw [aliasN]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_mul, norm_pow, norm_pow]
    exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hU 2)
      (pow_le_pow_left₀ (norm_nonneg _) hu 2) (by positivity) (by positivity)
  · rw [norm_mul]
    exact mul_le_mul hD hX (norm_nonneg _) hBD

theorem norm_aliasNG_le {p : ι → ℂ} {BU BD BY : ℝ} (hU : ‖boxMeanSymbol n p‖ ≤ BU)
    (hD : ‖fineLapSymbol n p‖ ≤ BD) (hY : ‖aliasY n p‖ ≤ BY) :
    ‖aliasNG n p‖ ≤ BU ^ 2 + BD ^ 2 * BY := by
  rw [aliasNG]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) hU 2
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

/-- A slope of `sin` on `[0, 5π/8]`. -/
theorem exists_sin_slope : ∃ a : ℝ, 0 < a ∧ ∀ x, 0 ≤ x → x ≤ 5 * π / 8 → a * x ≤ Real.sin x := by
  have hθ : 0 < 5 * π / 8 := by positivity
  have hθπ : 5 * π / 8 ≤ π := by linarith [Real.pi_pos]
  exact ⟨Real.sin (5 * π / 8) / (5 * π / 8),
    div_pos (Real.sin_pos_of_pos_of_lt_pi hθ (by linarith [Real.pi_pos])) hθ,
    fun x hx hx' ↦ Real.div_mul_le_sin hθ hθπ hx hx'⟩

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

variable (ι) in
/-- **Uniform bounds on a complex rectangle**, for every odd `n`: on `|Re p_τ| ≤ 5π/4`,
`|Im p_τ| ≤ c₂`, the alias bounds `|u(q_{m,σ})| ≤ C_u / ⟨m_σ⟩`, `|d(q_{m,σ})| ≤ C_d ⟨m_σ⟩`,
`Re D(q_m) ≥ c_D |m|²` (`m ≠ 0`), `Re D_0 ≥ c_D` when some `|Re p_σ| ≥ 3π/4`, and the bound `B`
for `X_μ, Y, D_0, N_μ, N_G, Π`. -/
theorem exists_rectangle_bounds :
    ∃ c₂ > 0, c₂ ≤ 1 / 2 ∧ ∃ Cu Cd cD B : ℝ, 0 ≤ Cu ∧ 0 ≤ Cd ∧ 0 < cD ∧ 0 ≤ B ∧
      ∀ n, Odd n → ∀ p : ι → ℂ, (∀ τ, |(p τ).re| ≤ 5 * π / 4) → (∀ τ, |(p τ).im| ≤ c₂) →
        (∀ m ∈ blockOffsets (ι := ι) n, ∀ σ,
          ‖lineMeanSymbol n (aliasPoint p m σ)‖ ≤ Cu / max 1 |(m σ : ℝ)|) ∧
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
  set T : ℝ := ∑' k : ℤ, max 1 |(k : ℝ)| ^ (-(1 + 2 / (d + 1 : ℝ)))
  have hT : 0 ≤ T := tsum_nonneg fun k ↦ Real.rpow_nonneg (zero_le_one.trans (le_max_left _ _)) _
  have hCu : 0 ≤ Cu := by positivity
  have hCd : 0 ≤ Cd := by positivity
  have hcD : 0 < cD := by positivity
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
  refine ⟨c₂, hc₂0, hc₂1, Cu, Cd, cD, BX + BY + BD + BN + BG + BP, hCu, hCd, hcD,
    by positivity, ?_⟩
  intro n hn p hp hpi
  have hn0 : n ≠ 0 := hn.pos.ne'
  have hpi' : ∀ σ, |(p σ).im| ≤ 1 / 2 := fun σ ↦ (hpi σ).trans hc₂1
  -- the alias package at `p` and at `-p`
  have pack : ∀ q : ι → ℂ, (∀ τ, |(q τ).re| ≤ 5 * π / 4) → (∀ τ, |(q τ).im| ≤ c₂) →
      (∀ m ∈ blockOffsets (ι := ι) n, ∀ σ,
        ‖lineMeanSymbol n (aliasPoint q m σ)‖ ≤ Cu / max 1 |(m σ : ℝ)|) ∧
      (∀ m ∈ blockOffsets (ι := ι) n, ∀ σ,
        ‖fineDiffSymbol n (aliasPoint q m σ)‖ ≤ Cd * max 1 |(m σ : ℝ)|) ∧
      ∀ m ∈ nonzeroAliases (ι := ι) n,
        cD * ∑ σ, (m σ : ℝ) ^ 2 ≤ (fineLapSymbol n (aliasPoint q m)).re := by
    intro q hq hqi
    obtain ⟨h, rfl⟩ := hn
    have hqi' : ∀ σ, |(q σ).im| ≤ 1 / 2 := fun σ ↦ (hqi σ).trans hc₂1
    exact ⟨fun m hm σ ↦ norm_lineMeanSymbol_aliasPoint_le ha0 ha hq hqi' hm σ,
      fun m hm σ ↦ norm_fineDiffSymbol_aliasPoint_le hq hqi' hm σ,
      fun m hm ↦ re_fineLapSymbol_aliasPoint_ge ha0.le ha hq hqi hc₂1 hcd hm⟩
  obtain ⟨hu, hdd, hD⟩ := pack p hp hpi
  obtain ⟨-, hdd', -⟩ := pack (-p) (fun τ ↦ by simpa using hp τ) (fun τ ↦ by simpa using hpi τ)
  have h0 := zero_mem_blockOffsets (ι := ι) hn0
  have hu0 : ∀ σ, ‖lineMeanSymbol n (p σ)‖ ≤ Cu := fun σ ↦ by
    simpa [aliasPoint_zero] using hu 0 h0 σ
  have hd0 : ∀ σ, ‖fineDiffSymbol n (p σ)‖ ≤ Cd := fun σ ↦ by
    simpa [aliasPoint_zero] using hdd 0 h0 σ
  have hd0' : ∀ σ, ‖fineDiffSymbol n (-p σ)‖ ≤ Cd := fun σ ↦ by
    simpa [aliasPoint_zero] using hdd' 0 h0 σ
  have hU0 : ‖boxMeanSymbol n p‖ ≤ Cu ^ d := by
    have := norm_boxMeanSymbol_le (n := n) (q := p) (m := 0) (Cu := Cu)
      (fun σ ↦ by simpa using hu0 σ)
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
  have hX : ∀ μ, ‖aliasX n p μ‖ ≤ BX := norm_aliasX_le hCu hcD hu hD
  have hY : ‖aliasY n p‖ ≤ BY := norm_aliasY_le hCu hcD hu hD
  have hN : ∀ μ, ‖aliasN n p μ‖ ≤ BN := fun μ ↦ norm_aliasN_le hU0 (hu0 μ) hD0 (hX μ)
  have hG : ‖aliasNG n p‖ ≤ BG := norm_aliasNG_le hU0 hD0 hY
  have hP : ‖aliasPi n p‖ ≤ BP := norm_aliasPi_le hN hs hX
  refine ⟨hu, hdd, hD, ?_, fun μ ↦ (hX μ).trans (by linarith), hY.trans (by linarith),
    hD0.trans (by linarith), fun μ ↦ (hN μ).trans (by linarith), hG.trans (by linarith),
    hP.trans (by linarith)⟩
  -- `Re D_0 ≥ c_D` away from the origin
  intro σ hσ
  have hterm : ∀ τ, a ^ 2 * (p τ).re ^ 2 - 4 * c₂ ^ 2 ≤ (fineSineSymbol n (p τ) ^ 2).re := by
    intro τ
    have hnR : (1 : ℝ) ≤ n := Nat.one_le_cast.2 hn.pos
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
theorem differentiable_fineLapSymbol :
    Differentiable ℂ (fun q : ι → ℂ ↦ fineLapSymbol n q) := by
  unfold fineLapSymbol; fun_prop

omit [DecidableEq ι] in
theorem differentiable_boxMeanSymbol_aliasPoint (m : ι → ℤ) :
    Differentiable ℂ (fun q : ι → ℂ ↦ boxMeanSymbol n (aliasPoint q m)) := by
  unfold boxMeanSymbol; fun_prop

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
  have h3 := (differentiable_fineLapSymbol_aliasPoint n m).differentiableAt (x := p)
  have h := hD m hm
  fun_prop (disch := exact h)

theorem differentiableAt_aliasY : DifferentiableAt ℂ (fun q ↦ aliasY n q) p := by
  unfold aliasY
  refine DifferentiableAt.fun_sum fun m hm ↦ ?_
  have h1 := (differentiable_boxMeanSymbol_aliasPoint n m).differentiableAt (x := p)
  have h3 := (differentiable_fineLapSymbol_aliasPoint n m).differentiableAt (x := p)
  have h := pow_ne_zero 2 (hD m hm)
  fun_prop (disch := exact h)

theorem differentiableAt_aliasN (μ : ι) : DifferentiableAt ℂ (fun q ↦ aliasN n q μ) p := by
  unfold aliasN
  have hX := differentiableAt_aliasX hD μ
  have hU := (differentiable_boxMeanSymbol n (ι := ι)).differentiableAt (x := p)
  have hL := (differentiable_fineLapSymbol n (ι := ι)).differentiableAt (x := p)
  fun_prop

theorem differentiableAt_aliasNG : DifferentiableAt ℂ (fun q ↦ aliasNG n q) p := by
  unfold aliasNG
  have hY := differentiableAt_aliasY hD
  have hU := (differentiable_boxMeanSymbol n (ι := ι)).differentiableAt (x := p)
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

end Strip

section StripBounds

variable (ι : Type*) [Fintype ι] [DecidableEq ι]

/-- **The denominators on a strip of fixed width**, uniformly in odd `n`: there are `κ, δ > 0`,
`c > 0` and `C_u, C_d, c_D, B` such that on `|Re p_τ| ≤ π + δ`, `|Im p_τ| ≤ κ` the alias bounds
of `exists_rectangle_bounds` hold, `D_0 ≠ 0` when some `|Re p_σ| ≥ π - δ`, and
`c ≤ |N_μ|, |N_G|, |Π| ≤ B`, `|X_μ|, |Y|, |D_0| ≤ B`. The lower bounds come from the real cube
(`le_aliasN`, `le_aliasNG`, `le_aliasPi`) by Schwarz's lemma on polydiscs of fixed radius. -/
theorem exists_strip_bounds :
    ∃ κ > 0, ∃ δ > 0, ∃ c > 0, ∃ Cu Cd cD B : ℝ, 0 ≤ Cu ∧ 0 ≤ Cd ∧ 0 < cD ∧ 0 ≤ B ∧
      δ ≤ π / 4 ∧ κ ≤ 1 / 2 ∧
      ∀ n, Odd n → ∀ p : ι → ℂ, (∀ τ, |(p τ).re| ≤ π + δ) → (∀ τ, |(p τ).im| ≤ κ) →
        (∀ m ∈ blockOffsets (ι := ι) n, ∀ σ,
          ‖lineMeanSymbol n (aliasPoint p m σ)‖ ≤ Cu / max 1 |(m σ : ℝ)|) ∧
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
  obtain ⟨hu, hdd, hD, hD0, hX, hY, hDn, hN, hG, hP⟩ := hrect n hn p hp5 hpc
  -- the Schwarz hypotheses
  have hopen : ∀ q : ι → ℂ, (∀ τ, |(q τ).re| < 5 * π / 4 ∧ |(q τ).im| < c₂) →
      ∀ m ∈ nonzeroAliases (ι := ι) n, fineLapSymbol n (aliasPoint q m) ≠ 0 := by
    intro q hq m hm h0
    obtain ⟨-, -, hq3, -⟩ := hrect n hn q (fun τ ↦ (hq τ).1.le) (fun τ ↦ (hq τ).2.le)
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
    obtain ⟨-, -, -, -, -, -, -, hNq, hGq, hPq⟩ :=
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
  refine ⟨hu, hdd, hD, fun σ hσ ↦ ?_, hX, hY, hDn, fun μ ↦ ⟨hNlow μ, hN μ⟩, ⟨hGlow, hG⟩,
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

/-- `|Λ_{μν}| ≤ B/c + Bρ² BU² B^d / c³` from `c ≤ |N|, |Π|`, `|N|, |D_0| ≤ B`, `|U_0| ≤ BU`,
`|ρ| ≤ Bρ`. -/
theorem norm_lineFormSymbol_le {c B BU Bρ : ℝ} (hc : 0 < c) (hBρ : 0 ≤ Bρ)
    (hN : ∀ τ, c ≤ ‖aliasN n p τ‖ ∧ ‖aliasN n p τ‖ ≤ B) (hPi : c ≤ ‖aliasPi n p‖)
    (hD : ‖fineLapSymbol n p‖ ≤ B) (hU : ‖boxMeanSymbol n p‖ ≤ BU)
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
  · rw [norm_div, norm_mul, norm_mul, norm_mul, norm_mul, norm_mul, norm_pow]
    calc _ ≤ Bρ * Bρ * BU ^ 2 * B ^ Fintype.card ι / (c * c * c) := by
          gcongr
      _ = _ := by ring

/-- `|ω_ν| ≤ Bρ B BU² B^d / c³` from `c ≤ |N|, |N_G|, |Π|`. -/
theorem norm_lineGaugeSymbol_le {c B BU Bρ : ℝ} (hc : 0 < c) (hBρ : 0 ≤ Bρ)
    (hN : ∀ τ, c ≤ ‖aliasN n p τ‖ ∧ ‖aliasN n p τ‖ ≤ B) (hG : c ≤ ‖aliasNG n p‖)
    (hPi : c ≤ ‖aliasPi n p‖) (hD : ‖fineLapSymbol n p‖ ≤ B) (hU : ‖boxMeanSymbol n p‖ ≤ BU)
    (hρ : ∀ τ, ‖coarseDiffSymbol (-p τ)‖ ≤ Bρ) (ν : ι) :
    ‖lineGaugeSymbol n p ν‖ ≤ Bρ * B * BU ^ 2 * B ^ Fintype.card ι / c ^ 3 := by
  have hB : 0 ≤ B := (norm_nonneg _).trans hD
  have hprod := norm_prod_aliasN_le fun τ ↦ (hN τ).2
  have hNν := (hN ν).1
  have hρν := hρ ν
  rw [lineGaugeSymbol, norm_div, norm_mul, norm_mul, norm_mul, norm_mul, norm_mul, norm_pow]
  calc _ ≤ Bρ * B * BU ^ 2 * B ^ Fintype.card ι / (c * c * c) := by gcongr
    _ = _ := by ring

/-- The zero-alias minimiser symbol is bounded by its numerators over `c⁴`. -/
theorem norm_lineLandauSymbol_zero_le {c B BU BV Bd Bρ Bu : ℝ} (hc : 0 < c) (hBU : 0 ≤ BU)
    (hBV : 0 ≤ BV) (hBd : 0 ≤ Bd) (hBρ : 0 ≤ Bρ)
    (hN : ∀ τ, c ≤ ‖aliasN n p τ‖ ∧ ‖aliasN n p τ‖ ≤ B) (hG : c ≤ ‖aliasNG n p‖)
    (hPi : c ≤ ‖aliasPi n p‖) (hD : ‖fineLapSymbol n p‖ ≤ B) (hX : ∀ τ, ‖aliasX n p τ‖ ≤ B)
    (hY : ‖aliasY n p‖ ≤ B) (hU : ‖boxMeanSymbol n p‖ ≤ BU)
    (hV : ∀ τ, ‖pathMeanSymbol n (-p τ)‖ ≤ BV) (hd : ∀ τ, ‖fineDiffSymbol n (p τ)‖ ≤ Bd)
    (hρ : ∀ τ, ‖coarseDiffSymbol (-p τ)‖ ≤ Bρ) (hu : ∀ τ, ‖lineMeanSymbol n (p τ)‖ ≤ Bu)
    (μ ν : ι) :
    ‖lineLandauSymbol n p 0 μ ν‖ ≤
      BU * BV / c + Bd * Bρ * BU ^ 3 * (B + Bu ^ 2 * B * B) * B ^ Fintype.card ι / c ^ 4 := by
  have hB : 0 ≤ B := (norm_nonneg _).trans hD
  have hprod := norm_prod_aliasN_le fun τ ↦ (hN τ).2
  have hNμ := (hN μ).1
  have hNν := (hN ν).1
  have hVμ := hV μ
  have hdμ := hd μ
  have hρν := hρ ν
  have hXY : ‖aliasX n p μ - lineMeanSymbol n (p μ) ^ 2 * fineLapSymbol n p * aliasY n p‖ ≤
      B + Bu ^ 2 * B * B := by
    refine (norm_sub_le _ _).trans (add_le_add (hX μ) ?_)
    rw [norm_mul, norm_mul, norm_pow]
    have huμ := hu μ
    gcongr
  simp only [lineLandauSymbol, eq_self, ↓reduceIte]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · split_ifs
    · rw [norm_div, norm_mul]
      exact div_le_div₀ (by positivity) (mul_le_mul hU hVμ (norm_nonneg _) hBU) hc hNμ
    · rw [norm_zero]; positivity
  · rw [norm_div, norm_mul, norm_mul, norm_mul, norm_mul, norm_mul, norm_mul, norm_mul, norm_pow]
    calc _ ≤ Bd * Bρ * BU ^ 3 * (B + Bu ^ 2 * B * B) * B ^ Fintype.card ι / (c * c * c * c) := by
          gcongr
      _ = _ := by ring

/-- **The alias bound for the minimiser symbol** (`m ≠ 0`):
`|h(p, m)| ≤ (C_u^d C_v L / c_D + C_d C_u^d L / c_D²) ∏_σ ⟨m_σ⟩^{-β}` from the alias bounds and
`|Λ|, |ω| ≤ L`. -/
theorem norm_lineLandauSymbol_le {m : ι → ℤ} (hm : m ≠ 0) {Cu Cv Cd cD L : ℝ} (hCu : 0 ≤ Cu)
    (hCv : 0 ≤ Cv) (hCd : 0 ≤ Cd) (hcD : 0 < cD) (hL : 0 ≤ L)
    (hu : ∀ σ, ‖lineMeanSymbol n (aliasPoint p m σ)‖ ≤ Cu / max 1 |(m σ : ℝ)|)
    (hV : ∀ σ, ‖pathMeanSymbol n (-aliasPoint p m σ)‖ ≤ Cv / max 1 |(m σ : ℝ)|)
    (hdm : ∀ σ, ‖fineDiffSymbol n (aliasPoint p m σ)‖ ≤ Cd * max 1 |(m σ : ℝ)|)
    (hDm : cD * ∑ σ, (m σ : ℝ) ^ 2 ≤ (fineLapSymbol n (aliasPoint p m)).re) {μ ν : ι}
    (hΛ : ‖lineFormSymbol n p μ ν‖ ≤ L) (hω : ‖lineGaugeSymbol n p ν‖ ≤ L) :
    ‖lineLandauSymbol n p m μ ν‖ ≤
      (Cu ^ Fintype.card ι * Cv * L / cD + Cd * Cu ^ Fintype.card ι * L / cD ^ 2) *
        ∏ σ, max 1 |(m σ : ℝ)| ^ (-(1 + 2 / (Fintype.card ι + 1 : ℝ))) := by
  set S : ℝ := ∑ σ, (m σ : ℝ) ^ 2 with hS_def
  set P : ℝ := ∏ σ, (max 1 |(m σ : ℝ)|)⁻¹ with hP_def
  set w : ℝ := max 1 |(m μ : ℝ)| with hw_def
  set W : ℝ := ∏ σ, max 1 |(m σ : ℝ)| ^ (-(1 + 2 / (Fintype.card ι + 1 : ℝ)))
  have hS1 : 1 ≤ S := one_le_sum_sq hm
  have hw1 : 1 ≤ w := le_max_left _ _
  have hP0 : 0 ≤ P := prod_nonneg fun σ _ ↦ inv_nonneg.2 (zero_le_one.trans (le_max_left _ _))
  have hU := norm_boxMeanSymbol_le hu
  have hDn : cD * S ≤ ‖fineLapSymbol n (aliasPoint p m)‖ := hDm.trans (Complex.re_le_norm _)
  have hVμ : ‖pathMeanSymbol n (-aliasPoint p m μ)‖ ≤ Cv := (hV μ).trans (div_le_self hCv hw1)
  have hdμ := hdm μ
  have hcS : 0 < cD * S := by positivity
  have k1 : P / S ≤ W := prod_inv_div_sum_sq_le hm
  have k2 : w * P / S ^ 2 ≤ W := mul_prod_inv_div_sum_sq_sq_le hm μ
  simp only [lineLandauSymbol, hm, ↓reduceIte]
  refine (norm_add_le _ _).trans ?_
  rw [norm_div, norm_mul, norm_mul, norm_div, norm_mul, norm_mul, norm_pow]
  have t1 : ‖boxMeanSymbol n (aliasPoint p m)‖ * ‖pathMeanSymbol n (-aliasPoint p m μ)‖ *
      ‖lineFormSymbol n p μ ν‖ / ‖fineLapSymbol n (aliasPoint p m)‖ ≤
      Cu ^ Fintype.card ι * Cv * L / cD * (P / S) := by
    calc _ ≤ Cu ^ Fintype.card ι * P * Cv * L / (cD * S) := by gcongr
      _ = _ := by field_simp
  have t2 : ‖fineDiffSymbol n (aliasPoint p m μ)‖ * ‖boxMeanSymbol n (aliasPoint p m)‖ *
      ‖lineGaugeSymbol n p ν‖ / ‖fineLapSymbol n (aliasPoint p m)‖ ^ 2 ≤
      Cd * Cu ^ Fintype.card ι * L / cD ^ 2 * (w * P / S ^ 2) := by
    calc _ ≤ Cd * w * (Cu ^ Fintype.card ι * P) * L / (cD * S) ^ 2 := by gcongr
      _ = _ := by field_simp
  calc _ ≤ Cu ^ Fintype.card ι * Cv * L / cD * (P / S) +
        Cd * Cu ^ Fintype.card ι * L / cD ^ 2 * (w * P / S ^ 2) := add_le_add t1 t2
    _ ≤ Cu ^ Fintype.card ι * Cv * L / cD * W + Cd * Cu ^ Fintype.card ι * L / cD ^ 2 * W := by
        gcongr
    _ = _ := by ring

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
    have hU := (differentiable_boxMeanSymbol_aliasPoint n m).differentiableAt (x := p)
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
theorem sum_blockOffsets_update_add_one {M : Type*} [AddCommMonoid M] [Fintype ι] (hn : Odd n)
    (f : (ι → ℤ) → M) (σ : ι) (hf : ∀ m, f (update m σ (m σ + n)) = f m) :
    ∑ m ∈ blockOffsets (ι := ι) n, f (update m σ (m σ + 1)) =
      ∑ m ∈ blockOffsets (ι := ι) n, f m := by
  obtain ⟨h, rfl⟩ := hn
  have hh : (2 * h + 1) / 2 = h := by omega
  set g : ℤ → ℤ := fun k ↦ if k = h then -h else k + 1 with hg
  set g' : ℤ → ℤ := fun k ↦ if k = -h then h else k - 1 with hg'
  have hmem : ∀ m : ι → ℤ,
      m ∈ blockOffsets (ι := ι) (2 * h + 1) ↔ ∀ τ, -(h : ℤ) ≤ m τ ∧ m τ ≤ h := by
    intro m
    rw [mem_blockOffsets, hh]
    push_cast
    exact forall_congr' fun τ ↦ ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, by omega⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, by omega⟩⟩
  have hupd : ∀ (m : ι → ℤ) (v : ℤ), -(h : ℤ) ≤ v → v ≤ h →
      m ∈ blockOffsets (ι := ι) (2 * h + 1) → update m σ v ∈ blockOffsets (ι := ι) (2 * h + 1) := by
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
    · rw [← hf (update m σ (-(h : ℤ))), update_idem, update_self, h1]
      congr 2
      push_cast
      ring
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
theorem sum_aliasPoint_update_add_two_pi (hn : Odd n) {M : Type*} [AddCommMonoid M]
    {f : (ι → ℂ) → M} {σ : ι} (hf : ∀ q, f (update q σ (q σ + 2 * π * n)) = f q) (p : ι → ℂ) :
    ∑ m ∈ blockOffsets (ι := ι) n, f (aliasPoint (update p σ (p σ + 2 * π)) m) =
      ∑ m ∈ blockOffsets (ι := ι) n, f (aliasPoint p m) := by
  simp only [aliasPoint_update_add_two_pi]
  refine sum_blockOffsets_update_add_one hn (fun m ↦ f (aliasPoint p m)) σ fun m ↦ ?_
  rw [aliasPoint_update_add]
  push_cast
  exact hf _

/-- **The all-alias form of `N_μ`**: `N_μ / D_0 = ∑_m U(q_m)² u(q_{m,μ})² / D(q_m)`. -/
theorem aliasN_div_fineLapSymbol (hn : n ≠ 0) {p : ι → ℂ} (hD : fineLapSymbol n p ≠ 0)
    (μ : ι) :
    aliasN n p μ / fineLapSymbol n p = ∑ m ∈ blockOffsets (ι := ι) n,
      boxMeanSymbol n (aliasPoint p m) ^ 2 * lineMeanSymbol n (aliasPoint p m μ) ^ 2 /
        fineLapSymbol n (aliasPoint p m) := by
  rw [aliasN, add_div, mul_div_cancel_left₀ _ hD, aliasX,
    ← add_sum_erase _ _ (zero_mem_blockOffsets hn)]
  simp only [aliasPoint_zero, nonzeroAliases]

/-- **The all-alias form of `N_G`**: `N_G / D_0² = ∑_m U(q_m)² / D(q_m)²`. -/
theorem aliasNG_div_fineLapSymbol_sq (hn : n ≠ 0) {p : ι → ℂ} (hD : fineLapSymbol n p ≠ 0) :
    aliasNG n p / fineLapSymbol n p ^ 2 = ∑ m ∈ blockOffsets (ι := ι) n,
      boxMeanSymbol n (aliasPoint p m) ^ 2 / fineLapSymbol n (aliasPoint p m) ^ 2 := by
  rw [aliasNG, add_div, mul_div_cancel_left₀ _ (pow_ne_zero 2 hD), aliasY,
    ← add_sum_erase _ _ (zero_mem_blockOffsets hn)]
  simp only [aliasPoint_zero, nonzeroAliases]

theorem aliasN_div_fineLapSymbol_update (hn : Odd n) {p : ι → ℂ} {σ : ι}
    (hD : fineLapSymbol n p ≠ 0) (hD' : fineLapSymbol n (update p σ (p σ + 2 * π)) ≠ 0)
    (μ : ι) :
    aliasN n (update p σ (p σ + 2 * π)) μ / fineLapSymbol n (update p σ (p σ + 2 * π)) =
      aliasN n p μ / fineLapSymbol n p := by
  have hn0 : n ≠ 0 := hn.pos.ne'
  rw [aliasN_div_fineLapSymbol hn0 hD, aliasN_div_fineLapSymbol hn0 hD']
  refine sum_aliasPoint_update_add_two_pi hn (f := fun q ↦ boxMeanSymbol n q ^ 2 *
    lineMeanSymbol n (q μ) ^ 2 / fineLapSymbol n q) (fun q ↦ ?_) p
  rw [boxMeanSymbol_update_add hn0, fineLapSymbol_update_add hn0,
    comp_update_add_two_pi_mul (φ := lineMeanSymbol n)
      (fun s ↦ by simpa using lineMeanSymbol_add_two_pi_mul hn0 s 1)]

theorem aliasNG_div_fineLapSymbol_sq_update (hn : Odd n) {p : ι → ℂ} {σ : ι}
    (hD : fineLapSymbol n p ≠ 0) (hD' : fineLapSymbol n (update p σ (p σ + 2 * π)) ≠ 0) :
    aliasNG n (update p σ (p σ + 2 * π)) / fineLapSymbol n (update p σ (p σ + 2 * π)) ^ 2 =
      aliasNG n p / fineLapSymbol n p ^ 2 := by
  have hn0 : n ≠ 0 := hn.pos.ne'
  rw [aliasNG_div_fineLapSymbol_sq hn0 hD, aliasNG_div_fineLapSymbol_sq hn0 hD']
  refine sum_aliasPoint_update_add_two_pi hn
    (f := fun q ↦ boxMeanSymbol n q ^ 2 / fineLapSymbol n q ^ 2) (fun q ↦ ?_) p
  rw [boxMeanSymbol_update_add hn0, fineLapSymbol_update_add hn0]

/-- `U_0 ≠ 0` where `D_0 Π ≠ 0`, by the `Π` identity. -/
theorem boxMeanSymbol_ne_zero {p : ι → ℂ} (hD : fineLapSymbol n p ≠ 0)
    (hPi : aliasPi n p ≠ 0) : boxMeanSymbol n p ≠ 0 := by
  intro hU
  apply mul_ne_zero hD hPi
  rw [← boxMeanSymbol_sq_mul_sum_eq, hU]
  ring

/-- `∑_τ ρ_τ ρ*_τ ∏_{τ' ≠ τ} E_τ' = D_0 Π / (U_0² D_0^{d-1})` with `E = N / D_0`. -/
theorem sum_coarseDiffSymbol_mul_prod_div (hn : Odd n) {p : ι → ℂ}
    (hD : fineLapSymbol n p ≠ 0) (hPi : aliasPi n p ≠ 0) {k : ℕ}
    (hk : Fintype.card ι = k + 1) :
    ∑ τ, coarseDiffSymbol (p τ) * coarseDiffSymbol (-p τ) *
        ∏ τ' ∈ univ.erase τ, aliasN n p τ' / fineLapSymbol n p =
      fineLapSymbol n p * aliasPi n p / (boxMeanSymbol n p ^ 2 * fineLapSymbol n p ^ k) := by
  have : NeZero n := ⟨hn.pos.ne'⟩
  have hU := boxMeanSymbol_ne_zero hD hPi
  have e1 : ∀ τ, coarseDiffSymbol (p τ) * coarseDiffSymbol (-p τ) *
      ∏ τ' ∈ univ.erase τ, aliasN n p τ' / fineLapSymbol n p =
      lineMeanSymbol n (p τ) ^ 2 * fineSineSymbol n (p τ) ^ 2 *
        (∏ τ' ∈ univ.erase τ, aliasN n p τ') / fineLapSymbol n p ^ k := by
    intro τ
    rw [prod_div_distrib, prod_const, card_erase_of_mem (mem_univ τ), card_univ, hk,
      Nat.add_sub_cancel, coarseDiffSymbol_mul_neg (n := n) hn, mul_div_assoc]
  rw [sum_congr rfl fun τ _ ↦ e1 τ, ← sum_div, ← boxMeanSymbol_sq_mul_sum_eq]
  field_simp

/-- **The coarse form symbol in the all-alias form** `Λ = δ / E_μ - ρ_μ ρ*_ν ∏E / (E_μ E_ν r)`,
`E = N / D_0`, `r = ∑_τ ρ_τ ρ*_τ ∏_{τ' ≠ τ} E_τ'`. -/
theorem lineFormSymbol_eq_div (hn : Odd n) {p : ι → ℂ} (hD : fineLapSymbol n p ≠ 0)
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
  have hU := boxMeanSymbol_ne_zero hD hPi
  have hNμ := hN μ
  have hNν := hN ν
  rw [sum_coarseDiffSymbol_mul_prod_div hn hD hPi hk, prod_div_distrib, prod_const, card_univ, hk,
    lineFormSymbol]
  split_ifs with h
  · subst h; field_simp; ring
  · field_simp; ring

/-- **The gauge multiplier in the all-alias form** `ω_ν = ρ*_ν ∏E / (E_ν G r)`,
`G = N_G / D_0²`. -/
theorem lineGaugeSymbol_eq_div (hn : Odd n) {p : ι → ℂ} (hD : fineLapSymbol n p ≠ 0)
    (hN : ∀ τ, aliasN n p τ ≠ 0) (hG : aliasNG n p ≠ 0) (hPi : aliasPi n p ≠ 0) (ν : ι) :
    lineGaugeSymbol n p ν =
      coarseDiffSymbol (-p ν) * (∏ τ, aliasN n p τ / fineLapSymbol n p) /
        (aliasN n p ν / fineLapSymbol n p * (aliasNG n p / fineLapSymbol n p ^ 2) *
          ∑ τ, coarseDiffSymbol (p τ) * coarseDiffSymbol (-p τ) *
            ∏ τ' ∈ univ.erase τ, aliasN n p τ' / fineLapSymbol n p) := by
  obtain ⟨k, hk⟩ : ∃ k, Fintype.card ι = k + 1 :=
    ⟨Fintype.card ι - 1, by have := Fintype.card_pos_iff.2 ⟨ν⟩; omega⟩
  have hU := boxMeanSymbol_ne_zero hD hPi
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
theorem lineFormSymbol_update_add_two_pi (hn : Odd n) {p : ι → ℂ} {σ : ι}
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
theorem lineGaugeSymbol_update_add_two_pi (hn : Odd n) {p : ι → ℂ} {σ : ι}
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
theorem lineLandauKernelSymbol_update_add_two_pi (hn : Odd n) {r : ι → ℝ}
    (hr : ∀ τ, ∃ k : ℤ, (n : ℝ) * r τ = k) {p : ι → ℂ} {σ : ι}
    (hD : fineLapSymbol n p ≠ 0) (hN : ∀ τ, aliasN n p τ ≠ 0) (hG : aliasNG n p ≠ 0)
    (hPi : aliasPi n p ≠ 0) (hD' : fineLapSymbol n (update p σ (p σ + 2 * π)) ≠ 0)
    (hN' : ∀ τ, aliasN n (update p σ (p σ + 2 * π)) τ ≠ 0)
    (hG' : aliasNG n (update p σ (p σ + 2 * π)) ≠ 0)
    (hPi' : aliasPi n (update p σ (p σ + 2 * π)) ≠ 0) (μ ν : ι) :
    lineLandauKernelSymbol n (update p σ (p σ + 2 * π)) r μ ν =
      lineLandauKernelSymbol n p r μ ν := by
  have hn0 : n ≠ 0 := hn.pos.ne'
  have : NeZero n := ⟨hn0⟩
  set Φ : ℂ → ℂ → (ι → ℂ) → ℂ := fun Λ ω q ↦ cexp (I * ∑ τ, q τ * r τ) *
    (boxMeanSymbol n q * pathMeanSymbol n (-q μ) * Λ / fineLapSymbol n q +
      fineDiffSymbol n (q μ) * boxMeanSymbol n q * ω / fineLapSymbol n q ^ 2) with hΦ
  have hK : ∀ q : ι → ℂ, fineLapSymbol n q ≠ 0 → (∀ τ, aliasN n q τ ≠ 0) → aliasNG n q ≠ 0 →
      aliasPi n q ≠ 0 → lineLandauKernelSymbol n q r μ ν = ∑ m ∈ blockOffsets (ι := ι) n,
        Φ (lineFormSymbol n q μ ν) (lineGaugeSymbol n q ν) (aliasPoint q m) :=
    fun q h1 h2 h3 h4 ↦ sum_congr rfl fun m _ ↦ by
      rw [lineLandauSymbol_eq q hn h1 h2 h3 h4 m μ ν]
  have hper : ∀ Λ ω q, Φ Λ ω (update q σ (q σ + 2 * π * n)) = Φ Λ ω q := by
    intro Λ ω q
    simp only [hΦ]
    rw [cexp_sum_update_add (hr σ), boxMeanSymbol_update_add hn0, fineLapSymbol_update_add hn0,
      comp_update_add_two_pi_mul (φ := fun s ↦ pathMeanSymbol n (-s)) (fun s ↦ by
        rw [neg_add]; simpa using pathMeanSymbol_add_two_pi_mul hn0 (-s) (-1)),
      comp_update_add_two_pi_mul (φ := fineDiffSymbol n) (fun s ↦ by
        simpa using fineDiffSymbol_add_two_pi_mul hn0 s 1)]
  rw [hK _ hD' hN' hG' hPi', hK p hD hN hG hPi,
    lineFormSymbol_update_add_two_pi hn hD hN hPi hD' hN' hPi',
    lineGaugeSymbol_update_add_two_pi hn hD hN hG hPi hD' hN' hG' hPi']
  exact sum_aliasPoint_update_add_two_pi hn (hper _ _) p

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
    (hu : ∀ σ, ‖lineMeanSymbol n (aliasPoint p m σ)‖ ≤ Cu / max 1 |(m σ : ℝ)|)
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
  have hU := norm_boxMeanSymbol_le hu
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
  have t1 : ‖fineDiffSymbol n (aliasPoint p m α)‖ * (‖boxMeanSymbol n (aliasPoint p m)‖ *
      ‖pathMeanSymbol n (-aliasPoint p m μ)‖ * ‖lineFormSymbol n p μ ν‖ /
        ‖fineLapSymbol n (aliasPoint p m)‖) ≤
      Cd * Cu ^ Fintype.card ι * Cv * L / cD * (wα * P / S) := by
    calc _ ≤ Cd * wα * (Cu ^ Fintype.card ι * P * Cv * L / (cD * S)) := by gcongr
      _ = _ := by field_simp
  have t2 : ‖fineDiffSymbol n (aliasPoint p m α)‖ * (‖fineDiffSymbol n (aliasPoint p m μ)‖ *
      ‖boxMeanSymbol n (aliasPoint p m)‖ * ‖lineGaugeSymbol n p ν‖ /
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
theorem lineLandauDiffKernelSymbol_update_add_two_pi (hn : Odd n) {r : ι → ℝ}
    (hr : ∀ τ, ∃ k : ℤ, (n : ℝ) * r τ = k) {σ : ι} (hD0 : fineLapSymbol n p ≠ 0)
    (hD' : fineLapSymbol n (update p σ (p σ + 2 * π)) ≠ 0)
    (hN' : ∀ τ, aliasN n (update p σ (p σ + 2 * π)) τ ≠ 0)
    (hG' : aliasNG n (update p σ (p σ + 2 * π)) ≠ 0)
    (hPi' : aliasPi n (update p σ (p σ + 2 * π)) ≠ 0) (α μ ν : ι) :
    lineLandauDiffKernelSymbol n (update p σ (p σ + 2 * π)) r α μ ν =
      lineLandauDiffKernelSymbol n p r α μ ν := by
  have hn0 : n ≠ 0 := hn.pos.ne'
  have : NeZero n := ⟨hn0⟩
  set Φ : ℂ → ℂ → (ι → ℂ) → ℂ := fun Λ ω q ↦ cexp (I * ∑ τ, q τ * r τ) *
    (fineDiffSymbol n (q α) * (boxMeanSymbol n q * pathMeanSymbol n (-q μ) * Λ /
      fineLapSymbol n q + fineDiffSymbol n (q μ) * boxMeanSymbol n q * ω /
        fineLapSymbol n q ^ 2)) with hΦ
  have hK : ∀ q : ι → ℂ, fineLapSymbol n q ≠ 0 → (∀ τ, aliasN n q τ ≠ 0) → aliasNG n q ≠ 0 →
      aliasPi n q ≠ 0 → lineLandauDiffKernelSymbol n q r α μ ν =
        ∑ m ∈ blockOffsets (ι := ι) n,
          Φ (lineFormSymbol n q μ ν) (lineGaugeSymbol n q ν) (aliasPoint q m) :=
    fun q h1 h2 h3 h4 ↦ sum_congr rfl fun m _ ↦ by
      rw [lineLandauSymbol_eq q hn h1 h2 h3 h4 m μ ν]
  have hd : ∀ q : ι → ℂ, ∀ τ,
      fineDiffSymbol n (update q σ (q σ + 2 * π * n) τ) = fineDiffSymbol n (q τ) :=
    fun q τ ↦ comp_update_add_two_pi_mul (φ := fineDiffSymbol n) (fun s ↦ by
      simpa using fineDiffSymbol_add_two_pi_mul hn0 s 1) q σ τ
  have hper : ∀ Λ ω q, Φ Λ ω (update q σ (q σ + 2 * π * n)) = Φ Λ ω q := by
    intro Λ ω q
    simp only [hΦ]
    rw [cexp_sum_update_add (hr σ), boxMeanSymbol_update_add hn0, fineLapSymbol_update_add hn0,
      comp_update_add_two_pi_mul (φ := fun s ↦ pathMeanSymbol n (-s)) (fun s ↦ by
        rw [neg_add]; simpa using pathMeanSymbol_add_two_pi_mul hn0 (-s) (-1)), hd, hd]
  rw [hK _ hD' hN' hG' hPi', hK p hD0 hN hG hPi,
    lineFormSymbol_update_add_two_pi hn hD0 hN hPi hD' hN' hPi',
    lineGaugeSymbol_update_add_two_pi hn hD0 hN hG hPi hD' hN' hG' hPi']
  exact sum_aliasPoint_update_add_two_pi hn (hper _ _) p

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

/-- **The kernel symbol on a strip of fixed width**, uniformly in odd `n`: there are `κ, δ > 0`
and `M` such that for every odd `n`, every `r` with `|r_σ| ≤ 1/2`, all `μ ν`, at every point
`p` of `|Re p_τ| ≤ π + δ`, `|Im p_τ| ≤ κ`, the kernel symbol `K_{μν}(·; r)` is holomorphic (in all
coordinates), `|K_{μν}(p; r)| ≤ M`, and, if `n r_τ ∈ ℤ`, it is `2π`-periodic across the seam:
`K(p + 2π e_σ; r) = K(p; r)` when `|Re p_σ + π| ≤ δ`. -/
theorem exists_lineLandauKernelSymbol_strip :
    ∃ κ > 0, ∃ δ > 0, ∃ M : ℝ, ∀ n : ℕ, Odd n → ∀ r : ι → ℝ, (∀ σ, |r σ| ≤ 1 / 2) →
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
  have hn0 : n ≠ 0 := hn.pos.ne'
  have reg : ∀ q : ι → ℂ, (∀ τ, |(q τ).re| ≤ π + δ) → (∀ τ, |(q τ).im| ≤ κ) →
      (∀ m ∈ nonzeroAliases (ι := ι) n, fineLapSymbol n (aliasPoint q m) ≠ 0) ∧
      (∀ τ, aliasN n q τ ≠ 0) ∧ aliasNG n q ≠ 0 ∧ aliasPi n q ≠ 0 := by
    intro q hqr hqi
    obtain ⟨-, -, hDq, -, -, -, -, hNq, hGq, hPq⟩ := hstrip n hn q hqr hqi
    refine ⟨fun m hm h0 ↦ ?_, fun τ ↦ norm_pos_iff.1 (hc.trans_le (hNq τ).1),
      norm_pos_iff.1 (hc.trans_le hGq.1), norm_pos_iff.1 (hc.trans_le hPq.1)⟩
    have h1 := hDq m hm
    have h2 := one_le_sum_sq (mem_erase.1 hm).1
    rw [h0, Complex.zero_re] at h1
    nlinarith
  obtain ⟨hDreg, hNreg, hGreg, hPreg⟩ := reg p hpr hpi
  obtain ⟨hu, hdd, hDm, hD0, hX, hY, hDn, hN, hG, hP⟩ := hstrip n hn p hpr hpi
  refine ⟨differentiableAt_lineLandauKernelSymbol hDreg hNreg hGreg hPreg r μ ν, ?_, ?_⟩
  · have h0 := zero_mem_blockOffsets (ι := ι) hn0
    have hpi' : ∀ τ, |(p τ).im| ≤ 1 / 2 := fun τ ↦ (hpi τ).trans hκ1
    have hexp : ∀ s : ℂ, |s.im| ≤ 1 / 2 → Real.exp (|s.im| / 2) ≤ Real.exp 1 :=
      fun s hs ↦ Real.exp_le_exp.2 (by linarith)
    have hu0 : ∀ τ, ‖lineMeanSymbol n (p τ)‖ ≤ Cu := fun τ ↦ by
      simpa [aliasPoint_zero] using hu 0 h0 τ
    have hd0 : ∀ τ, ‖fineDiffSymbol n (p τ)‖ ≤ Cd := fun τ ↦ by
      simpa [aliasPoint_zero] using hdd 0 h0 τ
    have hU0 : ‖boxMeanSymbol n p‖ ≤ BU := by
      simpa using norm_boxMeanSymbol_le (n := n) (q := p) (m := 0) (Cu := Cu)
        (fun σ ↦ by simpa using hu0 σ)
    have hV0 : ∀ τ, ‖pathMeanSymbol n (-p τ)‖ ≤ Cv := fun τ ↦
      (norm_pathMeanSymbol_neg_le hn (p τ)).trans
        (mul_le_mul (hexp _ (hpi' τ)) (hu0 τ) (norm_nonneg _) he)
    have hρ : ∀ τ, ‖coarseDiffSymbol (p τ)‖ ≤ Bρ ∧ ‖coarseDiffSymbol (-p τ)‖ ≤ Bρ := by
      intro τ
      have h1 : Real.exp |(p τ).im| ≤ Real.exp 1 := Real.exp_le_exp.2 (by linarith [hpi' τ])
      refine ⟨(norm_coarseDiffSymbol_le _).trans (by linarith),
        (norm_coarseDiffSymbol_le _).trans ?_⟩
      rw [Complex.neg_im, abs_neg]
      linarith
    have hΛ : ‖lineFormSymbol n p μ ν‖ ≤ L :=
      (norm_lineFormSymbol_le hc hBρ hN hP.1 hDn hU0 hρ μ ν).trans (le_add_of_nonneg_right hLω)
    have hω : ‖lineGaugeSymbol n p ν‖ ≤ L :=
      (norm_lineGaugeSymbol_le hc hBρ hN hG.1 hP.1 hDn hU0 (fun τ ↦ (hρ τ).2) ν).trans
        (le_add_of_nonneg_left hLΛ)
    have hz : ‖lineLandauSymbol n p 0 μ ν‖ ≤ H0 :=
      norm_lineLandauSymbol_zero_le hc hBU hCv hCd hBρ hN hG.1 hP.1 hDn hX hY hU0 hV0 hd0
        (fun τ ↦ (hρ τ).2) hu0 μ ν
    have hmb : ∀ m ∈ nonzeroAliases (ι := ι) n, ‖lineLandauSymbol n p m μ ν‖ ≤
        Ch * ∏ σ, max 1 |(m σ : ℝ)| ^ (-(1 + 2 / (Fintype.card ι + 1 : ℝ))) := by
      intro m hm
      obtain ⟨hm0, hmb⟩ := mem_erase.1 hm
      refine norm_lineLandauSymbol_le hm0 hCu hCv hCd hcD hL (hu m hmb) (fun σ ↦ ?_) (hdd m hmb)
        (hDm m hm) hΛ hω
      rw [hCv_def, mul_div_assoc]
      exact (norm_pathMeanSymbol_neg_le hn _).trans (mul_le_mul
        (hexp _ (by rw [aliasPoint_im]; exact hpi' σ)) (hu m hmb σ) (norm_nonneg _) he)
    exact norm_lineLandauKernelSymbol_le hn0 hr hpi' hCh hz hmb
  · intro hrZ σ hσ
    obtain ⟨hp'r, hp'i, hσ1, hσ2⟩ := update_add_two_pi_mem_strip hδπ hpr hpi hσ
    obtain ⟨-, -, -, hD0', -, -, -, -, -, -⟩ := hstrip n hn _ hp'r hp'i
    obtain ⟨-, hN', hG', hP'⟩ := reg _ hp'r hp'i
    exact lineLandauKernelSymbol_update_add_two_pi hn hrZ (hD0 σ hσ1) hNreg hGreg hPreg
      (hD0' σ hσ2) hN' hG' hP' μ ν

/-- **The kernel symbol along one coordinate through a real base point** (the form used for the
contour shift): with the constants of `exists_lineLandauKernelSymbol_strip`, for every odd `n`,
`r` with `|r_σ| ≤ 1/2`, `n r_σ ∈ ℤ`, real `p ∈ [-π, π]^ι` and every `σ, μ, ν`, the function
`f z = K_{μν}(p + (z - p_σ) e_σ; r)` is holomorphic and bounded by `M` at every `z` with
`|Re z| ≤ π + δ`, `|Im z| ≤ κ`, and `f (z + 2π) = f z` for `|Re z + π| ≤ δ`, `|Im z| ≤ κ`. -/
theorem exists_lineLandauKernelSymbol_update_strip :
    ∃ κ > 0, ∃ δ > 0, ∃ M : ℝ, ∀ n : ℕ, Odd n → ∀ r : ι → ℝ, (∀ σ, |r σ| ≤ 1 / 2) →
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

/-- **The coarse form symbol on a strip of fixed width**, uniformly in odd `n`: there are
`κ, δ > 0` and `M` such that `Λ_{μν}` is holomorphic and bounded by `M` on `|Re p_τ| ≤ π + δ`,
`|Im p_τ| ≤ κ`, and `Λ(p + 2π e_σ) = Λ(p)` when `|Re p_σ + π| ≤ δ`. -/
theorem exists_lineFormSymbol_strip :
    ∃ κ > 0, ∃ δ > 0, ∃ M : ℝ, ∀ n, Odd n → ∀ μ ν : ι, ∀ p : ι → ℂ,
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
  have hn0 : n ≠ 0 := hn.pos.ne'
  have reg : ∀ q : ι → ℂ, (∀ τ, |(q τ).re| ≤ π + δ) → (∀ τ, |(q τ).im| ≤ κ) →
      (∀ m ∈ nonzeroAliases (ι := ι) n, fineLapSymbol n (aliasPoint q m) ≠ 0) ∧
      (∀ τ, aliasN n q τ ≠ 0) ∧ aliasPi n q ≠ 0 := by
    intro q hqr hqi
    obtain ⟨-, -, hDq, -, -, -, -, hNq, -, hPq⟩ := hstrip n hn q hqr hqi
    refine ⟨fun m hm h0 ↦ ?_, fun τ ↦ norm_pos_iff.1 (hc.trans_le (hNq τ).1),
      norm_pos_iff.1 (hc.trans_le hPq.1)⟩
    have h1 := hDq m hm
    have h2 := one_le_sum_sq (mem_erase.1 hm).1
    rw [h0, Complex.zero_re] at h1
    nlinarith
  obtain ⟨hDreg, hNreg, hPreg⟩ := reg p hpr hpi
  obtain ⟨hu, -, -, hD0, -, -, hDn, hN, -, hP⟩ := hstrip n hn p hpr hpi
  refine ⟨differentiableAt_lineFormSymbol hDreg hNreg hPreg μ ν, ?_, fun σ hσ ↦ ?_⟩
  · have h0 := zero_mem_blockOffsets (ι := ι) hn0
    have hpi' : ∀ τ, |(p τ).im| ≤ 1 / 2 := fun τ ↦ (hpi τ).trans hκ1
    have hu0 : ∀ τ, ‖lineMeanSymbol n (p τ)‖ ≤ Cu := fun τ ↦ by
      simpa [aliasPoint_zero] using hu 0 h0 τ
    have hU0 : ‖boxMeanSymbol n p‖ ≤ Cu ^ Fintype.card ι := by
      simpa using norm_boxMeanSymbol_le (n := n) (q := p) (m := 0) (Cu := Cu)
        (fun σ ↦ by simpa using hu0 σ)
    have hρ : ∀ τ, ‖coarseDiffSymbol (p τ)‖ ≤ Real.exp 1 + 1 ∧
        ‖coarseDiffSymbol (-p τ)‖ ≤ Real.exp 1 + 1 := by
      intro τ
      have h1 : Real.exp |(p τ).im| ≤ Real.exp 1 := Real.exp_le_exp.2 (by linarith [hpi' τ])
      refine ⟨(norm_coarseDiffSymbol_le _).trans (by linarith),
        (norm_coarseDiffSymbol_le _).trans ?_⟩
      rw [Complex.neg_im, abs_neg]
      linarith
    exact norm_lineFormSymbol_le hc hBρ hN hP.1 hDn hU0 hρ μ ν
  · obtain ⟨hp'r, hp'i, hσ1, hσ2⟩ := update_add_two_pi_mem_strip hδπ hpr hpi hσ
    obtain ⟨-, -, -, hD0', -, -, -, -, -, -⟩ := hstrip n hn _ hp'r hp'i
    obtain ⟨-, hN', hP'⟩ := reg _ hp'r hp'i
    exact lineFormSymbol_update_add_two_pi hn (hD0 σ hσ1) hNreg hPreg (hD0' σ hσ2) hN' hP' μ ν

/-- **The coarse form symbol along one coordinate through a real base point**: the form of
`exists_lineFormSymbol_strip` used for the contour shift. -/
theorem exists_lineFormSymbol_update_strip :
    ∃ κ > 0, ∃ δ > 0, ∃ M : ℝ, ∀ n : ℕ, Odd n → ∀ μ ν σ : ι, ∀ p : ι → ℝ, (∀ τ, |p τ| ≤ π) →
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

/-- **The derivative kernel symbol on a strip of fixed width**, uniformly in odd `n`: there are
`κ, δ > 0` and `M` such that for every odd `n`, `|r_σ| ≤ 1/2`, all `α μ ν`, on
`|Re p_τ| ≤ π + δ`, `|Im p_τ| ≤ κ` the symbol `K^α_{μν}(·; r)` is holomorphic, bounded by `M`,
and `2π`-periodic across the seam `|Re p_σ + π| ≤ δ` when `n r ∈ ℤ^ι`. -/
theorem exists_lineLandauDiffKernelSymbol_strip :
    ∃ κ > 0, ∃ δ > 0, ∃ M : ℝ, ∀ n : ℕ, Odd n → ∀ r : ι → ℝ, (∀ σ, |r σ| ≤ 1 / 2) →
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
  have hn0 : n ≠ 0 := hn.pos.ne'
  have reg : ∀ q : ι → ℂ, (∀ τ, |(q τ).re| ≤ π + δ) → (∀ τ, |(q τ).im| ≤ κ) →
      (∀ m ∈ nonzeroAliases (ι := ι) n, fineLapSymbol n (aliasPoint q m) ≠ 0) ∧
      (∀ τ, aliasN n q τ ≠ 0) ∧ aliasNG n q ≠ 0 ∧ aliasPi n q ≠ 0 := by
    intro q hqr hqi
    obtain ⟨-, -, hDq, -, -, -, -, hNq, hGq, hPq⟩ := hstrip n hn q hqr hqi
    refine ⟨fun m hm h0 ↦ ?_, fun τ ↦ norm_pos_iff.1 (hc.trans_le (hNq τ).1),
      norm_pos_iff.1 (hc.trans_le hGq.1), norm_pos_iff.1 (hc.trans_le hPq.1)⟩
    have h1 := hDq m hm
    have h2 := one_le_sum_sq (mem_erase.1 hm).1
    rw [h0, Complex.zero_re] at h1
    nlinarith
  obtain ⟨hDreg, hNreg, hGreg, hPreg⟩ := reg p hpr hpi
  obtain ⟨hu, hdd, hDm, hD0, hX, hY, hDn, hN, hG, hP⟩ := hstrip n hn p hpr hpi
  refine ⟨differentiableAt_lineLandauDiffKernelSymbol hDreg hNreg hGreg hPreg r α μ ν, ?_, ?_⟩
  · have h0 := zero_mem_blockOffsets (ι := ι) hn0
    have hpi' : ∀ τ, |(p τ).im| ≤ 1 / 2 := fun τ ↦ (hpi τ).trans hκ1
    have hexp : ∀ s : ℂ, |s.im| ≤ 1 / 2 → Real.exp (|s.im| / 2) ≤ Real.exp 1 :=
      fun s hs ↦ Real.exp_le_exp.2 (by linarith)
    have hu0 : ∀ τ, ‖lineMeanSymbol n (p τ)‖ ≤ Cu := fun τ ↦ by
      simpa [aliasPoint_zero] using hu 0 h0 τ
    have hd0 : ∀ τ, ‖fineDiffSymbol n (p τ)‖ ≤ Cd := fun τ ↦ by
      simpa [aliasPoint_zero] using hdd 0 h0 τ
    have hU0 : ‖boxMeanSymbol n p‖ ≤ BU := by
      simpa using norm_boxMeanSymbol_le (n := n) (q := p) (m := 0) (Cu := Cu)
        (fun σ ↦ by simpa using hu0 σ)
    have hV0 : ∀ τ, ‖pathMeanSymbol n (-p τ)‖ ≤ Cv := fun τ ↦
      (norm_pathMeanSymbol_neg_le hn (p τ)).trans
        (mul_le_mul (hexp _ (hpi' τ)) (hu0 τ) (norm_nonneg _) he)
    have hρ : ∀ τ, ‖coarseDiffSymbol (p τ)‖ ≤ Bρ ∧ ‖coarseDiffSymbol (-p τ)‖ ≤ Bρ := by
      intro τ
      have h1 : Real.exp |(p τ).im| ≤ Real.exp 1 := Real.exp_le_exp.2 (by linarith [hpi' τ])
      refine ⟨(norm_coarseDiffSymbol_le _).trans (by linarith),
        (norm_coarseDiffSymbol_le _).trans ?_⟩
      rw [Complex.neg_im, abs_neg]
      linarith
    have hΛ : ‖lineFormSymbol n p μ ν‖ ≤ L :=
      (norm_lineFormSymbol_le hc hBρ hN hP.1 hDn hU0 hρ μ ν).trans (le_add_of_nonneg_right hLω)
    have hω : ‖lineGaugeSymbol n p ν‖ ≤ L :=
      (norm_lineGaugeSymbol_le hc hBρ hN hG.1 hP.1 hDn hU0 (fun τ ↦ (hρ τ).2) ν).trans
        (le_add_of_nonneg_left hLΛ)
    have hz : ‖fineDiffSymbol n (aliasPoint p 0 α) * lineLandauSymbol n p 0 μ ν‖ ≤ Cd * H0 := by
      rw [norm_mul, aliasPoint_zero]
      exact mul_le_mul (hd0 α) (norm_lineLandauSymbol_zero_le hc hBU hCv hCd hBρ hN hG.1 hP.1 hDn
        hX hY hU0 hV0 hd0 (fun τ ↦ (hρ τ).2) hu0 μ ν) (norm_nonneg _) hCd
    have hmb : ∀ m ∈ nonzeroAliases (ι := ι) n,
        ‖fineDiffSymbol n (aliasPoint p m α) * lineLandauSymbol n p m μ ν‖ ≤
          Ch * ∏ σ, max 1 |(m σ : ℝ)| ^ (-b) := by
      intro m hm
      obtain ⟨hm0, hmb⟩ := mem_erase.1 hm
      refine norm_fineDiffSymbol_mul_lineLandauSymbol_le hm0 hCu hCv hCd hcD hL (hu m hmb)
        (fun σ ↦ ?_) (hdd m hmb) (hDm m hm) hΛ hω
      rw [hCv_def, mul_div_assoc]
      exact (norm_pathMeanSymbol_neg_le hn _).trans (mul_le_mul
        (hexp _ (by rw [aliasPoint_im]; exact hpi' σ)) (hu m hmb σ) (norm_nonneg _) he)
    exact norm_sum_blockOffsets_cexp_mul_le hn0 hr hpi' hb hCh hz hmb
  · intro hrZ σ hσ
    obtain ⟨hp'r, hp'i, hσ1, hσ2⟩ := update_add_two_pi_mem_strip hδπ hpr hpi hσ
    obtain ⟨-, -, -, hD0', -, -, -, -, -, -⟩ := hstrip n hn _ hp'r hp'i
    obtain ⟨-, hN', hG', hP'⟩ := reg _ hp'r hp'i
    exact lineLandauDiffKernelSymbol_update_add_two_pi hNreg hGreg hPreg hn hrZ (hD0 σ hσ1)
      (hD0' σ hσ2) hN' hG' hP' α μ ν

/-- **The derivative kernel symbol along one coordinate through a real base point**: the form of
`exists_lineLandauDiffKernelSymbol_strip` used for the contour shift. -/
theorem exists_lineLandauDiffKernelSymbol_update_strip :
    ∃ κ > 0, ∃ δ > 0, ∃ M : ℝ, ∀ n : ℕ, Odd n → ∀ r : ι → ℝ, (∀ σ, |r σ| ≤ 1 / 2) →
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
