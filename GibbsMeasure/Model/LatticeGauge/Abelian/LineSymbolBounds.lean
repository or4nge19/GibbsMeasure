/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.Abelian.LineSymbol
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Bounds on the straight-line minimiser symbols

For odd block side `n`, the symbols of `GibbsMeasure.Model.LatticeGauge.Abelian.LineSymbol`
satisfy bounds uniform in `n`.

* `lineMeanSymbol_mul_fineSineSymbol`: `u(s) s_n(s) = 2 sin (s / 2)`;
  `fineDiffSymbol_eq`: `d(s) = i e^{i s / 2n} s_n(s)`; the `2π n`-periodicity of `u`, `d`, `V`,
  `s_n²`.
* **Real positivity** on the real cube `|p_σ| ≤ π` (with `a = 2 / π`, `d = #ι`):
  `u(p_σ) ≥ a` (`le_lineMeanSymbol`), `D(q_m) > 0` for the nonzero aliases
  (`fineLapSymbol_aliasPoint_pos`), `N_μ ≥ a^{2d+2}` (`le_aliasN`), `N_G ≥ a^{2d}`
  (`le_aliasNG`), `Π ≥ a^{(2d+2)d}` (`le_aliasPi`, from the `Π` identity when `D_0 ≠ 0`), and
  `D_0 > 0` for `p ≠ 0` (`fineLapSymbol_ofReal_pos_of_ne_zero`). The inequalities are in the
  order of `ComplexOrder`: the symbols are real there.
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

end LatticeGauge.Abelian
