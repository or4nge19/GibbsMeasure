/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Data.Nat.Choose.Central
public import GibbsMeasure.Mathlib.Analysis.Normed.Algebra.ExpLipschitz
public import GibbsMeasure.Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# The heat kernel of the lattice `ℤ` and the gradient of its semigroup

For a unit `u` of a real Banach algebra (the shift `S` of sequences on `ℤ`, or the translation by
a lattice step on functions on a torus), `u + u⁻¹ - 2 = 4 (L - 1)` with
`L = u⁻¹ (1 + u)² / 4`, so the semigroup is the Poisson average of binomial walks:
`exp (τ (u + u⁻¹ - 2)) = ∑_N e^{-4τ} τ^N / N! · u^{-N} (u + 1)^{2N}`
(`NormedSpace.hasSum_exp_smul_add_inv_sub_two`). Its kernel is
`p_τ(n) = ∑_N e^{-4τ} τ^N C(2N, N + |n|) / N!` (`latticeHeatKernel`; `= e^{-2τ} I_n(2τ)`).

## Main statements

* `latticeHeatKernel_nonneg`, `latticeHeatKernel_neg`, `latticeHeatKernel_le_of_natAbs_le`:
  `p_τ ≥ 0`, symmetric, and nonincreasing in `|n|` (termwise, from the unimodality of the binomial
  rows: `Nat.choose_two_mul_add_le_of_le`; this replaces the positive ODE of rs17 §15.2).
* `latticeHeatKernel_zero_le_inv_sqrt`: `p_τ(0) ≤ (4τ)^{-1/2}` for `τ > 0`, from
  `C(2N, N)² (2N + 1) ≤ 16^N` (`Nat.centralBinom_sq_mul_le`) and the arithmetic-geometric mean
  against the Poisson weights; `latticeHeatKernel_zero_le_min`: **rs17 (15.4)**,
  `p_τ(0) ≤ min (1, τ^{-1/2})`.
* `norm_add_one_pow_mul_sub_one_le`: `‖(u + 1)^{2N} (u - 1)‖ ≤ 2 C(2N, N)` when every power of
  `u` has norm at most one (the coefficients of `(X + 1)^{2N} (X - 1)` telescope).
* `NormedSpace.norm_sub_one_mul_exp_smul_add_inv_sub_two_le`: **the gradient of the semigroup**,
  `‖(u - 1) exp (τ (u + u⁻¹ - 2))‖ ≤ 2 p_τ(0)` for `‖u‖, ‖u⁻¹‖, ‖1‖ ≤ 1`: the `ℓ¹` norm of the
  differenced kernel, with no Fourier analysis and no mesh or volume dependence.
* `NormedSpace.exp_add_smul_one`, `NormedSpace.norm_exp_smul_sub_smul_one_le_one`: a central
  shift scales the exponential; `‖exp (t (K - c))‖ ≤ 1` for `‖K‖ ≤ c`, `t ≥ 0`.
* `NormedSpace.hasSum_latticeHeatKernel_smul_zpow`: **the kernel identity**
  `exp (τ (u + u⁻¹ - 2)) = ∑_{n ∈ ℤ} p_τ(n) u^n` for every unit `u` (regrouping the binomial rows);
  `hasSum_latticeHeatKernel`: mass one; `latticeHeatKernel_le_pow_div_factorial`:
  `p_τ(n) ≤ (4τ)^{|n|} / |n|!`, so every moment is finite.
* `hasSum_abs_mul_abs_latticeHeatKernel_sub`: **rs17 (24.2)**, `∑ |n| |p_τ(n+1) - p_τ(n)| = 1`;
  `hasSum_abs_latticeHeatKernel_sub`: `∑ |p_τ(n+1) - p_τ(n)| = 2 p_τ(0)`;
  `latticeHeatKernel_diff_moment_le`: the `β`-moment `≤ τ^{-(1-β)/2}` (rs17 (24.1), (24.3) for one
  difference, sharp).
* `NormedSpace.norm_sub_one_mul_exp_smul_add_inv_sub_two_apply_le`: **the gradient on Hölder
  vectors** (rs17 (24.4)): `‖U^n g - g‖ ≤ F |n|^β` for all `n` gives
  `‖(U - 1) exp (τ (U + U⁻¹ - 2)) g‖ ≤ F τ^{-(1-β)/2}`.
* `hasSum_latticeHeatKernel_mul_exp`: **the exponential moment** (the kernel identity at `u = e^s`),
  `∑_n p_τ(n) e^{s n} = exp (τ (e^s + e^{-s} - 2))`; `hasSum_le_latticeHeatKernel_mul_exp_abs`:
  `∑_n p_τ(n) e^{s |n|} ≤ 2 exp (τ (e^s + e^{-s} - 2))`;
  `hasSum_le_abs_latticeHeatKernel_sub_mul_exp_abs`: the differenced kernel gains the factor
  `e^s - e^{-s}`, `∑_n |p_τ(n+1) - p_τ(n)| e^{s |n|} ≤ (e^s - e^{-s}) exp (τ (e^s + e^{-s} - 2))
  + 2 p_τ(0)` (the far tails of rs17 §30.1).

Searched (2026-10-30): Mathlib `d13f23b7` has `NormedSpace.exp` and `Matrix.exp`, but no discrete
heat kernel, no modified Bessel function `I_n`, no positivity of the exponential of a Metzler
operator and no Markov generator semigroup; the carrier has only symbol-level lattice heat
integrals (`Gaussian/LatticeHeat`, `Gaussian/LatticeResolvent`); MCMC's `Matrix.IsMLMatrix`
covers finite irreducible matrices only.
-/

@[expose] public section

open scoped Nat
open Finset

/-! ### Binomial coefficients -/

namespace Nat

/-- `choose n` is nonincreasing from the middle on: `choose n (r + 1) ≤ choose n r` for
`n ≤ 2 r + 1`; the mirror of `Nat.choose_le_succ_of_lt_half_left`. -/
theorem choose_succ_le_of_le_two_mul_add_one {n r : ℕ} (h : n ≤ 2 * r + 1) :
    n.choose (r + 1) ≤ n.choose r := by
  refine Nat.le_of_mul_le_mul_right ?_ (Nat.succ_pos r)
  rw [Nat.choose_succ_right_eq]
  exact Nat.mul_le_mul_left _ (by omega)

/-- The right half of the row `2 N` is nonincreasing: `C(2N, N + b) ≤ C(2N, N + a)` for
`a ≤ b`. -/
theorem choose_two_mul_add_le_of_le {N a b : ℕ} (h : a ≤ b) :
    (2 * N).choose (N + b) ≤ (2 * N).choose (N + a) := by
  induction b, h using Nat.le_induction with
  | base => exact le_rfl
  | succ b _ ih =>
    exact (choose_succ_le_of_le_two_mul_add_one (n := 2 * N) (r := N + b) (by omega)).trans ih

/-- **The squared central binomial coefficient**: `C(2N, N)² (2N + 1) ≤ 16^N`, that is
`C(2N, N) / 4^N ≤ (2N + 1)^{-1/2}`. -/
theorem centralBinom_sq_mul_le (N : ℕ) : N.centralBinom ^ 2 * (2 * N + 1) ≤ 16 ^ N := by
  induction N with
  | zero => simp
  | succ n ih =>
    have h := succ_mul_centralBinom_succ n
    have hp : (2 * n + 1) * (2 * n + 3) ≤ 4 * (n + 1) ^ 2 := by nlinarith
    refine Nat.le_of_mul_le_mul_left ?_ (by positivity : 0 < (n + 1) ^ 2)
    calc (n + 1) ^ 2 * ((n + 1).centralBinom ^ 2 * (2 * (n + 1) + 1))
        = ((n + 1) * (n + 1).centralBinom) ^ 2 * (2 * n + 3) := by ring
      _ = 4 * (2 * n + 1) * ((2 * n + 1) * (2 * n + 3)) * n.centralBinom ^ 2 := by
          rw [h]; ring
      _ ≤ 4 * (2 * n + 1) * (4 * (n + 1) ^ 2) * n.centralBinom ^ 2 := by gcongr
      _ = (n + 1) ^ 2 * 16 * (n.centralBinom ^ 2 * (2 * n + 1)) := by ring
      _ ≤ (n + 1) ^ 2 * 16 * 16 ^ n := by gcongr
      _ = (n + 1) ^ 2 * 16 ^ (n + 1) := by ring

end Nat

/-! ### The kernel -/

/-- **The heat kernel of the lattice `ℤ`**,
`p_τ(n) = ∑_N e^{-4τ} τ^N C(2N, N + |n|) / N!`: the convolution kernel of the semigroup
`exp (τ (S + S⁻¹ - 2))` of the unit shift `S` (`hasSum_exp_smul_add_inv_sub_two`); `p_τ = e^{-2τ}
I_n(2τ)` with `I_n` the modified Bessel function. -/
noncomputable def latticeHeatKernel (τ : ℝ) (n : ℤ) : ℝ :=
  ∑' N : ℕ, Real.exp (-(4 * τ)) * (τ ^ N / N !) * (2 * N).choose (N + n.natAbs)

theorem summable_latticeHeatKernel (τ : ℝ) (n : ℤ) :
    Summable fun N : ℕ ↦ Real.exp (-(4 * τ)) * (τ ^ N / N !) * (2 * N).choose (N + n.natAbs) := by
  refine Summable.of_norm_bounded ((Real.summable_pow_div_factorial (4 * |τ|)).mul_left
    (Real.exp (-(4 * τ)))) fun N ↦ ?_
  have hc : ((2 * N).choose (N + n.natAbs) : ℝ) ≤ 4 ^ N := by
    have h := Nat.choose_le_two_pow (2 * N) (N + n.natAbs)
    rw [pow_mul] at h
    exact_mod_cast h
  calc ‖Real.exp (-(4 * τ)) * (τ ^ N / N !) * ((2 * N).choose (N + n.natAbs) : ℝ)‖
      = Real.exp (-(4 * τ)) * (|τ| ^ N / N !) * (2 * N).choose (N + n.natAbs) := by
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _), abs_div, abs_pow,
          Nat.abs_cast, Nat.abs_cast]
    _ ≤ Real.exp (-(4 * τ)) * (|τ| ^ N / N !) * 4 ^ N := by gcongr
    _ = Real.exp (-(4 * τ)) * ((4 * |τ|) ^ N / N !) := by ring

theorem latticeHeatKernel_nonneg {τ : ℝ} (hτ : 0 ≤ τ) (n : ℤ) : 0 ≤ latticeHeatKernel τ n :=
  tsum_nonneg fun N ↦ by positivity

/-- **Symmetry**: `p_τ(-n) = p_τ(n)`. -/
@[simp]
theorem latticeHeatKernel_neg (τ : ℝ) (n : ℤ) :
    latticeHeatKernel τ (-n) = latticeHeatKernel τ n := by
  simp [latticeHeatKernel]

/-- **Monotonicity in `|n|`**: `p_τ(m) ≤ p_τ(n)` for `|n| ≤ |m|`, termwise from the
unimodality of the binomial coefficients. -/
theorem latticeHeatKernel_le_of_natAbs_le {τ : ℝ} (hτ : 0 ≤ τ) {m n : ℤ}
    (h : n.natAbs ≤ m.natAbs) : latticeHeatKernel τ m ≤ latticeHeatKernel τ n :=
  Summable.tsum_le_tsum (fun N ↦ by
      gcongr
      exact_mod_cast Nat.choose_two_mul_add_le_of_le h)
    (summable_latticeHeatKernel τ m) (summable_latticeHeatKernel τ n)

/-- At time zero the kernel is the unit mass at `0`. -/
theorem latticeHeatKernel_zero_left (n : ℤ) :
    latticeHeatKernel 0 n = if n = 0 then 1 else 0 := by
  rw [latticeHeatKernel, tsum_eq_single 0 fun N hN ↦ by simp [zero_pow hN]]
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · simp [hn, Nat.choose_eq_zero_of_lt (Int.natAbs_pos.2 hn)]

/-- The return probability is at most one: `p_τ(0) ≤ 1`, since `C(2N, N) ≤ 4^N`. -/
theorem latticeHeatKernel_zero_le_one {τ : ℝ} (hτ : 0 ≤ τ) : latticeHeatKernel τ 0 ≤ 1 := by
  have h1 := NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (4 * τ)
  rw [← Real.exp_eq_exp_ℝ] at h1
  have hg := h1.mul_left (Real.exp (-(4 * τ)))
  rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at hg
  refine hasSum_le (fun N ↦ ?_) (summable_latticeHeatKernel τ 0).hasSum hg
  have hc : ((2 * N).choose N : ℝ) ≤ 4 ^ N := by
    have h := Nat.choose_le_two_pow (2 * N) N
    rw [pow_mul] at h
    exact_mod_cast h
  simp only [Int.natAbs_zero, add_zero, smul_eq_mul]
  calc Real.exp (-(4 * τ)) * (τ ^ N / N !) * ((2 * N).choose N : ℝ)
      ≤ Real.exp (-(4 * τ)) * (τ ^ N / N !) * 4 ^ N := by gcongr
    _ = Real.exp (-(4 * τ)) * ((N ! : ℝ)⁻¹ * (4 * τ) ^ N) := by ring

/-- **The return probability decays like `τ^{-1/2}`**: `p_τ(0) ≤ (4τ)^{-1/2}` for `τ > 0`.
With `c_N = C(2N, N) / 4^N ≤ (N + 1)^{-1/2}` (`Nat.centralBinom_sq_mul_le`) and the Poisson
weights `w_N = e^{-x} x^N / N!`, `x = 4τ`: `c_N ≤ (2√x)⁻¹ (1 + x / (N + 1))`, and
`∑ w_N = 1`, `∑ w_N / (N + 1) ≤ x⁻¹`. -/
theorem latticeHeatKernel_zero_le_inv_sqrt {τ : ℝ} (hτ : 0 < τ) :
    latticeHeatKernel τ 0 ≤ (√(4 * τ))⁻¹ := by
  set x := 4 * τ with hx
  have hx0 : 0 < x := by positivity
  set y := √x with hy
  have hy0 : 0 < y := Real.sqrt_pos.2 hx0
  have hyx : y ^ 2 = x := Real.sq_sqrt hx0.le
  have h1 := NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) x
  rw [← Real.exp_eq_exp_ℝ] at h1
  have h2 := (hasSum_nat_add_iff' 1).2 h1
  simp only [sum_range_one, pow_zero, Nat.factorial_zero, Nat.cast_one, inv_one,
    one_smul] at h2
  have hg := (h1.add h2).mul_left (y / 2 * x⁻¹ * Real.exp (-x))
  refine (hasSum_le (fun N ↦ ?_) (summable_latticeHeatKernel τ 0).hasSum hg).trans ?_
  · have hc := Nat.centralBinom_sq_mul_le N
    rw [Nat.centralBinom_eq_two_mul_choose] at hc
    set c : ℝ := ((2 * N).choose N : ℝ) / 4 ^ N with hcdef
    have hc2 : c ^ 2 * (N + 1) ≤ 1 := by
      have h16 : (((2 * N).choose N : ℕ) : ℝ) ^ 2 * (2 * N + 1) ≤ 16 ^ N := by exact_mod_cast hc
      have h4 : ((4 : ℝ) ^ N) ^ 2 = 16 ^ N := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
      rw [hcdef, div_pow, h4, div_mul_eq_mul_div, div_le_one (by positivity)]
      nlinarith [sq_nonneg (((2 * N).choose N : ℕ) : ℝ)]
    have hc0 : 0 ≤ c := by positivity
    have key : c ≤ 1 / (2 * y) + y / (2 * (N + 1)) := by
      rw [div_add_div _ _ (by positivity) (by positivity), le_div_iff₀ (by positivity)]
      nlinarith [sq_nonneg (c * (N + 1) - y)]
    have hF : 0 ≤ Real.exp (-x) * x ^ N / N ! := by positivity
    have hτN : τ ^ N = x ^ N / 4 ^ N := by rw [hx, mul_pow]; field_simp
    simp only [Int.natAbs_zero, add_zero, smul_eq_mul]
    calc Real.exp (-x) * (τ ^ N / N !) * ((2 * N).choose N : ℝ)
        = Real.exp (-x) * x ^ N / N ! * c := by rw [hτN, hcdef]; field_simp
      _ ≤ Real.exp (-x) * x ^ N / N ! * (1 / (2 * y) + y / (2 * (N + 1))) := by gcongr
      _ = y / 2 * x⁻¹ * Real.exp (-x) *
            (((N ! : ℝ))⁻¹ * x ^ N + (((N + 1) ! : ℕ) : ℝ)⁻¹ * x ^ (N + 1)) := by
          rw [Nat.factorial_succ, ← hyx]; push_cast; field_simp; ring
  · have he : Real.exp (-x) * (Real.exp x + (Real.exp x - 1)) ≤ 2 := by
      rw [mul_add, mul_sub, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
      linarith [Real.exp_pos (-x)]
    calc y / 2 * x⁻¹ * Real.exp (-x) * (Real.exp x + (Real.exp x - 1))
        = y / 2 * x⁻¹ * (Real.exp (-x) * (Real.exp x + (Real.exp x - 1))) := by ring
      _ ≤ y / 2 * x⁻¹ * 2 := by gcongr
      _ = y⁻¹ := by rw [← hyx]; field_simp

/-- **rs17 (15.4)**: `p_τ(0) ≤ min (1, τ^{-1/2})` for `τ > 0`. The hypothesis `τ > 0` is forced:
`p_0(0) = 1` (`latticeHeatKernel_zero_left`) while `0 ^ (-1/2) = 0` in Lean. -/
theorem latticeHeatKernel_zero_le_min {τ : ℝ} (hτ : 0 < τ) :
    latticeHeatKernel τ 0 ≤ min 1 (τ ^ (-(1 / 2 : ℝ))) := by
  refine le_min (latticeHeatKernel_zero_le_one hτ.le)
    ((latticeHeatKernel_zero_le_inv_sqrt hτ).trans ?_)
  rw [Real.rpow_neg hτ.le, ← Real.sqrt_eq_rpow]
  have : √τ ≤ √(4 * τ) := Real.sqrt_le_sqrt (by linarith)
  exact inv_anti₀ (Real.sqrt_pos.2 hτ) this

/-! ### Tails and moments -/

/-- **The tail of the kernel**: `p_τ(n) ≤ (4τ)^{|n|} / |n|!` for `τ ≥ 0`, since `C(2N, N + |n|)`
vanishes for `N < |n|`, is at most `4^N`, and `j! |n|! ≤ (j + |n|)!`. -/
theorem latticeHeatKernel_le_pow_div_factorial {τ : ℝ} (hτ : 0 ≤ τ) (n : ℤ) :
    latticeHeatKernel τ n ≤ (4 * τ) ^ n.natAbs / n.natAbs ! := by
  set k := n.natAbs
  have hs := summable_latticeHeatKernel τ n
  have h1 := NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (4 * τ)
  rw [← Real.exp_eq_exp_ℝ] at h1
  have hg := h1.mul_left (Real.exp (-(4 * τ)) * ((4 * τ) ^ k / k !))
  rw [mul_comm _ (Real.exp _), ← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero,
    one_mul] at hg
  rw [latticeHeatKernel, ← hs.sum_add_tsum_nat_add k, sum_eq_zero fun N hN ↦ ?_, zero_add]
  · refine hasSum_le (fun j ↦ ?_) ((summable_nat_add_iff k).2 hs).hasSum hg
    have hc : ((2 * (j + k)).choose (j + k + k) : ℝ) ≤ 4 ^ (j + k) := by
      have h := Nat.choose_le_two_pow (2 * (j + k)) (j + k + k)
      rw [pow_mul] at h
      exact_mod_cast h
    have hf : ((j ! : ℕ) : ℝ) * (k ! : ℕ) ≤ ((j + k) ! : ℕ) := by
      exact_mod_cast Nat.le_of_dvd (Nat.factorial_pos _)
        (Nat.factorial_mul_factorial_dvd_factorial_add j k)
    simp only [smul_eq_mul]
    calc Real.exp (-(4 * τ)) * (τ ^ (j + k) / ((j + k) ! : ℝ)) *
          ((2 * (j + k)).choose (j + k + k) : ℝ)
        ≤ Real.exp (-(4 * τ)) * (τ ^ (j + k) / ((j + k) ! : ℝ)) * 4 ^ (j + k) := by gcongr
      _ = Real.exp (-(4 * τ)) * ((4 * τ) ^ (j + k) / ((j + k) ! : ℝ)) := by rw [mul_pow]; ring
      _ ≤ Real.exp (-(4 * τ)) * ((4 * τ) ^ (j + k) / ((j ! : ℝ) * (k ! : ℝ))) := by gcongr
      _ = Real.exp (-(4 * τ)) * ((4 * τ) ^ k / k !) * ((j ! : ℝ)⁻¹ * (4 * τ) ^ j) := by
          rw [pow_add]; field_simp
  · rw [Nat.choose_eq_zero_of_lt (by have := mem_range.1 hN; omega), Nat.cast_zero, mul_zero]

/-- **Every moment of the kernel is finite**: `n ↦ |n|^k p_τ(n)` is summable on `ℤ` for `τ ≥ 0`
(`|n|^k ≤ k! e^{|n|}` and `latticeHeatKernel_le_pow_div_factorial`). -/
theorem summable_natAbs_pow_mul_latticeHeatKernel {τ : ℝ} (hτ : 0 ≤ τ) (k : ℕ) :
    Summable fun n : ℤ ↦ (n.natAbs : ℝ) ^ k * latticeHeatKernel τ n := by
  have hN : Summable fun m : ℕ ↦ (m : ℝ) ^ k * latticeHeatKernel τ m := by
    refine Summable.of_nonneg_of_le (fun m ↦ mul_nonneg (by positivity)
      (latticeHeatKernel_nonneg hτ _)) (fun m ↦ ?_)
      ((Real.summable_pow_div_factorial (Real.exp 1 * (4 * τ))).mul_left (k ! : ℝ))
    have hm : (m : ℝ) ^ k ≤ k ! * Real.exp 1 ^ m := by
      have := Real.pow_div_factorial_le_exp (m : ℝ) (Nat.cast_nonneg m) k
      rw [div_le_iff₀ (by positivity)] at this
      rw [Real.exp_one_pow]
      linarith
    have ht := latticeHeatKernel_le_pow_div_factorial hτ m
    rw [Int.natAbs_natCast] at ht
    calc (m : ℝ) ^ k * latticeHeatKernel τ m
        ≤ (k ! * Real.exp 1 ^ m) * ((4 * τ) ^ m / m !) :=
          mul_le_mul hm ht (latticeHeatKernel_nonneg hτ _) (by positivity)
      _ = k ! * ((Real.exp 1 * (4 * τ)) ^ m / m !) := by rw [mul_pow]; ring
  exact Summable.of_nat_of_neg (by simpa using hN) (by simpa using hN)

/-- The first absolute moment: `n ↦ |n| p_τ(n)` is summable for `τ ≥ 0`. -/
theorem summable_abs_mul_latticeHeatKernel {τ : ℝ} (hτ : 0 ≤ τ) :
    Summable fun n : ℤ ↦ |(n : ℝ)| * latticeHeatKernel τ n := by
  simpa [Nat.cast_natAbs] using summable_natAbs_pow_mul_latticeHeatKernel hτ 1

/-! ### The semigroup of `u + u⁻¹ - 2` in a Banach algebra -/

open Polynomial in
/-- **The `ℓ¹` norm of the difference of a binomial row**: if every power of `u` has norm at most
one, `‖(u + 1)^{2N} (u - 1)‖ ≤ 2 C(2N, N)`. The coefficients of `(X + 1)^{2N} (X - 1)` are
`C(2N, j - 1) - C(2N, j)`, of one sign on each side of the middle, and telescope. -/
theorem norm_add_one_pow_mul_sub_one_le {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] {u : 𝔸}
    (hu : ∀ m : ℕ, ‖u ^ m‖ ≤ 1) (N : ℕ) :
    ‖(u + 1) ^ (2 * N) * (u - 1)‖ ≤ 2 * (2 * N).choose N := by
  set p : ℝ[X] := (X + C 1) ^ (2 * N) * (X - C 1) with hpdef
  have hp : (u + 1) ^ (2 * N) * (u - 1) = aeval u p := by simp [hpdef]
  have hdeg : p.natDegree < 2 * N + 2 := by
    have h3 := natDegree_mul_le (p := (X + C (1 : ℝ)) ^ (2 * N)) (q := X - C (1 : ℝ))
    have h4 := natDegree_pow_le (p := X + C (1 : ℝ)) (n := 2 * N)
    rw [natDegree_X_add_C] at h4
    rw [natDegree_X_sub_C] at h3
    rw [hpdef]
    omega
  have hcoeff0 : p.coeff 0 = -1 := by simp [hpdef, mul_coeff_zero, coeff_X_add_one_pow]
  have hcoeff : ∀ j, p.coeff (j + 1) = ((2 * N).choose j : ℝ) - (2 * N).choose (j + 1) := by
    intro j
    rw [hpdef, coeff_mul_X_sub_C, coeff_X_add_C_pow, coeff_X_add_C_pow]
    simp
  rw [hp, aeval_eq_sum_range' hdeg]
  refine (norm_sum_le _ _).trans ?_
  calc ∑ i ∈ range (2 * N + 2), ‖p.coeff i • u ^ i‖ ≤ ∑ i ∈ range (2 * N + 2), |p.coeff i| :=
        sum_le_sum fun i _ ↦ by
          rw [norm_smul, Real.norm_eq_abs]
          exact mul_le_of_le_one_right (abs_nonneg _) (hu i)
    _ = 2 * (2 * N).choose N := by
      rw [sum_range_succ', hcoeff0]
      simp_rw [hcoeff]
      rw [show 2 * N + 1 = N + (N + 1) by ring, sum_range_add]
      have hl : ∑ j ∈ range N, |((2 * N).choose j : ℝ) - (2 * N).choose (j + 1)| =
          ∑ j ∈ range N, (((2 * N).choose (j + 1) : ℝ) - (2 * N).choose j) :=
        sum_congr rfl fun j hj ↦ by
          rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 (by
            exact_mod_cast Nat.choose_le_succ_of_lt_half_left (by simp at hj; omega)))]
      have hr : ∑ k ∈ range (N + 1),
          |((2 * N).choose (N + k) : ℝ) - (2 * N).choose (N + k + 1)| =
          ∑ k ∈ range (N + 1), (((2 * N).choose (N + k) : ℝ) - (2 * N).choose (N + k + 1)) :=
        sum_congr rfl fun k _ ↦ abs_of_nonneg (sub_nonneg.2 (by
          exact_mod_cast Nat.choose_succ_le_of_le_two_mul_add_one (by omega)))
      have e1 := sum_range_sub (fun j ↦ ((2 * N).choose j : ℝ)) N
      have e2 := sum_range_sub' (fun k ↦ ((2 * N).choose (N + k) : ℝ)) (N + 1)
      beta_reduce at e1 e2
      simp only [← add_assoc, add_zero] at e2
      rw [hl, hr, e1, e2, Nat.choose_eq_zero_of_lt (by omega : 2 * N < N + N + 1)]
      simp only [abs_neg, abs_one, Nat.choose_zero_right, Nat.cast_one, Nat.cast_zero]
      ring

/-- **A binomial row as a Laurent polynomial**: for a unit `u`,
`u^{-N} (u + 1)^{2N} = ∑_{n ∈ ℤ} C(2N, N + |n|) u^n` (only `|n| ≤ N` contribute). -/
theorem hasSum_choose_natAbs_smul_zpow {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] (u : 𝔸ˣ)
    (N : ℕ) :
    HasSum (fun n : ℤ ↦ ((2 * N).choose (N + n.natAbs) : ℝ) • ((u ^ n : 𝔸ˣ) : 𝔸))
      ((↑u⁻¹ : 𝔸) ^ N * ((u : 𝔸) + 1) ^ (2 * N)) := by
  have hrow : ∀ j : ℕ, (2 * N).choose (N + ((j : ℤ) - N).natAbs) = (2 * N).choose j := by
    intro j
    rcases le_or_gt N j with h | h
    · congr 1; omega
    · rw [show N + ((j : ℤ) - N).natAbs = 2 * N - j by omega, Nat.choose_symm (by omega)]
  set g : ℕ → ℤ := fun j ↦ (j : ℤ) - N
  have hg : Function.Injective g := fun a b hab ↦ by simpa [g] using hab
  refine (hg.hasSum_iff fun n hn ↦ ?_).1 ?_
  · have hlt : n < -(N : ℤ) := by
      by_contra hc
      exact hn ⟨(n + N).toNat, by simp only [g]; omega⟩
    rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, zero_smul]
  · have hfin := hasSum_sum_of_ne_finset_zero (L := SummationFilter.unconditional ℕ)
      (s := range (2 * N + 1))
      (f := (fun n : ℤ ↦ ((2 * N).choose (N + n.natAbs) : ℝ) • ((u ^ n : 𝔸ˣ) : 𝔸)) ∘ g)
      fun j hj ↦ by
        simp only [Function.comp, g, hrow]
        rw [Nat.choose_eq_zero_of_lt (by simp at hj; omega), Nat.cast_zero, zero_smul]
    convert hfin using 1
    rw [(Commute.one_right (u : 𝔸)).add_pow, mul_sum]
    refine sum_congr rfl fun j _ ↦ ?_
    simp only [Function.comp, g, hrow, one_pow, mul_one]
    rw [show (j : ℤ) - N = -(N : ℤ) + j by ring, zpow_add, zpow_neg, zpow_natCast, zpow_natCast,
      ← inv_pow, Units.val_mul, Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val,
      Nat.cast_smul_eq_nsmul, nsmul_eq_mul, Nat.cast_comm, mul_assoc]

namespace NormedSpace

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸]

/-- **A central shift of the exponent scales the exponential**:
`exp (x + c • 1) = e^c • exp x`. -/
theorem exp_add_smul_one (x : 𝔸) (c : ℝ) : exp (x + c • (1 : 𝔸)) = Real.exp c • exp x := by
  let +nondep : NormedAlgebra ℚ 𝔸 := .restrictScalars ℚ ℝ 𝔸
  rw [exp_add_of_commute ((Commute.one_right x).smul_right c), ← Algebra.algebraMap_eq_smul_one,
    ← algebraMap_exp_comm, ← Real.exp_eq_exp_ℝ, Algebra.smul_def, Algebra.commutes]

/-- **The semigroup of a dominated generator is a contraction**: if `‖K‖ ≤ c` and `t ≥ 0`, then
`‖exp (t • (K - c • 1))‖ ≤ 1` (in an algebra with `‖1‖ ≤ 1`). -/
theorem norm_exp_smul_sub_smul_one_le_one (h1 : ‖(1 : 𝔸)‖ ≤ 1) {K : 𝔸} {c t : ℝ} (hK : ‖K‖ ≤ c)
    (ht : 0 ≤ t) : ‖exp (t • (K - c • (1 : 𝔸)))‖ ≤ 1 := by
  let +nondep : NormedAlgebra ℚ 𝔸 := .restrictScalars ℚ ℝ 𝔸
  rw [smul_sub, smul_smul, sub_eq_add_neg, ← neg_smul, exp_add_smul_one, norm_smul,
    Real.norm_of_nonneg (Real.exp_pos _).le]
  calc Real.exp (-(t * c)) * ‖exp (t • K)‖ ≤ Real.exp (-(t * c)) * Real.exp (t * c) := by
        gcongr
        refine (norm_exp_le_exp_norm h1 _).trans (Real.exp_le_exp.2 ?_)
        rw [norm_smul, Real.norm_of_nonneg ht]
        gcongr
    _ = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]

/-- **The series of the lattice heat semigroup**: for a unit `u`,
`exp (τ (u + u⁻¹ - 2)) = ∑_N e^{-4τ} τ^N / N! · u^{-N} (u + 1)^{2N}`, because
`u + u⁻¹ + 2 = u⁻¹ (u + 1)²`. -/
theorem hasSum_exp_smul_add_inv_sub_two (u : 𝔸ˣ) (τ : ℝ) :
    HasSum (fun N : ℕ ↦ (Real.exp (-(4 * τ)) * (τ ^ N / N !)) •
        ((↑u⁻¹ : 𝔸) ^ N * ((u : 𝔸) + 1) ^ (2 * N)))
      (exp (τ • ((u : 𝔸) + ↑u⁻¹ - 2))) := by
  set v : 𝔸 := ↑u⁻¹
  have hvu : v * u = 1 := u.inv_mul
  have hc : Commute v (((u : 𝔸) + 1) ^ 2) :=
    (((Commute.refl (u : 𝔸)).units_inv_left).add_right (Commute.one_right v)).pow_right 2
  have hsq : v * ((u : 𝔸) + 1) ^ 2 = (u : 𝔸) + v + 2 := by
    have h : v * ((u : 𝔸) + 1) ^ 2 = (v * u) * u + (v * u) + (v * u) + v := by noncomm_ring
    rw [h, hvu, one_mul, ← one_add_one_eq_two]
    abel
  have harg : τ • ((u : 𝔸) + v - 2) =
      τ • (v * ((u : 𝔸) + 1) ^ 2) + (-(4 * τ)) • (1 : 𝔸) := by
    rw [hsq]
    simp only [Algebra.smul_def, mul_one, map_neg, map_mul, map_ofNat]
    noncomm_ring
  rw [harg, exp_add_smul_one]
  have hs := (exp_series_hasSum_exp' (𝕂 := ℝ) (τ • (v * ((u : 𝔸) + 1) ^ 2))).const_smul
    (Real.exp (-(4 * τ)))
  convert hs using 1
  funext N
  rw [smul_pow, hc.mul_pow, ← pow_mul, smul_smul, smul_smul]
  congr 1
  ring

/-- **The gradient of the lattice heat semigroup is bounded by twice the return probability**
(rs17 §15.2): for a unit `u` with `‖u‖ ≤ 1`, `‖u⁻¹‖ ≤ 1` in an algebra with `‖1‖ ≤ 1`, and
`τ ≥ 0`, `‖(u - 1) exp (τ (u + u⁻¹ - 2))‖ ≤ 2 p_τ(0)`. For the shift of bounded sequences this
is the `ℓ¹` norm of the differenced kernel, `∑_n |p_τ(n + 1) - p_τ(n)| = 2 p_τ(0)`. -/
theorem norm_sub_one_mul_exp_smul_add_inv_sub_two_le (h1 : ‖(1 : 𝔸)‖ ≤ 1) (u : 𝔸ˣ)
    (hu : ‖(u : 𝔸)‖ ≤ 1) (hu' : ‖(↑u⁻¹ : 𝔸)‖ ≤ 1) {τ : ℝ} (hτ : 0 ≤ τ) :
    ‖((u : 𝔸) - 1) * exp (τ • ((u : 𝔸) + ↑u⁻¹ - 2))‖ ≤ 2 * latticeHeatKernel τ 0 := by
  have hpow : ∀ w : 𝔸, ‖w‖ ≤ 1 → ∀ m : ℕ, ‖w ^ m‖ ≤ 1 := fun w hw m ↦ by
    induction m with
    | zero => simpa using h1
    | succ m ih =>
      rw [pow_succ]
      exact (norm_mul_le _ _).trans ((mul_le_mul ih hw (norm_nonneg _) zero_le_one).trans
        (one_mul 1).le)
  set v : 𝔸 := ↑u⁻¹
  have huv : Commute (u : 𝔸) v := (Commute.refl (u : 𝔸)).units_inv_right
  refine ((hasSum_exp_smul_add_inv_sub_two u τ).mul_left ((u : 𝔸) - 1)).norm_le_of_bounded
    ((summable_latticeHeatKernel τ 0).hasSum.mul_left 2) fun N ↦ ?_
  have hc : Commute ((u : 𝔸) - 1) (((u : 𝔸) + 1) ^ (2 * N)) :=
    (((Commute.refl (u : 𝔸)).add_right (Commute.one_right _)).sub_left
      (Commute.one_left _)).pow_right _
  have hcv : Commute ((u : 𝔸) - 1) (v ^ N) := (huv.sub_left (Commute.one_left v)).pow_right N
  have hw : 0 ≤ Real.exp (-(4 * τ)) * (τ ^ N / N !) := by positivity
  rw [mul_smul_comm, ← mul_assoc, hcv.eq, mul_assoc, hc.eq, norm_smul, Real.norm_of_nonneg hw]
  simp only [Int.natAbs_zero, add_zero]
  calc Real.exp (-(4 * τ)) * (τ ^ N / N !) *
        ‖v ^ N * (((u : 𝔸) + 1) ^ (2 * N) * ((u : 𝔸) - 1))‖
      ≤ Real.exp (-(4 * τ)) * (τ ^ N / N !) * (1 * (2 * (2 * N).choose N)) := by
        gcongr
        exact (norm_mul_le _ _).trans (mul_le_mul (hpow v hu' N)
          (norm_add_one_pow_mul_sub_one_le (hpow _ hu) N) (norm_nonneg _) zero_le_one)
    _ = 2 * (Real.exp (-(4 * τ)) * (τ ^ N / N !) * (2 * N).choose N) := by ring

/-- **The kernel of the lattice heat semigroup** (rs17 §15.2): for a unit `u` of a real Banach
algebra and `τ ∈ ℝ`, `exp (τ (u + u⁻¹ - 2)) = ∑_{n ∈ ℤ} p_τ(n) u^n`, regrouping the binomial
rows of `hasSum_exp_smul_add_inv_sub_two` (`hasSum_choose_natAbs_smul_zpow`); the double series
converges absolutely since `‖u^n‖ ≤ (‖1‖ + 1) c^{|n|}`, `c = max (‖u‖, ‖u⁻¹‖, 1)`. -/
theorem hasSum_latticeHeatKernel_smul_zpow (u : 𝔸ˣ) (τ : ℝ) :
    HasSum (fun n : ℤ ↦ latticeHeatKernel τ n • ((u ^ n : 𝔸ˣ) : 𝔸))
      (exp (τ • ((u : 𝔸) + ↑u⁻¹ - 2))) := by
  set w : ℕ → ℝ := fun N ↦ Real.exp (-(4 * τ)) * (τ ^ N / N !)
  set F : ℕ × ℤ → 𝔸 := fun p ↦
    (w p.1 * (2 * p.1).choose (p.1 + p.2.natAbs)) • ((u ^ p.2 : 𝔸ˣ) : 𝔸) with hFdef
  have hrow : ∀ N, HasSum (fun n ↦ F (N, n))
      (w N • ((↑u⁻¹ : 𝔸) ^ N * ((u : 𝔸) + 1) ^ (2 * N))) := fun N ↦ by
    simpa only [F, mul_smul] using (hasSum_choose_natAbs_smul_zpow u N).const_smul (w N)
  have hcol : ∀ n, HasSum (fun N ↦ F (N, n)) (latticeHeatKernel τ n • ((u ^ n : 𝔸ˣ) : 𝔸)) :=
    fun n ↦ (summable_latticeHeatKernel τ n).hasSum.smul_const _
  set c := max (max ‖(u : 𝔸)‖ ‖(↑u⁻¹ : 𝔸)‖) 1 with hc
  set B := ‖(1 : 𝔸)‖ + 1
  have hc1 : 1 ≤ c := le_max_right _ _
  have hpow : ∀ (v : 𝔸), ‖v‖ ≤ c → ∀ k : ℕ, ‖v ^ k‖ ≤ B * c ^ k := by
    intro v hv k
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp [B]
    · calc ‖v ^ k‖ ≤ ‖v‖ ^ k := norm_pow_le' v hk
        _ ≤ c ^ k := by gcongr
        _ ≤ B * c ^ k := le_mul_of_one_le_left (by positivity)
            (by linarith [norm_nonneg (1 : 𝔸)])
  have hzpow : ∀ n : ℤ, ‖((u ^ n : 𝔸ˣ) : 𝔸)‖ ≤ B * c ^ n.natAbs := by
    rintro (k | k)
    · simpa using hpow (u : 𝔸) ((le_max_left _ _).trans (le_max_left _ _)) k
    · rw [zpow_negSucc, ← inv_pow, Units.val_pow_eq_pow_val, Int.natAbs_negSucc]
      exact hpow _ ((le_max_right _ _).trans (le_max_left _ _)) _
  have hbin : ∀ N : ℕ, HasSum (fun n : ℤ ↦ ((2 * N).choose (N + n.natAbs) : ℝ)) (4 ^ N) := by
    intro N
    have h := hasSum_choose_natAbs_smul_zpow (𝔸 := ℝ) 1 N
    simp only [one_zpow, Units.val_one, smul_eq_mul, mul_one, inv_one, one_pow, one_mul] at h
    convert h using 1
    rw [one_add_one_eq_two, pow_mul]
    norm_num
  have hle : ∀ N n, ‖F (N, n)‖ ≤ |w N| * B * c ^ N * ((2 * N).choose (N + n.natAbs) : ℝ) := by
    intro N n
    rw [hFdef, norm_smul, Real.norm_eq_abs, abs_mul, Nat.abs_cast]
    rcases le_or_gt n.natAbs N with hn | hn
    · calc |w N| * ((2 * N).choose (N + n.natAbs) : ℝ) * ‖((u ^ n : 𝔸ˣ) : 𝔸)‖
          ≤ |w N| * ((2 * N).choose (N + n.natAbs) : ℝ) * (B * c ^ N) := by
            gcongr
            exact (hzpow n).trans (by gcongr)
        _ = _ := by ring
    · rw [Nat.choose_eq_zero_of_lt (by omega)]
      simp
  have hF : Summable fun p ↦ ‖F p‖ := by
    refine (summable_prod_of_nonneg fun _ ↦ norm_nonneg _).2 ⟨fun N ↦ ?_, ?_⟩
    · exact Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (hle N)
        ((hbin N).summable.mul_left _)
    · refine Summable.of_nonneg_of_le (fun _ ↦ tsum_nonneg fun _ ↦ norm_nonneg _) (fun N ↦ ?_)
        ((Real.summable_pow_div_factorial (4 * c * |τ|)).mul_left (Real.exp (-(4 * τ)) * B))
      refine (hasSum_le (hle N) (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (hle N)
        ((hbin N).summable.mul_left _)).hasSum ((hbin N).mul_left _)).trans (le_of_eq ?_)
      simp only [w, abs_mul, abs_div, abs_pow, Nat.abs_cast, abs_of_pos (Real.exp_pos _)]
      rw [mul_pow, mul_pow]
      ring
  have hS := Summable.of_norm hF
  rw [← (hS.hasSum.prod_fiberwise hrow).unique (hasSum_exp_smul_add_inv_sub_two u τ)]
  exact ((Equiv.prodComm ℤ ℕ).hasSum_iff.2 hS.hasSum).prod_fiberwise hcol

end NormedSpace

/-! ### Mass, differences and moments of the kernel -/

/-- **The kernel has mass one**: `∑_n p_τ(n) = 1` (the kernel identity at `u = 1`). -/
theorem hasSum_latticeHeatKernel (τ : ℝ) : HasSum (latticeHeatKernel τ) 1 := by
  simpa [one_add_one_eq_two] using NormedSpace.hasSum_latticeHeatKernel_smul_zpow (𝔸 := ℝ) 1 τ

/-- **rs17 (24.2)**: `∑_n |n| |p_τ(n + 1) - p_τ(n)| = 1` for `τ ≥ 0`. Since `p_τ` is symmetric and
nonincreasing in `|n|`, `|n| |p_τ(n + 1) - p_τ(n)| = n (p_τ(n) - p_τ(n + 1))`, and
`∑ n p_τ(n + 1) = ∑ (n - 1) p_τ(n)`. -/
theorem hasSum_abs_mul_abs_latticeHeatKernel_sub {τ : ℝ} (hτ : 0 ≤ τ) :
    HasSum (fun n : ℤ ↦ |(n : ℝ)| * |latticeHeatKernel τ (n + 1) - latticeHeatKernel τ n|) 1 := by
  set p := latticeHeatKernel τ
  have hm : Summable fun n : ℤ ↦ (n : ℝ) * p n :=
    (summable_abs_mul_latticeHeatKernel hτ).of_norm_bounded fun n ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (latticeHeatKernel_nonneg hτ n)]
  have h1 : HasSum (fun n : ℤ ↦ ((n : ℝ) - 1) * p n) (∑' n : ℤ, (n : ℝ) * p n - 1) := by
    simpa only [sub_mul, one_mul] using hm.hasSum.sub (hasSum_latticeHeatKernel τ)
  have h2 : HasSum (fun n : ℤ ↦ (n : ℝ) * p (n + 1)) (∑' n : ℤ, (n : ℝ) * p n - 1) := by
    simpa [Function.comp_def] using (Equiv.addRight (1 : ℤ)).hasSum_iff.2 h1
  convert hm.hasSum.sub h2 using 1
  · funext n
    rcases le_or_gt 0 n with hn | hn
    · have hle : p (n + 1) ≤ p n := latticeHeatKernel_le_of_natAbs_le hτ (by omega)
      rw [abs_of_nonneg (by exact_mod_cast hn), abs_of_nonpos (by linarith)]
      ring
    · have hle : p n ≤ p (n + 1) := latticeHeatKernel_le_of_natAbs_le hτ (by omega)
      rw [abs_of_neg (by exact_mod_cast hn), abs_of_nonneg (by linarith)]
      ring
  · ring

/-- **The `ℓ¹` norm of the differenced kernel**: `∑_n |p_τ(n + 1) - p_τ(n)| = 2 p_τ(0)` for
`τ ≥ 0`; `|p_τ(n + 1) - p_τ(n)| = s(n) (p_τ(n) - p_τ(n + 1))` with `s = ±1` the sign of
`n + 1/2`, and `s(n - 1) = s(n)` except at `n = 0`. -/
theorem hasSum_abs_latticeHeatKernel_sub {τ : ℝ} (hτ : 0 ≤ τ) :
    HasSum (fun n : ℤ ↦ |latticeHeatKernel τ (n + 1) - latticeHeatKernel τ n|)
      (2 * latticeHeatKernel τ 0) := by
  set p := latticeHeatKernel τ
  set s : ℤ → ℝ := fun n ↦ if 0 ≤ n then 1 else -1 with hs
  have hsp : Summable fun n : ℤ ↦ s n * p n :=
    (hasSum_latticeHeatKernel τ).summable.of_norm_bounded fun n ↦ by
      have h1 : |s n| = 1 := by simp only [hs]; split_ifs <;> simp
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (latticeHeatKernel_nonneg hτ n), h1, one_mul]
  have h1 : HasSum (fun m : ℤ ↦ s (m - 1) * p m) (∑' n, s n * p n - 2 * p 0) := by
    convert hsp.hasSum.sub (hasSum_ite_eq (0 : ℤ) (2 * p 0)) using 1
    funext m
    rcases lt_trichotomy m 0 with hm | rfl | hm
    · simp [hs, hm.ne, show ¬ (1 ≤ m) by omega, show ¬ (0 ≤ m) by omega]
    · simp [hs]; ring
    · simp [hs, hm.ne', show 1 ≤ m by omega, hm.le]
  have h2 : HasSum (fun n : ℤ ↦ s n * p (n + 1)) (∑' n, s n * p n - 2 * p 0) := by
    simpa [Function.comp_def] using (Equiv.addRight (1 : ℤ)).hasSum_iff.2 h1
  convert hsp.hasSum.sub h2 using 1
  · funext n
    rcases le_or_gt 0 n with hn | hn
    · have hle : p (n + 1) ≤ p n := latticeHeatKernel_le_of_natAbs_le hτ (by omega)
      simp only [hs, hn, ↓reduceIte]
      rw [abs_of_nonpos (by linarith)]
      ring
    · have hle : p n ≤ p (n + 1) := latticeHeatKernel_le_of_natAbs_le hτ (by omega)
      simp only [hs, not_le.2 hn, ↓reduceIte]
      rw [abs_of_nonneg (by linarith)]
      ring
  · ring

/-- The `β`-moments of the differenced kernel are finite, `0 ≤ β ≤ 1`. -/
theorem summable_rpow_mul_abs_latticeHeatKernel_sub {τ β : ℝ} (hτ : 0 ≤ τ) (hβ0 : 0 ≤ β)
    (hβ1 : β ≤ 1) :
    Summable fun n : ℤ ↦
      |(n : ℝ)| ^ β * |latticeHeatKernel τ (n + 1) - latticeHeatKernel τ n| := by
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ ?_)
    ((hasSum_abs_mul_abs_latticeHeatKernel_sub hτ).summable.add
      (hasSum_abs_latticeHeatKernel_sub hτ).summable)
  calc |(n : ℝ)| ^ β * |latticeHeatKernel τ (n + 1) - latticeHeatKernel τ n|
      ≤ (|(n : ℝ)| + 1) * |latticeHeatKernel τ (n + 1) - latticeHeatKernel τ n| := by
        gcongr
        exact Real.rpow_le_add_one (abs_nonneg _) hβ0 hβ1
    _ = _ := by ring

/-- **The `β`-moment of the differenced kernel** (rs17 (24.1), (24.3) for one difference in one
dimension): for `τ > 0` and `0 ≤ β ≤ 1`, `∑_n |n|^β |p_τ(n + 1) - p_τ(n)| ≤ τ^{-(1-β)/2}`. The
tangent bound `x^β ≤ y^β (β x / y + 1 - β)` at `y = √τ` interpolates between the first moment
(`= 1`, `hasSum_abs_mul_abs_latticeHeatKernel_sub`) and the `ℓ¹` norm (`= 2 p_τ(0) ≤ τ^{-1/2}`). -/
theorem latticeHeatKernel_diff_moment_le {τ β : ℝ} (hτ : 0 < τ) (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) :
    ∑' n : ℤ, |(n : ℝ)| ^ β * |latticeHeatKernel τ (n + 1) - latticeHeatKernel τ n| ≤
      τ ^ (-(1 - β) / 2) := by
  set y := √τ with hy
  have hy0 : 0 < y := Real.sqrt_pos.2 hτ
  have htan : ∀ x : ℝ, 0 ≤ x → x ^ β ≤ y ^ β * (β * (x / y) + (1 - β)) := fun x hx ↦ by
    have h := rpow_one_add_le_one_add_mul_self (s := x / y - 1)
      (by linarith [div_nonneg hx hy0.le]) hβ0 hβ1
    rw [add_sub_cancel] at h
    calc x ^ β = y ^ β * (x / y) ^ β := by
          rw [← Real.mul_rpow hy0.le (div_nonneg hx hy0.le), mul_div_cancel₀ _ hy0.ne']
      _ ≤ y ^ β * (β * (x / y) + (1 - β)) := by gcongr; linarith
  have hdom := ((hasSum_abs_mul_abs_latticeHeatKernel_sub hτ.le).mul_left (β / y)).add
    ((hasSum_abs_latticeHeatKernel_sub hτ.le).mul_left (1 - β)) |>.mul_left (y ^ β)
  refine (hasSum_le (fun n ↦ ?_) (summable_rpow_mul_abs_latticeHeatKernel_sub hτ.le hβ0
    hβ1).hasSum hdom).trans ?_
  · calc |(n : ℝ)| ^ β * |latticeHeatKernel τ (n + 1) - latticeHeatKernel τ n|
        ≤ y ^ β * (β * (|(n : ℝ)| / y) + (1 - β)) *
            |latticeHeatKernel τ (n + 1) - latticeHeatKernel τ n| := by
          gcongr
          exact htan _ (abs_nonneg _)
      _ = _ := by ring
  · have hp := latticeHeatKernel_zero_le_inv_sqrt hτ
    have h4 : √(4 * τ) = 2 * y := by
      rw [Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num)]
    rw [h4] at hp
    have h1β : 0 ≤ 1 - β := by linarith
    calc y ^ β * (β / y * 1 + (1 - β) * (2 * latticeHeatKernel τ 0))
        ≤ y ^ β * (β / y * 1 + (1 - β) * (2 * (2 * y)⁻¹)) := by gcongr
      _ = y ^ β * y⁻¹ := by field_simp; ring
      _ = τ ^ (-(1 - β) / 2) := by
          rw [hy, Real.sqrt_eq_rpow, ← Real.rpow_mul hτ.le, ← Real.rpow_neg_one,
            ← Real.rpow_mul hτ.le, ← Real.rpow_add hτ]
          ring_nf

namespace NormedSpace

/-- **The gradient of the lattice heat semigroup on Hölder vectors** (rs17 (24.1)–(24.4) for one
difference): let `U` be a unit of the operators on a Banach space `V` and `g ∈ V` with
`‖U^n g - g‖ ≤ F |n|^β` for all `n ∈ ℤ`. For `τ > 0` and `0 ≤ β ≤ 1`,
`‖(U - 1) exp (τ (U + U⁻¹ - 2)) g‖ ≤ F τ^{-(1-β)/2}`. The differenced kernel
(`hasSum_latticeHeatKernel_smul_zpow`) has total sum zero, so `g` may be replaced by `U^n g - g`
under the sum; then `latticeHeatKernel_diff_moment_le`. -/
theorem norm_sub_one_mul_exp_smul_add_inv_sub_two_apply_le {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V] (U : (V →L[ℝ] V)ˣ) {τ β F : ℝ}
    (hτ : 0 < τ) (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) {g : V}
    (hg : ∀ n : ℤ, ‖((U ^ n : (V →L[ℝ] V)ˣ) : V →L[ℝ] V) g - g‖ ≤ F * |(n : ℝ)| ^ β) :
    ‖(((U : V →L[ℝ] V) - 1) * exp (τ • ((U : V →L[ℝ] V) + ↑U⁻¹ - 2))) g‖ ≤
      F * τ ^ (-(1 - β) / 2) := by
  set p := latticeHeatKernel τ
  set a : ℤ → V := fun n ↦ ((U ^ n : (V →L[ℝ] V)ˣ) : V →L[ℝ] V) g - g with ha
  have hF : 0 ≤ F := by
    have h := hg 1
    simp only [Int.cast_one, abs_one, Real.one_rpow, mul_one] at h
    exact (norm_nonneg _).trans h
  have hp0 : ∀ n, 0 ≤ p n := latticeHeatKernel_nonneg hτ.le
  have hab : ∀ n : ℤ, ‖a n‖ ≤ F * (|(n : ℝ)| + 1) := fun n ↦
    (hg n).trans (mul_le_mul_of_nonneg_left (Real.rpow_le_add_one (abs_nonneg _) hβ0 hβ1) hF)
  have hmass := (hasSum_latticeHeatKernel τ).summable
  have hmom := summable_abs_mul_latticeHeatKernel hτ.le
  have hS1 : Summable fun n ↦ p n • a n :=
    ((hmom.add hmass).mul_left F).of_norm_bounded fun n ↦ by
      rw [norm_smul, Real.norm_of_nonneg (hp0 n)]
      calc p n * ‖a n‖ ≤ p n * (F * (|(n : ℝ)| + 1)) := mul_le_mul_of_nonneg_left (hab n) (hp0 n)
        _ = F * (|(n : ℝ)| * p n + p n) := by ring
  have hS2 : Summable fun n ↦ p n • a (n + 1) :=
    ((hmom.add (hmass.mul_left 2)).mul_left F).of_norm_bounded fun n ↦ by
      rw [norm_smul, Real.norm_of_nonneg (hp0 n)]
      have h1 : |((n + 1 : ℤ) : ℝ)| ≤ |(n : ℝ)| + 1 := by
        push_cast; exact (abs_add_le _ _).trans (by simp)
      calc p n * ‖a (n + 1)‖ ≤ p n * (F * (|(n : ℝ)| + 1 + 1)) :=
            mul_le_mul_of_nonneg_left ((hab _).trans
              (mul_le_mul_of_nonneg_left (by linarith) hF)) (hp0 n)
        _ = F * (|(n : ℝ)| * p n + 2 * p n) := by ring
  have hK := ((hasSum_latticeHeatKernel_smul_zpow U τ).mul_left
    ((U : V →L[ℝ] V) - 1)).mapL (ContinuousLinearMap.apply ℝ V g)
  have hterm : ∀ n : ℤ, (ContinuousLinearMap.apply ℝ V g)
      (((U : V →L[ℝ] V) - 1) * (p n • ((U ^ n : (V →L[ℝ] V)ˣ) : V →L[ℝ] V))) =
      p n • a (n + 1) - p n • a n := by
    intro n
    have hU : (U : V →L[ℝ] V) * ((U ^ n : (V →L[ℝ] V)ˣ) : V →L[ℝ] V) =
        ((U ^ (n + 1) : (V →L[ℝ] V)ˣ) : V →L[ℝ] V) := by
      rw [← Units.val_mul, ← zpow_one_add, add_comm]
    rw [mul_smul_comm, sub_mul, hU, one_mul, ← smul_sub]
    simp [ha]
  replace hK : HasSum (fun n ↦ p n • a (n + 1) - p n • a n)
      ((((U : V →L[ℝ] V) - 1) * exp (τ • ((U : V →L[ℝ] V) + ↑U⁻¹ - 2))) g) := by
    convert hK using 1
    · funext n
      exact (hterm n).symm
    · rfl
  have hY : HasSum (fun m : ℤ ↦ p (m - 1) • a m) (∑' n, p n • a (n + 1)) := by
    refine (Equiv.addRight (1 : ℤ)).hasSum_iff.1 ?_
    simpa [Function.comp_def] using hS2.hasSum
  have hX := hY.sub hS1.hasSum
  rw [(hS2.hasSum.sub hS1.hasSum).unique hK, ← (Equiv.neg ℤ).hasSum_iff] at hX
  have hX' : HasSum (fun n : ℤ ↦ (p (n + 1) - p n) • a (-n))
      ((((U : V →L[ℝ] V) - 1) * exp (τ • ((U : V →L[ℝ] V) + ↑U⁻¹ - 2))) g) := by
    convert hX using 1
    funext n
    simp only [Function.comp_def, Equiv.neg_apply, sub_smul]
    rw [show -n - 1 = -(n + 1) by ring]
    simp only [p, latticeHeatKernel_neg]
  refine (hX'.norm_le_of_bounded ((summable_rpow_mul_abs_latticeHeatKernel_sub hτ.le hβ0
    hβ1).hasSum.mul_left F) fun n ↦ ?_).trans
    (mul_le_mul_of_nonneg_left (latticeHeatKernel_diff_moment_le hτ hβ0 hβ1) hF)
  rw [norm_smul, Real.norm_eq_abs]
  calc |p (n + 1) - p n| * ‖a (-n)‖ ≤ |p (n + 1) - p n| * (F * |(n : ℝ)| ^ β) := by
        gcongr
        exact (hg (-n)).trans_eq (by rw [Int.cast_neg, abs_neg])
    _ = F * (|(n : ℝ)| ^ β * |p (n + 1) - p n|) := by ring

end NormedSpace

/-! ### Exponential moments -/

/-- **The exponential moment of the kernel** (the kernel identity at the unit `u = e^s` of `ℝ`):
`∑_n p_τ(n) e^{s n} = exp (τ (e^s + e^{-s} - 2))`. -/
theorem hasSum_latticeHeatKernel_mul_exp (τ s : ℝ) :
    HasSum (fun n : ℤ ↦ latticeHeatKernel τ n * Real.exp (s * n))
      (Real.exp (τ * (Real.exp s + Real.exp (-s) - 2))) := by
  have h := NormedSpace.hasSum_latticeHeatKernel_smul_zpow (𝔸 := ℝ)
    (Units.mk0 (Real.exp s) (Real.exp_pos s).ne') τ
  rw [← Real.exp_eq_exp_ℝ] at h
  convert h using 1
  · funext n
    rw [smul_eq_mul, Units.val_zpow_eq_zpow_val, Units.val_mk0, Real.exp_mul, Real.rpow_intCast]
  · simp [Real.exp_neg, smul_eq_mul]

/-- `∑_n p_τ(n) e^{s |n|} ≤ 2 exp (τ (e^s + e^{-s} - 2))` for `τ ≥ 0`, since
`e^{s |n|} ≤ e^{s n} + e^{-s n}`. -/
theorem hasSum_le_latticeHeatKernel_mul_exp_abs {τ : ℝ} (hτ : 0 ≤ τ) (s : ℝ) :
    Summable (fun n : ℤ ↦ latticeHeatKernel τ n * Real.exp (s * |(n : ℝ)|)) ∧
      ∑' n : ℤ, latticeHeatKernel τ n * Real.exp (s * |(n : ℝ)|) ≤
        2 * Real.exp (τ * (Real.exp s + Real.exp (-s) - 2)) := by
  have h₁ := hasSum_latticeHeatKernel_mul_exp τ s
  have h₂ := hasSum_latticeHeatKernel_mul_exp τ (-s)
  rw [neg_neg, add_comm (Real.exp (-s))] at h₂
  have hle : ∀ n : ℤ, latticeHeatKernel τ n * Real.exp (s * |(n : ℝ)|) ≤
      latticeHeatKernel τ n * Real.exp (s * n) + latticeHeatKernel τ n * Real.exp (-s * n) :=
    fun n ↦ by
      rw [← mul_add]
      refine mul_le_mul_of_nonneg_left ?_ (latticeHeatKernel_nonneg hτ n)
      rcases abs_choice (n : ℝ) with h | h <;> rw [h]
      · linarith [Real.exp_pos (-s * n)]
      · rw [mul_neg, ← neg_mul]; linarith [Real.exp_pos (s * n)]
  have hs : Summable fun n : ℤ ↦ latticeHeatKernel τ n * Real.exp (s * |(n : ℝ)|) :=
    Summable.of_nonneg_of_le (fun n ↦ mul_nonneg (latticeHeatKernel_nonneg hτ n)
      (Real.exp_pos _).le) hle (h₁.add h₂).summable
  refine ⟨hs, (hasSum_le hle hs.hasSum (h₁.add h₂)).trans_eq (by ring)⟩

/-- **The exponential moment of the differenced kernel**: for `τ, s ≥ 0`,
`∑_n |p_τ(n + 1) - p_τ(n)| e^{s |n|} ≤ (e^s - e^{-s}) exp (τ (e^s + e^{-s} - 2)) + 2 p_τ(0)`.
Since `p_τ` is nonincreasing in `|n|`, `|D(n)| e^{s |n|} ≤ D(n) (e^{s n} - e^{-s n}) + |D(n)|` with
`D(n) = p_τ(n) - p_τ(n + 1)`, and `∑ D(n) e^{s n} = (1 - e^{-s}) exp (τ (e^s + e^{-s} - 2))`. -/
theorem hasSum_le_abs_latticeHeatKernel_sub_mul_exp_abs {τ s : ℝ} (hτ : 0 ≤ τ) (hs : 0 ≤ s) :
    Summable (fun n : ℤ ↦
        |latticeHeatKernel τ (n + 1) - latticeHeatKernel τ n| * Real.exp (s * |(n : ℝ)|)) ∧
      ∑' n : ℤ, |latticeHeatKernel τ (n + 1) - latticeHeatKernel τ n| *
          Real.exp (s * |(n : ℝ)|) ≤
        (Real.exp s - Real.exp (-s)) * Real.exp (τ * (Real.exp s + Real.exp (-s) - 2)) +
          2 * latticeHeatKernel τ 0 := by
  set p := latticeHeatKernel τ
  set E := Real.exp (τ * (Real.exp s + Real.exp (-s) - 2))
  have hshift : ∀ c : ℝ, HasSum (fun n : ℤ ↦ (p n - p (n + 1)) * Real.exp (c * n))
      (Real.exp (τ * (Real.exp c + Real.exp (-c) - 2)) * (1 - Real.exp (-c))) := fun c ↦ by
    have h := hasSum_latticeHeatKernel_mul_exp τ c
    have h' : HasSum (fun n : ℤ ↦ p (n + 1) * Real.exp (c * n))
        (Real.exp (-c) * Real.exp (τ * (Real.exp c + Real.exp (-c) - 2))) := by
      have := (Equiv.addRight (1 : ℤ)).hasSum_iff.2 (h.mul_left (Real.exp (-c)))
      convert this using 1
      funext n
      simp only [Function.comp_apply, Equiv.coe_addRight, Int.cast_add, Int.cast_one]
      rw [mul_left_comm, ← Real.exp_add, show -c + c * ((n : ℝ) + 1) = c * n by ring]
    convert h.sub h' using 1
    · funext n; ring
    · ring
  have hc₁ := hshift s
  have hc₂ := hshift (-s)
  rw [neg_neg, add_comm (Real.exp (-s))] at hc₂
  have htv := hasSum_abs_latticeHeatKernel_sub hτ
  have hle : ∀ n : ℤ, |p (n + 1) - p n| * Real.exp (s * |(n : ℝ)|) ≤
      ((p n - p (n + 1)) * Real.exp (s * n) - (p n - p (n + 1)) * Real.exp (-s * n)) +
        |p (n + 1) - p n| := fun n ↦ by
    rcases le_or_gt 0 n with hn | hn
    · have hle : p (n + 1) ≤ p n := latticeHeatKernel_le_of_natAbs_le hτ (by omega)
      have hn' : (0 : ℝ) ≤ n := by exact_mod_cast hn
      have he : Real.exp (-s * n) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith)
      rw [abs_of_nonneg hn', abs_of_nonpos (by linarith)]
      nlinarith
    · have hle : p n ≤ p (n + 1) := latticeHeatKernel_le_of_natAbs_le hτ (by omega)
      have hn' : (n : ℝ) < 0 := by exact_mod_cast hn
      have he : Real.exp (s * n) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith)
      rw [abs_of_neg hn', abs_of_nonneg (by linarith), mul_neg, ← neg_mul]
      nlinarith
  have hsum := (hc₁.sub hc₂).add htv
  have hsm : Summable fun n : ℤ ↦ |p (n + 1) - p n| * Real.exp (s * |(n : ℝ)|) :=
    Summable.of_nonneg_of_le (fun n ↦ by positivity) hle hsum.summable
  refine ⟨hsm, (hasSum_le hle hsm.hasSum hsum).trans_eq ?_⟩
  ring
