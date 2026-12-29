/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Calculus.FDeriv.Pow
public import Mathlib.Analysis.SpecialFunctions.Exp
public import GibbsMeasure.Mathlib.Analysis.Normed.Algebra.LieProduct
public import GibbsMeasure.Mathlib.Analysis.SpecialFunctions.Exponential.ListProdInverse
public import Mathlib.Data.Nat.Choose.Cast

/-!
# The Taylor remainder of a product of exponentials

For `x₁, …, x_m` in a complete normed `ℝ`-algebra `𝔸` with `‖1‖ = 1`, `List.expProdTaylor n X`
is the Taylor polynomial of total degree `< n` of `exp x₁ ⋯ exp x_m`,
`∑_{k₁ + ⋯ + k_m < n} x₁^{k₁}/k₁! ⋯ x_m^{k_m}/k_m!` (factors kept in their order), defined by
`T_n (x :: X) = ∑_{j < n} x^j/j! · T_{n-j} X`. Write `ρ_n(t) = e^t - ∑_{k<n} t^k/k!` and
`R_n = ∏ exp - T_n`.

## Main statements

* `List.norm_prod_exp_sub_expProdTaylor_le`: `‖R_n X‖ ≤ ρ_n(σ)`, `σ = ∑ ‖xᵢ‖`, and
  `ρ_n(σ) ≤ σ^n e^σ / n!` (`Real.exp_sub_sum_range_le_pow_mul_exp`).
* `List.norm_prod_exp_sub_expProdTaylor_sub_le`: the increment of `R_{n+1}` from `xᵢ` to
  `xᵢ + hᵢ` has norm `≤ (∑ ‖hᵢ‖) ρ_n(∑ (‖xᵢ‖ + ‖hᵢ‖))`.
* `List.norm_fderiv_prod_ofFn_exp_sub_expProdTaylor_le`: on `Fin m → 𝔸` the remainder is
  differentiable (`List.differentiable_prod_ofFn_exp_sub_expProdTaylor`) and
  `‖D R_{n+1}(X)[H]‖ ≤ (∑ ‖Hᵢ‖) ρ_n(∑ ‖Xᵢ‖)`.
* `List.norm_fderiv_prod_ofFn_exp_sub_expProdTaylor_four_le`: the degree-`≥ 4` remainder,
  `‖D R₄(X)[H]‖ ≤ h a³ e^a / 6`, `a = ∑ ‖Xᵢ‖`, `h = ∑ ‖Hᵢ‖` (the marked-word majorant of the
  quartic remainder of a plaquette product, in Banach-algebra norms).
* `List.expProdTaylor_three`: `T₃ X = 1 + ∑ xᵢ + f''(0)/2` with `f''(0) = List.expProdDeriv₂ X`.
* `List.expProdTaylor_succ_sub_cons`, `List.norm_expProdTaylor_succ_sub_le`: the homogeneous part
  `T_{k+1} - T_k` of total degree `k` and `‖(T_{k+1} - T_k) X‖ ≤ σ^k/k!`; it is homogeneous,
  `(T_{k+1} - T_k)(c X) = c^k (T_{k+1} - T_k) X` (`List.expProdTaylor_succ_sub_map_smul`), so
  `T_n(c X) = ∑_{k<n} c^k (T_{k+1} - T_k) X` (`List.expProdTaylor_map_smul`);
  `List.seminorm_deriv_expProdTaylor_succ_sub_line_le`: its derivative along a line,
  `ν (d/dt (T_{k+2} - T_{k+1})(x + t h)|₀) ≤ (∑ ν hᵢ) σ^k/k!` (degree three:
  `List.seminorm_deriv_expProdTaylor_four_sub_three_line_le`, `≤ h σ²/2`).
* `List.trace_expProdTaylor_four_sub_three`: for a trace, `τ ((T₄ - T₃) X) = τ (S³)/6 + τ (S C)/2`,
  `S = ∑ xᵢ`, `C = f''(0) - S² = ∑_{i<j} [xᵢ, xⱼ]`; for skew `xᵢ` and `τ (a⋆) = τ a` only
  `τ (S C)/2` remains (`List.trace_expProdTaylor_four_sub_three_of_star_eq_neg`, research note
  rs33 (3.11)).
* `List.differentiable_prod_exp_sub_expProdTaylor_family`: for a list of differentiable maps
  `fᵢ : E → 𝔸`, `v ↦ R_n (f₁ v, …, f_m v)` is differentiable (the line `xᵢ + t hᵢ` is
  `List.differentiable_prod_exp_sub_expProdTaylor_line`).
* `HasFDerivAt.norm_apply_le_of_norm_sub_le`: a directional derivative is bounded by any
  first-order majorant of the increments.

The increment and derivative bounds hold with a continuous seminorm `ν` on the increment side,
`ν (a h) ≤ ‖a‖ ν h` and `ν (h b) ≤ ν h ‖b‖` (`List.seminorm_prod_exp_sub_expProdTaylor_sub_le`,
`List.seminorm_fderiv_prod_ofFn_exp_sub_expProdTaylor_four_le`: `ν (D R₄(X)[H]) ≤ h a³ e^a / 6`,
`h = ∑ ν Hᵢ`, research note rs33 (N2) for `ν` the normalized trace norm); the norm statements
are the case `ν = ‖·‖` (`normSeminorm`).

Searched: Mathlib at the pin (`NormedSpace.exp_analytic`, `hasFDerivAt_exp` (commutative),
`FormalMultilinearSeries.partialSum`; no Taylor polynomial or remainder of a noncommutative
product of exponentials), the carrier (`Exponential/ListProd`, `ListProdInverse`,
`Normed/Algebra/ExpSubOne`: one-variable or second-order only).
-/

@[expose] public section

open Finset Filter Topology

namespace Real

/-- `(s + σ)^n / n! = ∑_{j ≤ n} s^j / j! σ^{n-j} / (n-j)!`. -/
theorem add_pow_div_factorial (n : ℕ) (s σ : ℝ) :
    (s + σ) ^ n / n.factorial =
      ∑ j ∈ range (n + 1), s ^ j / j.factorial * (σ ^ (n - j) / (n - j).factorial) := by
  rw [add_pow, div_eq_mul_inv, Finset.sum_mul]
  refine sum_congr rfl fun j hj ↦ ?_
  rw [Nat.cast_choose ℝ (Nat.lt_succ_iff.1 (mem_range.1 hj))]
  field_simp

/-- `∑_{j ≤ n+1} j s^{j-1} / j! σ^{n+1-j} / (n+1-j)! = (s + σ)^n / n!` (the `s`-derivative of
`add_pow_div_factorial`). -/
theorem sum_range_mul_pow_sub_one_div_factorial (n : ℕ) (s σ : ℝ) :
    ∑ j ∈ range (n + 2), j * s ^ (j - 1) / j.factorial *
        (σ ^ (n + 1 - j) / (n + 1 - j).factorial) = (s + σ) ^ n / n.factorial := by
  rw [show n + 2 = n + 1 + 1 from rfl, sum_range_succ', add_pow_div_factorial]
  simp only [Nat.cast_zero, zero_mul, zero_div, add_zero, Nat.add_sub_cancel,
    Nat.add_sub_add_right, Nat.cast_add, Nat.cast_one, Nat.factorial_succ, Nat.cast_mul]
  refine sum_congr rfl fun j _ ↦ ?_
  have : (j : ℝ) + 1 ≠ 0 := by positivity
  field_simp

/-- `∑_{k<n} (s + σ)^k / k! = ∑_{j<n} s^j / j! ∑_{i<n-j} σ^i / i!`. -/
theorem sum_range_add_pow_div_factorial (n : ℕ) (s σ : ℝ) :
    ∑ k ∈ range n, (s + σ) ^ k / k.factorial =
      ∑ j ∈ range n, s ^ j / j.factorial * ∑ i ∈ range (n - j), σ ^ i / i.factorial := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hb := add_pow_div_factorial n s σ
    have h1 : ∀ j ∈ range (n + 1), s ^ j / j.factorial *
        ∑ i ∈ range (n + 1 - j), σ ^ i / i.factorial =
        s ^ j / j.factorial * ∑ i ∈ range (n - j), σ ^ i / i.factorial +
          s ^ j / j.factorial * (σ ^ (n - j) / (n - j).factorial) := by
      intro j hj
      rw [show n + 1 - j = n - j + 1 by have := mem_range.1 hj; omega, sum_range_succ, mul_add]
    rw [sum_range_succ (fun k ↦ (s + σ) ^ k / (k.factorial : ℝ)), sum_congr rfl h1,
      sum_add_distrib, ← hb, sum_range_succ (fun j ↦ s ^ j / (j.factorial : ℝ) *
        ∑ i ∈ range (n - j), σ ^ i / i.factorial), ih]
    simp

/-- **The exponential remainder of a sum**: with `ρ_n(t) = e^t - ∑_{k<n} t^k/k!`,
`ρ_n(s + σ) = ∑_{j<n} s^j/j! ρ_{n-j}(σ) + ρ_n(s) e^σ`. -/
theorem exp_add_sub_sum_range_eq (n : ℕ) (s σ : ℝ) :
    exp (s + σ) - ∑ k ∈ range n, (s + σ) ^ k / k.factorial =
      ∑ j ∈ range n, s ^ j / j.factorial * (exp σ - ∑ i ∈ range (n - j), σ ^ i / i.factorial) +
        (exp s - ∑ j ∈ range n, s ^ j / j.factorial) * exp σ := by
  rw [sum_range_add_pow_div_factorial, exp_add]
  simp only [mul_sub, sum_sub_distrib, ← sum_mul]
  ring

/-- The tail `∑_{k≥n} u^k/k!` of the exponential series sums to `e^u - ∑_{k<n} u^k/k!`. -/
theorem hasSum_exp_sub_sum_range (n : ℕ) (u : ℝ) :
    HasSum (fun k ↦ u ^ (k + n) / (k + n).factorial)
      (exp u - ∑ k ∈ range n, u ^ k / k.factorial) := by
  have h := (hasSum_nat_add_iff' n).2 (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) u)
  rw [← congrFun exp_eq_exp_ℝ u] at h
  simpa [div_eq_inv_mul] using h

/-- `ρ_n(t) = e^t - ∑_{k<n} t^k/k!` is monotone on `[0, ∞)`. -/
theorem exp_sub_sum_range_le_of_le (n : ℕ) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    exp s - ∑ k ∈ range n, s ^ k / k.factorial ≤ exp t - ∑ k ∈ range n, t ^ k / k.factorial :=
  hasSum_le (fun _ ↦ div_le_div_of_nonneg_right (pow_le_pow_left₀ hs hst _) (Nat.cast_nonneg _))
    (hasSum_exp_sub_sum_range n s) (hasSum_exp_sub_sum_range n t)

/-- The two scalar identities behind the increment bound of `List.expProdTaylor`'s remainder:
`∑_{j≤n} S^j/j! ρ_{n-j}(σ) + ρ_{n+1}(S) e^σ = ρ_n(S + σ)` (the `σ`-derivative of
`exp_add_sub_sum_range_eq`) and the same with `j S^{j-1}/j!` (its `S`-derivative). -/
theorem sum_range_succ_mul_exp_sub_add_eq (n : ℕ) (S σ : ℝ) :
    ∑ j ∈ range (n + 1), S ^ j / j.factorial *
        (exp σ - ∑ i ∈ range (n - j), σ ^ i / i.factorial) +
      (exp S - ∑ j ∈ range (n + 1), S ^ j / j.factorial) * exp σ =
      exp (S + σ) - ∑ k ∈ range n, (S + σ) ^ k / k.factorial := by
  rw [exp_add_sub_sum_range_eq, sum_range_succ (fun j ↦ S ^ j / (j.factorial : ℝ) *
    (exp σ - ∑ i ∈ range (n - j), σ ^ i / i.factorial)), sum_range_succ (fun j ↦ S ^ j /
      (j.factorial : ℝ))]
  simp only [Nat.sub_self, range_zero, sum_empty, sub_zero]
  ring

theorem sum_range_succ_mul_pow_sub_one_add_eq (n : ℕ) (S σ : ℝ) :
    ∑ j ∈ range (n + 1), j * S ^ (j - 1) / j.factorial *
        (exp σ - ∑ i ∈ range (n + 1 - j), σ ^ i / i.factorial) +
      (exp S - ∑ j ∈ range n, S ^ j / j.factorial) * exp σ =
      exp (S + σ) - ∑ k ∈ range n, (S + σ) ^ k / k.factorial := by
  rw [exp_add_sub_sum_range_eq, sum_range_succ']
  simp only [Nat.cast_zero, zero_mul, zero_div, add_zero, Nat.add_sub_cancel,
    Nat.add_sub_add_right, Nat.cast_add, Nat.cast_one, Nat.factorial_succ, Nat.cast_mul]
  congr 1
  refine sum_congr rfl fun i _ ↦ ?_
  field_simp

/-- `ρ₃(a) = e^a - 1 - a - a²/2 ≤ a³ e^a / 6` for `a ≥ 0`. -/
theorem exp_sub_sum_range_three_le {a : ℝ} (ha : 0 ≤ a) :
    exp a - ∑ k ∈ range 3, a ^ k / k.factorial ≤ a ^ 3 * exp a / 6 := by
  have h := exp_sub_one_sub_sub_le_mul_exp ha
  have e : exp a - ∑ k ∈ range 3, a ^ k / k.factorial = exp a - 1 - a - a ^ 2 / 2 := by
    simp [sum_range_succ]
    ring
  rw [e]
  linarith

/-- `ρ_n(a) = e^a - ∑_{k<n} a^k/k! ≤ a^n e^a / n!` for `a ≥ 0`: the tail `∑_j a^{n+j}/(n+j)!` is
termwise at most `a^n/n! · a^j/j!`, since `n! j! ≤ (n + j)!`. -/
theorem exp_sub_sum_range_le_pow_mul_exp (n : ℕ) {a : ℝ} (ha : 0 ≤ a) :
    exp a - ∑ k ∈ range n, a ^ k / k.factorial ≤ a ^ n * exp a / n.factorial := by
  have h0 := hasSum_exp_sub_sum_range 0 a
  simp only [add_zero, range_zero, sum_empty, sub_zero] at h0
  refine (hasSum_le (fun k ↦ ?_) (hasSum_exp_sub_sum_range n a)
    (h0.mul_left (a ^ n / n.factorial))).trans_eq (by ring)
  have hf : (k.factorial * n.factorial : ℝ) ≤ (k + n).factorial := by
    exact_mod_cast Nat.le_of_dvd (Nat.factorial_pos _)
      (Nat.factorial_mul_factorial_dvd_factorial_add k n)
  calc a ^ (k + n) / (k + n).factorial ≤ a ^ (k + n) / (k.factorial * n.factorial) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hf
    _ = a ^ n / n.factorial * (a ^ k / k.factorial) := by
        rw [pow_add]
        field_simp

end Real

/-- **A continuous seminorm of a sum is at most the sum of bounds of its terms**
(`HasSum.norm_le_of_bounded` for a seminorm). -/
theorem HasSum.seminorm_le_of_bounded {ι 𝕜 E : Type*} [NormedField 𝕜] [AddCommGroup E]
    [Module 𝕜 E] [TopologicalSpace E] {ν : Seminorm 𝕜 E} {f : ι → E} {g : ι → ℝ} {a : E}
    {b : ℝ} (hf : HasSum f a) (hν : Continuous ν) (hg : HasSum g b) (h : ∀ i, ν (f i) ≤ g i) :
    ν a ≤ b :=
  le_of_tendsto_of_tendsto' ((hν.tendsto a).comp hf) hg fun s ↦
    (Finset.le_sum_of_subadditive ν (map_zero ν).le (map_add_le_add ν) s f).trans
      (Finset.sum_le_sum fun i _ ↦ h i)

namespace NormedSpace

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [NormOneClass 𝔸] [CompleteSpace 𝔸]

/-- `‖exp x - ∑_{k<n} x^k/k!‖ ≤ e^s - ∑_{k<n} s^k/k!` for `‖x‖ ≤ s`. -/
theorem norm_exp_sub_sum_range_le (n : ℕ) {x : 𝔸} {s : ℝ} (hx : ‖x‖ ≤ s) :
    ‖exp x - ∑ k ∈ range n, (k.factorial : ℝ)⁻¹ • x ^ k‖ ≤
      Real.exp s - ∑ k ∈ range n, s ^ k / k.factorial := by
  have hs := (hasSum_nat_add_iff' n).2 (exp_series_hasSum_exp' (𝕂 := ℝ) x)
  refine hs.norm_le_of_bounded (Real.hasSum_exp_sub_sum_range n s) fun k ↦ ?_
  rw [norm_smul, Real.norm_of_nonneg (by positivity), div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_left ((norm_pow_le x _).trans
    (pow_le_pow_left₀ (norm_nonneg x) hx _)) (by positivity)

omit [NormOneClass 𝔸] in
/-- **The increment of the exponential remainder in a seminorm**: for a continuous seminorm `ν`
with `ν (a h) ≤ ‖a‖ ν h`, `ν (h b) ≤ ν h ‖b‖` and `‖x‖, ‖y‖ ≤ S`,
`ν (r_{n+1}(y) - r_{n+1}(x)) ≤ ν (y - x) (e^S - ∑_{k<n} S^k/k!)`,
`r_{n+1}(z) = exp z - ∑_{k≤n} z^k/k!`. -/
theorem seminorm_exp_sub_sum_range_sub_le (ν : Seminorm ℝ 𝔸) (hν : Continuous ν)
    (hl : ∀ a h : 𝔸, ν (a * h) ≤ ‖a‖ * ν h) (hr : ∀ h b : 𝔸, ν (h * b) ≤ ν h * ‖b‖) (n : ℕ)
    {x y : 𝔸} {S : ℝ} (hx : ‖x‖ ≤ S) (hy : ‖y‖ ≤ S) :
    ν ((exp y - ∑ k ∈ range (n + 1), (k.factorial : ℝ)⁻¹ • y ^ k) -
        (exp x - ∑ k ∈ range (n + 1), (k.factorial : ℝ)⁻¹ • x ^ k)) ≤
      ν (y - x) * (Real.exp S - ∑ k ∈ range n, S ^ k / k.factorial) := by
  have hs := ((hasSum_nat_add_iff' (n + 1)).2 (exp_series_hasSum_exp' (𝕂 := ℝ) y)).sub
    ((hasSum_nat_add_iff' (n + 1)).2 (exp_series_hasSum_exp' (𝕂 := ℝ) x))
  refine hs.seminorm_le_of_bounded hν
    ((Real.hasSum_exp_sub_sum_range n S).mul_left (ν (y - x))) fun k ↦ ?_
  have h := ν.toAddGroupSeminorm.pow_sub_pow_le hl hr hy hx (k + n + 1)
  rw [Nat.add_sub_cancel] at h
  rw [← smul_sub, map_smul_eq_mul, Real.norm_of_nonneg (by positivity)]
  calc ((k + (n + 1)).factorial : ℝ)⁻¹ * ν (y ^ (k + (n + 1)) - x ^ (k + (n + 1)))
      ≤ ((k + n + 1).factorial : ℝ)⁻¹ * ((k + n + 1 : ℕ) * S ^ (k + n) * ν (y - x)) :=
        mul_le_mul_of_nonneg_left h (by positivity)
    _ = ν (y - x) * (S ^ (k + n) / (k + n).factorial) := by
        rw [Nat.factorial_succ]
        push_cast
        field_simp

omit [NormOneClass 𝔸] in
/-- **The increment of the exponential remainder**: for `‖x‖, ‖y‖ ≤ S`,
`‖r_{n+1}(y) - r_{n+1}(x)‖ ≤ ‖y - x‖ (e^S - ∑_{k<n} S^k/k!)`,
`r_{n+1}(z) = exp z - ∑_{k≤n} z^k/k!` (`seminorm_exp_sub_sum_range_sub_le` at `ν = ‖·‖`). -/
theorem norm_exp_sub_sum_range_sub_le (n : ℕ) {x y : 𝔸} {S : ℝ} (hx : ‖x‖ ≤ S)
    (hy : ‖y‖ ≤ S) :
    ‖(exp y - ∑ k ∈ range (n + 1), (k.factorial : ℝ)⁻¹ • y ^ k) -
        (exp x - ∑ k ∈ range (n + 1), (k.factorial : ℝ)⁻¹ • x ^ k)‖ ≤
      ‖y - x‖ * (Real.exp S - ∑ k ∈ range n, S ^ k / k.factorial) :=
  seminorm_exp_sub_sum_range_sub_le (normSeminorm ℝ 𝔸) continuous_norm norm_mul_le norm_mul_le n
    hx hy

end NormedSpace

/-- **A directional derivative is bounded by a first-order majorant of the increments**: if
`ν (f (x + t • v) - f x) ≤ t g(t)` for `t > 0`, `g → C` as `t → 0⁺` and `ν` is a continuous
seminorm, then `ν (f' v) ≤ C`. -/
theorem HasFDerivAt.seminorm_apply_le_of_le {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} {f' : E →L[ℝ] F}
    {x : E} (hf : HasFDerivAt f f' x) (v : E) {ν : Seminorm ℝ F} (hν : Continuous ν)
    {g : ℝ → ℝ} {C : ℝ} (hg : Tendsto g (𝓝[>] 0) (𝓝 C))
    (h : ∀ t > 0, ν (f (x + t • v) - f x) ≤ t * g t) : ν (f' v) ≤ C := by
  have hl : HasDerivAt (fun t : ℝ ↦ x + t • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
  have hf0 : HasFDerivAt f f' (x + (0 : ℝ) • v) := by rw [zero_smul, add_zero]; exact hf
  have hd : HasDerivAt (fun t : ℝ ↦ f (x + t • v)) (f' v) 0 :=
    HasFDerivAt.comp_hasDerivAt (0 : ℝ) hf0 hl
  refine le_of_tendsto_of_tendsto ((hν.tendsto _).comp hd.tendsto_slope_zero_right) hg
    (eventually_nhdsWithin_of_forall fun t (ht : 0 < t) ↦ ?_)
  simp only [Function.comp_apply, zero_add, zero_smul, add_zero, map_smul_eq_mul,
    Real.norm_of_nonneg (inv_nonneg.2 ht.le)]
  calc t⁻¹ * ν (f (x + t • v) - f x) ≤ t⁻¹ * (t * g t) :=
        mul_le_mul_of_nonneg_left (h t ht) (inv_nonneg.2 ht.le)
    _ = g t := by field_simp

/-- **A directional derivative is bounded by a first-order majorant of the increments**: if
`‖f (x + t • v) - f x‖ ≤ t g(t)` for `t > 0` and `g → C` as `t → 0⁺`, then `‖f' v‖ ≤ C`
(`HasFDerivAt.seminorm_apply_le_of_le` at `ν = ‖·‖`). -/
theorem HasFDerivAt.norm_apply_le_of_norm_sub_le {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} {f' : E →L[ℝ] F}
    {x : E} (hf : HasFDerivAt f f' x) (v : E) {g : ℝ → ℝ} {C : ℝ}
    (hg : Tendsto g (𝓝[>] 0) (𝓝 C)) (h : ∀ t > 0, ‖f (x + t • v) - f x‖ ≤ t * g t) :
    ‖f' v‖ ≤ C :=
  hf.seminorm_apply_le_of_le v (ν := normSeminorm ℝ F) continuous_norm hg h

namespace List

open NormedSpace

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸]

/-- The Taylor polynomial of total degree `< n` of `exp x₁ ⋯ exp x_m`:
`∑_{k₁ + ⋯ + k_m < n} x₁^{k₁}/k₁! ⋯ x_m^{k_m}/k_m!`. -/
noncomputable def expProdTaylor : ℕ → List 𝔸 → 𝔸
  | n, [] => if n = 0 then 0 else 1
  | n, x :: X => ∑ j ∈ Finset.range n, ((j.factorial : ℝ)⁻¹ • x ^ j) * expProdTaylor (n - j) X

@[simp]
theorem expProdTaylor_nil (n : ℕ) : expProdTaylor n ([] : List 𝔸) = if n = 0 then 0 else 1 :=
  rfl

theorem expProdTaylor_cons (n : ℕ) (x : 𝔸) (X : List 𝔸) :
    expProdTaylor n (x :: X) =
      ∑ j ∈ Finset.range n, ((j.factorial : ℝ)⁻¹ • x ^ j) * expProdTaylor (n - j) X :=
  rfl

@[simp]
theorem expProdTaylor_zero (X : List 𝔸) : expProdTaylor 0 X = 0 := by
  cases X <;> simp [expProdTaylor_cons]

@[simp]
theorem expProdTaylor_one (X : List 𝔸) : expProdTaylor 1 X = 1 := by
  induction X with
  | nil => simp
  | cons x X ih => simp [expProdTaylor_cons, ih]

theorem expProdTaylor_two (X : List 𝔸) : expProdTaylor 2 X = 1 + X.sum := by
  induction X with
  | nil => simp
  | cons x X ih =>
    simp only [expProdTaylor_cons, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, ih,
      sum_cons]
    simp
    abel

/-- **The cubic Taylor polynomial**: `T₃ X = 1 + ∑ xᵢ + f''(0)/2`, `f''(0) = expProdDeriv₂ X`. -/
theorem expProdTaylor_three (X : List 𝔸) :
    expProdTaylor 3 X = 1 + X.sum + (2 : ℝ)⁻¹ • expProdDeriv₂ X := by
  induction X with
  | nil => simp [expProdDeriv₂]
  | cons x X ih =>
    simp only [expProdTaylor_cons, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, ih,
      sum_cons]
    simp only [Nat.factorial, Nat.cast_one, inv_one, one_smul, pow_zero, one_mul, zero_add,
      pow_one, Nat.reduceSub, expProdTaylor_two, expProdTaylor_one, mul_one, mul_add, pow_two,
      show expProdDeriv₂ (x :: X) = x * x + (x * X.sum + x * X.sum) + expProdDeriv₂ X from rfl,
      smul_add]
    module

/-- **The homogeneous parts of a product of exponentials**: the part `T_{k+1} - T_k` of total
degree `k` satisfies `(T_{k+1} - T_k)(x :: X) = ∑_{j ≤ k} x^j/j! (T_{k+1-j} - T_{k-j})(X)`. -/
theorem expProdTaylor_succ_sub_cons (k : ℕ) (x : 𝔸) (X : List 𝔸) :
    expProdTaylor (k + 1) (x :: X) - expProdTaylor k (x :: X) =
      ∑ j ∈ Finset.range (k + 1), ((j.factorial : ℝ)⁻¹ • x ^ j) *
        (expProdTaylor (k + 1 - j) X - expProdTaylor (k - j) X) := by
  rw [expProdTaylor_cons, expProdTaylor_cons]
  simp only [mul_sub, Finset.sum_sub_distrib]
  rw [Finset.sum_range_succ (fun j ↦ ((j.factorial : ℝ)⁻¹ • x ^ j) * expProdTaylor (k - j) X),
    Nat.sub_self, expProdTaylor_zero, mul_zero, add_zero]

/-- The cubic part `T₄ - T₃` of `exp x₁ ⋯ exp x_m` in terms of that of the tail. -/
theorem expProdTaylor_four_sub_three_cons (x : 𝔸) (X : List 𝔸) :
    expProdTaylor 4 (x :: X) - expProdTaylor 3 (x :: X) =
      (expProdTaylor 4 X - expProdTaylor 3 X) + (2 : ℝ)⁻¹ • (x * expProdDeriv₂ X) +
        (2 : ℝ)⁻¹ • (x * x * X.sum) + (6 : ℝ)⁻¹ • (x * x * x) := by
  refine (expProdTaylor_succ_sub_cons 3 x X).trans ?_
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial,
    Nat.reduceSub, Nat.reduceAdd, Nat.cast_one, inv_one, one_smul, pow_zero, one_mul, zero_add,
    pow_one, expProdTaylor_three, expProdTaylor_two, expProdTaylor_one, expProdTaylor_zero]
  simp only [add_sub_cancel_left, sub_zero, mul_one, mul_smul_comm, smul_mul_assoc, pow_succ,
    pow_zero, one_mul]
  module

/-- **The homogeneous parts are homogeneous**: `T_{k+1} - T_k` is of degree `k`,
`(T_{k+1} - T_k)(c x₁, …, c x_m) = c^k (T_{k+1} - T_k)(x₁, …, x_m)` for every scalar `c` of a
commutative algebra `𝕜` over which `𝔸` is an algebra (`𝕜 = ℝ`, or `𝕜 = ℂ` for a complex
algebra `𝔸`). -/
theorem expProdTaylor_succ_sub_map_smul {𝕜 : Type*} [CommSemiring 𝕜] [Algebra 𝕜 𝔸]
    [SMulCommClass ℝ 𝕜 𝔸] (c : 𝕜) (k : ℕ) (X : List 𝔸) :
    expProdTaylor (k + 1) (X.map (c • ·)) - expProdTaylor k (X.map (c • ·)) =
      c ^ k • (expProdTaylor (k + 1) X - expProdTaylor k X) := by
  induction X generalizing k with
  | nil => rcases k with _ | k <;> simp
  | cons x X ih =>
    rw [map_cons, expProdTaylor_succ_sub_cons, expProdTaylor_succ_sub_cons, Finset.smul_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjk : j ≤ k := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
    rw [show k + 1 - j = k - j + 1 by omega, ih (k - j), smul_pow]
    have hc : c ^ k = c ^ j * c ^ (k - j) := by rw [← pow_add, Nat.add_sub_cancel' hjk]
    simp only [smul_mul_assoc, mul_smul_comm]
    rw [hc, mul_smul, smul_comm ((j.factorial : ℝ)⁻¹) (c ^ j)]
    exact smul_comm _ _ _

/-- **The Taylor polynomial along a ray**: `T_n(c X) = ∑_{k<n} c^k (T_{k+1} - T_k)(X)`, the
polynomial in `c` whose coefficient of `c^k` is the homogeneous part of degree `k`. -/
theorem expProdTaylor_map_smul (c : ℝ) (n : ℕ) (X : List 𝔸) :
    expProdTaylor n (X.map (c • ·)) =
      ∑ k ∈ Finset.range n, c ^ k • (expProdTaylor (k + 1) X - expProdTaylor k X) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ← ih, ← expProdTaylor_succ_sub_map_smul]
    abel

/-- **The cubic part of a product of exponentials under a trace**: for `τ (a b) = τ (b a)`,
`τ ((T₄ - T₃) X) = τ (S³)/6 + τ (S C)/2`, `S = ∑ xᵢ`, `C = f″(0) - S² = ∑_{i<j} [xᵢ, xⱼ]`
(the cubic cancellation of research note rs33 (3.11)). -/
theorem trace_expProdTaylor_four_sub_three (τ : 𝔸 →ₗ[ℝ] ℝ) (hτ : ∀ a b, τ (a * b) = τ (b * a))
    (X : List 𝔸) :
    τ (expProdTaylor 4 X - expProdTaylor 3 X) =
      τ (X.sum ^ 3) / 6 + τ (X.sum * (expProdDeriv₂ X - X.sum * X.sum)) / 2 := by
  induction X with
  | nil => simp
  | cons x X ih =>
    rw [expProdTaylor_four_sub_three_cons, map_add, map_add, map_add, ih, map_smul, map_smul,
      map_smul, sum_cons, show expProdDeriv₂ (x :: X) = x * x + (x * X.sum + x * X.sum) +
        expProdDeriv₂ X from rfl]
    generalize X.sum = S
    generalize expProdDeriv₂ X = F
    have h1 : τ (x * (S * x)) = τ (x * (x * S)) := by
      rw [hτ, mul_assoc, hτ, mul_assoc]
    have h2 : τ (S * (x * x)) = τ (x * (x * S)) := by
      rw [hτ, mul_assoc]
    have h3 : τ (S * (x * S)) = τ (x * (S * S)) := by
      rw [hτ, mul_assoc]
    have h4 : τ (S * (S * x)) = τ (x * (S * S)) := by
      rw [hτ, mul_assoc, hτ, mul_assoc]
    simp only [pow_succ, pow_zero, one_mul, add_mul, mul_add, mul_sub, mul_assoc, map_add,
      map_sub, smul_eq_mul]
    linarith

/-- **The cubic part of a product of exponentials of skew elements under a real trace**
(research note rs33 (3.11)): for `τ (a b) = τ (b a)`, `τ (a⋆) = τ a` and `xᵢ⋆ = -xᵢ`,
`τ ((T₄ - T₃) X) = τ (S C)/2`, `S = ∑ xᵢ`, `C = f″(0) - S² = ∑_{i<j} [xᵢ, xⱼ]`: the term
`τ (S³)/6` of `trace_expProdTaylor_four_sub_three` vanishes. -/
theorem trace_expProdTaylor_four_sub_three_of_star_eq_neg [StarRing 𝔸] (τ : 𝔸 →ₗ[ℝ] ℝ)
    (hτ : ∀ a b, τ (a * b) = τ (b * a)) (hτs : ∀ a, τ (star a) = τ a) {X : List 𝔸}
    (hX : ∀ x ∈ X, star x = -x) :
    τ (expProdTaylor 4 X - expProdTaylor 3 X) =
      τ (X.sum * (expProdDeriv₂ X - X.sum * X.sum)) / 2 := by
  have hS : star X.sum = -X.sum := by
    induction X with
    | nil => simp
    | cons x X ih =>
      rw [sum_cons, star_add, hX x (mem_cons_self ..), ih fun y hy ↦ hX y (mem_cons_of_mem _ hy),
        neg_add]
  have h3 : τ (X.sum ^ 3) = 0 := by
    have h := hτs (X.sum ^ 3)
    rw [star_pow, hS, Odd.neg_pow ⟨1, by norm_num⟩, map_neg] at h
    linarith
  rw [trace_expProdTaylor_four_sub_three τ hτ, h3, zero_div, zero_add]

/-- `R_n (x :: X) = ∑_{j<n} x^j/j! R_{n-j} X + (exp x - ∑_{j<n} x^j/j!) ∏ exp X`. -/
theorem prod_exp_sub_expProdTaylor_cons (n : ℕ) (x : 𝔸) (X : List 𝔸) :
    ((x :: X).map exp).prod - expProdTaylor n (x :: X) =
      ∑ j ∈ Finset.range n,
          ((j.factorial : ℝ)⁻¹ • x ^ j) * ((X.map exp).prod - expProdTaylor (n - j) X) +
        (exp x - ∑ j ∈ Finset.range n, (j.factorial : ℝ)⁻¹ • x ^ j) * (X.map exp).prod := by
  rw [map_cons, prod_cons, expProdTaylor_cons]
  simp only [mul_sub, Finset.sum_sub_distrib, sub_mul, ← Finset.sum_mul]
  abel

variable [NormOneClass 𝔸] [CompleteSpace 𝔸]

/-- **The Taylor remainder of a product of exponentials**:
`‖∏ exp xᵢ - T_n X‖ ≤ e^σ - ∑_{k<n} σ^k/k!`, `σ = ∑ ‖xᵢ‖`. -/
theorem norm_prod_exp_sub_expProdTaylor_le (n : ℕ) (X : List 𝔸) :
    ‖(X.map exp).prod - expProdTaylor n X‖ ≤
      Real.exp (X.map (‖·‖)).sum - ∑ k ∈ Finset.range n, (X.map (‖·‖)).sum ^ k / k.factorial := by
  induction X generalizing n with
  | nil => rcases n with _ | n <;> simp [Finset.sum_range_succ']
  | cons x X ih =>
    rw [prod_exp_sub_expProdTaylor_cons, map_cons, sum_cons, Real.exp_add_sub_sum_range_eq]
    refine (norm_add_le _ _).trans (add_le_add ((norm_sum_le _ _).trans
      (Finset.sum_le_sum fun j _ ↦ ?_)) ?_)
    · refine (norm_mul_le _ _).trans (mul_le_mul ?_ (ih _) (norm_nonneg _) (by positivity))
      rw [norm_smul, Real.norm_of_nonneg (by positivity), div_eq_inv_mul]
      exact mul_le_mul_of_nonneg_left (norm_pow_le x j) (by positivity)
    · have hE : ‖(X.map exp).prod‖ ≤ Real.exp (X.map (‖·‖)).sum := by simpa using ih 0
      have hr := norm_exp_sub_sum_range_le n (le_refl ‖x‖)
      exact (norm_mul_le _ _).trans (mul_le_mul hr hE (norm_nonneg _) ((norm_nonneg _).trans hr))

omit [CompleteSpace 𝔸] in
/-- **The homogeneous parts of a product of exponentials are bounded by those of the scalar
exponential**: `‖(T_{k+1} - T_k) X‖ ≤ σ^k/k!`, `σ = ∑ ‖xᵢ‖`. -/
theorem norm_expProdTaylor_succ_sub_le (k : ℕ) (X : List 𝔸) :
    ‖expProdTaylor (k + 1) X - expProdTaylor k X‖ ≤ (X.map (‖·‖)).sum ^ k / k.factorial := by
  induction X generalizing k with
  | nil => rcases k with _ | k <;> simp
  | cons x X ih =>
    rw [expProdTaylor_succ_sub_cons, map_cons, sum_cons, Real.add_pow_div_factorial]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j hj ↦ ?_)
    rw [show k + 1 - j = k - j + 1 by have := Finset.mem_range.1 hj; omega]
    refine (norm_mul_le _ _).trans (mul_le_mul ?_ (ih _) (norm_nonneg _) (by positivity))
    rw [norm_smul, Real.norm_of_nonneg (by positivity), div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left (norm_pow_le x j) (by positivity)

omit [CompleteSpace 𝔸] in
/-- One step of `seminorm_expProdTaylor_succ_sub_sub_le`: prepend `x` to `X` and `x + h` to
`Y`. -/
theorem seminorm_expProdTaylor_succ_sub_sub_cons_le (ν : Seminorm ℝ 𝔸)
    (hl : ∀ a h : 𝔸, ν (a * h) ≤ ‖a‖ * ν h) (hr : ∀ h b : 𝔸, ν (h * b) ≤ ν h * ‖b‖) (k : ℕ)
    (x h : 𝔸) (X Y : List 𝔸) {σ η : ℝ} (hσ : (X.map (‖·‖)).sum ≤ σ)
    (ih : ∀ m, ν ((expProdTaylor (m + 2) Y - expProdTaylor (m + 1) Y) -
      (expProdTaylor (m + 2) X - expProdTaylor (m + 1) X)) ≤ η * (σ ^ m / m.factorial)) :
    ν ((expProdTaylor (k + 2) ((x + h) :: Y) - expProdTaylor (k + 1) ((x + h) :: Y)) -
        (expProdTaylor (k + 2) (x :: X) - expProdTaylor (k + 1) (x :: X))) ≤
      (ν h + η) * ((‖x‖ + ‖h‖ + σ) ^ k / k.factorial) := by
  have hσ0 : 0 ≤ (X.map (‖·‖)).sum := sum_nonneg fun _ hx ↦ by
    obtain ⟨_, _, rfl⟩ := mem_map.1 hx; exact norm_nonneg _
  have hxS : ‖x‖ ≤ ‖x‖ + ‖h‖ := le_add_of_nonneg_right (norm_nonneg h)
  have hyS : ‖x + h‖ ≤ ‖x‖ + ‖h‖ := norm_add_le x h
  rw [show k + 2 = k + 1 + 1 from rfl, expProdTaylor_succ_sub_cons, expProdTaylor_succ_sub_cons]
  generalize ‖x‖ + ‖h‖ = S at hxS hyS ⊢
  have hS0 : 0 ≤ S := (norm_nonneg _).trans hxS
  set c : ℕ → ℝ := fun j ↦ (j.factorial : ℝ)⁻¹ with hc
  have key : ∑ j ∈ Finset.range (k + 1 + 1), (c j • (x + h) ^ j) *
        (expProdTaylor (k + 1 + 1 - j) Y - expProdTaylor (k + 1 - j) Y) -
      ∑ j ∈ Finset.range (k + 1 + 1), (c j • x ^ j) *
        (expProdTaylor (k + 1 + 1 - j) X - expProdTaylor (k + 1 - j) X) =
      ∑ j ∈ Finset.range (k + 1 + 1), ((c j • (x + h) ^ j) *
          ((expProdTaylor (k + 1 + 1 - j) Y - expProdTaylor (k + 1 - j) Y) -
            (expProdTaylor (k + 1 + 1 - j) X - expProdTaylor (k + 1 - j) X)) +
        (c j • (x + h) ^ j - c j • x ^ j) *
          (expProdTaylor (k + 1 + 1 - j) X - expProdTaylor (k + 1 - j) X)) := by
    simp only [mul_sub, sub_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    abel
  rw [key]
  refine (Finset.le_sum_of_subadditive ν (map_zero ν).le (map_add_le_add ν) _ _).trans
    ((Finset.sum_le_sum fun j _ ↦ (map_add_le_add ν _ _).trans
      (add_le_add (hl _ _) (hr _ _))).trans ?_)
  rw [Finset.sum_add_distrib, Finset.sum_range_succ (fun j ↦ ‖c j • (x + h) ^ j‖ * _)]
  simp only [Nat.add_sub_cancel_left, Nat.sub_self, expProdTaylor_one, expProdTaylor_zero,
    sub_self, map_zero, mul_zero, add_zero]
  calc ∑ j ∈ Finset.range (k + 1), ‖c j • (x + h) ^ j‖ *
        ν ((expProdTaylor (k + 1 + 1 - j) Y - expProdTaylor (k + 1 - j) Y) -
          (expProdTaylor (k + 1 + 1 - j) X - expProdTaylor (k + 1 - j) X)) +
      ∑ j ∈ Finset.range (k + 1 + 1), ν (c j • (x + h) ^ j - c j • x ^ j) *
        ‖expProdTaylor (k + 1 + 1 - j) X - expProdTaylor (k + 1 - j) X‖
      ≤ ∑ j ∈ Finset.range (k + 1), η * (S ^ j / j.factorial *
          (σ ^ (k - j) / (k - j).factorial)) +
        ∑ j ∈ Finset.range (k + 1 + 1), ν h * (j * S ^ (j - 1) / j.factorial *
          (σ ^ (k + 1 - j) / (k + 1 - j).factorial)) := by
        refine add_le_add (Finset.sum_le_sum fun j hj ↦ ?_) (Finset.sum_le_sum fun j hj ↦ ?_)
        · have hj' : k + 1 + 1 - j = k - j + 2 := by have := Finset.mem_range.1 hj; omega
          have hj'' : k + 1 - j = k - j + 1 := by have := Finset.mem_range.1 hj; omega
          have he : ‖c j • (x + h) ^ j‖ ≤ S ^ j / j.factorial := by
            rw [norm_smul, hc, Real.norm_of_nonneg (by positivity), div_eq_inv_mul]
            exact mul_le_mul_of_nonneg_left ((norm_pow_le _ _).trans
              (pow_le_pow_left₀ (norm_nonneg _) hyS _)) (by positivity)
          rw [hj', hj'']
          exact (mul_le_mul he (ih (k - j)) (apply_nonneg ν _) (by positivity)).trans_eq
            (by ring)
        · have he : ν (c j • (x + h) ^ j - c j • x ^ j) ≤
              ν h * (j * S ^ (j - 1) / j.factorial) := by
            rw [← smul_sub, map_smul_eq_mul, hc, Real.norm_of_nonneg (by positivity)]
            have hp := ν.toAddGroupSeminorm.pow_sub_pow_le hl hr hyS hxS j
            rw [add_sub_cancel_left] at hp
            calc (j.factorial : ℝ)⁻¹ * ν ((x + h) ^ j - x ^ j)
                ≤ (j.factorial : ℝ)⁻¹ * (j * S ^ (j - 1) * ν h) :=
                  mul_le_mul_of_nonneg_left hp (by positivity)
              _ = ν h * (j * S ^ (j - 1) / j.factorial) := by ring
          have hj' : k + 1 + 1 - j = k + 1 - j + 1 := by have := Finset.mem_range.1 hj; omega
          have hR : ‖expProdTaylor (k + 1 + 1 - j) X - expProdTaylor (k + 1 - j) X‖ ≤
              σ ^ (k + 1 - j) / (k + 1 - j).factorial := by
            rw [hj']
            exact (norm_expProdTaylor_succ_sub_le _ X).trans
              (div_le_div_of_nonneg_right (pow_le_pow_left₀ hσ0 hσ _) (Nat.cast_nonneg _))
          exact (mul_le_mul he hR (norm_nonneg _)
            (mul_nonneg (apply_nonneg ν _) (by positivity))).trans_eq (by ring)
    _ = (ν h + η) * ((S + σ) ^ k / k.factorial) := by
        rw [← Finset.mul_sum, ← Finset.mul_sum, ← Real.add_pow_div_factorial,
          Real.sum_range_mul_pow_sub_one_div_factorial]
        ring

omit [CompleteSpace 𝔸] in
/-- **The increment of a homogeneous part of a product of exponentials in a seminorm**: for
pairs `(xᵢ, hᵢ)` and a continuous seminorm `ν` with `ν (a h) ≤ ‖a‖ ν h`, `ν (h b) ≤ ν h ‖b‖`,
the part `P_{k+1} = T_{k+2} - T_{k+1}` of total degree `k + 1` satisfies
`ν (P_{k+1}(x + h) - P_{k+1}(x)) ≤ (∑ ν hᵢ) σ^k/k!`, `σ = ∑ (‖xᵢ‖ + ‖hᵢ‖)`. -/
theorem seminorm_expProdTaylor_succ_sub_sub_le (ν : Seminorm ℝ 𝔸)
    (hl : ∀ a h : 𝔸, ν (a * h) ≤ ‖a‖ * ν h) (hr : ∀ h b : 𝔸, ν (h * b) ≤ ν h * ‖b‖) (k : ℕ)
    (L : List (𝔸 × 𝔸)) :
    ν ((expProdTaylor (k + 2) (L.map fun p ↦ p.1 + p.2) -
          expProdTaylor (k + 1) (L.map fun p ↦ p.1 + p.2)) -
        (expProdTaylor (k + 2) (L.map Prod.fst) - expProdTaylor (k + 1) (L.map Prod.fst))) ≤
      (L.map fun p ↦ ν p.2).sum * ((L.map fun p ↦ ‖p.1‖ + ‖p.2‖).sum ^ k / k.factorial) := by
  induction L generalizing k with
  | nil => simp
  | cons p L ih =>
    have hσ : ((L.map Prod.fst).map (‖·‖)).sum ≤
        (L.map fun p : 𝔸 × 𝔸 ↦ ‖p.1‖ + ‖p.2‖).sum := by
      rw [map_map, sum_map_add]
      exact le_add_of_nonneg_right (sum_nonneg fun _ hx ↦ by
        obtain ⟨_, _, rfl⟩ := mem_map.1 hx; exact norm_nonneg _)
    simp only [map_cons, sum_cons]
    exact seminorm_expProdTaylor_succ_sub_sub_cons_le ν hl hr k p.1 p.2 _ _ hσ ih

/-- One step of `seminorm_prod_exp_sub_expProdTaylor_sub_le`: prepend `x` to `X` and `x + h` to
`Y`. -/
theorem seminorm_prod_exp_sub_expProdTaylor_sub_cons_le (ν : Seminorm ℝ 𝔸) (hν : Continuous ν)
    (hl : ∀ a h : 𝔸, ν (a * h) ≤ ‖a‖ * ν h) (hr : ∀ h b : 𝔸, ν (h * b) ≤ ν h * ‖b‖) (n : ℕ)
    (x h : 𝔸) (X Y : List 𝔸)
    {σ η : ℝ} (hσ : (X.map (‖·‖)).sum ≤ σ)
    (ih : ∀ k, ν (((Y.map exp).prod - expProdTaylor (k + 1) Y) -
      ((X.map exp).prod - expProdTaylor (k + 1) X)) ≤
        η * (Real.exp σ - ∑ i ∈ Finset.range k, σ ^ i / i.factorial)) :
    ν (((((x + h) :: Y).map exp).prod - expProdTaylor (n + 1) ((x + h) :: Y)) -
        (((x :: X).map exp).prod - expProdTaylor (n + 1) (x :: X))) ≤
      (ν h + η) * (Real.exp (‖x‖ + ‖h‖ + σ) -
        ∑ k ∈ Finset.range n, (‖x‖ + ‖h‖ + σ) ^ k / k.factorial) := by
  have hσ0 : 0 ≤ (X.map (‖·‖)).sum := sum_nonneg fun _ hx ↦ by
    obtain ⟨_, _, rfl⟩ := mem_map.1 hx; exact norm_nonneg _
  have hxS : ‖x‖ ≤ ‖x‖ + ‖h‖ := le_add_of_nonneg_right (norm_nonneg h)
  have hyS : ‖x + h‖ ≤ ‖x‖ + ‖h‖ := norm_add_le x h
  have hE : ν ((Y.map exp).prod - (X.map exp).prod) ≤ η * Real.exp σ := by simpa using ih 0
  have hEX : ‖(X.map exp).prod‖ ≤ Real.exp σ := by
    have h0 := norm_prod_exp_sub_expProdTaylor_le 0 X
    simp only [expProdTaylor_zero, sub_zero, Finset.range_zero, Finset.sum_empty] at h0
    exact h0.trans (Real.exp_le_exp.2 hσ)
  rw [prod_exp_sub_expProdTaylor_cons, prod_exp_sub_expProdTaylor_cons]
  generalize ‖x‖ + ‖h‖ = S at hxS hyS ⊢
  have hS0 : 0 ≤ S := (norm_nonneg _).trans hxS
  generalize hEY : (Y.map exp).prod = EY at ih hE ⊢
  generalize hEX' : (X.map exp).prod = EX at ih hE hEX ⊢
  have key : (∑ j ∈ Finset.range (n + 1), ((j.factorial : ℝ)⁻¹ • (x + h) ^ j) *
        (EY - expProdTaylor (n + 1 - j) Y) +
      (exp (x + h) - ∑ j ∈ Finset.range (n + 1), (j.factorial : ℝ)⁻¹ • (x + h) ^ j) * EY) -
      (∑ j ∈ Finset.range (n + 1), ((j.factorial : ℝ)⁻¹ • x ^ j) *
        (EX - expProdTaylor (n + 1 - j) X) +
      (exp x - ∑ j ∈ Finset.range (n + 1), (j.factorial : ℝ)⁻¹ • x ^ j) * EX) =
      ∑ j ∈ Finset.range (n + 1), (((j.factorial : ℝ)⁻¹ • (x + h) ^ j) *
          ((EY - expProdTaylor (n + 1 - j) Y) - (EX - expProdTaylor (n + 1 - j) X)) +
        ((j.factorial : ℝ)⁻¹ • (x + h) ^ j - (j.factorial : ℝ)⁻¹ • x ^ j) *
          (EX - expProdTaylor (n + 1 - j) X)) +
      ((exp (x + h) - ∑ j ∈ Finset.range (n + 1), (j.factorial : ℝ)⁻¹ • (x + h) ^ j) *
          (EY - EX) +
        ((exp (x + h) - ∑ j ∈ Finset.range (n + 1), (j.factorial : ℝ)⁻¹ • (x + h) ^ j) -
          (exp x - ∑ j ∈ Finset.range (n + 1), (j.factorial : ℝ)⁻¹ • x ^ j)) * EX) := by
    simp only [mul_sub, sub_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    abel
  rw [key]
  refine (map_add_le_add ν _ _).trans ((add_le_add ((Finset.le_sum_of_subadditive ν
    (map_zero ν).le (map_add_le_add ν) _ _).trans (Finset.sum_le_sum fun j hj ↦
      (map_add_le_add ν _ _).trans (add_le_add (hl _ _) (hr _ _)))) ((map_add_le_add ν _ _).trans
        (add_le_add (hl _ _) (hr _ _)))).trans ?_)
  have hrx := norm_exp_sub_sum_range_le (n + 1) hyS
  have hdr := seminorm_exp_sub_sum_range_sub_le ν hν hl hr n hxS hyS
  rw [add_sub_cancel_left] at hdr
  calc ∑ j ∈ Finset.range (n + 1), (‖(j.factorial : ℝ)⁻¹ • (x + h) ^ j‖ *
          ν ((EY - expProdTaylor (n + 1 - j) Y) - (EX - expProdTaylor (n + 1 - j) X)) +
        ν ((j.factorial : ℝ)⁻¹ • (x + h) ^ j - (j.factorial : ℝ)⁻¹ • x ^ j) *
          ‖EX - expProdTaylor (n + 1 - j) X‖) +
      (‖exp (x + h) - ∑ j ∈ Finset.range (n + 1), (j.factorial : ℝ)⁻¹ • (x + h) ^ j‖ *
          ν (EY - EX) +
        ν ((exp (x + h) - ∑ j ∈ Finset.range (n + 1), (j.factorial : ℝ)⁻¹ • (x + h) ^ j) -
          (exp x - ∑ j ∈ Finset.range (n + 1), (j.factorial : ℝ)⁻¹ • x ^ j)) * ‖EX‖)
      ≤ ∑ j ∈ Finset.range (n + 1), (η * (S ^ j / j.factorial *
          (Real.exp σ - ∑ i ∈ Finset.range (n - j), σ ^ i / i.factorial)) +
        ν h * (j * S ^ (j - 1) / j.factorial *
          (Real.exp σ - ∑ i ∈ Finset.range (n + 1 - j), σ ^ i / i.factorial))) +
      (η * ((Real.exp S - ∑ j ∈ Finset.range (n + 1), S ^ j / j.factorial) * Real.exp σ) +
        ν h * ((Real.exp S - ∑ j ∈ Finset.range n, S ^ j / j.factorial) * Real.exp σ)) := by
        refine add_le_add (Finset.sum_le_sum fun j hj ↦ add_le_add ?_ ?_) (add_le_add ?_ ?_)
        · have hj' : n + 1 - j = n - j + 1 := by have := Finset.mem_range.1 hj; omega
          have he : ‖(j.factorial : ℝ)⁻¹ • (x + h) ^ j‖ ≤ S ^ j / j.factorial := by
            rw [norm_smul, Real.norm_of_nonneg (by positivity), div_eq_inv_mul]
            exact mul_le_mul_of_nonneg_left ((norm_pow_le _ _).trans
              (pow_le_pow_left₀ (norm_nonneg _) hyS _)) (by positivity)
          rw [hj']
          have hR := ih (n - j)
          refine (mul_le_mul he hR (apply_nonneg ν _)
            (div_nonneg (pow_nonneg hS0 _) (Nat.cast_nonneg _))).trans_eq (by ring)
        · have he : ν ((j.factorial : ℝ)⁻¹ • (x + h) ^ j - (j.factorial : ℝ)⁻¹ • x ^ j) ≤
              ν h * (j * S ^ (j - 1) / j.factorial) := by
            rw [← smul_sub, map_smul_eq_mul, Real.norm_of_nonneg (by positivity)]
            have hp := ν.toAddGroupSeminorm.pow_sub_pow_le hl hr hyS hxS j
            rw [add_sub_cancel_left] at hp
            calc (j.factorial : ℝ)⁻¹ * ν ((x + h) ^ j - x ^ j)
                ≤ (j.factorial : ℝ)⁻¹ * (j * S ^ (j - 1) * ν h) :=
                  mul_le_mul_of_nonneg_left hp (by positivity)
              _ = ν h * (j * S ^ (j - 1) / j.factorial) := by ring
          have hR : ‖EX - expProdTaylor (n + 1 - j) X‖ ≤
              Real.exp σ - ∑ i ∈ Finset.range (n + 1 - j), σ ^ i / i.factorial := by
            rw [← hEX']
            exact (norm_prod_exp_sub_expProdTaylor_le _ X).trans
              (Real.exp_sub_sum_range_le_of_le _ hσ0 hσ)
          refine (mul_le_mul he hR (norm_nonneg _) (mul_nonneg (apply_nonneg ν _) (div_nonneg
            (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hS0 _)) (Nat.cast_nonneg _)))).trans_eq
            (by ring)
        · exact (mul_le_mul hrx hE (apply_nonneg ν _) ((norm_nonneg _).trans hrx)).trans_eq
            (by ring)
        · exact (mul_le_mul hdr hEX (norm_nonneg _) ((apply_nonneg ν _).trans hdr)).trans_eq
            (by ring)
    _ = (ν h + η) * (Real.exp (S + σ) - ∑ k ∈ Finset.range n, (S + σ) ^ k / k.factorial) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
        linear_combination η * Real.sum_range_succ_mul_exp_sub_add_eq n S σ +
          ν h * Real.sum_range_succ_mul_pow_sub_one_add_eq n S σ

/-- **The increment of the Taylor remainder of a product of exponentials in a seminorm**: for
pairs `(xᵢ, hᵢ)` and a continuous seminorm `ν` with `ν (a h) ≤ ‖a‖ ν h`, `ν (h b) ≤ ν h ‖b‖`,
`R_{n+1} = ∏ exp - T_{n+1}` satisfies
`ν (R_{n+1}(x + h) - R_{n+1}(x)) ≤ (∑ ν hᵢ) ρ_n(∑ (‖xᵢ‖ + ‖hᵢ‖))`. -/
theorem seminorm_prod_exp_sub_expProdTaylor_sub_le (ν : Seminorm ℝ 𝔸) (hν : Continuous ν)
    (hl : ∀ a h : 𝔸, ν (a * h) ≤ ‖a‖ * ν h) (hr : ∀ h b : 𝔸, ν (h * b) ≤ ν h * ‖b‖) (n : ℕ)
    (L : List (𝔸 × 𝔸)) :
    ν ((((L.map fun p ↦ p.1 + p.2).map exp).prod -
          expProdTaylor (n + 1) (L.map fun p ↦ p.1 + p.2)) -
        (((L.map Prod.fst).map exp).prod - expProdTaylor (n + 1) (L.map Prod.fst))) ≤
      (L.map fun p ↦ ν p.2).sum * (Real.exp (L.map fun p ↦ ‖p.1‖ + ‖p.2‖).sum -
        ∑ k ∈ Finset.range n, (L.map fun p ↦ ‖p.1‖ + ‖p.2‖).sum ^ k / k.factorial) := by
  induction L generalizing n with
  | nil => simp
  | cons p L ih =>
    have hσ : ((L.map Prod.fst).map (‖·‖)).sum ≤
        (L.map fun p : 𝔸 × 𝔸 ↦ ‖p.1‖ + ‖p.2‖).sum := by
      rw [map_map, sum_map_add]
      exact le_add_of_nonneg_right (sum_nonneg fun _ hx ↦ by
        obtain ⟨_, _, rfl⟩ := mem_map.1 hx; exact norm_nonneg _)
    simp only [map_cons, sum_cons]
    exact seminorm_prod_exp_sub_expProdTaylor_sub_cons_le ν hν hl hr n p.1 p.2 _ _ hσ ih

/-- **The increment of the Taylor remainder of a product of exponentials**: for a list of pairs
`(xᵢ, hᵢ)`, `R_{n+1} = ∏ exp - T_{n+1}` satisfies
`‖R_{n+1}(x + h) - R_{n+1}(x)‖ ≤ (∑ ‖hᵢ‖) ρ_n(∑ (‖xᵢ‖ + ‖hᵢ‖))`
(`seminorm_prod_exp_sub_expProdTaylor_sub_le` at `ν = ‖·‖`). -/
theorem norm_prod_exp_sub_expProdTaylor_sub_le (n : ℕ) (L : List (𝔸 × 𝔸)) :
    ‖(((L.map fun p ↦ p.1 + p.2).map exp).prod -
          expProdTaylor (n + 1) (L.map fun p ↦ p.1 + p.2)) -
        (((L.map Prod.fst).map exp).prod - expProdTaylor (n + 1) (L.map Prod.fst))‖ ≤
      (L.map fun p ↦ ‖p.2‖).sum * (Real.exp (L.map fun p ↦ ‖p.1‖ + ‖p.2‖).sum -
        ∑ k ∈ Finset.range n, (L.map fun p ↦ ‖p.1‖ + ‖p.2‖).sum ^ k / k.factorial) :=
  seminorm_prod_exp_sub_expProdTaylor_sub_le (normSeminorm ℝ 𝔸) continuous_norm norm_mul_le
    norm_mul_le n L

/-! ### Differentiable families -/

section Family

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

omit [NormOneClass 𝔸] [CompleteSpace 𝔸] in
/-- The Taylor polynomial of a product of exponentials of a list of differentiable maps
`fᵢ : E → 𝔸` is differentiable in `v`. -/
theorem differentiable_expProdTaylor_family (n : ℕ) {L : List (E → 𝔸)}
    (hL : ∀ f ∈ L, Differentiable ℝ f) :
    Differentiable ℝ fun v ↦ expProdTaylor n (L.map (· v)) := by
  induction L generalizing n with
  | nil => simp
  | cons f L ih =>
    simp only [map_cons, expProdTaylor_cons]
    refine Differentiable.fun_sum fun j _ ↦ ?_
    exact (((hL f (by simp)).pow j).const_smul (j.factorial : ℝ)⁻¹).mul
      (ih (n - j) fun g hg ↦ hL g (by simp [hg]))

omit [NormOneClass 𝔸] in
/-- The product of exponentials of a list of differentiable maps `fᵢ : E → 𝔸` is
differentiable in `v`. -/
theorem differentiable_prod_exp_family {L : List (E → 𝔸)} (hL : ∀ f ∈ L, Differentiable ℝ f) :
    Differentiable ℝ fun v ↦ ((L.map (· v)).map exp).prod := by
  have hexp : Differentiable ℝ (exp : 𝔸 → 𝔸) := fun x ↦
    (exp_analytic (𝕂 := ℝ) x).differentiableAt
  induction L with
  | nil => simp
  | cons f L ih =>
    simp only [map_cons, prod_cons]
    exact (hexp.comp (hL f (by simp))).mul (ih fun g hg ↦ hL g (by simp [hg]))

omit [NormOneClass 𝔸] in
/-- The Taylor remainder `∏ exp - T_n` of a list of differentiable maps `fᵢ : E → 𝔸` is
differentiable in `v`. -/
theorem differentiable_prod_exp_sub_expProdTaylor_family (n : ℕ) {L : List (E → 𝔸)}
    (hL : ∀ f ∈ L, Differentiable ℝ f) :
    Differentiable ℝ fun v ↦ ((L.map (· v)).map exp).prod - expProdTaylor n (L.map (· v)) :=
  (differentiable_prod_exp_family hL).sub (differentiable_expProdTaylor_family n hL)

end Family

/-! ### The derivative of the remainder along a line -/

omit [NormOneClass 𝔸] [CompleteSpace 𝔸] in
theorem differentiable_expProdTaylor_line (n : ℕ) (L : List (𝔸 × 𝔸)) :
    Differentiable ℝ fun t : ℝ ↦ expProdTaylor n (L.map fun p ↦ p.1 + t • p.2) := by
  have h := differentiable_expProdTaylor_family n (L := L.map fun p (t : ℝ) ↦ p.1 + t • p.2)
    fun f hf ↦ by obtain ⟨p, _, rfl⟩ := mem_map.1 hf; fun_prop
  simpa only [map_map, Function.comp_def] using h

omit [NormOneClass 𝔸] in
theorem differentiable_prod_exp_sub_expProdTaylor_line (n : ℕ) (L : List (𝔸 × 𝔸)) :
    Differentiable ℝ fun t : ℝ ↦ ((L.map fun p ↦ p.1 + t • p.2).map exp).prod -
      expProdTaylor n (L.map fun p ↦ p.1 + t • p.2) := by
  have h := differentiable_prod_exp_sub_expProdTaylor_family n
    (L := L.map fun p (t : ℝ) ↦ p.1 + t • p.2)
    fun f hf ↦ by obtain ⟨p, _, rfl⟩ := mem_map.1 hf; fun_prop
  simpa only [map_map, Function.comp_def] using h

/-- **The derivative of the Taylor remainder of a product of exponentials along a line, in a
seminorm**: for pairs `(xᵢ, hᵢ)` and a continuous seminorm `ν` with `ν (a h) ≤ ‖a‖ ν h`,
`ν (h b) ≤ ν h ‖b‖`, `ν (d/dt R_{n+1}(x + t h)|₀) ≤ (∑ ν hᵢ) (e^σ - ∑_{k<n} σ^k/k!)`,
`σ = ∑ ‖xᵢ‖`. -/
theorem seminorm_deriv_prod_exp_sub_expProdTaylor_line_le (ν : Seminorm ℝ 𝔸) (hν : Continuous ν)
    (hl : ∀ a h : 𝔸, ν (a * h) ≤ ‖a‖ * ν h) (hr : ∀ h b : 𝔸, ν (h * b) ≤ ν h * ‖b‖) (n : ℕ)
    (L : List (𝔸 × 𝔸)) :
    ν (deriv (fun t : ℝ ↦ ((L.map fun p ↦ p.1 + t • p.2).map exp).prod -
        expProdTaylor (n + 1) (L.map fun p ↦ p.1 + t • p.2)) 0) ≤
      (L.map fun p ↦ ν p.2).sum * (Real.exp (L.map fun p ↦ ‖p.1‖).sum -
        ∑ k ∈ Finset.range n, (L.map fun p ↦ ‖p.1‖).sum ^ k / k.factorial) := by
  have hf := (differentiable_prod_exp_sub_expProdTaylor_line (n + 1) L 0).hasFDerivAt
  have hc : Continuous fun t : ℝ ↦ (L.map fun p ↦ ν p.2).sum *
      (Real.exp ((L.map fun p ↦ ‖p.1‖).sum + t * (L.map fun p ↦ ‖p.2‖).sum) -
        ∑ k ∈ Finset.range n, ((L.map fun p ↦ ‖p.1‖).sum + t * (L.map fun p ↦ ‖p.2‖).sum) ^ k /
          k.factorial) :=
    continuous_const.mul ((Real.continuous_exp.comp (by fun_prop)).sub (by fun_prop))
  have hg := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
  simp only [zero_mul, add_zero] at hg
  rw [← fderiv_apply_one_eq_deriv]
  refine hf.seminorm_apply_le_of_le 1 hν hg fun t ht ↦ ?_
  have h := seminorm_prod_exp_sub_expProdTaylor_sub_le ν hν hl hr n
    (L.map fun p ↦ (p.1, t • p.2))
  simp only [map_map, Function.comp_def, norm_smul, map_smul_eq_mul, Real.norm_of_nonneg ht.le,
    sum_map_add, sum_map_mul_left] at h
  simp only [zero_add, zero_smul, add_zero, smul_eq_mul, mul_one, map_map, Function.comp_def]
  refine h.trans_eq ?_
  ring

/-- **The derivative of the Taylor remainder of a product of exponentials along a line**: for
pairs `(xᵢ, hᵢ)`, `‖d/dt R_{n+1}(x + t h)|₀‖ ≤ (∑ ‖hᵢ‖) (e^σ - ∑_{k<n} σ^k/k!)`, `σ = ∑ ‖xᵢ‖`
(`seminorm_deriv_prod_exp_sub_expProdTaylor_line_le` at `ν = ‖·‖`). -/
theorem norm_deriv_prod_exp_sub_expProdTaylor_line_le (n : ℕ) (L : List (𝔸 × 𝔸)) :
    ‖deriv (fun t : ℝ ↦ ((L.map fun p ↦ p.1 + t • p.2).map exp).prod -
        expProdTaylor (n + 1) (L.map fun p ↦ p.1 + t • p.2)) 0‖ ≤
      (L.map fun p ↦ ‖p.2‖).sum * (Real.exp (L.map fun p ↦ ‖p.1‖).sum -
        ∑ k ∈ Finset.range n, (L.map fun p ↦ ‖p.1‖).sum ^ k / k.factorial) :=
  seminorm_deriv_prod_exp_sub_expProdTaylor_line_le (normSeminorm ℝ 𝔸) continuous_norm
    norm_mul_le norm_mul_le n L

/-- **The quartic remainder of a product of exponentials along a line, in a seminorm**: for a
continuous seminorm `ν` with `ν (a h) ≤ ‖a‖ ν h`, `ν (h b) ≤ ν h ‖b‖`,
`ν (d/dt R₄(x + t h)|₀) ≤ h σ³ e^σ / 6`, `σ = ∑ ‖xᵢ‖`, `h = ∑ ν hᵢ` (rs33 (N2)). -/
theorem seminorm_deriv_prod_exp_sub_expProdTaylor_four_line_le (ν : Seminorm ℝ 𝔸)
    (hν : Continuous ν) (hl : ∀ a h : 𝔸, ν (a * h) ≤ ‖a‖ * ν h)
    (hr : ∀ h b : 𝔸, ν (h * b) ≤ ν h * ‖b‖) (L : List (𝔸 × 𝔸)) :
    ν (deriv (fun t : ℝ ↦ ((L.map fun p ↦ p.1 + t • p.2).map exp).prod -
        expProdTaylor 4 (L.map fun p ↦ p.1 + t • p.2)) 0) ≤
      (L.map fun p ↦ ν p.2).sum * (L.map fun p ↦ ‖p.1‖).sum ^ 3 *
        Real.exp (L.map fun p ↦ ‖p.1‖).sum / 6 := by
  refine (seminorm_deriv_prod_exp_sub_expProdTaylor_line_le ν hν hl hr 3 L).trans ?_
  have ha : 0 ≤ (L.map fun p ↦ ‖p.1‖).sum := sum_nonneg fun _ hx ↦ by
    obtain ⟨_, _, rfl⟩ := mem_map.1 hx; exact norm_nonneg _
  have hh : 0 ≤ (L.map fun p ↦ ν p.2).sum := sum_nonneg fun _ hx ↦ by
    obtain ⟨_, _, rfl⟩ := mem_map.1 hx; exact apply_nonneg ν _
  calc _ ≤ (L.map fun p ↦ ν p.2).sum * ((L.map fun p ↦ ‖p.1‖).sum ^ 3 *
        Real.exp (L.map fun p ↦ ‖p.1‖).sum / 6) :=
        mul_le_mul_of_nonneg_left (Real.exp_sub_sum_range_three_le ha) hh
    _ = _ := by ring

/-- **The quartic remainder of a product of exponentials along a line**:
`‖d/dt R₄(x + t h)|₀‖ ≤ h σ³ e^σ / 6`, `σ = ∑ ‖xᵢ‖`, `h = ∑ ‖hᵢ‖`
(`seminorm_deriv_prod_exp_sub_expProdTaylor_four_line_le` at `ν = ‖·‖`). -/
theorem norm_deriv_prod_exp_sub_expProdTaylor_four_line_le (L : List (𝔸 × 𝔸)) :
    ‖deriv (fun t : ℝ ↦ ((L.map fun p ↦ p.1 + t • p.2).map exp).prod -
        expProdTaylor 4 (L.map fun p ↦ p.1 + t • p.2)) 0‖ ≤
      (L.map fun p ↦ ‖p.2‖).sum * (L.map fun p ↦ ‖p.1‖).sum ^ 3 *
        Real.exp (L.map fun p ↦ ‖p.1‖).sum / 6 :=
  seminorm_deriv_prod_exp_sub_expProdTaylor_four_line_le (normSeminorm ℝ 𝔸) continuous_norm
    norm_mul_le norm_mul_le L

omit [CompleteSpace 𝔸] in
/-- **The derivative of a homogeneous part of a product of exponentials along a line, in a
seminorm**: for pairs `(xᵢ, hᵢ)` and a continuous seminorm `ν` with `ν (a h) ≤ ‖a‖ ν h`,
`ν (h b) ≤ ν h ‖b‖`, the part `P_{k+1} = T_{k+2} - T_{k+1}` of total degree `k + 1` satisfies
`ν (d/dt P_{k+1}(x + t h)|₀) ≤ (∑ ν hᵢ) σ^k/k!`, `σ = ∑ ‖xᵢ‖` (the marked-word majorant). -/
theorem seminorm_deriv_expProdTaylor_succ_sub_line_le (ν : Seminorm ℝ 𝔸) (hν : Continuous ν)
    (hl : ∀ a h : 𝔸, ν (a * h) ≤ ‖a‖ * ν h) (hr : ∀ h b : 𝔸, ν (h * b) ≤ ν h * ‖b‖) (k : ℕ)
    (L : List (𝔸 × 𝔸)) :
    ν (deriv (fun t : ℝ ↦ expProdTaylor (k + 2) (L.map fun p ↦ p.1 + t • p.2) -
        expProdTaylor (k + 1) (L.map fun p ↦ p.1 + t • p.2)) 0) ≤
      (L.map fun p ↦ ν p.2).sum * ((L.map fun p ↦ ‖p.1‖).sum ^ k / k.factorial) := by
  have hf := ((differentiable_expProdTaylor_line (k + 2) L).sub
    (differentiable_expProdTaylor_line (k + 1) L) 0).hasFDerivAt
  have hc : Continuous fun t : ℝ ↦ (L.map fun p ↦ ν p.2).sum *
      (((L.map fun p ↦ ‖p.1‖).sum + t * (L.map fun p ↦ ‖p.2‖).sum) ^ k / k.factorial) := by
    fun_prop
  have hg := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
  simp only [zero_mul, add_zero] at hg
  rw [← fderiv_apply_one_eq_deriv]
  refine hf.seminorm_apply_le_of_le 1 hν hg fun t ht ↦ ?_
  have h := seminorm_expProdTaylor_succ_sub_sub_le ν hl hr k (L.map fun p ↦ (p.1, t • p.2))
  simp only [map_map, Function.comp_def, norm_smul, map_smul_eq_mul, Real.norm_of_nonneg ht.le,
    sum_map_add, sum_map_mul_left] at h
  simp only [Pi.sub_apply, zero_add, zero_smul, add_zero, smul_eq_mul, mul_one]
  refine h.trans_eq ?_
  ring

omit [CompleteSpace 𝔸] in
/-- **The derivative of the cubic part of a product of exponentials along a line, in a
seminorm**: `ν (d/dt (T₄ - T₃)(x + t h)|₀) ≤ h σ²/2`, `σ = ∑ ‖xᵢ‖`, `h = ∑ ν hᵢ` (the marked-word
cubic majorant of research note rs33 §10). -/
theorem seminorm_deriv_expProdTaylor_four_sub_three_line_le (ν : Seminorm ℝ 𝔸)
    (hν : Continuous ν) (hl : ∀ a h : 𝔸, ν (a * h) ≤ ‖a‖ * ν h)
    (hr : ∀ h b : 𝔸, ν (h * b) ≤ ν h * ‖b‖) (L : List (𝔸 × 𝔸)) :
    ν (deriv (fun t : ℝ ↦ expProdTaylor 4 (L.map fun p ↦ p.1 + t • p.2) -
        expProdTaylor 3 (L.map fun p ↦ p.1 + t • p.2)) 0) ≤
      (L.map fun p ↦ ν p.2).sum * (L.map fun p ↦ ‖p.1‖).sum ^ 2 / 2 := by
  have h := seminorm_deriv_expProdTaylor_succ_sub_line_le ν hν hl hr 2 L
  simp only [Nat.reduceAdd, Nat.factorial_two, Nat.cast_ofNat] at h
  exact h.trans_eq (by ring)

/-! ### The Fréchet derivative of the remainder on `Fin m → 𝔸` -/

omit [NormOneClass 𝔸] in
theorem differentiable_prod_ofFn_exp (m : ℕ) :
    Differentiable ℝ fun X : Fin m → 𝔸 ↦ (ofFn fun i ↦ exp (X i)).prod := by
  have hexp : Differentiable ℝ (exp : 𝔸 → 𝔸) := fun x ↦
    (exp_analytic (𝕂 := ℝ) x).differentiableAt
  induction m with
  | zero => simp
  | succ m ih =>
    simp only [ofFn_succ, prod_cons]
    have h0 : Differentiable ℝ fun X : Fin (m + 1) → 𝔸 ↦ X 0 := by fun_prop
    have hs : Differentiable ℝ fun X : Fin (m + 1) → 𝔸 ↦ fun i : Fin m ↦ X i.succ := by fun_prop
    exact (hexp.comp h0).mul (ih.comp hs)

omit [NormOneClass 𝔸] [CompleteSpace 𝔸] in
theorem differentiable_expProdTaylor_ofFn (n m : ℕ) :
    Differentiable ℝ fun X : Fin m → 𝔸 ↦ expProdTaylor n (ofFn X) := by
  induction m generalizing n with
  | zero => simp
  | succ m ih =>
    simp only [ofFn_succ, expProdTaylor_cons]
    refine Differentiable.fun_sum fun j _ ↦ ?_
    have h0 : Differentiable ℝ fun X : Fin (m + 1) → 𝔸 ↦ X 0 := by fun_prop
    have hs : Differentiable ℝ fun X : Fin (m + 1) → 𝔸 ↦ fun i : Fin m ↦ X i.succ := by fun_prop
    exact ((h0.pow j).const_smul (j.factorial : ℝ)⁻¹).mul ((ih (n - j)).comp hs)

omit [NormOneClass 𝔸] in
theorem differentiable_prod_ofFn_exp_sub_expProdTaylor (n m : ℕ) :
    Differentiable ℝ fun X : Fin m → 𝔸 ↦
      (ofFn fun i ↦ exp (X i)).prod - expProdTaylor n (ofFn X) :=
  (differentiable_prod_ofFn_exp m).sub (differentiable_expProdTaylor_ofFn n m)

/-- **The derivative of the Taylor remainder of a product of exponentials in a seminorm**: on
`Fin m → 𝔸`, for a continuous seminorm `ν` with `ν (a h) ≤ ‖a‖ ν h`, `ν (h b) ≤ ν h ‖b‖`,
`ν (D R_{n+1}(X)[H]) ≤ (∑ ν Hᵢ) (e^a - ∑_{k<n} a^k/k!)`, `a = ∑ ‖Xᵢ‖`,
`R_{n+1} = ∏ exp - T_{n+1}`. -/
theorem seminorm_fderiv_prod_ofFn_exp_sub_expProdTaylor_le (ν : Seminorm ℝ 𝔸) (hν : Continuous ν)
    (hl : ∀ a h : 𝔸, ν (a * h) ≤ ‖a‖ * ν h) (hr : ∀ h b : 𝔸, ν (h * b) ≤ ν h * ‖b‖) (n : ℕ)
    {m : ℕ} (X H : Fin m → 𝔸) :
    ν (fderiv ℝ (fun Y : Fin m → 𝔸 ↦ (ofFn fun i ↦ exp (Y i)).prod -
        expProdTaylor (n + 1) (ofFn Y)) X H) ≤
      (∑ i, ν (H i)) * (Real.exp (∑ i, ‖X i‖) -
        ∑ k ∈ Finset.range n, (∑ i, ‖X i‖) ^ k / k.factorial) := by
  have hf := (differentiable_prod_ofFn_exp_sub_expProdTaylor (n + 1) m X).hasFDerivAt
  have hc : Continuous fun t : ℝ ↦ (∑ i, ν (H i)) * (Real.exp (∑ i, ‖X i‖ + t * ∑ i, ‖H i‖) -
      ∑ k ∈ Finset.range n, (∑ i, ‖X i‖ + t * ∑ i, ‖H i‖) ^ k / k.factorial) :=
    continuous_const.mul ((Real.continuous_exp.comp (by fun_prop)).sub (by fun_prop))
  have hg := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
  simp only [zero_mul, add_zero] at hg
  refine hf.seminorm_apply_le_of_le H hν hg fun t ht ↦ ?_
  have h := seminorm_prod_exp_sub_expProdTaylor_sub_le ν hν hl hr n
    (ofFn fun i ↦ (X i, t • H i))
  simp only [map_ofFn, Function.comp_def, sum_ofFn, norm_smul, map_smul_eq_mul,
    Real.norm_of_nonneg ht.le] at h
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at h
  refine h.trans_eq ?_
  ring

/-- **The derivative of the Taylor remainder of a product of exponentials**: on `Fin m → 𝔸`,
`‖D R_{n+1}(X)[H]‖ ≤ (∑ ‖Hᵢ‖) (e^a - ∑_{k<n} a^k/k!)`, `a = ∑ ‖Xᵢ‖`,
`R_{n+1} = ∏ exp - T_{n+1}` (`seminorm_fderiv_prod_ofFn_exp_sub_expProdTaylor_le` at
`ν = ‖·‖`). -/
theorem norm_fderiv_prod_ofFn_exp_sub_expProdTaylor_le (n : ℕ) {m : ℕ} (X H : Fin m → 𝔸) :
    ‖fderiv ℝ (fun Y : Fin m → 𝔸 ↦ (ofFn fun i ↦ exp (Y i)).prod -
        expProdTaylor (n + 1) (ofFn Y)) X H‖ ≤
      (∑ i, ‖H i‖) * (Real.exp (∑ i, ‖X i‖) -
        ∑ k ∈ Finset.range n, (∑ i, ‖X i‖) ^ k / k.factorial) :=
  seminorm_fderiv_prod_ofFn_exp_sub_expProdTaylor_le (normSeminorm ℝ 𝔸) continuous_norm
    norm_mul_le norm_mul_le n X H

/-- **The quartic remainder of a product of exponentials in a seminorm** (rs33 (N2)): on
`Fin m → 𝔸`, for a continuous seminorm `ν` with `ν (a h) ≤ ‖a‖ ν h`, `ν (h b) ≤ ν h ‖b‖`, the
remainder `R₄ = ∏ exp - T₄` satisfies `ν (D R₄(X)[H]) ≤ h a³ e^a / 6`, `a = ∑ ‖Xᵢ‖`,
`h = ∑ ν Hᵢ`. -/
theorem seminorm_fderiv_prod_ofFn_exp_sub_expProdTaylor_four_le (ν : Seminorm ℝ 𝔸)
    (hν : Continuous ν) (hl : ∀ a h : 𝔸, ν (a * h) ≤ ‖a‖ * ν h)
    (hr : ∀ h b : 𝔸, ν (h * b) ≤ ν h * ‖b‖) {m : ℕ} (X H : Fin m → 𝔸) :
    ν (fderiv ℝ (fun Y : Fin m → 𝔸 ↦ (ofFn fun i ↦ exp (Y i)).prod -
        expProdTaylor 4 (ofFn Y)) X H) ≤
      (∑ i, ν (H i)) * (∑ i, ‖X i‖) ^ 3 * Real.exp (∑ i, ‖X i‖) / 6 := by
  refine (seminorm_fderiv_prod_ofFn_exp_sub_expProdTaylor_le ν hν hl hr 3 X H).trans ?_
  have ha : 0 ≤ ∑ i, ‖X i‖ := Finset.sum_nonneg fun i _ ↦ norm_nonneg _
  have hh : 0 ≤ ∑ i, ν (H i) := Finset.sum_nonneg fun i _ ↦ apply_nonneg ν _
  calc _ ≤ (∑ i, ν (H i)) * ((∑ i, ‖X i‖) ^ 3 * Real.exp (∑ i, ‖X i‖) / 6) :=
        mul_le_mul_of_nonneg_left (Real.exp_sub_sum_range_three_le ha) hh
    _ = _ := by ring

/-- **The quartic remainder of a product of exponentials**: on `Fin m → 𝔸`, the remainder
`R₄ = ∏ exp - T₄` after total degree three satisfies `‖D R₄(X)[H]‖ ≤ h a³ e^a / 6`,
`a = ∑ ‖Xᵢ‖`, `h = ∑ ‖Hᵢ‖` (`seminorm_fderiv_prod_ofFn_exp_sub_expProdTaylor_four_le` at
`ν = ‖·‖`). -/
theorem norm_fderiv_prod_ofFn_exp_sub_expProdTaylor_four_le {m : ℕ} (X H : Fin m → 𝔸) :
    ‖fderiv ℝ (fun Y : Fin m → 𝔸 ↦ (ofFn fun i ↦ exp (Y i)).prod -
        expProdTaylor 4 (ofFn Y)) X H‖ ≤
      (∑ i, ‖H i‖) * (∑ i, ‖X i‖) ^ 3 * Real.exp (∑ i, ‖X i‖) / 6 :=
  seminorm_fderiv_prod_ofFn_exp_sub_expProdTaylor_four_le (normSeminorm ℝ 𝔸) continuous_norm
    norm_mul_le norm_mul_le X H

end List
