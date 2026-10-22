/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.SpecialFunctions.Exponential

/-!
# The exponential near `1` in a Banach algebra

* `NormedSpace.norm_exp_sub_one_le`: `‖exp x - 1‖ ≤ e^{‖x‖} - 1` in any real Banach algebra (complex
  Banach algebras are real ones through `NormedAlgebra.complexToReal`).
* `NormedSpace.norm_exp_sub_one_le_two_mul`: `‖exp x - 1‖ ≤ 2 ‖x‖` for `‖x‖ ≤ 1`.
* `NormedSpace.exp_mem_of_isClosed`: the exponential of an element of a closed complex subalgebra
  lies in it.
* `NormedSpace.expSubOneTaylor N x = ∑_{j=1}^{N} x^j / j!`, the Taylor polynomial of `exp x - 1`:
  `NormedSpace.norm_expSubOneTaylor_le` (`≤ e^{‖x‖} - 1`, hence `≤ 2 ‖x‖` for `‖x‖ ≤ 1`) and
  `NormedSpace.norm_exp_sub_one_sub_expSubOneTaylor_le`
  (`‖exp x - 1 - p_N x‖ ≤ ‖x‖^{N+1} e^{‖x‖} / (N + 1)!`, hence `≤ e ‖x‖ / (N + 1)!` for `‖x‖ ≤ 1`).

These are the one home of these bounds; the background field (`ExpBarycenter/LocalLog`) and the
cluster logarithm (`ClusterExpansion/Logarithm`) consume them.
-/

@[expose] public section

open Finset

namespace NormedSpace

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸]

/-- **The exponential bound in a Banach algebra**: `‖exp x - 1‖ ≤ e^{‖x‖} - 1`. -/
theorem norm_exp_sub_one_le (x : 𝔸) : ‖exp x - 1‖ ≤ Real.exp ‖x‖ - 1 := by
  have hs := (hasSum_nat_add_iff' 1).2 (exp_series_hasSum_exp' (𝕂 := ℝ) x)
  have hr := (hasSum_nat_add_iff' 1).2 (exp_series_hasSum_exp' (𝕂 := ℝ) ‖x‖)
  have h0 : ∑ i ∈ range 1, ((i.factorial : ℝ)⁻¹ • x ^ i) = 1 := by simp
  have h0' : ∑ i ∈ range 1, ((i.factorial : ℝ)⁻¹ • ‖x‖ ^ i) = 1 := by simp
  rw [h0] at hs
  rw [h0', ← congrFun Real.exp_eq_exp_ℝ ‖x‖] at hr
  refine hs.norm_le_of_bounded hr fun n => ?_
  rw [norm_smul, smul_eq_mul, Real.norm_of_nonneg (by positivity)]
  exact mul_le_mul_of_nonneg_left (norm_pow_le' x n.succ_pos) (by positivity)

/-- For `‖x‖ ≤ 1`, `‖exp x - 1‖ ≤ 2 ‖x‖`. -/
theorem norm_exp_sub_one_le_two_mul {x : 𝔸} (hx : ‖x‖ ≤ 1) : ‖exp x - 1‖ ≤ 2 * ‖x‖ := by
  have h := Real.abs_exp_sub_one_le (x := ‖x‖) (by rwa [abs_norm])
  rw [abs_norm] at h
  exact (norm_exp_sub_one_le x).trans ((le_abs_self _).trans h)

/-- The Taylor polynomial `∑_{j=1}^{N} x^j / j!` of `exp x - 1`. -/
noncomputable def expSubOneTaylor (N : ℕ) (x : 𝔸) : 𝔸 :=
  ∑ j ∈ range N, ((j + 1).factorial : ℝ)⁻¹ • x ^ (j + 1)

omit [CompleteSpace 𝔸] in
theorem one_add_expSubOneTaylor (N : ℕ) (x : 𝔸) :
    1 + expSubOneTaylor N x = ∑ i ∈ range (N + 1), (i.factorial : ℝ)⁻¹ • x ^ i := by
  rw [sum_range_succ', expSubOneTaylor]
  simp [add_comm]

omit [CompleteSpace 𝔸] in
/-- `‖∑_{j=1}^{N} x^j / j!‖ ≤ e^{‖x‖} - 1`. -/
theorem norm_expSubOneTaylor_le (N : ℕ) (x : 𝔸) :
    ‖expSubOneTaylor N x‖ ≤ Real.exp ‖x‖ - 1 := by
  calc ‖expSubOneTaylor N x‖ ≤ ∑ j ∈ range N, ‖x‖ ^ (j + 1) / (j + 1).factorial := by
        refine (norm_sum_le _ _).trans (sum_le_sum fun j _ => ?_)
        rw [norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_eq_div]
        exact div_le_div_of_nonneg_right (norm_pow_le' x j.succ_pos) (Nat.cast_nonneg _)
    _ = ∑ i ∈ range (N + 1), ‖x‖ ^ i / i.factorial - 1 := by
        rw [sum_range_succ']
        simp
    _ ≤ Real.exp ‖x‖ - 1 := sub_le_sub_right (Real.sum_le_exp_of_nonneg (norm_nonneg x) _) 1

omit [CompleteSpace 𝔸] in
/-- For `‖x‖ ≤ 1`, `‖∑_{j=1}^{N} x^j / j!‖ ≤ 2 ‖x‖`. -/
theorem norm_expSubOneTaylor_le_two_mul (N : ℕ) {x : 𝔸} (hx : ‖x‖ ≤ 1) :
    ‖expSubOneTaylor N x‖ ≤ 2 * ‖x‖ := by
  have h := Real.abs_exp_sub_one_le (x := ‖x‖) (by rwa [abs_norm])
  rw [abs_norm] at h
  exact (norm_expSubOneTaylor_le N x).trans ((le_abs_self _).trans h)

/-- **The remainder of the Taylor polynomial**:
`‖exp x - 1 - ∑_{j=1}^{N} x^j / j!‖ ≤ ‖x‖^{N+1} e^{‖x‖} / (N + 1)!`. -/
theorem norm_exp_sub_one_sub_expSubOneTaylor_le (N : ℕ) (x : 𝔸) :
    ‖exp x - 1 - expSubOneTaylor N x‖ ≤
      ‖x‖ ^ (N + 1) * Real.exp ‖x‖ / (N + 1).factorial := by
  have hs := (hasSum_nat_add_iff' (N + 1)).2 (exp_series_hasSum_exp' (𝕂 := ℝ) x)
  rw [← one_add_expSubOneTaylor, ← sub_sub] at hs
  have hr := ((exp_series_hasSum_exp' (𝕂 := ℝ) ‖x‖).mul_left
    (‖x‖ ^ (N + 1) / (N + 1).factorial))
  rw [← congrFun Real.exp_eq_exp_ℝ ‖x‖] at hr
  refine (hs.norm_le_of_bounded hr fun k => ?_).trans_eq (by ring)
  rw [norm_smul, Real.norm_of_nonneg (by positivity), smul_eq_mul]
  have hfac : ((N + 1).factorial : ℝ) * k.factorial ≤ (k + (N + 1)).factorial := by
    have := Nat.le_of_dvd (Nat.factorial_pos _) (Nat.factorial_mul_factorial_dvd_factorial_add
      (N + 1) k)
    rw [add_comm k] ; exact_mod_cast this
  have hpos : (0 : ℝ) < (N + 1).factorial * k.factorial := by positivity
  calc ((k + (N + 1)).factorial : ℝ)⁻¹ * ‖x ^ (k + (N + 1))‖
      ≤ ((N + 1).factorial * k.factorial : ℝ)⁻¹ * (‖x‖ ^ (N + 1) * ‖x‖ ^ k) := by
        refine mul_le_mul (inv_anti₀ hpos hfac) ?_ (norm_nonneg _) (by positivity)
        rw [← pow_add, add_comm (N + 1)]
        exact norm_pow_le' x (by omega)
    _ = ‖x‖ ^ (N + 1) / (N + 1).factorial * ((k.factorial : ℝ)⁻¹ * ‖x‖ ^ k) := by
        rw [mul_inv]; ring

/-- For `‖x‖ ≤ 1`, `‖exp x - 1 - ∑_{j=1}^{N} x^j / j!‖ ≤ e ‖x‖ / (N + 1)!`. -/
theorem norm_exp_sub_one_sub_expSubOneTaylor_le_mul (N : ℕ) {x : 𝔸} (hx : ‖x‖ ≤ 1) :
    ‖exp x - 1 - expSubOneTaylor N x‖ ≤ Real.exp 1 / (N + 1).factorial * ‖x‖ := by
  refine (norm_exp_sub_one_sub_expSubOneTaylor_le N x).trans ?_
  have h1 : ‖x‖ ^ (N + 1) ≤ ‖x‖ := by
    rw [pow_succ]; exact mul_le_of_le_one_left (norm_nonneg x) (pow_le_one₀ (norm_nonneg x) hx)
  have h2 : Real.exp ‖x‖ ≤ Real.exp 1 := Real.exp_le_exp.2 hx
  rw [div_mul_eq_mul_div, mul_comm (Real.exp 1)]
  exact div_le_div_of_nonneg_right (mul_le_mul h1 h2 (Real.exp_pos _).le (norm_nonneg x))
    (Nat.cast_nonneg _)

/-- The exponential of an element of a closed complex subalgebra lies in it. -/
theorem exp_mem_of_isClosed {𝔹 : Type*} [NormedRing 𝔹] [NormedAlgebra ℂ 𝔹]
    [CompleteSpace 𝔹] {S : Subalgebra ℂ 𝔹} (hS : IsClosed (S : Set 𝔹)) {x : 𝔹} (hx : x ∈ S) :
    exp x ∈ S :=
  hS.mem_of_tendsto (exp_series_hasSum_exp' (𝕂 := ℂ) x).tendsto_sum_nat
    (Filter.Eventually.of_forall fun _ => Subalgebra.sum_mem _ fun i _ =>
      Subalgebra.smul_mem _ (Subalgebra.pow_mem _ hx i) _)

end NormedSpace

namespace Real

/-- `e^x - 1 ≤ 2 x` for `0 ≤ x ≤ 1`. -/
theorem exp_sub_one_le_two_mul {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) : Real.exp x - 1 ≤ 2 * x := by
  have h := Real.abs_exp_sub_one_le (x := x) (by rwa [abs_of_nonneg hx0])
  rw [abs_of_nonneg hx0] at h
  linarith [le_abs_self (Real.exp x - 1)]

end Real
