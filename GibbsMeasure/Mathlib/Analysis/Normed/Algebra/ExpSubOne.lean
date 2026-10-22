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

/-- The exponential of an element of a closed complex subalgebra lies in it. -/
theorem exp_mem_of_isClosed {𝔹 : Type*} [NormedRing 𝔹] [NormedAlgebra ℂ 𝔹]
    [CompleteSpace 𝔹] {S : Subalgebra ℂ 𝔹} (hS : IsClosed (S : Set 𝔹)) {x : 𝔹} (hx : x ∈ S) :
    exp x ∈ S :=
  hS.mem_of_tendsto (exp_series_hasSum_exp' (𝕂 := ℂ) x).tendsto_sum_nat
    (Filter.Eventually.of_forall fun _ => Subalgebra.sum_mem _ fun i _ =>
      Subalgebra.smul_mem _ (Subalgebra.pow_mem _ hx i) _)

end NormedSpace
