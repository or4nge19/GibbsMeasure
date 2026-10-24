/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.SpecificLimits.PowMulGeometric
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Data.Set.Card
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-!
# Filing with decaying bounded overlap

The kind-`(δ)` terms `f_b` of the interrupted change of variables ([CA] Lemma
`4.27:lem-interrupted-terms`) must be filed to labels `D ∋ b` with a cube-summed bound
`sup_Q ∑_{b, D ∋ Q} 𝔑(f_{b,D}) e^{r d(D)} ≤ C a`. An individual bound on each `f_b` does not
imply it: `N` pieces of norm `a` filed at labels through one cube give `N a` (research note RS11
`solution.md` §7.1). The replacement (RS11 Theorem 7.1, `tsum_indicator_filed_le`): if the
pieces `f_{b,n}` of a localisation decay like `a e^{-μ n}`, their labels have size
`d(D_{b,n}) ≤ c₀ + c₁ n`, and at most `K (n + 1)^d` labels of order `n` contain a given cube, then
for `r c₁ < μ`, at every cube,
`∑_{b, n : Q ∈ D_{b,n}} 𝔑(f_{b,n}) e^{r d(D_{b,n})} ≤ a K e^{r c₀} d! / (1 - q)^{d + 1}`,
`q = e^{-(μ - r c₁)}`. The localisation of the actual `f_b` with these properties (RS11 leaf
`file_interruptedDelta`) is not constructed here.
-/

@[expose] public section

open scoped ENNReal Nat

namespace LatticeGauge.LargeField

/-- **Decaying bounded-overlap filing** (research note RS11 `solution.md` Theorem 7.1): the
filed sum at every point `x` is at most `a K e^{r c₀} d! / (1 - q)^{d + 1}`,
`q = e^{-(μ - r c₁)}`, with `ν b n` the norm of the piece of order `n` of `b`, `D b n` its label
and `len b n` the size of the label. -/
theorem tsum_indicator_filed_le {B Q : Type*} (D : B → ℕ → Set Q) (len : B → ℕ → ℝ)
    (ν : B → ℕ → ℝ≥0∞) {a K μ r c₀ c₁ : ℝ} {d : ℕ} (ha : 0 ≤ a) (hK : 0 ≤ K) (hr : 0 ≤ r)
    (hμ : r * c₁ < μ) (hν : ∀ b n, ν b n ≤ ENNReal.ofReal (a * Real.exp (-μ * n)))
    (hlen : ∀ b n, len b n ≤ c₀ + c₁ * n)
    (hover : ∀ x n, {b | x ∈ D b n}.encard ≤ ENNReal.ofReal (K * ((n : ℝ) + 1) ^ d)) (x : Q) :
    ∑' b, ∑' n, (D b n).indicator (fun _ ↦ ν b n * ENNReal.ofReal (Real.exp (r * len b n))) x ≤
      ENNReal.ofReal
        (a * K * Real.exp (r * c₀) * d ! / (1 - Real.exp (-(μ - r * c₁))) ^ (d + 1)) := by
  set q := Real.exp (-(μ - r * c₁)) with hq_def
  have hq0 : 0 ≤ q := (Real.exp_pos _).le
  have hq1 : q < 1 := Real.exp_lt_one_iff.2 (by linarith)
  set c : ℕ → ℝ := fun n ↦ a * Real.exp (r * c₀) * q ^ n with hc_def
  have hpt (b : B) (n : ℕ) :
      ν b n * ENNReal.ofReal (Real.exp (r * len b n)) ≤ ENNReal.ofReal (c n) := by
    have hexp : Real.exp (r * len b n) ≤ Real.exp (r * (c₀ + c₁ * n)) :=
      Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (hlen b n) hr)
    calc ν b n * ENNReal.ofReal (Real.exp (r * len b n))
        ≤ ENNReal.ofReal (a * Real.exp (-μ * n)) *
            ENNReal.ofReal (Real.exp (r * (c₀ + c₁ * n))) :=
          mul_le_mul' (hν b n) (ENNReal.ofReal_le_ofReal hexp)
      _ = ENNReal.ofReal (c n) := by
          rw [← ENNReal.ofReal_mul (by positivity)]
          congr 1
          simp only [hc_def, hq_def, ← Real.exp_nat_mul]
          rw [mul_assoc, mul_assoc, ← Real.exp_add, ← Real.exp_add]
          congr 2
          ring
  rw [ENNReal.tsum_comm]
  calc ∑' n, ∑' b, (D b n).indicator
          (fun _ ↦ ν b n * ENNReal.ofReal (Real.exp (r * len b n))) x
      ≤ ∑' n, ∑' b, {b | x ∈ D b n}.indicator (fun _ ↦ ENNReal.ofReal (c n)) b := by
        refine ENNReal.tsum_le_tsum fun n ↦ ENNReal.tsum_le_tsum fun b ↦ ?_
        by_cases hb : x ∈ D b n
        · rw [Set.indicator_of_mem hb, Set.indicator_of_mem (show b ∈ {b | x ∈ D b n} from hb)]
          exact hpt b n
        · rw [Set.indicator_of_notMem hb]
          exact zero_le
    _ = ∑' n : ℕ, {b | x ∈ D b n}.encard * ENNReal.ofReal (c n) := by
        refine tsum_congr fun n ↦ ?_
        rw [← tsum_subtype, ENNReal.tsum_set_const]
    _ ≤ ∑' n : ℕ, ENNReal.ofReal (K * ((n : ℝ) + 1) ^ d) * ENNReal.ofReal (c n) :=
        ENNReal.tsum_le_tsum fun n ↦ mul_le_mul_left (hover x n) _
    _ = ∑' n : ℕ, ENNReal.ofReal (a * K * Real.exp (r * c₀) * (((n : ℝ) + 1) ^ d * q ^ n)) := by
        refine tsum_congr fun n ↦ ?_
        rw [← ENNReal.ofReal_mul (by positivity)]
        congr 1
        simp only [hc_def]
        ring
    _ = ENNReal.ofReal (∑' n : ℕ, a * K * Real.exp (r * c₀) * (((n : ℝ) + 1) ^ d * q ^ n)) :=
        (ENNReal.ofReal_tsum_of_nonneg (fun n ↦ by positivity)
          ((summable_add_one_pow_mul_geometric hq0 hq1 d).mul_left _)).symm
    _ ≤ ENNReal.ofReal (a * K * Real.exp (r * c₀) * d ! / (1 - q) ^ (d + 1)) := by
        refine ENNReal.ofReal_le_ofReal ?_
        rw [tsum_mul_left, mul_div_assoc]
        exact mul_le_mul_of_nonneg_left (tsum_add_one_pow_mul_geometric_le hq0 hq1 d)
          (by positivity)

end LatticeGauge.LargeField
