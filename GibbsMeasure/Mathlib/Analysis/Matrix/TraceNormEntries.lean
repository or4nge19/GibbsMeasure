/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.Matrix.TraceNormChain
public import GibbsMeasure.Mathlib.Analysis.Matrix.FromBlocks
public import GibbsMeasure.Mathlib.Analysis.Matrix.BlockMajorant

/-!
# The trace norm is at most the sum of the entry moduli

For a complex square matrix, `‖A‖₁ ≤ ∑_{i, j} |A i j|`: each single-entry matrix `single i j c` has
rank at most one and `L²` operator norm at most `|c|`, hence trace norm at most `|c|`, and the
trace norm is subadditive. Grouping rows and columns into blocks of at most `c` rows gives the
trace-norm clause of [TP1] (interacting-matrix-norms) (QED3.tex 31a47c5 L17374–17378):
`‖O‖_{𝔖_1} ≤ c ∑_{y, y'} |O|(y, y')` with the block majorant `|O|(y, y')` (`c = 4` for coarse
spinors with four components).

* `Matrix.traceNorm_single_le`: `‖single i j c‖₁ ≤ |c|`.
* `Matrix.traceNorm_le_sum_sum_norm`: `‖A‖₁ ≤ ∑_{i, j} |A i j|`.
* `Matrix.traceNorm_le_mul_sum_sum_blockMajorant`: `‖A‖₁ ≤ c ∑_{y, y'} |A|(y, y')` when every
  block has at most `c` rows.

Searched (carrier and pin d13f23b7, declaration names): `traceNorm_le_sum` (0), a trace-norm
bound by block majorants (0); the carrier has `Matrix.traceNorm_le_card_mul_norm` and
`Matrix.traceNorm_le_rank_mul_norm` only. The operator clause of (interacting-matrix-norms) is
`Matrix.l2_opNorm_le_sqrt_mul_blockMajorantNorm` (`Renormalization/CoarseTwistDeriv`).

## References

* [TP1] *Terminal measure and pressure*, (interacting-matrix-norms).
-/

@[expose] public section

noncomputable section

open Finset
open scoped Matrix.Norms.L2Operator

namespace Matrix

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- **A single-entry matrix has trace norm at most the modulus of its entry**: it has rank at most
one and `L²` operator norm at most `|c|`. -/
theorem traceNorm_single_le (i j : n) (c : ℂ) : traceNorm (single i j c) ≤ ‖c‖ := by
  have hr : (single i j (1 : ℂ)).rank ≤ 1 := by
    rw [single_eq_single_vecMulVec_single]
    exact rank_vecMulVec_le _ _
  have h1 : traceNorm (single i j (1 : ℂ)) ≤ 1 := by
    calc traceNorm (single i j (1 : ℂ)) ≤ (single i j (1 : ℂ)).rank * ‖single i j (1 : ℂ)‖ :=
          traceNorm_le_rank_mul_norm _
      _ ≤ 1 * 1 := mul_le_mul (by exact_mod_cast hr)
          ((l2_opNorm_single_le i j (1 : ℂ)).trans (by simp)) (norm_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  have hc : single i j c = c • single i j (1 : ℂ) := by
    rw [smul_single, smul_eq_mul, mul_one]
  rw [hc, traceNorm_smul]
  simpa using mul_le_mul_of_nonneg_left h1 (norm_nonneg c)

/-- **The trace norm is at most the sum of the entry moduli**: `‖A‖₁ ≤ ∑_{i, j} |A i j|`
(`A = ∑_{i, j} single i j (A i j)`, subadditivity and `Matrix.traceNorm_single_le`). -/
theorem traceNorm_le_sum_sum_norm (A : Matrix n n ℂ) : traceNorm A ≤ ∑ i, ∑ j, ‖A i j‖ := by
  refine (le_of_eq (congrArg traceNorm (matrix_eq_sum_single A))).trans ?_
  refine (traceNorm_sum_le _ _).trans (sum_le_sum fun i _ ↦ ?_)
  exact (traceNorm_sum_le _ _).trans (sum_le_sum fun j _ ↦ traceNorm_single_le i j (A i j))

/-- **The trace-norm clause of [TP1] (interacting-matrix-norms)** (QED3.tex 31a47c5 L17374–17378):
if every block `{a | p a = y}` has at most `c` rows, `‖A‖₁ ≤ c ∑_{y, y'} |A|(y, y')`, with the block
majorant `|A|(y, y') = max_{p a = y} ∑_{p b = y'} |A a b|` (`Matrix.blockMajorant`). -/
theorem traceNorm_le_mul_sum_sum_blockMajorant {Y : Type*} [Fintype Y] [DecidableEq Y]
    (p : n → Y) {c : ℕ} (hc : ∀ y, #{a | p a = y} ≤ c) (A : Matrix n n ℂ) :
    traceNorm A ≤ c * ∑ y, ∑ y', blockMajorant p p A y y' := by
  refine (traceNorm_le_sum_sum_norm A).trans ?_
  have hrow (a : n) : ∑ b, ‖A a b‖ ≤ ∑ y', blockMajorant p p A (p a) y' := by
    rw [← sum_fiberwise_of_maps_to (fun b _ ↦ mem_univ (p b)) (fun b ↦ ‖A a b‖)]
    exact sum_le_sum fun y' _ ↦ sum_norm_le_blockMajorant p p A rfl y'
  calc ∑ a, ∑ b, ‖A a b‖ ≤ ∑ a, ∑ y', blockMajorant p p A (p a) y' :=
        sum_le_sum fun a _ ↦ hrow a
    _ = ∑ y, ∑ a ∈ univ.filter (fun a ↦ p a = y), ∑ y', blockMajorant p p A (p a) y' :=
        (sum_fiberwise_of_maps_to (fun a _ ↦ mem_univ (p a)) _).symm
    _ = ∑ y, (#{a | p a = y} : ℝ) * ∑ y', blockMajorant p p A y y' := by
        refine sum_congr rfl fun y _ ↦ ?_
        calc ∑ a ∈ univ.filter (fun a ↦ p a = y), ∑ y', blockMajorant p p A (p a) y'
            = ∑ a ∈ univ.filter (fun a ↦ p a = y), ∑ y', blockMajorant p p A y y' :=
              sum_congr rfl fun a ha ↦ by rw [(mem_filter.1 ha).2]
          _ = _ := by rw [sum_const, nsmul_eq_mul]
    _ ≤ ∑ y, (c : ℝ) * ∑ y', blockMajorant p p A y y' :=
        sum_le_sum fun y _ ↦ mul_le_mul_of_nonneg_right (by exact_mod_cast hc y)
          (sum_nonneg fun _ _ ↦ blockMajorant_nonneg _ _ _ _ _)
    _ = c * ∑ y, ∑ y', blockMajorant p p A y y' := by rw [mul_sum]

end Matrix
