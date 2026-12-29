/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.CStarAlgebra.Matrix.SpecialUnitaryChart
public import GibbsMeasure.Mathlib.Analysis.CStarAlgebra.Matrix.SpecialUnitaryRelativeBarycenter

/-!
# Exponential coordinates at a nearby special unitary

The cutoff keeps the relative product off the branch cut and its argument's
trace strictly between `-2π` and `2π`.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

namespace Matrix.specialUnitaryGroup

/-- The principal argument of `V * U⁻¹` gives a traceless coordinate at `U`. -/
theorem exists_expTracelessPart_mul_eq_of_norm_sub_lt {n : Type*} [Fintype n] [DecidableEq n]
    (U V : specialUnitaryGroup n ℂ)
    (h : ‖(V : Matrix n n ℂ) - U‖ < 4 / max 2 (Fintype.card n : ℝ)) :
    ∃ x : tracelessSelfAdjoint n, ‖x‖ ≤ Real.pi / 2 * ‖(V : Matrix n n ℂ) - U‖ ∧
      expTracelessPart (tracelessToSelfAdjoint n x) * U = V := by
  let g := V * U⁻¹
  let y := Unitary.argSelfAdjoint (toUnitary g)
  let d := ‖(V : Matrix n n ℂ) - U‖
  have hd : ‖(toUnitary g : Matrix n n ℂ) - 1‖ = d :=
    CStarRing.norm_mul_star_sub_one_of_mem_unitary (mem_specialUnitaryGroup_iff.1 U.2).1
  rw [lt_div_iff₀ (by positivity), mul_max_of_nonneg _ _ (norm_nonneg _), max_lt_iff] at h
  have h₂ : d < 2 := by unfold d; linarith only [h.1]
  have he : selfAdjoint.expUnitary y = toUnitary g := expUnitary_argSelfAdjoint (hd.trans_lt h₂)
  have hy : ‖y‖ ≤ Real.pi / 2 * d := by
    rw [← hd]
    exact Unitary.norm_argSelfAdjoint_le_mul_norm_sub_one _
  have ht : (y : Matrix n n ℂ).trace = 0 := by
    apply trace_eq_zero_of_exp_mem_specialUnitaryGroup
    · rw [← selfAdjoint.expUnitary_coe y, he]
      exact g.2
    calc
      Fintype.card n * ‖y‖ ≤ Fintype.card n * (Real.pi / 2 * d) :=
        mul_le_mul_of_nonneg_left hy (Nat.cast_nonneg _)
      _ = Real.pi / 2 * (d * Fintype.card n) := by ring
      _ < Real.pi / 2 * 4 := mul_lt_mul_of_pos_left h.2 (by positivity)
      _ = 2 * Real.pi := by ring
  have hg : expTracelessPart y = g := by
    apply isEmbedding_toUnitary.injective
    rw [toUnitary_expTracelessPart_of_trace_eq_zero ht, he]
  refine ⟨⟨y, y.property, ht⟩, hy, ?_⟩
  change expTracelessPart y * U = V
  rw [hg]
  exact inv_mul_cancel_right _ _

end Matrix.specialUnitaryGroup
