/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.Normed.Module.ScaledSup

/-!
# Comparison of scaled supremum norms: `ScaledSup.norm_ofFun_le_mul_of_weight_le`.
-/

@[expose] public section

namespace ScaledSup

variable {𝕜 ι κ V : Type*} [RCLike 𝕜] [NormedAddCommGroup V] [NormedSpace 𝕜 V] [Fintype ι]
  [Fintype κ]

/-- Same derivative, weights of `T` at most `c` times those of `S`: `‖a‖_T ≤ c ‖a‖_S`. -/
theorem norm_ofFun_le_mul_of_weight_le {S T : ScaledSupData 𝕜 ι κ V} (hder : T.der = S.der)
    {c : ℝ} (hc : 0 ≤ c) (hw : ∀ i, T.weight i ≤ c * S.weight i)
    (hw' : ∀ k, T.derWeight k ≤ c * S.derWeight k) (a : ι → V) :
    ‖ofFun T a‖ ≤ c * ‖ofFun S a‖ := by
  rw [norm_le_iff (mul_nonneg hc (norm_nonneg _))]
  refine ⟨fun i ↦ ?_, fun k ↦ ?_⟩
  · calc T.weight i * ‖toFun (ofFun T a) i‖ ≤ c * S.weight i * ‖toFun (ofFun S a) i‖ :=
          mul_le_mul_of_nonneg_right (hw i) (norm_nonneg _)
      _ = c * (S.weight i * ‖toFun (ofFun S a) i‖) := mul_assoc _ _ _
      _ ≤ c * ‖ofFun S a‖ := mul_le_mul_of_nonneg_left (weight_mul_norm_le _ i) hc
  · rw [hder]
    calc T.derWeight k * ‖S.der (toFun (ofFun T a)) k‖ ≤
          c * S.derWeight k * ‖S.der (toFun (ofFun S a)) k‖ :=
          mul_le_mul_of_nonneg_right (hw' k) (norm_nonneg _)
      _ = c * (S.derWeight k * ‖S.der (toFun (ofFun S a)) k‖) := mul_assoc _ _ _
      _ ≤ c * ‖ofFun S a‖ := mul_le_mul_of_nonneg_left (derWeight_mul_norm_le _ k) hc

/-- info:
'ScaledSup.norm_ofFun_le_mul_of_weight_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms norm_ofFun_le_mul_of_weight_le

end ScaledSup
