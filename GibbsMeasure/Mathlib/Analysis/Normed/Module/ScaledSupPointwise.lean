/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.Normed.Module.ScaledSup

/-!
# Operator bounds of scaled supremum norms from pointwise bounds

Pointwise weighted bounds give `‖M a‖_T ≤ C ‖a‖_S` (`ScaledSup.norm_ofFun_apply_le_mul`).
-/

@[expose] public section

namespace ScaledSup

variable {𝕜 ι κ ι' κ' V V' : Type*} [RCLike 𝕜] [NormedAddCommGroup V] [NormedSpace 𝕜 V]
  [NormedAddCommGroup V'] [NormedSpace 𝕜 V'] [Fintype ι] [Fintype κ] [Fintype ι'] [Fintype κ']
  {S : ScaledSupData 𝕜 ι κ V} {T : ScaledSupData 𝕜 ι' κ' V'}

/-- If the weighted data of `M a` are at most `C s` whenever those of `a` are at most `s`, then
`‖M a‖_T ≤ C ‖a‖_S`. -/
theorem norm_ofFun_apply_le_mul {M : (ι → V) → (ι' → V')} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ (a : ι → V) (s : ℝ), 0 ≤ s → (∀ i, S.weight i * ‖a i‖ ≤ s) →
      (∀ k, S.derWeight k * ‖S.der a k‖ ≤ s) →
      (∀ i', T.weight i' * ‖M a i'‖ ≤ C * s) ∧ ∀ k', T.derWeight k' * ‖T.der (M a) k'‖ ≤ C * s)
    (a : ScaledSup S) : ‖ofFun T (M (toFun a))‖ ≤ C * ‖a‖ :=
  (norm_le_iff (mul_nonneg hC (norm_nonneg a))).2
    (h (toFun a) ‖a‖ (norm_nonneg a) (weight_mul_norm_le a) (derWeight_mul_norm_le a))

/-- Conversely, `‖M a‖_T ≤ C ‖a‖_S` bounds the weighted data of `M a` by `C s` whenever those of
`a` are at most `s`. -/
theorem pointwise_le_of_norm_ofFun_apply_le {M : (ι → V) → (ι' → V')} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ a : ScaledSup S, ‖ofFun T (M (toFun a))‖ ≤ C * ‖a‖) (a : ι → V) (s : ℝ) (hs : 0 ≤ s)
    (ha : ∀ i, S.weight i * ‖a i‖ ≤ s) (hd : ∀ k, S.derWeight k * ‖S.der a k‖ ≤ s) :
    (∀ i', T.weight i' * ‖M a i'‖ ≤ C * s) ∧ ∀ k', T.derWeight k' * ‖T.der (M a) k'‖ ≤ C * s :=
  (norm_le_iff (mul_nonneg hC hs)).1 ((h (ofFun S a)).trans
    (mul_le_mul_of_nonneg_left ((norm_le_iff hs).2 ⟨ha, hd⟩) hC))

end ScaledSup

/-- info:
'ScaledSup.norm_ofFun_apply_le_mul' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ScaledSup.norm_ofFun_apply_le_mul

/-- info:
'ScaledSup.pointwise_le_of_norm_ofFun_apply_le' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ScaledSup.pointwise_le_of_norm_ofFun_apply_le
