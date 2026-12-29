/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Analysis.Normed.Module.HahnBanach
public import Mathlib.Analysis.Normed.Operator.Bilinear

/-!
# Operators of small norm that do not annihilate a vector, by Hahn–Banach

Intended home: `Mathlib/Analysis/Normed/Module/HahnBanach.lean`.
-/

@[expose] public section

namespace ContinuousLinearMap

/-- Between nontrivial normed spaces, for every `B, c > 0` there are an operator `G` with
`‖G‖ ≤ B` and a vector `x` with `‖x‖ = c` and `G x ≠ 0`. -/
theorem exists_norm_le_apply_ne_zero {𝕜 E F : Type*} [RCLike 𝕜] [NormedAddCommGroup E]
    [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F] [Nontrivial E] [Nontrivial F]
    {B c : ℝ} (hB : 0 < B) (hc : 0 < c) :
    ∃ (G : E →L[𝕜] F) (x : E), ‖G‖ ≤ B ∧ ‖x‖ = c ∧ G x ≠ 0 := by
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  obtain ⟨w, hw⟩ := exists_ne (0 : F)
  have hv0 : 0 < ‖v‖ := norm_pos_iff.2 hv
  have hw0 : 0 < ‖w‖ := norm_pos_iff.2 hw
  obtain ⟨x, hx⟩ : ∃ x : E, x = ((c / ‖v‖ : ℝ) : 𝕜) • v := ⟨_, rfl⟩
  have hxn : ‖x‖ = c := by
    rw [hx, norm_smul, RCLike.norm_ofReal, abs_of_pos (div_pos hc hv0), div_mul_cancel₀ c hv0.ne']
  obtain ⟨g, hg1, hgx⟩ := exists_dual_vector' 𝕜 x
  refine ⟨((B / ‖w‖ : ℝ) : 𝕜) • g.smulRight w, x, ?_, hxn, ?_⟩
  · rw [norm_smul, RCLike.norm_ofReal, abs_of_pos (div_pos hB hw0), norm_smulRight_apply, hg1,
      one_mul, div_mul_cancel₀ B hw0.ne']
  · rw [smul_apply, smulRight_apply, hgx, hxn]
    refine smul_ne_zero ?_ (smul_ne_zero ?_ hw)
    · exact_mod_cast (div_pos hB hw0).ne'
    · exact_mod_cast hc.ne'

end ContinuousLinearMap

/-- info: 'ContinuousLinearMap.exists_norm_le_apply_ne_zero'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ContinuousLinearMap.exists_norm_le_apply_ne_zero
