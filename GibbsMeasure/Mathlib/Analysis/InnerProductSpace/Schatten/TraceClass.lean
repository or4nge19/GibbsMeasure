/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.InnerProductSpace.SchattenClass
public import GibbsMeasure.Mathlib.Analysis.InnerProductSpace.Trace
public import GibbsMeasure.Mathlib.Analysis.InnerProductSpace.Polar

/-!
# Trace-class operators on complex Hilbert spaces

For bounded operators on complex Hilbert spaces, with the absolute value `|T| = T.abs = √(T† T)`
(`ContinuousLinearMap.abs`, `Analysis/InnerProductSpace/Abs.lean`) and the polar decomposition
`T = U |T|` (`ContinuousLinearMap.polar`, `Analysis/InnerProductSpace/Polar.lean`):

* `sₙ(|T|) = sₙ(T)` (`approximationNumber_abs`), so `‖ |T| ‖_p = ‖T‖_p`;
* **the trace norm is the trace of the absolute value**: for `K ≥ 0` and every Hilbert basis,
  `∑ᵢ ⟪eᵢ, K eᵢ⟫ = ‖K‖₁` (`tsum_enorm_inner_apply_eq_eSchattenNorm_one`), hence
  `‖T‖₁ = Tr |T|` (`eSchattenNorm_one_eq_tsum_abs`): with `R = √K`, `⟪eᵢ, K eᵢ⟫ = ‖R eᵢ‖²`,
  the Hilbert–Schmidt sum of `R` is `∑ⱼ sⱼ(R)²`, and `sⱼ(R)² = sⱼ(R† R) = sⱼ(K)`;
* **`S₁ = S₂ · S₂`** (`exists_isSchatten_two_comp_eq`): `T = (U √|T|) √|T|`;
* on trace-class operators the trace `ContinuousLinearMap.trace` of
  `Analysis/InnerProductSpace/Trace.lean` is the diagonal sum in any Hilbert basis
  (`trace_eq_traceOfBasis_of_isSchatten_one`), and `|tr T| ≤ ‖T‖₁`
  (`enorm_trace_le_eSchattenNorm_one`).

Basis independence and cyclicity `tr (C T) = tr (T C)` for `T ∈ S₁` and `C` bounded hold over
any `RCLike` field (`ContinuousLinearMap.tsum_inner_apply_eq_of_isSchatten_one`,
`ContinuousLinearMap.tsum_inner_comp_apply_comm_of_isSchatten_one` in
`Analysis/InnerProductSpace/SchattenClass.lean`).
-/

@[expose] public section

open Filter Topology ENNReal
open scoped InnerProduct InnerProductSpace

namespace ContinuousLinearMap

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

/-- `sₙ(|T|) = sₙ(T)`. -/
theorem approximationNumber_abs (T : E →L[ℂ] F) (n : ℕ) :
    T.abs.approximationNumber n = T.approximationNumber n := by
  have hU : ‖T.polar‖ ≤ 1 := norm_polar_le_one T
  refine le_antisymm ?_ ?_
  · rw [← polar_adjoint_comp_self_eq_abs]
    refine (approximationNumber_comp_le_norm_mul _ _ n).trans ?_
    rw [LinearIsometryEquiv.norm_map]
    exact mul_le_of_le_one_left (approximationNumber_nonneg _ n) hU
  · conv_lhs => rw [← polar_comp_abs T]
    refine (approximationNumber_comp_le_norm_mul _ _ n).trans ?_
    exact mul_le_of_le_one_left (approximationNumber_nonneg _ n) hU

theorem eSchattenNorm_abs (T : E →L[ℂ] F) (p : ℝ) :
    T.abs.eSchattenNorm p = T.eSchattenNorm p := by
  simp only [eSchattenNorm, approximationNumber_abs]

/-- `‖√K x‖² = ⟪x, K x⟫` for `K ≥ 0`. -/
theorem enorm_sqrt_apply_sq {K : E →L[ℂ] E} (hK : 0 ≤ K) (x : E) :
    ‖CFC.sqrt K x‖ₑ ^ 2 = ‖⟪x, K x⟫_ℂ‖ₑ := by
  set R := CFC.sqrt K
  have hRadj : R† = R := (CFC.sqrt_nonneg K).isSelfAdjoint.adjoint_eq
  have hRR : R† ∘L R = K := by
    rw [hRadj, ← mul_def]
    exact CFC.sqrt_mul_sqrt_self K hK
  rw [← hRR, comp_apply, ← adjoint_inner_left, adjoint_adjoint, inner_self_eq_norm_sq_to_K,
    ← ofReal_norm, ← ofReal_norm]
  norm_cast
  rw [abs_of_nonneg (sq_nonneg _), ENNReal.ofReal_pow (norm_nonneg _)]

/-- **The trace norm of a positive operator is its trace**, in every Hilbert basis. -/
theorem tsum_enorm_inner_apply_eq_eSchattenNorm_one {ι : Type*} (b : HilbertBasis ι ℂ E)
    {K : E →L[ℂ] E} (hK : 0 ≤ K) : ∑' i, ‖⟪b i, K (b i)⟫_ℂ‖ₑ = K.eSchattenNorm 1 := by
  set R := CFC.sqrt K
  have hRadj : R† = R := (CFC.sqrt_nonneg K).isSelfAdjoint.adjoint_eq
  have hRR : R† ∘L R = K := by
    rw [hRadj, ← mul_def]
    exact CFC.sqrt_mul_sqrt_self K hK
  have hterm : ∀ i, ‖⟪b i, K (b i)⟫_ℂ‖ₑ = ‖R (b i)‖ₑ ^ 2 := fun i ↦ by
    rw [← hRR, comp_apply, ← adjoint_inner_left, adjoint_adjoint, inner_self_eq_norm_sq_to_K,
      ← ofReal_norm, ← ofReal_norm]
    norm_cast
    rw [abs_of_nonneg (sq_nonneg _), ENNReal.ofReal_pow (norm_nonneg _)]
  simp only [hterm]
  have hHS := tsum_enorm_apply_sq_eq_eSchattenNorm_two_sq b R
  by_cases hfin : ∑' i, ‖R (b i)‖ₑ ^ 2 = ∞
  · rw [hfin]
    refine (top_le_iff.1 ?_).symm
    have h := tsum_enorm_inner_apply_le_eSchattenNorm_one b K
    simp only [hterm, hfin] at h
    exact h
  have hR := tendsto_approximationNumber_of_tsum_enorm_apply_sq_ne_top b hfin
  rw [hHS, eSchattenNorm_rpow two_pos, ← hRR]
  have h1 : (R† ∘L R).eSchattenNorm 1 = ∑' n, ENNReal.ofReal ((R† ∘L R).approximationNumber n) := by
    simp [eSchattenNorm]
  rw [h1]
  refine tsum_congr fun n ↦ ?_
  rw [approximationNumber_adjoint_comp_self hR, ENNReal.ofReal_rpow_of_nonneg
    (approximationNumber_nonneg _ n) zero_le_two, Real.rpow_two]

/-- **`‖T‖₁ = Tr |T|`**, in every Hilbert basis. -/
theorem eSchattenNorm_one_eq_tsum_abs {ι : Type*} (b : HilbertBasis ι ℂ E) (T : E →L[ℂ] F) :
    T.eSchattenNorm 1 = ∑' i, ‖⟪b i, T.abs (b i)⟫_ℂ‖ₑ := by
  rw [tsum_enorm_inner_apply_eq_eSchattenNorm_one b T.isPositive_abs.nonneg, eSchattenNorm_abs]

/-! ### Trace-class operators -/

/-- **`S₁ = S₂ · S₂`**: a trace-class `T` is `(U √|T|) √|T|`, a product of two Hilbert–Schmidt
operators. -/
theorem exists_isSchatten_two_comp_eq {T : E →L[ℂ] F} (hT : T.IsSchatten 1) :
    ∃ (X : E →L[ℂ] F) (Y : E →L[ℂ] E), X.IsSchatten 2 ∧ Y.IsSchatten 2 ∧ T = X ∘L Y := by
  obtain ⟨w, b, -⟩ := exists_hilbertBasis ℂ E
  set Y := CFC.sqrt T.abs
  have hY : Y.IsSchatten 2 := by
    rw [isSchatten_two_iff b]
    have h : ∑' i, ‖Y (b i)‖ₑ ^ 2 = T.eSchattenNorm 1 := by
      simp only [Y, enorm_sqrt_apply_sq T.isPositive_abs.nonneg]
      rw [← eSchattenNorm_one_eq_tsum_abs]
    rw [h]
    exact hT
  refine ⟨T.polar ∘L Y, Y, hY.comp_left two_pos _, hY, ?_⟩
  rw [comp_assoc, ← mul_def, CFC.sqrt_mul_sqrt_self T.abs T.isPositive_abs.nonneg,
    polar_comp_abs]

/-- On trace-class operators the trace `ContinuousLinearMap.trace` is the diagonal sum in any
Hilbert basis. -/
theorem trace_eq_traceOfBasis_of_isSchatten_one {T : E →L[ℂ] E} (hT : T.IsSchatten 1)
    {ι : Type*} (b : HilbertBasis ι ℂ E) : T.trace = T.traceOfBasis b := by
  unfold trace traceOfBasis
  exact tsum_inner_apply_eq_of_isSchatten_one hT _ b

/-- **`|tr T| ≤ ‖T‖₁`** for the trace `ContinuousLinearMap.trace`. -/
theorem enorm_trace_le_eSchattenNorm_one (T : E →L[ℂ] E) : ‖T.trace‖ₑ ≤ T.eSchattenNorm 1 := by
  unfold trace traceOfBasis
  exact enorm_tsum_le_tsum_enorm.trans (tsum_enorm_inner_apply_le_eSchattenNorm_one _ T)

end ContinuousLinearMap
