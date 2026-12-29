/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.Normed.Module.Seminorm.Basic

/-!
# Seminorms on finite-dimensional normed spaces

Every seminorm is bounded by a constant times the ambient norm, and is therefore continuous.
The bound follows by expanding in a finite basis; no continuity of the seminorm is assumed.
-/

@[expose] public section

namespace Seminorm

variable {𝕜 E : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [FiniteDimensional 𝕜 E]

/-- Every seminorm on a finite-dimensional normed space is bounded by the ambient norm. -/
theorem exists_le_mul_norm_of_finiteDimensional (p : Seminorm 𝕜 E) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x, p x ≤ C * ‖x‖ := by
  classical
  let b := Module.finBasis 𝕜 E
  let e := b.equivFunL.toContinuousLinearMap
  refine ⟨‖e‖ * ∑ i, p (b i), mul_nonneg (norm_nonneg _) (Finset.sum_nonneg
    fun i _ ↦ apply_nonneg p (b i)), fun x ↦ ?_⟩
  calc p x = p (∑ i, b.equivFun x i • b i) := congrArg p (b.sum_equivFun x).symm
    _ ≤ ∑ i, p (b.equivFun x i • b i) := by
      have hs (s : Finset (Fin (Module.finrank 𝕜 E))) :
          p (∑ i ∈ s, b.equivFun x i • b i) ≤ ∑ i ∈ s, p (b.equivFun x i • b i) := by
        induction s using Finset.induction_on with
        | empty => simp
        | @insert i s hi ih =>
          rw [Finset.sum_insert hi, Finset.sum_insert hi]
          exact (map_add_le_add p _ _).trans (add_le_add le_rfl ih)
      exact hs Finset.univ
    _ = ∑ i, ‖e x i‖ * p (b i) := by simp only [map_smul_eq_mul]; rfl
    _ ≤ ∑ i, (‖e‖ * ‖x‖) * p (b i) := Finset.sum_le_sum fun i _ ↦
      mul_le_mul_of_nonneg_right ((norm_le_pi_norm (e x) i).trans (e.le_opNorm x))
        (apply_nonneg p (b i))
    _ = (‖e‖ * ∑ i, p (b i)) * ‖x‖ := by rw [← Finset.mul_sum]; ring

/-- Continuity of a seminorm on a finite-dimensional normed space needs no extra hypothesis. -/
theorem continuous_of_finiteDimensional (p : Seminorm 𝕜 E) : Continuous p := by
  obtain ⟨C, -, hC⟩ := p.exists_le_mul_norm_of_finiteDimensional
  exact (LipschitzWith.of_le_add_mul' C fun x y ↦
    (le_map_add_map_sub p x y).trans (add_le_add_right
      (by rw [dist_eq_norm]; exact hC (x - y)) _)).continuous

end Seminorm
