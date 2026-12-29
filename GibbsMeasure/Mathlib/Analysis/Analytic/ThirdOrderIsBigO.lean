/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Analytic

/-!
# The second-order Taylor remainder of an analytic map is cubic

`AnalyticAt.isBigO_sub_taylor_two`: `f (x + y) - f x - f′(x) y - ½ f″(x) y y = O(‖y‖³)`.
-/

@[expose] public section

open Filter Topology Asymptotics

variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜] [CharZero 𝕜] [NormedAddCommGroup E]
  [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F] [CompleteSpace F] {f : E → F}
  {x : E}

/-- The second-order Taylor remainder at a point of analyticity is `O(‖y‖³)`. -/
theorem AnalyticAt.isBigO_sub_taylor_two (hf : AnalyticAt 𝕜 f x) :
    (fun y ↦ f (x + y) - f x - fderiv 𝕜 f x y - (2 : 𝕜)⁻¹ • fderiv 𝕜 (fderiv 𝕜 f) x y y)
      =O[𝓝 0] fun y ↦ ‖y‖ ^ 3 := by
  obtain ⟨p, hp⟩ := hf
  obtain ⟨r, hr⟩ := id hp
  refine (hp.isBigO_sub_partialSum_pow 3).congr_left fun y ↦ ?_
  have h1 : p 1 (fun _ ↦ y) = fderiv 𝕜 f x y := by
    have h := hr.factorial_smul y 1
    rw [Nat.factorial_one, one_smul, iteratedFDeriv_one_apply] at h
    exact h
  have h2 : (2 : 𝕜) • p 2 (fun _ ↦ y) = fderiv 𝕜 (fderiv 𝕜 f) x y y := by
    have h := hr.factorial_smul y 2
    rw [Nat.factorial_two, iteratedFDeriv_two_apply] at h
    rw [two_smul, ← two_nsmul]
    exact h
  have h2' : p 2 (fun _ ↦ y) = (2 : 𝕜)⁻¹ • fderiv 𝕜 (fderiv 𝕜 f) x y y := by
    rw [← h2, smul_smul, inv_mul_cancel₀ (two_ne_zero : (2 : 𝕜) ≠ 0), one_smul]
  simp only [FormalMultilinearSeries.partialSum, Finset.sum_range_succ, Finset.sum_range_zero,
    zero_add]
  rw [hr.coeff_zero, h1, h2']
  abel

/-- info:
'AnalyticAt.isBigO_sub_taylor_two' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AnalyticAt.isBigO_sub_taylor_two
