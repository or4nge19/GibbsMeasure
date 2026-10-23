/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Uniform half-line bounds for polynomial-exponential tails

A finite sum of terms `Aᵢ v ^ dᵢ exp (-λᵢ v)`, with positive decay rates `λᵢ`, is
uniformly small on a sufficiently large half-line. The threshold is shared by the finite family;
this is the form needed when finitely many scale conditions must hold for every later scale.

## Main result

* `Real.exists_forall_ge_sum_mul_rpow_mul_exp_neg_le`: every finite nonnegative family of
  polynomial-exponential tails is below any prescribed positive budget on one half-line.
-/

@[expose] public section

open Filter
open scoped Topology

namespace Real

/-- A finite sum of polynomial-exponential tails is uniformly below every positive
budget on a sufficiently large positive half-line. -/
theorem exists_forall_ge_sum_mul_rpow_mul_exp_neg_le {ι : Type*} [Fintype ι]
    (A d rate : ι → ℝ) (hrate : ∀ i, 0 < rate i)
    {b : ℝ} (hb : 0 < b) :
    ∃ V > 0, ∀ v ≥ V,
      ∑ i, A i * v ^ d i * exp (-rate i * v) ≤ b := by
  have hterm : ∀ i, Tendsto (fun v : ℝ ↦ A i * (v ^ d i * exp (-rate i * v))) atTop
      (𝓝 0) :=
    fun i ↦ by
      simpa using tendsto_const_nhds.mul
        (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (d i) (rate i) (hrate i))
  have hsum : Tendsto (fun v : ℝ ↦ ∑ i, A i * v ^ d i * exp (-rate i * v)) atTop
      (𝓝 0) := by
    simpa only [mul_assoc, Finset.sum_const_zero] using
      tendsto_finsetSum Finset.univ (fun i _ ↦ hterm i)
  have hevent : ∀ᶠ v : ℝ in atTop, ∑ i, A i * v ^ d i * exp (-rate i * v) ≤ b :=
    hsum.eventually (Iic_mem_nhds hb)
  obtain ⟨V₀, hV₀⟩ := eventually_atTop.1 hevent
  refine ⟨max V₀ 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), fun v hv ↦ ?_⟩
  exact hV₀ v ((le_max_left _ _).trans hv)

/-- Every member of a finite family of polynomial-exponential tails is uniformly below its own
positive budget on one common positive half-line. -/
theorem exists_forall_ge_mul_rpow_mul_exp_neg_le {ι : Type*} [Finite ι]
    (A d rate budget : ι → ℝ) (hrate : ∀ i, 0 < rate i)
    (hbudget : ∀ i, 0 < budget i) :
    ∃ V > 0, ∀ v ≥ V, ∀ i,
      A i * v ^ d i * exp (-rate i * v) ≤ budget i := by
  classical
  let _ := Fintype.ofFinite ι
  have hi : ∀ i, ∃ V > 0, ∀ v ≥ V,
      A i * v ^ d i * exp (-rate i * v) ≤ budget i := fun i ↦ by
    simpa using exists_forall_ge_sum_mul_rpow_mul_exp_neg_le
      (fun _ : Unit ↦ A i) (fun _ ↦ d i) (fun _ ↦ rate i)
      (fun _ ↦ hrate i) (hbudget i)
  choose V hV htail using hi
  refine ⟨max 1 (∑ i, V i), lt_of_lt_of_le zero_lt_one (le_max_left _ _), fun v hv i ↦ ?_⟩
  apply htail i v
  have hVi : V i ≤ ∑ j, V j :=
    Finset.single_le_sum (fun j _ ↦ (hV j).le) (Finset.mem_univ i)
  exact hVi.trans ((le_max_right _ _).trans hv)

end Real
