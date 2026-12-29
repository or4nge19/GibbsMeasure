/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.Analytic.Implicit
public import GibbsMeasure.Mathlib.Analysis.Normed.Algebra.ExpBarycenter

/-!
# The two-background mean-log equation near the identity

For each fixed nonempty finite family, the equation
`av log(exp(X_j) exp(z) exp(-Y_j)) = 0` has a unique small solution, analytic in both
families. The unknown occurs between the two background factors. The proof uses the
identity derivative in the unknown at zero. No radius uniform in the family, real-form
preservation, or assembly over a lattice forest is asserted here.
-/

@[expose] public section

open Filter Topology

namespace NormedSpace

variable {𝕂 A κ : Type*} [RCLike 𝕂] [NormedRing A] [NormedAlgebra 𝕂 A]
  [CompleteSpace A]
  [Fintype κ]

/-- Every finite weighted two-background mean-log equation with weights summing to
one has a local analytic solution and a locally unique small root in a real or
complex Banach algebra.
The weights need no positivity assumption for this local implicit-function theorem. -/
theorem exists_analyticAt_sum_smul_localLog_exp_mul_exp_neg_eq_zero
    (w : κ → 𝕂) (hw : ∑ j, w j = 1) :
    ∃ ψ : ((κ → A) × (κ → A)) → A, ψ 0 = 0 ∧ AnalyticAt 𝕂 ψ 0 ∧
      (∀ᶠ p : (κ → A) × (κ → A) in 𝓝 0,
        ∑ j, w j • localLog 𝕂 A (exp (p.1 j) * exp (ψ p) * exp (-p.2 j)) = 0) ∧
      ∀ᶠ q : ((κ → A) × (κ → A)) × A in 𝓝 (0, 0),
        (∑ j, w j • localLog 𝕂 A (exp (q.1.1 j) * exp q.2 * exp (-q.1.2 j)) = 0) ↔
            ψ q.1 = q.2 := by
  classical
  let P := (κ → A) × (κ → A)
  let f : P × A → A := fun q ↦
    ∑ j, w j • localLog 𝕂 A (exp (q.1.1 j) * exp q.2 * exp (-q.1.2 j))
  have h₁ (j : κ) : AnalyticAt 𝕂 (fun q : P × A ↦ q.1.1 j) (0, 0) :=
    ((ContinuousLinearMap.proj j : (κ → A) →L[𝕂] A).comp
      ((ContinuousLinearMap.fst 𝕂 (κ → A) (κ → A)).comp
        (ContinuousLinearMap.fst 𝕂 P A))).analyticAt _
  have h₂ (j : κ) : AnalyticAt 𝕂 (fun q : P × A ↦ q.1.2 j) (0, 0) :=
    ((ContinuousLinearMap.proj j : (κ → A) →L[𝕂] A).comp
      ((ContinuousLinearMap.snd 𝕂 (κ → A) (κ → A)).comp
        (ContinuousLinearMap.fst 𝕂 P A))).analyticAt _
  have ht (j : κ) : AnalyticAt 𝕂
      (fun q : P × A ↦ localLog 𝕂 A (exp (q.1.1 j) * exp q.2 * exp (-q.1.2 j)))
      (0, 0) := by
    apply (localLog_spec 𝕂 A).1.comp_of_eq
      ((((exp_analytic (𝕂 := 𝕂) _).comp (h₁ j)).mul
        ((exp_analytic (𝕂 := 𝕂) _).comp analyticAt_snd)).mul
        ((exp_analytic (𝕂 := 𝕂) _).comp (h₂ j).neg))
    simp
  have hf : AnalyticAt 𝕂 f (0, 0) :=
    Finset.analyticAt_fun_sum Finset.univ fun j _ ↦ (ht j).const_smul (c := w j)
  have hsection : (fun z : A ↦ f (0, z)) =ᶠ[𝓝 0] id := by
    filter_upwards [(localLog_spec 𝕂 A).2.2.2.1] with z hz
    change (∑ j, w j • localLog 𝕂 A (exp (0 : A) * exp z * exp (-(0 : A)))) = z
    simp only [exp_zero, neg_zero, one_mul, mul_one, hz]
    rw [← Finset.sum_smul, hw, one_smul]
  have hd : HasFDerivAt (fun z : A ↦ f (0, z)) (ContinuousLinearMap.id 𝕂 A) 0 :=
    (hasFDerivAt_id (𝕜 := 𝕂) (0 : A)).congr_of_eventuallyEq hsection
  have hp := hf.differentiableAt.hasFDerivAt.comp (0 : A)
    (hasFDerivAt_prodMk_right (𝕜 := 𝕂) (0 : P) (0 : A))
  have he : fderiv 𝕂 f (0, 0) ∘L ContinuousLinearMap.inr 𝕂 P A =
      ContinuousLinearMap.id 𝕂 A := hp.unique hd
  have hi : (fderiv 𝕂 f (0, 0) ∘L ContinuousLinearMap.inr 𝕂 P A).IsInvertible := by
    rw [he]
    exact ⟨ContinuousLinearEquiv.refl 𝕂 A, rfl⟩
  obtain ⟨ψ, hψ, ha, _, hr, hu⟩ := hf.exists_implicitFunction hi
  have h0 : f (0, 0) = 0 := by simp [f, (localLog_spec 𝕂 A).2.1]
  refine ⟨ψ, hψ, ha, ?_, ?_⟩
  · filter_upwards [hr] with p hp
    change f (p, ψ p) = 0
    exact hp.trans h0
  · filter_upwards [hu] with q hq
    change f q = 0 ↔ ψ q.1 = q.2
    change f q = f (0, 0) ↔ ψ q.1 = q.2 at hq
    erw [h0] at hq
    exact hq

/-- The actual two-background mean-log equation has a local analytic solution and a
locally unique small root for each fixed nonempty finite family in a real or complex
Banach algebra. -/
theorem exists_analyticAt_sum_localLog_exp_mul_exp_neg_eq_zero [Nonempty κ] :
    ∃ ψ : ((κ → A) × (κ → A)) → A, ψ 0 = 0 ∧ AnalyticAt 𝕂 ψ 0 ∧
      (∀ᶠ p : (κ → A) × (κ → A) in 𝓝 0,
        (Fintype.card κ : 𝕂)⁻¹ •
          ∑ j, localLog 𝕂 A (exp (p.1 j) * exp (ψ p) * exp (-p.2 j)) = 0) ∧
      ∀ᶠ q : ((κ → A) × (κ → A)) × A in 𝓝 (0, 0),
        ((Fintype.card κ : 𝕂)⁻¹ •
          ∑ j, localLog 𝕂 A (exp (q.1.1 j) * exp q.2 * exp (-q.1.2 j)) = 0) ↔
            ψ q.1 = q.2 := by
  have hc : (Fintype.card κ : 𝕂) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hw : ∑ _ : κ, (Fintype.card κ : 𝕂)⁻¹ = 1 := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_inv_cancel₀ hc]
  simpa only [Finset.smul_sum] using
    exists_analyticAt_sum_smul_localLog_exp_mul_exp_neg_eq_zero
      (A := A) (fun _ : κ ↦ (Fintype.card κ : 𝕂)⁻¹) hw

/-- The nonempty-family assumption is necessary for local uniqueness: an empty
mean-log equation has nonzero roots in every neighbourhood of zero, already in `ℂ`. -/
theorem exists_ne_zero_sum_localLog_exp_mul_exp_neg_eq_zero_empty {r : ℝ} (hr : 0 < r) :
    ∃ z : ℂ, z ≠ 0 ∧ ‖z‖ < r ∧
      (Fintype.card Empty : ℂ)⁻¹ •
        ∑ j : Empty, localLog ℂ ℂ (exp ((0 : Empty → ℂ) j) * exp z *
          exp (-(0 : Empty → ℂ) j)) = 0 := by
  let t : ℝ := min r 1 / 2
  have ht : 0 < t := by dsimp only [t]; positivity
  refine ⟨(t : ℂ), Complex.ofReal_ne_zero.2 ht.ne', ?_, by simp⟩
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht]
  dsimp only [t]
  linarith [min_le_left r 1]

end NormedSpace

/-- info:
'NormedSpace.exists_analyticAt_sum_localLog_exp_mul_exp_neg_eq_zero' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NormedSpace.exists_analyticAt_sum_localLog_exp_mul_exp_neg_eq_zero

/-- info:
'NormedSpace.exists_ne_zero_sum_localLog_exp_mul_exp_neg_eq_zero_empty' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NormedSpace.exists_ne_zero_sum_localLog_exp_mul_exp_neg_eq_zero_empty

/-- info:
'NormedSpace.exists_analyticAt_sum_smul_localLog_exp_mul_exp_neg_eq_zero' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NormedSpace.exists_analyticAt_sum_smul_localLog_exp_mul_exp_neg_eq_zero
