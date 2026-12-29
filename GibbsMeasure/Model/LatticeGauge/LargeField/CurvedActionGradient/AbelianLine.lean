/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.BackgroundField
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# The abelian Wilson action along one link

In a commutative C⋆-algebra the plaquette holonomies of `exp (i Z)` are `exp (± i curl Z)`; at
`A = ℂ` and the flat background the holomorphic action is `∑_p (1 - cos (curl Z)(p))`, and along
the line `z ↦ z δ_l` its first two derivatives are `∑_p σ_p sin (z σ_p)` and
`∑_p σ_p² cos (z σ_p)`, `σ_p = (curl δ_l)(p) ∈ {1, 0, -1}`.
-/

@[expose] public section

open Complex

namespace LatticeGauge

variable {X ι : Type*} [AddCommGroup X] [LinearOrder ι]

/-- In a commutative C⋆-algebra the holonomy of `exp (i Z)` around a plaquette is
`exp (i curl Z)`. -/
theorem coe_plaquetteHolonomy_expField_eq_exp_curl {A : Type*} [CommCStarAlgebra A] (e : ι → X)
    (Z : LatticeLink X ι → A) (p : LatticePlaquette X ι) :
    ((plaquetteHolonomy e (expField Z) p : Aˣ) : A) = NormedSpace.exp (I • curl e Z p) := by
  let +nondep : NormedAlgebra ℚ A := .restrictScalars ℚ ℂ A
  rw [curl_apply, smul_sub, smul_sub, smul_add, sub_eq_add_neg, sub_eq_add_neg,
    NormedSpace.exp_add, NormedSpace.exp_add, NormedSpace.exp_add]
  simp only [plaquetteHolonomy, squareHolonomy, Units.val_mul, coe_expField, coe_expField_inv]

/-- The inverse holonomy of `exp (i Z)` in a commutative C⋆-algebra is `exp (-i curl Z)`. -/
theorem coe_inv_plaquetteHolonomy_expField_eq_exp_neg_curl {A : Type*} [CommCStarAlgebra A]
    (e : ι → X) (Z : LatticeLink X ι → A) (p : LatticePlaquette X ι) :
    (((plaquetteHolonomy e (expField Z) p)⁻¹ : Aˣ) : A) = NormedSpace.exp (-(I • curl e Z p)) := by
  let +nondep : NormedAlgebra ℚ A := .restrictScalars ℚ ℂ A
  refine Units.inv_eq_of_mul_eq_one_left ?_
  rw [coe_plaquetteHolonomy_expField_eq_exp_curl, ← NormedSpace.exp_add, neg_add_cancel,
    NormedSpace.exp_zero]

theorem curl_smul_single (e : ι → X) (l : LatticeLink X ι) [DecidableEq (LatticeLink X ι)]
    (z : ℂ) (p : LatticePlaquette X ι) :
    curl e (z • Pi.single l (1 : ℂ)) p = z * curl e (Pi.single l (1 : ℂ)) p := by
  simp only [curl_apply, Pi.smul_apply, smul_eq_mul, mul_add, mul_sub]

/-- **The curl of a unit link field is `1`, `0` or `-1`** on every plaquette, when no lattice
vector `e ν` is `0`. -/
theorem curl_single_eq_one_or_eq_zero_or_eq_neg_one [DecidableEq X] (e : ι → X)
    (he : ∀ ν, e ν ≠ 0) (l : LatticeLink X ι) (p : LatticePlaquette X ι) :
    curl e (Pi.single l (1 : ℂ)) p = 1 ∨ curl e (Pi.single l (1 : ℂ)) p = 0 ∨
      curl e (Pi.single l (1 : ℂ)) p = -1 := by
  obtain ⟨x, μ, ν, hμν⟩ := p
  have hne : μ ≠ ν := hμν.ne
  rw [curl_apply]
  by_cases h1 : (⟨x, μ⟩ : LatticeLink X ι) = l
  · subst h1
    have h2 : (⟨x + e μ, ν⟩ : LatticeLink X ι) ≠ ⟨x, μ⟩ := fun h ↦
      hne (LatticeLink.mk.inj h).2.symm
    have h3 : (⟨x + e ν, μ⟩ : LatticeLink X ι) ≠ ⟨x, μ⟩ := fun h ↦
      he ν (by simpa using (LatticeLink.mk.inj h).1)
    have h4 : (⟨x, ν⟩ : LatticeLink X ι) ≠ ⟨x, μ⟩ := fun h ↦ hne (LatticeLink.mk.inj h).2.symm
    left
    rw [Pi.single_eq_same, Pi.single_eq_of_ne h2, Pi.single_eq_of_ne h3, Pi.single_eq_of_ne h4]
    ring
  by_cases h2 : (⟨x + e μ, ν⟩ : LatticeLink X ι) = l
  · subst h2
    have h3 : (⟨x + e ν, μ⟩ : LatticeLink X ι) ≠ ⟨x + e μ, ν⟩ := fun h ↦
      hne (LatticeLink.mk.inj h).2
    have h4 : (⟨x, ν⟩ : LatticeLink X ι) ≠ ⟨x + e μ, ν⟩ := fun h ↦
      he μ (by simpa using (LatticeLink.mk.inj h).1.symm)
    left
    rw [Pi.single_eq_of_ne h1, Pi.single_eq_same, Pi.single_eq_of_ne h3, Pi.single_eq_of_ne h4]
    ring
  by_cases h3 : (⟨x + e ν, μ⟩ : LatticeLink X ι) = l
  · subst h3
    have h4 : (⟨x, ν⟩ : LatticeLink X ι) ≠ ⟨x + e ν, μ⟩ := fun h ↦
      hne (LatticeLink.mk.inj h).2.symm
    right; right
    rw [Pi.single_eq_of_ne h1, Pi.single_eq_of_ne h2, Pi.single_eq_same, Pi.single_eq_of_ne h4]
    ring
  by_cases h4 : (⟨x, ν⟩ : LatticeLink X ι) = l
  · subst h4
    right; right
    rw [Pi.single_eq_of_ne h1, Pi.single_eq_of_ne h2, Pi.single_eq_of_ne h3, Pi.single_eq_same]
    ring
  right; left
  rw [Pi.single_eq_of_ne h1, Pi.single_eq_of_ne h2, Pi.single_eq_of_ne h3, Pi.single_eq_of_ne h4]
  ring

theorem hasDerivAt_sum_one_sub_cos_mul {P : Type*} (s : Finset P) (σ : P → ℂ) (z : ℂ) :
    HasDerivAt (fun w : ℂ ↦ ∑ p ∈ s, (1 - Complex.cos (w * σ p)))
      (∑ p ∈ s, σ p * Complex.sin (z * σ p)) z := by
  have key : ∀ p ∈ s, HasDerivAt (fun w : ℂ ↦ 1 - Complex.cos (w * σ p))
      (σ p * Complex.sin (z * σ p)) z := fun p _ ↦ by
    have h := (((hasDerivAt_id' z).mul_const (σ p)).ccos).const_sub 1
    exact h.congr_deriv (by ring)
  exact HasDerivAt.fun_sum key

theorem hasDerivAt_sum_mul_sin_mul {P : Type*} (s : Finset P) (σ : P → ℂ) (z : ℂ) :
    HasDerivAt (fun w : ℂ ↦ ∑ p ∈ s, σ p * Complex.sin (w * σ p))
      (∑ p ∈ s, σ p ^ 2 * Complex.cos (z * σ p)) z := by
  have key : ∀ p ∈ s, HasDerivAt (fun w : ℂ ↦ σ p * Complex.sin (w * σ p))
      (σ p ^ 2 * Complex.cos (z * σ p)) z := fun p _ ↦ by
    have h := (((hasDerivAt_id' z).mul_const (σ p)).csin).const_mul (σ p)
    exact h.congr_deriv (by ring)
  exact HasDerivAt.fun_sum key

/-- `sin` lies strictly below its tangent at `s ∈ (0, π/2]` on `(s, s + 1]`. -/
theorem sin_add_sub_sin_sub_mul_cos_lt_zero {s t : ℝ} (hs : 0 < s) (hs' : s ≤ Real.pi / 2)
    (ht : 0 < t) (ht' : t ≤ 1) :
    Real.sin (s + t) - Real.sin s - t * Real.cos s < 0 := by
  have hsin : 0 < Real.sin s := Real.sin_pos_of_pos_of_lt_pi hs (by linarith [Real.pi_pos])
  have hcos : 0 ≤ Real.cos s :=
    Real.cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith [Real.pi_pos]) hs'
  have hst : Real.sin t < t := Real.sin_lt ht
  have hct : Real.cos t < 1 := by
    have h2 : 0 < Real.sin (t / 2) :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [Real.two_le_pi])
    have h3 : Real.cos t = 1 - 2 * Real.sin (t / 2) ^ 2 := by
      have hc := Real.cos_sq (t / 2)
      rw [show 2 * (t / 2) = t by ring] at hc
      have hp := Real.sin_sq_add_cos_sq (t / 2)
      linarith
    rw [h3]
    nlinarith [pow_pos h2 2]
  rw [Real.sin_add]
  nlinarith [mul_pos hsin (sub_pos.2 hct), mul_nonneg hcos (sub_pos.2 hst).le]

variable [Fintype X] [Fintype ι]

/-- **The abelian Wilson action**: at `A = ℂ`, `τ = id` and the flat background,
`𝒜(Z) = ∑_p (1 - cos (curl Z)(p))`. -/
theorem weightedWilsonActionC_one_eq_sum_one_sub_cos (e : ι → X) (Z : LatticeLink X ι → ℂ) :
    weightedWilsonActionC e (ContinuousLinearMap.id ℂ ℂ) (fun _ ↦ 1)
        (1 : LatticeLink X ι → unitary ℂ) Z =
      ∑ p : LatticePlaquette X ι, (1 - Complex.cos (curl e Z p)) := by
  rw [weightedWilsonActionC_flat]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [coe_plaquetteHolonomy_expField_eq_exp_curl,
    coe_inv_plaquetteHolonomy_expField_eq_exp_neg_curl,
    ← Complex.exp_eq_exp_ℂ, Complex.cos, ContinuousLinearMap.id_apply, ContinuousLinearMap.id_apply,
    ContinuousLinearMap.id_apply, one_mul, smul_eq_mul, mul_comm I, neg_mul]

/-- **The abelian action along one link**: `𝒜′(z δ_l) δ_l = ∑_p σ_p sin (z σ_p)`,
`σ_p = (curl δ_l)(p)`. -/
theorem fderiv_weightedWilsonActionC_one_smul_single_apply [DecidableEq X] (e : ι → X)
    (l : LatticeLink X ι) (z : ℂ) :
    fderiv ℂ (weightedWilsonActionC e (ContinuousLinearMap.id ℂ ℂ) (fun _ ↦ 1)
        (1 : LatticeLink X ι → unitary ℂ)) (z • Pi.single l (1 : ℂ)) (Pi.single l 1) =
      ∑ p : LatticePlaquette X ι, curl e (Pi.single l (1 : ℂ)) p *
        Complex.sin (z * curl e (Pi.single l (1 : ℂ)) p) := by
  have hline : HasDerivAt (fun v : ℂ ↦ v • (Pi.single l (1 : ℂ) : LatticeLink X ι → ℂ))
      (Pi.single l (1 : ℂ) : LatticeLink X ι → ℂ) z := by
    simpa using (hasDerivAt_id z).smul_const (Pi.single l (1 : ℂ) : LatticeLink X ι → ℂ)
  have h1 := (analyticAt_weightedWilsonActionC e (ContinuousLinearMap.id ℂ ℂ) (fun _ ↦ 1)
    (1 : LatticeLink X ι → unitary ℂ)
      (z • (Pi.single l (1 : ℂ) : LatticeLink X ι → ℂ))).differentiableAt.hasFDerivAt
        |>.comp_hasDerivAt z hline
  have hf : (weightedWilsonActionC e (ContinuousLinearMap.id ℂ ℂ) (fun _ ↦ 1)
      (1 : LatticeLink X ι → unitary ℂ)) ∘ (fun v : ℂ ↦ v • Pi.single l (1 : ℂ)) =
      fun v ↦ ∑ p : LatticePlaquette X ι,
        (1 - Complex.cos (v * curl e (Pi.single l (1 : ℂ)) p)) := by
    funext v
    rw [Function.comp_apply, weightedWilsonActionC_one_eq_sum_one_sub_cos]
    simp only [curl_smul_single]
  rw [hf] at h1
  exact h1.unique (hasDerivAt_sum_one_sub_cos_mul Finset.univ _ z)

/-- `𝒜″(z δ_l)(δ_l, δ_l) = ∑_p σ_p² cos (z σ_p)` for the abelian action. -/
theorem fderiv_fderiv_weightedWilsonActionC_one_smul_single_apply [DecidableEq X] (e : ι → X)
    (l : LatticeLink X ι) (z : ℂ) :
    fderiv ℂ (fderiv ℂ (weightedWilsonActionC e (ContinuousLinearMap.id ℂ ℂ) (fun _ ↦ 1)
        (1 : LatticeLink X ι → unitary ℂ))) (z • Pi.single l (1 : ℂ)) (Pi.single l 1)
          (Pi.single l 1) =
      ∑ p : LatticePlaquette X ι, curl e (Pi.single l (1 : ℂ)) p ^ 2 *
        Complex.cos (z * curl e (Pi.single l (1 : ℂ)) p) := by
  have hline : HasDerivAt (fun v : ℂ ↦ v • (Pi.single l (1 : ℂ) : LatticeLink X ι → ℂ))
      (Pi.single l (1 : ℂ) : LatticeLink X ι → ℂ) z := by
    simpa using (hasDerivAt_id z).smul_const (Pi.single l (1 : ℂ) : LatticeLink X ι → ℂ)
  have hc : HasFDerivAt (fderiv ℂ (weightedWilsonActionC e (ContinuousLinearMap.id ℂ ℂ)
      (fun _ ↦ 1) (1 : LatticeLink X ι → unitary ℂ)))
      (fderiv ℂ (fderiv ℂ (weightedWilsonActionC e (ContinuousLinearMap.id ℂ ℂ) (fun _ ↦ 1)
        (1 : LatticeLink X ι → unitary ℂ))) (z • (Pi.single l (1 : ℂ) : LatticeLink X ι → ℂ)))
      (z • (Pi.single l (1 : ℂ) : LatticeLink X ι → ℂ)) :=
    (analyticAt_weightedWilsonActionC e (ContinuousLinearMap.id ℂ ℂ) (fun _ ↦ 1)
      (1 : LatticeLink X ι → unitary ℂ)
        (z • (Pi.single l (1 : ℂ) : LatticeLink X ι → ℂ))).fderiv.differentiableAt.hasFDerivAt
  have hc2 : HasDerivAt (fun v : ℂ ↦ fderiv ℂ (weightedWilsonActionC e
      (ContinuousLinearMap.id ℂ ℂ) (fun _ ↦ 1) (1 : LatticeLink X ι → unitary ℂ))
        (v • (Pi.single l (1 : ℂ) : LatticeLink X ι → ℂ)))
      (fderiv ℂ (fderiv ℂ (weightedWilsonActionC e (ContinuousLinearMap.id ℂ ℂ) (fun _ ↦ 1)
        (1 : LatticeLink X ι → unitary ℂ))) (z • (Pi.single l (1 : ℂ) : LatticeLink X ι → ℂ))
          (Pi.single l (1 : ℂ) : LatticeLink X ι → ℂ)) z :=
    hc.comp_hasDerivAt z hline
  have h2 : HasDerivAt (fun v : ℂ ↦ fderiv ℂ (weightedWilsonActionC e (ContinuousLinearMap.id ℂ ℂ)
      (fun _ ↦ 1) (1 : LatticeLink X ι → unitary ℂ)) (v • Pi.single l (1 : ℂ)) (Pi.single l 1))
      (fderiv ℂ (fderiv ℂ (weightedWilsonActionC e (ContinuousLinearMap.id ℂ ℂ) (fun _ ↦ 1)
        (1 : LatticeLink X ι → unitary ℂ))) (z • Pi.single l (1 : ℂ)) (Pi.single l 1)
          (Pi.single l 1)) z := by
    have h := hc2.clm_apply (hasDerivAt_const z (Pi.single l (1 : ℂ) : LatticeLink X ι → ℂ))
    simpa only [map_zero, add_zero] using h
  have h3 : HasDerivAt (fun v : ℂ ↦ ∑ p : LatticePlaquette X ι, curl e (Pi.single l (1 : ℂ)) p *
        Complex.sin (v * curl e (Pi.single l (1 : ℂ)) p))
      (fderiv ℂ (fderiv ℂ (weightedWilsonActionC e (ContinuousLinearMap.id ℂ ℂ) (fun _ ↦ 1)
        (1 : LatticeLink X ι → unitary ℂ))) (z • Pi.single l (1 : ℂ)) (Pi.single l 1)
          (Pi.single l 1)) z :=
    h2.congr_of_eventuallyEq (Filter.Eventually.of_forall fun v ↦
      (fderiv_weightedWilsonActionC_one_smul_single_apply e l v).symm)
  exact h3.unique (hasDerivAt_sum_mul_sin_mul Finset.univ _ z)

end LatticeGauge

/-- info: 'LatticeGauge.coe_plaquetteHolonomy_expField_eq_exp_curl'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.coe_plaquetteHolonomy_expField_eq_exp_curl

/-- info: 'LatticeGauge.coe_inv_plaquetteHolonomy_expField_eq_exp_neg_curl'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.coe_inv_plaquetteHolonomy_expField_eq_exp_neg_curl

/-- info: 'LatticeGauge.curl_smul_single'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.curl_smul_single

/-- info: 'LatticeGauge.curl_single_eq_one_or_eq_zero_or_eq_neg_one'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.curl_single_eq_one_or_eq_zero_or_eq_neg_one

/-- info: 'LatticeGauge.weightedWilsonActionC_one_eq_sum_one_sub_cos'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.weightedWilsonActionC_one_eq_sum_one_sub_cos

/-- info: 'LatticeGauge.hasDerivAt_sum_one_sub_cos_mul'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.hasDerivAt_sum_one_sub_cos_mul

/-- info: 'LatticeGauge.hasDerivAt_sum_mul_sin_mul'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.hasDerivAt_sum_mul_sin_mul

/-- info: 'LatticeGauge.sin_add_sub_sin_sub_mul_cos_lt_zero'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.sin_add_sub_sin_sub_mul_cos_lt_zero

/-- info: 'LatticeGauge.fderiv_weightedWilsonActionC_one_smul_single_apply'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.fderiv_weightedWilsonActionC_one_smul_single_apply

/-- info: 'LatticeGauge.fderiv_fderiv_weightedWilsonActionC_one_smul_single_apply'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.fderiv_fderiv_weightedWilsonActionC_one_smul_single_apply
