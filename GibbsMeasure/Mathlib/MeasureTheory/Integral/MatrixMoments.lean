/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! # Weighted first and second moments of finite complex vectors -/

@[expose] public section

noncomputable section

open Filter Finset Matrix
open scoped ComplexConjugate

namespace MeasureTheory

/-- The mean of every matrix action and of its scalar pairings follows from the entry means. -/
theorem integrable_and_integral_mulVec_of_entry_means {Ω ι κ : Type*} [MeasurableSpace Ω]
    [Fintype ι] [Fintype κ] {ν : Measure Ω} {w : Ω → ℝ} {D : Ω → Matrix ι κ ℂ}
    {E : Matrix ι κ ℂ} {I : ℝ}
    (hD : ∀ a b, Integrable (fun z ↦ (w z : ℂ) * D z a b) ν)
    (hE : ∀ a b, ∫ z, (w z : ℂ) * D z a b ∂ν = (I : ℂ) * E a b) (v : κ → ℂ) :
    (∀ a, Integrable (fun z ↦ (w z : ℂ) * (D z *ᵥ v) a) ν ∧
      (∫ z, (w z : ℂ) * (D z *ᵥ v) a ∂ν) = (I : ℂ) * (E *ᵥ v) a) ∧
    ∀ u : ι → ℂ, (∫ z, w z * (star u ⬝ᵥ (D z *ᵥ v)).re ∂ν) =
      I * (star u ⬝ᵥ (E *ᵥ v)).re := by
  have hvec (a : ι) : Integrable (fun z ↦ (w z : ℂ) * (D z *ᵥ v) a) ν ∧
      (∫ z, (w z : ℂ) * (D z *ᵥ v) a ∂ν) = (I : ℂ) * (E *ᵥ v) a := by
    simp only [Matrix.mulVec, dotProduct, mul_sum, ← mul_assoc]
    constructor
    · exact integrable_finsetSum _ fun b _ ↦ (hD a b).mul_const (v b)
    · rw [integral_finsetSum _ fun b _ ↦ (hD a b).mul_const (v b)]
      exact Finset.sum_congr rfl fun b _ ↦
        (integral_mul_const ..).trans (congrArg (· * v b) (hE a b))
  refine ⟨hvec, fun u ↦ ?_⟩
  let Q := fun (z : Ω) a ↦ (star u a) * ((w z : ℂ) * (D z *ᵥ v) a)
  have hQ (a : ι) : Integrable (fun z ↦ Q z a) ν := (hvec a).1.const_mul _
  have hQval (a : ι) : (∫ z, Q z a ∂ν) = (star u a) * ((I : ℂ) * (E *ᵥ v) a) := by
    dsimp only [Q]
    rw [integral_const_mul, (hvec a).2]
  have hpoint (z : Ω) : w z * (star u ⬝ᵥ (D z *ᵥ v)).re = RCLike.re (∑ a, Q z a) := by
    have heq : (∑ a, Q z a) = (w z : ℂ) * (star u ⬝ᵥ (D z *ᵥ v)) := by
      simp only [Q, dotProduct, mul_sum, mul_left_comm]
    rw [heq]
    simp
  rw [integral_congr_ae (ae_of_all _ hpoint), integral_re (integrable_finsetSum _ fun a _ ↦ hQ a),
    integral_finsetSum _ fun a _ ↦ hQ a, Finset.sum_congr rfl fun a _ ↦ hQval a]
  have heq : (∑ a, star u a * ((I : ℂ) * (E *ᵥ v) a)) = (I : ℂ) * (star u ⬝ᵥ (E *ᵥ v)) := by
    simp only [dotProduct, mul_sum, mul_left_comm]
  rw [heq]
  simp

/-- Completing the square for a finite family of complex coordinates with weight `w`.
The mean may be given without first dividing by the normalizing integral. -/
theorem integral_sum_norm_sq_eq_mean_add_centered {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    {ν : Measure Ω} {w : Ω → ℝ} {X : Ω → ι → ℂ} {v : ι → ℂ} {I : ℝ}
    (hw : Integrable w ν) (hI : ∫ z, w z ∂ν = I)
    (hX : ∀ i, Integrable (fun z ↦ (w z : ℂ) * X z i) ν)
    (hv : ∀ i, ∫ z, (w z : ℂ) * X z i ∂ν = (I : ℂ) * v i)
    (hH : Integrable (fun z ↦ w z * ∑ i, ‖X z i‖ ^ 2) ν) :
    ∫ z, w z * ∑ i, ‖X z i‖ ^ 2 ∂ν = I * (∑ i, ‖v i‖ ^ 2) +
      ∫ z, w z * ∑ i, ‖X z i - v i‖ ^ 2 ∂ν := by
  let J := fun (z : Ω) i ↦ (((w z : ℂ) * X z i) * conj (v i)).re
  have hJ (i : ι) : Integrable (fun z ↦ J z i) ν := ((hX i).mul_const _).re
  have hJval (i : ι) : ∫ z, J z i ∂ν = I * ‖v i‖ ^ 2 := by
    change (∫ z, RCLike.re (((w z : ℂ) * X z i) * conj (v i)) ∂ν) = _
    rw [integral_re ((hX i).mul_const _), integral_mul_const, hv, mul_assoc, Complex.mul_conj']
    rw [← Complex.ofReal_pow, ← Complex.ofReal_mul]
    rfl
  have hpoint (z : Ω) :
      w z * ∑ i, ‖X z i - v i‖ ^ 2 = w z * ∑ i, ‖X z i‖ ^ 2 +
        w z * (∑ i, ‖v i‖ ^ 2) - 2 * ∑ i, J z i := by
    simp only [mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_sub]
    simp only [J, mul_assoc, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
      sub_zero, Complex.normSq_eq_norm_sq]
    ring
  have hvals : (∫ z, ∑ i, J z i ∂ν) = I * ∑ i, ‖v i‖ ^ 2 := by
    rw [integral_finsetSum Finset.univ fun i _ ↦ hJ i, mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ hJval i
  have hsum : Integrable (fun z ↦ w z * ∑ i, ‖X z i‖ ^ 2 + w z * (∑ i, ‖v i‖ ^ 2)) ν :=
    hH.add (hw.mul_const _)
  have hlin : Integrable (fun z ↦ ∑ i, J z i) ν := integrable_finsetSum _ fun i _ ↦ hJ i
  rw [integral_congr_ae (ae_of_all _ hpoint), integral_sub hsum (hlin.const_mul 2),
    integral_add hH (hw.mul_const (∑ i, ‖v i‖ ^ 2)), integral_const_mul, integral_mul_const,
    hI, hvals]
  ring

end MeasureTheory

/-- info: 'MeasureTheory.integral_sum_norm_sq_eq_mean_add_centered' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MeasureTheory.integral_sum_norm_sq_eq_mean_add_centered

/-- info: 'MeasureTheory.integrable_and_integral_mulVec_of_entry_means' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MeasureTheory.integrable_and_integral_mulVec_of_entry_means
