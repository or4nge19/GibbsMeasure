/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.Analytic.RealBoxIdentity
public import GibbsMeasure.Mathlib.Analysis.Analytic.RealBoxIdentityDifferentiable

/-!
# Multiplicative identities continued from a real box

Let `F` and multipliers `Pₖ` be holomorphic on a product `∏ᵢ Uᵢ` of preconnected sets containing
the real box `∏ᵢ (-aᵢ, aᵢ)` (or complex differentiable there, the `Uᵢ` open), and let
`F x ∏ₖ Pₖ x = F 0` on the real box. Then

* `AnalyticOnNhd.mul_prod_eq_of_forall_real`, `DifferentiableOn.mul_prod_eq_of_forall_real`:
  `F z ∏ₖ Pₖ z = F 0` on `∏ᵢ Uᵢ`;
* `AnalyticOnNhd.norm_le_prod_mul_norm_of_forall_real`,
  `DifferentiableOn.norm_le_prod_mul_norm_of_forall_real`: `‖F z‖ ≤ (∏ₖ Bₖ) ‖F 0‖` at a point
  where every `Pₖ z` is nonzero with `‖(Pₖ z)⁻¹‖ ≤ Bₖ`.
-/

@[expose] public section

open Set Finset

variable {n : ℕ} {U : Fin n → Set ℂ} {a : Fin n → ℝ} {κ : Type*} {S : Finset κ}
  {F : (Fin n → ℂ) → ℂ} {P : κ → (Fin n → ℂ) → ℂ}

/-- `F z = F 0 (∏ₖ Pₖ z)⁻¹` bounds `‖F z‖` by the bounds of the inverse multipliers. -/
theorem norm_le_prod_mul_norm_of_mul_prod_eq {z : Fin n → ℂ} (h : F z * ∏ k ∈ S, P k z = F 0)
    (hP0 : ∀ k ∈ S, P k z ≠ 0) {B : κ → ℝ} (hB : ∀ k ∈ S, ‖(P k z)⁻¹‖ ≤ B k) :
    ‖F z‖ ≤ (∏ k ∈ S, B k) * ‖F 0‖ := by
  have hprod : ∏ k ∈ S, P k z ≠ 0 := Finset.prod_ne_zero_iff.2 hP0
  have hFz : F z = F 0 * (∏ k ∈ S, P k z)⁻¹ := by
    rw [← h]
    field_simp
  rw [hFz, norm_mul, mul_comm, ← Finset.prod_inv_distrib, norm_prod]
  exact mul_le_mul_of_nonneg_right (Finset.prod_le_prod₀ (fun k _ ↦ norm_nonneg _) hB)
    (norm_nonneg _)

namespace AnalyticOnNhd

/-- **A multiplicative identity continued from a real box**: if `F` and the `Pₖ` are holomorphic
on `∏ᵢ Uᵢ`, `Uᵢ` preconnected and containing `(-aᵢ, aᵢ)`, and `F x ∏ₖ Pₖ x = F 0` on the real
box, then `F z ∏ₖ Pₖ z = F 0` on `∏ᵢ Uᵢ`. -/
theorem mul_prod_eq_of_forall_real (hUc : ∀ i, IsPreconnected (U i)) (ha : ∀ i, 0 < a i)
    (haU : ∀ i, ∀ t : ℝ, |t| < a i → (t : ℂ) ∈ U i) (hF : AnalyticOnNhd ℂ F (univ.pi U))
    (hP : ∀ k ∈ S, AnalyticOnNhd ℂ (P k) (univ.pi U))
    (hreal : ∀ x : Fin n → ℝ, (∀ i, |x i| < a i) →
      F (fun i ↦ (x i : ℂ)) * ∏ k ∈ S, P k (fun i ↦ (x i : ℂ)) = F 0) :
    ∀ z ∈ univ.pi U, F z * ∏ k ∈ S, P k z = F 0 :=
  eq_of_forall_real (F := fun z ↦ F z * ∏ k ∈ S, P k z) hUc ha haU
    (fun z hz ↦ (hF z hz).mul (Finset.analyticAt_fun_prod _ fun k hk ↦ hP k hk z hz)) hreal

/-- **The bound of a multiplicative identity continued from a real box**: under the hypotheses
of `AnalyticOnNhd.mul_prod_eq_of_forall_real`, at a point of `∏ᵢ Uᵢ` where every `Pₖ z` is
nonzero with `‖(Pₖ z)⁻¹‖ ≤ Bₖ`, `‖F z‖ ≤ (∏ₖ Bₖ) ‖F 0‖`. -/
theorem norm_le_prod_mul_norm_of_forall_real (hUc : ∀ i, IsPreconnected (U i))
    (ha : ∀ i, 0 < a i) (haU : ∀ i, ∀ t : ℝ, |t| < a i → (t : ℂ) ∈ U i)
    (hF : AnalyticOnNhd ℂ F (univ.pi U)) (hP : ∀ k ∈ S, AnalyticOnNhd ℂ (P k) (univ.pi U))
    (hreal : ∀ x : Fin n → ℝ, (∀ i, |x i| < a i) →
      F (fun i ↦ (x i : ℂ)) * ∏ k ∈ S, P k (fun i ↦ (x i : ℂ)) = F 0)
    {z : Fin n → ℂ} (hz : z ∈ univ.pi U) (hP0 : ∀ k ∈ S, P k z ≠ 0) {B : κ → ℝ}
    (hB : ∀ k ∈ S, ‖(P k z)⁻¹‖ ≤ B k) :
    ‖F z‖ ≤ (∏ k ∈ S, B k) * ‖F 0‖ :=
  norm_le_prod_mul_norm_of_mul_prod_eq (mul_prod_eq_of_forall_real hUc ha haU hF hP hreal z hz)
    hP0 hB

end AnalyticOnNhd

namespace DifferentiableOn

/-- **A multiplicative identity continued from a real box**, for complex differentiable `F` and
`Pₖ` on `∏ᵢ Uᵢ`, `Uᵢ` open, preconnected and containing `(-aᵢ, aᵢ)`: if `F x ∏ₖ Pₖ x = F 0` on
the real box, then `F z ∏ₖ Pₖ z = F 0` on `∏ᵢ Uᵢ`. -/
theorem mul_prod_eq_of_forall_real (hUo : ∀ i, IsOpen (U i)) (hUc : ∀ i, IsPreconnected (U i))
    (ha : ∀ i, 0 < a i) (haU : ∀ i, ∀ t : ℝ, |t| < a i → (t : ℂ) ∈ U i)
    (hF : DifferentiableOn ℂ F (univ.pi U)) (hP : ∀ k ∈ S, DifferentiableOn ℂ (P k) (univ.pi U))
    (hreal : ∀ x : Fin n → ℝ, (∀ i, |x i| < a i) →
      F (fun i ↦ (x i : ℂ)) * ∏ k ∈ S, P k (fun i ↦ (x i : ℂ)) = F 0) :
    ∀ z ∈ univ.pi U, F z * ∏ k ∈ S, P k z = F 0 := by
  classical
  have hprod : ∀ T : Finset κ, (∀ k ∈ T, DifferentiableOn ℂ (P k) (univ.pi U)) →
      DifferentiableOn ℂ (fun z ↦ ∏ k ∈ T, P k z) (univ.pi U) := by
    intro T
    induction T using Finset.induction_on with
    | empty => intro _; simp [differentiableOn_const]
    | insert k T hk ih =>
      intro hT
      simp only [Finset.prod_insert hk]
      exact (hT k (mem_insert_self k T)).mul (ih fun j hj ↦ hT j (mem_insert_of_mem hj))
  exact eq_of_forall_real (F := fun z ↦ F z * ∏ k ∈ S, P k z) hUo hUc ha haU
    (hF.mul (hprod S hP)) hreal

/-- **The bound of a multiplicative identity continued from a real box**, for complex
differentiable functions: under the hypotheses of `DifferentiableOn.mul_prod_eq_of_forall_real`,
at a point of `∏ᵢ Uᵢ` where every `Pₖ z` is nonzero with `‖(Pₖ z)⁻¹‖ ≤ Bₖ`,
`‖F z‖ ≤ (∏ₖ Bₖ) ‖F 0‖`. -/
theorem norm_le_prod_mul_norm_of_forall_real (hUo : ∀ i, IsOpen (U i))
    (hUc : ∀ i, IsPreconnected (U i)) (ha : ∀ i, 0 < a i)
    (haU : ∀ i, ∀ t : ℝ, |t| < a i → (t : ℂ) ∈ U i) (hF : DifferentiableOn ℂ F (univ.pi U))
    (hP : ∀ k ∈ S, DifferentiableOn ℂ (P k) (univ.pi U))
    (hreal : ∀ x : Fin n → ℝ, (∀ i, |x i| < a i) →
      F (fun i ↦ (x i : ℂ)) * ∏ k ∈ S, P k (fun i ↦ (x i : ℂ)) = F 0)
    {z : Fin n → ℂ} (hz : z ∈ univ.pi U) (hP0 : ∀ k ∈ S, P k z ≠ 0) {B : κ → ℝ}
    (hB : ∀ k ∈ S, ‖(P k z)⁻¹‖ ≤ B k) :
    ‖F z‖ ≤ (∏ k ∈ S, B k) * ‖F 0‖ :=
  norm_le_prod_mul_norm_of_mul_prod_eq
    (mul_prod_eq_of_forall_real hUo hUc ha haU hF hP hreal z hz) hP0 hB

end DifferentiableOn
