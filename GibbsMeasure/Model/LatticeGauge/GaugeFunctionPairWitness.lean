/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.GaugeFunctionPair

/-!
# Witness of the premises of the one-step pair gauge average

The premises of `LatticeGauge.exists_norm_localLog_stepPairGaugeAverage_sub_le` hold at every
background for `V = V₀` and a constant gauge function.
-/

@[expose] public section

open Complex Finset Metric NormedSpace

namespace LatticeGauge

variable {A : Type*} [CStarAlgebra A]

/-- The conjugate `W x W⁻¹` of a unitary `x = e^{u}` by a unitary `W` is `e^{u + v}` with
`v = W u W⁻¹ - u`, `‖v‖ ≤ 2 ‖u‖`. -/
theorem coe_unitary_conj_eq_exp_add {W x : unitary A} {u : A} (hx : (x : A) = exp u) :
    ((W * x * W⁻¹ : unitary A) : A) = exp (u + ((W : A) * u * ((W⁻¹ : unitary A) : A) - u)) ∧
      ‖(W : A) * u * ((W⁻¹ : unitary A) : A) - u‖ ≤ 2 * ‖u‖ := by
  let +nondep : NormedAlgebra ℚ A := .restrictScalars ℚ ℂ A
  refine ⟨?_, ?_⟩
  · rw [add_sub_cancel, Submonoid.coe_mul, Submonoid.coe_mul, hx]
    have h := exp_units_conj (Unitary.toUnits W) u
    rw [← map_inv, Unitary.val_toUnits_apply, Unitary.val_toUnits_apply] at h
    exact h.symm
  · calc ‖(W : A) * u * ((W⁻¹ : unitary A) : A) - u‖
        ≤ ‖(W : A) * u * ((W⁻¹ : unitary A) : A)‖ + ‖u‖ := norm_sub_le _ _
      _ = ‖u‖ + ‖u‖ := by
          rw [CStarRing.norm_mul_coe_unitary, CStarRing.norm_coe_unitary_mul]
      _ = 2 * ‖u‖ := by ring

end LatticeGauge

namespace LatticeGauge

universe uA uι

variable (A : Type uA) [CStarAlgebra A] in
/-- At `V = V₀` and `h ≡ e^{u}`, `‖u‖ ≤ r / 2`, the premises hold with `t = 0` and
`v = V₀(Γ) u V₀(Γ)⁻¹ - u`, hence the estimate. Exercises: (i) premise satisfiability only. -/
theorem exists_norm_localLog_stepPairGaugeAverage_const_sub_le : ∃ r > 0, ∃ C ≥ 0,
    ∀ {ι : Type uι} [Fintype ι] [LinearOrder ι] (F : (ι → ℤ) → Finset (List (ι × Bool))),
      IsContourChoice F → ∀ (L M : ℕ) [NeZero L]
      (V₀ : LatticeLink (ι → ZMod (L * M)) ι → unitary A) (z : ι → ZMod M) (x : unitary A)
      (u : A), (x : A) = exp u → ‖u‖ ≤ r / 2 →
        ‖localLog ℂ A (stepPairGaugeAverage F L M V₀ V₀ (fun _ ↦ x) z) - u -
            contourAverage F L (fun _ Γ ↦
              ((pathHolonomy (Pi.single · 1) V₀ (torusBlockCenter L M z) Γ : unitary A) : A) * u *
                (((pathHolonomy (Pi.single · 1) V₀ (torusBlockCenter L M z) Γ)⁻¹ :
                  unitary A) : A) - u)‖ ≤
          C * (0 + 2 * ‖u‖) * (2 * ‖u‖) := by
  obtain ⟨r, hr, C, hC, _ρ₁, -, -, H⟩ := exists_norm_localLog_stepPairGaugeAverage_sub_le.{uA, uι} A
  refine ⟨r, hr, C, hC, ?_⟩
  intro ι _ _ F hF L M _ V₀ z x u hx hu
  have key := H F hF L M V₀ V₀ (fun _ ↦ x) z u (fun _ _ ↦ 0)
    (fun _ Γ ↦ ((pathHolonomy (Pi.single · 1) V₀ (torusBlockCenter L M z) Γ : unitary A) : A) *
      u * (((pathHolonomy (Pi.single · 1) V₀ (torusBlockCenter L M z) Γ)⁻¹ : unitary A) : A) - u)
    0 (2 * ‖u‖) (by linarith [norm_nonneg u]) hr.le (by linarith) hx
    (fun _ _ Γ _ ↦ ⟨(congrArg Subtype.val (mul_inv_cancel _)).trans NormedSpace.exp_zero.symm,
      le_of_eq (norm_zero (E := A))⟩)
    (fun _ _ Γ _ ↦ coe_unitary_conj_eq_exp_add hx)
  exact key.2.2

end LatticeGauge

/-! ### Axiom guards -/

/-- info:
'LatticeGauge.coe_unitary_conj_eq_exp_add'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.coe_unitary_conj_eq_exp_add

/-- info:
'LatticeGauge.exists_norm_localLog_stepPairGaugeAverage_const_sub_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.exists_norm_localLog_stepPairGaugeAverage_const_sub_le
