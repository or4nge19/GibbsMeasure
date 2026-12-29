/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.ChartGaugeLipschitz
public import GibbsMeasure.Model.LatticeGauge.MultiscaleLevelLineDefectWitnessSpecialUnitary

/-!
# A curved joint witness for the Lipschitz bound of the gauge remainder

At the background on `ℤ²` equal to `σ₁` on the link `(0, 0)` and to `1` elsewhere (holonomy
`σ₁ ≠ 1` at the origin) the premises of `exists_norm_backgroundDivergence_gaugeTransform_sub_sub_le`
hold jointly: `exists_twistField_eq_gaugeTransform_premises_witness_curved`.
-/

@[expose] public section

namespace LatticeGauge

open scoped Matrix.Norms.L2Operator in
/-- **A curved non-central joint witness** of the premises of
`exists_norm_backgroundDivergence_gaugeTransform_sub_sub_le` at `M₂(ℂ)`.
Exercises: (iii) non-degeneracy: holonomy `σ₁ ≠ 1` at the origin, `A₁ ≠ 0`, `λ₁ ≠ λ₂`,
`D(U)λ₂ ≠ 0` and a twist not commuting with `σ₁`, in the same example. -/
theorem exists_twistField_eq_gaugeTransform_premises_witness_curved (ρ : ℝ) (hρ : 0 < ρ) :
    ∃ (W : LatticeLink (Fin 2 → ℤ) (Fin 2) → unitary (Matrix (Fin 2) (Fin 2) ℂ))
      (A₁ A'₁ A'₂ : LatticeLink (Fin 2 → ℤ) (Fin 2) → selfAdjoint (Matrix (Fin 2) (Fin 2) ℂ))
      (lam₁ lam₂ : (Fin 2 → ℤ) → selfAdjoint (Matrix (Fin 2) (Fin 2) ℂ)),
      ((plaquetteHolonomy (fun μ ↦ (Pi.single μ 1 : Fin 2 → ℤ)) W ⟨0, 0, 1, by decide⟩ :
        unitary (Matrix (Fin 2) (Fin 2) ℂ)) : Matrix (Fin 2) (Fin 2) ℂ) ≠ 1 ∧
      twistField W A'₁ = gaugeTransform LatticeLink.site
        (LatticeLink.target fun μ ↦ Pi.single μ 1)
        (fun x ↦ selfAdjoint.expUnitary (-lam₁ x)) (twistField W A₁) ∧
      twistField W A'₂ = gaugeTransform LatticeLink.site
        (LatticeLink.target fun μ ↦ Pi.single μ 1)
        (fun x ↦ selfAdjoint.expUnitary (-lam₂ x)) (twistField W A₁) ∧
      (∀ x, ‖(lam₁ x : Matrix (Fin 2) (Fin 2) ℂ)‖ ≤ ρ) ∧
      (∀ x, ‖(lam₂ x : Matrix (Fin 2) (Fin 2) ℂ)‖ ≤ ρ) ∧
      (∀ l, ‖(A'₁ l : Matrix (Fin 2) (Fin 2) ℂ)‖ ≤ ρ) ∧
      (∀ l, ‖(A'₂ l : Matrix (Fin 2) (Fin 2) ℂ)‖ ≤ ρ) ∧
      (∀ l, ‖(A₁ l : Matrix (Fin 2) (Fin 2) ℂ)‖ +
        ‖(gaugeDirection (fun μ ↦ Pi.single μ 1) W lam₁ l : Matrix (Fin 2) (Fin 2) ℂ)‖ +
        ‖(gaugeDirection (fun μ ↦ Pi.single μ 1) W lam₂ l : Matrix (Fin 2) (Fin 2) ℂ)‖ ≤ ρ) ∧
      A₁ ≠ 0 ∧ lam₁ 0 ≠ lam₂ 0 ∧
      (gaugeDirection (fun μ ↦ Pi.single μ 1) W lam₂ ⟨0, 0⟩ : Matrix (Fin 2) (Fin 2) ℂ) ≠ 0 ∧
      (lam₂ 0 : Matrix (Fin 2) (Fin 2) ℂ) * Matrix.pauli 0 ≠
        Matrix.pauli 0 * (lam₂ 0 : Matrix (Fin 2) (Fin 2) ℂ) := by
  have hu : Matrix.pauli 0 ∈ unitary (Matrix (Fin 2) (Fin 2) ℂ) := by
    have h : star (Matrix.pauli 0) = Matrix.pauli 0 := (Matrix.isHermitian_pauli 0).eq
    rw [Unitary.mem_iff, h, Matrix.pauli_mul_self]
    exact ⟨rfl, rfl⟩
  obtain ⟨A₁, A'₁, A'₂, lam₁, lam₂, h⟩ := exists_twistField_eq_gaugeTransform_premises_witness_pauli
    ρ hρ (fun l ↦ if l = ⟨0, 0⟩ then ⟨Matrix.pauli 0, hu⟩ else 1)
  refine ⟨fun l ↦ if l = ⟨0, 0⟩ then ⟨Matrix.pauli 0, hu⟩ else 1, A₁, A'₁, A'₂, lam₁, lam₂, ?_, h⟩
  have he : (Pi.single (1 : Fin 2) (1 : ℤ) : Fin 2 → ℤ) ≠ 0 := fun h ↦ by
    have h1 := congrFun h 1
    simp at h1
  rw [plaquetteHolonomy_ite_eq _ (show (0 : Fin 2) < 1 by decide) he]
  intro h1
  have h00 := congrFun (congrFun h1 0) 0
  simp [Matrix.pauli] at h00

end LatticeGauge

/-- info:
'LatticeGauge.exists_twistField_eq_gaugeTransform_premises_witness_curved' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.exists_twistField_eq_gaugeTransform_premises_witness_curved
