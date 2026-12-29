/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import
  GibbsMeasure.Model.LatticeGauge.LargeField.ExtendedBlockAverage.MemberTracelessPremisesWitness
public import GibbsMeasure.Model.LatticeGauge.BalabanRepresentationOfAt

/-!
# Joint witnesses of the premises at the letters of the order

`exists_premises_tracelessHessian_of_pow_m₁'_le_witness`,
`exists_premises_tracelessHessian_of_volumeFloor_witness`: curved `SU(2)` fields.
-/

@[expose] public section

open Finset
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder

namespace LatticeGauge

open Multiscale in
/-- **The premises of `eventuallyChosenAt_premises_tracelessHessian_of_pow_m₁'_le` hold
together at a curved field** (`SU(2)`, depth one), at every value of the letters of the order.

Exercises: (iii) curvature `U(∂p) ≠ 1` (stated); (i) premise satisfiability for the rest. -/
theorem exists_premises_tracelessHessian_of_pow_m₁'_le_witness :
    ∃ (β : Module.Basis (Fin 3) ℝ (Matrix.tracelessSelfAdjoint (Fin 2)))
      (b : Module.Basis (Fin 3 ⊕ Unit) ℝ (selfAdjoint (Matrix (Fin 2) (Fin 2) ℂ))),
      (∀ a a', ((β a : Matrix (Fin 2) (Fin 2) ℂ) * β a').trace = if a = a' then 1 else 0) ∧
      (∀ x y : Matrix (Fin 2) (Fin 2) ℂ, Matrix.tracePositiveLinearMap (Fin 2) ℂ ℂ (x * y) =
        Matrix.tracePositiveLinearMap (Fin 2) ℂ ℂ (y * x)) ∧
      (∀ c c', Complex.reCLM.comp (ContinuousLinearMap.restrictScalars ℝ
        (PositiveContinuousLinearMap.ofClass (Matrix.tracePositiveLinearMap (Fin 2) ℂ ℂ) :
          Matrix (Fin 2) (Fin 2) ℂ →L[ℂ] ℂ)) ((b c : Matrix (Fin 2) (Fin 2) ℂ) * b c') =
        if c = c' then 1 else 0) ∧
      (∀ a, (b (Sum.inl a) : Matrix (Fin 2) (Fin 2) ℂ) = β a) ∧
      (b (Sum.inr ()) : Matrix (Fin 2) (Fin 2) ℂ) = (Real.sqrt 2)⁻¹ • 1 ∧
      ∀ (L : ℕ) [NeZero L], 2 ≤ L → ∀ (𝔭 : BalabanParameters) (εᵥ : ℝ), 0 < εᵥ →
      ∀ (N K : ℕ) [NeZero N], L ^ 𝔭.m₁' ≤ N → 2 ≤ N → 1 ≤ K →
      ∃ (Ω : ℕ → Finset (Fin 4 → ZMod (towerSize L N K))) (ϱ : ℝ)
        (U : LevelField (Fin 4) (Fin 2) L N K) (α : ℝ),
        IsMultiscaleGeometry L 1 Ω ∧ layer 1 Ω 0 = 1 ∧ (∃ y, layer 1 Ω y = 0) ∧
        (L : ℝ) ^ 𝔭.m₁' ≤ ϱ ∧
        (∀ j, 1 ≤ j → j < 1 → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j <
          ((SimpleGraph.addCayley (Set.range fun μ : Fin 4 ↦
            (Pi.single μ 1 : Fin 4 → ZMod (towerSize L N K)))).dist x y : ℝ)) ∧
        (List.finRange 4).Nodup ∧ (∀ μ, μ ∈ List.finRange 4) ∧
        0 ≤ α ∧ (L : ℝ) ^ 2 * α ≤ εᵥ ∧
        (∀ q : LatticePlaquette (Fin 4 → ZMod (towerSize L N K)) (Fin 4),
          ‖((plaquetteHolonomy (Pi.single · 1) U q : Matrix.specialUnitaryGroup (Fin 2) ℂ) :
            Matrix (Fin 2) (Fin 2) ℂ) - 1‖ ≤ α / layerScale L 1 Ω q.site ^ 2) ∧
        plaquetteHolonomy (Pi.single · 1) U ⟨0, 0, 1, by decide⟩ ≠ 1 := by
  obtain ⟨β, b, hβ, htr, hb, hbβ, hbc, H⟩ :=
    exists_premises_tracelessHessian_meanContourFrame_witness
  exact ⟨β, b, hβ, htr, hb, hbβ, hbc, fun L _ hL 𝔭 εᵥ hεᵥ N K _ hN h2 hK ↦
    H L hL _ εᵥ (L ^ 𝔭.m₁') hεᵥ N K hN h2 hK⟩

open Multiscale in
/-- **The premises of `eventuallyChosenAt_premises_tracelessHessian_of_volumeFloor` hold
together at a curved field** (`SU(2)`, the leaf's torus at depth one, `p = volumeFloor L y + 1`,
`ϱ = R₁`), at every value of the letters of the order.

Exercises: (iii) curvature `U(∂p) ≠ 1` (stated); (i) premise satisfiability for the rest (the
separation premise is vacuous at depth one). -/
theorem exists_premises_tracelessHessian_of_volumeFloor_witness :
    ∃ (β : Module.Basis (Fin 3) ℝ (Matrix.tracelessSelfAdjoint (Fin 2)))
      (b : Module.Basis (Fin 3 ⊕ Unit) ℝ (selfAdjoint (Matrix (Fin 2) (Fin 2) ℂ))),
      (∀ a a', ((β a : Matrix (Fin 2) (Fin 2) ℂ) * β a').trace = if a = a' then 1 else 0) ∧
      (∀ x y : Matrix (Fin 2) (Fin 2) ℂ, Matrix.tracePositiveLinearMap (Fin 2) ℂ ℂ (x * y) =
        Matrix.tracePositiveLinearMap (Fin 2) ℂ ℂ (y * x)) ∧
      (∀ c c', Complex.reCLM.comp (ContinuousLinearMap.restrictScalars ℝ
        (PositiveContinuousLinearMap.ofClass (Matrix.tracePositiveLinearMap (Fin 2) ℂ ℂ) :
          Matrix (Fin 2) (Fin 2) ℂ →L[ℂ] ℂ)) ((b c : Matrix (Fin 2) (Fin 2) ℂ) * b c') =
        if c = c' then 1 else 0) ∧
      (∀ a, (b (Sum.inl a) : Matrix (Fin 2) (Fin 2) ℂ) = β a) ∧
      (b (Sum.inr ()) : Matrix (Fin 2) (Fin 2) ℂ) = (Real.sqrt 2)⁻¹ • 1 ∧
      ∀ (L : ℕ) [NeZero L], 2 ≤ L → ∀ (𝔭 : BalabanParameters) (εᵥ y : ℝ), 0 < εᵥ →
      ∃ (p : ℕ) (Ω : ℕ → Finset (Fin 4 → ZMod (towerSize L 2 p))) (ϱ : ℝ)
        (U : LevelField (Fin 4) (Fin 2) L 2 p) (α : ℝ),
        𝔭.volumeFloor L y + 1 ≤ p ∧
        IsMultiscaleGeometry L 1 Ω ∧ layer 1 Ω 0 = 1 ∧ (∃ y, layer 1 Ω y = 0) ∧
        (L : ℝ) ^ 𝔭.r₁' ≤ ϱ ∧
        (∀ j, 1 ≤ j → j < 1 → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j <
          ((SimpleGraph.addCayley (Set.range fun μ : Fin 4 ↦
            (Pi.single μ 1 : Fin 4 → ZMod (towerSize L 2 p)))).dist x y : ℝ)) ∧
        (List.finRange 4).Nodup ∧ (∀ μ, μ ∈ List.finRange 4) ∧
        0 ≤ α ∧ (L : ℝ) ^ 2 * α ≤ εᵥ ∧
        (∀ q : LatticePlaquette (Fin 4 → ZMod (towerSize L 2 p)) (Fin 4),
          ‖((plaquetteHolonomy (Pi.single · 1) U q : Matrix.specialUnitaryGroup (Fin 2) ℂ) :
            Matrix (Fin 2) (Fin 2) ℂ) - 1‖ ≤ α / layerScale L 1 Ω q.site ^ 2) ∧
        plaquetteHolonomy (Pi.single · 1) U ⟨0, 0, 1, by decide⟩ ≠ 1 := by
  obtain ⟨β, b, hβ, hb, hbβ, hbc⟩ := exists_basis_pauli_div_sqrt_two
  refine ⟨β, b, hβ, Matrix.tracePositiveLinearMap_mul_comm, hb, hbβ, hbc,
    fun L _ hL 𝔭 εᵥ y hεᵥ ↦ ?_⟩
  obtain ⟨Ω, U, α, hgeom, hl0, hy, hα, hαε, hU, hcurv⟩ :=
    exists_curved_field_blockOfOrigin hL hεᵥ 2 (𝔭.volumeFloor L y + 1) le_rfl (by omega)
  exact ⟨𝔭.volumeFloor L y + 1, Ω, (L : ℝ) ^ 𝔭.r₁', U, α, le_rfl, hgeom, hl0, hy, le_rfl,
    fun j h1 h2 ↦ absurd h2 (by omega), List.nodup_finRange 4, List.mem_finRange, hα, hαε, hU,
    hcurv⟩

end LatticeGauge

/-! ### Axiom guards -/

/-- info:
'LatticeGauge.exists_premises_tracelessHessian_of_pow_m₁'_le_witness' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.exists_premises_tracelessHessian_of_pow_m₁'_le_witness

/-- info:
'LatticeGauge.exists_premises_tracelessHessian_of_volumeFloor_witness' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.exists_premises_tracelessHessian_of_volumeFloor_witness
