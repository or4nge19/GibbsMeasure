/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.HolomorphicActionTaylorTwo
public import GibbsMeasure.Model.LatticeGauge.MultiscaleLevelBoundWitness
public import GibbsMeasure.Mathlib.Analysis.CStarAlgebra.TraceNorm

/-!
# A curved joint witness of the Taylor bound of order two of the Wilson action

* `norm_weightedWilsonActionC_sub_taylor_two_curved_witness`: the premises and the conclusion of
  `norm_weightedWilsonActionC_sub_taylor_two_le` at a curved background of `2 × 2` unitaries with
  small plaquettes, a field with non-commuting values on two links of a plaquette and the matrix
  trace as a positive functional.
-/

@[expose] public section

open scoped ComplexOrder

namespace LatticeGauge

variable {ι : Type*} [LinearOrder ι]

open scoped _root_.Matrix.Norms.L2Operator MatrixOrder in
/-- **Joint witness of `norm_weightedWilsonActionC_sub_taylor_two_le` at a curved background with
a non-commuting field**: for directions `μ₀ < ν₀`, a site `x₀` and `η > 0` there are a background
`U` of `2 × 2` unitaries with every plaquette within `η` of `1` and no flat plaquette in the
directions `μ₀, ν₀`, and a field `Z` with `Z(x₀, μ₀) Z(x₀, ν₀) ≠ Z(x₀, ν₀) Z(x₀, μ₀)`, such that at
`τ` the matrix trace as a positive functional the premises of the bound hold (`τ` tracial,
`τ 1 ≠ 0`) and so does its conclusion. Exercises: (i) premise satisfiability, in the small-field
regime; (iii) a curved background and non-commuting values of the field, in the same example. -/
theorem norm_weightedWilsonActionC_sub_taylor_two_curved_witness [Fintype ι] {X : Type*}
    [AddCommGroup X] [Fintype X] (e : ι → X) {μ₀ ν₀ : ι} (hμν : μ₀ < ν₀) (x₀ : X) {η : ℝ}
    (hη : 0 < η) :
    ∃ (U : LatticeLink X ι → unitary (Matrix (Fin 2) (Fin 2) ℂ))
      (Z : LatticeLink X ι → Matrix (Fin 2) (Fin 2) ℂ),
      (∀ p : LatticePlaquette X ι,
        ‖((plaquetteHolonomy e U p : unitary _) : Matrix (Fin 2) (Fin 2) ℂ) - 1‖ ≤ η) ∧
      (∀ x : X, plaquetteHolonomy e U ⟨x, μ₀, ν₀, hμν⟩ ≠ 1) ∧
      Z ⟨x₀, μ₀⟩ * Z ⟨x₀, ν₀⟩ ≠ Z ⟨x₀, ν₀⟩ * Z ⟨x₀, μ₀⟩ ∧
      ∀ τ : Matrix (Fin 2) (Fin 2) ℂ →L[ℂ] ℂ,
        τ = (PositiveContinuousLinearMap.ofClass (Matrix.tracePositiveLinearMap (Fin 2) ℂ ℂ) :
          Matrix (Fin 2) (Fin 2) ℂ →L[ℂ] ℂ) →
        (∀ a b, τ (a * b) = τ (b * a)) ∧ τ 1 ≠ 0 ∧
        ‖weightedWilsonActionC e τ (fun _ ↦ 1) U Z - weightedWilsonActionC e τ (fun _ ↦ 1) U 0 -
            fderiv ℂ (weightedWilsonActionC e τ (fun _ ↦ 1) U) 0 Z -
            (1 / 2 : ℂ) * fderiv ℂ (fderiv ℂ (weightedWilsonActionC e τ (fun _ ↦ 1) U)) 0 Z Z‖ ≤
          ‖τ‖ * ∑ p, (‖(covPathGens e U Z p.site (squareWord p)).sum‖ *
              ((covPathGens e U Z p.site (squareWord p)).map (‖·‖)).sum ^ 2 +
            ‖((plaquetteHolonomy e U p : unitary _) : Matrix (Fin 2) (Fin 2) ℂ) - 1‖ *
              ((covPathGens e U Z p.site (squareWord p)).map (‖·‖)).sum ^ 3 +
            ((covPathGens e U Z p.site (squareWord p)).map (‖·‖)).sum ^ 4 *
              Real.exp ((covPathGens e U Z p.site (squareWord p)).map (‖·‖)).sum) := by
  classical
  obtain ⟨U, hU1, -, hU3⟩ := exists_const_plaquetteHolonomy_le_and_ne e hμν hη
  obtain ⟨_τ, -, -, a, b, hab⟩ := exists_trace_matrix_fin_two_witness
  have hne : (⟨x₀, ν₀⟩ : LatticeLink X ι) ≠ ⟨x₀, μ₀⟩ :=
    fun h ↦ hμν.ne' (congrArg LatticeLink.dir h)
  refine ⟨U, Pi.single ⟨x₀, μ₀⟩ a + Pi.single ⟨x₀, ν₀⟩ b, hU1, hU3, ?_, fun τ hτe ↦ ?_⟩
  · simp only [Pi.add_apply, Pi.single_eq_same, Pi.single_eq_of_ne hne,
      Pi.single_eq_of_ne hne.symm, add_zero, zero_add]
    exact hab
  · subst hτe
    have hτ : ∀ x y : Matrix (Fin 2) (Fin 2) ℂ,
        (PositiveContinuousLinearMap.ofClass (Matrix.tracePositiveLinearMap (Fin 2) ℂ ℂ) :
          Matrix (Fin 2) (Fin 2) ℂ →L[ℂ] ℂ) (x * y) =
        (PositiveContinuousLinearMap.ofClass (Matrix.tracePositiveLinearMap (Fin 2) ℂ ℂ) :
          Matrix (Fin 2) (Fin 2) ℂ →L[ℂ] ℂ) (y * x) :=
      fun x y ↦ Matrix.tracePositiveLinearMap_mul_comm x y
    have h1 : (PositiveContinuousLinearMap.ofClass (Matrix.tracePositiveLinearMap (Fin 2) ℂ ℂ) :
        Matrix (Fin 2) (Fin 2) ℂ →L[ℂ] ℂ) 1 ≠ 0 := by
      change Matrix.trace (1 : Matrix (Fin 2) (Fin 2) ℂ) ≠ 0
      rw [Matrix.trace_one, Fintype.card_fin]
      norm_num
    exact ⟨hτ, h1, norm_weightedWilsonActionC_sub_taylor_two_le e U _ hτ _⟩

/-! ### Axiom guards -/

/-- info: 'LatticeGauge.norm_weightedWilsonActionC_sub_taylor_two_curved_witness' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms norm_weightedWilsonActionC_sub_taylor_two_curved_witness

end LatticeGauge
