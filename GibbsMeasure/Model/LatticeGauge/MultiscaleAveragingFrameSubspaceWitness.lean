/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.MultiscaleAveragingFrameSubspace
public import GibbsMeasure.Model.LatticeGauge.PlaquetteDivergenceColourWitness
public import GibbsMeasure.Mathlib.Analysis.CStarAlgebra.Unitary.AdjointColourConjRep

/-!
# The averaging frames of the colour of `su(2)` at a curved background

A witness for `MultiscaleAveragingFrameSubspace` at the proper subspace
`𝔤 = su(2) ≠ selfAdjoint` of `Matrix (Fin 2) (Fin 2) ℂ`, the Pauli basis and `τ = re tr / 2`:

* `exists_curved_pauli_restrict_conjRep_plaquetteHolonomy_ne_one`: `τ` is a trace, the Pauli
  basis is `τ`-orthonormal, and on every torus `(ℤ/M)^ι`, `M ≥ 2`, with two directions, at every
  scale `α > 0`, there is a `U(2)` field whose plaquettes are within `α ℓ(p)⁻²` of `1` and whose
  colour field on `su(2)` (the colour of the conjugation representation) has a plaquette
  holonomy `≠ 1`.
-/

@[expose] public section

open Finset
open scoped Matrix.Norms.L2Operator

namespace LatticeGauge.Multiscale

variable {ι : Type*} [LinearOrder ι] [Fintype ι]

/-- **Joint witness at `su(2)`** of the hypotheses of
`exists_isUniformAveragingFrame_contourFrame_subrepresentation` read at one field, and of
`norm_plaquetteHolonomy_toEuclideanUnitary_restrict_conjRep_sub_one_le`. Exercises: (i) PREMISE
SATISFIABILITY (the trace, the orthonormality of the Pauli basis, `su(2)` invariant under every
unitary, and the plaquette bound at every scale `α > 0`), (ii) a PROPER subspace
(`su(2) ≠ selfAdjoint`) and (iii) NON-DEGENERACY: the colour field of `su(2)` has a plaquette
holonomy `≠ 1`. The geometric premises are those of
`exists_curved_tracelessAdjointColour_plaquetteDivergence_le`. -/
theorem exists_curved_pauli_restrict_conjRep_plaquetteHolonomy_ne_one {M : ℕ} [NeZero M]
    (hM : 2 ≤ M) {μ₀ ν₀ : ι} (hμν : μ₀ < ν₀) {L k : ℕ} (hL : 1 ≤ L)
    {Ω : ℕ → Finset (ι → ZMod M)} {ϱ : ℝ} (hΩ : ∀ j, 1 ≤ j → j < k → Ω (j + 1) ⊆ Ω j)
    (hsep : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j <
      (SimpleGraph.addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod M))).dist x y)
    (hϱ : 2 * (L : ℝ) ≤ ϱ) {α : ℝ} (hα : 0 < α) :
    let τ : Matrix (Fin 2) (Fin 2) ℂ →L[ℝ] ℝ :=
      (1 / 2 : ℝ) • (Complex.reCLM ∘L (traceCLM (Fin 2)).restrictScalars ℝ)
    Matrix.tracelessSelfAdjoint (Fin 2) ≠ selfAdjoint.submodule ℝ (Matrix (Fin 2) (Fin 2) ℂ) ∧
    (∀ x y, τ (x * y) = τ (y * x)) ∧
    (∀ a a', τ ((Matrix.pauliTracelessBasis a : Matrix (Fin 2) (Fin 2) ℂ) *
      Matrix.pauliTracelessBasis a') = if a = a' then 1 else 0) ∧
    ∀ (hτ : ∀ x y, τ (x * y) = τ (y * x))
      (hb : ∀ a a', τ ((Matrix.pauliTracelessBasis a : Matrix (Fin 2) (Fin 2) ℂ) *
        Matrix.pauliTracelessBasis a') = if a = a' then 1 else 0),
    ∃ W : LatticeLink (ι → ZMod M) ι → unitary (Matrix (Fin 2) (Fin 2) ℂ),
      (∀ p : LatticePlaquette (ι → ZMod M) ι,
        ‖((plaquetteHolonomy (Pi.single · 1) W p : unitary (Matrix (Fin 2) (Fin 2) ℂ)) :
          Matrix (Fin 2) (Fin 2) ℂ) - 1‖ ≤ α / layerScale L k Ω p.site ^ 2) ∧
      plaquetteHolonomy (Pi.single · 1) (fun l ↦ ((Unitary.conjRep ℝ
        (Matrix (Fin 2) (Fin 2) ℂ)).subrepresentation (Matrix.tracelessSelfAdjoint (Fin 2))
          Submodule.IsUnitaryConjInvariant.le_comap).toEuclideanUnitary Matrix.pauliTracelessBasis
        (fun u ↦ Unitary.transpose_toMatrix_restrict_conjRep_mul_self hτ hb
          (Submodule.IsUnitaryConjInvariant.le_comap u)) (W l)) ⟨0, μ₀, ν₀, hμν⟩ ≠ 1 := by
  intro τ
  refine ⟨?_, fun x y ↦ ?_, fun a a' ↦ ?_, fun hτ hb ↦ ?_⟩
  · intro h
    have h1 : (1 : Matrix (Fin 2) (Fin 2) ℂ) ∈ Matrix.tracelessSelfAdjoint (Fin 2) := by
      rw [h]
      exact IsSelfAdjoint.one _
    have h2 := h1.2
    simp at h2
  · simp [τ, traceCLM_apply, Matrix.trace_mul_comm x y]
  · have hτx : ∀ x, τ x = (1 / 2 : ℝ) * (Matrix.trace x).re := fun x ↦ by
      simp [τ, traceCLM_apply]
    rw [hτx, trace_coe_pauliTracelessBasis_mul]
    split_ifs <;> norm_num
  · obtain ⟨W, hp, -, hne, -⟩ := exists_curved_tracelessAdjointColour_plaquetteDivergence_le
      (ι := ι) hM hμν hL hΩ hsep hϱ hα
    refine ⟨W, hp, ?_⟩
    have hV : ∀ l, ((Unitary.conjRep ℝ
        (Matrix (Fin 2) (Fin 2) ℂ)).subrepresentation (Matrix.tracelessSelfAdjoint (Fin 2))
          Submodule.IsUnitaryConjInvariant.le_comap).toEuclideanUnitary Matrix.pauliTracelessBasis
        (fun u ↦ Unitary.transpose_toMatrix_restrict_conjRep_mul_self hτ hb
          (Submodule.IsUnitaryConjInvariant.le_comap u)) (W l) =
        Matrix.tracelessAdjointColour Matrix.pauliTracelessBasis trace_coe_pauliTracelessBasis_mul
          (two_ne_zero : (2 : ℂ) ≠ 0) (W l) := fun l ↦
      (DFunLike.congr_fun (Matrix.tracelessAdjointColour_eq_toEuclideanUnitary
        Matrix.pauliTracelessBasis trace_coe_pauliTracelessBasis_mul
        (two_ne_zero : (2 : ℂ) ≠ 0)) (W l)).symm
    simp only [hV]
    exact hne

end LatticeGauge.Multiscale
