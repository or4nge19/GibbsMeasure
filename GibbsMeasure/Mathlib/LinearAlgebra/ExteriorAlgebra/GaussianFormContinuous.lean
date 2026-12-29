/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.LinearAlgebra.ExteriorAlgebra.GaussianCompletion
public import GibbsMeasure.Mathlib.LinearAlgebra.ExteriorAlgebra.BlockCyclic

/-!
# The quadratic form of the even Grassmann algebra depends continuously on its matrix

The quadratic form `-ψ̄ D ψ` is linear in the matrix `D`, and the weighted even Grassmann algebra
of finitely many generators is a finite-dimensional normed algebra. This file owns:

* `ExteriorAlgebra.WeightedEven.continuous_gaussianFormEven`: `D ↦ -ψ̄ D ψ` is continuous from
  the matrices to the weighted even algebra, for every weight.
-/

@[expose] public section

open Module Finset

namespace ExteriorAlgebra.WeightedEven

variable {κ : Type*} [Fintype κ] [LinearOrder κ]

/-- **The quadratic form `-ψ̄ D ψ` is continuous in the matrix `D`**, as a map into the weighted
even Grassmann algebra: it is linear on a finite-dimensional space. -/
theorem continuous_gaussianFormEven (w : κ ×ₗ Fin 2 → ℝ) [Fact (∀ q, 0 < w q)] :
    Continuous (gaussianFormEven w :
      Matrix κ κ ℂ → WeightedEven (Pi.basisFun ℂ (κ ×ₗ Fin 2)) w) := by
  let G : Matrix κ κ ℂ →ₗ[ℂ] WeightedEven (Pi.basisFun ℂ (κ ×ₗ Fin 2)) w :=
    { toFun := gaussianFormEven w
      map_add' := fun D D' ↦ val_injective _ _ (by
        simp only [_root_.map_add (val (Pi.basisFun ℂ (κ ×ₗ Fin 2)) w), val_gaussianFormEven]
        exact gaussianForm_add D D')
      map_smul' := fun c D ↦ val_injective _ _ (by
        simp only [_root_.map_smul (val (Pi.basisFun ℂ (κ ×ₗ Fin 2)) w), val_gaussianFormEven,
          RingHom.id_apply]
        exact gaussianForm_smul c D) }
  exact G.continuous_of_finiteDimensional

end ExteriorAlgebra.WeightedEven

/-! ### Axiom guards -/

/-- info:
'ExteriorAlgebra.WeightedEven.continuous_gaussianFormEven'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ExteriorAlgebra.WeightedEven.continuous_gaussianFormEven
