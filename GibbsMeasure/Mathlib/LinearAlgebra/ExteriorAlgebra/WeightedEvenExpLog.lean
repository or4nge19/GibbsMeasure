/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.LinearAlgebra.ExteriorAlgebra.WeightedEvenExp
public import GibbsMeasure.Mathlib.LinearAlgebra.ExteriorAlgebra.GaussianCompletion
public import GibbsMeasure.Mathlib.Analysis.Normed.Algebra.SeriesLogNilpotentExp

/-!
# The logarithm of the even Grassmann algebra inverts its exponential

In the even part of a finite Grassmann algebra (`WeightedEven`), an element minus its scalar part
is nilpotent. Hence the logarithmic series at an element with scalar part `1` is a finite sum, and
it is a logarithm: its exponential is the element. No condition on the norm of the element is
needed. This file owns:

* `ExteriorAlgebra.algebraMapInv_gaussianForm`: the quadratic form `-ψ̄ D ψ` has no scalar part;
* `ExteriorAlgebra.WeightedEven.exp_seriesLog_of_algebraMapInv_eq_one`: `exp (log a) = a` for
  EVERY `a` of the weighted even algebra with scalar part `1`;
* `ExteriorAlgebra.WeightedEven.seriesLog_exp_of_algebraMapInv_eq_zero`: `log (exp x) = x` for
  every `x` without scalar part;
* `ExteriorAlgebra.WeightedEven.exp_seriesLog_one_add_gaussianFormEven`,
  `ExteriorAlgebra.WeightedEven.seriesLog_exp_gaussianFormEven`: the two identities at
  `1 - ψ̄ D ψ` and at `-ψ̄ D ψ`, for every matrix `D` and every weight.

Not in this file: an element whose scalar part is not `1` (divide by the scalar part first), and
`log (exp x) = x` for an `x` with a nonzero scalar part.
-/

@[expose] public section

open Module Finset

namespace ExteriorAlgebra

/-- **The quadratic form `-ψ̄ D ψ` has no scalar part**: it is homogeneous of degree two. -/
theorem algebraMapInv_gaussianForm {R κ : Type*} [CommRing R] [Fintype κ] [LinearOrder κ]
    (D : Matrix κ κ R) : algebraMapInv (gaussianForm D) = 0 := by
  rw [← repr_empty_eq_algebraMapInv (Pi.basisFun R (κ ×ₗ Fin 2))]
  exact basis_repr_eq_zero_of_mem_exteriorPower (Pi.basisFun R (κ ×ₗ Fin 2))
    (gaussianForm_mem_exteriorPower D) (by simp)

namespace WeightedEven

section General

variable {M I : Type*} [AddCommGroup M] [Module ℂ M] [Fintype I] [LinearOrder I]

/-- **The exponential of the logarithm of an even element with scalar part `1`**: for every
element `a` of the weighted even algebra whose scalar part is `1`, the exponential of the
logarithmic series at `a` (a finite sum here) is `a`. No condition on the norm of `a - 1`. -/
theorem exp_seriesLog_of_algebraMapInv_eq_one (b : Basis I ℂ M) (w : I → ℝ)
    [Fact (∀ i, 0 < w i)] {a : WeightedEven b w} (ha : algebraMapInv (val b w a) = 1) :
    NormedSpace.exp (NormedSpace.seriesLog ℂ a) = a := by
  have hnil := isNilpotent_val_sub_algebraMap b w a
  rw [ha, map_one] at hnil
  obtain ⟨K, hK⟩ := hnil
  have hK' : (a - 1) ^ K = 0 := by
    apply val_injective b w
    rw [map_pow, map_sub, map_one, map_zero]
    exact hK
  exact NormedSpace.exp_seriesLog_of_pow_eq_zero ℂ hK'

/-- **The logarithm of the exponential of an even element without scalar part**: for every
element `x` of the weighted even algebra whose scalar part is `0`, the logarithmic series at
`exp x` (a finite sum here) is `x`. No condition on the norm of `x`. -/
theorem seriesLog_exp_of_algebraMapInv_eq_zero (b : Basis I ℂ M) (w : I → ℝ)
    [Fact (∀ i, 0 < w i)] {x : WeightedEven b w} (hx : algebraMapInv (val b w x) = 0) :
    NormedSpace.seriesLog ℂ (NormedSpace.exp x) = x := by
  have hnil := isNilpotent_val_sub_algebraMap b w x
  rw [hx, map_zero, sub_zero] at hnil
  obtain ⟨K, hK⟩ := hnil
  have hK' : x ^ K = 0 := by
    apply val_injective b w
    rw [map_pow, map_zero]
    exact hK
  exact NormedSpace.seriesLog_exp_of_isNilpotent ℂ ⟨K, hK'⟩

end General

section Gaussian

variable {κ : Type*} [Fintype κ] [LinearOrder κ]

/-- **The two logarithm identities at an explicit element**: `1 - ψ̄ D ψ` has scalar part `1`
and the degree-two part `-ψ̄ D ψ`, and `exp (log (1 - ψ̄ D ψ)) = 1 - ψ̄ D ψ`, for every matrix
`D` and every weight. -/
theorem exp_seriesLog_one_add_gaussianFormEven (w : κ ×ₗ Fin 2 → ℝ) [Fact (∀ q, 0 < w q)]
    (D : Matrix κ κ ℂ) :
    NormedSpace.exp (NormedSpace.seriesLog ℂ (1 + gaussianFormEven w D)) =
      1 + gaussianFormEven w D :=
  exp_seriesLog_of_algebraMapInv_eq_one _ w (by
    rw [map_add, map_one, val_gaussianFormEven, map_add, map_one, algebraMapInv_gaussianForm,
      add_zero])

/-- `log (exp (-ψ̄ D ψ)) = -ψ̄ D ψ` for every matrix `D` and every weight. -/
theorem seriesLog_exp_gaussianFormEven (w : κ ×ₗ Fin 2 → ℝ) [Fact (∀ q, 0 < w q)]
    (D : Matrix κ κ ℂ) :
    NormedSpace.seriesLog ℂ (NormedSpace.exp (gaussianFormEven w D)) = gaussianFormEven w D :=
  seriesLog_exp_of_algebraMapInv_eq_zero _ w (by
    rw [val_gaussianFormEven, algebraMapInv_gaussianForm])

/-- A compiled instance in the Grassmann algebra of two generators: `exp (log (1 - ψ̄ ψ)) =
1 - ψ̄ ψ`. -/
example : NormedSpace.exp (NormedSpace.seriesLog ℂ
    (1 + gaussianFormEven 1 (1 : Matrix (Fin 1) (Fin 1) ℂ))) =
    1 + gaussianFormEven 1 (1 : Matrix (Fin 1) (Fin 1) ℂ) :=
  exp_seriesLog_one_add_gaussianFormEven 1 1

end Gaussian

end WeightedEven

end ExteriorAlgebra

/-! ### Axiom guards -/

/-- info:
'ExteriorAlgebra.algebraMapInv_gaussianForm'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ExteriorAlgebra.algebraMapInv_gaussianForm

/-- info:
'ExteriorAlgebra.WeightedEven.exp_seriesLog_of_algebraMapInv_eq_one'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ExteriorAlgebra.WeightedEven.exp_seriesLog_of_algebraMapInv_eq_one

/-- info:
'ExteriorAlgebra.WeightedEven.seriesLog_exp_of_algebraMapInv_eq_zero'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ExteriorAlgebra.WeightedEven.seriesLog_exp_of_algebraMapInv_eq_zero

/-- info:
'ExteriorAlgebra.WeightedEven.exp_seriesLog_one_add_gaussianFormEven'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ExteriorAlgebra.WeightedEven.exp_seriesLog_one_add_gaussianFormEven

/-- info:
'ExteriorAlgebra.WeightedEven.seriesLog_exp_gaussianFormEven'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ExteriorAlgebra.WeightedEven.seriesLog_exp_gaussianFormEven
