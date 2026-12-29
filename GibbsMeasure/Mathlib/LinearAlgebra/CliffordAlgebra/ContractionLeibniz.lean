/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.LinearAlgebra.CliffordAlgebra.Contraction

/-!
# The left contraction is a graded derivation

The left contraction `contractLeft d` of a Clifford algebra by a linear functional `d` obeys the
graded Leibniz rule with respect to the grade involution,
`d⌋(a * b) = (d⌋a) * b + involute a * (d⌋b)` (`CliffordAlgebra.contractLeft_mul`), and
anticommutes with the grade involution (`CliffordAlgebra.involute_contractLeft`). No hypothesis
on the quadratic form: Mathlib's `CliffordAlgebra.contractLeft_ι_mul` is the case `a = ι Q m`.

## Searches

Pinned Mathlib (`Mathlib/LinearAlgebra/CliffordAlgebra/Contraction.lean`) has
`contractLeft_ι_mul`, `contractLeft_algebraMap_mul`, `contractLeft_contractLeft`,
`contractLeft_comm`; a declaration search there and on Mathlib master for `contractLeft_mul`
and for `contractLeft` with `involute` finds no hit; the open pull requests of Mathlib found by
the searches `contractLeft`, `CliffordAlgebra`, `ExteriorAlgebra` do not state it. In this
library `ExteriorAlgebra.contractLeft_ι_mul_ι_mul` and `ExteriorAlgebra.contractLeft_quadratic_mul`
are the case of a product of two generators and of a quadratic element.

## References

* D. Grinberg, *The Clifford algebra and the Chevalley map - a computational approach*, 2016,
  Theorems 6-8 (the contraction by a functional).
-/

@[expose] public section

namespace CliffordAlgebra

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] {Q : QuadraticForm R M}
  (d : Module.Dual R M)

/-- **The graded Leibniz rule for the left contraction**:
`d⌋(a * b) = (d⌋a) * b + involute a * (d⌋b)`. -/
theorem contractLeft_mul (a b : CliffordAlgebra Q) :
    contractLeft d (a * b) = contractLeft d a * b + involute a * contractLeft d b := by
  induction a using CliffordAlgebra.left_induction generalizing b with
  | algebraMap r =>
    rw [contractLeft_algebraMap_mul, contractLeft_algebraMap, zero_mul, zero_add,
      AlgHom.commutes]
  | add x y hx hy =>
    simp only [add_mul, map_add, hx, hy]
    abel
  | ι_mul x m hx =>
    have h1 : contractLeft d (ι Q m * x * b) =
        d m • (x * b) - ι Q m * contractLeft d (x * b) := by
      rw [mul_assoc, contractLeft_ι_mul]
    have h2 : involute (ι Q m * x) = -(ι Q m * involute x) := by
      rw [map_mul, involute_ι, neg_mul]
    rw [h1, hx, contractLeft_ι_mul, h2]
    simp only [sub_mul, smul_mul_assoc, mul_add, mul_assoc, neg_mul]
    abel

/-- **The left contraction anticommutes with the grade involution**:
`involute (d⌋a) = -(d⌋(involute a))`. -/
theorem involute_contractLeft (a : CliffordAlgebra Q) :
    involute (contractLeft d a) = -contractLeft d (involute a) := by
  induction a using CliffordAlgebra.left_induction with
  | algebraMap r =>
    rw [contractLeft_algebraMap, map_zero, AlgHom.commutes, contractLeft_algebraMap, neg_zero]
  | add x y hx hy =>
    simp only [map_add, hx, hy, neg_add]
  | ι_mul x m hx =>
    have h2 : involute (ι Q m * x) = -(ι Q m * involute x) := by
      rw [map_mul, involute_ι, neg_mul]
    have h3 : involute (ι Q m * contractLeft d x) =
        ι Q m * contractLeft d (involute x) := by
      rw [map_mul, involute_ι, hx, neg_mul_neg]
    rw [contractLeft_ι_mul, map_sub, map_smul, h3, h2, map_neg, contractLeft_ι_mul, neg_neg]

end CliffordAlgebra

/-! ### Axiom guards -/

/-- info:
'CliffordAlgebra.contractLeft_mul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms CliffordAlgebra.contractLeft_mul

/-- info:
'CliffordAlgebra.involute_contractLeft' depends on axioms: [propext, Classical.choice,
Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms CliffordAlgebra.involute_contractLeft
