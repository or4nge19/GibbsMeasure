/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.MeasureTheory.Group.Arithmetic

/-!
# The matrix inverse is measurable

Over a topological field whose Borel σ-algebra is second countable and on which the inversion is
measurable, `A ↦ A⁻¹ = (det A)⁻¹ • adj A` (`Matrix.inv_def`, the junk value `0` off the invertible
matrices) is a measurable function of the matrix: the determinant and the adjugate are continuous.

* `Measurable.matrix_inv`, `Matrix.measurable_inv`.

## Searches

No measurability statement for `Matrix.inv` or `Ring.inverse` in pinned Mathlib, Mathlib master
`upstream-master-20261111` (declaration search for `matrix_inv`, `measurable_inv`, `inverse` in
`Mathlib/MeasureTheory`, `Mathlib/Analysis/Matrix`, `Mathlib/Topology/Instances/Matrix.lean`) or
open pull requests (search `measurable matrix inverse`, `Measurable Ring.inverse`). Corrected: the
carrier already had the complex `Ring.inverse` form `Measurable.matrix_ringInverse`
(`Parametrix/PolymerMeasurable.lean`, the same determinant-adjugate mechanism; an earlier version
of this section said the carrier worktrees had none). It is now the corollary of
`Measurable.matrix_inv` at `ℂ`.
-/

@[expose] public section

variable {n 𝕜 α : Type*} [Fintype n] [DecidableEq n] [Field 𝕜] [TopologicalSpace 𝕜]
  [IsTopologicalRing 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜] [SecondCountableTopology 𝕜]
  [MeasurableInv 𝕜] [MeasurableSpace α]

/-- **The inverse of a measurable family of matrices is measurable** (`A⁻¹ = (det A)⁻¹ • adj A`,
with the junk value `0` where `det A = 0`). -/
theorem Measurable.matrix_inv {f : α → Matrix n n 𝕜} (hf : Measurable f) :
    Measurable fun a ↦ (f a)⁻¹ := by
  have hdet : Measurable fun a ↦ (f a).det :=
    (continuous_id.matrix_det : Continuous fun A : Matrix n n 𝕜 ↦ A.det).measurable.comp hf
  have hadj : Measurable fun a ↦ (f a).adjugate :=
    (continuous_id.matrix_adjugate :
      Continuous fun A : Matrix n n 𝕜 ↦ A.adjugate).measurable.comp hf
  refine Matrix.measurable_iff.2 fun i j ↦ ?_
  have h : (fun a ↦ (f a)⁻¹ i j) = fun a ↦ ((f a).det)⁻¹ * (f a).adjugate i j := by
    funext a
    rw [Matrix.inv_def, Ring.inverse_eq_inv', Matrix.smul_apply, smul_eq_mul]
  rw [h]
  exact hdet.inv.mul hadj.eval_matrix

/-- **The matrix inverse is measurable.** -/
theorem Matrix.measurable_inv : Measurable fun A : Matrix n n 𝕜 ↦ A⁻¹ :=
  measurable_id.matrix_inv

/-- info:
'Measurable.matrix_inv'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Measurable.matrix_inv

/-- info:
'Matrix.measurable_inv'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Matrix.measurable_inv
