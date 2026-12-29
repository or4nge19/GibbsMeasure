/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.BlockSumAverageInvariant
public import GibbsMeasure.Model.LatticeGauge.StepAverageTraceless

/-!
# Colour subspaces of the block-sum average

The self-adjoint and traceless self-adjoint instances of the tower membership condition
hold for arbitrary contour families, unitary backgrounds and natural levels.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

namespace LatticeGauge

variable {ι n : Type*} [Fintype ι] [LinearOrder ι] [Fintype n] [DecidableEq n]
  (F : (ι → ℤ) → Finset (List (ι × Bool))) {L M N K : ℕ}

/-- The root derivative and its contour correction are both traceless. -/
theorem stepBlockSumAverage_mem_tracelessSelfAdjoint
    (V : LatticeLink (ι → ZMod (L * M)) ι → unitary (Matrix n n ℂ))
    {Y : LatticeLink (ι → ZMod (L * M)) ι → selfAdjoint (Matrix n n ℂ)}
    (hY : ∀ l, (Y l : Matrix n n ℂ) ∈ Matrix.tracelessSelfAdjoint n)
    (c : LatticeLink (ι → ZMod M) ι) :
    (stepBlockSumAverage F V Y c : Matrix n n ℂ) ∈ Matrix.tracelessSelfAdjoint n :=
  stepBlockSumAverage_mem F (fun _ _ ↦ Submodule.IsUnitaryConjInvariant.le_comap _)
    (fun _ ↦ Submodule.IsUnitaryConjInvariant.le_comap _) hY c
    (stepAverageDeriv_mem_tracelessSelfAdjoint V hY c)

/-- The traceless colour condition for the entire tower, without a small-field restriction. -/
theorem towerBlockSumAverage_mem_tracelessSelfAdjoint
    (W : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary (Matrix n n ℂ))
    (i : ℕ) (Y : FineField ι (Matrix n n ℂ) L N K)
    (hY : ∀ l, (Y l : Matrix n n ℂ) ∈ Matrix.tracelessSelfAdjoint n)
    (c : LatticeLink (ι → ZMod (towerSize L N i)) ι) :
    (towerBlockSumAverage F W i Y c : Matrix n n ℂ) ∈ Matrix.tracelessSelfAdjoint n :=
  towerBlockSumAverage_mem_of_step F W
    (fun _ _ _ hZ ↦ stepBlockSumAverage_mem_tracelessSelfAdjoint F _ hZ) i hY c

omit [Fintype n] [DecidableEq n] in
example {A : Type*} [CStarAlgebra A]
    (W : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) :
    ∀ i Y, (∀ l, (Y l : A) ∈ selfAdjoint.submodule ℝ A) →
      ∀ c, (towerBlockSumAverage F W i Y c : A) ∈ selfAdjoint.submodule ℝ A :=
  fun i Y _ ↦ towerBlockSumAverage_mem_selfAdjoint F W i Y

end LatticeGauge

/-- info:
'LatticeGauge.stepAverageDeriv_mem_tracelessSelfAdjoint'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.stepAverageDeriv_mem_tracelessSelfAdjoint

/-- info:
'LatticeGauge.stepBlockSumAverage_mem_tracelessSelfAdjoint'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.stepBlockSumAverage_mem_tracelessSelfAdjoint

/-- info:
'LatticeGauge.towerBlockSumAverage_mem_tracelessSelfAdjoint'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.towerBlockSumAverage_mem_tracelessSelfAdjoint

/-- info:
'LatticeGauge.towerBlockSumAverage_mem_selfAdjoint'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.towerBlockSumAverage_mem_selfAdjoint
