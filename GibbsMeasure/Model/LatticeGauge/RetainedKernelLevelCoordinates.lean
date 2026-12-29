/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.RetainedKernelTransfer
public import GibbsMeasure.Model.LatticeGauge.BackgroundField.LevelLinear

/-!
# The real coordinates of the linearised averages at every level

The linearised averages of a field at every level of the tower (`levelLinearAverageC`, the
derivative at the flat field of the averages `levelLogC` whose retained rows are the constraint
family of a structure, `fderiv_structureLogC_zero_apply`) act in every real coordinate as the root
average of `K - i` steps over the level `i` (`Abelian.iterBlockAverage`, read through
`towerSize_eq_towerSize_towerSize_sub`) - `map_levelLinearAverageC`. So the constraint of the
multi-level kernel transfer (`iterBlockAverage_add_gradient_retainedKernelGauge_eq_zero`) is, in
every real coordinate, the linearised constraint of the structure on its retained bonds.

* `torusBlockAverage_linkTransport`, `iterBlockAverage_linkTransport_congr`: the root averages
  read through equal sides and equal depths.
-/

@[expose] public section

open Finset

namespace LatticeGauge

open Abelian

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {L N : ℕ} [NeZero L] [NeZero N]

omit [NeZero L] [NeZero N] in
/-- **The block average commutes with relabelling the side of the torus.** -/
theorem torusBlockAverage_linkTransport {M M' : ℕ} [NeZero M] [NeZero M'] (h : M = M')
    (X : LatticeLink (ι → ZMod (L * M)) ι → ℝ) :
    torusBlockAverage L M' (linkTransport (congrArg (L * ·) h) X) =
      linkTransport h (torusBlockAverage L M X) := by
  subst h
  rfl

/-- info:
'LatticeGauge.torusBlockAverage_linkTransport'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms torusBlockAverage_linkTransport

omit [NeZero L] [NeZero N] in
/-- The root averages read through equal depths. -/
theorem iterBlockAverage_linkTransport_congr {M N' m m' : ℕ} [NeZero N'] (h : m = m')
    (e : M = towerSize L N' m) (e' : M = towerSize L N' m') (X : LatticeLink (ι → ZMod M) ι → ℝ) :
    iterBlockAverage L N' m (linkTransport e X) =
      iterBlockAverage L N' m' (linkTransport e' X) := by
  subst h
  rfl

/-- info:
'LatticeGauge.iterBlockAverage_linkTransport_congr'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms iterBlockAverage_linkTransport_congr

/-- **The real coordinates of the linearised averages at every level** are the root averages of
`K - i` steps over the level `i`: for every C⋆-algebra `A`, real functional `φ` and field `h` on
the finest torus, `φ (Q^{K-i} h (c)) = Q_W^{(i)} (φ ∘ h) (c)`. -/
theorem map_levelLinearAverageC {A : Type*} [CStarAlgebra A] (φ : A →L[ℝ] ℝ) :
    ∀ (K : ℕ) (h : LatticeLink (ι → ZMod (towerSize L N K)) ι → A) (i : Fin (K + 1))
      (c : LatticeLink (ι → ZMod (towerSize L N i)) ι),
      φ (levelLinearAverageC A L N K h i c) =
        iterBlockAverage L (towerSize L N i) (K - i)
          (linkTransport (towerSize_eq_towerSize_towerSize_sub L N (Nat.le_of_lt_succ i.2))
            (fun l ↦ φ (h l))) c := by
  intro K
  induction K with
  | zero =>
    intro h i c
    induction i using Fin.lastCases with
    | last =>
      rw [levelLinearAverageC_last]
      rfl
    | cast j => exact j.elim0
  | succ K ih =>
    intro h i c
    induction i using Fin.lastCases with
    | last =>
      rw [levelLinearAverageC_last]
      change φ (h c) = iterBlockAverage L (towerSize L N (K + 1)) (K + 1 - (K + 1))
        (linkTransport (towerSize_eq_towerSize_towerSize_sub L N le_rfl) (fun l ↦ φ (h l))) c
      rw [iterBlockAverage_linkTransport_congr (Nat.sub_self (K + 1))
        (towerSize_eq_towerSize_towerSize_sub L N le_rfl) rfl]
      rfl
    | cast j =>
      have hj : (j : ℕ) ≤ K := Nat.le_of_lt_succ j.2
      have hk : K + 1 - (j : ℕ) = K - j + 1 := by omega
      rw [levelLinearAverageC_succ_castSucc, ih]
      have hY : (fun l ↦ φ (linearAverageC L (towerSize L N K) h l)) =
          torusBlockAverage L (towerSize L N K) (fun l ↦ φ (h l)) :=
        funext fun l ↦ map_linearAverageC φ h l
      rw [hY]
      have e'' : towerSize L N (K + 1) = towerSize L (towerSize L N j) (K - j + 1) :=
        (towerSize_eq_towerSize_towerSize_sub L N (Nat.le_succ_of_le hj)).trans (by rw [hk])
      have h1 := iterBlockAverage_linkTransport_congr (N' := towerSize L N j) hk
        (towerSize_eq_towerSize_towerSize_sub L N (Nat.le_succ_of_le hj)) e'' (fun l ↦ φ (h l))
      have h2 := torusBlockAverage_linkTransport (L := L)
        (towerSize_eq_towerSize_towerSize_sub L N hj) (fun l ↦ φ (h l))
      refine Eq.trans ?_ (congrFun h1 c).symm
      change _ = iterBlockAverage L (towerSize L N j) (K - j)
        (torusBlockAverage L (towerSize L (towerSize L N j) (K - j))
          (linkTransport (congrArg (L * ·) (towerSize_eq_towerSize_towerSize_sub L N hj))
            (fun l ↦ φ (h l)))) c
      rw [h2]

/-- info:
'LatticeGauge.map_levelLinearAverageC'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms map_levelLinearAverageC

end LatticeGauge
