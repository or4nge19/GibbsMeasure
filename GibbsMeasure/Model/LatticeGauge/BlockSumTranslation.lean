/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.TowerTranslation
public import GibbsMeasure.Model.LatticeGauge.BlockSumAverage

/-!
# Translation covariance of the linearised transports and the block-sum pieces

Translating the background and the direction of a linearised object on the torus translates the
object (`fieldShift`, `fineShift`). The following read only the transports along paths and
contours, so the statements hold for every choice of contours and read no averaging map:

* path objects, on any commutative additive group of sites: `stepTarget_add`, `pathEnd_add`,
  `stepTransport_fieldShift`, `stepTransportDeriv_fieldShift`, `pathHolonomyDeriv_fieldShift`;
* the gauge directions `D` (`gaugeDirection_fieldShift`), the contour potential `Λ`
  (`stepContourPotential_fieldShift`) and the average of gauge functions `Q'`
  (`stepGaugeAverage_fieldShift`) of one blocking step;
* the coarse correction `D(V̄) Λ(V)` of the block-sum average at ANY coarse field `V̄`
  (`gaugeDirection_stepContourPotential_fieldShift`): the correction is covariant whatever average
  `V̄` is, so a corrected average `q - D(V̄) Λ` is covariant as soon as its `q` and `V̄` are.

On the DEFAULT map (the double-contour block average of CMP 109 (0.4): `q = stepAverageDeriv`,
`V̄ = torusBlockAverageMap`, the level backgrounds `levelFieldN`), whose `q` and `V̄` are covariant
(`stepAverageDeriv_fieldShift`, `torusBlockAverageMap_fieldShift`, `levelFieldN_fieldShift`):

* `stepBlockSumAverage_fieldShift`: one step of `Q^B`;
* `towerBlockSumAverage_fieldShift`, `towerGaugeAverage_fieldShift`: `Q^B_j` and `Q'_j` along the
  tower, for a translation of level `i ≤ j`, by decreasing induction on `j`.
-/

@[expose] public section

namespace LatticeGauge

section Path

variable {X ι A : Type*} [AddCommGroup X] [CStarAlgebra A] (e : ι → X)

/-- **A step commutes with translation**: `stepTarget e x s + t = stepTarget e (x + t) s`. -/
theorem stepTarget_add (x t : X) (s : ι × Bool) :
    stepTarget e x s + t = stepTarget e (x + t) s := by
  obtain ⟨μ, _ | _⟩ := s
  · simp only [stepTarget, Bool.false_eq_true, ite_false]
    abel
  · simp only [stepTarget, ite_true]
    abel

/-- **The end of a translated path is the translated end.** -/
theorem pathEnd_add (x t : X) (w : List (ι × Bool)) :
    pathEnd e (x + t) w = pathEnd e x w + t := by
  rw [pathEnd_eq_add_sum, pathEnd_eq_add_sum, add_right_comm]

/-- **One step transport of a translated field** is the transport from the translated site. -/
theorem stepTransport_fieldShift {G : Type*} [Group G] (U : LatticeLink X ι → G) (t x : X)
    (s : ι × Bool) : stepTransport e (fieldShift t U) x s = stepTransport e U (x + t) s := by
  obtain ⟨μ, _ | _⟩ := s
  · have h₁ : x - e μ + t = x + t - e μ := by abel
    simp only [stepTransport, Bool.false_eq_true, ite_false, fieldShift_apply, h₁]
  · simp only [stepTransport, ite_true, fieldShift_apply]

/-- **The linearised step transport is translation covariant**: at the translated background and
direction it is the linearisation from the translated site. -/
theorem stepTransportDeriv_fieldShift (W : LatticeLink X ι → unitary A) (t : X)
    (Y : LatticeLink X ι → selfAdjoint A) (x : X) (s : ι × Bool) :
    stepTransportDeriv (fieldShift t W) e (fieldShift t Y) x s =
      stepTransportDeriv W e Y (x + t) s := by
  obtain ⟨μ, _ | _⟩ := s
  · have h₁ : x - e μ + t = x + t - e μ := by abel
    simp only [stepTransportDeriv, Bool.false_eq_true, ite_false, fieldShift_apply, h₁]
  · simp only [stepTransportDeriv, ite_true, fieldShift_apply]

/-- **The linearised transport is translation covariant** (`pathHolonomy_fieldShift` for the
derivative): `h_w(Y(· + t))` at the background `W(· + t)` from `x` is `h_w(Y)` at `W` from
`x + t`. -/
theorem pathHolonomyDeriv_fieldShift (W : LatticeLink X ι → unitary A) (t : X)
    (Y : LatticeLink X ι → selfAdjoint A) (x : X) (w : List (ι × Bool)) :
    pathHolonomyDeriv (fieldShift t W) e (fieldShift t Y) x w =
      pathHolonomyDeriv W e Y (x + t) w := by
  induction w generalizing x with
  | nil => rfl
  | cons s w ih =>
    rw [pathHolonomyDeriv, pathHolonomyDeriv, ih, stepTransportDeriv_fieldShift,
      stepTransport_fieldShift, stepTarget_add]

end Path

section Gauge

variable {X ι A : Type*} [AddCommGroup X] [CStarAlgebra A] (e : ι → X)

/-- **The gauge directions are translation covariant**: `D(W(· + t)) (ω(· + t))` is
`D(W) ω` translated by `t`. -/
theorem gaugeDirection_fieldShift (W : LatticeLink X ι → unitary A) (t : X)
    (ω : X → selfAdjoint A) :
    gaugeDirection e (fieldShift t W) (fun x ↦ ω (x + t)) =
      fieldShift t (gaugeDirection e W ω) := by
  funext ⟨x, μ⟩
  ext
  simp only [coe_gaugeDirection_apply, fieldShift_apply, LatticeLink.target_mk,
    add_right_comm x (e μ) t]

end Gauge

section Torus

variable {ι A : Type*} [Fintype ι] [LinearOrder ι] [CStarAlgebra A]
  (F : (ι → ℤ) → Finset (List (ι × Bool))) (L M : ℕ) [NeZero M]

/-- **The contour potential is translation covariant**: at the background and the direction
translated by `L s` (`fineShift`), `Λ` is the contour potential at the block `z + s`. It reads only
the linearised transports along the contours (no averaging map). -/
theorem stepContourPotential_fieldShift (V : LatticeLink (ι → ZMod (L * M)) ι → unitary A)
    (Y : LatticeLink (ι → ZMod (L * M)) ι → selfAdjoint A) (s : ι → ZMod M) :
    stepContourPotential F L M (fieldShift (fineShift L M s) V) (fieldShift (fineShift L M s) Y) =
      fun z ↦ stepContourPotential F L M V Y (z + s) := by
  funext z
  ext
  simp only [stepContourPotential, LinearMap.coe_mk, AddHom.coe_mk,
    pathHolonomyDeriv_fieldShift, torusBlockCenter_add_fineShift]

/-- **The average of gauge functions is translation covariant**: at the background and the gauge
function translated by `L s`, `Q'` is the average at the block `z + s` (transports only, no
averaging map). -/
theorem stepGaugeAverage_fieldShift (V : LatticeLink (ι → ZMod (L * M)) ι → unitary A)
    (ω : (ι → ZMod (L * M)) → selfAdjoint A) (s : ι → ZMod M) :
    stepGaugeAverage F L M (fieldShift (fineShift L M s) V) (fun x ↦ ω (x + fineShift L M s)) =
      fun z ↦ stepGaugeAverage F L M V ω (z + s) := by
  funext z
  ext
  simp only [stepGaugeAverage, LinearMap.coe_mk, AddHom.coe_mk, pathHolonomy_fieldShift,
    torusBlockCenter_add_fineShift, pathEnd_add]

end Torus

section Correction

variable {ι A : Type*} [Fintype ι] [LinearOrder ι] [CStarAlgebra A]
  (F : (ι → ℤ) → Finset (List (ι × Bool))) {L M : ℕ} [NeZero M]

/-- **The coarse gauge correction of the contour potential is translation covariant at every coarse
background**: `D(V̄(· + s)) Λ(V(· + L s)) Y(· + L s)` is `D(V̄) Λ(V) Y` translated by `s`, for ANY
coarse field `V̄` (no averaging map is read: the background average enters only as `V̄`). -/
theorem gaugeDirection_stepContourPotential_fieldShift
    (V : LatticeLink (ι → ZMod (L * M)) ι → unitary A)
    (Vbar : LatticeLink (ι → ZMod M) ι → unitary A)
    (Y : LatticeLink (ι → ZMod (L * M)) ι → selfAdjoint A) (s : ι → ZMod M) :
    gaugeDirection (Pi.single · 1) (fieldShift s Vbar)
        (stepContourPotential F L M (fieldShift (fineShift L M s) V)
          (fieldShift (fineShift L M s) Y)) =
      fieldShift s (gaugeDirection (Pi.single · 1) Vbar (stepContourPotential F L M V Y)) := by
  rw [stepContourPotential_fieldShift]
  exact gaugeDirection_fieldShift (Pi.single · 1) Vbar s (stepContourPotential F L M V Y)

variable [NeZero L]

/-- **One step of the block-sum average of the (0.4) map is translation covariant**: at the
background and the direction translated by `L s`, `Q^B(V) = q(V) - D(V̄) Λ(V)` is translated by
`s`; on the DEFAULT map (CMP 109 (0.4): `q = stepAverageDeriv`, `V̄ = torusBlockAverageMap`), from
`stepAverageDeriv_fieldShift`, `torusBlockAverageMap_fieldShift` and
`gaugeDirection_stepContourPotential_fieldShift`. -/
theorem stepBlockSumAverage_fieldShift (V : LatticeLink (ι → ZMod (L * M)) ι → unitary A)
    (Y : LatticeLink (ι → ZMod (L * M)) ι → selfAdjoint A) (s : ι → ZMod M) :
    stepBlockSumAverage F (fieldShift (fineShift L M s) V) (fieldShift (fineShift L M s) Y) =
      fieldShift s (stepBlockSumAverage F V Y) := by
  rw [stepBlockSumAverage_apply, stepBlockSumAverage_apply, stepAverageDeriv_fieldShift,
    torusBlockAverageMap_fieldShift, gaugeDirection_stepContourPotential_fieldShift]
  rfl

end Correction

section TowerShift

variable {ι A : Type*} [Fintype ι] [LinearOrder ι] [CStarAlgebra A] {L N K : ℕ} [NeZero L]
  [NeZero N] (F : (ι → ℤ) → Finset (List (ι × Bool)))

/-- **The block-sum average of the tower of the (0.4) map is translation covariant**: for a
translation `s` of level `i ≤ j ≤ K`, at the fine background and direction translated by
`L^{K-i} s` (`levelShift`), `Q^B_j` is `Q^B_j` translated by `L^{j-i} s`; on the DEFAULT map
(CMP 109 (0.4)), by decreasing induction on `j` from `stepBlockSumAverage_fieldShift` and
`levelFieldN_fieldShift`. -/
theorem towerBlockSumAverage_fieldShift
    (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) {i : ℕ}
    (s : ι → ZMod (towerSize L N i)) (Y : FineField ι A L N K) {j : ℕ} (hij : i ≤ j)
    (hjK : j ≤ K) :
    towerBlockSumAverage F (fieldShift (levelShift L N i K s) U) j
        (fieldShift (levelShift L N i K s) Y) =
      fieldShift (levelShift L N i j s) (towerBlockSumAverage F U j Y) := by
  revert hij
  induction hjK using Nat.decreasingInduction with
  | self =>
    intro _
    rw [towerBlockSumAverage_self, towerBlockSumAverage_self]
    rfl
  | of_succ j hjK ih =>
    intro hij
    rw [towerBlockSumAverage_apply_of_lt F _ hjK, towerBlockSumAverage_apply_of_lt F _ hjK,
      ih (by omega), levelFieldN_fieldShift U s (by omega) hjK, levelShift_succ hij]
    exact stepBlockSumAverage_fieldShift (L := L) (M := towerSize L N j) F _ _ _

/-- **The average of gauge functions of the tower is translation covariant**: for a translation
`s` of level `i ≤ j ≤ K`, at the fine background translated by `L^{K-i} s` and the gauge function
translated by `L^{K-i} s`, `Q'_j` is `Q'_j` translated by `L^{j-i} s` (transports only; the level
backgrounds are those of the (0.4) tower, `levelFieldN`). -/
theorem towerGaugeAverage_fieldShift
    (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) {i : ℕ}
    (s : ι → ZMod (towerSize L N i)) (ω : (ι → ZMod (towerSize L N K)) → selfAdjoint A) {j : ℕ}
    (hij : i ≤ j) (hjK : j ≤ K) :
    towerGaugeAverage F (fieldShift (levelShift L N i K s) U) j
        (fun x ↦ ω (x + levelShift L N i K s)) =
      fun z ↦ towerGaugeAverage F U j ω (z + levelShift L N i j s) := by
  revert hij
  induction hjK using Nat.decreasingInduction with
  | self =>
    intro _
    rw [towerGaugeAverage_self, towerGaugeAverage_self]
    rfl
  | of_succ j hjK ih =>
    intro hij
    rw [towerGaugeAverage_apply_of_lt F _ hjK, towerGaugeAverage_apply_of_lt F _ hjK,
      ih (by omega), levelFieldN_fieldShift U s (by omega) hjK, levelShift_succ hij]
    exact stepGaugeAverage_fieldShift F L (towerSize L N j) _ _ _

end TowerShift

end LatticeGauge

/-! ### Axiom guards -/

/-- info:
'LatticeGauge.stepTarget_add' depends on
axioms: [propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.stepTarget_add

/-- info:
'LatticeGauge.pathEnd_add' depends on
axioms: [propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.pathEnd_add

/-- info:
'LatticeGauge.stepTransport_fieldShift' depends on
axioms: [propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.stepTransport_fieldShift

/-- info:
'LatticeGauge.stepTransportDeriv_fieldShift' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.stepTransportDeriv_fieldShift

/-- info:
'LatticeGauge.pathHolonomyDeriv_fieldShift' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.pathHolonomyDeriv_fieldShift

/-- info:
'LatticeGauge.gaugeDirection_fieldShift' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.gaugeDirection_fieldShift

/-- info:
'LatticeGauge.stepContourPotential_fieldShift' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.stepContourPotential_fieldShift

/-- info:
'LatticeGauge.stepGaugeAverage_fieldShift' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.stepGaugeAverage_fieldShift

/-- info:
'LatticeGauge.gaugeDirection_stepContourPotential_fieldShift' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.gaugeDirection_stepContourPotential_fieldShift

/-- info:
'LatticeGauge.stepBlockSumAverage_fieldShift' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.stepBlockSumAverage_fieldShift

/-- info:
'LatticeGauge.towerBlockSumAverage_fieldShift' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.towerBlockSumAverage_fieldShift

/-- info:
'LatticeGauge.towerGaugeAverage_fieldShift' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.towerGaugeAverage_fieldShift
