/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.StepChart
public import GibbsMeasure.Model.LatticeGauge.NewAverageComplexUniform

/-!
# The step at a background and its composite along the tower (the background tier, D1 and D2)

T. Bałaban, CMP 98 (1985) 17, §C (63), (89)–(91), §D (127): the one-step average at a background
`V₀` and the composite of the steps along the tower with the level backgrounds. Review RV107 with
coordinator ruling 21 certified the two definitions (lane BAL-RG r32, rv-slice.md §B, D1 and D2)
with LABELS 7 and 8. The bundle of one-step hypotheses at a background (D3) is not here: it is
compiled only together with its (0.4) witness. The tier as designed reaches LINK-SMALL backgrounds
only; (72) at a regular background (plaquettes only) needs a per-row transport (gauge on the cone,
a cut-off, covariance of the two-argument composite), which is owed.

* `stepAtOfStep F S M V₀ V`: the step at the background `V₀` built from a flat step `S`;
  `stepAtOfStep_one` (at `V₀ = 1` it is `S`, for every `S`) and `stepAtOfStep_stepNewAverageUnits`
  (at the step of (0.4) it is `stepNewAverageUnits F L M V₀ V`, exactly, on all fields of units).
* `towerStepUnitsAt S V₀ W i`: the composite of a two-argument step along the tower, the level
  backgrounds being the composite of the background itself; `towerStepUnitsAt_self`,
  `towerStepUnitsAt_of_lt`; `IsStepChart.towerStepUnitsAt_stepAtOfStep_one` (for a step chart, at
  `V₀ = 1` the composite of `stepAtOfStep F S` is `towerStepUnits S`), with
  `IsStepChart.apply_one` (`S M 1 = 1`).
-/

@[expose] public section

open Complex

namespace LatticeGauge

variable {ι A : Type*} [CStarAlgebra A] [Fintype ι] [LinearOrder ι]

section Step

/-- **The step at a background built from a flat step** (CMP 98 (63), (89) at the background
`V₀`, with the normaliser of the carrier's (0.4) step, CMP 98 (62)/(105) with the mean over the
contour family; RV96 F8 (i)): the flat normaliser `ν₁(V)` of `S` is removed and the normaliser
`ν_{V₀}(V)` at the background is put in its place. At `V₀ = 1` it is `S` (`stepAtOfStep_one`); at
`S M = stepNewAverageUnits F L M 1` it is `stepNewAverageUnits F L M V₀ V`
(`stepAtOfStep_stepNewAverageUnits`, exact). For a member, on SU(n) fields near the flat field, it
is `exp (-ν_{V₀}(V)(c₋)) 𝓐(V) c exp (ν_{V₀}(V)(c₊))` (a READING).

A CONSTRUCTION in absolute form `n(c₋)⁻¹ M(V)_c n(c₊)`; the print's (63), (89) is the relative
form `stepAtOfStep F S M V₀ (V₁ V₀) c · (stepAtOfStep F S M V₀ V₀ c)⁻¹`, which `stepChartAt`
reads. `F` is the contour family with which `S` was normalised. The flat normaliser `ν₁(V)` is a
logarithm only where the block contours of `V` are near `1`: for `stepNewAverageUnits` it cancels
identically; for another step the value has meaning only at link-small backgrounds and is junk
elsewhere, read by no statement. -/
noncomputable def stepAtOfStep (F : (ι → ℤ) → Finset (List (ι × Bool))) {L : ℕ}
    (S : (M : ℕ) → (LatticeLink (ι → ZMod (L * M)) ι → Aˣ) → LatticeLink (ι → ZMod M) ι → Aˣ)
    (M : ℕ) (V₀ V : LatticeLink (ι → ZMod (L * M)) ι → Aˣ) :
    LatticeLink (ι → ZMod M) ι → Aˣ := fun c ↦
  expUnit (-relativeLogAverageUnits (Pi.single · 1) F L V₀ V (torusBlockCenter L M c.site)) *
    expUnit (relativeLogAverageUnits (Pi.single · 1) F L 1 V (torusBlockCenter L M c.site)) *
    S M V c *
    expUnit (-relativeLogAverageUnits (Pi.single · 1) F L 1 V
      (torusBlockCenter L M (c.target (Pi.single · 1)))) *
    expUnit (relativeLogAverageUnits (Pi.single · 1) F L V₀ V
      (torusBlockCenter L M (c.target (Pi.single · 1))))

/-- **Witness: at the flat background the step at a background is the flat step** (`V₀ = 1`): the
two normalisers coincide and cancel, `stepAtOfStep F S M 1 V = S M V`, for every `S`. -/
theorem stepAtOfStep_one (F : (ι → ℤ) → Finset (List (ι × Bool))) {L : ℕ}
    (S : (M : ℕ) → (LatticeLink (ι → ZMod (L * M)) ι → Aˣ) → LatticeLink (ι → ZMod M) ι → Aˣ)
    (M : ℕ) (V : LatticeLink (ι → ZMod (L * M)) ι → Aˣ) :
    stepAtOfStep F S M 1 V = S M V := by
  funext c
  simp only [stepAtOfStep, expUnit_neg, inv_mul_cancel, one_mul, inv_mul_cancel_right]

/-- **Witness: at the step of (0.4) the step at a background is the new average at that
background, exactly** (CMP 98 (63), (89); review RV107 E1): with `S M = stepNewAverageUnits F L M 1`
(the same contour family `F`), the flat normalisers of `S` cancel against those that
`stepAtOfStep` removes, so `stepAtOfStep F S M V₀ V = stepNewAverageUnits F L M V₀ V` on all
fields of units. -/
theorem stepAtOfStep_stepNewAverageUnits (F : (ι → ℤ) → Finset (List (ι × Bool))) (L M : ℕ)
    (V₀ V : LatticeLink (ι → ZMod (L * M)) ι → Aˣ) :
    stepAtOfStep F (fun M ↦ stepNewAverageUnits F L M 1) M V₀ V =
      stepNewAverageUnits F L M V₀ V := by
  funext c
  simp only [stepAtOfStep, stepNewAverageUnits, expUnit_neg, mul_assoc, mul_inv_cancel_left]

end Step

section Tower

variable {L N K : ℕ}

/-- **The composite of the two-argument steps along the tower** (CMP 98 (90)–(91), (127)): on a
level `i < K` the step of the torus of level `i` at the background of level `i + 1` — the
composite of the background itself, `Ū₀^{K-i-1}` of the print — applied to the composite of level
`i + 1`; the field itself on the finest level `K`, and `1` above it.

The level backgrounds are the step at its own background, `S(V, V)`. For a step in the absolute
form of (63) this is the root average (`V₁ = 1` in (63)), hence the `Ū₀^j` of (91), (127): exact
for `stepNewAverageUnits`, on `SU(n)` fields near the flat field for `stepAtOfStep` of a member's
class step; for a general two-argument step a READING. -/
noncomputable def towerStepUnitsAt
    (S : (M : ℕ) → (LatticeLink (ι → ZMod (L * M)) ι → Aˣ) →
      (LatticeLink (ι → ZMod (L * M)) ι → Aˣ) → LatticeLink (ι → ZMod M) ι → Aˣ)
    (V₀ W : LatticeLink (ι → ZMod (towerSize L N K)) ι → Aˣ) (i : ℕ) :
    LatticeLink (ι → ZMod (towerSize L N i)) ι → Aˣ :=
  if i < K then
    S (towerSize L N i) (towerStepUnitsAt S V₀ V₀ (i + 1)) (towerStepUnitsAt S V₀ W (i + 1))
  else if h : i = K then cast (by rw [h]) W else 1
termination_by K - i

omit [Fintype ι] [LinearOrder ι] in
theorem towerStepUnitsAt_of_lt
    (S : (M : ℕ) → (LatticeLink (ι → ZMod (L * M)) ι → Aˣ) →
      (LatticeLink (ι → ZMod (L * M)) ι → Aˣ) → LatticeLink (ι → ZMod M) ι → Aˣ)
    (V₀ W : LatticeLink (ι → ZMod (towerSize L N K)) ι → Aˣ) {i : ℕ} (hi : i < K) :
    towerStepUnitsAt S V₀ W i =
      S (towerSize L N i) (towerStepUnitsAt S V₀ V₀ (i + 1)) (towerStepUnitsAt S V₀ W (i + 1)) := by
  rw [towerStepUnitsAt, ite_eq_left hi]

omit [Fintype ι] [LinearOrder ι] in
/-- **Witness**: on the finest level the composite is the field. -/
@[simp]
theorem towerStepUnitsAt_self
    (S : (M : ℕ) → (LatticeLink (ι → ZMod (L * M)) ι → Aˣ) →
      (LatticeLink (ι → ZMod (L * M)) ι → Aˣ) → LatticeLink (ι → ZMod M) ι → Aˣ)
    (V₀ W : LatticeLink (ι → ZMod (towerSize L N K)) ι → Aˣ) :
    towerStepUnitsAt S V₀ W K = W := by
  rw [towerStepUnitsAt, ite_eq_right (lt_irrefl K), dite_eq_left rfl]
  rfl

end Tower

namespace IsStepChart

variable {L M₀ : ℕ} [NeZero L]
  {S : (M : ℕ) → (LatticeLink (ι → ZMod (L * M)) ι → Aˣ) → LatticeLink (ι → ZMod M) ι → Aˣ}
  {r B : ℝ}

/-- **A step chart fixes the flat field** (from (s1) and (s1′) at `z = 0`): `S M 1 = 1` on every
torus `M ≥ M₀`. -/
theorem apply_one (hS : IsStepChart L M₀ S r B) {M : ℕ} [NeZero M] (hM : M₀ ≤ M) : S M 1 = 1 := by
  have h := hS.apply_expField hM (z := 0) (Metric.mem_ball_self hS.pos)
  rw [expField_zero, show stepChart S M 0 = 0 from hS.map_zero M hM, expField_zero] at h
  exact h

/-- **Witness of `towerStepUnitsAt` at the flat background** (CMP 98 (90)–(91), (127) at
`U₀ = 1`): for a step chart `S` on a tower `M₀ ≤ N`, the composite of the steps at a background
built from `S` (`stepAtOfStep F S`), at the background `V₀ = 1`, is the composite of `S` on every
level `i ≤ K`: every level background is `1` (`IsStepChart.apply_one`, `stepAtOfStep_one`). -/
theorem towerStepUnitsAt_stepAtOfStep_one (hS : IsStepChart L M₀ S r B)
    (F : (ι → ℤ) → Finset (List (ι × Bool))) {N K : ℕ} [NeZero N] (hN : M₀ ≤ N)
    (W : LatticeLink (ι → ZMod (towerSize L N K)) ι → Aˣ) {i : ℕ} (hi : i ≤ K) :
    towerStepUnitsAt (stepAtOfStep F S) (1 : LatticeLink (ι → ZMod (towerSize L N K)) ι → Aˣ) W i =
      towerStepUnits S W i := by
  have hM : ∀ j, M₀ ≤ towerSize L N j := fun j ↦ hN.trans (by
    rw [towerSize_eq]
    exact Nat.le_mul_of_pos_left N (pow_pos (NeZero.pos L) j))
  have hbg : ∀ j ≤ K, towerStepUnitsAt (stepAtOfStep F S)
      (1 : LatticeLink (ι → ZMod (towerSize L N K)) ι → Aˣ) 1 j = 1 := by
    intro j hj
    induction hj using Nat.decreasingInduction with
    | self => exact towerStepUnitsAt_self _ _ _
    | of_succ j hjK ih =>
      rw [towerStepUnitsAt_of_lt _ _ _ hjK, ih]
      exact (stepAtOfStep_one F S _ _).trans (hS.apply_one (hM j))
  induction hi using Nat.decreasingInduction with
  | self => rw [towerStepUnitsAt_self, towerStepUnits_self]
  | of_succ i hiK ih =>
    rw [towerStepUnitsAt_of_lt _ _ _ hiK, towerStepUnits_of_lt S W hiK, hbg (i + 1) hiK, ih]
    exact stepAtOfStep_one F S _ _

end IsStepChart

end LatticeGauge
