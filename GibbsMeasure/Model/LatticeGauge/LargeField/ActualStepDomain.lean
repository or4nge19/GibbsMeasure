/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.RegularCoefficient

/-!
# Domains of the nonlinear selections read by the actual YM3 step

YM3_main.tex @5d883a6: the shift (II-51-35, L39425–39433) reads the unique decoupled triple
of I-88-110 (L33154–33181); the narrow families of the fourth potential (II-52-79,
L41143–41162) read the two canonical octet potentials in II-48-33 (L40711–40723).

`actualStepDefined` records these selection domains at a local input `(Y, P, B)` of the step,
with `𝒜 = g B`, the source parameters `|s_Δ| < exp κ̄` and the source-fixed data of `D`.
In `realFluctuationAt`, this input triple is `restrictToRegion D N K k Y P`.
It is a predicate on the existing objects, not data supplied to `actualStep` or `canonicalRun`.
`actualShiftDefined` rules out the zero-cube and zero-triple fallbacks. Octet evaluations
require the complex-average/logarithm domains, a continuation on its row ball, and a unique
coordinate triple at each of the coarse and inner row data. Requiring the coordinate triple
alone would not rule out the continuation's identity fallback.

These are the domains of the nonlinear selections, not the full analytic domain of the
Gaussian integrals, infinite sums, derivatives or logarithmic substitutions in the step.
In particular this file does not assert that core membership implies `actualStepDefined`.
The source existence theorems are CXW118's I-58-22, I-82-15 and I-88-110; the octet datum
estimates are II-49-44. No existence theorem is replaced by a construction-data field.
-/

@[expose] public section

noncomputable section

open Finset
open scoped Matrix.Norms.L2Operator

namespace LatticeGauge.LargeField

variable {ι n κ : Type*} [Fintype ι] [LinearOrder ι] [Fintype n] [DecidableEq n]

variable (D : ConstructionData ι n) [NeZero D.L] (N K k : ℕ) [NeZero N]

open Classical in
/-- The domain of the actual shift at `(Y, P, 𝒜, s)` (II-51-35): exactly one decoupled triple
at the source maps, propagators, row datum and radii of I-88-110 (L33154–33174).
Existence on the source small-data domain is the I-88-110 obligation, not a consequence of
the total definition of `responseShift`. -/
def actualShiftDefined (Y : Region ι D.L N K D.M k)
    (P : Triple ι n (BareSite ι D.L N K))
    (𝒜 : NonpivotField ι n D.L (towerSize D.L N (K - (k + 1))))
    (s : Cubes ι D.L N K D.M k → ℂ) : Prop :=
  if h : cubeCount (towerSize D.L (towerSize D.L N (K - k)) k) D.M D.L k ≠ 0 then
    haveI : NeZero (cubeCount (towerSize D.L (towerSize D.L N (K - k)) k) D.M D.L k) := ⟨h⟩
    (shiftResponseMaps D N K k Y P).decoupledResponseDefined
      (shiftPropagators D N K k D.cutoffProfile D.𝔐dagger Y P s)
      (decoupledRadiusX D.cW (decoupledBound D.L D.propagatorBound D.δreg) D.κbar)
      (decoupledRadiusA D.cW D.CW D.εcrit (decoupledBound D.L D.propagatorBound D.δreg) D.κbar)
      (shiftRowDatum D N K k Y P 𝒜)
  else False

/-- On a regional torus with cubes the shift domain is precisely the unique-triple
predicate at the constructed maps, propagators and datum. -/
theorem actualShiftDefined_iff
    [NeZero (cubeCount (towerSize D.L (towerSize D.L N (K - k)) k) D.M D.L k)]
    (Y : Region ι D.L N K D.M k) (P : Triple ι n (BareSite ι D.L N K))
    (𝒜 : NonpivotField ι n D.L (towerSize D.L N (K - (k + 1))))
    (s : Cubes ι D.L N K D.M k → ℂ) :
    actualShiftDefined D N K k Y P 𝒜 s ↔
      (shiftResponseMaps D N K k Y P).decoupledResponseDefined
        (shiftPropagators D N K k D.cutoffProfile D.𝔐dagger Y P s)
        (decoupledRadiusX D.cW (decoupledBound D.L D.propagatorBound D.δreg) D.κbar)
        (decoupledRadiusA D.cW D.CW D.εcrit (decoupledBound D.L D.propagatorBound D.δreg) D.κbar)
        (shiftRowDatum D N K k Y P 𝒜) := by
  rw [actualShiftDefined, dite_eq_left (NeZero.ne _)]

open Classical in
/-- On its selection domain the actual shift reads a solution of the decoupled equations,
with its response current, restricted to the incident bonds (II-51-35). This is a reading
of the domain premise; I-88-110's existence on the source domain remains separate. -/
theorem actualShift_spec
    [NeZero (cubeCount (towerSize D.L (towerSize D.L N (K - k)) k) D.M D.L k)]
    (Y : Region ι D.L N K D.M k) (P : Triple ι n (BareSite ι D.L N K))
    (𝒜 : NonpivotField ι n D.L (towerSize D.L N (K - (k + 1))))
    (s : Cubes ι D.L N K D.M k → ℂ) (h : actualShiftDefined D N K k Y P 𝒜 s) :
    let M := shiftResponseMaps D N K k Y P
    let O := shiftPropagators D N K k D.cutoffProfile D.𝔐dagger Y P s
    let rX := decoupledRadiusX D.cW (decoupledBound D.L D.propagatorBound D.δreg) D.κbar
    let rA := decoupledRadiusA D.cW D.CW D.εcrit
      (decoupledBound D.L D.propagatorBound D.δreg) D.κbar
    ∃ T, M.IsDecoupledTriple O rX rA (shiftRowDatum D N K k Y P 𝒜) T ∧
      actualShift D N K k Y P 𝒜 s =
        (fun l ↦ if l.Meets (Pi.single · 1) ↑(regionSites D.L N K D.M k Y) then
          innerExtend n (Pi.single · 1)
            (constantFrame ι D.L (towerSize D.L N (K - k)) k 0) T.2.2 (castLink _ _ l)
          else 0,
        fun l ↦ if l.Meets (Pi.single · 1) ↑(regionSites D.L N K D.M k Y) then
          innerExtend n (Pi.single · 1)
            (constantFrame ι D.L (towerSize D.L N (K - k)) k 0)
            (M.responseCurrent O.lift T.2.2) (castLink _ _ l) else 0) := by
  classical
  dsimp only
  have hd := (actualShiftDefined_iff D N K k Y P 𝒜 s).1 h
  refine ⟨hd.exists.choose, hd.exists.choose_spec, ?_⟩
  simp only [actualShift, responseShift, dite_eq_right (NeZero.ne _),
    ResponseMaps.decoupledCurrent, ResponseMaps.decoupledResponse,
    ResponseMaps.decoupledTriple, dite_eq_left hd]

/-- The domains read by `octetPotential` at the row logarithm of `W` (II-48-33,
L40711–40716): all complex averages exist and are in the logarithm ball; the row logarithm
is in the continuation ball; and exactly one normalized coordinate triple exists there.
The continuation and coordinate existence are I-58-22 (L30266–30294) and I-82-15
(L39654–39690), at `V₀ = 1`, the octet tower, and the one-step maps of its regional torus. -/
def actualOctetCoordinatesDefined (q : Cubes ι D.L N K D.M (k - 1)) (m : ℕ)
    (W : LatticeLink (BareSite ι D.L N K) ι → (Matrix n n ℂ)ˣ) : Prop :=
  (∀ c : RowIndex (reducedRows D.L (towerSize D.L N (K - m)) m (octetTower D N K k q m)),
    finestComplexAverageDefined D.L (towerSize D.L N (K - m)) m c.1
        (fun l ↦ W (castLink _ _ l)) c.2.1 ∧
      ‖(finestComplexAverage D.L (towerSize D.L N (K - m)) m c.1
        (fun l ↦ W (castLink _ _ l)) c.2.1 : Matrix n n ℂ) - 1‖ < 1) ∧
    backgroundContinuationDefined D.L (towerSize D.L N (K - m)) m (combOrder ι)
      (octetTower D N K k q m) (towerMapsFrom (stepMean D N) (K - m))
      D.aorb D.datumRadius 1 (octetRowLog D N K k q m W) ∧
    backgroundCoordinatesDefined D.L (towerSize D.L N (K - m)) m (combOrder ι)
      (octetTower D N K k q m) (towerMapsFrom (stepMean D N) (K - m))
      D.aorb D.datumRadius D.uniquenessRadius 1 (octetRowLog D N K k q m W)

/-- The two selections of II-48-33 at `U`: first at the comb-gauged field at depth `k`,
then at `exp(i η_k A_{□,k})` at depth `j` (L40711–40716). Neither the comb datum estimate
nor existence of these coordinates is inferred from totality of `octetPotential`. -/
def actualOctetEvaluationDefined (j : ℕ) (q : Cubes ι D.L N K D.M (k - 1))
    (U : LatticeLink (BareSite ι D.L N K) ι → (Matrix n n ℂ)ˣ) : Prop :=
  actualOctetCoordinatesDefined D N K k q k (octetCombField D (combOrder ι) N K k q U) ∧
    actualOctetCoordinatesDefined D N K k q j
      (expField fun l ↦ ((levelSpacing D.L k : ℝ) : ℂ) •
        (octetCoarsePotential D (combOrder ι) D.aorb D.datumRadius D.uniquenessRadius
          N K (stepMean D N) k q U l : Matrix n n ℂ))

/-- On the stated octet domain the actual canonical potential reads the first component
of every solution of I-58-22 with the I-82-16 node normalization (L40711–40716).
The unique-coordinate premise is applied at this row logarithm, on this regional tower. -/
theorem octetPotential_eq_of_actualOctetCoordinatesDefined
    (q : Cubes ι D.L N K D.M (k - 1)) (m : ℕ)
    (W : LatticeLink (BareSite ι D.L N K) ι → (Matrix n n ℂ)ˣ)
    (h : actualOctetCoordinatesDefined D N K k q m W)
    (T : CoordinateTriple ι n D.L (towerSize D.L N (K - m)) m (octetTower D N K k q m))
    (hT : IsBackgroundCoordinates D.L (towerSize D.L N (K - m)) m (combOrder ι)
      (octetTower D N K k q m) (towerMapsFrom (stepMean D N) (K - m))
      D.aorb D.datumRadius D.uniquenessRadius 1 (octetRowLog D N K k q m W) T) :
    octetPotential D (combOrder ι) D.aorb D.datumRadius D.uniquenessRadius
        N K (stepMean D N) k q m (octetRowLog D N K k q m W) =
      fun l ↦ innerExtend n (Pi.single · 1) (octetTower D N K k q m 0) T.1 (castLink _ _ l) := by
  have ht := eq_backgroundCoordinates D.L (towerSize D.L N (K - m)) m h.2.2 hT
  unfold octetPotential
  rw [← ht]

variable [Fintype κ]

/-- The nonlinear-selection domain at a local input of the actual step (II-53-25,
L42298–42307). The shift is read at `𝒜 = g B`; the octets of the narrow families are read
at the substituted pair on `X′(z)` (II-50-42, II-52-79), for `1 ≤ j < k` and
`X′(z)^↑ ⊆ Y`, at every source parameter `|s_Δ| < exp κ̄`. Both step cube counts must be nonzero.
This covers the pointed family and the unpointed family at `z = z_X`. At `k = 0` neither
nonlinear selection is read.

This predicate names the source existence premises. It does not prove them, the
logarithmic-substitution domain, Gaussian admissibility or convergence of the cluster sums. -/
def actualStepDefined (t : ℝ) (b : Module.Basis κ ℝ (Matrix.tracelessSelfAdjoint n))
    (Y : Region ι D.L N K D.M k) (P : Triple ι n (BareSite ι D.L N K))
    (B : NonpivotCoord κ D N K k Y → ℂ) : Prop :=
  let 𝒜 := potentialCoupling t • coordinateField D N K k b Y B
  k < K ∧ cubeCount (towerSize D.L N K) D.w D.L k ≠ 0 ∧
    cubeCount (towerSize D.L N K) D.M D.L k ≠ 0 ∧
    (k ≠ 0 → ∀ s : Cubes ι D.L N K D.M k → ℂ, (∀ Δ, ‖s Δ‖ < Real.exp D.κbar) →
      actualShiftDefined D N K k Y P 𝒜 s) ∧
    ∀ j ∈ Ico 1 k, ∀ z : ι → ZMod (towerSize D.L N (K - j)),
      liftRegion D.L N K D.M k k (octetDomain D.L N K D.M k j z) ⊆ Y →
      ∀ s : Cubes ι D.L N K D.M k → ℂ, (∀ Δ, ‖s Δ‖ < Real.exp D.κbar) →
        actualOctetEvaluationDefined D N K k j (octetBaseCube D.L N K D.M k j z)
          (triplePair (levelSpacing D.L k)
            (shiftTriple n (levelSpacing D.L k)
              (restrictTriple D N K (k + 1) k
                (domainSites (towerSize D.L N K) D.M D.L k
                  (octetDomain D.L N K D.M k j z)) P)
              (restrictShift (domainSites (towerSize D.L N K) D.M D.L k
                  (octetDomain D.L N K D.M k j z))
                (actualShift D N K k Y P 𝒜 s)))).1

open Classical in
/-- The source parameter disc contains every Boolean vertex read by a rooted difference
(II-18-108, II-41-39, II-50-43). Thus the shift-domain clause applies to every actual
finite-difference read, including the zero vertex. -/
theorem actualStepDefined_shift_at_vertex (t : ℝ)
    (b : Module.Basis κ ℝ (Matrix.tracelessSelfAdjoint n))
    (Y : Region ι D.L N K D.M k) (P : Triple ι n (BareSite ι D.L N K))
    (B : NonpivotCoord κ D N K k Y → ℂ) (h : actualStepDefined D N K k t b Y P B)
    (hk : k ≠ 0) (S : Finset (Cubes ι D.L N K D.M k)) :
    actualShiftDefined D N K k Y P (potentialCoupling t • coordinateField D N K k b Y B)
      (fun Δ ↦ if Δ ∈ S then 1 else 0) := by
  apply h.2.2.2.1 hk
  intro Δ
  by_cases hΔ : Δ ∈ S
  · simpa only [ite_eq_left hΔ, norm_one] using
      Real.one_lt_exp_iff.mpr (zero_lt_one.trans_le D.one_le_κbar)
  · simpa only [ite_eq_right hΔ, norm_zero] using Real.exp_pos D.κbar

/-- At height zero the two selections are unused (II-41-40, L39083–39087;
II-52-78, L41166). This witnesses the selection domain at every first-step local input;
it does not assert the analytic domain of the Gaussian integrals. -/
theorem actualStepDefined_zero
    [NeZero (cubeCount (towerSize D.L N K) D.w D.L 0)]
    [NeZero (cubeCount (towerSize D.L N K) D.M D.L 0)] (hK : 0 < K) (t : ℝ)
    (b : Module.Basis κ ℝ (Matrix.tracelessSelfAdjoint n))
    (Y : Region ι D.L N K D.M 0) (P : Triple ι n (BareSite ι D.L N K))
    (B : NonpivotCoord κ D N K 0 Y → ℂ) :
    actualStepDefined D N K 0 t b Y P B := by
  refine ⟨hK, NeZero.ne _, NeZero.ne _, fun h ↦ (h rfl).elim, ?_⟩
  intro j hj
  simp at hj

end LatticeGauge.LargeField
