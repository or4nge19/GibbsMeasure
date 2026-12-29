/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.ExtendedBlockAverage
public import GibbsMeasure.Mathlib.Analysis.Normed.Algebra.ExpBarycenterConst
public import GibbsMeasure.Model.LatticeGauge.LargeField.StepOutcomes
public import GibbsMeasure.Mathlib.Analysis.CStarAlgebra.Matrix
public import GibbsMeasure.Mathlib.Analysis.Normed.Algebra.ExpBarycenter.LieMean
public import GibbsMeasure.Model.LatticeGauge.ContourBarycenter.SpecialUnitary
public import GibbsMeasure.Mathlib.Analysis.CStarAlgebra.Matrix.MapStar
public import GibbsMeasure.Mathlib.Analysis.Normed.Algebra.ExpBarycenter.Uniform

/-!
# Faithful tolerances and thresholds of the extended block average

For every block size `L`, all small tolerances `r`, `ε` of the contour barycenter and every
positive threshold `ω`, the extended block average `𝓜` of [CA] I:L828–842
(`torusSpecialUnitaryExtendedBlockAverageMap`) sends the flat field to the flat field on every
torus (`eventually_torusSpecialUnitaryExtendedBlockAverageMap_one`): the flat field lies in every
`S_c` (its plaquettes are `1`), where `𝓜` is the symmetrised average (0.12), whose averaged
contour variables are the barycenters of constant families `1`
(`NormedSpace.eventually_unitaryExpBarycenter_const_one`), so every loop is `1` and the generator
is `0` (`eventually_torusSpecialUnitaryBarycentricBlockAverageMap_one`). Hence the iterated
averages by `𝓜` of the flat field are flat (`LargeField.levelAverage_one_of_map_one`,
`LargeField.finestAverage_one_of_map_one`, for any one-step maps fixing the flat field).

**The threshold first** ([CA] I:L808–811 fixes `ω_M(L) > 0` before every later constant and fixes
NO chart radius and NO contour tolerance; CMP 109 (0.10) has none: `r`, `ε` are formalization data
of the carrier's inner mean, and the order `r → ω → ε := κ ω` below is the carrier's choice, not
the source's; at a threshold the extended map is the same at every admissible pair of a region of
small tolerances, `exists_eq_torusSpecialUnitaryExtendedBlockAverageMap`, W118 r95): for all
small chart radii `r`, every small threshold `ω` is admissible at the contour tolerance `κ ω` it
sets (`eventually_isBarycentricThreshold_mul`, `κ = contourToleranceFactor = (2 d L)² √n + 1`);
equivalently a small tolerance `ε` is admissible at its threshold `ε / κ`
(`eventually_isBarycentricThreshold_thresholdOfTolerance`), and choosing `ε` small is choosing
`ω` small with `ε = κ ω` (`eventually_nhdsGT_thresholdOfTolerance_iff`).

**Tolerance independence** (`ExtendedBlockAverage`, W118 r95): at a threshold the extended map
is one map `𝓜 ω` of the
threshold alone at every admissible pair of a region of small tolerances
(`exists_eq_torusSpecialUnitaryExtendedBlockAverageMap`, from the uniqueness of the barycenter,
`NormedSpace.exists_unitaryExpBarycenter_eq`, through the contour barycenters and (0.12)). Only on
that region: for `r > π` the family `(1, 1)` in `U(1)` has the barycenters `1` and `-1`.
**Faithful tolerances** (`IsFaithfulTolerance`): pairs at which every inner mean of a block is THE
barycenter of its family; every small threshold is admissible at one
(`eventually_exists_isFaithfulTolerance_isBarycentricThreshold`). At a threshold the extended map
is the same at EVERY two faithful pairs at which it is admissible, with no region of small
tolerances (`IsFaithfulTolerance.torusSpecialUnitaryExtendedBlockAverageMap_eq`, from
`NormedSpace.IsExpBarycenter.eq_of_unique` through the contour barycenters and (0.12)), so it is
one map `𝓜 ω` of the threshold at every faithful admissible pair
(`exists_eq_torusSpecialUnitaryExtendedBlockAverageMap_of_isFaithfulTolerance`). The tolerances
entered the fluctuation tests of the run through the carrier's barycentric contour variable
`specialUnitaryContourBarycenter`; since W118 r108 the tests read the mean (0.10) in `sl(n, ℂ)`
(`specialUnitaryContourLieMean`) and no tolerance. The barycentric variable at two faithful pairs
agrees wherever the contours it reads are close or far: their transports within both tolerances
(where CMP 109 defines `V(y, x)`) or within neither (both read the axial transport,
`contourBarycenter_eq_of_not_mem`, SPEC-YM r32;
`IsFaithfulTolerance.specialUnitaryContourBarycenter_eq`). In the band, within exactly one
tolerance, it agrees iff the axial transport is the barycenter
(`IsFaithfulTolerance.contourBarycenter_eq_iff_of_band`), and it DOES differ there: for every
faithful pair `(r, ε')` of positive radius there are a smaller faithful tolerance and an `SU(2)`
field, one link `diag (e^{it}, e^{-it})`, whose contour variables at the offset `(1, 1, 0, 0)` are
`diag (e^{it/2}, e^{-it/2})` at `ε'` and the axial transport at `ε`
(`IsFaithfulTolerance.exists_specialUnitaryContourBarycenter_ne`, Codex RV22 §4, SPEC-YM r33; the
tests no longer read this variable, W118 r108) (SPEC-YM r29, r32).
At a faithful pair of small chart radius no `SU(n)` test variable falls back
to `1`, at every tolerance of the pair (`IsSpecialUnitaryTolerance`,
`eventually_isFaithfulTolerance_isSpecialUnitaryTolerance`, the determinant argument of CMP 109
(0.9)); for `SU(2)` at EVERY faithful pair, of any radius
(`IsFaithfulTolerance.isSpecialUnitaryTolerance_two`, the quaternionic structure
`M ↦ J M̄ J⋆` fixes `SU(2)` and multiplies a unitary by `conj det`; SPEC-YM r34). NOT at every
faithful pair in every rank (counterexample, Codex rs105, SPEC-YM r35): the pair `(1/8, 1/100)` is
faithful in every rank (`isFaithfulTolerance_one_eighth`, from the uniform barycenter theorem
`NormedSpace.exists_unitary_isExpBarycenter_one_eighth`), and in every rank `k ≥ 1000` the `SU(k)`
field with one central link `e^{-2πi/k} 1` falls back to `1` there
(`exists_specialUnitaryContourBarycenter_eq_one`,
`isFaithfulTolerance_one_eighth_not_isSpecialUnitaryTolerance`). Ranks `3 ≤ k < 1000` are open.

**The carrier's threshold predicate** (SPEC-YM r30; Codex RV20 §1): the CARRIER's reading of [CA]
I:L808–812's "`ω_M(L) > 0` such that the formulas of CMP 109 (0.10)–(0.12) are defined on `S_c`",
without tolerances, is `IsBlockAverageThreshold` (one radius of (0.10)'s small neighborhood for the
whole of `S_c(ω)`, exactly one barycenter of
every contour family of `S_c(ω)` within it, in the group, and the loops of (0.12) on these means in
the slit plane; witness: every small threshold, `eventually_isBlockAverageThreshold`). **DIFFERENT
from the source's domain, not an equivalence** (RV20 §1): it asks for ONE radius uniform over every
torus, field and family, uniqueness among ambient MATRIX barycenters, a `U(n)` witness and
principal-log slit spectra; it asks for no `SU(n)` witness and no Lie-algebra logarithms, and it
does not identify the operation with CMP 109 (0.9)–(0.10)'s analytic `G^c`-valued mean on its
whole domain. The correspondence with [CA] I:808–812 is OWED (Divergences DEF-AVERAGE-BRANCH).
Faithfulness restricted to the contour families of `S_c(ω)` is `IsFaithfulOn`. **Coverage of this
predicate**, PROVED: every threshold of it is admissible at a pair faithful on `S_c(ω)`
(`IsBlockAverageThreshold.exists_isFaithfulOn`: its radius, any tolerance above `2`), and
conversely (`IsFaithfulOn.isBlockAverageThreshold`); at every two pairs faithful on `S_c(ω)` the
extended map is the same (`IsFaithfulOn.torusSpecialUnitaryExtendedBlockAverageMap_eq`), so at a
threshold of the predicate it is one map of the threshold (the carrier's map; [CA]'s `𝓜` only
through the owed correspondence;
`exists_eq_torusSpecialUnitaryExtendedBlockAverageMap_of_isFaithfulOn`). NOT proved: that such a
threshold is admissible at a pair faithful for ALL families of small diameter
(`IsFaithfulTolerance`), which the fluctuation-test agreement above needs.
-/

@[expose] public section

open Filter Topology
open scoped Matrix.Norms.L2Operator

namespace LatticeGauge

/-! ### Off the tolerance: the axial transport -/

section OffTolerance

variable {X ι A : Type*} [Fintype ι] [DecidableEq ι] [CStarAlgebra A] [AddCommGroup X]

/-- **Off both tolerances the averaged contour variables agree**, at any chart radii and with no
faithfulness: both are the axial transport (`contourBarycenter_of_not_mem`). -/
theorem contourBarycenter_eq_of_not_mem {r ε r' ε' : ℝ} {e : ι → X}
    {U : LatticeLink X ι → unitary A} {y : X} {m : ι → ℤ} (hU : U ∉ smallContourSet ε e y m)
    (hU' : U ∉ smallContourSet ε' e y m) :
    contourBarycenter r ε e U y m = contourBarycenter r' ε' e U y m := by
  rw [contourBarycenter_of_not_mem hU, contourBarycenter_of_not_mem hU']

end OffTolerance

variable {ι n : Type*} [Fintype ι] [LinearOrder ι] [Fintype n] [DecidableEq n]

/-- **The symmetrised average (0.12) of the flat field is flat**: for every block size `L`, all
small tolerances `r`, `ε` and every torus. -/
theorem eventually_torusSpecialUnitaryBarycentricBlockAverageMap_one (L : ℕ) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ N : ℕ,
      torusSpecialUnitaryBarycentricBlockAverageMap (ι := ι) (n := n) r ε L N 1 = 1 := by
  have h := eventually_eventually_all_finset (blockOffsets L : Finset (ι → ℤ))
    (p := fun n' r ε ↦ ∀ d : unitary (Matrix n n ℂ),
      NormedSpace.unitaryExpBarycenter r ε (fun _ : contourFamily n' ↦ 1) d = 1)
    fun n' _ ↦ NormedSpace.eventually_unitaryExpBarycenter_const_one
  filter_upwards [h] with r hr
  filter_upwards [hr] with ε hε N
  have hU : toUnitaryField (1 : LatticeLink (ι → ZMod (L * N)) ι →
      Matrix.specialUnitaryGroup n ℂ) = 1 := funext fun _ ↦ map_one _
  have hc (y : ι → ZMod (L * N)) (n' : ι → ℤ) (hn : n' ∈ blockOffsets L) :
      contourBarycenter r ε (Pi.single · 1) (1 : LatticeLink (ι → ZMod (L * N)) ι →
        unitary (Matrix n n ℂ)) y n' = 1 := by
    simp only [contourBarycenter, pathHolonomy_one]
    exact hε n' hn 1
  funext c
  have hgen : torusSpecialUnitaryBarycentricBlockGenerator r ε L N
      (1 : LatticeLink (ι → ZMod (L * N)) ι → Matrix.specialUnitaryGroup n ℂ) c = 0 := by
    refine Subtype.ext ?_
    rw [coe_torusSpecialUnitaryBarycentricBlockGenerator, hU]
    refine (Finset.sum_eq_zero fun n' hn ↦ ?_).trans (ZeroMemClass.coe_zero _).symm
    rw [barycentricBlockLoop, hc _ n' hn, hc _ n' hn, pathHolonomy_one, pathHolonomy_one]
    have hlog : cfc Complex.log (1 : Matrix n n ℂ) = 0 := by
      rw [← map_one (algebraMap ℂ (Matrix n n ℂ)), cfc_algebraMap, Complex.log_one, map_zero]
    simp only [mul_one, inv_one, OneMemClass.coe_one, hlog, smul_zero, neg_zero]
  have hexp : Matrix.specialUnitaryGroup.expTracelessPart (0 : selfAdjoint (Matrix n n ℂ)) = 1 :=
    Subtype.ext (by simp [Matrix.specialUnitaryGroup.coe_expTracelessPart])
  change Matrix.specialUnitaryGroup.expTracelessPart
      (torusSpecialUnitaryBarycentricBlockGenerator r ε L N 1 c) *
    pathHolonomy (Pi.single · 1)
      (1 : LatticeLink (ι → ZMod (L * N)) ι → Matrix.specialUnitaryGroup n ℂ)
      (torusBlockCenter L N c.site) (List.replicate L (c.dir, true)) = 1
  rw [hgen, hexp, pathHolonomy_one, one_mul]

/-- **The extended block average of the flat field is flat** ([CA] I:L828–842): for every block
size `L`, all small tolerances `r`, `ε`, every threshold `ω > 0` and every torus. -/
theorem eventually_torusSpecialUnitaryExtendedBlockAverageMap_one (L : ℕ) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ ω : ℝ, 0 < ω → ∀ N : ℕ,
      torusSpecialUnitaryExtendedBlockAverageMap (ι := ι) (n := n) r ε ω L N 1 = 1 := by
  filter_upwards [eventually_torusSpecialUnitaryBarycentricBlockAverageMap_one (ι := ι)
    (n := n) L] with r hr
  filter_upwards [hr] with ε hε ω hω N
  funext c
  have hmem : (1 : LatticeLink (ι → ZMod (L * N)) ι → Matrix.specialUnitaryGroup n ℂ) ∈
      doubleBlockSmallSet n L N ω c := fun p _ ↦ by
    have h1 : plaquetteHolonomy (Pi.single · 1)
        (1 : LatticeLink (ι → ZMod (L * N)) ι → Matrix.specialUnitaryGroup n ℂ) p = 1 := by
      simp [plaquetteHolonomy, squareHolonomy]
    rw [h1]
    simpa using hω
  rw [torusSpecialUnitaryExtendedBlockAverageMap_of_mem hmem, hε N]

/-! ### The threshold first, the contour tolerance from it -/

-- `eventually_isBarycentricThreshold_mul` (W118 r94) is the carrier's since batch 96.

omit [LinearOrder ι] [DecidableEq n] in
variable (ι n) in
/-- **The contour-tolerance factor** `κ = (2 d L)² √n + 1` (`d = |ι|` directions, rank `n = |n|`):
the contour tolerance set by a threshold `ω` is `κ ω` (`eventually_isBarycentricThreshold_mul`).
[CA] fixes no tolerance (CMP 109 (0.10) has none); any factor above `(2 d L)² √n` serves. -/
noncomputable def contourToleranceFactor (L : ℕ) : ℝ :=
  ((2 * Fintype.card ι * L : ℕ) : ℝ) ^ 2 * √(Fintype.card n) + 1

omit [LinearOrder ι] [DecidableEq n] in
theorem contourToleranceFactor_pos (L : ℕ) : 0 < contourToleranceFactor ι n L := by
  unfold contourToleranceFactor
  positivity

omit [LinearOrder ι] [DecidableEq n] in
variable (ι n) in
/-- **The threshold of a contour tolerance** `ω = ε / κ`, `κ = contourToleranceFactor`: the
threshold whose tolerance `κ ω` is `ε` (`contourToleranceFactor_mul_thresholdOfTolerance`). -/
noncomputable def thresholdOfTolerance (L : ℕ) (ε : ℝ) : ℝ :=
  (contourToleranceFactor ι n L)⁻¹ * ε

omit [LinearOrder ι] [DecidableEq n] in
theorem contourToleranceFactor_mul_thresholdOfTolerance (L : ℕ) (ε : ℝ) :
    contourToleranceFactor ι n L * thresholdOfTolerance ι n L ε = ε := by
  rw [thresholdOfTolerance, ← mul_assoc, mul_inv_cancel₀ (contourToleranceFactor_pos L).ne',
    one_mul]

omit [LinearOrder ι] [DecidableEq n] in
/-- **Choosing the tolerance small is choosing the threshold small**: a property of a tolerance
`ε` and its threshold holds for all small `ε` iff it holds at `(κ ω, ω)` for all small thresholds
`ω`. So a letter `ε` chosen along an order of choice is the threshold `ω_M(L)` chosen at the same
place, with the tolerance `κ ω` set by it. -/
theorem eventually_nhdsGT_thresholdOfTolerance_iff (L : ℕ) {P : ℝ → ℝ → Prop} :
    (∀ᶠ ε in 𝓝[>] (0 : ℝ), P ε (thresholdOfTolerance ι n L ε)) ↔
      ∀ᶠ ω in 𝓝[>] (0 : ℝ), P (contourToleranceFactor ι n L * ω) ω := by
  have hκ := contourToleranceFactor_pos (ι := ι) (n := n) L
  constructor
  · intro h
    filter_upwards [eventually_nhdsGT_zero_mul_left hκ h] with ω hω
    rwa [thresholdOfTolerance, ← mul_assoc, inv_mul_cancel₀ hκ.ne', one_mul] at hω
  · intro h
    filter_upwards [eventually_nhdsGT_zero_mul_left (inv_pos.2 hκ) h] with ε hε
    rwa [← mul_assoc, mul_inv_cancel₀ hκ.ne', one_mul] at hε

/-- **The threshold of a small tolerance is admissible at it** ([CA] I:L808–811): for all small
chart radii `r` and then all small tolerances `ε`, `IsBarycentricThreshold r ε (ε / κ)`
(`eventually_isBarycentricThreshold_mul` read through
`eventually_nhdsGT_thresholdOfTolerance_iff`). -/
theorem eventually_isBarycentricThreshold_thresholdOfTolerance {L : ℕ} [NeZero L] :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      IsBarycentricThreshold ι n L r ε (thresholdOfTolerance ι n L ε) := by
  filter_upwards [eventually_isBarycentricThreshold_mul (ι := ι) (n := n) (L := L)] with r hr
  exact (eventually_nhdsGT_thresholdOfTolerance_iff (ι := ι) (n := n) L
    (P := fun ε ω ↦ IsBarycentricThreshold ι n L r ε ω)).2 hr

/-! ### Faithful tolerances: the carrier's thresholds -/

/-- **Every small threshold is admissible at a faithful pair** ([CA] I:L808–811: the thresholds
`ω_M(L)` at which (0.10)–(0.12) are defined on the sets `S_c`, read at faithful tolerances): for
all small `ω > 0` there are a chart radius `r` and a contour tolerance `ε` (`ε = κ ω`) that are
faithful and at which `ω` is admissible. -/
theorem eventually_exists_isFaithfulTolerance_isBarycentricThreshold {L : ℕ} [NeZero L] :
    ∀ᶠ ω in 𝓝[>] (0 : ℝ), ∃ r ε : ℝ,
      IsFaithfulTolerance ι n L r ε ∧ IsBarycentricThreshold ι n L r ε ω := by
  have hκ := contourToleranceFactor_pos (ι := ι) (n := n) L
  have key : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ᶠ ω in 𝓝[>] (0 : ℝ),
      IsFaithfulTolerance ι n L r (contourToleranceFactor ι n L * ω) ∧
        IsBarycentricThreshold ι n L r (contourToleranceFactor ι n L * ω) ω := by
    filter_upwards [eventually_isFaithfulTolerance (ι := ι) (n := n) L,
      eventually_isBarycentricThreshold_mul (ι := ι) (n := n) (L := L)] with r hf ha
    filter_upwards [eventually_nhdsGT_zero_mul_left hκ hf, ha] with ω hf' ha'
    exact ⟨hf', ha'⟩
  obtain ⟨r, hr⟩ := key.exists
  filter_upwards [hr] with ω hω
  exact ⟨r, _, hω⟩

/-! ### Faithful tolerances give one map

W118 r95's chain (above) with faithfulness in place of a region of small tolerances: at ANY two
faithful pairs the inner means, the averaged contour variables, the generator of (0.12) and the
extended map at a threshold admissible at both agree. -/

section FaithfulMap

variable {L : ℕ} {r ε r' ε' : ℝ}

/-- **At two faithful pairs the inner means (0.10) agree**: for every offset `m` of a block and
every family of unitaries indexed by the contour family of `m`, pairwise within both tolerances,
the carrier's barycenters at the two pairs are equal, whatever the defaults: each is the only
barycenter within its radius (`NormedSpace.IsExpBarycenter.eq_of_unique`). -/
theorem IsFaithfulTolerance.unitaryExpBarycenter_eq (hf : IsFaithfulTolerance ι n L r ε)
    (hf' : IsFaithfulTolerance ι n L r' ε') {m : ι → ℤ}
    (hm : m ∈ (blockOffsets L : Finset (ι → ℤ)))
    (U : contourFamily m → unitary (Matrix n n ℂ)) (d d' : unitary (Matrix n n ℂ))
    (hU : ∀ j k, ‖(U j : Matrix n n ℂ) - U k‖ < ε)
    (hU' : ∀ j k, ‖(U j : Matrix n n ℂ) - U k‖ < ε') :
    NormedSpace.unitaryExpBarycenter r ε U d = NormedSpace.unitaryExpBarycenter r' ε' U d' :=
  Subtype.ext (NormedSpace.IsExpBarycenter.eq_of_unique (hf m hm U d hU).1 (hf m hm U d hU).2
    (hf' m hm U d' hU').1 (hf' m hm U d' hU').2)

/-- **At two faithful pairs the averaged contour variables (0.11) agree** on every lattice, for
every offset of a block and every field whose contours carry transports within both tolerances
(`IsFaithfulTolerance.unitaryExpBarycenter_eq`). -/
theorem IsFaithfulTolerance.contourBarycenter_eq (hf : IsFaithfulTolerance ι n L r ε)
    (hf' : IsFaithfulTolerance ι n L r' ε') {m : ι → ℤ}
    (hm : m ∈ (blockOffsets L : Finset (ι → ℤ))) {X : Type*} [AddCommGroup X] (e : ι → X)
    (U : LatticeLink X ι → unitary (Matrix n n ℂ)) (y : X) (hU : U ∈ smallContourSet ε e y m)
    (hU' : U ∈ smallContourSet ε' e y m) :
    contourBarycenter r ε e U y m = contourBarycenter r' ε' e U y m :=
  hf.unitaryExpBarycenter_eq hf' hm _ _ _ (fun j k ↦ hU j j.2 k k.2) fun j k ↦ hU' j j.2 k k.2

/-- **At two faithful pairs the averaged contour variables (0.11) agree where the contours are
close or far**: wherever the transports along the contours from `y` are within both tolerances or
within neither (the two membership tests agree). Within both by faithfulness
(`IsFaithfulTolerance.contourBarycenter_eq`), within neither as the axial transport
(`contourBarycenter_eq_of_not_mem`). In the band, within exactly one tolerance, they agree iff the
axial transport is the barycenter (`IsFaithfulTolerance.contourBarycenter_eq_iff_of_band`). -/
theorem IsFaithfulTolerance.contourBarycenter_eq_of_mem_iff (hf : IsFaithfulTolerance ι n L r ε)
    (hf' : IsFaithfulTolerance ι n L r' ε') {m : ι → ℤ}
    (hm : m ∈ (blockOffsets L : Finset (ι → ℤ))) {X : Type*} [AddCommGroup X] (e : ι → X)
    (U : LatticeLink X ι → unitary (Matrix n n ℂ)) (y : X)
    (hU : U ∈ smallContourSet ε e y m ↔ U ∈ smallContourSet ε' e y m) :
    contourBarycenter r ε e U y m = contourBarycenter r' ε' e U y m := by
  by_cases h : U ∈ smallContourSet ε e y m
  · exact hf.contourBarycenter_eq hf' hm e U y h (hU.1 h)
  · exact contourBarycenter_eq_of_not_mem h (mt hU.2 h)

/-- **In the band between two tolerances the averaged contour variables agree exactly when the
axial transport is the barycenter**: for a field whose contours from `y` carry transports within
`ε'` but not within `ε`, the variable at `(r, ε)` is the axial transport
(`contourBarycenter_of_not_mem`) and the one at a faithful pair `(r', ε')` is the only exponential
barycenter within `r'` of the transports, so they are equal iff the axial transport is an
exponential barycenter within `r'` of the transports. -/
theorem IsFaithfulTolerance.contourBarycenter_eq_iff_of_band
    (hf' : IsFaithfulTolerance ι n L r' ε') {m : ι → ℤ}
    (hm : m ∈ (blockOffsets L : Finset (ι → ℤ))) {X : Type*} [AddCommGroup X] (e : ι → X)
    (U : LatticeLink X ι → unitary (Matrix n n ℂ)) (y : X) (hU : U ∉ smallContourSet ε e y m)
    (hU' : U ∈ smallContourSet ε' e y m) :
    contourBarycenter r ε e U y m = contourBarycenter r' ε' e U y m ↔
      NormedSpace.IsExpBarycenter r'
        (fun Γ : contourFamily m ↦ ((pathHolonomy e U y Γ : unitary (Matrix n n ℂ)) :
          Matrix n n ℂ))
        ((pathHolonomy e U y (axialWord (Finset.univ : Finset ι).toList m) :
          unitary (Matrix n n ℂ)) : Matrix n n ℂ) := by
  have H := hf' m hm (fun Γ : contourFamily m ↦ pathHolonomy e U y Γ)
    (pathHolonomy e U y (axialWord (Finset.univ : Finset ι).toList m))
    fun j k ↦ hU' j j.2 k k.2
  rw [contourBarycenter_of_not_mem hU]
  unfold contourBarycenter
  constructor
  · intro h
    rw [h]
    exact H.1
  · exact fun h ↦ Subtype.ext (H.2 _ h)

/-- **Faithfulness passes to smaller tolerances**: a family within the smaller tolerance is within
the larger one, where the barycenter is the only one within `r`, and the carrier's barycenter at the
smaller tolerance is that barycenter (`NormedSpace.unitaryExpBarycenter_eq_of_unique`). -/
theorem IsFaithfulTolerance.mono (hf : IsFaithfulTolerance ι n L r ε) {ε₁ : ℝ} (h : ε₁ ≤ ε) :
    IsFaithfulTolerance ι n L r ε₁ := by
  intro m hm U d hU
  obtain ⟨hV, hu⟩ := hf m hm U d fun j k ↦ (hU j k).trans_le h
  rw [NormedSpace.unitaryExpBarycenter_eq_of_unique d hU hV hu]
  exact ⟨hV, hu⟩

/-- **The contours of the offset `(1, 1, 0, 0)`** in four directions: the two words `e₀ e₁` and
`e₁ e₀` (the directions of offset `0` add no step, `contourFamily` removes duplicates). -/
theorem contourFamily_one_one_zero_zero : contourFamily (![1, 1, 0, 0] : Fin 4 → ℤ) =
    {[((0 : Fin 4), true), (1, true)], [(1, true), (0, true)]} := by
  have key : ∀ o ∈ List.permutations' [(0 : Fin 4), 1, 2, 3],
      axialWord o (![1, 1, 0, 0] : Fin 4 → ℤ) = [((0 : Fin 4), true), (1, true)] ∨
        axialWord o (![1, 1, 0, 0] : Fin 4 → ℤ) = [(1, true), (0, true)] := by decide
  ext w
  rw [mem_contourFamily, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨o, ho, ho', rfl⟩
    refine key o (List.mem_permutations'.2 ((List.perm_ext_iff_of_nodup ho (by decide)).2
      fun μ ↦ ?_))
    simp only [ho' μ, true_iff]
    fin_cases μ <;> decide
  · rintro (rfl | rfl)
    · exact ⟨[0, 1, 2, 3], by decide, by decide, by decide⟩
    · exact ⟨[1, 0, 2, 3], by decide, by decide, by decide⟩

open Complex in
/-- **In the band the test variables at two faithful pairs DIFFER** (Codex RV22 §4; `SU(2)`, the
offset `(1, 1, 0, 0)` of a block of side `L ≥ 3`): for every faithful pair `(r, ε')` with
`r, ε' > 0`, on every torus `(ℤ/LN)⁴` and at every site `y`, there are `t > 0`, a smaller tolerance
`0 < ε < ε'` at which `(r, ε)` is faithful too, and an `SU(2)` field with the one link
`U(y, e₀) = h = diag (e^{it}, e^{-it})` and `1` on every other link, such that the transports along
the two contours of the offset (`h` and `1`) are within `ε'` and not within `ε`, the averaged
contour variable at `(r, ε')` is their barycenter `diag (e^{it/2}, e^{-it/2})`, the one at
`(r, ε)` is the axial transport (the carrier's default where CMP 109 (0.11) is not defined,
`contourBarycenter_of_not_mem`), and the `SU(2)` contour variables
(`specialUnitaryContourBarycenter`) at the two pairs differ. So the carrier's barycentric
contour variables at two faithful pairs are NOT the same: the axial transport is not the barycenter
(`IsFaithfulTolerance.contourBarycenter_eq_iff_of_band`). This is why the fluctuation tests read
the mean (0.10) in `sl(n, ℂ)` and no tolerance (`levelContourVariable`, W118 r108). NOT claimed:
that the field is a minimum or is met by a constructed run. -/
theorem IsFaithfulTolerance.exists_specialUnitaryContourBarycenter_ne (hL : 3 ≤ L)
    (hf : IsFaithfulTolerance (Fin 4) (Fin 2) L r ε') (hr : 0 < r) (hε' : 0 < ε')
    (N : ℕ) [NeZero N] (y : Fin 4 → ZMod (L * N)) :
    ∃ (t ε : ℝ) (U : LatticeLink (Fin 4 → ZMod (L * N)) (Fin 4) →
        Matrix.specialUnitaryGroup (Fin 2) ℂ),
      0 < t ∧ 0 < ε ∧ ε < ε' ∧ IsFaithfulTolerance (Fin 4) (Fin 2) L r ε ∧
      (U ⟨y, 0⟩ : Matrix (Fin 2) (Fin 2) ℂ) =
        Matrix.diagonal ![Complex.exp (t * I), Complex.exp (-(t * I))] ∧
      (∀ l, l ≠ ⟨y, 0⟩ → U l = 1) ∧
      toUnitaryField U ∈ smallContourSet ε' (Pi.single · 1) y ![1, 1, 0, 0] ∧
      toUnitaryField U ∉ smallContourSet ε (Pi.single · 1) y ![1, 1, 0, 0] ∧
      ((contourBarycenter r ε' (Pi.single · 1) (toUnitaryField U) y ![1, 1, 0, 0] :
        unitary (Matrix (Fin 2) (Fin 2) ℂ)) : Matrix (Fin 2) (Fin 2) ℂ) =
        Matrix.diagonal ![Complex.exp (t / 2 * I), Complex.exp (-(t / 2 * I))] ∧
      contourBarycenter r ε (Pi.single · 1) (toUnitaryField U) y ![1, 1, 0, 0] =
        pathHolonomy (Pi.single · 1) (toUnitaryField U) y
          (axialWord (Finset.univ : Finset (Fin 4)).toList ![1, 1, 0, 0]) ∧
      specialUnitaryContourBarycenter r ε U y ![1, 1, 0, 0] ≠
        specialUnitaryContourBarycenter r ε' U y ![1, 1, 0, 0] := by
  classical
  let +nondep : NormedAlgebra ℚ (Matrix (Fin 2) (Fin 2) ℂ) := .restrictScalars ℚ ℂ _
  set X₁ : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![I, -I] with hX₁
  set D : ℝ → Matrix (Fin 2) (Fin 2) ℂ :=
    fun s ↦ Matrix.diagonal ![Complex.exp (s * I), Complex.exp (-(s * I))] with hD
  have hexp : ∀ s : ℝ, NormedSpace.exp ((s : ℂ) • X₁) = D s := by
    intro s
    have h1 : (s : ℂ) • X₁ = Matrix.diagonal ![(s : ℂ) * I, -((s : ℂ) * I)] := by
      rw [hX₁, ← Matrix.diagonal_smul]
      congr 1
      funext i
      fin_cases i <;> simp
    rw [h1]
    refine (Matrix.exp_diagonal _).trans ?_
    rw [Pi.exp_def]
    congr 1
    funext i
    fin_cases i <;> simp [Complex.exp_eq_exp_ℂ]
  -- the small parameter
  have hc : Continuous fun s : ℝ ↦ (s : ℂ) • X₁ := continuous_ofReal.smul continuous_const
  have h₁ : ∀ᶠ s : ℝ in 𝓝 0, ‖(↑s : ℂ) • X₁‖ < r :=
    (hc.norm.tendsto 0).eventually_lt_const (by simpa using hr)
  have h₂ : ∀ᶠ s : ℝ in 𝓝 0,
      ‖NormedSpace.exp ((↑s : ℂ) • X₁) * NormedSpace.exp ((↑s : ℂ) • X₁) - 1‖ < ε' :=
    ((((NormedSpace.exp_continuous.comp hc).mul (NormedSpace.exp_continuous.comp hc)).sub
        continuous_const).norm.tendsto 0).eventually_lt_const
      (by simpa [NormedSpace.exp_zero] using hε')
  have hπ : ∀ᶠ s : ℝ in 𝓝 0, s < Real.pi / 2 := eventually_lt_nhds (by positivity)
  obtain ⟨s, ⟨⟨hsr, hsε⟩, hsπ⟩, hs0⟩ := ((((h₁.and h₂).and hπ).filter_mono
    nhdsWithin_le_nhds).and (eventually_mem_nhdsWithin (s := Set.Ioi (0 : ℝ)) (a := 0))).exists
  have hs0' : 0 < s := hs0
  rw [hexp] at hsε
  have hD2 : ∀ s : ℝ, D s * D s = D (2 * s) := by
    intro s
    simp only [hD, Matrix.diagonal_mul_diagonal]
    congr 1
    funext i
    fin_cases i <;> simp [← Complex.exp_add] <;> ring_nf
  have hmem : ∀ s : ℝ, D s ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ := by
    intro s
    rw [Matrix.mem_specialUnitaryGroup_iff, Matrix.mem_unitaryGroup_iff]
    refine ⟨?_, ?_⟩
    · simp only [hD, Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose,
        Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
      congr 1
      funext i
      fin_cases i <;> simp [← Complex.exp_conj, ← Complex.exp_add]
    · simp [hD, Matrix.det_diagonal, Fin.prod_univ_two, ← Complex.exp_add]
  have hD1 : D (2 * s) ≠ 1 := by
    intro h1
    have h00 := congrFun (congrFun h1 0) 0
    simp only [hD, Matrix.diagonal_apply_eq, Matrix.one_apply_eq] at h00
    obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.1 h00
    have him := congrArg Complex.im hn
    simp at him
    have hn0 : (0 : ℝ) < n := by nlinarith [Real.pi_pos]
    have hn1 : (n : ℝ) < 1 := by nlinarith [Real.pi_pos]
    have h0 : (0 : ℤ) < n := by exact_mod_cast hn0
    have h1' : n < 1 := by exact_mod_cast hn1
    omega
  -- the field: one link `h = B * B`, `B = diag (e^{is}, e^{-is})`
  set B : Matrix.specialUnitaryGroup (Fin 2) ℂ := ⟨D s, hmem s⟩ with hB
  set h : Matrix.specialUnitaryGroup (Fin 2) ℂ := B * B with hh
  have hhD : (h : Matrix (Fin 2) (Fin 2) ℂ) = D (2 * s) := hD2 s
  have hh1 : h ≠ 1 := fun e ↦ hD1 (hhD.symm.trans (congrArg Subtype.val e))
  have hB1 : B ≠ 1 := fun e ↦ hh1 (by rw [hh, e, mul_one])
  have hBh : h ≠ B := fun e ↦ hB1 (mul_left_cancel (a := B) (e.trans (mul_one B).symm))
  set U : LatticeLink (Fin 4 → ZMod (L * N)) (Fin 4) → Matrix.specialUnitaryGroup (Fin 2) ℂ :=
    fun l ↦ if l = ⟨y, 0⟩ then h else 1 with hU
  have hne : (Pi.single (1 : Fin 4) (1 : ZMod (L * N)) : Fin 4 → ZMod (L * N)) ≠ 0 := by
    have : Fact (1 < L * N) := ⟨by have := NeZero.pos N; nlinarith⟩
    intro h0
    have := congrFun h0 1
    simp at this
  have hT01 : pathHolonomy (Pi.single · 1) (toUnitaryField U) y [(0, true), (1, true)] =
      Matrix.specialUnitaryGroup.toUnitary h := by
    simp [pathHolonomy, stepTransport, stepTarget, toUnitaryField, hU]
  have hT10 : pathHolonomy (Pi.single · 1) (toUnitaryField U) y [(1, true), (0, true)] = 1 := by
    simp [pathHolonomy, stepTransport, stepTarget, toUnitaryField, hU, hne]
  have hF := contourFamily_one_one_zero_zero
  have hmemF : ∀ Γ ∈ contourFamily (![1, 1, 0, 0] : Fin 4 → ℤ),
      Γ = [(0, true), (1, true)] ∨ Γ = [(1, true), (0, true)] := fun Γ hΓ ↦ by
    rwa [hF, Finset.mem_insert, Finset.mem_singleton] at hΓ
  have hm : (![1, 1, 0, 0] : Fin 4 → ℤ) ∈ (blockOffsets L : Finset (Fin 4 → ℤ)) := by
    rw [mem_blockOffsets]
    intro μ
    fin_cases μ <;> simp <;> omega
  have hpos : 0 < ‖(h : Matrix (Fin 2) (Fin 2) ℂ) - 1‖ :=
    norm_pos_iff.2 (sub_ne_zero.2 fun e ↦ hh1 (Subtype.ext e))
  have hsε' : ‖(h : Matrix (Fin 2) (Fin 2) ℂ) - 1‖ < ε' := by rw [hhD, ← hD2]; exact hsε
  have hin : toUnitaryField U ∈ smallContourSet ε' (Pi.single · 1) y ![1, 1, 0, 0] := by
    intro Γ hΓ Γ' hΓ'
    rcases hmemF Γ hΓ with rfl | rfl <;> rcases hmemF Γ' hΓ' with rfl | rfl <;>
      simp only [hT01, hT10, sub_self, norm_zero, hε', Matrix.specialUnitaryGroup.coe_toUnitary,
        OneMemClass.coe_one]
    · exact hsε'
    · rwa [norm_sub_rev]
  have hout : toUnitaryField U ∉
      smallContourSet (‖(h : Matrix (Fin 2) (Fin 2) ℂ) - 1‖ / 2) (Pi.single · 1) y
        ![1, 1, 0, 0] := by
    intro hU'
    have := hU' [(0, true), (1, true)] (by rw [hF]; simp) [(1, true), (0, true)]
      (by rw [hF]; simp)
    rw [hT01, hT10] at this
    simp only [Matrix.specialUnitaryGroup.coe_toUnitary, OneMemClass.coe_one] at this
    linarith
  -- the barycenter at `(r, ε')`
  have hsum : ∑ Γ : contourFamily (![1, 1, 0, 0] : Fin 4 → ℤ),
      (if (Γ : List (Fin 4 × Bool)) = [(0, true), (1, true)] then (↑s : ℂ) • X₁
        else -((↑s : ℂ) • X₁)) = 0 := by
    rw [Finset.sum_coe_sort (contourFamily (![1, 1, 0, 0] : Fin 4 → ℤ))
      (fun Γ ↦ if Γ = [(0, true), (1, true)] then (↑s : ℂ) • X₁ else -((↑s : ℂ) • X₁)), hF,
      Finset.sum_pair (by decide)]
    simp
  have hb := NormedSpace.isExpBarycenter_ite_mul_self
    (fun Γ : contourFamily (![1, 1, 0, 0] : Fin 4 → ℤ) ↦
      (Γ : List (Fin 4 × Bool)) = [(0, true), (1, true)]) hsr (hexp s) hsum
  have hfam : (fun Γ : contourFamily (![1, 1, 0, 0] : Fin 4 → ℤ) ↦
      ((pathHolonomy (Pi.single · 1) (toUnitaryField U) y Γ : unitary (Matrix (Fin 2) (Fin 2) ℂ)) :
        Matrix (Fin 2) (Fin 2) ℂ)) = fun Γ : contourFamily (![1, 1, 0, 0] : Fin 4 → ℤ) ↦
      if (Γ : List (Fin 4 × Bool)) = [(0, true), (1, true)] then D s * D s else 1 := by
    funext ⟨Γ, hΓ⟩
    rcases hmemF Γ hΓ with rfl | rfl
    · simp only [hT01, ite_true, Matrix.specialUnitaryGroup.coe_toUnitary]
      rfl
    · simp [hT10]
  rw [← hfam] at hb
  have hval' : ((contourBarycenter r ε' (Pi.single · 1) (toUnitaryField U) y ![1, 1, 0, 0] :
      unitary (Matrix (Fin 2) (Fin 2) ℂ)) : Matrix (Fin 2) (Fin 2) ℂ) = D s :=
    ((hf _ hm (fun Γ : contourFamily (![1, 1, 0, 0] : Fin 4 → ℤ) ↦
      pathHolonomy (Pi.single · 1) (toUnitaryField U) y Γ) _ fun j k ↦ hin j j.2 k k.2).2
        (D s) hb).symm
  have hval := contourBarycenter_of_not_mem (r := r) hout
  have hax : pathHolonomy (Pi.single · 1) (toUnitaryField U) y
      (axialWord (Finset.univ : Finset (Fin 4)).toList ![1, 1, 0, 0]) =
        Matrix.specialUnitaryGroup.toUnitary h ∨
      pathHolonomy (Pi.single · 1) (toUnitaryField U) y
        (axialWord (Finset.univ : Finset (Fin 4)).toList ![1, 1, 0, 0]) = 1 := by
    rcases hmemF _ (axialWord_mem_contourFamily _) with h' | h' <;> rw [h']
    · exact Or.inl hT01
    · exact Or.inr hT10
  have hmε' : ((contourBarycenter r ε' (Pi.single · 1) (toUnitaryField U) y ![1, 1, 0, 0] :
      unitary (Matrix (Fin 2) (Fin 2) ℂ)) : Matrix (Fin 2) (Fin 2) ℂ) ∈
        Matrix.specialUnitaryGroup (Fin 2) ℂ := hval' ▸ hmem s
  have hmε : ((contourBarycenter r (‖(h : Matrix (Fin 2) (Fin 2) ℂ) - 1‖ / 2) (Pi.single · 1)
      (toUnitaryField U) y ![1, 1, 0, 0] : unitary (Matrix (Fin 2) (Fin 2) ℂ)) :
        Matrix (Fin 2) (Fin 2) ℂ) ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ := by
    rw [hval]
    rcases hax with h' | h' <;> rw [h']
    · exact h.2
    · exact one_mem _
  refine ⟨2 * s, ‖(h : Matrix (Fin 2) (Fin 2) ℂ) - 1‖ / 2, U, by positivity, half_pos hpos,
    by linarith, hf.mono (by linarith), ?_, fun l hl ↦ by simp [hU, hl], hin, hout, ?_, hval,
    fun heq ↦ ?_⟩
  · simp only [hU, ite_true]
    exact hhD
  · rw [hval']
    have h2 : ((2 * s : ℝ) : ℂ) / 2 = s := by push_cast; ring
    rw [h2]
  · have e := congrArg
      (fun x : Matrix.specialUnitaryGroup (Fin 2) ℂ ↦ (x : Matrix (Fin 2) (Fin 2) ℂ)) heq
    unfold specialUnitaryContourBarycenter at e
    rw [dite_eq_left hmε, dite_eq_left hmε'] at e
    simp only at e
    rw [hval', hval] at e
    rcases hax with h' | h' <;> rw [h'] at e
    · exact hBh (Subtype.ext e)
    · exact hB1 (Subtype.ext e.symm)

/-- **At two faithful pairs the generator of the block average (0.12) agrees** on the domain of
(0.12) at both pairs: its loops read the averaged contour variables only
(`IsFaithfulTolerance.contourBarycenter_eq`). -/
theorem IsFaithfulTolerance.barycentricBlockAverageGenerator_eq
    (hf : IsFaithfulTolerance ι n L r ε) (hf' : IsFaithfulTolerance ι n L r' ε') {X : Type*}
    [AddCommGroup X] (e : ι → X) (U : LatticeLink X ι → unitary (Matrix n n ℂ)) (y : X) (μ : ι)
    (hU : U ∈ barycentricBlockAverageDomain r ε e L y μ)
    (hU' : U ∈ barycentricBlockAverageDomain r' ε' e L y μ) :
    barycentricBlockAverageGenerator r ε e L U y μ =
      barycentricBlockAverageGenerator r' ε' e L U y μ := by
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  rw [barycentricBlockLoop, barycentricBlockLoop,
    hf.contourBarycenter_eq hf' hm e U y (hU m hm).1 (hU' m hm).1,
    hf.contourBarycenter_eq hf' hm e U (y + L • e μ) (hU m hm).2.1 (hU' m hm).2.1]

/-- **At two faithful pairs the special unitary block average (0.12) agrees** on a coarse link
`c` of every torus, for every field in the domain of (0.12) on `c` at both pairs
(`IsFaithfulTolerance.barycentricBlockAverageGenerator_eq`). -/
theorem IsFaithfulTolerance.torusSpecialUnitaryBarycentricBlockAverageMap_eq
    (hf : IsFaithfulTolerance ι n L r ε) (hf' : IsFaithfulTolerance ι n L r' ε') (N : ℕ)
    (U : LatticeLink (ι → ZMod (L * N)) ι → Matrix.specialUnitaryGroup n ℂ)
    (c : LatticeLink (ι → ZMod N) ι)
    (hU : toUnitaryField U ∈ barycentricBlockAverageDomain r ε (Pi.single · 1) L
      (torusBlockCenter L N c.site) c.dir)
    (hU' : toUnitaryField U ∈ barycentricBlockAverageDomain r' ε' (Pi.single · 1) L
      (torusBlockCenter L N c.site) c.dir) :
    torusSpecialUnitaryBarycentricBlockAverageMap r ε L N U c =
      torusSpecialUnitaryBarycentricBlockAverageMap r' ε' L N U c := by
  have h : torusSpecialUnitaryBarycentricBlockGenerator r ε L N U c =
      torusSpecialUnitaryBarycentricBlockGenerator r' ε' L N U c :=
    Subtype.ext (hf.barycentricBlockAverageGenerator_eq hf' _ _ _ _ hU hU')
  simp only [torusSpecialUnitaryBarycentricBlockAverageMap, h]

/-- **At a threshold the extended block average is the same at every two faithful pairs at which
it is admissible** ([CA] I:L808–842 fix one map at `ω_M(L)`), on every torus: on `S_c` both are
the symmetrised average (0.12) of a field in its domain at both pairs
(`IsFaithfulTolerance.torusSpecialUnitaryBarycentricBlockAverageMap_eq`); off `S_c` no tolerance
is read. No region of small tolerances is assumed (compare
`exists_torusSpecialUnitaryExtendedBlockAverageMap_eq`). -/
theorem IsFaithfulTolerance.torusSpecialUnitaryExtendedBlockAverageMap_eq {ω : ℝ}
    (hf : IsFaithfulTolerance ι n L r ε) (hf' : IsFaithfulTolerance ι n L r' ε')
    (hω : IsBarycentricThreshold ι n L r ε ω) (hω' : IsBarycentricThreshold ι n L r' ε' ω)
    (N : ℕ) [NeZero N] :
    torusSpecialUnitaryExtendedBlockAverageMap r ε ω L N =
      torusSpecialUnitaryExtendedBlockAverageMap (ι := ι) (n := n) r' ε' ω L N := by
  funext U c
  by_cases hU : U ∈ doubleBlockSmallSet n L N ω c
  · rw [torusSpecialUnitaryExtendedBlockAverageMap_of_mem hU,
      torusSpecialUnitaryExtendedBlockAverageMap_of_mem hU]
    exact hf.torusSpecialUnitaryBarycentricBlockAverageMap_eq hf' N U c (hω.2 N c U hU)
      (hω'.2 N c U hU)
  · simp only [torusSpecialUnitaryExtendedBlockAverageMap, hU, ↓reduceIte]

/-- **[CA]'s averaging map at a threshold, read at faithful tolerances** ([CA] I:L808–842:
`ω_M(L)` is fixed once and `𝓜` is one map on the fields of `𝒱_k`): there is a map `𝓜 ω` of the
threshold alone such that every small threshold is admissible at a faithful pair, and at EVERY
faithful pair at which `ω` is admissible the carrier's extended block average at `ω` is `𝓜 ω`
on every torus (`IsFaithfulTolerance.torusSpecialUnitaryExtendedBlockAverageMap_eq`). -/
theorem exists_eq_torusSpecialUnitaryExtendedBlockAverageMap_of_isFaithfulTolerance [NeZero L] :
    ∃ 𝓜 : ℝ → ∀ N : ℕ, (LatticeLink (ι → ZMod (L * N)) ι → Matrix.specialUnitaryGroup n ℂ) →
        LatticeLink (ι → ZMod N) ι → Matrix.specialUnitaryGroup n ℂ,
      (∀ᶠ ω in 𝓝[>] (0 : ℝ), ∃ r ε : ℝ,
        IsFaithfulTolerance ι n L r ε ∧ IsBarycentricThreshold ι n L r ε ω) ∧
      ∀ r ε ω : ℝ, IsFaithfulTolerance ι n L r ε → IsBarycentricThreshold ι n L r ε ω →
        ∀ (N : ℕ) [NeZero N], torusSpecialUnitaryExtendedBlockAverageMap r ε ω L N = 𝓜 ω N := by
  classical
  refine ⟨fun ω N ↦ if h : ∃ p : ℝ × ℝ, IsFaithfulTolerance ι n L p.1 p.2 ∧
      IsBarycentricThreshold ι n L p.1 p.2 ω then
      torusSpecialUnitaryExtendedBlockAverageMap h.choose.1 h.choose.2 ω L N
    else torusSpecialUnitaryExtendedBlockAverageMap 1 1 ω L N,
    eventually_exists_isFaithfulTolerance_isBarycentricThreshold, fun r ε ω hf hω N _ ↦ ?_⟩
  have h : ∃ p : ℝ × ℝ, IsFaithfulTolerance ι n L p.1 p.2 ∧
      IsBarycentricThreshold ι n L p.1 p.2 ω := ⟨(r, ε), hf, hω⟩
  simp only [h, ↓reduceDIte]
  exact hf.torusSpecialUnitaryExtendedBlockAverageMap_eq h.choose_spec.1 hω h.choose_spec.2 N

end FaithfulMap

/-! ### Faithful tolerances and the carrier's barycentric contour variable

The fluctuation tests of the run (`levelContourVariable` (CMP 109 (0.11)), the axial gauge
`domainContourGauge` (CMP 109 (2.3)), the critical configuration `domainStepCritical` and the
fluctuation small-field set `fluctuationSmallSet` (CMP 119 (3.16))) read the mean (0.10) in
`sl(n, ℂ)` (`specialUnitaryContourLieMean`) and no tolerance (W118 r108, coordinator ruling r107-2).
The carrier's barycentric variable `specialUnitaryContourBarycenter r ε` keeps its band behaviour:
at two faithful pairs it agrees wherever the contours are within both tolerances or within neither
(`IsFaithfulTolerance.specialUnitaryContourBarycenter_eq`); in the band it can differ
(`IsFaithfulTolerance.exists_specialUnitaryContourBarycenter_ne`). Near the diagonal it is the
mean (`eventually_specialUnitaryContourBarycenter_eq_lieMean`). -/

section FaithfulTests

open LargeField

variable {L : ℕ} {r ε r' ε' : ℝ}

/-- **At two faithful pairs the averaged contour variables in `SU(n)` agree** (CMP 109 (0.11)), on
every torus, at every offset of a block, for every field whose contours from `y` carry transports
within both tolerances or within neither (`IsFaithfulTolerance.contourBarycenter_eq_of_mem_iff`). -/
theorem IsFaithfulTolerance.specialUnitaryContourBarycenter_eq
    (hf : IsFaithfulTolerance ι n L r ε) (hf' : IsFaithfulTolerance ι n L r' ε') {N : ℕ}
    (U : LatticeLink (ι → ZMod (L * N)) ι → Matrix.specialUnitaryGroup n ℂ)
    (y : ι → ZMod (L * N)) {q : ι → ℤ} (hq : q ∈ (blockOffsets L : Finset (ι → ℤ)))
    (hU : toUnitaryField U ∈ smallContourSet ε (Pi.single · 1) y q ↔
      toUnitaryField U ∈ smallContourSet ε' (Pi.single · 1) y q) :
    specialUnitaryContourBarycenter r ε U y q = specialUnitaryContourBarycenter r' ε' U y q := by
  have h := hf.contourBarycenter_eq_of_mem_iff hf' hq (Pi.single · 1) (toUnitaryField U) y hU
  unfold specialUnitaryContourBarycenter
  rw [h]

end FaithfulTests

/-! ### No fallback to `1`: faithful pairs of small radius, and every faithful pair for `SU(2)` -/

/-! ### A faithful pair with the `SU(k)` fallback, in every rank `k ≥ 1000` (Codex rs105)

The pair `(1/8, 1/100)` is faithful in every rank (`isFaithfulTolerance_one_eighth`, from the
uniform barycenter theorem `NormedSpace.exists_unitary_isExpBarycenter_one_eighth`), and in rank
`k ≥ 1000` a central `SU(k)` link puts the barycenter of the two contours of the offset
`(1, 1, 0, 0)` at `e^{-πi/k} 1`, of determinant `-1`
(`exists_specialUnitaryContourBarycenter_eq_one`): the `SU(k)` test variable is the fallback `1`
at a faithful pair (`isFaithfulTolerance_one_eighth_not_isSpecialUnitaryTolerance`). So the
rank-2 theorem `IsFaithfulTolerance.isSpecialUnitaryTolerance_two` does not extend to every rank.
This is a counterexample to the CARRIER implication (faithful ⇒ no fallback), not to CMP 109
(0.9): the witnesses `±πi/k · 1` have nonzero trace, they are not `su(k)` logarithms. In four
directions every faithful pair has `ε ≤ √3` (`IsFaithfulTolerance.le_sqrt_three`, a cyclic
symmetry of the six contours of `(1, 1, 1, 0)`), so the `SU(3)` family `(e^{-2πi/3} 1, 1)`, which
needs `ε > √3`, is at no faithful pair; ranks `3 ≤ k < 1000` stay open. -/

/-- **The pair `(1/8, 1/100)` is faithful**, at every block side, in every rank and every
dimension (Codex rs105 §5.2): every contour family of transports within `1/100` of each other has
exactly one exponential barycenter within `1/8` among all matrices, and it is unitary
(`NormedSpace.exists_unitary_isExpBarycenter_one_eighth`; the constants depend neither on the rank
nor on the number of contours). -/
theorem isFaithfulTolerance_one_eighth (L : ℕ) : IsFaithfulTolerance ι n L (1 / 8) (1 / 100) := by
  intro m _ U d hU
  obtain ⟨V, hV, hu⟩ := NormedSpace.exists_unitary_isExpBarycenter_one_eighth U hU
  rw [NormedSpace.unitaryExpBarycenter_eq_of_unique d hU hV hu]
  exact ⟨hV, hu⟩

open Complex in
/-- **At the faithful pair `(1/8, 1/100)` the `SU(k)` contour variable falls back to `1`**, in
every rank `k ≥ 1000` (Codex rs105 §3, Theorem B; the offset `(1, 1, 0, 0)` of a block of side
`L ≥ 3`): on every torus `(ℤ/LN)⁴` and at every site `y`, the `SU(k)` field with the one link
`U(y, e₀) = e^{-2πi/k} 1` and `1` on every other link has its two contour transports (`U(y, e₀)`
and `1`) within `1/100`; its averaged contour variable at `(1/8, 1/100)` is their only
barycenter `e^{-πi/k} 1` (`isFaithfulTolerance_one_eighth`), of determinant `-1`, so its `SU(k)`
contour variable is the fallback `1`. For `k = 1000`, `L = 13`, `N = 2` this is the field on
`(ℤ/26)⁴` of rs105. -/
theorem exists_specialUnitaryContourBarycenter_eq_one {k L : ℕ} (hk : 1000 ≤ k) (hL : 3 ≤ L)
    (N : ℕ) [NeZero N] (y : Fin 4 → ZMod (L * N)) :
    ∃ U : LatticeLink (Fin 4 → ZMod (L * N)) (Fin 4) → Matrix.specialUnitaryGroup (Fin k) ℂ,
      (U ⟨y, 0⟩ : Matrix (Fin k) (Fin k) ℂ) = Complex.exp (-(2 * Real.pi / k) * I) • 1 ∧
      (∀ l, l ≠ ⟨y, 0⟩ → U l = 1) ∧
      toUnitaryField U ∈ smallContourSet (1 / 100) (Pi.single · 1) y ![1, 1, 0, 0] ∧
      ((contourBarycenter (1 / 8) (1 / 100) (Pi.single · 1) (toUnitaryField U) y ![1, 1, 0, 0] :
        unitary (Matrix (Fin k) (Fin k) ℂ)) : Matrix (Fin k) (Fin k) ℂ) =
          Complex.exp (-(Real.pi / k) * I) • 1 ∧
      ((contourBarycenter (1 / 8) (1 / 100) (Pi.single · 1) (toUnitaryField U) y ![1, 1, 0, 0] :
        unitary (Matrix (Fin k) (Fin k) ℂ)) : Matrix (Fin k) (Fin k) ℂ).det = -1 ∧
      specialUnitaryContourBarycenter (1 / 8) (1 / 100) U y ![1, 1, 0, 0] = 1 := by
  classical
  let +nondep : NormedAlgebra ℚ (Matrix (Fin k) (Fin k) ℂ) := .restrictScalars ℚ ℂ _
  have : NeZero k := ⟨by omega⟩
  have hk0 : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have hkR : (1000 : ℝ) ≤ k := by exact_mod_cast hk
  have hπ := Real.pi_lt_d2
  have hπ0 := Real.pi_pos
  set c : ℂ := -(Real.pi / k) * I with hc
  set Z : Matrix (Fin k) (Fin k) ℂ := c • 1 with hZdef
  set B : Matrix (Fin k) (Fin k) ℂ := NormedSpace.exp Z with hBdef
  have hcn : ‖c‖ = Real.pi / k := by
    rw [hc, norm_mul, norm_neg, Complex.norm_I, mul_one, norm_div, Complex.norm_real,
      Complex.norm_natCast, Real.norm_of_nonneg hπ0.le]
  have hZn : ‖Z‖ = Real.pi / k := by rw [hZdef, norm_smul, norm_one, mul_one, hcn]
  have hπk : Real.pi / k < 1 / 250 := by
    rw [div_lt_iff₀ (by positivity)]; nlinarith
  have hBc : B = Complex.exp c • 1 := by
    rw [hBdef, hZdef, ← Algebra.algebraMap_eq_smul_one, ← NormedSpace.algebraMap_exp_comm,
      ← Complex.exp_eq_exp_ℂ, Algebra.algebraMap_eq_smul_one]
  have hZs : Z ∈ skewAdjoint (Matrix (Fin k) (Fin k) ℂ) := by
    rw [skewAdjoint.mem_iff, hZdef, star_smul, star_one, ← neg_smul]
    congr 1
    simp [hc]
  have hBu : B ∈ unitary (Matrix (Fin k) (Fin k) ℂ) :=
    NormedSpace.exp_mem_unitary_of_mem_skewAdjoint hZs
  have hdetB : B.det = -1 := by
    rw [hBc, Matrix.det_smul, Matrix.det_one, mul_one, Fintype.card_fin, ← Complex.exp_nat_mul,
      show (k : ℂ) * c = -(Real.pi * I) by rw [hc]; field_simp, Complex.exp_neg,
      Complex.exp_pi_mul_I, inv_neg, inv_one]
  have hZr : ‖Z‖ < 1 / 8 := by rw [hZn]; linarith
  -- the link `h = B B = e^{-2πi/k} 1`, special unitary, within `1/100` of `1`
  have hBB : B * B = NormedSpace.exp (Z + Z) :=
    (NormedSpace.exp_add_of_commute (Commute.refl Z)).symm
  have hhmem : B * B ∈ Matrix.specialUnitaryGroup (Fin k) ℂ := by
    rw [Matrix.mem_specialUnitaryGroup_iff]
    exact ⟨mul_mem hBu hBu, by rw [Matrix.det_mul, hdetB]; norm_num⟩
  have hhc : B * B = Complex.exp (-(2 * Real.pi / k) * I) • 1 := by
    rw [hBc, smul_mul_smul_comm, mul_one, ← Complex.exp_add]
    congr 1
    rw [hc]
    congr 1
    ring
  have hdiam : ‖B * B - 1‖ < 1 / 100 := by
    rw [hBB]
    have h1 := NormedSpace.norm_exp_sub_one_le (Z + Z)
    have h2 : ‖Z + Z‖ ≤ 1 / 125 := (norm_add_le _ _).trans (by rw [hZn]; linarith)
    have h3 := Real.exp_le_exp.2 h2
    have h4 : Real.exp (1 / 125) < 125 / 124 :=
      (Real.exp_bound_div_one_sub_of_interval' (by norm_num) (by norm_num)).trans_eq (by norm_num)
    linarith
  -- the field: one link `h`
  set h : Matrix.specialUnitaryGroup (Fin k) ℂ := ⟨B * B, hhmem⟩ with hh
  set U : LatticeLink (Fin 4 → ZMod (L * N)) (Fin 4) → Matrix.specialUnitaryGroup (Fin k) ℂ :=
    fun l ↦ if l = ⟨y, 0⟩ then h else 1 with hU
  have hne : (Pi.single (1 : Fin 4) (1 : ZMod (L * N)) : Fin 4 → ZMod (L * N)) ≠ 0 := by
    have : Fact (1 < L * N) := ⟨by have := NeZero.pos N; nlinarith⟩
    intro h0
    have := congrFun h0 1
    simp at this
  have hT01 : pathHolonomy (Pi.single · 1) (toUnitaryField U) y [(0, true), (1, true)] =
      Matrix.specialUnitaryGroup.toUnitary h := by
    simp [pathHolonomy, stepTransport, stepTarget, toUnitaryField, hU]
  have hT10 : pathHolonomy (Pi.single · 1) (toUnitaryField U) y [(1, true), (0, true)] = 1 := by
    simp [pathHolonomy, stepTransport, stepTarget, toUnitaryField, hU, hne]
  have hF := contourFamily_one_one_zero_zero
  have hmemF : ∀ Γ ∈ contourFamily (![1, 1, 0, 0] : Fin 4 → ℤ),
      Γ = [(0, true), (1, true)] ∨ Γ = [(1, true), (0, true)] := fun Γ hΓ ↦ by
    rwa [hF, Finset.mem_insert, Finset.mem_singleton] at hΓ
  have hm : (![1, 1, 0, 0] : Fin 4 → ℤ) ∈ (blockOffsets L : Finset (Fin 4 → ℤ)) := by
    rw [mem_blockOffsets]
    intro μ
    fin_cases μ <;> simp <;> omega
  have hin : toUnitaryField U ∈ smallContourSet (1 / 100) (Pi.single · 1) y ![1, 1, 0, 0] := by
    intro Γ hΓ Γ' hΓ'
    rcases hmemF Γ hΓ with rfl | rfl <;> rcases hmemF Γ' hΓ' with rfl | rfl <;>
      simp only [hT01, hT10, sub_self, norm_zero, Matrix.specialUnitaryGroup.coe_toUnitary,
        OneMemClass.coe_one, hh] <;> norm_num
    · exact hdiam
    · rwa [norm_sub_rev]
  -- the barycenter `B`
  have hsum : ∑ Γ : contourFamily (![1, 1, 0, 0] : Fin 4 → ℤ),
      (if (Γ : List (Fin 4 × Bool)) = [(0, true), (1, true)] then Z else -Z) = 0 := by
    rw [Finset.sum_coe_sort (contourFamily (![1, 1, 0, 0] : Fin 4 → ℤ))
      (fun Γ ↦ if Γ = [(0, true), (1, true)] then Z else -Z), hF,
      Finset.sum_pair (by decide)]
    simp
  have hb := NormedSpace.isExpBarycenter_ite_mul_self
    (fun Γ : contourFamily (![1, 1, 0, 0] : Fin 4 → ℤ) ↦
      (Γ : List (Fin 4 × Bool)) = [(0, true), (1, true)]) hZr hBdef.symm hsum
  have hfam : (fun Γ : contourFamily (![1, 1, 0, 0] : Fin 4 → ℤ) ↦
      ((pathHolonomy (Pi.single · 1) (toUnitaryField U) y Γ : unitary (Matrix (Fin k) (Fin k) ℂ)) :
        Matrix (Fin k) (Fin k) ℂ)) = fun Γ : contourFamily (![1, 1, 0, 0] : Fin 4 → ℤ) ↦
      if (Γ : List (Fin 4 × Bool)) = [(0, true), (1, true)] then B * B else 1 := by
    funext ⟨Γ, hΓ⟩
    rcases hmemF Γ hΓ with rfl | rfl
    · simp only [hT01, ite_true, Matrix.specialUnitaryGroup.coe_toUnitary]
      rfl
    · simp [hT10]
  rw [← hfam] at hb
  have hval : ((contourBarycenter (1 / 8) (1 / 100) (Pi.single · 1) (toUnitaryField U) y
      ![1, 1, 0, 0] : unitary (Matrix (Fin k) (Fin k) ℂ)) : Matrix (Fin k) (Fin k) ℂ) = B :=
    ((isFaithfulTolerance_one_eighth (ι := Fin 4) (n := Fin k) L _ hm
      (fun Γ : contourFamily (![1, 1, 0, 0] : Fin 4 → ℤ) ↦
        pathHolonomy (Pi.single · 1) (toUnitaryField U) y Γ) _
          fun j k ↦ hin j j.2 k k.2).2 B hb).symm
  have hdet : ((contourBarycenter (1 / 8) (1 / 100) (Pi.single · 1) (toUnitaryField U) y
      ![1, 1, 0, 0] : unitary (Matrix (Fin k) (Fin k) ℂ)) : Matrix (Fin k) (Fin k) ℂ).det = -1 := by
    rw [hval, hdetB]
  refine ⟨U, ?_, fun l hl ↦ by simp [hU, hl], hin, by rw [hval, hBc], hdet, ?_⟩
  · simp only [hU, ite_true, hh]
    exact hhc
  · unfold specialUnitaryContourBarycenter
    split_ifs with hmem
    · exact absurd ((Matrix.mem_specialUnitaryGroup_iff.1 hmem).2.symm.trans hdet) (by norm_num)
    · rfl

/-- **A faithful pair with the `SU(k)` fallback** (Codex rs105, alternative B): for every rank
`k ≥ 1000` and block side `L ≥ 3`, the pair `(1/8, 1/100)` is faithful and is NOT a pair without
the `SU(k)` fallback (the field of `exists_specialUnitaryContourBarycenter_eq_one` on
`(ℤ/2L)⁴`, offset `(1, 1, 0, 0)`; at `k = 1000`, `L = 13` the torus `(ℤ/26)⁴`). So
faithfulness does not imply `IsSpecialUnitaryTolerance` in rank `k ≥ 1000`: the rank-2 theorem
`IsFaithfulTolerance.isSpecialUnitaryTolerance_two` does not extend to every rank. -/
theorem isFaithfulTolerance_one_eighth_not_isSpecialUnitaryTolerance {k L : ℕ} (hk : 1000 ≤ k)
    (hL : 3 ≤ L) :
    IsFaithfulTolerance (Fin 4) (Fin k) L (1 / 8) (1 / 100) ∧
      ¬ IsSpecialUnitaryTolerance (Fin 4) (Fin k) L (1 / 8) (1 / 100) := by
  refine ⟨isFaithfulTolerance_one_eighth L, fun h ↦ ?_⟩
  have hm : (![1, 1, 0, 0] : Fin 4 → ℤ) ∈ (blockOffsets L : Finset (Fin 4 → ℤ)) := by
    rw [mem_blockOffsets]
    intro μ
    fin_cases μ <;> simp <;> omega
  obtain ⟨U, -, -, -, -, hdet, -⟩ := exists_specialUnitaryContourBarycenter_eq_one hk hL 2 0
  obtain ⟨W, hW⟩ := h ![1, 1, 0, 0] hm 2 U 0
  rw [← hW, Matrix.specialUnitaryGroup.coe_toUnitary,
    (Matrix.mem_specialUnitaryGroup_iff.1 W.2).2] at hdet
  norm_num at hdet

/-- **The contours of the offset `(1, 1, 1, 0)`** in four directions: the six words of the
orderings of the directions `0, 1, 2` (direction `3` adds no step). -/
theorem contourFamily_one_one_one_zero : contourFamily (![1, 1, 1, 0] : Fin 4 → ℤ) =
    {[((0 : Fin 4), true), (1, true), (2, true)], [(0, true), (2, true), (1, true)],
      [(1, true), (0, true), (2, true)], [(1, true), (2, true), (0, true)],
      [(2, true), (0, true), (1, true)], [(2, true), (1, true), (0, true)]} := by
  have key : ∀ o ∈ List.permutations' [(0 : Fin 4), 1, 2, 3],
      axialWord o (![1, 1, 1, 0] : Fin 4 → ℤ) ∈
        [[((0 : Fin 4), true), (1, true), (2, true)], [(0, true), (2, true), (1, true)],
          [(1, true), (0, true), (2, true)], [(1, true), (2, true), (0, true)],
          [(2, true), (0, true), (1, true)], [(2, true), (1, true), (0, true)]] := by decide
  ext w
  rw [mem_contourFamily]
  constructor
  · rintro ⟨o, ho, ho', rfl⟩
    have h := key o (List.mem_permutations'.2 ((List.perm_ext_iff_of_nodup ho (by decide)).2
      fun μ ↦ by simp only [ho' μ, true_iff]; fin_cases μ <;> decide))
    simpa using h
  · intro hw
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨[0, 1, 2, 3], by decide, by decide, by decide⟩
    · exact ⟨[0, 2, 1, 3], by decide, by decide, by decide⟩
    · exact ⟨[1, 0, 2, 3], by decide, by decide, by decide⟩
    · exact ⟨[1, 2, 0, 3], by decide, by decide, by decide⟩
    · exact ⟨[2, 0, 1, 3], by decide, by decide, by decide⟩
    · exact ⟨[2, 1, 0, 3], by decide, by decide, by decide⟩

/-- **A faithful pair in four directions has contour tolerance at most `√3`** (Codex rs105 §4),
on blocks of side `L ≥ 3`, in every positive rank, at every chart radius. The six contours of the
offset `(1, 1, 1, 0)` start in the directions `0, 1, 2`, two in each
(`contourFamily_one_one_one_zero`); give them `1`, `ω`, `ω²` by their first direction
(`ω = e^{2πi/3}`, pairwise within `√3`). Relabelling the directions `0 → 1 → 2 → 0` permutes the
contours and multiplies the family by `ω`; if `ε > √3`, faithfulness gives a unitary barycenter
`V`, and `ω V` is a barycenter too (`NormedSpace.isExpBarycenter_comp_equiv`), so `ω V = V`,
impossible. So the `SU(3)` field `(e^{-2πi/3} 1, 1)` of the SPEC-YM r34 note, which needs
`ε > √3`, is at no faithful pair. -/
theorem IsFaithfulTolerance.le_sqrt_three [Nonempty n] {L : ℕ} {r ε : ℝ} (hL : 3 ≤ L)
    (hf : IsFaithfulTolerance (Fin 4) n L r ε) : ε ≤ √3 := by
  classical
  by_contra hε
  rw [not_le] at hε
  have hm : (![1, 1, 1, 0] : Fin 4 → ℤ) ∈ (blockOffsets L : Finset (Fin 4 → ℤ)) := by
    rw [mem_blockOffsets]
    intro μ
    fin_cases μ <;> simp <;> omega
  have h3 : √3 * √3 = 3 := Real.mul_self_sqrt (by norm_num)
  set ω : ℂ := ⟨-1 / 2, √3 / 2⟩ with hω
  set c : Fin 4 → ℂ := ![1, ω, ⟨-1 / 2, -(√3 / 2)⟩, 1] with hc
  have hcu (μ : Fin 4) : c μ • (1 : Matrix n n ℂ) ∈ unitary (Matrix n n ℂ) := by
    have hz : star (c μ) * c μ = 1 := by
      fin_cases μ <;> refine Complex.ext ?_ ?_ <;> simp [hc, hω] <;> nlinarith [h3]
    rw [Unitary.mem_iff, star_smul, star_one, smul_mul_smul_comm, mul_one, smul_mul_smul_comm,
      mul_one, hz, mul_comm, hz, one_smul]
    exact ⟨rfl, rfl⟩
  have hcd (μ ν : Fin 4) : ‖c μ - c ν‖ ≤ √3 := by
    have h := Real.abs_le_sqrt (x := ‖c μ - c ν‖) (y := 3) (by
      rw [Complex.sq_norm, Complex.normSq_apply]
      fin_cases μ <;> fin_cases ν <;> simp [hc, hω] <;> nlinarith [h3])
    rwa [abs_of_nonneg (norm_nonneg _)] at h
  have hF := contourFamily_one_one_one_zero
  have hσmem : ∀ w ∈ contourFamily (![1, 1, 1, 0] : Fin 4 → ℤ),
      w.map (Prod.map ![1, 2, 0, 3] id) ∈ contourFamily (![1, 1, 1, 0] : Fin 4 → ℤ) := by
    rw [hF]; decide
  have hσ3 (w : List (Fin 4 × Bool)) : ((w.map (Prod.map ![1, 2, 0, 3] id)).map
      (Prod.map ![1, 2, 0, 3] id)).map (Prod.map ![1, 2, 0, 3] id) = w := by
    simp only [List.map_map]
    conv_rhs => rw [← List.map_id w]
    congr 1
    funext ⟨μ, b⟩
    fin_cases μ <;> rfl
  -- the family and the relabelling
  set q : Fin 4 → ℤ := ![1, 1, 1, 0] with hq
  let F : contourFamily q → unitary (Matrix n n ℂ) := fun w ↦
    ⟨c ((w : List (Fin 4 × Bool)).headD (0, true)).1 • 1, hcu _⟩
  let e : contourFamily q ≃ contourFamily q :=
    { toFun := fun w ↦ ⟨(w : List (Fin 4 × Bool)).map (Prod.map ![1, 2, 0, 3] id),
        hσmem _ w.2⟩
      invFun := fun w ↦ ⟨((w : List (Fin 4 × Bool)).map (Prod.map ![1, 2, 0, 3] id)).map
        (Prod.map ![1, 2, 0, 3] id), hσmem _ (hσmem _ w.2)⟩
      left_inv := fun w ↦ Subtype.ext (hσ3 w)
      right_inv := fun w ↦ Subtype.ext (hσ3 w) }
  have hFe (w : contourFamily q) :
      ((F (e w) : unitary (Matrix n n ℂ)) : Matrix n n ℂ) = ω • (F w : Matrix n n ℂ) := by
    have hcw : c (((e w : contourFamily q) : List (Fin 4 × Bool)).headD (0, true)).1 =
        ω * c ((w : List (Fin 4 × Bool)).headD (0, true)).1 := by
      obtain ⟨w, hw⟩ := w
      rw [hF, Finset.mem_insert, Finset.mem_insert, Finset.mem_insert, Finset.mem_insert,
        Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl | rfl | rfl | rfl | rfl <;> refine Complex.ext ?_ ?_ <;>
        simp [e, hc, hω] <;> nlinarith [h3]
    change c (((e w : contourFamily q) : List (Fin 4 × Bool)).headD (0, true)).1 •
        (1 : Matrix n n ℂ) =
      ω • (c ((w : List (Fin 4 × Bool)).headD (0, true)).1 • (1 : Matrix n n ℂ))
    rw [hcw, smul_smul]
  have hdist (j k : contourFamily q) : ‖(F j : Matrix n n ℂ) - F k‖ < ε := by
    change ‖c ((j : List (Fin 4 × Bool)).headD (0, true)).1 • (1 : Matrix n n ℂ) -
      c ((k : List (Fin 4 × Bool)).headD (0, true)).1 • 1‖ < ε
    rw [← sub_smul, norm_smul, norm_one, mul_one]
    exact (hcd _ _).trans_lt hε
  obtain ⟨hV, hu⟩ := hf q hm F 1 hdist
  set V := NormedSpace.unitaryExpBarycenter r ε F 1 with hVdef
  have hωV : NormedSpace.IsExpBarycenter r (fun w ↦ (F w : Matrix n n ℂ))
      (ω • (V : Matrix n n ℂ)) := by
    refine (NormedSpace.isExpBarycenter_comp_equiv e).1 ?_
    obtain ⟨X, hX, hUX, hs⟩ := hV
    refine ⟨X, hX, fun w ↦ ?_, hs⟩
    change ((F (e w) : unitary (Matrix n n ℂ)) : Matrix n n ℂ) = _
    rw [hFe w, show ((F w : unitary (Matrix n n ℂ)) : Matrix n n ℂ) = _ from hUX w,
      mul_smul_comm]
  have h1 : (ω - 1) • (V : Matrix n n ℂ) = 0 := by
    rw [sub_smul, one_smul, hu _ hωV, sub_self]
  have hω1 : ω - 1 ≠ 0 := by
    intro h
    have := congrArg Complex.re h
    simp [hω] at this
    norm_num at this
  have hV0 : (V : Matrix n n ℂ) = 0 := (smul_eq_zero.1 h1).resolve_left hω1
  have := Unitary.star_mul_self_of_mem V.2
  rw [hV0, mul_zero] at this
  exact zero_ne_one this

/-! ### The source's threshold: (0.10)–(0.12) defined on the small-field sets

[CA] I:L808–811 (`theorem_0_complete_account_raw_I.tex` @5d883a6) fixes `ω_M(L) > 0` "such that
the formulas of [B-CMP109, (0.10)–(0.12)] are defined on configurations whose plaquette variables
lie within `ω_M(L)` of `1`", with no chart radius and no contour tolerance; CMP 109 (0.10) defines
the mean as the element `U` "such that `U_j` are in a small neighborhood of `U`" solving
`∑ (1/i) log U_j U⁻¹ = 0`. `IsBlockAverageThreshold` is the CARRIER's reading of that predicate
without tolerances, DIFFERENT from the source's domain (Codex RV20 §1; see its docstring; the
correspondence is owed); `IsFaithfulOn` restricts faithfulness to the contour families of
`S_c(ω)`. Every threshold of the predicate is admissible at a pair faithful on `S_c(ω)`
(`IsBlockAverageThreshold.exists_isFaithfulOn`), conversely
(`IsFaithfulOn.isBlockAverageThreshold`), and at all such pairs the extended map is one map of
the threshold (`IsFaithfulOn.torusSpecialUnitaryExtendedBlockAverageMap_eq`). Whether every
threshold of the predicate is admissible at a pair faithful on ALL families of small diameter
(`IsFaithfulTolerance`) is not proved (SPEC-YM r30). -/

section SourceThreshold

variable {L : ℕ} {r ε r' ε' ω : ℝ}

variable (ι n L) in
/-- **Faithful tolerances on the small-field sets** `S_c(ω)` of the extended block average: on
every torus, for every coarse link `c`, every field of `S_c(ω)`, every offset `m` of a block and
both ends `y` of `c` (the block centres `c₋` and `c₊ = c₋ + L e_μ`), the carrier's averaged
contour variable `contourBarycenter r ε` of the field from `y` with offset `m` (CMP 109 (0.11)) is
an exponential barycenter within `r` of the transports along the contours of `contourFamily m`,
and the only one. Only the families of `S_c(ω)` are read: a pair faithful for all families of
small diameter at which `ω` is admissible is one (`IsFaithfulTolerance.isFaithfulOn`). -/
def IsFaithfulOn (r ε ω : ℝ) : Prop :=
  ∀ (N : ℕ) [NeZero N] (c : LatticeLink (ι → ZMod N) ι), ∀ U ∈ doubleBlockSmallSet n L N ω c,
    ∀ m ∈ (blockOffsets L : Finset (ι → ℤ)), ∀ y : ι → ZMod (L * N),
      (y = torusBlockCenter L N c.site ∨
        y = torusBlockCenter L N c.site + L • (Pi.single c.dir 1 : ι → ZMod (L * N))) →
      NormedSpace.IsExpBarycenter r (fun Γ : contourFamily m ↦
          ((pathHolonomy (Pi.single · 1) (toUnitaryField U) y Γ : unitary (Matrix n n ℂ)) :
            Matrix n n ℂ)) (contourBarycenter r ε (Pi.single · 1) (toUnitaryField U) y m) ∧
        ∀ V, NormedSpace.IsExpBarycenter r (fun Γ : contourFamily m ↦
          ((pathHolonomy (Pi.single · 1) (toUnitaryField U) y Γ : unitary (Matrix n n ℂ)) :
            Matrix n n ℂ)) V → V = contourBarycenter r ε (Pi.single · 1) (toUnitaryField U) y m

variable (ι n L) in
/-- **The carrier's threshold of the block average**, its reading of [CA] I:L808–812 (`ω_M(L) > 0`
such that the formulas of CMP 109 (0.10)–(0.12) are defined on the configurations whose plaquette
variables lie within `ω_M(L)` of `1`), without tolerances: `ω > 0` and there is a radius `r` of the
small
neighborhood of CMP 109 (0.10) such that, on every torus, for every coarse link `c`, every field
of `S_c(ω)` and every offset `m` of a block, (0.10)–(0.11) are defined at both ends `y` of `c`
(the transports along the contours of `contourFamily m` from `y` have EXACTLY ONE exponential
barycenter within `r`, and it lies in the group, CMP 109 (0.9)) and the logarithms of (0.12) are
defined: the loop through the site of offset `m` built on these means has its spectrum in the
slit plane (written with the carrier's loop `barycentricBlockLoop r ε` at every tolerance `ε`
within which both contour families lie, where its contour variables ARE the means,
`NormedSpace.unitaryExpBarycenter_eq_of_unique`; it is the same loop at all of them). One radius
for the whole of `S_c(ω)`: (0.10) is one operation. The logarithm of (0.12) is the carrier's
principal one (`cfc Complex.log`), not [CA]'s intrinsic one for `N ≥ 3`, and for `SU(2)` only
on means in the source group (not stated here; DEF-AVERAGE-BRANCH). **DIFFERENT from [CA]
I:L808–812's domain, not an equivalence** (Codex RV20 §1): one radius uniform over every torus,
field and family; uniqueness among ambient MATRIX barycenters; a `U(n)` witness, not an `SU(n)`
one; principal-log slit spectra, not Lie-algebra logarithms; no identification with CMP 109
(0.9)–(0.10)'s analytic `G^c`-valued mean on its whole domain. The correspondence is OWED
(Divergences DEF-AVERAGE-BRANCH); "every threshold of this predicate" is coverage of THIS
predicate. Witness: every small threshold (`eventually_isBlockAverageThreshold`). -/
def IsBlockAverageThreshold (ω : ℝ) : Prop :=
  0 < ω ∧ ∃ r : ℝ, ∀ (N : ℕ) [NeZero N] (c : LatticeLink (ι → ZMod N) ι),
    ∀ U ∈ doubleBlockSmallSet n L N ω c, ∀ m ∈ (blockOffsets L : Finset (ι → ℤ)),
      (∀ y : ι → ZMod (L * N), (y = torusBlockCenter L N c.site ∨
          y = torusBlockCenter L N c.site + L • (Pi.single c.dir 1 : ι → ZMod (L * N))) →
        ∃ V : unitary (Matrix n n ℂ), NormedSpace.IsExpBarycenter r (fun Γ : contourFamily m ↦
            ((pathHolonomy (Pi.single · 1) (toUnitaryField U) y Γ : unitary (Matrix n n ℂ)) :
              Matrix n n ℂ)) V ∧
          ∀ W, NormedSpace.IsExpBarycenter r (fun Γ : contourFamily m ↦
            ((pathHolonomy (Pi.single · 1) (toUnitaryField U) y Γ : unitary (Matrix n n ℂ)) :
              Matrix n n ℂ)) W → W = V) ∧
      ∀ ε : ℝ, toUnitaryField U ∈ smallContourSet ε (Pi.single · 1)
          (torusBlockCenter L N c.site) m →
        toUnitaryField U ∈ smallContourSet ε (Pi.single · 1)
          (torusBlockCenter L N c.site + L • (Pi.single c.dir 1 : ι → ZMod (L * N))) m →
        spectrum ℂ ((barycentricBlockLoop r ε (Pi.single · 1) L (toUnitaryField U)
          (torusBlockCenter L N c.site) c.dir m : unitary (Matrix n n ℂ)) : Matrix n n ℂ) ⊆
            Complex.slitPlane

/-- Every field lies in the small contour sets of every tolerance above `2`. -/
theorem mem_smallContourSet_of_two_lt {X : Type*} [AddCommGroup X] {e : ι → X}
    (U : LatticeLink X ι → unitary (Matrix n n ℂ)) (y : X) (m : ι → ℤ) (hε : 2 < ε) :
    U ∈ smallContourSet ε e y m :=
  fun _ _ _ _ ↦ (CStarRing.norm_sub_coe_unitary_le_two _ _).trans_lt hε

/-- **A pair faithful for all families of small diameter is faithful on `S_c(ω)`** at a threshold
`ω` admissible at it: the contour families of `S_c(ω)` lie within its tolerance. -/
theorem IsFaithfulTolerance.isFaithfulOn (hf : IsFaithfulTolerance ι n L r ε)
    (hω : IsBarycentricThreshold ι n L r ε ω) : IsFaithfulOn ι n L r ε ω := by
  intro N _ c U hU m hm y hy
  have hd := hω.2 N c U hU m hm
  have hs : toUnitaryField U ∈ smallContourSet ε (Pi.single · 1) y m := by
    rcases hy with rfl | rfl
    exacts [hd.1, hd.2.1]
  exact hf m hm _ _ fun j k ↦ hs j j.2 k k.2

/-- **The coverage bridge of the carrier's predicate** (its reading of [CA] I:L808–812; RV20 §1):
every threshold of `IsBlockAverageThreshold` is admissible at a pair of tolerances faithful on
`S_c(ω)`, namely the radius of its means and any tolerance
above `2` (every two unitaries are within `2`, `CStarRing.norm_sub_coe_unitary_le_two`, so the
carrier's averaged contour variables are the unique means,
`NormedSpace.unitaryExpBarycenter_eq_of_unique`). -/
theorem IsBlockAverageThreshold.exists_isFaithfulOn (h : IsBlockAverageThreshold ι n L ω) :
    ∃ r ε : ℝ, IsFaithfulOn ι n L r ε ω ∧ IsBarycentricThreshold ι n L r ε ω := by
  obtain ⟨hω, r, hr⟩ := h
  have h3 : (2 : ℝ) < 3 := by norm_num
  refine ⟨r, 3, fun N _ c U hU m hm y hy ↦ ?_, hω, fun N _ c U hU m hm ↦ ?_⟩
  · obtain ⟨V, hV, hu⟩ := (hr N c U hU m hm).1 y hy
    have hc : contourBarycenter r 3 (Pi.single · 1) (toUnitaryField U) y m = V :=
      NormedSpace.unitaryExpBarycenter_eq_of_unique _
        (fun _ _ ↦ (CStarRing.norm_sub_coe_unitary_le_two _ _).trans_lt h3) hV hu
    rw [hc]
    exact ⟨hV, hu⟩
  · exact ⟨mem_smallContourSet_of_two_lt _ _ _ h3, mem_smallContourSet_of_two_lt _ _ _ h3,
      (hr N c U hU m hm).2 3 (mem_smallContourSet_of_two_lt _ _ _ h3)
        (mem_smallContourSet_of_two_lt _ _ _ h3)⟩

/-- **At a pair faithful on `S_c(ω)` the averaged contour variables are the means at every
tolerance within which the contour family lies**, at both ends of every coarse link, for every
field of `S_c(ω)` and every offset of a block (`NormedSpace.unitaryExpBarycenter_eq_of_unique`). -/
theorem IsFaithfulOn.contourBarycenter_eq_of_mem (hf : IsFaithfulOn ι n L r ε ω) {N : ℕ}
    [NeZero N] {c : LatticeLink (ι → ZMod N) ι}
    {U : LatticeLink (ι → ZMod (L * N)) ι → Matrix.specialUnitaryGroup n ℂ}
    (hU : U ∈ doubleBlockSmallSet n L N ω c) {m : ι → ℤ}
    (hm : m ∈ (blockOffsets L : Finset (ι → ℤ))) {y : ι → ZMod (L * N)}
    (hy : y = torusBlockCenter L N c.site ∨
      y = torusBlockCenter L N c.site + L • (Pi.single c.dir 1 : ι → ZMod (L * N)))
    (h : toUnitaryField U ∈ smallContourSet ε' (Pi.single · 1) y m) :
    contourBarycenter r ε' (Pi.single · 1) (toUnitaryField U) y m =
      contourBarycenter r ε (Pi.single · 1) (toUnitaryField U) y m :=
  NormedSpace.unitaryExpBarycenter_eq_of_unique _ (fun j k ↦ h j j.2 k k.2)
    (hf N c U hU m hm y hy).1 (hf N c U hU m hm y hy).2

/-- **A threshold admissible at a pair faithful on `S_c(ω)` satisfies the carrier's predicate**
(`IsBlockAverageThreshold`): the radius of
the pair is a radius of the means (`IsFaithfulOn`), and at every tolerance within which the
contour families lie the loops of (0.12) are those of the pair
(`IsFaithfulOn.contourBarycenter_eq_of_mem`), in the slit plane by admissibility. -/
theorem IsFaithfulOn.isBlockAverageThreshold (hf : IsFaithfulOn ι n L r ε ω)
    (hω : IsBarycentricThreshold ι n L r ε ω) : IsBlockAverageThreshold ι n L ω := by
  refine ⟨hω.1, r, ?_⟩
  intro N _ c U hU m hm
  refine ⟨fun y hy ↦ ⟨contourBarycenter r ε (Pi.single · 1) (toUnitaryField U) y m,
    (hf N c U hU m hm y hy).1, (hf N c U hU m hm y hy).2⟩, ?_⟩
  intro ε' h₀ h₁
  have hl : barycentricBlockLoop r ε' (Pi.single · 1) L (toUnitaryField U)
      (torusBlockCenter L N c.site) c.dir m = barycentricBlockLoop r ε (Pi.single · 1) L
        (toUnitaryField U) (torusBlockCenter L N c.site) c.dir m := by
    rw [barycentricBlockLoop, barycentricBlockLoop,
      hf.contourBarycenter_eq_of_mem hU hm (Or.inl rfl) h₀,
      hf.contourBarycenter_eq_of_mem hU hm (Or.inr rfl) h₁]
  have hd := (hω.2 N c U hU m hm).2.2
  rw [hl]
  exact hd

/-- **Every small threshold satisfies the carrier's predicate** (`IsBlockAverageThreshold`, its
reading of [CA] I:L808–812): it is admissible at a pair
faithful for all families of small diameter
(`eventually_exists_isFaithfulTolerance_isBarycentricThreshold`), hence at one faithful on
`S_c(ω)`. -/
theorem eventually_isBlockAverageThreshold [NeZero L] :
    ∀ᶠ ω in 𝓝[>] (0 : ℝ), IsBlockAverageThreshold ι n L ω := by
  filter_upwards [eventually_exists_isFaithfulTolerance_isBarycentricThreshold (ι := ι) (n := n)
    (L := L)] with ω hω
  obtain ⟨r, ε, hf, ha⟩ := hω
  exact (hf.isFaithfulOn ha).isBlockAverageThreshold ha

/-- **At two pairs faithful on `S_c(ω)` the averaged contour variables agree** at both ends of
every coarse link, for every field of `S_c(ω)` and every offset of a block: each is the only
barycenter within its radius (`NormedSpace.IsExpBarycenter.eq_of_unique`). -/
theorem IsFaithfulOn.contourBarycenter_eq (hf : IsFaithfulOn ι n L r ε ω)
    (hf' : IsFaithfulOn ι n L r' ε' ω) {N : ℕ} [NeZero N] {c : LatticeLink (ι → ZMod N) ι}
    {U : LatticeLink (ι → ZMod (L * N)) ι → Matrix.specialUnitaryGroup n ℂ}
    (hU : U ∈ doubleBlockSmallSet n L N ω c) {m : ι → ℤ}
    (hm : m ∈ (blockOffsets L : Finset (ι → ℤ))) {y : ι → ZMod (L * N)}
    (hy : y = torusBlockCenter L N c.site ∨
      y = torusBlockCenter L N c.site + L • (Pi.single c.dir 1 : ι → ZMod (L * N))) :
    contourBarycenter r ε (Pi.single · 1) (toUnitaryField U) y m =
      contourBarycenter r' ε' (Pi.single · 1) (toUnitaryField U) y m :=
  Subtype.ext (NormedSpace.IsExpBarycenter.eq_of_unique (hf N c U hU m hm y hy).1
    (hf N c U hU m hm y hy).2 (hf' N c U hU m hm y hy).1 (hf' N c U hU m hm y hy).2)

/-- **The generator of (0.12) reads the averaged contour variables only**: on the coarse link
from `y` along `μ`, at two pairs of tolerances whose averaged contour variables agree at both
ends at every offset of a block, the generators agree. -/
theorem barycentricBlockAverageGenerator_congr {X : Type*} [AddCommGroup X] (e : ι → X)
    (U : LatticeLink X ι → unitary (Matrix n n ℂ)) (y : X) (μ : ι)
    (h₀ : ∀ m ∈ (blockOffsets L : Finset (ι → ℤ)),
      contourBarycenter r ε e U y m = contourBarycenter r' ε' e U y m)
    (h₁ : ∀ m ∈ (blockOffsets L : Finset (ι → ℤ)),
      contourBarycenter r ε e U (y + L • e μ) m = contourBarycenter r' ε' e U (y + L • e μ) m) :
    barycentricBlockAverageGenerator r ε e L U y μ =
      barycentricBlockAverageGenerator r' ε' e L U y μ := by
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  rw [barycentricBlockLoop, barycentricBlockLoop, h₀ m hm, h₁ m hm]

/-- **At a threshold the extended block average is the same at every two pairs faithful on
`S_c(ω)`** ([CA] I:L808–842 fix one map at `ω_M(L)`), on every torus: on `S_c` both are the
symmetrised average (0.12), whose generator reads the averaged contour variables only
(`IsFaithfulOn.contourBarycenter_eq`); off `S_c` no tolerance is read. -/
theorem IsFaithfulOn.torusSpecialUnitaryExtendedBlockAverageMap_eq
    (hf : IsFaithfulOn ι n L r ε ω) (hf' : IsFaithfulOn ι n L r' ε' ω)
    (N : ℕ) [NeZero N] :
    torusSpecialUnitaryExtendedBlockAverageMap r ε ω L N =
      torusSpecialUnitaryExtendedBlockAverageMap (ι := ι) (n := n) r' ε' ω L N := by
  funext U c
  by_cases hU : U ∈ doubleBlockSmallSet n L N ω c
  · rw [torusSpecialUnitaryExtendedBlockAverageMap_of_mem hU,
      torusSpecialUnitaryExtendedBlockAverageMap_of_mem hU]
    have h : torusSpecialUnitaryBarycentricBlockGenerator r ε L N U c =
        torusSpecialUnitaryBarycentricBlockGenerator r' ε' L N U c :=
      Subtype.ext (barycentricBlockAverageGenerator_congr _ _ _ _
        (fun m hm ↦ hf.contourBarycenter_eq hf' hU hm (Or.inl rfl))
        (fun m hm ↦ hf.contourBarycenter_eq hf' hU hm (Or.inr rfl)))
    simp only [torusSpecialUnitaryBarycentricBlockAverageMap, h]
  · simp only [torusSpecialUnitaryExtendedBlockAverageMap, hU, ↓reduceIte]

/-- **The carrier's averaging map at a threshold of its predicate** ([CA] I:L808–842: `ω_M(L)` is
fixed
once and `𝓜` is one map on the fields of `𝒱_k`): there is a map `𝓜 ω` of the threshold alone
such that at EVERY pair faithful on `S_c(ω)` at which `ω` is admissible the carrier's extended
block average at `ω` is `𝓜 ω` on every torus
(`IsFaithfulOn.torusSpecialUnitaryExtendedBlockAverageMap_eq`); every `ω` of
`IsBlockAverageThreshold` has
such a pair (`IsBlockAverageThreshold.exists_isFaithfulOn`). -/
theorem exists_eq_torusSpecialUnitaryExtendedBlockAverageMap_of_isFaithfulOn :
    ∃ 𝓜 : ℝ → ∀ N : ℕ, (LatticeLink (ι → ZMod (L * N)) ι → Matrix.specialUnitaryGroup n ℂ) →
        LatticeLink (ι → ZMod N) ι → Matrix.specialUnitaryGroup n ℂ,
      ∀ r ε ω : ℝ, IsFaithfulOn ι n L r ε ω → IsBarycentricThreshold ι n L r ε ω →
        ∀ (N : ℕ) [NeZero N], torusSpecialUnitaryExtendedBlockAverageMap r ε ω L N = 𝓜 ω N := by
  classical
  refine ⟨fun ω N ↦ if h : ∃ p : ℝ × ℝ, IsFaithfulOn ι n L p.1 p.2 ω ∧
      IsBarycentricThreshold ι n L p.1 p.2 ω then
      torusSpecialUnitaryExtendedBlockAverageMap h.choose.1 h.choose.2 ω L N
    else torusSpecialUnitaryExtendedBlockAverageMap 1 1 ω L N, fun r ε ω hf hω N _ ↦ ?_⟩
  have h : ∃ p : ℝ × ℝ, IsFaithfulOn ι n L p.1 p.2 ω ∧
      IsBarycentricThreshold ι n L p.1 p.2 ω := ⟨(r, ε), hf, hω⟩
  simp only [h, ↓reduceDIte]
  exact hf.torusSpecialUnitaryExtendedBlockAverageMap_eq h.choose_spec.1 N

/-- **An admissible threshold forces a positive contour tolerance**: the flat field lies in every
`S_c(ω)` (`ω > 0`), its contour families lie within `ε`, and a diagonal pair gives `0 < ε`. -/
theorem IsBarycentricThreshold.pos_tolerance [Nonempty ι] [NeZero L]
    (h : IsBarycentricThreshold ι n L r ε ω) : 0 < ε := by
  have hmem : (1 : LatticeLink (ι → ZMod (L * 1)) ι → Matrix.specialUnitaryGroup n ℂ) ∈
      doubleBlockSmallSet n L 1 ω ⟨0, Classical.arbitrary ι⟩ := fun p _ ↦ by
    have h1 : plaquetteHolonomy (Pi.single · 1)
        (1 : LatticeLink (ι → ZMod (L * 1)) ι → Matrix.specialUnitaryGroup n ℂ) p = 1 := by
      simp [plaquetteHolonomy, squareHolonomy]
    rw [h1]
    simpa using h.1
  have hd := (h.2 1 ⟨0, Classical.arbitrary ι⟩ 1 hmem 0 zero_mem_blockOffsets).1
  simpa using hd _ (axialWord_mem_contourFamily 0) _ (axialWord_mem_contourFamily 0)

/-! ### The carrier's map at a threshold, read at a faithful pair -/

open Classical in
variable (ι n) in
/-- **The extended block average at the threshold `ω`, read at a pair faithful on `S_c(ω)`** (the
carrier's reading of [CA] I:L808–842's `𝓜`; SPEC-YM r31): the carrier's extended block average at
`ω` at a pair
of tolerances faithful on `S_c(ω)` (`IsFaithfulOn`) when one exists, and at the pair `(r, ε)`
otherwise. Where a faithful pair exists the map does not depend on the pair read
(`IsFaithfulOn.torusSpecialUnitaryExtendedBlockAverageMap_eq`): at every threshold of the
carrier's predicate `IsBlockAverageThreshold` (which has such a pair) it is one map of the threshold
(`IsBlockAverageThreshold.torusSpecialUnitaryFaithfulBlockAverageMap_eq`), and at a pair faithful
on `S_c(ω)` it is the extended block average at that pair
(`IsFaithfulOn.torusSpecialUnitaryFaithfulBlockAverageMap_eq`). `(r, ε)` is read only at a
threshold with no such pair (not of `IsBlockAverageThreshold`). That this map is [CA]'s `𝓜` on
[CA]'s domain is the owed correspondence of `IsBlockAverageThreshold` (Codex RV20 §1). -/
noncomputable def torusSpecialUnitaryFaithfulBlockAverageMap (r ε ω : ℝ) (L N : ℕ) :
    (LatticeLink (ι → ZMod (L * N)) ι → Matrix.specialUnitaryGroup n ℂ) →
      LatticeLink (ι → ZMod N) ι → Matrix.specialUnitaryGroup n ℂ :=
  if h : ∃ q : ℝ × ℝ, IsFaithfulOn ι n L q.1 q.2 ω then
    torusSpecialUnitaryExtendedBlockAverageMap h.choose.1 h.choose.2 ω L N
  else torusSpecialUnitaryExtendedBlockAverageMap r ε ω L N

/-- **At a pair faithful on `S_c(ω)` the map is the extended block average at that pair**, for
every fallback pair. -/
theorem IsFaithfulOn.torusSpecialUnitaryFaithfulBlockAverageMap_eq
    (hf : IsFaithfulOn ι n L r' ε' ω) (r ε : ℝ) (N : ℕ) [NeZero N] :
    torusSpecialUnitaryFaithfulBlockAverageMap ι n r ε ω L N =
      torusSpecialUnitaryExtendedBlockAverageMap r' ε' ω L N := by
  have h : ∃ q : ℝ × ℝ, IsFaithfulOn ι n L q.1 q.2 ω := ⟨(r', ε'), hf⟩
  simp only [torusSpecialUnitaryFaithfulBlockAverageMap, h, ↓reduceDIte]
  exact h.choose_spec.torusSpecialUnitaryExtendedBlockAverageMap_eq hf N

/-- Where no pair is faithful on `S_c(ω)`, the map is the extended block average at `(r, ε)`. -/
theorem torusSpecialUnitaryFaithfulBlockAverageMap_of_not
    (h : ¬ ∃ q : ℝ × ℝ, IsFaithfulOn ι n L q.1 q.2 ω) (r ε : ℝ) (N : ℕ) :
    torusSpecialUnitaryFaithfulBlockAverageMap ι n r ε ω L N =
      torusSpecialUnitaryExtendedBlockAverageMap r ε ω L N := by
  simp only [torusSpecialUnitaryFaithfulBlockAverageMap, h, ↓reduceDIte]

/-- **At a threshold of the carrier's predicate the map does not read the pair** ([CA]
I:L808–842 fix one map `𝓜` at `ω_M(L)`; `IsBlockAverageThreshold`, RV20 §1): it is the extended
block average at the pair faithful on `S_c(ω)` of the
coverage bridge (`IsBlockAverageThreshold.exists_isFaithfulOn`), whatever the pair. -/
theorem IsBlockAverageThreshold.torusSpecialUnitaryFaithfulBlockAverageMap_eq
    (h : IsBlockAverageThreshold ι n L ω) (r ε r' ε' : ℝ) (N : ℕ) [NeZero N] :
    torusSpecialUnitaryFaithfulBlockAverageMap ι n r ε ω L N =
      torusSpecialUnitaryFaithfulBlockAverageMap ι n r' ε' ω L N := by
  obtain ⟨r₀, ε₀, hf, -⟩ := h.exists_isFaithfulOn
  rw [hf.torusSpecialUnitaryFaithfulBlockAverageMap_eq,
    hf.torusSpecialUnitaryFaithfulBlockAverageMap_eq]

/-- **At a pair faithful on `S_c(ω)` the averaged contour variables of the flat field are `1`**
(the constant family `1` has the barycenter `1`, the only one). -/
theorem IsFaithfulOn.contourBarycenter_one (hf : IsFaithfulOn ι n L r ε ω) (hω : 0 < ω) {N : ℕ}
    [NeZero N] (c : LatticeLink (ι → ZMod N) ι) {m : ι → ℤ}
    (hm : m ∈ (blockOffsets L : Finset (ι → ℤ))) {y : ι → ZMod (L * N)}
    (hy : y = torusBlockCenter L N c.site ∨
      y = torusBlockCenter L N c.site + L • (Pi.single c.dir 1 : ι → ZMod (L * N))) :
    contourBarycenter r ε (Pi.single · 1)
      (1 : LatticeLink (ι → ZMod (L * N)) ι → unitary (Matrix n n ℂ)) y m = 1 := by
  have hmem : (1 : LatticeLink (ι → ZMod (L * N)) ι → Matrix.specialUnitaryGroup n ℂ) ∈
      doubleBlockSmallSet n L N ω c := fun p _ ↦ by
    have h1 : plaquetteHolonomy (Pi.single · 1)
        (1 : LatticeLink (ι → ZMod (L * N)) ι → Matrix.specialUnitaryGroup n ℂ) p = 1 := by
      simp [plaquetteHolonomy, squareHolonomy]
    rw [h1]
    simpa using hω
  have hU : toUnitaryField (1 : LatticeLink (ι → ZMod (L * N)) ι →
      Matrix.specialUnitaryGroup n ℂ) = 1 := funext fun _ ↦ map_one _
  have hf₁ := hf N c 1 hmem m hm y hy
  rw [hU] at hf₁
  obtain ⟨X, hX, -, -⟩ := hf₁.1
  have hr : 0 < r := (norm_nonneg _).trans_lt (hX ⟨_, axialWord_mem_contourFamily m⟩)
  refine Subtype.ext (hf₁.2 1 ⟨fun _ ↦ 0, fun _ ↦ by simpa using hr, fun Γ ↦ ?_, by simp⟩).symm
  simp [pathHolonomy_one]

/-- **At a pair faithful on `S_c(ω)` the extended block average fixes the flat field** (its
averaged contour variables are `1`, `IsFaithfulOn.contourBarycenter_one`, so every loop of (0.12)
is `1` and the generator is `0`). -/
theorem IsFaithfulOn.torusSpecialUnitaryExtendedBlockAverageMap_one
    (hf : IsFaithfulOn ι n L r ε ω) (hω : 0 < ω) (N : ℕ) [NeZero N] :
    torusSpecialUnitaryExtendedBlockAverageMap (ι := ι) (n := n) r ε ω L N 1 = 1 := by
  funext c
  have hmem : (1 : LatticeLink (ι → ZMod (L * N)) ι → Matrix.specialUnitaryGroup n ℂ) ∈
      doubleBlockSmallSet n L N ω c := fun p _ ↦ by
    have h1 : plaquetteHolonomy (Pi.single · 1)
        (1 : LatticeLink (ι → ZMod (L * N)) ι → Matrix.specialUnitaryGroup n ℂ) p = 1 := by
      simp [plaquetteHolonomy, squareHolonomy]
    rw [h1]
    simpa using hω
  have hU : toUnitaryField (1 : LatticeLink (ι → ZMod (L * N)) ι →
      Matrix.specialUnitaryGroup n ℂ) = 1 := funext fun _ ↦ map_one _
  have hgen : torusSpecialUnitaryBarycentricBlockGenerator r ε L N
      (1 : LatticeLink (ι → ZMod (L * N)) ι → Matrix.specialUnitaryGroup n ℂ) c = 0 := by
    refine Subtype.ext ?_
    rw [coe_torusSpecialUnitaryBarycentricBlockGenerator, hU]
    refine (Finset.sum_eq_zero fun n' hn ↦ ?_).trans (ZeroMemClass.coe_zero _).symm
    rw [barycentricBlockLoop, hf.contourBarycenter_one hω c hn (Or.inl rfl),
      hf.contourBarycenter_one hω c hn (Or.inr rfl), pathHolonomy_one, pathHolonomy_one]
    have hlog : cfc Complex.log (1 : Matrix n n ℂ) = 0 := by
      rw [← map_one (algebraMap ℂ (Matrix n n ℂ)), cfc_algebraMap, Complex.log_one, map_zero]
    simp only [mul_one, inv_one, OneMemClass.coe_one, hlog, smul_zero, neg_zero]
  have hexp : Matrix.specialUnitaryGroup.expTracelessPart (0 : selfAdjoint (Matrix n n ℂ)) = 1 :=
    Subtype.ext (by simp [Matrix.specialUnitaryGroup.coe_expTracelessPart])
  rw [torusSpecialUnitaryExtendedBlockAverageMap_of_mem hmem]
  change Matrix.specialUnitaryGroup.expTracelessPart
      (torusSpecialUnitaryBarycentricBlockGenerator r ε L N 1 c) *
    pathHolonomy (Pi.single · 1)
      (1 : LatticeLink (ι → ZMod (L * N)) ι → Matrix.specialUnitaryGroup n ℂ)
      (torusBlockCenter L N c.site) (List.replicate L (c.dir, true)) = 1
  rw [hgen, hexp, pathHolonomy_one, one_mul]

/-- **The map of the threshold fixes the flat field** at every threshold `ω > 0` where the extended
block
average at the fallback pair does (at a faithful pair,
`IsFaithfulOn.torusSpecialUnitaryExtendedBlockAverageMap_one`). -/
theorem torusSpecialUnitaryFaithfulBlockAverageMap_one {N : ℕ} [NeZero N]
    (h : torusSpecialUnitaryExtendedBlockAverageMap (ι := ι) (n := n) r ε ω L N 1 = 1)
    (hω : 0 < ω) : torusSpecialUnitaryFaithfulBlockAverageMap ι n r ε ω L N 1 = 1 := by
  by_cases hq : ∃ q : ℝ × ℝ, IsFaithfulOn ι n L q.1 q.2 ω
  · obtain ⟨q, hq⟩ := hq
    rw [hq.torusSpecialUnitaryFaithfulBlockAverageMap_eq]
    exact hq.torusSpecialUnitaryExtendedBlockAverageMap_one hω N
  · rw [torusSpecialUnitaryFaithfulBlockAverageMap_of_not hq]
    exact h

/-- **At a pair faithful on `S_c(ω)` the averaged contour variables are gauge covariant** at both
ends of a coarse link, on the fields of `S_c(ω)` (a gauge invariant set,
`gaugeTransform_mem_doubleBlockSmallSet_iff`): the transformed barycenter is a barycenter of the
transformed family (`NormedSpace.IsExpBarycenter.unitary_mul_mul`), the only one. -/
theorem IsFaithfulOn.contourBarycenter_gaugeTransform (hf : IsFaithfulOn ι n L r ε ω) {N : ℕ}
    [NeZero N] {c : LatticeLink (ι → ZMod N) ι}
    {U : LatticeLink (ι → ZMod (L * N)) ι → Matrix.specialUnitaryGroup n ℂ}
    (hU : U ∈ doubleBlockSmallSet n L N ω c)
    (u : (ι → ZMod (L * N)) → Matrix.specialUnitaryGroup n ℂ) {m : ι → ℤ}
    (hm : m ∈ (blockOffsets L : Finset (ι → ℤ))) {y : ι → ZMod (L * N)}
    (hy : y = torusBlockCenter L N c.site ∨
      y = torusBlockCenter L N c.site + L • (Pi.single c.dir 1 : ι → ZMod (L * N))) :
    contourBarycenter r ε (Pi.single · 1)
        (toUnitaryField (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u
          U)) y m =
      (Matrix.specialUnitaryGroup.toUnitary ∘ u) y *
        contourBarycenter r ε (Pi.single · 1) (toUnitaryField U) y m *
        ((Matrix.specialUnitaryGroup.toUnitary ∘ u)
          (y + ∑ μ, m μ • (Pi.single μ 1 : ι → ZMod (L * N))))⁻¹ := by
  have hU' := (gaugeTransform_mem_doubleBlockSmallSet_iff (ω := ω) (c := c) u U).2 hU
  have hfam (Γ : contourFamily m) : ((pathHolonomy (Pi.single · 1)
      (toUnitaryField (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u U))
        y Γ : unitary (Matrix n n ℂ)) : Matrix n n ℂ) =
      (((Matrix.specialUnitaryGroup.toUnitary ∘ u) y : unitary (Matrix n n ℂ)) : Matrix n n ℂ) *
        ((pathHolonomy (Pi.single · 1) (toUnitaryField U) y Γ : unitary (Matrix n n ℂ)) :
          Matrix n n ℂ) *
        ((((Matrix.specialUnitaryGroup.toUnitary ∘ u)
          (y + ∑ μ, m μ • (Pi.single μ 1 : ι → ZMod (L * N))))⁻¹ : unitary (Matrix n n ℂ)) :
            Matrix n n ℂ) := by
    rw [toUnitaryField_gaugeTransform, pathHolonomy_gaugeTransform,
      pathEnd_of_mem_contourFamily Γ.2]
    rfl
  have hb := (hf N c U hU m hm y hy).1.unitary_mul_mul
    (v := ((((Matrix.specialUnitaryGroup.toUnitary ∘ u)
      (y + ∑ μ, m μ • (Pi.single μ 1 : ι → ZMod (L * N))))⁻¹ : unitary (Matrix n n ℂ)) :
        Matrix n n ℂ)) ((Matrix.specialUnitaryGroup.toUnitary ∘ u) y).prop
  have key := (hf N c _ hU' m hm y hy).2 _ (by rw [funext hfam]; exact hb)
  exact Subtype.ext key.symm

/-- **At a pair faithful on `S_c(ω)` the symmetrised average (0.12) is gauge covariant** on the
fields of `S_c(ω)` (the loops are conjugated by the frame at the block centre). -/
theorem IsFaithfulOn.torusSpecialUnitaryBarycentricBlockAverageMap_gaugeTransform_apply
    [NeZero L] (hf : IsFaithfulOn ι n L r ε ω) {N : ℕ} [NeZero N] {c : LatticeLink (ι → ZMod N) ι}
    {U : LatticeLink (ι → ZMod (L * N)) ι → Matrix.specialUnitaryGroup n ℂ}
    (hU : U ∈ doubleBlockSmallSet n L N ω c)
    (u : (ι → ZMod (L * N)) → Matrix.specialUnitaryGroup n ℂ) :
    torusSpecialUnitaryBarycentricBlockAverageMap r ε L N
        (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u U) c =
      gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1))
        (u ∘ torusBlockCenter L N) (torusSpecialUnitaryBarycentricBlockAverageMap r ε L N U) c := by
  have hloop (q : ι → ℤ) (hq : q ∈ blockOffsets L) :
      barycentricBlockLoop r ε (Pi.single · 1) L
          (toUnitaryField (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1))
            u U)) (torusBlockCenter L N c.site) c.dir q =
        (Matrix.specialUnitaryGroup.toUnitary ∘ u) (torusBlockCenter L N c.site) *
          barycentricBlockLoop r ε (Pi.single · 1) L (toUnitaryField U)
            (torusBlockCenter L N c.site) c.dir q *
          ((Matrix.specialUnitaryGroup.toUnitary ∘ u) (torusBlockCenter L N c.site))⁻¹ := by
    rw [barycentricBlockLoop, barycentricBlockLoop,
      hf.contourBarycenter_gaugeTransform hU u hq (Or.inl rfl),
      hf.contourBarycenter_gaugeTransform hU u hq (Or.inr rfl), toUnitaryField_gaugeTransform]
    simp only [pathHolonomy_gaugeTransform, pathEnd_replicate]
    rw [show torusBlockCenter L N c.site + ∑ ν, q ν • (Pi.single ν 1 : ι → ZMod (L * N)) +
        L • Pi.single c.dir 1 = torusBlockCenter L N c.site + L • Pi.single c.dir 1 +
          ∑ ν, q ν • (Pi.single ν 1 : ι → ZMod (L * N)) by abel]
    group
  have hY : ((torusSpecialUnitaryBarycentricBlockGenerator r ε L N
      (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u U) c :
        selfAdjoint (Matrix n n ℂ)) : Matrix n n ℂ) =
      (u (torusBlockCenter L N c.site) : Matrix n n ℂ) *
        (torusSpecialUnitaryBarycentricBlockGenerator r ε L N U c : Matrix n n ℂ) *
        star (u (torusBlockCenter L N c.site) : Matrix n n ℂ) := by
    rw [coe_torusSpecialUnitaryBarycentricBlockGenerator,
      coe_torusSpecialUnitaryBarycentricBlockGenerator]
    simp only [barycentricBlockAverageGenerator, Finset.mul_sum, Finset.sum_mul, mul_smul_comm,
      smul_mul_assoc]
    refine Finset.sum_congr rfl fun q hq ↦ congrArg _ ?_
    rw [hloop q hq, ← Unitary.star_eq_inv, Submonoid.coe_mul, Submonoid.coe_mul,
      Unitary.coe_star, CStarAlgebra.cfc_unitary_conj, mul_neg, neg_mul, mul_smul_comm,
      smul_mul_assoc]
    rfl
  rw [torusSpecialUnitaryBarycentricBlockAverageMap,
    Matrix.specialUnitaryGroup.expTracelessPart_of_coe_eq_mul_mul_star _ hY,
    pathHolonomy_gaugeTransform, pathEnd_replicate, gaugeTransform_apply,
    torusSpecialUnitaryBarycentricBlockAverageMap]
  simp only [Function.comp_apply, LatticeLink.target, torusBlockCenter_add_single]
  group

/-- **At a pair faithful on `S_c(ω)` the extended block average is gauge covariant**, on every
torus: on `S_c(ω)` by
`IsFaithfulOn.torusSpecialUnitaryBarycentricBlockAverageMap_gaugeTransform_apply`, off it as the
double-contour average or the transport (no tolerance read). -/
theorem IsFaithfulOn.torusSpecialUnitaryExtendedBlockAverageMap_gaugeTransform
    [NeZero L] (hf : IsFaithfulOn ι n L r ε ω) (N : ℕ) [NeZero N]
    (u : (ι → ZMod (L * N)) → Matrix.specialUnitaryGroup n ℂ)
    (U : LatticeLink (ι → ZMod (L * N)) ι → Matrix.specialUnitaryGroup n ℂ) :
    torusSpecialUnitaryExtendedBlockAverageMap r ε ω L N
        (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u U) =
      gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1))
        (u ∘ torusBlockCenter L N) (torusSpecialUnitaryExtendedBlockAverageMap r ε ω L N U) := by
  funext c
  have hS := gaugeTransform_mem_doubleBlockSmallSet_iff (ω := ω) (c := c) u U
  have hD : toUnitaryField (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1))
      u U) ∈ blockAverageDomain (A := Matrix n n ℂ) (Pi.single · 1) L
        (torusBlockCenter L N c.site) c.dir ↔ toUnitaryField U ∈ blockAverageDomain
          (A := Matrix n n ℂ) (Pi.single · 1) L (torusBlockCenter L N c.site) c.dir := by
    rw [toUnitaryField_gaugeTransform]
    exact gaugeTransform_mem_blockAverageDomain_iff _ _
  rw [gaugeTransform_apply]
  by_cases h₁ : U ∈ doubleBlockSmallSet n L N ω c
  · rw [torusSpecialUnitaryExtendedBlockAverageMap_of_mem (hS.2 h₁),
      torusSpecialUnitaryExtendedBlockAverageMap_of_mem h₁,
      hf.torusSpecialUnitaryBarycentricBlockAverageMap_gaugeTransform_apply h₁ u,
      gaugeTransform_apply]
  by_cases h₂ : toUnitaryField U ∈ blockAverageDomain (A := Matrix n n ℂ) (Pi.single · 1) L
      (torusBlockCenter L N c.site) c.dir
  · rw [torusSpecialUnitaryExtendedBlockAverageMap_of_notMem_of_mem (mt hS.1 h₁) (hD.2 h₂),
      torusSpecialUnitaryExtendedBlockAverageMap_of_notMem_of_mem h₁ h₂,
      torusSpecialUnitaryBlockAverageMap_gaugeTransform, gaugeTransform_apply]
  · rw [torusSpecialUnitaryExtendedBlockAverageMap_of_notMem_of_notMem (mt hS.1 h₁) (mt hD.1 h₂),
      torusSpecialUnitaryExtendedBlockAverageMap_of_notMem_of_notMem h₁ h₂,
      pathHolonomy_gaugeTransform, pathEnd_replicate]
    simp only [Function.comp_apply, LatticeLink.target, torusBlockCenter_add_single]

/-- **The map of the threshold is gauge covariant** wherever the extended block average at the
fallback pair is
(at a faithful pair, `IsFaithfulOn.torusSpecialUnitaryExtendedBlockAverageMap_gaugeTransform`). -/
theorem torusSpecialUnitaryFaithfulBlockAverageMap_gaugeTransform [NeZero L] {N : ℕ} [NeZero N]
    (h : ∀ (u : (ι → ZMod (L * N)) → Matrix.specialUnitaryGroup n ℂ)
      (U : LatticeLink (ι → ZMod (L * N)) ι → Matrix.specialUnitaryGroup n ℂ),
      torusSpecialUnitaryExtendedBlockAverageMap r ε ω L N
          (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u U) =
        gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1))
          (u ∘ torusBlockCenter L N) (torusSpecialUnitaryExtendedBlockAverageMap r ε ω L N U))
    (u : (ι → ZMod (L * N)) → Matrix.specialUnitaryGroup n ℂ)
    (U : LatticeLink (ι → ZMod (L * N)) ι → Matrix.specialUnitaryGroup n ℂ) :
    torusSpecialUnitaryFaithfulBlockAverageMap ι n r ε ω L N
        (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u U) =
      gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1))
        (u ∘ torusBlockCenter L N)
        (torusSpecialUnitaryFaithfulBlockAverageMap ι n r ε ω L N U) := by
  by_cases hq : ∃ q : ℝ × ℝ, IsFaithfulOn ι n L q.1 q.2 ω
  · obtain ⟨q, hq⟩ := hq
    rw [hq.torusSpecialUnitaryFaithfulBlockAverageMap_eq]
    exact hq.torusSpecialUnitaryExtendedBlockAverageMap_gaugeTransform N u U
  · rw [torusSpecialUnitaryFaithfulBlockAverageMap_of_not hq]
    exact h u U

end SourceThreshold

/-! ### The flat field along the tower -/

namespace LargeField

variable {L N : ℕ}

/-- **The iterated averages of the flat field are flat** for one-step maps fixing it. -/
theorem levelAverage_one_of_map_one
    {A : (j : ℕ) → LevelField ι n L N (j + 1) → LevelField ι n L N j} (hA : ∀ j, A j 1 = 1)
    (m : ℕ) : ∀ (k : ℕ) (c : LatticeLink (ι → ZMod (towerSize L N m)) ι),
      levelAverage L N m k (1 : LevelField ι n L N (m + k)) c A = 1
  | 0, _ => rfl
  | k + 1, c => by
    rw [levelAverage_succ_apply m k _ c A, hA]
    exact levelAverage_one_of_map_one hA m k c

/-- **The averages of the flat field are flat** on every level, for one-step maps fixing it. -/
theorem finestAverage_one_of_map_one {K : ℕ}
    {A : (j : ℕ) → LevelField ι n L N (j + 1) → LevelField ι n L N j} (hA : ∀ j, A j 1 = 1)
    (i : ℕ) (b : LatticeLink (ι → ZMod (towerSize L N i)) ι) :
    finestAverage L N i (1 : LevelField ι n L N K) b A = 1 := by
  unfold finestAverage
  split_ifs with h
  · obtain ⟨k, rfl⟩ : ∃ k, K = i + k := ⟨K - i, (Nat.add_sub_cancel' h).symm⟩
    have key : ∀ (k' : ℕ) (hk : i + k = i + k'),
        levelAverage L N i k' (cast (congrArg (LevelField ι n L N) hk)
          (1 : LevelField ι n L N (i + k))) b A = 1 := by
      intro k' hk
      obtain rfl : k = k' := Nat.add_left_cancel hk
      rw [cast_eq]
      exact levelAverage_one_of_map_one hA i k b
    exact key _ (Nat.add_sub_cancel' h).symm
  · rfl

end LargeField

end LatticeGauge
