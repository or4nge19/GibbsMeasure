/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.MixedCurvature
public import GibbsMeasure.Model.LatticeGauge.SpecialUnitaryMeasurable
public import GibbsMeasure.Mathlib.Analysis.CStarAlgebra.Matrix.IntrinsicLog
public import GibbsMeasure.Model.LatticeGauge.AxialEstimateLocal

/-!
# The extended block average and the averages along the tower by a general one-step map

**The extended block average** (`torusSpecialUnitaryExtendedBlockAverageMap`), the averaging map
`𝓜 : 𝒱_k → 𝒱_{k+1}` of `theorem_0_complete_account_raw_I.tex` (5d883a6) L815–842, bond by bond:
* (a) on the small-field set `S_c` of the coarse bond `c` (`doubleBlockSmallSet`, L815–817: the
  plaquettes contained in the double block of `c` within `ω` of `1` in the normalised
  Hilbert–Schmidt norm, `tr 1 = 1`), Bałaban's symmetrised average CMP 109 (0.11)–(0.12) on the
  inner group mean (0.10), the carrier's `torusSpecialUnitaryBarycentricBlockAverageMap`;
* (b) off `S_c`, the double-contour average (0.4) where all its logarithms are defined (the loops
  have spectrum in the slit plane, `blockAverageDomain`), the carrier's
  `torusSpecialUnitaryBlockAverageMap`;
* on the remaining set, the transport along the straight path of `c`.
The logarithms are the carrier's principal ones. YM4 (`YM4_sketch_500.tex` L240) has
`G = SU(2)`; [CA] L823–826 names the intrinsic logarithm of `G`. For `SU(2)` they agree, and
the maps are [CA]'s (section `FinTwo`): the intrinsic logarithm of `SU(2)` is the principal
argument, defined exactly off `-1` (`Matrix.specialUnitaryGroup.invOn_argSelfAdjoint_fin_two`,
`Matrix.specialUnitaryGroup.bijOn_expUnitary_fin_two`); the domain of (0.4) is where all its
logarithms are defined (`toUnitaryField_mem_blockAverageDomain_iff_fin_two`); and where the loops
have spectrum in the slit plane every logarithm of (0.4) and (0.12) is intrinsic and no traceless
projection occurs (`toUnitary_torusSpecialUnitaryBlockAverageMap_fin_two`,
`eventually_toUnitary_torusSpecialUnitaryBarycentricBlockAverageMap_fin_two`). For `n ≥ 3` the
principal logarithm of branch (b) is not the intrinsic one in general (Divergences
DEF-AVERAGE-BRANCH; `SU(N)`, `N ≥ 3`, is a research gate). This is the symmetric contour
average (R3) of `YM4_sketch_500.tex` L5631–5651 with [CA]'s measurable extension.

**`S_c` lies in the domain of (0.12)** ([CA] I:L808–812): for all small `r`, `ε`, uniformly in
the torus, at thresholds `ω` with `(2 d L)² √n ω < ε` and `(2 (d + 1) L)² √n ω < 1 / 2`, so the
fallbacks of (0.11)–(0.12) never occur on `S_c`
(`eventually_doubleBlockSmallSet_subset_barycentricBlockAverageDomain`, reading only the
plaquettes of the double block: `isPlaquetteBoundOver_of_mem_doubleBlockSmallSet`); for `SU(2)`
the extended map on `S_c` is then [CA]'s branch (a)
(`eventually_toUnitary_torusSpecialUnitaryExtendedBlockAverageMap_of_mem_fin_two`). In [CA]'s
order (`ω_M(L)` fixed once): for all small `r`, every small threshold `ω` is admissible at the
contour tolerance `ε = κ ω`, `κ = (2 d L)² √n + 1` (`eventually_isBarycentricThreshold_mul`), so
a fixed threshold is not lost when the tolerance is set from it.

**[CA]'s map at a threshold is one map** (RV14 §9 item 1): on a set `G` of pairs `(r, ε)`
containing, for all small `r`, all small `ε`, any two pairs at which `ω` is admissible give the
same extended map at `ω` (`exists_torusSpecialUnitaryExtendedBlockAverageMap_eq`, from the
uniqueness of the barycenter, `NormedSpace.exists_unitaryExpBarycenter_eq`). So there is a map
`𝓜 ω` of the threshold alone, every small threshold is admissible at a pair of `G`, and at every
admissible pair of `G` the extended map at `ω` is `𝓜 ω`
(`exists_eq_torusSpecialUnitaryExtendedBlockAverageMap`): the tolerances are proof data. Outside
`G` (large `r`) barycenters need not be unique and no identification is claimed.

Proved here, for all small tolerances `r`, `ε` of the inner mean, uniformly in the torus, and
every threshold `ω`:
* `eventually_measurable_torusSpecialUnitaryBarycentricBlockAverageMap_uniform`: the symmetrised
  average is Borel measurable on every field (the carrier had almost everywhere measurability on
  its domain only); its gauge covariance uniformly in the torus is
  `eventually_torusSpecialUnitaryBarycentricBlockAverageMap_gaugeTransform_uniform`;
* `eventually_measurable_torusSpecialUnitaryExtendedBlockAverageMap_uniform`: the extended map is
  Borel;
* `eventually_torusSpecialUnitaryExtendedBlockAverageMap_gaugeTransform_uniform`: it is gauge
  covariant (the gauge covariance 500:L5648–5649 requires of the extension): each branch is, and
  each branch set is gauge invariant (`gaugeTransform_mem_doubleBlockSmallSet_iff`,
  `gaugeTransform_mem_blockAverageDomain_iff`).
The symmetry of the inner mean in its inputs and its bi-equivariance are the carrier's
`NormedSpace.unitaryExpBarycenter_comp_equiv` and
`NormedSpace.eventually_unitaryExpBarycenter_mul_mul`.

**Averages by a general one-step map.** For one-step maps `A j` (`levelAverage`,
`finestAverage`, `mixedData` take them as their optional argument): measurability of the averages
of a finest field (`measurable_finestAverage_of_measurable`, `measurable_mixedData_of_measurable`)
from that of the iterates (`measurable_levelAverage_of_measurable`, `…SpecialUnitaryMeasurable`);
the gauge covariance of the iterates is `levelAverage_gaugeTransform_of_covariant`
(`…LargeField.StepCritical`), of the averages and mixed data
`finestAverage_gaugeTransform_of_covariant`, `mixedData_gaugeTransform_eq_of_covariant`
(`…LargeField.MixedCurvature`). For the extended map, `eventually_measurable_mixedData_extended`
and `eventually_levelAverage_gaugeTransform_extended`.
-/

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped Matrix.Norms.L2Operator

namespace LatticeGauge

variable {ι n : Type*} [Fintype ι] [LinearOrder ι] [Fintype n] [DecidableEq n] {L N : ℕ}

/-! ### The small-field set of a coarse bond -/

variable (n L N) in
/-- **The small-field set of a coarse bond** `S_c` ([CA] I:L815–817): the fine fields whose
plaquette variables `U(∂p)`, for the plaquettes `p` of the fine torus contained in the double block
of `c` (the union of the blocks of the end points of `c`), are within `ω` of `1` in the normalised
Hilbert–Schmidt norm `|Y| = (tr Y*Y)^{1/2}`, `tr 1 = 1`. -/
def doubleBlockSmallSet (ω : ℝ) (c : LatticeLink (ι → ZMod N) ι) :
    Set (LatticeLink (ι → ZMod (L * N)) ι → Matrix.specialUnitaryGroup n ℂ) :=
  {U | ∀ p : LatticePlaquette (ι → ZMod (L * N)) ι,
    p.corners (Pi.single · 1) ⊆
        {x | torusBlockIndex L N x = c.site ∨ torusBlockIndex L N x = c.target (Pi.single · 1)} →
      Real.sqrt (((Fintype.card n : ℂ)⁻¹ *
        (star (((plaquetteHolonomy (Pi.single · 1) U p : Matrix.specialUnitaryGroup n ℂ) :
          Matrix n n ℂ) - 1) * (((plaquetteHolonomy (Pi.single · 1) U p :
            Matrix.specialUnitaryGroup n ℂ) : Matrix n n ℂ) - 1)).trace).re) < ω}

/-- The normalised Hilbert–Schmidt norm of `g - 1` is invariant under conjugation by `SU(n)`. -/
theorem trace_star_conj_sub_one_mul (u g : Matrix.specialUnitaryGroup n ℂ) :
    (star (((u * g * u⁻¹ : Matrix.specialUnitaryGroup n ℂ) : Matrix n n ℂ) - 1) *
        (((u * g * u⁻¹ : Matrix.specialUnitaryGroup n ℂ) : Matrix n n ℂ) - 1)).trace =
      (star ((g : Matrix n n ℂ) - 1) * ((g : Matrix n n ℂ) - 1)).trace := by
  have hu : star (u : Matrix n n ℂ) * u = 1 :=
    Matrix.mem_unitaryGroup_iff'.1 (Matrix.specialUnitaryGroup_le_unitaryGroup u.2)
  have hinv : ((u⁻¹ : Matrix.specialUnitaryGroup n ℂ) : Matrix n n ℂ) =
      star (u : Matrix n n ℂ) := rfl
  have hc : ((u * g * u⁻¹ : Matrix.specialUnitaryGroup n ℂ) : Matrix n n ℂ) - 1 =
      (u : Matrix n n ℂ) * ((g : Matrix n n ℂ) - 1) * star (u : Matrix n n ℂ) := by
    have h1 : (u : Matrix n n ℂ) * star (u : Matrix n n ℂ) = 1 :=
      Matrix.mem_unitaryGroup_iff.1 (Matrix.specialUnitaryGroup_le_unitaryGroup u.2)
    rw [Submonoid.coe_mul, Submonoid.coe_mul, hinv, mul_sub, sub_mul, mul_one, h1]
  rw [hc, StarMul.star_mul, StarMul.star_mul, star_star]
  simp only [mul_assoc]
  rw [← mul_assoc (star (u : Matrix n n ℂ)) (u : Matrix n n ℂ), hu, one_mul,
    Matrix.trace_mul_comm, mul_assoc, mul_assoc, hu, mul_one]

/-- **The small-field set of a coarse bond is gauge invariant**: the plaquette variables are
conjugated. -/
theorem gaugeTransform_mem_doubleBlockSmallSet_iff {ω : ℝ} {c : LatticeLink (ι → ZMod N) ι}
    (u : (ι → ZMod (L * N)) → Matrix.specialUnitaryGroup n ℂ)
    (U : LatticeLink (ι → ZMod (L * N)) ι → Matrix.specialUnitaryGroup n ℂ) :
    gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u U ∈
        doubleBlockSmallSet n L N ω c ↔ U ∈ doubleBlockSmallSet n L N ω c := by
  simp only [doubleBlockSmallSet, Set.mem_ofPred_eq, plaquetteHolonomy_gaugeTransform,
    trace_star_conj_sub_one_mul]

/-- **The small-field set of a coarse bond is open.** -/
theorem isOpen_doubleBlockSmallSet [NeZero L] [NeZero N] (ω : ℝ)
    (c : LatticeLink (ι → ZMod N) ι) :
    IsOpen (doubleBlockSmallSet n L N ω c) := by
  have hcont (p : LatticePlaquette (ι → ZMod (L * N)) ι) : Continuous fun
      U : LatticeLink (ι → ZMod (L * N)) ι → Matrix.specialUnitaryGroup n ℂ ↦
      Real.sqrt (((Fintype.card n : ℂ)⁻¹ *
        (star (((plaquetteHolonomy (Pi.single · 1) U p : Matrix.specialUnitaryGroup n ℂ) :
          Matrix n n ℂ) - 1) * (((plaquetteHolonomy (Pi.single · 1) U p :
            Matrix.specialUnitaryGroup n ℂ) : Matrix n n ℂ) - 1)).trace).re) := by
    have hh : Continuous fun U : LatticeLink (ι → ZMod (L * N)) ι →
        Matrix.specialUnitaryGroup n ℂ ↦ ((plaquetteHolonomy (Pi.single · 1) U p :
          Matrix.specialUnitaryGroup n ℂ) : Matrix n n ℂ) :=
      continuous_subtype_val.comp (by
        simp only [plaquetteHolonomy, squareHolonomy_eq_pathHolonomy]
        exact continuous_pathHolonomy _ _)
    exact Real.continuous_sqrt.comp (Complex.continuous_re.comp (continuous_const.mul
      ((((hh.sub continuous_const).star).mul (hh.sub continuous_const)).matrix_trace)))
  simp only [doubleBlockSmallSet, Set.ofPred_forall]
  exact isOpen_iInter_of_finite fun p ↦ isOpen_iInter_of_finite fun _ ↦
    isOpen_lt (hcont p) continuous_const

/-! ### The extended block average -/

open scoped Classical in
/-- **The extended block average** ([CA] I:L828–842) on the coarse bond `c`: Bałaban's
symmetrised average (0.12) (`torusSpecialUnitaryBarycentricBlockAverageMap r ε`, inner mean within
`r` of contours within `ε`) on the small-field set `S_c` at the threshold `ω`
(`doubleBlockSmallSet`); off it the double-contour average (0.4)
(`torusSpecialUnitaryBlockAverageMap`) where all its loops have spectrum in the slit plane
(`blockAverageDomain`); otherwise the transport along the straight path of `c`. -/
noncomputable def torusSpecialUnitaryExtendedBlockAverageMap (r ε ω : ℝ) (L N : ℕ)
    (U : LatticeLink (ι → ZMod (L * N)) ι → Matrix.specialUnitaryGroup n ℂ) :
    LatticeLink (ι → ZMod N) ι → Matrix.specialUnitaryGroup n ℂ := fun c ↦
  if U ∈ doubleBlockSmallSet n L N ω c then
    torusSpecialUnitaryBarycentricBlockAverageMap r ε L N U c
  else if toUnitaryField U ∈
      blockAverageDomain (A := Matrix n n ℂ) (Pi.single · 1) L (torusBlockCenter L N c.site) c.dir
    then torusSpecialUnitaryBlockAverageMap L N U c
  else pathHolonomy (Pi.single · 1) U (torusBlockCenter L N c.site) (List.replicate L (c.dir, true))

variable {r ε ω : ℝ}

/-- On `S_c` the extended block average is the symmetrised average (0.12) ([CA] (a)). -/
theorem torusSpecialUnitaryExtendedBlockAverageMap_of_mem
    {U : LatticeLink (ι → ZMod (L * N)) ι → Matrix.specialUnitaryGroup n ℂ}
    {c : LatticeLink (ι → ZMod N) ι} (h : U ∈ doubleBlockSmallSet n L N ω c) :
    torusSpecialUnitaryExtendedBlockAverageMap r ε ω L N U c =
      torusSpecialUnitaryBarycentricBlockAverageMap r ε L N U c := by
  simp only [torusSpecialUnitaryExtendedBlockAverageMap, h, ↓reduceIte]

/-- Off `S_c`, where the loops of (0.4) have spectrum in the slit plane, the extended block
average is the double-contour average ([CA] (b)). -/
theorem torusSpecialUnitaryExtendedBlockAverageMap_of_notMem_of_mem
    {U : LatticeLink (ι → ZMod (L * N)) ι → Matrix.specialUnitaryGroup n ℂ}
    {c : LatticeLink (ι → ZMod N) ι} (h : U ∉ doubleBlockSmallSet n L N ω c)
    (h' : toUnitaryField U ∈ blockAverageDomain (A := Matrix n n ℂ) (Pi.single · 1) L
      (torusBlockCenter L N c.site) c.dir) :
    torusSpecialUnitaryExtendedBlockAverageMap r ε ω L N U c =
      torusSpecialUnitaryBlockAverageMap L N U c := by
  simp only [torusSpecialUnitaryExtendedBlockAverageMap, h, h', ↓reduceIte]

/-- On the remaining set the extended block average is the straight transport ([CA] (b)). -/
theorem torusSpecialUnitaryExtendedBlockAverageMap_of_notMem_of_notMem
    {U : LatticeLink (ι → ZMod (L * N)) ι → Matrix.specialUnitaryGroup n ℂ}
    {c : LatticeLink (ι → ZMod N) ι} (h : U ∉ doubleBlockSmallSet n L N ω c)
    (h' : toUnitaryField U ∉ blockAverageDomain (A := Matrix n n ℂ) (Pi.single · 1) L
      (torusBlockCenter L N c.site) c.dir) :
    torusSpecialUnitaryExtendedBlockAverageMap r ε ω L N U c =
      pathHolonomy (Pi.single · 1) U (torusBlockCenter L N c.site)
        (List.replicate L (c.dir, true)) := by
  simp only [torusSpecialUnitaryExtendedBlockAverageMap, h, h', ↓reduceIte]

/-! ### Measurability and gauge covariance, uniformly in the torus -/

section Uniform

variable [NeZero L]

/-- **The symmetrised average (0.12) is Borel measurable on every field**, for all small `r` and
`ε`, uniformly in the torus: its loops are products of measurable averaged contour variables and
transports, and the argument is measurable on `U(n)`. -/
theorem eventually_measurable_torusSpecialUnitaryBarycentricBlockAverageMap_uniform :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ (N : ℕ) [NeZero N],
      Measurable (torusSpecialUnitaryBarycentricBlockAverageMap (ι := ι) (n := n) r ε L N) := by
  filter_upwards [eventually_measurable_contourBarycenter_uniform (A := Matrix n n ℂ) (ι := ι)
    (blockOffsets L)] with r hr
  filter_upwards [hr] with ε hcb N _
  have hV : Measurable (toUnitaryField (ι := ι) (n := n) (L := L) (N := N)) :=
    continuous_toUnitaryField.measurable
  have hloop (y : ι → ZMod (L * N)) (μ : ι) (q : ι → ℤ) (hq : q ∈ blockOffsets L) :
      Measurable fun U : LatticeLink (ι → ZMod (L * N)) ι → Matrix.specialUnitaryGroup n ℂ ↦
        barycentricBlockLoop r ε (Pi.single · 1) L (toUnitaryField U) y μ q := by
    unfold barycentricBlockLoop
    have h₁ := (hcb q hq (ι → ZMod (L * N)) (Pi.single · 1) y).comp hV
    have h₂ := (hcb q hq (ι → ZMod (L * N)) (Pi.single · 1) (y + L • Pi.single μ 1)).comp hV
    exact (((h₁.mul ((continuous_pathHolonomy _ _).measurable.comp hV)).mul h₂.inv).mul
      ((continuous_pathHolonomy _ _).measurable.comp hV).inv)
  refine Measurable.of_eval fun c ↦ ?_
  have hgen : Measurable fun U : LatticeLink (ι → ZMod (L * N)) ι →
      Matrix.specialUnitaryGroup n ℂ ↦ barycentricBlockAverageGenerator r ε (Pi.single · 1) L
        (toUnitaryField U) (torusBlockCenter L N c.site) c.dir := by
    simp only [barycentricBlockAverageGenerator, neg_I_smul_cfc_log_coe_unitary]
    exact Finset.measurable_sum _ fun q hq ↦ Measurable.const_smul
      (measurable_subtype_coe.comp (Matrix.measurable_argSelfAdjoint.comp (hloop _ _ q hq))) _
  change Measurable fun U ↦ Matrix.specialUnitaryGroup.expTracelessPart
      (torusSpecialUnitaryBarycentricBlockGenerator r ε L N U c) *
    pathHolonomy (Pi.single · 1) U (torusBlockCenter L N c.site) (List.replicate L (c.dir, true))
  exact (Matrix.specialUnitaryGroup.continuous_expTracelessPart.measurable.comp
    hgen.subtype_mk).mul (continuous_pathHolonomy _ _).measurable

/-- **The extended block average is Borel measurable** on every field, for all small `r`, `ε`,
uniformly in the torus and in `ω` (the tolerances are fixed before `ω`): its three branches
are, on measurable (open) branch sets. -/
theorem eventually_measurable_torusSpecialUnitaryExtendedBlockAverageMap_uniform :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ (ω : ℝ) (N : ℕ) [NeZero N],
      Measurable (torusSpecialUnitaryExtendedBlockAverageMap (ι := ι) (n := n) r ε ω L N) := by
  filter_upwards [eventually_measurable_torusSpecialUnitaryBarycentricBlockAverageMap_uniform
    (ι := ι) (n := n) (L := L)] with r hr
  filter_upwards [hr] with ε hb ω N _
  refine Measurable.of_eval fun c ↦ ?_
  have hS := (isOpen_doubleBlockSmallSet (n := n) (L := L) (N := N) ω c).measurableSet
  have hD : MeasurableSet {U : LatticeLink (ι → ZMod (L * N)) ι → Matrix.specialUnitaryGroup n ℂ |
      toUnitaryField U ∈ blockAverageDomain (A := Matrix n n ℂ) (Pi.single · 1) L
        (torusBlockCenter L N c.site) c.dir} :=
    ((isOpen_blockAverageDomain (A := Matrix n n ℂ) (Pi.single · (1 : ZMod (L * N))) L
      (torusBlockCenter L N c.site) c.dir).preimage
        (continuous_toUnitaryField (ι := ι) (n := n) (L := L) (N := N))).measurableSet
  have h₁ : Measurable fun U ↦ torusSpecialUnitaryBarycentricBlockAverageMap r ε L N U c :=
    (measurable_pi_apply c).comp (hb N)
  have h₂ : Measurable fun U : LatticeLink (ι → ZMod (L * N)) ι →
      Matrix.specialUnitaryGroup n ℂ ↦ torusSpecialUnitaryBlockAverageMap L N U c :=
    (measurable_pi_apply c).comp measurable_torusSpecialUnitaryBlockAverageMap
  have h₃ : Measurable fun U : LatticeLink (ι → ZMod (L * N)) ι →
      Matrix.specialUnitaryGroup n ℂ ↦ pathHolonomy (Pi.single · 1) U
        (torusBlockCenter L N c.site) (List.replicate L (c.dir, true)) :=
    (continuous_pathHolonomy _ _).measurable
  exact Measurable.ite hS h₁ (Measurable.ite hD h₂ h₃)

/-- **Gauge covariance of the symmetrised average (0.12), uniformly in the torus**, for all
small `r` and `ε` (at a fixed torus, the carrier's
`eventually_torusSpecialUnitaryBarycentricBlockAverageMap_gaugeTransform`): the loops are
conjugated by the frame at the block centre. -/
theorem eventually_torusSpecialUnitaryBarycentricBlockAverageMap_gaugeTransform_uniform :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ (N : ℕ) [NeZero N]
      (u : (ι → ZMod (L * N)) → Matrix.specialUnitaryGroup n ℂ)
      (U : LatticeLink (ι → ZMod (L * N)) ι → Matrix.specialUnitaryGroup n ℂ),
        torusSpecialUnitaryBarycentricBlockAverageMap r ε L N
            (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u U) =
          gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1))
            (u ∘ torusBlockCenter L N)
            (torusSpecialUnitaryBarycentricBlockAverageMap r ε L N U) := by
  filter_upwards [eventually_contourBarycenter_gaugeTransform_uniform (A := Matrix n n ℂ) (ι := ι)
    (blockOffsets L)] with r hr
  filter_upwards [hr] with ε hc N _ u U
  have hloop (u' : (ι → ZMod (L * N)) → unitary (Matrix n n ℂ))
      (V : LatticeLink (ι → ZMod (L * N)) ι → unitary (Matrix n n ℂ)) (y : ι → ZMod (L * N))
      (μ : ι) (q : ι → ℤ) (hq : q ∈ blockOffsets L) :
      barycentricBlockLoop r ε (Pi.single · 1) L
          (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u' V) y μ q =
        u' y * barycentricBlockLoop r ε (Pi.single · 1) L V y μ q * (u' y)⁻¹ := by
    have h₁ := hc q hq (ι → ZMod (L * N)) (Pi.single · 1) u' V y
    have h₂ := hc q hq (ι → ZMod (L * N)) (Pi.single · 1) u' V (y + L • Pi.single μ 1)
    rw [barycentricBlockLoop, barycentricBlockLoop, h₁, h₂]
    simp only [pathHolonomy_gaugeTransform, pathEnd_replicate]
    rw [show y + ∑ ν, q ν • (Pi.single ν 1 : ι → ZMod (L * N)) + L • Pi.single μ 1 =
      y + L • Pi.single μ 1 + ∑ ν, q ν • (Pi.single ν 1 : ι → ZMod (L * N)) by abel]
    group
  have hgen (u' : (ι → ZMod (L * N)) → unitary (Matrix n n ℂ))
      (V : LatticeLink (ι → ZMod (L * N)) ι → unitary (Matrix n n ℂ)) (y : ι → ZMod (L * N))
      (μ : ι) : barycentricBlockAverageGenerator r ε (Pi.single · 1) L
          (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u' V) y μ =
        (u' y : Matrix n n ℂ) * barycentricBlockAverageGenerator r ε (Pi.single · 1) L V y μ *
          star (u' y : Matrix n n ℂ) := by
    simp only [barycentricBlockAverageGenerator, Finset.mul_sum, Finset.sum_mul, mul_smul_comm,
      smul_mul_assoc]
    refine Finset.sum_congr rfl fun q hq ↦ congrArg _ ?_
    rw [hloop u' V y μ q hq, ← Unitary.star_eq_inv, Submonoid.coe_mul, Submonoid.coe_mul,
      Unitary.coe_star, CStarAlgebra.cfc_unitary_conj, mul_neg, neg_mul, mul_smul_comm,
      smul_mul_assoc]
  ext1 c
  have hY : ((torusSpecialUnitaryBarycentricBlockGenerator r ε L N
      (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u U) c :
        selfAdjoint (Matrix n n ℂ)) : Matrix n n ℂ) =
      (u (torusBlockCenter L N c.site) : Matrix n n ℂ) *
        (torusSpecialUnitaryBarycentricBlockGenerator r ε L N U c : Matrix n n ℂ) *
        star (u (torusBlockCenter L N c.site) : Matrix n n ℂ) := by
    rw [coe_torusSpecialUnitaryBarycentricBlockGenerator,
      coe_torusSpecialUnitaryBarycentricBlockGenerator, toUnitaryField_gaugeTransform, hgen]
    rfl
  rw [torusSpecialUnitaryBarycentricBlockAverageMap,
    Matrix.specialUnitaryGroup.expTracelessPart_of_coe_eq_mul_mul_star _ hY,
    pathHolonomy_gaugeTransform, pathEnd_replicate, gaugeTransform_apply,
    torusSpecialUnitaryBarycentricBlockAverageMap]
  simp only [Function.comp_apply, LatticeLink.target, torusBlockCenter_add_single]
  group

/-- **Gauge covariance of the extended block average**, for all small `r`, `ε`, uniformly in the
torus and in the threshold `ω`: each branch is covariant and each branch set is gauge invariant
(the tolerances are those of the symmetrised average; `ω` enters only through the gauge
invariance of `S_c`, `gaugeTransform_mem_doubleBlockSmallSet_iff`). -/
theorem eventually_torusSpecialUnitaryExtendedBlockAverageMap_gaugeTransform_uniform :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ (ω : ℝ) (N : ℕ) [NeZero N]
      (u : (ι → ZMod (L * N)) → Matrix.specialUnitaryGroup n ℂ)
      (U : LatticeLink (ι → ZMod (L * N)) ι → Matrix.specialUnitaryGroup n ℂ),
        torusSpecialUnitaryExtendedBlockAverageMap r ε ω L N
            (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u U) =
          gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1))
            (u ∘ torusBlockCenter L N)
            (torusSpecialUnitaryExtendedBlockAverageMap r ε ω L N U) := by
  filter_upwards [eventually_torusSpecialUnitaryBarycentricBlockAverageMap_gaugeTransform_uniform
    (ι := ι) (n := n) (L := L)] with r hr
  filter_upwards [hr] with ε hb ω N _ u U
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
      torusSpecialUnitaryExtendedBlockAverageMap_of_mem h₁, hb N u U, gaugeTransform_apply]
  by_cases h₂ : toUnitaryField U ∈ blockAverageDomain (A := Matrix n n ℂ) (Pi.single · 1) L
      (torusBlockCenter L N c.site) c.dir
  · rw [torusSpecialUnitaryExtendedBlockAverageMap_of_notMem_of_mem (mt hS.1 h₁) (hD.2 h₂),
      torusSpecialUnitaryExtendedBlockAverageMap_of_notMem_of_mem h₁ h₂,
      torusSpecialUnitaryBlockAverageMap_gaugeTransform, gaugeTransform_apply]
  · rw [torusSpecialUnitaryExtendedBlockAverageMap_of_notMem_of_notMem (mt hS.1 h₁) (mt hD.1 h₂),
      torusSpecialUnitaryExtendedBlockAverageMap_of_notMem_of_notMem h₁ h₂,
      pathHolonomy_gaugeTransform, pathEnd_replicate]
    simp only [Function.comp_apply, LatticeLink.target, torusBlockCenter_add_single]

end Uniform

/-! ### `S_c` lies in the domain of the symmetrised average for small `ω` -/

section Domain

/-- **`S_c` bounds the plaquettes over the pair of blocks of `c`** in the operator norm: a field
of `S_c` at the threshold `ω` has the plaquettes of the torus whose corners lie in the two blocks
of `c` within `√n ω` of `1` (the operator norm is at most the Hilbert–Schmidt norm
`√n |Y|`, `l2_opNorm_sq_le_re_trace_conjTranspose_mul_self`). -/
theorem isPlaquetteBoundOver_of_mem_doubleBlockSmallSet [NeZero L] [NeZero N] {ω : ℝ}
    {c : LatticeLink (ι → ZMod N) ι}
    {U : LatticeLink (ι → ZMod (L * N)) ι → Matrix.specialUnitaryGroup n ℂ}
    (hU : U ∈ doubleBlockSmallSet n L N ω c) :
    IsPlaquetteBoundOver L N {c.site, c.target (Pi.single · 1)} (√(Fintype.card n) * ω)
      (toUnitaryField U) := by
  intro p hp
  have hc : p.corners (Pi.single · 1) ⊆
      {x | torusBlockIndex L N x = c.site ∨ torusBlockIndex L N x = c.target (Pi.single · 1)} := by
    rw [corners_eq]
    exact fun q hq ↦ hp q hq
  have h := hU p hc
  set g := ((plaquetteHolonomy (Pi.single · 1) U p : Matrix.specialUnitaryGroup n ℂ) :
    Matrix n n ℂ)
  have hg : ((plaquetteHolonomy (Pi.single · 1) (toUnitaryField U) p :
      unitary (Matrix n n ℂ)) : Matrix n n ℂ) = g := by
    simp only [plaquetteHolonomy, squareHolonomy_eq_pathHolonomy, pathHolonomy_toUnitaryField,
      Matrix.specialUnitaryGroup.coe_toUnitary, g]
  rw [hg]
  set T := ((star (g - 1) * (g - 1)).trace).re
  have hT : ‖g - 1‖ ^ 2 ≤ T := Matrix.l2_opNorm_sq_le_re_trace_conjTranspose_mul_self (g - 1)
  have hT0 : 0 ≤ T := (sq_nonneg _).trans hT
  have hre : (((Fintype.card n : ℂ)⁻¹ * (star (g - 1) * (g - 1)).trace).re) =
      (Fintype.card n : ℝ)⁻¹ * T := by
    rw [show ((Fintype.card n : ℂ)⁻¹) = (((Fintype.card n : ℝ)⁻¹ : ℝ) : ℂ) by push_cast; rfl,
      Complex.re_ofReal_mul]
  rw [hre] at h
  rcases isEmpty_or_nonempty n with hn | hn
  · have : g - 1 = 0 := Subsingleton.elim _ _
    rw [this, _root_.norm_zero]
    exact mul_nonneg (Real.sqrt_nonneg _) ((Real.sqrt_nonneg _).trans h.le)
  have hn0 : (0 : ℝ) < Fintype.card n := by exact_mod_cast Fintype.card_pos
  calc ‖g - 1‖ ≤ √T := Real.le_sqrt_of_sq_le hT
    _ = √(Fintype.card n) * √((Fintype.card n : ℝ)⁻¹ * T) := by
        rw [← Real.sqrt_mul hn0.le, ← mul_assoc, mul_inv_cancel₀ hn0.ne', one_mul]
    _ ≤ √(Fintype.card n) * ω := mul_le_mul_of_nonneg_left h.le (Real.sqrt_nonneg _)

/-- **`S_c` lies in the domain of the symmetrised average (0.12)** ([CA] I:L808–812, L831–833):
for all small `r` and `ε`, uniformly in the torus, if `(2 d L)² √n ω < ε` and
`(2 (d + 1) L)² √n ω < 1 / 2`, every field of `S_c` at the threshold `ω` lies in the domain of
(0.12) on `c`: the contours of each family from the two end points of `c` carry transports within
`ε` of each other (so the inner means are barycenters, and the axial fallback of
`contourBarycenter` does not occur) and every loop has spectrum in the slit plane. Only the
plaquettes of the double block of `c` are read (the box forms of `AxialEstimateLocal`,
`InterfaceExtension`). -/
theorem eventually_doubleBlockSmallSet_subset_barycentricBlockAverageDomain [NeZero L] :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ ω : ℝ, 0 ≤ ω →
      ((2 * Fintype.card ι * L : ℕ) : ℝ) ^ 2 * (√(Fintype.card n) * ω) < ε →
      ((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) ^ 2 * (√(Fintype.card n) * ω) < 1 / 2 →
      ∀ (N : ℕ) [NeZero N] (c : LatticeLink (ι → ZMod N) ι)
        (U : LatticeLink (ι → ZMod (L * N)) ι → Matrix.specialUnitaryGroup n ℂ),
        U ∈ doubleBlockSmallSet n L N ω c →
          toUnitaryField U ∈ barycentricBlockAverageDomain r ε (Pi.single · 1) L
            (torusBlockCenter L N c.site) c.dir := by
  let +nondep : NormedAlgebra ℚ (Matrix n n ℂ) := .restrictScalars ℚ ℂ (Matrix n n ℂ)
  have hexp : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ Z : Matrix n n ℂ, ‖Z‖ < r →
      ‖NormedSpace.exp Z - 1‖ < 1 / 4 := by
    have h : Tendsto (fun Z : Matrix n n ℂ ↦ NormedSpace.exp Z) (𝓝 0) (𝓝 1) := by
      simpa using (NormedSpace.exp_continuous (𝔸 := Matrix n n ℂ)).tendsto 0
    obtain ⟨r₀, hr₀, hr⟩ := Metric.eventually_nhds_iff.1
      (h.eventually (Metric.ball_mem_nhds (1 : Matrix n n ℂ) (by norm_num : (0 : ℝ) < 1 / 4)))
    filter_upwards [Ioo_mem_nhdsGT hr₀] with r hr' Z hZ
    simpa [dist_eq_norm] using hr (y := Z) (by simpa using hZ.trans hr'.2)
  have hb : ∀ q ∈ (blockOffsets L : Finset (ι → ℤ)), ∀ᶠ r in 𝓝[>] (0 : ℝ),
      ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ (V : contourFamily q → unitary (Matrix n n ℂ))
        (d : unitary (Matrix n n ℂ)), (∀ j k, ‖(V j : Matrix n n ℂ) - V k‖ < ε) →
          NormedSpace.IsExpBarycenter r (fun j ↦ (V j : Matrix n n ℂ))
            (NormedSpace.unitaryExpBarycenter r ε V d) := fun q _ ↦ by
    filter_upwards [NormedSpace.eventually_unitaryExpBarycenter (A := Matrix n n ℂ)
      (ι := contourFamily q)] with r h
    filter_upwards [h] with ε h V d hV
    exact (h V d hV).1
  filter_upwards [hexp, eventually_eventually_all_finset _ hb] with r hexp hb
  filter_upwards [hb] with ε hb ω hω hωε hω2 N _ c U hU q hq
  set δ := √(Fintype.card n) * ω
  have hδ : 0 ≤ δ := mul_nonneg (Real.sqrt_nonneg _) hω
  have hB := isPlaquetteBoundOver_of_mem_doubleBlockSmallSet hU
  set V := toUnitaryField U
  set μ := c.dir
  set e : ι → ι → ZMod (L * N) := (Pi.single · 1)
  have hq' : ∀ ν, -((L / 2 : ℕ) : ℤ) ≤ q ν ∧ q ν < L - (L / 2 : ℕ) := mem_blockOffsets.1 hq
  have hsmall (z : ι → ZMod N) (hz : z ∈ ({c.site, c.target (Pi.single · 1)} :
      Set (ι → ZMod N))) : V ∈ smallContourSet ε e (torusBlockCenter L N z) q := by
    intro Γ hΓ Γ' hΓ'
    have hch := torusBlockIndex_torusBlockOffset_torusBlockCenter_add (L := L) (N := N) z hq'
    have h := norm_pathHolonomy_sub_le_of_contourFamily_of_box hB hδ
      (torusBlockCenter L N z + fun ν ↦ (q ν : ZMod (L * N))) μ (by rw [hch.1]; exact hz)
      (Γ₁ := Γ) (Γ₂ := Γ') (by rw [hch.2]; exact hΓ) (by rw [hch.2]; exact hΓ')
    rw [hch.1] at h
    exact h.trans_lt hωε
  have htgt : torusBlockCenter L N c.site + L • e μ =
      torusBlockCenter L N (c.target (Pi.single · 1)) :=
    (torusBlockCenter_add_single c.site μ).symm
  refine ⟨hsmall _ (Or.inl rfl), htgt ▸ hsmall _ (Or.inr rfl),
    spectrum_subset_slitPlane_of_norm_sub_one_lt ?_⟩
  set y := torusBlockCenter L N c.site
  set Γ₀ := axialWord (Finset.univ : Finset ι).toList q
  have hΓ₀ : Γ₀ ∈ contourFamily q := axialWord_mem_contourFamily q
  have hclose (z : ι → ZMod (L * N)) (hz : V ∈ smallContourSet ε e z q) :
      ‖((contourBarycenter r ε e V z q : unitary (Matrix n n ℂ)) : Matrix n n ℂ) -
        pathHolonomy e V z Γ₀‖ < 1 / 4 := by
    obtain ⟨Z, hZ, hUZ, -⟩ := hb q hq (fun Γ : contourFamily q ↦ pathHolonomy e V z Γ)
      (pathHolonomy e V z Γ₀) fun j k ↦ hz j j.2 k k.2
    have h : ((pathHolonomy e V z Γ₀ : unitary (Matrix n n ℂ)) : Matrix n n ℂ) =
        NormedSpace.exp (Z ⟨Γ₀, hΓ₀⟩) * (contourBarycenter r ε e V z q : Matrix n n ℂ) :=
      hUZ ⟨Γ₀, hΓ₀⟩
    rw [norm_sub_rev, h, show NormedSpace.exp (Z ⟨Γ₀, hΓ₀⟩) *
        (contourBarycenter r ε e V z q : Matrix n n ℂ) -
          (contourBarycenter r ε e V z q : Matrix n n ℂ) = (NormedSpace.exp (Z ⟨Γ₀, hΓ₀⟩) - 1) *
            (contourBarycenter r ε e V z q : Matrix n n ℂ) by rw [sub_mul, one_mul],
      CStarRing.norm_mul_coe_unitary]
    exact hexp _ (hZ _)
  set B₁ := contourBarycenter r ε e V y q
  set B₂ := contourBarycenter r ε e V (y + L • e μ) q
  set a := pathHolonomy e V y Γ₀
  set b := pathHolonomy e V (y + L • e μ) Γ₀
  set h := pathHolonomy e V (y + ∑ ν, q ν • e ν) (List.replicate L (μ, true))
  set c' := pathHolonomy e V y (List.replicate L (μ, true))
  have h₁ : ‖((B₁ * h * B₂⁻¹ * c'⁻¹ : unitary (Matrix n n ℂ)) : Matrix n n ℂ) -
      ((a * h * B₂⁻¹ * c'⁻¹ : unitary (Matrix n n ℂ)) : Matrix n n ℂ)‖ =
        ‖(B₁ : Matrix n n ℂ) - a‖ := by
    have := CStarRing.norm_coe_unitary_mul_mul_sub 1 (h * B₂⁻¹ * c'⁻¹) B₁ a
    simpa [mul_assoc] using this
  have h₂ : ‖((a * h * B₂⁻¹ * c'⁻¹ : unitary (Matrix n n ℂ)) : Matrix n n ℂ) -
      ((a * h * b⁻¹ * c'⁻¹ : unitary (Matrix n n ℂ)) : Matrix n n ℂ)‖ =
        ‖(b : Matrix n n ℂ) - B₂‖ := by
    have := CStarRing.norm_coe_unitary_mul_mul_sub (a * h) c'⁻¹ B₂⁻¹ b⁻¹
    rw [CStarRing.norm_coe_unitary_inv_sub_inv] at this
    rw [norm_sub_rev (b : Matrix n n ℂ)]
    simpa [mul_assoc] using this
  have h₃ : ‖((a * h * b⁻¹ * c'⁻¹ : unitary (Matrix n n ℂ)) : Matrix n n ℂ) - 1‖ ≤
      ((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) ^ 2 * δ := by
    have hloop := norm_pathHolonomy_blockLoopWord_sub_one_le_of_box U c.site μ hδ
      (isPlaquetteBoundOver_box hB (Or.inl rfl) (Or.inr rfl) le_rfl) ⟨q, Γ₀, Γ₀⟩
      (Finset.mem_sigma.2 ⟨hq, Finset.mem_product.2 ⟨hΓ₀, hΓ₀⟩⟩)
    have hah : a * h = pathHolonomy e V y (Γ₀ ++ List.replicate L (μ, true)) := by
      rw [pathHolonomy_append, pathEnd_of_mem_contourFamily hΓ₀]
    have hcb : c' * b = pathHolonomy e V y (List.replicate L (μ, true) ++ Γ₀) := by
      rw [pathHolonomy_append, pathEnd_replicate]
    have hend : pathEnd e y (Γ₀ ++ List.replicate L (μ, true)) =
        pathEnd e y (List.replicate L (μ, true) ++ Γ₀) :=
      pathEnd_eq_of_perm List.perm_append_comm y
    have hword : blockLoopWord L μ Γ₀ Γ₀ = (Γ₀ ++ List.replicate L (μ, true)) ++
        FreeGroup.invRev (List.replicate L (μ, true) ++ Γ₀) := by
      simp [blockLoopWord, FreeGroup.invRev_append]
    rw [show a * h * b⁻¹ * c'⁻¹ = (a * h) * (c' * b)⁻¹ by group, hah, hcb,
      ← pathHolonomy_append_invRev V hend, ← hword]
    exact hloop
  have hc₁ := hclose y (hsmall _ (Or.inl rfl))
  have hc₂ := hclose (y + L • e μ) (htgt ▸ hsmall _ (Or.inr rfl))
  rw [norm_sub_rev] at hc₂
  change ‖((B₁ * h * B₂⁻¹ * c'⁻¹ : unitary (Matrix n n ℂ)) : Matrix n n ℂ) - 1‖ < 1
  calc ‖((B₁ * h * B₂⁻¹ * c'⁻¹ : unitary (Matrix n n ℂ)) : Matrix n n ℂ) - 1‖
      ≤ ‖((B₁ * h * B₂⁻¹ * c'⁻¹ : unitary (Matrix n n ℂ)) : Matrix n n ℂ) -
          ((a * h * B₂⁻¹ * c'⁻¹ : unitary (Matrix n n ℂ)) : Matrix n n ℂ)‖ +
        (‖((a * h * B₂⁻¹ * c'⁻¹ : unitary (Matrix n n ℂ)) : Matrix n n ℂ) -
            ((a * h * b⁻¹ * c'⁻¹ : unitary (Matrix n n ℂ)) : Matrix n n ℂ)‖ +
          ‖((a * h * b⁻¹ * c'⁻¹ : unitary (Matrix n n ℂ)) : Matrix n n ℂ) - 1‖) :=
        (norm_sub_le_norm_sub_add_norm_sub _
          ((a * h * B₂⁻¹ * c'⁻¹ : unitary (Matrix n n ℂ)) : Matrix n n ℂ) _).trans
          (add_le_add le_rfl (norm_sub_le_norm_sub_add_norm_sub _ _ _))
    _ < 1 / 4 + (1 / 4 + 1 / 2) := by
        rw [h₁, h₂]
        gcongr
        exact h₃.trans_lt hω2
    _ = 1 := by norm_num

variable (ι n L) in
/-- **An admissible threshold of the extended block average** ([CA] I:L808–811: a number
`ω_M(L) > 0` such that the formulas of CMP 109 (0.10)–(0.12) are defined on the configurations
whose plaquette variables lie within `ω_M(L)` of `1`): `ω > 0` and, on every torus, every field
of the small-field set `S_c` of a coarse bond `c` at the threshold `ω` lies in the domain of the
symmetrised average (0.12) on `c` at the tolerances `r`, `ε` (its contours close, its inner means
barycenters, its loops with spectrum in the slit plane). Witness: all small thresholds, for all
small `r`, `ε` (`eventually_isBarycentricThreshold`). -/
def IsBarycentricThreshold (r ε ω : ℝ) : Prop :=
  0 < ω ∧ ∀ (N : ℕ) [NeZero N] (c : LatticeLink (ι → ZMod N) ι),
    ∀ U ∈ doubleBlockSmallSet n L N ω c,
      toUnitaryField U ∈ barycentricBlockAverageDomain r ε (Pi.single · 1) L
        (torusBlockCenter L N c.site) c.dir

/-- **Small thresholds are admissible** for all small tolerances `r`, `ε`
(`eventually_doubleBlockSmallSet_subset_barycentricBlockAverageDomain`). -/
theorem eventually_isBarycentricThreshold [NeZero L] :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ᶠ ω in 𝓝[>] (0 : ℝ),
      IsBarycentricThreshold ι n L r ε ω := by
  filter_upwards [eventually_doubleBlockSmallSet_subset_barycentricBlockAverageDomain
    (ι := ι) (n := n) (L := L)] with r hr
  filter_upwards [hr, self_mem_nhdsWithin] with ε hε hε0
  have hlt : ∀ C δ : ℝ, 0 < δ → ∀ᶠ ω in 𝓝 (0 : ℝ), C * (√(Fintype.card n) * ω) < δ :=
    fun C δ hδ ↦ (by fun_prop : Continuous fun ω : ℝ ↦ C * (√(Fintype.card n) * ω)).continuousAt
      |>.eventually_lt continuousAt_const (by simpa using hδ)
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (hlt _ ε hε0),
    nhdsWithin_le_nhds (hlt _ (1 / 2) one_half_pos)] with ω hω h₁ h₂
  exact ⟨hω, fun N _ c U hU ↦ hε ω (le_of_lt hω) h₁ h₂ N c U hU⟩

/-- **A small threshold is admissible at the contour tolerance it sets** (the order of [CA]
I:L808–811, where `ω_M(L) > 0` is fixed once and (0.10)–(0.12) must be defined on its small-field
sets): for all small chart radii `r` and then all small thresholds `ω`, the threshold `ω` is
admissible at the contour tolerance `ε = κ ω`, with the closed constant
`κ = (2 d L)² √n + 1` (`d` the number of directions, `n` the rank). So the tolerance is a
function of the threshold, and a fixed small `ω_M(L)` stays admissible: the tolerance is not
shrunk independently of it. [CA] fixes no tolerance (CMP 109 (0.10) has none); `κ ω` is the
carrier's choice, any `κ > (2 d L)² √n` works
(`eventually_doubleBlockSmallSet_subset_barycentricBlockAverageDomain`). -/
theorem eventually_isBarycentricThreshold_mul [NeZero L] :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ᶠ ω in 𝓝[>] (0 : ℝ), IsBarycentricThreshold ι n L r
      ((((2 * Fintype.card ι * L : ℕ) : ℝ) ^ 2 * √(Fintype.card n) + 1) * ω) ω := by
  filter_upwards [eventually_doubleBlockSmallSet_subset_barycentricBlockAverageDomain
    (ι := ι) (n := n) (L := L)] with r hr
  set C : ℝ := ((2 * Fintype.card ι * L : ℕ) : ℝ) ^ 2
  have hκ : 0 < C * √(Fintype.card n) + 1 := by positivity
  have hmap : Tendsto (fun ω : ℝ ↦ (C * √(Fintype.card n) + 1) * ω) (𝓝[>] 0) (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨by
      simpa using ((continuous_const_mul (C * √(Fintype.card n) + 1)).tendsto (0 : ℝ)).mono_left
        (nhdsWithin_le_nhds (s := Ioi (0 : ℝ))),
      by filter_upwards [self_mem_nhdsWithin] with ω hω using mul_pos hκ hω⟩
  have hlt : ∀ᶠ ω in 𝓝 (0 : ℝ),
      ((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) ^ 2 * (√(Fintype.card n) * ω) < 1 / 2 :=
    (by fun_prop : Continuous fun ω : ℝ ↦
      ((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) ^ 2 * (√(Fintype.card n) * ω)).continuousAt
      |>.eventually_lt continuousAt_const (by simp)
  filter_upwards [hmap.eventually hr, self_mem_nhdsWithin, nhdsWithin_le_nhds hlt]
    with ω hε hω h₂
  refine ⟨hω, fun N _ c U hU ↦ hε ω (le_of_lt hω) ?_ h₂ N c U hU⟩
  rw [add_mul, one_mul, ← mul_assoc]
  exact lt_add_of_pos_right _ hω

/-- **At a threshold the extended block average does not depend on the tolerances** ([CA]
I:L808–842 fix one map at `ω_M(L)`): there is a set `G` of pairs `(r, ε)` containing, for all
small `r`, all small `ε` (`Filter.mem_curry_iff`), such that for any two pairs of `G` at which
the threshold `ω` is admissible, the extended block averages at `ω` are equal on every torus.
On `S_c` both are the symmetrised average (0.12) of a field in its domain at both pairs
(`exists_torusSpecialUnitaryBarycentricBlockAverageMap_eq`); off `S_c` no tolerance is read. -/
theorem exists_torusSpecialUnitaryExtendedBlockAverageMap_eq :
    ∃ G ∈ (𝓝[>] (0 : ℝ)).curry (𝓝[>] (0 : ℝ)), ∀ p ∈ G, ∀ p' ∈ G, ∀ ω : ℝ,
      IsBarycentricThreshold ι n L p.1 p.2 ω → IsBarycentricThreshold ι n L p'.1 p'.2 ω →
        ∀ (N : ℕ) [NeZero N], torusSpecialUnitaryExtendedBlockAverageMap p.1 p.2 ω L N =
          torusSpecialUnitaryExtendedBlockAverageMap (ι := ι) (n := n) p'.1 p'.2 ω L N := by
  obtain ⟨G, hG, hGeq⟩ := exists_torusSpecialUnitaryBarycentricBlockAverageMap_eq (ι := ι)
    (n := n) (L := L)
  refine ⟨G, hG, fun p hp p' hp' ω hω hω' N _ ↦ funext fun U ↦ funext fun c ↦ ?_⟩
  by_cases hU : U ∈ doubleBlockSmallSet n L N ω c
  · rw [torusSpecialUnitaryExtendedBlockAverageMap_of_mem hU,
      torusSpecialUnitaryExtendedBlockAverageMap_of_mem hU]
    exact hGeq p hp p' hp' N U c (hω.2 N c U hU) (hω'.2 N c U hU)
  · simp only [torusSpecialUnitaryExtendedBlockAverageMap, hU, ↓reduceIte]

/-- **[CA]'s averaging map at a threshold, without tolerances** ([CA] I:L808–842: `ω_M(L)` is
fixed once, and `𝓜` is one map on the fields of `𝒱_k`). There are a map `𝓜 ω` of the threshold
`ω` alone and a set `G` of pairs `(r, ε)` containing, for all small `r`, all small `ε`, such that
every small threshold is admissible at some pair of `G`, and at EVERY pair of `G` at which `ω` is
admissible the carrier's extended block average at `ω` is `𝓜 ω` on every torus. The tolerances
of the inner mean (0.10) are proof data: [CA] fixes none
(`exists_torusSpecialUnitaryExtendedBlockAverageMap_eq`). -/
theorem exists_eq_torusSpecialUnitaryExtendedBlockAverageMap [NeZero L] :
    ∃ 𝓜 : ℝ → ∀ N : ℕ, (LatticeLink (ι → ZMod (L * N)) ι → Matrix.specialUnitaryGroup n ℂ) →
        LatticeLink (ι → ZMod N) ι → Matrix.specialUnitaryGroup n ℂ,
      ∃ G ∈ (𝓝[>] (0 : ℝ)).curry (𝓝[>] (0 : ℝ)),
        (∀ᶠ ω in 𝓝[>] (0 : ℝ), ∃ p ∈ G, IsBarycentricThreshold ι n L p.1 p.2 ω) ∧
        ∀ p ∈ G, ∀ ω : ℝ, IsBarycentricThreshold ι n L p.1 p.2 ω → ∀ (N : ℕ) [NeZero N],
          torusSpecialUnitaryExtendedBlockAverageMap p.1 p.2 ω L N = 𝓜 ω N := by
  classical
  obtain ⟨G, hG, hGeq⟩ := exists_torusSpecialUnitaryExtendedBlockAverageMap_eq (ι := ι)
    (n := n) (L := L)
  refine ⟨fun ω N ↦ if h : ∃ p ∈ G, IsBarycentricThreshold ι n L p.1 p.2 ω then
      torusSpecialUnitaryExtendedBlockAverageMap h.choose.1 h.choose.2 ω L N
    else torusSpecialUnitaryExtendedBlockAverageMap 1 1 ω L N, G, hG, ?_,
    fun p hp ω hω N _ ↦ ?_⟩
  · obtain ⟨r, hrG, hr⟩ := ((Filter.mem_curry_iff.1 hG).and
      (eventually_isBarycentricThreshold (ι := ι) (n := n) (L := L))).exists
    obtain ⟨ε, hεG, hε⟩ := (hrG.and hr).exists
    exact hε.mono fun ω hω ↦ ⟨(r, ε), hεG, hω⟩
  · have h : ∃ p ∈ G, IsBarycentricThreshold ι n L p.1 p.2 ω := ⟨p, hp, hω⟩
    simp only [h, ↓reduceDIte]
    exact hGeq p hp _ h.choose_spec.1 ω hω h.choose_spec.2 N

/-- **[CA]'s order of choice through a tolerance-free map** ([CA] I:L808–842: `ω_M(L)` is fixed
once and `𝓜` is one map of it). For a map `𝓜` of the threshold that is the extended block
average at every pair of a set `G` of tolerances (all small `r`, then all small `ε`) at which the
threshold is admissible (witness: `exists_eq_torusSpecialUnitaryExtendedBlockAverageMap`), a
property `P r ε` of all small `r`, then all small `ε`, holds for all small `r`, then all small
thresholds `ω`, at the contour tolerance `κ_L ω = ((2 d L)² √n + 1) ω` the threshold sets
(`eventually_isBarycentricThreshold_mul`), where the extended block average at `ω` is `𝓜 ω` on
every torus. -/
theorem eventually_and_extendedBlockAverageMap_eq_of_mem_curry [NeZero L]
    {𝓜 : ℝ → ∀ N : ℕ, (LatticeLink (ι → ZMod (L * N)) ι → Matrix.specialUnitaryGroup n ℂ) →
      LatticeLink (ι → ZMod N) ι → Matrix.specialUnitaryGroup n ℂ}
    {G : Set (ℝ × ℝ)} (hG : G ∈ (𝓝[>] (0 : ℝ)).curry (𝓝[>] (0 : ℝ)))
    (hGeq : ∀ p ∈ G, ∀ ω : ℝ, IsBarycentricThreshold ι n L p.1 p.2 ω → ∀ (N : ℕ) [NeZero N],
      torusSpecialUnitaryExtendedBlockAverageMap p.1 p.2 ω L N = 𝓜 ω N)
    {P : ℝ → ℝ → Prop} (hP : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ᶠ ε in 𝓝[>] (0 : ℝ), P r ε) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ᶠ ω in 𝓝[>] (0 : ℝ),
      P r ((((2 * Fintype.card ι * L : ℕ) : ℝ) ^ 2 * √(Fintype.card n) + 1) * ω) ∧
      ∀ (N : ℕ) [NeZero N], torusSpecialUnitaryExtendedBlockAverageMap r
        ((((2 * Fintype.card ι * L : ℕ) : ℝ) ^ 2 * √(Fintype.card n) + 1) * ω) ω L N = 𝓜 ω N := by
  have hκ : 0 < ((2 * Fintype.card ι * L : ℕ) : ℝ) ^ 2 * √(Fintype.card n) + 1 := by positivity
  have hmap : Tendsto
      (fun ω : ℝ ↦ (((2 * Fintype.card ι * L : ℕ) : ℝ) ^ 2 * √(Fintype.card n) + 1) * ω)
      (𝓝[>] 0) (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨by
      simpa using ((continuous_const_mul
        (((2 * Fintype.card ι * L : ℕ) : ℝ) ^ 2 * √(Fintype.card n) + 1)).tendsto
          (0 : ℝ)).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ))),
      by filter_upwards [self_mem_nhdsWithin] with ω hω using mul_pos hκ hω⟩
  filter_upwards [Filter.mem_curry_iff.1 hG, hP,
    eventually_isBarycentricThreshold_mul (ι := ι) (n := n) (L := L)] with r hrG hrP hrth
  filter_upwards [hmap.eventually (hrG.and hrP), hrth] with ω hω hωth
  exact ⟨hω.2, fun N _ ↦ hGeq _ hω.1 ω hωth N⟩

omit [LinearOrder ι] [DecidableEq n] in
/-- **The competitor bound at the contour tolerance of the threshold**: a competitor tolerance
`0 ≤ κ < ω` satisfies `(d L)² 2 κ < κ_L ω = ((2 d L)² √n + 1) ω`. -/
theorem competitorBound_lt_mul_threshold [Nonempty n] {κ ω : ℝ} (hκ : 0 ≤ κ) (hκω : κ < ω) :
    ((Fintype.card ι * L : ℕ) : ℝ) ^ 2 * (2 * κ) <
      (((2 * Fintype.card ι * L : ℕ) : ℝ) ^ 2 * √(Fintype.card n) + 1) * ω := by
  have hn : 1 ≤ √(Fintype.card n : ℝ) :=
    Real.one_le_sqrt.2 (Nat.one_le_cast.2 Fintype.card_pos)
  have hω : 0 < ω := hκ.trans_lt hκω
  have ha : ((2 * Fintype.card ι * L : ℕ) : ℝ) = 2 * ((Fintype.card ι * L : ℕ) : ℝ) := by
    push_cast
    ring
  rw [ha]
  have h0 : 0 ≤ ((Fintype.card ι * L : ℕ) : ℝ) ^ 2 * ω := mul_nonneg (sq_nonneg _) hω.le
  have h1 : ((Fintype.card ι * L : ℕ) : ℝ) ^ 2 * (2 * κ) ≤
      ((Fintype.card ι * L : ℕ) : ℝ) ^ 2 * (2 * ω) := by gcongr
  nlinarith [mul_nonneg h0 (sub_nonneg.2 hn)]

end Domain

/-! ### `SU(2)`: the logarithms are the intrinsic ones, and no traceless projection occurs -/

section FinTwo

/-- **For `SU(2)` the domain of (0.4) is where all its logarithms are defined** ([CA] I:L834–838):
the loops of the double-contour average of an `SU(2)` field have spectrum in the slit plane iff
none of them is `-1`, that is iff the intrinsic logarithm of each is defined
(`Matrix.specialUnitaryGroup.bijOn_expUnitary_fin_two`). -/
theorem toUnitaryField_mem_blockAverageDomain_iff_fin_two
    {U : LatticeLink (ι → ZMod (L * N)) ι → Matrix.specialUnitaryGroup (Fin 2) ℂ}
    {y : ι → ZMod (L * N)} {μ : ι} :
    toUnitaryField U ∈ blockAverageDomain (A := Matrix (Fin 2) (Fin 2) ℂ) (Pi.single · 1) L y μ ↔
      ∀ q ∈ blockOffsets L, ∀ Γ ∈ contourFamily q, ∀ Γ' ∈ contourFamily q,
        ((pathHolonomy (Pi.single · 1) U y (blockLoopWord L μ Γ Γ') :
          Matrix.specialUnitaryGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) ≠ -1 := by
  simp only [blockAverageDomain, Set.mem_ofPred_eq, pathHolonomy_toUnitaryField,
    Matrix.specialUnitaryGroup.coe_toUnitary,
    Matrix.specialUnitaryGroup.spectrum_subset_slitPlane_iff_fin_two]

/-- **The double-contour average (0.4) of an `SU(2)` field is [CA]'s branch (b)** where its loops
have spectrum in the slit plane ([CA] I:L834–838): the principal argument of every loop lies in
the intrinsic-logarithm domain, so it is the intrinsic logarithm
(`Matrix.specialUnitaryGroup.invOn_argSelfAdjoint_fin_two`), the generator is traceless, and the
special unitary map is the double-contour average in `U(2)`, with no traceless projection. -/
theorem toUnitary_torusSpecialUnitaryBlockAverageMap_fin_two
    {U : LatticeLink (ι → ZMod (L * N)) ι → Matrix.specialUnitaryGroup (Fin 2) ℂ}
    {c : LatticeLink (ι → ZMod N) ι}
    (h : toUnitaryField U ∈ blockAverageDomain (A := Matrix (Fin 2) (Fin 2) ℂ) (Pi.single · 1) L
      (torusBlockCenter L N c.site) c.dir) :
    (∀ q ∈ blockOffsets L, ∀ Γ ∈ contourFamily q, ∀ Γ' ∈ contourFamily q,
      Unitary.argSelfAdjoint (pathHolonomy (Pi.single · 1) (toUnitaryField U)
        (torusBlockCenter L N c.site) (blockLoopWord L c.dir Γ Γ')) ∈
          Matrix.intrinsicLogDomain (Fin 2)) ∧
      Matrix.specialUnitaryGroup.toUnitary (torusSpecialUnitaryBlockAverageMap L N U c) =
        torusBlockAverageMap (A := Matrix (Fin 2) (Fin 2) ℂ) L N (toUnitaryField U) c := by
  have hlog : ∀ q ∈ blockOffsets L, ∀ Γ ∈ contourFamily q, ∀ Γ' ∈ contourFamily q,
      Unitary.argSelfAdjoint (pathHolonomy (Pi.single · 1) (toUnitaryField U)
        (torusBlockCenter L N c.site) (blockLoopWord L c.dir Γ Γ')) ∈
          Matrix.intrinsicLogDomain (Fin 2) := by
    intro q hq Γ hΓ Γ' hΓ'
    have h₁ := toUnitaryField_mem_blockAverageDomain_iff_fin_two.1 h q hq Γ hΓ Γ' hΓ'
    rw [pathHolonomy_toUnitaryField]
    exact Matrix.specialUnitaryGroup.argSelfAdjoint_mem_intrinsicLogDomain_fin_two
      (pathHolonomy _ U _ _).2 h₁
  refine ⟨hlog, toUnitary_torusSpecialUnitaryBlockAverageMap_of_trace_eq_zero U c ?_⟩
  rw [coe_torusSpecialUnitaryBlockGenerator, blockAverageGenerator]
  simp only [Matrix.trace_sum, Matrix.trace_smul, neg_I_smul_cfc_log_coe_unitary]
  exact Finset.sum_eq_zero fun q hq ↦ smul_eq_zero_of_right _ (Finset.sum_eq_zero fun Γ hΓ ↦
    smul_eq_zero_of_right _ (Finset.sum_eq_zero fun Γ' hΓ' ↦ smul_eq_zero_of_right _
      (hlog q hq Γ hΓ Γ' hΓ').1))

/-- **The symmetrised average (0.12) of an `SU(2)` field is [CA]'s branch (a)** where its loops
have spectrum in the slit plane, for all small `r` and `ε` ([CA] I:L831–833): the loops are
special unitary (0.9), the principal argument of every loop lies in the intrinsic-logarithm
domain, the generator is traceless, and the special unitary map is the average (0.12) in `U(2)`,
with no traceless projection. -/
theorem eventually_toUnitary_torusSpecialUnitaryBarycentricBlockAverageMap_fin_two :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      ∀ (U : LatticeLink (ι → ZMod (L * N)) ι → Matrix.specialUnitaryGroup (Fin 2) ℂ)
        (c : LatticeLink (ι → ZMod N) ι), (∀ q ∈ blockOffsets L,
          spectrum ℂ ((barycentricBlockLoop r ε (Pi.single · 1) L (toUnitaryField U)
            (torusBlockCenter L N c.site) c.dir q : unitary (Matrix (Fin 2) (Fin 2) ℂ)) :
              Matrix (Fin 2) (Fin 2) ℂ) ⊆ Complex.slitPlane) →
        (∀ q ∈ blockOffsets L, Unitary.argSelfAdjoint (barycentricBlockLoop r ε (Pi.single · 1) L
          (toUnitaryField U) (torusBlockCenter L N c.site) c.dir q) ∈
            Matrix.intrinsicLogDomain (Fin 2)) ∧
          Matrix.specialUnitaryGroup.toUnitary
              (torusSpecialUnitaryBarycentricBlockAverageMap r ε L N U c) =
            torusBarycentricBlockAverageMap (A := Matrix (Fin 2) (Fin 2) ℂ) r ε L N
              (toUnitaryField U) c := by
  filter_upwards [eventually_barycentricBlockLoop_mem_range_toUnitary (ι := ι) (n := Fin 2)
    (L := L) (N := N)] with r hr
  filter_upwards [hr] with ε hε U c hs
  have hlog : ∀ q ∈ blockOffsets L, Unitary.argSelfAdjoint (barycentricBlockLoop r ε
      (Pi.single · 1) L (toUnitaryField U) (torusBlockCenter L N c.site) c.dir q) ∈
        Matrix.intrinsicLogDomain (Fin 2) := by
    intro q hq
    obtain ⟨g, hg⟩ := hε U (torusBlockCenter L N c.site) c.dir q hq
    have h₁ := hs q hq
    rw [← hg] at h₁ ⊢
    exact Matrix.specialUnitaryGroup.argSelfAdjoint_mem_intrinsicLogDomain_fin_two g.2
      ((Matrix.specialUnitaryGroup.spectrum_subset_slitPlane_iff_fin_two g).1 h₁)
  refine ⟨hlog, toUnitary_torusSpecialUnitaryBarycentricBlockAverageMap_of_trace_eq_zero r ε U c
    ?_⟩
  rw [coe_torusSpecialUnitaryBarycentricBlockGenerator, barycentricBlockAverageGenerator]
  simp only [Matrix.trace_sum, Matrix.trace_smul, neg_I_smul_cfc_log_coe_unitary]
  exact Finset.sum_eq_zero fun q hq ↦ smul_eq_zero_of_right _ (hlog q hq).1

/-- **On `S_c` the extended map of an `SU(2)` field is [CA]'s branch (a)** ([CA] I:L808–812,
L831–833): for all small `r` and `ε`, at every threshold `ω ≥ 0` with `(2 d L)² √2 ω < ε` and
`(2 (d + 1) L)² √2 ω < 1 / 2`, on every field of `S_c` every logarithm of the symmetrised average
is the intrinsic one and the map is the average (0.12) in `U(2)`, with no traceless projection
and no fallback (`eventually_doubleBlockSmallSet_subset_barycentricBlockAverageDomain`). -/
theorem eventually_toUnitary_torusSpecialUnitaryExtendedBlockAverageMap_of_mem_fin_two [NeZero L]
    (N : ℕ) [NeZero N] :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ ω : ℝ, 0 ≤ ω →
      ((2 * Fintype.card ι * L : ℕ) : ℝ) ^ 2 * (√2 * ω) < ε →
      ((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) ^ 2 * (√2 * ω) < 1 / 2 →
      ∀ (c : LatticeLink (ι → ZMod N) ι)
        (U : LatticeLink (ι → ZMod (L * N)) ι → Matrix.specialUnitaryGroup (Fin 2) ℂ),
        U ∈ doubleBlockSmallSet (Fin 2) L N ω c →
          (∀ q ∈ blockOffsets L, Unitary.argSelfAdjoint (barycentricBlockLoop r ε (Pi.single · 1) L
            (toUnitaryField U) (torusBlockCenter L N c.site) c.dir q) ∈
              Matrix.intrinsicLogDomain (Fin 2)) ∧
            Matrix.specialUnitaryGroup.toUnitary
                (torusSpecialUnitaryExtendedBlockAverageMap r ε ω L N U c) =
              torusBarycentricBlockAverageMap (A := Matrix (Fin 2) (Fin 2) ℂ) r ε L N
                (toUnitaryField U) c := by
  filter_upwards [eventually_doubleBlockSmallSet_subset_barycentricBlockAverageDomain (ι := ι)
    (n := Fin 2) (L := L),
    eventually_toUnitary_torusSpecialUnitaryBarycentricBlockAverageMap_fin_two (ι := ι) (L := L)
      (N := N)] with r h₁ h₂
  filter_upwards [h₁, h₂] with ε h₁ h₂ ω hω hε h12 c U hU
  have hD := h₁ ω hω (by simpa using hε) (by simpa using h12) N c U hU
  rw [torusSpecialUnitaryExtendedBlockAverageMap_of_mem hU]
  exact h₂ U c fun q hq ↦ (hD q hq).2.2

end FinTwo

/-! ### Averages along the tower by a general one-step map -/

namespace LargeField

omit [LinearOrder ι] in
/-- **The averages of a finest field by measurable one-step maps are measurable** on every
level. -/
theorem measurable_finestAverage_of_measurable [DecidableEq ι] {K : ℕ}
    {A : (j : ℕ) → LevelField ι n L N (j + 1) → LevelField ι n L N j}
    (hA : ∀ j, Measurable (A j)) (i : ℕ) :
    Measurable fun (U : LevelField ι n L N K) b ↦ finestAverage L N i U b A := by
  have hcast : ∀ (a b : ℕ) (e : a = b), Measurable (cast (congrArg (LevelField ι n L N) e)) := by
    rintro a b rfl
    exact measurable_id
  unfold finestAverage
  by_cases h : i ≤ K
  · simp only [h, ↓reduceDIte]
    exact (measurable_levelAverage_of_measurable hA i (K - i)).comp
      (hcast _ _ (Nat.add_sub_cancel' h).symm)
  · simp only [h, ↓reduceDIte]
    exact measurable_const

/-- **The mixed data of a finest field by measurable one-step maps are measurable.** -/
theorem measurable_mixedData_of_measurable [DecidableEq ι] [NeZero L] [NeZero N] {K : ℕ}
    {A : (j : ℕ) → LevelField ι n L N (j + 1) → LevelField ι n L N j}
    (hA : ∀ j, Measurable (A j)) (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))) :
    Measurable fun (U : LevelField ι n L N K) (i : Fin (K + 1))
      (b : ↥(retainedBonds L N K Ω i)) ↦ mixedData Ω U i b A :=
  Measurable.of_eval fun i ↦ Measurable.of_eval fun b ↦
    (measurable_pi_apply b.1).comp (measurable_finestAverage_of_measurable hA (i : ℕ))

/-- **The mixed data by the extended block average are measurable**, for all small `r`, `ε` and
every `ω` (chosen after them). -/
theorem eventually_measurable_mixedData_extended [NeZero L] [NeZero N] {K : ℕ}
    (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ ω : ℝ,
      Measurable fun (U : LevelField ι n L N K) (i : Fin (K + 1))
        (b : ↥(retainedBonds L N K Ω i)) ↦ mixedData Ω U i b
          fun j ↦ torusSpecialUnitaryExtendedBlockAverageMap r ε ω L (towerSize L N j) := by
  filter_upwards [eventually_measurable_torusSpecialUnitaryExtendedBlockAverageMap_uniform
    (ι := ι) (n := n) (L := L)] with r hr
  filter_upwards [hr] with ε h ω
  exact measurable_mixedData_of_measurable (fun j ↦ h ω (towerSize L N j)) Ω

/-- **The iterated extended block averages are gauge covariant**, for all small `r`, `ε` and
every `ω` (chosen after them). -/
theorem eventually_levelAverage_gaugeTransform_extended [NeZero L] [NeZero N] (m : ℕ) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      ∀ (ω : ℝ) (k : ℕ) (u : (ι → ZMod (towerSize L N (m + k))) → Matrix.specialUnitaryGroup n ℂ)
        (U : LevelField ι n L N (m + k)),
        (fun c ↦ levelAverage L N m k
            (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u U) c
              fun j ↦ torusSpecialUnitaryExtendedBlockAverageMap r ε ω L (towerSize L N j)) =
          gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1))
            (u ∘ levelCenter L N m k) (fun c ↦ levelAverage L N m k U c
              fun j ↦ torusSpecialUnitaryExtendedBlockAverageMap r ε ω L (towerSize L N j)) := by
  filter_upwards [eventually_torusSpecialUnitaryExtendedBlockAverageMap_gaugeTransform_uniform
    (ι := ι) (n := n) (L := L)] with r hr
  filter_upwards [hr] with ε h ω
  exact levelAverage_gaugeTransform_of_covariant (fun j u U ↦ h ω (towerSize L N j) u U) m

end LargeField

end LatticeGauge
