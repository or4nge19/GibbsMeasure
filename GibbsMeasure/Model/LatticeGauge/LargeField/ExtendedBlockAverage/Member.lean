/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.BlockAverageClassLieMeanAnalytic
public import GibbsMeasure.Model.LatticeGauge.LargeField.BlockAverageClassCover
public import GibbsMeasure.Model.LatticeGauge.LargeField.TowerRealMinimiserOf
public import GibbsMeasure.Model.LatticeGauge.BalabanRepresentationOfAt

/-!
# The extended block average is a member of `IsBlockAverage`

The extended block average `𝓜 = torusSpecialUnitaryExtendedBlockAverageMap r ε ω L` of
`theorem_0_complete_account_raw_I.tex` (5d883a6) L808–842 (branch (a): Bałaban's symmetrised
average CMP 109 (0.11)–(0.12) on the small-field set `S_c(ω)` of a coarse bond; branch (b): the
double-contour average (0.4); the straight transport otherwise) is a member of the class
`LatticeGauge.IsBlockAverage L 3`: for every rank, every dimension and every `L ≥ 1` (fixed
first), then for all small tolerances `r`, then all small `ε` of the inner mean, and every
threshold `ω > 0`. T. Bałaban, CMP 109 (1987), p. 254, after
(0.12): "This average has properties similar to the properties of the average introduced in
(0.4), especially all results of the paper [12] are valid for it. The proofs are in most cases
unchanged" - asserted there, with no list of the properties and no proof; [12] is CMP 98. The
class is the carrier's reading of that list; its members have CMP 98 Propositions 1–2 with the
printed leading constant `L²` (`IsBlockAverage.exists_norm_plaquetteHolonomy_sub_one_le`,
`IsBlockAverage.exists_norm_plaquetteHolonomy_finestAverage_sub_one_le`).

* `torusSpecialUnitaryExtendedBlockAverageMap_pattern`: the field `pattern` at `M₀ = 3`, every
  `r`, `ε`, `ω`.
* `eventually_coe_torusSpecialUnitaryExtendedBlockAverageMap_specialUnitaryField`: near the flat
  field `𝓜 (exp (i Z)) = exp (i barycentricCoarseLogC r Z)`, on every torus.
* `eventually_isBlockAverage_torusSpecialUnitaryExtendedBlockAverageMap`: **membership**.
* `torusSpecialUnitaryExtendedBlockAverageMap_comp_torusReduce`,
  `finestAverage_torusSpecialUnitaryExtendedBlockAverageMap_comp_torusReduce`: `𝓜` and its
  averages along the tower commute with the reduction of the tori onto tori of side at least `3`,
  at EVERY `r`, `ε`, `ω` (from `pattern` alone).
* `eventually_exists_norm_plaquetteHolonomy_finestAverage_extended_sub_one_le`: CMP 98 (53) at
  `𝓜`, every level of side at least `3`, uniformly in the depth (the class theorem at the member).
* `eventuallyChosenAt_isBlockAverage_extended`: membership far enough along the order of choice,
  at the tolerances `rBary`, `εBary` and the threshold `thresholdOfTolerance … εBary`.

For `SU(2)` the map is the Lie-mean map at faithful pairs
(`eventually_torusSpecialUnitaryExtendedBlockAverageMap_eq_lieMean_fin_two`), a member by
`isBlockAverage_lieMeanExtendedBlockAverageMap`; here the map with its tolerances is a member in
every rank, with no faithfulness or threshold hypothesis.

**The guard.** `M₀ = 3`: on a coarse torus of side at most `2` the double block of a bond wraps
around the torus and `S_c(ω)` reads plaquettes that do not lift to a cover. On the tower over
`N = 2` (YM4's torus `(ℤ/2L^p)⁴`) the step onto the level `0` is outside every statement here.

**Not proved here.** (1) Constants uniform in `ω`: the constants of the class theorems at this
member depend on `d`, `n`, `L` AND on the member, that is on `r`, `ε`, `ω` (they come from the
germ of `analytic` on one torus, where every bond is in branch (a)). Constants uniform in `ω` are
OWED (lgt `docs/ym/Divergences.md`, the row of CMP 109 p. 254, "all results of the paper [12]
are valid for it"); no consumer needs them so far: every later letter of the order of choice is
chosen after `εBary`. (2) The LINK half of the near-identity along the levels (the links of the
levels inside a small block, the form of `norm_levelFieldN_sub_one_le_of_near` for the
double-contour average of unitary fields) is not stated in this file: it is a theorem for every
member of the class (`IsBlockAverage.exists_norm_finestAverage_sub_one_le_of_near`,
`LargeField/BlockAverageClassLink.lean`), stated at this map through the membership theorem below
as `eventually_exists_norm_finestAverage_extended_sub_one_le_of_near`
(`LargeField/ExtendedBlockAverage/MemberLink.lean`), with constants depending on `r`, `ε`, `ω` in
the same way.
-/

@[expose] public section

open Filter Topology NormedSpace
open scoped Matrix.Norms.L2Operator

namespace LatticeGauge

open LargeField

variable {ι n : Type*} [Fintype ι] [LinearOrder ι] [Fintype n] [DecidableEq n] {L : ℕ}
  [NeZero L]

/-- **The field `pattern` of `IsBlockAverage` for the extended block average** at `M₀ = 3`, at
every tolerance `r`, `ε`, every threshold `ω` and every rank: on tori of at least three blocks per
direction, two fields with the same pull-back to `ℤ^ι` from the block centres have the same
extended average on links of the same direction. The branch set `S_c(ω)`
(`mem_doubleBlockSmallSet_iff_of_pullback`), the generator of (0.12) (its averaged contour
variables read the transports from the two block centres), the domain and the generator of (0.4)
and the straight transport read the field through its transports from points `centre + v`
(`pathHolonomy_eq_of_pullback`). That it fails at `M = 2`, where the double block wraps, is not
proved. -/
theorem torusSpecialUnitaryExtendedBlockAverageMap_pattern (r ε ω : ℝ) (M M' : ℕ) [NeZero M]
    [NeZero M'] (hM : 3 ≤ M) (hM' : 3 ≤ M')
    (U : LatticeLink (ι → ZMod (L * M)) ι → Matrix.specialUnitaryGroup n ℂ)
    (U' : LatticeLink (ι → ZMod (L * M')) ι → Matrix.specialUnitaryGroup n ℂ)
    (c : LatticeLink (ι → ZMod M) ι) (c' : LatticeLink (ι → ZMod M') ι) (hdir : c.dir = c'.dir)
    (h : ∀ l : LatticeLink (ι → ℤ) ι,
      U ⟨torusBlockCenter L M c.site + ZMod.torusCast (L * M) l.site, l.dir⟩ =
        U' ⟨torusBlockCenter L M' c'.site + ZMod.torusCast (L * M') l.site, l.dir⟩) :
    torusSpecialUnitaryExtendedBlockAverageMap r ε ω L M U c =
      torusSpecialUnitaryExtendedBlockAverageMap r ε ω L M' U' c' := by
  obtain ⟨z, μ⟩ := c
  obtain ⟨z', μ'⟩ := c'
  simp only at hdir h
  subst hdir
  have hS := mem_doubleBlockSmallSet_iff_of_pullback (ω := ω) hM hM' μ h
  have h0 (w : List (ι × Bool)) : pathHolonomy (Pi.single · 1) U (torusBlockCenter L M z) w =
      pathHolonomy (Pi.single · 1) U' (torusBlockCenter L M' z') w := by
    simpa using pathHolonomy_eq_of_pullback h 0 w
  have hu : ∀ (v : ι → ℤ) (w : List (ι × Bool)),
      pathHolonomy (Pi.single · 1) (toUnitaryField U)
          (torusBlockCenter L M z + ZMod.torusCast (L * M) v) w =
        pathHolonomy (Pi.single · 1) (toUnitaryField U')
          (torusBlockCenter L M' z' + ZMod.torusCast (L * M') v) w := fun v w ↦ by
    rw [pathHolonomy_toUnitaryField, pathHolonomy_toUnitaryField, pathHolonomy_eq_of_pullback h]
  have hu0 (w : List (ι × Bool)) : pathHolonomy (Pi.single · 1) (toUnitaryField U)
      (torusBlockCenter L M z) w = pathHolonomy (Pi.single · 1) (toUnitaryField U')
        (torusBlockCenter L M' z') w := by
    simpa using hu 0 w
  have hsum (M'' : ℕ) (y : ι → ZMod (L * M'')) (m : ι → ℤ) :
      y + ∑ ν, m ν • (Pi.single ν 1 : ι → ZMod (L * M'')) = y + ZMod.torusCast (L * M'') m := by
    rw [sum_zsmul_single_one]
    rfl
  have hcastL (M'' : ℕ) (y : ι → ZMod (L * M'')) :
      y + L • (Pi.single μ 1 : ι → ZMod (L * M'')) =
        y + ZMod.torusCast (L * M'') (L • Pi.single μ 1) := by
    rw [map_nsmul, ZMod.torusCast_single]
  have hga : torusSpecialUnitaryBarycentricBlockGenerator r ε L M U ⟨z, μ⟩ =
      torusSpecialUnitaryBarycentricBlockGenerator r ε L M' U' ⟨z', μ⟩ := by
    refine Subtype.ext ?_
    rw [coe_torusSpecialUnitaryBarycentricBlockGenerator,
      coe_torusSpecialUnitaryBarycentricBlockGenerator]
    unfold barycentricBlockAverageGenerator barycentricBlockLoop contourBarycenter
    simp only [hsum, hcastL, hu0, hu]
  have hD : toUnitaryField U ∈ blockAverageDomain (A := Matrix n n ℂ) (Pi.single · 1) L
      (torusBlockCenter L M z) μ ↔ toUnitaryField U' ∈ blockAverageDomain (A := Matrix n n ℂ)
        (Pi.single · 1) L (torusBlockCenter L M' z') μ := by
    unfold blockAverageDomain
    simp only [Set.mem_ofPred_eq, hu0]
  have hgb : torusSpecialUnitaryBlockGenerator L M U ⟨z, μ⟩ =
      torusSpecialUnitaryBlockGenerator L M' U' ⟨z', μ⟩ := by
    refine Subtype.ext ?_
    rw [coe_torusSpecialUnitaryBlockGenerator, coe_torusSpecialUnitaryBlockGenerator]
    unfold blockAverageGenerator
    simp only [hu0]
  unfold torusSpecialUnitaryExtendedBlockAverageMap
  by_cases h₁ : U ∈ doubleBlockSmallSet n L M ω ⟨z, μ⟩
  · simp only [h₁, hS.1 h₁, ↓reduceIte, torusSpecialUnitaryBarycentricBlockAverageMap]
    exact congrArg₂ (· * ·) (congrArg Matrix.specialUnitaryGroup.expTracelessPart hga) (h0 _)
  · simp only [h₁, (not_congr hS).1 h₁, ↓reduceIte]
    by_cases h₂ : toUnitaryField U ∈ blockAverageDomain (A := Matrix n n ℂ) (Pi.single · 1) L
        (torusBlockCenter L M z) μ
    · simp only [h₂, hD.1 h₂, ↓reduceIte, torusSpecialUnitaryBlockAverageMap]
      exact congrArg₂ (· * ·) (congrArg Matrix.specialUnitaryGroup.expTracelessPart hgb) (h0 _)
    · simp only [h₂, (not_congr hD).1 h₂, ↓reduceIte]
      exact h0 _

/-- **Near the flat field the extended block average is `exp (i barycentricCoarseLogC r)`**: for
all small `r`, `ε`, every threshold `ω > 0` and every torus, for every traceless Hermitian field
`Z` near `0` and every coarse link `c`,
`𝓜 (exp (i Z)) c = exp (i barycentricCoarseLogC r Z c)`. Near the flat field `exp (i Z)` lies in
every `S_c(ω)` (`eventually_specialUnitaryField_mem_doubleBlockSmallSet`), where the map is the
symmetrised average (0.12), whose value at `exp (i Z)` is `exp (i b)`, `b` the constraint of
(0.12), Hermitian and traceless
(`eventually_torusSpecialUnitaryBarycentricBlockAverageMap_specialUnitaryField_uniform`,
`eventually_barycentricCoarseLogC_star_uniform`,
`eventually_barycentricCoarseLogC_mem_tracelessFields_uniform`). -/
theorem eventually_coe_torusSpecialUnitaryExtendedBlockAverageMap_specialUnitaryField :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ ω : ℝ, 0 < ω → ∀ (M : ℕ) [NeZero M],
      ∀ᶠ Z in 𝓝 (0 : LatticeLink (ι → ZMod (L * M)) ι → Matrix n n ℂ),
        ∀ (hZ : fieldStar Z = Z)
          (htr : Z ∈ tracelessFields n (LatticeLink (ι → ZMod (L * M)) ι))
          (c : LatticeLink (ι → ZMod M) ι),
          ((torusSpecialUnitaryExtendedBlockAverageMap r ε ω L M
            (specialUnitaryField Z hZ htr) c : Matrix.specialUnitaryGroup n ℂ) : Matrix n n ℂ) =
            exp (Complex.I • barycentricCoarseLogC L M r Z c) := by
  filter_upwards
    [eventually_torusSpecialUnitaryBarycentricBlockAverageMap_specialUnitaryField_uniform
      (n := n) (ι := ι) (L := L),
    eventually_barycentricCoarseLogC_mem_tracelessFields_uniform (n := n) (ι := ι) (L := L),
    eventually_barycentricCoarseLogC_star_uniform (A := Matrix n n ℂ) (ι := ι) (L := L)]
    with r hB htrG hstar
  filter_upwards [hB] with ε hB ω hω M _
  filter_upwards [hB M, htrG M, hstar M,
    eventually_specialUnitaryField_mem_doubleBlockSmallSet (n := n) (L := L) (N := M) hω]
    with Z hB htrG hstar hS hZ htr c
  have hb : fieldStar (barycentricCoarseLogC L M r Z) = barycentricCoarseLogC L M r Z := by
    have hZ' : (fun l ↦ star (Z l)) = Z := hZ
    rw [hZ'] at hstar
    exact hstar.symm
  rw [torusSpecialUnitaryExtendedBlockAverageMap_of_mem (hS hZ htr c),
    hB hZ htr _ hb (htrG htr) rfl, coe_specialUnitaryField]

/-- **The extended block average is a member of `IsBlockAverage`** at `M₀ = 3`: for every rank
`n`, every dimension and every `L ≥ 1` (fixed before `r`), then for all small tolerances `r`,
then all small `ε`, and every threshold `ω > 0`: `map_one`
(`eventually_torusSpecialUnitaryExtendedBlockAverageMap_one`),
`gaugeTransform` (`eventually_torusSpecialUnitaryExtendedBlockAverageMap_gaugeTransform_uniform`),
`congr` (`torusSpecialUnitaryExtendedBlockAverageMap_apply_congr`), `pattern`
(`torusSpecialUnitaryExtendedBlockAverageMap_pattern`, tori of at least three blocks), `analytic`
with `G = barycentricCoarseLogC r` (`eventually_barycentricCoarseLogC_uniform`: zero at `0`,
analytic, linear part `linearAverageC`; the special unitary clause:
`eventually_coe_torusSpecialUnitaryExtendedBlockAverageMap_specialUnitaryField`). No condition
relates `ω` to the tolerances: the fields `map_one` and `analytic` read the map near the flat
field, in branch (a). Steps onto tori of side `< 3` are outside `M₀ = 3`. -/
theorem eventually_isBlockAverage_torusSpecialUnitaryExtendedBlockAverageMap :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ ω : ℝ, 0 < ω →
      IsBlockAverage (ι := ι) (n := n) L 3
        (torusSpecialUnitaryExtendedBlockAverageMap r ε ω L) := by
  filter_upwards [eventually_torusSpecialUnitaryExtendedBlockAverageMap_one (ι := ι) (n := n) L,
    eventually_torusSpecialUnitaryExtendedBlockAverageMap_gaugeTransform_uniform (ι := ι)
      (n := n) (L := L),
    eventually_coe_torusSpecialUnitaryExtendedBlockAverageMap_specialUnitaryField (ι := ι)
      (n := n) (L := L),
    eventually_barycentricCoarseLogC_uniform (A := Matrix n n ℂ) (ι := ι) (L := L)]
    with r h1 hg ha hG
  filter_upwards [h1, hg, ha] with ε h1 hg ha ω hω
  refine
    { map_one := fun M _ ↦ h1 ω hω M
      gaugeTransform := fun M _ u U ↦ hg ω M u U
      congr := fun M _ U U' c h ↦ torusSpecialUnitaryExtendedBlockAverageMap_apply_congr
        fun l h₁ h₂ ↦ h l (mem_doubleBlockLinks.2 ⟨h₁, h₂⟩)
      pattern := fun M M' _ _ hM hM' U U' c c' hdir h ↦
        torusSpecialUnitaryExtendedBlockAverageMap_pattern r ε ω M M' hM hM' U U' c c' hdir h
      analytic := fun M _ _ ↦ ?_ }
  obtain ⟨h0, han, hlin⟩ := hG M
  have hr := ha ω hω M
  set p := tracelessFields n (LatticeLink (ι → ZMod (L * M)) ι)
  have hT' : Tendsto (fun Z : p ↦ (Z : LatticeLink (ι → ZMod (L * M)) ι → Matrix n n ℂ))
      (𝓝 0) (𝓝 0) := p.subtypeL.continuous.tendsto' 0 0 rfl
  refine ⟨fun Z ↦ barycentricCoarseLogC L M r Z, by simpa using h0,
    han.comp_of_eq (p.subtypeL.analyticAt 0) rfl, fun h ↦ ?_, ?_⟩
  · have e : (fun t : ℝ ↦ barycentricCoarseLogC L M r ((t • h : p) :
        LatticeLink (ι → ZMod (L * M)) ι → Matrix n n ℂ)) =
        fun t : ℝ ↦ barycentricCoarseLogC L M r
          (t • (h : LatticeLink (ι → ZMod (L * M)) ι → Matrix n n ℂ)) :=
      funext fun t ↦ by rw [Submodule.coe_smul_of_tower]
    rw [e]
    exact hlin _
  · filter_upwards [hT'.eventually hr] with Z hZ hZs c
    exact hZ hZs Z.2 c

/-- **The extended block average commutes with the reduction of the tori** onto tori of side at
least `3`, at every tolerance and threshold and every rank: for `N ∣ P`, `3 ≤ N`, the extended
average on a link `c` of `(ℤ/P)^ι` of the pull-back of a field of `(ℤ/LN)^ι` is the extended
average of the field on the image of `c` (`apply_comp_torusReduce_of_pattern` at
`torusSpecialUnitaryExtendedBlockAverageMap_pattern`; no smallness of the tolerances). -/
theorem torusSpecialUnitaryExtendedBlockAverageMap_comp_torusReduce (r ε ω : ℝ) {N P : ℕ}
    [NeZero N] [NeZero P] (hN : 3 ≤ N) (h : N ∣ P)
    (U : LatticeLink (ι → ZMod (L * N)) ι → Matrix.specialUnitaryGroup n ℂ)
    (c : LatticeLink (ι → ZMod P) ι) :
    torusSpecialUnitaryExtendedBlockAverageMap r ε ω L P
        (fun l ↦ U ⟨Abelian.torusReduce ι (mul_dvd_mul_left L h) l.site, l.dir⟩) c =
      torusSpecialUnitaryExtendedBlockAverageMap r ε ω L N U
        ⟨Abelian.torusReduce ι h c.site, c.dir⟩ :=
  apply_comp_torusReduce_of_pattern
    (fun M ↦ torusSpecialUnitaryExtendedBlockAverageMap (ι := ι) (n := n) r ε ω L M)
    (fun M M' _ _ hM hM' U U' c c' hdir h ↦
      torusSpecialUnitaryExtendedBlockAverageMap_pattern r ε ω M M' hM hM' U U' c c' hdir h)
    hN h U c

/-- **The averages of a finest field by the extended block average commute with the reduction of
the tori** on the levels of side at least `3`, at every tolerance and threshold: for `N ∣ P` and
a level `i₀` with `3 ≤ towerSize L N i₀`, on every level `i₀ ≤ i ≤ K` the average along the tower
over `P` of the pulled-back finest field is the pull-back of the average along the tower over `N`
(`LargeField.finestAverage_comp_torusReduce_of_pattern`). On a tower over `N = 2` with `L ≥ 2`
every level `i ≥ 1` is admissible; the level `0` (side `2`) is not covered. -/
theorem finestAverage_torusSpecialUnitaryExtendedBlockAverageMap_comp_torusReduce (r ε ω : ℝ)
    {N P K : ℕ} [NeZero N] [NeZero P] (h : N ∣ P) {i₀ : ℕ} (hi₀ : 3 ≤ towerSize L N i₀)
    (U : LevelField ι n L N K) {i : ℕ} (hi : i₀ ≤ i) (hiK : i ≤ K) :
    (fun b ↦ finestAverage L P i
        (fun l ↦ U ⟨Abelian.torusReduce ι (towerSize_dvd_towerSize h K) l.site, l.dir⟩) b
        fun j ↦ torusSpecialUnitaryExtendedBlockAverageMap r ε ω L (towerSize L P j)) =
      fun b ↦ finestAverage L N i U
        ⟨Abelian.torusReduce ι (towerSize_dvd_towerSize h i) b.site, b.dir⟩
        fun j ↦ torusSpecialUnitaryExtendedBlockAverageMap r ε ω L (towerSize L N j) :=
  finestAverage_comp_torusReduce_of_pattern
    (fun M ↦ torusSpecialUnitaryExtendedBlockAverageMap (ι := ι) (n := n) r ε ω L M)
    (fun M M' _ _ hM hM' U U' c c' hdir h ↦
      torusSpecialUnitaryExtendedBlockAverageMap_pattern r ε ω M M' hM hM' U U' c c' hdir h)
    h hi₀ U hi hiK

/-- **CMP 98 (53) at the extended block average, at every level, uniformly in the depth**
(T. Bałaban, CMP 98 (1985), 17, p. 26, with the locality remark after (54); asserted for the
average (0.12) in CMP 109 p. 254): for all small `r`, `ε` and every threshold `ω > 0` there are
`C₀ ≥ 0`, `ϖ₀ > 0`, chosen before the base torus, the depth and the field, such that for a
coarsest level `i₀ ≤ K` of side `≥ 3` and `α₀ ≥ 0` with `C₀ α₀ ≤ 1/3`, `2 α₀ ≤ ϖ₀`: if every
finest plaquette with corners over the corners of the plaquette `p₀` of level `i₀` is within
`α₀ / L^{2(K - i₀)}` of `1` ((52)), then every plaquette of level `i ∈ [i₀, K]` in that cone has
the `𝓜`-average within `a + 2 C₀ a²` of `1`, `a = α₀ / L^{2(i - i₀)}`. The instance of
`IsBlockAverage.exists_norm_plaquetteHolonomy_finestAverage_sub_one_le` at the member
`eventually_isBlockAverage_torusSpecialUnitaryExtendedBlockAverageMap`; `C₀`, `ϖ₀` depend on `d`,
`n`, `L` and on `r`, `ε`, `ω`. A witness of the premises: every small field `exp (i Z₀)`
(`IsBlockAverage.exists_norm_plaquetteHolonomy_finestAverage_specialUnitaryField_sub_one_le`). -/
theorem eventually_exists_norm_plaquetteHolonomy_finestAverage_extended_sub_one_le (hL : 2 ≤ L) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ ω : ℝ, 0 < ω →
      ∃ C₀ ϖ₀ : ℝ, 0 ≤ C₀ ∧ 0 < ϖ₀ ∧ ∀ (N : ℕ) [NeZero N] (K i₀ : ℕ), i₀ ≤ K →
      3 ≤ towerSize L N i₀ →
      ∀ (U : LevelField ι n L N K) (α₀ : ℝ), 0 ≤ α₀ → C₀ * α₀ ≤ 1 / 3 → 2 * α₀ ≤ ϖ₀ →
      ∀ p₀ : LatticePlaquette (ι → ZMod (towerSize L N i₀)) ι,
      (∀ q : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
        (∀ x ∈ q.corners (Pi.single · 1), towerIndex L N K i₀ x ∈ p₀.corners (Pi.single · 1)) →
          ‖((plaquetteHolonomy (Pi.single · 1) U q : Matrix.specialUnitaryGroup n ℂ) :
            Matrix n n ℂ) - 1‖ ≤ α₀ / (L : ℝ) ^ (2 * (K - i₀))) →
      ∀ i, i₀ ≤ i → i ≤ K → ∀ p : LatticePlaquette (ι → ZMod (towerSize L N i)) ι,
        (∀ x ∈ p.corners (Pi.single · 1), towerIndex L N i i₀ x ∈ p₀.corners (Pi.single · 1)) →
        ‖((plaquetteHolonomy (Pi.single · 1)
            (fun b ↦ finestAverage L N i U b fun j (V : LevelField ι n L N (j + 1)) ↦
              torusSpecialUnitaryExtendedBlockAverageMap r ε ω L (towerSize L N j) V) p :
          Matrix.specialUnitaryGroup n ℂ) : Matrix n n ℂ) - 1‖ ≤
          α₀ / (L : ℝ) ^ (2 * (i - i₀)) + 2 * C₀ * (α₀ / (L : ℝ) ^ (2 * (i - i₀))) ^ 2 := by
  filter_upwards [eventually_isBlockAverage_torusSpecialUnitaryExtendedBlockAverageMap (ι := ι)
    (n := n) (L := L)] with r hr
  filter_upwards [hr] with ε hε ω hω
  obtain ⟨C₀, ϖ₀, hC₀, hϖ₀, h⟩ :=
    (hε ω hω).exists_norm_plaquetteHolonomy_finestAverage_sub_one_le hL
  exact ⟨C₀, ϖ₀, hC₀, hϖ₀, fun N _ K i₀ hi₀K hN3 U α₀ hα₀ hCα hϖ p₀ hU i hi hiK p hp ↦
    h N K i₀ hi₀K hN3 hN3 U α₀ hα₀ hCα hϖ p₀ hU i hi hiK p hp⟩

/-- **The extended block average at the constants of the order of choice is a member of
`IsBlockAverage`**: for every rank `N` (fixed before the order of choice), far enough along the
order of choice with the class constant (`EventuallyChosenAt`; only the letters `L`, `rBary`,
`εBary` are read), the one-step maps
`torusSpecialUnitaryExtendedBlockAverageMap 𝔭.rBary 𝔭.εBary
(thresholdOfTolerance … 𝔭.εBary) L`, `d = 4` (the maps of
`eventuallyChosen_isMinimalConfiguration_levelAverage_extended`; `IsBalabanRepresentationOfAt`
takes its steps `T` as a binder and is not read here) form a member at `M₀ = 3`
(`eventually_isBlockAverage_torusSpecialUnitaryExtendedBlockAverageMap`; the threshold is positive
since `εBary` is). The constants of the class theorems at this member are chosen after `L`,
`rBary`, `εBary` and before every later letter of the order. -/
theorem eventuallyChosenAt_isBlockAverage_extended (N : ℕ) :
    EventuallyChosenAt fun L 𝔭 _ _ ↦ ∀ [NeZero L],
      IsBlockAverage (ι := Fin 4) (n := Fin N) L 3
        (torusSpecialUnitaryExtendedBlockAverageMap 𝔭.rBary 𝔭.εBary
          (thresholdOfTolerance (Fin 4) (Fin N) L 𝔭.εBary) L) :=
  EventuallyChosenAt.of_eventuallyChosen
    (EventuallyChosen.of_forall_pos_eventually_rBary_εBary
      (Q := fun L rB εB ↦ ∀ [NeZero L], IsBlockAverage (ι := Fin 4) (n := Fin N) L 3
        (torusSpecialUnitaryExtendedBlockAverageMap rB εB
          (thresholdOfTolerance (Fin 4) (Fin N) L εB) L))
      fun L hL ↦ by
        have : NeZero L := ⟨hL.ne'⟩
        filter_upwards [eventually_isBlockAverage_torusSpecialUnitaryExtendedBlockAverageMap
          (ι := Fin 4) (n := Fin N) (L := L)] with r hr
        filter_upwards [hr, self_mem_nhdsWithin] with ε hε hε0 _
        have hω : 0 < thresholdOfTolerance (Fin 4) (Fin N) L ε := by
          unfold thresholdOfTolerance
          exact mul_pos (inv_pos.2 (contourToleranceFactor_pos L)) hε0
        exact hε _ hω)

end LatticeGauge

/-- info:
'LatticeGauge.torusSpecialUnitaryExtendedBlockAverageMap_pattern'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.torusSpecialUnitaryExtendedBlockAverageMap_pattern

/-- info:
'LatticeGauge.eventually_coe_torusSpecialUnitaryExtendedBlockAverageMap_specialUnitaryField'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.eventually_coe_torusSpecialUnitaryExtendedBlockAverageMap_specialUnitaryField

/-- info:
'LatticeGauge.eventually_isBlockAverage_torusSpecialUnitaryExtendedBlockAverageMap'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.eventually_isBlockAverage_torusSpecialUnitaryExtendedBlockAverageMap

/-- info:
'LatticeGauge.torusSpecialUnitaryExtendedBlockAverageMap_comp_torusReduce'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.torusSpecialUnitaryExtendedBlockAverageMap_comp_torusReduce

/-- info:
'LatticeGauge.finestAverage_torusSpecialUnitaryExtendedBlockAverageMap_comp_torusReduce'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.finestAverage_torusSpecialUnitaryExtendedBlockAverageMap_comp_torusReduce

/-- info:
'LatticeGauge.eventually_exists_norm_plaquetteHolonomy_finestAverage_extended_sub_one_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.eventually_exists_norm_plaquetteHolonomy_finestAverage_extended_sub_one_le

/-- info:
'LatticeGauge.eventuallyChosenAt_isBlockAverage_extended'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.eventuallyChosenAt_isBlockAverage_extended
