/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.ReferenceLaw
public import GibbsMeasure.Model.LatticeGauge.LargeField.Decomposition
public import GibbsMeasure.Model.LatticeGauge.SpecialUnitaryMeasurable
public import GibbsMeasure.Model.LatticeGauge.LargeField.DomainAction
public import GibbsMeasure.Model.LatticeGauge.LargeField.DomainCritical
public import GibbsMeasure.Model.LatticeGauge.LargeField.ExtendedBlockAverage

/-!
# The outcomes of the decompositions of the step and the island actions of `ℝ`

T. Bałaban, CMP 119 (1988) 243, (3.2), (3.3), (3.16), pp. 265–268, and CMP 122 (1989) 175,
(1.100). The step creating level `m` splits the measure by three decompositions of unity over the
cubes `□′` of a partition of the torus of level `m` (`cubeSites s Nc`), each the
`largeFieldEvent` of a family of small-field sets, one per cube:

* `localBackgroundSmallSet` ((3.2)): `sup_{p ⊂ □′~} |U_{k+1,□′}(∂p) - 1| < ε_{k+1} (L⁻¹ η)²`, on
  the coarse field `V` of level `m`, `U_{k+1,□′}(V)` the local background of the cube,
  `k + 1 = K - m`, `ε_{k+1} = smallFieldThreshold A₀ p₀ g_{k+1}` at the couplings `g`;
* `approximateFluctuationSmallSet` ((3.3)): `sup |V_k(b) V^{(k)}_{□′}(b)⁻¹ - 1| < 2 δ_k` on the
  links `b` of level `m + 1` over the cubes within two layers of `□′`,
  `V^{(k)}_{□′} = M^k (U_{k+1,□′})` (3.4), `δ_k = fluctuationThreshold A₀ A₁ p₀ g_k`;
* `fluctuationSmallSet` (the test of (3.16) read on the unscaled logarithm):
  `sup |A′_k(b)| < δ_k` on the same links, `A′_k = (1/i) log (V_k (V^{(k)})⁻¹)` (p. 267),
  `V^{(k)}` the critical configuration of the mixed data of the step on the domains
  (`domainStepCritical`, (3.10)), `δ_k = fluctuationThreshold A₀ A₁ p₀ g_k` (Divergences Q9 (f)
  ruling: the printed `δ_k` of (3.16) is a misprint of the threshold of CMP 119 (1.18) and
  CMP 122 (1.9) on `A′_k`). Owed (Q9 (f), needs the operators `C`, `h D̃` of the step): the
  printed test is on the rescaled variable `A_k` of (3.15),
  `V_k = exp i[g_k C A_k - h D̃(g_k C A_k)] V^{(k)}`, not on `A′_k`.

The outcome of each decomposition is the set of its large cubes (`largeFieldEvent`), and each is an
exact decomposition of unity of the measure (`sum_restrict_largeFieldEvent`).

**The block average.** The averages, mixed data and critical configurations read by (3.3) and
(3.16) are those of one-step maps `A`, by default the double-contour average (CMP 119
Introduction admits "any averaging operation satisfying several general properties"); at [CA]'s
extended map `𝓜` (`torusSpecialUnitaryExtendedBlockAverageMap`) the sets of (3.3) are measurable
for all small tolerances (`eventually_measurableSet_approximateFluctuationSmallSet_extended`).
The set of (3.16) is measurable on the data where the critical configuration is a Borel function
of the mixed data (`measurableSet_fluctuationSmallSet`,
`eventually_measurableSet_fluctuationSmallSet_extended`): at source strength those are the data
with CMP 102b (7) (at the double-contour average, for a cube of the window,
`measurableSet_mixedCurvatureSmall_inter_fluctuationSmallSet` of `…LargeField.CriticalWindow`).

**The island actions** of `ℝ` ((1.100)): `A(ζ, U) = ∑_p ζ(p) (1 - Re tr U(∂p))`
(`cutoffWilsonAction`, `tr 1 = 1`), and on the island `Λ` the action
`g_k⁻² A(ζ, U_{k,X}(V′ V_Λ))` of its reference law (`islandAction`): nonnegative for `ζ ≥ 0`
(`islandAction_nonneg`) and measurable when the background is (`measurable_islandAction`), so the
step `referenceStep` with these actions preserves the mass (`referenceStep_apply_univ`).

**What the physical step still takes as binders** (objects the source constructs, owed;
Divergences DEF-SO): the thresholds of (3.2), (3.3), (3.16) and the critical configuration of
(3.16) are the constructed objects (`smallFieldThreshold`, `fluctuationThreshold`,
`domainStepCritical`);

* `cubeBg c : LevelField m → LevelField K`, the local background `U_{k+1,□′}` of CMP 119 (2.16):
  the minimal configuration, in the axial gauge on `□′~`, of the Wilson action on the finest
  fields over `□′~` with `M^{K-m}`-data the coarse field on `□′~` (CMP 102b Theorem 1 with all the
  domains equal to `□′~`; reduced to CMP 102b Propositions 7 and 8 at each depth in
  `exists_isMinimalConfiguration_of_step`, `…LargeField.MinimalOrbit`); it is read on the
  plaquettes and averaged links over `□′~` only;
* `islandBg : LevelField m → LevelField K`, the localised background `U_{k,X}` of CMP 122 (1.74),
  (1.79) on the component `X` (the fixed-exterior repair (2) of DOMAIN-ACTION-X), measurable.

The islands `Λ_i`, the axial graphs `G_i` (the trees of CMP 122 pp. 195–196) and the cutoffs `ζ_i`
are the geometric data of the component; they enter `referenceStep` as `Λ`, `T` and `ζ`.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped Matrix.Norms.L2Operator

namespace LatticeGauge.LargeField

variable {ι n : Type*} [Fintype ι] [DecidableEq ι] [LinearOrder ι] [Fintype n] [DecidableEq n]
  {L N K : ℕ} [NeZero L] [NeZero N]

/-! ### The small-field sets of the cubes -/

section Cubes

variable (L N) in
/-- **The sites of level `m + 1` over the cubes within `w` layers of `c`**: the sites whose block
of level `m` lies in a cube of side `s` (in the units of level `m`) within `w` layers of `c`. -/
def cubeFineSites {m : ℕ} (s Nc w : ℕ) (c : ι → ZMod Nc) : Set (ι → ZMod (towerSize L N (m + 1))) :=
  {x | torusBlockIndex L (towerSize L N m) x ∈
    cubeSites (n := towerSize L N m) s Nc (cubeNbhd w {c})}

variable (L N) in
/-- **The local-background small-field set of a cube** (CMP 119 (1988) 243, (3.2)): the coarse
fields `V` of level `m` whose local background `cubeBg c V` has every plaquette contained in the
cubes within `w` layers of `c` (its four corners over them) within `ε_{k+1} (L⁻¹ η)²` of `1`:
`k + 1 = K - m` steps lead to level `m`, `ε_{k+1} = smallFieldThreshold A₀ p₀ g_{k+1}` at the
couplings `g` and `L⁻¹ η = L^{-(K-m)}`. At `m = K - k` it is the test of `χ_k` in CMP 119
(2.17). -/
def localBackgroundSmallSet {m Nc : ℕ}
    (cubeBg : (ι → ZMod Nc) → LevelField ι n L N m → LevelField ι n L N K) (s w : ℕ) (A₀ : ℝ)
    (p₀ : ℕ) (g : ℕ → ℝ) (c : ι → ZMod Nc) : Set (LevelField ι n L N m) :=
  {V | ∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
    (∀ x ∈ ({p.site, p.site + Pi.single p.dir1 1, p.site + Pi.single p.dir2 1,
        p.site + Pi.single p.dir1 1 + Pi.single p.dir2 1} :
          Set (ι → ZMod (towerSize L N K))),
      towerIndex L N K m x ∈ cubeSites (n := towerSize L N m) s Nc (cubeNbhd w {c})) →
      ‖(((plaquetteHolonomy (Pi.single · 1) (cubeBg c V) p : Matrix.specialUnitaryGroup n ℂ)) :
        Matrix n n ℂ) - 1‖ < smallFieldThreshold A₀ p₀ (g (K - m)) / (L : ℝ) ^ (2 * (K - m))}

variable (L N) in
/-- **The approximate-fluctuation small-field set of a cube** (CMP 119 (1988) 243, (3.3)–(3.4)):
the finest fields `U` whose average `V_k` on level `m + 1` has
`|V_k(b) V^{(k)}_{□′}(b)⁻¹ - 1| < 2 δ_k` on the links `b` of level `m + 1` with an end point over
the cubes within two layers of `c`, `V^{(k)}_{□′} = M^k (U_{k+1,□′})` the average of the local
background of the cube at the average of `U` on level `m`; `k = K - (m + 1)` is the step creating
level `m` and `δ_k = fluctuationThreshold A₀ A₁ p₀ g_k` at the couplings `g`. The averages `M`
are by the one-step maps `A` (by default the double-contour average). -/
def approximateFluctuationSmallSet {m Nc : ℕ}
    (cubeBg : (ι → ZMod Nc) → LevelField ι n L N m → LevelField ι n L N K) (s : ℕ) (A₀ A₁ : ℝ)
    (p₀ : ℕ) (g : ℕ → ℝ) (c : ι → ZMod Nc)
    (A : (j : ℕ) → LevelField ι n L N (j + 1) → LevelField ι n L N j :=
      fun j (U : LevelField ι n L N (j + 1)) ↦
        torusSpecialUnitaryBlockAverageMap L (towerSize L N j) U) :
    Set (LevelField ι n L N K) :=
  {U | ∀ b : LatticeLink (ι → ZMod (towerSize L N (m + 1))) ι,
    (b.site ∈ cubeFineSites L N (m := m) s Nc 2 c ∨
      b.site + Pi.single b.dir 1 ∈ cubeFineSites L N (m := m) s Nc 2 c) →
      ‖((finestAverage L N (m + 1) U b A : Matrix.specialUnitaryGroup n ℂ) :
          Matrix n n ℂ) *
        star ((finestAverage L N (m + 1) (cubeBg c fun b' ↦ finestAverage L N m U b' A) b A :
          Matrix.specialUnitaryGroup n ℂ) : Matrix n n ℂ) - 1‖ <
        2 * fluctuationThreshold A₀ A₁ p₀ (g (K - (m + 1)))}

variable (L N) in
/-- **The fluctuation small-field set of a cube** (the test of CMP 119 (1988) 243, (3.16), read on
the unscaled logarithm `A′_k` of p. 267; (3.10)–(3.11)): the finest fields `U` whose average `V_k`
on level `m + 1` has `|(1/i) log (V_k(b) V^{(k)}(b)⁻¹)| < δ_k` on the links `b` of level `m + 1`
with an end point over the cubes within two layers of `c`, `V^{(k)}` the critical configuration
of the mixed data of the step on the domains (`domainStepCritical`, at the small-field constant
`ε₀`; its averaged contour variables are the means (0.10) in `sl(n, ℂ)`, no tolerance),
`δ_k = fluctuationThreshold A₀ A₁ p₀ g_k` at the couplings `g`, `k = K - (m + 1)`. The threshold
is `δ_k` on `A′_k` (Divergences Q9 (f) ruling: CMP 119 (1.18) and CMP 122 (1.9); the printed
`δ_k` of (3.16) on the rescaled `A_k` is a misprint). Owed (Q9 (f)): (3.16) tests the variable
`A_k` of (3.15), `V_k = exp i[g_k C A_k - h D̃(g_k C A_k)] V^{(k)}`, which needs the operators
`C`, `h D̃` of the step. The averages, the mixed data and the critical configuration are those of
the one-step maps `A` (by default the double-contour average). -/
def fluctuationSmallSet (ε₀ : ℝ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))) (m : ℕ)
    (s Nc : ℕ) (A₀ A₁ : ℝ) (p₀ : ℕ) (g : ℕ → ℝ) (c : ι → ZMod Nc)
    (A : (j : ℕ) → LevelField ι n L N (j + 1) → LevelField ι n L N j :=
      fun j (U : LevelField ι n L N (j + 1)) ↦
        torusSpecialUnitaryBlockAverageMap L (towerSize L N j) U) :
    Set (LevelField ι n L N K) :=
  {U | ∀ b : LatticeLink (ι → ZMod (towerSize L N (m + 1))) ι,
    (b.site ∈ cubeFineSites L N (m := m) s Nc 2 c ∨
      b.site + Pi.single b.dir 1 ∈ cubeFineSites L N (m := m) s Nc 2 c) →
      ‖Unitary.argSelfAdjoint
        (Matrix.specialUnitaryGroup.toUnitary (finestAverage L N (m + 1) U b A) *
          star (Matrix.specialUnitaryGroup.toUnitary (domainStepCritical L N ε₀ Ω m
            (fun i b' ↦ mixedData (truncatedDomains Ω (K - m)) U i b' A) A b)))‖ <
        fluctuationThreshold A₀ A₁ p₀ (g (K - (m + 1)))}

omit [Fintype ι] in
/-- **The local-background small-field set of a cube is measurable** when the local background
of the cube is: a finite intersection of strict sublevel sets of the continuous distances of the
plaquettes to `1`. -/
theorem measurableSet_localBackgroundSmallSet [Finite ι] {m Nc : ℕ}
    {cubeBg : (ι → ZMod Nc) → LevelField ι n L N m → LevelField ι n L N K} (s w : ℕ) (A₀ : ℝ)
    (p₀ : ℕ) (g : ℕ → ℝ) (c : ι → ZMod Nc) (hbg : Measurable (cubeBg c)) :
    MeasurableSet (localBackgroundSmallSet L N cubeBg s w A₀ p₀ g c) := by
  have hH (p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι) :
      Continuous fun U : LevelField ι n L N K ↦
        ‖((plaquetteHolonomy (Pi.single · 1) U p : Matrix.specialUnitaryGroup n ℂ) :
          Matrix n n ℂ) - 1‖ := by
    simp only [plaquetteHolonomy_eq_pathHolonomy]
    exact ((continuous_subtype_val.comp (continuous_pathHolonomy
      (G := Matrix.specialUnitaryGroup n ℂ)
      (e := fun x : ι ↦ (Pi.single x 1 : ι → ZMod (towerSize L N K))) p.site
      (plaquetteWord p))).sub continuous_const).norm
  have := Fintype.ofFinite ι
  unfold localBackgroundSmallSet
  simp only [Set.ofPred_forall]
  exact MeasurableSet.iInter fun p ↦ MeasurableSet.iInter fun _ ↦
    measurableSet_lt ((hH p).measurable.comp hbg) measurable_const

omit [LinearOrder ι] in
/-- **The averages of a finest field are measurable** on every level (the double-contour average
(0.4): `measurable_finestAverage_of_measurable`). -/
theorem measurable_finestAverage (i : ℕ) :
    Measurable (finestAverage (ι := ι) (n := n) L N (K := K) i) :=
  measurable_finestAverage_of_measurable (fun _ ↦ measurable_torusSpecialUnitaryBlockAverageMap) i

/-- **The mixed data of a finest field are measurable** (the double-contour average (0.4):
`measurable_mixedData_of_measurable`). -/
theorem measurable_mixedData (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))) :
    Measurable (mixedData (ι := ι) (n := n) Ω) :=
  measurable_mixedData_of_measurable (fun _ ↦ measurable_torusSpecialUnitaryBlockAverageMap) Ω

omit [LinearOrder ι] in
/-- **The approximate-fluctuation small-field set of a cube is measurable** (CMP 119 (1988) 243,
(3.3)) when the local background of the cube and the one-step maps are. -/
theorem measurableSet_approximateFluctuationSmallSet {m Nc : ℕ}
    {cubeBg : (ι → ZMod Nc) → LevelField ι n L N m → LevelField ι n L N K} (s : ℕ) (A₀ A₁ : ℝ)
    (p₀ : ℕ) (g : ℕ → ℝ) (c : ι → ZMod Nc) (hbg : Measurable (cubeBg c))
    {A : (j : ℕ) → LevelField ι n L N (j + 1) → LevelField ι n L N j} (hA : ∀ j, Measurable (A j)) :
    MeasurableSet (approximateFluctuationSmallSet L N cubeBg s A₀ A₁ p₀ g c A) := by
  have hf (b : LatticeLink (ι → ZMod (towerSize L N (m + 1))) ι) :
      Measurable fun U : LevelField ι n L N K ↦
        ‖((finestAverage L N (m + 1) U b A : Matrix.specialUnitaryGroup n ℂ) : Matrix n n ℂ) *
          star ((finestAverage L N (m + 1) (cubeBg c fun b' ↦ finestAverage L N m U b' A) b A :
            Matrix.specialUnitaryGroup n ℂ) : Matrix n n ℂ) - 1‖ := by
    have h₁ : Measurable fun U : LevelField ι n L N K ↦
        ((finestAverage L N (m + 1) U b A : Matrix.specialUnitaryGroup n ℂ) : Matrix n n ℂ) :=
      measurable_subtype_coe.comp ((measurable_pi_apply b).comp
        (measurable_finestAverage_of_measurable hA _))
    have h₂ : Measurable fun U : LevelField ι n L N K ↦
        ((finestAverage L N (m + 1) (cubeBg c fun b' ↦ finestAverage L N m U b' A) b A :
          Matrix.specialUnitaryGroup n ℂ) : Matrix n n ℂ) :=
      measurable_subtype_coe.comp ((measurable_pi_apply b).comp
        ((measurable_finestAverage_of_measurable hA _).comp
          (hbg.comp (measurable_finestAverage_of_measurable hA _))))
    exact ((h₁.mul (continuous_star.measurable.comp h₂)).sub_const 1).norm
  unfold approximateFluctuationSmallSet
  simp only [Set.ofPred_forall]
  exact MeasurableSet.iInter fun b ↦ MeasurableSet.iInter fun _ ↦
    measurableSet_lt (hf b) measurable_const

open Classical in
/-- **The fluctuation small-field set of a cube is measurable on the data of a Borel set `D` on
which the critical configuration of the step is Borel** (CMP 119 (1988) 243, (3.16); a REDUCTION:
the Borel measurability of the critical configuration on `D` is the hypothesis): for measurable
one-step maps `A`, a Borel set `D` of mixed data such that `domainStepCritical` restricted to `D`
(extended by `1`) is Borel, the finest fields whose mixed data lie in `D` and which pass the test
of the cube form a Borel set (the argument is Borel on `U(n)`, `Matrix.measurable_argSelfAdjoint`).
At source strength `domainStepCritical` is Borel only on the data with CMP 102b (7) (Divergences
D2; off them CMP 102b asserts no uniqueness and the value is a choice) and on the links of its
window: at the double-contour average and a general domain sequence the theorem is
`measurableSet_mixedCurvatureSmall_inter_fluctuationSmallSet` (`…LargeField.CriticalWindow`). The
source reads (3.16) only where `V^{(k)}` is defined. -/
theorem measurableSet_fluctuationSmallSet (ε₀ : ℝ)
    (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))) (m : ℕ)
    {A : (j : ℕ) → LevelField ι n L N (j + 1) → LevelField ι n L N j} (hA : ∀ j, Measurable (A j))
    {D : Set (MixedField ι n L N K (truncatedDomains Ω (K - m)))} (hD : MeasurableSet D)
    (hcrit : Measurable fun Φ ↦ if Φ ∈ D then domainStepCritical L N (n := n) ε₀ Ω m Φ A else 1)
    (s Nc : ℕ) (A₀ A₁ : ℝ) (p₀ : ℕ) (g : ℕ → ℝ) (c : ι → ZMod Nc) :
    MeasurableSet ({U | (fun i b' ↦ mixedData (truncatedDomains Ω (K - m)) U i b' A) ∈ D} ∩
      fluctuationSmallSet L N (n := n) ε₀ Ω m s Nc A₀ A₁ p₀ g c A) := by
  have hT : Continuous (Matrix.specialUnitaryGroup.toUnitary (n := n)) :=
    Matrix.specialUnitaryGroup.isEmbedding_toUnitary.continuous
  have hM := measurable_mixedData_of_measurable hA (truncatedDomains Ω (K - m))
  have hf (b : LatticeLink (ι → ZMod (towerSize L N (m + 1))) ι) :
      Measurable fun U : LevelField ι n L N K ↦
        ‖Unitary.argSelfAdjoint
          (Matrix.specialUnitaryGroup.toUnitary (finestAverage L N (m + 1) U b A) *
            star (Matrix.specialUnitaryGroup.toUnitary ((fun Φ ↦ if Φ ∈ D then
              domainStepCritical L N (n := n) ε₀ Ω m Φ A else 1)
              (fun i b' ↦ mixedData (truncatedDomains Ω (K - m)) U i b' A) b)))‖ := by
    have h₁ := hT.measurable.comp
      ((measurable_pi_apply b).comp (measurable_finestAverage_of_measurable (K := K) hA (m + 1)))
    have h₂ := hT.measurable.comp ((measurable_pi_apply b).comp (hcrit.comp hM))
    exact (Matrix.measurable_argSelfAdjoint.comp
      (h₁.mul (continuous_star.measurable.comp h₂))).norm
  have hS : MeasurableSet {U : LevelField ι n L N K |
      ∀ b : LatticeLink (ι → ZMod (towerSize L N (m + 1))) ι,
        (b.site ∈ cubeFineSites L N (m := m) s Nc 2 c ∨
          b.site + Pi.single b.dir 1 ∈ cubeFineSites L N (m := m) s Nc 2 c) →
        ‖Unitary.argSelfAdjoint
          (Matrix.specialUnitaryGroup.toUnitary (finestAverage L N (m + 1) U b A) *
            star (Matrix.specialUnitaryGroup.toUnitary ((fun Φ ↦ if Φ ∈ D then
              domainStepCritical L N (n := n) ε₀ Ω m Φ A else 1)
              (fun i b' ↦ mixedData (truncatedDomains Ω (K - m)) U i b' A) b)))‖ <
          fluctuationThreshold A₀ A₁ p₀ (g (K - (m + 1)))} := by
    simp only [Set.ofPred_forall]
    exact MeasurableSet.iInter fun b ↦ MeasurableSet.iInter fun _ ↦
      measurableSet_lt (hf b) measurable_const
  have e : {U | (fun i b' ↦ mixedData (truncatedDomains Ω (K - m)) U i b' A) ∈ D} ∩
      fluctuationSmallSet L N (n := n) ε₀ Ω m s Nc A₀ A₁ p₀ g c A =
      {U | (fun i b' ↦ mixedData (truncatedDomains Ω (K - m)) U i b' A) ∈ D} ∩
        {U : LevelField ι n L N K | ∀ b : LatticeLink (ι → ZMod (towerSize L N (m + 1))) ι,
          (b.site ∈ cubeFineSites L N (m := m) s Nc 2 c ∨
            b.site + Pi.single b.dir 1 ∈ cubeFineSites L N (m := m) s Nc 2 c) →
          ‖Unitary.argSelfAdjoint
            (Matrix.specialUnitaryGroup.toUnitary (finestAverage L N (m + 1) U b A) *
              star (Matrix.specialUnitaryGroup.toUnitary ((fun Φ ↦ if Φ ∈ D then
                domainStepCritical L N (n := n) ε₀ Ω m Φ A else 1)
                (fun i b' ↦ mixedData (truncatedDomains Ω (K - m)) U i b' A) b)))‖ <
            fluctuationThreshold A₀ A₁ p₀ (g (K - (m + 1)))} := by
    ext U
    refine and_congr_right fun hU ↦ ?_
    have hU' : (fun i b' ↦ mixedData (truncatedDomains Ω (K - m)) U i b' A) ∈ D := hU
    simp only [fluctuationSmallSet, Set.mem_ofPred_eq, hU', ↓reduceIte]
  rw [e]
  exact (hD.preimage hM).inter hS

/-- **The approximate-fluctuation small-field sets of [CA]'s block average are measurable**
(CMP 119 (3.3) at the extended map `𝓜` of [CA] I:L808–842), for all small tolerances `r`, `ε`
and every threshold `ω` (chosen after them), uniformly in the cube and the data, when the
local background is. -/
theorem eventually_measurableSet_approximateFluctuationSmallSet_extended :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ (ω : ℝ) {m Nc : ℕ}
      (cubeBg : (ι → ZMod Nc) → LevelField ι n L N m → LevelField ι n L N K) (s : ℕ) (A₀ A₁ : ℝ)
      (p₀ : ℕ) (g : ℕ → ℝ) (c : ι → ZMod Nc), Measurable (cubeBg c) →
      MeasurableSet (approximateFluctuationSmallSet L N cubeBg s A₀ A₁ p₀ g c
        fun j ↦ torusSpecialUnitaryExtendedBlockAverageMap r ε ω L (towerSize L N j)) := by
  filter_upwards [eventually_measurable_torusSpecialUnitaryExtendedBlockAverageMap_uniform
    (ι := ι) (n := n) (L := L)] with r hr
  filter_upwards [hr] with ε h ω m Nc cubeBg s A₀ A₁ p₀ g c hbg
  exact measurableSet_approximateFluctuationSmallSet s A₀ A₁ p₀ g c hbg fun j ↦ h ω _

open Classical in
/-- **The fluctuation small-field sets of [CA]'s block average are measurable on the data where
the critical configuration is Borel** (CMP 119 (3.16) at the extended map `𝓜`; a REDUCTION as
`measurableSet_fluctuationSmallSet`), for all small tolerances `r`, `ε` of `𝓜` and every
threshold `ω` (chosen after them), uniformly in the step, the Borel set `D` of mixed data and the
cube, when `domainStepCritical` restricted to `D` (extended by `1`) is Borel. At source strength
`D` is the data with CMP 102b (7) (Divergences D2; the instance at `𝓜` is owed). -/
theorem eventually_measurableSet_fluctuationSmallSet_extended :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ (ω ε₀ : ℝ)
      (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))) (m : ℕ)
      (D : Set (MixedField ι n L N K (truncatedDomains Ω (K - m)))), MeasurableSet D →
      (Measurable fun Φ ↦ if Φ ∈ D then domainStepCritical L N (n := n) ε₀ Ω m Φ
        (fun j ↦ torusSpecialUnitaryExtendedBlockAverageMap r ε ω L (towerSize L N j)) else 1) →
      ∀ (s Nc : ℕ) (A₀ A₁ : ℝ) (p₀ : ℕ) (g : ℕ → ℝ) (c : ι → ZMod Nc),
        MeasurableSet ({U | (fun i b' ↦ mixedData (truncatedDomains Ω (K - m)) U i b'
            fun j ↦ torusSpecialUnitaryExtendedBlockAverageMap r ε ω L (towerSize L N j)) ∈ D} ∩
          fluctuationSmallSet L N (n := n) ε₀ Ω m s Nc A₀ A₁ p₀ g c
            fun j ↦ torusSpecialUnitaryExtendedBlockAverageMap r ε ω L (towerSize L N j)) := by
  filter_upwards [eventually_measurable_torusSpecialUnitaryExtendedBlockAverageMap_uniform
    (ι := ι) (n := n) (L := L)] with r hr
  filter_upwards [hr] with ε h ω ε₀ Ω m D hD hcrit s Nc A₀ A₁ p₀ g c
  exact measurableSet_fluctuationSmallSet ε₀ Ω m (fun j ↦ h ω _) hD hcrit s Nc A₀ A₁ p₀ g c

end Cubes

/-! ### The island actions of `ℝ` -/

section Island

omit [DecidableEq n] in
/-- The normalised Wilson energy of a unitary matrix is nonnegative: `Re tr U ≤ card n`. -/
theorem normalizedWilsonEnergy_nonneg [DecidableEq n] (U : unitary (Matrix n n ℂ)) :
    0 ≤ normalizedWilsonEnergy n U := by
  unfold normalizedWilsonEnergy
  rcases Nat.eq_zero_or_pos (Fintype.card n) with h0 | hpos
  · simp [h0]
  · have hn : (0 : ℝ) < Fintype.card n := by exact_mod_cast hpos
    have h := (abs_le.1 (Matrix.UnitaryGroup.abs_re_trace_le_card
      (⟨(U : Matrix n n ℂ), U.2⟩ : Matrix.unitaryGroup n ℂ))).2
    have h2 : ((Fintype.card n : ℂ)⁻¹ * (U : Matrix n n ℂ).trace).re =
        (Fintype.card n : ℝ)⁻¹ * ((U : Matrix n n ℂ).trace).re := by
      rw [show (Fintype.card n : ℂ)⁻¹ = (((Fintype.card n : ℝ)⁻¹ : ℝ) : ℂ) by push_cast; rfl,
        Complex.re_ofReal_mul]
    rw [h2, sub_nonneg]
    calc (Fintype.card n : ℝ)⁻¹ * ((U : Matrix n n ℂ).trace).re
        ≤ (Fintype.card n : ℝ)⁻¹ * Fintype.card n := by gcongr; simpa using h
      _ = 1 := inv_mul_cancel₀ hn.ne'

variable (L N K) in
/-- **The Wilson action with a cutoff** `A(ζ, U) = ∑_p ζ(p) (1 - Re tr U(∂p))` (CMP 122 (1989)
175, (1.100), `tr 1 = 1`) on the finest level. -/
noncomputable def cutoffWilsonAction (ζ : LatticePlaquette (ι → ZMod (towerSize L N K)) ι → ℝ)
    (U : LevelField ι n L N K) : ℝ :=
  ∑ p, ζ p * normalizedWilsonEnergy n (plaquetteHolonomy (Pi.single · 1) (toUnitaryLevelField U) p)

/-- **The action of the reference law of an island** (CMP 122 (1989) 175, (1.100)):
`g⁻² A(ζ, U_{k,X}(V′ V_Λ))`, the coarse field `x` of level `m` with its links in the island `Λ`
replaced by the variables `ξ` (`islandPlace`), `islandBg` the localised background `U_{k,X}` of
the component. -/
noncomputable def islandAction {m : ℕ} (g : ℝ)
    (ζ : LatticePlaquette (ι → ZMod (towerSize L N K)) ι → ℝ)
    (islandBg : LevelField ι n L N m → LevelField ι n L N K)
    (Λ : Finset (LatticeLink (ι → ZMod (towerSize L N m)) ι)) (x ξ : LevelField ι n L N m) : ℝ :=
  (g ^ 2)⁻¹ * cutoffWilsonAction L N K ζ (islandBg (islandPlace Λ x ξ))

/-- **The island action is nonnegative** for a nonnegative cutoff. -/
theorem islandAction_nonneg {m : ℕ} (g : ℝ)
    {ζ : LatticePlaquette (ι → ZMod (towerSize L N K)) ι → ℝ} (hζ : ∀ p, 0 ≤ ζ p)
    (islandBg : LevelField ι n L N m → LevelField ι n L N K)
    (Λ : Finset (LatticeLink (ι → ZMod (towerSize L N m)) ι)) (x ξ : LevelField ι n L N m) :
    0 ≤ islandAction g ζ islandBg Λ x ξ :=
  mul_nonneg (inv_nonneg.2 (sq_nonneg g)) (by
    unfold cutoffWilsonAction
    exact Finset.sum_nonneg fun p _ ↦ mul_nonneg (hζ p) (normalizedWilsonEnergy_nonneg _))

/-- **The island action is measurable** in the coarse field and the island variables when the
localised background is measurable. -/
theorem measurable_islandAction {m : ℕ} (g : ℝ)
    (ζ : LatticePlaquette (ι → ZMod (towerSize L N K)) ι → ℝ)
    {islandBg : LevelField ι n L N m → LevelField ι n L N K} (hbg : Measurable islandBg)
    (Λ : Finset (LatticeLink (ι → ZMod (towerSize L N m)) ι)) :
    Measurable (Function.uncurry (islandAction (L := L) (N := N) g ζ islandBg Λ)) := by
  have hT : Continuous (toUnitaryLevelField (ι := ι) (n := n) (L := L) (N := N) (m := K)) :=
    continuous_pi fun l ↦
      Matrix.specialUnitaryGroup.isEmbedding_toUnitary.continuous.comp (continuous_apply l)
  have hE : Continuous (normalizedWilsonEnergy n) := by
    unfold normalizedWilsonEnergy
    fun_prop
  have hA : Continuous (cutoffWilsonAction L N K (n := n) ζ) := by
    unfold cutoffWilsonAction
    refine continuous_finsetSum _ fun p _ ↦ continuous_const.mul (hE.comp ?_)
    simp only [plaquetteHolonomy_eq_pathHolonomy]
    exact (continuous_pathHolonomy (G := unitary (Matrix n n ℂ))
      (e := fun x : ι ↦ (Pi.single x 1 : ι → ZMod (towerSize L N K))) p.site
      (plaquetteWord p)).comp hT
  exact measurable_const.mul (hA.measurable.comp
    (hbg.comp (measurable_islandPlace (G := Matrix.specialUnitaryGroup n ℂ) Λ)))

open Classical in
/-- **The lattice cutoff of an island** (CMP 122 (1989) 175, (1.100): `ζ_i ∈ C₀^∞(X_i)`, changing
from `0` to `1` near the boundary of `X_i`): on a plaquette, the fraction of the layers
`r = 1, …, w` for which no corner is within `r` of the complement of `X` (`cubeNbhd r Xᶜ`). It is
`0` on the plaquettes meeting `Xᶜ` (`islandCutoff_eq_zero`), `1` on those farther than `w` from it
(`islandCutoff_eq_one`), and between `0` and `1`. -/
noncomputable def islandCutoff {T : ℕ} (X : Set (ι → ZMod T)) (w : ℕ)
    (p : LatticePlaquette (ι → ZMod T) ι) : ℝ :=
  ((Finset.Icc 1 w).filter fun r ↦ ¬p.Meets (Pi.single · 1) (cubeNbhd r Xᶜ)).card / w

variable {T : ℕ} {X : Set (ι → ZMod T)} {w : ℕ} {p : LatticePlaquette (ι → ZMod T) ι}

omit [Fintype ι] in
theorem islandCutoff_nonneg : 0 ≤ islandCutoff X w p := by
  unfold islandCutoff
  positivity

omit [Fintype ι] in
theorem islandCutoff_le_one : islandCutoff X w p ≤ 1 := by
  classical
  unfold islandCutoff
  rcases Nat.eq_zero_or_pos w with rfl | hw
  · simp
  · rw [div_le_one (by positivity)]
    exact_mod_cast (Finset.card_filter_le _ _).trans (by simp)

omit [Fintype ι] in
/-- **The cutoff vanishes on the plaquettes meeting the complement.** -/
theorem islandCutoff_eq_zero (h : p.Meets (Pi.single · 1) Xᶜ) : islandCutoff X w p = 0 := by
  classical
  unfold islandCutoff
  rw [Finset.filter_false_of_mem fun r _ hr ↦ hr (h.mono (subset_cubeNbhd r Xᶜ))]
  simp

omit [Fintype ι] in
/-- **The cutoff is `1` far inside**: on the plaquettes with no corner within `w` of the
complement. -/
theorem islandCutoff_eq_one (hw : 0 < w) (h : ¬p.Meets (Pi.single · 1) (cubeNbhd w Xᶜ)) :
    islandCutoff X w p = 1 := by
  classical
  unfold islandCutoff
  rw [Finset.filter_true_of_mem (p := fun r ↦ ¬p.Meets (Pi.single · 1) (cubeNbhd r Xᶜ))
    fun r hr hm ↦ h (hm.mono (cubeNbhd_mono_left (Finset.mem_Icc.1 hr).2 _)), Nat.card_Icc,
    Nat.add_sub_cancel]
  exact div_self (by positivity)

omit [Fintype ι] in
/-- **The cutoff grows by at most `1 / w` to a neighbouring plaquette**: if every set met by `p`
has its one-layer neighbourhood met by `p′`, then `ζ(p′) ≤ ζ(p) + 1 / w`. -/
theorem islandCutoff_le_add_inv {p' : LatticePlaquette (ι → ZMod T) ι}
    (hadj : ∀ Ξ : Set (ι → ZMod T), p.Meets (Pi.single · 1) Ξ →
      p'.Meets (Pi.single · 1) (cubeNbhd 1 Ξ)) :
    islandCutoff X w p' ≤ islandCutoff X w p + 1 / w := by
  classical
  rcases Nat.eq_zero_or_pos w with rfl | hw
  · simp [islandCutoff]
  set F := (Finset.Icc 1 w).filter fun r ↦ ¬p.Meets (Pi.single · 1) (cubeNbhd r Xᶜ) with hF
  set F' := (Finset.Icc 1 w).filter fun r ↦ ¬p'.Meets (Pi.single · 1) (cubeNbhd r Xᶜ) with hF'
  have hsub : F' ⊆ insert 1 (F.image (· + 1)) := by
    intro r' hr'
    rw [hF', Finset.mem_filter, Finset.mem_Icc] at hr'
    rcases Nat.lt_or_ge 1 r' with h | h
    · refine Finset.mem_insert_of_mem (Finset.mem_image.2 ⟨r' - 1, Finset.mem_filter.2
        ⟨Finset.mem_Icc.2 ⟨by omega, by omega⟩, fun hm ↦ hr'.2 ?_⟩, by omega⟩)
      have := hadj _ hm
      rwa [cubeNbhd_cubeNbhd, show 1 + (r' - 1) = r' by omega] at this
    · exact Finset.mem_insert.2 (Or.inl (by omega))
  have h₁ := (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)
  have h₂ : (F.image (· + 1)).card ≤ F.card := Finset.card_image_le
  have h₃ : F'.card ≤ F.card + 1 := by omega
  have e : islandCutoff X w p' = F'.card / w := rfl
  have e' : islandCutoff X w p = F.card / w := rfl
  rw [e, e', ← add_div]
  gcongr
  exact_mod_cast h₃

omit [Fintype ι] in
/-- **The cutoff is `1 / w`-Lipschitz between neighbouring plaquettes** (the lattice form of
`|∂ζ_i| = O(1 / w)`): for plaquettes each of whose corners is within one step of a corner of the
other. -/
theorem abs_islandCutoff_sub_le {p' : LatticePlaquette (ι → ZMod T) ι}
    (hadj : ∀ Ξ : Set (ι → ZMod T), p.Meets (Pi.single · 1) Ξ →
      p'.Meets (Pi.single · 1) (cubeNbhd 1 Ξ))
    (hadj' : ∀ Ξ : Set (ι → ZMod T), p'.Meets (Pi.single · 1) Ξ →
      p.Meets (Pi.single · 1) (cubeNbhd 1 Ξ)) :
    |islandCutoff X w p - islandCutoff X w p'| ≤ 1 / w := by
  rw [abs_sub_le_iff]
  constructor <;> linarith [islandCutoff_le_add_inv (X := X) (w := w) hadj,
    islandCutoff_le_add_inv (X := X) (w := w) hadj']

omit [Fintype ι] in
/-- **Translated plaquettes are neighbours**: translating by a vector with entries in
`{-1, 0, 1}` moves every corner by one step. -/
theorem meets_cubeNbhd_one_of_shift {s : ι → ℤ} (hs : ∀ i, |s i| ≤ 1) {Ξ : Set (ι → ZMod T)}
    (h : p.Meets (Pi.single · 1) Ξ) :
    (⟨p.site + fun i ↦ (s i : ZMod T), p.dir1, p.dir2, p.dir1_lt_dir2⟩ :
      LatticePlaquette (ι → ZMod T) ι).Meets (Pi.single · 1) (cubeNbhd 1 Ξ) := by
  have hn : ∀ i, |(-s) i| ≤ 1 := fun i ↦ by simpa using hs i
  have key (q : ι → ZMod T) (hq : q ∈ Ξ) : q + (fun i ↦ (s i : ZMod T)) ∈ cubeNbhd 1 Ξ :=
    ⟨-s, fun i ↦ by exact_mod_cast hn i, by
      convert hq using 1
      funext i
      simp⟩
  rcases h with h | h | h | h
  · exact Or.inl (key _ h)
  · refine Or.inr (Or.inl ?_)
    convert key _ h using 1
    funext i
    simp only [Pi.add_apply]
    ring
  · refine Or.inr (Or.inr (Or.inl ?_))
    convert key _ h using 1
    funext i
    simp only [Pi.add_apply]
    ring
  · refine Or.inr (Or.inr (Or.inr ?_))
    convert key _ h using 1
    funext i
    simp only [Pi.add_apply]
    ring

omit [Fintype ι] in
/-- **The translated plaquette meets only the neighbourhoods of the sets met by the original.** -/
theorem meets_cubeNbhd_one_of_shift' {s : ι → ℤ} (hs : ∀ i, |s i| ≤ 1) {Ξ : Set (ι → ZMod T)}
    (h : (⟨p.site + fun i ↦ (s i : ZMod T), p.dir1, p.dir2, p.dir1_lt_dir2⟩ :
      LatticePlaquette (ι → ZMod T) ι).Meets (Pi.single · 1) Ξ) :
    p.Meets (Pi.single · 1) (cubeNbhd 1 Ξ) := by
  have key (q : ι → ZMod T) (hq : q + (fun i ↦ (s i : ZMod T)) ∈ Ξ) : q ∈ cubeNbhd 1 Ξ :=
    ⟨s, fun i ↦ by exact_mod_cast hs i, hq⟩
  rcases h with h | h | h | h
  · exact Or.inl (key _ h)
  · refine Or.inr (Or.inl (key _ ?_))
    convert h using 1
    funext i
    simp only [Pi.add_apply]
    ring
  · refine Or.inr (Or.inr (Or.inl (key _ ?_)))
    convert h using 1
    funext i
    simp only [Pi.add_apply]
    ring
  · refine Or.inr (Or.inr (Or.inr (key _ ?_)))
    convert h using 1
    funext i
    simp only [Pi.add_apply]
    ring

end Island

end LatticeGauge.LargeField
