/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.SmallFieldStep
public import GibbsMeasure.Model.LatticeGauge.DomainSequence
public import GibbsMeasure.Model.LatticeGauge.LargeField.StepNormalisation
public import GibbsMeasure.Model.LatticeGauge.LargeField.DomainAction
public import GibbsMeasure.Model.LatticeGauge.BackgroundExpansion

/-!
# The small-field step on domains: the objects of the statement the large-field step consumes

The large-field step of T. Bałaban, CMP 119 (1988) 243, §3, (3.25)–(3.47), and CMP 122 (1989)
175, (1.2)–(1.8), applies the small-field analysis of CMP 109
§3 ("repeat Sect. 3 [I]", CMP 119 p. 270) on the small-field domains of a term, not on the whole
torus. This file builds the objects of the form of CMP 109 Theorem 3 on a domain sequence `Ω`
(`IsDomainSequence`, CMP 99 (1985) 75, (1.3)–(1.4)); the statement itself, HT-D's debt to HT-E,
is `SmallFieldStepOnDomains` (`…LargeField.DomainStepStatement`). Nothing here assumes it.

**Objects.**
* `truncatedDomains Ω k`: the domains after `k` steps, `Ω_j` for `j ≤ k` and `∅` beyond; a
  domain sequence stays one (`isDomainSequence_truncatedDomains`).
* `MixedField Ω`: the fields on the retained bonds of all the levels (`retainedBonds`, CMP 99
  (1.12)–(1.13)); `mixedData Ω U` the averages of a finest field on them (`finestAverage`, the
  `K - i`-fold block average `levelAverage`; the one-step map is an optional argument, by default
  the double-contour average (0.4)), `mixedHaar Ω` the product Haar measure;
  `IsDomainMinimiser` the minimisers of the action on `Ω₀` with given mixed data in a small-field
  class (CMP 102b (5)–(6)), the one spelling of the region problem.
* The step creating level `m` on its domain `Ω_{K-m}`: the gauge-fixing factors
  `χ(|V(y, x) - 1| < ε_j) e^{-(1 - Re tr V(y, x))/g_j²}` of CMP 109 (0.19), CMP 122 (1.5)–(1.6)
  (`j = K - (m + 1)`) at the non-centre sites of the blocks in the domain (`domainCoarseSites`),
  the cutoff a function of the coupling (`ε_j = g_j p₀(g_j)`, `smallFieldThreshold`, in the
  statement; the constant `ε₀` of CMP 109 (0.16) is the constant function), and the window
  (2.9) on the links of these blocks around the critical configuration of the mixed data
  (`domainStepWindow`, `domainStepFactor`). `IsDomainStepCritical` is CMP 109 (2.2)–(2.3) for
  mixed data (the torus being `Ω_j = T`): minimal configurations with the mixed data fixed (CMP 99
  (1.13), Bałaban's `U(Ω, V)`), in region form, CMP 102b (5)–(6): the action on `Ω₀`
  (`domainWilsonAction`) among the fields of the space (6) on `Ω₀` (link observable Bałaban's
  `D⋆ ∂U`, CMP 102b (2), the class of `…LargeField.MinimalOrbit`), in the axial gauge on the
  blocks of the domain. The window reads the object, `domainStepCritical` (the `V^{(k)}` of CMP 119
  (3.10)): the average on level `m + 1` of a chosen minimal configuration in the axial gauge
  `domainContourGauge` of the step, critical (`isDomainStepCritical_domainStepCritical`,
  `…LargeField.DomainCritical`). On the whole torus a field of level `m` is mixed data
  (`levelMixedField`, `mixedData_truncatedDomains_univ`), and the window of the torus form of
  CMP 109 reads the same object (`smallFieldWindow`; the sequence of actions
  `IsSmallFieldSequence`, `smallFieldSequence`, CMP 109 (0.17)–(0.19), at the end of this file).
* `domainSmallFieldMeasure`: the measure after `k` steps on the mixed fields, the image under
  `mixedData` of `e^{-g₀⁻² A(U)} ∏_m (factor of step m) dU`; `domainSmallFieldAction` its
  log-density with respect to `mixedHaar`. On the whole torus (`Ω_j = univ`) the mixed field is
  the field of level `K - k` (`retainedBonds_univ`) and this is the single-push-forward form of
  `IsSmallFieldSequence`, which agrees with the iterated form wherever every intermediate step
  measure is absolutely continuous (`blockTransform_eq_withDensity_density`).
* The small-field set on domains is the regularity class `𝔘_k({Ω_j})` of `RegularClass`
  (`domainRegularSet (Pi.single · 1) S L ε εl Ω k X`, pulled back along `toUnitaryLevelField`,
  the link observable `S` Bałaban's `D⋆ ∂U` (`plaquetteDivergence (Pi.single · 1) 1`, CMP 102b
  (2), the region problem of the step) or the current `J` of CMP 109 (1.8)): the plaquette
  threshold `ε_j` and link threshold `εl_j` of the layer `j` of each plaquette and link
  (`plaquetteLayer`, `linkLayer`), on the plaquettes and links of a region `X` (`X = univ`: the
  whole torus); CMP 102b (2) is the constant pair `(ε₀, ε₀)`, the evaluation set of CMP 119
  (2.17) (plaquettes only, at `ε_j = g_j p₀(g_j)`) the pair `(ε_j, ε₀)`; the condition of every
  `Ω_j` is `mem_domainRegularSet_iff`.
* The **action on domains** (CMP 119 (2.25)–(2.42) in the form of CMP 109 (1.6)):
  `domainAction D` has on a plaquette of layer `j` the coefficient
  `g_j⁻² + ∑_{i < j} β_{i+1}(g_i)` (`layerCoupling`, `layerWilsonAction`) and the terms
  `E^{(j+1)}(X)` of the localisation domains `X` lying with `w` layers of cubes inside `Ω_{j+1}`
  (`IsDomainInterior`, `interiorTermSum`); `boundaryAction B` sums boundary terms `𝐁^{(j+1)}(X)`
  over the domains meeting `Ω_{j+1}` and the large-field region `Z_{j+1}` (CMP 119 (2.41),
  `boundaryActionOn`), here the cubes outside the `w`-layer interior of `Ω_{j+1}`
  (`largeFieldCubes`): the other domains meeting `Ω_{j+1}` (`boundaryAction_eq_sum`). On the whole
  torus `domainAction D` is
  `D.action` and there are no boundary terms (`domainAction_univ`, `boundaryAction_univ`).
* **Locality** (register row W118-2): the current reads the staples through a link
  (`stapleLinks`, `current_congr`), so a term of data local at level `j` reads the field only
  on the links meeting its sites and the staples through them (`term_realPair_congr`).

**The statement** is `SmallFieldStepOnDomains` (`…LargeField.DomainStepStatement`), at Bałaban's
spaces (`balabanDomains`, which reads this file's objects), with the **printed constant**
`domainConstant D E Rm w Ω k = ∑_{j<k} E^{(j)}(Ω_{j+1}, Λ_{j+1})` of [CA]
(4.36:eq-label-energy-a), (4.36:eq-step-normalisation-1)–(-2) defined here (`stepConstant`: the
normalisations `z_j` restored, since `domainStepFactor` keeps the gauge-fixing factors
unnormalised; `Λ_j` the interior region `interiorRegion`, the complement of the large-field
cubes; `E` a pointing, `IsPointing`). At the never-large label with no `𝐑`-made terms it is the
source's `c_k^src` (`LargeField.domainConstant_univ`).

**The thresholds.** The small-field set at the constant sequence `fun _ ↦ ε₀` is Bałaban's space
`𝔘_k({Ω_j}, ε₀)` of regular configurations (CMP 102b (1985) (2), p. 278:
`|U(∂p) - 1| < ε₀ L^{-2j}` on `Ω_j`, one `ε₀`; CMP 109 (1.2) on the torus), over which CMP 119
(2.12) minimises. The running thresholds `ε_j (L^{k-j} η)² = ε_j L^{-2j}` (`η = L^{-k}`) of CMP 119
(2.17), CMP 122 (1.3)–(1.4) are the plaquette clauses of the same set at the sequence
`ε_j = g_j p₀(g_j)`, read at a minimal configuration: the support of the characteristic functions
of the density (CMP 119 (2.18)). In the source they are read on the localised minimisers
`U_{j,□}(V_j)`, each on the cubes of its own annulus `Ω_j \ Ω_{j+1}^~`, and bound plaquettes
only; here they are read on the minimal configuration, each plaquette and link at its own layer,
and the set also bounds the link observable, `|D⋆ ∂U(b)| < ε_j L^{-3j}`, which (2.17) does not.

**What is not Bałaban's statement here.** The windows (1.7)–(1.8) of CMP 122 are
around local critical configurations `V^{(j)}_□` on cubes; here they are around the critical
configuration of the mixed data (the domain form of CMP 109 (2.9)), `domainStepCritical`, one
selection off the links of its window (Divergences D2). The block-average domain of
the carrier's `blockTransform` is not imposed: for `SU(2)` its complement is Haar-null
(`pi_haarMeasure_torusSpecialUnitaryBlockAverageDomain_compl_eq_zero`, gap G-T).
-/

@[expose] public section

open MeasureTheory Finset
open scoped ENNReal Matrix.Norms.L2Operator

namespace LatticeGauge.LargeField

variable {ι n : Type*} [Fintype ι] [DecidableEq ι] [LinearOrder ι] [Fintype n] [DecidableEq n]

section Fields

variable {L N K : ℕ}

/-! ### Truncated domain sequences -/

/-- **The domains after `k` steps**: `Ω_j` for `j ≤ k`, empty beyond. -/
def truncatedDomains (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))) (k : ℕ) :
    ℕ → Finset (ι → ZMod (towerSize L N K)) :=
  fun j ↦ if j ≤ k then Ω j else ∅

omit [Fintype ι] [DecidableEq ι] [Fintype n] [DecidableEq n] in
/-- **A truncated domain sequence is a domain sequence.** -/
theorem isDomainSequence_truncatedDomains [NeZero L] [NeZero N] {M : ℕ} {ϱ : ℝ}
    {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))} (hΩ : IsDomainSequence L N K M ϱ Ω) (k : ℕ) :
    IsDomainSequence L N K M ϱ (truncatedDomains Ω k) where
  antitone j hj := by
    simp only [LargeField.truncatedDomains]
    split_ifs with h1 h2
    · exact hΩ.antitone j hj
    · omega
    · exact Finset.empty_subset _
    · exact Finset.empty_subset _
  cubes j hj x y hxy hx := by
    simp only [LargeField.truncatedDomains] at hx ⊢
    split_ifs at hx ⊢ with h
    · exact hΩ.cubes j hj x y hxy hx
    · exact absurd hx (Finset.notMem_empty x)
  separated j hj x hx y hy := by
    simp only [LargeField.truncatedDomains] at hx hy
    split_ifs at hx hy with h1 h2
    · exact hΩ.separated j hj x hx y hy
    · exact absurd hy (Finset.notMem_empty y)
    · omega
    · exact absurd hy (Finset.notMem_empty y)

omit [LinearOrder ι] [Fintype n] [DecidableEq n] in
/-- **On the whole torus every site has the layer `k` after `k ≤ K` steps.** -/
theorem layer_truncatedDomains_univ [NeZero L] [NeZero N] {k : ℕ} (hk : k ≤ K)
    (x : ι → ZMod (towerSize L N K)) :
    Multiscale.layer K (truncatedDomains (fun _ ↦ univ) k) x = k := by
  unfold Multiscale.layer
  rw [Nat.findGreatest_eq_iff]
  refine ⟨hk, fun _ ↦ ?_, fun j hj _ ↦ ?_⟩
  · simp only [LargeField.truncatedDomains, ite_eq_left (le_refl k)]
    exact Finset.mem_univ x
  · simp only [LargeField.truncatedDomains, ite_eq_right (by omega : ¬ j ≤ k)]
    exact Finset.notMem_empty x

omit [Fintype ι] [DecidableEq ι] [LinearOrder ι] [Fintype n] [DecidableEq n] in
/-- **The domains after `k` steps are `Ω_j` for `j ≤ k`.** -/
theorem truncatedDomains_of_le {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))} {k j : ℕ}
    (h : j ≤ k) : truncatedDomains Ω k j = Ω j :=
  ite_eq_left h

omit [DecidableEq ι] [LinearOrder ι] [Fintype n] [DecidableEq n] in
/-- **The layers after `k` steps read the domains `Ω_j`, `j ≤ k`, only**: they are those of the
domains truncated after `k` steps. -/
theorem layer_truncatedDomains_self (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))) (k : ℕ)
    (x : ι → ZMod (towerSize L N K)) :
    Multiscale.layer k (truncatedDomains Ω k) x = Multiscale.layer k Ω x := by
  unfold Multiscale.layer
  have key : ∀ j ≤ k, Nat.findGreatest (fun i ↦ x ∈ truncatedDomains Ω k i) j =
      Nat.findGreatest (fun i ↦ x ∈ Ω i) j := by
    intro j
    induction j with
    | zero => intro _; rfl
    | succ j ih =>
      intro hj
      simp only [Nat.findGreatest_succ, truncatedDomains_of_le hj, ih (by omega)]
  exact key k le_rfl

omit [DecidableEq ι] [LinearOrder ι] [Fintype n] [DecidableEq n] in
/-- **The layers of a sequence truncated after `k ≤ K` steps** are the same at the layer counts
`K` and `k`. -/
theorem layer_truncatedDomains {k : ℕ} (hk : k ≤ K) (Ω : ℕ → Finset (ι → ZMod (towerSize L N K)))
    (x : ι → ZMod (towerSize L N K)) :
    Multiscale.layer K (truncatedDomains Ω k) x = Multiscale.layer k (truncatedDomains Ω k) x := by
  unfold Multiscale.layer
  have key (d : ℕ) : Nat.findGreatest (fun j ↦ x ∈ truncatedDomains Ω k j) (k + d) =
      Nat.findGreatest (fun j ↦ x ∈ truncatedDomains Ω k j) k := by
    induction d with
    | zero => rfl
    | succ d ih =>
      rw [← add_assoc, Nat.findGreatest_succ, ite_eq_right, ih]
      simp only [truncatedDomains, ite_eq_right (by omega : ¬ k + d + 1 ≤ k)]
      exact Finset.notMem_empty x
  have h := key (K - k)
  rwa [Nat.add_sub_cancel' hk] at h

omit [DecidableEq ι] [Fintype n] [DecidableEq n] in
/-- **The regularity class after `k` steps reads the domains `Ω_j`, `j ≤ k`, only**: it is that
of the domains truncated after `k` steps. -/
theorem domainRegularSet_truncatedDomains_self {A : Type*} [CStarAlgebra A]
    (e : ι → ι → ZMod (towerSize L N K))
    (S : (LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) →
      LatticeLink (ι → ZMod (towerSize L N K)) ι → A) (ε εl : ℕ → ℝ)
    (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))) (k : ℕ) (Y : Set (ι → ZMod (towerSize L N K))) :
    domainRegularSet e S L ε εl (truncatedDomains Ω k) k Y = domainRegularSet e S L ε εl Ω k Y := by
  simp only [domainRegularSet, plaquetteLayer, linkLayer, layer_truncatedDomains_self]

omit [DecidableEq ι] [Fintype n] [DecidableEq n] in
/-- **The regularity class of a sequence truncated after `k ≤ K` steps** is the same at the layer
counts `K` and `k`. -/
theorem domainRegularSet_truncatedDomains {A : Type*} [CStarAlgebra A] {k : ℕ} (hk : k ≤ K)
    (e : ι → ι → ZMod (towerSize L N K))
    (S : (LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) →
      LatticeLink (ι → ZMod (towerSize L N K)) ι → A) (ε εl : ℕ → ℝ)
    (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))) (Y : Set (ι → ZMod (towerSize L N K))) :
    domainRegularSet e S L ε εl (truncatedDomains Ω k) K Y =
      domainRegularSet e S L ε εl (truncatedDomains Ω k) k Y := by
  simp only [domainRegularSet, plaquetteLayer, linkLayer, layer_truncatedDomains hk]

/-! ### Mixed fields -/

variable [NeZero L] [NeZero N]

variable (ι n L N) in
/-- **The mixed fields** of a domain sequence (CMP 99 (1985) 75, (1.12)–(1.13)): `SU(n)`-valued
fields on the retained bonds of every level `i ≤ K` (`retainedBonds`). -/
abbrev MixedField (K : ℕ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))) : Type _ :=
  (i : Fin (K + 1)) → ↥(retainedBonds L N K Ω i) → Matrix.specialUnitaryGroup n ℂ

variable (L N) in
/-- **The average on level `i`** of a field of the finest level `K`, on the link `b`: the
`K - i`-fold block average `M^{K-i}` (`levelAverage`) by the one-step averaging maps `A`; the
constant field `1` above the finest level. `A` defaults to the double-contour average
(CMP 109 (0.4)). -/
noncomputable def finestAverage (i : ℕ) (U : LevelField ι n L N K)
    (b : LatticeLink (ι → ZMod (towerSize L N i)) ι)
    (A : (j : ℕ) → LevelField ι n L N (j + 1) → LevelField ι n L N j :=
      fun j (U : LevelField ι n L N (j + 1)) ↦
        torusSpecialUnitaryBlockAverageMap L (towerSize L N j) U) :
    Matrix.specialUnitaryGroup n ℂ :=
  if h : i ≤ K then
    levelAverage L N i (K - i)
      (cast (congrArg (LevelField ι n L N) (Nat.add_sub_cancel' h).symm) U) b A
  else 1

/-- **The mixed data of a finest field**: its averages (`finestAverage`, by the one-step averaging
maps `A`, by default the double-contour average) on the retained bonds of every level. -/
noncomputable def mixedData (Ω : ℕ → Finset (ι → ZMod (towerSize L N K)))
    (U : LevelField ι n L N K) (i : Fin (K + 1)) (b : ↥(retainedBonds L N K Ω i))
    (A : (j : ℕ) → LevelField ι n L N (j + 1) → LevelField ι n L N j :=
      fun j (U : LevelField ι n L N (j + 1)) ↦
        torusSpecialUnitaryBlockAverageMap L (towerSize L N j) U) :
    Matrix.specialUnitaryGroup n ℂ :=
  finestAverage L N i U b.1 A

/-- **The minimisers on a domain** (the problem (5)–(6) of CMP 102b Theorem 1; the region problem
of the step, CMP 109 (2.2)): `U` lies in the small-field class of the domains `Ω` after `k` steps
on the region `X` (`domainRegularSet` at the plaquette thresholds `ε`, the link thresholds `εl`
and the link observable `S`: Bałaban's `D⋆ ∂U`, `plaquetteDivergence`, of CMP 102b (2), or the
current `J` of CMP 109 (1.8)), has the mixed data `Φ` (its averages on the retained bonds) and
minimises the action on `Ω₀` (`domainWilsonAction`, the plaquettes contained in `Ω₀`) among such
fields. CMP 102b (6) is the region `X = Ω₀` at the constant thresholds `ε₀`. The mixed data are
those of the one-step averaging maps `A` (by default the double-contour average (0.4)). -/
def IsDomainMinimiser
    (S : (LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary (Matrix n n ℂ)) →
      LatticeLink (ι → ZMod (towerSize L N K)) ι → Matrix n n ℂ)
    (ε εl : ℕ → ℝ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))) (k : ℕ)
    (X : Set (ι → ZMod (towerSize L N K))) (Φ : MixedField ι n L N K Ω)
    (U : LevelField ι n L N K)
    (A : (j : ℕ) → LevelField ι n L N (j + 1) → LevelField ι n L N j :=
      fun j (U : LevelField ι n L N (j + 1)) ↦
        torusSpecialUnitaryBlockAverageMap L (towerSize L N j) U) : Prop :=
  IsMinimalConfiguration (domainWilsonAction (Ω 0 : Set (ι → ZMod (towerSize L N K))))
    (fun U i b ↦ mixedData Ω U i b A)
    ((domainRegularSet (Pi.single · 1) S L ε εl Ω k X).preimage toUnitaryLevelField)
    Φ U

/-- **The minimisers on a sequence truncated after `k ≤ K` steps** are the same at the layer
counts `K` and `k` (`domainRegularSet_truncatedDomains`). -/
theorem isDomainMinimiser_truncatedDomains_iff {k : ℕ} (hk : k ≤ K)
    {S : (LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary (Matrix n n ℂ)) →
      LatticeLink (ι → ZMod (towerSize L N K)) ι → Matrix n n ℂ}
    {ε εl : ℕ → ℝ} (Ω : ℕ → Finset (ι → ZMod (towerSize L N K)))
    (X : Set (ι → ZMod (towerSize L N K))) (Φ : MixedField ι n L N K (truncatedDomains Ω k))
    (U : LevelField ι n L N K)
    {A : (j : ℕ) → LevelField ι n L N (j + 1) → LevelField ι n L N j} :
    IsDomainMinimiser S ε εl (truncatedDomains Ω k) K X Φ U A ↔
      IsDomainMinimiser S ε εl (truncatedDomains Ω k) k X Φ U A := by
  rw [IsDomainMinimiser, IsDomainMinimiser, domainRegularSet_truncatedDomains hk]

variable (ι n L N) in
/-- The product Haar measure on the mixed fields. -/
noncomputable def mixedHaar (K : ℕ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))) :
    Measure (MixedField ι n L N K Ω) :=
  Measure.pi fun i ↦ Measure.pi fun _ : ↥(retainedBonds L N K Ω i) ↦ specialUnitaryHaar n

/-! ### The step on a domain -/

/-- **The sites of level `m` whose blocks lie in the domain `Ω_{K-m}`** of the step creating
level `m` (a block meeting a domain lies in it: `IsDomainSequence.mem_of_blockCorner_eq`). -/
noncomputable def domainCoarseSites (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))) (m : ℕ) :
    Finset (ι → ZMod (towerSize L N m)) :=
  (Ω (K - m)).image (towerIndex L N K m)

/-- **Critical configurations of the mixed data** for the step creating level `m` (CMP 109
(2.2)–(2.3) on domains, with CMP 99 (1.13); the torus is `Ω_j = T`): whenever the mixed data `Φ`
after the step have a minimal configuration, `crit Φ` is its average on level `m + 1` for one
of them whose averaged contour variables are `1` at the non-centre sites of the blocks in the
domain (axial gauge). The minimal configurations are those of the region problem of CMP 102b
(5)–(6) (`IsDomainMinimiser` on the domains truncated after the step, region `Ω₀`): the action
on `Ω₀` (`domainWilsonAction`, the plaquettes contained in `Ω₀`) among the fields of the
space (6) on `Ω₀` (`domainRegularSet` at the pair `(ε₀, ε₀)`, link observable Bałaban's `D⋆ ∂U`
of CMP 102b (2), `plaquetteDivergence`) with the data `Φ`. CMP 109 p. 265 assumes these
configurations in its `𝔘_{k+1}(ε₀)` ((1.2), link observable the current `J` of (1.8)); a
minimiser at the constant threshold `c` lies there for `2c(1 + |ι|c) ≤ ε₀`
(`mem_domainRegularSet_current_of_isDomainMinimiser`, Divergences T1-J-BRIDGE). The mixed data
and the averages are those of the one-step maps `A` (by default the double-contour average). -/
def IsDomainStepCritical (ε₀ : ℝ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))) (m : ℕ)
    (crit : MixedField ι n L N K (truncatedDomains Ω (K - m)) → LevelField ι n L N (m + 1))
    (A : (j : ℕ) → LevelField ι n L N (j + 1) → LevelField ι n L N j :=
      fun j (U : LevelField ι n L N (j + 1)) ↦
        torusSpecialUnitaryBlockAverageMap L (towerSize L N j) U) :
    Prop :=
  ∀ Φ, (∃ U, IsDomainMinimiser (plaquetteDivergence (A := Matrix n n ℂ) (Pi.single · 1) 1)
      (fun _ ↦ ε₀) (fun _ ↦ ε₀) (truncatedDomains Ω (K - m)) (K - m)
      (truncatedDomains Ω (K - m) 0 : Set (ι → ZMod (towerSize L N K))) Φ U A) →
    ∃ U, IsDomainMinimiser (plaquetteDivergence (A := Matrix n n ℂ) (Pi.single · 1) 1)
      (fun _ ↦ ε₀) (fun _ ↦ ε₀) (truncatedDomains Ω (K - m)) (K - m)
      (truncatedDomains Ω (K - m) 0 : Set (ι → ZMod (towerSize L N K))) Φ U A ∧
      (fun b ↦ finestAverage L N (m + 1) U b A) = crit Φ ∧
      ∀ x ∉ Set.range (torusBlockCenter L (towerSize L N m)),
        torusBlockIndex L (towerSize L N m) x ∈ domainCoarseSites Ω m →
        levelContourVariable L N m (crit Φ) x = 1

/-- **The critical configurations of the step read the minimisers on the domain at `K` layers**:
the region problem of `IsDomainStepCritical` is `IsDomainMinimiser` on the sequence truncated
after the step, counted at `K` layers (`isDomainMinimiser_truncatedDomains_iff`). -/
theorem isDomainStepCritical_iff {ε₀ : ℝ} {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))}
    {m : ℕ}
    {crit : MixedField ι n L N K (truncatedDomains Ω (K - m)) → LevelField ι n L N (m + 1)}
    {A : (j : ℕ) → LevelField ι n L N (j + 1) → LevelField ι n L N j} :
    IsDomainStepCritical ε₀ Ω m crit A ↔
      ∀ Φ, (∃ U, IsDomainMinimiser (plaquetteDivergence (A := Matrix n n ℂ) (Pi.single · 1) 1)
          (fun _ ↦ ε₀) (fun _ ↦ ε₀) (truncatedDomains Ω (K - m)) K
          (truncatedDomains Ω (K - m) 0 : Set (ι → ZMod (towerSize L N K))) Φ U A) →
        ∃ U, IsDomainMinimiser (plaquetteDivergence (A := Matrix n n ℂ) (Pi.single · 1) 1)
          (fun _ ↦ ε₀) (fun _ ↦ ε₀) (truncatedDomains Ω (K - m)) K
          (truncatedDomains Ω (K - m) 0 : Set (ι → ZMod (towerSize L N K))) Φ U A ∧
          (fun b ↦ finestAverage L N (m + 1) U b A) = crit Φ ∧
          ∀ x ∉ Set.range (torusBlockCenter L (towerSize L N m)),
            torusBlockIndex L (towerSize L N m) x ∈ domainCoarseSites Ω m →
            levelContourVariable L N m (crit Φ) x = 1 := by
  simp only [IsDomainStepCritical, isDomainMinimiser_truncatedDomains_iff (Nat.sub_le K m)]

open Classical in
variable (L N) in
/-- **The axial gauge of the step on its domain** (CMP 109 (2.3) on the blocks of `Ω_{K-m}`): at a
site of level `m + 1` which is not a block centre and whose block lies in the domain, the averaged
contour variable of `V`; `1` elsewhere. -/
noncomputable def domainContourGauge (Ω : ℕ → Finset (ι → ZMod (towerSize L N K)))
    (m : ℕ) (V : LevelField ι n L N (m + 1)) :
    (ι → ZMod (towerSize L N (m + 1))) → Matrix.specialUnitaryGroup n ℂ :=
  fun x ↦ if torusBlockIndex L (towerSize L N m) x ∈ domainCoarseSites Ω m then
    contourGauge L (towerSize L N m) V x else 1

open Classical in
variable (L N) in
/-- **The critical configuration of the mixed data after the step creating level `m`** (CMP 109
(2.2)–(2.3) on the blocks of the domain, with CMP 99 (1985) 75, (1.13); the `V^{(k)}` of CMP 119
(3.10)): for mixed data `Φ` of the domains truncated after the step with a minimal configuration,
the average `V` on level `m + 1` of a chosen one (`Classical.choose`), put into the axial gauge
of the step on the blocks of `Ω_{K-m}` (`domainContourGauge`). It is critical
(`isDomainStepCritical_domainStepCritical`, `…LargeField.DomainCritical`). The source
defines `V^{(k)}` only on data with a minimal configuration of the region problem on `Ω₀`; the
value `1` is read exactly at the data with none, outside that range. CMP 102b Theorem 1 asserts
the minimiser in the axial gauge unique on the data with (7): at the double-contour average the
value on the links of the window does not depend on the choice
(`domainStepCritical_eq_of_isDomainMinimiser`, `…LargeField.CriticalWindow`). The minimal
configurations and averages are those of the one-step maps `A` (by default the double-contour
average). -/
noncomputable def domainStepCritical (ε₀ : ℝ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N K)))
    (m : ℕ) (Φ : MixedField ι n L N K (truncatedDomains Ω (K - m)))
    (A : (j : ℕ) → LevelField ι n L N (j + 1) → LevelField ι n L N j :=
      fun j (U : LevelField ι n L N (j + 1)) ↦
        torusSpecialUnitaryBlockAverageMap L (towerSize L N j) U) :
    LevelField ι n L N (m + 1) :=
  if h : ∃ U, IsDomainMinimiser (plaquetteDivergence (A := Matrix n n ℂ) (Pi.single · 1) 1)
      (fun _ ↦ ε₀) (fun _ ↦ ε₀) (truncatedDomains Ω (K - m)) (K - m)
      (truncatedDomains Ω (K - m) 0 : Set (ι → ZMod (towerSize L N K))) Φ U A then
    gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1))
      (domainContourGauge L N Ω m fun b ↦ finestAverage L N (m + 1) h.choose b A)
      (fun b ↦ finestAverage L N (m + 1) h.choose b A)
  else 1

/-- **The window of the step on a domain** (CMP 109 (2.9) on the blocks of the domain): the finest
fields whose average `V` on level `m + 1` has `|(1/i) log (V(b) V^{(k)}(b)⁻¹)| < ε₁` on the links `b
≠ b₀(c)` of the blocks in the domain, `V^{(k)}` the critical configuration of the mixed data after
the step (`domainStepCritical` at the threshold `ε₀` of the minimal configurations), all for the
one-step maps `A` (by default the double-contour average). -/
def domainStepWindow (ε₀ ε₁ : ℝ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))) (m : ℕ)
    (A : (j : ℕ) → LevelField ι n L N (j + 1) → LevelField ι n L N j :=
      fun j (U : LevelField ι n L N (j + 1)) ↦
        torusSpecialUnitaryBlockAverageMap L (towerSize L N j) U) :
    Set (LevelField ι n L N K) :=
  {U | ∀ b, torusBlockIndex L (towerSize L N m) b.site ∈ domainCoarseSites Ω m →
    b ∉ Set.range (constrainedLink L N m) →
    ‖Unitary.argSelfAdjoint
      (Matrix.specialUnitaryGroup.toUnitary (finestAverage L N (m + 1) U b A) *
        star (Matrix.specialUnitaryGroup.toUnitary (domainStepCritical L N ε₀ Ω m
          (fun i b' ↦ mixedData (truncatedDomains Ω (K - m)) U i b' A) A b)))‖ < ε₁}

variable (L N) in
/-- **A field of level `m` as mixed data of the whole torus** after `K - m` steps: `W` on the
bonds of level `m`, the retained bonds of the domains `Ω_j = univ` truncated after `K - m` steps.
The other levels retain no bond (`mixedData_truncatedDomains_univ`): the value `1` there is never
read. -/
noncomputable def levelMixedField (m : ℕ) (W : LevelField ι n L N m) :
    MixedField ι n L N K (truncatedDomains (fun _ ↦ univ) (K - m)) :=
  fun i b ↦ if h : (i : ℕ) = m then
    W (cast (congrArg (fun j ↦ LatticeLink (ι → ZMod (towerSize L N j)) ι) h) b.1) else 1

/-- **On the whole torus the mixed data after `K - m` steps are the average on level `m`**
(CMP 99 (1985) 75, (1.13) at `Ω_j = univ`: the retained bonds are the bonds of level `m`), for
every family of one-step maps `A` (by default the double-contour average). -/
theorem mixedData_truncatedDomains_univ {m : ℕ} (hm : m ≤ K) (U : LevelField ι n L N K)
    (A : (j : ℕ) → LevelField ι n L N (j + 1) → LevelField ι n L N j :=
      fun j (U : LevelField ι n L N (j + 1)) ↦
        torusSpecialUnitaryBlockAverageMap L (towerSize L N j) U) :
    (fun i b ↦ mixedData (truncatedDomains (fun _ ↦ univ) (K - m)) U i b A) =
      levelMixedField L N m (fun b ↦ finestAverage L N m U b A) := by
  funext i b
  by_cases h : (i : ℕ) = m
  · obtain ⟨i, hi⟩ := i
    simp only at h
    subst h
    simp [levelMixedField, mixedData]
  · exfalso
    have key : ∀ z, z ∈ levelSites L N K
        (truncatedDomains (fun _ ↦ (univ : Finset (ι → ZMod (towerSize L N K)))) (K - m)) i →
        False := by
      intro z hz
      obtain ⟨x, hx, -⟩ := Finset.mem_image.1 hz
      have hl := (Finset.mem_filter.1 hx).2
      rw [layer_truncatedDomains_univ (by omega)] at hl
      have := i.2
      omega
    exact ((mem_retainedBonds).1 b.2).1.elim (key _) (key _)

/-- **The factor of the step creating level `m` on its domain** (CMP 109 (0.19), (2.1); CMP 122
(1.5)–(1.6)): on the window, the product over the non-centre sites `x` of the blocks in the domain
of `χ(|V(y, x) - 1| < εc) e^{-(1 - Re tr V(y, x))/g²}`, `V` the average on level `m + 1`, `εc` the
gauge-fixing cutoff of the step (`ε_j = g_j p₀(g_j)` in CMP 119 p. 268 and CMP 122 (1.5); the
constant `ε₀` of CMP 109 (0.16)); the averages are those of the one-step maps `A` (by default
the double-contour average). -/
noncomputable def domainStepFactor (ε₀ g εc ε₁ : ℝ)
    (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))) (m : ℕ) (U : LevelField ι n L N K)
    (A : (j : ℕ) → LevelField ι n L N (j + 1) → LevelField ι n L N j :=
      fun j (U : LevelField ι n L N (j + 1)) ↦
        torusSpecialUnitaryBlockAverageMap L (towerSize L N j) U) : ℝ≥0∞ :=
  (domainStepWindow ε₀ ε₁ Ω m A).indicator (fun U ↦ ENNReal.ofReal
    (∏ x ∈ (univ.image (torusBlockCenter L (towerSize L N m)))ᶜ.filter
        (fun x ↦ torusBlockIndex L (towerSize L N m) x ∈ domainCoarseSites Ω m),
      gaugeFixing (g ^ 2) εc ((levelContourVariable L N m
        (fun b ↦ finestAverage L N (m + 1) U b A) x : Matrix.specialUnitaryGroup n ℂ) :
          Matrix n n ℂ))) U

/-- **The small-field measure on domains after `k` steps**: the image under the mixed data of
`e^{-g₀⁻² A(U)} ∏_{K - k ≤ m < K} (factor of the step creating level m) dU`, the step creating
level `m` having coupling `g_j`, `j = K - (m + 1)`, and gauge-fixing cutoff `εc(g_j)`: Bałaban's
`ε_j = g_j p₀(g_j)` at `εc = smallFieldThreshold A₀ p` (CMP 119 (2.4), p. 268; CMP 122 (1.5)),
the constant cutoff of CMP 109 (0.16) at `εc = fun _ ↦ ε₀`. Its windows are around the critical
configurations `domainStepCritical` of the steps (CMP 119 (3.10)), at the threshold `ε₀` of
CMP 102b's minimal configurations (CMP 119 (2.12)). The mixed
data, windows and factors are those of the one-step averaging maps `A`, by default the
double-contour average (0.4). -/
noncomputable def domainSmallFieldMeasure (ε₀ : ℝ) (εc : ℝ → ℝ) (ε₁ : ℝ) (g : ℕ → ℝ)
    (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))) (k : ℕ)
    (A : (j : ℕ) → LevelField ι n L N (j + 1) → LevelField ι n L N j :=
      fun j (U : LevelField ι n L N (j + 1)) ↦
        torusSpecialUnitaryBlockAverageMap L (towerSize L N j) U) :
    Measure (MixedField ι n L N K (truncatedDomains Ω k)) :=
  (((Measure.pi fun _ ↦ specialUnitaryHaar n).withDensity fun U : LevelField ι n L N K ↦
    ENNReal.ofReal (Real.exp (-((g 0 ^ 2)⁻¹ * levelWilsonAction U))) *
      ∏ m ∈ Finset.Ico (K - k) K,
        domainStepFactor ε₀ (g (K - (m + 1))) (εc (g (K - (m + 1)))) ε₁ Ω m U A)).map
    fun U i b ↦ mixedData (truncatedDomains Ω k) U i b A

/-- **The small-field action on domains after `k` steps**: the log-density of the small-field
measure on domains with respect to the product Haar measure of the mixed fields, for the one-step
averaging maps `A` (by default the double-contour average). -/
noncomputable def domainSmallFieldAction (ε₀ : ℝ) (εc : ℝ → ℝ) (ε₁ : ℝ) (g : ℕ → ℝ)
    (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))) (k : ℕ)
    (Φ : MixedField ι n L N K (truncatedDomains Ω k))
    (A : (j : ℕ) → LevelField ι n L N (j + 1) → LevelField ι n L N j :=
      fun j (U : LevelField ι n L N (j + 1)) ↦
        torusSpecialUnitaryBlockAverageMap L (towerSize L N j) U) : EReal :=
  ENNReal.log ((domainSmallFieldMeasure ε₀ εc ε₁ g Ω k A).rnDeriv
    (mixedHaar ι n L N K (truncatedDomains Ω k)) Φ)

end Fields

/-! ### The action on domains -/

section Action

variable {A : Type*} [CStarAlgebra A] {t M L : ℕ} [NeZero t]

/-- **A localisation domain inside a domain**: the sites of the cubes within `w` layers of `X`
(cubes of side `M L^j`) lie in `Ω_j`. -/
def IsDomainInterior (w j : ℕ) (Ω : ℕ → Finset (ι → ZMod t))
    (Xc : Finset (ι → ZMod (cubeCount t M L j))) : Prop :=
  cubeSites (n := t) (M * L ^ j) (cubeCount t M L j)
    (cubeNbhd w (Xc : Set (ι → ZMod (cubeCount t M L j)))) ⊆ (Ω j : Set (ι → ZMod t))

omit [LinearOrder ι] in
theorem isDomainInterior_univ (w j : ℕ) (Xc : Finset (ι → ZMod (cubeCount t M L j))) :
    IsDomainInterior w j (fun _ ↦ (univ : Finset (ι → ZMod t))) Xc := by
  intro x _
  exact Finset.mem_coe.2 (Finset.mem_univ x)

/-- **The coefficient of the Wilson action at layer `j`** (CMP 109 (1.6) after `j` steps):
`g_j⁻² + ∑_{i < j} β_{i+1}(g_i)`. Under (0.20) it is `g₀⁻²` (`layerCoupling_eq_of_flow`). -/
noncomputable def layerCoupling (D : EffectiveActionData ι A t M L) (j : ℕ) : ℝ :=
  (D.coupling j ^ 2)⁻¹ + ∑ i ∈ range j, D.beta (i + 1) (D.coupling i)

omit [DecidableEq ι] [LinearOrder ι] [NeZero t] in
/-- **Under (0.20) the layer coefficient is the bare one**: if
`g_i⁻² = g_{i+1}⁻² + β_{i+1}(g_i)` for `i < j`, then `layerCoupling D j = g₀⁻²`. With β data of
`inductiveClass`, (0.20) only defines `β_{i+1}` at the point `g_i`; it does not pin Bałaban's
flow, whose `β` is (1.20)–(1.22) (Divergences DEF-B (B2)). -/
theorem layerCoupling_eq_of_flow (D : EffectiveActionData ι A t M L) {j : ℕ}
    (h : ∀ i < j, (D.coupling i ^ 2)⁻¹ =
      (D.coupling (i + 1) ^ 2)⁻¹ + D.beta (i + 1) (D.coupling i)) :
    layerCoupling D j = (D.coupling 0 ^ 2)⁻¹ := by
  induction j with
  | zero => simp [layerCoupling]
  | succ j ih =>
    have hj := ih fun i hi ↦ h i (by omega)
    rw [layerCoupling] at hj ⊢
    rw [sum_range_succ]
    linarith [h j (by omega)]

variable (proj : A →L[ℂ] A) (f : unitary A → ℝ)

/-- **The Wilson action with the coupling of the layers** (CMP 119 (2.25), `A(g_k⁻²(·), U)`): the
plaquette energies weighted by `layerCoupling` at the layer of the plaquette after `k` steps (the
largest layer of its corners, `plaquetteLayer`: the plaquettes of `Ω_j ∖ Ω_{j+1}`). -/
noncomputable def layerWilsonAction (D : EffectiveActionData ι A t M L)
    (Ω : ℕ → Finset (ι → ZMod t)) (k : ℕ) (U : LatticeLink (ι → ZMod t) ι → unitary A) : ℝ :=
  ∑ p : LatticePlaquette (ι → ZMod t) ι,
    layerCoupling D (plaquetteLayer (Pi.single · 1) k Ω p) *
      f (plaquetteHolonomy (Pi.single · 1) U p)

/-- **The terms of level `j` inside the domain** `Ω_j`: `∑ E^{(j)}(X)` over the localisation
domains lying with `w` layers of cubes inside `Ω_j`. -/
noncomputable def interiorTermSum (D : EffectiveActionData ι A t M L) (w : ℕ)
    (Ω : ℕ → Finset (ι → ZMod t)) (j : ℕ) (g : ℝ) (P : ConfigPair (ι → ZMod t) ι A) : ℂ :=
  ∑ᶠ (Xc : Finset (ι → ZMod (cubeCount t M L j))) (_ : IsLocalizationDomain _ Xc)
    (_ : IsDomainInterior w j Ω Xc), D.term j Xc g P

/-- **The action on domains** after `k` steps (CMP 119 (2.25)–(2.41) in the form CMP 109 (1.6)):
`-A(g⁻²(·), U) + ∑_{j < k} [E^{(j+1)}_Ω(g_j, U) - E^{(j+1)}_Ω(g_j, 1)]`, the sums over the
localisation domains inside `Ω_{j+1}`. -/
noncomputable def domainAction (D : EffectiveActionData ι A t M L) (w : ℕ)
    (Ω : ℕ → Finset (ι → ZMod t)) (k : ℕ) (U : LatticeLink (ι → ZMod t) ι → unitary A) : ℂ :=
  (-layerWilsonAction f D Ω k U : ℝ) + ∑ j ∈ range k,
    (interiorTermSum D w Ω (j + 1) (D.coupling j) (realPair t L proj (j + 1) U) -
      interiorTermSum D w Ω (j + 1) (D.coupling j) (realPair t L proj (j + 1) 1))

/-- **The large-field cubes of level `j` beside the interior terms**: the cubes within `w` layers of
a cube meeting `Ω_jᶜ`, i.e. outside the `w`-layer interior `Λ_j` of `Ω_j` on which `domainAction`
keeps the terms. This is the large-field region `Z_j = Λ_jᶜ` of CMP 119 (1988) 243, (2.3). -/
def largeFieldCubes (w j : ℕ) (Ω : ℕ → Finset (ι → ZMod t)) :
    Set (ι → ZMod (cubeCount t M L j)) :=
  {c | ¬ IsDomainInterior w j Ω {c}}

/-- **The boundary terms of given large-field regions** after `k` steps (CMP 119 (1988) 243,
(2.40)–(2.41), p. 261): `∑_{j ≤ k} ∑ 𝐁^{(j)}(X)` over the localization domains `X ∈ 𝒟_j` with
`X ∩ Ω_j ≠ ∅` and `X ∩ Z_j ≠ ∅`, for large-field regions `Z_j` given as sets of cubes of
level `j`. -/
noncomputable def boundaryActionOn (B : EffectiveActionData ι A t M L)
    (Ω : ℕ → Finset (ι → ZMod t)) (Z : (j : ℕ) → Set (ι → ZMod (cubeCount t M L j))) (k : ℕ)
    (U : LatticeLink (ι → ZMod t) ι → unitary A) : ℂ :=
  ∑ j ∈ range k, ∑ᶠ (Xc : Finset (ι → ZMod (cubeCount t M L (j + 1))))
    (_ : IsLocalizationDomain _ Xc)
    (_ : (domainSites t M L (j + 1) Xc ∩ (Ω (j + 1) : Set (ι → ZMod t))).Nonempty)
    (_ : ((Xc : Set (ι → ZMod (cubeCount t M L (j + 1)))) ∩ Z (j + 1)).Nonempty),
    B.term (j + 1) Xc (B.coupling j) (realPair t L proj (j + 1) U)

/-- **The boundary terms** after `k` steps (CMP 119 (1988) 243, (2.40)–(2.41)): the boundary terms
of `boundaryActionOn` with the large-field regions `Z_j = largeFieldCubes w j Ω`, the cubes
outside the `w`-layer interior of `Ω_j`. These are the localization domains meeting `Ω_j`
without lying `w` layers inside it (`boundaryAction_eq_sum`), the complement in the domains
meeting `Ω_j` of those of `interiorTermSum`. -/
noncomputable def boundaryAction (B : EffectiveActionData ι A t M L) (w : ℕ)
    (Ω : ℕ → Finset (ι → ZMod t)) (k : ℕ) (U : LatticeLink (ι → ZMod t) ι → unitary A) : ℂ :=
  boundaryActionOn proj B Ω (fun j ↦ largeFieldCubes w j Ω) k U

omit [Fintype ι] [DecidableEq ι] [LinearOrder ι] [NeZero t] [CStarAlgebra A] in
/-- **A domain lies `w` layers inside `Ω_j` iff it meets no large-field cube.** -/
theorem not_isDomainInterior_iff {w j : ℕ} {Ω : ℕ → Finset (ι → ZMod t)}
    {Xc : Finset (ι → ZMod (cubeCount t M L j))} :
    ¬ IsDomainInterior w j Ω Xc ↔
      ((Xc : Set (ι → ZMod (cubeCount t M L j))) ∩ largeFieldCubes w j Ω).Nonempty := by
  constructor
  · intro h
    simp only [IsDomainInterior, Set.not_subset] at h
    obtain ⟨x, ⟨u, hu, hxu⟩, hxΩ⟩ := h
    refine ⟨_, hxu, fun hc ↦ hxΩ (hc ⟨u, hu, ?_⟩)⟩
    simp
  · rintro ⟨c, hcX, hc⟩ hX
    refine hc (le_trans ?_ hX)
    exact cubeSites_mono _ _ (cubeNbhd_mono _ (by simpa using hcX))

omit [LinearOrder ι] [NeZero t] in
/-- **The boundary terms are those of the domains meeting `Ω_j` but not lying `w` layers inside
it.** -/
theorem boundaryAction_eq_sum (B : EffectiveActionData ι A t M L) (w : ℕ)
    (Ω : ℕ → Finset (ι → ZMod t)) (k : ℕ) (U : LatticeLink (ι → ZMod t) ι → unitary A) :
    boundaryAction proj B w Ω k U =
      ∑ j ∈ range k, ∑ᶠ (Xc : Finset (ι → ZMod (cubeCount t M L (j + 1))))
        (_ : IsLocalizationDomain _ Xc) (_ : ¬ IsDomainInterior w (j + 1) Ω Xc)
        (_ : (domainSites t M L (j + 1) Xc ∩ (Ω (j + 1) : Set (ι → ZMod t))).Nonempty),
        B.term (j + 1) Xc (B.coupling j) (realPair t L proj (j + 1) U) := by
  classical
  rw [boundaryAction, boundaryActionOn]
  refine sum_congr rfl fun j _ ↦ finsum_congr fun Xc ↦ finsum_congr fun _ ↦ ?_
  simp only [finsum_eq_if, not_isDomainInterior_iff]
  by_cases h₁ : (domainSites t M L (j + 1) Xc ∩ (Ω (j + 1) : Set (ι → ZMod t))).Nonempty <;>
    by_cases h₂ : ((Xc : Set (ι → ZMod (cubeCount t M L (j + 1)))) ∩
      largeFieldCubes w (j + 1) Ω).Nonempty <;> simp [h₁, h₂]

omit [LinearOrder ι] in
theorem layer_univ (k : ℕ) (x : ι → ZMod t) :
    Multiscale.layer k (fun _ ↦ (univ : Finset (ι → ZMod t))) x = k :=
  Nat.findGreatest_eq (Finset.mem_univ x)

/-- **On the whole torus the action on domains is the effective action** (CMP 109 (1.6)). -/
theorem domainAction_univ (D : EffectiveActionData ι A t M L) (w k : ℕ)
    (U : LatticeLink (ι → ZMod t) ι → unitary A) :
    domainAction proj f D w (fun _ ↦ univ) k U = D.action proj f k U := by
  have hW : layerWilsonAction f D (fun _ ↦ univ) k U =
      layerCoupling D k * EffectiveActionData.plaquetteAction f U := by
    simp only [layerWilsonAction, plaquetteLayer_univ, EffectiveActionData.plaquetteAction,
      mul_sum]
  classical
  have hT : ∀ j g P, interiorTermSum D w (fun _ ↦ univ) j g P = D.termSum j g P := by
    intro j g P
    refine finsum_congr fun Xc ↦ finsum_congr fun _ ↦ ?_
    rw [finsum_eq_if, ite_eq_left (isDomainInterior_univ w j Xc)]
  simp only [domainAction, EffectiveActionData.action, hW, hT, layerCoupling,
    sum_add_distrib]
  push_cast
  rw [sum_neg_distrib, ← sum_mul]
  ring

omit [LinearOrder ι] in
/-- **On the whole torus there are no boundary terms.** -/
theorem boundaryAction_univ (B : EffectiveActionData ι A t M L) (w k : ℕ)
    (U : LatticeLink (ι → ZMod t) ι → unitary A) :
    boundaryAction proj B w (fun _ ↦ univ) k U = 0 := by
  classical
  rw [boundaryAction_eq_sum]
  refine sum_eq_zero fun j _ ↦ ?_
  refine finsum_eq_zero_of_forall_eq_zero fun Xc ↦ ?_
  rw [finsum_eq_if]
  refine ite_eq_right_iff.2 fun _ ↦ ?_
  rw [finsum_eq_if, ite_eq_right (not_not.2 (isDomainInterior_univ w (j + 1) Xc))]


variable (M L) in
/-- **The interior region** `Λ_j` of the domains (T. Bałaban, CMP 119 (1988) 243, (2.3); [CA]
Definition `4.36:def-step-normalisation`, the region `Λ_j` of a label): the sites of the cubes of
level `j` lying with `w` layers of cubes inside `Ω_j`, the complement of the large-field cubes
`Z_j` (`largeFieldCubes`). -/
def interiorRegion (w j : ℕ) (Ω : ℕ → Finset (ι → ZMod t)) : Set (ι → ZMod t) :=
  cubeSites (M * L ^ j) (cubeCount t M L j) (largeFieldCubes (M := M) (L := L) w j Ω)ᶜ

omit [LinearOrder ι] in
/-- **On the whole torus the interior region is the torus.** -/
theorem interiorRegion_univ (w j : ℕ) :
    interiorRegion M L w j (fun _ ↦ (univ : Finset (ι → ZMod t))) = Set.univ := by
  ext x
  simp [interiorRegion, cubeSites, largeFieldCubes, isDomainInterior_univ]

/-! #### Locality of the terms -/

/-- **The links of the staples through a link** `l`: the links of the four-step loops
`stapleWord l.dir ν b` from `l.site`, read by the current `J(U)` at `l` (CMP 109 (1.8)). -/
def stapleLinks (l : LatticeLink (ι → ZMod t) ι) : Set (LatticeLink (ι → ZMod t) ι) :=
  {m | ∃ ν b, m ∈ pathLinks (Pi.single · 1) l.site (stapleWord l.dir ν b)}

omit [LinearOrder ι] [NeZero t] in
/-- **The current reads the staples**: `J(U)` at `l` depends only on `U` on `stapleLinks l`. -/
theorem current_congr (ξ : ℝ) {U U' : LatticeLink (ι → ZMod t) ι → unitary A}
    {l : LatticeLink (ι → ZMod t) ι} (h : ∀ m ∈ stapleLinks l, U m = U' m) :
    current (Pi.single · 1) proj ξ U l = current (Pi.single · 1) proj ξ U' l := by
  simp only [current]
  congr 1
  refine Finset.sum_congr rfl fun ν _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
  rw [pathHolonomy_congr fun m hm ↦ h m ⟨ν, b, hm⟩]

omit [LinearOrder ι] [NeZero t] in
/-- **A local term reads the field near its domain** (CMP 109 (1.7), (1.9)): if `D` is local at
level `j`, the term of `X` at the real pair of `U` depends only on `U` on the links meeting the
sites of `X` and on the staples through them. This is the locality of the interaction terms
`V(Y)` of the bracket (register row W118-2) for the terms of `domainAction` and
`boundaryAction`. -/
theorem term_realPair_congr {D : EffectiveActionData ι A t M L} {j : ℕ} (hD : D.IsLocalAt j)
    (Xc : Finset (ι → ZMod (cubeCount t M L j))) (g : ℝ)
    {U U' : LatticeLink (ι → ZMod t) ι → unitary A}
    (h : ∀ l, l.Meets (Pi.single · 1) (domainSites t M L j Xc) →
      U l = U' l ∧ ∀ m ∈ stapleLinks l, U m = U' m) :
    D.term j Xc g (realPair t L proj j U) = D.term j Xc g (realPair t L proj j U') :=
  hD Xc g _ _ fun l hl ↦ ⟨by simp [realPair, (h l hl).1],
    current_congr proj (levelSpacing L j) (h l hl).2⟩

end Action

/-! ### The boundary class -/

section Class

variable {A : Type*} [CStarAlgebra A] {t M L : ℕ} [NeZero t]

/-- **The class of the boundary terms** (CMP 119 (2.41)–(2.42)) at step `k`: at every level
`1 ≤ j ≤ k` the terms are local, analytic on the domains `𝒰_j(X)`, `C^∞` in the coupling, bounded by
`B₀ exp (-κ d_j(X))` and gauge invariant; unlike the terms of `inductiveClass` they are not
lattice symmetric. -/
def boundaryClass (G : Subgroup (unitary A)) (hG : IsClosed (G : Set (unitary A)))
    (𝒰 : (j : ℕ) → Finset (ι → ZMod (cubeCount t M L j)) → Set (ConfigPair (ι → ZMod t) ι A))
    (κ B₀ γ : ℝ) (k : ℕ) : Set (EffectiveActionData ι A t M L) :=
  {B | ∀ j, 1 ≤ j → j ≤ k → B.IsLocalAt j ∧ B.IsAnalyticAt G hG 𝒰 γ j ∧ B.IsSmoothAt 𝒰 γ j ∧
    B.IsBoundedAt 𝒰 κ B₀ γ j ∧ B.IsGaugeInvariantAt G hG 𝒰 γ j}

/-- **The class of the `𝐑`-made terms** (T. Bałaban, CMP 119 (1988) 243, (2.30)–(2.31), p. 260)
at step `k`, for the domains `Ω` with the width `w` and the run of `D`: at every level
`1 ≤ j ≤ k` the terms `𝐑^{(j)}(X)` are local, analytic on `𝒰_j(X)` and gauge invariant (the
properties (i)–(iii) after (2.27)), bounded by `g^{κ_R} e^{-κ d_j(X)}` ((2.31),
`RemainderTerms.IsBoundedAt`), and vanish unless `X` lies in `Λ_j^{∼-1}`, the interior region
with one layer of its cubes removed (the summation domains of (2.30): `cellInterior` with the
cells the `M`-cubes, `R = 1`). -/
def remainderClass (G : Subgroup (unitary A)) (hG : IsClosed (G : Set (unitary A)))
    (𝒰 : (j : ℕ) → Finset (ι → ZMod (cubeCount t M L j)) → Set (ConfigPair (ι → ZMod t) ι A))
    (κR κ γ : ℝ) (k w : ℕ) (Ω : ℕ → Finset (ι → ZMod t)) (D : EffectiveActionData ι A t M L) :
    Set (RemainderTerms ι A t M L) :=
  {Rm | ∀ j, 1 ≤ j → j ≤ k → (D.withTerm Rm).IsLocalAt j ∧
    (D.withTerm Rm).IsAnalyticAt G hG 𝒰 γ j ∧ (D.withTerm Rm).IsGaugeInvariantAt G hG 𝒰 γ j ∧
    Rm.IsBoundedAt 𝒰 κR κ γ j ∧ ∀ Xc, ¬ domainSites t M L j Xc ⊆
      cellInterior t M L (fun _ ↦ 1) j (interiorRegion M L w j Ω) → Rm j Xc = 0}

omit [LinearOrder ι] in
/-- **The class of the `𝐑`-made terms is not empty**: it contains the empty family. -/
theorem zero_mem_remainderClass (G : Subgroup (unitary A)) (hG : IsClosed (G : Set (unitary A)))
    (𝒰 : (j : ℕ) → Finset (ι → ZMod (cubeCount t M L j)) → Set (ConfigPair (ι → ZMod t) ι A))
    (κR κ γ : ℝ) (k w : ℕ) (Ω : ℕ → Finset (ι → ZMod t)) (D : EffectiveActionData ι A t M L) :
    (0 : RemainderTerms ι A t M L) ∈ remainderClass G hG 𝒰 κR κ γ k w Ω D :=
  fun j _ _ ↦ ⟨fun _ _ _ _ _ ↦ rfl, fun _ _ _ _ ↦ isAnalyticOnPairs_const 0 _,
    fun _ _ _ _ _ _ _ _ ↦ rfl, RemainderTerms.isBoundedAt_zero 𝒰 κR κ γ j, fun _ _ ↦ rfl⟩

end Class

/-! ### The statement -/

section Statement

variable [Nonempty n]

/-- **The printed constant of the small-field step on domains** after `k` steps ([CA]
(4.36:eq-label-energy-a), the constant of T. Bałaban, CMP 119 (1988) (2.23), with
(4.36:eq-step-normalisation-1)–(-2); [CA]'s `E_k[𝒮] = E - ∑_{j<k} E^{(j)}(Ω_{j+1}, Λ_{j+1})`
enters the density as `-E_k[𝒮]`, and the measure here is not divided by `e^{E}`):
`∑_{j<k} E^{(j)}(Ω_{j+1}, Λ_{j+1})` with the normalisations
of the gauge-fixing factors restored (`stepConstant`; the factors of `domainStepFactor` are not
divided by `z_j`), `Λ_j` the interior region (`interiorRegion`), the cells of `Λ⁰` the `M`-cubes
of which `Z_j` is a union, `du` the Haar probability of `SU(n)` and `dX` the Lebesgue measure of
`(𝔤, ⟨X, Y⟩ = tr XY)`, `tr` the normalised trace (`Matrix.tracelessVolume`; `stepConstant` reads
it through `log σ_n + ν_𝔤` only, `stepConstant_smul`), for a pointing `E` of the terms of `D` and
the `𝐑`-made terms `Rm`. -/
noncomputable def domainConstant {L N K M : ℕ}
    (D : EffectiveActionData ι (Matrix n n ℂ) (towerSize L N K) M L)
    (E : PointedTerms ι (Matrix n n ℂ) L N K M)
    (Rm : RemainderTerms ι (Matrix n n ℂ) (towerSize L N K) M L) (w : ℕ)
    (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))) (k : ℕ) : ℝ :=
  ∑ j ∈ range k, stepConstant (specialUnitaryHaar n) (Matrix.tracelessVolume n) D E Rm
    (fun _ ↦ 1) j
    (Ω (j + 1) : Set (ι → ZMod (towerSize L N K))) (interiorRegion M L w (j + 1) Ω)

end Statement

end LatticeGauge.LargeField

namespace LatticeGauge

open LargeField

/-! ### The small-field sequence on the torus (CMP 109 (0.17)–(0.19)) -/

section Sequence

variable {ι n : Type*} [Fintype ι] [DecidableEq ι] [LinearOrder ι] [Fintype n] [DecidableEq n]
  {L N : ℕ} [NeZero L] [NeZero N]

variable (L N) in
/-- **The window** `χ_k` (CMP 109 (2.9)) of the step from level `m + 1` of the tower with finest
level `K`: the fields `V` with `|(1/i) log (V(b) V^{(k)}(b)⁻¹)| < ε₁` on the links `b ≠ b₀(c)`,
`V^{(k)}` the critical configuration of the coarse field `T V`: `domainStepCritical` of the whole
torus at the threshold `ε₀`, at the mixed data `T V`
(`levelMixedField`), for the one-step maps `T` (by default the double-contour average (0.4); at
[CA]'s `𝓜`, `torusSpecialUnitaryExtendedBlockAverageMap`). At the default it is the window
`domainStepWindow` of the domains `Ω_j = univ` read on level `m + 1`
(`finestAverage_mem_smallFieldWindow_iff`). -/
def smallFieldWindow (ε₀ ε₁ : ℝ) (K m : ℕ)
    (T : (j : ℕ) → LevelField ι n L N (j + 1) → LevelField ι n L N j :=
      fun j (U : LevelField ι n L N (j + 1)) ↦
        torusSpecialUnitaryBlockAverageMap L (towerSize L N j) U) :
    Set (LevelField ι n L N (m + 1)) :=
  {V | ∀ b, b ∉ Set.range (constrainedLink L N m) →
    ‖Unitary.argSelfAdjoint (Matrix.specialUnitaryGroup.toUnitary (V b) *
      star (Matrix.specialUnitaryGroup.toUnitary ((domainStepCritical L N ε₀
        (fun _ ↦ (univ : Finset (ι → ZMod (towerSize L N K)))) m
        (levelMixedField L N m (T m V)) T) b)))‖ < ε₁}

variable (L N) in
/-- **The small-field sequence** (CMP 109 (0.17)–(0.19)) on the tower with finest level `K`: on the
finest level the bare action `A_0 = -g₀⁻² A(U)`; for `m < K` the action on level `m` is the
small-field step of the action on level `m + 1` with coupling `g_k`, `k = K - (m + 1)`, and the
window `smallFieldWindow` of `ε₁` around the critical configurations of the whole torus; the
step of level `m` is the image under the one-step map `T m` on the domain `Dom m` (by default the
double-contour average (0.4) on its domain, CMP 109 (0.13); [CA]'s (1.5:eq-block-average-3) at
`T = 𝓜`, `Dom = univ`). -/
def IsSmallFieldSequence (ν : Measure (Matrix.specialUnitaryGroup n ℂ)) (ε₀ ε₁ : ℝ)
    (g : ℕ → ℝ) (K : ℕ) (A : (m : ℕ) → LevelField ι n L N m → EReal)
    (Dom : (j : ℕ) → Set (LevelField ι n L N (j + 1)) :=
      fun j ↦ {U : LevelField ι n L N (j + 1) |
        U ∈ torusSpecialUnitaryBlockAverageDomain L (towerSize L N j)})
    (T : (j : ℕ) → LevelField ι n L N (j + 1) → LevelField ι n L N j :=
      fun j (U : LevelField ι n L N (j + 1)) ↦
        torusSpecialUnitaryBlockAverageMap L (towerSize L N j) U) : Prop :=
  (A K = fun U ↦ ((-((g 0 ^ 2)⁻¹ * levelWilsonAction U) : ℝ) : EReal)) ∧
  ∀ m < K, A m = smallFieldStep L N ν (g (K - (m + 1))) ε₀ m
    (smallFieldWindow L N ε₀ ε₁ K m T) (A (m + 1)) (Dom m) (T m)

variable (L N) in
/-- **The small-field sequence**, by recursion from the finest level, for the one-step maps `T` on
the domains `Dom` (by default the double-contour average (0.4) on its domain). -/
noncomputable def smallFieldSequence (ν : Measure (Matrix.specialUnitaryGroup n ℂ))
    (ε₀ ε₁ : ℝ) (g : ℕ → ℝ) (K : ℕ) (m : ℕ)
    (Dom : (j : ℕ) → Set (LevelField ι n L N (j + 1)) :=
      fun j ↦ {U : LevelField ι n L N (j + 1) |
        U ∈ torusSpecialUnitaryBlockAverageDomain L (towerSize L N j)})
    (T : (j : ℕ) → LevelField ι n L N (j + 1) → LevelField ι n L N j :=
      fun j (U : LevelField ι n L N (j + 1)) ↦
        torusSpecialUnitaryBlockAverageMap L (towerSize L N j) U) :
    LevelField ι n L N m → EReal :=
  if K ≤ m then fun U ↦ ((-((g 0 ^ 2)⁻¹ * levelWilsonAction U) : ℝ) : EReal)
  else smallFieldStep L N ν (g (K - (m + 1))) ε₀ m (smallFieldWindow L N ε₀ ε₁ K m T)
    (smallFieldSequence ν ε₀ ε₁ g K (m + 1) Dom T) (Dom m) (T m)
termination_by K - m

/-- **The small-field sequence exists.** -/
theorem isSmallFieldSequence_smallFieldSequence (ν : Measure (Matrix.specialUnitaryGroup n ℂ))
    (ε₀ ε₁ : ℝ) (g : ℕ → ℝ) (K : ℕ)
    (Dom : (j : ℕ) → Set (LevelField ι n L N (j + 1)) :=
      fun j ↦ {U : LevelField ι n L N (j + 1) |
        U ∈ torusSpecialUnitaryBlockAverageDomain L (towerSize L N j)})
    (T : (j : ℕ) → LevelField ι n L N (j + 1) → LevelField ι n L N j :=
      fun j (U : LevelField ι n L N (j + 1)) ↦
        torusSpecialUnitaryBlockAverageMap L (towerSize L N j) U) :
    IsSmallFieldSequence L N ν ε₀ ε₁ g K
      (fun m ↦ smallFieldSequence (ι := ι) L N ν ε₀ ε₁ g K m Dom T) Dom T := by
  refine ⟨?_, fun m hm ↦ ?_⟩
  · beta_reduce
    rw [smallFieldSequence, ite_eq_left le_rfl]
  · beta_reduce
    rw [smallFieldSequence, ite_eq_right (not_le.2 hm)]

/-- **The small-field sequence is unique**: two sequences with the same couplings agree on every
level up to the finest. -/
theorem IsSmallFieldSequence.eq {ν : Measure (Matrix.specialUnitaryGroup n ℂ)} {ε₀ ε₁ : ℝ}
    {g : ℕ → ℝ} {K : ℕ} {A A' : (m : ℕ) → LevelField ι n L N m → EReal}
    {Dom : (j : ℕ) → Set (LevelField ι n L N (j + 1))}
    {T : (j : ℕ) → LevelField ι n L N (j + 1) → LevelField ι n L N j}
    (hA : IsSmallFieldSequence L N ν ε₀ ε₁ g K A Dom T)
    (hA' : IsSmallFieldSequence L N ν ε₀ ε₁ g K A' Dom T) {m : ℕ} (hm : m ≤ K) :
    A m = A' m := by
  obtain ⟨j, rfl⟩ : ∃ j, m = K - j := ⟨K - m, by omega⟩
  induction j with
  | zero => rw [Nat.sub_zero, hA.1, hA'.1]
  | succ j ih =>
    rcases Nat.lt_or_ge j K with hj | hj
    · have hlt : K - (j + 1) < K := by omega
      have e : K - (j + 1) + 1 = K - j := by omega
      rw [hA.2 _ hlt, hA'.2 _ hlt]
      congr 1
      have := ih (by omega)
      rw [← e] at this
      exact this
    · have e : K - (j + 1) = K - j := by omega
      rw [e]
      exact ih (by omega)

end Sequence

end LatticeGauge
