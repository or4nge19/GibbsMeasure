/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.BalabanRepresentationOfAt
public import GibbsMeasure.Model.LatticeGauge.LargeField.CellBackground
public import GibbsMeasure.Model.LatticeGauge.LargeField.NestedMinimumExtended

/-!
# The steps of [CA]'s block average are critical on the whole torus, along the order of choice

The step-criticality clause of `IsBalabanRepresentationOfAt` (and of `IsBalabanRepresentationOf`,
the same clause) reads the one-step maps `T`, the small-field threshold `𝔭.ε₀` and the torus
`(ℤ/2L^p)⁴` only: for every `m < p` the critical configuration `domainStepCritical` of the step
creating level `m`, on the domain sequence `Ω_j = (ℤ/2L^p)⁴`, is critical
(`IsDomainStepCritical`, CMP 109 (2.2)–(2.3) on the whole torus). At [CA]'s extended block average
`𝓜` (`torusSpecialUnitaryExtendedBlockAverageMap`, [CA] I:L808–842) the clause holds far enough
along the order of choice, with no hypothesis on the run, the torus or the level:

* `eventuallyChosen_isDomainStepCritical_extended`: along `EventuallyChosen`, at the tolerances
  `𝔭.rBary`, `𝔭.εBary`, for every threshold `ω`, every class bound `ε₀`, every torus and every
  step `m < p` (`eventually_isDomainStepCritical_extended` on the domain sequence of the whole
  torus, composed by `EventuallyChosen.of_forall_pos_eventually_rBary_εBary`);
* `eventuallyChosenAt_isDomainStepCritical_extended`: the clause in the form of
  `IsBalabanRepresentationOfAt` along `EventuallyChosenAt`, at the threshold
  `ω_M(L) = thresholdOfTolerance (Fin 4) (Fin N) L 𝔭.εBary` and the class bound `𝔭.ε₀`
  (`EventuallyChosenAt.of_eventuallyChosen`);
* `eventuallyChosenAt_exists_isDomainMinimiser_one_extended`: the clause is not vacuous there: its
  premise holds at the mixed data of the flat field (a minimiser of the region problem,
  `one_mem_domainRegularSet`), so it returns a minimiser whose average is the critical
  configuration of those data (constant data);
* `eventuallyChosenAt_exists_isDomainMinimiser_gaugeTransform_one_extended`: the same at the
  mixed data of every pure gauge `u · 1` (`isDomainMinimiser_gaugeTransform_one`, for all
  one-step maps): zero curvature, and the data are a gauge transform of the flat data (data
  different from the flat data when `u ∘ towerLift L 2 p m` is non-constant; read off from
  `eventually_torusSpecialUnitaryExtendedBlockAverageMap_gaugeTransform_uniform`,
  `eventually_torusSpecialUnitaryExtendedBlockAverageMap_one` and
  `finestAverage_gaugeTransform_of_covariant`, not composed here). This witness is gauge-trivial:
  a witness of the clause at CURVED data is owed.

The clause reads neither the run `x`, the data `D`, the coupling `g₀` nor the class constant `εᵥ`;
it is chosen right after `L` (the tolerances are formalization data absent from [CA]). For
`N ≥ 3` the carrier's `𝓜` uses the principal logarithm in its branch (b), not [CA]'s intrinsic
one (DEF-AVERAGE-BRANCH); the clause is stated at the carrier's map, the map of the leaves.
-/

@[expose] public section

open Filter Topology Finset
open scoped Matrix.Norms.L2Operator

namespace LatticeGauge

namespace LargeField

/-- **The critical configurations of [CA]'s block average are critical on the whole torus, far
enough along the order of choice** (CMP 109 (2.2)–(2.3) on the whole torus, J2; the extended map `𝓜`
of [CA] I:L808–842, `torusSpecialUnitaryExtendedBlockAverageMap`, at the tolerances `𝔭.rBary`,
`𝔭.εBary`): far enough along the order (`EventuallyChosen`), for `L > 0`, every threshold `ω`,
every class bound `ε₀`, every torus `(ℤ/2L^p)⁴` and every step `m < p`, the critical
configuration `domainStepCritical` of `𝓜` on the domain sequence `Ω_j = (ℤ/2L^p)⁴` is critical for
`𝓜` (`IsDomainStepCritical`). Proof: `eventually_isDomainStepCritical_extended` (uniform in the
threshold, the depth, the domain sequence, `ε₀` and the step) at the domain sequence of the whole
torus, then `EventuallyChosen.of_forall_pos_eventually_rBary_εBary`. -/
theorem eventuallyChosen_isDomainStepCritical_extended (N : ℕ) :
    EventuallyChosen fun L 𝔭 _ ↦ ∀ [NeZero L] (ω ε₀ : ℝ) (p m : ℕ), m < p →
      IsDomainStepCritical ε₀ (fun _ ↦ (univ : Finset (Fin 4 → ZMod (towerSize L 2 p)))) m
        (fun Φ ↦ domainStepCritical L 2 (n := Fin N) ε₀ (fun _ ↦ univ) m Φ
          fun j (U : LevelField (Fin 4) (Fin N) L 2 (j + 1)) ↦
            torusSpecialUnitaryExtendedBlockAverageMap 𝔭.rBary 𝔭.εBary ω L (towerSize L 2 j) U)
        fun j (U : LevelField (Fin 4) (Fin N) L 2 (j + 1)) ↦
          torusSpecialUnitaryExtendedBlockAverageMap 𝔭.rBary 𝔭.εBary ω L (towerSize L 2 j) U := by
  have key : ∀ L : ℕ, 0 < L → ∀ᶠ rB in 𝓝[>] (0 : ℝ), ∀ᶠ εB in 𝓝[>] (0 : ℝ),
      ∀ [NeZero L] (ω ε₀ : ℝ) (p m : ℕ), m < p →
      IsDomainStepCritical ε₀ (fun _ ↦ (univ : Finset (Fin 4 → ZMod (towerSize L 2 p)))) m
        (fun Φ ↦ domainStepCritical L 2 (n := Fin N) ε₀ (fun _ ↦ univ) m Φ
          fun j (U : LevelField (Fin 4) (Fin N) L 2 (j + 1)) ↦
            torusSpecialUnitaryExtendedBlockAverageMap rB εB ω L (towerSize L 2 j) U)
        fun j (U : LevelField (Fin 4) (Fin N) L 2 (j + 1)) ↦
          torusSpecialUnitaryExtendedBlockAverageMap rB εB ω L (towerSize L 2 j) U := by
    intro L hL
    have : NeZero L := ⟨hL.ne'⟩
    filter_upwards [eventually_isDomainStepCritical_extended (ι := Fin 4) (n := Fin N) (L := L)
      (N := 2)] with rB h
    filter_upwards [h] with εB h _ ω ε₀ p m hm
    exact h ω p 1 0 (fun _ ↦ univ)
      ⟨fun _ _ ↦ subset_univ _, fun _ _ _ y _ _ ↦ mem_univ y,
        fun _ _ x hx ↦ absurd (mem_univ x) hx⟩ ε₀ m hm
  have h := EventuallyChosen.of_forall_pos_eventually_rBary_εBary key
  exact h

/-- **The step-criticality clause of `IsBalabanRepresentationOfAt`, far enough along the order
with the class constant** (CMP 109 (2.2)–(2.3) on the whole torus, J2): far enough along the
order of choice with the class constant `εᵥ` (`EventuallyChosenAt`), for `L > 0`, at the one-step
maps `T` of [CA]'s run (the extended map `𝓜` of [CA] I:L808–842 at the tolerances `𝔭.rBary`,
`𝔭.εBary` and the threshold `ω_M(L) = thresholdOfTolerance (Fin 4) (Fin N) L 𝔭.εBary`, the maps
of the leaves) and the small-field threshold `𝔭.ε₀`, on every torus `(ℤ/2L^p)⁴` and at every step
`m < p` the critical configuration of the step on the whole torus is critical
(`IsDomainStepCritical 𝔭.ε₀ … T`). This is the first conjunct of the level-`k` clause of
`IsBalabanRepresentationOfAt N L 𝔭 εᵥ γ g₀ x D Dom T` with none of its hypotheses (on `k`, the run
`x` and the volume floor of `p`), for every `x`, `D`, `Dom` and `g₀`; it reads neither `εᵥ` nor
`γ`. The instance at `ω_M(L)`, `𝔭.ε₀` of `eventuallyChosen_isDomainStepCritical_extended`
(`EventuallyChosenAt.of_eventuallyChosen`). -/
theorem eventuallyChosenAt_isDomainStepCritical_extended (N : ℕ) :
    EventuallyChosenAt fun L 𝔭 _ _ ↦ ∀ [NeZero L],
      let T : (j : ℕ) → LevelField (Fin 4) (Fin N) L 2 (j + 1) → LevelField (Fin 4) (Fin N) L 2 j :=
        fun j (U : LevelField (Fin 4) (Fin N) L 2 (j + 1)) ↦
          torusSpecialUnitaryExtendedBlockAverageMap 𝔭.rBary 𝔭.εBary
            (thresholdOfTolerance (Fin 4) (Fin N) L 𝔭.εBary) L (towerSize L 2 j) U
      ∀ p m : ℕ, m < p →
        IsDomainStepCritical 𝔭.ε₀ (fun _ ↦ (univ : Finset (Fin 4 → ZMod (towerSize L 2 p)))) m
          (fun Φ ↦ domainStepCritical L 2 (n := Fin N) 𝔭.ε₀ (fun _ ↦ univ) m Φ T) T := by
  refine (EventuallyChosenAt.of_eventuallyChosen
    (eventuallyChosen_isDomainStepCritical_extended N)).mono fun L 𝔭 _ _ h ↦ ?_
  intro _ T p m hm
  exact h (thresholdOfTolerance (Fin 4) (Fin N) L 𝔭.εBary) 𝔭.ε₀ p m hm

/-- **The step-criticality clause is not vacuous at the leaf's maps** (witness of
`eventuallyChosenAt_isDomainStepCritical_extended`): far enough along the order of choice with the
class constant, for `L > 0`, at the one-step maps `T` of [CA]'s run (the extended map at the
tolerances `𝔭.rBary`, `𝔭.εBary` and the threshold `ω_M(L) = thresholdOfTolerance (Fin 4) (Fin N) L
𝔭.εBary`), on every torus `(ℤ/2L^p)⁴` and at every step `m < p`, the mixed data of the flat field
have a minimiser of the region problem of the step (the premise of `IsDomainStepCritical`: the
flat field, in the small-field class at the class bound `𝔭.ε₀ > 0`, `one_mem_domainRegularSet`,
with action `0`), and the clause returns a minimiser `U` whose `T`-average on level `m + 1` is the
critical configuration `domainStepCritical` of those data. The data are constant (the flat
field); the pure gauges give a gauge transform of the flat data, of zero curvature (data
different from the flat data when `u ∘ towerLift L 2 p m` is non-constant;
`eventuallyChosenAt_exists_isDomainMinimiser_gaugeTransform_one_extended`). `N > 0` gives a
colour. -/
theorem eventuallyChosenAt_exists_isDomainMinimiser_one_extended (N : ℕ) (hN : 0 < N) :
    EventuallyChosenAt fun L 𝔭 _ _ ↦ ∀ [NeZero L],
      let T : (j : ℕ) → LevelField (Fin 4) (Fin N) L 2 (j + 1) → LevelField (Fin 4) (Fin N) L 2 j :=
        fun j (U : LevelField (Fin 4) (Fin N) L 2 (j + 1)) ↦
          torusSpecialUnitaryExtendedBlockAverageMap 𝔭.rBary 𝔭.εBary
            (thresholdOfTolerance (Fin 4) (Fin N) L 𝔭.εBary) L (towerSize L 2 j) U
      ∀ p m : ℕ, m < p →
        let Ω : ℕ → Finset (Fin 4 → ZMod (towerSize L 2 p)) :=
          truncatedDomains (fun _ ↦ univ) (p - m)
        ∃ U, IsDomainMinimiser (plaquetteDivergence (A := Matrix (Fin N) (Fin N) ℂ)
            (Pi.single · 1) 1) (fun _ ↦ 𝔭.ε₀) (fun _ ↦ 𝔭.ε₀) Ω (p - m)
            (Ω 0 : Set (Fin 4 → ZMod (towerSize L 2 p))) (fun i b ↦ mixedData Ω 1 i b T) U T ∧
          (fun b ↦ finestAverage L 2 (m + 1) U b T) =
            domainStepCritical L 2 (n := Fin N) 𝔭.ε₀ (fun _ ↦ univ) m
              (fun i b ↦ mixedData Ω 1 i b T) T := by
  have : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  refine ((EventuallyChosenAt.of_eventuallyChosen EventuallyChosen.basic).and
    (eventuallyChosenAt_isDomainStepCritical_extended N)).mono fun L 𝔭 _ _ h ↦ ?_
  intro _ T p m hm Ω
  have hε₀ : 0 < 𝔭.ε₀ := h.1.2.2.2.2.2.1
  have hmin : IsDomainMinimiser (plaquetteDivergence (A := Matrix (Fin N) (Fin N) ℂ)
      (Pi.single · 1) 1) (fun _ ↦ 𝔭.ε₀) (fun _ ↦ 𝔭.ε₀) Ω (p - m)
      (Ω 0 : Set (Fin 4 → ZMod (towerSize L 2 p))) (fun i b ↦ mixedData Ω 1 i b T)
      (1 : LevelField (Fin 4) (Fin N) L 2 p) T := by
    refine ⟨?_, rfl, fun U' _ _ ↦ ?_⟩
    · rw [Set.mem_preimage, toUnitaryLevelField_one]
      exact one_mem_domainRegularSet _ (fun l ↦ plaquetteDivergence_one _ 1 l) (NeZero.pos L)
        Ω (p - m) _ (fun _ _ ↦ hε₀) (fun _ _ ↦ hε₀)
    · rw [domainWilsonAction_one]
      exact domainWilsonAction_nonneg _ U'
  obtain ⟨U, hU, hav, -⟩ := h.2 p m hm _ ⟨1, hmin⟩
  exact ⟨U, hU, hav⟩

/-- **A pure gauge minimises the region problem at its own mixed data** (the pure-gauge form of
`isDomainMinimiser_one`; at `S = D⋆ ∂U` and the whole torus, the premise of `IsDomainStepCritical`,
CMP 109 (2.2)–(2.3), at the data of a pure gauge): for every link observable `S` vanishing at the
flat field with gauge invariant norm (Bałaban's `D⋆ ∂U`: `plaquetteDivergence_one`,
`norm_plaquetteDivergence_gaugeTransform`), thresholds `ε`, `εl` positive on the layers `j ≤ k`,
every region `X`, all one-step maps `A` and every gauge function `u` on the finest torus, the pure
gauge `u · 1` (a gauge transform of the flat field; its plaquette holonomies are `1`: zero
curvature) is a minimiser on the domain for its own mixed data: it lies in the small-field class
(`gaugeTransform_mem_preimage_domainRegularSet_iff`, `one_mem_domainRegularSet`) and its action
is `0`, the least value (`domainWilsonAction_gaugeTransform`, `domainWilsonAction_one`). -/
theorem isDomainMinimiser_gaugeTransform_one {ι n : Type*} [Fintype ι] [LinearOrder ι]
    [Fintype n] [DecidableEq n] [Nonempty n] {L N K : ℕ} [NeZero L] [NeZero N]
    {S : (LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary (Matrix n n ℂ)) →
      LatticeLink (ι → ZMod (towerSize L N K)) ι → Matrix n n ℂ} (hS : ∀ l, S 1 l = 0)
    (hSu : ∀ (u : (ι → ZMod (towerSize L N K)) → unitary (Matrix n n ℂ)) U l,
      ‖S (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u U) l‖ =
        ‖S U l‖)
    {ε εl : ℕ → ℝ} (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))) (k : ℕ)
    (X : Set (ι → ZMod (towerSize L N K))) (hε : ∀ j ≤ k, 0 < ε j) (hεl : ∀ j ≤ k, 0 < εl j)
    (A : (j : ℕ) → LevelField ι n L N (j + 1) → LevelField ι n L N j)
    (u : (ι → ZMod (towerSize L N K)) → Matrix.specialUnitaryGroup n ℂ) :
    IsDomainMinimiser S ε εl Ω k X
      (fun i b ↦ mixedData Ω (gaugeTransform LatticeLink.site
        (LatticeLink.target (Pi.single · 1)) u (1 : LevelField ι n L N K)) i b A)
      (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u
        (1 : LevelField ι n L N K)) A := by
  refine ⟨(gaugeTransform_mem_preimage_domainRegularSet_iff hSu u 1).2 ?_, rfl,
    fun U' _ _ ↦ ?_⟩
  · rw [Set.mem_preimage, toUnitaryLevelField_one]
    exact one_mem_domainRegularSet _ hS (NeZero.pos L) Ω k X hε hεl
  · rw [domainWilsonAction_gaugeTransform, domainWilsonAction_one]
    exact domainWilsonAction_nonneg _ U'

/-- **The step-criticality clause at the leaf's maps, at the data of every pure gauge** (witness of
`eventuallyChosenAt_isDomainStepCritical_extended` at the pure gauges): far enough along the
order of choice with the class constant, for `L > 0`, at the one-step maps `T` of [CA]'s run (as
in `eventuallyChosenAt_exists_isDomainMinimiser_one_extended`), on every torus `(ℤ/2L^p)⁴`, at
every step `m < p` and for every gauge function `u`, the mixed data of the pure gauge `u · 1`
have a minimiser of the region problem (`isDomainMinimiser_gaugeTransform_one`), and the clause
returns a minimiser `U` whose `T`-average on level `m + 1` is the critical configuration
`domainStepCritical` of those data. The data are a gauge transform of the flat data (data
different from the flat data when `u ∘ towerLift L 2 p m` is non-constant); their curvature is
zero, so this witness is gauge-trivial and a witness at curved data is owed. `N > 0` gives a
colour. -/
theorem eventuallyChosenAt_exists_isDomainMinimiser_gaugeTransform_one_extended (N : ℕ)
    (hN : 0 < N) :
    EventuallyChosenAt fun L 𝔭 _ _ ↦ ∀ [NeZero L],
      let T : (j : ℕ) → LevelField (Fin 4) (Fin N) L 2 (j + 1) → LevelField (Fin 4) (Fin N) L 2 j :=
        fun j (U : LevelField (Fin 4) (Fin N) L 2 (j + 1)) ↦
          torusSpecialUnitaryExtendedBlockAverageMap 𝔭.rBary 𝔭.εBary
            (thresholdOfTolerance (Fin 4) (Fin N) L 𝔭.εBary) L (towerSize L 2 j) U
      ∀ p m : ℕ, m < p →
        let Ω : ℕ → Finset (Fin 4 → ZMod (towerSize L 2 p)) :=
          truncatedDomains (fun _ ↦ univ) (p - m)
        ∀ u : (Fin 4 → ZMod (towerSize L 2 p)) → Matrix.specialUnitaryGroup (Fin N) ℂ,
        ∃ U, IsDomainMinimiser (plaquetteDivergence (A := Matrix (Fin N) (Fin N) ℂ)
            (Pi.single · 1) 1) (fun _ ↦ 𝔭.ε₀) (fun _ ↦ 𝔭.ε₀) Ω (p - m)
            (Ω 0 : Set (Fin 4 → ZMod (towerSize L 2 p)))
            (fun i b ↦ mixedData Ω (gaugeTransform LatticeLink.site
              (LatticeLink.target (Pi.single · 1)) u 1) i b T) U T ∧
          (fun b ↦ finestAverage L 2 (m + 1) U b T) =
            domainStepCritical L 2 (n := Fin N) 𝔭.ε₀ (fun _ ↦ univ) m
              (fun i b ↦ mixedData Ω (gaugeTransform LatticeLink.site
                (LatticeLink.target (Pi.single · 1)) u 1) i b T) T := by
  refine ((EventuallyChosenAt.of_eventuallyChosen EventuallyChosen.basic).and
    (eventuallyChosenAt_isDomainStepCritical_extended N)).mono fun L 𝔭 _ _ h ↦ ?_
  intro _ T p m hm Ω u
  have hε₀ : 0 < 𝔭.ε₀ := h.1.2.2.2.2.2.1
  have : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  have hmin : IsDomainMinimiser (plaquetteDivergence (A := Matrix (Fin N) (Fin N) ℂ)
      (Pi.single · 1) 1) (fun _ ↦ 𝔭.ε₀) (fun _ ↦ 𝔭.ε₀) Ω (p - m)
      (Ω 0 : Set (Fin 4 → ZMod (towerSize L 2 p)))
      (fun i b ↦ mixedData Ω (gaugeTransform LatticeLink.site
        (LatticeLink.target (Pi.single · 1)) u 1) i b T)
      (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u
        (1 : LevelField (Fin 4) (Fin N) L 2 p)) T :=
    isDomainMinimiser_gaugeTransform_one
      (S := plaquetteDivergence (A := Matrix (Fin N) (Fin N) ℂ) (Pi.single · 1) 1)
      (ε := fun _ ↦ 𝔭.ε₀) (εl := fun _ ↦ 𝔭.ε₀) (fun l ↦ plaquetteDivergence_one _ 1 l)
      (norm_plaquetteDivergence_gaugeTransform _ 1) Ω (p - m) _ (fun _ _ ↦ hε₀)
      (fun _ _ ↦ hε₀) T u
  obtain ⟨U, hU, hav, -⟩ := h.2 p m hm _ ⟨_, hmin⟩
  exact ⟨U, hU, hav⟩

end LargeField

end LatticeGauge

/-- info:
'LatticeGauge.LargeField.eventuallyChosen_isDomainStepCritical_extended'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.LargeField.eventuallyChosen_isDomainStepCritical_extended

/-- info:
'LatticeGauge.LargeField.eventuallyChosenAt_isDomainStepCritical_extended'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.LargeField.eventuallyChosenAt_isDomainStepCritical_extended

/-- info:
'LatticeGauge.LargeField.eventuallyChosenAt_exists_isDomainMinimiser_one_extended'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.LargeField.eventuallyChosenAt_exists_isDomainMinimiser_one_extended

/-- info:
'LatticeGauge.LargeField.isDomainMinimiser_gaugeTransform_one'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.LargeField.isDomainMinimiser_gaugeTransform_one

/-- info:
'LatticeGauge.LargeField.eventuallyChosenAt_exists_isDomainMinimiser_gaugeTransform_one_extended'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.LargeField.eventuallyChosenAt_exists_isDomainMinimiser_gaugeTransform_one_extended
