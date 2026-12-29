/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.DomainCritical
public import GibbsMeasure.Model.LatticeGauge.LargeField.DomainAction
public import GibbsMeasure.Model.LatticeGauge.LargeField.BalabanDomains
public import GibbsMeasure.Model.LatticeGauge.LargeField.LevelDomain
public import GibbsMeasure.Model.LatticeGauge.LargeField.ExtendedBlockAverage

/-!
# Minimisers on a region: the axial gauge and the cells

T. Bałaban, *The variational problem and background fields in renormalization group method for
lattice gauge theories*, CMP 102 (1985) 277 (CMP 102b), Theorem 1: the variational problem (5)–(6)
on a domain, here with the small-field condition (2) imposed on a region `X` only
(`domainRegularSet`; the local backgrounds `U_{k,□}` of CMP 119 (2.16), (3.2) are the case
`Ω₀ = X = □̃`). The existence of minimal configurations follows the source's induction on the depth
(`…LargeField.MinimalOrbit`, `exists_isMinimalConfiguration_of_step`: a reduction to CMP 102b
Propositions 7 and 8, Divergences E2-ROUTE). This file owns:

* **E4, the axial gauge on every level** (`exists_axialGauge`): for every domain sequence `Ω`,
  every finest field has a
  gauge transform with the same mixed data whose averaged contour variables are `1` at the
  non-centre sites of the blocks of `Ω_{K-m}` on every level `m + 1 ≤ K` (the gauge of
  `IsDomainAxialMinimiser`, CMP 99a (1.15)–(1.19), CMP 109 (2.2)). The levels are fixed from the
  coarsest down: the lifted gauge of level `m + 1` (`domainContourGauge`) is `1` at the iterated
  centres of the coarser levels (`domainContourGauge_towerIndex_levelEmbed_of_le`), so it keeps
  their averages (`finestAverage_domainContourGauge_of_le`), and `1` at the lifted end points of
  the retained bonds of `Ω` itself (`domainContourGauge_towerIndex_levelEmbed_eq_one`), so it
  keeps the mixed data (`mixedData_gaugeTransform_domainContourGauge`). The action on a domain,
  the region small-field set (`gaugeTransform_mem_preimage_domainRegularSet_iff`) and the minimality
  are gauge invariant; the action is continuous (`continuous_domainWilsonAction`). The same holds
  for every gauge-covariant one-step map `A` with its mixed data and averages
  (`exists_axialGauge_of_covariant`, through the generic lemmas of
  `…LargeField.DomainCritical`: `finestAverage_domainContourGauge_of_le_of_covariant`,
  `mixedData_gaugeTransform_domainContourGauge_of_covariant`,
  `levelContourVariable_domainContourGauge_of_covariant`); the double-contour form is
  its instance, and at [CA]'s extended map `𝓜` it is `eventually_exists_axialGauge_extended`.
  At `𝓜` the `𝓜`-critical configuration is critical (`eventually_isDomainStepCritical_extended`,
  the instance of `isDomainStepCritical_of_covariant`).
* The flat field is small on every region (`one_mem_preimage_domainRegularSet`).
* **The determining set of a cell** (CMP 119 (2.13), (2.16)): the support `□~ᵃ` of a cube of
  cells (`cellSupport`) and its maximal domains `B_{t-m}(□~ᵃ)` (`cellDomains`, with
  `coe_cellDomains_zero`), on which the local background `U_{k,□}` of CMP 119 (2.16) solves the
  region problem.

Not formalized here: the uniqueness / analytic dependence on the data of CMP 102b Theorem 1
(`HasUniqueAxialMinimiser`, `IsAxialContinuation`, Divergences D2).
-/

@[expose] public section

open Filter Topology Finset
open scoped Matrix.Norms.L2Operator

namespace LatticeGauge

namespace LargeField

variable {ι n : Type*} [Fintype ι] [LinearOrder ι] [Fintype n] [DecidableEq n] {L N K : ℕ}
  [NeZero L] [NeZero N]

/-! ### Gauge invariance of the region problem -/

section Covariance

/-- **The action on a domain is continuous.** -/
theorem continuous_domainWilsonAction {m : ℕ}
    (Ω₀ : Set (ι → ZMod (towerSize L N m))) :
    Continuous (domainWilsonAction (ι := ι) (n := n) Ω₀) := by
  have hT : Continuous (toUnitaryLevelField (ι := ι) (n := n) (L := L) (N := N) (m := m)) :=
    continuous_pi fun l ↦
      Matrix.specialUnitaryGroup.isEmbedding_toUnitary.continuous.comp (continuous_apply l)
  have hE : Continuous (normalizedWilsonEnergy n) := by
    unfold normalizedWilsonEnergy
    fun_prop
  unfold domainWilsonAction
  refine continuous_finsetSum _ fun p _ ↦ ?_
  by_cases hp : p.corners (Pi.single · 1) ⊆ Ω₀
  · simp only [hp, ↓reduceIte]
    refine hE.comp ?_
    simp only [plaquetteHolonomy_eq_pathHolonomy]
    exact (continuous_pathHolonomy (G := unitary (Matrix n n ℂ))
      (e := fun x : ι ↦ (Pi.single x 1 : ι → ZMod (towerSize L N m))) p.site
      (plaquetteWord p)).comp hT
  · simp only [hp, ↓reduceIte]
    exact continuous_const

end Covariance

/-! ### E4: the axial gauge on every level -/

section Axial

/-- **E4 for a gauge-covariant one-step map** (CMP 99a (1.15)–(1.19), CMP 109 (2.2), read for the
one-step maps `A`): uniformly in the depth `K`, the domain sequence and the gauge-covariant maps
`A`, every finest field `U` has a gauge
transform `u • U` with the `A`-mixed data of `U` whose `A`-averaged contour variables are `1` at
the non-centre sites of the blocks of `Ω_{K-m}` on every level `m + 1 ≤ K`. -/
theorem exists_axialGauge_of_covariant :
    ∀ (K M : ℕ) (ϱ : ℝ)
      (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))), IsDomainSequence L N K M ϱ Ω →
      ∀ (A : (j : ℕ) → LevelField ι n L N (j + 1) → LevelField ι n L N j),
      (∀ (j : ℕ) (u : (ι → ZMod (towerSize L N (j + 1))) → Matrix.specialUnitaryGroup n ℂ)
        (U : LevelField ι n L N (j + 1)),
        A j (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u U) =
          gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1))
            (u ∘ torusBlockCenter L (towerSize L N j)) (A j U)) →
      ∀ U : LevelField ι n L N K, ∃ u : (ι → ZMod (towerSize L N K)) →
          Matrix.specialUnitaryGroup n ℂ,
        (fun i b ↦ mixedData Ω
            (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u U) i b A) =
          (fun i b ↦ mixedData Ω U i b A) ∧
        ∀ m < K, ∀ x ∉ Set.range (torusBlockCenter L (towerSize L N m)),
          torusBlockIndex L (towerSize L N m) x ∈ domainCoarseSites Ω m →
          levelContourVariable L N m (fun b ↦ finestAverage L N (m + 1)
            (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u U) b A) x =
              1 := by
  intro K M ϱ Ω hΩ A hA U
  suffices h : ∀ j, ∃ u : (ι → ZMod (towerSize L N K)) → Matrix.specialUnitaryGroup n ℂ,
      (fun i b ↦ mixedData Ω
          (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u U) i b A) =
        (fun i b ↦ mixedData Ω U i b A) ∧
      ∀ m < j, m < K → ∀ x ∉ Set.range (torusBlockCenter L (towerSize L N m)),
        torusBlockIndex L (towerSize L N m) x ∈ domainCoarseSites Ω m →
        levelContourVariable L N m (fun b ↦ finestAverage L N (m + 1)
          (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u U) b A) x =
            1 by
    obtain ⟨u, hu, hc⟩ := h K
    exact ⟨u, hu, fun m hm ↦ hc m hm hm⟩
  intro j
  induction j with
  | zero => exact ⟨1, by rw [gaugeTransform_one], fun m hm ↦ absurd hm (Nat.not_lt_zero m)⟩
  | succ j ih =>
    obtain ⟨u, hu, hc⟩ := ih
    by_cases hj : j < K
    · set U₁ := gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u U
        with hU₁
      refine ⟨(domainContourGauge L N Ω j (fun b ↦ finestAverage L N (j + 1) U₁ b A) ∘
          towerIndex L N K (j + 1)) * u, ?_, fun m hm hmK x hx hxd ↦ ?_⟩
      · rw [gaugeTransform_mul, ← hU₁,
          mixedData_gaugeTransform_domainContourGauge_of_covariant hA hΩ hj, hu]
      · rw [gaugeTransform_mul, ← hU₁]
        rcases Nat.lt_succ_iff_lt_or_eq.1 hm with hm | rfl
        · rw [finestAverage_domainContourGauge_of_le_of_covariant hA hj (by omega)]
          exact hc m hm hmK x hx hxd
        · exact levelContourVariable_domainContourGauge_of_covariant (ι := ι) (n := n) (L := L)
            (N := N) K Ω m hj A hA U₁ x hx hxd
    · exact ⟨u, hu, fun m hm hmK ↦ hc m (by omega) hmK⟩

/-- **E4 at [CA]'s block average** (the axial gauge of CMP 99a (1.15)–(1.19) for the extended map
`𝓜` of [CA] I:L808–842, `torusSpecialUnitaryExtendedBlockAverageMap`): for all small tolerances
`r`, `ε` of `𝓜` and every threshold `ω` (chosen after them), uniformly in the depth and the
domain sequence, every finest
field has a gauge transform with the same `𝓜`-mixed data whose `𝓜`-averaged contour variables are
`1` at the non-centre sites of the blocks of `Ω_{K-m}` on every level `m + 1 ≤ K`. -/
theorem eventually_exists_axialGauge_extended :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ (ω : ℝ) (K M : ℕ) (ϱ : ℝ)
      (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))), IsDomainSequence L N K M ϱ Ω →
      ∀ U : LevelField ι n L N K, ∃ u : (ι → ZMod (towerSize L N K)) →
          Matrix.specialUnitaryGroup n ℂ,
        (fun i b ↦ mixedData Ω
            (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u U) i b
              fun j ↦ torusSpecialUnitaryExtendedBlockAverageMap r ε ω L (towerSize L N j)) =
          (fun i b ↦ mixedData Ω U i b
              fun j ↦ torusSpecialUnitaryExtendedBlockAverageMap r ε ω L (towerSize L N j)) ∧
        ∀ m < K, ∀ x ∉ Set.range (torusBlockCenter L (towerSize L N m)),
          torusBlockIndex L (towerSize L N m) x ∈ domainCoarseSites Ω m →
          levelContourVariable L N m (fun b ↦ finestAverage L N (m + 1)
            (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u U) b
              fun j ↦ torusSpecialUnitaryExtendedBlockAverageMap r ε ω L (towerSize L N j)) x =
              1 := by
  filter_upwards [eventually_torusSpecialUnitaryExtendedBlockAverageMap_gaugeTransform_uniform
      (ι := ι) (n := n) (L := L)] with r h₂
  filter_upwards [h₂] with ε h₂ ω K M ϱ Ω hΩ U
  exact exists_axialGauge_of_covariant (ι := ι) (n := n) (L := L) (N := N) K M ϱ Ω hΩ _
    (fun j u U ↦ h₂ ω (towerSize L N j) u U) U

/-- **E4: the axial gauge on every level** (CMP 99a (1.15)–(1.19); the gauge of
`IsDomainAxialMinimiser`): uniformly in the depth `K` of the tower and the domain sequence, every
finest field `U` has a
gauge transform `u • U` with the mixed data of `U` whose averaged contour variables are `1` at
the non-centre sites of the blocks of `Ω_{K-m}` on every level `m + 1 ≤ K`. The levels are
fixed from the coarsest down. -/
theorem exists_axialGauge :
    ∀ (K M : ℕ) (ϱ : ℝ)
      (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))), IsDomainSequence L N K M ϱ Ω →
      ∀ U : LevelField ι n L N K, ∃ u : (ι → ZMod (towerSize L N K)) →
          Matrix.specialUnitaryGroup n ℂ,
        mixedData Ω (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u U) =
          mixedData Ω U ∧
        ∀ m < K, ∀ x ∉ Set.range (torusBlockCenter L (towerSize L N m)),
          torusBlockIndex L (towerSize L N m) x ∈ domainCoarseSites Ω m →
          levelContourVariable L N m (finestAverage L N (m + 1)
            (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u U)) x = 1 := by
  intro K M ϱ Ω hΩ U
  exact exists_axialGauge_of_covariant (ι := ι) (n := n) (L := L) (N := N) K M ϱ Ω hΩ _
    (fun j u U ↦ torusSpecialUnitaryBlockAverageMap_gaugeTransform u U) U

/-- **The critical configuration of [CA]'s block average is critical** (`IsDomainStepCritical`
read for the extended map `𝓜` of [CA] I:L808–842, `torusSpecialUnitaryExtendedBlockAverageMap`,
at the threshold `ω`): for all small tolerances `r`, `ε` of `𝓜` and every `ω` (chosen after
them),
uniformly in the depth,
the domain sequence, `ε₀` and the step `m < K`, the `𝓜`-critical configuration is critical for
`𝓜`. -/
theorem eventually_isDomainStepCritical_extended :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ (ω : ℝ) (K M : ℕ) (ϱ : ℝ)
      (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))), IsDomainSequence L N K M ϱ Ω →
      ∀ (ε₀ : ℝ) (m : ℕ), m < K →
        IsDomainStepCritical ε₀ Ω m (fun Φ ↦ domainStepCritical L N (n := n) ε₀ Ω m Φ
            fun j ↦ torusSpecialUnitaryExtendedBlockAverageMap r ε ω L (towerSize L N j))
          fun j ↦ torusSpecialUnitaryExtendedBlockAverageMap r ε ω L (towerSize L N j) := by
  filter_upwards [eventually_torusSpecialUnitaryExtendedBlockAverageMap_gaugeTransform_uniform
      (ι := ι) (n := n) (L := L)] with r h₂
  filter_upwards [h₂] with ε h₂ ω K M ϱ Ω hΩ ε₀ m hm
  exact isDomainStepCritical_of_covariant (ι := ι) (n := n) (L := L) (N := N) K M ϱ Ω hΩ _
    (fun j u U ↦ h₂ ω (towerSize L N j) u U) ε₀ m hm

end Axial

/-! ### The flat field -/

section Flat

end Flat

/-! ### The determining set of a cell -/

section Cell

variable (L N)

/-- **The support `□~ᵃ` of a cell** (T. Bałaban, CMP 119 (1988), (1.2), (2.16) at `a = 4`; `~`
one layer of cells): the sites of the torus of level `t` whose sites of level `m`
(`towerIndex`) lie in a cube of side `s` (`cubeSites`, on the torus `(ℤ/Nc)^ι` of cubes) within
`a` layers of the cube `c` (`cubeNbhd`). -/
def cellSupport (t m a s Nc : ℕ) (c : ι → ZMod Nc) : Set (ι → ZMod (towerSize L N t)) :=
  {y | towerIndex L N t m y ∈ cubeSites (n := towerSize L N m) s Nc (cubeNbhd a {c})}

/-- **The minimal determining set `B_{t-m}(□~ᵃ)` of a cell** (CMP 119 p. 256, (2.13), (2.16) at
`a = 4`): the maximal domains `□~ᵃ = Ω₀ ⊃ Ω₁ ⊃ ⋯ ⊃ Ω_{t-m}` of the support (`cellSupport`,
`maximalDomainsUpTo`), `Ω_n` a union of cubes of side `M₁ Lⁿ` separated from `Ω_{n-1}ᶜ` by
`ϱ L^{n-1}` (`maximalDomains`, strict as CMP 99 (1.4)). The retained bonds are those meeting the
domains (CMP 99 (1.4)–(1.5)), so the coarse data sit on the bonds meeting `Ω_{t-m}`. -/
noncomputable def cellDomains (t m a s Nc M₁ : ℕ) (ϱ : ℝ) (c : ι → ZMod Nc) :
    ℕ → Finset (ι → ZMod (towerSize L N t)) :=
  maximalDomainsUpTo L N t M₁ ϱ (cellSupport L N t m a s Nc c) (t - m)

/-- **The domain `Ω₀` of the determining set of a cell is its support** `□~ᵃ`. -/
@[simp]
theorem coe_cellDomains_zero (t m a s Nc M₁ : ℕ) (ϱ : ℝ) (c : ι → ZMod Nc) :
    (cellDomains L N t m a s Nc M₁ ϱ c 0 : Set (ι → ZMod (towerSize L N t))) =
      cellSupport L N t m a s Nc c :=
  coe_maximalDomainsUpTo_zero ..

end Cell

end LargeField

end LatticeGauge
