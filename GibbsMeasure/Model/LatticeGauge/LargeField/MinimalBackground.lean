/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.StepCritical
public import GibbsMeasure.Model.LatticeGauge.LargeField.DomainCritical
public import GibbsMeasure.Model.LatticeGauge.BackgroundField.BarycentricMinimum

/-!
# The minimal configurations of one averaging step are the gauge orbit of the background field

T. Bałaban, CMP 109 (1987), (1.1) at one step, CMP 102 (1985), Theorem 1 for `SU(n)`: near the flat
field, the minimal configurations of a coarse field `exp (i X)` (the minimisers of the Wilson action
among the fields of the small-field set (1.2) with average `M U = exp (i X)`) are exactly the gauge
transforms of the selected background `exp (i Z(X))` by transformations equal to `1` at the block
centres (`eventually_isMinimalConfiguration_iff_exists_gaugeTransform`), `Z` the axial-gauge
background field of the `SU(n)` problem for the coarse constraint `G` (`selectedBackground`,
`chartBackground`): the constrained critical point of the background-field chart, unique near `0`
(`IsSpecialUnitaryBackgroundFieldChart.eventually_isMinOn_gaugeTransform_map`,
`eventually_selectedBackground_isMin`). One theorem over `(G, M)`: at the double-contour average
(0.4) `G = coarseLogC`, and at [CA]'s extended map `𝓜` (I:L828–842) `G = barycentricCoarseLogC r`
(`eventually_isMinimalConfiguration_levelAverage_one_iff_extendedBlockAverageMap`). Every gauge
invariant functional therefore takes at every minimal configuration the value at the selected
background
(`eventually_apply_eq_of_isMinimalConfiguration`). On a level of the tower of
`SmallFieldStep.lean` (`levelAverage`, `levelWilsonAction`, the preimage of `smallFieldSet`) the
same holds
(`eventually_isMinimalConfiguration_levelAverage_one_iff`): the normalised Wilson action is a
positive multiple of the plaquette action (`isMinimalConfiguration_levelAverage_zero_iff`). The
critical configurations of the first step on the whole torus at `𝓜`
(`IsDomainStepCritical` for the one-step maps `𝓜`) are the contour gauge of the selected
background of `barycentricCoarseLogC r`
(`eventually_isDomainStepCritical_univ_zero_eq_extendedBlockAverageMap`).

**The two block averages are one map.** The averaging map of the tower (`levelAverage`, one step:
`torusSpecialUnitaryBlockAverageMap`) and the constraint of the background-field chart
(`coarseLogC`, `tracelessAxialConstraint`) both read the double-contour average from the block
centres `torusBlockCenter` (centred blocks); near the flat field the second is `-i log` of the
first (`IsSpecialUnitaryBackgroundFieldChart.eventually_coarseLogC_eq`, BlockAverageChart's
`eventually_blockAverage_expI`). The corner blocks of CMP 95 (1.6)–(1.8) used by [Y] Definition
8.1 are a different average (adversarial review, finding 10): they differ from the carrier's by a
fine translation of the block lattice, not by a coarse gradient; nothing here identifies them.

**Not here.** The background field of `k ≥ 2` averaging steps (the minimisers `U_k(V)` on `k`
levels, CMP 102b Theorem 1, register HT-C). The comparison of the `SU(n)` chart with the `U(n)`
chart `IsBackgroundFieldChart (Matrix n n ℂ)` of the polarisation coefficient
(`BackgroundField/PolarizationKernel.lean`).
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Set Metric
open scoped Matrix.Norms.L2Operator

namespace LatticeGauge.LargeField

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {n : Type*} [Fintype n] [DecidableEq n]
  {L N : ℕ} [NeZero L] [NeZero N] {o : List ι}

open Matrix.specialUnitaryGroup

/-- **The minimal configurations of one averaging step near the flat field are the gauge orbit of
the selected background**, for a coarse constraint `G` and an averaging map `M` with the
hypotheses of `eventually_selectedBackground_isMin` (at (0.4) `coarseLogC`,
`torusSpecialUnitaryBlockAverageMap`, `M` continuous on the competitors for
`2 (d + 1)² ε₀ < 1`; at [CA]'s extended map
`eventually_isMinimalConfiguration_levelAverage_one_iff_extendedBlockAverageMap`): there is
`δ > 0` such that for every `𝔰𝔲(n)`-valued coarse field `‖X‖ < δ` the selected background is a
minimal configuration of `exp (i X)` for the Wilson action and `M` on the small-field set at
spacing `L⁻¹`, and a field is a minimal configuration iff it is a gauge transform of the selected
background by a transformation equal to `1` at the block centres. -/
theorem eventually_isMinimalConfiguration_iff_exists_gaugeTransform (ho : o.Nodup)
    (ho' : ∀ μ, μ ∈ o) {ε₀ : ℝ} (hε₀ : 0 < ε₀)
    {G : (LatticeLink (ι → ZMod (L * N)) ι → Matrix n n ℂ) →
      LatticeLink (ι → ZMod N) ι → Matrix n n ℂ}
    {M : (LatticeLink (ι → ZMod (L * N)) ι → Matrix.specialUnitaryGroup n ℂ) →
      LatticeLink (ι → ZMod N) ι → Matrix.specialUnitaryGroup n ℂ}
    (hG : G 0 = 0 ∧ AnalyticAt ℂ G 0 ∧
      ∀ h, HasDerivAt (fun t : ℝ ↦ G (t • h)) (linearAverageC L N h) 0)
    (hGs : ∀ᶠ Z in 𝓝 (0 : LatticeLink (ι → ZMod (L * N)) ι → Matrix n n ℂ),
      G (fun l ↦ star (Z l)) = fun c ↦ star (G Z c))
    (hGt : ∀ᶠ Z in 𝓝 (0 : LatticeLink (ι → ZMod (L * N)) ι → Matrix n n ℂ),
      Z ∈ tracelessFields n (LatticeLink (ι → ZMod (L * N)) ι) →
        G Z ∈ tracelessFields n (LatticeLink (ι → ZMod N) ι))
    (hGM : ∀ᶠ Z in 𝓝 (0 : LatticeLink (ι → ZMod (L * N)) ι → Matrix n n ℂ),
      ∀ (hZ : fieldStar Z = Z) (htr : Z ∈ tracelessFields n _) (b) (hb : fieldStar b = b)
        (hbtr : b ∈ tracelessFields n (LatticeLink (ι → ZMod N) ι)),
          G Z = b → M (specialUnitaryField Z hZ htr) = specialUnitaryField b hb hbtr)
    (hMG : ∃ s > 0, ∀ᶠ Z in 𝓝 (0 : LatticeLink (ι → ZMod (L * N)) ι → Matrix n n ℂ),
      ∀ (hZ : fieldStar Z = Z) (htr : Z ∈ tracelessFields n _),
        (∀ p, ‖((plaquetteHolonomy (Pi.single · 1) (specialUnitaryField Z hZ htr) p :
          Matrix.specialUnitaryGroup n ℂ) : Matrix n n ℂ) - 1‖ < s) →
        ∀ (b : LatticeLink (ι → ZMod N) ι → Matrix n n ℂ) (hb : fieldStar b = b)
          (hbtr : b ∈ tracelessFields n _), ‖b‖ < s →
          M (specialUnitaryField Z hZ htr) = specialUnitaryField b hb hbtr → G Z = b)
    (ha : ∃ C ≥ (0 : ℝ), ∃ s > 0, ∀ δ, 0 ≤ δ → δ < s →
      ∀ U : LatticeLink (ι → ZMod (L * N)) ι → Matrix.specialUnitaryGroup n ℂ,
        (∀ p, ‖((plaquetteHolonomy (Pi.single · 1) U p : Matrix.specialUnitaryGroup n ℂ) :
          Matrix n n ℂ) - 1‖ ≤ δ) → ∀ c,
          ‖((torusBlockAverageMap L N (toUnitaryField U) c :
            unitary (Matrix n n ℂ)) : Matrix n n ℂ) - (M U c : Matrix n n ℂ)‖ ≤ C * δ)
    (hc : ∀ u : (ι → ZMod (L * N)) → Matrix.specialUnitaryGroup n ℂ,
      (∀ z, u (torusBlockCenter L N z) = 1) →
        ∀ U, M (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u U) = M U)
    (hMc : ContinuousOn M {U | ∀ p, ‖((plaquetteHolonomy (Pi.single · 1) U p :
      Matrix.specialUnitaryGroup n ℂ) : Matrix n n ℂ) - 1‖ ≤ ε₀ * levelSpacing L 1 ^ 2}) :
    ∃ δ > 0, ∀ X : LatticeLink (ι → ZMod N) ι → Matrix.tracelessSelfAdjoint n, ‖X‖ < δ →
      ∀ U : LatticeLink (ι → ZMod (L * N)) ι → Matrix.specialUnitaryGroup n ℂ,
        IsMinimalConfiguration (fun V ↦ plaquetteAction (Pi.single · 1)
              (Complex.reCLM ∘L (traceCLM n).restrictScalars ℝ) Finset.univ (toUnitaryField V))
            M
            (toUnitaryField ⁻¹' smallFieldSet (Pi.single · 1) (Matrix.tracelessPartCLM n) ε₀
              (levelSpacing L 1))
            (fun c ↦ expI (X c)) U ↔
          ∃ u : (ι → ZMod (L * N)) → Matrix.specialUnitaryGroup n ℂ,
            (∀ z, u (torusBlockCenter L N z) = 1) ∧
            U = gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u
              (selectedBackground n L N o G X) := by
  have hη : 0 < levelSpacing L 1 := by
    have := NeZero.pos L
    unfold levelSpacing
    positivity
  have hpos : 0 < ε₀ * levelSpacing L 1 ^ 2 := by positivity
  have hR : ∀ᶠ X in 𝓝 0, toUnitaryField (selectedBackground n L N o G X) ∈
      smallFieldSet (Pi.single · 1) (Matrix.tracelessPartCLM n) ε₀ (levelSpacing L 1) := by
    have h0 : toUnitaryField (selectedBackground n L N o G 0) ∈
        smallFieldSet (Pi.single · 1) (Matrix.tracelessPartCLM n) ε₀ (levelSpacing L 1) := by
      rw [selectedBackground_zero ho ho' hG]
      have h1 : toUnitaryField (1 : LatticeLink (ι → ZMod (L * N)) ι →
          Matrix.specialUnitaryGroup n ℂ) = 1 := funext fun l ↦ map_one _
      rw [h1]
      exact one_mem_smallFieldSet _ _ hε₀ hη
    exact (continuous_toUnitaryField.continuousAt.comp
      (continuousAt_selectedBackground ho ho' hG)).preimage_mem_nhds
        ((isOpen_smallFieldSet _ _).mem_nhds h0)
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1
    (hR.and (eventually_selectedBackground_isMin ho ho' hG hGs hGt hGM hMG ha hc hpos hMc))
  refine ⟨δ, hδ, fun X hX U ↦ ?_⟩
  obtain ⟨hBR, hBM, hmin⟩ := hball (by rwa [dist_zero_right])
  have hplaq {V : LatticeLink (ι → ZMod (L * N)) ι → Matrix.specialUnitaryGroup n ℂ}
      (hV : toUnitaryField V ∈
        smallFieldSet (Pi.single · 1) (Matrix.tracelessPartCLM n) ε₀ (levelSpacing L 1))
      (q : LatticePlaquette (ι → ZMod (L * N)) ι) :
      ‖((plaquetteHolonomy (Pi.single · 1) V q : Matrix.specialUnitaryGroup n ℂ) :
        Matrix n n ℂ) - 1‖ ≤ ε₀ * levelSpacing L 1 ^ 2 := by
    have h := hV.1 q
    rw [coe_plaquetteHolonomy_toUnitaryField] at h
    exact h.le
  constructor
  · rintro ⟨hUR, hUM, hUmin⟩
    obtain ⟨hle, hS⟩ := hmin U (hplaq hUR) hUM
    exact hS (le_antisymm (hUmin _ hBR hBM) hle)
  · rintro ⟨u, hu1, rfl⟩
    refine ⟨?_, ?_, fun U' hU' hM' ↦ ?_⟩
    · rw [Set.mem_preimage, toUnitaryField_gaugeTransform]
      exact (gaugeTransform_mem_smallFieldSet_iff Matrix.tracelessPartCLM_unitary_conj _ _).2 hBR
    · rw [hc u hu1, hBM]
    · beta_reduce
      rw [plaquetteAction_toUnitaryField_gaugeTransform]
      exact (hmin U' (hplaq hU') hM').1

/-- **A gauge invariant functional takes, at every minimal configuration of one averaging step near
the flat field, its value at the selected background**, for `(G, M)` as in
`eventually_isMinimalConfiguration_iff_exists_gaugeTransform`. -/
theorem eventually_apply_eq_of_isMinimalConfiguration {β : Type*} (ho : o.Nodup)
    (ho' : ∀ μ, μ ∈ o) {ε₀ : ℝ} (hε₀ : 0 < ε₀)
    {G : (LatticeLink (ι → ZMod (L * N)) ι → Matrix n n ℂ) →
      LatticeLink (ι → ZMod N) ι → Matrix n n ℂ}
    {M : (LatticeLink (ι → ZMod (L * N)) ι → Matrix.specialUnitaryGroup n ℂ) →
      LatticeLink (ι → ZMod N) ι → Matrix.specialUnitaryGroup n ℂ}
    (hG : G 0 = 0 ∧ AnalyticAt ℂ G 0 ∧
      ∀ h, HasDerivAt (fun t : ℝ ↦ G (t • h)) (linearAverageC L N h) 0)
    (hGs : ∀ᶠ Z in 𝓝 (0 : LatticeLink (ι → ZMod (L * N)) ι → Matrix n n ℂ),
      G (fun l ↦ star (Z l)) = fun c ↦ star (G Z c))
    (hGt : ∀ᶠ Z in 𝓝 (0 : LatticeLink (ι → ZMod (L * N)) ι → Matrix n n ℂ),
      Z ∈ tracelessFields n (LatticeLink (ι → ZMod (L * N)) ι) →
        G Z ∈ tracelessFields n (LatticeLink (ι → ZMod N) ι))
    (hGM : ∀ᶠ Z in 𝓝 (0 : LatticeLink (ι → ZMod (L * N)) ι → Matrix n n ℂ),
      ∀ (hZ : fieldStar Z = Z) (htr : Z ∈ tracelessFields n _) (b) (hb : fieldStar b = b)
        (hbtr : b ∈ tracelessFields n (LatticeLink (ι → ZMod N) ι)),
          G Z = b → M (specialUnitaryField Z hZ htr) = specialUnitaryField b hb hbtr)
    (hMG : ∃ s > 0, ∀ᶠ Z in 𝓝 (0 : LatticeLink (ι → ZMod (L * N)) ι → Matrix n n ℂ),
      ∀ (hZ : fieldStar Z = Z) (htr : Z ∈ tracelessFields n _),
        (∀ p, ‖((plaquetteHolonomy (Pi.single · 1) (specialUnitaryField Z hZ htr) p :
          Matrix.specialUnitaryGroup n ℂ) : Matrix n n ℂ) - 1‖ < s) →
        ∀ (b : LatticeLink (ι → ZMod N) ι → Matrix n n ℂ) (hb : fieldStar b = b)
          (hbtr : b ∈ tracelessFields n _), ‖b‖ < s →
          M (specialUnitaryField Z hZ htr) = specialUnitaryField b hb hbtr → G Z = b)
    (ha : ∃ C ≥ (0 : ℝ), ∃ s > 0, ∀ δ, 0 ≤ δ → δ < s →
      ∀ U : LatticeLink (ι → ZMod (L * N)) ι → Matrix.specialUnitaryGroup n ℂ,
        (∀ p, ‖((plaquetteHolonomy (Pi.single · 1) U p : Matrix.specialUnitaryGroup n ℂ) :
          Matrix n n ℂ) - 1‖ ≤ δ) → ∀ c,
          ‖((torusBlockAverageMap L N (toUnitaryField U) c :
            unitary (Matrix n n ℂ)) : Matrix n n ℂ) - (M U c : Matrix n n ℂ)‖ ≤ C * δ)
    (hc : ∀ u : (ι → ZMod (L * N)) → Matrix.specialUnitaryGroup n ℂ,
      (∀ z, u (torusBlockCenter L N z) = 1) →
        ∀ U, M (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u U) = M U)
    (hMc : ContinuousOn M {U | ∀ p, ‖((plaquetteHolonomy (Pi.single · 1) U p :
      Matrix.specialUnitaryGroup n ℂ) : Matrix n n ℂ) - 1‖ ≤ ε₀ * levelSpacing L 1 ^ 2})
    (F : (LatticeLink (ι → ZMod (L * N)) ι → Matrix.specialUnitaryGroup n ℂ) → β)
    (hF : ∀ (u : (ι → ZMod (L * N)) → Matrix.specialUnitaryGroup n ℂ) U,
      (∀ z, u (torusBlockCenter L N z) = 1) →
      F (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u U) = F U) :
    ∃ δ > 0, ∀ X : LatticeLink (ι → ZMod N) ι → Matrix.tracelessSelfAdjoint n, ‖X‖ < δ →
      ∀ U, IsMinimalConfiguration (fun V ↦ plaquetteAction (Pi.single · 1)
              (Complex.reCLM ∘L (traceCLM n).restrictScalars ℝ) Finset.univ (toUnitaryField V))
            M
            (toUnitaryField ⁻¹' smallFieldSet (Pi.single · 1) (Matrix.tracelessPartCLM n) ε₀
              (levelSpacing L 1))
            (fun c ↦ expI (X c)) U →
        F U = F (selectedBackground n L N o G X) := by
  obtain ⟨δ, hδ, h⟩ := eventually_isMinimalConfiguration_iff_exists_gaugeTransform ho ho' hε₀ hG
    hGs hGt hGM hMG ha hc hMc
  refine ⟨δ, hδ, fun X hX U hU ↦ ?_⟩
  obtain ⟨u, hu1, rfl⟩ := (h X hX U).1 hU
  exact hF u _ hu1

/-- **The minimal configurations of one step of a level of the tower** (`levelAverage`,
`levelWilsonAction`, the preimage of `smallFieldSet`, of `SmallFieldStep.lean`) near the flat
field are the gauge orbit of the selected background, for `(G, M)` on the torus over the level as
in `eventually_isMinimalConfiguration_iff_exists_gaugeTransform` (at (0.4) the default one-step
map; at [CA]'s extended map
`eventually_isMinimalConfiguration_levelAverage_one_iff_extendedBlockAverageMap`). -/
theorem eventually_isMinimalConfiguration_levelAverage_one_iff [Nonempty n] (ho : o.Nodup)
    (ho' : ∀ μ, μ ∈ o) {ε₀ : ℝ} (hε₀ : 0 < ε₀) (m : ℕ)
    {G : (LatticeLink (ι → ZMod (L * towerSize L N m)) ι → Matrix n n ℂ) →
      LatticeLink (ι → ZMod (towerSize L N m)) ι → Matrix n n ℂ}
    {M : (LatticeLink (ι → ZMod (L * towerSize L N m)) ι → Matrix.specialUnitaryGroup n ℂ) →
      LatticeLink (ι → ZMod (towerSize L N m)) ι → Matrix.specialUnitaryGroup n ℂ}
    (hG : G 0 = 0 ∧ AnalyticAt ℂ G 0 ∧
      ∀ h, HasDerivAt (fun t : ℝ ↦ G (t • h)) (linearAverageC L (towerSize L N m) h) 0)
    (hGs : ∀ᶠ Z in 𝓝 (0 : LatticeLink (ι → ZMod (L * towerSize L N m)) ι → Matrix n n ℂ),
      G (fun l ↦ star (Z l)) = fun c ↦ star (G Z c))
    (hGt : ∀ᶠ Z in 𝓝 (0 : LatticeLink (ι → ZMod (L * towerSize L N m)) ι → Matrix n n ℂ),
      Z ∈ tracelessFields n (LatticeLink (ι → ZMod (L * towerSize L N m)) ι) →
        G Z ∈ tracelessFields n (LatticeLink (ι → ZMod (towerSize L N m)) ι))
    (hGM : ∀ᶠ Z in 𝓝 (0 : LatticeLink (ι → ZMod (L * towerSize L N m)) ι → Matrix n n ℂ),
      ∀ (hZ : fieldStar Z = Z) (htr : Z ∈ tracelessFields n _) (b) (hb : fieldStar b = b)
        (hbtr : b ∈ tracelessFields n (LatticeLink (ι → ZMod (towerSize L N m)) ι)),
          G Z = b → M (specialUnitaryField Z hZ htr) = specialUnitaryField b hb hbtr)
    (hMG : ∃ s > 0, ∀ᶠ Z in 𝓝 (0 : LatticeLink (ι → ZMod (L * towerSize L N m)) ι → Matrix n n ℂ),
      ∀ (hZ : fieldStar Z = Z) (htr : Z ∈ tracelessFields n _),
        (∀ p, ‖((plaquetteHolonomy (Pi.single · 1) (specialUnitaryField Z hZ htr) p :
          Matrix.specialUnitaryGroup n ℂ) : Matrix n n ℂ) - 1‖ < s) →
        ∀ (b : LatticeLink (ι → ZMod (towerSize L N m)) ι → Matrix n n ℂ) (hb : fieldStar b = b)
          (hbtr : b ∈ tracelessFields n _), ‖b‖ < s →
          M (specialUnitaryField Z hZ htr) = specialUnitaryField b hb hbtr → G Z = b)
    (ha : ∃ C ≥ (0 : ℝ), ∃ s > 0, ∀ δ, 0 ≤ δ → δ < s →
      ∀ U : LatticeLink (ι → ZMod (L * towerSize L N m)) ι → Matrix.specialUnitaryGroup n ℂ,
        (∀ p, ‖((plaquetteHolonomy (Pi.single · 1) U p : Matrix.specialUnitaryGroup n ℂ) :
          Matrix n n ℂ) - 1‖ ≤ δ) → ∀ c,
          ‖((torusBlockAverageMap L (towerSize L N m) (toUnitaryField U) c :
            unitary (Matrix n n ℂ)) : Matrix n n ℂ) - (M U c : Matrix n n ℂ)‖ ≤ C * δ)
    (hc : ∀ u : (ι → ZMod (L * towerSize L N m)) → Matrix.specialUnitaryGroup n ℂ,
      (∀ z, u (torusBlockCenter L (towerSize L N m) z) = 1) →
        ∀ U, M (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u U) = M U)
    (hMc : ContinuousOn M {U | ∀ p, ‖((plaquetteHolonomy (Pi.single · 1) U p :
      Matrix.specialUnitaryGroup n ℂ) : Matrix n n ℂ) - 1‖ ≤ ε₀ * levelSpacing L 1 ^ 2}) :
    ∃ δ > 0, ∀ X : LatticeLink (ι → ZMod (towerSize L N m)) ι → Matrix.tracelessSelfAdjoint n,
      ‖X‖ < δ → ∀ U : LevelField ι n L N (m + 1 + 0),
        IsMinimalConfiguration levelWilsonAction (fun U ↦ M (levelAverage L N (m + 1) 0 U))
            (((smallFieldSet (Pi.single · 1) (Matrix.tracelessPartCLM n) ε₀ (levelSpacing L (0 +
                1))).preimage toUnitaryLevelField)) (fun c ↦ expI (X c)) U ↔
          ∃ u : (ι → ZMod (L * towerSize L N m)) → Matrix.specialUnitaryGroup n ℂ,
            (∀ z, u (torusBlockCenter L (towerSize L N m) z) = 1) ∧
            U = gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u
              (selectedBackground n L (towerSize L N m) o G X) := by
  obtain ⟨δ, hδ, h⟩ := eventually_isMinimalConfiguration_iff_exists_gaugeTransform (L := L)
    (N := towerSize L N m) (n := n) ho ho' hε₀ hG hGs hGt hGM hMG ha hc hMc
  exact ⟨δ, hδ, fun X hX U ↦ (isMinimalConfiguration_levelAverage_zero_iff _ _).trans
    (h X hX U)⟩

/-- **The minimal configurations of one step of a level of the tower at [CA]'s extended block
average** `𝓜 = torusSpecialUnitaryExtendedBlockAverageMap r ε ω` ([CA] I:L828–842; its minimal
configuration is [CA]'s background configuration, I:L1008–1010) **are the gauge orbit of the
selected background of the constraint (0.12)** `barycentricCoarseLogC r` (the instance at `𝓜` of
`eventually_isMinimalConfiguration_levelAverage_one_iff`,
`eventually_minimumHypotheses_extendedBlockAverageMap`). For all small tolerances `r`, `ε`, the
same at every threshold `ω`, every class bound `ε₀ > 0` (chosen after the tolerances) and every
level `m` (uniformly in the volume), when the competitors' plaquette bound `κ = ε₀ L⁻²` of the
small-field set (1.2) satisfies `κ < ω`, `(d L)² 2 κ < ε` and `((d + 1) L)² 2 κ < 1 / 2`. One
averaging step, volume-dependent neighbourhoods of the coarse data: NOT the source statement. -/
theorem eventually_isMinimalConfiguration_levelAverage_one_iff_extendedBlockAverageMap
    [Nonempty n] (ho : o.Nodup) (ho' : ∀ μ, μ ∈ o) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ (ω ε₀ : ℝ) (m : ℕ), 0 < ε₀ →
      ε₀ * levelSpacing L 1 ^ 2 < ω →
      ((Fintype.card ι * L : ℕ) : ℝ) ^ 2 * (2 * (ε₀ * levelSpacing L 1 ^ 2)) < ε →
      (((Fintype.card ι + 1) * L : ℕ) : ℝ) ^ 2 * (2 * (ε₀ * levelSpacing L 1 ^ 2)) < 1 / 2 →
      ∃ δ > 0, ∀ X : LatticeLink (ι → ZMod (towerSize L N m)) ι → Matrix.tracelessSelfAdjoint n,
        ‖X‖ < δ → ∀ U : LevelField ι n L N (m + 1 + 0),
          IsMinimalConfiguration levelWilsonAction
              (fun U ↦ torusSpecialUnitaryExtendedBlockAverageMap r ε ω L (towerSize L N m)
                (levelAverage L N (m + 1) 0 U))
              (((smallFieldSet (Pi.single · 1) (Matrix.tracelessPartCLM n) ε₀ (levelSpacing L (0 +
                  1))).preimage toUnitaryLevelField)) (fun c ↦ expI (X c)) U ↔
            ∃ u : (ι → ZMod (L * towerSize L N m)) → Matrix.specialUnitaryGroup n ℂ,
              (∀ z, u (torusBlockCenter L (towerSize L N m) z) = 1) ∧
              U = gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u
                (selectedBackground n L (towerSize L N m) o
                  (barycentricCoarseLogC L (towerSize L N m) r) X) := by
  have hη : 0 < levelSpacing L 1 := by
    have := NeZero.pos L
    unfold levelSpacing
    positivity
  filter_upwards [eventually_minimumHypotheses_extendedBlockAverageMap (ι := ι) (n := n)
    (L := L)] with r hr
  filter_upwards [hr] with ε hε ω ε₀ m hε₀ hκω hκε hκL
  have hpos : 0 < ε₀ * levelSpacing L 1 ^ 2 := by positivity
  obtain ⟨hG, hGs, hGt, hGM, hMG, ha, hc, hMc⟩ := hε ω (towerSize L N m) _ hpos hκω hκε hκL
  exact eventually_isMinimalConfiguration_levelAverage_one_iff ho ho' hε₀ m
    (G := barycentricCoarseLogC L (towerSize L N m) r)
    (M := torusSpecialUnitaryExtendedBlockAverageMap r ε ω L (towerSize L N m)) hG hGs hGt hGM
    hMG ha hc hMc

/-- **The critical configurations of the first step at [CA]'s extended block average**
`𝓜 = torusSpecialUnitaryExtendedBlockAverageMap r ε ω` ([CA] I:L828–842) **are the contour
gauge of the selected background of the constraint (0.12)** `barycentricCoarseLogC r` near the
flat field (the instance at `𝓜` of `isDomainStepCritical_univ_zero_eq`,
`eventually_minimumHypotheses_extendedBlockAverageMap`; J2 at `k = 0`, CMP 109 (2.2)–(2.3) at
`Ω_j = T`, finest level `m + 1`). For all small `r`, `ε` (the tolerances of the inner mean (0.10) of
`𝓜`; the contour gauge (2.3) reads the Lie mean, no tolerance), the same for every level `m`
(uniformly in the volume), every threshold `ω` and every class bound `ε₀ > 0` (chosen after them),
when the competitors' plaquette bound `κ = ε₀ L⁻²` satisfies `κ < ω`, `(d L)² 2 κ < ε` and
`((d + 1) L)² 2 κ < 1 / 2`: every critical configuration of the mixed data of `𝓜` is, at the
coarse fields `exp (i X)` near `1`, the contour gauge of the selected background. One averaging
step, volume-dependent neighbourhoods of the coarse data: NOT the source statement. -/
theorem eventually_isDomainStepCritical_univ_zero_eq_extendedBlockAverageMap [Nonempty n]
    (ho : o.Nodup) (ho' : ∀ μ, μ ∈ o) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ (ω ε₀ : ℝ) (m : ℕ), 0 < ε₀ →
      ε₀ * levelSpacing L 1 ^ 2 < ω →
      ((Fintype.card ι * L : ℕ) : ℝ) ^ 2 * (2 * (ε₀ * levelSpacing L 1 ^ 2)) < ε →
      (((Fintype.card ι + 1) * L : ℕ) : ℝ) ^ 2 * (2 * (ε₀ * levelSpacing L 1 ^ 2)) < 1 / 2 →
      ∃ δ > 0,
        ∀ crit : MixedField ι n L N (m + 1 + 0)
            (truncatedDomains (fun _ ↦ Finset.univ) (m + 1 + 0 - m)) → LevelField ι n L N (m + 1),
          IsDomainStepCritical ε₀ (fun _ ↦ Finset.univ) m crit
            (fun j (U : LevelField ι n L N (j + 1)) ↦
              torusSpecialUnitaryExtendedBlockAverageMap r ε ω L (towerSize L N j) U) →
          ∀ X : LatticeLink (ι → ZMod (towerSize L N m)) ι → Matrix.tracelessSelfAdjoint n,
            ‖X‖ < δ → crit (levelMixedField L N m fun c ↦ expI (X c)) =
              contourGaugeFix L (towerSize L N m)
                (selectedBackground n L (towerSize L N m) o
                  (barycentricCoarseLogC L (towerSize L N m) r) X) := by
  have hη : 0 < levelSpacing L 1 := by
    have := NeZero.pos L
    unfold levelSpacing
    positivity
  filter_upwards [eventually_minimumHypotheses_extendedBlockAverageMap (ι := ι) (n := n)
    (L := L)] with r hr
  filter_upwards [hr] with ε hε ω ε₀ m hε₀ hκω hκε hκL
  have hpos : 0 < ε₀ * levelSpacing L 1 ^ 2 := by positivity
  obtain ⟨hG, hGs, hGt, hGM, hMG, ha, hc, hMc⟩ := hε ω (towerSize L N m) _ hpos hκω hκε hκL
  exact isDomainStepCritical_univ_zero_eq (ι := ι) (n := n) (L := L) (N := N) ho ho' ε₀ m hε₀
    (barycentricCoarseLogC L (towerSize L N m) r)
    (fun j (U : LevelField ι n L N (j + 1)) ↦
      torusSpecialUnitaryExtendedBlockAverageMap r ε ω L (towerSize L N j) U)
    hG hGs hGt hGM hMG ha hc hMc

/-- **The minimal configurations of one step of a level at [CA]'s tolerance-free averaging map,
in [CA]'s order of choice** ([CA] I:L808–842: `ω_M(L)` is fixed once and `𝓜` is one map of it;
its minimal configuration is [CA]'s background configuration, I:L1008–1010). For a map `𝓜` of the
threshold that is the extended block average at every pair of a set `G` of tolerances at which
the threshold is admissible (witness: `exists_eq_torusSpecialUnitaryExtendedBlockAverageMap`):
for all small chart radii `r` and then all small thresholds `ω`, the same for every class bound
`ε₀ > 0` with `ε₀ L⁻² < ω` and every level `m`, near the flat field the minimal configurations of
`exp (i X)` for `𝓜 ω` on the small-field set (1.2) are the gauge orbit of the selected background
of the constraint (0.12) `barycentricCoarseLogC r`
(`eventually_isMinimalConfiguration_levelAverage_one_iff_extendedBlockAverageMap` at the pair
`(r, κ_L ω)`, `eventually_and_extendedBlockAverageMap_eq_of_mem_curry`). The chart radius `r` is
formalization data absent from the source; one averaging step, volume-dependent neighbourhoods of
the coarse data: NOT the source statement. -/
theorem eventually_isMinimalConfiguration_levelAverage_one_iff_of_mem_curry [Nonempty n]
    (ho : o.Nodup) (ho' : ∀ μ, μ ∈ o)
    {𝓜 : ℝ → ∀ N : ℕ, (LatticeLink (ι → ZMod (L * N)) ι → Matrix.specialUnitaryGroup n ℂ) →
      LatticeLink (ι → ZMod N) ι → Matrix.specialUnitaryGroup n ℂ}
    {G : Set (ℝ × ℝ)} (hG : G ∈ (𝓝[>] (0 : ℝ)).curry (𝓝[>] (0 : ℝ)))
    (hGeq : ∀ p ∈ G, ∀ ω : ℝ, IsBarycentricThreshold ι n L p.1 p.2 ω → ∀ (N : ℕ) [NeZero N],
      torusSpecialUnitaryExtendedBlockAverageMap p.1 p.2 ω L N = 𝓜 ω N) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ᶠ ω in 𝓝[>] (0 : ℝ), ∀ (ε₀ : ℝ) (m : ℕ), 0 < ε₀ →
      ε₀ * levelSpacing L 1 ^ 2 < ω →
      ∃ δ > 0, ∀ X : LatticeLink (ι → ZMod (towerSize L N m)) ι → Matrix.tracelessSelfAdjoint n,
        ‖X‖ < δ → ∀ U : LevelField ι n L N (m + 1 + 0),
          IsMinimalConfiguration levelWilsonAction
              (fun U ↦ 𝓜 ω (towerSize L N m) (levelAverage L N (m + 1) 0 U))
              (((smallFieldSet (Pi.single · 1) (Matrix.tracelessPartCLM n) ε₀ (levelSpacing L (0 +
                  1))).preimage toUnitaryLevelField)) (fun c ↦ expI (X c)) U ↔
            ∃ u : (ι → ZMod (L * towerSize L N m)) → Matrix.specialUnitaryGroup n ℂ,
              (∀ z, u (torusBlockCenter L (towerSize L N m) z) = 1) ∧
              U = gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u
                (selectedBackground n L (towerSize L N m) o
                  (barycentricCoarseLogC L (towerSize L N m) r) X) := by
  have hη : 0 < levelSpacing L 1 := by
    have := NeZero.pos L
    unfold levelSpacing
    positivity
  have hsmall : ∀ᶠ ω in 𝓝[>] (0 : ℝ),
      (((Fintype.card ι + 1) * L : ℕ) : ℝ) ^ 2 * (2 * ω) < 1 / 2 :=
    nhdsWithin_le_nhds ((by fun_prop : Continuous fun ω : ℝ ↦
      (((Fintype.card ι + 1) * L : ℕ) : ℝ) ^ 2 * (2 * ω)).continuousAt.eventually_lt
        continuousAt_const (by norm_num))
  filter_upwards [eventually_and_extendedBlockAverageMap_eq_of_mem_curry hG hGeq
    (eventually_isMinimalConfiguration_levelAverage_one_iff_extendedBlockAverageMap (ι := ι)
      (n := n) (L := L) (N := N) ho ho')] with r hr
  filter_upwards [hr, hsmall] with ω ⟨hP, he⟩ hω2 ε₀ m hε₀ hκω
  have hpos : 0 < ε₀ * levelSpacing L 1 ^ 2 := by positivity
  rw [← he (towerSize L N m)]
  exact hP ω ε₀ m hε₀ hκω (competitorBound_lt_mul_threshold hpos.le hκω)
    ((mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _)).trans_lt hω2)

/-- **The critical configurations of the first step at [CA]'s tolerance-free averaging map, in
[CA]'s order of choice** ([CA] I:L808–842). For a map `𝓜` of the threshold as in
`eventually_isMinimalConfiguration_levelAverage_one_iff_of_mem_curry` (witness:
`exists_eq_torusSpecialUnitaryExtendedBlockAverageMap`): for all small chart radii `r` and then
all small thresholds `ω`, the same for every class bound `ε₀ > 0` with `ε₀ L⁻² < ω` and every level
`m`, every critical configuration of the mixed data of the one-step maps `𝓜 ω` is, at the coarse
fields `exp (i X)` near `1`, the contour gauge of the selected background of the constraint (0.12)
`barycentricCoarseLogC r` (`eventually_isDomainStepCritical_univ_zero_eq_extendedBlockAverageMap` at
the pair `(r, κ_L ω)`;
J2 at `k = 0`, CMP 109 (2.2)–(2.3) at `Ω_j = T`, finest level `m + 1`). The chart radius `r` is
formalization data absent from the source; one averaging step,
volume-dependent neighbourhoods of the coarse data: NOT the source statement. -/
theorem eventually_isDomainStepCritical_univ_zero_eq_of_mem_curry [Nonempty n] (ho : o.Nodup)
    (ho' : ∀ μ, μ ∈ o)
    {𝓜 : ℝ → ∀ N : ℕ, (LatticeLink (ι → ZMod (L * N)) ι → Matrix.specialUnitaryGroup n ℂ) →
      LatticeLink (ι → ZMod N) ι → Matrix.specialUnitaryGroup n ℂ}
    {G : Set (ℝ × ℝ)} (hG : G ∈ (𝓝[>] (0 : ℝ)).curry (𝓝[>] (0 : ℝ)))
    (hGeq : ∀ p ∈ G, ∀ ω : ℝ, IsBarycentricThreshold ι n L p.1 p.2 ω → ∀ (N : ℕ) [NeZero N],
      torusSpecialUnitaryExtendedBlockAverageMap p.1 p.2 ω L N = 𝓜 ω N) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ᶠ ω in 𝓝[>] (0 : ℝ), ∀ (ε₀ : ℝ) (m : ℕ), 0 < ε₀ →
      ε₀ * levelSpacing L 1 ^ 2 < ω →
      ∃ δ > 0,
        ∀ crit : MixedField ι n L N (m + 1 + 0)
            (truncatedDomains (fun _ ↦ Finset.univ) (m + 1 + 0 - m)) → LevelField ι n L N (m + 1),
          IsDomainStepCritical ε₀ (fun _ ↦ Finset.univ) m crit
            (fun j (U : LevelField ι n L N (j + 1)) ↦ 𝓜 ω (towerSize L N j) U) →
          ∀ X : LatticeLink (ι → ZMod (towerSize L N m)) ι → Matrix.tracelessSelfAdjoint n,
            ‖X‖ < δ → crit (levelMixedField L N m fun c ↦ expI (X c)) =
              contourGaugeFix L (towerSize L N m)
                (selectedBackground n L (towerSize L N m) o
                  (barycentricCoarseLogC L (towerSize L N m) r) X) := by
  have hη : 0 < levelSpacing L 1 := by
    have := NeZero.pos L
    unfold levelSpacing
    positivity
  have hsmall : ∀ᶠ ω in 𝓝[>] (0 : ℝ),
      (((Fintype.card ι + 1) * L : ℕ) : ℝ) ^ 2 * (2 * ω) < 1 / 2 :=
    nhdsWithin_le_nhds ((by fun_prop : Continuous fun ω : ℝ ↦
      (((Fintype.card ι + 1) * L : ℕ) : ℝ) ^ 2 * (2 * ω)).continuousAt.eventually_lt
        continuousAt_const (by norm_num))
  filter_upwards [eventually_and_extendedBlockAverageMap_eq_of_mem_curry hG hGeq
    (eventually_isDomainStepCritical_univ_zero_eq_extendedBlockAverageMap (ι := ι) (n := n)
      (L := L) (N := N) ho ho')] with r hr
  filter_upwards [hr, hsmall] with ω ⟨hP, he⟩ hω2 ε₀ m hε₀ hκω
  have hpos : 0 < ε₀ * levelSpacing L 1 ^ 2 := by positivity
  have e : (fun j (U : LevelField ι n L N (j + 1)) ↦ 𝓜 ω (towerSize L N j) U) =
      fun j (U : LevelField ι n L N (j + 1)) ↦ torusSpecialUnitaryExtendedBlockAverageMap r
        ((((2 * Fintype.card ι * L : ℕ) : ℝ) ^ 2 * √(Fintype.card n) + 1) * ω) ω L
          (towerSize L N j) U :=
    funext fun j ↦ funext fun U ↦ (congrFun (he (towerSize L N j)) U).symm
  obtain ⟨δ, hδ, h⟩ := hP ω ε₀ m hε₀ hκω (competitorBound_lt_mul_threshold hpos.le hκω)
    ((mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _)).trans_lt hω2)
  exact ⟨δ, hδ, fun crit hcrit ↦ h crit (e ▸ hcrit)⟩

end LatticeGauge.LargeField
