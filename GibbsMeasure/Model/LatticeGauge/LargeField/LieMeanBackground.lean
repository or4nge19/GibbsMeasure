/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.ExtendedBlockAverage.LieMean
public import GibbsMeasure.Model.LatticeGauge.LargeField.MinimalBackground

/-!
# The background field at the Lie-mean `𝓜`

[CA] I:L808–842 (`theorem_0_complete_account_raw_I.tex` @5d883a6) fixes the threshold `ω_M(L)`
once and `𝓜` is one map of it; the minimal configuration of `𝓜` is [CA]'s background
configuration (I:L1008–1010). The carrier proves the minimum theorem (CMP 102 Theorem 1 at the
average (0.12)) and the minimal and critical configurations of one step at the extended block
average of a pair of tolerances `(r, ε)`. This file states them in [CA]'s order of choice at a
tolerance-free map `𝓜` (any map that is the extended block average at every pair of a set `G` of
tolerances, all small `r` then all small `ε`, at which the threshold is admissible), with the
competitor conditions discharged by `ω` small (`competitorBound_lt_mul_threshold`), and then AT
the Lie-mean `𝓜` (`lieMeanExtendedBlockAverageMap ω`) for `SU(2)`
(`exists_mem_curry_extendedBlockAverageMap_eq_lieMean_fin_two`):

* `LatticeGauge.eventually_selectedBackground_isMin_of_mem_curry` and its instance
  `LatticeGauge.eventually_selectedBackground_isMin_lieMeanExtendedBlockAverageMap_fin_two`;
* `LatticeGauge.LargeField.eventually_isMinimalConfiguration_levelAverage_one_iff_lieMean_fin_two`
  (the minimal configurations of one step of a level, the one-step map `𝓜 ω` read on
  `levelAverage`);
* `LatticeGauge.LargeField.eventually_isDomainStepCritical_univ_zero_eq_lieMean_fin_two` (the
  critical configurations of the first step for the one-step maps
  `fun j U ↦ lieMeanExtendedBlockAverageMap ω L (towerSize L N j) U`).

The chart radius `r` of the constraint (0.12) (`barycentricCoarseLogC r`) is formalization data
absent from the source (the contour gauge of the critical configurations reads the means (0.10) in
`sl(n, ℂ)`, no tolerance, W118 r108); one averaging step, volume-dependent neighbourhoods of the
coarse data, `SU(2)` only: NOT the source statements (Divergences DEF-AVERAGE-BRANCH). For `n ≥ 3`
the identification of the carrier's map with [CA]'s off `S_c(ω)` is open (intrinsic against
principal logarithms). -/

@[expose] public section

noncomputable section

open Filter Topology
open scoped Matrix.Norms.L2Operator

namespace LatticeGauge

variable {ι n : Type*} [Fintype ι] [LinearOrder ι] [Fintype n] [DecidableEq n] {L : ℕ}
  {o : List ι}

/-- **The minimum property at a tolerance-free averaging map, in [CA]'s order of choice**
([CA] I:L808–842). For a map `𝓜` of the threshold that is the extended block average at every
pair of a set `G` of tolerances (all small `r`, then all small `ε`) at which the threshold is
admissible: for all small chart radii `r` and then all small thresholds `ω`, on every torus and
for every competitor tolerance `0 < κ < ω`, for `X` near `0` the map `𝓜 ω` of the selected
background of the constraint (0.12) `barycentricCoarseLogC r` is `exp (i X)`, and among the special
unitary fields with every plaquette within `κ` of `1` and `𝓜 ω U = exp (i X)` it minimises the
Wilson action, every minimiser being its gauge transform by a transformation equal to `1` at the
block centres (`eventually_selectedBackground_isMin_extendedBlockAverageMap` at the pair
`(r, κ_L ω)`, `eventually_and_extendedBlockAverageMap_eq_of_mem_curry`; the competitor bounds
by `competitorBound_lt_mul_threshold` and `ω` small). One averaging step, volume-dependent
neighbourhoods: NOT the source statement. -/
theorem eventually_selectedBackground_isMin_of_mem_curry [Nonempty n] [NeZero L]
    (ho : o.Nodup) (ho' : ∀ μ, μ ∈ o)
    {𝓜 : ℝ → ∀ N : ℕ, (LatticeLink (ι → ZMod (L * N)) ι → Matrix.specialUnitaryGroup n ℂ) →
      LatticeLink (ι → ZMod N) ι → Matrix.specialUnitaryGroup n ℂ}
    {G : Set (ℝ × ℝ)} (hG : G ∈ (𝓝[>] (0 : ℝ)).curry (𝓝[>] (0 : ℝ)))
    (hGeq : ∀ p ∈ G, ∀ ω : ℝ, IsBarycentricThreshold ι n L p.1 p.2 ω → ∀ (N : ℕ) [NeZero N],
      torusSpecialUnitaryExtendedBlockAverageMap p.1 p.2 ω L N = 𝓜 ω N) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ᶠ ω in 𝓝[>] (0 : ℝ), ∀ (N : ℕ) [NeZero N] (κ : ℝ), 0 < κ → κ < ω →
      ∀ᶠ X in 𝓝 (0 : LatticeLink (ι → ZMod N) ι → Matrix.tracelessSelfAdjoint n),
        𝓜 ω N (LargeField.selectedBackground n L N o (barycentricCoarseLogC L N r) X) =
          (fun c ↦ Matrix.specialUnitaryGroup.expI (X c)) ∧
        ∀ U : LatticeLink (ι → ZMod (L * N)) ι → Matrix.specialUnitaryGroup n ℂ,
          (∀ p, ‖((plaquetteHolonomy (Pi.single · 1) U p : Matrix.specialUnitaryGroup n ℂ) :
            Matrix n n ℂ) - 1‖ ≤ κ) →
          𝓜 ω N U = (fun c ↦ Matrix.specialUnitaryGroup.expI (X c)) →
          plaquetteAction (Pi.single · 1) (Complex.reCLM ∘L (traceCLM n).restrictScalars ℝ)
              Finset.univ (toUnitaryField
                (LargeField.selectedBackground n L N o (barycentricCoarseLogC L N r) X)) ≤
            plaquetteAction (Pi.single · 1) (Complex.reCLM ∘L (traceCLM n).restrictScalars ℝ)
              Finset.univ (toUnitaryField U) ∧
          (plaquetteAction (Pi.single · 1) (Complex.reCLM ∘L (traceCLM n).restrictScalars ℝ)
              Finset.univ (toUnitaryField U) =
            plaquetteAction (Pi.single · 1) (Complex.reCLM ∘L (traceCLM n).restrictScalars ℝ)
              Finset.univ (toUnitaryField
                (LargeField.selectedBackground n L N o (barycentricCoarseLogC L N r) X)) →
            ∃ u : (ι → ZMod (L * N)) → Matrix.specialUnitaryGroup n ℂ,
              (∀ z, u (torusBlockCenter L N z) = 1) ∧
              U = gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u
                (LargeField.selectedBackground n L N o (barycentricCoarseLogC L N r) X)) := by
  have hsmall : ∀ᶠ ω in 𝓝[>] (0 : ℝ),
      (((Fintype.card ι + 1) * L : ℕ) : ℝ) ^ 2 * (2 * ω) < 1 / 2 :=
    nhdsWithin_le_nhds ((by fun_prop : Continuous fun ω : ℝ ↦
      (((Fintype.card ι + 1) * L : ℕ) : ℝ) ^ 2 * (2 * ω)).continuousAt.eventually_lt
        continuousAt_const (by norm_num))
  filter_upwards [eventually_and_extendedBlockAverageMap_eq_of_mem_curry hG hGeq
    (eventually_selectedBackground_isMin_extendedBlockAverageMap (ι := ι) (n := n) (L := L)
      ho ho')] with r hr
  filter_upwards [hr, hsmall] with ω ⟨hP, he⟩ hω2 N _ κ hκ hκω
  rw [← he N]
  exact hP ω N κ hκ hκω (competitorBound_lt_mul_threshold hκ.le hκω)
    ((mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _)).trans_lt hω2)

/-- **The minimum property at the Lie-mean `𝓜`, for `SU(2)`** ([CA] I:L808–842, `𝓜`
the definition `lieMeanExtendedBlockAverageMap ω`: the Lie mean in `sl(2, ℂ)`, intrinsic
logarithms, no tolerances): for all small chart radii `r` and then all small thresholds `ω`, on
every torus and for every competitor tolerance `0 < κ < ω`, for `X` near `0` the Lie-mean `𝓜 ω`
of the selected background of `barycentricCoarseLogC r` is `exp (i X)`, and among the special
unitary fields with every plaquette within `κ` of `1` and `𝓜 ω U = exp (i X)` it minimises the
Wilson action, every minimiser being its gauge transform by a transformation equal to `1` at the
block centres (`eventually_selectedBackground_isMin_of_mem_curry` at
`exists_mem_curry_extendedBlockAverageMap_eq_lieMean_fin_two`). The chart radius `r` is
formalization data absent from the source; one averaging step, volume-dependent neighbourhoods,
`SU(2)`: NOT the source statement. -/
theorem eventually_selectedBackground_isMin_lieMeanExtendedBlockAverageMap_fin_two [NeZero L]
    (ho : o.Nodup) (ho' : ∀ μ, μ ∈ o) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ᶠ ω in 𝓝[>] (0 : ℝ), ∀ (N : ℕ) [NeZero N] (κ : ℝ), 0 < κ → κ < ω →
      ∀ᶠ X in 𝓝 (0 : LatticeLink (ι → ZMod N) ι → Matrix.tracelessSelfAdjoint (Fin 2)),
        lieMeanExtendedBlockAverageMap ω L N
            (LargeField.selectedBackground (Fin 2) L N o (barycentricCoarseLogC L N r) X) =
          (fun c ↦ Matrix.specialUnitaryGroup.expI (X c)) ∧
        ∀ U : LatticeLink (ι → ZMod (L * N)) ι → Matrix.specialUnitaryGroup (Fin 2) ℂ,
          (∀ p, ‖((plaquetteHolonomy (Pi.single · 1) U p :
            Matrix.specialUnitaryGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) - 1‖ ≤ κ) →
          lieMeanExtendedBlockAverageMap ω L N U =
            (fun c ↦ Matrix.specialUnitaryGroup.expI (X c)) →
          plaquetteAction (Pi.single · 1)
              (Complex.reCLM ∘L (traceCLM (Fin 2)).restrictScalars ℝ) Finset.univ
              (toUnitaryField (LargeField.selectedBackground (Fin 2) L N o
                (barycentricCoarseLogC L N r) X)) ≤
            plaquetteAction (Pi.single · 1)
              (Complex.reCLM ∘L (traceCLM (Fin 2)).restrictScalars ℝ) Finset.univ
              (toUnitaryField U) ∧
          (plaquetteAction (Pi.single · 1)
              (Complex.reCLM ∘L (traceCLM (Fin 2)).restrictScalars ℝ) Finset.univ
              (toUnitaryField U) =
            plaquetteAction (Pi.single · 1)
              (Complex.reCLM ∘L (traceCLM (Fin 2)).restrictScalars ℝ) Finset.univ
              (toUnitaryField (LargeField.selectedBackground (Fin 2) L N o
                (barycentricCoarseLogC L N r) X)) →
            ∃ u : (ι → ZMod (L * N)) → Matrix.specialUnitaryGroup (Fin 2) ℂ,
              (∀ z, u (torusBlockCenter L N z) = 1) ∧
              U = gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u
                (LargeField.selectedBackground (Fin 2) L N o (barycentricCoarseLogC L N r) X)) := by
  obtain ⟨G, hG, -, hGeq⟩ := exists_mem_curry_extendedBlockAverageMap_eq_lieMean_fin_two
    (ι := ι) (L := L)
  exact eventually_selectedBackground_isMin_of_mem_curry
    (𝓜 := fun ω N ↦ lieMeanExtendedBlockAverageMap ω L N) ho ho' hG hGeq

namespace LargeField

open Matrix.specialUnitaryGroup

variable {N : ℕ} [NeZero L] [NeZero N]

/-- **The minimal configurations of one step of a level at the Lie-mean `𝓜`, for
`SU(2)`** ([CA] I:L808–842, I:L1008–1010; `𝓜 = lieMeanExtendedBlockAverageMap ω`): for all small
chart radii `r` and then all small thresholds `ω`, the same for every class bound `ε₀ > 0` with
`ε₀ L⁻² < ω` and every level `m`, near the flat field the minimal configurations of `exp (i X)`
for the one-step map `𝓜 ω` on the small-field set (1.2) are the gauge orbit of the selected
background of the constraint (0.12) `barycentricCoarseLogC r`
(`eventually_isMinimalConfiguration_levelAverage_one_iff_of_mem_curry` at
`exists_mem_curry_extendedBlockAverageMap_eq_lieMean_fin_two`). The chart radius `r` is
formalization data absent from the source; one averaging step, volume-dependent neighbourhoods of
the coarse data, `SU(2)`: NOT the source statement. -/
theorem eventually_isMinimalConfiguration_levelAverage_one_iff_lieMean_fin_two (ho : o.Nodup)
    (ho' : ∀ μ, μ ∈ o) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ᶠ ω in 𝓝[>] (0 : ℝ), ∀ (ε₀ : ℝ) (m : ℕ), 0 < ε₀ →
      ε₀ * levelSpacing L 1 ^ 2 < ω →
      ∃ δ > 0,
        ∀ X : LatticeLink (ι → ZMod (towerSize L N m)) ι → Matrix.tracelessSelfAdjoint (Fin 2),
        ‖X‖ < δ → ∀ U : LevelField ι (Fin 2) L N (m + 1 + 0),
          IsMinimalConfiguration levelWilsonAction
              (fun U ↦ lieMeanExtendedBlockAverageMap ω L (towerSize L N m)
                (levelAverage L N (m + 1) 0 U))
              (((smallFieldSet (Pi.single · 1) (Matrix.tracelessPartCLM (Fin 2)) ε₀
                (levelSpacing L (0 + 1))).preimage toUnitaryLevelField)) (fun c ↦ expI (X c)) U ↔
            ∃ u : (ι → ZMod (L * towerSize L N m)) → Matrix.specialUnitaryGroup (Fin 2) ℂ,
              (∀ z, u (torusBlockCenter L (towerSize L N m) z) = 1) ∧
              U = gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u
                (selectedBackground (Fin 2) L (towerSize L N m) o
                  (barycentricCoarseLogC L (towerSize L N m) r) X) := by
  obtain ⟨G, hG, -, hGeq⟩ := exists_mem_curry_extendedBlockAverageMap_eq_lieMean_fin_two
    (ι := ι) (L := L)
  exact eventually_isMinimalConfiguration_levelAverage_one_iff_of_mem_curry
    (𝓜 := fun ω N ↦ lieMeanExtendedBlockAverageMap ω L N) (N := N) ho ho' hG hGeq

/-- **The critical configurations of the first step at the Lie-mean `𝓜`, for
`SU(2)`** ([CA] I:L808–842; J2 at `k = 0`, CMP 109 (2.2)–(2.3) at `Ω_j = T`, finest level
`m + 1`): for all small chart radii `r` and then all small thresholds `ω`, the same for all
bounds `ε₀ > 0` of the class with `ε₀ L⁻² < ω` and every level `m`, every critical
configuration of the mixed data of the one-step maps
`fun j U ↦ lieMeanExtendedBlockAverageMap ω L (towerSize L N j) U` is, at the coarse fields
`exp (i X)` near `1`, the contour gauge (on the means (0.10) in `sl(2, ℂ)`, no tolerance) of the
selected background of `barycentricCoarseLogC r`
(`eventually_isDomainStepCritical_univ_zero_eq_of_mem_curry` at
`exists_mem_curry_extendedBlockAverageMap_eq_lieMean_fin_two`). The chart radius `r` is
formalization data absent from the source; one averaging step,
volume-dependent neighbourhoods of the coarse data, `SU(2)`: NOT the source statement. -/
theorem eventually_isDomainStepCritical_univ_zero_eq_lieMean_fin_two (ho : o.Nodup)
    (ho' : ∀ μ, μ ∈ o) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ᶠ ω in 𝓝[>] (0 : ℝ), ∀ (ε₀ : ℝ) (m : ℕ), 0 < ε₀ →
      ε₀ * levelSpacing L 1 ^ 2 < ω →
      ∃ δ > 0,
        ∀ crit : MixedField ι (Fin 2) L N (m + 1 + 0)
            (truncatedDomains (fun _ ↦ Finset.univ) (m + 1 + 0 - m)) →
              LevelField ι (Fin 2) L N (m + 1),
          IsDomainStepCritical ε₀ (fun _ ↦ Finset.univ) m crit
            (fun j (U : LevelField ι (Fin 2) L N (j + 1)) ↦
              lieMeanExtendedBlockAverageMap ω L (towerSize L N j) U) →
          ∀ X : LatticeLink (ι → ZMod (towerSize L N m)) ι → Matrix.tracelessSelfAdjoint (Fin 2),
            ‖X‖ < δ → crit (levelMixedField L N m fun c ↦ expI (X c)) =
              contourGaugeFix L (towerSize L N m)
                (selectedBackground (Fin 2) L (towerSize L N m) o
                  (barycentricCoarseLogC L (towerSize L N m) r) X) := by
  obtain ⟨G, hG, -, hGeq⟩ := exists_mem_curry_extendedBlockAverageMap_eq_lieMean_fin_two
    (ι := ι) (L := L)
  exact eventually_isDomainStepCritical_univ_zero_eq_of_mem_curry
    (𝓜 := fun ω N ↦ lieMeanExtendedBlockAverageMap ω L N) (N := N) ho ho' hG hGeq

end LargeField

end LatticeGauge
