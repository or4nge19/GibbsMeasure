/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.MeasureTheory.Measure.Portmanteau
public import Mathlib.MeasureTheory.Measure.Regular

/-!
# Weak convergence under a uniform domination converges on every Borel set

On a pseudo-metrizable space, weak convergence of probability measures `μᵢ → μ` gives
`μᵢ(B) → μ(B)` only for `μ`-continuity sets `B`. If moreover the `μᵢ` are eventually dominated by
one finite measure `λ`, the convergence holds for **every** Borel set `B`
(`MeasureTheory.ProbabilityMeasure.tendsto_measure_of_tendsto_of_eventually_le`): `λ` is regular,
so `B` lies between a closed `F ⊆ B` and an open `U ⊇ B` of small `λ`-measure differences, on which
the domination makes the `μᵢ`-measure differences uniformly small, and the portmanteau bounds
`limsup μᵢ(F) ≤ μ(F)`, `μ(U) ≤ liminf μᵢ(U)` close the argument.

This is the step "for a bounded Borel function on `G^D`, approximation in Haar `L¹` by continuous
functions now gives convergence of the expectations" of the local Gibbs limits of YM4/LP
(`YM4/LP/YM4_LP.tex` L289–297, upstream `58f1e2e`), for the uniform marginal-density bound.
-/

@[expose] public section

open Filter Set Topology TopologicalSpace
open scoped ENNReal NNReal

namespace MeasureTheory.ProbabilityMeasure

variable {Ω ι : Type*} [MeasurableSpace Ω] [TopologicalSpace Ω] [PseudoMetrizableSpace Ω]
  [BorelSpace Ω] {L : Filter ι}

/-- **Weak convergence under a uniform domination converges on every Borel set.** If
`μᵢ → μ` weakly and eventually `μᵢ ≤ λ` for one finite measure `λ`, then `μᵢ(B) → μ(B)` for every
measurable `B`. -/
theorem tendsto_measure_of_tendsto_of_eventually_le {μ : ProbabilityMeasure Ω}
    {μs : ι → ProbabilityMeasure Ω} (hμs : Tendsto μs L (𝓝 μ)) (lam : Measure Ω)
    [IsFiniteMeasure lam] (hle : ∀ᶠ i in L, (μs i : Measure Ω) ≤ lam) {B : Set Ω}
    (hB : MeasurableSet B) :
    Tendsto (fun i ↦ (μs i : Measure Ω) B) L (𝓝 ((μ : Measure Ω) B)) := by
  have hμB : (μ : Measure Ω) B ≠ ∞ := measure_ne_top _ _
  refine tendsto_order.2 ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
  · obtain ⟨r, hr0, hr⟩ := ENNReal.lt_iff_exists_add_pos_lt.1 ha
    obtain ⟨U, hBU, hUo, -, hUB⟩ :=
      hB.exists_isOpen_sdiff_lt (μ := lam) (measure_ne_top _ _) (ENNReal.coe_ne_zero.2 hr0.ne')
    have hlim := le_liminf_measure_open_of_tendsto hμs hUo
    have hev : ∀ᶠ i in L, a + r < (μs i : Measure Ω) U :=
      eventually_lt_of_lt_liminf (hr.trans_le ((measure_mono hBU).trans hlim))
    filter_upwards [hev, hle] with i hi hil
    have hsplit : (μs i : Measure Ω) U ≤ (μs i : Measure Ω) B + r :=
      (measure_le_inter_add_sdiff _ U B).trans (add_le_add (measure_mono inter_subset_right)
        ((hil (U \ B)).trans hUB.le))
    exact (ENNReal.add_lt_add_iff_right ENNReal.coe_ne_top).1 (hi.trans_le hsplit)
  · obtain ⟨r, hr0, hr⟩ := ENNReal.lt_iff_exists_add_pos_lt.1 hb
    have hr2 : ((r : ℝ≥0∞) / 2) ≠ 0 := (ENNReal.half_pos (ENNReal.coe_ne_zero.2 hr0.ne')).ne'
    obtain ⟨F, hFB, hFc, hBF⟩ :=
      hB.exists_isClosed_sdiff_lt (μ := lam) (measure_ne_top _ _) hr2
    have hlim := limsup_measure_closed_le_of_tendsto hμs hFc
    have hev : ∀ᶠ i in L, (μs i : Measure Ω) F < (μ : Measure Ω) B + r / 2 :=
      eventually_lt_of_limsup_lt (hlim.trans_lt ((measure_mono hFB).trans_lt
        (ENNReal.lt_add_right hμB hr2)))
    filter_upwards [hev, hle] with i hi hil
    calc (μs i : Measure Ω) B ≤ (μs i : Measure Ω) (B ∩ F) + (μs i : Measure Ω) (B \ F) :=
          measure_le_inter_add_sdiff _ B F
      _ < ((μ : Measure Ω) B + r / 2) + r / 2 :=
          ENNReal.add_lt_add_of_lt_of_le (by finiteness)
            ((measure_mono inter_subset_right).trans_lt hi) ((hil (B \ F)).trans hBF.le)
      _ = (μ : Measure Ω) B + r := by rw [add_assoc, ENNReal.add_halves]
      _ < b := hr

end MeasureTheory.ProbabilityMeasure
