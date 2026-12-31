/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
public import Mathlib.MeasureTheory.Function.L1Space.Integrable
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.GiryMonad
public import Mathlib.MeasureTheory.Measure.Support
public import Mathlib.Topology.UrysohnsLemma

/-!
# The support of a random measure and the support of its mean

The support of a measure is determined by the open sets of measure zero
(`MeasureTheory.Measure.support_eq_of_isTopologicalBasis`). Let `κ ω` be a random probability
measure. If every continuous `f ≥ 0` with a positive mean integral has a positive integral against
almost every `κ ω`, then almost every `κ ω` has the same support as the mean measure
(`MeasureTheory.ae_support_eq_support_bind`).

## References

* S. Franz, G. Parisi, F. Ricci-Tersenghi, *Replica symmetry breaking in long-range spin glasses:
  the Dyson hierarchical model and the one-dimensional ring, with and without a random field*,
  arXiv:2612.47081 (2026), and its Lean proof edition *Overlap fluctuations in a Gaussian field*
-/

public section

open Filter Set TopologicalSpace
open scoped Topology

namespace MeasureTheory

variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X]

/-- Two measures with the same null sets in a basis of the topology have the same support. -/
theorem Measure.support_eq_of_isTopologicalBasis {μ ν : Measure X} {B : Set (Set X)}
    (hB : IsTopologicalBasis B) (h : ∀ U ∈ B, μ U = 0 ↔ ν U = 0) : μ.support = ν.support := by
  have key {μ ν : Measure X} (h : ∀ U ∈ B, ν U = 0 → μ U = 0) : μ.support ⊆ ν.support := by
    intro x hx
    rw [mem_support_iff_forall] at hx ⊢
    intro U hU
    obtain ⟨V, hV, hxV, hVU⟩ := hB.mem_nhds_iff.1 hU
    refine lt_of_lt_of_le (pos_iff_ne_zero.2 fun h₀ ↦ ?_) (measure_mono hVU)
    exact (hx V (hB.mem_nhds hV hxV)).ne' (h V hV h₀)
  exact (key fun U hU ↦ (h U hU).2).antisymm (key fun U hU ↦ (h U hU).1)

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P] [BorelSpace X]
  [PseudoMetrizableSpace X] {κ : Ω → Measure X} [∀ ω, IsProbabilityMeasure (κ ω)]

/-- If every continuous function `f ≥ 0` with a positive mean integral has a positive integral
against almost every `κ ω`, an open set has mass zero for the mean measure if and only if it has
mass zero for almost every `κ ω`, and mass positive if and only if it has positive mass for almost
every `κ ω`. -/
theorem ae_measure_eq_zero_iff_bind (hκ : AEMeasurable κ P)
    (h : ∀ f : C(X, ℝ), (∀ x, f x ∈ Icc (0 : ℝ) 1) → 0 < ∫ ω, ∫ x, f x ∂κ ω ∂P →
      ∀ᵐ ω ∂P, 0 < ∫ x, f x ∂κ ω) {U : Set X} (hU : IsOpen U) :
    ∀ᵐ ω ∂P, κ ω U = 0 ↔ P.bind κ U = 0 := by
  have hm {s : Set X} (hs : MeasurableSet s) : AEMeasurable (fun ω ↦ κ ω s) P :=
    (Measure.measurable_coe hs).comp_aemeasurable hκ
  by_cases h₀ : P.bind κ U = 0
  · have h₁ := h₀
    rw [Measure.bind_apply hU.measurableSet hκ, lintegral_eq_zero_iff' (hm hU.measurableSet)] at h₁
    filter_upwards [h₁] with ω hω
    exact ⟨fun _ ↦ h₀, fun _ ↦ hω⟩
  let := pseudoMetrizableSpacePseudoMetric X
  obtain ⟨F, hFc, hFU, hF, -⟩ := hU.exists_iUnion_isClosed
  obtain ⟨k, hk⟩ : ∃ k, P.bind κ (F k) ≠ 0 := by
    by_contra! hk
    exact h₀ (by rw [← hF]; exact measure_iUnion_null hk)
  obtain ⟨f, hf₀, hf₁, hf⟩ := exists_continuous_zero_one_of_isClosed hU.isClosed_compl (hFc k)
    (disjoint_compl_left_iff_subset.2 (hFU k))
  have hfi (ω : Ω) : Integrable f (κ ω) :=
    .of_bound f.continuous.measurable.aestronglyMeasurable 1 (ae_of_all _ fun x ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (hf x).1]
      exact (hf x).2)
  -- the integral of `f` lies between the masses of `F k` and of `U`
  have hle (ω : Ω) : (κ ω).real (F k) ≤ ∫ x, f x ∂κ ω := by
    rw [← integral_indicator_one (hFc k).measurableSet]
    refine integral_mono ((integrable_const (1 : ℝ)).indicator (hFc k).measurableSet) (hfi ω)
      fun x ↦ ?_
    by_cases hx : x ∈ F k
    · simp [hx, hf₁ hx]
    · simpa [hx] using (hf x).1
  have hpos : 0 < ∫ ω, ∫ x, f x ∂κ ω ∂P := by
    have h₁ : 0 < ∫ ω, (κ ω).real (F k) ∂P := by
      have h₂ : ∫ ω, (κ ω).real (F k) ∂P = (P.bind κ (F k)).toReal := by
        rw [Measure.bind_apply (hFc k).measurableSet hκ]
        exact integral_toReal (hm (hFc k).measurableSet) (ae_of_all _ fun ω ↦ measure_lt_top _ _)
      rw [h₂]
      refine ENNReal.toReal_pos hk ?_
      rw [Measure.bind_apply (hFc k).measurableSet hκ]
      refine ne_top_of_le_ne_top (measure_ne_top P univ) ?_
      calc ∫⁻ ω, κ ω (F k) ∂P ≤ ∫⁻ _, 1 ∂P := lintegral_mono fun ω ↦ prob_le_one
        _ = P univ := by simp
    have h₃ : Measurable fun μ : Measure X ↦ ∫ x, f x ∂μ := by
      have h₄ (μ : Measure X) : ∫ x, f x ∂μ = (∫⁻ x, ENNReal.ofReal (f x) ∂μ).toReal :=
        integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun x ↦ (hf x).1)
          f.continuous.measurable.aestronglyMeasurable
      simp only [h₄]
      exact (Measure.measurable_lintegral f.continuous.measurable.ennreal_ofReal).ennreal_toReal
    refine h₁.trans_le (integral_mono_of_nonneg (ae_of_all _ fun ω ↦ measureReal_nonneg)
      (.of_bound (h₃.comp_aemeasurable hκ).aestronglyMeasurable 1 (ae_of_all _ fun ω ↦ ?_))
        (ae_of_all _ hle))
    rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun x ↦ (hf x).1)]
    calc ∫ x, f x ∂κ ω ≤ ∫ _, (1 : ℝ) ∂κ ω :=
          integral_mono (hfi ω) (integrable_const _) fun x ↦ (hf x).2
      _ = 1 := by simp
  filter_upwards [h f hf hpos] with ω hω
  refine ⟨fun h₁ ↦ absurd ?_ hω.ne', fun h₁ ↦ absurd h₁ h₀⟩
  refine integral_eq_zero_of_ae ?_
  filter_upwards [compl_mem_ae_iff.2 h₁] with x hx
  exact hf₀ hx

/-- **The support of a random probability measure is not random** if every continuous `f ≥ 0` with a
positive mean integral has a positive integral almost surely. -/
theorem ae_support_eq_support_bind [SecondCountableTopology X] (hκ : AEMeasurable κ P)
    (h : ∀ f : C(X, ℝ), (∀ x, f x ∈ Icc (0 : ℝ) 1) → 0 < ∫ ω, ∫ x, f x ∂κ ω ∂P →
      ∀ᵐ ω ∂P, 0 < ∫ x, f x ∂κ ω) : ∀ᵐ ω ∂P, (κ ω).support = (P.bind κ).support := by
  have h₁ : ∀ᵐ ω ∂P, ∀ U ∈ countableBasis X, κ ω U = 0 ↔ P.bind κ U = 0 :=
    (ae_ball_iff (countable_countableBasis X)).2 fun U hU ↦
      ae_measure_eq_zero_iff_bind hκ h (isOpen_of_mem_countableBasis hU)
  filter_upwards [h₁] with ω hω
  exact Measure.support_eq_of_isTopologicalBasis (isBasis_countableBasis X) hω

end MeasureTheory
