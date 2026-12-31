/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.MeasureTheory.Measure.Portmanteau
public import Mathlib.Probability.HasLaw

/-!
# Paths of random variables whose laws have a cluster point

Let `X i` be random variables on one probability space, with an arbitrary coupling. The probability
that `X i` eventually stays in a closed set is at most the mass that any cluster point of the laws
gives to the set. A property of the cluster points of the laws alone therefore forbids almost sure
convergence along every coupling.

## References

* S. Franz, G. Parisi, F. Ricci-Tersenghi, *Replica symmetry breaking in long-range spin glasses:
  the Dyson hierarchical model and the one-dimensional ring, with and without a random field*,
  arXiv:2612.47081 (2026), and its Lean proof edition *Overlap fluctuations in a Gaussian field*
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology ENNReal

namespace ProbabilityTheory

variable {Ω S : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [TopologicalSpace S]
  [MeasurableSpace S] [OpensMeasurableSpace S] [HasOuterApproxClosed S]
  {X : ℕ → Ω → S} {μ : ℕ → ProbabilityMeasure S} {ν : ProbabilityMeasure S}

/-- **The portmanteau inequality along paths.** -/
theorem measure_setOf_eventually_mem_le_of_mapClusterPt (hX : ∀ i, HasLaw (X i) (μ i) P)
    (hν : MapClusterPt ν atTop μ) {s : Set S} (hs : IsClosed s) :
    P {ω | ∀ᶠ i in atTop, X i ω ∈ s} ≤ (ν : Measure S) s := by
  have hset : {ω | ∀ᶠ i in atTop, X i ω ∈ s} = ⋃ n, {ω | ∀ i ≥ n, X i ω ∈ s} := by
    ext ω
    simp [eventually_atTop]
  have hmono : Monotone fun n ↦ {ω | ∀ i ≥ n, X i ω ∈ s} :=
    fun _ _ h _ hω i hi ↦ hω i (h.trans hi)
  rw [hset, hmono.measure_iUnion]
  refine iSup_le fun n ↦ le_of_forall_gt fun c hc ↦ ?_
  have hlt : ∀ᶠ ρ : ProbabilityMeasure S in 𝓝 ν, (ρ : Measure S) s < c := eventually_lt_of_limsup_lt
    ((ProbabilityMeasure.limsup_measure_closed_le_of_tendsto tendsto_id hs).trans_lt hc)
  obtain ⟨i, hi, hin⟩ := ((mapClusterPt_iff_frequently.mp hν _ hlt).and_eventually
    (eventually_ge_atTop n)).exists
  have hsub : {ω | ∀ i ≥ n, X i ω ∈ s} ⊆ X i ⁻¹' s := fun ω hω ↦ hω i hin
  refine (measure_mono hsub).trans_lt ?_
  rwa [← Measure.map_apply_of_aemeasurable (hX i).aemeasurable hs.measurableSet, (hX i).map_eq]

/-- If a cluster point of the laws gives no mass to the zeros of a continuous `f`, almost no path
has `f (X i) → 0`, whatever the coupling is. -/
theorem ae_not_tendsto_zero_of_mapClusterPt (hX : ∀ i, HasLaw (X i) (μ i) P)
    (hν : MapClusterPt ν atTop μ) {f : S → ℝ} (hf : Continuous f)
    (h₀ : ∀ᵐ x ∂(ν : Measure S), 0 < f x) :
    ∀ᵐ ω ∂P, ¬ Tendsto (fun i ↦ f (X i ω)) atTop (𝓝 0) := by
  let s (n : ℕ) : Set S := {x | f x ≤ 1 / ((n : ℝ) + 1)}
  have hs (n : ℕ) : IsClosed (s n) := isClosed_le hf continuous_const
  have hanti : Antitone s := fun m n hmn x (hx : f x ≤ 1 / ((n : ℝ) + 1)) ↦
    show f x ≤ 1 / ((m : ℝ) + 1) from
      hx.trans (one_div_le_one_div_of_le (by positivity) (by gcongr))
  have hzero : (ν : Measure S) (⋂ n, s n) = 0 := by
    have hsub : ⋂ n, s n ⊆ {x | ¬ 0 < f x} := fun x hx hpos ↦ by
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt hpos
      exact hn.not_ge (mem_iInter.mp hx n)
    exact measure_mono_null hsub (ae_iff.mp h₀)
  rw [ae_iff, ← nonpos_iff_eq_zero, ← hzero, hanti.measure_iInter
    (fun n ↦ (hs n).measurableSet.nullMeasurableSet) ⟨0, measure_ne_top _ _⟩]
  refine le_iInf fun n ↦ le_trans (measure_mono fun ω hω ↦ ?_)
    (measure_setOf_eventually_mem_le_of_mapClusterPt hX hν (hs n))
  exact ((not_not.mp hω).eventually (gt_mem_nhds (by positivity))).mono fun _ h ↦ h.le

end ProbabilityTheory
