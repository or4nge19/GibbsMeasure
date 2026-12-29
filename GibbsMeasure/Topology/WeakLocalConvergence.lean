/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.MeasureTheory.Measure.Portmanteau
public import GibbsMeasure.Topology.LocalConvergence

/-!
# Weak limits of locally dominated random fields are local limits

Georgii's topology of local convergence (4.2) and the weak topology of laws on `S → E` differ in
general: weak convergence controls only continuous tests. For a family of random fields that is
**locally dominated** — on each finite volume `Λ` eventually bounded on the `Λ`-local events by
one finite measure `ν Λ` (the hypothesis of Georgii's (4.10)) — the two agree on limits: a weak
limit is a limit in the topology of local convergence
(`MeasureTheory.GibbsMeasure.tendsto_withLocalConvergence_of_tendsto_of_eventually_le`), and a
weak cluster point is a cluster point for local convergence
(`MeasureTheory.GibbsMeasure.mapClusterPt_withLocalConvergence_of_mapClusterPt`). Expectations of
every bounded Borel local test therefore converge along a weakly convergent subfamily.

The proof pushes the family to the finite-volume configuration space `Λ → E`, where the domination
by the finite measure `ν Λ` turns weak convergence into convergence on every Borel set
(`MeasureTheory.ProbabilityMeasure.tendsto_measure_of_tendsto_of_eventually_le`).

This is the passage from weak to bounded-Borel local convergence in the local Gibbs limits of
YM4/LP (Lemma `lem:lp-compactness`, `YM4/LP/YM4_LP.tex` L257–266 and L289–297, upstream
`58f1e2e`): "the conditional density on any fixed window `D` is bounded by the exponential of the
oscillation … This gives a uniform bound for the marginal density relative to Haar on `G^D` …
approximation in Haar `L¹` … gives convergence of the expectations".
-/

@[expose] public section

open Filter Set Topology TopologicalSpace
open scoped ENNReal

namespace MeasureTheory.GibbsMeasure

variable {S E ι : Type*} [Countable S] [MeasurableSpace E] [TopologicalSpace E]
  [PseudoMetrizableSpace E] [SecondCountableTopology E] [BorelSpace E] {l : Filter ι}

/-- **Weak limits of locally dominated random fields are local limits.** If `μᵢ → μ` weakly and,
on every finite volume `Λ`, eventually `μᵢ ≤ ν Λ` on the `Λ`-local events for a finite measure
`ν Λ`, then `μᵢ → μ` in the topology of local convergence: `μᵢ(A) → μ(A)` for every local event
`A`. -/
theorem tendsto_withLocalConvergence_of_tendsto_of_eventually_le
    {μs : ι → ProbabilityMeasure (S → E)} {μ : ProbabilityMeasure (S → E)}
    (hμs : Tendsto μs l (𝓝 μ)) (ν : Finset S → Measure (S → E))
    [∀ Λ, IsFiniteMeasure (ν Λ)]
    (hdom : ∀ Λ : Finset S, ∀ᶠ i in l, ∀ ⦃A : Set (S → E)⦄,
      MeasurableSet[cylinderEvents (X := fun _ : S ↦ E) (Λ : Set S)] A →
      (μs i : Measure (S → E)) A ≤ ν Λ A) :
    Tendsto (fun i ↦ (WithSetwiseTopology.ofMeasure (μs i) : WithLocalConvergence S E)) l
      (𝓝 (WithSetwiseTopology.ofMeasure μ)) := by
  rw [tendsto_withLocalConvergence_iff]
  intro A hA
  obtain ⟨Λ, B, hB, rfl⟩ := mem_localEvents_iff_exists_finsetRestrict_preimage.1 hA
  have hc : Continuous (Λ.restrict (π := fun _ : S ↦ E)) := Finset.continuous_restrict Λ
  have hm : Measurable (Λ.restrict (π := fun _ : S ↦ E)) := hc.measurable
  have hmap := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous μs μ hμs hc
  have hle : ∀ᶠ i in l, ((μs i).map (Λ.restrict (π := fun _ : S ↦ E)) : Measure (Λ → E)) ≤
      (ν Λ).map (Λ.restrict (π := fun _ : S ↦ E)) := by
    filter_upwards [hdom Λ] with i hi
    refine Measure.le_iff.2 fun s hs ↦ ?_
    rw [ProbabilityMeasure.toMeasure_map, Measure.map_apply hm hs, Measure.map_apply hm hs]
    refine hi ?_
    rw [cylinderEvents_eq_comap_finsetRestrict]
    exact ⟨s, hs, rfl⟩
  have key := ProbabilityMeasure.tendsto_measure_of_tendsto_of_eventually_le hmap
    ((ν Λ).map (Λ.restrict (π := fun _ : S ↦ E))) hle hB
  simp only [ProbabilityMeasure.toMeasure_map, Measure.map_apply hm hB] at key
  exact key

/-- **Weak cluster points of locally dominated random fields are local cluster points.** A
cluster point `μ` of the family `μᵢ` in the weak topology is a cluster point of the same family in
the topology of local convergence, when on every finite volume `Λ` the family is eventually
dominated on the `Λ`-local events by a finite measure `ν Λ`. -/
theorem mapClusterPt_withLocalConvergence_of_mapClusterPt
    {μs : ι → ProbabilityMeasure (S → E)} {μ : ProbabilityMeasure (S → E)}
    (hcp : MapClusterPt μ l μs) (ν : Finset S → Measure (S → E)) [∀ Λ, IsFiniteMeasure (ν Λ)]
    (hdom : ∀ Λ : Finset S, ∀ᶠ i in l, ∀ ⦃A : Set (S → E)⦄,
      MeasurableSet[cylinderEvents (X := fun _ : S ↦ E) (Λ : Set S)] A →
      (μs i : Measure (S → E)) A ≤ ν Λ A) :
    MapClusterPt (WithSetwiseTopology.ofMeasure μ : WithLocalConvergence S E) l
      fun i ↦ WithSetwiseTopology.ofMeasure (μs i) := by
  obtain ⟨U, hUl, hU⟩ := mapClusterPt_iff_ultrafilter.1 hcp
  exact mapClusterPt_iff_ultrafilter.2 ⟨U, hUl,
    tendsto_withLocalConvergence_of_tendsto_of_eventually_le hU ν fun Λ ↦ (hdom Λ).filter_mono hUl⟩

end MeasureTheory.GibbsMeasure
