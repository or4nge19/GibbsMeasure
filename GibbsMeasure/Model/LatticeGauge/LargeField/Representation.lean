/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.MeasureTheory.Measure.PositiveSkeleton
public import GibbsMeasure.Model.LatticeGauge.LargeField.History

/-!
# Fixed-skeleton representations of the effective densities

The effective densities of T. Bałaban, CMP 119 (1988) 243, (2.18), are finite sums over
histories of operations `𝐓_k(h)` (iterated constrained integrations with cutoffs and gauge-fixing
deltas) applied to `exp A_k^h`. As measures, each history
contributes the push-forward of a weighted **skeleton** `κ_h`: the constrained integrations
flattened into one measure (`MeasureTheory.Measure.compProd_restrict_apply_univ_le_mul`,
`MeasureTheory.Measure.fibreKernel`), the deltas inside it, never as densities (research notes
RS4 §1.1, RS5 §2).

* `IsSkeletonRepresentation s κ w π ρ`: the family of measures `ρ z`, indexed by the exterior
  data `z`, is `∑_{h ∈ s} π_h * (κ_h.withDensity (w_h z))`, with measurable projections `π_h`
  and weights `w_h z` which are `κ_h`-a.e. nonzero (RS4 (1.0)–(1.1)); the skeletons `κ_h` do not
  depend on `z`. `IsHistoryRepresentation` adds that every label is an admissible history
  (`IsAdmissibleHistory`).
* **Mass** (`IsSkeletonRepresentation.apply_univ`): `ρ z (univ) = ∑_h ∫ w_h z dκ_h`.
* **The positivity dichotomy** (`IsSkeletonRepresentation.pos_or_eq_zero`, RS4 Theorem 1; the
  zero alternative missing from CMP 122 (1989) 355, p. 380): either `ρ z` has positive mass for
  every `z`, or `ρ z = 0` for every `z`.

**Owed for Bałaban's densities** (register row W118-8): a representation of the actual
`ρ_k` in this form. It needs the constrained kernels of CMP 119 (1.29)/(2.21) as kernels with a
common-fibre chart and exterior-independent cutoffs (RS5 §2, reconstructed at the
finite-matrix interface), the positivity of the real exponent at `(U, 0)` (Schwarz reflection,
`EffectiveActionData.IsSchwarzAt`), the small-field step on domains
(`SmallFieldStepOnDomains`, whose measure carries no factor of (2.17)), and the characteristic
functions of (2.18): `χ_k(Ω_k)` of (2.17) and the `χ_j` of CMP 122 (1989) 175, (1.3)–(1.4) on
the annuli `Ω_j^{-4} ∖ Ω_{j+1}^∼`, carried as restrictions of the skeletons (the outcomes of the
decompositions of unity, CMP 119 (3.2), `IsSkeletonRepresentation.restrict`), not as weights.
-/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal

namespace LatticeGauge.LargeField

variable {H Ξ Y Z : Type*} [MeasurableSpace Ξ] [MeasurableSpace Y]

/-- **A fixed-skeleton representation** (RS4 (1.0)–(1.1)) of a family of measures `ρ z`: for
every exterior datum `z`, `ρ z = ∑_{h ∈ s} (κ_h.withDensity (w_h z)).map π_h`, with measurable
projections and weights which are a.e. nonzero on the skeletons. -/
def IsSkeletonRepresentation (s : Finset H) (κ : H → Measure Ξ) (w : H → Z → Ξ → ℝ≥0∞)
    (π : H → Ξ → Y) (ρ : Z → Measure Y) : Prop :=
  (∀ h ∈ s, Measurable (π h)) ∧ (∀ h ∈ s, ∀ z, AEMeasurable (w h z) (κ h)) ∧
    (∀ h ∈ s, ∀ z, ∀ᵐ x ∂κ h, w h z x ≠ 0) ∧
    ∀ z, ρ z = ∑ h ∈ s, ((κ h).withDensity (w h z)).map (π h)

variable {s : Finset H} {κ : H → Measure Ξ} {w : H → Z → Ξ → ℝ≥0∞} {π : H → Ξ → Y}
  {ρ : Z → Measure Y}

/-- **The mass of a represented measure** is the sum of the weighted skeleton masses. -/
theorem IsSkeletonRepresentation.apply_univ (hρ : IsSkeletonRepresentation s κ w π ρ) (z : Z) :
    ρ z univ = ∑ h ∈ s, ∫⁻ x, w h z x ∂κ h := by
  rw [hρ.2.2.2 z, Measure.finsetSum_apply]
  refine Finset.sum_congr rfl fun h hh ↦ ?_
  rw [Measure.map_apply (hρ.1 h hh) MeasurableSet.univ, preimage_univ,
    withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]

/-- **The positivity dichotomy of a fixed-skeleton representation** (RS4 Theorem 1): either the
represented measures have positive mass for every exterior datum, or they all vanish. -/
theorem IsSkeletonRepresentation.pos_or_eq_zero (hρ : IsSkeletonRepresentation s κ w π ρ) :
    (∀ z, 0 < ρ z univ) ∨ ∀ z, ρ z = 0 := by
  rcases Measure.sum_withDensity_apply_univ_pos_or_forall_eq_zero s κ w hρ.2.1 hρ.2.2.1 with
    h | h
  · refine Or.inl fun z ↦ (h z).trans_eq ?_
    rw [hρ.apply_univ, Measure.finsetSum_apply]
    refine Finset.sum_congr rfl fun h _ ↦ ?_
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  · refine Or.inr fun z ↦ ?_
    rw [hρ.2.2.2 z]
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    rw [h i hi, withDensity_zero_left, Measure.map_zero]

/-- **A history representation**: a fixed-skeleton representation whose labels are admissible
histories ([CA] I Def `4.15:def-histories`). -/
def IsHistoryRepresentation {ι X : Type*} {Nc : ℕ → ℕ}
    (cell : (j : ℕ) → X → (ι → ZMod (Nc j))) (Nwait : ℕ → ℕ) (k : ℕ)
    (hist : H → (j : ℕ) → HistoryStep (ι → ZMod (Nc j))) (s : Finset H) (κ : H → Measure Ξ)
    (w : H → Z → Ξ → ℝ≥0∞) (π : H → Ξ → Y) (ρ : Z → Measure Y) : Prop :=
  IsSkeletonRepresentation s κ w π ρ ∧ ∀ h ∈ s, IsAdmissibleHistory cell (hist h) Nwait k

end LatticeGauge.LargeField
