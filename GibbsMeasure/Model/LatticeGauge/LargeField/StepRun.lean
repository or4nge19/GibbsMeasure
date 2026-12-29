/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.StepTheorem

/-!
# The run of the large-field steps, `ρ_k = (𝐑 𝐓)^k ρ₀`

T. Bałaban's effective measures (CMP 119 (1988) 243, (0.1), (2.18); CMP 122 (1989) 175, (0.3))
are `ρ_{k+1} = 𝐑 𝐓 ρ_k`. The fields of `ρ_k` live on the lattice of the `k`-th step, so the type
changes with `k`: a run is indexed by a family `X : ℕ → Type*` of measurable spaces and a step
`step k : Measure (X k) → Measure (X (k + 1))` for each `k`, the `k`-th complete step
`largeFieldStep` (or `referenceStep`) with its own block average, outcomes and resamplings.

* `largeFieldRun step ρ₀ k`: `ρ₀` for `k = 0`, `step k (largeFieldRun step ρ₀ k)` for `k + 1`
  (`largeFieldRun_zero`, `largeFieldRun_succ`);
* `largeFieldRun_add`: the run of `k + j` steps is the run of the `j` steps after the `k`-th, from
  `ρ_k` (the family `X (k + ·)`);
* `largeFieldRun_apply_univ`, `isProbabilityMeasure_largeFieldRun`: steps preserving the mass give
  runs preserving the mass; the probability measures are preserved;
* `largeFieldRun_largeFieldStep_apply_univ`: for a run of complete steps `largeFieldStep`, each
  with a measurable block average, outcomes partitioning the coarse fields and normalised
  resamplings, `ρ_k(univ) = ρ₀(univ)` (CMP 122 (0.4), (1.102), iterated).

The operation `𝐑` of CMP 122 is the resampling by the island reference laws (`referenceStep`);
once its data exist at every step (the outcome sets, islands and actions of W118 O3 and W94 O2),
Bałaban's `ρ_k = (𝐑 𝐓)^k ρ₀` is `largeFieldRun (fun k ↦ referenceStep …) ρ₀ k`.
-/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal

namespace LatticeGauge.LargeField

variable {X : ℕ → Type*} [∀ k, MeasurableSpace (X k)]

/-- **The run of the large-field steps** `ρ_k = (𝐑 𝐓)^k ρ₀`: the `k`-th effective measure, on the
fields `X k` of the `k`-th lattice, from the steps
`step k : Measure (X k) → Measure (X (k + 1))`. -/
noncomputable def largeFieldRun (step : ∀ k, Measure (X k) → Measure (X (k + 1)))
    (ρ₀ : Measure (X 0)) : ∀ k, Measure (X k)
  | 0 => ρ₀
  | k + 1 => step k (largeFieldRun step ρ₀ k)

variable (step : ∀ k, Measure (X k) → Measure (X (k + 1))) (ρ₀ : Measure (X 0))

@[simp]
theorem largeFieldRun_zero : largeFieldRun step ρ₀ 0 = ρ₀ :=
  rfl

theorem largeFieldRun_succ (k : ℕ) :
    largeFieldRun step ρ₀ (k + 1) = step k (largeFieldRun step ρ₀ k) :=
  rfl

/-- **The run splits at the `k`-th step**: `ρ_{k+j}` is the run of the steps `k, k + 1, …` from
`ρ_k`, on the fields `X (k + ·)`. -/
theorem largeFieldRun_add (k j : ℕ) :
    largeFieldRun step ρ₀ (k + j) =
      largeFieldRun (X := fun i ↦ X (k + i)) (fun i ↦ step (k + i))
        (largeFieldRun step ρ₀ k) j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    change step (k + j) (largeFieldRun step ρ₀ (k + j)) = step (k + j) _
    rw [ih]

/-- **Steps preserving the mass give runs preserving the mass.** -/
theorem largeFieldRun_apply_univ (hstep : ∀ k (μ : Measure (X k)), step k μ univ = μ univ)
    (k : ℕ) : largeFieldRun step ρ₀ k univ = ρ₀ univ := by
  induction k with
  | zero => rfl
  | succ k ih => rw [largeFieldRun_succ, hstep, ih]

/-- **Runs of mass-preserving steps from a probability measure are probability measures.** -/
theorem isProbabilityMeasure_largeFieldRun [IsProbabilityMeasure ρ₀]
    (hstep : ∀ k (μ : Measure (X k)), step k μ univ = μ univ) (k : ℕ) :
    IsProbabilityMeasure (largeFieldRun step ρ₀ k) :=
  ⟨by rw [largeFieldRun_apply_univ step ρ₀ hstep, measure_univ]⟩

/-- **The run of complete steps preserves the mass** (CMP 122 (1989) 175, (0.4), (1.102), at
every step): let the `k`-th step be `largeFieldStep (M k) (os k) (E k) (lam k) (r k) (θ k)` from
the fields `X k` to the fields `X (k + 1)`, with a measurable block average, outcomes partitioning
the fine fields `X k` and normalised resamplings. Then `ρ_k(univ) = ρ₀(univ)`. -/
theorem largeFieldRun_largeFieldStep_apply_univ {O F : ℕ → Type*} [∀ k, MeasurableSpace (F k)]
    {M : ∀ k, X k → X (k + 1)} (hM : ∀ k, Measurable (M k)) {os : ∀ k, Finset (O k)}
    {E : ∀ k, O k → Set (X k)} (hE : ∀ k, ∀ o ∈ os k, MeasurableSet (E k o))
    (hdisj : ∀ k, ((os k : Set (O k))).PairwiseDisjoint (E k))
    (hcover : ∀ k x, ∃ o ∈ os k, x ∈ E k o) (lam : ∀ k, O k → Measure (F k))
    [∀ k o, SFinite (lam k o)] {r : ∀ k, O k → X (k + 1) → F k → ℝ≥0∞}
    (hr : ∀ k o, Measurable (Function.uncurry (r k o)))
    {θ : ∀ k, O k → X (k + 1) → F k → X (k + 1)}
    (hθ : ∀ k o, Measurable (Function.uncurry (θ k o)))
    (hnorm : ∀ k, ∀ o ∈ os k, ∀ x, ∫⁻ ξ, r k o x ξ ∂lam k o = 1) (k : ℕ) :
    largeFieldRun (fun k ↦ largeFieldStep (M k) (os k) (E k) (lam k) (r k) (θ k)) ρ₀ k univ =
      ρ₀ univ :=
  largeFieldRun_apply_univ _ ρ₀ (fun k μ ↦ largeFieldStep_apply_univ (hM k) (hE k) (hdisj k)
    (hcover k) (lam k) (hr k) (hθ k) (hnorm k) μ) k

end LatticeGauge.LargeField
