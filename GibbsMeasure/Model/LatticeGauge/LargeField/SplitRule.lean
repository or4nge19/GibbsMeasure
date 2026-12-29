/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.OldTerms
public import Mathlib.Topology.MetricSpace.HausdorffDistance

/-!
# The split rule at a large-field operation, and the zone of the rim

Two pieces of [CA] Lemma 10.3:lem-vector-rim that read neither Bałaban's estimates nor his
renormalisation operations.

**(ii), no cut under the split rule.** At the large-field operation `𝐑_k` and a large-field region
`Z`, the exponent is split into a first part, which may read the variables integrated in `Z`, and a
second part, which must not; the split rule sends a unit `v` to the first part iff its read set
meets `Z` ([CA] (10.3:eq-vector-production-bounds-a)). For a finite family of local units
(`f v` reads the field only on `R v`):

* `splitFirst_add_splitSecond`: **no unit is cut**, the exponent is the sum of the two parts, each
  unit lying wholly in one of them;
* `splitSecond_congr`: **the second part does not read the variables of `Z`**: two fields equal off
  `Z` give the same second part.

For the stored terms of the effective action (`StoredTerm`, W118's `OldTerms.lean`), with their read
sets `StoredTerm.readLinks` and the locality `StoredTerm.value_congr`, this is
`storedSplitSecond_congr`.

**(i), the zone of the rim.** If `Λ^®` is `Λ` with the layer of width `a` along its boundary
removed, `Λ^® = {x ∈ Λ | dist(x, Λᶜ) > a}`, a point within distance `1` of both `Λ^®` and its
complement lies in `Λ`, and if `dist(Λᶜ, Ω′) ≥ 2a` with `a > 1` it lies outside `Ω′`
(`mem_and_not_mem_of_near_erodedFrontier`). With `Ω′ = Ω_{j+1} ⊆ Λ = Λ_j ⊆ Ω_j` and the label
geometry of CMP 119 (p. 256, `dist(∂Ω_{j+1}, ∂Λ_j) ≥ 2MR_j`, the removed layer of width `MR_j`),
the rim of `Λ_j^®` lies in zone `j`. [CA] displays `dist(Λ_j^c, Ω_{j+1}) ≥ 8LŘ_{j+1} ≥ 8Ř_j`
without the factor `M` of the removed layer; the bound used here is CMP 119's.

**Not here.** That a `♯`-core in its part is a function of one background along one chain, and
that the re-localisation lemmas of [CA] apply to it: they read objects of [CA] §10.3 (the
re-localisation lemma, the `♯`-cores) that have no Lean form, and Bałaban's R-operation (W118).
-/

@[expose] public section

noncomputable section

open Finset

namespace LatticeGauge.LargeField

/-! ### The split rule -/

section Split

variable {V Λ G β : Type*} [AddCommMonoid β] (s : Finset V) (R : V → Set Λ)
  (f : V → (Λ → G) → β) (Z : Set Λ)

open Classical in
/-- **The first part** of the exponent at a region `Z`: the units whose read set meets `Z`. -/
def splitFirst (U : Λ → G) : β :=
  ∑ v ∈ s with (R v ∩ Z).Nonempty, f v U

open Classical in
/-- **The second part** of the exponent at a region `Z`: the units whose read set misses `Z`. -/
def splitSecond (U : Λ → G) : β :=
  ∑ v ∈ s with ¬ (R v ∩ Z).Nonempty, f v U

/-- **No unit is cut by the split rule**: the exponent is the sum of the two parts. -/
theorem splitFirst_add_splitSecond (U : Λ → G) :
    splitFirst s R f Z U + splitSecond s R f Z U = ∑ v ∈ s, f v U := by
  classical
  exact sum_filter_add_sum_filter_not s _ _

/-- **The second part does not read the variables of `Z`**: for local units, two fields equal off
`Z` give the same second part. -/
theorem splitSecond_congr (hf : ∀ v ∈ s, ∀ U U' : Λ → G, (∀ m ∈ R v, U m = U' m) →
      f v U = f v U')
    {U U' : Λ → G} (h : ∀ m ∉ Z, U m = U' m) :
    splitSecond s R f Z U = splitSecond s R f Z U' := by
  classical
  refine sum_congr rfl fun v hv ↦ ?_
  rw [mem_filter, Set.not_nonempty_iff_eq_empty] at hv
  refine hf v hv.1 U U' fun m hm ↦ h m fun hmZ ↦ ?_
  have : m ∈ R v ∩ Z := ⟨hm, hmZ⟩
  rw [hv.2] at this
  exact this

end Split

/-! ### The stored terms -/

section Stored

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [LinearOrder ι] {t M L : ℕ}
  {A : Type*} [CStarAlgebra A] [NeZero t] (proj : A →L[ℂ] A)

omit [LinearOrder ι] [NeZero t] in
/-- **The second part of a family of stored terms does not read the variables of `Z`**: under the
split rule by read sets, for data local at the levels of the terms, two fields equal off `Z` give
the same second part. -/
theorem storedSplitSecond_congr {B : EffectiveActionData ι A t M L}
    (s : Finset (StoredTerm (ι := ι) t M L)) (hB : ∀ T ∈ s, B.IsLocalAt T.level)
    (Z : Set (LatticeLink (ι → ZMod t) ι)) {U U' : LatticeLink (ι → ZMod t) ι → unitary A}
    (h : ∀ m ∉ Z, U m = U' m) :
    splitSecond s StoredTerm.readLinks (fun T ↦ T.value proj B) Z U =
      splitSecond s StoredTerm.readLinks (fun T ↦ T.value proj B) Z U' :=
  splitSecond_congr s _ _ Z (fun T hT _ _ hU ↦ T.value_congr proj (hB T hT) hU) h

end Stored

/-! ### The zone of the rim -/

section Rim

variable {P : Type*} [PseudoMetricSpace P]

/-- **The rim of the eroded region lies in the collar**: let `Λ^® = {x ∈ Λ | dist(x, Λᶜ) > a}`.
A point `y` within distance `1` of a point of `Λ^®` and of a point outside `Λ^®` lies in `Λ`, at
distance at most `a + 1` from `Λᶜ`; if `Λᶜ` is at distance at least `2a` from `Ω′` and `1 < a`,
then `y ∉ Ω′`. -/
theorem mem_and_not_mem_of_near_erodedFrontier {Λ Ω' : Set P} {a : ℝ} (ha : 1 < a)
    (hsep : ∀ x ∉ Λ, ∀ z ∈ Ω', 2 * a ≤ dist x z) {y w w' : P}
    (hwa : ∀ x ∉ Λ, a < dist w x) (hyw : dist y w ≤ 1)
    (hw' : w' ∉ Λ ∨ ∃ x ∉ Λ, dist w' x ≤ a) (hyw' : dist y w' ≤ 1) :
    y ∈ Λ ∧ y ∉ Ω' := by
  constructor
  · by_contra hy
    have := hwa y hy
    rw [dist_comm] at hyw
    linarith
  · intro hyΩ
    rcases hw' with hw' | ⟨x, hx, hxw⟩
    · have := hsep w' hw' y hyΩ
      rw [dist_comm] at hyw'
      linarith
    · have h1 := hsep x hx y hyΩ
      have h2 := dist_triangle x w' y
      rw [dist_comm x w', dist_comm w' y] at h2
      linarith

end Rim

end LatticeGauge.LargeField
