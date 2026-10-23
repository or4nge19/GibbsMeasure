/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.RegularClass
public import Mathlib.MeasureTheory.Measure.Restrict

/-!
# Large-field regions and the decompositions of unity

T. Bałaban's renormalization step for lattice gauge fields splits the field space, at each scale,
according to the cubes on which a small-field condition fails (CMP 119 (1988) 243, (1.1), (1.4),
(3.2)–(3.3), (3.16), from the review E8, the paper not being on disk; CMP 122 (1989) 175,
(1.22)–(1.24), (1.88), checked on the original). For a finite set `B` of cubes and small-field
sets `S b` of fields (one per cube),

* `largeCubes S ω`: the cubes on which `ω` is not small (`ω ∉ S b`);
* `largeFieldEvent S P`: the fields whose set of large cubes is exactly `P`; its indicator is
  the product `χ(Pᶜ) χᶜ(P) = ∏_{b ∉ P} 1_{S b} ∏_{b ∈ P} 1_{(S b)ᶜ}` of small-field and
  large-field characteristic functions (`indicator_largeFieldEvent`), CMP 119 (1.1);
* **the decomposition of unity** `1 = ∑_P χ(Pᶜ) χᶜ(P)` (`sum_indicator_largeFieldEvent`): the
  events are pairwise disjoint (`pairwise_disjoint_largeFieldEvent`) and cover the field space
  (`iUnion_largeFieldEvent`), so a measure is the sum of its restrictions to them
  (`sum_restrict_largeFieldEvent`) and the masses add (`sum_largeFieldEvent_apply`): the creating
  step is an exact finite decomposition of unity (hypothesis (h11) of [CA] Thm 4.33);
* **histories**: a decomposition refines every event by a second, outcome-dependent one
  (`sum_restrict_inter_largeFieldEvent`), so iterating the steps writes a measure as the finite
  sum over histories of its restrictions to the history events (CMP 119 (2.18));
* **regions** on the cubes `(ℤ/N)^ι` of a level: the large-field region `Z = P̃ⁿ` (the cubes
  within `n` layers of a large cube, `cubeNbhd`) and the small-field domain `Ω = Zᶜ`. The
  `n`-neighbourhood of `Ω` meets no large cube (`disjoint_cubeNbhd_compl_cubeNbhd`), so on the
  event of `P` every characteristic function on `Ω̃ⁿ` equals `1`
  (`mem_of_mem_cubeNbhd_compl_cubeNbhd`): CMP 119 (1.10), "on `Ω₁^∼` all large-field
  characteristic functions equal `1`".
-/

@[expose] public section

open MeasureTheory Set

namespace LatticeGauge.LargeField

variable {Ω B : Type*} [Fintype B]

open Classical in
/-- **The large cubes** of a field `ω` for the small-field sets `S b`: the cubes `b` with
`ω ∉ S b`. -/
noncomputable def largeCubes (S : B → Set Ω) (ω : Ω) : Finset B :=
  Finset.univ.filter fun b ↦ ω ∉ S b

@[simp]
theorem mem_largeCubes {S : B → Set Ω} {ω : Ω} {b : B} : b ∈ largeCubes S ω ↔ ω ∉ S b := by
  classical
  simp [largeCubes]

/-- **The large-field event** of a set `P` of cubes: the fields whose large cubes are exactly the
cubes of `P`. -/
def largeFieldEvent (S : B → Set Ω) (P : Finset B) : Set Ω :=
  {ω | largeCubes S ω = P}

theorem mem_largeFieldEvent {S : B → Set Ω} {P : Finset B} {ω : Ω} :
    ω ∈ largeFieldEvent S P ↔ ∀ b, ω ∉ S b ↔ b ∈ P := by
  simp only [largeFieldEvent, mem_ofPred_eq, Finset.ext_iff, mem_largeCubes]

/-- On the event of `P`, the field is small on every cube off `P`. -/
theorem mem_of_mem_largeFieldEvent {S : B → Set Ω} {P : Finset B} {ω : Ω}
    (hω : ω ∈ largeFieldEvent S P) {b : B} (hb : b ∉ P) : ω ∈ S b := by
  by_contra h
  exact hb ((mem_largeFieldEvent.1 hω b).1 h)

theorem largeFieldEvent_eq [DecidableEq B] (S : B → Set Ω) (P : Finset B) :
    largeFieldEvent S P = (⋂ b ∈ Pᶜ, S b) ∩ ⋂ b ∈ P, (S b)ᶜ := by
  ext ω
  simp only [mem_largeFieldEvent, mem_inter_iff, mem_iInter, Finset.mem_compl, mem_compl_iff]
  constructor
  · intro h
    exact ⟨fun b hb ↦ by by_contra h'; exact hb ((h b).1 h'), fun b hb ↦ (h b).2 hb⟩
  · rintro ⟨h₁, h₂⟩ b
    exact ⟨fun h ↦ by by_contra hb; exact h (h₁ b hb), fun hb ↦ h₂ b hb⟩

/-- **CMP 119 (1.1)**: the indicator of the large-field event of `P` is the product
`χ(Pᶜ) χᶜ(P)` of the small-field characteristic functions off `P` and the large-field ones on
`P`. -/
theorem indicator_largeFieldEvent [DecidableEq B] {R : Type*} [CommMonoidWithZero R]
    (S : B → Set Ω) (P : Finset B) (ω : Ω) :
    (largeFieldEvent S P).indicator (1 : Ω → R) ω =
      (∏ b ∈ Pᶜ, (S b).indicator 1 ω) * ∏ b ∈ P, (S b)ᶜ.indicator 1 ω := by
  by_cases hω : ω ∈ largeFieldEvent S P
  · rw [indicator_of_mem hω, Pi.one_apply, Finset.prod_eq_one, Finset.prod_eq_one, mul_one]
    · intro b hb
      exact indicator_of_mem ((mem_largeFieldEvent.1 hω b).2 hb) _
    · intro b hb
      exact indicator_of_mem (mem_of_mem_largeFieldEvent hω (Finset.mem_compl.1 hb)) _
  · rw [indicator_of_notMem hω]
    rw [mem_largeFieldEvent] at hω
    push Not at hω
    obtain ⟨b, hb⟩ := hω
    rcases hb with ⟨hbS, hbP⟩ | ⟨hbS, hbP⟩
    · rw [Finset.prod_eq_zero (Finset.mem_compl.2 hbP) (indicator_of_notMem hbS _), zero_mul]
    · rw [Finset.prod_eq_zero hbP (indicator_of_notMem (notMem_compl_iff.2 hbS) _), mul_zero]

theorem pairwise_disjoint_largeFieldEvent (S : B → Set Ω) :
    Pairwise (Function.onFun Disjoint (largeFieldEvent S)) := fun P Q hPQ ↦
  Set.disjoint_left.2 fun ω (hP : largeCubes S ω = P) (hQ : largeCubes S ω = Q) ↦
    hPQ (hP.symm.trans hQ)

theorem iUnion_largeFieldEvent (S : B → Set Ω) : ⋃ P, largeFieldEvent S P = univ :=
  eq_univ_of_forall fun ω ↦ mem_iUnion.2 ⟨largeCubes S ω, rfl⟩

/-- **The decomposition of unity** (CMP 119 (1.1)): `∑_P χ(Pᶜ) χᶜ(P) f = f`; exactly one
large-field event contains a given field. -/
theorem sum_indicator_largeFieldEvent {M : Type*} [AddCommMonoid M] (S : B → Set Ω)
    (f : Ω → M) (ω : Ω) : ∑ P, (largeFieldEvent S P).indicator f ω = f ω := by
  rw [Finset.sum_eq_single (largeCubes S ω)]
  · exact indicator_of_mem (s := largeFieldEvent S (largeCubes S ω)) rfl f
  · exact fun P _ hP ↦ indicator_of_notMem (s := largeFieldEvent S P) (Ne.symm hP) f
  · exact fun h ↦ absurd (Finset.mem_univ _) h

theorem measurableSet_largeFieldEvent [MeasurableSpace Ω] {S : B → Set Ω}
    (hS : ∀ b, MeasurableSet (S b)) (P : Finset B) : MeasurableSet (largeFieldEvent S P) := by
  classical
  rw [largeFieldEvent_eq]
  exact (MeasurableSet.biInter (to_countable _) fun b _ ↦ hS b).inter
    (MeasurableSet.biInter (to_countable _) fun b _ ↦ (hS b).compl)

section Measure

variable [MeasurableSpace Ω] {S : B → Set Ω}

/-- **A measure is the sum of its restrictions to the large-field events**. -/
theorem sum_restrict_largeFieldEvent (hS : ∀ b, MeasurableSet (S b)) (μ : Measure Ω) :
    ∑ P, μ.restrict (largeFieldEvent S P) = μ := by
  rw [← Measure.sum_fintype, ← Measure.restrict_iUnion (pairwise_disjoint_largeFieldEvent S)
    (measurableSet_largeFieldEvent hS), iUnion_largeFieldEvent, Measure.restrict_univ]

/-- **The masses of the large-field events add up**: the creating step is an exact finite
decomposition of unity ([CA] Thm 4.33, hypothesis (h11)). -/
theorem sum_largeFieldEvent_apply (hS : ∀ b, MeasurableSet (S b)) (μ : Measure Ω) :
    ∑ P, μ (largeFieldEvent S P) = μ univ := by
  conv_rhs => rw [← sum_restrict_largeFieldEvent hS μ]
  rw [Measure.coe_finsetSum, Finset.sum_apply]
  exact Finset.sum_congr rfl fun P _ ↦ (Measure.restrict_apply_univ _).symm

/-- **Refining an event by a second decomposition** (histories, CMP 119 (2.18)): restricted to
any measurable event `A`, a measure is the sum of its restrictions to `A ∩ largeFieldEvent T Q`.
Applied to the events of the earlier steps, with the small-field sets `T` of the next step
depending on their outcomes, it writes a measure as the sum over histories. -/
theorem sum_restrict_inter_largeFieldEvent {B' : Type*} [Fintype B'] {T : B' → Set Ω}
    (hT : ∀ b, MeasurableSet (T b)) (μ : Measure Ω) (A : Set Ω) :
    ∑ Q, μ.restrict (A ∩ largeFieldEvent T Q) = μ.restrict A := by
  simp_rw [inter_comm A, ← Measure.restrict_restrict (measurableSet_largeFieldEvent hT _)]
  exact sum_restrict_largeFieldEvent hT (μ.restrict A)

end Measure

/-! ### Large-field regions and small-field domains on the cubes of a level -/

section Regions

variable {ι : Type*} {N : ℕ}

/-- **The `n`-neighbourhood of the small-field domain meets no large cube**: with the large-field
region `Z = P̃ⁿ` and the small-field domain `Ω = Zᶜ`, `Ω̃ⁿ ∩ P = ∅` (CMP 119 (1.10)). -/
theorem disjoint_cubeNbhd_compl_cubeNbhd (n : ℕ) (P : Set (ι → ZMod N)) :
    Disjoint (cubeNbhd n (cubeNbhd n P)ᶜ) P := by
  refine Set.disjoint_left.2 fun c ⟨t, ht, hc⟩ hcP ↦ hc ⟨-t, fun i ↦ by simpa using ht i, ?_⟩
  convert hcP using 1
  ext i
  simp

/-- **On the large-field event of `P`, every small-field characteristic function on the
`n`-neighbourhood of the small-field domain `(P̃ⁿ)ᶜ` equals `1`** (CMP 119 (1.10): "on `Ω₁^∼`
all large-field characteristic functions equal `1`"). -/
theorem mem_of_mem_cubeNbhd_compl_cubeNbhd [Fintype (ι → ZMod N)] {S : (ι → ZMod N) → Set Ω}
    {P : Finset (ι → ZMod N)} {ω : Ω} (hω : ω ∈ largeFieldEvent S P) (n : ℕ)
    {c : ι → ZMod N} (hc : c ∈ cubeNbhd n (cubeNbhd n (P : Set (ι → ZMod N)))ᶜ) : ω ∈ S c :=
  mem_of_mem_largeFieldEvent hω fun hcP ↦
    Set.disjoint_left.1 (disjoint_cubeNbhd_compl_cubeNbhd n _) hc (Finset.mem_coe.2 hcP)

end Regions

end LatticeGauge.LargeField
