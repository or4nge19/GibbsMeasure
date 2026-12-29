/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.MeasureTheory.Measure.Sigma
public import Mathlib.MeasureTheory.Constructions.Pi

/-!
# Products of disjoint-union measures over fixed fibres

For measures `μ a` on the fibres of `Σ a, β a`:

* the component over `a` of a point (`Sigma.getD`, a default off the fibre) is measurable;
* `Measure.sigma μ` is σ-finite over a finite index, and its restriction to the fibre over `a`
  is the image of `μ a` (`Measure.restrict_range_sigmaMk`);
* for a family `q : κ → ι` of fibres, the points `x ↦ (l ↦ ⟨q l, x l⟩)` form a measurable
  embedding (`measurableEmbedding_pi_sigmaMk`), and **the product of the disjoint-union measures,
  restricted to the points over the fibres `q l`, is the image of the product of the fibre
  measures** (`Measure.restrict_pi_sigma`).
-/

@[expose] public section

open Set

variable {ι : Type*} {β : ι → Type*}

/-! ### The component over a fibre -/

namespace Sigma

variable [DecidableEq ι]

/-- **The component over `a` of a point of `Σ a, β a`**, and `d` off the fibre over `a`. -/
def getD (a : ι) (d : β a) (z : Σ a, β a) : β a :=
  if h : z.1 = a then h ▸ z.2 else d

@[simp]
theorem getD_mk_self (a : ι) (d x : β a) : getD a d ⟨a, x⟩ = x := by
  simp [getD]

theorem getD_of_ne {a : ι} (d : β a) {z : Σ a, β a} (h : z.1 ≠ a) : getD a d z = d := by
  simp [getD, h]

end Sigma

theorem mem_range_sigmaMk {a : ι} {z : Σ a, β a} : z ∈ range (Sigma.mk a) ↔ z.1 = a := by
  obtain ⟨b, x⟩ := z
  constructor
  · rintro ⟨y, hy⟩
    exact (congrArg Sigma.fst hy).symm
  · rintro rfl
    exact ⟨x, rfl⟩

variable [∀ a, MeasurableSpace (β a)]

theorem measurable_sigma_getD [DecidableEq ι] (a : ι) (d : β a) :
    Measurable (Sigma.getD a d) :=
  measurable_sigma_iff.2 fun b ↦ by
    by_cases h : b = a
    · subst h
      simpa only [Sigma.getD_mk_self] using measurable_id'
    · have : (fun x : β b ↦ Sigma.getD a d ⟨b, x⟩) = fun _ ↦ d :=
        funext fun _ ↦ Sigma.getD_of_ne d h
      rw [this]
      exact measurable_const

theorem MeasurableSet.range_sigmaMk (a : ι) : MeasurableSet (range (Sigma.mk (β := β) a)) := by
  rw [← image_univ]
  exact MeasurableSet.univ.sigmaMk_image

/-- **The points over a family of fibres form a measurable embedding.** -/
theorem measurableEmbedding_pi_sigmaMk {κ : Type*} [Countable κ] (q : κ → ι)
    [∀ l, Nonempty (β (q l))] :
    MeasurableEmbedding fun (x : ∀ l, β (q l)) l ↦ (⟨q l, x l⟩ : Σ a, β a) := by
  classical
  have hrange : range (fun (x : ∀ l, β (q l)) l ↦ (⟨q l, x l⟩ : Σ a, β a)) =
      univ.pi fun l ↦ range (Sigma.mk (q l)) := by
    ext z
    simp only [mem_range, mem_univ_pi]
    constructor
    · rintro ⟨x, rfl⟩ l
      exact ⟨x l, rfl⟩
    · intro hz
      choose x hx using hz
      exact ⟨x, funext hx⟩
  refine MeasurableEmbedding.of_measurable_inverse
    (Measurable.of_eval fun l ↦ (measurable_sigmaMk _).comp (measurable_pi_apply l)) ?_
    (g := fun z l ↦ Sigma.getD (q l) (Classical.arbitrary _) (z l))
    (Measurable.of_eval fun l ↦ (measurable_sigma_getD _ _).comp (measurable_pi_apply l))
    fun x ↦ funext fun l ↦ Sigma.getD_mk_self _ _ _
  rw [hrange]
  exact MeasurableSet.univ_pi fun l ↦ MeasurableSet.range_sigmaMk (q l)

/-! ### The disjoint-union measure on fibres and on products -/

namespace MeasureTheory.Measure

variable (μ : ∀ a, Measure (β a))

instance sigma.sigmaFinite [Finite ι] [∀ a, SigmaFinite (μ a)] : SigmaFinite (sigma μ) := by
  have : ∀ a, SigmaFinite ((μ a).map (Sigma.mk a)) := fun a ↦
    (measurableEmbedding_sigmaMk a).sigmaFinite_map
  unfold sigma
  infer_instance

/-- **The restriction of a disjoint-union measure to a fibre** is the image of the fibre
measure. -/
theorem restrict_range_sigmaMk (a : ι) :
    (sigma μ).restrict (range (Sigma.mk a)) = (μ a).map (Sigma.mk a) := by
  ext t ht
  rw [restrict_apply ht, sigma_apply_of_measurableSet μ (ht.inter (.range_sigmaMk a)),
    map_apply (measurable_sigmaMk a) ht, tsum_eq_single a fun b hb ↦ ?_]
  · congr 1
    ext x
    simp only [mem_preimage, mem_inter_iff, mem_range_sigmaMk, and_true]
  · rw [show Sigma.mk b ⁻¹' (t ∩ range (Sigma.mk a)) = ∅ by
      ext x
      simp only [mem_preimage, mem_inter_iff, mem_range_sigmaMk, mem_empty_iff_false, iff_false]
      exact fun h ↦ hb h.2, measure_empty]

/-- **The product of disjoint-union measures over fixed fibres**: restricted to the points over
the fibres `q l`, it is the image of the product of the fibre measures. -/
theorem restrict_pi_sigma {κ : Type*} [Fintype κ] [Finite ι] [∀ a, SigmaFinite (μ a)]
    (q : κ → ι) :
    (Measure.pi fun _ : κ ↦ sigma μ).restrict (univ.pi fun l ↦ range (Sigma.mk (q l))) =
      (Measure.pi fun l ↦ μ (q l)).map fun x l ↦ (⟨q l, x l⟩ : Σ a, β a) := by
  have : ∀ l, SigmaFinite ((μ (q l)).map (Sigma.mk (q l))) := fun l ↦
    (measurableEmbedding_sigmaMk _).sigmaFinite_map
  rw [restrict_pi_pi, pi_map_pi (f := fun l ↦ Sigma.mk (q l))
    (fun l ↦ (measurable_sigmaMk (q l)).aemeasurable)]
  simp only [restrict_range_sigmaMk]

end MeasureTheory.Measure
