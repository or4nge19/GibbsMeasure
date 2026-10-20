/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.MeasureTheory.Constructions.PiWithDensity
public import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym

/-!
# Null sets of finite products under coordinatewise maps

* `MeasureTheory.Measure.AbsolutelyContinuous.pi`: a finite product of absolutely continuous
  σ-finite measures is absolutely continuous with respect to the product: write each factor with
  its Radon–Nikodym density and use `MeasureTheory.Measure.pi_withDensity`.
* `MeasureTheory.Measure.pi_univ_pi_inter_preimage_eq_zero`: if every map `f i` pushes the
  restriction of `μ i` to `O i` to a measure absolutely continuous with respect to `ν i`, then
  the coordinatewise map `x ↦ (f i (x i))_i` pulls back null sets of `∏ ν i` to null subsets of
  the box `∏ O i`: the image of `∏ μ i` on the box is `∏ (μ i on O i) ∘ f i⁻¹`
  (`MeasureTheory.Measure.pi_map_pi`).
* `MeasureTheory.Measure.pi_inter_preimage_eq_zero_of_eq_comp`: let the coordinates of `F` split
  as `C ⊕ F'`, and let `M : (F → X) → (C → Y)` have, on a set `S`, its coordinate `c` given by a
  map `φ c` of the coordinate `c` of the field alone, once the coordinates in `F'` are fixed, on
  sets `O c` where `φ c` pulls back null sets. Then `S ∩ M⁻¹ N` is null for `∏ μ` whenever `N` is
  null for `∏ ν`: by Fubini over the coordinates in `F'`, and the previous statement on each slice.
-/

@[expose] public section

open Set Function
open scoped ENNReal

namespace MeasureTheory.Measure

variable {ι : Type*} [Fintype ι]

/-- **A finite product of absolutely continuous measures is absolutely continuous.** -/
theorem AbsolutelyContinuous.pi {α : ι → Type*} [∀ i, MeasurableSpace (α i)]
    {μ ν : ∀ i, Measure (α i)} [∀ i, SigmaFinite (μ i)] [∀ i, SigmaFinite (ν i)]
    (h : ∀ i, μ i ≪ ν i) : Measure.pi μ ≪ Measure.pi ν := by
  have hμ : μ = fun i ↦ (ν i).withDensity ((μ i).rnDeriv (ν i)) :=
    funext fun i ↦ (withDensity_rnDeriv_eq _ _ (h i)).symm
  have : ∀ i, SigmaFinite ((ν i).withDensity ((μ i).rnDeriv (ν i))) := fun i ↦ by
    rw [withDensity_rnDeriv_eq _ _ (h i)]
    infer_instance
  rw [hμ, pi_withDensity ν fun i ↦ measurable_rnDeriv _ _]
  exact withDensity_absolutelyContinuous _ _

/-- **Coordinatewise maps pull back null sets of products**: if each `f i` pushes `μ i` on `O i`
to a measure absolutely continuous with respect to `ν i`, then `x ↦ (f i (x i))_i` pulls back
null sets of `∏ ν i` to null subsets of `∏ O i`. -/
theorem pi_univ_pi_inter_preimage_eq_zero {X Y : ι → Type*} [∀ i, MeasurableSpace (X i)]
    [∀ i, MeasurableSpace (Y i)] (μ : ∀ i, Measure (X i)) [∀ i, IsFiniteMeasure (μ i)]
    (ν : ∀ i, Measure (Y i)) [∀ i, SigmaFinite (ν i)] {O : ∀ i, Set (X i)}
    (hO : ∀ i, MeasurableSet (O i)) {f : ∀ i, X i → Y i}
    (hf : ∀ i, AEMeasurable (f i) ((μ i).restrict (O i)))
    (hac : ∀ i, ((μ i).restrict (O i)).map (f i) ≪ ν i) {N : Set (∀ i, Y i)}
    (hN : Measure.pi ν N = 0) :
    Measure.pi μ (univ.pi O ∩ (fun x i ↦ f i (x i)) ⁻¹' N) = 0 := by
  set N' := toMeasurable (Measure.pi ν) N
  have hN' : Measure.pi ν N' = 0 := by rw [measure_toMeasurable]; exact hN
  refine measure_mono_null (inter_subset_inter_right _
    (preimage_mono (subset_toMeasurable (Measure.pi ν) N))) ?_
  have hF : AEMeasurable (fun x i ↦ f i (x i)) (Measure.pi fun i ↦ (μ i).restrict (O i)) :=
    .of_eval fun i ↦ (hf i).comp_quasiMeasurePreserving (quasiMeasurePreserving_eval _ i)
  rw [inter_comm, ← Measure.restrict_apply' (MeasurableSet.univ_pi hO), restrict_pi_pi,
    ← Measure.map_apply_of_aemeasurable hF (measurableSet_toMeasurable _ _), pi_map_pi hf]
  exact AbsolutelyContinuous.pi hac hN'

/-- **Fubini for maps coordinatewise in some coordinates.** Split the coordinates of `F` as
`C ⊕ F'` by `E`. On a set `S`, let the coordinate `c` of `M : (F → X) → (C → Y)` be `φ c` of the
coordinate `E (inl c)` of the field, on fields with the same coordinates `E (inr f)` as a given
one, the coordinate `E (inl c)` lying in a set `O c` where `φ c` pushes `μ` to a measure
absolutely continuous with respect to `ν`. Then `M` pulls back null sets of `ν^C` to null subsets
of `S` for `μ^F`. -/
theorem pi_inter_preimage_eq_zero_of_eq_comp {C F' F X Y : Type*} [Fintype C] [Finite F']
    [Fintype F] [MeasurableSpace X] [MeasurableSpace Y] (E : C ⊕ F' ≃ F) (μ : Measure X)
    [IsFiniteMeasure μ] (ν : Measure Y) [SigmaFinite ν] {M : (F → X) → (C → Y)}
    {S : Set (F → X)} (hS : ∀ N, MeasurableSet N → MeasurableSet (S ∩ M ⁻¹' N))
    (h : ∀ U ∈ S, ∃ (O : C → Set X) (φ : C → X → Y), (∀ c, MeasurableSet (O c)) ∧
      (∀ c, AEMeasurable (φ c) (μ.restrict (O c))) ∧ (∀ c, (μ.restrict (O c)).map (φ c) ≪ ν) ∧
      ∀ V ∈ S, (∀ f, V (E (.inr f)) = U (E (.inr f))) →
        ∀ c, V (E (.inl c)) ∈ O c ∧ M V c = φ c (V (E (.inl c))))
    {N : Set (C → Y)} (hN : Measure.pi (fun _ ↦ ν) N = 0) :
    Measure.pi (fun _ ↦ μ) (S ∩ M ⁻¹' N) = 0 := by
  classical
  have := Fintype.ofFinite F'
  set N' := toMeasurable (Measure.pi fun _ : C ↦ ν) N
  have hN' : Measure.pi (fun _ : C ↦ ν) N' = 0 := by rw [measure_toMeasurable]; exact hN
  set Q := S ∩ M ⁻¹' N'
  have hQ : MeasurableSet Q := hS _ (measurableSet_toMeasurable _ _)
  refine measure_mono_null (inter_subset_inter_right _
    (preimage_mono (subset_toMeasurable (Measure.pi fun _ : C ↦ ν) N))) ?_
  -- the fields as pairs of their coordinates in `C` and in `F'`
  let Θ : (C → X) × (F' → X) ≃ᵐ (F → X) :=
    (MeasurableEquiv.sumPiEquivProdPi fun _ : C ⊕ F' ↦ X).symm.trans
      (MeasurableEquiv.piCongrLeft (fun _ : F ↦ X) E)
  have hΘ : MeasurePreserving Θ ((Measure.pi fun _ : C ↦ μ).prod (Measure.pi fun _ : F' ↦ μ))
      (Measure.pi fun _ : F ↦ μ) :=
    (measurePreserving_piCongrLeft (fun _ : F ↦ μ) E).comp
      (measurePreserving_sumPiEquivProdPi_symm (fun _ : C ⊕ F' ↦ μ))
  have hΘl (g : C → X) (U' : F' → X) (c : C) : Θ (g, U') (E (.inl c)) = g c := by
    simp [Θ, MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft_apply_apply]
    rfl
  have hΘr (g : C → X) (U' : F' → X) (f : F') : Θ (g, U') (E (.inr f)) = U' f := by
    simp [Θ, MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft_apply_apply]
    rfl
  rw [← hΘ.measure_preimage hQ.nullMeasurableSet,
    Measure.prod_apply_symm (Θ.measurable hQ)]
  -- every slice is null
  have h0 (U' : F' → X) :
      (Measure.pi fun _ : C ↦ μ) ((fun g ↦ (g, U')) ⁻¹' (Θ ⁻¹' Q)) = 0 := by
    rcases ((fun g ↦ (g, U')) ⁻¹' (Θ ⁻¹' Q)).eq_empty_or_nonempty with he | ⟨g₀, hg₀⟩
    · rw [he, measure_empty]
    obtain ⟨O, φ, hO, hφ, hac, hMφ⟩ := h _ hg₀.1
    refine measure_mono_null ?_
      (pi_univ_pi_inter_preimage_eq_zero (fun _ ↦ μ) (fun _ ↦ ν) hO hφ hac hN')
    intro g hg
    have hV := hMφ _ hg.1 fun f ↦ by rw [hΘr, hΘr]
    refine ⟨fun c _ ↦ ?_, ?_⟩
    · have hc := (hV c).1
      rwa [hΘl] at hc
    · have hM : M (Θ (g, U')) ∈ N' := hg.2
      have hMeq : M (Θ (g, U')) = fun c ↦ φ c (g c) := funext fun c ↦ by rw [(hV c).2, hΘl]
      rw [hMeq] at hM
      exact hM
  exact (lintegral_congr h0).trans lintegral_zero

end MeasureTheory.Measure
