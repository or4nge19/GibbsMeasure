/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.Complex.Localize

/-!
# Localization on different block and parameter sets

Localization is a finite sum of values at indicator parameters. It therefore commutes with
additive maps and identifications of the local blocks and parameters. Only roots and parameter
sets reaching the selected polymer need counterparts; unused ambient roots contribute zero.

These are algebraic transport lemmas for `Localization.localize`. They do not assert that any
particular lattice projection identifies the required local index sets or vertex values.
-/

@[expose] public section

noncomputable section

open Finset

namespace Localization

section Interpolation

variable {ι ι' E E' : Type*} [DecidableEq ι] [DecidableEq ι']
  [AddCommGroup E] [AddCommGroup E']

/-- An interpolated term is carried by a parameter injection when the corresponding vertex
values are carried by an additive map. No regularity away from these vertices is required. -/
theorem map_interpolate_image (φ : E →+ E') {g : ι → ι'} (hg : Function.Injective g)
    (P₀ P : Finset ι) (G : (ι → ℂ) → E) (G' : (ι' → ℂ) → E')
    (hG : ∀ Q ⊆ P, φ (G (vertex P₀ + ∑ j ∈ Q, Pi.single j 1)) =
      G' (vertex (P₀.image g) + ∑ j ∈ Q.image g, Pi.single j 1)) :
    φ (interpolate P₀ P G) = interpolate (P₀.image g) (P.image g) G' := by
  simp only [interpolate, mixedFwdDiff, map_sum, map_zsmul, powerset_image]
  rw [sum_image]
  · refine sum_congr rfl fun Q hQ ↦ ?_
    rw [← image_sdiff P Q hg, card_image_of_injective _ hg, hG Q (mem_powerset.1 hQ)]
  · exact fun Q _ Q' _ h ↦ (image_inj hg).1 h

end Interpolation

section Localization

variable {B ι E : Type*} [DecidableEq B] [Fintype ι] [DecidableEq ι] [AddCommGroup E]

/-- Roots which cannot reach the selected polymer may be removed from a localization. -/
theorem localize_filter_roots (𝒳 : Finset (Finset B)) (P₀ : Finset B → Finset ι)
    (Y' : Finset B → Finset ι → Finset B) (G : Finset B → (ι → ℂ) → E) (Y : Finset B)
    (R : Finset B → Prop) [DecidablePred R]
    (hR : ∀ X ∈ 𝒳, ∀ P ⊆ univ \ P₀ X, Y' X P = Y → R X) :
    localize (𝒳.filter R) P₀ Y' G Y = localize 𝒳 P₀ Y' G Y := by
  unfold localize
  apply sum_filter_of_ne
  intro X hX hne
  by_contra h
  apply hne
  apply sum_eq_zero
  intro P hP
  obtain ⟨hP, hPY⟩ := mem_filter.1 hP
  exact (h (hR X hX P (mem_powerset.1 hP) hPY)).elim

variable {B' ι' E' : Type*} [DecidableEq B'] [Fintype ι'] [DecidableEq ι']
  [AddCommGroup E']

/-- Transport a localization through maps of blocks and parameters, allowing extra ambient
roots on either side. The two finite parameter fibers reaching the selected polymer agree;
vertex values need agree only on those fibers. Block images need be injective only on the
retained roots. -/
theorem map_localize_image (φ : E →+ E') {f : B → B'} {g : ι → ι'}
    (hg : Function.Injective g)
    (𝒳 : Finset (Finset B)) (P₀ : Finset B → Finset ι)
    (Y' : Finset B → Finset ι → Finset B) (G : Finset B → (ι → ℂ) → E)
    (𝒳' : Finset (Finset B')) (P₀' : Finset B' → Finset ι')
    (Y'' : Finset B' → Finset ι' → Finset B') (G' : Finset B' → (ι' → ℂ) → E')
    (Y : Finset B)
    (hroot : ∀ X ∈ 𝒳, ∀ P ⊆ univ \ P₀ X, Y' X P = Y → X ⊆ Y)
    (hroot' : ∀ X ∈ 𝒳', ∀ P ⊆ univ \ P₀' X, Y'' X P = Y.image f → X ⊆ Y.image f)
    (hf : Set.InjOn (fun X : Finset B ↦ X.image f) ↑(𝒳.filter (· ⊆ Y)))
    (h𝒳 : 𝒳'.filter (· ⊆ Y.image f) = (𝒳.filter (· ⊆ Y)).image (fun X ↦ X.image f))
    (hP₀ : ∀ X ∈ 𝒳, X ⊆ Y → P₀' (X.image f) = (P₀ X).image g)
    (hP : ∀ X ∈ 𝒳, X ⊆ Y →
      ((univ \ P₀' (X.image f)).powerset.filter (fun P ↦ Y'' (X.image f) P = Y.image f)) =
        ((univ \ P₀ X).powerset.filter (fun P ↦ Y' X P = Y)).image (fun P ↦ P.image g))
    (hG : ∀ X ∈ 𝒳, X ⊆ Y → ∀ P ⊆ univ \ P₀ X, Y' X P = Y → ∀ Q ⊆ P,
      φ (G X (vertex (P₀ X) + ∑ j ∈ Q, Pi.single j 1)) =
        G' (X.image f) (vertex ((P₀ X).image g) + ∑ j ∈ Q.image g, Pi.single j 1)) :
    φ (localize 𝒳 P₀ Y' G Y) = localize 𝒳' P₀' Y'' G' (Y.image f) := by
  rw [← localize_filter_roots 𝒳 P₀ Y' G Y (· ⊆ Y) hroot,
    ← localize_filter_roots 𝒳' P₀' Y'' G' (Y.image f) (· ⊆ Y.image f) hroot']
  simp only [localize, map_sum]
  rw [h𝒳, sum_image hf]
  refine sum_congr rfl fun X hX ↦ ?_
  obtain ⟨hX, hXY⟩ := mem_filter.1 hX
  rw [hP X hX hXY, sum_image]
  · refine sum_congr rfl fun P hP ↦ ?_
    obtain ⟨hP, hPY⟩ := mem_filter.1 hP
    rw [hP₀ X hX hXY]
    exact map_interpolate_image φ hg _ _ _ _ (hG X hX hXY P (mem_powerset.1 hP) hPY)
  · exact fun P _ P' _ h ↦ (image_inj hg).1 h

end Localization

section Union

variable {B B' E E' : Type*} [Fintype B] [DecidableEq B] [Fintype B'] [DecidableEq B']
  [AddCommGroup E] [AddCommGroup E']

/-- When parameters are blocks and a term reaches `X ∪ P`, its parameter set at `Y` is
uniquely `Y \ X`. This removes all irrelevant ambient parameters from the localization. -/
theorem localize_union_eq_sum (𝒳 : Finset (Finset B)) (G : Finset B → (B → ℂ) → E)
    (Y : Finset B) :
    localize 𝒳 (fun X ↦ X) (fun X P ↦ X ∪ P) G Y =
      ∑ X ∈ 𝒳 with X ⊆ Y, interpolate X (Y \ X) (G X) := by
  unfold localize
  rw [sum_filter]
  refine sum_congr rfl fun X _ ↦ ?_
  by_cases hXY : X ⊆ Y
  · have hP : ((univ \ X).powerset.filter fun P ↦ X ∪ P = Y) = {Y \ X} := by
      ext P
      simp only [mem_filter, mem_powerset, mem_singleton]
      constructor
      · rintro ⟨hP, hUP⟩
        ext x
        have hx := Finset.ext_iff.mp hUP x
        have hp : x ∈ P → x ∉ X := fun h ↦ (mem_sdiff.1 (hP h)).2
        simp only [mem_union] at hx
        simp only [mem_sdiff]
        tauto
      · rintro rfl
        exact ⟨fun x hx ↦ mem_sdiff.2 ⟨mem_univ _, (mem_sdiff.1 hx).2⟩, union_sdiff_of_subset hXY⟩
    simp only [hP, sum_singleton, hXY, ↓reduceIte]
  · have hP : ((univ \ X).powerset.filter fun P ↦ X ∪ P = Y) = ∅ := by
      apply eq_empty_iff_forall_notMem.2
      intro P hP
      exact hXY ((subset_union_left : X ⊆ X ∪ P).trans_eq (mem_filter.1 hP).2)
    simp only [hP, sum_empty, hXY, ↓reduceIte]

/-- The localization with parameters equal to blocks transports without a separate hypothesis
on parameter fibers. Extra ambient blocks and roots are allowed. -/
theorem map_localize_union_image (φ : E →+ E') {f : B → B'} (hf : Function.Injective f)
    (𝒳 : Finset (Finset B)) (𝒳' : Finset (Finset B'))
    (G : Finset B → (B → ℂ) → E) (G' : Finset B' → (B' → ℂ) → E') (Y : Finset B)
    (h𝒳 : 𝒳'.filter (· ⊆ Y.image f) = (𝒳.filter (· ⊆ Y)).image (fun X ↦ X.image f))
    (hG : ∀ X ∈ 𝒳, X ⊆ Y → ∀ Q ⊆ Y \ X,
      φ (G X (vertex X + ∑ j ∈ Q, Pi.single j 1)) =
        G' (X.image f) (vertex (X.image f) + ∑ j ∈ Q.image f, Pi.single j 1)) :
    φ (localize 𝒳 (fun X ↦ X) (fun X P ↦ X ∪ P) G Y) =
      localize 𝒳' (fun X ↦ X) (fun X P ↦ X ∪ P) G' (Y.image f) := by
  rw [localize_union_eq_sum, localize_union_eq_sum, map_sum, h𝒳,
    sum_image (fun X _ X' _ h ↦ (image_inj hf).1 h)]
  refine sum_congr rfl fun X hX ↦ ?_
  obtain ⟨hX, hXY⟩ := mem_filter.1 hX
  rw [← image_sdiff Y X hf]
  exact map_interpolate_image φ hf _ _ _ _ (hG X hX hXY)

end Union

/-- A one-parameter localization embeds in a two-parameter ambient space with an unmatched
root. The extra parameter and root have no effect on the selected local activity. -/
theorem localize_union_image_witness (F : ℂ → ℂ) (H : (Bool → ℂ) → ℂ) :
    localize ({∅} : Finset (Finset (Fin 1))) (fun X ↦ X) (fun X P ↦ X ∪ P)
        (fun _ t ↦ F (t 0)) {0} =
      localize ({∅, {true}} : Finset (Finset Bool)) (fun X ↦ X) (fun X P ↦ X ∪ P)
        (fun X t ↦ if X = ∅ then F (t false) else H t) {false} := by
  let f : Fin 1 → Bool := fun _ ↦ false
  have hf : Function.Injective f := fun _ _ _ ↦ Subsingleton.elim _ _
  have hY : ({0} : Finset (Fin 1)).image f = {false} := by simp [f]
  have h := map_localize_union_image (AddMonoidHom.id ℂ) hf
    ({∅} : Finset (Finset (Fin 1))) ({∅, {true}} : Finset (Finset Bool))
    (fun _ t ↦ F (t 0)) (fun X t ↦ if X = ∅ then F (t false) else H t) {0}
    (by decide) ?_
  · simpa only [AddMonoidHom.id_apply, hY] using h
  · intro X hX _ Q _
    have hX' : X = ∅ := mem_singleton.1 hX
    subst X
    simp only [AddMonoidHom.id_apply, image_empty, ↓reduceIte, Pi.add_apply, vertex,
      notMem_empty, Finset.sum_apply, zero_add]
    congr 1
    rw [sum_image (fun a _ b _ h ↦ hf h)]
    refine sum_congr rfl fun j _ ↦ ?_
    have hj : j = 0 := Subsingleton.elim _ _
    subst j
    simp [f]

end Localization
