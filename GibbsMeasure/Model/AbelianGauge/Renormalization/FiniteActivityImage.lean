/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.Complex.LocalizeImage
public import GibbsMeasure.Model.AbelianGauge.Renormalization.FiniteActivity

/-!
# The two finite localizations under local identifications

Transport `finiteActivity` between different block, parameter and value types. The first
localization, its intervening substitution and the second localization all use the existing
objects. Extra ambient roots and parameters are allowed. The hypotheses identify only the
finite index fibers and vertex values actually entering the selected activity.

This is the finite algebraic part of the local calculus of QED3.tex 31a47c5, l.11727–11768.
It does not prove the chamber index geometry, first-vertex identity, mass-form identity or
shift-row identity required to instantiate the comparison at the two flow sides.
-/

@[expose] public section

noncomputable section

open Finset Localization

namespace AbelianGauge

variable {B B' ι ι' κ κ' T E E' : Type*} [DecidableEq B] [DecidableEq B']
  [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι']
  [Fintype κ] [DecidableEq κ] [Fintype κ'] [DecidableEq κ'] [Fintype T]
  [AddCommGroup E] [Module ℂ E] [AddCommGroup E'] [Module ℂ E']

/-- Both finite localizations commute with a local identification of blocks and parameters.
The two parameter maps and the two value spaces can differ. The shift needs intertwine only
on the first localized activity and the local mass/incoming term at the required vertices. -/
theorem map_finiteActivity_image (φ : E →+ E') {f : B → B'}
    {g : ι → ι'} (hg : Function.Injective g) {g₂ : κ → κ'} (hg₂ : Function.Injective g₂)
    (𝒳 𝒴 : Finset (Finset B)) (P₀ : Finset B → Finset ι)
    (Y' : Finset B → Finset ι → Finset B) (sub : Finset B → E →ₗ[ℂ] E)
    (G : T → Finset B → (ι → ℂ) → E) (P₀₂ : Finset B → Finset κ)
    (Y'₂ : Finset B → Finset κ → Finset B) (shift : (κ → ℂ) → E →ₗ[ℂ] E)
    (I : Finset B → E)
    (𝒳' 𝒴' : Finset (Finset B')) (P₀' : Finset B' → Finset ι')
    (Y'' : Finset B' → Finset ι' → Finset B') (sub' : Finset B' → E' →ₗ[ℂ] E')
    (G' : T → Finset B' → (ι' → ℂ) → E') (P₀₂' : Finset B' → Finset κ')
    (Y''₂ : Finset B' → Finset κ' → Finset B') (shift' : (κ' → ℂ) → E' →ₗ[ℂ] E')
    (I' : Finset B' → E') (Y : Finset B)
    (hroot : ∀ X ∈ 𝒳, ∀ P ⊆ univ \ P₀ X, X ⊆ Y' X P)
    (hroot' : ∀ X ∈ 𝒳', ∀ P ⊆ univ \ P₀' X, X ⊆ Y'' X P)
    (hroot₂ : ∀ X ∈ 𝒴, ∀ P ⊆ univ \ P₀₂ X, Y'₂ X P = Y → X ⊆ Y)
    (hroot₂' : ∀ X ∈ 𝒴', ∀ P ⊆ univ \ P₀₂' X,
      Y''₂ X P = Y.image f → X ⊆ Y.image f)
    (hf : ∀ U ⊆ Y, Set.InjOn (fun X : Finset B ↦ X.image f) ↑(𝒳.filter (· ⊆ U)))
    (hf₂ : Set.InjOn (fun X : Finset B ↦ X.image f) ↑(𝒴.filter (· ⊆ Y)))
    (h𝒳 : ∀ U ∈ 𝒴, U ⊆ Y →
      𝒳'.filter (· ⊆ U.image f) = (𝒳.filter (· ⊆ U)).image (fun X ↦ X.image f))
    (h𝒴 : 𝒴'.filter (· ⊆ Y.image f) = (𝒴.filter (· ⊆ Y)).image (fun X ↦ X.image f))
    (hP₀ : ∀ X ∈ 𝒳, X ⊆ Y → P₀' (X.image f) = (P₀ X).image g)
    (hP₀₂ : ∀ X ∈ 𝒴, X ⊆ Y → P₀₂' (X.image f) = (P₀₂ X).image g₂)
    (hP : ∀ U ∈ 𝒴, U ⊆ Y → ∀ X ∈ 𝒳, X ⊆ U →
      ((univ \ P₀' (X.image f)).powerset.filter (fun P ↦ Y'' (X.image f) P = U.image f)) =
        ((univ \ P₀ X).powerset.filter (fun P ↦ Y' X P = U)).image (fun P ↦ P.image g))
    (hP₂ : ∀ X ∈ 𝒴, X ⊆ Y →
      ((univ \ P₀₂' (X.image f)).powerset.filter (fun P ↦ Y''₂ (X.image f) P = Y.image f)) =
        ((univ \ P₀₂ X).powerset.filter (fun P ↦ Y'₂ X P = Y)).image (fun P ↦ P.image g₂))
    (hsub : ∀ X ∈ 𝒴, X ⊆ Y → ∀ x, φ (sub X x) = sub' (X.image f) (φ x))
    (hG : ∀ U ∈ 𝒴, U ⊆ Y → ∀ i, ∀ X ∈ 𝒳, X ⊆ U →
      ∀ P ⊆ univ \ P₀ X, Y' X P = U → ∀ Q ⊆ P,
      φ (G i X (vertex (P₀ X) + ∑ j ∈ Q, Pi.single j 1)) =
        G' i (X.image f) (vertex ((P₀ X).image g) + ∑ j ∈ Q.image g, Pi.single j 1))
    (hI : ∀ X ∈ 𝒴, X ⊆ Y → φ (I X) = I' (X.image f))
    (hshift : ∀ X ∈ 𝒴, X ⊆ Y → ∀ P ⊆ univ \ P₀₂ X, Y'₂ X P = Y → ∀ Q ⊆ P,
      ∀ x ∈ ({firstActivity 𝒳 P₀ Y' sub G X, I X} : Set E),
      φ (shift (vertex (P₀₂ X) + ∑ j ∈ Q, Pi.single j 1) x) =
        shift' (vertex ((P₀₂ X).image g₂) + ∑ j ∈ Q.image g₂, Pi.single j 1) (φ x)) :
    φ (finiteActivity 𝒳 P₀ Y' sub G 𝒴 P₀₂ Y'₂ shift I Y) =
      finiteActivity 𝒳' P₀' Y'' sub' G' 𝒴' P₀₂' Y''₂ shift' I' (Y.image f) := by
  have hfirst : ∀ U ∈ 𝒴, U ⊆ Y →
      φ (firstActivity 𝒳 P₀ Y' sub G U) =
        firstActivity 𝒳' P₀' Y'' sub' G' (U.image f) := by
    intro U hU hUY
    simp only [firstActivity, map_sum, hsub U hU hUY]
    refine sum_congr rfl fun i _ ↦ congrArg _ ?_
    exact map_localize_image φ hg 𝒳 P₀ Y' (G i) 𝒳' P₀' Y'' (G' i) U
      (fun X hX P hP h ↦ h ▸ hroot X hX P hP)
      (fun X hX P hP h ↦ h ▸ hroot' X hX P hP) (hf U hUY) (h𝒳 U hU hUY)
      (fun X hX hXU ↦ hP₀ X hX (hXU.trans hUY)) (hP U hU hUY) (hG U hU hUY i)
  unfold finiteActivity
  refine map_localize_image φ hg₂ 𝒴 P₀₂ Y'₂ _ 𝒴' P₀₂' Y''₂ _ Y hroot₂ hroot₂'
    hf₂ h𝒴 hP₀₂ hP₂ ?_
  intro X hX hXY P hP hPY Q hQ
  simp only [secondFamily, map_add, map_sub,
    hshift X hX hXY P hP hPY Q hQ _ (Set.mem_insert _ _),
    hshift X hX hXY P hP hPY Q hQ _ (Set.mem_insert_of_mem _ (Set.mem_singleton _)),
    hfirst X hX hXY, hI X hX hXY]

end AbelianGauge
