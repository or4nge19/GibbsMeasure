/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Specification.RandomField.ReflectionPositivity
public import GibbsMeasure.Mathlib.MeasureTheory.ReflectionPositivity.Pi
public import Mathlib.Probability.ProductMeasure

/-!
# Reflection positivity of an independent product field

Let `τ` be a transformation of the configurations (Georgii (5.1): a bijection of the sites and a
measurable bijection of the state space at each site) whose spin maps preserve a probability `ν`,
and let `P` be a set of sites on which `τ` has **no glide**: a site `i ∈ P` read by `τ` from a site
of `P` is fixed, with the identity spin. Then the product field `ν^S` is reflection positive at
`τ` on `P` (`RandomField.isReflectionPositive_infinitePi`).

This is the `β = 0` argument of YM4/LP Theorem `lp:thm-all-mirrors` (`YM4/LP/YM4_LP.tex`
L1130–1141, upstream `58f1e2e`): condition on the variables fixed by the mirror; the two remaining
variable sets of the closed halves are independent and exchanged by the reflection, so the
reflection form is the integral of an absolute square. The proof here moves the spin maps of the
reflected variables into a measure-preserving pure spin transformation, restricts to the finitely
many variables read, and applies `MeasureTheory.integral_pi_conj_comp_mul_mul_exp_nonneg` with the
trivial weight.
-/

@[expose] public section

noncomputable section

open MeasureTheory MeasureTheory.GibbsMeasure Set
open scoped ComplexConjugate ComplexOrder

namespace RandomField

variable {S E : Type*} [MeasurableSpace E]

/-- **Reflection positivity of an independent product field** (YM4/LP `lp:thm-all-mirrors`,
`β = 0`, L1130–1141): for a transformation `τ` whose spins preserve `ν` and a set `P` on which
`τ` has no glide (`τ` reads a site of `P` from a site of `P` only if it fixes it with the identity
spin), `ν^S` is reflection positive at `τ` on `P`. -/
theorem isReflectionPositive_infinitePi (τ : Transformation S E) {ν : Measure E}
    [IsProbabilityMeasure ν] (hτ : ∀ i, MeasurePreserving (τ.spin i) ν ν) {P : Set S}
    (hP : ∀ i ∈ P, τ.sites.symm i ∈ P → τ.sites.symm i = i ∧ ∀ x, τ.spin i x = x) :
    IsReflectionPositive (Measure.infinitePi fun _ : S ↦ ν) τ.toFun P := by
  classical
  intro Λ hΛ G hG hb
  set μ := Measure.infinitePi fun _ : S ↦ ν with hμ
  have hGdep : DependsOn G Λ := hG.dependsOn_of_cylinderEvents
  have hGm : Measurable G := hG.mono cylinderEvents_le_pi le_rfl
  obtain ⟨C, hC⟩ := hb
  rcases isEmpty_or_nonempty (S → E) with hS | ⟨⟨F₀⟩⟩
  · simp [integral_of_isEmpty]
  -- the moved part `Λ₁` of `Λ`; `τ` reads it from outside `Λ`
  set Λ₁ := Λ.filter fun i ↦ τ.sites.symm i ≠ i with hΛ₁
  have hfix : ∀ i ∈ Λ, i ∉ Λ₁ → τ.sites.symm i = i := fun i hi h ↦ by
    by_contra h'
    exact h (Finset.mem_filter.2 ⟨hi, h'⟩)
  have hout : ∀ i ∈ Λ₁, τ.sites.symm i ∉ Λ := fun i hi h ↦
    (Finset.mem_filter.1 hi).2 (hP i (hΛ (Finset.mem_filter.1 hi).1) (hΛ h)).1
  have hspin : ∀ i ∈ Λ, i ∉ Λ₁ → ∀ x, τ.spin i x = x := fun i hi h ↦
    (hP i (hΛ hi) (by rw [hfix i hi h]; exact hΛ hi)).2
  have hsub : Λ₁ ⊆ Λ := Finset.filter_subset _ _
  -- the swap `r` of `Λ₁` with the sites it is read from
  set r₀ : S → S := fun x ↦
    if x ∈ Λ₁ then τ.sites.symm x else if τ.sites x ∈ Λ₁ then τ.sites x else x with hr₀def
  have hr₀ : Function.Involutive r₀ := by
    intro x
    by_cases hx : x ∈ Λ₁
    · have h1 : τ.sites.symm x ∉ Λ₁ := fun h ↦ hout x hx (hsub h)
      simp [r₀, hx, h1]
    · by_cases hx' : τ.sites x ∈ Λ₁
      · simp [r₀, hx, hx']
      · simp [r₀, hx, hx']
  set r : Equiv.Perm S := Function.Involutive.toPerm r₀ hr₀ with hrdef
  have hr : ∀ x, r x = r₀ x := fun _ ↦ rfl
  -- the pure spin transformation applying the spins of the reflected variables
  let Ψ : Transformation S E :=
    { sites := Equiv.refl S
      spin := fun j ↦ if τ.sites j ∈ Λ₁ then τ.spin (τ.sites j) else MeasurableEquiv.refl E }
  have hΨ : MeasurePreserving Ψ.toMeasurableEquiv μ μ :=
    Ψ.measurePreserving_infinitePi fun j ↦ by
      by_cases h : τ.sites j ∈ Λ₁
      · have e : Ψ.spin j = τ.spin (τ.sites j) := ite_eq_left h
        rw [e]
        exact hτ _
      · have e : Ψ.spin j = MeasurableEquiv.refl E := ite_eq_right h
        rw [e]
        exact MeasurePreserving.id ν
  have hΨapply : ∀ F j, Ψ.toFun F j =
      (if τ.sites j ∈ Λ₁ then τ.spin (τ.sites j) else MeasurableEquiv.refl E) (F j) :=
    fun _ _ ↦ rfl
  have hτapply : ∀ F i, τ.toFun F i = τ.spin i (F (τ.sites.symm i)) := fun _ _ ↦ rfl
  -- `G ∘ τ = G ∘ (· ∘ r) ∘ Ψ` and `G = G ∘ Ψ`
  have hk1 : ∀ F, G (τ.toFun F) = G (Ψ.toFun F ∘ r) := fun F ↦ hGdep fun i hi ↦ by
    rw [hτapply, Function.comp_apply, hr]
    by_cases hi1 : i ∈ Λ₁
    · simp only [r₀, hi1, ↓reduceIte, hΨapply, Equiv.apply_symm_apply]
    · have hsi : τ.sites i = i := by
        conv_lhs => rw [← hfix i hi hi1]
        exact Equiv.apply_symm_apply _ _
      simp only [r₀, hi1, ↓reduceIte, hsi, hΨapply, hfix i hi hi1, MeasurableEquiv.refl_apply,
        hspin i hi hi1]
  have hk2 : ∀ F, G F = G (Ψ.toFun F) := fun F ↦ hGdep fun i hi ↦ by
    have hn : τ.sites i ∉ Λ₁ := fun h ↦ hout _ h (by rw [Equiv.symm_apply_apply]; exact hi)
    rw [hΨapply, ite_eq_right hn, MeasurableEquiv.refl_apply]
  have hstep : ∫ F, conj (G (τ.toFun F)) * G F ∂μ = ∫ F, conj (G (F ∘ r)) * G F ∂μ :=
    (integral_congr_ae (Filter.Eventually.of_forall fun F ↦
      congrArg₂ (· * ·) (congrArg conj (hk1 F)) (hk2 F))).trans
      (hΨ.integral_comp' (fun F ↦ conj (G (F ∘ r)) * G F))
  rw [hstep]
  -- restrict to the finitely many variables read
  set J : Finset S := Λ ∪ Λ₁.image τ.sites.symm with hJ
  have hrJ : ∀ x, r x ∈ J ↔ x ∈ J := by
    have h1 : ∀ x, x ∈ J → r x ∈ J := by
      intro x hx
      rw [hr]
      by_cases hx1 : x ∈ Λ₁
      · simp only [r₀, hx1, ↓reduceIte]
        exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ hx1)
      · by_cases hx2 : τ.sites x ∈ Λ₁
        · simp only [r₀, hx1, hx2, ↓reduceIte]
          exact Finset.mem_union_left _ (hsub hx2)
        · simp only [r₀, hx1, hx2, ↓reduceIte]
          exact hx
    exact fun x ↦ ⟨fun h ↦ by simpa [hr, hr₀ x] using h1 _ h, h1 x⟩
  set rJ : Equiv.Perm J := r.subtypePerm hrJ with hrJdef
  set ext : (J → E) → S → E := fun ω i ↦ if h : i ∈ J then ω ⟨i, h⟩ else F₀ i with hext
  have hextm : Measurable ext := by
    refine measurable_pi_iff.2 fun i ↦ ?_
    by_cases h : i ∈ J
    · have e : (fun ω : J → E ↦ ext ω i) = fun ω ↦ ω ⟨i, h⟩ :=
        funext fun ω ↦ by simp [hext, h]
      rw [e]
      exact measurable_pi_apply _
    · have e : (fun ω : J → E ↦ ext ω i) = fun _ ↦ F₀ i := funext fun ω ↦ by simp [hext, h]
      rw [e]
      exact measurable_const
  set G' : (J → E) → ℂ := fun ω ↦ G (ext ω) with hG'
  have he1 : ∀ F, G F = G' (J.restrict F) := fun F ↦ hGdep fun i hi ↦ by
    have hiJ : i ∈ J := Finset.mem_union_left _ hi
    simp [hext, hiJ]
  have he2 : ∀ F, G (F ∘ r) = G' (J.restrict F ∘ rJ) := fun F ↦ by
    rw [he1 (F ∘ r)]
    rfl
  have hint : ∫ F, conj (G (F ∘ r)) * G F ∂μ =
      ∫ ω, conj (G' (ω ∘ rJ)) * G' ω ∂Measure.pi fun _ : J ↦ ν := by
    rw [← Measure.infinitePi_map_restrict (μ := fun _ : S ↦ ν) (I := J),
      integral_map (Finset.measurable_restrict _).aemeasurable]
    · exact integral_congr_ae (Filter.Eventually.of_forall fun F ↦ by
        dsimp only
        rw [he1 F, he2 F])
    · refine (Measurable.aestronglyMeasurable ?_)
      exact (Complex.continuous_conj.measurable.comp ((hGm.comp hextm).comp
        (measurable_pi_iff.2 fun j ↦ measurable_pi_apply (rJ j)))).mul (hGm.comp hextm)
  rw [hint]
  -- the finite product lemma with the trivial weight
  have hGdep' : DependsOn G' {j : J | (j : S) ∈ Λ} := fun ω ω' h ↦ hGdep fun i hi ↦ by
    have hiJ : i ∈ J := Finset.mem_union_left _ hi
    simpa [hext, hiJ] using h ⟨i, hiJ⟩ hi
  have hexch : ∀ j : J, rJ j ≠ j →
      (j ∈ {j : J | (j : S) ∈ Λ} ↔ rJ j ∉ {j : J | (j : S) ∈ Λ}) := by
    rintro ⟨x, hx⟩ hne
    have hne' : r₀ x ≠ x := fun h ↦ hne (Subtype.ext h)
    simp only [Set.mem_ofPred_eq, hrJdef, Equiv.Perm.subtypePerm_apply, hr]
    by_cases hx1 : x ∈ Λ₁
    · simp only [r₀, hx1, ↓reduceIte]
      exact ⟨fun _ ↦ hout x hx1, fun _ ↦ hsub hx1⟩
    · by_cases hx2 : τ.sites x ∈ Λ₁
      · simp only [r₀, hx1, hx2, ↓reduceIte]
        have hxΛ : x ∉ Λ := by
          have := hout _ hx2
          rwa [Equiv.symm_apply_apply] at this
        exact ⟨fun h ↦ absurd h hxΛ, fun h ↦ absurd (hsub hx2) h⟩
      · exact absurd (by simp [r₀, hx1, hx2]) hne'
  have h := integral_pi_conj_comp_mul_mul_exp_nonneg (𝕜 := ℂ) (ν := fun _ : J ↦ ν) rJ
    (fun _ ↦ rfl) hexch (A := fun _ ↦ 0) measurable_const (fun _ _ _ ↦ rfl) (CA := 0)
    (fun _ ↦ le_rfl) (J := Fin 0) (a := fun j ↦ Fin.elim0 j) (fun j ↦ Fin.elim0 j)
    (fun j ↦ Fin.elim0 j) (Ca := 0) (fun j ↦ Fin.elim0 j) le_rfl (hGm.comp hextm) hGdep'
    (C := C) (fun ω ↦ hC _)
  simpa using h

end RandomField
