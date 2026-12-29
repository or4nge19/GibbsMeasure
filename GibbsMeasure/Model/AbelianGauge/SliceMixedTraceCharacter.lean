/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.SliceMixedTraceIntegral
public import GibbsMeasure.Model.AbelianGauge.SliceMagneticCharacter

/-!
# The lower magnetic character of the constructed mixed transfer

The common regularized kernel family constructs measurable slab densities with strict
Gaussian decay. Their lower magnetic character acts on the input of the transfer and
passes through conjugation by the constructed flat background translation.
This proves the lower-character identification in the C10-MT reduction, not its other
source identifications or the printed mixed trace equation.
-/

@[expose] public section

noncomputable section

open Matrix MeasureTheory CubicalCell CubicalCochain ExteriorAlgebra AffineSignedPerm Complex
  BoundedContinuousFunction RandomField
open scoped ENNReal InnerProductSpace

namespace AbelianGauge

variable
    {T spin α : Type*} [AddCommGroup T] [DecidableEq T]
    [Fintype spin] [DecidableEq spin] [Fintype α]
    (τ : T) (m : Fin 2 → ℕ) [∀ i, NeZero (m i)] {r q : ℝ} [Fact (0 < r)]
    (hrq : r * q = 2 * Real.pi) (t₀ : T) {steps : ℕ}
    (e : Fin (steps + 2) ≃ T) (he : ∀ i, e (finRotate (steps + 2) i) + τ = e i)
    (χ : Set.powersetCard (Fin 2) 1 → ℤ)
    (γ : Fin 3 → Matrix spin spin ℂ) (hγ : ∀ μ, (γ μ).IsHermitian)
    (hγγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0)
    (w : Fin 4 → ℝ) (hw0 : 0 ≤ w 0) (hwl : 0 ≤ w (Fin.last 3))
    (ρ mass : ℝ) (hρ : |ρ| ≤ 1) (ev : spin → ℝ)
    (hγ0 : γ 0 = diagonal fun σ ↦ (ev σ : ℂ)) (hev : ∀ σ, ev σ = 1 ∨ ev σ = -1)
    {J S : α → Type*} [∀ a, Fintype (J a)] [∀ a, Fintype (S a)]
    [∀ a, DecidableEq (S a)]
    [∀ a, LinearOrder (J a × Fin 2 × spin)]
    (timeOf : α → T) (primed : α → Prop) [DecidablePred primed]
    (cl : ∀ a, J a ↪ SlabLabel 2 (∀ i : Fin 2, ZMod (m i)))
    (hc : ∀ a j, (cl a j).2.1.right⁻¹ 0 = 0)
    (hdcl : ∀ a b, timeOf a = timeOf b → a ≠ b → ∀ x y, cl a x ≠ cl b y)
    (yJ : ∀ a, J a → Fin 2 → ℤ)
    (hcl : ∀ a j, (cl a j).1 = Fintype.linearCombination ℤ (torusSteps m) (yJ a j))
    (L : ∀ a, S a → (Fin 2 → ℤ) × Fin 2)
    (hL : ∀ a, Function.Injective fun σ ↦ (linkEquiv
      (Fintype.linearCombination ℤ (torusSteps m) (L a σ).1, (L a σ).2) :
        CubicalCell (∀ i : Fin 2, ZMod (m i)) (Fin 2) 1))
    (hdL : ∀ a b, timeOf a = timeOf b → a ≠ b → ∀ σ υ,
      (linkEquiv (Fintype.linearCombination ℤ (torusSteps m) (L a σ).1, (L a σ).2) :
        CubicalCell (∀ i : Fin 2, ZMod (m i)) (Fin 2) 1) ≠
      linkEquiv (Fintype.linearCombination ℤ (torusSteps m) (L b υ).1, (L b υ).2))
    (lo hi : α → Fin 2 → ℤ)
    (hfree : ∀ time, ∃ σ₀ : CubicalCell (∀ i, ZMod (m i)) (Fin 2) 2,
      ∀ a, timeOf a = time → ∀ σ ∈ boxCells coordFrame (lo a) (hi a) 2,
        (⟨Fintype.linearCombination ℤ (torusSteps m) σ.site, σ.dirs⟩ :
          CubicalCell (∀ i, ZMod (m i)) (Fin 2) 2) ≠ σ₀)
    (x : ∀ a, Lp (EuclideanSpace ℂ (Finset (J a × Fin 2 × spin))) 2
        (volume : Measure (EuclideanSpace ℝ (S a))) →L[ℂ]
      Lp (EuclideanSpace ℂ (Finset (J a × Fin 2 × spin))) 2
        (volume : Measure (EuclideanSpace ℝ (S a))))
    (hx : ∀ a, x a ∈ localWeylAlgebra 0 q
      (fun v : J a × Fin 2 × spin ↦ vertexEquiv (yJ a v.1)) modeCharge
      (fun σ ↦ linkEquiv (L a σ)))
    (β : CubicalCell (T × (∀ i : Fin 2, ZMod (m i))) (Fin 3) 2 → ℝ)
    [MeasurableSpace (Finset (SlabIndex spin 2 (∀ i : Fin 2, ZMod (m i)) ×ₗ Fin 2))]
    [MeasurableSingletonClass
      (Finset (SlabIndex spin 2 (∀ i : Fin 2, ZMod (m i)) ×ₗ Fin 2))]
    {κ : Type*} [Countable κ] (v : HilbertBasis κ ℂ (Lp ℂ 2
      (sliceMeasure (torusSteps m) r (0 + 1)
        (Finset (SlabIndex spin 2 (∀ i : Fin 2, ZMod (m i)) ×ₗ Fin 2)))))


include τ m hrq t₀ χ γ w ρ mass ev hev timeOf primed cl yJ L hL hdL lo hi hfree x hx β

/-- The actual transfer with a lower curvature character is right multiplication by
that character. Conjugation by the constructed flat seam preserves this composition.
The kernels, background and sector lifts are constructed, and no transfer identity is assumed. -/
theorem mixedTrace_lowerCharacterComposition :
    let Y := ∀ i : Fin 2, ZMod (m i)
    let l := fun time ↦ (Finset.univ : Finset {a // timeOf a = time}).toList.map Subtype.val
    let t := fun a ↦ if primed a then (1 / 8 : ℝ) else 1 / 4
    let Nbg : Configuration (torusSteps m) r (0 + 1) →
        Matrix (Finset (SlabIndex spin 2 Y ×ₗ Fin 2))
          (Finset (SlabIndex spin 2 Y ×ₗ Fin 2)) ℂ :=
      slabMatrix τ (torusSteps m) γ w ρ mass ev (cubicBackground m χ)
    let hr : 0 < r := Fact.out
    let hq : q ≠ 0 := by
      intro h
      exact (mul_ne_zero two_ne_zero Real.pi_ne_zero) (hrq.symm.trans (by rw [h, mul_zero]))
    let background := exists_linkField_eq_slabBackground_cubicBackground
      (T := T) (n := 1) (r := r) τ m hr.ne' t₀ χ
    let β₀ : Configuration (timeSteps τ (torusSteps m)) r 1 := background.choose
    let ht : ∀ a, 0 < t a := by
      intro a
      dsimp [t]
      split_ifs <;> norm_num
    let family := exists_regularizedKernels_localWeylFamily
      (J := J) (S := S) (n := 2) (q := q) hq yJ L t ht x hx
    let kr := family.choose
    let H := ↥(Lp ℂ 2 (sliceMeasure (torusSteps m) r (0 + 1)
      (Finset (SlabIndex spin 2 Y ×ₗ Fin 2))))
    let Op := H →L[ℂ] H
    let η := configurationSlice τ (torusSteps m) r (0 + 1) t₀ β₀
    let V := sliceTranslationEquiv (e := torusSteps m) (k := 0 + 1)
      (Finset (SlabIndex spin 2 Y ×ₗ Fin 2)) Fact.out η
    let conj : Op → Op := by
      with_reducible_and_instances exact fun A : Op ↦ V.conjStarAlgEquiv A
    let σ₀ := fun time ↦ Classical.choose (hfree time)
    let sec := fun a ↦ cellSection m (by simp : Fintype.card (Fin 2) = 1 + 1) (σ₀ (timeOf a))
    let hsec := fun a ↦ periods_cellSection (by simp : Fintype.card (Fin 2) = 1 + 1)
      (σ₀ (timeOf a))
    let Ā := fun time a c ↦ sectorRep r (sec a) (hsec a)
      (c + configurationSlice τ (torusSteps m) r (0 + 1) time β₀)
    let U : T → Op := fun time ↦ Lp.mulOfMemLpTop 2
      (sliceMeasure (torusSteps m) r (0 + 1) (Finset (SlabIndex spin 2 Y ×ₗ Fin 2)))
      (fun p ↦ char (Finsupp.equivFunOnFinite.symm (spatialSlice time β))
        (fieldStrength (torusSteps m) r (0 + 1) p.1))
      (memLp_top_char_fieldStrength _ _)
    let h := fun time (p : Configuration (torusSteps m) r (0 + 1) ×
        (CubicalCell Y (Fin 2) 0 → ℝ))
        (i i' : Finset (SlabIndex spin 2 Y ×ₗ Fin 2))
        (E : CubicalCell Y (Fin 2) (0 + 1) → ℝ) ↦
      (Real.exp (-(∑ σ, E σ ^ 2) / 2) : ℂ) *
        cexp ((∑ σ, temporalSlice time β σ * E σ : ℝ) * I) *
        (((l time).map fun a ↦ insStepMatrix (r := r) (torusSteps m) spin ev
          (cl a) (L a) (kr a) (Ā time a p.1)
          (fun z ↦ (AddCircle.equivIco r 0 ((p.2 z : AddCircle r) +
            temporalPhase τ (torusSteps m) r time β₀ z) : ℝ)) 0 E).prod *
            fockWeight (slabModePhase spin fun z ↦ (p.2 z : AddCircle r))) i i'
    let Ψ := fun time z ξ z' ↦ Matrix.of fun i i' ↦
      cfibreDensity (torusSteps m) r (0 + 1) (h time (z, ξ) i i')
        (z' - z - realShift (torusSteps m) r (0 + 1) (coboundary (torusSteps m) 0 ξ))
    let ν := Measure.pi fun _ : CubicalCell Y (Fin 2) 0 ↦ boxMeasure₁ r
    let D : T → Op := fun time ↦ transferOp
      (Z := Configuration (torusSteps m) r (0 + 1)) ν volume
      (sliceInsIntegrand (torusSteps m) r Nbg 0 0 (Ψ time))
    let Dchar : T → Op := fun time ↦ transferOp
      (Z := Configuration (torusSteps m) r (0 + 1)) ν volume
      (sliceInsIntegrand (torusSteps m) r Nbg 0 0 fun z ξ z' ↦
        cexp ((∑ σ, spatialSlice time β σ *
          fieldStrength (torusSteps m) r (0 + 1) z σ : ℝ) * I) • Ψ time z ξ z')
    ∀ time, Dchar time = D time ∘L U time ∧
      ∀ (A : Op), conj A ∘L U time = conj (A ∘L U time)
 := by
  intro Y l t Nbg hr hq background β₀ ht family kr H Op
    η V conj σ₀ sec hsec Ā U h Ψ ν D Dchar
  let φ := Fintype.linearCombination ℤ (torusSteps m)
  let links := fun a σ ↦ (linkEquiv (φ (L a σ).1, (L a σ).2) :
    CubicalCell Y (Fin 2) (0 + 1))
  let bounds := family.choose_spec.2
  let C := bounds.choose
  let ε := bounds.choose_spec.choose
  have hε := bounds.choose_spec.choose_spec.1
  have hkb := bounds.choose_spec.choose_spec.2.1
  have hkm := bounds.choose_spec.choose_spec.2.2.1
  have hflat : fieldStrength (timeSteps τ (torusSteps m)) r 1 β₀ = 0 :=
    background.choose_spec.1
  let Hlocal := fun (_ : T) a ↦
    (fun σ : CubicalCell (Fin 2 → ℤ) (Fin 2) 2 ↦
      (⟨φ σ.site, σ.dirs⟩ : CubicalCell Y (Fin 2) 2)) ''
        (boxCells coordFrame (lo a) (hi a) 2 : Set _)
  have hfreea (time : T) (a : α) : σ₀ (timeOf a) ∉ Hlocal time a := by
    rintro ⟨σ, hσ, heq⟩
    exact Classical.choose_spec (hfree (timeOf a)) a rfl σ hσ heq
  have hlift (time : T) (a : α) :=
    sectorRep_cellSection_add_configurationSlice_isLift hr.ne' hflat time
      (σ₀ (timeOf a)) (hfreea time a)
  have hAm (time : T) (a : α) : Measurable (Ā time a) := by
    with_reducible_and_instances
      exact (hlift time a).1
  have hdL' (time : T) : (l time).Pairwise fun a b ↦ ∀ σ υ, links a σ ≠ links b υ := by
    dsimp [l]
    apply List.pairwise_map.2
    exact (Finset.nodup_toList _).pairwise_of_forall_ne fun a _ b _ hab ↦
      hdL a.val b.val (a.property.trans b.property.symm) (fun h ↦ hab (Subtype.ext h))
  have hev1 (σ : spin) : |ev σ| ≤ 1 := by rcases hev σ with h | h <;> simp [h]
  have hN := measurable_slabMatrix_apply (r := r) τ (torusSteps m)
    γ w ρ mass ev (cubicBackground m χ)
  obtain ⟨CN, hCN⟩ := exists_norm_slabMatrix_le (r := r) τ (torusSteps m)
    γ w ρ mass ev (cubicBackground m χ)
  have hh (t : T) (a b) : Measurable (Function.uncurry fun p E ↦ h t p a b E) := by
    have hθ : Measurable fun z : (Configuration (torusSteps m) r (0 + 1) ×
        (CubicalCell Y (Fin 2) 0 → ℝ)) × (CubicalCell Y (Fin 2) 1 → ℝ) ↦
        fun v ↦ (z.1.2 v : AddCircle r) :=
      measurable_pi_iff.2 fun v ↦ AddCircle.measurable_mk'.comp
        ((measurable_pi_apply v).comp (measurable_snd.comp measurable_fst))
    have hm := measurable_list_prod_insStepMatrix_apply (torusSteps m) (l t) ev cl L hkm
      (ā := fun _ z ↦ fun v ↦ (AddCircle.equivIco r 0
        ((z.1.2 v : AddCircle r) + temporalPhase τ (torusSteps m) r t β₀ v) : ℝ))
      (fun a ↦ (hAm t a).comp (measurable_fst.comp measurable_fst))
      (fun _ ↦ measurable_pi_iff.2 fun v ↦ measurable_subtype_coe.comp
        ((AddCircle.measurableEquivIco r 0).measurable.comp
          (((measurable_pi_apply v).comp hθ).add_const _))) hθ measurable_snd a b
    have hg : Measurable fun E : CubicalCell Y (Fin 2) 1 → ℝ ↦
        (Real.exp (-(∑ σ, E σ ^ 2) / 2) : ℂ) *
          Complex.exp ((∑ σ, temporalSlice t β σ * E σ : ℝ) * Complex.I) := by fun_prop
    exact (hg.comp measurable_snd).mul hm
  choose D₀ hD₀ hε₁ hbound using fun time ↦
    exists_norm_exp_mul_list_prod_insStepMatrix_apply_le (torusSteps m) hev1
      (l time) cl L hL (hdL' time) hε hkb (temporalSlice time β)
  have hdom time p i i' E : ‖h time p i i' E‖ ≤
      D₀ time * Real.exp (-(min ε (1 / 2) * ∑ σ, E σ ^ 2)) := by
    exact hbound time (fun a ↦ Ā time a p.1)
      (fun _ z ↦ (AddCircle.equivIco r 0 ((p.2 z : AddCircle r) +
        temporalPhase τ (torusSteps m) r time β₀ z) : ℝ))
      (fun z ↦ (p.2 z : AddCircle r)) E i i'
  have hη : fieldStrength (torusSteps m) r (0 + 1) η = 0 := by
    simp only [η, fieldStrength_configurationSlice, hflat]
    rfl
  intro time
  refine ⟨?_, ?_⟩
  · with_reducible_and_instances
      have key := transferOp_sliceInsIntegrand_cfibreDensity_mul_char (torusSteps m)
        hr hN hCN 0 0 (Finsupp.equivFunOnFinite.symm (spatialSlice time β))
        (h := h time) (hh time) (hε₁ time) (hdom time)
      convert key using 1
      simp only [Dchar, Ψ, ν, Nbg,
        char_fieldStrength_equivFunOnFinite (k := 0 + 1)]
      rfl
  · intro A
    with_reducible_and_instances
      exact sliceTranslationEquiv_conj_comp_mul_char_fieldStrength
        (e := torusSteps m) (k := 0 + 1)
        (I := Finset (SlabIndex spin 2 Y ×ₗ Fin 2)) hr η hη
        (Finsupp.equivFunOnFinite.symm (spatialSlice time β)) A

end AbelianGauge
