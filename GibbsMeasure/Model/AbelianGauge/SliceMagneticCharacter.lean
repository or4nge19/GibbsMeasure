/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.SliceInsertionKernel
public import GibbsMeasure.Specification.RandomField.Character
public import GibbsMeasure.Mathlib.MeasureTheory.Function.L2Kernel.TransferMultiplication

/-!
# Lower-slice magnetic characters

The curvature character on the lower configuration of a Gaussian slab becomes right
multiplication of its transfer. Flat slice translations preserve that character.
These are ingredients for QED3.tex (31a47c5):3169–3184; the complete mixed functional
identity, including its Fourier normalization, remains the C10-MT obligation.
-/

@[expose] public section

noncomputable section

open Matrix MeasureTheory CubicalCell CubicalCochain RandomField
open scoped ENNReal

namespace AbelianGauge

variable {X ι I : Type*} [AddCommGroup X] [LinearOrder ι] [Fintype ι]
  {e : ι → X} {r : ℝ} {k : ℕ} [MeasurableSpace I]

/-- Curvature characters are essentially bounded on the full configuration space,
for any measure and without restricting the flux sector. -/
theorem memLp_top_char_fieldStrength [Finite X]
    (β : CubicalCell X ι (k + 1) →₀ ℝ) (μ : Measure (Configuration e r k × I)) :
    MemLp (fun p : Configuration e r k × I ↦ char β (fieldStrength e r k p.1)) ∞ μ :=
  Lp.memLp_top_of_norm_le
    ((char β).continuous.measurable.comp
      (measurable_fieldStrength.comp measurable_fst)).aestronglyMeasurable
    fun _ ↦ (norm_char_apply β _).le

/-- On a finite lattice the native character is exactly the exponential of the
source's sum over every plaquette, for every real cochain. -/
theorem char_fieldStrength_equivFunOnFinite [Fintype X]
    (β : CubicalCell X ι (k + 1) → ℝ) (c : Configuration e r k) :
    char (Finsupp.equivFunOnFinite.symm β) (fieldStrength e r k c) =
      Complex.exp ((∑ σ, β σ * fieldStrength e r k c σ : ℝ) * Complex.I) := by
  rw [char_apply, pairing, Finsupp.sum_fintype _ _ fun _ ↦ zero_mul _]
  rfl

section Translation

variable [Fintype X] [Finite I]

/-- A flat background translation commutes with the magnetic curvature character.
The character is the existing random-field character acting by native L∞ multiplication. -/
theorem sliceTranslation_comp_mul_char_fieldStrength (hr : 0 < r)
    (η : Configuration e r k) (hη : fieldStrength e r k η = 0)
    (β : CubicalCell X ι (k + 1) →₀ ℝ) :
    let u := fun p : Configuration e r k × I ↦ char β (fieldStrength e r k p.1)
    let U := Lp.mulOfMemLpTop 2 (sliceMeasure e r k I) u
      (memLp_top_char_fieldStrength β _)
    (sliceTranslation I hr η).val ∘L U = U ∘L (sliceTranslation I hr η).val := by
  intro u U
  ext1 f
  apply Lp.ext
  have hmp := measurePreserving_sliceShift (I := I) hr η
  have hp := hmp.quasiMeasurePreserving.ae_eq_comp
    (Lp.coeFn_mulOfMemLpTop u (memLp_top_char_fieldStrength β _) f)
  filter_upwards [coeFn_sliceTranslation hr η (U f),
    Lp.coeFn_mulOfMemLpTop u (memLp_top_char_fieldStrength β _)
      ((sliceTranslation I hr η).val f), coeFn_sliceTranslation hr η f, hp]
    with p h1 h2 h3 h4
  change ((sliceTranslation I hr η).val (U f) : Configuration e r k × I → ℂ) p =
    (U ((sliceTranslation I hr η).val f) : Configuration e r k × I → ℂ) p
  rw [h1, h2, h3]
  simp only [Function.comp_apply] at h4
  rw [h4]
  have hF : fieldStrength e r k (p.1 + η) = fieldStrength e r k p.1 := by
    rw [map_add, hη, add_zero]
  exact congrArg (fun z : ℂ ↦ z * f (p.1 + η, p.2)) (congrArg (char β) hF)

/-- Conjugation by a flat translation preserves right multiplication by a curvature
character. This applies to every operator, without a kernel or summability premise. -/
theorem sliceTranslationEquiv_conj_comp_mul_char_fieldStrength (hr : 0 < r)
    (η : Configuration e r k) (hη : fieldStrength e r k η = 0)
    (β : CubicalCell X ι (k + 1) →₀ ℝ) :
    let H := Lp ℂ 2 (sliceMeasure e r k I)
    let Op := H →L[ℂ] H
    let V := sliceTranslationEquiv I hr η
    let u := fun p : Configuration e r k × I ↦ char β (fieldStrength e r k p.1)
    let U := Lp.mulOfMemLpTop 2 (sliceMeasure e r k I) u
      (memLp_top_char_fieldStrength β _)
    let conj : Op → Op := by
      with_reducible_and_instances exact fun A : Op ↦ V.conjStarAlgEquiv A
    ∀ (A : Op), conj A ∘L U = conj (A ∘L U) := by
  intro H Op V u U conj A
  have hV : V.symm.toContinuousLinearEquiv.toContinuousLinearMap =
      (sliceTranslation I hr (-η)).val := by
    ext f
    rfl
  have ht := sliceTranslation_comp_mul_char_fieldStrength (I := I) hr (-η)
    (by rw [map_neg, hη, neg_zero]) β
  have hcomm : V.symm.toContinuousLinearEquiv.toContinuousLinearMap ∘L U =
      U ∘L V.symm.toContinuousLinearEquiv.toContinuousLinearMap :=
    (congrArg (fun Q ↦ Q ∘L U) hV).trans
      (ht.trans (congrArg (fun Q ↦ U ∘L Q) hV.symm))
  apply ContinuousLinearMap.ext
  intro f
  simp only [conj, ContinuousLinearMap.comp_apply,
    LinearIsometryEquiv.conjStarAlgEquiv_apply_apply]
  exact congrArg (fun y ↦ V (A y)) (DFunLike.congr_fun hcomm f)

end Translation

section Magnetic

variable [Fintype X] [Fintype I] [MeasurableSingletonClass I]
  {J : Type*} [MeasurableSpace J] [MeasurableSingletonClass J] [Fintype J]

/-- The scalar curvature character passes through any rectangular magnetic multiplier.
The two Fock spaces may have different mode sets. -/
theorem sliceMagneticOp_comp_mul_char_fieldStrength (hr : 0 < r)
    (b : CubicalCell X ι (k + 1 + 1) → ℝ)
    {N : Configuration e r (k + 1) → Matrix I J ℂ}
    (hN : ∀ i j, Measurable fun c ↦ N c i j) {C : ℝ}
    (hNC : ∀ c i j, ‖N c i j‖ ≤ C) (β : CubicalCell X ι (k + 1 + 1) →₀ ℝ) :
    let uI := fun p : Configuration e r (k + 1) × I ↦ char β (fieldStrength e r (k + 1) p.1)
    let uJ := fun p : Configuration e r (k + 1) × J ↦ char β (fieldStrength e r (k + 1) p.1)
    sliceMagneticOp hr b hN hNC ∘L Lp.mulOfMemLpTop 2 (sliceMeasure e r (k + 1) J) uJ
        (memLp_top_char_fieldStrength β _) =
      Lp.mulOfMemLpTop 2 (sliceMeasure e r (k + 1) I) uI
        (memLp_top_char_fieldStrength β _) ∘L sliceMagneticOp hr b hN hNC := by
  intro uI uJ
  ext1 f
  apply Lp.ext
  refine ae_prod_count_iff.2 fun i ↦ ?_
  have hf : ∀ᵐ x ∂(volume : Measure (Configuration e r (k + 1))), ∀ j : J,
      Lp.mulOfMemLpTop 2 (sliceMeasure e r (k + 1) J) uJ
        (memLp_top_char_fieldStrength β _) f (x, j) = uJ (x, j) * f (x, j) :=
    ae_all_iff.2 fun j ↦ ae_prod_count_iff.1
      (Lp.coeFn_mulOfMemLpTop uJ (memLp_top_char_fieldStrength β _) f) j
  filter_upwards [ae_prod_count_iff.1 (coeFn_sliceMagneticOp hr b hN hNC
      (Lp.mulOfMemLpTop 2 (sliceMeasure e r (k + 1) J) uJ
        (memLp_top_char_fieldStrength β _) f)) i,
    ae_prod_count_iff.1 (Lp.coeFn_mulOfMemLpTop uI
      (memLp_top_char_fieldStrength β _) (sliceMagneticOp hr b hN hNC f)) i,
    ae_prod_count_iff.1 (coeFn_sliceMagneticOp hr b hN hNC f) i, hf] with x h1 h2 h3 h4
  change (sliceMagneticOp hr b hN hNC (Lp.mulOfMemLpTop 2
      (sliceMeasure e r (k + 1) J) uJ (memLp_top_char_fieldStrength β _) f)) (x, i) =
    (Lp.mulOfMemLpTop 2 (sliceMeasure e r (k + 1) I) uI
      (memLp_top_char_fieldStrength β _) (sliceMagneticOp hr b hN hNC f)) (x, i)
  rw [h1, h2, h3, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [h4 j]; exact mul_left_comm _ _ _

/-- The lower character enters the electric slot of a magnetic sandwich on the right.
Flatness is used only to pass the inverse background translation. -/
theorem sliceInsertionSandwich_comp_mul_char_fieldStrength (hr : 0 < r)
    (b b' : CubicalCell X ι (k + 1 + 1) → ℝ)
    {N : Configuration e r (k + 1) → Matrix I J ℂ}
    (hN : ∀ i j, Measurable fun c ↦ N c i j) {C : ℝ}
    (hNC : ∀ c i j, ‖N c i j‖ ≤ C)
    (η : Configuration e r (k + 1)) (hη : fieldStrength e r (k + 1) η = 0)
    (A : Lp ℂ 2 (sliceMeasure e r (k + 1) I) →L[ℂ]
      Lp ℂ 2 (sliceMeasure e r (k + 1) I))
    (β : CubicalCell X ι (k + 1 + 1) →₀ ℝ) :
    let uI := fun p : Configuration e r (k + 1) × I ↦ char β (fieldStrength e r (k + 1) p.1)
    let uJ := fun p : Configuration e r (k + 1) × J ↦ char β (fieldStrength e r (k + 1) p.1)
    let UI := Lp.mulOfMemLpTop 2 (sliceMeasure e r (k + 1) I) uI
      (memLp_top_char_fieldStrength β _)
    let UJ := Lp.mulOfMemLpTop 2 (sliceMeasure e r (k + 1) J) uJ
      (memLp_top_char_fieldStrength β _)
    sliceInsertionSandwich (e := e) (N := N) (k := k) hr b b' hN hNC η A ∘L UJ =
      sliceInsertionSandwich (e := e) (N := N) (k := k) hr b b' hN hNC η (A ∘L UI) := by
  intro uI uJ UI UJ
  let E := ↥(Lp ℂ 2 (sliceMeasure e r (k + 1) I))
  let F := ↥(Lp ℂ 2 (sliceMeasure e r (k + 1) J))
  have move (R : E →L[ℂ] F) (V A W : E →L[ℂ] E) (M : F →L[ℂ] E)
      (UI : E →L[ℂ] E) (UJ : F →L[ℂ] F)
      (hm : M ∘L UJ = UI ∘L M) (ht : W ∘L UI = UI ∘L W) :
      (R ∘L (V ∘L A ∘L W) ∘L M) ∘L UJ =
        R ∘L (V ∘L (A ∘L UI) ∘L W) ∘L M := by
    calc
      _ = R ∘L V ∘L A ∘L W ∘L (M ∘L UJ) := by
        simp only [ContinuousLinearMap.comp_assoc]
      _ = R ∘L V ∘L A ∘L W ∘L (UI ∘L M) :=
        congrArg (fun Z ↦ R ∘L V ∘L A ∘L W ∘L Z) hm
      _ = R ∘L V ∘L A ∘L (W ∘L UI) ∘L M := by
        simp only [ContinuousLinearMap.comp_assoc]
      _ = R ∘L V ∘L A ∘L (UI ∘L W) ∘L M :=
        congrArg (fun Z ↦ R ∘L V ∘L A ∘L Z ∘L M) ht
      _ = _ := by simp only [ContinuousLinearMap.comp_assoc]
  have hm := sliceMagneticOp_comp_mul_char_fieldStrength
    (e := e) (k := k) (N := N) hr b hN hNC β
  have ht := sliceTranslation_comp_mul_char_fieldStrength (e := e) (k := k + 1) (I := I) hr (-η)
    (by rw [map_neg, hη, neg_zero]) β
  exact move (sliceMagneticOpStar hr b' hN hNC) (sliceTranslation I hr η).val A
    (sliceTranslation I hr (-η)).val (sliceMagneticOp hr b hN hNC) UI UJ hm ht

end Magnetic

section Slab

variable {Y J : Type*} [AddCommGroup Y] [Fintype Y] {n : ℕ} (e' : Fin n → Y)
  [Fintype I] [Finite J] [MeasurableSpace J] [MeasurableSingletonClass J]

omit [MeasurableSpace I] in
/-- The lower magnetic character of a Gaussian fibre-density slab acts on the right
of its actual transfer. Measurability and square integrability follow from the Gaussian
bound; no transfer identity is an input. This is the missing input-side composition
between SliceDisjointIntegral and SliceSourceTransferSqrt, not the source mixed trace. -/
theorem transferOp_sliceInsIntegrand_cfibreDensity_mul_char (hr : 0 < r)
    {N : Configuration e' r (0 + 1) → Matrix I J ℂ}
    (hN : ∀ i j, Measurable fun c ↦ N c i j) {CN : ℝ}
    (hNC : ∀ c i j, ‖N c i j‖ ≤ CN) (b b' : CubicalCell Y (Fin n) 2 → ℝ)
    (β : CubicalCell Y (Fin n) 2 →₀ ℝ)
    {h : Configuration e' r (0 + 1) × (CubicalCell Y (Fin n) 0 → ℝ) → I → I →
      (CubicalCell Y (Fin n) 1 → ℝ) → ℂ}
    (hh : ∀ i i', Measurable (Function.uncurry fun p E ↦ h p i i' E)) {C ε : ℝ}
    (hε : 0 < ε)
    (hdom : ∀ p i i' E, ‖h p i i' E‖ ≤ C * Real.exp (-(ε * ∑ σ, E σ ^ 2))) :
    let Ψ := fun x α x' ↦ Matrix.of fun i i' ↦ cfibreDensity e' r (0 + 1)
      (h (x, α) i i') (x' - x - realShift e' r (0 + 1) (coboundary e' 0 α))
    let u := fun p : Configuration e' r (0 + 1) × J ↦ char β (fieldStrength e' r (0 + 1) p.1)
    let ν := Measure.pi fun _ : CubicalCell Y (Fin n) 0 ↦ boxMeasure₁ r
    transferOp (Z := Configuration e' r (0 + 1)) ν volume (sliceInsIntegrand e' r N b b'
      fun x α x' ↦ char β (fieldStrength e' r (0 + 1) x) • Ψ x α x') =
        transferOp (Z := Configuration e' r (0 + 1)) ν volume (sliceInsIntegrand e' r N b b' Ψ) ∘L
          Lp.mulOfMemLpTop 2 (sliceMeasure e' r (0 + 1) J) u
            (memLp_top_char_fieldStrength β _) := by
  classical
  let _ := Fintype.ofFinite J
  intro Ψ u ν
  have := sigmaFinite_volume_configuration (e := e') (k := 0 + 1) hr
  have : IsFiniteMeasure (boxMeasure₁ r) := isFiniteMeasure_restrict.2 (by simp)
  have hK := memLp_transferKernel (ζ := (volume : Measure (Configuration e' r (0 + 1))))
    (measurable_sliceInsIntegrand_cfibreDensity_apply hr hN b b' hh hε hdom)
    (lintegral_transferAbsKernel_sliceInsIntegrand_cfibreDensity_sq_ne_top
      hr hNC b b' hε hdom)
  exact transferOp_eq_comp_mulOfMemLpTop u (memLp_top_char_fieldStrength β _)
    (fun x α x' i' i ↦ by
      simp only [sliceInsIntegrand, Matrix.mul_smul, Matrix.smul_mul,
        Matrix.smul_apply, smul_eq_mul]
      exact mul_comm _ _) hK

end Slab

end AbelianGauge
