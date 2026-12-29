/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.SliceWeyl

/-!
# Phase transport under arbitrary slice backgrounds

At integer gauge charge the quotient phase is a character of the full configuration
space, including every flux sector. Conjugation by a background translation retains
its character factor; flatness is unnecessary for this electric identity.
-/

@[expose] public section

noncomputable section

open MeasureTheory CubicalCell CubicalCochain Complex
open scoped InnerProductSpace

namespace AbelianGauge

variable {X ι : Type*} [AddCommGroup X] [LinearOrder ι] [Fintype ι]
  {e : ι → X} {r : ℝ} {k : ℕ} {φ : (ι → ℤ) → X}

/-- Lifts on the same domain add, retaining both their phases and their curvatures. -/
theorem IsLiftOn.add {c c' : Configuration e r k}
    {B₁ : Set (CubicalCell (ι → ℤ) ι k)} {B₂ : Set (CubicalCell (ι → ℤ) ι (k + 1))}
    {A A' : CubicalCell (ι → ℤ) ι k → ℝ}
    (h : IsLiftOn φ c B₁ B₂ A) (h' : IsLiftOn φ c' B₁ B₂ A') :
    IsLiftOn φ (c + c') B₁ B₂ (A + A') := by
  refine ⟨fun b hb ↦ ?_, fun σ hσ ↦ ?_⟩
  · rw [map_add, Pi.add_apply, Pi.add_apply, AddCircle.coe_add, h.1 b hb, h'.1 b hb]
  · rw [map_add, Pi.add_apply, h.2 σ hσ, h'.2 σ hσ, map_add, Pi.add_apply]

/-- An admissible quotient phase is a character on all configuration and flux sectors. -/
theorem slicePhaseFun_add_configuration
    {S I : Type*} [Fintype S] (hr : r ≠ 0)
    (hφ : ∀ x i, φ (x + Pi.single i 1) = φ x + e i) {q : ℝ}
    (hrq : r * q = 2 * Real.pi) {s : S → CubicalCell (ι → ℤ) ι (k + 1)}
    {δ : EuclideanSpace ℝ S} (hδ : HasIntegerCharge k q s δ)
    (c c' : Configuration e r (k + 1)) (i : I) :
    slicePhaseFun e I φ s δ (c + c', i) =
      slicePhaseFun e I φ s δ (c, i) * slicePhaseFun e I φ s δ (c', i) := by
  obtain ⟨l, hl⟩ := ((isLiftOn_boxRepLift hφ c).add
    (isLiftOn_boxRepLift hφ c')).exists_eq_add_mul_coboundary hr
      (isLiftOn_boxRepLift hφ (c + c'))
  simp only [slicePhaseFun]
  rw [hl, exp_inner_linkRead_add_mul_coboundary hrq hδ, map_add, inner_add_right,
    Complex.ofReal_add, add_mul, Complex.exp_add]

variable [Fintype X]

/-- Translating a quotient phase by any background retains that background's character.
This includes flat spatial seams without choosing a global potential for them. -/
theorem sliceTranslation_comp_slicePhase
    {S I : Type*} [Fintype S] [MeasurableSpace I] [MeasurableSingletonClass I] [Finite I]
    (hr : 0 < r) (hφ : ∀ x i, φ (x + Pi.single i 1) = φ x + e i)
    {q : ℝ} (hrq : r * q = 2 * Real.pi)
    {s : S → CubicalCell (ι → ℤ) ι (k + 1)} {δ : EuclideanSpace ℝ S}
    (hδ : HasIntegerCharge k q s δ) (η : Configuration e r (k + 1)) (i : I) :
    let H := ↥(Lp ℂ 2 (sliceMeasure e r (k + 1) I))
    let U : H →L[ℂ] H := sliceTranslation I hr η
    U ∘L slicePhase e I hr φ s δ = slicePhaseFun e I φ s δ (η, i) •
      (slicePhase e I hr φ s δ ∘L U) := by
  intro H U
  ext1 f
  apply Lp.ext
  rw [_root_.smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply]
  have hmp := measurePreserving_sliceShift (e := e) (k := k + 1) (I := I) hr η
  have hphase := hmp.quasiMeasurePreserving.ae_eq_comp (coeFn_slicePhase (φ := φ) (s := s) hr δ f)
  filter_upwards [coeFn_sliceTranslation hr η (slicePhase e I hr φ s δ f),
    coeFn_slicePhase (φ := φ) (s := s) hr δ (U f), coeFn_sliceTranslation hr η f, hphase,
    Lp.coeFn_smul (slicePhaseFun e I φ s δ (η, i)) (slicePhase e I hr φ s δ (U f))]
    with p hU hW hUf hp hs
  simp only [Function.comp_apply] at hp
  rw [hU, hp, hs, Pi.smul_apply, smul_eq_mul, hW, hUf,
    slicePhaseFun_add_configuration hr.ne' hφ hrq hδ]
  have hi : slicePhaseFun e I φ s δ (η, p.2) = slicePhaseFun e I φ s δ (η, i) := rfl
  rw [hi]
  ring

/-- Every integrable electric symbol commutes with arbitrary background translation. -/
theorem twistedOp_sliceElectric_comp_sliceTranslation
    {S I : Type*} [Fintype S] [MeasurableSpace I] [MeasurableSingletonClass I] [Finite I]
    (hr : 0 < r) (L : EuclideanSpace ℝ S →ₗ[ℝ] CubicalCell X ι k → ℝ)
    {ν : Measure (EuclideanSpace ℝ S)} {h : EuclideanSpace ℝ S → ℂ}
    (hh : Integrable h ν) (ξ : EuclideanSpace ℝ S) (η : Configuration e r k) :
    Lp.twistedOp ν h (sliceElectric e I hr L) ξ ∘L (sliceTranslation I hr η).val =
      (sliceTranslation I hr η).val ∘L Lp.twistedOp ν h (sliceElectric e I hr L) ξ := by
  refine Lp.twistedOp_comp_eq_comp_twistedOp hh
    (norm_sliceElectric_le (e := e) (k := k) (I := I) (L := L) hr)
    (stronglyMeasurable_inner_sliceElectric (e := e) (k := k) (I := I) (L := L) hr) ?_ ξ
  intro v
  exact (sliceTranslation_comp hr _ η).trans
    ((congrArg (fun z ↦ (sliceTranslation I hr z).val) (add_comm _ η)).trans
      (sliceTranslation_comp hr η _).symm)

/-- Background transport of a whole finite Weyl fibre retains the character of every
coefficient. It applies to the original-operator presentations in every flux sector,
at every electric twist; constant Fock matrices and electric factors are unchanged. -/
theorem sliceTranslation_comp_weylFibre
    {S I J : Type*} [Fintype S] [Fintype J] [MeasurableSpace I]
    [MeasurableSingletonClass I] [Fintype I]
    (hr : 0 < r) (hφ : ∀ x i, φ (x + Pi.single i 1) = φ x + e i)
    {q : ℝ} (hrq : r * q = 2 * Real.pi)
    (s : S → CubicalCell (ι → ℤ) ι (k + 1)) (δ : J → EuclideanSpace ℝ S)
    (hδ : ∀ j, HasIntegerCharge k q s (δ j))
    (ν : J → Measure (EuclideanSpace ℝ S)) (h : J → EuclideanSpace ℝ S → ℂ)
    (hh : ∀ j, Integrable (h j) (ν j)) (M : J → Matrix I I ℂ)
    (ξ : EuclideanSpace ℝ S) (η : Configuration e r (k + 1)) (i : I) :
    let H := ↥(Lp ℂ 2 (sliceMeasure e r (k + 1) I))
    let U : H →L[ℂ] H := sliceTranslation I hr η
    let T := sliceElectric e I hr (linkExtension φ s)
    let W := slicePhase e I hr φ s
    let F := fun j ↦ Lp.fibreMatrix (E := ℂ)
      (μ := (volume : Measure (Configuration e r (k + 1)))) (M j)
    U ∘L Lp.weylFibre T W δ ν h F ξ =
      (∑ j, slicePhaseFun e I φ s (δ j) (η, i) •
        (W (δ j) * Lp.twistedOp (ν j) (h j) T ξ * F j)) ∘L U := by
  intro H U T W F
  classical
  have hG (j : J) : U * Lp.twistedOp (ν j) (h j) T ξ =
      Lp.twistedOp (ν j) (h j) T ξ * U :=
    (twistedOp_sliceElectric_comp_sliceTranslation hr (linkExtension φ s) (hh j) ξ η).symm
  have hM (j : J) : U * F j = F j * U := sliceTranslation_comp_fibreMatrix hr η (M j)
  have hW (j : J) : U * W (δ j) = slicePhaseFun e I φ s (δ j) (η, i) •
      (W (δ j) * U) := sliceTranslation_comp_slicePhase hr hφ hrq (hδ j) η i
  unfold Lp.weylFibre
  rw [ContinuousLinearMap.comp_finsetSum, ContinuousLinearMap.finsetSum_comp]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  let G := Lp.twistedOp (ν j) (h j) T ξ
  let z := slicePhaseFun e I φ s (δ j) (η, i)
  change U * (W (δ j) * (G * F j)) = (z • (W (δ j) * G * F j)) * U
  calc
    _ = (U * W (δ j)) * G * F j :=
      (mul_assoc U (W (δ j)) (G * F j)).symm.trans
        (mul_assoc (U * W (δ j)) G (F j)).symm
    _ = (z • (W (δ j) * U)) * G * F j :=
      congrArg (fun A : H →L[ℂ] H ↦ A * G * F j) (hW j)
    _ = (z • ((W (δ j) * U) * G)) * F j :=
      congrArg (fun A : H →L[ℂ] H ↦ A * F j) (smul_mul_assoc z (W (δ j) * U) G)
    _ = z • (((W (δ j) * U) * G) * F j) := smul_mul_assoc z _ _
    _ = z • (W (δ j) * (U * G) * F j) :=
      congrArg (fun A : H →L[ℂ] H ↦ z • (A * F j)) (mul_assoc (W (δ j)) U G)
    _ = z • (W (δ j) * (G * U) * F j) :=
      congrArg (fun A : H →L[ℂ] H ↦ z • (W (δ j) * A * F j)) (hG j)
    _ = z • (((W (δ j) * G) * U) * F j) :=
      congrArg (fun A : H →L[ℂ] H ↦ z • (A * F j)) (mul_assoc (W (δ j)) G U).symm
    _ = z • ((W (δ j) * G) * (U * F j)) :=
      congrArg (fun A : H →L[ℂ] H ↦ z • A) (mul_assoc (W (δ j) * G) U (F j))
    _ = z • ((W (δ j) * G) * (F j * U)) :=
      congrArg (fun A : H →L[ℂ] H ↦ z • ((W (δ j) * G) * A)) (hM j)
    _ = z • ((W (δ j) * G * F j) * U) :=
      congrArg (fun A : H →L[ℂ] H ↦ z • A) (mul_assoc (W (δ j) * G) (F j) U).symm
    _ = _ := (smul_mul_assoc z (W (δ j) * G * F j) U).symm

end AbelianGauge
