/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.CurvatureTowerRegulated
public import GibbsMeasure.Model.LatticeGauge.LargeField.LandauDepthMinimum

/-!
# The Wilson variations on a finest-level fibre

A quantised constant curvature background is stationary before restriction.
On the finest links the physical data depend only on the link being tested.
Restriction and zero extension give the constraint and its right inverse for
independently chosen Hermitian directions on all links. Both variational
tests then apply to the same fibre on any support and at any volume.
-/

@[expose] public section

open Finset Filter Topology Matrix Complex

namespace LatticeGauge.LargeField

variable {ι A : Type*} [Fintype ι] [LinearOrder ι] [CStarAlgebra A]
  {L N K : ℕ} [NeZero L] [NeZero N]

local notation "X" => ι → ZMod (towerSize L N K)
local notation "I" => LatticeLink X ι
local notation "Y" => FineField ι A L N K

/-- At quantised flux, pin any set of finest new coordinates. Every real
link variation supported off the pinned set gives zero first variation,
and the complex pairing vanishes on the whole coordinate kernel. -/
theorem star_dotProduct_wilsonActionC_curvatureBackground_witness
    (F : (ι → ℤ) → Finset (List (ι × Bool))) (s : Finset I)
    (τ : A →L[ℂ] ℂ) (hτ : ∀ a, τ (star a) = star (τ a))
    (htr : ∀ a b, τ (a * b) = τ (b * a))
    {t₀ : selfAdjoint A} {θ : (ι → ℤ) →+ (ι → ℤ) →+ ℝ} (c : ι → ℝ) {a : ℝ}
    (hq : IsFluxQuantizedAlong (towerSize L N K) (a • θ) t₀)
    (b : I → selfAdjoint A) :
    let e := fun μ ↦ (Pi.single μ 1 : X)
    let W := curvatureBackground L N K t₀ θ c a
    let Q := fun y : Y ↦ fun i : ↥s ↦ towerNewCoord F W K y i.1
    let S := fun y ↦ plaquetteAction e (reCLM ∘L τ.restrictScalars ℝ) univ (twistField W y)
    let P := (1 : Matrix I I ℂ).submatrix (Subtype.val : ↥s → I) id
    let T := fun (d : I → ℂ) i ↦ d i • (b i : A)
    let Act := weightedWilsonActionC e τ (fun _ ↦ 1) W
    IsCriticalConfiguration id S Q Set.univ (Q 0) 0 ∧
    (∀ d, P *ᵥ d = 0 → star d = d → fderiv ℂ Act 0 (T d) = 0) ∧
    ∀ d, P *ᵥ d = 0 → star d ⬝ᵥ (fun i ↦ fderiv ℂ (Act ∘ T) 0 (Pi.single i 1)) = 0 := by
  intro e W Q S P T Act
  let τ' := reCLM ∘L τ.restrictScalars ℝ
  have hc : IsCriticalConfiguration id S Q Set.univ (Q 0) 0 := by
    refine ⟨Set.mem_univ _, rfl, fun γ hγ _ hd ↦ ?_⟩
    change DifferentiableAt ℝ γ 0 at hd
    have hs : HasFDerivAt S (fderiv ℝ S 0) 0 :=
      (analyticAt_plaquetteAction_twistField e τ' univ W 0).differentiableAt.hasFDerivAt
    have hz : fderiv ℝ S 0 = 0 :=
      fderiv_plaquetteAction_twistField_curvatureBackground_eq_zero τ'
        (fun x y ↦ congrArg Complex.re (htr x y)) c hq
    rw [hz] at hs
    exact hs.comp_hasDerivAt_of_eq 0 hd.hasDerivAt hγ.symm
  let V : (I → ℂ) →L[ℂ] (I → A) := ContinuousLinearMap.pi fun i ↦
    (ContinuousLinearMap.proj i).smulRight (b i : A)
  let G : (I → ℂ) →L[ℂ] (↥s → ℂ) :=
    ContinuousLinearMap.pi fun i ↦ ContinuousLinearMap.proj i.1
  let H : (↥s → ℂ) →L[ℂ] (I → ℂ) :=
    ContinuousLinearMap.pi fun i ↦ if hi : i ∈ s then ContinuousLinearMap.proj ⟨i, hi⟩ else 0
  have hG : fderiv ℂ G 0 = G := G.hasFDerivAt.fderiv
  have hH (z) : fderiv ℂ G 0 (H z) = z := by
    rw [hG]
    funext i
    change H z i.1 = z i
    simp [H, i.2]
  have hP (d : I → ℂ) : P *ᵥ d = G d := by
    have h := submatrix_mulVec_equiv (1 : Matrix I I ℂ) d
      (Subtype.val : ↥s → I) (Equiv.refl I)
    rw [one_mulVec] at h
    exact h
  have hstar (d) (hd : P *ᵥ d = 0) : P *ᵥ star d = 0 := by
    rw [hP] at hd ⊢
    change star (G d) = 0
    rw [hd, star_zero]
  let R := selfAdjoint.submodule ℝ (I → ℂ)
  have hR : IsClosed (R : Set (I → ℂ)) :=
    isClosed_eq (continuous_star : Continuous (star : (I → ℂ) → I → ℂ)) continuous_id
  have hdata (z : I → ℂ) (hr : z ∈ R) (hz : G z = 0) :
      ∃ y ∈ (Set.univ : Set Y), Q y = Q 0 ∧ V z = fun i ↦ (y i : A) := by
    have hv (i) : IsSelfAdjoint (V z i) := by
      change star (z i • (b i : A)) = z i • (b i : A)
      rw [star_smul, show star (b i : A) = (b i : A) from (b i).2,
        show star (z i) = z i from congrFun hr i]
    let y := fun i ↦ (⟨V z i, hv i⟩ : selfAdjoint A)
    refine ⟨y, Set.mem_univ _, ?_, rfl⟩
    funext i
    have hy : y i.1 = 0 := by
      apply Subtype.ext
      change z i.1 • (b i.1 : A) = 0
      rw [show z i.1 = 0 from congrFun hz i, zero_smul]
    simp only [Q, towerNewCoord, towerNewAverage_of_le F W _ le_rfl, levelFieldN_self,
      twistField, Pi.zero_apply, hy]
  refine ⟨hc, ?_, ?_⟩
  · intro d hd hr
    refine hc.fderiv_weightedWilsonActionC_zero_of_linearizingMap e W τ hτ V (G.analyticAt 0)
      (map_zero G) H hH R hR ?_ (Eventually.of_forall hdata) d hr ?_
    · exact Eventually.of_forall fun z _ ↦ by rw [hG, sub_self, map_zero]; exact R.zero_mem
    · rwa [hG, ← hP]
  · have hh := hc.star_dotProduct_wilsonActionC_eq_zero (K := I) e W τ hτ V (x := 0)
      V.differentiableAt (map_zero V) LinearMap.id P hstar
    have hline (d) (hd : P *ᵥ d = 0) (hr : star d = d) :
        ∀ᶠ t : ℝ in 𝓝 0, ∃ y ∈ (Set.univ : Set Y), Q y = Q 0 ∧
          V (0 + (t : ℂ) • d) = fun i ↦ (y i : A) := by
      refine Eventually.of_forall fun t ↦ hdata _ ?_ ?_
      · rw [zero_add, Complex.coe_smul]
        exact R.smul_mem t hr
      · rw [zero_add, map_smul, ← hP, hd, smul_zero]
    have h := hh hline 0 (0 : Matrix I I ℂ) 0 0 0 (by simp)
    simp only [mulVec_zero, Pi.zero_apply, sub_zero, zero_add, LinearMap.id_apply] at h
    exact h

/-- info:
'LatticeGauge.LargeField.star_dotProduct_wilsonActionC_curvatureBackground_witness'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.LargeField.star_dotProduct_wilsonActionC_curvatureBackground_witness

end LatticeGauge.LargeField
