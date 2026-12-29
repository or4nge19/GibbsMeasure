/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.Distribution.DiracTorusResponse

/-!
# Translation covariance of the torus quartic response

For the translation `τ_v f = f(· - v)` of `L²(ℝ³; F)` and the antiperiodic box Fourier transform
`ι_c` of the box `c + [0, R)³`:

* `EuclideanSpace.boxCoeff_comp_sub`: `c^{(c)}_n(f(· - v)) = 𝐞(-⟪v, ξ_n⟫) c^{(c - v)}_n(f)`;
* `MeasureTheory.Lp.boxFourier_comp_translate`: `ι_c τ_v = Φ_v ι_{c - v}`, with the diagonal
  phase `Φ_v = diag 𝐞(-⟪v, ξ_n⟫)` (`MeasureTheory.Lp.boxPhase`), a unitary commuting with the
  torus Dirac resolvent;
* `MeasureTheory.Lp.adjoint_translate`: `τ_v* = τ_{-v}`;
* `MeasureTheory.Lp.diracTorusVertex_compSubConst`: the torus vertex of `A(· - v)` in the box
  `c` is `Φ_v V^R_{c - v}[A] Φ_v*`, so `S^R V^R_c[A(· - v)] = Φ_v (S^R V^R_{c - v}[A]) Φ_v*`
  (`MeasureTheory.Lp.diracTorusResolvent_comp_diracTorusVertex_compSubConst`): the torus response
  of a translated probe in the translated box is unitarily equivalent to the original.
-/

@[expose] public section

open MeasureTheory Real Set
open scoped InnerProductSpace ComplexInnerProductSpace SchwartzMap

noncomputable section

namespace EuclideanSpace

variable {ι : Type*} [Fintype ι] {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]

omit [Fintype ι] in
theorem preimage_add_boxIco (c : ι → ℝ) (R : ℝ) (v : EuclideanSpace ℝ ι) :
    (· + v) ⁻¹' boxIco c R = boxIco (fun μ ↦ c μ - v μ) R := by
  ext y
  simp only [mem_preimage, boxIco, Set.mem_ofPred_eq, PiLp.add_apply]
  refine forall_congr' fun μ ↦ ?_
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

/-- **The box coefficients of a translate**: `c^{(c)}_n(f(· - v)) = 𝐞(-⟪v, ξ_n⟫) c^{(c-v)}_n(f)`. -/
theorem boxCoeff_comp_sub (R : ℝ) (θ c : ι → ℝ) (f : EuclideanSpace ℝ ι → F)
    (v : EuclideanSpace ℝ ι) (n : ι → ℤ) :
    boxCoeff R θ c (fun x ↦ f (x - v)) n =
      ((Real.fourierChar (-⟪v, shiftedFreq R θ n⟫_ℝ) : Circle) : ℂ) •
        boxCoeff R θ (fun μ ↦ c μ - v μ) f n := by
  have h := (measurePreserving_add_right volume v).setIntegral_preimage_emb
    (measurableEmbedding_addRight v)
    (fun x ↦ ((Real.fourierChar (-⟪x, shiftedFreq R θ n⟫_ℝ) : Circle) : ℂ) • f (x - v))
    (boxIco c R)
  rw [preimage_add_boxIco] at h
  have hint : ∀ y : EuclideanSpace ℝ ι,
      ((Real.fourierChar (-⟪y + v, shiftedFreq R θ n⟫_ℝ) : Circle) : ℂ) • f y =
        ((Real.fourierChar (-⟪v, shiftedFreq R θ n⟫_ℝ) : Circle) : ℂ) •
          (((Real.fourierChar (-⟪y, shiftedFreq R θ n⟫_ℝ) : Circle) : ℂ) • f y) := fun y ↦ by
    rw [inner_add_left, neg_add, AddChar.map_add_eq_mul, Circle.coe_mul, mul_comm, mul_smul]
  rw [boxCoeff, boxCoeff, ← h]
  simp only [add_sub_cancel_right, hint, integral_smul]
  exact smul_comm _ _ _

end EuclideanSpace

namespace MeasureTheory.Lp

open ContinuousLinearMap EuclideanSpace

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
  [FiniteDimensional ℂ F] {γ : Fin 3 → F →L[ℂ] F}

local notation "V3" => EuclideanSpace ℝ (Fin 3)

omit [FiniteDimensional ℂ F] in
theorem norm_circle_smul_one_le (z : Circle) : ‖(z : ℂ) • (1 : F →L[ℂ] F)‖ ≤ 1 :=
  (norm_smul_le _ _).trans (by rw [Circle.norm_coe, one_mul]; exact norm_id_le)

variable (F) in
/-- **The box phase** `Φ_v = diag 𝐞(-⟪v, ξ_n⟫)` on `ℓ²(ℤ³; F)`, `ξ_n = (n + θ)/R`. -/
def boxPhase (R : ℝ) (θ : Fin 3 → ℝ) (v : V3) :
    lp (fun _ : Fin 3 → ℤ ↦ F) 2 →L[ℂ] lp (fun _ : Fin 3 → ℤ ↦ F) 2 :=
  lp.diagonal (fun n ↦ ((Real.fourierChar (-⟪v, shiftedFreq R θ n⟫_ℝ) : Circle) : ℂ) •
    (1 : F →L[ℂ] F)) fun _ ↦ norm_circle_smul_one_le _

omit [FiniteDimensional ℂ F] in
/-- **`Φ_v` is unitary**: `Φ_v* Φ_v = 1`. -/
theorem adjoint_boxPhase_comp_boxPhase (R : ℝ) (θ : Fin 3 → ℝ) (v : V3) :
    adjoint (boxPhase F R θ v) ∘L boxPhase F R θ v = ContinuousLinearMap.id ℂ _ := by
  rw [boxPhase, lp.adjoint_diagonal, lp.diagonal_comp_diagonal]
  refine lp.diagonal_eq_one _ fun n ↦ ?_
  rw [map_smulₛₗ, adjoint_one, ← mul_def, smul_mul_smul_comm, one_mul,
    ← Circle.coe_inv_eq_conj, ← Circle.coe_mul, inv_mul_cancel, Circle.coe_one, one_smul]

omit [FiniteDimensional ℂ F] in
/-- `Φ_v` commutes with the torus Dirac resolvent. -/
theorem boxPhase_comp_diracTorusResolvent (hγ : IsCliffordFamily γ) {M : ℝ} (hM : 0 < M)
    (R : ℝ) (v : V3) :
    boxPhase F R halfShift v ∘L diracTorusResolvent hγ hM R =
      diracTorusResolvent hγ hM R ∘L boxPhase F R halfShift v := by
  rw [boxPhase, diracTorusResolvent, lp.diagonal_comp_diagonal, lp.diagonal_comp_diagonal]
  refine lp.diagonal_congr _ _ fun n ↦ ?_
  rw [← mul_def, ← mul_def, smul_mul_assoc, one_mul, mul_smul_comm, mul_one]

/-- **The box Fourier transform intertwines the translation with the phase**:
`ι_c τ_v = Φ_v ι_{c - v}`. -/
theorem boxFourier_comp_translate {R : ℝ} (hR : 0 < R) (θ c : Fin 3 → ℝ) (v : V3) :
    boxFourier hR θ c ∘L translate F v =
      boxPhase F R θ v ∘L boxFourier hR θ (fun μ ↦ c μ - v μ) := by
  ext1 f
  refine lp.ext (funext fun n ↦ ?_)
  change boxCoeff R θ c (translate F v f) n =
    ((Real.fourierChar (-⟪v, shiftedFreq R θ n⟫_ℝ) : Circle) : ℂ) •
      (1 : F →L[ℂ] F) (boxCoeff R θ (fun μ ↦ c μ - v μ) f n)
  rw [one_apply_eq_self, ← boxCoeff_comp_sub]
  unfold boxCoeff
  congr 1
  refine integral_congr_ae (ae_restrict_of_ae ?_)
  filter_upwards [coeFn_translate v f] with x hx
  rw [hx]

omit [FiniteDimensional ℂ F] in
/-- **`τ_v* = τ_{-v}`.** -/
theorem adjoint_translate (v : V3) : adjoint (translate F v) = translate F (-v) := by
  refine ((eq_adjoint_iff _ _).2 fun f g ↦ ?_).symm
  have h := LinearIsometry.inner_map_map (compMeasurePreservingₗᵢ ℂ (ContinuousMap.addRight (-v))
    (measurePreserving_add_right volume (-v))) (translate F (-v) f) g
  rw [← h]
  congr 1
  exact congrArg (fun T ↦ T f) (translate_comp_translate_neg v)

omit [CompleteSpace F] [FiniteDimensional ℂ F] in
/-- Conjugation bookkeeping: if `M' = τ M τ'`, `ι τ = Φ ι'` and `τ' κ = κ' Φ'`, then
`ι M' κ = Φ (ι' M κ') Φ'`. -/
theorem comp_comp_eq_of_comp_eq {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup G] [NormedSpace ℂ G] {ι ι' : E →L[ℂ] G} {κ κ' : G →L[ℂ] E}
    {τ τ' M M' : E →L[ℂ] E} {Φ Φ' : G →L[ℂ] G} (h1 : M' = τ ∘L M ∘L τ')
    (h2 : ι ∘L τ = Φ ∘L ι') (h3 : τ' ∘L κ = κ' ∘L Φ') :
    ι ∘L M' ∘L κ = Φ ∘L (ι' ∘L M ∘L κ') ∘L Φ' := by
  subst h1
  calc ι ∘L (τ ∘L M ∘L τ') ∘L κ = (ι ∘L τ) ∘L M ∘L (τ' ∘L κ) := rfl
    _ = (Φ ∘L ι') ∘L M ∘L (κ' ∘L Φ') := by rw [h2, h3]
    _ = Φ ∘L (ι' ∘L M ∘L κ') ∘L Φ' := rfl

/-- **The torus vertex of a translate**: `V^R_c[A(· - v)] = Φ_v V^R_{c - v}[A] Φ_v*`. -/
theorem diracTorusVertex_compSubConst {R : ℝ} (hR : 0 < R) (c : Fin 3 → ℝ)
    (A : 𝓢(V3, F →L[ℂ] F)) (v : V3) :
    diracTorusVertex hR c (SchwartzMap.compSubConstCLM ℂ v A).toBoundedContinuousFunction =
      boxPhase F R halfShift v ∘L
        diracTorusVertex hR (fun μ ↦ c μ - v μ) A.toBoundedContinuousFunction ∘L
          adjoint (boxPhase F R halfShift v) := by
  have h1 : mulL 2 volume (SchwartzMap.compSubConstCLM ℂ v A).toBoundedContinuousFunction =
      translate F v ∘L mulL 2 volume A.toBoundedContinuousFunction ∘L translate F (-v) := by
    have e := congrArg (fun X ↦ X ∘L translate F (-v)) (mulL_compSubConst_comp_translate A v)
    refine Eq.trans ?_ e
    change _ = mulL 2 volume (SchwartzMap.compSubConstCLM ℂ v A).toBoundedContinuousFunction ∘L
      (translate F v ∘L translate F (-v))
    rw [translate_comp_translate_neg, ContinuousLinearMap.comp_id]
  have h2 := boxFourier_comp_translate (F := F) hR halfShift c v
  have h3 : translate F (-v) ∘L adjoint (boxFourier hR halfShift c) =
      adjoint (boxFourier hR halfShift (fun μ ↦ c μ - v μ)) ∘L
        adjoint (boxPhase F R halfShift v) := by
    have h := congrArg (fun T ↦ adjoint T) h2
    simp only [adjoint_comp, adjoint_translate] at h
    exact h
  exact comp_comp_eq_of_comp_eq h1 h2 h3

/-- **The torus response operator of a translate**:
`S^R V^R_c[A(· - v)] = Φ_v (S^R V^R_{c - v}[A]) Φ_v*`. -/
theorem diracTorusResolvent_comp_diracTorusVertex_compSubConst (hγ : IsCliffordFamily γ) {M : ℝ}
    (hM : 0 < M) {R : ℝ} (hR : 0 < R) (c : Fin 3 → ℝ) (A : 𝓢(V3, F →L[ℂ] F)) (v : V3) :
    diracTorusResolvent hγ hM R ∘L
        diracTorusVertex hR c (SchwartzMap.compSubConstCLM ℂ v A).toBoundedContinuousFunction =
      boxPhase F R halfShift v ∘L (diracTorusResolvent hγ hM R ∘L
        diracTorusVertex hR (fun μ ↦ c μ - v μ) A.toBoundedContinuousFunction) ∘L
          adjoint (boxPhase F R halfShift v) := by
  rw [diracTorusVertex_compSubConst]
  calc diracTorusResolvent hγ hM R ∘L (boxPhase F R halfShift v ∘L
        diracTorusVertex hR (fun μ ↦ c μ - v μ) A.toBoundedContinuousFunction ∘L
          adjoint (boxPhase F R halfShift v))
      = (diracTorusResolvent hγ hM R ∘L boxPhase F R halfShift v) ∘L
          diracTorusVertex hR (fun μ ↦ c μ - v μ) A.toBoundedContinuousFunction ∘L
            adjoint (boxPhase F R halfShift v) := rfl
    _ = _ := by rw [← boxPhase_comp_diracTorusResolvent hγ hM R v]; rfl

end MeasureTheory.Lp
