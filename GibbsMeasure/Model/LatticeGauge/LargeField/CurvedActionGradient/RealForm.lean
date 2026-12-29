/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.CurvedActionExpansion
public import GibbsMeasure.Mathlib.LinearAlgebra.Complex.SelfAdjointBasis
public import GibbsMeasure.Model.LatticeGauge.MultiscaleGaugeComplementReal

/-!
# The real form of the curved action and `Δ_π` on the Landau gauge

T. Bałaban, CMP 102 (1985), 277, (41), (74), (84): on Hermitian fields the holomorphic Wilson
action is the Wilson action of the twisted field `exp (i Y) W` (on `SU(n)` as well), and its
Hessian at `0` is the bilinear `Δ_π` form on the complexified Landau gauge.

* `fderiv_wilsonActionC_apply_coe_eq_deriv_plaquetteAction_twistField`,
  `twistField_mem_specialUnitaryGroup_and_fderiv_wilsonActionC_traceCLM_eq`: the real-form readout;
* `exists_clm_symm_eq_gaugeComplementHessian_dotProduct_of_landau`: `Δ_π` as a symmetric bilinear
  form `P`, equal to `𝒜″(0)` on the complexified Landau gauge, where (74) at `P` is the action;
* `apply_eq_dotProduct_gaugeComplementHessian_of_map_starRingEnd`: at a real averaging,
  `P Z Z′ = v(Z) ⬝ Δ_π v(Z′)`.
-/

@[expose] public section

namespace LatticeGauge

section RealForm

open ComplexConjugate

/-- At a unitary background, on the real line of a Hermitian field `Y`, the holomorphic Wilson
action is the Wilson action of `exp (i t Y) W` at the real part of `τ`. -/
theorem wilsonActionC_smul_coe_eq_plaquetteAction_twistField {X ι A : Type*} [CStarAlgebra A]
    [AddCommGroup X] [Fintype X] [Fintype ι] [LinearOrder ι] (e : ι → X) (τ : A →L[ℂ] ℂ)
    (hτstar : ∀ a, τ (star a) = conj (τ a)) (W : LatticeLink X ι → unitary A)
    (Y : LatticeLink X ι → selfAdjoint A) (t : ℝ) :
    wilsonActionC e τ W (t • fun l ↦ (Y l : A)) =
      (plaquetteAction e (Complex.reCLM ∘L τ.restrictScalars ℝ) Finset.univ
        (twistField W (t • Y)) : ℂ) := by
  have h1 : (τ 1).im = 0 := by
    have h := congrArg Complex.im (hτstar 1)
    rw [star_one, Complex.conj_im] at h
    linarith
  have hU : expField (t • fun l ↦ (Y l : A)) *
      ((MonoidHom.smulOneHom : unitary A →* A).toHomUnits ∘ W) =
      Unitary.toUnits ∘ twistField W (t • Y) := by
    funext l
    ext
    simp [twistField, selfAdjoint.expUnitary_coe, Submonoid.smul_def]
  rw [wilsonActionC_eq, plaquetteAction, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  have hu : ((plaquetteHolonomy e (expField (t • fun l ↦ (Y l : A)) *
      ((MonoidHom.smulOneHom : unitary A →* A).toHomUnits ∘ W)) p : Aˣ) : A) =
      ((plaquetteHolonomy e (twistField W (t • Y)) p : unitary A) : A) := by
    rw [hU, plaquetteHolonomy_eq_pathHolonomy, plaquetteHolonomy_eq_pathHolonomy,
      ← map_pathHolonomy, Unitary.val_toUnits_apply]
  set u := plaquetteHolonomy e (twistField W (t • Y)) p
  have hui : (((plaquetteHolonomy e (expField (t • fun l ↦ (Y l : A)) *
      ((MonoidHom.smulOneHom : unitary A →* A).toHomUnits ∘ W)) p)⁻¹ : Aˣ) : A) =
      star (u : A) := by
    refine Units.inv_eq_of_mul_eq_one_right ?_
    rw [hu]
    exact Unitary.mul_star_self_of_mem u.2
  rw [hu, hui, hτstar]
  apply Complex.ext
  · simp [ContinuousLinearMap.coe_restrictScalars', map_sub]
  · simp [h1]

/-- At a unitary background, `𝒜″(0) Y Y` at a Hermitian field `Y` is the background Hessian at
the real part of `τ`. -/
theorem fderiv_fderiv_wilsonActionC_zero_apply_coe_eq_backgroundHessian {X ι A : Type*}
    [CStarAlgebra A] [AddCommGroup X] [Fintype X] [Fintype ι] [LinearOrder ι] (e : ι → X)
    (τ : A →L[ℂ] ℂ) (hτstar : ∀ a, τ (star a) = conj (τ a)) (W : LatticeLink X ι → unitary A)
    (Y : LatticeLink X ι → selfAdjoint A) :
    fderiv ℂ (fderiv ℂ (wilsonActionC e τ W)) 0 (fun l ↦ (Y l : A)) (fun l ↦ (Y l : A)) =
      (backgroundHessian e W (Complex.reCLM ∘L τ.restrictScalars ℝ) Finset.univ Y : ℂ) := by
  obtain ⟨g, hg⟩ : ∃ g : ℝ → ℝ, g = fun s ↦ plaquetteAction e
      (Complex.reCLM ∘L τ.restrictScalars ℝ) Finset.univ (twistField W (s • Y)) := ⟨_, rfl⟩
  have hG : ∀ t : ℝ, AnalyticAt ℝ g t := by
    intro t
    have hl : AnalyticAt ℝ (fun s : ℝ ↦ s • Y) t := analyticAt_id.smul analyticAt_const
    rw [hg]
    exact AnalyticAt.comp (g := fun Y' ↦ plaquetteAction e
      (Complex.reCLM ∘L τ.restrictScalars ℝ) Finset.univ (twistField W Y'))
      (f := fun s : ℝ ↦ s • Y) (analyticAt_plaquetteAction_twistField e
        (Complex.reCLM ∘L τ.restrictScalars ℝ) Finset.univ W (t • Y)) hl
  have hd1 : ∀ s, HasDerivAt g (deriv g s) s := fun s ↦ (hG s).differentiableAt.hasDerivAt
  have hd2 : HasDerivAt (deriv g) (deriv (deriv g) 0) 0 :=
    (hG 0).deriv.differentiableAt.hasDerivAt
  have hc : ∀ s : ℝ, HasDerivAt (fun s : ℝ ↦ wilsonActionC e τ W (s • fun l ↦ (Y l : A)))
      ((deriv g s : ℝ) : ℂ) s := by
    intro s
    refine (hd1 s).ofReal_comp.congr_of_eventuallyEq (Filter.Eventually.of_forall fun r ↦ ?_)
    rw [hg]
    exact wilsonActionC_smul_coe_eq_plaquetteAction_twistField e τ hτstar W Y r
  have key := fderiv_fderiv_apply_eq_of_hasDerivAt_real_line (analyticAt_wilsonActionC e τ W 0)
    (φ' := fun t ↦ ((deriv g t : ℝ) : ℂ)) (Filter.Eventually.of_forall fun s ↦ by simpa using hc s)
    hd2.ofReal_comp
  rw [key, hg]
  rfl

/-- The real-form readout of (84): at Hermitian `Y`, `Y′`, `𝒜′(Y) Y′` is the derivative at
`s = 0` of the Wilson action of `exp (i (Y + s Y′)) W`. -/
theorem fderiv_wilsonActionC_apply_coe_eq_deriv_plaquetteAction_twistField {X ι A : Type*}
    [CStarAlgebra A] [AddCommGroup X] [Fintype X] [Fintype ι] [LinearOrder ι] (e : ι → X)
    (τ : A →L[ℂ] ℂ) (hτstar : ∀ a, τ (star a) = conj (τ a)) (W : LatticeLink X ι → unitary A)
    (Y Y' : LatticeLink X ι → selfAdjoint A) :
    fderiv ℂ (wilsonActionC e τ W) (fun l ↦ (Y l : A)) (fun l ↦ (Y' l : A)) =
      ((deriv (fun s : ℝ ↦ plaquetteAction e (Complex.reCLM ∘L τ.restrictScalars ℝ)
        Finset.univ (twistField W (Y + s • Y'))) 0 : ℝ) : ℂ) := by
  obtain ⟨g, hg⟩ : ∃ g : ℝ → ℝ, g = fun s : ℝ ↦ plaquetteAction e
      (Complex.reCLM ∘L τ.restrictScalars ℝ) Finset.univ (twistField W (Y + s • Y')) :=
    ⟨_, rfl⟩
  have hG : AnalyticAt ℝ g 0 := by
    have hl : AnalyticAt ℝ (fun s : ℝ ↦ Y + s • Y') 0 :=
      analyticAt_const.add (analyticAt_id.smul analyticAt_const)
    rw [hg]
    exact AnalyticAt.comp (g := fun Y'' ↦ plaquetteAction e
      (Complex.reCLM ∘L τ.restrictScalars ℝ) Finset.univ (twistField W Y''))
      (f := fun s : ℝ ↦ Y + s • Y') (analyticAt_plaquetteAction_twistField e
        (Complex.reCLM ∘L τ.restrictScalars ℝ) Finset.univ W (Y + (0 : ℝ) • Y')) hl
  have hc : ∀ s : ℝ, wilsonActionC e τ W ((fun l ↦ (Y l : A)) + s • fun l ↦ (Y' l : A)) =
      ((g s : ℝ) : ℂ) := by
    intro s
    have h1 := wilsonActionC_smul_coe_eq_plaquetteAction_twistField e τ hτstar W (Y + s • Y') 1
    simp only [one_smul] at h1
    rw [hg]
    refine Eq.trans (congrArg (wilsonActionC e τ W) (funext fun l ↦ ?_)) h1
    simp
  rw [← hg]
  exact fderiv_apply_eq_of_hasDerivAt_real_line
    (analyticAt_wilsonActionC e τ W _).differentiableAt
    ((hG.differentiableAt.hasDerivAt.ofReal_comp).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun s ↦ hc s))

end RealForm

section SpecialUnitaryForm

open scoped _root_.Matrix.Norms.L2Operator

/-- The real-form readout on `SU(n)` (`τ = tr`, traceless Hermitian fields, an `SU(n)`
background): every `exp (i (Y + s Y′)) W` is `SU(n)`-valued, `𝒜(Y)` is the Wilson action of the
configuration at `s = 0`, and `𝒜′(Y) Y′` is the derivative of that action at `s = 0`. -/
theorem twistField_mem_specialUnitaryGroup_and_fderiv_wilsonActionC_traceCLM_eq
    {X ι n : Type*} [AddCommGroup X] [Fintype X] [Fintype ι] [LinearOrder ι] [Fintype n]
    [DecidableEq n] (e : ι → X) (W : LatticeLink X ι → unitary (Matrix n n ℂ))
    (hW : ∀ l, (W l : Matrix n n ℂ) ∈ Matrix.specialUnitaryGroup n ℂ)
    (Y Y' : LatticeLink X ι → selfAdjoint (Matrix n n ℂ))
    (hY : ∀ l, (Y l : Matrix n n ℂ).trace = 0) (hY' : ∀ l, (Y' l : Matrix n n ℂ).trace = 0) :
    (∀ (s : ℝ) (l : LatticeLink X ι),
      (twistField W (Y + s • Y') l : Matrix n n ℂ) ∈ Matrix.specialUnitaryGroup n ℂ) ∧
    wilsonActionC e (traceCLM n) W (fun l ↦ (Y l : Matrix n n ℂ)) =
      (plaquetteAction e (Complex.reCLM ∘L (traceCLM n).restrictScalars ℝ) Finset.univ
        (twistField W Y) : ℂ) ∧
    fderiv ℂ (wilsonActionC e (traceCLM n) W) (fun l ↦ (Y l : Matrix n n ℂ))
        (fun l ↦ (Y' l : Matrix n n ℂ)) =
      ((deriv (fun s : ℝ ↦ plaquetteAction e (Complex.reCLM ∘L (traceCLM n).restrictScalars ℝ)
        Finset.univ (twistField W (Y + s • Y'))) 0 : ℝ) : ℂ) := by
  have hstar := map_star_of_forall_mul_star_nonneg (traceCLM n) traceCLM_mul_star_nonneg
  refine ⟨fun s l ↦ ?_, ?_, fderiv_wilsonActionC_apply_coe_eq_deriv_plaquetteAction_twistField e
    (traceCLM n) hstar W Y Y'⟩
  · have htr : ((Y + s • Y') l : Matrix n n ℂ).trace = 0 := by
      simp [Matrix.trace_add, Matrix.trace_smul, hY l, hY' l]
    have hexp := Matrix.exp_I_smul_mem_specialUnitaryGroup
      (X := ((Y + s • Y') l : Matrix n n ℂ)) ((Y + s • Y') l).2 htr
    change (selfAdjoint.expUnitary ((Y + s • Y') l) : Matrix n n ℂ) * (W l : Matrix n n ℂ) ∈
      Matrix.specialUnitaryGroup n ℂ
    rw [selfAdjoint.expUnitary_coe]
    exact mul_mem hexp (hW l)
  · have h := wilsonActionC_smul_coe_eq_plaquetteAction_twistField e (traceCLM n) hstar W Y 1
    simp only [one_smul] at h
    exact h

end SpecialUnitaryForm

/-- A quadratic identity `x ⬝ G x = Δ u u` that holds at `(x, u)`, `(y, w)` and `(x + y, u + w)`
holds at `(x + i y, u + i w)` (dot product without conjugation). -/
theorem add_I_smul_dotProduct_mulVec_eq_of_add {m E : Type*} [Fintype m] [NormedAddCommGroup E]
    [NormedSpace ℂ E] (G : Matrix m m ℂ) (Δ : E →L[ℂ] E →L[ℂ] ℂ) {x y : m → ℂ} {u w : E}
    (hx : x ⬝ᵥ G.mulVec x = Δ u u) (hy : y ⬝ᵥ G.mulVec y = Δ w w)
    (hxy : (x + y) ⬝ᵥ G.mulVec (x + y) = Δ (u + w) (u + w)) :
    (x + Complex.I • y) ⬝ᵥ G.mulVec (x + Complex.I • y) =
      Δ (u + Complex.I • w) (u + Complex.I • w) := by
  simp only [Matrix.mulVec_add, Matrix.mulVec_smul, add_dotProduct, dotProduct_add,
    smul_dotProduct, dotProduct_smul, smul_eq_mul, map_add, map_smul, _root_.add_apply,
    _root_.smul_apply] at hxy ⊢
  linear_combination (1 - Complex.I) * hx + (Complex.I * Complex.I - Complex.I) * hy +
    Complex.I * hxy

section LandauGauge

open ComplexConjugate Finset Multiscale
open scoped _root_.Matrix ComplexOrder

attribute [local instance] Multiscale.instDecidableEqLevelBondRows

/-- `𝒜″(0) = Δ_π` on the complexified Landau gauge (CMP 102, (74), (76); `Δ_π` of CMP 99,
(3.119), on all links of the torus): if the coordinates `x`, `y` of `ℜ Z`, `ℑ Z` satisfy
`R D⋆ x = R D⋆ y = 0`, then `𝒜″(0) Z Z = (x + i y) ⬝ Δ_π (x + i y)`. -/
theorem fderiv_fderiv_wilsonActionC_zero_apply_eq_gaugeComplementHessian_of_landau
    {ι A κ : Type*} [Fintype ι] [LinearOrder ι] [CStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] [Fintype κ] [DecidableEq κ] {n : ℕ} [NeZero n] (L k : ℕ)
    (Ω : ℕ → Finset (ι → ZMod n)) (b : Module.Basis κ ℝ (selfAdjoint A)) (τ : A →ₚ[ℂ] ℂ)
    (htr : ∀ x y, τ (x * y) = τ (y * x))
    (hb : ∀ c c', Complex.reCLM.comp (ContinuousLinearMap.restrictScalars ℝ
      (PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ)) ((b c : A) * b c') =
        if c = c' then 1 else 0)
    (W : LatticeLink (ι → ZMod n) ι → unitary A)
    (Q' : Matrix ((ι → ZMod n) × κ) ((ι → ZMod n) × κ) ℂ) (a : ℝ)
    (Z : LatticeLink (ι → ZMod n) ι → A)
    (hre : multiscaleLandauProjection univ L k Ω (fun l ↦ selfAdjoint.adjointColour b
        (Complex.reCLM.comp (ContinuousLinearMap.restrictScalars ℝ
          (PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ)))
        (fun x y ↦ congrArg Complex.re (htr x y)) hb (W l)) Q' a *ᵥ
      (((torusDiffMatrix (fun l ↦ selfAdjoint.adjointColour b
        (Complex.reCLM.comp (ContinuousLinearMap.restrictScalars ℝ
          (PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ)))
        (fun x y ↦ congrArg Complex.re (htr x y)) hb (W l))).submatrix id Subtype.val)ᴴ *ᵥ
        fun r : ((ι → ZMod n) × ι) × κ ↦
          ((b.repr (realPart (Z ⟨r.1.1, r.1.2⟩)) r.2 : ℝ) : ℂ)) = 0)
    (him : multiscaleLandauProjection univ L k Ω (fun l ↦ selfAdjoint.adjointColour b
        (Complex.reCLM.comp (ContinuousLinearMap.restrictScalars ℝ
          (PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ)))
        (fun x y ↦ congrArg Complex.re (htr x y)) hb (W l)) Q' a *ᵥ
      (((torusDiffMatrix (fun l ↦ selfAdjoint.adjointColour b
        (Complex.reCLM.comp (ContinuousLinearMap.restrictScalars ℝ
          (PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ)))
        (fun x y ↦ congrArg Complex.re (htr x y)) hb (W l))).submatrix id Subtype.val)ᴴ *ᵥ
        fun r : ((ι → ZMod n) × ι) × κ ↦
          ((b.repr (imaginaryPart (Z ⟨r.1.1, r.1.2⟩)) r.2 : ℝ) : ℂ)) = 0) :
    fderiv ℂ (fderiv ℂ (wilsonActionC (Pi.single · 1)
        (PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ) W)) 0 Z Z =
      ((fun r : ((ι → ZMod n) × ι) × κ ↦
          ((b.repr (realPart (Z ⟨r.1.1, r.1.2⟩)) r.2 : ℝ) : ℂ)) +
        Complex.I • fun r : ((ι → ZMod n) × ι) × κ ↦
          ((b.repr (imaginaryPart (Z ⟨r.1.1, r.1.2⟩)) r.2 : ℝ) : ℂ)) ⬝ᵥ
        (gaugeComplementHessian L k Ω b τ htr hb W Q' a *ᵥ
          ((fun r : ((ι → ZMod n) × ι) × κ ↦
              ((b.repr (realPart (Z ⟨r.1.1, r.1.2⟩)) r.2 : ℝ) : ℂ)) +
            Complex.I • fun r : ((ι → ZMod n) × ι) × κ ↦
              ((b.repr (imaginaryPart (Z ⟨r.1.1, r.1.2⟩)) r.2 : ℝ) : ℂ))) := by
  have hτstar : ∀ z, (PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ) (star z) =
      conj ((PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ) z) :=
    map_star_of_forall_mul_star_nonneg _ fun z ↦ map_nonneg τ (mul_star_self_nonneg z)
  have hs : ∀ f : ((ι → ZMod n) × ι) × κ → ℝ,
      star (fun r ↦ (f r : ℂ)) = fun r ↦ (f r : ℂ) := fun f ↦ funext fun r ↦ by simp
  have hc3 : (fun r : ((ι → ZMod n) × ι) × κ ↦
      ((b.repr (realPart (Z ⟨r.1.1, r.1.2⟩) + imaginaryPart (Z ⟨r.1.1, r.1.2⟩)) r.2 : ℝ) : ℂ)) =
      (fun r : ((ι → ZMod n) × ι) × κ ↦ ((b.repr (realPart (Z ⟨r.1.1, r.1.2⟩)) r.2 : ℝ) : ℂ)) +
        fun r : ((ι → ZMod n) × ι) × κ ↦
          ((b.repr (imaginaryPart (Z ⟨r.1.1, r.1.2⟩)) r.2 : ℝ) : ℂ) := by
    funext r
    simp
  have hf3 : (fun l ↦ ((realPart (Z l) + imaginaryPart (Z l) : selfAdjoint A) : A)) =
      (fun l ↦ ((realPart (Z l) : selfAdjoint A) : A)) +
        fun l ↦ ((imaginaryPart (Z l) : selfAdjoint A) : A) := by
    funext l
    simp
  have hZ : ((fun l ↦ ((realPart (Z l) : selfAdjoint A) : A)) +
      Complex.I • fun l ↦ ((imaginaryPart (Z l) : selfAdjoint A) : A)) = Z := by
    funext l
    simp [realPart_add_I_smul_imaginaryPart]
  have e1 := (star_dotProduct_gaugeComplementHessian_mulVec_eq_backgroundHessian_of_landau L k Ω
    b τ htr hb W Q' a (fun l ↦ realPart (Z l)) hre).trans
    (fderiv_fderiv_wilsonActionC_zero_apply_coe_eq_backgroundHessian (Pi.single · 1) _ hτstar W
      (fun l ↦ realPart (Z l))).symm
  have e2 := (star_dotProduct_gaugeComplementHessian_mulVec_eq_backgroundHessian_of_landau L k Ω
    b τ htr hb W Q' a (fun l ↦ imaginaryPart (Z l)) him).trans
    (fderiv_fderiv_wilsonActionC_zero_apply_coe_eq_backgroundHessian (Pi.single · 1) _ hτstar W
      (fun l ↦ imaginaryPart (Z l))).symm
  have e3 := (star_dotProduct_gaugeComplementHessian_mulVec_eq_backgroundHessian_of_landau L k Ω
    b τ htr hb W Q' a (fun l ↦ realPart (Z l) + imaginaryPart (Z l)) (by
      beta_reduce
      rw [hc3, Matrix.mulVec_add, Matrix.mulVec_add, hre, him, add_zero])).trans
    (fderiv_fderiv_wilsonActionC_zero_apply_coe_eq_backgroundHessian (Pi.single · 1) _ hτstar W
      (fun l ↦ realPart (Z l) + imaginaryPart (Z l))).symm
  beta_reduce at e1 e2 e3
  rw [hs] at e1 e2 e3
  rw [hc3, hf3] at e3
  have key := add_I_smul_dotProduct_mulVec_eq_of_add _ _ e1 e2 e3
  rw [hZ] at key
  exact key.symm

/-- `Δ_π` as a symmetric continuous bilinear form `P` on the complex fields, with
`P Z Z′ = ½ (v(Z) ⬝ Δ_π v(Z′) + v(Z′) ⬝ Δ_π v(Z))` in the complex coordinates `v` of
`b.ofSelfAdjoint`; on the complexified Landau gauge `P Z Z = 𝒜″(0) Z Z` and the functional (74)
at `P` is the action (CMP 102, (74), (76)). -/
theorem exists_clm_symm_eq_gaugeComplementHessian_dotProduct_of_landau
    {ι A κ : Type*} [Fintype ι] [LinearOrder ι] [CStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] [Fintype κ] [DecidableEq κ] {n : ℕ} [NeZero n] (L k : ℕ)
    (Ω : ℕ → Finset (ι → ZMod n)) (b : Module.Basis κ ℝ (selfAdjoint A)) (τ : A →ₚ[ℂ] ℂ)
    (htr : ∀ x y, τ (x * y) = τ (y * x))
    (hb : ∀ c c', Complex.reCLM.comp (ContinuousLinearMap.restrictScalars ℝ
      (PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ)) ((b c : A) * b c') =
        if c = c' then 1 else 0)
    (W : LatticeLink (ι → ZMod n) ι → unitary A)
    (Q' : Matrix ((ι → ZMod n) × κ) ((ι → ZMod n) × κ) ℂ) (a : ℝ) :
    ∃ P : (LatticeLink (ι → ZMod n) ι → A) →L[ℂ] (LatticeLink (ι → ZMod n) ι → A) →L[ℂ] ℂ,
      (∀ Z Z', P Z Z' = P Z' Z) ∧
      (∀ Z Z', P Z Z' = (1 / 2 : ℂ) *
        ((fun r : ((ι → ZMod n) × ι) × κ ↦ b.ofSelfAdjoint.repr (Z ⟨r.1.1, r.1.2⟩) r.2) ⬝ᵥ
            (gaugeComplementHessian L k Ω b τ htr hb W Q' a *ᵥ
              fun r : ((ι → ZMod n) × ι) × κ ↦ b.ofSelfAdjoint.repr (Z' ⟨r.1.1, r.1.2⟩) r.2) +
          (fun r : ((ι → ZMod n) × ι) × κ ↦ b.ofSelfAdjoint.repr (Z' ⟨r.1.1, r.1.2⟩) r.2) ⬝ᵥ
            (gaugeComplementHessian L k Ω b τ htr hb W Q' a *ᵥ
              fun r : ((ι → ZMod n) × ι) × κ ↦ b.ofSelfAdjoint.repr (Z ⟨r.1.1, r.1.2⟩) r.2))) ∧
      ∀ Z : LatticeLink (ι → ZMod n) ι → A,
        multiscaleLandauProjection univ L k Ω (fun l ↦ selfAdjoint.adjointColour b
            (Complex.reCLM.comp (ContinuousLinearMap.restrictScalars ℝ
              (PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ)))
            (fun x y ↦ congrArg Complex.re (htr x y)) hb (W l)) Q' a *ᵥ
          (((torusDiffMatrix (fun l ↦ selfAdjoint.adjointColour b
            (Complex.reCLM.comp (ContinuousLinearMap.restrictScalars ℝ
              (PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ)))
            (fun x y ↦ congrArg Complex.re (htr x y)) hb (W l))).submatrix id Subtype.val)ᴴ *ᵥ
            fun r : ((ι → ZMod n) × ι) × κ ↦
              ((b.repr (realPart (Z ⟨r.1.1, r.1.2⟩)) r.2 : ℝ) : ℂ)) = 0 →
        multiscaleLandauProjection univ L k Ω (fun l ↦ selfAdjoint.adjointColour b
            (Complex.reCLM.comp (ContinuousLinearMap.restrictScalars ℝ
              (PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ)))
            (fun x y ↦ congrArg Complex.re (htr x y)) hb (W l)) Q' a *ᵥ
          (((torusDiffMatrix (fun l ↦ selfAdjoint.adjointColour b
            (Complex.reCLM.comp (ContinuousLinearMap.restrictScalars ℝ
              (PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ)))
            (fun x y ↦ congrArg Complex.re (htr x y)) hb (W l))).submatrix id Subtype.val)ᴴ *ᵥ
            fun r : ((ι → ZMod n) × ι) × κ ↦
              ((b.repr (imaginaryPart (Z ⟨r.1.1, r.1.2⟩)) r.2 : ℝ) : ℂ)) = 0 →
        P Z Z = fderiv ℂ (fderiv ℂ (wilsonActionC (Pi.single · 1)
          (PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ) W)) 0 Z Z ∧
        wilsonActionC (Pi.single · 1) (PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ) W 0 +
            fderiv ℂ (wilsonActionC (Pi.single · 1)
              (PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ) W) 0 Z +
            (1 / 2 : ℂ) * P Z Z +
            (wilsonActionC (Pi.single · 1)
                (PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ) W Z -
              wilsonActionC (Pi.single · 1)
                (PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ) W 0 -
              fderiv ℂ (wilsonActionC (Pi.single · 1)
                (PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ) W) 0 Z -
              (1 / 2 : ℂ) * fderiv ℂ (fderiv ℂ (wilsonActionC (Pi.single · 1)
                (PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ) W)) 0 Z Z) =
          wilsonActionC (Pi.single · 1)
            (PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ) W Z := by
  have : FiniteDimensional ℂ A := Module.Finite.of_basis b.ofSelfAdjoint
  obtain ⟨v, hv⟩ : ∃ v : (LatticeLink (ι → ZMod n) ι → A) →ₗ[ℂ] (((ι → ZMod n) × ι) × κ → ℂ),
      ∀ Z, v Z = fun r ↦ b.ofSelfAdjoint.repr (Z ⟨r.1.1, r.1.2⟩) r.2 :=
    ⟨LinearMap.pi fun r ↦ (b.ofSelfAdjoint.coord r.2).comp
      (LinearMap.proj (R := ℂ) (φ := fun _ : LatticeLink (ι → ZMod n) ι ↦ A) ⟨r.1.1, r.1.2⟩),
      fun _ ↦ rfl⟩
  obtain ⟨B, hB⟩ : ∃ B : (((ι → ZMod n) × ι) × κ → ℂ) →ₗ[ℂ]
      (((ι → ZMod n) × ι) × κ → ℂ) →ₗ[ℂ] ℂ,
        ∀ x y, B x y = x ⬝ᵥ (gaugeComplementHessian L k Ω b τ htr hb W Q' a *ᵥ y) :=
    ⟨Matrix.toLinearMap₂' ℂ (gaugeComplementHessian L k Ω b τ htr hb W Q' a),
      fun x y ↦ Matrix.toLinearMap₂'_apply' _ x y⟩
  obtain ⟨P, hP⟩ : ∃ P : (LatticeLink (ι → ZMod n) ι → A) →L[ℂ]
      (LatticeLink (ι → ZMod n) ι → A) →L[ℂ] ℂ, ∀ Z Z', P Z Z' =
        (1 / 2 : ℂ) * (B (v Z) (v Z') + B (v Z') (v Z)) :=
    ⟨LinearMap.toContinuousLinearMap
      (↑(LinearMap.toContinuousLinearMap :
        ((LatticeLink (ι → ZMod n) ι → A) →ₗ[ℂ] ℂ) ≃ₗ[ℂ] _) ∘ₗ
          ((1 / 2 : ℂ) • (B.compl₁₂ v v + (B.compl₁₂ v v).flip))), fun _ _ ↦ rfl⟩
  have hform : ∀ Z Z', P Z Z' = (1 / 2 : ℂ) *
      ((fun r : ((ι → ZMod n) × ι) × κ ↦ b.ofSelfAdjoint.repr (Z ⟨r.1.1, r.1.2⟩) r.2) ⬝ᵥ
          (gaugeComplementHessian L k Ω b τ htr hb W Q' a *ᵥ
            fun r : ((ι → ZMod n) × ι) × κ ↦ b.ofSelfAdjoint.repr (Z' ⟨r.1.1, r.1.2⟩) r.2) +
        (fun r : ((ι → ZMod n) × ι) × κ ↦ b.ofSelfAdjoint.repr (Z' ⟨r.1.1, r.1.2⟩) r.2) ⬝ᵥ
          (gaugeComplementHessian L k Ω b τ htr hb W Q' a *ᵥ
            fun r : ((ι → ZMod n) × ι) × κ ↦ b.ofSelfAdjoint.repr (Z ⟨r.1.1, r.1.2⟩) r.2)) := by
    intro Z Z'
    rw [hP, hB, hB, hv, hv]
  refine ⟨P, fun Z Z' ↦ by rw [hP, hP]; ring, hform, fun Z hre him ↦ ?_⟩
  have hZv : (fun r : ((ι → ZMod n) × ι) × κ ↦ b.ofSelfAdjoint.repr (Z ⟨r.1.1, r.1.2⟩) r.2) =
      (fun r : ((ι → ZMod n) × ι) × κ ↦
          ((b.repr (realPart (Z ⟨r.1.1, r.1.2⟩)) r.2 : ℝ) : ℂ)) +
        Complex.I • fun r : ((ι → ZMod n) × ι) × κ ↦
          ((b.repr (imaginaryPart (Z ⟨r.1.1, r.1.2⟩)) r.2 : ℝ) : ℂ) :=
    funext fun r ↦ by
      simp only [Module.Basis.ofSelfAdjoint_repr_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have key := fderiv_fderiv_wilsonActionC_zero_apply_eq_gaugeComplementHessian_of_landau L k Ω
    b τ htr hb W Q' a Z hre him
  have hPZ : P Z Z = fderiv ℂ (fderiv ℂ (wilsonActionC (Pi.single · 1)
      (PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ) W)) 0 Z Z := by
    rw [hform, hZv, key]
    ring
  refine ⟨hPZ, ?_⟩
  rw [hPZ]
  ring

/-- At a real averaging `Q′` the symmetrised form of `Δ_π` is the bilinear form itself:
`P Z Z′ = v(Z) ⬝ Δ_π v(Z′)` (`Δ_π` is real and Hermitian, hence symmetric). -/
theorem apply_eq_dotProduct_gaugeComplementHessian_of_map_starRingEnd
    {ι A κ : Type*} [Fintype ι] [LinearOrder ι] [CStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] [Fintype κ] [DecidableEq κ] {n : ℕ} [NeZero n] (L k : ℕ)
    (Ω : ℕ → Finset (ι → ZMod n)) (b : Module.Basis κ ℝ (selfAdjoint A)) (τ : A →ₚ[ℂ] ℂ)
    (htr : ∀ x y, τ (x * y) = τ (y * x))
    (hb : ∀ c c', Complex.reCLM.comp (ContinuousLinearMap.restrictScalars ℝ
      (PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ)) ((b c : A) * b c') =
        if c = c' then 1 else 0)
    (W : LatticeLink (ι → ZMod n) ι → unitary A)
    {Q' : Matrix ((ι → ZMod n) × κ) ((ι → ZMod n) × κ) ℂ} (hQ' : Q'.map (starRingEnd ℂ) = Q')
    (a : ℝ)
    (P : (LatticeLink (ι → ZMod n) ι → A) →L[ℂ] (LatticeLink (ι → ZMod n) ι → A) →L[ℂ] ℂ)
    (hP : ∀ Z Z', P Z Z' = (1 / 2 : ℂ) *
      ((fun r : ((ι → ZMod n) × ι) × κ ↦ b.ofSelfAdjoint.repr (Z ⟨r.1.1, r.1.2⟩) r.2) ⬝ᵥ
          (gaugeComplementHessian L k Ω b τ htr hb W Q' a *ᵥ
            fun r : ((ι → ZMod n) × ι) × κ ↦ b.ofSelfAdjoint.repr (Z' ⟨r.1.1, r.1.2⟩) r.2) +
        (fun r : ((ι → ZMod n) × ι) × κ ↦ b.ofSelfAdjoint.repr (Z' ⟨r.1.1, r.1.2⟩) r.2) ⬝ᵥ
          (gaugeComplementHessian L k Ω b τ htr hb W Q' a *ᵥ
            fun r : ((ι → ZMod n) × ι) × κ ↦ b.ofSelfAdjoint.repr (Z ⟨r.1.1, r.1.2⟩) r.2)))
    (Z Z' : LatticeLink (ι → ZMod n) ι → A) :
    P Z Z' = (fun r : ((ι → ZMod n) × ι) × κ ↦ b.ofSelfAdjoint.repr (Z ⟨r.1.1, r.1.2⟩) r.2) ⬝ᵥ
      (gaugeComplementHessian L k Ω b τ htr hb W Q' a *ᵥ
        fun r : ((ι → ZMod n) × ι) × κ ↦ b.ofSelfAdjoint.repr (Z' ⟨r.1.1, r.1.2⟩) r.2) := by
  rw [hP, (isSymm_gaugeComplementHessian L k Ω b τ htr hb W hQ' a).dotProduct_mulVec_comm
    (x := fun r : ((ι → ZMod n) × ι) × κ ↦ b.ofSelfAdjoint.repr (Z' ⟨r.1.1, r.1.2⟩) r.2)
    (y := fun r : ((ι → ZMod n) × ι) × κ ↦ b.ofSelfAdjoint.repr (Z ⟨r.1.1, r.1.2⟩) r.2)]
  ring

end LandauGauge

/-- info:
'LatticeGauge.wilsonActionC_smul_coe_eq_plaquetteAction_twistField' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.wilsonActionC_smul_coe_eq_plaquetteAction_twistField

/-- info:
'LatticeGauge.fderiv_fderiv_wilsonActionC_zero_apply_coe_eq_backgroundHessian' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.fderiv_fderiv_wilsonActionC_zero_apply_coe_eq_backgroundHessian

/-- info:
'LatticeGauge.add_I_smul_dotProduct_mulVec_eq_of_add' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.add_I_smul_dotProduct_mulVec_eq_of_add

/-- info:
'LatticeGauge.fderiv_fderiv_wilsonActionC_zero_apply_eq_gaugeComplementHessian_of_landau'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.fderiv_fderiv_wilsonActionC_zero_apply_eq_gaugeComplementHessian_of_landau

/-- info:
'LatticeGauge.exists_clm_symm_eq_gaugeComplementHessian_dotProduct_of_landau' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.exists_clm_symm_eq_gaugeComplementHessian_dotProduct_of_landau

/-- info:
'LatticeGauge.fderiv_wilsonActionC_apply_coe_eq_deriv_plaquetteAction_twistField' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.fderiv_wilsonActionC_apply_coe_eq_deriv_plaquetteAction_twistField

/-- info:
'LatticeGauge.twistField_mem_specialUnitaryGroup_and_fderiv_wilsonActionC_traceCLM_eq' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.twistField_mem_specialUnitaryGroup_and_fderiv_wilsonActionC_traceCLM_eq

/-- info:
'LatticeGauge.apply_eq_dotProduct_gaugeComplementHessian_of_map_starRingEnd'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.apply_eq_dotProduct_gaugeComplementHessian_of_map_starRingEnd

end LatticeGauge
