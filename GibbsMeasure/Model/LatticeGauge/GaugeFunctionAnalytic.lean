/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.GaugeFunctionAverage

/-!
# The average of gauge transformations is analytic, with linear part `Q′(V)`

T. Bałaban, CMP 98 (1985), Section F, (208)–(211) for one step: the average
`ṽ = gaugeTransformAverage F L N V v` (CMP 98 (78)) of a family `e ↦ v_e` of gauge transformations
depends analytically on the parameter wherever the relative transports lie in a ball on which
the logarithm is analytic (`analyticAt_gaugeTransformAverage`), and at the trivial gauge
transformation its derivative is the **linear average** of gauge transformations

  `(Q′(V) μ)(z) = ∑_n L^{-d} ∑_{Γ ∈ F_n} |F_n|⁻¹ V(y, Γ) μ(y + n) V(y, Γ)⁻¹`

(`gaugeAverageLinear`, `hasFDerivAt_gaugeTransformAverage_of_eq_one`; CMP 98 (211),
`R(V(Γ_{y, x})) λ(x)` averaged over the block): the terms `-μ(y)` of the relative transports
cancel against the factor `v(y)`, since the weights sum to one (`contourAverage_const`).

Weights: `contourAverageCLM`, the average of a family of continuous linear maps, with the analytic
and differentiable forms of `contourAverage` (`analyticAt_contourAverage`,
`hasFDerivAt_contourAverage`).
-/

@[expose] public section

open Complex Finset NormedSpace

namespace LatticeGauge

variable {ι A : Type*} [CStarAlgebra A]

/-! ### Averages of analytic and differentiable families -/

section ContourAverage

variable [Fintype ι] [LinearOrder ι] {F : (ι → ℤ) → Finset (List (ι × Bool))} {L : ℕ}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

variable (F L) in
/-- **The average of a family of continuous linear maps** with the weights of
`contourAverage`. -/
noncomputable def contourAverageCLM (f : (ι → ℤ) → List (ι × Bool) → E →L[ℂ] A) : E →L[ℂ] A :=
  ∑ n ∈ blockOffsets L, ((L : ℝ) ^ Fintype.card ι)⁻¹ •
    ∑ Γ ∈ F n, ((#(F n) : ℝ))⁻¹ • f n Γ

@[simp]
theorem contourAverageCLM_apply (f : (ι → ℤ) → List (ι × Bool) → E →L[ℂ] A) (x : E) :
    contourAverageCLM F L f x = contourAverage F L fun n Γ ↦ f n Γ x := by
  simp [contourAverageCLM, contourAverage]

theorem analyticAt_contourAverage {f : E → (ι → ℤ) → List (ι × Bool) → A} {e₀ : E}
    (h : ∀ n ∈ blockOffsets L, ∀ Γ ∈ F n, AnalyticAt ℂ (fun e ↦ f e n Γ) e₀) :
    AnalyticAt ℂ (fun e ↦ contourAverage F L (f e)) e₀ := by
  simp only [contourAverage]
  refine Finset.analyticAt_fun_sum _ fun n hn ↦ ?_
  refine AnalyticAt.fun_const_smul (Finset.analyticAt_fun_sum _ fun Γ hΓ ↦ ?_)
  exact (h n hn Γ hΓ).fun_const_smul

theorem hasFDerivAt_contourAverage {f : E → (ι → ℤ) → List (ι × Bool) → A}
    {f' : (ι → ℤ) → List (ι × Bool) → E →L[ℂ] A} {e₀ : E}
    (h : ∀ n ∈ blockOffsets L, ∀ Γ ∈ F n, HasFDerivAt (fun e ↦ f e n Γ) (f' n Γ) e₀) :
    HasFDerivAt (fun e ↦ contourAverage F L (f e)) (contourAverageCLM F L f') e₀ := by
  simp only [contourAverage, contourAverageCLM]
  refine HasFDerivAt.fun_sum fun n hn ↦ ?_
  refine HasFDerivAt.const_smul (HasFDerivAt.fun_sum fun Γ hΓ ↦ ?_) _
  exact (h n hn Γ hΓ).const_smul _

end ContourAverage

/-! ### One step -/

section Step

variable [Fintype ι] [LinearOrder ι] {F : (ι → ℤ) → Finset (List (ι × Bool))} {L N : ℕ}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

omit [Fintype ι] [LinearOrder ι] in
theorem coe_relTransport {X : Type*} [AddCommGroup X] (e : ι → X) (V : LatticeLink X ι → Aˣ)
    (v : X → Aˣ) (x : X) (w : List (ι × Bool)) :
    ((relTransport e V v x w : Aˣ) : A) = (((v x)⁻¹ : Aˣ) : A) *
      (((pathHolonomy e V x w : Aˣ) : A) * (v (pathEnd e x w) : A) *
        (((pathHolonomy e V x w)⁻¹ : Aˣ) : A)) := by
  simp only [relTransport, Units.val_mul, mul_assoc]

omit [Fintype ι] [LinearOrder ι] in
@[simp]
theorem relTransport_one {X : Type*} [AddCommGroup X] (e : ι → X) (V : LatticeLink X ι → Aˣ)
    (x : X) (w : List (ι × Bool)) : relTransport e V (1 : X → Aˣ) x w = 1 := by
  simp [relTransport]

/-- **The average of the trivial gauge transformation is trivial.** -/
@[simp]
theorem gaugeTransformAverage_one (V : LatticeLink (ι → ZMod (L * N)) ι → Aˣ) :
    gaugeTransformAverage F L N V (1 : (ι → ZMod (L * N)) → Aˣ) = 1 := by
  funext z
  have h0 : gaugeTransformAverageLog F L N V 1 z = 0 := by
    simp only [gaugeTransformAverageLog, relTransport_one, Units.val_one,
      (localLog_spec ℂ A).2.1]
    simp [contourAverage]
  rw [gaugeTransformAverage, h0, expUnit_zero, Pi.one_apply, one_mul, Pi.one_apply]

/-- **The average is analytic in the gauge transformation** (CMP 98 (208)): if `e ↦ v_e(x)` is
analytic at `e₀` for every `x` and the relative transports of `v_{e₀}` from the centre of the
block of `z` lie in a ball about `1` on which the logarithm is analytic, then `e ↦ ṽ_e(z)` is
analytic at `e₀`. -/
theorem analyticAt_gaugeTransformAverage {ρ : ℝ}
    (hlog : AnalyticOnNhd ℂ (localLog ℂ A) (Metric.ball 1 ρ))
    (V : LatticeLink (ι → ZMod (L * N)) ι → Aˣ) {w : E → (ι → ZMod (L * N)) → Aˣ} {e₀ : E}
    (hw : ∀ x, AnalyticAt ℂ (fun e ↦ (w e x : A)) e₀) (z : ι → ZMod N)
    (hR : ∀ n ∈ blockOffsets L, ∀ Γ ∈ F n,
      ‖((relTransport (Pi.single · 1) V (w e₀) (torusBlockCenter L N z) Γ : Aˣ) : A) - 1‖ < ρ) :
    AnalyticAt ℂ (fun e ↦ (gaugeTransformAverage F L N V (w e) z : A)) e₀ := by
  set y := torusBlockCenter L N z
  have hinv (x) : AnalyticAt ℂ (fun e ↦ (((w e x)⁻¹ : Aˣ) : A)) e₀ := by
    have h : AnalyticAt ℂ (Ring.inverse ∘ fun e ↦ ((w e x : Aˣ) : A)) e₀ :=
      AnalyticAt.comp (g := Ring.inverse) (analyticAt_inverse (𝕜 := ℂ) (w e₀ x)) (hw x)
    refine h.congr (Filter.Eventually.of_forall fun e ↦ ?_)
    simp
  have hrel (Γ : List (ι × Bool)) : AnalyticAt ℂ
      (fun e ↦ ((relTransport (Pi.single · 1) V (w e) y Γ : Aˣ) : A)) e₀ := by
    simp only [coe_relTransport]
    exact (hinv y).mul ((analyticAt_const.mul (hw _)).mul analyticAt_const)
  have hm : AnalyticAt ℂ (fun e ↦ gaugeTransformAverageLog F L N V (w e) z) e₀ := by
    simp only [gaugeTransformAverageLog]
    refine analyticAt_contourAverage fun n hn Γ hΓ ↦ ?_
    have hmem : ((relTransport (Pi.single · 1) V (w e₀) y Γ : Aˣ) : A) ∈ Metric.ball 1 ρ := by
      rw [Metric.mem_ball, dist_eq_norm]
      exact hR n hn Γ hΓ
    exact AnalyticAt.comp (g := localLog ℂ A) (hlog _ hmem) (hrel Γ)
  simp only [coe_gaugeTransformAverage]
  exact (hw y).mul ((exp_analytic (𝕂 := ℂ) _).comp hm)

variable [NeZero L] [NeZero N]

variable (F L N) in
/-- **The linear average of gauge transformations** at the background `V` (CMP 98 (211)):
`(Q′(V) μ)(z) = ∑_n L^{-d} ∑_{Γ ∈ F_n} |F_n|⁻¹ V(y, Γ) μ(y + n) V(y, Γ)⁻¹`, `y` the centre of the
block of `z`. -/
noncomputable def gaugeAverageLinear (V : LatticeLink (ι → ZMod (L * N)) ι → Aˣ) :
    ((ι → ZMod (L * N)) → A) →L[ℂ] ((ι → ZMod N) → A) :=
  ContinuousLinearMap.pi fun z ↦ contourAverageCLM F L fun _ Γ ↦
    (ContinuousLinearMap.mulLeftRight ℂ A
      ((pathHolonomy (Pi.single · 1) V (torusBlockCenter L N z) Γ : Aˣ) : A)
      (((pathHolonomy (Pi.single · 1) V (torusBlockCenter L N z) Γ)⁻¹ : Aˣ) : A)).comp
      (ContinuousLinearMap.proj (pathEnd (Pi.single · 1) (torusBlockCenter L N z) Γ))

theorem gaugeAverageLinear_apply (V : LatticeLink (ι → ZMod (L * N)) ι → Aˣ)
    (μ : (ι → ZMod (L * N)) → A) (z : ι → ZMod N) :
    gaugeAverageLinear F L N V μ z = contourAverage F L fun _ Γ ↦
      ((pathHolonomy (Pi.single · 1) V (torusBlockCenter L N z) Γ : Aˣ) : A) *
        μ (pathEnd (Pi.single · 1) (torusBlockCenter L N z) Γ) *
        (((pathHolonomy (Pi.single · 1) V (torusBlockCenter L N z) Γ)⁻¹ : Aˣ) : A) := by
  simp [gaugeAverageLinear]

/-- `d(a b) = da + db` at a point where `a = b = 1`. -/
theorem hasFDerivAt_mul_of_eq_one {a b : E → A} {a' b' : E →L[ℂ] A} {e₀ : E}
    (ha : HasFDerivAt a a' e₀) (hb : HasFDerivAt b b' e₀) (ha1 : a e₀ = 1) (hb1 : b e₀ = 1) :
    HasFDerivAt (fun e ↦ a e * b e) (a' + b') e₀ := by
  have h := ha.fun_mul' hb
  convert h using 1
  ext v
  simp [ha1, hb1, add_comm]

/-- **The derivative of the average at the trivial gauge transformation** (CMP 98 (211)): if
`v_{e₀} = 1` and `e ↦ v_e` has derivative `D` at `e₀`, then `e ↦ ṽ_e` has derivative `Q′(V) D`. -/
theorem hasFDerivAt_gaugeTransformAverage_of_eq_one (hF : IsContourChoice F)
    (V : LatticeLink (ι → ZMod (L * N)) ι → Aˣ) {w : E → (ι → ZMod (L * N)) → Aˣ} {e₀ : E}
    (hw1 : w e₀ = 1) {D : E →L[ℂ] ((ι → ZMod (L * N)) → A)}
    (hw : HasFDerivAt (fun e x ↦ (w e x : A)) D e₀) :
    HasFDerivAt (fun e z ↦ (gaugeTransformAverage F L N V (w e) z : A))
      ((gaugeAverageLinear F L N V).comp D) e₀ := by
  refine hasFDerivAt_pi''  fun z ↦ ?_
  set y := torusBlockCenter L N z
  have hx (x) : HasFDerivAt (fun e ↦ (w e x : A)) ((ContinuousLinearMap.proj x).comp D) e₀ :=
    hasFDerivAt_pi'.1 hw x
  have hx1 (x) : (w e₀ x : A) = 1 := by rw [hw1]; rfl
  have hinv (x) : HasFDerivAt (fun e ↦ (((w e x)⁻¹ : Aˣ) : A))
      (-(ContinuousLinearMap.proj x).comp D) e₀ := by
    have h := (hasFDerivAt_ringInverse (𝕜 := ℂ) (w e₀ x)).comp e₀ (hx x)
    have e1 : (w e₀ x) = 1 := by rw [hw1]; rfl
    refine (h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun e ↦ ?_)).congr_fderiv ?_
    · simp
    · ext v
      simp [e1]
  have hinv1 (x) : (((w e₀ x)⁻¹ : Aˣ) : A) = 1 := by rw [hw1]; rfl
  -- the relative transports
  have hrel (Γ : List (ι × Bool)) : HasFDerivAt
      (fun e ↦ ((relTransport (Pi.single · 1) V (w e) y Γ : Aˣ) : A))
      (-(ContinuousLinearMap.proj y).comp D + (ContinuousLinearMap.mulLeftRight ℂ A
        ((pathHolonomy (Pi.single · 1) V y Γ : Aˣ) : A)
        (((pathHolonomy (Pi.single · 1) V y Γ)⁻¹ : Aˣ) : A)).comp
          ((ContinuousLinearMap.proj (pathEnd (Pi.single · 1) y Γ)).comp D)) e₀ := by
    simp only [coe_relTransport]
    refine hasFDerivAt_mul_of_eq_one (hinv y) ?_ (hinv1 y) ?_
    · have h := (ContinuousLinearMap.mulLeftRight ℂ A
        ((pathHolonomy (Pi.single · 1) V y Γ : Aˣ) : A)
        (((pathHolonomy (Pi.single · 1) V y Γ)⁻¹ : Aˣ) : A)).hasFDerivAt.comp e₀
          (hx (pathEnd (Pi.single · 1) y Γ))
      refine h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun e ↦ ?_)
      simp [ContinuousLinearMap.mulLeftRight_apply]
    · rw [hx1, mul_one, Units.mul_inv]
  have hrel1 (Γ : List (ι × Bool)) :
      ((relTransport (Pi.single · 1) V (w e₀) y Γ : Aˣ) : A) = 1 := by
    rw [hw1, relTransport_one, Units.val_one]
  -- the averaged logarithm
  have hlog1 : HasFDerivAt (localLog ℂ A) (ContinuousLinearMap.id ℂ A) 1 :=
    (localLog_spec ℂ A).2.2.1
  have hm : HasFDerivAt (fun e ↦ gaugeTransformAverageLog F L N V (w e) z)
      (contourAverageCLM F L fun _ Γ ↦
        -(ContinuousLinearMap.proj y).comp D + (ContinuousLinearMap.mulLeftRight ℂ A
          ((pathHolonomy (Pi.single · 1) V y Γ : Aˣ) : A)
          (((pathHolonomy (Pi.single · 1) V y Γ)⁻¹ : Aˣ) : A)).comp
            ((ContinuousLinearMap.proj (pathEnd (Pi.single · 1) y Γ)).comp D)) e₀ := by
    simp only [gaugeTransformAverageLog]
    refine hasFDerivAt_contourAverage fun n _ Γ _ ↦ ?_
    have hl : HasFDerivAt (localLog ℂ A) (ContinuousLinearMap.id ℂ A)
        ((relTransport (Pi.single · 1) V (w e₀) y Γ : Aˣ) : A) := by
      rw [hrel1 Γ]; exact hlog1
    have h := hl.comp e₀ (hrel Γ)
    rw [ContinuousLinearMap.id_comp] at h
    exact h
  have hm0 : gaugeTransformAverageLog F L N V (w e₀) z = 0 := by
    rw [hw1]
    simp only [gaugeTransformAverageLog, relTransport_one, Units.val_one,
      (localLog_spec ℂ A).2.1]
    simp [contourAverage]
  have hexp0 : HasFDerivAt NormedSpace.exp (1 : A →L[ℂ] A)
      (gaugeTransformAverageLog F L N V (w e₀) z) := by
    rw [hm0]; exact hasFDerivAt_exp_zero
  have hexp := hexp0.comp e₀ hm
  have hval : HasFDerivAt (fun e ↦ (gaugeTransformAverage F L N V (w e) z : A))
      ((ContinuousLinearMap.proj y).comp D + (1 : A →L[ℂ] A).comp (contourAverageCLM F L
        fun _ Γ ↦ -(ContinuousLinearMap.proj y).comp D + (ContinuousLinearMap.mulLeftRight ℂ A
          ((pathHolonomy (Pi.single · 1) V y Γ : Aˣ) : A)
          (((pathHolonomy (Pi.single · 1) V y Γ)⁻¹ : Aˣ) : A)).comp
            ((ContinuousLinearMap.proj (pathEnd (Pi.single · 1) y Γ)).comp D))) e₀ := by
    simp only [coe_gaugeTransformAverage]
    refine hasFDerivAt_mul_of_eq_one (hx y) hexp (hx1 y) ?_
    simp [hm0]
  refine hval.congr_fderiv ?_
  ext v : 1
  simp only [add_apply, ContinuousLinearMap.comp_apply, one_apply_eq_self,
    contourAverageCLM_apply, neg_apply, ContinuousLinearMap.proj_apply,
    ContinuousLinearMap.mulLeftRight_apply]
  rw [gaugeAverageLinear_apply]
  have hadd := contourAverage_add (F := F) (L := L) (fun _ _ ↦ -D v y) (fun _ Γ ↦
    ((pathHolonomy (Pi.single · 1) V y Γ : Aˣ) : A) * D v (pathEnd (Pi.single · 1) y Γ) *
      (((pathHolonomy (Pi.single · 1) V y Γ)⁻¹ : Aˣ) : A))
  simp only at hadd
  rw [hadd, contourAverage_const hF]
  abel

end Step

end LatticeGauge
