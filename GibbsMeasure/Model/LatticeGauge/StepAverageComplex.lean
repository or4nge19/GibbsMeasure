/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.ComplexTowerRelative
public import GibbsMeasure.Model.LatticeGauge.TowerFaceInverse

/-!
# The one-step coordinate is the relative average of the complex tower

At a Hermitian background `Z₀` and a Hermitian relative field `W`, both near `0`, the relative
one-step average of the complex tower (`relativeIterCoarseLogC A L N 1 Z₀ W`, Bałaban's
`-i log ((exp (i W) U₀)‾ (Ū₀)⁻¹)`, CMP 99 (1985) 75, (1.20)) is the one-step coordinate of the
carrier at the unitary background `U₀ = exp (i Z₀)` (`stepCoord`, the right-trivialised block
average `arg (M(exp (i W) U₀) M(U₀)⁻¹)`): `eventually_relativeIterCoarseLogC_one_eq_stepCoord`.

Hence the linearised step average `q(U₀)` (`stepAverageDeriv`, the rows `q_c`) is the restriction to
the Hermitian directions of the `ℂ`-derivative at `0` of the relative average, which is analytic
there (`eventually_analyticAt_relativeIterCoarseLogC_one`): `eventually_coe_stepAverageDeriv_apply`.
So the complexified diagonal block `(D_c)_ℂ` (`selfAdjointComplexify` of `stepFaceBlock`) is
`X ↦ Q₁(Z₀, ·)′(0) (F_ℂ (δ_c X)) (c)` with the complex face field `F_ℂ = frameFaceFieldC`:
`eventually_selfAdjointComplexify_stepFaceBlock_apply`.

`Unitary.exp_I_smul_neg_argSelfAdjoint`: `exp (-i arg u) = u⁻¹` near `1`.

The proof reads Bałaban's chart `mulChart Z₀ W` (Hermitian near `0`, `mulChart_fieldStar`, with
`exp (i mulChart Z₀ W) = exp (i W) exp (i Z₀)`) and the constraint as the argument of the coarse
field (`eventually_coarseLogC_eq_arg`).
-/

@[expose] public section

open Filter Topology NormedSpace
open Complex (I I_mul_I)

namespace Unitary

variable {A : Type*} [CStarAlgebra A]

/-- **`exp (-i arg u) = u⁻¹`** for a unitary `u` with `‖u - 1‖ < 2` (home: next to
`Unitary.argSelfAdjoint_mul_of_commute`, `…CStarAlgebra.Unitary.ArgMul`). -/
theorem exp_I_smul_neg_argSelfAdjoint {u : unitary A} (hu : ‖(u - 1 : A)‖ < 2) :
    exp (I • -(Unitary.argSelfAdjoint u : A)) = ((u⁻¹ : unitary A) : A) := by
  have h1 : exp (I • (Unitary.argSelfAdjoint u : A)) = (u : A) := by
    rw [← selfAdjoint.expUnitary_coe, expUnitary_argSelfAdjoint hu]
  have hs : star (I • (Unitary.argSelfAdjoint u : A)) = I • -(Unitary.argSelfAdjoint u : A) := by
    rw [star_smul, Complex.star_def, Complex.conj_I, (Unitary.argSelfAdjoint u).2.star_eq,
      neg_smul, smul_neg]
  rw [← hs, ← NormedSpace.star_exp, h1]
  rfl

end Unitary

namespace LatticeGauge

variable {ι A : Type*} [Fintype ι] [LinearOrder ι] [CStarAlgebra A] {L N : ℕ}

variable [NeZero L] [NeZero N]

/-- **The one-step coordinate is the relative average** (CMP 99 (1985) 75, (1.20) at one step): near
`0`, for a Hermitian background `Z₀` and a Hermitian relative field `W`, the relative one-step
average `-i log ((exp (i W) U₀)‾ (Ū₀)⁻¹)` of the complex tower is the one-step coordinate
`arg (M(exp (i W) U₀) M(U₀)⁻¹)` of the carrier at `U₀ = exp (i Z₀)`. -/
theorem eventually_relativeIterCoarseLogC_one_eq_stepCoord :
    ∀ᶠ p in 𝓝 (0 : (LatticeLink (ι → ZMod (L * N)) ι → A) ×
        (LatticeLink (ι → ZMod (L * N)) ι → A)),
      ∀ (hZ₀ : fieldStar p.1 = p.1) (hW : fieldStar p.2 = p.2) (c : LatticeLink (ι → ZMod N) ι),
        relativeIterCoarseLogC A L N 1 p.1 p.2 c =
          (stepCoord L N (unitaryField p.1 hZ₀) (fun l ↦ ⟨p.2 l, congrFun hW l⟩) c : A) := by
  have hexpc : Continuous (exp : A → A) :=
    continuous_iff_continuousAt.2 fun x ↦ (exp_analytic (𝕂 := ℂ) x).continuousAt
  obtain ⟨ρs, hρs, hstarinv⟩ := Metric.eventually_nhds_iff_ball.1
    ((eventually_localLog_star ℂ A).and (eventually_localLog_inv ℂ A))
  have hρ : ∀ a : A, ‖a - 1‖ < ρs → localLog ℂ A (star a) = star (localLog ℂ A a) ∧
      ∀ u : Aˣ, (u : A) = a → localLog ℂ A ((u⁻¹ : Aˣ) : A) = -localLog ℂ A a :=
    fun a ha ↦ hstarinv a (by rwa [Metric.mem_ball, dist_eq_norm])
  obtain ⟨hlogan, hlog1, -, -, hright⟩ := localLog_spec ℂ A
  -- the products `exp (i W l) exp (i Z₀ l)` tend to `1`
  have hprod (l : LatticeLink (ι → ZMod (L * N)) ι) :
      Tendsto (fun p : (LatticeLink (ι → ZMod (L * N)) ι → A) ×
          (LatticeLink (ι → ZMod (L * N)) ι → A) ↦ exp (I • p.2 l) * exp (I • p.1 l))
        (𝓝 0) (𝓝 1) := by
    have hc : Continuous (fun p : (LatticeLink (ι → ZMod (L * N)) ι → A) ×
        (LatticeLink (ι → ZMod (L * N)) ι → A) ↦ exp (I • p.2 l) * exp (I • p.1 l)) :=
      (hexpc.comp (((continuous_apply l).comp continuous_snd).const_smul I)).mul
        (hexpc.comp (((continuous_apply l).comp continuous_fst).const_smul I))
    simpa using hc.tendsto 0
  -- Bałaban's chart tends to `0`
  have hchart : Tendsto (fun p : (LatticeLink (ι → ZMod (L * N)) ι → A) ×
      (LatticeLink (ι → ZMod (L * N)) ι → A) ↦ mulChart p.1 p.2) (𝓝 0) (𝓝 0) := by
    refine tendsto_pi_nhds.2 fun l ↦ ?_
    have h := ((hlogan.continuousAt.tendsto.comp (hprod l)).const_smul I).neg
    simpa [mulChart, hlog1, Function.comp_def] using h
  have hfst : Tendsto (fun p : (LatticeLink (ι → ZMod (L * N)) ι → A) ×
      (LatticeLink (ι → ZMod (L * N)) ι → A) ↦ p.1) (𝓝 0) (𝓝 0) :=
    continuous_fst.tendsto' _ _ rfl
  -- the relative coarse field tends to `1`
  have hk (c : LatticeLink (ι → ZMod N) ι) : Tendsto
      (fun p : (LatticeLink (ι → ZMod (L * N)) ι → A) × (LatticeLink (ι → ZMod (L * N)) ι → A) ↦
      exp (I • coarseLogC L N (mulChart p.1 p.2) c) * exp (I • -coarseLogC L N p.1 c))
      (𝓝 0) (𝓝 1) := by
    have hC := (analyticAt_coarseLogC_zero (A := A) (ι := ι) (L := L) (N := N)).continuousAt
    rw [ContinuousAt, coarseLogC_zero] at hC
    have h1 := (continuous_apply c).continuousAt.tendsto.comp (hC.comp hchart)
    have h2 := (continuous_apply c).continuousAt.tendsto.comp (hC.comp hfst)
    have h := ((hexpc.tendsto _).comp (h1.const_smul I)).mul
      ((hexpc.tendsto _).comp (h2.neg.const_smul I))
    simpa [Function.comp_def] using h
  have hsmall : ∀ᶠ p in 𝓝 (0 : (LatticeLink (ι → ZMod (L * N)) ι → A) ×
      (LatticeLink (ι → ZMod (L * N)) ι → A)),
      ∀ l, ‖exp (I • p.2 l) * exp (I • p.1 l) - 1‖ < ρs :=
    eventually_all.2 fun l ↦ (hprod l).eventually
      (Metric.eventually_nhds_iff.2 ⟨ρs, hρs, fun a ha ↦ by rwa [dist_eq_norm] at ha⟩)
  have hexp : ∀ᶠ p in 𝓝 (0 : (LatticeLink (ι → ZMod (L * N)) ι → A) ×
      (LatticeLink (ι → ZMod (L * N)) ι → A)), ∀ l, exp (localLog ℂ A (exp (I • p.2 l) *
      exp (I • p.1 l))) = exp (I • p.2 l) * exp (I • p.1 l) :=
    eventually_all.2 fun l ↦ (hprod l).eventually hright
  have hcoarse := eventually_coarseLogC_eq_arg (A := A) (ι := ι) (L := L) (N := N)
  have hlogu : ∀ᶠ p in 𝓝 (0 : (LatticeLink (ι → ZMod (L * N)) ι → A) ×
      (LatticeLink (ι → ZMod (L * N)) ι → A)), ∀ c, ∀ u : unitary A,
      (u : A) = exp (I • coarseLogC L N (mulChart p.1 p.2) c) * exp (I • -coarseLogC L N p.1 c) →
      localLog ℂ A (exp (I • coarseLogC L N (mulChart p.1 p.2) c) *
        exp (I • -coarseLogC L N p.1 c)) = I • (Unitary.argSelfAdjoint u : A) :=
    eventually_all.2 fun c ↦ (hk c).eventually (eventually_localLog_coe_unitary A)
  filter_upwards [hsmall, hexp, hchart.eventually hcoarse, hfst.eventually hcoarse, hlogu]
    with p hs he hcM hc0 hlu hZ₀ hW c
  have hWl (l : LatticeLink (ι → ZMod (L * N)) ι) : star (p.2 l) = p.2 l := by
    simpa [fieldStar_apply] using congrFun hW l
  -- the chart of a Hermitian pair is Hermitian
  have hMstar : fieldStar (mulChart p.1 p.2) = mulChart p.1 p.2 := by
    have h := mulChart_fieldStar hρ hZ₀ hs (fun l ↦ by rw [hWl l]; exact hs l)
    rw [hW] at h
    exact h.symm
  -- its unitary field is the twisted background
  have hV : unitaryField (mulChart p.1 p.2) hMstar =
      twistField (unitaryField p.1 hZ₀) (fun l ↦ ⟨p.2 l, congrFun hW l⟩) := by
    funext l
    refine Subtype.ext ?_
    rw [coe_unitaryField, exp_I_smul_mulChart (he l), twistField, Submonoid.coe_mul,
      selfAdjoint.expUnitary_coe, coe_unitaryField]
  obtain ⟨hM₁, hM₂⟩ := hcM hMstar c
  obtain ⟨h0₁, h0₂⟩ := hc0 hZ₀ c
  rw [hV] at hM₁ hM₂
  set u := torusBlockAverageMap L N (twistField (unitaryField p.1 hZ₀)
    (fun l ↦ ⟨p.2 l, congrFun hW l⟩)) c * (torusBlockAverageMap L N (unitaryField p.1 hZ₀) c)⁻¹
    with hu
  have hprodu : (u : A) = exp (I • coarseLogC L N (mulChart p.1 p.2) c) *
      exp (I • -coarseLogC L N p.1 c) := by
    rw [hM₁, h0₁, Unitary.exp_I_smul_neg_argSelfAdjoint h0₂, ← selfAdjoint.expUnitary_coe,
      expUnitary_argSelfAdjoint hM₂, hu, Submonoid.coe_mul]
  change -(I • localLog ℂ A (exp (I • coarseLogC L N (mulChart p.1 p.2) c) *
    exp (I • (-coarseLogC L N p.1) c))) = _
  rw [Pi.neg_apply, hlu c u hprodu, smul_smul, I_mul_I, neg_one_smul, neg_neg]
  rfl

/-- **The relative one-step average is analytic at `0`** for every background near `0`: it is
Bałaban's chart at `-Q(Z₀)` of the constraint of the chart at `Z₀` (`analyticAt_mulChart`,
`analyticAt_coarseLogC_zero`). -/
theorem eventually_analyticAt_relativeIterCoarseLogC_one :
    ∀ᶠ Z₀ in 𝓝 (0 : LatticeLink (ι → ZMod (L * N)) ι → A),
      AnalyticAt ℂ (relativeIterCoarseLogC A L N 1 Z₀) 0 := by
  have hexpc : Continuous (exp : A → A) :=
    continuous_iff_continuousAt.2 fun x ↦ (exp_analytic (𝕂 := ℂ) x).continuousAt
  obtain ⟨ρ, hρ, han, -⟩ := exists_ball_localLog A
  have hball : ∀ a : A, dist a 1 < ρ → ‖a - 1‖ < ρ := fun a ha ↦ by rwa [dist_eq_norm] at ha
  -- the chart at `(Z₀, 0)` is analytic, and tends to `0`
  have h1 : ∀ᶠ Z₀ in 𝓝 (0 : LatticeLink (ι → ZMod (L * N)) ι → A), ∀ l,
      ‖exp (I • (0 : LatticeLink (ι → ZMod (L * N)) ι → A) l) * exp (I • Z₀ l) - 1‖ < ρ := by
    refine eventually_all.2 fun l ↦ Tendsto.eventually ?_ (Metric.eventually_nhds_iff.2
      ⟨ρ, hρ, hball⟩)
    have hc : Continuous (fun Z₀ : LatticeLink (ι → ZMod (L * N)) ι → A ↦
        exp (I • (0 : LatticeLink (ι → ZMod (L * N)) ι → A) l) * exp (I • Z₀ l)) :=
      continuous_const.mul (hexpc.comp ((continuous_apply l).const_smul I))
    simpa using hc.tendsto 0
  have hc0 : Tendsto (fun Z₀ : LatticeLink (ι → ZMod (L * N)) ι → A ↦ mulChart Z₀ 0)
      (𝓝 0) (𝓝 0) := by
    have h := (analyticAt_mulChart han (p := ((0 : LatticeLink (ι → ZMod (L * N)) ι → A),
      (0 : LatticeLink (ι → ZMod (L * N)) ι → A))) fun l ↦ by simpa using hρ).continuousAt
    have h0 : mulChart (0 : LatticeLink (ι → ZMod (L * N)) ι → A) 0 = 0 := by
      funext l
      simp [mulChart, (localLog_spec ℂ A).2.1]
    have h' := h.tendsto.comp ((continuous_id.prodMk continuous_const).tendsto
      (0 : LatticeLink (ι → ZMod (L * N)) ι → A))
    simpa [Function.comp_def, h0] using h'
  have hC := analyticAt_coarseLogC_zero (A := A) (ι := ι) (L := L) (N := N)
  have hCc := hC.continuousAt
  rw [ContinuousAt, coarseLogC_zero] at hCc
  -- the outer chart at `(-Q(Z₀), Q(mulChart Z₀ 0))`
  have h2 : ∀ᶠ Z₀ in 𝓝 (0 : LatticeLink (ι → ZMod (L * N)) ι → A), ∀ c,
      ‖exp (I • coarseLogC L N (mulChart Z₀ 0) c) * exp (I • (-coarseLogC L N Z₀) c) - 1‖ < ρ := by
    refine eventually_all.2 fun c ↦ Tendsto.eventually ?_ (Metric.eventually_nhds_iff.2
      ⟨ρ, hρ, hball⟩)
    have ha := (continuous_apply c).continuousAt.tendsto.comp (hCc.comp hc0)
    have hb := (continuous_apply c).continuousAt.tendsto.comp hCc
    have h := ((hexpc.tendsto _).comp (ha.const_smul I)).mul
      ((hexpc.tendsto _).comp (hb.neg.const_smul I))
    simpa [Function.comp_def] using h
  filter_upwards [h1, hc0.eventually hC.eventually_analyticAt, h2] with Z₀ h1 hCZ h2
  have hin : AnalyticAt ℂ (fun W ↦ mulChart Z₀ W) 0 :=
    (analyticAt_mulChart han (p := (Z₀, 0)) h1).comp (analyticAt_const.prod analyticAt_id)
  have hout := (analyticAt_mulChart han
    (p := (-coarseLogC L N Z₀, coarseLogC L N (mulChart Z₀ 0))) h2).comp
      (analyticAt_const.prod (analyticAt_id (z := coarseLogC L N (mulChart Z₀ 0))))
  exact hout.comp (f := fun W ↦ coarseLogC L N (mulChart Z₀ W)) (x := 0) (hCZ.comp hin)

/-- **The linearised step average is the complex derivative of the relative average on the
Hermitian directions** (CMP 99 (1985) 75, (1.20); the rows `q_c(W)` of `stepAverageDeriv`): for
every Hermitian background `Z₀` near `0` and every field `Y` of self-adjoint elements,
`q(exp (i Z₀)) Y (c) = Q₁(Z₀, ·)′(0) Y (c)`, the `ℂ`-derivative at `0` of the relative one-step
average of the complex tower. -/
theorem eventually_coe_stepAverageDeriv_apply :
    ∀ᶠ Z₀ in 𝓝 (0 : LatticeLink (ι → ZMod (L * N)) ι → A), ∀ (hZ₀ : fieldStar Z₀ = Z₀)
      (Y : LatticeLink (ι → ZMod (L * N)) ι → selfAdjoint A) (c : LatticeLink (ι → ZMod N) ι),
      (stepAverageDeriv L N (unitaryField Z₀ hZ₀) Y c : A) =
        fderiv ℂ (relativeIterCoarseLogC A L N 1 Z₀) 0 (fun l ↦ (Y l : A)) c := by
  have hb := eventually_relativeIterCoarseLogC_one_eq_stepCoord (A := A) (ι := ι) (L := L) (N := N)
  rw [← Prod.mk_zero_zero, nhds_prod_eq] at hb
  filter_upwards [hb.curry, eventually_analyticAt_relativeIterCoarseLogC_one] with Z₀ hW hG hZ₀
    Y c
  obtain ⟨ιs, hιs⟩ : ∃ ιs : (LatticeLink (ι → ZMod (L * N)) ι → selfAdjoint A) →L[ℝ]
      (LatticeLink (ι → ZMod (L * N)) ι → A), ∀ Y' l, ιs Y' l = (Y' l : A) :=
    ⟨ContinuousLinearMap.pi fun l ↦
      ((selfAdjoint.submodule ℝ A).subtypeL : selfAdjoint A →L[ℝ] A).comp
        (ContinuousLinearMap.proj l), fun _ _ ↦ rfl⟩
  have hD : HasFDerivAt (relativeIterCoarseLogC A L N 1 Z₀)
      ((fderiv ℂ (relativeIterCoarseLogC A L N 1 Z₀) 0).restrictScalars ℝ) (ιs 0) := by
    rw [map_zero]
    exact hG.differentiableAt.hasFDerivAt.restrictScalars ℝ
  -- the row `c` in `A` has the derivative `E`
  obtain ⟨E, hE⟩ : ∃ E : (LatticeLink (ι → ZMod (L * N)) ι → selfAdjoint A) →L[ℝ] A,
      E = (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : LatticeLink (ι → ZMod N) ι ↦ A) c).comp
        (((fderiv ℂ (relativeIterCoarseLogC A L N 1 Z₀) 0).restrictScalars ℝ).comp ιs) :=
    ⟨_, rfl⟩
  have hfE : HasFDerivAt (fun Y' ↦ (stepCoord L N (unitaryField Z₀ hZ₀) Y' c : A)) E 0 := by
    rw [hE]
    refine ((ContinuousLinearMap.proj c).hasFDerivAt.comp 0
      (hD.comp 0 ιs.hasFDerivAt)).congr_of_eventuallyEq ?_
    have hcont : Tendsto ιs (𝓝 0) (𝓝 0) := by simpa using ιs.continuous.tendsto 0
    filter_upwards [hcont.eventually hW] with Y' hY'
    have hH : fieldStar (ιs Y') = ιs Y' :=
      funext fun l ↦ by rw [fieldStar_apply, hιs]; exact selfAdjoint.mem_iff.1 (Y' l).2
    have hYeq : (fun l ↦ (⟨ιs Y' l, congrFun hH l⟩ : selfAdjoint A)) = Y' :=
      funext fun l ↦ Subtype.ext (hιs Y' l)
    have key : relativeIterCoarseLogC A L N 1 Z₀ (ιs Y') c =
        (stepCoord L N (unitaryField Z₀ hZ₀) Y' c : A) :=
      (hY' hZ₀ hH c).trans
        (congrArg (fun Y'' ↦ (stepCoord L N (unitaryField Z₀ hZ₀) Y'' c : A)) hYeq)
    exact key.symm
  -- the row `c` itself, through the self-adjoint part
  obtain ⟨s, hs⟩ : ∃ s : selfAdjoint A →L[ℝ] A, ∀ a, s a = (a : A) :=
    ⟨(selfAdjoint.submodule ℝ A).subtypeL, fun _ ↦ rfl⟩
  have hg : HasFDerivAt (fun Y' ↦ stepCoord L N (unitaryField Z₀ hZ₀) Y' c)
      ((selfAdjointPartL ℝ A).comp E) 0 :=
    ((selfAdjointPartL ℝ A).hasFDerivAt.comp
      (0 : LatticeLink (ι → ZMod (L * N)) ι → selfAdjoint A) hfE).congr_of_eventuallyEq
      (Eventually.of_forall fun Y' ↦ (selfAdjointPartL_coe _).symm)
  have hfE' : HasFDerivAt (s ∘ fun Y' ↦ stepCoord L N (unitaryField Z₀ hZ₀) Y' c) E 0 :=
    hfE.congr_of_eventuallyEq (Eventually.of_forall fun Y' ↦ hs _)
  have hu := (s.hasFDerivAt.comp (0 : LatticeLink (ι → ZMod (L * N)) ι → selfAdjoint A)
    hg).unique hfE'
  have hY : ιs Y = fun l ↦ (Y l : A) := funext (hιs Y)
  calc (stepAverageDeriv L N (unitaryField Z₀ hZ₀) Y c : A)
      = s (fderiv ℝ (fun Y' ↦ stepCoord L N (unitaryField Z₀ hZ₀) Y' c) 0 Y) := (hs _).symm
    _ = s (((selfAdjointPartL ℝ A).comp E) Y) := by rw [hg.fderiv]
    _ = E Y := congrArg (fun T ↦ T Y) hu
    _ = fderiv ℂ (relativeIterCoarseLogC A L N 1 Z₀) 0 (fun l ↦ (Y l : A)) c := by
      rw [hE]
      exact congrArg (fun v ↦ fderiv ℂ (relativeIterCoarseLogC A L N 1 Z₀) 0 v c) hY

/-- **The complexified diagonal block is the complex derivative of the relative average on the
complex face field** (RS18 (R5.17) complexified; CMP 99 (1985) 75, (1.20)): for every Hermitian
background `Z₀` near `0`, the complexification `(D_c)_ℂ` of the diagonal block
`D_c = stepFaceBlock L N (exp (i Z₀)) c` is `X ↦ Q₁(Z₀, ·)′(0) (F_ℂ (δ_c X)) (c)`, with
`F_ℂ = frameFaceFieldC` the complex face field in the frames of `exp (i Z₀)`. -/
theorem eventually_selfAdjointComplexify_stepFaceBlock_apply [Nonempty ι] :
    ∀ᶠ Z₀ in 𝓝 (0 : LatticeLink (ι → ZMod (L * N)) ι → A), ∀ (hZ₀ : fieldStar Z₀ = Z₀)
      (c : LatticeLink (ι → ZMod N) ι) (X : A),
      (stepFaceBlock L N (unitaryField Z₀ hZ₀) c).selfAdjointComplexify X =
        fderiv ℂ (relativeIterCoarseLogC A L N 1 Z₀) 0 (frameFaceFieldC L (unitaryField Z₀ hZ₀)
          (Pi.single c X) : LatticeLink (ι → ZMod (L * N)) ι → A) c := by
  filter_upwards [eventually_coe_stepAverageDeriv_apply] with Z₀ hq hZ₀ c X
  have hsa (x : selfAdjoint A) :
      (stepFaceBlock L N (unitaryField Z₀ hZ₀) c x : A) =
        fderiv ℂ (relativeIterCoarseLogC A L N 1 Z₀) 0 (frameFaceFieldC L (unitaryField Z₀ hZ₀)
          (Pi.single c (x : A)) : LatticeLink (ι → ZMod (L * N)) ι → A) c := by
    have hx : (fun c' ↦ ((Pi.single c x : LatticeLink (ι → ZMod N) ι → selfAdjoint A) c' : A)) =
        Pi.single c (x : A) :=
      funext fun c' ↦ Pi.apply_single (fun _ ↦ Subtype.val) (fun _ ↦ rfl) c x c'
    have hF : (fun l ↦ (frameFaceField L (unitaryField Z₀ hZ₀) (Pi.single c x) l : A)) =
        frameFaceFieldC L (unitaryField Z₀ hZ₀) (Pi.single c (x : A)) := by
      rw [← hx]
      exact funext fun l ↦ (frameFaceFieldC_coe _ _ l).symm
    rw [stepFaceBlock_apply, hq hZ₀]
    exact congrArg (fun v ↦ fderiv ℂ (relativeIterCoarseLogC A L N 1 Z₀) 0 v c) hF
  have hX : (Pi.single c X : LatticeLink (ι → ZMod N) ι → A) =
      Pi.single c (realPart X : A) +
        I • (Pi.single c (imaginaryPart X : A) : LatticeLink (ι → ZMod N) ι → A) := by
    funext c'
    by_cases h : c' = c
    · rw [h, Pi.add_apply, Pi.smul_apply, Pi.single_eq_same, Pi.single_eq_same,
        Pi.single_eq_same]
      exact (realPart_add_I_smul_imaginaryPart X).symm
    · rw [Pi.add_apply, Pi.smul_apply, Pi.single_eq_of_ne h, Pi.single_eq_of_ne h,
        Pi.single_eq_of_ne h, smul_zero, add_zero]
  -- the derivative on the fields of the fine torus `L N` (`towerSize L N 1` only up to `rfl`)
  obtain ⟨G, hG⟩ : ∃ G : (LatticeLink (ι → ZMod (L * N)) ι → A) →L[ℂ]
      (LatticeLink (ι → ZMod N) ι → A),
      ∀ v : LatticeLink (ι → ZMod (L * N)) ι → A,
        fderiv ℂ (relativeIterCoarseLogC A L N 1 Z₀) 0 v = G v :=
    ⟨fderiv ℂ (relativeIterCoarseLogC A L N 1 Z₀) 0, fun _ ↦ rfl⟩
  rw [ContinuousLinearMap.selfAdjointComplexify_apply, hsa, hsa, hX, frameFaceFieldC_add,
    frameFaceFieldC_smul, hG, hG, hG, map_add, map_smul, Pi.add_apply, Pi.smul_apply]

end LatticeGauge
