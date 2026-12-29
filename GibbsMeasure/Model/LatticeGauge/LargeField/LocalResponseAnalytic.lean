/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.LocalResponse
public import GibbsMeasure.Mathlib.Analysis.Calculus.FDeriv.Linear
public import GibbsMeasure.Mathlib.Analysis.Calculus.FDeriv.SecondInvariant

/-!
# Analyticity of the actual local action remainder

YM3/YM3_main.tex @5d883a6, L26717–26746 and L32906–32917: the action and its
gradient are entire, and the localized remainder is obtained by subtracting its constant
and linear terms. Here the action is `regionActionIn`, its gradient is
`regionActionGradientIn`, and its Hessian is the action form of `backgroundSystemIn`.
The derivative of the gradient is identified with the existing `pairingOperator` of that
form, using symmetry of the second derivative and the source's bare pairing.

These statements hold at every complex reference field and every ambient region. The
uniform quantitative bounds of (iii), the averaging bounds of (i)–(ii), and the propagator
bounds of (I-86-50) remain owed in Divergences YM3-STEP-PROGRAMME [DECOUPLED-EXISTENCE].
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

namespace LatticeGauge.LargeField

section Pairing

variable {n α : Type*} [Fintype n] [DecidableEq n] [Fintype α]

/-- Passing from a continuous functional to its representative for the existing weighted
pairing is continuous linear, including at zero weights. Nonzero weights are needed only
for the representative's pairing identity. -/
theorem exists_clm_pairingDual (w : α → ℝ) :
    ∃ T : ((α → tracelessSubmodule n) →L[ℂ] ℂ) →L[ℂ] α → tracelessSubmodule n,
      ∀ φ, T φ = pairingDual w φ.toLinearMap := by
  let T₀ := weightMul n (fun a ↦ ((w a : ℂ))⁻¹) ∘ₗ
    (LinearMap.BilinForm.toDual _ nondegenerate_weightedPairing_one).symm.toLinearMap ∘ₗ
      ContinuousLinearMap.coeLM ℂ
  exact ⟨⟨T₀, LinearMap.continuous_of_finiteDimensional
    (E := (α → tracelessSubmodule n) →L[ℂ] ℂ) T₀⟩, fun _ ↦ rfl⟩

/-- A symmetric bilinear form's operator represents its partial evaluation in the same pairing.
No nondegeneracy assumption is needed for this identity of the total representatives. -/
theorem pairingOperator_eq_pairingDual (w : α → ℝ)
    (B : LinearMap.BilinForm ℂ (α → tracelessSubmodule n)) (hB : B.IsSymm)
    (A : α → tracelessSubmodule n) : pairingOperator w B A = pairingDual w (B A) := by
  have he : (((2 : ℂ)⁻¹ • (B + B.flip)).flip) A = B A := by
    ext δ
    change (2 : ℂ)⁻¹ * (B δ A + B A δ) = B A δ
    rw [hB.eq δ A]
    ring
  simp only [pairingOperator, LinearMap.comp_apply, he, pairingDual, LinearEquiv.coe_coe]

end Pairing

section Action

variable {ι n : Type*} [Fintype ι] [LinearOrder ι] [Fintype n] [DecidableEq n]
  (L N K : ℕ) [NeZero L] [NeZero N]
  (Ω : ℕ → Finset (BareSite ι L N K)) (amb : Finset (BareSite ι L N K))
  (U : LatticeLink (BareSite ι L N K) ι → (Matrix n n ℂ)ˣ)

/-- The actual ambient action is entire (YM3 L26744–26746). -/
theorem analyticAt_regionActionIn (A : ↥(innerBonds (Pi.single · 1) (Ω 0)) →
    tracelessSubmodule n) : AnalyticAt ℂ (regionActionIn L N K Ω amb U) A := by
  classical
  let T : (↥(innerBonds (Pi.single · 1) (Ω 0)) → tracelessSubmodule n) →L[ℂ]
      LatticeLink (BareSite ι L N K) ι → Matrix n n ℂ :=
    LinearMap.toContinuousLinearMap (((levelSpacing L K : ℝ) : ℂ) •
      (LinearMap.compLeft (tracelessSubmodule n).subtype (LatticeLink (BareSite ι L N K) ι) ∘ₗ
        innerExtend n (Pi.single · 1) (Ω 0)))
  exact (analyticAt_weightedWilsonActionC (Pi.single · 1)
    ((2 : ℂ)⁻¹ • (Matrix.traceLinearMap n ℂ ℂ).toContinuousLinearMap)
    (fun p ↦ if p.corners (Pi.single · 1) ⊆ ↑amb then
      (((levelSpacing L K)⁻¹ : ℝ) : ℂ) else 0) U (T A)).comp (T.analyticAt A)

/-- The actual ambient action gradient is entire in the bare field (YM3 L26744–26746). -/
theorem analyticAt_regionActionGradientIn (A : ↥(innerBonds (Pi.single · 1) (Ω 0)) →
    tracelessSubmodule n) : AnalyticAt ℂ (regionActionGradientIn L N K Ω amb U) A := by
  change AnalyticAt ℂ (fun A ↦ pairingDual
    (fun _ ↦ levelSpacing L K ^ Fintype.card ι)
    (fderiv ℂ (regionActionIn L N K Ω amb U) A).toLinearMap) A
  obtain ⟨T, hT⟩ := exists_clm_pairingDual (n := n)
    (fun _ : ↥(innerBonds (Pi.single · 1) (Ω 0)) ↦ levelSpacing L K ^ Fintype.card ι)
  have hf : AnalyticOnNhd ℂ (regionActionIn L N K Ω amb U) Set.univ :=
    fun A _ ↦ analyticAt_regionActionIn L N K Ω amb U A
  simpa only [Function.comp_def, hT] using
    (T.analyticAt _).comp (hf.fderiv A (Set.mem_univ A))

/-- The derivative of the actual action gradient is the source Hessian operator at zero
(YM3 L32906–32917), for any reference pair. -/
theorem hasFDerivAt_regionActionGradientIn_zero
    (J : LatticeLink (BareSite ι L N K) ι → Matrix n n ℂ) :
    HasFDerivAt (regionActionGradientIn L N K Ω amb U)
      (LinearMap.toContinuousLinearMap (pairingOperator
        (fun _ ↦ levelSpacing L K ^ Fintype.card ι)
        (backgroundSystemIn L N K Ω amb (U, J)).actionForm)) 0 := by
  change HasFDerivAt (fun A ↦ pairingDual
    (fun _ ↦ levelSpacing L K ^ Fintype.card ι)
    (fderiv ℂ (regionActionIn L N K Ω amb U) A).toLinearMap) _ 0
  obtain ⟨T, hT⟩ := exists_clm_pairingDual (n := n)
    (fun _ : ↥(innerBonds (Pi.single · 1) (Ω 0)) ↦ levelSpacing L K ^ Fintype.card ι)
  have hf : AnalyticOnNhd ℂ (regionActionIn L N K Ω amb U) Set.univ :=
    fun A _ ↦ analyticAt_regionActionIn L N K Ω amb U A
  have hd := T.comp_hasFDerivAt (hf.fderiv 0 (Set.mem_univ 0)).differentiableAt.hasFDerivAt
  have he : T.comp (fderiv ℂ (fderiv ℂ (regionActionIn L N K Ω amb U)) 0) =
      LinearMap.toContinuousLinearMap (pairingOperator
        (fun _ ↦ levelSpacing L K ^ Fintype.card ι)
        (backgroundSystemIn L N K Ω amb (U, J)).actionForm) := by
    apply ContinuousLinearMap.ext
    intro A
    rw [ContinuousLinearMap.comp_apply, hT]
    symm
    apply pairingOperator_eq_pairingDual
    exact ⟨fun A δ ↦ fderiv_fderiv_apply_comm_of_analyticAt
      (analyticAt_regionActionIn L N K Ω amb U 0) A δ⟩
  rw [he] at hd
  simpa only [Function.comp_def, hT] using hd

end Action

section Local

variable {ι n : Type*} [Fintype ι] [LinearOrder ι] [Fintype n] [DecidableEq n]
  {L N K : ℕ} [NeZero L] [NeZero N] (𝔐 : ℕ)
  (Ω : ℕ → Finset (BareSite ι L N K)) (t w : ℕ)
  [NeZero (cubeCount (towerSize L N K) w L K)]
  (Yp : Set (ι → ZMod (cubeCount (towerSize L N K) w L K)))
  (P : Pair ι n (BareSite ι L N K))

/-- The actual localized action remainder is entire (the holomorphy clause of (iii),
YM3 L26235–26240, L26744–26746, L32910–32917). No quantitative bound is assumed. -/
theorem analyticAt_localResponseMaps_actionRemainder
    (A : ↥(innerBonds (Pi.single · 1) (Ω 0)) → tracelessSubmodule n) :
    AnalyticAt ℂ (localResponseMaps 𝔐 Ω t w Yp P).actionRemainder A := by
  classical
  let T := LinearMap.toContinuousLinearMap (weightMul n (fun b ↦
    if bondPosition Ω b ∈ responseTops 𝔐 Ω t w Yp 1 then (1 : ℂ) else 0))
  let H := LinearMap.toContinuousLinearMap (pairingOperator
    (fun _ ↦ levelSpacing L K ^ Fintype.card ι)
    (backgroundSystemIn L N K Ω (responseSites Ω w Yp) P).actionForm)
  change AnalyticAt ℂ (fun A ↦ T (regionActionGradientIn L N K Ω
    (responseSites Ω w Yp) P.1 A - regionActionGradientIn L N K Ω
      (responseSites Ω w Yp) P.1 0 - H A)) A
  exact (T.analyticAt _).comp
    (((analyticAt_regionActionGradientIn L N K Ω (responseSites Ω w Yp) P.1 A).sub
      analyticAt_const).sub (H.analyticAt A))

/-- The actual localized remainder has no constant term ((iii), YM3 L26269, L32910–32917). -/
theorem localResponseMaps_actionRemainder_zero :
    (localResponseMaps 𝔐 Ω t w Yp P).actionRemainder 0 = 0 := by
  simp only [localResponseMaps, map_zero, sub_self]

/-- The actual localized remainder has no linear term ((iii), YM3 L26269,
L32910–32917), at the Hessian and pairing used by the step. -/
theorem hasFDerivAt_localResponseMaps_actionRemainder_zero :
    HasFDerivAt (localResponseMaps 𝔐 Ω t w Yp P).actionRemainder
      (0 : (↥(innerBonds (Pi.single · 1) (Ω 0)) → tracelessSubmodule n) →L[ℂ]
        ↥(innerBonds (Pi.single · 1) (Ω 0)) → tracelessSubmodule n) 0 := by
  classical
  let T := LinearMap.toContinuousLinearMap (weightMul n (fun b ↦
    if bondPosition Ω b ∈ responseTops 𝔐 Ω t w Yp 1 then (1 : ℂ) else 0))
  let H := LinearMap.toContinuousLinearMap (pairingOperator
    (fun _ ↦ levelSpacing L K ^ Fintype.card ι)
    (backgroundSystemIn L N K Ω (responseSites Ω w Yp) P).actionForm)
  change HasFDerivAt (fun A ↦ T (regionActionGradientIn L N K Ω
    (responseSites Ω w Yp) P.1 A - regionActionGradientIn L N K Ω
      (responseSites Ω w Yp) P.1 0 - H A)) 0 0
  have hd : HasFDerivAt (regionActionGradientIn L N K Ω (responseSites Ω w Yp) P.1) H 0 :=
    hasFDerivAt_regionActionGradientIn_zero L N K Ω (responseSites Ω w Yp) P.1 P.2
  have he := T.comp_hasFDerivAt ((hd.sub_const
    (regionActionGradientIn L N K Ω (responseSites Ω w Yp) P.1 0)).fun_sub H.hasFDerivAt)
  simpa only [Function.comp_def, sub_self, ContinuousLinearMap.comp_zero] using he

end Local

end LatticeGauge.LargeField
