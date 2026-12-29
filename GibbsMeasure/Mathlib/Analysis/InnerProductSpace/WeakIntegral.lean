/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.MeasureTheory.Integral.Prod

/-!
# The weak-operator integral

Let `E`, `F` be inner product spaces, `F` complete, and `A : α → E →L[𝕜] F` a family of bounded
operators on a measure space `(α, μ)`. The family is **weakly integrable**
(`ContinuousLinearMap.WeakIntegrable`) if its matrix coefficients `a ↦ ⟪x, A a y⟫` are a.e.
strongly measurable and its operator norm is dominated by an integrable function. Its
**weak-operator integral** `weakIntegral μ A` is then the bounded operator with the matrix
coefficients

`⟪x, weakIntegral μ A y⟫ = ∫ ⟪x, A a y⟫ ∂μ`,

the Riesz representation (`InnerProductSpace.toDual`) of this bounded
sesquilinear form. The Bochner integral of `A` needs `A` to be strongly measurable for the operator
norm, which fails for a unitary group of translations `t ↦ T_t`; its integrated forms
`∫ h(t) T_t dν(t)` are weak-operator integrals. When `A` is Bochner integrable the two integrals
agree (`weakIntegral_eq_integral`).

## Main definitions

* `ContinuousLinearMap.WeakIntegrable A μ`.
* `ContinuousLinearMap.weakIntegral μ A`, with junk value `0` if `A` is not weakly integrable.

## Main results

* `ContinuousLinearMap.inner_weakIntegral`: the matrix coefficients;
  `ContinuousLinearMap.eq_weakIntegral_of_inner`: they characterise the integral.
* `ContinuousLinearMap.norm_weakIntegral_le`: `‖∫ A‖ ≤ ∫ g` for an integrable bound `g`.
* `ContinuousLinearMap.weakIntegral_eq_integral`: agreement with the Bochner integral.
* `ContinuousLinearMap.comp_weakIntegral`, `ContinuousLinearMap.weakIntegral_comp`: composition
  with a fixed operator on either side; `ContinuousLinearMap.adjoint_weakIntegral`.
* `ContinuousLinearMap.weakIntegral_comp_weakIntegral`: Fubini for two weak-operator integrals
  with jointly measurable composition coefficients.
* `ContinuousLinearMap.weakIntegral_add`, `ContinuousLinearMap.weakIntegral_smul`,
  `ContinuousLinearMap.weakIntegral_dirac`, `ContinuousLinearMap.weakIntegral_map`.
-/

@[expose] public section

noncomputable section

open MeasureTheory
open scoped InnerProductSpace ComplexConjugate

namespace ContinuousLinearMap

variable {α 𝕜 E F G : Type*} [MeasurableSpace α] {μ : Measure α} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]
  [NormedAddCommGroup G] [InnerProductSpace 𝕜 G]

/-- A family of operators is **weakly integrable** if its matrix coefficients are a.e. strongly
measurable and its operator norm is dominated by an integrable function. -/
structure WeakIntegrable (A : α → E →L[𝕜] F) (μ : Measure α) : Prop where
  aestronglyMeasurable_inner (x : F) (y : E) : AEStronglyMeasurable (fun a ↦ ⟪x, A a y⟫_𝕜) μ
  exists_bound : ∃ g : α → ℝ, Integrable g μ ∧ ∀ᵐ a ∂μ, ‖A a‖ ≤ g a

variable {A B : α → E →L[𝕜] F}

theorem norm_inner_apply_le_mul (T : E →L[𝕜] F) {g : ℝ} (hg : ‖T‖ ≤ g) (x : F) (y : E) :
    ‖⟪x, T y⟫_𝕜‖ ≤ g * (‖x‖ * ‖y‖) := by
  calc ‖⟪x, T y⟫_𝕜‖ ≤ ‖x‖ * (‖T‖ * ‖y‖) :=
        (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (T.le_opNorm y) (norm_nonneg _))
    _ ≤ ‖x‖ * (g * ‖y‖) := by gcongr
    _ = g * (‖x‖ * ‖y‖) := by ring

theorem WeakIntegrable.integrable_inner (hA : WeakIntegrable A μ) (x : F) (y : E) :
    Integrable (fun a ↦ ⟪x, A a y⟫_𝕜) μ := by
  obtain ⟨g, hg, hb⟩ := hA.exists_bound
  refine (hg.mul_const (‖x‖ * ‖y‖)).mono' (hA.aestronglyMeasurable_inner x y) ?_
  filter_upwards [hb] with a ha
  exact norm_inner_apply_le_mul _ ha x y

/-- A family dominated by an integrable function with a.e. strongly measurable matrix
coefficients is weakly integrable. -/
theorem WeakIntegrable.of_bound {g : α → ℝ} (hg : Integrable g μ) (hb : ∀ᵐ a ∂μ, ‖A a‖ ≤ g a)
    (hm : ∀ x y, AEStronglyMeasurable (fun a ↦ ⟪x, A a y⟫_𝕜) μ) : WeakIntegrable A μ :=
  ⟨hm, g, hg, hb⟩

/-- A Bochner-integrable family is weakly integrable. -/
theorem WeakIntegrable.of_integrable (hA : Integrable A μ) : WeakIntegrable A μ :=
  .of_bound hA.norm (ae_of_all _ fun _ ↦ le_rfl) fun x y ↦
    ((innerSL 𝕜 x).continuous.comp (apply 𝕜 F y).continuous).comp_aestronglyMeasurable
      hA.aestronglyMeasurable

theorem WeakIntegrable.add (hA : WeakIntegrable A μ) (hB : WeakIntegrable B μ) :
    WeakIntegrable (fun a ↦ A a + B a) μ := by
  obtain ⟨g, hg, hgb⟩ := hA.exists_bound
  obtain ⟨g', hg', hgb'⟩ := hB.exists_bound
  refine .of_bound (hg.add hg') ?_ fun x y ↦ ?_
  · filter_upwards [hgb, hgb'] with a ha ha'
    exact (norm_add_le _ _).trans (add_le_add ha ha')
  · simp only [add_apply, inner_add_right]
    exact (hA.aestronglyMeasurable_inner x y).add (hB.aestronglyMeasurable_inner x y)

theorem WeakIntegrable.smul (hA : WeakIntegrable A μ) (c : 𝕜) :
    WeakIntegrable (fun a ↦ c • A a) μ := by
  obtain ⟨g, hg, hgb⟩ := hA.exists_bound
  refine .of_bound (hg.const_mul ‖c‖) ?_ fun x y ↦ ?_
  · filter_upwards [hgb] with a ha
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_left ha (norm_nonneg c)
  · simp only [smul_apply, inner_smul_right]
    exact (hA.aestronglyMeasurable_inner x y).const_mul c

theorem WeakIntegrable.comp_right (hA : WeakIntegrable A μ) (S : G →L[𝕜] E) :
    WeakIntegrable (fun a ↦ A a ∘L S) μ := by
  obtain ⟨g, hg, hgb⟩ := hA.exists_bound
  refine .of_bound (hg.mul_const ‖S‖) ?_ fun x y ↦ ?_
  · filter_upwards [hgb] with a ha
    exact (opNorm_comp_le _ _).trans (mul_le_mul_of_nonneg_right ha (norm_nonneg S))
  · exact hA.aestronglyMeasurable_inner x (S y)

variable [CompleteSpace F]

/-- The bounded sesquilinear form `(y, x) ↦ conj (∫ ⟪x, A a y⟫)` of a weakly integrable family. -/
def weakIntegralForm (hA : WeakIntegrable A μ) : E →L⋆[𝕜] F →L[𝕜] 𝕜 :=
  LinearMap.mkContinuous₂
    (LinearMap.mk₂'ₛₗ (starRingEnd 𝕜) (RingHom.id 𝕜)
      (fun y x ↦ conj (∫ a, ⟪x, A a y⟫_𝕜 ∂μ))
      (fun y₁ y₂ x ↦ by
        simp only [map_add, inner_add_right]
        rw [integral_add (hA.integrable_inner x y₁) (hA.integrable_inner x y₂), map_add])
      (fun c y x ↦ by
        simp only [map_smul, inner_smul_right, integral_const_mul, map_mul, smul_eq_mul])
      (fun y x₁ x₂ ↦ by
        simp only [inner_add_left]
        rw [integral_add (hA.integrable_inner x₁ y) (hA.integrable_inner x₂ y), map_add])
      (fun c y x ↦ by
        simp only [inner_smul_left, integral_const_mul, map_mul, RCLike.conj_conj,
          RingHom.id_apply, smul_eq_mul]))
    (∫ a, hA.exists_bound.choose a ∂μ) fun y x ↦ by
      rw [LinearMap.mk₂'ₛₗ_apply, RCLike.norm_conj]
      refine (norm_integral_le_of_norm_le (hA.exists_bound.choose_spec.1.mul_const (‖x‖ * ‖y‖))
        ?_).trans_eq ?_
      · filter_upwards [hA.exists_bound.choose_spec.2] with a ha
        exact norm_inner_apply_le_mul _ ha x y
      · rw [integral_mul_const]
        ring

open scoped Classical in
variable (μ A) in
/-- The **weak-operator integral** `∫ A a ∂μ`: the operator with the matrix coefficients
`∫ ⟪x, A a y⟫ ∂μ` (`inner_weakIntegral`), `0` if `A` is not weakly integrable. It is the Riesz
representation of `weakIntegralForm`. -/
def weakIntegral : E →L[𝕜] F :=
  if hA : WeakIntegrable A μ then
    (InnerProductSpace.toDual 𝕜 F).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
      (weakIntegralForm hA)
  else 0

/-- **The matrix coefficients of the weak-operator integral.** -/
theorem inner_weakIntegral (hA : WeakIntegrable A μ) (x : F) (y : E) :
    ⟪x, weakIntegral μ A y⟫_𝕜 = ∫ a, ⟪x, A a y⟫_𝕜 ∂μ := by
  rw [weakIntegral, dite_eq_left_of_eq_true (eq_true hA), ← inner_conj_symm]
  simp [weakIntegralForm, InnerProductSpace.toDual_symm_apply]

theorem weakIntegral_of_not (hA : ¬ WeakIntegrable A μ) : weakIntegral μ A = 0 := by
  rw [weakIntegral, dite_eq_right_of_eq_false (eq_false hA)]

/-- An operator with the matrix coefficients `∫ ⟪x, A a y⟫` is the weak-operator integral. -/
theorem eq_weakIntegral_of_inner (hA : WeakIntegrable A μ) {S : E →L[𝕜] F}
    (h : ∀ x y, ⟪x, S y⟫_𝕜 = ∫ a, ⟪x, A a y⟫_𝕜 ∂μ) : S = weakIntegral μ A :=
  ext fun y ↦ ext_inner_left 𝕜 fun x ↦ by rw [h, inner_weakIntegral hA]

/-- **The norm of a weak-operator integral** is at most the integral of a bound. -/
theorem norm_weakIntegral_le (hA : WeakIntegrable A μ) {g : α → ℝ} (hg : Integrable g μ)
    (hb : ∀ᵐ a ∂μ, ‖A a‖ ≤ g a) : ‖weakIntegral μ A‖ ≤ ∫ a, g a ∂μ := by
  have hC : 0 ≤ ∫ a, g a ∂μ :=
    integral_nonneg_of_ae (hb.mono fun a ha ↦ (norm_nonneg _).trans ha)
  refine opNorm_le_bound _ hC fun y ↦ ?_
  set S := weakIntegral μ A
  have h : ‖S y‖ ^ 2 ≤ (∫ a, g a ∂μ) * (‖S y‖ * ‖y‖) := by
    have hn : ‖S y‖ ^ 2 = ‖⟪S y, S y⟫_𝕜‖ := by
      rw [inner_self_eq_norm_sq_to_K, norm_pow, RCLike.norm_ofReal, abs_norm]
    rw [hn, inner_weakIntegral hA]
    refine (norm_integral_le_of_norm_le (hg.mul_const (‖S y‖ * ‖y‖)) ?_).trans_eq ?_
    · filter_upwards [hb] with a ha
      exact norm_inner_apply_le_mul _ ha _ _
    · rw [integral_mul_const]
  rcases (norm_nonneg (S y)).eq_or_lt with h0 | h0
  · rw [← h0]
    positivity
  · nlinarith

theorem weakIntegral_add (hA : WeakIntegrable A μ) (hB : WeakIntegrable B μ) :
    weakIntegral μ (fun a ↦ A a + B a) = weakIntegral μ A + weakIntegral μ B := by
  refine (eq_weakIntegral_of_inner (hA.add hB) fun x y ↦ ?_).symm
  simp only [add_apply, inner_add_right, inner_weakIntegral hA, inner_weakIntegral hB]
  exact (integral_add (hA.integrable_inner x y) (hB.integrable_inner x y)).symm

theorem weakIntegral_smul (hA : WeakIntegrable A μ) (c : 𝕜) :
    weakIntegral μ (fun a ↦ c • A a) = c • weakIntegral μ A := by
  refine (eq_weakIntegral_of_inner (hA.smul c) fun x y ↦ ?_).symm
  simp only [smul_apply, inner_smul_right, inner_weakIntegral hA, integral_const_mul]

/-- **A fixed operator on the right** passes under the weak-operator integral. -/
theorem weakIntegral_comp (hA : WeakIntegrable A μ) (S : G →L[𝕜] E) :
    weakIntegral μ A ∘L S = weakIntegral μ (fun a ↦ A a ∘L S) :=
  eq_weakIntegral_of_inner (hA.comp_right S) fun x y ↦ by
    rw [comp_apply, inner_weakIntegral hA]
    rfl

/-- **The weak-operator integral against a Dirac mass** is the value at the point. -/
theorem weakIntegral_dirac [MeasurableSingletonClass α] (A : α → E →L[𝕜] F) (a : α) :
    weakIntegral (Measure.dirac a) A = A a := by
  have hA : WeakIntegrable A (Measure.dirac a) :=
    ⟨fun _ _ ↦ aestronglyMeasurable_dirac, ⟨fun _ ↦ ‖A a‖, integrable_const _, by
      rw [ae_dirac_eq]
      exact Filter.eventually_pure.2 le_rfl⟩⟩
  exact (eq_weakIntegral_of_inner hA fun x y ↦ by rw [integral_dirac]).symm

/-- **The weak-operator integral against an image measure**: `∫ A d(f₊ν) = ∫ A ∘ f dν`. -/
theorem weakIntegral_map {β : Type*} [MeasurableSpace β] {ν : Measure β} {f : β → α}
    (hf : AEMeasurable f ν) (hA : WeakIntegrable A (ν.map f)) :
    weakIntegral (ν.map f) A = weakIntegral ν (fun b ↦ A (f b)) := by
  have hAf : WeakIntegrable (fun b ↦ A (f b)) ν := by
    obtain ⟨g, hg, hgb⟩ := hA.exists_bound
    exact ⟨fun x y ↦ (hA.aestronglyMeasurable_inner x y).comp_aemeasurable hf,
      ⟨g ∘ f, hg.comp_aemeasurable hf, ae_of_ae_map hf hgb⟩⟩
  exact eq_weakIntegral_of_inner hAf fun x y ↦ by
    rw [inner_weakIntegral hA, integral_map hf (hA.aestronglyMeasurable_inner x y)]

section Bochner

variable [NormedSpace ℝ F] [IsScalarTower ℝ 𝕜 F]

/-- **The weak-operator integral of a Bochner-integrable family is its Bochner integral.** -/
theorem weakIntegral_eq_integral (hA : Integrable A μ) : weakIntegral μ A = ∫ a, A a ∂μ := by
  refine (eq_weakIntegral_of_inner (.of_integrable hA) fun x y ↦ ?_).symm
  rw [integral_apply hA, ← integral_inner (hA.apply_continuousLinearMap y)]

end Bochner

variable [CompleteSpace G]

theorem WeakIntegrable.comp_left (hA : WeakIntegrable A μ) (S : F →L[𝕜] G) :
    WeakIntegrable (fun a ↦ S ∘L A a) μ := by
  obtain ⟨g, hg, hgb⟩ := hA.exists_bound
  refine .of_bound (hg.const_mul ‖S‖) ?_ fun x y ↦ ?_
  · filter_upwards [hgb] with a ha
    exact (opNorm_comp_le _ _).trans (mul_le_mul_of_nonneg_left ha (norm_nonneg S))
  · have h : (fun a ↦ ⟪x, (S ∘L A a) y⟫_𝕜) = fun a ↦ ⟪ContinuousLinearMap.adjoint S x, A a y⟫_𝕜 :=
      funext fun a ↦ (adjoint_inner_left S (A a y) x).symm
    rw [h]
    exact hA.aestronglyMeasurable_inner _ y

/-- **A fixed operator on the left** passes under the weak-operator integral. -/
theorem comp_weakIntegral (hA : WeakIntegrable A μ) (S : F →L[𝕜] G) :
    S ∘L weakIntegral μ A = weakIntegral μ (fun a ↦ S ∘L A a) :=
  eq_weakIntegral_of_inner (hA.comp_left S) fun x y ↦ by
    rw [comp_apply, ← adjoint_inner_left, inner_weakIntegral hA]
    exact integral_congr_ae (ae_of_all _ fun a ↦ adjoint_inner_left S (A a y) x)

section Prod

variable {β : Type*} [MeasurableSpace β] {ν : Measure β} [SFinite μ] [SFinite ν]
  {A' : α → F →L[𝕜] G} {B' : β → E →L[𝕜] F}

omit [CompleteSpace F] [CompleteSpace G] [SFinite μ] in
/-- Integrable bounds for two operator families multiply on a product measure. Only joint
measurability of the matrix coefficients of their composition is needed. -/
theorem WeakIntegrable.comp_prod (hA : WeakIntegrable A' μ) (hB : WeakIntegrable B' ν)
    (hm : ∀ x y, AEStronglyMeasurable (fun p : α × β ↦ ⟪x, A' p.1 (B' p.2 y)⟫_𝕜)
      (μ.prod ν)) :
    WeakIntegrable (fun p : α × β ↦ A' p.1 ∘L B' p.2) (μ.prod ν) := by
  obtain ⟨g, hg, hgb⟩ := hA.exists_bound
  obtain ⟨h, hh, hhb⟩ := hB.exists_bound
  refine .of_bound (hg.mul_prod hh) ?_ hm
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae hgb,
    Measure.quasiMeasurePreserving_snd.ae hhb] with p ha hb
  exact (opNorm_comp_le _ _).trans
    (mul_le_mul ha hb (norm_nonneg _) ((norm_nonneg _).trans ha))

/-- Fubini for composition of weak-operator integrals. Joint weak measurability suffices;
neither family needs to be measurable for the operator norm. -/
theorem weakIntegral_comp_weakIntegral (hA : WeakIntegrable A' μ)
    (hB : WeakIntegrable B' ν)
    (hm : ∀ x y, AEStronglyMeasurable (fun p : α × β ↦ ⟪x, A' p.1 (B' p.2 y)⟫_𝕜)
      (μ.prod ν)) :
    weakIntegral μ A' ∘L weakIntegral ν B' =
      weakIntegral (μ.prod ν) (fun p : α × β ↦ A' p.1 ∘L B' p.2) := by
  have hAB := hA.comp_prod hB hm
  refine eq_weakIntegral_of_inner hAB fun x y ↦ ?_
  rw [comp_apply, inner_weakIntegral hA, integral_prod _ (hAB.integrable_inner x y)]
  apply integral_congr_ae
  exact ae_of_all _ fun a ↦ by
    change ⟪x, (A' a ∘L weakIntegral ν B') y⟫_𝕜 = _
    rw [comp_weakIntegral hB, inner_weakIntegral (hB.comp_left (A' a))]

end Prod

variable [CompleteSpace E]

theorem WeakIntegrable.adjoint (hA : WeakIntegrable A μ) :
    WeakIntegrable (fun a ↦ ContinuousLinearMap.adjoint (A a)) μ := by
  obtain ⟨g, hg, hgb⟩ := hA.exists_bound
  refine .of_bound hg ?_ fun x y ↦ ?_
  · filter_upwards [hgb] with a ha
    rwa [LinearIsometryEquiv.norm_map]
  · have h : (fun a ↦ ⟪x, ContinuousLinearMap.adjoint (A a) y⟫_𝕜) =
        fun a ↦ conj ⟪y, A a x⟫_𝕜 := funext fun a ↦ by
      rw [adjoint_inner_right, inner_conj_symm]
    rw [h]
    exact RCLike.continuous_conj.comp_aestronglyMeasurable (hA.aestronglyMeasurable_inner y x)

/-- **The adjoint of a weak-operator integral** is the integral of the adjoints. -/
theorem adjoint_weakIntegral (hA : WeakIntegrable A μ) :
    ContinuousLinearMap.adjoint (weakIntegral μ A) =
      weakIntegral μ (fun a ↦ ContinuousLinearMap.adjoint (A a)) :=
  eq_weakIntegral_of_inner hA.adjoint fun x y ↦ by
    rw [adjoint_inner_right, ← inner_conj_symm, inner_weakIntegral hA, ← integral_conj]
    exact integral_congr_ae (ae_of_all _ fun a ↦ by
      simp only [adjoint_inner_right, inner_conj_symm])

end ContinuousLinearMap
