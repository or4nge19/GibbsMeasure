/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.Fourier.ProductConvolution
public import GibbsMeasure.Mathlib.MeasureTheory.Function.L2Kernel.OperatorValued

/-!
# A multiplication between two Fourier multipliers is Hilbert–Schmidt

Let `V` be a finite-dimensional real inner product space and `F` a finite-dimensional complex
inner product space. For bounded continuous operator fields `g, h : V → (F →L[ℂ] F)` and a
Schwartz operator field `a`, the sandwich `g(D) a h(D)` on `L²(V; F)`, with
`g(D) = 𝓕⁻ ∘ M_g ∘ 𝓕` (`MeasureTheory.Lp.fourierMultiplierStarAlgHom`), satisfies

  `2 ‖g(D) a h(D)‖₂² ≤ dim F · ∫ ‖𝓕 a‖² · (∫ ‖g‖⁴ + ∫ ‖h‖⁴)`

(`MeasureTheory.Lp.two_mul_eSchattenNorm_two_sq_fourierMultiplier_mul_mulL_mul_le`); in
particular it is Hilbert–Schmidt when `g, h ∈ L⁴` (`isSchatten_two_fourierMultiplier_mul_mulL_mul`).
For `g = h` the bound is `‖g(D) a g(D)‖₂² ≤ dim F ‖𝓕 a‖₂² ‖g‖₄⁴`.

The proof: conjugating by the Fourier transform does not change Schatten norms
(`ContinuousLinearMap.eSchattenNorm_conj_linearIsometryEquiv`), and the conjugate is
`M_g ∘ (· ⋆ 𝓕 a) ∘ M_h` (`MeasureTheory.Lp.fourierMultiplier_mul_mulL_mul_fourierMultiplier`,
from `MeasureTheory.Lp.fourier_mulL_eq_convolutionL`), the integral operator of the kernel
`g(p) 𝓕a(p - q) h(q)` (`MeasureTheory.Lp.coeFn_sandwichFreq`). Its Hilbert–Schmidt norm is
bounded by `MeasureTheory.eSchattenNorm_two_sq_le_of_ae_eq` and the translation-invariant
inequality `2 ∫∫ A(p - q) G(p) H(q) ≤ ∫ A (∫ G² + ∫ H²)`
(`MeasureTheory.two_mul_lintegral_lintegral_sub_mul_le`).

This is the Hilbert–Schmidt estimate for `S_M V_a S_M` with `S_M = (M + γ·∂)⁻¹`, whose symbol has
norm `(M² + |p|²)^{-1/2}` ([PR1] §2, `‖G‖_HS² ≤ ‖a‖₂²/(πM)`).

## References

* [PR1] *Positive probes and free response* (`QED3/Submanuscripts/Positive probes and free
  response (PR1)/PRM1.tex`), §2.1.

## Searches

Mathlib `d13f23b7` has no Schatten classes of Fourier multipliers or of their products with
multiplication operators (no Kato–Seiler–Simon or Birman–Solomyak inequality). The carrier's
`MeasureTheory.Lp.fourierMultiplierStarAlgHom`, `MeasureTheory.Lp.mulL`, the Schatten classes of
`Mathlib/Analysis/InnerProductSpace/SchattenClass.lean` and the operator-valued kernels of
`Mathlib/MeasureTheory/Function/L2Kernel/OperatorValued.lean` are consumed.
-/

@[expose] public section

open MeasureTheory SchwartzMap FourierTransform BoundedContinuousFunction Filter
open scoped ENNReal Convolution

namespace ContinuousLinearMap

variable {𝕜 E F : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]

/-- Conjugation by a linear isometry equivalence does not increase approximation numbers. -/
theorem approximationNumber_conj_linearIsometryEquiv_le (e : E ≃ₗᵢ[𝕜] F) (T : E →L[𝕜] E)
    (n : ℕ) :
    ((e : E →L[𝕜] F) ∘L T ∘L (e.symm : F →L[𝕜] E)).approximationNumber n ≤
      T.approximationNumber n := by
  refine (approximationNumber_comp_le_norm_mul _ _ n).trans ?_
  refine (mul_le_mul_of_nonneg_left (approximationNumber_comp_le_mul_norm _ _ n)
    (norm_nonneg _)).trans ?_
  have h1 : ‖(e : E →L[𝕜] F)‖ ≤ 1 := e.toLinearIsometry.norm_toContinuousLinearMap_le
  have h2 : ‖(e.symm : F →L[𝕜] E)‖ ≤ 1 := e.symm.toLinearIsometry.norm_toContinuousLinearMap_le
  have h0 := T.approximationNumber_nonneg n
  calc ‖(e : E →L[𝕜] F)‖ * (T.approximationNumber n * ‖(e.symm : F →L[𝕜] E)‖)
      ≤ 1 * (T.approximationNumber n * 1) := by gcongr
    _ = T.approximationNumber n := by ring

/-- Approximation numbers are invariant under conjugation by a linear isometry equivalence. -/
theorem approximationNumber_conj_linearIsometryEquiv (e : E ≃ₗᵢ[𝕜] F) (T : E →L[𝕜] E)
    (n : ℕ) :
    ((e : E →L[𝕜] F) ∘L T ∘L (e.symm : F →L[𝕜] E)).approximationNumber n =
      T.approximationNumber n := by
  refine le_antisymm (approximationNumber_conj_linearIsometryEquiv_le e T n) ?_
  have h := approximationNumber_conj_linearIsometryEquiv_le e.symm
    ((e : E →L[𝕜] F) ∘L T ∘L (e.symm : F →L[𝕜] E)) n
  have hT : ((e.symm : F →L[𝕜] E) ∘L ((e : E →L[𝕜] F) ∘L T ∘L (e.symm : F →L[𝕜] E)) ∘L
      (e.symm.symm : E →L[𝕜] F)) = T := by
    ext x
    simp
  rwa [hT] at h

/-- Schatten norms are invariant under conjugation by a linear isometry equivalence. -/
theorem eSchattenNorm_conj_linearIsometryEquiv (e : E ≃ₗᵢ[𝕜] F) (T : E →L[𝕜] E) (p : ℝ) :
    ((e : E →L[𝕜] F) ∘L T ∘L (e.symm : F →L[𝕜] E)).eSchattenNorm p = T.eSchattenNorm p := by
  simp only [eSchattenNorm, approximationNumber_conj_linearIsometryEquiv]

end ContinuousLinearMap

/-- **The arithmetic–geometric mean inequality** `2 a b ≤ a² + b²` in `ℝ≥0∞`. -/
theorem ENNReal.two_mul_mul_le_sq_add_sq (a b : ℝ≥0∞) : 2 * (a * b) ≤ a ^ 2 + b ^ 2 := by
  rcases eq_or_ne a ∞ with rfl | ha
  · rcases eq_or_ne b 0 with rfl | hb
    · simp
    · simp [ENNReal.top_pow, hb]
  rcases eq_or_ne b ∞ with rfl | hb
  · simp
  lift a to NNReal using ha
  lift b to NNReal using hb
  rw [← ENNReal.coe_ofNat, ← ENNReal.coe_mul, ← ENNReal.coe_mul, ← ENNReal.coe_pow,
    ← ENNReal.coe_pow, ← ENNReal.coe_add, ENNReal.coe_le_coe, ← NNReal.coe_le_coe]
  push_cast
  nlinarith [sq_nonneg ((a : ℝ) - b)]

namespace MeasureTheory.Lp

variable {V F : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  [CompleteSpace F]

/-- The frequency-side form of a sandwich `g(D) a h(D)`: multiplication by `h`, convolution by
`𝓕 a`, multiplication by `g`. -/
noncomputable def sandwichFreq (g h : V →ᵇ (F →L[ℂ] F)) (a : 𝓢(V, F →L[ℂ] F)) :
    Lp (α := V) F 2 →L[ℂ] Lp (α := V) F 2 :=
  mulL 2 volume g ∘L convolutionL (ContinuousLinearMap.apply ℂ F) (𝓕 (a : V → F →L[ℂ] F))
    (integrable_fourier_schwartz a) ∘L mulL 2 volume h

/-- **A sandwich of a multiplication between two Fourier multipliers** is the conjugate of its
frequency-side form by the Fourier transform. -/
theorem fourierMultiplier_mul_mulL_mul_fourierMultiplier (g h : V →ᵇ (F →L[ℂ] F))
    (a : 𝓢(V, F →L[ℂ] F)) :
    fourierMultiplierStarAlgHom F g * mulL 2 volume a.toBoundedContinuousFunction *
      fourierMultiplierStarAlgHom F h =
      ((fourierTransformₗᵢ V F).symm : Lp (α := V) F 2 →L[ℂ] Lp (α := V) F 2) ∘L
        sandwichFreq g h a ∘L
          ((fourierTransformₗᵢ V F).symm.symm : Lp (α := V) F 2 →L[ℂ] Lp (α := V) F 2) := by
  ext1 f
  simp only [mul_apply_eq_comp, ContinuousLinearMap.comp_apply, fourierMultiplierStarAlgHom_apply,
    sandwichFreq, LinearIsometryEquiv.symm_symm]
  rw [fourier_mulL_eq_convolutionL, fourier_fourierInv_eq]
  rfl

/-- **The kernel of the frequency-side sandwich**:
`(Q ψ)(p) = ∫ g(p) 𝓕a(p - q) h(q) ψ(q) dq` for almost every `p`. -/
theorem coeFn_sandwichFreq (g h : V →ᵇ (F →L[ℂ] F)) (a : 𝓢(V, F →L[ℂ] F))
    (ψ : Lp (α := V) F 2) :
    (sandwichFreq g h a ψ : V → F) =ᵐ[volume] fun p ↦
      ∫ q, (g p ∘L 𝓕 (a : V → F →L[ℂ] F) (p - q) ∘L h q) (ψ q) := by
  set â := 𝓕 (a : V → F →L[ℂ] F)
  set L := ContinuousLinearMap.apply ℂ F (E' := F)
  have hhψ : (mulL 2 volume h ψ : V → F) =ᵐ[volume] fun q ↦ h q (ψ q) := coeFn_mulL h ψ
  have hmem : MemLp (fun q ↦ h q (ψ q)) 2 volume := (Lp.memLp (mulL 2 volume h ψ)).ae_eq hhψ
  have hc : (⇑(mulL 2 volume h ψ) ⋆[L, volume] â) = ((fun q ↦ h q (ψ q)) ⋆[L, volume] â) :=
    convolution_congr L hhψ (ae_eq_refl â)
  filter_upwards [coeFn_mulL g (convolutionL L â (integrable_fourier_schwartz a)
      (mulL 2 volume h ψ)),
    coeFn_convolutionL L â (integrable_fourier_schwartz a) (mulL 2 volume h ψ),
    hmem.ae_convolutionExistsAt L (integrable_fourier_schwartz a)] with p h₁ h₂ h₃
  change (mulL 2 volume g (convolutionL L â (integrable_fourier_schwartz a)
    (mulL 2 volume h ψ)) : V → F) p = _
  rw [h₁, h₂, hc, convolution_def, ← (g p).integral_comp_comm h₃.integrable]
  rfl

/-- **The translation-invariant three-function bound**: for nonnegative measurable `A`, `G`, `H`,
`2 ∫∫ A(p - q) G(p) H(q) ≤ ∫ A (∫ G² + ∫ H²)`. -/
theorem _root_.MeasureTheory.two_mul_lintegral_lintegral_sub_mul_le {A G H : V → ℝ≥0∞}
    (hA : Measurable A) (hG : Measurable G) (hH : Measurable H) :
    2 * ∫⁻ p, ∫⁻ q, A (p - q) * (G p * H q) ≤
      (∫⁻ x, A x) * ((∫⁻ x, G x ^ 2) + ∫⁻ x, H x ^ 2) := by
  have hAs : Measurable fun z : V × V ↦ A (z.1 - z.2) := hA.comp measurable_sub
  have hAp : ∀ p, Measurable fun q ↦ A (p - q) := fun p ↦
    hA.comp (measurable_const.sub measurable_id)
  have hAq : ∀ q, Measurable fun p ↦ A (p - q) := fun q ↦
    hA.comp (measurable_id.sub measurable_const)
  calc 2 * ∫⁻ p, ∫⁻ q, A (p - q) * (G p * H q)
      = ∫⁻ p, ∫⁻ q, A (p - q) * (2 * (G p * H q)) := by
        rw [← lintegral_const_mul 2 (f := fun p ↦ ∫⁻ q, A (p - q) * (G p * H q))
          (Measurable.lintegral_prod_right
            (hAs.mul ((hG.comp measurable_fst).mul (hH.comp measurable_snd))))]
        refine lintegral_congr fun p ↦ ?_
        rw [← lintegral_const_mul 2 (f := fun q ↦ A (p - q) * (G p * H q))
          ((hAp p).mul (measurable_const.mul hH))]
        exact lintegral_congr fun q ↦ by ring
    _ ≤ ∫⁻ p, ∫⁻ q, (A (p - q) * G p ^ 2 + A (p - q) * H q ^ 2) :=
        lintegral_mono fun p ↦ lintegral_mono fun q ↦ by
          rw [← mul_add]
          gcongr
          exact ENNReal.two_mul_mul_le_sq_add_sq _ _
    _ = (∫⁻ x, A x) * ((∫⁻ x, G x ^ 2) + ∫⁻ x, H x ^ 2) := by
        have h1 : ∀ p, ∫⁻ q, (A (p - q) * G p ^ 2 + A (p - q) * H q ^ 2) =
            (∫⁻ x, A x) * G p ^ 2 + ∫⁻ q, A (p - q) * H q ^ 2 := fun p ↦ by
          rw [lintegral_add_left (f := fun q ↦ A (p - q) * G p ^ 2) ((hAp p).mul_const _),
            lintegral_mul_const _ (hAp p), lintegral_sub_left_eq_self A p]
        simp_rw [h1]
        rw [lintegral_add_left (f := fun p ↦ (∫⁻ x, A x) * G p ^ 2)
          ((hG.pow_const 2).const_mul _), lintegral_const_mul _ (hG.pow_const 2),
          lintegral_lintegral_swap ((hAs.mul ((hH.pow_const 2).comp measurable_snd)).aemeasurable),
          mul_add]
        congr 1
        rw [← lintegral_const_mul _ (hH.pow_const 2)]
        refine lintegral_congr fun q ↦ ?_
        rw [lintegral_mul_const _ (hAq q), lintegral_sub_right_eq_self A q, mul_comm]

variable [FiniteDimensional ℂ F]

/-- **A multiplication between two Fourier multipliers is Hilbert–Schmidt**: for bounded
continuous operator fields `g`, `h` with `∫ ‖g‖⁴, ∫ ‖h‖⁴ < ∞` and a Schwartz operator field `a`,
`2 ‖g(D) a h(D)‖₂² ≤ dim F ∫ ‖𝓕 a‖² (∫ ‖g‖⁴ + ∫ ‖h‖⁴)`, where `g(D) = 𝓕⁻ g 𝓕`. -/
theorem two_mul_eSchattenNorm_two_sq_fourierMultiplier_mul_mulL_mul_le
    (g h : V →ᵇ (F →L[ℂ] F)) (a : 𝓢(V, F →L[ℂ] F)) :
    2 * (fourierMultiplierStarAlgHom F g * mulL 2 volume a.toBoundedContinuousFunction *
        fourierMultiplierStarAlgHom F h).eSchattenNorm 2 ^ (2 : ℝ) ≤
      Module.finrank ℂ F * ((∫⁻ x, ‖𝓕 (a : V → F →L[ℂ] F) x‖ₑ ^ 2) *
        ((∫⁻ x, ‖g x‖ₑ ^ 4) + ∫⁻ x, ‖h x‖ₑ ^ 4)) := by
  set â := 𝓕 (a : V → F →L[ℂ] F)
  have hâc : Continuous â := by
    rw [show â = ((𝓕 a : 𝓢(V, F →L[ℂ] F)) : V → F →L[ℂ] F) from
      (SchwartzMap.fourier_coe a).symm]
    exact (𝓕 a).continuous
  set κ : V × V → F →L[ℂ] F := fun z ↦ g z.1 ∘L â (z.1 - z.2) ∘L h z.2
  have hκc : Continuous κ :=
    (g.continuous.comp continuous_fst).clm_comp
      ((hâc.comp (continuous_fst.sub continuous_snd)).clm_comp (h.continuous.comp continuous_snd))
  have hbound : 2 * ∫⁻ z, ‖κ z‖ₑ ^ 2 ∂(volume.prod volume) ≤
      (∫⁻ x, ‖â x‖ₑ ^ 2) * ((∫⁻ x, ‖g x‖ₑ ^ 4) + ∫⁻ x, ‖h x‖ₑ ^ 4) := by
    have hpt : ∀ z : V × V, ‖κ z‖ₑ ^ 2 ≤
        ‖â (z.1 - z.2)‖ₑ ^ 2 * (‖g z.1‖ₑ ^ 2 * ‖h z.2‖ₑ ^ 2) := fun z ↦ by
      have h1 : ‖κ z‖ ≤ ‖g z.1‖ * ‖â (z.1 - z.2)‖ * ‖h z.2‖ := by
        refine (ContinuousLinearMap.opNorm_comp_le (g z.1) (â (z.1 - z.2) ∘L h z.2)).trans ?_
        rw [mul_assoc]
        gcongr
        exact ContinuousLinearMap.opNorm_comp_le _ _
      have h1' : ‖κ z‖ₑ ≤ ‖g z.1‖ₑ * ‖â (z.1 - z.2)‖ₑ * ‖h z.2‖ₑ := by
        simp only [← ofReal_norm]
        rw [← ENNReal.ofReal_mul (norm_nonneg _), ← ENNReal.ofReal_mul (by positivity)]
        exact ENNReal.ofReal_le_ofReal h1
      calc ‖κ z‖ₑ ^ 2 ≤ (‖g z.1‖ₑ * ‖â (z.1 - z.2)‖ₑ * ‖h z.2‖ₑ) ^ 2 := by gcongr
        _ = _ := by ring
    have hG : Measurable fun x ↦ ‖g x‖ₑ ^ 2 := (g.continuous.enorm.measurable).pow_const 2
    have hH : Measurable fun x ↦ ‖h x‖ₑ ^ 2 := (h.continuous.enorm.measurable).pow_const 2
    have hA : Measurable fun x ↦ ‖â x‖ₑ ^ 2 := (hâc.enorm.measurable).pow_const 2
    calc 2 * ∫⁻ z, ‖κ z‖ₑ ^ 2 ∂(volume.prod volume)
        ≤ 2 * ∫⁻ z, ‖â (z.1 - z.2)‖ₑ ^ 2 * (‖g z.1‖ₑ ^ 2 * ‖h z.2‖ₑ ^ 2)
            ∂(volume.prod volume) := by gcongr with z; exact hpt z
      _ = 2 * ∫⁻ p, ∫⁻ q, ‖â (p - q)‖ₑ ^ 2 * (‖g p‖ₑ ^ 2 * ‖h q‖ₑ ^ 2) := by
          rw [lintegral_prod (fun z : V × V ↦
            ‖â (z.1 - z.2)‖ₑ ^ 2 * (‖g z.1‖ₑ ^ 2 * ‖h z.2‖ₑ ^ 2)) ((hA.comp measurable_sub).mul
            ((hG.comp measurable_fst).mul (hH.comp measurable_snd))).aemeasurable]
      _ ≤ (∫⁻ x, ‖â x‖ₑ ^ 2) * ((∫⁻ x, (‖g x‖ₑ ^ 2) ^ 2) + ∫⁻ x, (‖h x‖ₑ ^ 2) ^ 2) :=
          two_mul_lintegral_lintegral_sub_mul_le hA hG hH
      _ = _ := by simp only [← pow_mul]
  rw [fourierMultiplier_mul_mulL_mul_fourierMultiplier,
    ContinuousLinearMap.eSchattenNorm_conj_linearIsometryEquiv]
  set Q := sandwichFreq g h a
  set R := (∫⁻ x, ‖â x‖ₑ ^ 2) * ((∫⁻ x, ‖g x‖ₑ ^ 4) + ∫⁻ x, ‖h x‖ₑ ^ 4)
  by_cases hR : R = ∞
  · rcases eq_or_ne (Module.finrank ℂ F) 0 with hd | hd
    · have : Subsingleton F := Module.finrank_zero_iff.1 hd
      have hQ : Q = 0 := by
        ext1 f
        exact Lp.ext (Eventually.of_forall fun x ↦ Subsingleton.elim _ _)
      rw [hQ, (ContinuousLinearMap.eSchattenNorm_eq_zero_iff two_pos).2 rfl,
        ENNReal.zero_rpow_of_pos two_pos, mul_zero]
      exact bot_le
    · rw [hR, ENNReal.mul_top (by exact_mod_cast hd)]
      exact le_top
  have hκ2 : ∫⁻ z, ‖κ z‖ₑ ^ 2 ∂(volume.prod volume) ≠ ∞ := by
    intro htop
    rw [htop, ENNReal.mul_top two_ne_zero] at hbound
    exact hR (top_le_iff.1 hbound)
  have hκ : MemLp κ 2 (volume.prod volume) :=
    memLp_two_of_lintegral_enorm_sq_ne_top hκc.aestronglyMeasurable hκ2
  have hQ := eSchattenNorm_two_sq_le_of_ae_eq hκ (coeFn_sandwichFreq g h a)
  calc 2 * Q.eSchattenNorm 2 ^ (2 : ℝ)
      ≤ 2 * (Module.finrank ℂ F * ∫⁻ z, ‖κ z‖ₑ ^ 2 ∂(volume.prod volume)) := by gcongr
    _ = Module.finrank ℂ F * (2 * ∫⁻ z, ‖κ z‖ₑ ^ 2 ∂(volume.prod volume)) := by ring
    _ ≤ Module.finrank ℂ F * R := by gcongr

omit [FiniteDimensional ℂ F] in
/-- The Fourier transform of a Schwartz operator field is square integrable. -/
theorem lintegral_enorm_fourier_sq_ne_top (a : 𝓢(V, F →L[ℂ] F)) :
    ∫⁻ x, ‖𝓕 (a : V → F →L[ℂ] F) x‖ₑ ^ 2 ≠ ∞ := by
  rw [← SchwartzMap.fourier_coe]
  exact ((𝓕 a).memLp 2).lintegral_enorm_sq_lt_top.ne

/-- **A multiplication between two Fourier multipliers with symbols in `L⁴` is Hilbert–Schmidt.**
-/
theorem isSchatten_two_fourierMultiplier_mul_mulL_mul (g h : V →ᵇ (F →L[ℂ] F))
    (a : 𝓢(V, F →L[ℂ] F)) (hg : ∫⁻ x, ‖g x‖ₑ ^ 4 ≠ ∞) (hh : ∫⁻ x, ‖h x‖ₑ ^ 4 ≠ ∞) :
    (fourierMultiplierStarAlgHom F g * mulL 2 volume a.toBoundedContinuousFunction *
      fourierMultiplierStarAlgHom F h).IsSchatten 2 := by
  have hb := two_mul_eSchattenNorm_two_sq_fourierMultiplier_mul_mulL_mul_le g h a
  have hfin : Module.finrank ℂ F * ((∫⁻ x, ‖𝓕 (a : V → F →L[ℂ] F) x‖ₑ ^ 2) *
      ((∫⁻ x, ‖g x‖ₑ ^ 4) + ∫⁻ x, ‖h x‖ₑ ^ 4)) ≠ ∞ :=
    ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (ENNReal.mul_ne_top
      (lintegral_enorm_fourier_sq_ne_top a) (ENNReal.add_ne_top.2 ⟨hg, hh⟩))
  have h2 : (fourierMultiplierStarAlgHom F g * mulL 2 volume a.toBoundedContinuousFunction *
      fourierMultiplierStarAlgHom F h).eSchattenNorm 2 ^ (2 : ℝ) ≠ ∞ := by
    intro htop
    rw [htop, ENNReal.mul_top two_ne_zero] at hb
    exact hfin (top_le_iff.1 hb)
  exact fun ht ↦ h2 ((ENNReal.rpow_eq_top_iff_of_pos two_pos).2 ht)

end MeasureTheory.Lp
