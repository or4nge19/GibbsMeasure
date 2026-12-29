/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.Fourier.MultiplierSandwich
public import GibbsMeasure.Mathlib.MeasureTheory.Function.L2Kernel.OperatorValuedTrace
public import GibbsMeasure.Mathlib.Analysis.InnerProductSpace.Schatten.TraceClass
public import GibbsMeasure.Mathlib.Analysis.InnerProductSpace.Separable
public import Mathlib.MeasureTheory.Measure.SeparableMeasure

/-!
# The quartic trace of a Fourier multiplier times a multiplication operator

Let `V` be a finite-dimensional real inner product space, `F` a finite-dimensional complex inner
product space, `g : V →ᵇ (F →L[ℂ] F)` a bounded continuous symbol with `∫ ‖g‖⁴ < ∞`, and `A` a
Schwartz operator field with Fourier transform `Â = 𝓕 A`. For `T = g(D) A` on `L²(V; F)`, with
`g(D) = 𝓕⁻ M_g 𝓕` (`MeasureTheory.Lp.fourierMultiplierStarAlgHom`), `T⁴` is trace class
(`MeasureTheory.Lp.isSchatten_one_fourierMultiplier_mul_mulL_pow_four`) and its trace is the
momentum-space loop integral

  `tr (g(D) A)⁴ = ∫_{V⁴} tr (g(ξ₁) Â(ξ₁ - ξ₂) g(ξ₂) Â(ξ₂ - ξ₃) g(ξ₃) Â(ξ₃ - ξ₄) g(ξ₄) Â(ξ₄ - ξ₁))`

in every countable Hilbert basis
(`MeasureTheory.Lp.tsum_inner_fourierMultiplier_mul_mulL_pow_four_eq_integral`) and for the
trace `ContinuousLinearMap.trace` (`MeasureTheory.Lp.trace_fourierMultiplier_mul_mulL_pow_four`).
The integrand is integrable on `V⁴` (`MeasureTheory.Lp.integrable_comp_fourier_sub_cycle`,
`MeasureTheory.Lp.integrable_trace_comp_fourier_sub_cycle`).

The proof:
* **conjugation by the Fourier transform**: `g(D) A = 𝓕⁻ (M_g ∘ (· ⋆ Â)) 𝓕`
  (`MeasureTheory.Lp.fourierMultiplier_mul_mulL_eq_comp`, from
  `MeasureTheory.Lp.fourier_mulL_eq_convolutionL`), so `(g(D) A)⁴ = 𝓕⁻ (G C) (G C) 𝓕` with
  `C = (· ⋆ Â)` and `G = M_g C M_g` (`MeasureTheory.Lp.sandwichFreq`,
  `MeasureTheory.Lp.fourierMultiplier_mul_mulL_pow_four_eq`), and the conjugation does not change
  the trace (`ContinuousLinearMap.tsum_inner_comp_apply_comm_of_isSchatten_one`);
* **kernels**: `G` has the square-integrable kernel `g(p) Â(p - q) g(q)`
  (`MeasureTheory.Lp.coeFn_sandwichFreq`, `MeasureTheory.Lp.memLp_comp_fourier_sub_comp`), so
  `G C` has the square-integrable kernel `K(ξ, η) = ∫ g(ξ) Â(ξ - ζ) g(ζ) Â(ζ - η) dζ`
  (`MeasureTheory.ae_eq_integral_comp_sub_apply_of_ae_eq`, `MeasureTheory.memLp_integral_comp_sub`)
  and `tr (G C)² = ∫∫ tr (K(ξ₁, ξ₃) K(ξ₃, ξ₁))`
  (`MeasureTheory.tsum_inner_comp_apply_eq_integral_trace_of_ae_eq`);
* **Fubini**: the trace commutes with the integrals over `ξ₂` and `ξ₄`, and the iterated integral
  over `(ξ₁, ξ₃, ξ₂, ξ₄)` is the integral over `V⁴` after exchanging `ξ₂` and `ξ₃`. The
  integrability (`MeasureTheory.Lp.integrable_comp_fourier_sub_cycle_swap`) is the bound
  `∫∫ K̃(a, b) K̃(b, a) ≤ 2 ∫∫ K̃²` for `K̃(a, b) = ∫ ‖g a‖ ‖Â(a - c)‖ ‖g c‖ ‖Â(c - b)‖ dc`, with
  Young's inequality (`MeasureTheory.lintegral_lintegral_mul_sub_sq_le`) and
  `∫∫ (‖g p‖ ‖Â(p - q)‖ ‖g q‖)² < ∞`
  (`MeasureTheory.Lp.lintegral_lintegral_enorm_mul_fourier_sub_mul_sq_ne_top`).

The hypothesis `∫ ‖g‖⁴ < ∞` holds for the Dirac symbol `ContinuousLinearMap.diracSymbolBCF` in
three dimensions (`MeasureTheory.Lp.lintegral_enorm_diracSymbolBCF_pow_four_le`).

## Searches

Mathlib `d13f23b7` has no trace formulas for operators on `L²(V)` and no Schatten classes of
Fourier multipliers. The carrier's `Analysis/Fourier/MultiplierSandwich.lean` bounds the
Hilbert–Schmidt norm of `g(D) A h(D)` and gives the kernel of its frequency form, and
`Analysis/Distribution/DiracResolvent.lean` proves that `(S_M A)⁴` is trace class for the Dirac
symbol (`MeasureTheory.Lp.isSchatten_one_diracResolvent_mul_mulL_pow_four`); neither computes the
trace. The names introduced here were grepped in Mathlib and the carrier and are absent.
-/

@[expose] public section

open MeasureTheory SchwartzMap FourierTransform BoundedContinuousFunction Filter
open scoped ENNReal Convolution InnerProductSpace

namespace MeasureTheory.Lp

variable {V F : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  [CompleteSpace F]


/-- **A Fourier multiplier times a multiplication operator in frequency**:
`g(D) A = 𝓕⁻ ∘ (M_g ∘ (· ⋆ 𝓕 A)) ∘ 𝓕`. -/
theorem fourierMultiplier_mul_mulL_eq_comp (g : V →ᵇ (F →L[ℂ] F)) (A : 𝓢(V, F →L[ℂ] F)) :
    fourierMultiplierStarAlgHom F g * mulL 2 volume A.toBoundedContinuousFunction =
      ((fourierTransformₗᵢ V F).symm : Lp (α := V) F 2 →L[ℂ] Lp (α := V) F 2) ∘L
        (mulL 2 volume g ∘L convolutionL (ContinuousLinearMap.apply ℂ F)
          (𝓕 (A : V → F →L[ℂ] F)) (integrable_fourier_schwartz A)) ∘L
            (fourierTransformₗᵢ V F : Lp (α := V) F 2 →L[ℂ] Lp (α := V) F 2) := by
  ext1 f
  simp only [mul_apply_eq_comp, ContinuousLinearMap.comp_apply, fourierMultiplierStarAlgHom_apply]
  rw [fourier_mulL_eq_convolutionL]
  rfl

/-- `(g(D) A)⁴ = 𝓕⁻ ∘ (G C) (G C) ∘ 𝓕` with `C = (· ⋆ 𝓕 A)` and `G = M_g C M_g`
(`MeasureTheory.Lp.sandwichFreq`). -/
theorem fourierMultiplier_mul_mulL_pow_four_eq (g : V →ᵇ (F →L[ℂ] F)) (A : 𝓢(V, F →L[ℂ] F)) :
    (fourierMultiplierStarAlgHom F g * mulL 2 volume A.toBoundedContinuousFunction) ^ 4 =
      ((fourierTransformₗᵢ V F).symm :
          Lp F 2 (volume : Measure V) →L[ℂ] Lp F 2 (volume : Measure V)) ∘L
        ((sandwichFreq g g A ∘L convolutionL (μ := volume) (ContinuousLinearMap.apply ℂ F)
          (𝓕 (A : V → F →L[ℂ] F)) (integrable_fourier_schwartz A)) ∘L
          (sandwichFreq g g A ∘L convolutionL (μ := volume) (ContinuousLinearMap.apply ℂ F)
          (𝓕 (A : V → F →L[ℂ] F)) (integrable_fourier_schwartz A))) ∘L
            (fourierTransformₗᵢ V F :
              Lp F 2 (volume : Measure V) →L[ℂ] Lp F 2 (volume : Measure V)) := by
  rw [fourierMultiplier_mul_mulL_eq_comp]
  ext1 f
  simp [pow_succ, sandwichFreq]

/-- `∫∫ (‖g p‖ ‖𝓕 A (p - q)‖ ‖g q‖)² < ∞` for `g ∈ L⁴`. -/
theorem lintegral_lintegral_enorm_mul_fourier_sub_mul_sq_ne_top (g : V →ᵇ (F →L[ℂ] F))
    (hg : ∫⁻ x, ‖g x‖ₑ ^ 4 ≠ ∞) (A : 𝓢(V, F →L[ℂ] F)) :
    ∫⁻ p, ∫⁻ q, (‖g p‖ₑ * ‖𝓕 (A : V → F →L[ℂ] F) (p - q)‖ₑ * ‖g q‖ₑ) ^ 2 ≠ ∞ := by
  set Â := 𝓕 (A : V → F →L[ℂ] F)
  have hÂc : Continuous Â := by
    rw [show Â = ((𝓕 A : 𝓢(V, F →L[ℂ] F)) : V → F →L[ℂ] F) from
      (SchwartzMap.fourier_coe A).symm]
    exact (𝓕 A).continuous
  have hG : Measurable fun x ↦ ‖g x‖ₑ ^ 2 := (g.continuous.enorm.measurable).pow_const 2
  have hA : Measurable fun x ↦ ‖Â x‖ₑ ^ 2 := (hÂc.enorm.measurable).pow_const 2
  have h := two_mul_lintegral_lintegral_sub_mul_le hA hG hG
  have hfin : (∫⁻ x, ‖Â x‖ₑ ^ 2) * ((∫⁻ x, (‖g x‖ₑ ^ 2) ^ 2) + ∫⁻ x, (‖g x‖ₑ ^ 2) ^ 2) ≠ ∞ := by
    simp only [← pow_mul]
    exact ENNReal.mul_ne_top (lintegral_enorm_fourier_sq_ne_top A)
      (ENNReal.add_ne_top.2 ⟨hg, hg⟩)
  have h3 : ∫⁻ p, ∫⁻ q, ‖Â (p - q)‖ₑ ^ 2 * (‖g p‖ₑ ^ 2 * ‖g q‖ₑ ^ 2) ≠ ∞ := fun htop ↦
    hfin (top_le_iff.1 (by rw [htop, ENNReal.mul_top two_ne_zero] at h; exact h))
  refine ne_of_eq_of_ne (lintegral_congr fun p ↦ lintegral_congr fun q ↦ ?_) h3
  ring

/-- **The kernel `g(p) 𝓕 A(p - q) g(q)` of the frequency-side sandwich is square integrable**
for `g ∈ L⁴`. -/
theorem memLp_comp_fourier_sub_comp (g : V →ᵇ (F →L[ℂ] F)) (hg : ∫⁻ x, ‖g x‖ₑ ^ 4 ≠ ∞)
    (A : 𝓢(V, F →L[ℂ] F)) :
    MemLp (fun z : V × V ↦ g z.1 ∘L 𝓕 (A : V → F →L[ℂ] F) (z.1 - z.2) ∘L g z.2) 2
      (volume.prod volume) := by
  set Â := 𝓕 (A : V → F →L[ℂ] F)
  have hÂc : Continuous Â := by
    rw [show Â = ((𝓕 A : 𝓢(V, F →L[ℂ] F)) : V → F →L[ℂ] F) from
      (SchwartzMap.fourier_coe A).symm]
    exact (𝓕 A).continuous
  have hκc : Continuous fun z : V × V ↦ g z.1 ∘L Â (z.1 - z.2) ∘L g z.2 :=
    (g.continuous.comp continuous_fst).clm_comp
      ((hÂc.comp (continuous_fst.sub continuous_snd)).clm_comp (g.continuous.comp continuous_snd))
  refine memLp_two_of_lintegral_enorm_sq_ne_top hκc.aestronglyMeasurable ?_
  rw [lintegral_prod _ (hκc.enorm.measurable.pow_const 2).aemeasurable]
  refine ne_top_of_le_ne_top (lintegral_lintegral_enorm_mul_fourier_sub_mul_sq_ne_top g hg A)
    (lintegral_mono fun p ↦ lintegral_mono fun q ↦ ?_)
  gcongr
  refine (ContinuousLinearMap.opENorm_comp_le _ _).trans ?_
  rw [mul_assoc]
  gcongr
  exact ContinuousLinearMap.opENorm_comp_le _ _

/-- The operator-valued integrand of the quartic trace, with its second and third variables
exchanged, is integrable. -/
theorem integrable_comp_fourier_sub_cycle_swap (g : V →ᵇ (F →L[ℂ] F))
    (hg : ∫⁻ x, ‖g x‖ₑ ^ 4 ≠ ∞) (A : 𝓢(V, F →L[ℂ] F)) :
    Integrable (fun ξ : V × V × V × V ↦
      g ξ.1 ∘L 𝓕 (A : V → F →L[ℂ] F) (ξ.1 - ξ.2.2.1) ∘L g ξ.2.2.1 ∘L
        𝓕 (A : V → F →L[ℂ] F) (ξ.2.2.1 - ξ.2.1) ∘L g ξ.2.1 ∘L
          𝓕 (A : V → F →L[ℂ] F) (ξ.2.1 - ξ.2.2.2) ∘L g ξ.2.2.2 ∘L
            𝓕 (A : V → F →L[ℂ] F) (ξ.2.2.2 - ξ.1)) := by
  set Â := 𝓕 (A : V → F →L[ℂ] F)
  have hÂc : Continuous Â := by
    rw [show Â = ((𝓕 A : 𝓢(V, F →L[ℂ] F)) : V → F →L[ℂ] F) from
      (SchwartzMap.fourier_coe A).symm]
    exact (𝓕 A).continuous
  have hÂi : Integrable Â := integrable_fourier_schwartz A
  have hab : ∀ a c : ℝ≥0∞, a * c ≤ a ^ 2 + c ^ 2 := fun a c ↦ by
    rcases le_total a c with h | h
    · exact (mul_le_mul_left h c).trans (by rw [← sq]; exact le_add_self)
    · exact (mul_le_mul_right h a).trans (by rw [← sq]; exact le_self_add)
  have hgm : Measurable fun x ↦ ‖g x‖ₑ := g.continuous.enorm.measurable
  have hÂm : Measurable fun x ↦ ‖Â x‖ₑ := hÂc.enorm.measurable
  have h8 : ∀ X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ : F →L[ℂ] F,
      ‖X₁ ∘L X₂ ∘L X₃ ∘L X₄ ∘L X₅ ∘L X₆ ∘L X₇ ∘L X₈‖ₑ ≤
        ‖X₁‖ₑ * ‖X₂‖ₑ * ‖X₃‖ₑ * ‖X₄‖ₑ * (‖X₅‖ₑ * ‖X₆‖ₑ * ‖X₇‖ₑ * ‖X₈‖ₑ) := by
    intro X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈
    have hc := fun X Y : F →L[ℂ] F ↦ ContinuousLinearMap.opENorm_comp_le X Y
    refine ((hc _ _).trans (mul_le_mul_right ((hc _ _).trans (mul_le_mul_right
      ((hc _ _).trans (mul_le_mul_right ((hc _ _).trans (mul_le_mul_right
        ((hc _ _).trans (mul_le_mul_right ((hc _ _).trans (mul_le_mul_right
          (hc _ _) _)) _)) _)) _)) _)) _)).trans_eq ?_
    ring
  -- the kernel `∫ ‖g a‖ ‖Â (a - c)‖ ‖g c‖ ‖Â (c - b)‖ dc`
  set Kf : V → V → ℝ≥0∞ := fun a b ↦ ∫⁻ c, ‖g a‖ₑ * ‖Â (a - c)‖ₑ * ‖g c‖ₑ * ‖Â (c - b)‖ₑ
    with hKf
  have hKfm : Measurable (Function.uncurry Kf) :=
    Measurable.lintegral_prod_right' (f := fun q : (V × V) × V ↦
      ‖g q.1.1‖ₑ * ‖Â (q.1.1 - q.2)‖ₑ * ‖g q.2‖ₑ * ‖Â (q.2 - q.1.2)‖ₑ) (by fun_prop)
  have hKf2 : ∫⁻ a, ∫⁻ b, Kf a b ^ 2 ≠ ∞ := by
    refine ne_top_of_le_ne_top (ENNReal.mul_ne_top (ENNReal.pow_ne_top (n := 2) hÂi.2.ne)
      (lintegral_lintegral_enorm_mul_fourier_sub_mul_sq_ne_top g hg A)) ?_
    rw [← lintegral_const_mul'' _ (Measurable.lintegral_prod_right' (f := fun q : V × V ↦
      (‖g q.1‖ₑ * ‖Â (q.1 - q.2)‖ₑ * ‖g q.2‖ₑ) ^ 2) (by fun_prop)).aemeasurable]
    exact lintegral_mono fun a ↦ lintegral_lintegral_mul_sub_sq_le
      (a := fun c ↦ ‖g a‖ₑ * ‖Â (a - c)‖ₑ * ‖g c‖ₑ) (by fun_prop) hÂm.aemeasurable
  refine ⟨Continuous.aestronglyMeasurable (by fun_prop), ?_⟩
  refine (lintegral_mono fun ξ ↦ h8 _ _ _ _ _ _ _ _).trans_lt ?_
  rw [Measure.volume_eq_prod, lintegral_prod _ (by fun_prop)]
  calc ∫⁻ a, ∫⁻ bcd : V × V × V, ‖g (a, bcd).1‖ₑ * ‖Â ((a, bcd).1 - (a, bcd).2.2.1)‖ₑ *
          ‖g (a, bcd).2.2.1‖ₑ * ‖Â ((a, bcd).2.2.1 - (a, bcd).2.1)‖ₑ *
          (‖g (a, bcd).2.1‖ₑ * ‖Â ((a, bcd).2.1 - (a, bcd).2.2.2)‖ₑ * ‖g (a, bcd).2.2.2‖ₑ *
            ‖Â ((a, bcd).2.2.2 - (a, bcd).1)‖ₑ)
      = ∫⁻ a, ∫⁻ b, Kf a b * Kf b a := by
        refine lintegral_congr fun a ↦ ?_
        rw [Measure.volume_eq_prod, lintegral_prod _ (by fun_prop)]
        refine lintegral_congr fun b ↦ ?_
        rw [Measure.volume_eq_prod]
        exact lintegral_prod_mul (f := fun c ↦ ‖g a‖ₑ * ‖Â (a - c)‖ₑ * ‖g c‖ₑ * ‖Â (c - b)‖ₑ)
          (g := fun d ↦ ‖g b‖ₑ * ‖Â (b - d)‖ₑ * ‖g d‖ₑ * ‖Â (d - a)‖ₑ) (by fun_prop)
          (by fun_prop)
    _ ≤ ∫⁻ a, ∫⁻ b, (Kf a b ^ 2 + Kf b a ^ 2) :=
        lintegral_mono fun a ↦ lintegral_mono fun b ↦ hab _ _
    _ = (∫⁻ a, ∫⁻ b, Kf a b ^ 2) + ∫⁻ a, ∫⁻ b, Kf b a ^ 2 := by
        have hm₁ : Measurable fun a ↦ ∫⁻ b, Kf a b ^ 2 := (hKfm.pow_const 2).lintegral_prod_right'
        rw [← lintegral_add_left hm₁]
        refine lintegral_congr fun a ↦ ?_
        have hm₂ : Measurable fun b ↦ Kf a b ^ 2 :=
          (hKfm.comp (measurable_const.prodMk measurable_id)).pow_const 2
        exact lintegral_add_left hm₂ _
    _ = (∫⁻ a, ∫⁻ b, Kf a b ^ 2) + ∫⁻ a, ∫⁻ b, Kf a b ^ 2 := by
        have hm : AEMeasurable (Function.uncurry fun a b ↦ Kf b a ^ 2) (volume.prod volume) :=
          ((hKfm.comp measurable_swap).pow_const 2).aemeasurable
        rw [lintegral_lintegral_swap hm]
    _ < ∞ := ENNReal.add_lt_top.2 ⟨hKf2.lt_top, hKf2.lt_top⟩

/-- **The integrand of the quartic momentum trace is integrable** on `V⁴`:
`g(ξ₁) 𝓕A(ξ₁ - ξ₂) g(ξ₂) 𝓕A(ξ₂ - ξ₃) g(ξ₃) 𝓕A(ξ₃ - ξ₄) g(ξ₄) 𝓕A(ξ₄ - ξ₁)` for `g ∈ L⁴`. -/
theorem integrable_comp_fourier_sub_cycle (g : V →ᵇ (F →L[ℂ] F))
    (hg : ∫⁻ x, ‖g x‖ₑ ^ 4 ≠ ∞) (A : 𝓢(V, F →L[ℂ] F)) :
    Integrable (fun ξ : V × V × V × V ↦
      g ξ.1 ∘L 𝓕 (A : V → F →L[ℂ] F) (ξ.1 - ξ.2.1) ∘L g ξ.2.1 ∘L
        𝓕 (A : V → F →L[ℂ] F) (ξ.2.1 - ξ.2.2.1) ∘L g ξ.2.2.1 ∘L
          𝓕 (A : V → F →L[ℂ] F) (ξ.2.2.1 - ξ.2.2.2) ∘L g ξ.2.2.2 ∘L
            𝓕 (A : V → F →L[ℂ] F) (ξ.2.2.2 - ξ.1)) := by
  let e₃ : V × V × V ≃ᵐ V × V × V := MeasurableEquiv.prodAssoc.symm.trans
    ((MeasurableEquiv.prodCongr MeasurableEquiv.prodComm (MeasurableEquiv.refl V)).trans
      MeasurableEquiv.prodAssoc)
  let e : V × V × V × V ≃ᵐ V × V × V × V := MeasurableEquiv.prodCongr (MeasurableEquiv.refl V) e₃
  have he₃ : MeasurePreserving e₃ volume volume :=
    (measurePreserving_prodAssoc volume volume volume).comp
      ((Measure.measurePreserving_swap.prod (MeasurePreserving.id volume)).comp
        (MeasurePreserving.symm _ (measurePreserving_prodAssoc volume volume volume)))
  have he : MeasurePreserving e volume volume := (MeasurePreserving.id volume).prod he₃
  exact (he.integrable_comp_emb e.measurableEmbedding).2
    (integrable_comp_fourier_sub_cycle_swap g hg A)

variable [FiniteDimensional ℂ F]

/-- The trace of the integrand of the quartic momentum trace is integrable on `V⁴`. -/
theorem integrable_trace_comp_fourier_sub_cycle (g : V →ᵇ (F →L[ℂ] F))
    (hg : ∫⁻ x, ‖g x‖ₑ ^ 4 ≠ ∞) (A : 𝓢(V, F →L[ℂ] F)) :
    Integrable (fun ξ : V × V × V × V ↦ LinearMap.trace ℂ F
      (g ξ.1 ∘L 𝓕 (A : V → F →L[ℂ] F) (ξ.1 - ξ.2.1) ∘L g ξ.2.1 ∘L
        𝓕 (A : V → F →L[ℂ] F) (ξ.2.1 - ξ.2.2.1) ∘L g ξ.2.2.1 ∘L
          𝓕 (A : V → F →L[ℂ] F) (ξ.2.2.1 - ξ.2.2.2) ∘L g ξ.2.2.2 ∘L
            𝓕 (A : V → F →L[ℂ] F) (ξ.2.2.2 - ξ.1))) :=
  (LinearMap.toContinuousLinearMap
    ((LinearMap.trace ℂ F) ∘ₗ ContinuousLinearMap.coeLM ℂ)).integrable_comp
      (integrable_comp_fourier_sub_cycle g hg A)

/-- **`(g(D) A)⁴` is trace class** for `g ∈ L⁴`: `(g(D) A)⁴ = (g(D) A g(D) A)²` and
`g(D) A g(D)` is Hilbert–Schmidt. -/
theorem isSchatten_one_fourierMultiplier_mul_mulL_pow_four (g : V →ᵇ (F →L[ℂ] F))
    (hg : ∫⁻ x, ‖g x‖ₑ ^ 4 ≠ ∞) (A : 𝓢(V, F →L[ℂ] F)) :
    ((fourierMultiplierStarAlgHom F g * mulL 2 volume A.toBoundedContinuousFunction) ^ 4).IsSchatten
      1 := by
  have hG := (isSchatten_two_fourierMultiplier_mul_mulL_mul g g A hg hg).comp_right two_pos
    (mulL 2 volume A.toBoundedContinuousFunction)
  have h4 : (fourierMultiplierStarAlgHom F g * mulL 2 volume A.toBoundedContinuousFunction) ^ 4 =
      (fourierMultiplierStarAlgHom F g * mulL 2 volume A.toBoundedContinuousFunction *
          fourierMultiplierStarAlgHom F g * mulL 2 volume A.toBoundedContinuousFunction) *
        (fourierMultiplierStarAlgHom F g * mulL 2 volume A.toBoundedContinuousFunction *
          fourierMultiplierStarAlgHom F g * mulL 2 volume A.toBoundedContinuousFunction) := by
    noncomm_ring
  rw [h4, ContinuousLinearMap.mul_def]
  exact hG.comp Real.HolderConjugate.two_two hG

/-- **The quartic momentum trace formula**: for `g ∈ L⁴` and a Schwartz operator field `A`, in
every countable Hilbert basis of `L²(V; F)`,
`tr (g(D) A)⁴ = ∫_{V⁴} tr (g(ξ₁) Â(ξ₁ - ξ₂) g(ξ₂) Â(ξ₂ - ξ₃) g(ξ₃) Â(ξ₃ - ξ₄) g(ξ₄) Â(ξ₄ - ξ₁))`
with `Â = 𝓕 A`. -/
theorem tsum_inner_fourierMultiplier_mul_mulL_pow_four_eq_integral (g : V →ᵇ (F →L[ℂ] F))
    (hg : ∫⁻ x, ‖g x‖ₑ ^ 4 ≠ ∞) (A : 𝓢(V, F →L[ℂ] F)) {ι : Type*} [Countable ι]
    (b : HilbertBasis ι ℂ (Lp F 2 (volume : Measure V))) :
    ∑' i,
      ⟪b i, ((fourierMultiplierStarAlgHom F g * mulL 2 volume A.toBoundedContinuousFunction) ^ 4)
      (b i)⟫_ℂ =
      ∫ ξ : V × V × V × V, LinearMap.trace ℂ F
        (g ξ.1 ∘L 𝓕 (A : V → F →L[ℂ] F) (ξ.1 - ξ.2.1) ∘L g ξ.2.1 ∘L
          𝓕 (A : V → F →L[ℂ] F) (ξ.2.1 - ξ.2.2.1) ∘L g ξ.2.2.1 ∘L
            𝓕 (A : V → F →L[ℂ] F) (ξ.2.2.1 - ξ.2.2.2) ∘L g ξ.2.2.2 ∘L
              𝓕 (A : V → F →L[ℂ] F) (ξ.2.2.2 - ξ.1)) := by
  have hint := integrable_comp_fourier_sub_cycle_swap g hg A
  set Â := 𝓕 (A : V → F →L[ℂ] F) with hÂ
  have hÂc : Continuous Â := by
    rw [hÂ, ← SchwartzMap.fourier_coe]
    exact (𝓕 A).continuous
  have hÂi : Integrable Â := integrable_fourier_schwartz A
  obtain ⟨M, hM0, hM⟩ : ∃ M, 0 ≤ M ∧ ∀ t, ‖Â t‖ ≤ M := ⟨_, norm_nonneg _, fun t ↦ by
    have h := (𝓕 A).toBoundedContinuousFunction.norm_coe_le_norm t
    rwa [SchwartzMap.toBoundedContinuousFunction_apply, SchwartzMap.fourier_coe] at h⟩
  set U : Lp F 2 (volume : Measure V) →L[ℂ] Lp F 2 (volume : Measure V) :=
    (fourierTransformₗᵢ V F : Lp F 2 (volume : Measure V) →L[ℂ] Lp F 2 (volume : Measure V))
    with hU
  set U' : Lp F 2 (volume : Measure V) →L[ℂ] Lp F 2 (volume : Measure V) :=
    ((fourierTransformₗᵢ V F).symm :
      Lp F 2 (volume : Measure V) →L[ℂ] Lp F 2 (volume : Measure V)) with hU'
  set C := convolutionL (μ := volume) (ContinuousLinearMap.apply ℂ F) Â
    (integrable_fourier_schwartz A) with hC
  set Gs := sandwichFreq g g A with hGs
  set kG : V × V → F →L[ℂ] F := fun z ↦ g z.1 ∘L Â (z.1 - z.2) ∘L g z.2 with hkG
  have hkGm : MemLp kG 2 (volume.prod volume) := memLp_comp_fourier_sub_comp g hg A
  have hkGc : Continuous kG := (g.continuous.comp continuous_fst).clm_comp
    ((hÂc.comp (continuous_fst.sub continuous_snd)).clm_comp (g.continuous.comp continuous_snd))
  set K : V × V → F →L[ℂ] F := fun p ↦ ∫ ζ, kG (p.1, ζ) ∘L Â (ζ - p.2) with hK
  have hKm : MemLp K 2 (volume.prod volume) := memLp_integral_comp_sub hkGm hÂi
  have hKT : ∀ ψ : Lp F 2 (volume : Measure V),
      ((Gs ∘L C) ψ : V → F) =ᵐ[volume] fun y ↦ ∫ x, K (y, x) (ψ x) :=
    ae_eq_integral_comp_sub_apply_of_ae_eq hkGm (coeFn_sandwichFreq g g A) hÂi
  have hGC : (Gs ∘L C).IsSchatten 2 := isSchatten_two_of_ae_eq hKm hKT
  have hX : ((Gs ∘L C) ∘L (Gs ∘L C)).IsSchatten 1 := hGC.comp Real.HolderConjugate.two_two hGC
  have htr : ∑' i,
      ⟪b i, ((fourierMultiplierStarAlgHom F g * mulL 2 volume A.toBoundedContinuousFunction)
      ^ 4) (b i)⟫_ℂ = ∑' i, ⟪b i, ((Gs ∘L C) ∘L (Gs ∘L C)) (b i)⟫_ℂ := by
    rw [fourierMultiplier_mul_mulL_pow_four_eq]
    have hc := ContinuousLinearMap.tsum_inner_comp_apply_comm_of_isSchatten_one
      (hX.comp_right one_pos U) U' b b
    have hUU : (((Gs ∘L C) ∘L (Gs ∘L C)) ∘L U) ∘L U' = (Gs ∘L C) ∘L (Gs ∘L C) := by
      ext1 f
      simp [hU, hU']
    rw [hUU] at hc
    exact hc
  rw [htr, tsum_inner_comp_apply_eq_integral_trace_of_ae_eq hKm hKm hKT hKT b]
  -- the trace of the composed kernels as a double integral
  set trL : (F →L[ℂ] F) →L[ℂ] ℂ :=
    LinearMap.toContinuousLinearMap ((LinearMap.trace ℂ F) ∘ₗ ContinuousLinearMap.coeLM ℂ)
    with htrL
  have hPint : ∀ y x, Integrable (fun ζ ↦ kG (y, ζ) ∘L Â (ζ - x)) := fun y x ↦ by
    refine Integrable.mono' ((hÂi.norm.comp_sub_left y).const_mul (‖g‖ * ‖g‖ * M))
      ((hkGc.comp (continuous_const.prodMk continuous_id)).clm_comp
        (hÂc.comp (continuous_id.sub continuous_const))).aestronglyMeasurable
      (ae_of_all _ fun ζ ↦ ?_)
    have hky : kG (y, ζ) = g y ∘L Â (y - ζ) ∘L g ζ := rfl
    calc ‖kG (y, ζ) ∘L Â (ζ - x)‖ ≤ ‖kG (y, ζ)‖ * ‖Â (ζ - x)‖ :=
          ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ ‖g y‖ * (‖Â (y - ζ)‖ * ‖g ζ‖) * M := by
          rw [hky]
          gcongr
          · exact (ContinuousLinearMap.opNorm_comp_le _ _).trans (by
              gcongr
              exact ContinuousLinearMap.opNorm_comp_le _ _)
          · exact hM _
      _ ≤ ‖g‖ * (‖Â (y - ζ)‖ * ‖g‖) * M := by
          gcongr
          · exact g.norm_coe_le_norm y
          · exact g.norm_coe_le_norm ζ
      _ = ‖g‖ * ‖g‖ * M * ‖Â (y - ζ)‖ := by ring
  have hpt : ∀ y x, LinearMap.trace ℂ F (K (y, x) ∘L K (x, y)) =
      ∫ ζ, ∫ ζ', LinearMap.trace ℂ F ((kG (y, ζ) ∘L Â (ζ - x)) ∘L (kG (x, ζ') ∘L Â (ζ' - y))) := by
    intro y x
    have h1 : LinearMap.trace ℂ F (K (y, x) ∘L K (x, y)) =
        (trL.comp ((ContinuousLinearMap.compL ℂ F F F).flip (K (x, y))))
          (∫ ζ, kG (y, ζ) ∘L Â (ζ - x)) := rfl
    rw [h1, ← ContinuousLinearMap.integral_comp_comm _ (hPint y x)]
    refine integral_congr_ae (ae_of_all _ fun ζ ↦ ?_)
    have h2 : (trL.comp ((ContinuousLinearMap.compL ℂ F F F).flip (K (x, y))))
        (kG (y, ζ) ∘L Â (ζ - x)) =
        (trL.comp (ContinuousLinearMap.compL ℂ F F F (kG (y, ζ) ∘L Â (ζ - x))))
          (∫ ζ', kG (x, ζ') ∘L Â (ζ' - y)) := rfl
    dsimp only
    rw [h2, ← ContinuousLinearMap.integral_comp_comm _ (hPint x y)]
    rfl
  refine (integral_congr_ae (ae_of_all _ fun y ↦ integral_congr_ae (ae_of_all _ fun x ↦
    hpt y x))).trans ?_
  -- the integrand on `V⁴` with its second and third variables exchanged
  set Θ' : V × V × V × V → ℂ := fun ξ ↦ LinearMap.trace ℂ F
    (g ξ.1 ∘L Â (ξ.1 - ξ.2.2.1) ∘L g ξ.2.2.1 ∘L Â (ξ.2.2.1 - ξ.2.1) ∘L g ξ.2.1 ∘L
      Â (ξ.2.1 - ξ.2.2.2) ∘L g ξ.2.2.2 ∘L Â (ξ.2.2.2 - ξ.1)) with hΘ'
  have hΘ'i : Integrable Θ' := trL.integrable_comp hint
  have hfub : ∫ ξ, Θ' ξ = ∫ a, ∫ b, ∫ c, ∫ d, Θ' (a, b, c, d) := by
    have hf := hΘ'i
    rw [Measure.volume_eq_prod] at hf ⊢
    rw [integral_prod _ hf]
    refine integral_congr_ae ?_
    filter_upwards [hf.prod_right_ae] with a ha
    rw [Measure.volume_eq_prod] at ha ⊢
    rw [integral_prod _ ha]
    refine integral_congr_ae ?_
    filter_upwards [ha.prod_right_ae] with b hb
    rw [Measure.volume_eq_prod] at hb ⊢
    exact integral_prod _ hb
  let e₃ : V × V × V ≃ᵐ V × V × V := MeasurableEquiv.prodAssoc.symm.trans
    ((MeasurableEquiv.prodCongr MeasurableEquiv.prodComm (MeasurableEquiv.refl V)).trans
      MeasurableEquiv.prodAssoc)
  let e : V × V × V × V ≃ᵐ V × V × V × V := MeasurableEquiv.prodCongr (MeasurableEquiv.refl V) e₃
  have he₃ : MeasurePreserving e₃ volume volume :=
    (measurePreserving_prodAssoc volume volume volume).comp
      ((Measure.measurePreserving_swap.prod (MeasurePreserving.id volume)).comp
        (MeasurePreserving.symm _ (measurePreserving_prodAssoc volume volume volume)))
  have he : MeasurePreserving e volume volume := (MeasurePreserving.id volume).prod he₃
  have hσ : ∫ ξ, Θ' ξ = ∫ ξ : V × V × V × V, LinearMap.trace ℂ F
      (g ξ.1 ∘L Â (ξ.1 - ξ.2.1) ∘L g ξ.2.1 ∘L Â (ξ.2.1 - ξ.2.2.1) ∘L g ξ.2.2.1 ∘L
        Â (ξ.2.2.1 - ξ.2.2.2) ∘L g ξ.2.2.2 ∘L Â (ξ.2.2.2 - ξ.1)) := by
    rw [← he.integral_comp' Θ']
    rfl
  rw [← hσ, hfub]
  rfl

/-- **The quartic momentum trace formula** for the trace `ContinuousLinearMap.trace`
(`L²(V; F)` is separable, so it has a countable Hilbert basis). -/
theorem trace_fourierMultiplier_mul_mulL_pow_four (g : V →ᵇ (F →L[ℂ] F))
    (hg : ∫⁻ x, ‖g x‖ₑ ^ 4 ≠ ∞) (A : 𝓢(V, F →L[ℂ] F)) :
    ((fourierMultiplierStarAlgHom F g * mulL 2 volume A.toBoundedContinuousFunction) ^ 4).trace =
      ∫ ξ : V × V × V × V, LinearMap.trace ℂ F
        (g ξ.1 ∘L 𝓕 (A : V → F →L[ℂ] F) (ξ.1 - ξ.2.1) ∘L g ξ.2.1 ∘L
          𝓕 (A : V → F →L[ℂ] F) (ξ.2.1 - ξ.2.2.1) ∘L g ξ.2.2.1 ∘L
            𝓕 (A : V → F →L[ℂ] F) (ξ.2.2.1 - ξ.2.2.2) ∘L g ξ.2.2.2 ∘L
              𝓕 (A : V → F →L[ℂ] F) (ξ.2.2.2 - ξ.1)) := by
  have : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨ENNReal.ofNat_ne_top⟩
  have : ProperSpace F := FiniteDimensional.proper ℂ F
  obtain ⟨w, hw, ⟨b⟩⟩ := exists_countable_hilbertBasis ℂ (Lp F 2 (volume : Measure V))
  rw [ContinuousLinearMap.trace_eq_traceOfBasis_of_isSchatten_one
    (isSchatten_one_fourierMultiplier_mul_mulL_pow_four g hg A) b]
  exact tsum_inner_fourierMultiplier_mul_mulL_pow_four_eq_integral g hg A b

end MeasureTheory.Lp
