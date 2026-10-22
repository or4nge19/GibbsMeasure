/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Analysis.Convolution
public import GibbsMeasure.Mathlib.MeasureTheory.Function.L2Kernel.OperatorValued
public import Mathlib.MeasureTheory.Group.LIntegral

/-!
# Young's inequality `L² ⋆ L¹ ⊆ L²` and the convolution operator on `L²`

On a group with an invariant measure (`μ.IsAddLeftInvariant`, `μ.IsNegInvariant`), for a
continuous bilinear `L`:

* **Young's inequality** (`MeasureTheory.lintegral_enorm_convolution_sq_le`):
  `∫ ‖f ⋆[L] g‖² ≤ ‖L‖² (∫ ‖g‖)² ∫ ‖f‖²`, from the weighted Cauchy–Schwarz inequality
  `(∫ a b)² ≤ (∫ a) (∫ a b²)` (`ENNReal.lintegral_mul_sq_le`) at each point and Tonelli;
* for `f ∈ L²` and `g` integrable, `f ⋆[L] g` exists almost everywhere
  (`MeasureTheory.MemLp.ae_convolutionExistsAt`) and is in `L²`
  (`MeasureTheory.MemLp.convolution_integrable`);
* **the convolution operator** `MeasureTheory.Lp.convolutionL L g hg : L²(E) →L L²(F)`,
  `f ↦ f ⋆[L] g` (`MeasureTheory.Lp.coeFn_convolutionL`), of norm at most `‖L‖ ‖g‖₁`
  (`MeasureTheory.Lp.norm_convolutionL_le`).

## Searches

Mathlib `d13f23b7` (`Mathlib/Analysis/Convolution.lean`) has the pointwise Hölder bound
`MeasureTheory.enorm_convolution_le` (`L^p ⋆ L^q ⊆ L^∞`), `Integrable.integrable_convolution`
(`L¹ ⋆ L¹ ⊆ L¹`) and the linearity lemmas `ConvolutionExistsAt.add_distrib`, `smul_convolution`,
`convolution_congr`; it has no `L² ⋆ L¹ ⊆ L²` (`grep -i young`: the scalar Young inequality only)
and no convolution operator on `L^p`.
-/

@[expose] public section

open MeasureTheory Measure Filter
open scoped Convolution ENNReal


/-- **Weighted Cauchy–Schwarz**: `(∫ a b)² ≤ (∫ a) (∫ a b²)`, in `ℝ≥0∞`. -/
theorem ENNReal.lintegral_mul_sq_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {a b : α → ℝ≥0∞} (ha : AEMeasurable a μ) (hb : AEMeasurable b μ) :
    (∫⁻ x, a x * b x ∂μ) ^ 2 ≤ (∫⁻ x, a x ∂μ) * ∫⁻ x, a x * b x ^ 2 ∂μ := by
  have hsplit : ∀ x, a x * b x = a x ^ (1 / 2 : ℝ) * (a x ^ (1 / 2 : ℝ) * b x) := fun x ↦ by
    rw [← mul_assoc, ← ENNReal.rpow_add_of_nonneg _ _ (by norm_num) (by norm_num)]
    norm_num
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq μ Real.HolderConjugate.two_two
    (f := fun x ↦ a x ^ (1 / 2 : ℝ)) (g := fun x ↦ a x ^ (1 / 2 : ℝ) * b x)
    (ha.pow_const _) ((ha.pow_const _).mul hb)
  simp only [Pi.mul_apply] at h
  have h1 : ∀ x, (a x ^ (1 / 2 : ℝ)) ^ (2 : ℝ) = a x := fun x ↦ by
    rw [← ENNReal.rpow_mul]
    norm_num
  have h2 : ∀ x, (a x ^ (1 / 2 : ℝ) * b x) ^ (2 : ℝ) = a x * b x ^ 2 := fun x ↦ by
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), h1, ENNReal.rpow_two]
  simp only [h1, h2, ← hsplit] at h
  calc (∫⁻ x, a x * b x ∂μ) ^ 2
      ≤ ((∫⁻ x, a x ∂μ) ^ (1 / 2 : ℝ) * (∫⁻ x, a x * b x ^ 2 ∂μ) ^ (1 / 2 : ℝ)) ^ 2 :=
        pow_le_pow_left' h 2
    _ = (∫⁻ x, a x ∂μ) * ∫⁻ x, a x * b x ^ 2 ∂μ := by
        rw [mul_pow, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul, ← ENNReal.rpow_natCast
          ((∫⁻ x, a x * b x ^ 2 ∂μ) ^ _), ← ENNReal.rpow_mul]
        norm_num

namespace MeasureTheory

variable {G 𝕜 E E' F : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E]
  [NormedSpace 𝕜 E] [NormedAddCommGroup E'] [NormedSpace 𝕜 E'] [NormedAddCommGroup F]
  [NormedSpace 𝕜 F] [NormedSpace ℝ F]
  [AddCommGroup G] [MeasurableSpace G] [MeasurableAdd₂ G] [MeasurableNeg G] {μ : Measure G}
  [SFinite μ] [μ.IsAddLeftInvariant] [μ.IsNegInvariant] (L : E →L[𝕜] E' →L[𝕜] F)

/-- **Young's inequality for `L¹ ⋆ L² ⊆ L²`**: `∫ ‖f ⋆ g‖² ≤ ‖L‖² (∫ ‖g‖)² ∫ ‖f‖²`. -/
theorem lintegral_enorm_convolution_sq_le {f : G → E} {g : G → E'}
    (hf : AEStronglyMeasurable f μ) (hg : AEStronglyMeasurable g μ) :
    ∫⁻ x, ‖(f ⋆[L, μ] g) x‖ₑ ^ 2 ∂μ ≤
      ‖L‖ₑ ^ 2 * (∫⁻ x, ‖g x‖ₑ ∂μ) ^ 2 * ∫⁻ x, ‖f x‖ₑ ^ 2 ∂μ := by
  set C := ∫⁻ x, ‖g x‖ₑ ∂μ
  have hgs : AEMeasurable (fun p : G × G ↦ ‖g (p.1 - p.2)‖ₑ) (μ.prod μ) :=
    (hg.enorm.comp_quasiMeasurePreserving (quasiMeasurePreserving_sub_of_right_invariant μ μ))
  have hpt : ∀ x, ‖(f ⋆[L, μ] g) x‖ₑ ^ 2 ≤
      ‖L‖ₑ ^ 2 * (C * ∫⁻ t, ‖g (x - t)‖ₑ * ‖f t‖ₑ ^ 2 ∂μ) := by
    intro x
    have h1 : ‖(f ⋆[L, μ] g) x‖ₑ ≤ ‖L‖ₑ * ∫⁻ t, ‖g (x - t)‖ₑ * ‖f t‖ₑ ∂μ := by
      rw [convolution_def, ← lintegral_const_mul' _ _ enorm_ne_top]
      refine (enorm_integral_le_lintegral_enorm _).trans (lintegral_mono fun t ↦ ?_)
      refine (L.le_opENorm₂ (f t) (g (x - t))).trans_eq ?_
      ring
    have hgx : AEMeasurable (fun t ↦ ‖g (x - t)‖ₑ) μ :=
      hg.enorm.comp_quasiMeasurePreserving (quasiMeasurePreserving_sub_left μ x)
    have h2 := ENNReal.lintegral_mul_sq_le hgx hf.enorm
    rw [lintegral_sub_left_eq_self (fun t ↦ ‖g t‖ₑ) x] at h2
    calc ‖(f ⋆[L, μ] g) x‖ₑ ^ 2 ≤ (‖L‖ₑ * ∫⁻ t, ‖g (x - t)‖ₑ * ‖f t‖ₑ ∂μ) ^ 2 :=
          pow_le_pow_left' h1 2
      _ ≤ ‖L‖ₑ ^ 2 * (C * ∫⁻ t, ‖g (x - t)‖ₑ * ‖f t‖ₑ ^ 2 ∂μ) := by
          rw [mul_pow]
          gcongr
  have hprod : AEMeasurable (fun p : G × G ↦ ‖g (p.1 - p.2)‖ₑ * ‖f p.2‖ₑ ^ 2) (μ.prod μ) :=
    hgs.mul ((hf.enorm.pow_const 2).comp_snd)
  have hh : AEMeasurable (fun x ↦ ∫⁻ t, ‖g (x - t)‖ₑ * ‖f t‖ₑ ^ 2 ∂μ) μ :=
    hprod.lintegral_prod_right'
  have hswap : ∫⁻ x, ∫⁻ t, ‖g (x - t)‖ₑ * ‖f t‖ₑ ^ 2 ∂μ ∂μ = C * ∫⁻ t, ‖f t‖ₑ ^ 2 ∂μ := by
    rw [lintegral_lintegral_swap hprod]
    have : ∀ t, ∫⁻ x, ‖g (x - t)‖ₑ * ‖f t‖ₑ ^ 2 ∂μ = C * ‖f t‖ₑ ^ 2 := fun t ↦ by
      rw [lintegral_mul_const' _ _ (ENNReal.pow_ne_top enorm_ne_top),
        lintegral_sub_right_eq_self (fun x ↦ ‖g x‖ₑ) t]
    simp_rw [this]
    rw [lintegral_const_mul'' _ (hf.enorm.pow_const 2)]
  calc ∫⁻ x, ‖(f ⋆[L, μ] g) x‖ₑ ^ 2 ∂μ
      ≤ ∫⁻ x, ‖L‖ₑ ^ 2 * (C * ∫⁻ t, ‖g (x - t)‖ₑ * ‖f t‖ₑ ^ 2 ∂μ) ∂μ := lintegral_mono hpt
    _ = ‖L‖ₑ ^ 2 * (C * ∫⁻ x, ∫⁻ t, ‖g (x - t)‖ₑ * ‖f t‖ₑ ^ 2 ∂μ ∂μ) := by
        rw [lintegral_const_mul'' _ (hh.const_mul C), lintegral_const_mul'' _ hh]
    _ = ‖L‖ₑ ^ 2 * C ^ 2 * ∫⁻ x, ‖f x‖ₑ ^ 2 ∂μ := by
        rw [hswap]
        ring


omit [μ.IsNegInvariant] in
theorem AEStronglyMeasurable.convolution_of_integrand {f : G → E} {g : G → E'}
    (hf : AEStronglyMeasurable f μ) (hg : AEStronglyMeasurable g μ) :
    AEStronglyMeasurable (f ⋆[L, μ] g) μ :=
  (hf.convolution_integrand L hg).integral_prod_right'

/-- **Young's inequality**: the convolution of an `L²` function with an integrable function is in
`L²`. -/
theorem MemLp.convolution_integrable {f : G → E} {g : G → E'} (hf : MemLp f 2 μ)
    (hg : Integrable g μ) : MemLp (f ⋆[L, μ] g) 2 μ := by
  have hbound := lintegral_enorm_convolution_sq_le L hf.aestronglyMeasurable
    hg.aestronglyMeasurable
  have hfin : ‖L‖ₑ ^ 2 * (∫⁻ x, ‖g x‖ₑ ∂μ) ^ 2 * ∫⁻ x, ‖f x‖ₑ ^ 2 ∂μ ≠ ∞ :=
    ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.pow_ne_top enorm_ne_top)
      (ENNReal.pow_ne_top hg.2.ne)) (hf.lintegral_enorm_sq_lt_top).ne
  exact memLp_two_of_lintegral_enorm_sq_ne_top
    (hf.aestronglyMeasurable.convolution_of_integrand L hg.aestronglyMeasurable)
    (ne_top_of_le_ne_top hfin hbound)

omit [NormedSpace ℝ F] in
/-- The convolution of an `L²` function with an integrable function exists almost everywhere. -/
theorem MemLp.ae_convolutionExistsAt {f : G → E} {g : G → E'} (hf : MemLp f 2 μ)
    (hg : Integrable g μ) : ∀ᵐ x ∂μ, ConvolutionExistsAt f g x L μ := by
  set C := ∫⁻ x, ‖g x‖ₑ ∂μ
  have hgs : AEMeasurable (fun p : G × G ↦ ‖g (p.1 - p.2)‖ₑ) (μ.prod μ) :=
    (hg.aestronglyMeasurable.enorm.comp_quasiMeasurePreserving
      (quasiMeasurePreserving_sub_of_right_invariant μ μ))
  have hprod : AEMeasurable (fun p : G × G ↦ ‖g (p.1 - p.2)‖ₑ * ‖f p.2‖ₑ ^ 2) (μ.prod μ) :=
    hgs.mul ((hf.aestronglyMeasurable.enorm.pow_const 2).comp_snd)
  have hh : ∫⁻ x, ∫⁻ t, ‖g (x - t)‖ₑ * ‖f t‖ₑ ^ 2 ∂μ ∂μ ≠ ∞ := by
    rw [lintegral_lintegral_swap hprod]
    have : ∀ t, ∫⁻ x, ‖g (x - t)‖ₑ * ‖f t‖ₑ ^ 2 ∂μ = C * ‖f t‖ₑ ^ 2 := fun t ↦ by
      rw [lintegral_mul_const' _ _ (ENNReal.pow_ne_top enorm_ne_top),
        lintegral_sub_right_eq_self (fun x ↦ ‖g x‖ₑ) t]
    simp_rw [this]
    rw [lintegral_const_mul'' _ (hf.aestronglyMeasurable.enorm.pow_const 2)]
    exact ENNReal.mul_ne_top hg.2.ne hf.lintegral_enorm_sq_lt_top.ne
  filter_upwards [ae_lt_top' hprod.lintegral_prod_right' hh] with x hx
  have hgx : AEMeasurable (fun t ↦ ‖g (x - t)‖ₑ) μ :=
    hg.aestronglyMeasurable.enorm.comp_quasiMeasurePreserving (quasiMeasurePreserving_sub_left μ x)
  have hcs := ENNReal.lintegral_mul_sq_le hgx hf.aestronglyMeasurable.enorm
  rw [lintegral_sub_left_eq_self (fun t ↦ ‖g t‖ₑ) x] at hcs
  have hA : ∫⁻ t, ‖g (x - t)‖ₑ * ‖f t‖ₑ ∂μ < ∞ := by
    have h2 : (∫⁻ t, ‖g (x - t)‖ₑ * ‖f t‖ₑ ∂μ) ^ 2 < ∞ :=
      hcs.trans_lt (ENNReal.mul_lt_top hg.2 hx)
    exact (ENNReal.pow_lt_top_iff.1 h2).resolve_right two_ne_zero
  refine ⟨hf.aestronglyMeasurable.convolution_integrand_snd L hg.aestronglyMeasurable x, ?_⟩
  have hle : ∫⁻ t, ‖L (f t) (g (x - t))‖ₑ ∂μ ≤ ‖L‖ₑ * ∫⁻ t, ‖g (x - t)‖ₑ * ‖f t‖ₑ ∂μ := by
    rw [← lintegral_const_mul' _ _ enorm_ne_top]
    exact lintegral_mono fun t ↦ (L.le_opENorm₂ (f t) (g (x - t))).trans_eq (by ring)
  exact hle.trans_lt (ENNReal.mul_lt_top enorm_lt_top hA)

section Operator

variable [SMulCommClass ℝ 𝕜 F]

/-- **The convolution operator** `f ↦ f ⋆[L] g` on `L²` of an integrable `g`, of norm at most
`‖L‖ ‖g‖₁` (Young's inequality). -/
noncomputable def Lp.convolutionL (g : G → E') (hg : Integrable g μ) :
    Lp E 2 μ →L[𝕜] Lp F 2 μ :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ (MemLp.convolution_integrable L (Lp.memLp f) hg).toLp _
      map_add' := fun f₁ f₂ ↦ by
        rw [← MemLp.toLp_add]
        refine MemLp.toLp_congr _ _ ?_
        have hc : (⇑(f₁ + f₂) ⋆[L, μ] g) = ((⇑f₁ + ⇑f₂) ⋆[L, μ] g) :=
          convolution_congr L (Lp.coeFn_add f₁ f₂) (ae_eq_refl g)
        filter_upwards [(Lp.memLp f₁).ae_convolutionExistsAt L hg,
          (Lp.memLp f₂).ae_convolutionExistsAt L hg] with x h₁ h₂
        rw [hc, Pi.add_apply, h₁.add_distrib h₂]
      map_smul' := fun c f ↦ by
        rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
        refine MemLp.toLp_congr _ _ (Eventually.of_forall fun x ↦ ?_)
        have hc : (⇑(c • f) ⋆[L, μ] g) = ((c • ⇑f) ⋆[L, μ] g) :=
          convolution_congr L (Lp.coeFn_smul c f) (ae_eq_refl g)
        rw [hc, smul_convolution] }
    (‖L‖ * ∫ x, ‖g x‖ ∂μ) fun f ↦ by
      simp only [LinearMap.coe_mk, AddHom.coe_mk]
      have h := lintegral_enorm_convolution_sq_le L (Lp.aestronglyMeasurable f)
        hg.aestronglyMeasurable (μ := μ)
      have hT : ‖(MemLp.convolution_integrable L (Lp.memLp f) hg).toLp _‖ₑ ^ 2 =
          ∫⁻ x, ‖(⇑f ⋆[L, μ] g) x‖ₑ ^ 2 ∂μ := by
        rw [Lp.enorm_sq_eq_lintegral_two]
        refine lintegral_congr_ae ?_
        filter_upwards [(MemLp.convolution_integrable L (Lp.memLp f) hg).coeFn_toLp] with x hx
        rw [hx]
      rw [← hT, ← Lp.enorm_sq_eq_lintegral_two, ← mul_pow, ← mul_pow] at h
      have h3 := (ENNReal.pow_le_pow_left_iff two_ne_zero).1 h
      have key : ‖(MemLp.convolution_integrable L (Lp.memLp f) hg).toLp _‖ₑ ≤
          ENNReal.ofReal (‖L‖ * (∫ x, ‖g x‖ ∂μ) * ‖f‖) := by
        rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (norm_nonneg L), ofReal_norm,
          ofReal_norm, ofReal_integral_norm_eq_lintegral_enorm hg]
        exact h3
      rw [← ofReal_norm] at key
      exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 key

theorem Lp.coeFn_convolutionL (g : G → E') (hg : Integrable g μ) (f : Lp E 2 μ) :
    Lp.convolutionL L g hg f =ᵐ[μ] ⇑f ⋆[L, μ] g :=
  (MemLp.convolution_integrable L (Lp.memLp f) hg).coeFn_toLp

/-- **Young's inequality for the convolution operator**: `‖f ↦ f ⋆[L] g‖ ≤ ‖L‖ ‖g‖₁`. -/
theorem Lp.norm_convolutionL_le (g : G → E') (hg : Integrable g μ) :
    ‖Lp.convolutionL L g hg‖ ≤ ‖L‖ * ∫ x, ‖g x‖ ∂μ :=
  LinearMap.mkContinuous_norm_le _ (by positivity) _

end Operator

end MeasureTheory
