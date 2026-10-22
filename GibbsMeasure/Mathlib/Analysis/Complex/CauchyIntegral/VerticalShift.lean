/-
Copyright (c) 2026 OpenAI, Axiomatic_AI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI, Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.MeasureTheory.Integral.Asymptotics
public import Mathlib.MeasureTheory.Integral.ExpDecay

/-!
# Vertical line integrals in strips: exponential growth and decay

Let `f : ℂ → E` be continuous on the closed strip `a ≤ re z ≤ b`, complex differentiable in the
open strip off a countable set, and integrable on the two boundary lines. If `f` grows at most
exponentially in the strip, `‖f (σ + tI)‖ ≤ B e^{A |t|}`, then
`∫ f (a + tI) dt = ∫ f (b + tI) dt`. No decay of `f` inside the strip is assumed, so neither the
horizontal sides of Cauchy's rectangles nor a common majorant on the vertical lines need be
small: this is the hypothesis gap left by `Complex.integral_add_mul_I_eq_of_tendsto` and
`Complex.integral_add_mul_I_eq_of_norm_le`.

The proof regularizes by the Gaussian `e^{ε z²}`. On the line `re z = σ` it has modulus
`e^{ε (σ² - t²)}`, which beats `e^{A |t|}`, so `e^{ε z²} f(z)` has the majorant `K_ε / (1 + t²)` on
every vertical line of the strip and moves by `Complex.integral_add_mul_I_eq_of_norm_le`. As
`ε → 0⁺` the regulator tends to `1` pointwise and is bounded by `e^{σ²}` on the line `re z = σ`,
so dominated convergence returns the two line integrals of `f`.

This is a port of `OAI.VerticalContourShift.integral_eq_of_exponential_strip_growth` from
openai/math, `lean/OAI/NumberTheory/DirichletL/Mellin/VerticalContourShift.lean` at commit
`fd4aeeb2` (Apache 2.0), generalized from scalar functions holomorphic on the closed strip to
`E`-valued functions continuous on the closed strip and holomorphic in the open strip off a
countable set, with the sign conditions `0 ≤ A`, `0 ≤ B` dropped (they follow from the bound). The
regulator limit is taken along `𝓝[>] 0` instead of the sequence `1 / (n + 1)`, and the
regularized shift is `Complex.integral_add_mul_I_eq_of_norm_le` instead of the origin's
`OAI.VerticalContourShift.integral_eq_of_strip_decay`.

The second section (original, not part of the port) turns exponential decay in a strip,
`f = O(e^{r |im z|})` with `r < 0` as `|im z| → ∞`, into integrability on its vertical lines: the
form in which products of `Γ` factors (`Complex.isBigO_Gamma_add_mul_comap_abs_im_atTop`) feed
the contour shifts.

## Main statements

* `Complex.norm_exp_ofReal_mul_add_mul_I_sq`: `‖e^{ε (σ + tI)²}‖ = e^{ε (σ² - t²)}`.
* `Complex.integral_add_mul_I_eq_of_norm_le_mul_exp`: the vertical shift under exponential
  growth in the strip.
* `integrable_exp_mul_abs`: `t ↦ e^{r |t|}` is integrable on `ℝ` for `r < 0`.
* `Complex.verticalIntegrable_of_isBigO`: exponential decay along a vertical line gives
  integrability on it.
* `Complex.isBigO_cexp_mul_comap_abs_im_atTop`: `e^{τs} = O(e^{|im τ| |im s|})` in a strip.

## Provenance

Ported from or4nge19/DeSitterObservers `3e2b731`,
`DeSitterObservers/ToMathlib/Analysis/Complex/CauchyIntegral/VerticalShift.lean`.
-/

public section

open Filter Set MeasureTheory Topology

namespace Complex

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- The **Gaussian regulator** `e^{ε z²}` has modulus `e^{ε (σ² - t²)}` on the vertical line
`z = σ + tI`: Gaussian decay in `t`, at the price of the growth `e^{ε σ²}` in `σ`. -/
theorem norm_exp_ofReal_mul_add_mul_I_sq (ε σ t : ℝ) :
    ‖cexp (ε * (σ + t * I) ^ 2)‖ = Real.exp (ε * (σ ^ 2 - t ^ 2)) := by
  rw [norm_exp]
  congr 1
  simp only [sq, mul_re, mul_im, add_re, add_im, ofReal_re, ofReal_im, I_re, I_im]
  ring

/-- **Vertical contour shift under exponential growth.** If `f` is integrable on the lines
`re z = a` and `re z = b` and `‖f (σ + tI)‖ ≤ B e^{A |t|}` in the closed strip between them, the
two line integrals agree. The Gaussian regulator `e^{ε z²}`
(**`Complex.norm_exp_ofReal_mul_add_mul_I_sq`**) turns the growth bound into the majorant
`K_ε / (1 + t²)` of **`Complex.integral_add_mul_I_eq_of_norm_le`**, and dominated convergence
removes it as `ε → 0⁺`. -/
theorem integral_add_mul_I_eq_of_norm_le_mul_exp {f : ℂ → E} {a b : ℝ} {s : Set ℂ}
    (hab : a ≤ b) (hs : s.Countable) (Hc : ContinuousOn f (re ⁻¹' Icc a b))
    (Hd : ∀ z ∈ re ⁻¹' Ioo a b \ s, DifferentiableAt ℂ f z)
    (ha : VerticalIntegrable f a) (hb : VerticalIntegrable f b) {A B : ℝ}
    (hbound : ∀ σ ∈ Icc a b, ∀ t : ℝ, ‖f (σ + t * I)‖ ≤ B * Real.exp (A * |t|)) :
    ∫ t : ℝ, f (a + t * I) = ∫ t : ℝ, f (b + t * I) := by
  -- the regularized shift, for every `ε > 0`
  have hreg (ε : ℝ) (hε : 0 < ε) : ∫ t : ℝ, cexp (ε * (a + t * I) ^ 2) • f (a + t * I) =
      ∫ t : ℝ, cexp (ε * (b + t * I) ^ 2) • f (b + t * I) := by
    have hB : 0 ≤ B := by
      have h := (norm_nonneg _).trans (hbound a ⟨le_rfl, hab⟩ 0)
      exact nonneg_of_mul_nonneg_left h (Real.exp_pos _)
    set K : ℝ := B * Real.exp (ε * (a ^ 2 + b ^ 2) + A ^ 2 / (2 * ε)) * (1 + 2 / ε)
    refine integral_add_mul_I_eq_of_norm_le (f := fun z ↦ cexp (ε * z ^ 2) • f z) hab hs
      ((by fun_prop : Continuous fun z : ℂ ↦ cexp (ε * z ^ 2)).continuousOn.smul Hc)
      (fun z hz ↦ ((by fun_prop : Differentiable ℂ fun z : ℂ ↦ cexp (ε * z ^ 2)) z).smul
        (Hd z hz)) (φ := fun t ↦ K * (1 + t ^ 2)⁻¹) (integrable_inv_one_add_sq.const_mul K)
      fun σ hσ t ↦ ?_
    have hσ2 : σ ^ 2 ≤ a ^ 2 + b ^ 2 := by
      rcases le_total 0 σ with h | h <;> nlinarith [hσ.1, hσ.2, sq_nonneg a, sq_nonneg b]
    -- `A |t| ≤ ε t² / 2 + A² / (2 ε)` and `(1 + t²) e^{-ε t² / 2} ≤ 1 + 2 / ε`
    have hyoung : A * |t| ≤ ε * t ^ 2 / 2 + A ^ 2 / (2 * ε) := by
      rw [← sq_abs t, div_add_div _ _ (two_ne_zero) (by positivity), le_div_iff₀ (by positivity)]
      nlinarith [sq_nonneg (ε * |t| - A)]
    have hgauss : (1 + t ^ 2) * Real.exp (-(ε / 2 * t ^ 2)) ≤ 1 + 2 / ε := by
      have h := Real.add_one_le_exp (ε / 2 * t ^ 2)
      rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
      have h2 : 0 ≤ 2 / ε * (ε / 2 * t ^ 2) - t ^ 2 := by
        rw [show 2 / ε * (ε / 2 * t ^ 2) = t ^ 2 by field_simp]
        simp
      nlinarith [div_pos two_pos hε]
    rw [norm_smul, norm_exp_ofReal_mul_add_mul_I_sq, ← le_div_iff₀' (Real.exp_pos _)]
    refine (hbound σ hσ t).trans ?_
    rw [le_div_iff₀ (Real.exp_pos _), mul_assoc, ← Real.exp_add]
    have hK : B * Real.exp (A * |t| + ε * (σ ^ 2 - t ^ 2)) ≤
        B * Real.exp (ε * (a ^ 2 + b ^ 2) + A ^ 2 / (2 * ε)) * Real.exp (-(ε / 2 * t ^ 2)) := by
      rw [mul_assoc, ← Real.exp_add]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hB
      nlinarith [mul_le_mul_of_nonneg_left hσ2 hε.le]
    refine hK.trans ?_
    rw [show K * (1 + t ^ 2)⁻¹ = B * Real.exp (ε * (a ^ 2 + b ^ 2) + A ^ 2 / (2 * ε)) *
      ((1 + 2 / ε) / (1 + t ^ 2)) by simp only [K]; ring]
    gcongr
    rw [le_div_iff₀ (by positivity)]
    linarith [hgauss]
  -- the regulator tends to `1` under the domination `‖e^{ε z²}‖ ≤ e^{σ²}`, `0 < ε ≤ 1`
  have hlim (σ : ℝ) (hσ : VerticalIntegrable f σ) :
      Tendsto (fun ε : ℝ ↦ ∫ t : ℝ, cexp (ε * (σ + t * I) ^ 2) • f (σ + t * I)) (𝓝[>] 0)
        (𝓝 (∫ t : ℝ, f (σ + t * I))) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun t ↦ Real.exp (σ ^ 2) * ‖f (σ + t * I)‖) (Eventually.of_forall fun ε ↦
        ((by fun_prop : Continuous fun t : ℝ ↦ cexp (ε * (σ + t * I) ^ 2)).aestronglyMeasurable.smul
          hσ.aestronglyMeasurable)) ?_ (hσ.norm.const_mul _) (ae_of_all _ fun t ↦ ?_)
    · filter_upwards [Ioc_mem_nhdsGT one_pos] with ε hε
      refine ae_of_all _ fun t ↦ ?_
      rw [norm_smul, norm_exp_ofReal_mul_add_mul_I_sq]
      gcongr
      nlinarith [hε.1, hε.2, sq_nonneg σ, sq_nonneg t]
    · have h : Tendsto (fun ε : ℝ ↦ cexp (ε * (σ + t * I) ^ 2)) (𝓝[>] 0) (𝓝 1) := by
        have hc : Continuous fun ε : ℝ ↦ cexp (ε * (σ + t * I) ^ 2) := by fun_prop
        simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
      simpa using h.smul_const (f (σ + t * I))
  exact tendsto_nhds_unique ((hlim a ha).congr' (eventually_nhdsWithin_of_forall (s := Ioi 0)
    fun ε (hε : ε ∈ Ioi 0) ↦ hreg ε hε)) (hlim b hb)

/-! ### Integrability from exponential decay -/

/-- The two-sided exponential `t ↦ e^{r |t|}` is integrable on `ℝ` for `r < 0`: it is
`e^{r t}` on `(0, ∞)` (**`exp_neg_integrableOn_Ioi`**) and even. -/
theorem _root_.integrable_exp_mul_abs {r : ℝ} (hr : r < 0) :
    Integrable fun t : ℝ ↦ Real.exp (r * |t|) := by
  have hf : IntegrableOn (fun t : ℝ ↦ Real.exp (r * |t|)) (Ioi 0) :=
    (exp_neg_integrableOn_Ioi 0 (b := -r) (by linarith)).congr_fun
      (fun t (ht : 0 < t) ↦ by simp [abs_of_pos ht]) measurableSet_Ioi
  have hI : IntegrableOn (fun t : ℝ ↦ Real.exp (r * |t|)) (Iic 0) := by
    rw [← Measure.map_neg_eq_self (volume : Measure ℝ)]
    let m : MeasurableEmbedding fun x : ℝ ↦ -x := (Homeomorph.neg ℝ).measurableEmbedding
    rw [m.integrableOn_map_iff]
    simp_rw [Function.comp_def, abs_neg, neg_preimage, neg_Iic, neg_zero]
    exact Iff.mpr integrableOn_Ici_iff_integrableOn_Ioi hf
  rw [← integrableOn_univ, ← Iic_union_Ioi (a := (0 : ℝ))]
  exact hI.union hf

omit [NormedSpace ℂ E] in
/-- **Integrability from exponential decay along a vertical line**: if `t ↦ f (σ + tI)` is
continuous and `f = O(e^{r |im z|})` with `r < 0` as `|im z| → ∞` on the line `re z = σ`, then
`f` is integrable on that line (**`MeasureTheory.LocallyIntegrable.integrable_of_isBigO_cocompact`**
against **`integrable_exp_mul_abs`**). -/
theorem verticalIntegrable_of_isBigO {f : ℂ → E} {σ r : ℝ} (hr : r < 0)
    (hc : Continuous fun t : ℝ ↦ f (σ + t * I))
    (hf : f =O[comap (_root_.abs ∘ im) atTop ⊓ 𝓟 (re ⁻¹' Icc σ σ)]
      fun z ↦ Real.exp (r * |z.im|)) :
    VerticalIntegrable f σ := by
  have hk : Tendsto (fun t : ℝ ↦ (σ : ℂ) + t * I) (cocompact ℝ)
      (comap (_root_.abs ∘ im) atTop ⊓ 𝓟 (re ⁻¹' Icc σ σ)) := by
    refine tendsto_inf.2 ⟨tendsto_comap_iff.2 ?_, tendsto_principal.2 (Eventually.of_forall
      fun t ↦ by simp)⟩
    refine (tendsto_norm_cocompact_atTop (E := ℝ)).congr fun t ↦ ?_
    simp [Real.norm_eq_abs]
  have h := hf.comp_tendsto hk
  simp only [Function.comp_def, add_im, ofReal_im, mul_im, ofReal_re, I_im, mul_one, I_re,
    mul_zero, zero_add, add_zero] at h
  exact LocallyIntegrable.integrable_of_isBigO_cocompact hc.locallyIntegrable h
    ((integrable_exp_mul_abs hr).integrableAtFilter _)

/-- **An exponential grows at the rate `|im τ|` in a vertical strip**:
`e^{τs} = O(e^{|im τ| |im s|})` uniformly in `a ≤ re s ≤ b`, since
`re (τs) = re τ re s - im τ im s`. Multiplying a Mellin–Barnes integrand by `e^{τs}` thus costs
`|im τ|` of its decay rate. -/
theorem isBigO_cexp_mul_comap_abs_im_atTop (τ : ℂ) (a b : ℝ) :
    (fun s : ℂ ↦ cexp (τ * s)) =O[comap (_root_.abs ∘ im) atTop ⊓ 𝓟 (re ⁻¹' Icc a b)]
      fun s ↦ Real.exp (|τ.im| * |s.im|) := by
  refine Asymptotics.IsBigO.of_bound (Real.exp (|τ.re| * (|a| + |b|))) ?_
  filter_upwards [mem_inf_of_right (mem_principal_self _)] with s hs
  rw [norm_exp, Real.norm_of_nonneg (Real.exp_pos _).le, ← Real.exp_add, mul_re]
  refine Real.exp_le_exp.2 ?_
  have h : |s.re| ≤ |a| + |b| := abs_le.2 ⟨by linarith [hs.1, neg_abs_le a, abs_nonneg b],
    by linarith [hs.2, le_abs_self b, abs_nonneg a]⟩
  have h₁ : τ.re * s.re ≤ |τ.re| * (|a| + |b|) :=
    (le_abs_self _).trans (by rw [abs_mul]; gcongr)
  have h₂ : -(τ.im * s.im) ≤ |τ.im| * |s.im| := by
    rw [← abs_mul]; exact neg_le_abs _
  linarith

end Complex
