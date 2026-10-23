/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Analysis.Asymptotics.Lemmas
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# The second coefficient of a logarithmic integral

Let `μ` be a measure and, for a parameter `q`, let `S q` and `V q` be functions with expansions
`S q = q S₁ + q² S₂ + O(q³)` and `V q = q V₁ + O(q²)`. Put
`F (q, u) = log ∫ exp (V q + u S q) dμ`. Then `∂_u F (q, 0) = E[S q e^{V q}] / E[e^{V q}]`
(`hasDerivAt_log_integral_exp_add_mul`, by differentiation under the integral with an integrable
majorant), and

`∂_u F (q, 0) = q E S₁ + q² (E S₂ + E[S₁ V₁] - E S₁ E V₁) + o(q²)`

(`isLittleO_deriv_log_integral_sub`): the coefficient of `q²` is `E S₂ + Cov (S₁, V₁)`, i.e.
`½ ∂_q² ∂_u F (0, 0) = E S₂ + Cov (S₁, V₁)`. No parity of `μ` and no `E S₁ = 0` is used.
The expansions of the two integrals follow from integrable majorants of the remainders, uniform
for `|q| < r` (`isLittleO_integral_sub_sq_of_abs_le`, `isLittleO_integral_sub_of_abs_le`): the
neighbourhood-uniform majorant under which the uncut integral may be differentiated.

The algebraic core is the expansion of a quotient `N / D` with `N = a₁ q + a₂ q² + o(q²)` and
`D = 1 + d₁ q + o(q)`: `N / D = a₁ q + (a₂ - a₁ d₁) q² + o(q²)`
(`Asymptotics.isLittleO_div_sub_quadratic`).

This is Lemma 8.1 of the research note RS3 (the standalone logarithmic-integral readout), which
gives [CA] §10.6 Lemma half-trace (c) without the parity step of [CA] Proposition
vertex-response: the cut-free one-loop number is read from `E S² + Cov (S¹, V¹_rem)`, whose
Gaussian value is `ProbabilityTheory.integral_vertex_add_covariance_eq`.

## References

* [CA] *Theorem 0: complete account*, §10.6, Lemma (the one-loop number as a half trace),
  Proposition (vertex response).
-/

@[expose] public section

open MeasureTheory Filter Topology Asymptotics

/-! ### The expansion of a quotient -/

namespace Asymptotics

/-- **The second-order expansion of a quotient**: if `N q = a₁ q + a₂ q² + o(q²)` and
`D q = 1 + d₁ q + o(q)` at `0`, then `N q / D q = a₁ q + (a₂ - a₁ d₁) q² + o(q²)`. -/
theorem isLittleO_div_sub_quadratic {N D : ℝ → ℝ} {a₁ a₂ d₁ : ℝ}
    (hN : (fun q ↦ N q - (a₁ * q + a₂ * q ^ 2)) =o[𝓝 0] fun q ↦ q ^ 2)
    (hD : (fun q ↦ D q - (1 + d₁ * q)) =o[𝓝 0] fun q ↦ q) :
    (fun q ↦ N q / D q - (a₁ * q + (a₂ - a₁ * d₁) * q ^ 2)) =o[𝓝 0] fun q ↦ q ^ 2 := by
  -- `D → 1`
  have hDlim : Tendsto D (𝓝 0) (𝓝 1) := by
    have h0 : Tendsto (fun q : ℝ ↦ q) (𝓝 0) (𝓝 0) := tendsto_id
    have h1 := hD.trans_tendsto h0
    have h2 : Tendsto (fun q : ℝ ↦ 1 + d₁ * q) (𝓝 0) (𝓝 1) := by
      have hc : Continuous fun q : ℝ ↦ 1 + d₁ * q := by fun_prop
      simpa using hc.tendsto 0
    have h3 := h1.add h2
    simp only [zero_add, sub_add_cancel] at h3
    exact h3
  -- `P = O(q)`
  have hPq : (fun q : ℝ ↦ a₁ * q + (a₂ - a₁ * d₁) * q ^ 2) =O[𝓝 0] fun q ↦ q := by
    have hb : (fun q : ℝ ↦ a₁ + (a₂ - a₁ * d₁) * q) =O[𝓝 0] fun _ ↦ (1 : ℝ) := by
      have hc : Continuous fun q : ℝ ↦ a₁ + (a₂ - a₁ * d₁) * q := by fun_prop
      exact (hc.tendsto 0).isBigO_one ℝ
    have h := (isBigO_refl (fun q : ℝ ↦ q) (𝓝 0)).mul hb
    exact h.congr (fun q ↦ by ring) (fun q ↦ by ring)
  -- the numerator `N - P D = o(q²)`
  have hE : (fun q ↦ N q - (a₁ * q + (a₂ - a₁ * d₁) * q ^ 2) * D q) =o[𝓝 0]
      fun q ↦ q ^ 2 := by
    have h2 : (fun q ↦ (a₁ * q + (a₂ - a₁ * d₁) * q ^ 2) * (D q - (1 + d₁ * q))) =o[𝓝 0]
        fun q ↦ q * q := hPq.mul_isLittleO hD
    have h2' : (fun q ↦ (a₁ * q + (a₂ - a₁ * d₁) * q ^ 2) * (D q - (1 + d₁ * q))) =o[𝓝 0]
        fun q ↦ q ^ 2 :=
      h2.congr_right fun q ↦ by ring
    have h3 : (fun q : ℝ ↦ ((a₂ - a₁ * d₁) * d₁) * q ^ 3) =o[𝓝 0] fun q ↦ q ^ 2 :=
      (isLittleO_pow_pow (by norm_num : 2 < 3)).const_mul_left _
    exact ((hN.sub h2').sub h3).congr_left fun q ↦ by ring
  -- divide by `D`
  have hinv : (fun q ↦ (D q)⁻¹) =O[𝓝 0] fun _ ↦ (1 : ℝ) := by
    have := hDlim.inv₀ one_ne_zero
    rw [inv_one] at this
    exact this.isBigO_one ℝ
  have hED : (fun q ↦ (N q - (a₁ * q + (a₂ - a₁ * d₁) * q ^ 2) * D q) * (D q)⁻¹) =o[𝓝 0]
      fun q ↦ q ^ 2 * 1 :=
    hE.mul_isBigO hinv
  have hne : ∀ᶠ q in 𝓝 0, D q ≠ 0 := hDlim.eventually_ne one_ne_zero
  refine (hED.congr_right fun q ↦ by ring).congr' ?_ EventuallyEq.rfl
  filter_upwards [hne] with q hq
  field_simp

end Asymptotics

/-! ### Differentiating a logarithmic integral -/

namespace MeasureTheory

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

/-- **The first derivative of a logarithmic integral**: `d/du log ∫ exp (V + u S) dμ` at `u = 0`
is `E[S e^V] / E[e^V]`, if `e^V` and the majorant `|S| e^{V + ε |S|}` are integrable for some
`ε > 0`. -/
theorem hasDerivAt_log_integral_exp_add_mul [NeZero μ] {V S : α → ℝ}
    (hV : AEStronglyMeasurable V μ) (hS : AEStronglyMeasurable S μ) {ε : ℝ} (hε : 0 < ε)
    (hexp : Integrable (fun x ↦ Real.exp (V x)) μ)
    (hdom : Integrable (fun x ↦ |S x| * Real.exp (V x + ε * |S x|)) μ) :
    HasDerivAt (fun u ↦ Real.log (∫ x, Real.exp (V x + u * S x) ∂μ))
      ((∫ x, S x * Real.exp (V x) ∂μ) / ∫ x, Real.exp (V x) ∂μ) 0 := by
  have hmeas (u : ℝ) : AEStronglyMeasurable (fun x ↦ Real.exp (V x + u * S x)) μ :=
    Real.continuous_exp.comp_aestronglyMeasurable (hV.add (hS.const_mul u))
  have hint0 : Integrable (fun x ↦ Real.exp (V x + 0 * S x)) μ := by
    simpa using hexp
  have hder := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ)
    (F := fun u x ↦ Real.exp (V x + u * S x)) (F' := fun u x ↦ S x * Real.exp (V x + u * S x))
    (x₀ := (0 : ℝ)) (bound := fun x ↦ |S x| * Real.exp (V x + ε * |S x|))
    (Metric.ball_mem_nhds 0 hε) (Eventually.of_forall hmeas) hint0 (hS.mul (hmeas 0))
    (ae_of_all _ fun x u hu ↦ ?_) hdom (ae_of_all _ fun x u _ ↦ ?_)
  · have hpos : 0 < ∫ x, Real.exp (V x) ∂μ := integral_exp_pos hexp
    have h := hder.2.log (by simpa using hpos.ne')
    simpa using h
  · rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hu
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (abs_nonneg _)
    have : u * S x ≤ ε * |S x| := by
      calc u * S x ≤ |u * S x| := le_abs_self _
        _ = |u| * |S x| := abs_mul _ _
        _ ≤ ε * |S x| := mul_le_mul_of_nonneg_right hu.le (abs_nonneg _)
    linarith
  · have h := ((hasDerivAt_id u).mul_const (S x)).const_add (V x)
    have h' := h.exp
    simp only [id, one_mul] at h'
    convert h' using 1
    ring

/-! ### Expansions of integrals from majorants of the remainders -/

/-- **A second-order expansion of an integral from a uniform majorant**: if for `|q| < r` the
remainder `G q - q G₁ - q² G₂` is a.e. at most `|q|³ M` with `M` integrable, then
`∫ G q = q ∫ G₁ + q² ∫ G₂ + o(q²)`. -/
theorem isLittleO_integral_sub_sq_of_abs_le {G : ℝ → α → ℝ} {G₁ G₂ M : α → ℝ} {r : ℝ}
    (hr : 0 < r) (hG : ∀ q, |q| < r → Integrable (G q) μ) (h₁ : Integrable G₁ μ)
    (h₂ : Integrable G₂ μ) (hM : Integrable M μ)
    (hbound : ∀ q, |q| < r → ∀ᵐ x ∂μ, |G q x - q * G₁ x - q ^ 2 * G₂ x| ≤ |q| ^ 3 * M x) :
    (fun q ↦ ∫ x, G q x ∂μ - (q * ∫ x, G₁ x ∂μ + q ^ 2 * ∫ x, G₂ x ∂μ)) =o[𝓝 0]
      fun q ↦ q ^ 2 := by
  refine IsBigO.trans_isLittleO (g := fun q : ℝ ↦ q ^ 3) ?_ (isLittleO_pow_pow (by norm_num))
  refine IsBigO.of_bound (∫ x, M x ∂μ) ?_
  have hball : Metric.ball (0 : ℝ) r ∈ 𝓝 0 := Metric.ball_mem_nhds 0 hr
  filter_upwards [hball] with q hq
  rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hq
  have hint : Integrable (fun x ↦ G q x - q * G₁ x - q ^ 2 * G₂ x) μ :=
    ((hG q hq).sub (h₁.const_mul q)).sub (h₂.const_mul (q ^ 2))
  have e : ∫ x, G q x ∂μ - (q * ∫ x, G₁ x ∂μ + q ^ 2 * ∫ x, G₂ x ∂μ) =
      ∫ x, (G q x - q * G₁ x - q ^ 2 * G₂ x) ∂μ := by
    rw [integral_sub, integral_sub, integral_const_mul, integral_const_mul]
    · ring
    · exact hG q hq
    · exact h₁.const_mul q
    · exact (hG q hq).sub (h₁.const_mul q)
    · exact h₂.const_mul _
  rw [e, Real.norm_eq_abs, Real.norm_eq_abs, abs_pow, mul_comm]
  calc |∫ x, (G q x - q * G₁ x - q ^ 2 * G₂ x) ∂μ|
      ≤ ∫ x, |G q x - q * G₁ x - q ^ 2 * G₂ x| ∂μ := abs_integral_le_integral_abs
    _ ≤ ∫ x, |q| ^ 3 * M x ∂μ := by
        exact integral_mono_ae hint.abs (hM.const_mul _) (hbound q hq)
    _ = |q| ^ 3 * ∫ x, M x ∂μ := integral_const_mul _ _

/-- **A first-order expansion of an integral from a uniform majorant**: if for `|q| < r` the
remainder `G q - G₀ - q G₁` is a.e. at most `q² M` with `M` integrable, then
`∫ G q = ∫ G₀ + q ∫ G₁ + o(q)`. -/
theorem isLittleO_integral_sub_of_abs_le {G : ℝ → α → ℝ} {G₀ G₁ M : α → ℝ} {r : ℝ}
    (hr : 0 < r) (hG : ∀ q, |q| < r → Integrable (G q) μ) (h₀ : Integrable G₀ μ)
    (h₁ : Integrable G₁ μ) (hM : Integrable M μ)
    (hbound : ∀ q, |q| < r → ∀ᵐ x ∂μ, |G q x - G₀ x - q * G₁ x| ≤ q ^ 2 * M x) :
    (fun q ↦ ∫ x, G q x ∂μ - (∫ x, G₀ x ∂μ + q * ∫ x, G₁ x ∂μ)) =o[𝓝 0] fun q ↦ q := by
  refine IsBigO.trans_isLittleO (g := fun q : ℝ ↦ q ^ 2) ?_ ?_
  · refine IsBigO.of_bound (∫ x, M x ∂μ) ?_
    have hball : Metric.ball (0 : ℝ) r ∈ 𝓝 0 := Metric.ball_mem_nhds 0 hr
    filter_upwards [hball] with q hq
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hq
    have hint : Integrable (fun x ↦ G q x - G₀ x - q * G₁ x) μ :=
      ((hG q hq).sub h₀).sub (h₁.const_mul q)
    have e : ∫ x, G q x ∂μ - (∫ x, G₀ x ∂μ + q * ∫ x, G₁ x ∂μ) =
        ∫ x, (G q x - G₀ x - q * G₁ x) ∂μ := by
      rw [integral_sub, integral_sub, integral_const_mul]
      · ring
      · exact hG q hq
      · exact h₀
      · exact (hG q hq).sub h₀
      · exact h₁.const_mul _
    rw [e, Real.norm_eq_abs, Real.norm_eq_abs, abs_pow, sq_abs, mul_comm]
    calc |∫ x, (G q x - G₀ x - q * G₁ x) ∂μ|
        ≤ ∫ x, |G q x - G₀ x - q * G₁ x| ∂μ := abs_integral_le_integral_abs
      _ ≤ ∫ x, q ^ 2 * M x ∂μ := integral_mono_ae hint.abs (hM.const_mul _) (hbound q hq)
      _ = q ^ 2 * ∫ x, M x ∂μ := integral_const_mul _ _
  · simpa using (isLittleO_pow_pow (𝕜 := ℝ) (by norm_num : 1 < 2))

/-! ### The readout -/

/-- **The response jet** `E S₂ + E[S₁ V₁] - E S₁ E V₁` (RS7 (8.7)): the second coefficient of
`∂_u log ∫ exp (V q + u S q) dμ` in `q` (`isLittleO_integral_div_integral_sub`), and [CA]'s
definition of the cut-free response where the uncut integral does not exist (RS7 §8.2). -/
noncomputable def responseJet (μ : Measure α) (S₁ S₂ V₁ : α → ℝ) : ℝ :=
  ∫ x, S₂ x ∂μ + ((∫ x, S₁ x * V₁ x ∂μ) - (∫ x, S₁ x ∂μ) * ∫ x, V₁ x ∂μ)

/-- **The second coefficient of a logarithmic integral** (RS3, Lemma 8.1). Let `μ` be a
probability measure and, for `|q| < r`, let `S q`, `V q` satisfy the majorant bounds
`|S q e^{V q} - q S₁ - q² (S₂ + S₁ V₁)| ≤ |q|³ M` and `|e^{V q} - 1 - q V₁| ≤ q² M'` a.e.
Then `E[S q e^{V q}] / E[e^{V q}] = q E S₁ + q² R + o(q²)`, `R = responseJet μ S₁ S₂ V₁`; by
`hasDerivAt_log_integral_exp_add_mul` the left side is `∂_u log ∫ exp (V q + u S q) dμ` at
`u = 0`, so `½ ∂_q² ∂_u F (0, 0) = E S₂ + Cov (S₁, V₁)`. The uncut integral need not exist
(`E e^{q X³} = ∞` for a Gaussian `X`, RS7 §8.2); the majorants are the bridge. -/
theorem isLittleO_integral_div_integral_sub [IsProbabilityMeasure μ] {S V : ℝ → α → ℝ}
    {S₁ S₂ V₁ M M' : α → ℝ} {r : ℝ} (hr : 0 < r)
    (hSV : ∀ q, |q| < r → Integrable (fun x ↦ S q x * Real.exp (V q x)) μ)
    (hE : ∀ q, |q| < r → Integrable (fun x ↦ Real.exp (V q x)) μ)
    (hS₁ : Integrable S₁ μ) (hS₂ : Integrable S₂ μ) (hV₁ : Integrable V₁ μ)
    (hS₁V₁ : Integrable (fun x ↦ S₁ x * V₁ x) μ) (hM : Integrable M μ) (hM' : Integrable M' μ)
    (hN : ∀ q, |q| < r → ∀ᵐ x ∂μ, |S q x * Real.exp (V q x) - q * S₁ x -
      q ^ 2 * (S₂ x + S₁ x * V₁ x)| ≤ |q| ^ 3 * M x)
    (hD : ∀ q, |q| < r → ∀ᵐ x ∂μ, |Real.exp (V q x) - 1 - q * V₁ x| ≤ q ^ 2 * M' x) :
    (fun q ↦ (∫ x, S q x * Real.exp (V q x) ∂μ) / (∫ x, Real.exp (V q x) ∂μ) -
      (q * ∫ x, S₁ x ∂μ + q ^ 2 * responseJet μ S₁ S₂ V₁)) =o[𝓝 0] fun q ↦ q ^ 2 := by
  have hNo := isLittleO_integral_sub_sq_of_abs_le (G := fun q x ↦ S q x * Real.exp (V q x))
    (G₁ := S₁) (G₂ := fun x ↦ S₂ x + S₁ x * V₁ x) hr hSV hS₁ (hS₂.add hS₁V₁) hM hN
  have hDo := isLittleO_integral_sub_of_abs_le (G := fun q x ↦ Real.exp (V q x))
    (G₀ := fun _ ↦ 1) (G₁ := V₁) hr hE (integrable_const 1) hV₁ hM' hD
  have hD' : (fun q ↦ ∫ x, Real.exp (V q x) ∂μ - (1 + (∫ x, V₁ x ∂μ) * q)) =o[𝓝 0]
      fun q ↦ q := by
    refine hDo.congr_left fun q ↦ ?_
    simp only [integral_const, probReal_univ, smul_eq_mul, mul_one]
    ring
  have hN' : (fun q ↦ ∫ x, S q x * Real.exp (V q x) ∂μ - ((∫ x, S₁ x ∂μ) * q +
      (∫ x, S₂ x ∂μ + ∫ x, S₁ x * V₁ x ∂μ) * q ^ 2)) =o[𝓝 0] fun q ↦ q ^ 2 := by
    refine hNo.congr_left fun q ↦ ?_
    rw [integral_add hS₂ hS₁V₁]
    ring
  refine (isLittleO_div_sub_quadratic hN' hD').congr_left fun q ↦ ?_
  rw [responseJet]
  ring

end MeasureTheory
