/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.Distribution.DiracWard
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.Calculus.FDeriv.WithLp

/-!
# The constant-field jets of the Dirac symbol

Let `γ₀, γ₁, γ₂` be a Clifford family on a finite-dimensional complex Hilbert space `F`
(`ContinuousLinearMap.IsCliffordFamily`) and `ŝ = diracSymbol γ 1` the unit-mass Dirac symbol on
`ℝ³ = EuclideanSpace ℝ (Fin 3)`: with `N = 1 + 4π² ‖v‖²`, `D̄ = 1 - 2πi γ·v` and
`D = 1 + 2πi γ·v`, `ŝ = N⁻¹ D̄ = D⁻¹` (`ContinuousLinearMap.diracSymbol_one`). The constant unit
magnetic field `B = e₂` in the symmetric gauge acts on operator fields in momentum space by the
vertex `𝒱 g = ½ (γ₁ ∂_{-e₀} g - γ₀ ∂_{-e₁} g)` (`ContinuousLinearMap.constFieldVertex`), and the
constant-field jets are `f₀ = ŝ`, `f_{k+1} = ŝ 𝒱 f_k` (`ContinuousLinearMap.diracFieldJet`).
Write `q = 4π² (v₀² + v₁²)`, `S = 2πi γ₀γ₁` and `J = v₀γ₁ - v₁γ₀`.

## Main results

* `ContinuousLinearMap.contDiff_diracFieldJet`: every jet is `ContDiff ℝ n` for every `n`.
* `ContinuousLinearMap.IsCliffordFamily.diracFieldJet_one`, `…_two`, `…_three`, `…_four`: the
  closed forms; the jets alternate between `φ D̄ + ψ J S` and `φ D̄ S + ψ J`, and
  `f₄ = 128π⁴ q (5q - 2N) N⁻⁷ D̄ + (256π⁴ N⁻⁵ - 2560π⁶ (v₀² + v₁²) N⁻⁶) J S`.
* `ContinuousLinearMap.IsCliffordFamily.trace_diracFieldJet_four`:
  `tr f₄(v) = dim F · 128π⁴ q (5q - 2N) / N⁷`.
* `ContinuousLinearMap.IsCliffordFamily.integrable_trace_diracFieldJet_four` and
  `ContinuousLinearMap.IsCliffordFamily.integral_trace_diracFieldJet_four`:
  `∫_{ℝ³} tr f₄ = -(π³/12) dim F`.

## Proof

* **One step** (`ContinuousLinearMap.IsCliffordFamily.diracSymbol_mul_constFieldVertex`): if
  `∂_w φ = (v₀ w₀ + v₁ w₁) Φ` and `∂_w ψ = (v₀ w₀ + v₁ w₁) Ψ` whenever `w₂ = 0`, then for
  `f = φ D̄ A + ψ J B`, `ŝ 𝒱 f = -Φ/2 J A + N⁻¹ D̄ (-φ S A - (Ψ (v₀² + v₁²)/2 + ψ) B)`. It uses
  `D̄ J D̄ = N J` (`IsCliffordFamily.sub_mul_smul_sub_smul_mul_sub`, since `J` anticommutes with
  `γ·v`), `J² = v₀² + v₁²` (`IsCliffordFamily.smul_sub_smul_mul_self`), `S² = 4π²` and the
  derivative of `f` (`ContinuousLinearMap.fderiv_smul_sub_mul_add_smul`). The coefficients are
  combinations of the planar monomials `(v₀² + v₁²)ʲ / Nᵏ`, whose planar gradients are
  `EuclideanSpace.fderiv_planarMonomial`.
* **Trace**: `tr γ_μ = 0` for a Clifford family with at least two members
  (`IsCliffordFamily.trace_eq_zero`), `J S = -2πi (v₀ γ₀ + v₁ γ₁)`; no chirality is needed.
* **Integral**: `EuclideanSpace.integral_constFieldDensity`. From `∫ N⁻² = 1/(8π)`
  (`integral_inv_sq_add_four_pi_sq_mul_norm_sq_sq`) and the radial recursion
  `2k J_{k+1} = (2k - 3) J_k` for `J_k = ∫₀^∞ r² (1 + 4π² r²)⁻ᵏ dr`, `k ≥ 2`
  (`Real.integral_Ioi_sq_mul_inv_one_add_four_pi_sq_mul_sq_pow_succ`, by the fundamental theorem
  of calculus; in `ℝ³` the field `vᵢ N⁻²` is not integrable, so this step is radial),
  `∫ N⁻⁵ = 5/(512π)` (`EuclideanSpace.integral_inv_one_add_four_pi_sq_mul_norm_sq_pow_five`).
  The coordinate integrations by parts
  `(a + 1) ∫ vᵢᵃ vⱼᵇ N⁻ᵏ = 8π² k ∫ vᵢᵃ⁺² vⱼᵇ N⁻ᵏ⁻¹` (`i ≠ j`, `a + b + 3 ≤ k`,
  `EuclideanSpace.integral_apply_pow_mul_apply_pow_div_eq`, from
  `integral_eq_zero_of_hasLineDerivAt_of_integrable`) express `∫ vᵢ² N⁻⁶`, `∫ vᵢ⁴ N⁻⁷` and
  `∫ v₀² v₁² N⁻⁷` through `I₅ = ∫ N⁻⁵`, and
  `∫ 128π⁴ q (5q - 2N) N⁻⁷ = -(128/15) π⁴ I₅ = -π³/12`.

## Searches

Searched at the pin `d13f23b7`: Mathlib has integration by parts for integrable functions on a
finite-dimensional space (`integral_bilinear_hasLineDerivAt_right_eq_neg_left_of_integrable`,
`integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable`) but not the special case `∫ ∂_w g = 0`
(`integral_eq_zero_of_hasLineDerivAt_of_integrable`, intended home
`Mathlib/Analysis/Calculus/LineDeriv/IntegrationByParts.lean`); radial integration
(`integral_fun_norm_addHaar`, `integrable_fun_norm_addHaar`) and the finiteness of `∫ (1 + ‖x‖)⁻ʳ`
(`finite_integral_one_add_norm`, `integrable_one_add_norm`), but no value of `∫ (1 + ‖x‖²)⁻ᵏ` on
`ℝ³` and no moments of it; `CliffordAlgebra`, but no operator Clifford family, no polarization or
trace identity for one. The carrier has the Clifford family, `cliffordDot_mul_self` and
`add_mul_sub` (`Analysis/Distribution/DiracResolvent.lean`), `contDiff_diracSymbol` and the
linearity of `cliffordDot` (`Analysis/Distribution/DiracWard.lean`), `∫ N⁻² = 1/(8π)` and its
integrability (`Analysis/SpecialFunctions/Yukawa.lean`); no field vertex, no field jets and no
moments of `N⁻ᵏ` for `k ≥ 3`.
-/

@[expose] public section

open MeasureTheory Filter Set Real Topology
open scoped InnerProduct InnerProductSpace ComplexConjugate

/-! ### Planar monomials -/

section PlanarMonomial

local notation "V" => EuclideanSpace ℝ (Fin 3)

/-- The planar monomials `(v₀² + v₁²)ʲ / (1 + 4π² ‖v‖²)ᵏ` are differentiable. -/
theorem EuclideanSpace.differentiable_planarMonomial (j k : ℕ) :
    Differentiable ℝ fun v : V ↦ (v 0 ^ 2 + v 1 ^ 2) ^ j / (1 + 4 * π ^ 2 * ‖v‖ ^ 2) ^ k := by
  intro v
  have : DifferentiableAt ℝ (fun v : V ↦ ‖v‖ ^ 2) v :=
    (contDiff_norm_sq ℝ (n := 1)).differentiable one_ne_zero v
  have h₀ := (PiLp.hasFDerivAt_apply (𝕜 := ℝ) 2 v (0 : Fin 3)).differentiableAt
  have h₁ := (PiLp.hasFDerivAt_apply (𝕜 := ℝ) 2 v (1 : Fin 3)).differentiableAt
  have hd : DifferentiableAt ℝ (fun y : V ↦ (1 + 4 * π ^ 2 * ‖y‖ ^ 2) ^ k) v :=
    ((this.const_mul (4 * π ^ 2)).const_add 1).pow k
  simp only [div_eq_mul_inv]
  exact (((h₀.pow 2).add (h₁.pow 2)).pow j).mul (hd.inv (by positivity))

/-- **The planar gradient of a planar monomial**: for `w₂ = 0`, the derivative of
`(v₀² + v₁²)ʲ / (1 + 4π² ‖v‖²)ᵏ` along `w` is `(v₀ w₀ + v₁ w₁)` times
`2j (v₀² + v₁²)ʲ⁻¹ / (1 + 4π² ‖v‖²)ᵏ - 8π² k (v₀² + v₁²)ʲ / (1 + 4π² ‖v‖²)ᵏ⁺¹`. -/
theorem EuclideanSpace.fderiv_planarMonomial (j k : ℕ) (v w : V) (hw : w 2 = 0) :
    fderiv ℝ (fun v : V ↦ (v 0 ^ 2 + v 1 ^ 2) ^ j / (1 + 4 * π ^ 2 * ‖v‖ ^ 2) ^ k) v w =
      (v 0 * w 0 + v 1 * w 1) * (2 * j * (v 0 ^ 2 + v 1 ^ 2) ^ (j - 1) /
        (1 + 4 * π ^ 2 * ‖v‖ ^ 2) ^ k - 8 * π ^ 2 * k * (v 0 ^ 2 + v 1 ^ 2) ^ j /
          (1 + 4 * π ^ 2 * ‖v‖ ^ 2) ^ (k + 1)) := by
  have h0 := PiLp.hasFDerivAt_apply (𝕜 := ℝ) 2 v (0 : Fin 3)
  have h1 := PiLp.hasFDerivAt_apply (𝕜 := ℝ) 2 v (1 : Fin 3)
  have hr := ((h0.pow 2).add (h1.pow 2)).pow j
  have hn := (((hasStrictFDerivAt_norm_sq v).hasFDerivAt.const_mul (4 * π ^ 2)).const_add
    1).pow k
  have hpos : (0 : ℝ) < 1 + 4 * π ^ 2 * ‖v‖ ^ 2 := by positivity
  have h : HasFDerivAt (fun v : V ↦
      (v 0 ^ 2 + v 1 ^ 2) ^ j * ((1 + 4 * π ^ 2 * ‖v‖ ^ 2) ^ k)⁻¹) _ v :=
    hr.mul ((hasFDerivAt_inv (pow_ne_zero k hpos.ne')).comp v hn)
  have e : (fun v : V ↦ (v 0 ^ 2 + v 1 ^ 2) ^ j / (1 + 4 * π ^ 2 * ‖v‖ ^ 2) ^ k) =
      fun v ↦ (v 0 ^ 2 + v 1 ^ 2) ^ j * ((1 + 4 * π ^ 2 * ‖v‖ ^ 2) ^ k)⁻¹ := by
    funext v
    rw [div_eq_mul_inv]
  rw [e, h.fderiv]
  have hin : ⟪v, w⟫_ℝ = v 0 * w 0 + v 1 * w 1 := by
    simp [PiLp.inner_apply, Fin.sum_univ_three, hw, mul_comm]
  rcases k with _ | k
  · simp
    ring
  · simp [hin]
    field_simp
    ring

/-- A combination `a mⱼₖ + b mⱼ'ₖ'` of planar monomials is differentiable and has the planar
gradient of `EuclideanSpace.fderiv_planarMonomial`. -/
theorem EuclideanSpace.planarGradient_of_eq {P : V → ℝ} (a b : ℝ) (j k j' k' : ℕ)
    (hP : ∀ v : V, P v = a * ((v 0 ^ 2 + v 1 ^ 2) ^ j / (1 + 4 * π ^ 2 * ‖v‖ ^ 2) ^ k) +
      b * ((v 0 ^ 2 + v 1 ^ 2) ^ j' / (1 + 4 * π ^ 2 * ‖v‖ ^ 2) ^ k')) :
    Differentiable ℝ P ∧ ∀ v w : V, w 2 = 0 → fderiv ℝ P v w = (v 0 * w 0 + v 1 * w 1) *
      (a * (2 * j * (v 0 ^ 2 + v 1 ^ 2) ^ (j - 1) / (1 + 4 * π ^ 2 * ‖v‖ ^ 2) ^ k -
          8 * π ^ 2 * k * (v 0 ^ 2 + v 1 ^ 2) ^ j / (1 + 4 * π ^ 2 * ‖v‖ ^ 2) ^ (k + 1)) +
        b * (2 * j' * (v 0 ^ 2 + v 1 ^ 2) ^ (j' - 1) / (1 + 4 * π ^ 2 * ‖v‖ ^ 2) ^ k' -
          8 * π ^ 2 * k' * (v 0 ^ 2 + v 1 ^ 2) ^ j' / (1 + 4 * π ^ 2 * ‖v‖ ^ 2) ^ (k' + 1))) := by
  have hP' : P = fun v : V ↦ a * ((v 0 ^ 2 + v 1 ^ 2) ^ j / (1 + 4 * π ^ 2 * ‖v‖ ^ 2) ^ k) +
      b * ((v 0 ^ 2 + v 1 ^ 2) ^ j' / (1 + 4 * π ^ 2 * ‖v‖ ^ 2) ^ k') := funext hP
  have d1 := EuclideanSpace.differentiable_planarMonomial j k
  have d2 := EuclideanSpace.differentiable_planarMonomial j' k'
  subst hP'
  refine ⟨(d1.const_mul a).add (d2.const_mul b), fun v w hw ↦ ?_⟩
  have h : HasFDerivAt (fun v : V ↦
      a * ((v 0 ^ 2 + v 1 ^ 2) ^ j / (1 + 4 * π ^ 2 * ‖v‖ ^ 2) ^ k) +
        b * ((v 0 ^ 2 + v 1 ^ 2) ^ j' / (1 + 4 * π ^ 2 * ‖v‖ ^ 2) ^ k')) _ v :=
    ((d1 v).hasFDerivAt.const_mul a).add ((d2 v).hasFDerivAt.const_mul b)
  rw [h.fderiv]
  simp only [add_apply, smul_apply, smul_eq_mul,
    EuclideanSpace.fderiv_planarMonomial _ _ v w hw]
  ring

end PlanarMonomial

/-! ### Moments of `(1 + 4π² ‖v‖²)⁻ᵏ` -/

section Moments

local notation "V" => EuclideanSpace ℝ (Fin 3)

/-- **The integral of a line derivative vanishes**: if `g` and `g'` are integrable for an
additive Haar measure and `g'` is the derivative of `g` along `w` everywhere, then `∫ g' = 0`. -/
theorem integral_eq_zero_of_hasLineDerivAt_of_integrable {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} [μ.IsAddHaarMeasure] {g g' : E → ℝ} {w : E} (hg : Integrable g μ)
    (hg' : Integrable g' μ) (hd : ∀ x, HasLineDerivAt ℝ g (g' x) x w) :
    ∫ x, g' x ∂μ = 0 := by
  have h := integral_bilinear_hasLineDerivAt_right_eq_neg_left_of_integrable
    (f := fun _ ↦ (1 : ℝ)) (f' := fun _ ↦ 0) (g := g) (g' := g') (v := w)
    (B := ContinuousLinearMap.mul ℝ ℝ) (μ := μ) (by simp) (by simpa using hg') (by simpa using hg)
    (fun x _ ↦ hasDerivAt_const (0 : ℝ) (1 : ℝ))
    (fun x _ ↦ hd x)
  simpa using h

/-- `|vᵢ| ≤ 1 + 4π² ‖v‖²`. -/
theorem EuclideanSpace.abs_apply_le_one_add_four_pi_sq_mul_norm_sq (v : V) (i : Fin 3) :
    |v i| ≤ 1 + 4 * π ^ 2 * ‖v‖ ^ 2 := by
  have h1 : |v i| ≤ ‖v‖ := by
    simpa [Real.norm_eq_abs] using PiLp.norm_apply_le v i
  have hpi : 1 ≤ π ^ 2 := by nlinarith [Real.two_le_pi]
  nlinarith [sq_nonneg (‖v‖ - 1), norm_nonneg v, mul_le_mul_of_nonneg_right hpi
    (sq_nonneg ‖v‖)]

/-- Monomials of degree `p + q` against `(1 + 4π² ‖v‖²)⁻ᵏ` are integrable on `ℝ³` when
`p + q + 2 ≤ k`. -/
theorem EuclideanSpace.integrable_apply_pow_mul_apply_pow_div (i j : Fin 3) {p q k : ℕ}
    (hk : p + q + 2 ≤ k) :
    Integrable fun v : V ↦ v i ^ p * v j ^ q / (1 + 4 * π ^ 2 * ‖v‖ ^ 2) ^ k := by
  have hV : Module.finrank ℝ V = 3 := by simp
  have hb := integrable_inv_sq_add_four_pi_sq_mul_norm_sq_sq hV one_pos
  refine hb.mono' (Measurable.aestronglyMeasurable (by fun_prop)) (ae_of_all _ fun v ↦ ?_)
  have hn : (1 : ℝ) ≤ 1 + 4 * π ^ 2 * ‖v‖ ^ 2 := by
    have : 0 ≤ 4 * π ^ 2 * ‖v‖ ^ 2 := by positivity
    linarith
  set n := 1 + 4 * π ^ 2 * ‖v‖ ^ 2
  have hn0 : 0 < n := by linarith
  have hi := EuclideanSpace.abs_apply_le_one_add_four_pi_sq_mul_norm_sq v i
  have hj := EuclideanSpace.abs_apply_le_one_add_four_pi_sq_mul_norm_sq v j
  have hpq : |v i ^ p * v j ^ q| ≤ n ^ (p + q) := by
    rw [abs_mul, abs_pow, abs_pow, pow_add]
    exact mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) hi p) (pow_le_pow_left₀ (abs_nonneg _) hj q)
      (by positivity) (by positivity)
  rw [Real.norm_eq_abs, abs_div, abs_of_pos (pow_pos hn0 k), one_pow]
  rw [div_le_iff₀ (pow_pos hn0 k)]
  calc |v i ^ p * v j ^ q| ≤ n ^ (p + q) := hpq
    _ = (n ^ 2)⁻¹ * n ^ (p + q + 2) := by
      rw [pow_add n (p + q) 2]
      field_simp
    _ ≤ (n ^ 2)⁻¹ * n ^ k := by
      gcongr

/-- `(1 + 4π² ‖v‖²)⁻ᵏ` is integrable on `ℝ³` for `k ≥ 2`. -/
theorem EuclideanSpace.integrable_inv_one_add_four_pi_sq_mul_norm_sq_pow {k : ℕ} (hk : 2 ≤ k) :
    Integrable fun v : V ↦ ((1 + 4 * π ^ 2 * ‖v‖ ^ 2) ^ k)⁻¹ := by
  have h := EuclideanSpace.integrable_apply_pow_mul_apply_pow_div 0 0 (p := 0) (q := 0)
    (k := k) (by omega)
  simpa using h

/-- Radial form: `∫_{ℝ³} (1 + 4π² ‖v‖²)⁻ᵏ = 4π ∫₀^∞ r² (1 + 4π² r²)⁻ᵏ dr`. -/
theorem EuclideanSpace.integral_inv_one_add_four_pi_sq_mul_norm_sq_pow_eq (k : ℕ) :
    ∫ v : V, ((1 + 4 * π ^ 2 * ‖v‖ ^ 2) ^ k)⁻¹ =
      4 * π * ∫ r in Ioi (0 : ℝ), r ^ 2 * ((1 + 4 * π ^ 2 * r ^ 2) ^ k)⁻¹ := by
  have hV : Module.finrank ℝ V = 3 := by simp
  have : Nontrivial V := Module.nontrivial_of_finrank_eq_succ hV
  have hball : (volume : Measure V).real (Metric.ball 0 1) = 4 * π / 3 := by
    rw [measureReal_def, InnerProductSpace.volume_ball_of_dim_odd (k := 1) (by rw [hV]) 0 1, hV]
    norm_num
    rw [ENNReal.toReal_ofReal (by positivity)]
    ring
  have h := integral_fun_norm_addHaar (volume : Measure V)
    (fun r : ℝ ↦ ((1 + 4 * π ^ 2 * r ^ 2) ^ k)⁻¹)
  rw [hV, hball] at h
  rw [h]
  simp only [smul_eq_mul, nsmul_eq_mul]
  norm_num
  ring

/-- `r ↦ r² (1 + 4π² r²)⁻ᵏ` is integrable on `(0, ∞)` for `k ≥ 2`. -/
theorem Real.integrableOn_sq_mul_inv_one_add_four_pi_sq_mul_sq_pow {k : ℕ} (hk : 2 ≤ k) :
    IntegrableOn (fun r : ℝ ↦ r ^ 2 * ((1 + 4 * π ^ 2 * r ^ 2) ^ k)⁻¹) (Ioi 0) := by
  have hV : Module.finrank ℝ V = 3 := by simp
  have : Nontrivial V := Module.nontrivial_of_finrank_eq_succ hV
  have h := (integrable_fun_norm_addHaar (volume : Measure V)
    (f := fun r : ℝ ↦ ((1 + 4 * π ^ 2 * r ^ 2) ^ k)⁻¹)).1
    (EuclideanSpace.integrable_inv_one_add_four_pi_sq_mul_norm_sq_pow hk)
  simpa [hV] using h

/-- The radial recursion `2k J_{k+1} = (2k - 3) J_k` for
`J_k = ∫₀^∞ r² (1 + 4π² r²)⁻ᵏ dr`, `k ≥ 2`. -/
theorem Real.integral_Ioi_sq_mul_inv_one_add_four_pi_sq_mul_sq_pow_succ {k : ℕ} (hk : 2 ≤ k) :
    2 * (k : ℝ) * ∫ r in Ioi (0 : ℝ), r ^ 2 * ((1 + 4 * π ^ 2 * r ^ 2) ^ (k + 1))⁻¹ =
      (2 * (k : ℝ) - 3) * ∫ r in Ioi (0 : ℝ), r ^ 2 * ((1 + 4 * π ^ 2 * r ^ 2) ^ k)⁻¹ := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2, by omega⟩
  have hi1 := Real.integrableOn_sq_mul_inv_one_add_four_pi_sq_mul_sq_pow (k := m + 2) (by omega)
  have hi2 := Real.integrableOn_sq_mul_inv_one_add_four_pi_sq_mul_sq_pow (k := m + 2 + 1) (by omega)
  have hderiv : ∀ r ∈ Ici (0 : ℝ), HasDerivAt
      (fun r : ℝ ↦ r ^ 3 * ((1 + 4 * π ^ 2 * r ^ 2) ^ (m + 2))⁻¹)
      ((3 - 2 * ((m : ℝ) + 2)) * (r ^ 2 * ((1 + 4 * π ^ 2 * r ^ 2) ^ (m + 2))⁻¹) +
        2 * ((m : ℝ) + 2) * (r ^ 2 * ((1 + 4 * π ^ 2 * r ^ 2) ^ (m + 2 + 1))⁻¹)) r := by
    intro r _
    have hn : (0 : ℝ) < 1 + 4 * π ^ 2 * r ^ 2 := by positivity
    have h1 : HasDerivAt (fun r : ℝ ↦ (1 + 4 * π ^ 2 * r ^ 2) ^ (m + 2)) _ r :=
      (((hasDerivAt_pow 2 r).const_mul (4 * π ^ 2)).const_add 1).pow (m + 2)
    have h2 := (hasDerivAt_pow 3 r).mul (h1.inv (pow_ne_zero _ hn.ne'))
    convert h2 using 1
    simp only [show m + 2 - 1 = m + 1 by omega, show 3 - 1 = 2 from rfl,
      show 2 - 1 = 1 from rfl, Pi.inv_apply, pow_one]
    push_cast
    field_simp
    ring
  have hlim : Tendsto (fun r : ℝ ↦ r ^ 3 * ((1 + 4 * π ^ 2 * r ^ 2) ^ (m + 2))⁻¹) atTop
      (𝓝 0) := by
    have hpi : 0 < π := pi_pos
    have h : Tendsto (fun r : ℝ ↦ (16 * π ^ 4 * r)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_id.const_mul_atTop (by positivity))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h ?_ ?_
    · filter_upwards [eventually_ge_atTop 0] with r hr
      positivity
    · filter_upwards [eventually_gt_atTop 0] with r hr
      have hn : 1 ≤ 1 + 4 * π ^ 2 * r ^ 2 := by nlinarith [sq_nonneg r, sq_nonneg π]
      have hle : (4 * π ^ 2 * r ^ 2) ^ 2 ≤ (1 + 4 * π ^ 2 * r ^ 2) ^ (m + 2) := by
        calc (4 * π ^ 2 * r ^ 2) ^ 2 ≤ (1 + 4 * π ^ 2 * r ^ 2) ^ 2 := by
              gcongr
              linarith
          _ ≤ (1 + 4 * π ^ 2 * r ^ 2) ^ (m + 2) := pow_le_pow_right₀ hn (by omega)
      calc r ^ 3 * ((1 + 4 * π ^ 2 * r ^ 2) ^ (m + 2))⁻¹ ≤ r ^ 3 * ((4 * π ^ 2 * r ^ 2) ^ 2)⁻¹ := by
            gcongr
        _ = (16 * π ^ 4 * r)⁻¹ := by
            field_simp
            norm_num
  have h := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv
    ((hi1.const_mul _).add (hi2.const_mul _)) hlim
  rw [integral_add (hi1.const_mul _) (hi2.const_mul _), integral_const_mul,
    integral_const_mul] at h
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul, sub_zero] at h
  push_cast
  linear_combination h

/-- `2k ∫_{ℝ³} N⁻ᵏ⁻¹ = (2k - 3) ∫_{ℝ³} N⁻ᵏ` for `N = 1 + 4π² ‖v‖²`, `k ≥ 2`. -/
theorem EuclideanSpace.integral_inv_one_add_four_pi_sq_mul_norm_sq_pow_succ {k : ℕ}
    (hk : 2 ≤ k) :
    2 * (k : ℝ) * ∫ v : V, ((1 + 4 * π ^ 2 * ‖v‖ ^ 2) ^ (k + 1))⁻¹ =
      (2 * (k : ℝ) - 3) * ∫ v : V, ((1 + 4 * π ^ 2 * ‖v‖ ^ 2) ^ k)⁻¹ := by
  rw [EuclideanSpace.integral_inv_one_add_four_pi_sq_mul_norm_sq_pow_eq,
    EuclideanSpace.integral_inv_one_add_four_pi_sq_mul_norm_sq_pow_eq]
  linear_combination (4 * π) * Real.integral_Ioi_sq_mul_inv_one_add_four_pi_sq_mul_sq_pow_succ hk

/-- `∫_{ℝ³} (1 + 4π² ‖v‖²)⁻⁵ = 5 / (512π)`. -/
theorem EuclideanSpace.integral_inv_one_add_four_pi_sq_mul_norm_sq_pow_five :
    ∫ v : V, ((1 + 4 * π ^ 2 * ‖v‖ ^ 2) ^ 5)⁻¹ = 5 / (512 * π) := by
  have h2 := integral_inv_sq_add_four_pi_sq_mul_norm_sq_sq
    (show Module.finrank ℝ V = 3 by simp) one_pos
  simp only [one_pow, mul_one] at h2
  have h3 := EuclideanSpace.integral_inv_one_add_four_pi_sq_mul_norm_sq_pow_succ (k := 2) le_rfl
  have h4 := EuclideanSpace.integral_inv_one_add_four_pi_sq_mul_norm_sq_pow_succ (k := 3)
    (by norm_num)
  have h5 := EuclideanSpace.integral_inv_one_add_four_pi_sq_mul_norm_sq_pow_succ (k := 4)
    (by norm_num)
  norm_num at h3 h4 h5
  rw [h2] at h3
  generalize ∫ v : V, ((1 + 4 * π ^ 2 * ‖v‖ ^ 2) ^ 3)⁻¹ = I3 at h3 h4
  generalize ∫ v : V, ((1 + 4 * π ^ 2 * ‖v‖ ^ 2) ^ 4)⁻¹ = I4 at h4 h5
  generalize ∫ v : V, ((1 + 4 * π ^ 2 * ‖v‖ ^ 2) ^ 5)⁻¹ = I5 at h5 ⊢
  have hpi := pi_pos
  field_simp at h3 ⊢
  linear_combination 5 * h3 + 160 * π / 3 * h4 + 64 * π * h5

/-- **Coordinate integration by parts**: for `i ≠ j` and `a + b + 3 ≤ k`,
`(a + 1) ∫ vᵢᵃ vⱼᵇ / Nᵏ = 8π² k ∫ vᵢᵃ⁺² vⱼᵇ / Nᵏ⁺¹`, `N = 1 + 4π² ‖v‖²`. -/
theorem EuclideanSpace.integral_apply_pow_mul_apply_pow_div_eq {i j : Fin 3} (hij : i ≠ j)
    {a b k : ℕ} (hk : a + b + 3 ≤ k) :
    (a + 1 : ℝ) * ∫ v : V, v i ^ a * v j ^ b / (1 + 4 * π ^ 2 * ‖v‖ ^ 2) ^ k =
      8 * π ^ 2 * k * ∫ v : V, v i ^ (a + 2) * v j ^ b / (1 + 4 * π ^ 2 * ‖v‖ ^ 2) ^ (k + 1) := by
  have i1 := EuclideanSpace.integrable_apply_pow_mul_apply_pow_div i j (p := a) (q := b) (k := k)
    (by omega)
  have i2 := EuclideanSpace.integrable_apply_pow_mul_apply_pow_div i j (p := a + 2) (q := b)
    (k := k + 1) (by omega)
  have i0 := EuclideanSpace.integrable_apply_pow_mul_apply_pow_div i j (p := a + 1) (q := b)
    (k := k) (by omega)
  have hd : ∀ v : V, HasLineDerivAt ℝ
      (fun v : V ↦ v i ^ (a + 1) * v j ^ b / (1 + 4 * π ^ 2 * ‖v‖ ^ 2) ^ k)
      ((a + 1 : ℝ) * (v i ^ a * v j ^ b / (1 + 4 * π ^ 2 * ‖v‖ ^ 2) ^ k) -
        8 * π ^ 2 * k * (v i ^ (a + 2) * v j ^ b / (1 + 4 * π ^ 2 * ‖v‖ ^ 2) ^ (k + 1)))
      v (EuclideanSpace.single i 1) := by
    intro v
    have hi := PiLp.hasFDerivAt_apply (𝕜 := ℝ) 2 v i
    have hj := PiLp.hasFDerivAt_apply (𝕜 := ℝ) 2 v j
    have hn := (((hasStrictFDerivAt_norm_sq v).hasFDerivAt.const_mul (4 * π ^ 2)).const_add
      1).pow k
    have hpos : (0 : ℝ) < 1 + 4 * π ^ 2 * ‖v‖ ^ 2 := by positivity
    have h : HasFDerivAt (fun v : V ↦
        v i ^ (a + 1) * v j ^ b * ((1 + 4 * π ^ 2 * ‖v‖ ^ 2) ^ k)⁻¹) _ v :=
      ((hi.pow (a + 1)).mul (hj.pow b)).mul ((hasFDerivAt_inv (pow_ne_zero k hpos.ne')).comp v hn)
    have e : (fun v : V ↦ v i ^ (a + 1) * v j ^ b / (1 + 4 * π ^ 2 * ‖v‖ ^ 2) ^ k) =
        fun v ↦ v i ^ (a + 1) * v j ^ b * ((1 + 4 * π ^ 2 * ‖v‖ ^ 2) ^ k)⁻¹ := by
      funext v
      rw [div_eq_mul_inv]
    rw [e]
    convert h.hasLineDerivAt (EuclideanSpace.single i 1) using 1
    have hin : ⟪v, EuclideanSpace.single i (1 : ℝ)⟫_ℝ = v i := by
      simp [EuclideanSpace.inner_single_right]
    simp [hin, hij.symm]
    obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
    simp only [Nat.add_sub_cancel]
    field_simp
    ring
  have h0 := integral_eq_zero_of_hasLineDerivAt_of_integrable i0
    ((i1.const_mul _).sub (i2.const_mul _)) hd
  simp only [Pi.sub_apply] at h0
  rw [integral_sub (i1.const_mul _) (i2.const_mul _), integral_const_mul,
    integral_const_mul] at h0
  linear_combination h0

/-- The trace density `128π⁴ q (5q - 2N) / N⁷` of the fourth constant-field jet, with
`N = 1 + 4π² ‖v‖²` and `q = 4π² (v₀² + v₁²)`, as moments of `N`. -/
theorem EuclideanSpace.constFieldDensity_eq (v : V) :
    128 * π ^ 4 * (4 * π ^ 2 * (v 0 ^ 2 + v 1 ^ 2)) *
        (5 * (4 * π ^ 2 * (v 0 ^ 2 + v 1 ^ 2)) - 2 * (1 + 4 * π ^ 2 * ‖v‖ ^ 2)) /
          (1 + 4 * π ^ 2 * ‖v‖ ^ 2) ^ 7 =
      10240 * π ^ 8 * (v 0 ^ 4 / (1 + 4 * π ^ 2 * ‖v‖ ^ 2) ^ 7) +
        20480 * π ^ 8 * (v 0 ^ 2 * v 1 ^ 2 / (1 + 4 * π ^ 2 * ‖v‖ ^ 2) ^ 7) +
        10240 * π ^ 8 * (v 1 ^ 4 / (1 + 4 * π ^ 2 * ‖v‖ ^ 2) ^ 7) -
        1024 * π ^ 6 * (v 0 ^ 2 / (1 + 4 * π ^ 2 * ‖v‖ ^ 2) ^ 6) -
        1024 * π ^ 6 * (v 1 ^ 2 / (1 + 4 * π ^ 2 * ‖v‖ ^ 2) ^ 6) := by
  have : (0 : ℝ) < 1 + 4 * π ^ 2 * ‖v‖ ^ 2 := by positivity
  field_simp
  ring

/-- The trace density of the fourth constant-field jet is integrable on `ℝ³`. -/
theorem EuclideanSpace.integrable_constFieldDensity :
    Integrable fun v : V ↦ 128 * π ^ 4 * (4 * π ^ 2 * (v 0 ^ 2 + v 1 ^ 2)) *
        (5 * (4 * π ^ 2 * (v 0 ^ 2 + v 1 ^ 2)) - 2 * (1 + 4 * π ^ 2 * ‖v‖ ^ 2)) /
          (1 + 4 * π ^ 2 * ‖v‖ ^ 2) ^ 7 := by
  have t1 := EuclideanSpace.integrable_apply_pow_mul_apply_pow_div 0 1 (p := 4) (q := 0)
    (k := 7) (by norm_num)
  have t2 := EuclideanSpace.integrable_apply_pow_mul_apply_pow_div 0 1 (p := 2) (q := 2)
    (k := 7) (by norm_num)
  have t3 := EuclideanSpace.integrable_apply_pow_mul_apply_pow_div 1 0 (p := 4) (q := 0)
    (k := 7) (by norm_num)
  have t4 := EuclideanSpace.integrable_apply_pow_mul_apply_pow_div 0 1 (p := 2) (q := 0)
    (k := 6) (by norm_num)
  have t5 := EuclideanSpace.integrable_apply_pow_mul_apply_pow_div 1 0 (p := 2) (q := 0)
    (k := 6) (by norm_num)
  simp only [pow_zero, mul_one] at t1 t3 t4 t5
  simp_rw [EuclideanSpace.constFieldDensity_eq]
  exact (((((t1.const_mul _).add (t2.const_mul _)).add (t3.const_mul _)).sub
    (t4.const_mul _)).sub (t5.const_mul _))

/-- **The integral of the trace density of the fourth constant-field jet**:
`∫_{ℝ³} 128π⁴ q (5q - 2N) / N⁷ = -π³/12`. -/
theorem EuclideanSpace.integral_constFieldDensity :
    ∫ v : V, 128 * π ^ 4 * (4 * π ^ 2 * (v 0 ^ 2 + v 1 ^ 2)) *
        (5 * (4 * π ^ 2 * (v 0 ^ 2 + v 1 ^ 2)) - 2 * (1 + 4 * π ^ 2 * ‖v‖ ^ 2)) /
          (1 + 4 * π ^ 2 * ‖v‖ ^ 2) ^ 7 = -(π ^ 3 / 12) := by
  have t1 := EuclideanSpace.integrable_apply_pow_mul_apply_pow_div 0 1 (p := 4) (q := 0)
    (k := 7) (by norm_num)
  have t2 := EuclideanSpace.integrable_apply_pow_mul_apply_pow_div 0 1 (p := 2) (q := 2)
    (k := 7) (by norm_num)
  have t3 := EuclideanSpace.integrable_apply_pow_mul_apply_pow_div 1 0 (p := 4) (q := 0)
    (k := 7) (by norm_num)
  have t4 := EuclideanSpace.integrable_apply_pow_mul_apply_pow_div 0 1 (p := 2) (q := 0)
    (k := 6) (by norm_num)
  have t5 := EuclideanSpace.integrable_apply_pow_mul_apply_pow_div 1 0 (p := 2) (q := 0)
    (k := 6) (by norm_num)
  simp only [pow_zero, mul_one] at t1 t3 t4 t5
  have hA := EuclideanSpace.integral_apply_pow_mul_apply_pow_div_eq (i := 0) (j := 1)
    (by decide) (a := 0) (b := 0) (k := 5) (by norm_num)
  have hA' := EuclideanSpace.integral_apply_pow_mul_apply_pow_div_eq (i := 1) (j := 0)
    (by decide) (a := 0) (b := 0) (k := 5) (by norm_num)
  have hB := EuclideanSpace.integral_apply_pow_mul_apply_pow_div_eq (i := 0) (j := 1)
    (by decide) (a := 2) (b := 0) (k := 6) (by norm_num)
  have hB' := EuclideanSpace.integral_apply_pow_mul_apply_pow_div_eq (i := 1) (j := 0)
    (by decide) (a := 2) (b := 0) (k := 6) (by norm_num)
  have hC := EuclideanSpace.integral_apply_pow_mul_apply_pow_div_eq (i := 0) (j := 1)
    (by decide) (a := 0) (b := 2) (k := 6) (by norm_num)
  have h5 := EuclideanSpace.integral_inv_one_add_four_pi_sq_mul_norm_sq_pow_five
  simp only [pow_zero, mul_one, one_mul, ← one_div, Nat.reduceAdd, Nat.cast_zero, zero_add,
    Nat.cast_ofNat] at hA hA' hB hB' hC h5
  simp_rw [EuclideanSpace.constFieldDensity_eq]
  rw [integral_sub _ (t5.const_mul _), integral_sub _ (t4.const_mul _),
    integral_add _ (t3.const_mul _), integral_add (t1.const_mul _) (t2.const_mul _),
    integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul,
    integral_const_mul]
  rotate_left
  · exact (t1.const_mul _).add (t2.const_mul _)
  · exact ((t1.const_mul _).add (t2.const_mul _)).add (t3.const_mul _)
  · exact (((t1.const_mul _).add (t2.const_mul _)).add (t3.const_mul _)).sub (t4.const_mul _)
  have h5' : 512 * π * ∫ v : V, 1 / (1 + 4 * π ^ 2 * ‖v‖ ^ 2) ^ 5 = 5 := by
    rw [h5]
    field_simp
  linear_combination (-(640 / 3) * π ^ 6) * hB + (-(640 / 3) * π ^ 6) * hB' +
    (-(1280 / 3) * π ^ 6) * hC + (48 / 5 * π ^ 4) * hA + (-(16 / 15) * π ^ 4) * hA' +
    (-(π ^ 3 / 60)) * h5'

end Moments

namespace ContinuousLinearMap

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]

/-! ### Clifford relations -/

section Clifford

variable {d : ℕ} {γ : Fin d → F →L[ℂ] F}

/-- `γ · eμ = γ_μ`. -/
theorem cliffordDot_single (μ : Fin d) : cliffordDot γ (EuclideanSpace.single μ 1) = γ μ := by
  simp [cliffordDot]

/-- The Clifford contraction is smooth (it is linear). -/
theorem contDiff_cliffordDot {n : WithTop ℕ∞} : ContDiff ℝ n (cliffordDot γ) := by
  have : cliffordDot γ = fun ξ : EuclideanSpace ℝ (Fin d) ↦
      ∑ μ, (EuclideanSpace.proj μ ξ) • γ μ := by
    funext ξ
    simp [cliffordDot, Complex.coe_smul]
  rw [this]
  exact ContDiff.sum fun μ _ ↦
    ((EuclideanSpace.proj μ : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ).contDiff (n := n)).smul
      contDiff_const

/-- At unit mass, `diracSymbol γ 1 ξ = (1 + 4π² ‖ξ‖²)⁻¹ (1 - 2πi γ·ξ)`. -/
theorem diracSymbol_one (ξ : EuclideanSpace ℝ (Fin d)) :
    diracSymbol γ 1 ξ = (((1 + 4 * π ^ 2 * ‖ξ‖ ^ 2)⁻¹ : ℝ) : ℂ) •
      (1 - (2 * π * Complex.I : ℂ) • cliffordDot γ ξ) := by
  simp [diracSymbol]

variable [CompleteSpace F]

/-- **Polarization**: `(γ·ξ)(γ·η) + (γ·η)(γ·ξ) = 2 ⟪ξ, η⟫`. -/
theorem IsCliffordFamily.cliffordDot_mul_add_mul (hγ : IsCliffordFamily γ)
    (ξ η : EuclideanSpace ℝ (Fin d)) :
    cliffordDot γ ξ * cliffordDot γ η + cliffordDot γ η * cliffordDot γ ξ =
      ((2 * ⟪ξ, η⟫_ℝ : ℝ) : ℂ) • 1 := by
  have h := hγ.cliffordDot_mul_self (ξ + η)
  rw [cliffordDot_add, norm_add_sq_real, add_mul, mul_add, mul_add, hγ.cliffordDot_mul_self ξ,
    hγ.cliffordDot_mul_self η] at h
  push_cast at h ⊢
  linear_combination (norm := module) h

/-- `γ_μ² = 1`. -/
theorem IsCliffordFamily.mul_self (hγ : IsCliffordFamily γ) (μ : Fin d) : γ μ * γ μ = 1 := by
  have h := hγ.anticomm μ μ
  simp only [↓reduceIte] at h
  have h2 : (2 : ℂ) • (γ μ * γ μ) = (2 : ℂ) • 1 := by
    rw [two_smul, two_smul, h, one_add_one_eq_two]
  exact smul_right_injective _ two_ne_zero h2

/-- `γ_μ γ_ν = -γ_ν γ_μ` for `μ ≠ ν`. -/
theorem IsCliffordFamily.mul_eq_neg_mul (hγ : IsCliffordFamily γ) {μ ν : Fin d} (h : μ ≠ ν) :
    γ μ * γ ν = -(γ ν * γ μ) := by
  have := hγ.anticomm μ ν
  simp only [h, ↓reduceIte] at this
  exact eq_neg_of_add_eq_zero_left this

/-- The members of a Clifford family with at least two members are traceless. -/
theorem IsCliffordFamily.trace_eq_zero [FiniteDimensional ℂ F] (hγ : IsCliffordFamily γ)
    {μ ν : Fin d} (h : μ ≠ ν) : LinearMap.trace ℂ F (γ μ) = 0 := by
  have h1 : LinearMap.trace ℂ F (γ μ) =
      LinearMap.trace ℂ F (γ ν * (γ μ * γ ν) : F →L[ℂ] F) := by
    rw [toLinearMap_mul, LinearMap.trace_mul_comm, ← toLinearMap_mul, mul_assoc, hγ.mul_self,
      mul_one]
  rw [hγ.mul_eq_neg_mul h, mul_neg, ← mul_assoc, hγ.mul_self, one_mul, toLinearMap_neg,
    map_neg] at h1
  linear_combination h1 / 2

end Clifford

/-! ### The constant field in three dimensions -/

section ThreeDimensional

local notation "V" => EuclideanSpace ℝ (Fin 3)

variable {γ : Fin 3 → F →L[ℂ] F}

/-- The vertex of the constant unit magnetic field `B = e₂` in the symmetric gauge
`a(z) = ½ e₂ × z`, acting on operator fields in momentum space:
`𝒱 g = ½ (γ₁ ∂_{-e₀} g - γ₀ ∂_{-e₁} g)`. -/
noncomputable def constFieldVertex (γ : Fin 3 → F →L[ℂ] F)
    (g : EuclideanSpace ℝ (Fin 3) → F →L[ℂ] F) (v : EuclideanSpace ℝ (Fin 3)) : F →L[ℂ] F :=
  (1 / 2 : ℂ) • (γ 1 * fderiv ℝ g v (-EuclideanSpace.single 0 1) -
    γ 0 * fderiv ℝ g v (-EuclideanSpace.single 1 1))

/-- The constant-field jets of the Dirac symbol: `f₀ = ŝ₁`, `f_{k+1} = ŝ₁ 𝒱 f_k`. -/
noncomputable def diracFieldJet (γ : Fin 3 → F →L[ℂ] F) :
    ℕ → EuclideanSpace ℝ (Fin 3) → F →L[ℂ] F
  | 0 => diracSymbol γ 1
  | k + 1 => fun v ↦ diracSymbol γ 1 v * constFieldVertex γ (diracFieldJet γ k) v

/-- `f₀ = ŝ`. -/
@[simp]
theorem diracFieldJet_zero : diracFieldJet γ 0 = diracSymbol γ 1 :=
  rfl

/-- `f_{k+1} = ŝ 𝒱 f_k`. -/
theorem diracFieldJet_succ (k : ℕ) :
    diracFieldJet γ (k + 1) =
      fun v ↦ diracSymbol γ 1 v * constFieldVertex γ (diracFieldJet γ k) v :=
  rfl

/-- The vertex of a smooth field is smooth. -/
theorem contDiff_constFieldVertex {g : V → F →L[ℂ] F} {n : WithTop ℕ∞} (hg : ContDiff ℝ ⊤ g) :
    ContDiff ℝ n (constFieldVertex γ g) := by
  have h := hg.fderiv_right (m := ⊤) le_rfl
  have : ContDiff ℝ ⊤ (constFieldVertex γ g) := by
    unfold constFieldVertex
    fun_prop
  exact this.of_le le_top

/-- **The jets are smooth**: `ContDiff ℝ n` for every `n : WithTop ℕ∞`, including `ω`. -/
theorem contDiff_diracFieldJet (k : ℕ) {n : WithTop ℕ∞} : ContDiff ℝ n (diracFieldJet γ k) := by
  suffices h : ContDiff ℝ ⊤ (diracFieldJet γ k) from h.of_le le_top
  induction k with
  | zero => exact contDiff_diracSymbol γ one_ne_zero
  | succ k ih =>
    exact (contDiff_diracSymbol γ one_ne_zero).mul (contDiff_constFieldVertex ih)

/-- `v₀ γ₁ - v₁ γ₀ = γ·(e₂ × v)`. -/
theorem smul_sub_smul_eq_cliffordDot (v : V) :
    (v 0 : ℂ) • γ 1 - (v 1 : ℂ) • γ 0 =
      cliffordDot γ (v 0 • EuclideanSpace.single 1 1 - v 1 • EuclideanSpace.single 0 1) := by
  rw [cliffordDot_sub, cliffordDot_smul, cliffordDot_smul, cliffordDot_single, cliffordDot_single]

/-- The derivative of `v ↦ φ(v) (1 - 2πi γ·v) A + ψ(v) (v₀ γ₁ - v₁ γ₀) B`. -/
theorem fderiv_smul_sub_mul_add_smul {φ ψ : V → ℝ} {v : V} (hφ : DifferentiableAt ℝ φ v)
    (hψ : DifferentiableAt ℝ ψ v) (A B : F →L[ℂ] F) (w : V) :
    fderiv ℝ (fun u ↦ (φ u : ℂ) • ((1 - (2 * π * Complex.I : ℂ) • cliffordDot γ u) * A) +
      (ψ u : ℂ) • (((u 0 : ℂ) • γ 1 - (u 1 : ℂ) • γ 0) * B)) v w =
    (fderiv ℝ φ v w : ℂ) • ((1 - (2 * π * Complex.I : ℂ) • cliffordDot γ v) * A) -
      (φ v : ℂ) • ((2 * π * Complex.I : ℂ) • cliffordDot γ w * A) +
      (fderiv ℝ ψ v w : ℂ) • (((v 0 : ℂ) • γ 1 - (v 1 : ℂ) • γ 0) * B) +
      (ψ v : ℂ) • (((w 0 : ℂ) • γ 1 - (w 1 : ℂ) • γ 0) * B) := by
  set c : ℂ := 2 * π * Complex.I
  have hX := (contDiff_cliffordDot (γ := γ) (n := 1)).differentiable one_ne_zero
  have hd : DifferentiableAt ℝ (fun u ↦ (φ u : ℂ) • ((1 - c • cliffordDot γ u) * A) +
      (ψ u : ℂ) • (((u 0 : ℂ) • γ 1 - (u 1 : ℂ) • γ 0) * B)) v := by
    have h1 : DifferentiableAt ℝ (fun u ↦ (φ u : ℂ)) v :=
      Complex.ofRealCLM.differentiableAt.comp v hφ
    have h2 : DifferentiableAt ℝ (fun u ↦ (ψ u : ℂ)) v :=
      Complex.ofRealCLM.differentiableAt.comp v hψ
    have hc (i : Fin 3) : DifferentiableAt ℝ (fun u : V ↦ (u i : ℂ)) v :=
      Complex.ofRealCLM.differentiableAt.comp v
        (PiLp.hasFDerivAt_apply (𝕜 := ℝ) 2 v i).differentiableAt
    exact (h1.smul ((((hX v).const_smul c).const_sub 1).mul_const A)).add
        (h2.smul ((((hc 0).smul_const (γ 1)).sub ((hc 1).smul_const (γ 0))).mul_const B))
  rw [← hd.lineDeriv_eq_fderiv]
  apply HasLineDerivAt.lineDeriv
  have hl : HasDerivAt (fun t : ℝ ↦ v + t • w) w 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add v
  have hφt : HasDerivAt (fun t : ℝ ↦ ((φ (v + t • w) : ℝ) : ℂ)) ((fderiv ℝ φ v w : ℝ) : ℂ) 0 :=
    (hφ.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hl (by simp)).ofReal_comp
  have hψt : HasDerivAt (fun t : ℝ ↦ ((ψ (v + t • w) : ℝ) : ℂ)) ((fderiv ℝ ψ v w : ℝ) : ℂ) 0 :=
    (hψ.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hl (by simp)).ofReal_comp
  have hDt : HasDerivAt (fun t : ℝ ↦ (1 - c • cliffordDot γ (v + t • w)) * A)
      (-(c • cliffordDot γ w * A)) 0 := by
    have : (fun t : ℝ ↦ (1 - c • cliffordDot γ (v + t • w)) * A) =
        fun t : ℝ ↦ (1 - c • cliffordDot γ v) * A - t • (c • cliffordDot γ w * A) := by
      funext t
      rw [cliffordDot_add, cliffordDot_smul, ← Complex.coe_smul]
      simp only [smul_add, sub_mul, add_mul, smul_mul_assoc, smul_smul]
      module
    rw [this]
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (c • cliffordDot γ w * A)).const_sub
      ((1 - c • cliffordDot γ v) * A)
  have hJt : HasDerivAt (fun t : ℝ ↦
      ((((v + t • w) 0 : ℝ) : ℂ) • γ 1 - (((v + t • w) 1 : ℝ) : ℂ) • γ 0) * B)
      (((w 0 : ℂ) • γ 1 - (w 1 : ℂ) • γ 0) * B) 0 := by
    have : (fun t : ℝ ↦ ((((v + t • w) 0 : ℝ) : ℂ) • γ 1 - (((v + t • w) 1 : ℝ) : ℂ) • γ 0) * B) =
        fun t : ℝ ↦ ((v 0 : ℂ) • γ 1 - (v 1 : ℂ) • γ 0) * B +
          t • (((w 0 : ℂ) • γ 1 - (w 1 : ℂ) • γ 0) * B) := by
      funext t
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Complex.ofReal_add,
        Complex.ofReal_mul, ← Complex.coe_smul]
      simp only [sub_mul, add_mul, add_smul, smul_mul_assoc, smul_smul, smul_sub]
      module
    rw [this]
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const
      (((w 0 : ℂ) • γ 1 - (w 1 : ℂ) • γ 0) * B)).const_add
      (((v 0 : ℂ) • γ 1 - (v 1 : ℂ) • γ 0) * B)
  have := (hφt.smul hDt).add (hψt.smul hJt)
  unfold HasLineDerivAt
  convert this using 1
  simp only [zero_smul, add_zero]
  module

variable [CompleteSpace F]

/-- `(v₀ γ₁ - v₁ γ₀)² = v₀² + v₁²`. -/
theorem IsCliffordFamily.smul_sub_smul_mul_self (hγ : IsCliffordFamily γ) (v : V) :
    ((v 0 : ℂ) • γ 1 - (v 1 : ℂ) • γ 0) * ((v 0 : ℂ) • γ 1 - (v 1 : ℂ) • γ 0) =
      ((v 0 ^ 2 + v 1 ^ 2 : ℝ) : ℂ) • 1 := by
  rw [smul_sub_smul_eq_cliffordDot, hγ.cliffordDot_mul_self, EuclideanSpace.norm_sq_eq,
    Fin.sum_univ_three]
  simp only [PiLp.sub_apply, PiLp.smul_apply, PiLp.single_apply, Fin.isValue, zero_ne_one,
    ↓reduceIte, smul_eq_mul, mul_zero, mul_one, zero_sub, norm_neg, Real.norm_eq_abs, sq_abs,
    one_ne_zero, sub_zero, Fin.reduceEq, sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, add_zero, Complex.ofReal_add, Complex.ofReal_pow]
  rw [add_comm]

/-- `v₀ γ₁ - v₁ γ₀` anticommutes with `γ·v`. -/
theorem IsCliffordFamily.smul_sub_smul_mul_cliffordDot (hγ : IsCliffordFamily γ) (v : V) :
    ((v 0 : ℂ) • γ 1 - (v 1 : ℂ) • γ 0) * cliffordDot γ v =
      -(cliffordDot γ v * ((v 0 : ℂ) • γ 1 - (v 1 : ℂ) • γ 0)) := by
  have h := hγ.cliffordDot_mul_add_mul
    (v 0 • EuclideanSpace.single 1 1 - v 1 • EuclideanSpace.single 0 1) v
  rw [← smul_sub_smul_eq_cliffordDot] at h
  have h0 : ⟪v 0 • EuclideanSpace.single 1 1 - v 1 • EuclideanSpace.single 0 1, v⟫_ℝ = 0 := by
    simp only [inner_sub_left, inner_smul_left, EuclideanSpace.inner_single_left]
    simp
    ring
  rw [h0, mul_zero, Complex.ofReal_zero, zero_smul] at h
  exact eq_neg_of_add_eq_zero_left h

/-- `(1 - 2πi γ·v) (v₀ γ₁ - v₁ γ₀) (1 - 2πi γ·v) = (1 + 4π² ‖v‖²) (v₀ γ₁ - v₁ γ₀)`. -/
theorem IsCliffordFamily.sub_mul_smul_sub_smul_mul_sub (hγ : IsCliffordFamily γ) (v : V) :
    (1 - (2 * π * Complex.I : ℂ) • cliffordDot γ v) * ((v 0 : ℂ) • γ 1 - (v 1 : ℂ) • γ 0) *
        (1 - (2 * π * Complex.I : ℂ) • cliffordDot γ v) =
      ((1 + 4 * π ^ 2 * ‖v‖ ^ 2 : ℝ) : ℂ) • ((v 0 : ℂ) • γ 1 - (v 1 : ℂ) • γ 0) := by
  have hN := hγ.add_mul_sub 1 (-v)
  rw [cliffordDot_neg, norm_neg] at hN
  simp only [Complex.ofReal_one, one_smul, smul_neg, one_pow, sub_neg_eq_add,
    ← sub_eq_add_neg] at hN
  set J := (v 0 : ℂ) • γ 1 - (v 1 : ℂ) • γ 0
  have hJ : J * (1 - (2 * π * Complex.I : ℂ) • cliffordDot γ v) =
      (1 + (2 * π * Complex.I : ℂ) • cliffordDot γ v) * J := by
    rw [mul_sub, mul_one, mul_smul_comm, hγ.smul_sub_smul_mul_cliffordDot, add_mul, one_mul,
      smul_mul_assoc, smul_neg, sub_neg_eq_add]
  rw [mul_assoc, hJ, ← mul_assoc, hN, smul_mul_assoc, one_mul]

/-- **One step of the constant-field recursion**: if `φ, ψ` have planar gradients
`∂_w φ = (v₀ w₀ + v₁ w₁) Φ`, `∂_w ψ = (v₀ w₀ + v₁ w₁) Ψ` (for `w₂ = 0`), then on
`f = φ D̄ A + ψ (v₀γ₁ - v₁γ₀) B`, where `D̄ = 1 - 2πi γ·v`,
`ŝ₁ 𝒱 f = -Φ/2 (v₀γ₁ - v₁γ₀) A + N⁻¹ D̄ (-φ S A - (Ψ (v₀² + v₁²)/2 + ψ) B)` with
`S = 2πi γ₀γ₁` and `N = 1 + 4π² ‖v‖²`. -/
theorem IsCliffordFamily.diracSymbol_mul_constFieldVertex (hγ : IsCliffordFamily γ)
    {φ ψ Φ Ψ : V → ℝ} (hφ : Differentiable ℝ φ) (hψ : Differentiable ℝ ψ)
    (hΦ : ∀ v w : V, w 2 = 0 → fderiv ℝ φ v w = (v 0 * w 0 + v 1 * w 1) * Φ v)
    (hΨ : ∀ v w : V, w 2 = 0 → fderiv ℝ ψ v w = (v 0 * w 0 + v 1 * w 1) * Ψ v)
    (A B : F →L[ℂ] F) (v : V) :
    diracSymbol γ 1 v * constFieldVertex γ (fun u ↦
        (φ u : ℂ) • ((1 - (2 * π * Complex.I : ℂ) • cliffordDot γ u) * A) +
        (ψ u : ℂ) • (((u 0 : ℂ) • γ 1 - (u 1 : ℂ) • γ 0) * B)) v =
      ((-Φ v / 2 : ℝ) : ℂ) • (((v 0 : ℂ) • γ 1 - (v 1 : ℂ) • γ 0) * A) +
      (((1 + 4 * π ^ 2 * ‖v‖ ^ 2)⁻¹ : ℝ) : ℂ) •
        ((1 - (2 * π * Complex.I : ℂ) • cliffordDot γ v) *
          (-((φ v : ℂ) • ((2 * π * Complex.I : ℂ) • (γ 0 * γ 1) * A)) -
            ((Ψ v * (v 0 ^ 2 + v 1 ^ 2) / 2 + ψ v : ℝ) : ℂ) • B)) := by
  have h2 : ∀ i : Fin 3, i ≠ 2 → (EuclideanSpace.single i (1 : ℝ)) 2 = 0 := fun i hi ↦ by
    simp [Ne.symm hi]
  rw [constFieldVertex, map_neg, map_neg, fderiv_smul_sub_mul_add_smul (hφ v) (hψ v),
    fderiv_smul_sub_mul_add_smul (hφ v) (hψ v), hΦ v _ (h2 0 (by decide)),
    hΦ v _ (h2 1 (by decide)), hΨ v _ (h2 0 (by decide)), hΨ v _ (h2 1 (by decide)),
    diracSymbol_one, cliffordDot_single, cliffordDot_single]
  simp only [PiLp.single_apply, Fin.isValue, ↓reduceIte, one_ne_zero, zero_ne_one, mul_one,
    mul_zero, add_zero, zero_add, Complex.ofReal_one, Complex.ofReal_zero, one_smul, zero_smul,
    sub_zero, zero_sub]
  have hDJD := hγ.sub_mul_smul_sub_smul_mul_sub v
  have hJJ := hγ.smul_sub_smul_mul_self v
  have h10 := hγ.mul_eq_neg_mul (μ := 1) (ν := 0) (by decide)
  have h00 := hγ.mul_self 0
  have h11 := hγ.mul_self 1
  have hn : (1 + 4 * π ^ 2 * ‖v‖ ^ 2 : ℝ) ≠ 0 := by positivity
  generalize (1 - (2 * π * Complex.I : ℂ) • cliffordDot γ v) = Db at hDJD ⊢
  generalize hJ : (v 0 : ℂ) • γ 1 - (v 1 : ℂ) • γ 0 = J at hDJD hJJ ⊢
  have e1 : γ 1 * -(((v 0 * Φ v : ℝ) : ℂ) • (Db * A) -
        (φ v : ℂ) • ((2 * π * Complex.I : ℂ) • γ 0 * A) + ((v 0 * Ψ v : ℝ) : ℂ) • (J * B) +
        (ψ v : ℂ) • (γ 1 * B)) -
      γ 0 * -(((v 1 * Φ v : ℝ) : ℂ) • (Db * A) -
        (φ v : ℂ) • ((2 * π * Complex.I : ℂ) • γ 1 * A) + ((v 1 * Ψ v : ℝ) : ℂ) • (J * B) +
        (ψ v : ℂ) • (-γ 0 * B)) =
      -((Φ v : ℂ) • (((v 0 : ℂ) • γ 1 - (v 1 : ℂ) • γ 0) * Db * A) +
        (2 * φ v : ℂ) • ((2 * π * Complex.I : ℂ) • (γ 0 * γ 1) * A) +
        (Ψ v : ℂ) • (((v 0 : ℂ) • γ 1 - (v 1 : ℂ) • γ 0) * J * B) + (2 * ψ v : ℂ) • B) := by
    simp only [mul_neg, mul_add, mul_sub, sub_mul, neg_mul, smul_mul_assoc, mul_smul_comm,
      ← mul_assoc, h10, h00, h11, one_mul]
    push_cast
    module
  rw [e1, hJ]
  have hm : ((1 + 4 * π ^ 2 * ‖v‖ ^ 2 : ℝ)⁻¹ : ℂ) * ((1 + 4 * π ^ 2 * ‖v‖ ^ 2 : ℝ) : ℂ) = 1 :=
    inv_mul_cancel₀ (Complex.ofReal_ne_zero.2 hn)
  simp only [mul_neg, mul_add, mul_sub, smul_mul_assoc, mul_smul_comm, ← mul_assoc, hDJD, hJJ,
    one_mul]
  push_cast
  linear_combination (norm := module) hm • ((-Φ v / 2 : ℂ) • (J * A))

/-- The constant-field step on an even jet `φ D̄ + ψ (v₀γ₁ - v₁γ₀) S`. -/
theorem IsCliffordFamily.diracSymbol_mul_constFieldVertex_even (hγ : IsCliffordFamily γ)
    {φ ψ Φ Ψ φ' ψ' : V → ℝ} (hφ : Differentiable ℝ φ) (hψ : Differentiable ℝ ψ)
    (hΦ : ∀ v w : V, w 2 = 0 → fderiv ℝ φ v w = (v 0 * w 0 + v 1 * w 1) * Φ v)
    (hΨ : ∀ v w : V, w 2 = 0 → fderiv ℝ ψ v w = (v 0 * w 0 + v 1 * w 1) * Ψ v)
    (hφ' : ∀ v : V, φ' v =
      -(φ v + Ψ v * (v 0 ^ 2 + v 1 ^ 2) / 2 + ψ v) / (1 + 4 * π ^ 2 * ‖v‖ ^ 2))
    (hψ' : ∀ v, ψ' v = -Φ v / 2) :
    (fun v ↦ diracSymbol γ 1 v * constFieldVertex γ (fun u ↦
        (φ u : ℂ) • (1 - (2 * π * Complex.I : ℂ) • cliffordDot γ u) +
        (ψ u : ℂ) • (((u 0 : ℂ) • γ 1 - (u 1 : ℂ) • γ 0) *
          ((2 * π * Complex.I : ℂ) • (γ 0 * γ 1)))) v) =
      fun v ↦ (φ' v : ℂ) • ((1 - (2 * π * Complex.I : ℂ) • cliffordDot γ v) *
          ((2 * π * Complex.I : ℂ) • (γ 0 * γ 1))) +
        (ψ' v : ℂ) • ((v 0 : ℂ) • γ 1 - (v 1 : ℂ) • γ 0) := by
  funext v
  have e : (fun u : V ↦ (φ u : ℂ) • (1 - (2 * π * Complex.I : ℂ) • cliffordDot γ u) +
      (ψ u : ℂ) • (((u 0 : ℂ) • γ 1 - (u 1 : ℂ) • γ 0) *
        ((2 * π * Complex.I : ℂ) • (γ 0 * γ 1)))) =
      fun u ↦ (φ u : ℂ) • ((1 - (2 * π * Complex.I : ℂ) • cliffordDot γ u) * 1) +
        (ψ u : ℂ) • (((u 0 : ℂ) • γ 1 - (u 1 : ℂ) • γ 0) *
          ((2 * π * Complex.I : ℂ) • (γ 0 * γ 1))) := by
    simp_rw [mul_one]
  rw [e, hγ.diracSymbol_mul_constFieldVertex hφ hψ hΦ hΨ, hφ' v, hψ' v]
  simp only [mul_one, mul_sub, mul_neg, mul_smul_comm, smul_sub, smul_neg]
  push_cast
  module

/-- The constant-field step on an odd jet `φ D̄ S + ψ (v₀γ₁ - v₁γ₀)`. -/
theorem IsCliffordFamily.diracSymbol_mul_constFieldVertex_odd (hγ : IsCliffordFamily γ)
    {φ ψ Φ Ψ φ' ψ' : V → ℝ} (hφ : Differentiable ℝ φ) (hψ : Differentiable ℝ ψ)
    (hΦ : ∀ v w : V, w 2 = 0 → fderiv ℝ φ v w = (v 0 * w 0 + v 1 * w 1) * Φ v)
    (hΨ : ∀ v w : V, w 2 = 0 → fderiv ℝ ψ v w = (v 0 * w 0 + v 1 * w 1) * Ψ v)
    (hφ' : ∀ v : V, φ' v =
      -(4 * π ^ 2 * φ v + Ψ v * (v 0 ^ 2 + v 1 ^ 2) / 2 + ψ v) / (1 + 4 * π ^ 2 * ‖v‖ ^ 2))
    (hψ' : ∀ v, ψ' v = -Φ v / 2) :
    (fun v ↦ diracSymbol γ 1 v * constFieldVertex γ (fun u ↦
        (φ u : ℂ) • ((1 - (2 * π * Complex.I : ℂ) • cliffordDot γ u) *
          ((2 * π * Complex.I : ℂ) • (γ 0 * γ 1))) +
        (ψ u : ℂ) • ((u 0 : ℂ) • γ 1 - (u 1 : ℂ) • γ 0)) v) =
      fun v ↦ (φ' v : ℂ) • (1 - (2 * π * Complex.I : ℂ) • cliffordDot γ v) +
        (ψ' v : ℂ) • (((v 0 : ℂ) • γ 1 - (v 1 : ℂ) • γ 0) *
          ((2 * π * Complex.I : ℂ) • (γ 0 * γ 1))) := by
  funext v
  have e : (fun u : V ↦ (φ u : ℂ) • ((1 - (2 * π * Complex.I : ℂ) • cliffordDot γ u) *
        ((2 * π * Complex.I : ℂ) • (γ 0 * γ 1))) +
      (ψ u : ℂ) • ((u 0 : ℂ) • γ 1 - (u 1 : ℂ) • γ 0)) =
      fun u ↦ (φ u : ℂ) • ((1 - (2 * π * Complex.I : ℂ) • cliffordDot γ u) *
          ((2 * π * Complex.I : ℂ) • (γ 0 * γ 1))) +
        (ψ u : ℂ) • (((u 0 : ℂ) • γ 1 - (u 1 : ℂ) • γ 0) * 1) := by
    simp_rw [mul_one]
  have hS : (2 * π * Complex.I : ℂ) • (γ 0 * γ 1) * ((2 * π * Complex.I : ℂ) • (γ 0 * γ 1)) =
      ((4 * π ^ 2 : ℝ) : ℂ) • 1 := by
    have hg : γ 0 * γ 1 * (γ 0 * γ 1) = -1 := by
      calc γ 0 * γ 1 * (γ 0 * γ 1) = γ 0 * (γ 1 * γ 0) * γ 1 := by noncomm_ring
        _ = -(γ 0 * γ 0 * (γ 1 * γ 1)) := by
          rw [hγ.mul_eq_neg_mul (μ := 1) (ν := 0) (by decide)]
          noncomm_ring
        _ = -1 := by rw [hγ.mul_self, hγ.mul_self, one_mul]
    rw [smul_mul_smul, hg, smul_neg]
    have hI : (2 * π * Complex.I : ℂ) * (2 * π * Complex.I) = -((4 * π ^ 2 : ℝ) : ℂ) := by
      push_cast
      linear_combination (4 * (π : ℂ) ^ 2) * Complex.I_sq
    rw [hI, neg_smul, neg_neg]
  rw [e, hγ.diracSymbol_mul_constFieldVertex hφ hψ hΦ hΨ, hφ' v, hψ' v, hS]
  simp only [mul_one, mul_sub, mul_neg, mul_smul_comm, smul_sub, smul_neg]
  push_cast
  module

/-! ### The first four jets -/

omit [CompleteSpace F] in
/-- `f₀ = (1 + 4π² ‖v‖²)⁻¹ D̄`, written as an even jet. -/
theorem diracFieldJet_zero_eq :
    diracFieldJet γ 0 = fun v ↦
      (((1 + 4 * π ^ 2 * ‖v‖ ^ 2)⁻¹ : ℝ) : ℂ) • (1 - (2 * π * Complex.I : ℂ) • cliffordDot γ v) +
      ((0 : ℝ) : ℂ) • (((v 0 : ℂ) • γ 1 - (v 1 : ℂ) • γ 0) *
        ((2 * π * Complex.I : ℂ) • (γ 0 * γ 1))) := by
  funext v
  simp [diracSymbol_one]

/-- `f₁ = -N⁻² D̄ S + 4π² N⁻² (v₀γ₁ - v₁γ₀)` with `N = 1 + 4π² ‖v‖²`, `S = 2πi γ₀γ₁`. -/
theorem IsCliffordFamily.diracFieldJet_one (hγ : IsCliffordFamily γ) :
    diracFieldJet γ 1 = fun v ↦
      ((-((1 + 4 * π ^ 2 * ‖v‖ ^ 2) ^ 2)⁻¹ : ℝ) : ℂ) •
        ((1 - (2 * π * Complex.I : ℂ) • cliffordDot γ v) *
          ((2 * π * Complex.I : ℂ) • (γ 0 * γ 1))) +
      ((4 * π ^ 2 / (1 + 4 * π ^ 2 * ‖v‖ ^ 2) ^ 2 : ℝ) : ℂ) •
        ((v 0 : ℂ) • γ 1 - (v 1 : ℂ) • γ 0) := by
  obtain ⟨hφ, hΦ⟩ := EuclideanSpace.planarGradient_of_eq
    (P := fun v : V ↦ (1 + 4 * π ^ 2 * ‖v‖ ^ 2)⁻¹) 1 0 0 1 0 0 fun v ↦ by ring
  obtain ⟨hψ, hΨ⟩ := EuclideanSpace.planarGradient_of_eq
    (P := fun _ : V ↦ (0 : ℝ)) 0 0 0 0 0 0 fun v ↦ by ring
  rw [diracFieldJet_succ, diracFieldJet_zero_eq]
  refine hγ.diracSymbol_mul_constFieldVertex_even hφ hψ hΦ hΨ (fun v ↦ ?_) (fun v ↦ ?_)
  · have : (0 : ℝ) < 1 + 4 * π ^ 2 * ‖v‖ ^ 2 := by positivity
    field_simp
    ring
  · have : (0 : ℝ) < 1 + 4 * π ^ 2 * ‖v‖ ^ 2 := by positivity
    norm_num
    field_simp
    ring

/-- `f₂ = 32π⁴ (v₀² + v₁²) N⁻⁴ D̄ - 8π² N⁻³ (v₀γ₁ - v₁γ₀) S`. -/
theorem IsCliffordFamily.diracFieldJet_two (hγ : IsCliffordFamily γ) :
    diracFieldJet γ 2 = fun v ↦
      ((32 * π ^ 4 * (v 0 ^ 2 + v 1 ^ 2) / (1 + 4 * π ^ 2 * ‖v‖ ^ 2) ^ 4 : ℝ) : ℂ) •
        (1 - (2 * π * Complex.I : ℂ) • cliffordDot γ v) +
      ((-(8 * π ^ 2) / (1 + 4 * π ^ 2 * ‖v‖ ^ 2) ^ 3 : ℝ) : ℂ) •
        (((v 0 : ℂ) • γ 1 - (v 1 : ℂ) • γ 0) * ((2 * π * Complex.I : ℂ) • (γ 0 * γ 1))) := by
  obtain ⟨hφ, hΦ⟩ := EuclideanSpace.planarGradient_of_eq
    (P := fun v : V ↦ -((1 + 4 * π ^ 2 * ‖v‖ ^ 2) ^ 2)⁻¹) (-1) 0 0 2 0 0 fun v ↦ by ring
  obtain ⟨hψ, hΨ⟩ := EuclideanSpace.planarGradient_of_eq
    (P := fun v : V ↦ 4 * π ^ 2 / (1 + 4 * π ^ 2 * ‖v‖ ^ 2) ^ 2) (4 * π ^ 2) 0 0 2 0 0
    fun v ↦ by ring
  rw [diracFieldJet_succ, hγ.diracFieldJet_one]
  refine hγ.diracSymbol_mul_constFieldVertex_odd hφ hψ hΦ hΨ (fun v ↦ ?_) (fun v ↦ ?_)
  · have : (0 : ℝ) < 1 + 4 * π ^ 2 * ‖v‖ ^ 2 := by positivity
    norm_num
    field_simp
    ring
  · have : (0 : ℝ) < 1 + 4 * π ^ 2 * ‖v‖ ^ 2 := by positivity
    norm_num
    field_simp

/-- `f₃ = (8π² N⁻⁴ - 128π⁴ (v₀² + v₁²) N⁻⁵) D̄ S + (-32π⁴ N⁻⁴ + 512π⁶ (v₀² + v₁²) N⁻⁵)
(v₀γ₁ - v₁γ₀)`. -/
theorem IsCliffordFamily.diracFieldJet_three (hγ : IsCliffordFamily γ) :
    diracFieldJet γ 3 = fun v ↦
      ((8 * π ^ 2 / (1 + 4 * π ^ 2 * ‖v‖ ^ 2) ^ 4 -
          128 * π ^ 4 * (v 0 ^ 2 + v 1 ^ 2) / (1 + 4 * π ^ 2 * ‖v‖ ^ 2) ^ 5 : ℝ) : ℂ) •
        ((1 - (2 * π * Complex.I : ℂ) • cliffordDot γ v) *
          ((2 * π * Complex.I : ℂ) • (γ 0 * γ 1))) +
      ((-(32 * π ^ 4) / (1 + 4 * π ^ 2 * ‖v‖ ^ 2) ^ 4 +
          512 * π ^ 6 * (v 0 ^ 2 + v 1 ^ 2) / (1 + 4 * π ^ 2 * ‖v‖ ^ 2) ^ 5 : ℝ) : ℂ) •
        ((v 0 : ℂ) • γ 1 - (v 1 : ℂ) • γ 0) := by
  obtain ⟨hφ, hΦ⟩ := EuclideanSpace.planarGradient_of_eq
    (P := fun v : V ↦ 32 * π ^ 4 * (v 0 ^ 2 + v 1 ^ 2) / (1 + 4 * π ^ 2 * ‖v‖ ^ 2) ^ 4)
    (32 * π ^ 4) 0 1 4 0 0 fun v ↦ by ring
  obtain ⟨hψ, hΨ⟩ := EuclideanSpace.planarGradient_of_eq
    (P := fun v : V ↦ -(8 * π ^ 2) / (1 + 4 * π ^ 2 * ‖v‖ ^ 2) ^ 3) (-(8 * π ^ 2)) 0 0 3 0 0
    fun v ↦ by ring
  rw [diracFieldJet_succ, hγ.diracFieldJet_two]
  refine hγ.diracSymbol_mul_constFieldVertex_even hφ hψ hΦ hΨ (fun v ↦ ?_) (fun v ↦ ?_)
  · have : (0 : ℝ) < 1 + 4 * π ^ 2 * ‖v‖ ^ 2 := by positivity
    norm_num
    field_simp
    ring
  · have : (0 : ℝ) < 1 + 4 * π ^ 2 * ‖v‖ ^ 2 := by positivity
    norm_num
    field_simp
    ring

/-- **The fourth constant-field jet**: with `N = 1 + 4π² ‖v‖²` and `q = 4π² (v₀² + v₁²)`,
`f₄ = 128π⁴ q (5q - 2N) N⁻⁷ D̄ + (256π⁴ N⁻⁵ - 2560π⁶ (v₀² + v₁²) N⁻⁶) (v₀γ₁ - v₁γ₀) S`. -/
theorem IsCliffordFamily.diracFieldJet_four (hγ : IsCliffordFamily γ) :
    diracFieldJet γ 4 = fun v ↦
      ((128 * π ^ 4 * (4 * π ^ 2 * (v 0 ^ 2 + v 1 ^ 2)) *
          (5 * (4 * π ^ 2 * (v 0 ^ 2 + v 1 ^ 2)) - 2 * (1 + 4 * π ^ 2 * ‖v‖ ^ 2)) /
            (1 + 4 * π ^ 2 * ‖v‖ ^ 2) ^ 7 : ℝ) : ℂ) •
        (1 - (2 * π * Complex.I : ℂ) • cliffordDot γ v) +
      ((256 * π ^ 4 / (1 + 4 * π ^ 2 * ‖v‖ ^ 2) ^ 5 -
          2560 * π ^ 6 * (v 0 ^ 2 + v 1 ^ 2) / (1 + 4 * π ^ 2 * ‖v‖ ^ 2) ^ 6 : ℝ) : ℂ) •
        (((v 0 : ℂ) • γ 1 - (v 1 : ℂ) • γ 0) * ((2 * π * Complex.I : ℂ) • (γ 0 * γ 1))) := by
  obtain ⟨hφ, hΦ⟩ := EuclideanSpace.planarGradient_of_eq
    (P := fun v : V ↦ 8 * π ^ 2 / (1 + 4 * π ^ 2 * ‖v‖ ^ 2) ^ 4 -
      128 * π ^ 4 * (v 0 ^ 2 + v 1 ^ 2) / (1 + 4 * π ^ 2 * ‖v‖ ^ 2) ^ 5)
    (8 * π ^ 2) (-(128 * π ^ 4)) 0 4 1 5 fun v ↦ by ring
  obtain ⟨hψ, hΨ⟩ := EuclideanSpace.planarGradient_of_eq
    (P := fun v : V ↦ -(32 * π ^ 4) / (1 + 4 * π ^ 2 * ‖v‖ ^ 2) ^ 4 +
      512 * π ^ 6 * (v 0 ^ 2 + v 1 ^ 2) / (1 + 4 * π ^ 2 * ‖v‖ ^ 2) ^ 5)
    (-(32 * π ^ 4)) (512 * π ^ 6) 0 4 1 5 fun v ↦ by ring
  rw [diracFieldJet_succ, hγ.diracFieldJet_three]
  refine hγ.diracSymbol_mul_constFieldVertex_odd hφ hψ hΦ hΨ (fun v ↦ ?_) (fun v ↦ ?_)
  · have : (0 : ℝ) < 1 + 4 * π ^ 2 * ‖v‖ ^ 2 := by positivity
    norm_num
    field_simp
    ring
  · have : (0 : ℝ) < 1 + 4 * π ^ 2 * ‖v‖ ^ 2 := by positivity
    norm_num
    field_simp
    ring

/-! ### The trace -/

/-- **The pointwise trace of the fourth constant-field jet**: with `N = 1 + 4π² ‖v‖²` and
`q = 4π² (v₀² + v₁²)`, `tr f₄(v) = dim F · 128π⁴ q (5q - 2N) / N⁷`. -/
theorem IsCliffordFamily.trace_diracFieldJet_four [FiniteDimensional ℂ F]
    (hγ : IsCliffordFamily γ) (v : V) :
    LinearMap.trace ℂ F (diracFieldJet γ 4 v) = (Module.finrank ℂ F : ℂ) *
      ((128 * π ^ 4 * (4 * π ^ 2 * (v 0 ^ 2 + v 1 ^ 2)) *
        (5 * (4 * π ^ 2 * (v 0 ^ 2 + v 1 ^ 2)) - 2 * (1 + 4 * π ^ 2 * ‖v‖ ^ 2)) /
          (1 + 4 * π ^ 2 * ‖v‖ ^ 2) ^ 7 : ℝ) : ℂ) := by
  set tr : (F →L[ℂ] F) →ₗ[ℂ] ℂ := LinearMap.trace ℂ F ∘ₗ ContinuousLinearMap.coeLM ℂ
  have htr : ∀ T : F →L[ℂ] F, LinearMap.trace ℂ F T = tr T := fun _ ↦ rfl
  have hγ0 : ∀ μ, tr (γ μ) = 0 := by
    intro μ
    rw [← htr]
    fin_cases μ
    · exact hγ.trace_eq_zero (ν := 1) (by decide)
    · exact hγ.trace_eq_zero (ν := 0) (by decide)
    · exact hγ.trace_eq_zero (ν := 0) (by decide)
  have h10 := hγ.mul_eq_neg_mul (μ := 1) (ν := 0) (by decide)
  have h011 : γ 0 * γ 1 * γ 1 = γ 0 := by rw [mul_assoc, hγ.mul_self, mul_one]
  have h001 : γ 0 * γ 0 * γ 1 = γ 1 := by rw [hγ.mul_self, one_mul]
  have hJS : ((v 0 : ℂ) • γ 1 - (v 1 : ℂ) • γ 0) * ((2 * π * Complex.I : ℂ) • (γ 0 * γ 1)) =
      -(((2 * π * Complex.I : ℂ) * v 0) • γ 0) - ((2 * π * Complex.I : ℂ) * v 1) • γ 1 := by
    simp only [sub_mul, smul_mul_assoc, mul_smul_comm, ← mul_assoc, h10, neg_mul, h011, h001]
    module
  rw [hγ.diracFieldJet_four, htr]
  dsimp only
  rw [hJS]
  simp only [map_add, map_sub, map_smul, map_neg, hγ0, cliffordDot, map_sum, smul_zero,
    Finset.sum_const_zero, sub_zero, neg_zero, add_zero]
  rw [← htr, toLinearMap_one, LinearMap.trace_one, smul_eq_mul, mul_comm]

/-- The trace of the fourth constant-field jet is integrable on `ℝ³`. -/
theorem IsCliffordFamily.integrable_trace_diracFieldJet_four [FiniteDimensional ℂ F]
    (hγ : IsCliffordFamily γ) :
    Integrable fun v : V ↦ LinearMap.trace ℂ F (diracFieldJet γ 4 v) := by
  simp_rw [hγ.trace_diracFieldJet_four]
  exact EuclideanSpace.integrable_constFieldDensity.ofReal.const_mul _

/-- **The integral of the trace of the fourth constant-field jet**:
`∫_{ℝ³} tr f₄ = -(π³/12) dim F`. -/
theorem IsCliffordFamily.integral_trace_diracFieldJet_four [FiniteDimensional ℂ F]
    (hγ : IsCliffordFamily γ) :
    ∫ v : V, LinearMap.trace ℂ F (diracFieldJet γ 4 v) =
      -((π ^ 3 / 12 : ℝ) : ℂ) * Module.finrank ℂ F := by
  simp_rw [hγ.trace_diracFieldJet_four]
  rw [integral_const_mul, integral_complex_ofReal, EuclideanSpace.integral_constFieldDensity]
  push_cast
  ring

end ThreeDimensional

end ContinuousLinearMap
