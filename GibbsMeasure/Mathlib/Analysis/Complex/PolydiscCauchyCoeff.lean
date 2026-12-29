/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.Complex.PolydiscTaylor
public import Mathlib.Analysis.Complex.TaylorSeries
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.MeasureTheory.Integral.TorusIntegral
public import Mathlib.Topology.Algebra.MvPolynomial

/-!
# Cauchy's coefficient formula on a torus

For `F : (ι → ℂ) → ℂ`, `ι` finite, the Taylor polynomial of order `m` at `0` is the polynomial
`T_m F = ∑_{n ≤ m} ∑_{v : Fin n → ι} (n!)⁻¹ Dⁿ F (0) (e_{v 1}, …, e_{v n}) t_{v 1} ⋯ t_{v n}`
(`GibbsMeasure.Mathlib.Analysis.Complex.PolydiscTaylor`). This file shows that its coefficients
are the Fourier coefficients of `F` on a torus `|zᵢ| = rᵢ` inside a polydisc of holomorphy.

* `integral_exp_intCast_mul_mul_I`: `∫_0^{2π} e^{i k x} dx = 2π` if `k = 0` and `0` otherwise.
* `MvPolynomial.setIntegral_eval_mul_prod_exp_neg`: for every polynomial `P`, every real `r` and
  every multi-index `α`, `∫_{[0, 2π]^ι} P (r e^{iθ}) e^{-i α·θ} dθ = (2π)^{|ι|} P_α r^α`.
* `MvPolynomial.setIntegral_mul_prod_exp_neg_of_hasSum`: if `f = ∑ₙ Pₙ` at every point of the
  torus, `Pₙ` homogeneous of degree `n` with `|Pₙ| ≤ K qⁿ` there and `0 ≤ q < 1`, then
  `∫_{[0, 2π]^ι} f (r e^{iθ}) e^{-i α·θ} dθ = (2π)^{|ι|} (P_{|α|})_α r^α`.
* `hasSum_eval_sum_C_mul_prod_X_iteratedFDeriv`: **the Taylor series on a polydisc**: if `F` is
  holomorphic on `∏ᵢ {|zᵢ| < Rᵢ}`, then `F z = ∑ₙ Dⁿ F (0) (z, …, z) / n!` there.
* `coeff_sum_taylor_mul_prod_pow_eq_setIntegral`: **Cauchy's coefficient formula**: if `F` is
  holomorphic on `∏ᵢ {|zᵢ| < Rᵢ}` and `0 < rᵢ < Rᵢ`, then for `|α| ≤ m`
  `(T_m F)_α r^α = (2π)^{-|ι|} ∫_{[0, 2π]^ι} F (r e^{iθ}) e^{-i α·θ} dθ`.
* `coeff_sum_taylor_eq_torusIntegral`: the same with Mathlib's `torusIntegral` on `Fin n → ℂ`:
  `(T_m F)_α = (2πi)^{-n} ∯_{T(0, r)} z^{-α-1} F (z) dz`.

The coefficient bound `|(T_m F)_α| r^α ≤ sup_{|zᵢ| = rᵢ} |F|` is
`norm_coeff_sum_taylor_mul_prod_pow_le`, under weaker hypotheses (holomorphy on the open
polydisc of radii `r` and continuity on its closure). The formula here asks holomorphy on a
polydisc of radii `R > r`; on a finite index type that is holomorphy on a neighbourhood of the
closed polydisc of radii `r`. Its version with continuity up to the torus is not stated here.
-/

@[expose] public section

open Finset Metric MeasureTheory MvPolynomial
open scoped Real

/-- **Orthogonality of the characters of the circle**: for `k : ℤ`, `∫_0^{2π} e^{i k x} dx` is
`2π` if `k = 0` and `0` otherwise. -/
theorem integral_exp_intCast_mul_mul_I (k : ℤ) :
    ∫ x in (0 : ℝ)..2 * π, Complex.exp (k * x * Complex.I) = if k = 0 then (2 * π : ℂ) else 0 := by
  split_ifs with hk
  · subst hk
    simp
  · have hc : (k : ℂ) * Complex.I ≠ 0 :=
      mul_ne_zero (Int.cast_ne_zero.2 hk) Complex.I_ne_zero
    have he : ∀ x : ℝ, (k : ℂ) * x * Complex.I = k * Complex.I * x := fun x => by ring
    simp_rw [he]
    rw [integral_exp_mul_complex hc]
    have h1 : Complex.exp (k * Complex.I * ((2 * π : ℝ) : ℂ)) = 1 := by
      rw [← Complex.exp_int_mul_two_pi_mul_I k]
      congr 1
      push_cast
      ring
    rw [h1, Complex.ofReal_zero, mul_zero, Complex.exp_zero, sub_self, zero_div]

namespace MvPolynomial

variable {ι : Type*} [Fintype ι]

/-- **The Fourier coefficients of a polynomial on a torus**: for every polynomial `P`, every
`r : ι → ℝ` and every multi-index `α`,
`∫_{[0, 2π]^ι} P (r e^{iθ}) e^{-i α·θ} dθ = (2π)^{|ι|} P_α r^α`. -/
theorem setIntegral_eval_mul_prod_exp_neg (P : MvPolynomial ι ℂ) (r : ι → ℝ) (α : ι →₀ ℕ) :
    ∫ θ in Set.Icc (0 : ι → ℝ) (fun _ => 2 * π),
        eval (fun i => (r i : ℂ) * Complex.exp (θ i * Complex.I)) P *
          ∏ i, Complex.exp (-(α i * θ i * Complex.I)) =
      (2 * π) ^ Fintype.card ι * (P.coeff α * ∏ i, (r i : ℂ) ^ α i) := by
  classical
  have h1 : ∀ (a b : ℕ) (s : ℝ), ∫ x in Set.Icc (0 : ℝ) (2 * π),
      ((s : ℂ) * Complex.exp (x * Complex.I)) ^ b * Complex.exp (-(a * x * Complex.I)) =
        if b = a then 2 * π * (s : ℂ) ^ a else 0 := by
    intro a b s
    have he : ∀ x : ℝ,
        ((s : ℂ) * Complex.exp (x * Complex.I)) ^ b * Complex.exp (-(a * x * Complex.I)) =
          (s : ℂ) ^ b * Complex.exp (((b : ℤ) - a : ℤ) * x * Complex.I) := by
      intro x
      have hx : (b : ℂ) * (x * Complex.I) + -(a * x * Complex.I) =
          (((b : ℤ) - a : ℤ) : ℂ) * x * Complex.I := by
        push_cast
        ring
      rw [mul_pow, ← Complex.exp_nat_mul, mul_assoc ((s : ℂ) ^ b), ← Complex.exp_add, hx]
    simp_rw [he]
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le Real.two_pi_pos.le,
      intervalIntegral.integral_const_mul, integral_exp_intCast_mul_mul_I]
    by_cases hab : b = a
    · subst hab
      rw [ite_eq_left (sub_self _), ite_eq_left rfl]
      ring
    · have hab' : ((b : ℤ) - a) ≠ 0 := by omega
      rw [ite_eq_right hab', ite_eq_right hab, mul_zero]
  have hbox : ∀ g : ι → ℝ → ℂ,
      ∫ θ in Set.Icc (0 : ι → ℝ) (fun _ => 2 * π), ∏ i, g i (θ i) =
        ∏ i, ∫ x in Set.Icc (0 : ℝ) (2 * π), g i x := by
    intro g
    have hI : Set.Icc (0 : ι → ℝ) (fun _ => 2 * π) =
        Set.univ.pi fun _ => Set.Icc (0 : ℝ) (2 * π) := by
      ext θ
      simp [Set.mem_Icc, Pi.le_def]
    rw [hI, volume_pi, Measure.restrict_pi_pi]
    exact integral_fintype_prod_eq_prod g
  have hterm : ∀ β : ι →₀ ℕ, ∫ θ in Set.Icc (0 : ι → ℝ) (fun _ => 2 * π),
      P.coeff β * ∏ i, (((r i : ℂ) * Complex.exp (θ i * Complex.I)) ^ β i *
        Complex.exp (-(α i * θ i * Complex.I))) =
      if β = α then (2 * π) ^ Fintype.card ι * (P.coeff α * ∏ i, (r i : ℂ) ^ α i) else 0 := by
    intro β
    rw [integral_const_mul, hbox (fun i x => ((r i : ℂ) * Complex.exp (x * Complex.I)) ^ β i *
      Complex.exp (-(α i * x * Complex.I)))]
    simp only [h1]
    rw [Fintype.prod_ite_zero]
    by_cases hβ : β = α
    · subst hβ
      rw [ite_eq_left fun _ => rfl, ite_eq_left rfl, prod_mul_distrib, prod_const, card_univ]
      ring
    · have hβ' : ¬ ∀ i, β i = α i := fun h => hβ (Finsupp.ext h)
      rw [ite_eq_right hβ', ite_eq_right hβ, mul_zero]
  have hev : ∀ θ : ι → ℝ, eval (fun i => (r i : ℂ) * Complex.exp (θ i * Complex.I)) P *
      ∏ i, Complex.exp (-(α i * θ i * Complex.I)) =
      ∑ β ∈ P.support, P.coeff β * ∏ i, (((r i : ℂ) * Complex.exp (θ i * Complex.I)) ^ β i *
        Complex.exp (-(α i * θ i * Complex.I))) := by
    intro θ
    rw [eval_eq', sum_mul]
    refine sum_congr rfl fun β _ => ?_
    rw [mul_assoc (P.coeff β), ← prod_mul_distrib]
  have hint : ∀ β : ι →₀ ℕ, Integrable (fun θ : ι → ℝ => P.coeff β *
      ∏ i, (((r i : ℂ) * Complex.exp (θ i * Complex.I)) ^ β i *
        Complex.exp (-(α i * θ i * Complex.I))))
      ((volume : Measure (ι → ℝ)).restrict (Set.Icc (0 : ι → ℝ) (fun _ => 2 * π))) :=
    fun β => Continuous.integrableOn_Icc (by fun_prop)
  simp_rw [hev]
  rw [integral_finsetSum _ fun β _ => hint β]
  simp_rw [hterm]
  rw [sum_ite_eq']
  by_cases hα : α ∈ P.support
  · rw [ite_eq_left hα]
  · rw [ite_eq_right hα, notMem_support_iff.1 hα, zero_mul, mul_zero]

/-- **The Fourier coefficients of a series of homogeneous polynomials on a torus**: let
`f (r e^{iθ}) = ∑ₙ Pₙ (r e^{iθ})` for every `θ`, where `Pₙ` is homogeneous of degree `n` and
`|Pₙ (r e^{iθ})| ≤ K qⁿ` with `0 ≤ q < 1`. Then
`∫_{[0, 2π]^ι} f (r e^{iθ}) e^{-i α·θ} dθ = (2π)^{|ι|} (P_{|α|})_α r^α`. -/
theorem setIntegral_mul_prod_exp_neg_of_hasSum {P : ℕ → MvPolynomial ι ℂ}
    (hP : ∀ n, (P n).IsHomogeneous n) {f : (ι → ℂ) → ℂ} {r : ι → ℝ} (α : ι →₀ ℕ) {K q : ℝ}
    (hq0 : 0 ≤ q) (hq : q < 1)
    (hsum : ∀ θ : ι → ℝ, HasSum
      (fun n => eval (fun i => (r i : ℂ) * Complex.exp (θ i * Complex.I)) (P n))
      (f fun i => (r i : ℂ) * Complex.exp (θ i * Complex.I)))
    (hbd : ∀ n (θ : ι → ℝ),
      ‖eval (fun i => (r i : ℂ) * Complex.exp (θ i * Complex.I)) (P n)‖ ≤ K * q ^ n) :
    ∫ θ in Set.Icc (0 : ι → ℝ) (fun _ => 2 * π),
        f (fun i => (r i : ℂ) * Complex.exp (θ i * Complex.I)) *
          ∏ i, Complex.exp (-(α i * θ i * Complex.I)) =
      (2 * π) ^ Fintype.card ι * ((P α.degree).coeff α * ∏ i, (r i : ℂ) ^ α i) := by
  have hexp : ∀ θ : ι → ℝ, ‖∏ i, Complex.exp (-(α i * θ i * Complex.I))‖ = 1 := by
    intro θ
    rw [Complex.norm_prod]
    refine prod_eq_one fun i _ => ?_
    have h : -((α i : ℂ) * (θ i : ℂ) * Complex.I) = ((-(α i * θ i) : ℝ) : ℂ) * Complex.I := by
      push_cast
      ring
    rw [h, Complex.norm_exp_ofReal_mul_I]
  have hu : Continuous fun θ : ι → ℝ => fun i => (r i : ℂ) * Complex.exp (θ i * Complex.I) := by
    fun_prop
  have he : Continuous fun θ : ι → ℝ => ∏ i, Complex.exp (-(α i * θ i * Complex.I)) := by
    fun_prop
  have : IsFiniteMeasure
      ((volume : Measure (ι → ℝ)).restrict (Set.Icc (0 : ι → ℝ) (fun _ => 2 * π))) :=
    isFiniteMeasure_restrict.2 measure_Icc_lt_top.ne
  have key := hasSum_integral_of_dominated_convergence
    (μ := (volume : Measure (ι → ℝ)).restrict (Set.Icc (0 : ι → ℝ) (fun _ => 2 * π)))
    (F := fun n θ => eval (fun i => (r i : ℂ) * Complex.exp (θ i * Complex.I)) (P n) *
      ∏ i, Complex.exp (-(α i * θ i * Complex.I)))
    (f := fun θ => f (fun i => (r i : ℂ) * Complex.exp (θ i * Complex.I)) *
      ∏ i, Complex.exp (-(α i * θ i * Complex.I)))
    (fun n _ => K * q ^ n)
    (fun n => (((continuous_eval (P n)).comp hu).mul he).aestronglyMeasurable)
    (fun n => Filter.Eventually.of_forall fun θ => by
      simpa only [norm_mul, hexp θ, mul_one] using hbd n θ)
    (Filter.Eventually.of_forall fun _ => (summable_geometric_of_lt_one hq0 hq).mul_left K)
    (integrable_const (∑' n : ℕ, K * q ^ n))
    (Filter.Eventually.of_forall fun θ => (hsum θ).mul_right _)
  simp only [setIntegral_eval_mul_prod_exp_neg] at key
  refine key.unique ?_
  convert hasSum_ite_eq α.degree
    ((2 * π : ℂ) ^ Fintype.card ι * ((P α.degree).coeff α * ∏ i, (r i : ℂ) ^ α i)) using 1
  funext n
  split_ifs with hn
  · rw [hn]
  · rw [(hP n).coeff_eq_zero (Ne.symm hn), zero_mul, mul_zero]

end MvPolynomial

variable {ι : Type*} [Fintype ι]

/-- **The Taylor series on a polydisc**: if `F` is holomorphic on the polydisc
`∏ᵢ {|zᵢ| < Rᵢ}`, then at every point `z` of it
`F z = ∑ₙ ∑_{v : Fin n → ι} (n!)⁻¹ Dⁿ F (0) (e_{v 1}, …, e_{v n}) z_{v 1} ⋯ z_{v n}`: on the line
`λ ↦ λ z`, holomorphic on a disc of radius above `1`, this is the one-variable Taylor series. -/
theorem hasSum_eval_sum_C_mul_prod_X_iteratedFDeriv [DecidableEq ι] {R : ι → ℝ}
    {F : (ι → ℂ) → ℂ} (hF : DifferentiableOn ℂ F (Set.univ.pi fun i => ball 0 (R i)))
    {z : ι → ℂ} (hz : ∀ i, ‖z i‖ < R i) :
    HasSum (fun n => eval z (∑ v : Fin n → ι, C (((n.factorial : ℂ))⁻¹ *
        iteratedFDeriv ℂ n F 0 (fun l => Pi.single (v l) 1)) * ∏ l, X (v l))) (F z) := by
  have hU : IsOpen (Set.univ.pi fun i => ball (0 : ℂ) (R i)) :=
    isOpen_set_pi Set.finite_univ fun i _ => isOpen_ball
  have h0 : (0 : ι → ℂ) ∈ Set.univ.pi fun i => ball (0 : ℂ) (R i) :=
    fun i _ => mem_ball_self ((norm_nonneg (z i)).trans_lt (hz i))
  have hFa := hF.analyticOnNhd_of_finiteDimensional hU
  have hev : ∀ᶠ ρ : ℝ in nhds 1, ∀ i, ρ * ‖z i‖ < R i :=
    Filter.eventually_all.2 fun i =>
      (continuous_mul_const ‖z i‖).continuousAt.eventually_lt continuousAt_const
        (by simpa using hz i)
  obtain ⟨ε, hε, hP⟩ := Metric.eventually_nhds_iff.1 hev
  have hρz : ∀ i, (1 + ε / 2) * ‖z i‖ < R i := hP (by
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith)
  have hmem : ∀ t : ℂ, ‖t‖ < 1 + ε / 2 → t • z ∈ Set.univ.pi fun i => ball (0 : ℂ) (R i) := by
    intro t ht i _
    rw [mem_ball_zero_iff, Pi.smul_apply, smul_eq_mul, norm_mul]
    calc ‖t‖ * ‖z i‖ ≤ (1 + ε / 2) * ‖z i‖ := mul_le_mul_of_nonneg_right ht.le (norm_nonneg _)
      _ < R i := hρz i
  have hg : DifferentiableOn ℂ (fun t : ℂ => F (t • z)) (ball 0 (1 + ε / 2)) :=
    DifferentiableOn.comp (g := F) (f := fun t : ℂ => t • z) hF
      (differentiable_id.smul_const z).differentiableOn fun t ht => hmem t (by simpa using ht)
  have h1 : (1 : ℂ) ∈ ball (0 : ℂ) (1 + ε / 2) := by
    rw [mem_ball_zero_iff, norm_one]
    linarith
  convert Complex.hasSum_taylorSeries_on_ball hg h1 using 1
  · funext n
    rw [eval_sum_C_mul_prod_X_iteratedFDeriv, iteratedDeriv_comp_smul_eq hU h0 hFa z n,
      sub_zero, one_pow, one_smul, smul_eq_mul]
  all_goals simp

/-- **Cauchy's coefficient formula on a torus**: if `F` is holomorphic on the polydisc
`∏ᵢ {|zᵢ| < Rᵢ}` and `0 < rᵢ < Rᵢ`, then for `|α| ≤ m` the coefficient of the Taylor
polynomial `T_m F` of order `m` at `0` is the Fourier coefficient of `F` on the torus
`|zᵢ| = rᵢ`: `(T_m F)_α r^α = (2π)^{-|ι|} ∫_{[0, 2π]^ι} F (r e^{iθ}) e^{-i α·θ} dθ`. -/
theorem coeff_sum_taylor_mul_prod_pow_eq_setIntegral [DecidableEq ι] {r R : ι → ℝ}
    (hr : ∀ i, 0 < r i) (hrR : ∀ i, r i < R i) {F : (ι → ℂ) → ℂ}
    (hF : DifferentiableOn ℂ F (Set.univ.pi fun i => ball 0 (R i))) {m : ℕ} {α : ι →₀ ℕ}
    (hα : α.degree ≤ m) :
    (∑ n ∈ range (m + 1), ∑ v : Fin n → ι, C (((n.factorial : ℂ))⁻¹ *
        iteratedFDeriv ℂ n F 0 (fun l => Pi.single (v l) 1)) * ∏ l, X (v l)).coeff α *
        ∏ i, (r i : ℂ) ^ α i =
      ((2 * π : ℂ) ^ Fintype.card ι)⁻¹ * ∫ θ in Set.Icc (0 : ι → ℝ) (fun _ => 2 * π),
        F (fun i => (r i : ℂ) * Complex.exp (θ i * Complex.I)) *
          ∏ i, Complex.exp (-(α i * θ i * Complex.I)) := by
  have hu : ∀ (θ : ι → ℝ) (i : ι), ‖(r i : ℂ) * Complex.exp (θ i * Complex.I)‖ = r i := by
    intro θ i
    rw [norm_mul, Complex.norm_of_nonneg (hr i).le, Complex.norm_exp_ofReal_mul_I, mul_one]
  have hev : ∀ᶠ ρ : ℝ in nhds 1, ∀ i, ρ * r i < R i :=
    Filter.eventually_all.2 fun i =>
      (continuous_mul_const (r i)).continuousAt.eventually_lt continuousAt_const
        (by simpa using hrR i)
  obtain ⟨ε, hε, hP⟩ := Metric.eventually_nhds_iff.1 hev
  obtain ⟨ρ, hρ1, hρr⟩ : ∃ ρ : ℝ, 1 < ρ ∧ ∀ i, ρ * r i < R i :=
    ⟨1 + ε / 2, by linarith, hP (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith)⟩
  have hρ0 : 0 < ρ := by linarith
  have hρr0 : ∀ i, 0 < ρ * r i := fun i => mul_pos hρ0 (hr i)
  have hFρ : DifferentiableOn ℂ F (Set.univ.pi fun i => ball 0 (ρ * r i)) :=
    hF.mono (Set.pi_mono fun i _ => ball_subset_ball (hρr i).le)
  have hFcρ : ContinuousOn F (Set.univ.pi fun i => closedBall 0 (ρ * r i)) :=
    hF.continuousOn.mono (Set.pi_mono fun i _ => closedBall_subset_ball (hρr i))
  obtain ⟨K, hK⟩ := (isCompact_univ_pi fun i => isCompact_closedBall (0 : ℂ) (ρ * r i)
    ).exists_bound_of_continuousOn hFcρ
  have hKρ : ∀ w : ι → ℂ, (∀ i, ‖w i‖ = ρ * r i) → ‖F w‖ ≤ K :=
    fun w hw => hK w fun i _ => mem_closedBall_zero_iff.2 (hw i).le
  have hC := MvPolynomial.setIntegral_mul_prod_exp_neg_of_hasSum
    (P := fun n => ∑ v : Fin n → ι, C (((n.factorial : ℂ))⁻¹ *
      iteratedFDeriv ℂ n F 0 (fun l => Pi.single (v l) 1)) * ∏ l, X (v l))
    (fun n => isHomogeneous_sum_C_mul_prod_X _) (f := F) (r := r) α
    (inv_nonneg.2 hρ0.le) (inv_lt_one_of_one_lt₀ hρ1)
    (fun θ => hasSum_eval_sum_C_mul_prod_X_iteratedFDeriv hF fun i => (hu θ i).trans_lt (hrR i))
    (fun n θ => by
      have hz : ∀ i, ‖((ρ : ℂ) • fun i => (r i : ℂ) * Complex.exp (θ i * Complex.I)) i‖ =
          ρ * r i := fun i => by
        simp only [Pi.smul_apply, smul_eq_mul, norm_mul, Complex.norm_of_nonneg hρ0.le, hu]
      have h1 := norm_iteratedFDeriv_apply_const_le hρr0 hFρ hFcρ hKρ hz n
      have h2 := (iteratedFDeriv ℂ n F 0).map_smul_univ (fun _ => (ρ : ℂ))
        (fun _ => fun i => (r i : ℂ) * Complex.exp (θ i * Complex.I))
      simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at h2
      rw [h2, norm_smul, norm_pow, Complex.norm_of_nonneg hρ0.le] at h1
      have hfac : (0 : ℝ) < n.factorial := by exact_mod_cast Nat.factorial_pos n
      rw [eval_sum_C_mul_prod_X_iteratedFDeriv, norm_mul, norm_inv, Complex.norm_natCast,
        inv_mul_le_iff₀ hfac, inv_pow, ← mul_assoc, le_mul_inv_iff₀ (pow_pos hρ0 n)]
      linarith)
  rw [hC, inv_mul_cancel_left₀ (pow_ne_zero _ (mul_ne_zero two_ne_zero
    (Complex.ofReal_ne_zero.2 Real.pi_ne_zero))), coeff_sum, sum_eq_single_of_mem _
    (mem_range.2 (Nat.lt_succ_of_le hα)) fun n _ hn =>
      (isHomogeneous_sum_C_mul_prod_X _).coeff_eq_zero (Ne.symm hn)]

/-- **Cauchy's coefficient formula with Mathlib's torus integral**: under the hypotheses of
`coeff_sum_taylor_mul_prod_pow_eq_setIntegral` on `Fin n → ℂ`, for `|α| ≤ m`,
`(T_m F)_α = (2πi)^{-n} ∯_{T(0, r)} z^{-α-1} F (z) dz`. -/
theorem coeff_sum_taylor_eq_torusIntegral {n : ℕ} {r R : Fin n → ℝ} (hr : ∀ i, 0 < r i)
    (hrR : ∀ i, r i < R i) {F : (Fin n → ℂ) → ℂ}
    (hF : DifferentiableOn ℂ F (Set.univ.pi fun i => ball 0 (R i))) {m : ℕ} {α : Fin n →₀ ℕ}
    (hα : α.degree ≤ m) :
    (∑ k ∈ range (m + 1), ∑ v : Fin k → Fin n, C (((k.factorial : ℂ))⁻¹ *
        iteratedFDeriv ℂ k F 0 (fun l => Pi.single (v l) 1)) * ∏ l, X (v l)).coeff α =
      ((2 * π * Complex.I) ^ n)⁻¹ * ∯ z in T(0, r), (∏ i, z i ^ (α i + 1))⁻¹ * F z := by
  have h := coeff_sum_taylor_mul_prod_pow_eq_setIntegral hr hrR hF hα
  have hr0 : ∏ i, (r i : ℂ) ^ α i ≠ 0 :=
    prod_ne_zero_iff.2 fun i _ => pow_ne_zero _ (Complex.ofReal_ne_zero.2 (hr i).ne')
  have hπ : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
  have hI : Complex.I ≠ 0 := Complex.I_ne_zero
  have hpt : ∀ θ : Fin n → ℝ, (∏ i, (r i : ℂ) * Complex.exp (θ i * Complex.I) * Complex.I) •
      ((∏ i, torusMap 0 r θ i ^ (α i + 1))⁻¹ * F (torusMap 0 r θ)) =
      Complex.I ^ n * (∏ i, (r i : ℂ) ^ α i)⁻¹ *
        (F (fun i => (r i : ℂ) * Complex.exp (θ i * Complex.I)) *
          ∏ i, Complex.exp (-(α i * θ i * Complex.I))) := by
    intro θ
    have hm : torusMap 0 r θ = fun i => (r i : ℂ) * Complex.exp (θ i * Complex.I) := by
      funext i
      simp [torusMap]
    have hfac : ∀ i, (r i : ℂ) * Complex.exp (θ i * Complex.I) * Complex.I *
        (((r i : ℂ) * Complex.exp (θ i * Complex.I)) ^ (α i + 1))⁻¹ =
        Complex.I * ((r i : ℂ) ^ α i)⁻¹ * Complex.exp (-(α i * θ i * Complex.I)) := by
      intro i
      have hri : (r i : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (hr i).ne'
      have hei : Complex.exp (θ i * Complex.I) ≠ 0 := Complex.exp_ne_zero _
      have hex : Complex.exp (-(α i * θ i * Complex.I)) =
          (Complex.exp (θ i * Complex.I) ^ α i)⁻¹ := by
        rw [← Complex.exp_nat_mul, ← Complex.exp_neg]
        congr 1
        ring
      rw [hex]
      field_simp
      ring
    have h1 : (∏ i, (r i : ℂ) * Complex.exp (θ i * Complex.I) * Complex.I) *
        (∏ i, ((r i : ℂ) * Complex.exp (θ i * Complex.I)) ^ (α i + 1))⁻¹ =
        ∏ i, (Complex.I * ((r i : ℂ) ^ α i)⁻¹ * Complex.exp (-(α i * θ i * Complex.I))) := by
      rw [← prod_inv_distrib, ← prod_mul_distrib]
      exact prod_congr rfl fun i _ => hfac i
    have h2 : ∏ i, (Complex.I * ((r i : ℂ) ^ α i)⁻¹ * Complex.exp (-(α i * θ i * Complex.I))) =
        Complex.I ^ n * (∏ i, (r i : ℂ) ^ α i)⁻¹ *
          ∏ i, Complex.exp (-(α i * θ i * Complex.I)) := by
      rw [prod_mul_distrib, prod_mul_distrib, prod_const, card_univ, Fintype.card_fin,
        prod_inv_distrib]
    calc _ = ((∏ i, (r i : ℂ) * Complex.exp (θ i * Complex.I) * Complex.I) *
          (∏ i, ((r i : ℂ) * Complex.exp (θ i * Complex.I)) ^ (α i + 1))⁻¹) *
          F (fun i => (r i : ℂ) * Complex.exp (θ i * Complex.I)) := by
          simp only [hm, smul_eq_mul]
          ring
      _ = _ := by
          rw [h1, h2]
          ring
  have hT : (∯ z in T(0, r), (∏ i, z i ^ (α i + 1))⁻¹ * F z) =
      Complex.I ^ n * (∏ i, (r i : ℂ) ^ α i)⁻¹ *
        ∫ θ in Set.Icc (0 : Fin n → ℝ) (fun _ => 2 * π),
          F (fun i => (r i : ℂ) * Complex.exp (θ i * Complex.I)) *
            ∏ i, Complex.exp (-(α i * θ i * Complex.I)) := by
    rw [torusIntegral]
    simp_rw [hpt]
    exact integral_const_mul _ _
  rw [Fintype.card_fin] at h
  rw [(eq_mul_inv_iff_mul_eq₀ hr0).2 h, hT]
  generalize (∫ θ in Set.Icc (0 : Fin n → ℝ) (fun _ => 2 * π),
      F (fun i => (r i : ℂ) * Complex.exp (θ i * Complex.I)) *
        ∏ i, Complex.exp (-(α i * θ i * Complex.I))) = J
  generalize (∏ i, (r i : ℂ) ^ α i) = P at hr0 ⊢
  field_simp
  ring
