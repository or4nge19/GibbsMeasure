/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Probability.Moments.HermiteExpMoment
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series

/-!
# Even moments of a sub-Gaussian variable

If `X` has a sub-Gaussian moment-generating function with parameter `c`,
`E e^{tX} ≤ e^{c t²/2}` for every real `t`, then `E cosh(tX) ≤ e^{c t²/2}`. The term of degree
`2i` of the power series of `cosh` is nonnegative, so `t^{2i} E X^{2i}/(2i)! ≤ e^{c t²/2}`, and
the choice `t² = 2i/c` with `(2i)! ≤ (2i)^{2i}` gives

`E X^{2i} ≤ (2i e c)^i` (`ProbabilityTheory.HasSubgaussianMGF.integral_pow_two_mul_le`).

With the explicit Hermite polynomials `H₂(x; v) = x² - v`, `H₄(x; v) = x⁴ - 6vx² + 3v²`
(`scaledHermite_two`, `scaledHermite_four`) and Minkowski's inequality in `L^{2N}`, the
charge-rescaled Wick polynomials obey `‖e⁻⁴H₄(X; v) - c‖_{2N} ≤ 600N²v²e⁻⁴ + |c|` and
`‖e⁻²H₂(X; v) - c‖_{2N} ≤ 12Nve⁻² + |c|` for `N ≥ 1`
(`HasSubgaussianMGF.integral_wick_four_pow_le`, `HasSubgaussianMGF.integral_wick_two_pow_le`;
VTM1 L1033–1042).

## Searches

Mathlib `d13f23b7` (`Probability/Moments/SubGaussian`) has `HasSubgaussianMGF.memLp` (every
moment is finite) and no explicit moment bound.
-/

@[expose] public section

open MeasureTheory Real

namespace ProbabilityTheory

variable {Ω : Type*} {m : MeasurableSpace Ω} {μ : Measure Ω} {X : Ω → ℝ}

/-- `x^{2i} t^{2i} / (2i)! ≤ cosh(tx)`: one nonnegative term of the power series of `cosh`. -/
theorem pow_two_mul_div_factorial_le_cosh (x : ℝ) (i : ℕ) :
    x ^ (2 * i) / (2 * i).factorial ≤ Real.cosh x := by
  have h := Real.hasSum_cosh x
  refine le_hasSum h i fun k _ ↦ ?_
  rw [pow_mul]
  exact div_nonneg (pow_nonneg (sq_nonneg x) _) (Nat.cast_nonneg _)

/-- `E cosh(tX) ≤ e^{c t²/2}` for a sub-Gaussian `X`. -/
theorem HasSubgaussianMGF.integral_cosh_le {c : NNReal} (h : HasSubgaussianMGF X c μ)
    (t : ℝ) : ∫ ω, Real.cosh (t * X ω) ∂μ ≤ Real.exp (c * t ^ 2 / 2) := by
  have h1 := h.mgf_le t
  have h2 := h.mgf_le (-t)
  have hi1 := h.integrable_exp_mul t
  have hi2 := h.integrable_exp_mul (-t)
  have hcosh : (fun ω ↦ Real.cosh (t * X ω)) =
      fun ω ↦ (Real.exp (t * X ω) + Real.exp ((-t) * X ω)) / 2 := by
    funext ω
    rw [Real.cosh_eq, neg_mul]
  rw [hcosh, integral_div, integral_add hi1 hi2]
  rw [mgf] at h1 h2
  rw [neg_sq] at h2
  linarith

/-- **Even moments of a sub-Gaussian variable** (VTM1 L1027–1031, L1276–1287):
`E X^{2i} ≤ (2i e c)^i` on a probability space. -/
theorem HasSubgaussianMGF.integral_pow_two_mul_le [IsProbabilityMeasure μ] {c : NNReal}
    (h : HasSubgaussianMGF X c μ) (i : ℕ) :
    ∫ ω, X ω ^ (2 * i) ∂μ ≤ (2 * i * Real.exp 1 * c) ^ i := by
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · simp
  -- the bound at every parameter `c' > 0` above `c`
  have key : ∀ c' : NNReal, 0 < (c' : ℝ) → c ≤ c' →
      ∫ ω, X ω ^ (2 * i) ∂μ ≤ (2 * i * Real.exp 1 * c') ^ i := by
    intro c' hc' hcc'
    have h' := h.mono hcc'
    set t := √(2 * i / (c' : ℝ)) with ht
    have hi' : (0 : ℝ) < i := by exact_mod_cast hi
    have ht2 : t ^ 2 = 2 * i / c' := Real.sq_sqrt (by positivity)
    have ht0 : 0 < t := Real.sqrt_pos.2 (by positivity)
    have hint : Integrable (fun ω ↦ X ω ^ (2 * i)) μ := by
      have := (h.memLp (2 * i : ℕ)).integrable_norm_pow (by positivity)
      refine this.congr (Filter.Eventually.of_forall fun ω ↦ ?_)
      simp only [Real.norm_eq_abs]
      rw [pow_mul, pow_mul, sq_abs]
    have hcoshint : Integrable (fun ω ↦ Real.cosh (t * X ω)) μ := by
      have hcosh : (fun ω ↦ Real.cosh (t * X ω)) =
          fun ω ↦ (Real.exp (t * X ω) + Real.exp ((-t) * X ω)) / 2 := by
        funext ω
        rw [Real.cosh_eq, neg_mul]
      rw [hcosh]
      exact ((h'.integrable_exp_mul t).add (h'.integrable_exp_mul (-t))).div_const 2
    have hpt : ∀ ω, t ^ (2 * i) / (2 * i).factorial * X ω ^ (2 * i) ≤ Real.cosh (t * X ω) := by
      intro ω
      have := pow_two_mul_div_factorial_le_cosh (t * X ω) i
      rw [mul_pow] at this
      calc t ^ (2 * i) / (2 * i).factorial * X ω ^ (2 * i) =
            t ^ (2 * i) * X ω ^ (2 * i) / (2 * i).factorial := by ring
        _ ≤ _ := this
    have hE := (integral_mono (hint.const_mul _) hcoshint hpt).trans (h'.integral_cosh_le t)
    rw [integral_const_mul] at hE
    have hfac : ((2 * i).factorial : ℝ) ≤ (2 * i : ℝ) ^ (2 * i) := by
      exact_mod_cast Nat.factorial_le_pow (2 * i)
    have htpow : t ^ (2 * i) = (2 * i / c') ^ i := by rw [pow_mul, ht2]
    have hexp : Real.exp (c' * t ^ 2 / 2) = Real.exp 1 ^ i := by
      rw [ht2, ← Real.exp_nat_mul]
      congr 1
      field_simp
    rw [htpow, hexp] at hE
    have hpos : 0 < (2 * i / (c' : ℝ)) ^ i / (2 * i).factorial := by positivity
    have hE' : ∫ ω, X ω ^ (2 * i) ∂μ ≤
        Real.exp 1 ^ i / ((2 * i / (c' : ℝ)) ^ i / (2 * i).factorial) := by
      rw [le_div_iff₀ hpos, mul_comm]
      exact hE
    have ha : 0 < (2 * i / (c' : ℝ)) ^ i := by positivity
    calc ∫ ω, X ω ^ (2 * i) ∂μ
        ≤ Real.exp 1 ^ i / ((2 * i / (c' : ℝ)) ^ i / (2 * i).factorial) := hE'
      _ = Real.exp 1 ^ i * (2 * i).factorial / (2 * i / (c' : ℝ)) ^ i := by
          field_simp
      _ ≤ Real.exp 1 ^ i * (2 * i : ℝ) ^ (2 * i) / (2 * i / (c' : ℝ)) ^ i := by
          gcongr
      _ = (2 * i * Real.exp 1 * c') ^ i := by
          have hc0 : (c' : ℝ) ≠ 0 := hc'.ne'
          have hi0 : (i : ℝ) ≠ 0 := hi'.ne'
          rw [pow_mul, ← mul_pow, ← div_pow]
          congr 1
          field_simp
  -- conclude, also at `c = 0`, by letting the parameter decrease to `c`
  refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
  have hcont : Continuous fun s : ℝ ↦ (2 * i * Real.exp 1 * (c + s)) ^ i := by fun_prop
  have hlim := hcont.tendsto 0
  simp only [add_zero] at hlim
  obtain ⟨δ, hδ, hball⟩ := Metric.tendsto_nhds_nhds.1 hlim ε hε
  have hδ2 : 0 < δ / 2 := by positivity
  have hb := hball (x := δ / 2) (by rw [dist_zero_right, Real.norm_of_nonneg hδ2.le]; linarith)
  rw [Real.dist_eq] at hb
  set c' : NNReal := c + ⟨δ / 2, hδ2.le⟩ with hc'
  have hc'R : (c' : ℝ) = c + δ / 2 := by rw [hc']; exact NNReal.coe_add _ _
  have hk := key c' (by rw [hc'R]; positivity) le_self_add
  rw [hc'R] at hk
  have := (abs_lt.1 hb).2
  linarith

/-! ### The explicit Hermite polynomials of degrees two and four -/

theorem hasDerivAt_exp_neg_mul_sq_div_two (v t : ℝ) :
    HasDerivAt (fun t ↦ Real.exp (-v * t ^ 2 / 2)) (-v * t * Real.exp (-v * t ^ 2 / 2)) t := by
  have h := (((hasDerivAt_pow 2 t).const_mul (-v)).div_const 2).exp
  convert h using 1
  push_cast
  ring

/-- A polynomial factor times the Gaussian weight `g(t) = e^{-vt²/2}`:
`(P g)' = (P' - v t P) g`. -/
theorem hasDerivAt_mul_exp_neg_mul_sq_div_two {P : ℝ → ℝ} {P' v t : ℝ} (hP : HasDerivAt P P' t) :
    HasDerivAt (fun t ↦ P t * Real.exp (-v * t ^ 2 / 2))
      ((P' - v * t * P t) * Real.exp (-v * t ^ 2 / 2)) t := by
  convert hP.mul (hasDerivAt_exp_neg_mul_sq_div_two v t) using 1
  ring

theorem iteratedDeriv_exp_neg_mul_sq_div_two (v : ℝ) :
    iteratedDeriv 1 (fun t ↦ Real.exp (-v * t ^ 2 / 2)) 0 = 0 ∧
    iteratedDeriv 2 (fun t ↦ Real.exp (-v * t ^ 2 / 2)) 0 = -v ∧
    iteratedDeriv 3 (fun t ↦ Real.exp (-v * t ^ 2 / 2)) 0 = 0 ∧
    iteratedDeriv 4 (fun t ↦ Real.exp (-v * t ^ 2 / 2)) 0 = 3 * v ^ 2 := by
  set g : ℝ → ℝ := fun t ↦ Real.exp (-v * t ^ 2 / 2)
  have i1 : iteratedDeriv 1 g = fun t ↦ (-v * t) * g t := by
    rw [iteratedDeriv_one]
    funext t
    exact (hasDerivAt_exp_neg_mul_sq_div_two v t).deriv
  have i2 : iteratedDeriv 2 g = fun t ↦ (v ^ 2 * t ^ 2 - v) * g t := by
    rw [iteratedDeriv_succ, i1]
    funext t
    have hP : HasDerivAt (fun t ↦ -v * t) (-v) t := by
      simpa using (hasDerivAt_id t).const_mul (-v)
    refine (hasDerivAt_mul_exp_neg_mul_sq_div_two (v := v) hP).deriv.trans ?_
    ring
  have i3 : iteratedDeriv 3 g = fun t ↦ (-v ^ 3 * t ^ 3 + 3 * v ^ 2 * t) * g t := by
    rw [iteratedDeriv_succ, i2]
    funext t
    have hP : HasDerivAt (fun t ↦ v ^ 2 * t ^ 2 - v) (v ^ 2 * (2 * t)) t := by
      have := ((hasDerivAt_pow 2 t).const_mul (v ^ 2)).sub_const v
      convert this using 1
      push_cast
      ring
    refine (hasDerivAt_mul_exp_neg_mul_sq_div_two (v := v) hP).deriv.trans ?_
    ring
  have i4 : iteratedDeriv 4 g = fun t ↦ (v ^ 4 * t ^ 4 - 6 * v ^ 3 * t ^ 2 + 3 * v ^ 2) * g t := by
    rw [iteratedDeriv_succ, i3]
    funext t
    have hP : HasDerivAt (fun t ↦ -v ^ 3 * t ^ 3 + 3 * v ^ 2 * t)
        (-v ^ 3 * (3 * t ^ 2) + 3 * v ^ 2) t := by
      refine HasDerivAt.congr_deriv (((hasDerivAt_pow 3 t).const_mul (-v ^ 3)).fun_add
        ((hasDerivAt_id' t).const_mul (3 * v ^ 2))) ?_
      push_cast
      ring
    refine (hasDerivAt_mul_exp_neg_mul_sq_div_two (v := v) hP).deriv.trans ?_
    ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [i1]; simp [g]
  · rw [i2]; simp [g]
  · rw [i3]; simp [g]
  · rw [i4]; simp [g]

/-- `H₂(x; v) = x² - v`. -/
theorem scaledHermite_two (v x : ℝ) : scaledHermite 2 v x = x ^ 2 - v := by
  obtain ⟨h1, h2, -, -⟩ := iteratedDeriv_exp_neg_mul_sq_div_two v
  rw [scaledHermite]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, iteratedDeriv_zero, h1, h2]
  norm_num
  ring

/-- `H₄(x; v) = x⁴ - 6vx² + 3v²`. -/
theorem scaledHermite_four (v x : ℝ) :
    scaledHermite 4 v x = x ^ 4 - 6 * v * x ^ 2 + 3 * v ^ 2 := by
  obtain ⟨h1, h2, h3, h4⟩ := iteratedDeriv_exp_neg_mul_sq_div_two v
  rw [scaledHermite]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, iteratedDeriv_zero, h1, h2, h3, h4]
  norm_num [Nat.choose]
  ring

/-! ### `L^{2N}` bounds of the Wick polynomials -/

section WickMoment

variable [IsProbabilityMeasure μ]

theorem enorm_rpow_two_mul_eq_ofReal (y : ℝ) (N : ℕ) :
    ‖y‖ₑ ^ ((2 * N : ℕ) : ℝ) = ENNReal.ofReal (y ^ (2 * N)) := by
  rw [Real.enorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) (by positivity),
    Real.rpow_natCast, (even_two_mul N).pow_abs]

omit [IsProbabilityMeasure μ] in
/-- An `L^{2N}` bound from a bound of the `2N`-th moment. -/
theorem eLpNorm_le_ofReal_of_integral_pow_le {f : Ω → ℝ} (hf : AEStronglyMeasurable f μ) {N : ℕ}
    (hN : N ≠ 0) (hint : Integrable (fun ω ↦ f ω ^ (2 * N)) μ) {B : ℝ} (hB : 0 ≤ B)
    (h : ∫ ω, f ω ^ (2 * N) ∂μ ≤ B ^ (2 * N)) :
    eLpNorm f ((2 * N : ℕ) : ENNReal) μ ≤ ENNReal.ofReal B := by
  have hq : (0 : ℝ) < ((2 * N : ℕ) : ℝ) := by positivity
  have h2N : 2 * N ≠ 0 := by omega
  rw [eLpNorm_eq_eLpNorm' (by exact_mod_cast h2N) (ENNReal.natCast_ne_top _) hf,
    ENNReal.toReal_natCast, eLpNorm'_eq_lintegral_enorm]
  simp_rw [enorm_rpow_two_mul_eq_ofReal]
  have hnn : 0 ≤ᵐ[μ] fun ω ↦ f ω ^ (2 * N) :=
    Filter.Eventually.of_forall fun ω ↦ (even_two_mul N).pow_nonneg _
  rw [← ofReal_integral_eq_lintegral_ofReal hint hnn,
    ENNReal.ofReal_rpow_of_nonneg (integral_nonneg_of_ae hnn) (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  calc (∫ ω, f ω ^ (2 * N) ∂μ) ^ (1 / ((2 * N : ℕ) : ℝ))
      ≤ (B ^ (2 * N)) ^ (1 / ((2 * N : ℕ) : ℝ)) :=
        Real.rpow_le_rpow (integral_nonneg_of_ae hnn) h (by positivity)
    _ = B := by rw [one_div, Real.pow_rpow_inv_natCast hB h2N]

omit [IsProbabilityMeasure μ] in
/-- A bound of the `2N`-th moment from an `L^{2N}` bound. -/
theorem integral_pow_le_of_eLpNorm_le {f : Ω → ℝ} (hf : AEStronglyMeasurable f μ) {N : ℕ}
    (hN : N ≠ 0) {B : ℝ} (hB : 0 ≤ B)
    (h : eLpNorm f ((2 * N : ℕ) : ENNReal) μ ≤ ENNReal.ofReal B) :
    ∫ ω, f ω ^ (2 * N) ∂μ ≤ B ^ (2 * N) := by
  have hq : (0 : ℝ) < ((2 * N : ℕ) : ℝ) := by positivity
  have h2N : 2 * N ≠ 0 := by omega
  rw [eLpNorm_eq_eLpNorm' (by exact_mod_cast h2N) (ENNReal.natCast_ne_top _) hf,
    ENNReal.toReal_natCast] at h
  have hle : ∫⁻ ω, ENNReal.ofReal (f ω ^ (2 * N)) ∂μ ≤ ENNReal.ofReal (B ^ (2 * N)) := by
    rw [lintegral_congr fun ω ↦ (enorm_rpow_two_mul_eq_ofReal (f ω) N).symm,
      lintegral_rpow_enorm_eq_rpow_eLpNorm' hq]
    calc eLpNorm' f ((2 * N : ℕ) : ℝ) μ ^ ((2 * N : ℕ) : ℝ)
        ≤ ENNReal.ofReal B ^ ((2 * N : ℕ) : ℝ) := ENNReal.rpow_le_rpow h hq.le
      _ = ENNReal.ofReal (B ^ (2 * N)) := by
          rw [ENNReal.ofReal_rpow_of_nonneg hB hq.le, Real.rpow_natCast]
  rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun ω ↦
    (even_two_mul N).pow_nonneg _) (hf.pow _)]
  calc (∫⁻ ω, ENNReal.ofReal (f ω ^ (2 * N)) ∂μ).toReal
      ≤ (ENNReal.ofReal (B ^ (2 * N))).toReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hle
    _ = B ^ (2 * N) := ENNReal.toReal_ofReal (by positivity)

/-- `‖X^{2j}‖_{2N} ≤ (4jNec)^j` for a sub-Gaussian `X` with parameter `c`. -/
theorem HasSubgaussianMGF.eLpNorm_pow_two_mul_le {c : NNReal} (h : HasSubgaussianMGF X c μ)
    {N : ℕ} (hN : N ≠ 0) {j : ℕ} (hj : j ≠ 0) :
    eLpNorm (fun ω ↦ X ω ^ (2 * j)) ((2 * N : ℕ) : ENNReal) μ ≤
      ENNReal.ofReal ((4 * j * N * Real.exp 1 * c) ^ j) := by
  refine eLpNorm_le_ofReal_of_integral_pow_le (h.aestronglyMeasurable.pow _) hN ?_
    (by positivity) ?_
  · have := (h.memLp ((2 * (2 * j * N) : ℕ) : NNReal)).integrable_norm_pow
      (by simp [hN, hj])
    refine this.congr (Filter.Eventually.of_forall fun ω ↦ ?_)
    simp only [Real.norm_eq_abs, Pi.pow_apply]
    rw [(even_two_mul _).pow_abs, ← pow_mul]
    ring_nf
  · have hm := h.integral_pow_two_mul_le (2 * j * N)
    calc ∫ ω, (X ω ^ (2 * j)) ^ (2 * N) ∂μ = ∫ ω, X ω ^ (2 * (2 * j * N)) ∂μ := by
          congr 1; funext ω; rw [← pow_mul]; ring_nf
      _ ≤ (2 * ((2 * j * N : ℕ) : ℝ) * Real.exp 1 * c) ^ (2 * j * N) := hm
      _ = ((4 * j * N * Real.exp 1 * c) ^ j) ^ (2 * N) := by
          rw [← pow_mul]; push_cast; ring_nf

theorem eLpNorm_const_le_of_isProbabilityMeasure (k : ℝ) {p : ENNReal} (hp : p ≠ 0) :
    eLpNorm (fun _ : Ω ↦ k) p μ ≤ ENNReal.ofReal |k| := by
  rw [eLpNorm_const k hp (IsProbabilityMeasure.ne_zero μ), measure_univ, ENNReal.one_rpow,
    mul_one, Real.enorm_eq_ofReal_abs]

theorem exp_one_sq_lt : Real.exp 1 ^ 2 < 7.39 := by
  have h := Real.exp_one_lt_d9
  have h0 := Real.exp_pos 1
  nlinarith

/-- **The fourth Wick polynomial in `L^{2N}`** (VTM1 L1033–1042): for a sub-Gaussian `X` with
parameter `v`, `N ≥ 1` and `e > 0`, `E (e⁻⁴H₄(X; v) - c)^{2N} ≤ (600N²v²e⁻⁴ + |c|)^{2N}`. -/
theorem HasSubgaussianMGF.integral_wick_four_pow_le {v : NNReal} (h : HasSubgaussianMGF X v μ)
    {N : ℕ} (hN : 1 ≤ N) (e c : ℝ) :
    ∫ ω, (e⁻¹ ^ 4 * scaledHermite 4 v (X ω) - c) ^ (2 * N) ∂μ ≤
      (600 * N ^ 2 * (v : ℝ) ^ 2 * e⁻¹ ^ 4 + |c|) ^ (2 * N) := by
  have hN0 : N ≠ 0 := by omega
  have hp : (1 : ENNReal) ≤ ((2 * N : ℕ) : ENNReal) := by exact_mod_cast (by omega : 1 ≤ 2 * N)
  have hX := h.aestronglyMeasurable
  set a : ℝ := e⁻¹ ^ 4
  have ha : 0 ≤ a := by positivity
  have hsplit : (fun ω ↦ e⁻¹ ^ 4 * scaledHermite 4 v (X ω) - c) =
      ((a • fun ω ↦ X ω ^ (2 * 2)) + ((-(6 * a * v)) • fun ω ↦ X ω ^ (2 * 1))) +
        fun _ ↦ 3 * a * (v : ℝ) ^ 2 - c := by
    funext ω
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, scaledHermite_four, a]
    ring
  have h4 := h.eLpNorm_pow_two_mul_le hN0 (j := 2) (by norm_num)
  have h2 := h.eLpNorm_pow_two_mul_le hN0 (j := 1) (by norm_num)
  have hE : eLpNorm (fun ω ↦ e⁻¹ ^ 4 * scaledHermite 4 v (X ω) - c) ((2 * N : ℕ) : ENNReal) μ ≤
      ENNReal.ofReal (600 * N ^ 2 * (v : ℝ) ^ 2 * e⁻¹ ^ 4 + |c|) := by
    rw [hsplit]
    refine (eLpNorm_add_le hp).trans ?_
    refine (add_le_add (eLpNorm_add_le hp)
      (eLpNorm_const_le_of_isProbabilityMeasure _ (by positivity))).trans ?_
    rw [eLpNorm_const_smul, eLpNorm_const_smul]
    refine (add_le_add (add_le_add (mul_le_mul_right (by exact h4) _)
      (mul_le_mul_right (by exact h2) _)) le_rfl).trans ?_
    rw [Real.enorm_eq_ofReal_abs, Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_mul (abs_nonneg _),
      ← ENNReal.ofReal_mul (abs_nonneg _), ← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (abs_nonneg _)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [abs_of_nonneg ha, abs_neg, abs_of_nonneg (by positivity)]
    have hc3 : |3 * a * (v : ℝ) ^ 2 - c| ≤ 3 * a * (v : ℝ) ^ 2 + |c| := by
      refine (abs_sub _ _).trans ?_
      rw [abs_of_nonneg (by positivity)]
    have hexp := exp_one_sq_lt
    have hexp1 : Real.exp 1 ≤ 2.72 := (Real.exp_one_lt_d9).le.trans (by norm_num)
    have hNR : (1 : ℝ) ≤ N := by exact_mod_cast hN
    have hv : (0 : ℝ) ≤ v := v.2
    have hpoly : 64 * (N : ℝ) ^ 2 * Real.exp 1 ^ 2 + 24 * N * Real.exp 1 + 3 ≤
        600 * (N : ℝ) ^ 2 := by
      nlinarith [mul_le_mul_of_nonneg_left hexp.le (sq_nonneg (N : ℝ)),
        mul_le_mul_of_nonneg_left hexp1 (by positivity : (0 : ℝ) ≤ N)]
    have hav : 0 ≤ a * (v : ℝ) ^ 2 := by positivity
    have key : a * (4 * (2 : ℕ) * N * Real.exp 1 * v) ^ 2 + 6 * a * v * (4 * (1 : ℕ) * N *
        Real.exp 1 * v) ^ 1 + 3 * a * (v : ℝ) ^ 2 ≤ 600 * N ^ 2 * (v : ℝ) ^ 2 * a := by
      calc a * (4 * (2 : ℕ) * N * Real.exp 1 * v) ^ 2 + 6 * a * v * (4 * (1 : ℕ) * N *
            Real.exp 1 * v) ^ 1 + 3 * a * (v : ℝ) ^ 2 =
            a * (v : ℝ) ^ 2 * (64 * (N : ℝ) ^ 2 * Real.exp 1 ^ 2 + 24 * N * Real.exp 1 + 3) := by
              push_cast; ring
        _ ≤ a * (v : ℝ) ^ 2 * (600 * (N : ℝ) ^ 2) := mul_le_mul_of_nonneg_left hpoly hav
        _ = 600 * N ^ 2 * (v : ℝ) ^ 2 * a := by ring
    have hae : 600 * (N : ℝ) ^ 2 * (v : ℝ) ^ 2 * e⁻¹ ^ 4 = 600 * N ^ 2 * (v : ℝ) ^ 2 * a := rfl
    push_cast at key ⊢
    linarith
  have hm4 : AEStronglyMeasurable (fun ω ↦ X ω ^ (2 * 2)) μ := hX.pow _
  have hm2 : AEStronglyMeasurable (fun ω ↦ X ω ^ (2 * 1)) μ := hX.pow _
  have hmeas : AEStronglyMeasurable (fun ω ↦ e⁻¹ ^ 4 * scaledHermite 4 v (X ω) - c) μ := by
    rw [hsplit]
    exact ((hm4.const_smul a).add (hm2.const_smul _)).add aestronglyMeasurable_const
  exact integral_pow_le_of_eLpNorm_le hmeas hN0 (by positivity) hE

/-- **The second Wick polynomial in `L^{2N}`** (VTM1 L1038–1040): for a sub-Gaussian `X` with
parameter `v`, `N ≥ 1`, `E (e⁻²H₂(X; v) - c)^{2N} ≤ (12Nve⁻² + |c|)^{2N}`. -/
theorem HasSubgaussianMGF.integral_wick_two_pow_le {v : NNReal} (h : HasSubgaussianMGF X v μ)
    {N : ℕ} (hN : 1 ≤ N) (e c : ℝ) :
    ∫ ω, (e⁻¹ ^ 2 * scaledHermite 2 v (X ω) - c) ^ (2 * N) ∂μ ≤
      (12 * N * (v : ℝ) * e⁻¹ ^ 2 + |c|) ^ (2 * N) := by
  have hN0 : N ≠ 0 := by omega
  have hp : (1 : ENNReal) ≤ ((2 * N : ℕ) : ENNReal) := by exact_mod_cast (by omega : 1 ≤ 2 * N)
  have hX := h.aestronglyMeasurable
  set a : ℝ := e⁻¹ ^ 2
  have ha : 0 ≤ a := by positivity
  have hsplit : (fun ω ↦ e⁻¹ ^ 2 * scaledHermite 2 v (X ω) - c) =
      (a • fun ω ↦ X ω ^ (2 * 1)) + fun _ ↦ -(a * v) - c := by
    funext ω
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, scaledHermite_two, a]
    ring
  have h2 := h.eLpNorm_pow_two_mul_le hN0 (j := 1) (by norm_num)
  have hE : eLpNorm (fun ω ↦ e⁻¹ ^ 2 * scaledHermite 2 v (X ω) - c) ((2 * N : ℕ) : ENNReal) μ ≤
      ENNReal.ofReal (12 * N * (v : ℝ) * e⁻¹ ^ 2 + |c|) := by
    rw [hsplit]
    refine (eLpNorm_add_le hp).trans ?_
    refine (add_le_add le_rfl
      (eLpNorm_const_le_of_isProbabilityMeasure _ (by positivity))).trans ?_
    rw [eLpNorm_const_smul]
    refine (add_le_add (mul_le_mul_right (by exact h2) _) le_rfl).trans ?_
    rw [Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_mul (abs_nonneg _),
      ← ENNReal.ofReal_add (by positivity) (abs_nonneg _)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [abs_of_nonneg ha]
    have hc2 : |-(a * (v : ℝ)) - c| ≤ a * v + |c| := by
      refine (abs_sub _ _).trans ?_
      rw [abs_neg, abs_of_nonneg (by positivity)]
    have hexp1 : Real.exp 1 ≤ 2.72 := (Real.exp_one_lt_d9).le.trans (by norm_num)
    have hNR : (1 : ℝ) ≤ N := by exact_mod_cast hN
    have hav : 0 ≤ a * (v : ℝ) := by positivity
    have key : a * (4 * (1 : ℕ) * N * Real.exp 1 * v) ^ 1 + a * v ≤ 12 * N * (v : ℝ) * a := by
      calc a * (4 * (1 : ℕ) * N * Real.exp 1 * v) ^ 1 + a * v =
            a * v * (4 * N * Real.exp 1 + 1) := by push_cast; ring
        _ ≤ a * v * (12 * N) := mul_le_mul_of_nonneg_left
            (by nlinarith [mul_le_mul_of_nonneg_left hexp1 (by positivity : (0 : ℝ) ≤ N)]) hav
        _ = 12 * N * (v : ℝ) * a := by ring
    have hae : 12 * (N : ℝ) * (v : ℝ) * e⁻¹ ^ 2 = 12 * N * (v : ℝ) * a := rfl
    push_cast at key ⊢
    linarith
  have hm2 : AEStronglyMeasurable (fun ω ↦ X ω ^ (2 * 1)) μ := hX.pow _
  have hmeas : AEStronglyMeasurable (fun ω ↦ e⁻¹ ^ 2 * scaledHermite 2 v (X ω) - c) μ := by
    rw [hsplit]
    exact (hm2.const_smul a).add aestronglyMeasurable_const
  exact integral_pow_le_of_eLpNorm_le hmeas hN0 (by positivity) hE

end WickMoment

end ProbabilityTheory
