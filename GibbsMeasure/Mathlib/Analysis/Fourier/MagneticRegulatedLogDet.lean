/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.Fourier.MagneticProperTimeRegulator
public import GibbsMeasure.Mathlib.Analysis.Fourier.MagneticSpacing

/-!
# The proper-time regulated logarithmic determinant

The proper-time regulator `W̄_t = t w(H/t)`, `w(λ) = λ/(e^λ - 1)`, replaces the mass `t` of
`log det (H + t)` by `log det (H + W̄_t)`, the functional calculus of `λ ↦ log (λ + t w(λ/t))`.
With `g(x) = x + w(x) = ψ(x)⁻¹` the derivatives of that function are `t^{-j}` times the cumulants
`g'/g`, `g''/g - (g'/g)²`, `g'''/g - 3 (g''/g)(g'/g) + 2 (g'/g)³` at `λ/t`
(`Jet3.regLog`, `Jet3.hasDerivs_regLog`), and they differ from those of `log (λ + t)` by
`C t/(λ + t)^{j+1}` (`Jet3.exists_abs_regLog_sub_log_le`), from the decay of `w` and its
derivatives (`Real.exists_abs_regulatorRatio_le`).

* `funCoeff θ H₁ H₂ φ`: **the coefficient of degree two of the trace per cell of `φ(H)`**,
  `H = ε + H₁ + H₂`, `ε` the lattice Laplace symbol; `logDetCoeff` is the case
  `φ = log(· + m)` (`logDetCoeff_eq_funCoeff`); `re_trace_funCalc_c₂`: its integrand.
* `exists_integral_brillouinZone_inv_pow_le`: `∫_{[-π,π]^ι} (ε + m)^{-j} ≤ K/m` for `2j ≤ d + 2`.
* `exists_abs_funCoeff_sub_le`: **two functional calculi with derivatives differing by
  `C₀ t/(λ + t)^{j+1}` have coefficients differing by `K C₀ (A + B + n F²)`**, `K` depending
  only on `d ≥ 4`, for `|Re tr H₂| ≤ A ε`, `|Re tr H₁²| ≤ B`, `|θ_{ab}| ≤ F`, uniformly in
  `0 < t ≤ 1`. Applied to `φ = regLog t`, `ψ = log t` it compares the proper-time regulated
  determinant with the massive one at the same scale without a logarithm: the difference is a
  scale-invariant function of `λ/t` decaying at infinity, whose coefficient involves only
  `∫ t/(ε + t)³ = O(1)`.

## References

* [CA] *Theorem 0: complete account*, §10.6, Lemma (the proper-time regulator and the heat
  integral); RS7 §7.2, `CMP-REF`.
-/

@[expose] public section

open MeasureTheory Real Set Filter Finset
open scoped ContDiff Matrix.Norms.L2Operator

/-! ### A lattice resolvent integral of high order -/

section Lattice

variable {ι : Type*} [Fintype ι]

/-- **The lattice resolvent integral of order `j ≤ d/2 + 1`**: `∫_{[-π,π]^ι} (ε + m)^{-j} ≤ K/m`
for `0 < m ≤ 1`, `d = card ι ≥ 2j - 2`: the heat integral `∫ e^{-σε}` decays like `σ^{-d/2}`. -/
theorem exists_integral_brillouinZone_inv_pow_le {j : ℕ} (hj : 1 ≤ j)
    (hjd : 2 * j ≤ Fintype.card ι + 2) :
    ∃ K, ∀ m : ℝ, 0 < m → m ≤ 1 →
      ∫ κ in brillouinZone ι, ((latticeLaplaceSymbol κ + m) ^ j)⁻¹ ≤ K / m := by
  obtain ⟨K₁, hK₁⟩ := exists_abs_integral_brillouinZone_sub_le (ι := ι) (P := fun _ ↦ (1 : ℝ))
    (Pm := fun _ ↦ 1) (m := 0) continuous_const continuous_const (fun c _ u ↦ by simp)
    zero_le_one le_rfl (fun u ↦ by simp) (fun κ _ ↦ by simp)
  set G₁ := ∫ u : ι → ℝ, exp (-∑ μ, u μ ^ 2) * 1
  set V := (volume (brillouinZone ι)).toReal
  set h : ℝ → ℝ := fun σ ↦ ∫ κ in brillouinZone ι, exp (-(σ * latticeLaplaceSymbol κ))
  have hfac : (1 : ℝ) ≤ (j - 1).factorial := by exact_mod_cast Nat.factorial_pos _
  refine ⟨V + (|G₁| + |K₁|), fun m hm hm1 ↦ ?_⟩
  have e := integral_brillouinZone_div_pow_eq (ι := ι) (P := fun _ ↦ 1) continuous_const hj hm
  simp only [one_div, mul_one] at e
  rw [e]
  have hh0 (σ : ℝ) : 0 ≤ h σ := setIntegral_nonneg isClosed_brillouinZone.measurableSet
    fun κ _ ↦ by positivity
  have hbound (σ : ℝ) (hσ : 0 < σ) : σ ^ (j - 1) * exp (-(m * σ)) * h σ ≤
      (V + (|G₁| + |K₁|)) * exp (-(m * σ)) := by
    rcases le_or_gt σ 1 with hσ1 | hσ1
    · have h₁ : |∫ κ in brillouinZone ι, exp (-(σ * latticeLaplaceSymbol κ)) * 1| ≤ 1 * V :=
        abs_integral_brillouinZone_exp_mul_le (fun κ _ ↦ by simp) hσ.le
      have h₂ : σ ^ (j - 1) ≤ 1 := pow_le_one₀ hσ.le hσ1
      simp only [mul_one, one_mul] at h₁
      change |h σ| ≤ V at h₁
      rw [abs_of_nonneg (hh0 σ)] at h₁
      calc σ ^ (j - 1) * exp (-(m * σ)) * h σ ≤ 1 * exp (-(m * σ)) * V := by
            gcongr
      _ ≤ (V + (|G₁| + |K₁|)) * exp (-(m * σ)) := by
            rw [one_mul, mul_comm]
            gcongr
            linarith [abs_nonneg G₁, abs_nonneg K₁]
    · have hs : (1 : ℝ) ≤ √σ := by rw [show (1 : ℝ) = √1 by simp]; exact sqrt_le_sqrt hσ1.le
      have hsq : √σ ^ 2 = σ := sq_sqrt hσ.le
      have hE := hK₁ (√σ) hs
      simp only [hsq, mul_one, add_zero] at hE
      have hd : (√σ ^ (Fintype.card ι + 1))⁻¹ ≤ (√σ ^ Fintype.card ι)⁻¹ :=
        inv_anti₀ (by positivity) (pow_le_pow_right₀ hs (by omega))
      have hEb : h σ ≤ (|G₁| + |K₁|) * (√σ ^ Fintype.card ι)⁻¹ := by
        have h' := (abs_sub_abs_le_abs_sub _ _).trans hE
        change |h σ| - _ ≤ _ at h'
        rw [abs_of_nonneg (hh0 σ), abs_mul,
          abs_of_pos (by positivity : (0 : ℝ) < (√σ ^ _)⁻¹)] at h'
        have hK₁' : K₁ * (√σ ^ (Fintype.card ι + 1))⁻¹ ≤ |K₁| * (√σ ^ Fintype.card ι)⁻¹ :=
          mul_le_mul (le_abs_self K₁) hd (by positivity) (abs_nonneg _)
        nlinarith [abs_nonneg G₁, mul_comm (√σ ^ Fintype.card ι)⁻¹ |G₁|]
      have hpow : σ ^ (j - 1) ≤ √σ ^ Fintype.card ι := by
        calc σ ^ (j - 1) = √σ ^ (2 * (j - 1)) := by rw [pow_mul, hsq]
          _ ≤ √σ ^ Fintype.card ι := pow_le_pow_right₀ hs (by omega)
      have hsd : 0 < √σ ^ Fintype.card ι := by positivity
      calc σ ^ (j - 1) * exp (-(m * σ)) * h σ
          ≤ √σ ^ Fintype.card ι * exp (-(m * σ)) *
              ((|G₁| + |K₁|) * (√σ ^ Fintype.card ι)⁻¹) := by
            gcongr
        _ = (|G₁| + |K₁|) * exp (-(m * σ)) := by
            field_simp
        _ ≤ (V + (|G₁| + |K₁|)) * exp (-(m * σ)) :=
            mul_le_mul_of_nonneg_right (le_add_of_nonneg_left ENNReal.toReal_nonneg)
              (exp_pos _).le
  have hint : IntegrableOn (fun σ ↦ (V + (|G₁| + |K₁|)) * exp (-(m * σ))) (Ioi 0) := by
    have := (integrableOn_Ioi_pow_mul_exp_neg_mul 0 hm).const_mul (V + (|G₁| + |K₁|))
    simp only [pow_zero, one_mul] at this
    exact this
  have hI : ∫ σ in Ioi (0 : ℝ), σ ^ (j - 1) * exp (-(m * σ)) * h σ ≤
      ∫ σ in Ioi (0 : ℝ), (V + (|G₁| + |K₁|)) * exp (-(m * σ)) :=
    integral_mono_of_nonneg (ae_restrict_of_forall_mem measurableSet_Ioi
      fun σ (hσ : 0 < σ) ↦ by have := hh0 σ; positivity) hint
      (ae_restrict_of_forall_mem measurableSet_Ioi hbound)
  have hexp : ∫ σ in Ioi (0 : ℝ), (V + (|G₁| + |K₁|)) * exp (-(m * σ)) =
      (V + (|G₁| + |K₁|)) / m := by
    rw [integral_const_mul]
    have := integral_Ioi_pow_mul_exp_neg_mul (j := 1) le_rfl hm
    simp only [Nat.sub_self, pow_zero, one_mul, Nat.factorial_zero, Nat.cast_one, pow_one] at this
    rw [this, mul_one_div]
  have hpos : 0 ≤ ∫ σ in Ioi (0 : ℝ), σ ^ (j - 1) * exp (-(m * σ)) * h σ :=
    setIntegral_nonneg measurableSet_Ioi fun σ (hσ : 0 < σ) ↦ by have := hh0 σ; positivity
  calc ((j - 1).factorial : ℝ)⁻¹ * ∫ σ in Ioi (0 : ℝ), σ ^ (j - 1) * exp (-(m * σ)) * h σ
      ≤ 1 * ∫ σ in Ioi (0 : ℝ), σ ^ (j - 1) * exp (-(m * σ)) * h σ :=
        mul_le_mul_of_nonneg_right (inv_le_one_of_one_le₀ hfac) hpos
    _ ≤ (V + (|G₁| + |K₁|)) / m := by rw [one_mul, ← hexp]; exact hI

end Lattice

namespace Real

/-- `g'/g` for `g(x) = x + w(x) = ψ(x)⁻¹`: the logarithmic derivative of the regulated symbol. -/
noncomputable def regulatorRatio₁ (x : ℝ) : ℝ :=
  (1 + deriv expRegulator x) / (x + expRegulator x)

/-- `g''/g` for `g(x) = x + w(x)`. -/
noncomputable def regulatorRatio₂ (x : ℝ) : ℝ :=
  deriv (deriv expRegulator) x / (x + expRegulator x)

/-- `g'''/g` for `g(x) = x + w(x)`. -/
noncomputable def regulatorRatio₃ (x : ℝ) : ℝ :=
  deriv (deriv (deriv expRegulator)) x / (x + expRegulator x)

theorem add_expRegulator_pos (x : ℝ) : 0 < x + expRegulator x := by
  have h : x + expRegulator x = (oneSubExpNegDiv x)⁻¹ := by
    rw [expRegulator]
    ring
  rw [h]
  exact inv_pos.2 (oneSubExpNegDiv_pos x)

/-- **The ratios of the regulated symbol against `1/(1 + x)`**: for `x ≥ 0`,
`|g'/g - (1 + x)⁻¹| ≤ C (1 + x)⁻²` and `|g''/g|, |g'''/g| ≤ C (1 + x)⁻⁴`, `g(x) = x + w(x)`. -/
theorem exists_abs_regulatorRatio_le : ∃ C, 0 ≤ C ∧ ∀ x, 0 ≤ x →
    |regulatorRatio₁ x - (1 + x)⁻¹| ≤ C * ((1 + x)⁻¹) ^ 2 ∧
      |regulatorRatio₂ x| ≤ C * ((1 + x)⁻¹) ^ 4 ∧ |regulatorRatio₃ x| ≤ C * ((1 + x)⁻¹) ^ 4 := by
  obtain ⟨M, hM⟩ := exists_bound_expRegulator
  have hM0 : 0 ≤ M := (mul_nonneg (by norm_num) (abs_nonneg _)).trans (hM 0 le_rfl).1
  refine ⟨2 * (1 + 2 * M), by positivity, fun x hx ↦ ?_⟩
  obtain ⟨b₀, b₁, b₂, b₃⟩ := hM x hx
  have hh1 : 1 ≤ 1 + x := by linarith
  have hh0 : 0 < 1 + x := by linarith
  have hg : (1 + x) / 2 ≤ x + expRegulator x := half_one_add_le_add_expRegulator hx
  have hg0 : 0 < x + expRegulator x := by linarith
  have hh3 : 0 < (1 + x) ^ 3 := by positivity
  have e (y : ℝ) (hy : (1 + x) ^ 3 * |y| ≤ M) : |y| ≤ M * ((1 + x) ^ 3)⁻¹ := by
    rw [le_mul_inv_iff₀ hh3, mul_comm]
    exact hy
  have key₂ (y : ℝ) (hy : (1 + x) ^ 3 * |y| ≤ M) :
      |y / (x + expRegulator x)| ≤ 2 * (1 + 2 * M) * ((1 + x)⁻¹) ^ 4 := by
    have hy' := e y hy
    rw [abs_div, abs_of_pos hg0]
    calc |y| / (x + expRegulator x) ≤ |y| / ((1 + x) / 2) :=
          div_le_div_of_nonneg_left (abs_nonneg _) (by positivity) hg
      _ ≤ M * ((1 + x) ^ 3)⁻¹ / ((1 + x) / 2) := by gcongr
      _ = 2 * M * ((1 + x)⁻¹) ^ 4 := by field_simp
      _ ≤ 2 * (1 + 2 * M) * ((1 + x)⁻¹) ^ 4 := by gcongr; linarith
  refine ⟨?_, key₂ _ b₂, key₂ _ b₃⟩
  have hw : |expRegulator x| ≤ M := (e _ b₀).trans (mul_le_of_le_one_right hM0
    (inv_le_one_of_one_le₀ (one_le_pow₀ hh1)))
  have hw' : |deriv expRegulator x| * (1 + x) ≤ M := by
    have := e _ b₁
    calc |deriv expRegulator x| * (1 + x) ≤ M * ((1 + x) ^ 3)⁻¹ * (1 + x) := by gcongr
      _ = M * ((1 + x) ^ 2)⁻¹ := by field_simp
      _ ≤ M := mul_le_of_le_one_right hM0 (inv_le_one_of_one_le₀ (one_le_pow₀ hh1))
  have hnum : |1 - expRegulator x + deriv expRegulator x * (1 + x)| ≤ 1 + 2 * M := by
    calc |1 - expRegulator x + deriv expRegulator x * (1 + x)|
        ≤ |1 - expRegulator x| + |deriv expRegulator x * (1 + x)| := abs_add_le _ _
      _ ≤ (1 + |expRegulator x|) + |deriv expRegulator x| * (1 + x) := by
          gcongr
          · exact (abs_sub _ _).trans (by rw [abs_one])
          · rw [abs_mul, abs_of_pos hh0]
      _ ≤ 1 + 2 * M := by linarith
  have hdiff : regulatorRatio₁ x - (1 + x)⁻¹ =
      (1 - expRegulator x + deriv expRegulator x * (1 + x)) /
        ((x + expRegulator x) * (1 + x)) := by
    simp only [regulatorRatio₁]
    have := hg0.ne'
    have := hh0.ne'
    field_simp
    ring
  have hden : 0 < (x + expRegulator x) * (1 + x) := mul_pos hg0 hh0
  rw [hdiff, abs_div, abs_of_pos hden, div_le_iff₀ hden]
  calc |1 - expRegulator x + deriv expRegulator x * (1 + x)| ≤ 1 + 2 * M := hnum
    _ = 2 * (1 + 2 * M) * ((1 + x)⁻¹) ^ 2 * ((1 + x) / 2 * (1 + x)) := by field_simp
    _ ≤ 2 * (1 + 2 * M) * ((1 + x)⁻¹) ^ 2 * ((x + expRegulator x) * (1 + x)) := by gcongr

end Real


namespace Real

/-- **The second cumulant against its model**: if `|a - u| ≤ C u²` and `|b| ≤ C u⁴`, `0 ≤ u ≤ 1`,
then `|b - a² + u²| ≤ C (3 + C) u³`. -/
theorem abs_sub_sq_add_sq_le {a b u C : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (hC : 0 ≤ C)
    (ha : |a - u| ≤ C * u ^ 2) (hb : |b| ≤ C * u ^ 4) :
    |b - a ^ 2 + u ^ 2| ≤ C * (3 + C) * u ^ 3 := by
  have hap : |a + u| ≤ (C + 2) * u := by
    calc |a + u| = |(a - u) + 2 * u| := by ring_nf
      _ ≤ |a - u| + |2 * u| := abs_add_le _ _
      _ ≤ C * u ^ 2 + 2 * u := by rw [abs_of_nonneg (by positivity : 0 ≤ 2 * u)]; gcongr
      _ ≤ C * u + 2 * u := by gcongr; nlinarith
      _ = (C + 2) * u := by ring
  have h43 : u ^ 4 ≤ u ^ 3 := pow_le_pow_of_le_one hu0 hu1 (by norm_num)
  calc |b - a ^ 2 + u ^ 2| = |b - (a - u) * (a + u)| := by ring_nf
    _ ≤ |b| + |a - u| * |a + u| := by
        rw [← abs_mul]
        exact abs_sub _ _
    _ ≤ C * u ^ 4 + C * u ^ 2 * ((C + 2) * u) := by gcongr
    _ ≤ C * u ^ 3 + C * u ^ 2 * ((C + 2) * u) := by gcongr
    _ = C * (3 + C) * u ^ 3 := by ring

/-- **The third cumulant against its model**: if `|a - u| ≤ C u²`, `|b| ≤ C u⁴`, `|c| ≤ C u⁴`,
`0 ≤ u ≤ 1`, then `|c - 3ba + 2a³ - 2u³| ≤ C (1 + 3(1 + C) + 2(3 + 3C + C²)) u⁴`. -/
theorem abs_cumulant_three_sub_le {a b c u C : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (hC : 0 ≤ C)
    (ha : |a - u| ≤ C * u ^ 2) (hb : |b| ≤ C * u ^ 4) (hc : |c| ≤ C * u ^ 4) :
    |c - 3 * b * a + 2 * a ^ 3 - 2 * u ^ 3| ≤
      C * (1 + 3 * (1 + C) + 2 * (3 + 3 * C + C ^ 2)) * u ^ 4 := by
  have haa : |a| ≤ (1 + C) * u := by
    calc |a| = |(a - u) + u| := by ring_nf
      _ ≤ |a - u| + |u| := abs_add_le _ _
      _ ≤ C * u ^ 2 + u := by rw [abs_of_nonneg hu0]; gcongr
      _ ≤ C * u + u := by gcongr; nlinarith
      _ = (1 + C) * u := by ring
  have hq : |a ^ 2 + a * u + u ^ 2| ≤ (3 + 3 * C + C ^ 2) * u ^ 2 := by
    calc |a ^ 2 + a * u + u ^ 2| ≤ |a| ^ 2 + |a| * u + u ^ 2 := by
          refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans ?_) ?_)
          · rw [abs_pow, abs_mul, abs_of_nonneg hu0]
          · rw [abs_of_nonneg (sq_nonneg u)]
      _ ≤ ((1 + C) * u) ^ 2 + (1 + C) * u * u + u ^ 2 := by gcongr
      _ = (3 + 3 * C + C ^ 2) * u ^ 2 := by ring
  have h54 : u ^ 5 ≤ u ^ 4 := pow_le_pow_of_le_one hu0 hu1 (by norm_num)
  calc |c - 3 * b * a + 2 * a ^ 3 - 2 * u ^ 3| =
        |c - 3 * (b * a) + 2 * ((a - u) * (a ^ 2 + a * u + u ^ 2))| := by ring_nf
    _ ≤ |c| + 3 * (|b| * |a|) + 2 * (|a - u| * |a ^ 2 + a * u + u ^ 2|) := by
        refine (abs_add_le _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add le_rfl ?_))
          ?_)
        · rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 3)]
        · rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    _ ≤ C * u ^ 4 + 3 * (C * u ^ 4 * ((1 + C) * u)) +
          2 * (C * u ^ 2 * ((3 + 3 * C + C ^ 2) * u ^ 2)) := by gcongr
    _ = C * u ^ 4 + 3 * (C * (1 + C)) * u ^ 5 + 2 * (C * (3 + 3 * C + C ^ 2)) * u ^ 4 := by
        ring
    _ ≤ C * u ^ 4 + 3 * (C * (1 + C)) * u ^ 4 + 2 * (C * (3 + 3 * C + C ^ 2)) * u ^ 4 := by
        gcongr
    _ = C * (1 + 3 * (1 + C) + 2 * (3 + 3 * C + C ^ 2)) * u ^ 4 := by ring

end Real

namespace MagneticSymbol.Jet3

/-- **The logarithm of the proper-time regulated symbol** at the scale `t`:
`λ ↦ log (λ + t w(λ/t))` and its first three derivatives (`hasDerivs_regLog`), `λ + t w(λ/t)`
the symbol of `H + W̄_t` at `H = λ` (`w = Real.expRegulator`). -/
noncomputable def regLog (t : ℝ) : Jet3 where
  f₀ x := Real.log (x + t * Real.expRegulator (x / t))
  f₁ x := Real.regulatorRatio₁ (x / t) / t
  f₂ x := (Real.regulatorRatio₂ (x / t) - Real.regulatorRatio₁ (x / t) ^ 2) / t ^ 2
  f₃ x := (Real.regulatorRatio₃ (x / t) -
    3 * Real.regulatorRatio₂ (x / t) * Real.regulatorRatio₁ (x / t) +
      2 * Real.regulatorRatio₁ (x / t) ^ 3) / t ^ 3

/-- `regLog t` carries the derivatives of `λ ↦ log (λ + t w(λ/t))`, for `t > 0`. -/
theorem hasDerivs_regLog {t : ℝ} (ht : 0 < t) : (regLog t).HasDerivs Set.univ := by
  have c₀ : ContDiff ℝ ∞ Real.expRegulator := Real.contDiff_expRegulator
  have c₁ : ContDiff ℝ ∞ (deriv Real.expRegulator) := (contDiff_infty_iff_deriv.1 c₀).2
  have c₂ : ContDiff ℝ ∞ (deriv (deriv Real.expRegulator)) := (contDiff_infty_iff_deriv.1 c₁).2
  have d₀ (x : ℝ) : HasDerivAt Real.expRegulator (deriv Real.expRegulator x) x :=
    (c₀.differentiable (by simp) x).hasDerivAt
  have d₁ (x : ℝ) : HasDerivAt (deriv Real.expRegulator) (deriv (deriv Real.expRegulator) x) x :=
    (c₁.differentiable (by simp) x).hasDerivAt
  have d₂ (x : ℝ) : HasDerivAt (deriv (deriv Real.expRegulator))
      (deriv (deriv (deriv Real.expRegulator)) x) x :=
    (c₂.differentiable (by simp) x).hasDerivAt
  have hg (x : ℝ) : x + Real.expRegulator x ≠ 0 := (Real.add_expRegulator_pos x).ne'
  have dg (x : ℝ) : HasDerivAt (fun x ↦ x + Real.expRegulator x)
      (1 + deriv Real.expRegulator x) x := (hasDerivAt_id' x).add (d₀ x)
  have dr₁ (x : ℝ) : HasDerivAt Real.regulatorRatio₁
      (Real.regulatorRatio₂ x - Real.regulatorRatio₁ x ^ 2) x := by
    have h := ((d₁ x).const_add 1).div (dg x) (hg x)
    refine h.congr_deriv ?_
    simp only [Real.regulatorRatio₁, Real.regulatorRatio₂]
    have := hg x
    field_simp
  have dr₂ (x : ℝ) : HasDerivAt Real.regulatorRatio₂
      (Real.regulatorRatio₃ x - Real.regulatorRatio₂ x * Real.regulatorRatio₁ x) x := by
    have h := (d₂ x).div (dg x) (hg x)
    refine h.congr_deriv ?_
    simp only [Real.regulatorRatio₁, Real.regulatorRatio₂, Real.regulatorRatio₃]
    have := hg x
    field_simp
  have dq (x : ℝ) : HasDerivAt (fun x : ℝ ↦ x / t) t⁻¹ x := by
    simpa using (hasDerivAt_id x).div_const t
  intro x _
  refine ⟨?_, ?_, ?_⟩
  · have e (y : ℝ) : y + t * Real.expRegulator (y / t) =
        t * (y / t + Real.expRegulator (y / t)) := by field_simp
    have hpos : 0 < x + t * Real.expRegulator (x / t) := by
      rw [e]
      exact mul_pos ht (Real.add_expRegulator_pos _)
    have hc := (d₀ (x / t)).comp x (dq x)
    have hf := (hasDerivAt_id' x).add (hc.const_mul t)
    refine (hf.log hpos.ne').congr_deriv ?_
    change _ = Real.regulatorRatio₁ (x / t) / t
    simp only [Real.regulatorRatio₁, Pi.add_apply, Function.comp_apply]
    rw [e]
    have := hg (x / t)
    field_simp
  · have h := ((dr₁ (x / t)).comp x (dq x)).div_const t
    refine h.congr_deriv ?_
    change _ = (Real.regulatorRatio₂ (x / t) - Real.regulatorRatio₁ (x / t) ^ 2) / t ^ 2
    field_simp
  · have hsq : HasDerivAt (fun y ↦ Real.regulatorRatio₁ y ^ 2)
        (2 * Real.regulatorRatio₁ (x / t) *
          (Real.regulatorRatio₂ (x / t) - Real.regulatorRatio₁ (x / t) ^ 2)) (x / t) := by
      have := (dr₁ (x / t)).pow 2
      refine this.congr_deriv ?_
      push_cast
      ring
    have h := (((dr₂ (x / t)).sub hsq).comp x (dq x)).div_const (t ^ 2)
    refine h.congr_deriv ?_
    change _ = (Real.regulatorRatio₃ (x / t) -
      3 * Real.regulatorRatio₂ (x / t) * Real.regulatorRatio₁ (x / t) +
        2 * Real.regulatorRatio₁ (x / t) ^ 3) / t ^ 3
    field_simp
    ring

/-- **The regulated logarithm against the massive one**: there is `C` with
`|∂^j log(λ + t w(λ/t)) - ∂^j log(λ + t)| ≤ C t/(λ + t)^{j+1}`, `j = 1, 2, 3`, for all `t > 0`
and `λ ≥ 0`: the difference is a function of `λ/t` decaying like `(1 + λ/t)^{-j-1}`. -/
theorem exists_abs_regLog_sub_log_le : ∃ C, 0 ≤ C ∧ ∀ t, 0 < t → ∀ x, 0 ≤ x →
    |(regLog t).f₁ x - (log t).f₁ x| ≤ C * (t / (x + t) ^ 2) ∧
      |(regLog t).f₂ x - (log t).f₂ x| ≤ C * (t / (x + t) ^ 3) ∧
      |(regLog t).f₃ x - (log t).f₃ x| ≤ C * (t / (x + t) ^ 4) := by
  obtain ⟨C, hC, hR⟩ := Real.exists_abs_regulatorRatio_le
  set C' := C * (1 + 3 * (1 + C) + 2 * (3 + 3 * C + C ^ 2)) + C * (3 + C) + C
  have hC₁ : C ≤ C' := by
    have : 0 ≤ C * (1 + 3 * (1 + C) + 2 * (3 + 3 * C + C ^ 2)) + C * (3 + C) := by positivity
    linarith
  have hC₂ : C * (3 + C) ≤ C' := by
    have : 0 ≤ C * (1 + 3 * (1 + C) + 2 * (3 + 3 * C + C ^ 2)) := by positivity
    linarith
  have hC₃ : C * (1 + 3 * (1 + C) + 2 * (3 + 3 * C + C ^ 2)) ≤ C' := by
    have : 0 ≤ C * (3 + C) := by positivity
    linarith
  refine ⟨C', by positivity, fun t ht x hx ↦ ?_⟩
  set y := x / t
  have hy : 0 ≤ y := div_nonneg hx ht.le
  obtain ⟨h₁, h₂, h₃⟩ := hR y hy
  set u := (1 + y)⁻¹
  have hu0 : 0 ≤ u := inv_nonneg.2 (by linarith)
  have hu1 : u ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  have hxt : 0 < x + t := by linarith
  have hu : u = t / (x + t) := by
    simp only [u, y]
    field_simp
    ring
  have hp (j : ℕ) : t / (x + t) ^ (j + 1) = u ^ (j + 1) / t ^ j := by
    rw [hu, div_pow]
    field_simp
    ring
  set a := Real.regulatorRatio₁ y
  set b := Real.regulatorRatio₂ y
  set c := Real.regulatorRatio₃ y
  have e₁ : (regLog t).f₁ x - (log t).f₁ x = (a - u) / t := by
    simp only [regLog, log, a, y]
    rw [hu]
    field_simp
  have e₂ : (regLog t).f₂ x - (log t).f₂ x = (b - a ^ 2 + u ^ 2) / t ^ 2 := by
    simp only [regLog, log, a, b, y]
    rw [hu]
    field_simp
    ring
  have e₃ : (regLog t).f₃ x - (log t).f₃ x = (c - 3 * b * a + 2 * a ^ 3 - 2 * u ^ 3) / t ^ 3 := by
    simp only [regLog, log, a, b, c, y]
    rw [hu]
    field_simp
  have ht2 : 0 < t ^ 2 := by positivity
  have ht3 : 0 < t ^ 3 := by positivity
  refine ⟨?_, ?_, ?_⟩
  · rw [e₁, abs_div, abs_of_pos ht, hp 1, pow_one]
    exact div_le_div_of_nonneg_right ((h₁.trans_eq (by rfl)).trans
      (mul_le_mul_of_nonneg_right hC₁ (by positivity))) ht.le |>.trans_eq (by ring)
  · rw [e₂, abs_div, abs_of_pos ht2, hp 2]
    have := Real.abs_sub_sq_add_sq_le hu0 hu1 hC h₁ h₂
    calc |b - a ^ 2 + u ^ 2| / t ^ 2 ≤ C * (3 + C) * u ^ 3 / t ^ 2 :=
          div_le_div_of_nonneg_right this ht2.le
      _ ≤ C' * u ^ 3 / t ^ 2 := by gcongr
      _ = C' * (u ^ (2 + 1) / t ^ 2) := by ring
  · rw [e₃, abs_div, abs_of_pos ht3, hp 3]
    have := Real.abs_cumulant_three_sub_le hu0 hu1 hC h₁ h₂ h₃
    calc |c - 3 * b * a + 2 * a ^ 3 - 2 * u ^ 3| / t ^ 3 ≤
          C * (1 + 3 * (1 + C) + 2 * (3 + 3 * C + C ^ 2)) * u ^ 4 / t ^ 3 :=
          div_le_div_of_nonneg_right this ht3.le
      _ ≤ C' * u ^ 4 / t ^ 3 := by gcongr
      _ = C' * (u ^ (3 + 1) / t ^ 3) := by ring

end MagneticSymbol.Jet3


namespace MagneticSymbol.Jet3

theorem continuous_regulatorRatio₁ : Continuous Real.regulatorRatio₁ := by
  have c₀ : ContDiff ℝ ∞ Real.expRegulator := Real.contDiff_expRegulator
  have c₁ : ContDiff ℝ ∞ (deriv Real.expRegulator) := (contDiff_infty_iff_deriv.1 c₀).2
  exact (continuous_const.add c₁.continuous).div (continuous_id.add c₀.continuous)
    fun x ↦ (Real.add_expRegulator_pos x).ne'

theorem continuous_regulatorRatio₂ : Continuous Real.regulatorRatio₂ := by
  have c₀ : ContDiff ℝ ∞ Real.expRegulator := Real.contDiff_expRegulator
  have c₁ : ContDiff ℝ ∞ (deriv Real.expRegulator) := (contDiff_infty_iff_deriv.1 c₀).2
  have c₂ : ContDiff ℝ ∞ (deriv (deriv Real.expRegulator)) := (contDiff_infty_iff_deriv.1 c₁).2
  exact c₂.continuous.div (continuous_id.add c₀.continuous)
    fun x ↦ (Real.add_expRegulator_pos x).ne'

theorem continuous_regulatorRatio₃ : Continuous Real.regulatorRatio₃ := by
  have c₀ : ContDiff ℝ ∞ Real.expRegulator := Real.contDiff_expRegulator
  have c₁ : ContDiff ℝ ∞ (deriv Real.expRegulator) := (contDiff_infty_iff_deriv.1 c₀).2
  have c₂ : ContDiff ℝ ∞ (deriv (deriv Real.expRegulator)) := (contDiff_infty_iff_deriv.1 c₁).2
  have c₃ : ContDiff ℝ ∞ (deriv (deriv (deriv Real.expRegulator))) :=
    (contDiff_infty_iff_deriv.1 c₂).2
  exact c₃.continuous.div (continuous_id.add c₀.continuous)
    fun x ↦ (Real.add_expRegulator_pos x).ne'

/-- The derivatives carried by `regLog t` are continuous. -/
theorem continuous_regLog (t : ℝ) : Continuous (regLog t).f₁ ∧ Continuous (regLog t).f₂ ∧
    Continuous (regLog t).f₃ := by
  have q : Continuous fun x : ℝ ↦ x / t := continuous_id.div_const t
  have r₁ := continuous_regulatorRatio₁.comp q
  have r₂ := continuous_regulatorRatio₂.comp q
  have r₃ := continuous_regulatorRatio₃.comp q
  refine ⟨r₁.div_const t, (r₂.sub (r₁.pow 2)).div_const _, ?_⟩
  exact ((r₃.sub ((continuous_const.mul r₂).mul r₁)).add
    (continuous_const.mul (r₁.pow 3))).div_const _

/-- The derivatives carried by `log t` are continuous on `[0, ∞)` for `t > 0`. -/
theorem continuousOn_log {t : ℝ} (ht : 0 < t) : ContinuousOn (log t).f₁ (Set.Ici 0) ∧
    ContinuousOn (log t).f₂ (Set.Ici 0) ∧ ContinuousOn (log t).f₃ (Set.Ici 0) := by
  have hne (k : ℕ) : ∀ x ∈ Set.Ici (0 : ℝ), (x + t) ^ k ≠ 0 := fun x hx ↦
    pow_ne_zero _ (by simp only [Set.mem_Ici] at hx; linarith)
  have c (k : ℕ) : ContinuousOn (fun x : ℝ ↦ ((x + t) ^ k)⁻¹) (Set.Ici 0) :=
    ((continuousOn_id.add continuousOn_const).pow k).inv₀ (hne k)
  refine ⟨?_, ?_, ?_⟩
  · simpa [log] using c 1
  · exact (c 2).neg
  · exact continuousOn_const.mul (c 3)

end MagneticSymbol.Jet3


namespace MagneticSymbol

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {n : Type*} [Fintype n] [DecidableEq n]

/-- **The coefficient of degree two of the trace per cell of `φ(H)`**, `H = ε + H₁ + H₂` with
`ε` the lattice Laplace symbol: `(2π)^{-d} ∫_{[-π,π]^ι} Re tr [φ(H)_⋆]₂ dκ`. For
`φ = log(· + m)` this is `logDetCoeff` (`logDetCoeff_eq_funCoeff`). -/
noncomputable def funCoeff (θ : ι → ι → ℝ) (H₁ H₂ : (ι → ℝ) → Matrix n n ℂ) (φ : Jet3) : ℝ :=
  ((2 * π) ^ Fintype.card ι)⁻¹ * ∫ κ in brillouinZone ι,
    (Matrix.trace ((funCalc θ latticeLaplaceSymbol H₁ H₂ φ).c₂ κ)).re

theorem logDetCoeff_eq_funCoeff (θ : ι → ι → ℝ) (H₁ H₂ : (ι → ℝ) → Matrix n n ℂ) (m : ℝ) :
    logDetCoeff θ H₁ H₂ m = funCoeff θ H₁ H₂ (Jet3.log m) :=
  rfl

/-- **The integrand of `funCoeff`**:
`Re tr [φ(H)_⋆]₂ = φ'(ε) Re tr H₂ + ½ φ''(ε) Re tr H₁² - n (⅙ φ'''(ε) S + ¼ φ''(ε) R)`. -/
theorem re_trace_funCalc_c₂ (θ : ι → ι → ℝ) (ε : (ι → ℝ) → ℝ)
    (H₁ H₂ : (ι → ℝ) → Matrix n n ℂ) (φ : Jet3) (κ : ι → ℝ) :
    (Matrix.trace ((funCalc θ ε H₁ H₂ φ).c₂ κ)).re =
      φ.f₁ (ε κ) * (Matrix.trace (H₂ κ)).re + φ.f₂ (ε κ) / 2 * (Matrix.trace (H₁ κ * H₁ κ)).re -
        Fintype.card n * (φ.f₃ (ε κ) / 6 * curvS θ ε κ + φ.f₂ (ε κ) / 4 * curvR θ ε κ) := by
  simp only [funCalc, curvatureTerm, Matrix.trace_sub, Matrix.trace_add, Matrix.trace_smul,
    Matrix.trace_one, Complex.sub_re, Complex.add_re, smul_eq_mul, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, Complex.natCast_re,
    Complex.natCast_im, mul_zero]
  ring

omit [DecidableEq ι] in
/-- `|sin κ_b sin κ_d| ≤ ε(κ)`. -/
theorem abs_sin_mul_sin_le_latticeLaplaceSymbol (κ : ι → ℝ) (b d : ι) :
    |Real.sin (κ b) * Real.sin (κ d)| ≤ latticeLaplaceSymbol κ := by
  have hs (a : ι) : Real.sin (κ a) ^ 2 ≤ latticeLaplaceSymbol κ := by
    have h := laplaceTerm_le_latticeLaplaceSymbol κ a
    have e : Real.sin (κ a) = 2 * Real.sin (κ a / 2) * Real.cos (κ a / 2) := by
      rw [← Real.sin_two_mul]
      ring_nf
    rw [e]
    nlinarith [Real.cos_sq_le_one (κ a / 2), sq_nonneg (Real.sin (κ a / 2))]
  rw [abs_mul]
  nlinarith [hs b, hs d, sq_abs (Real.sin (κ b)), sq_abs (Real.sin (κ d)),
    sq_nonneg (|Real.sin (κ b)| - |Real.sin (κ d)|)]

/-- `|S| ≤ 8 d³ F² ε` for the lattice Laplace symbol and `|θ_{ab}| ≤ F`. -/
theorem abs_curvS_latticeLaplaceSymbol_le {θ : ι → ι → ℝ} {F : ℝ} (hθ : ∀ a b, |θ a b| ≤ F)
    (κ : ι → ℝ) :
    |curvS θ latticeLaplaceSymbol κ| ≤
      8 * ((Fintype.card ι : ℝ) ^ 3 * (F ^ 2 * latticeLaplaceSymbol κ)) := by
  rw [curvS_latticeLaplaceSymbol, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8)]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  have h3 := abs_sum_le_card_mul fun a ↦ abs_sum_le_card_mul fun b ↦
    abs_sum_le_card_mul fun d ↦ (?_ : |θ a b * θ a d * (Real.cos (κ a) * Real.sin (κ b) *
      Real.sin (κ d))| ≤ F ^ 2 * latticeLaplaceSymbol κ)
  · exact h3.trans_eq (by ring)
  · have hF : 0 ≤ F := (abs_nonneg _).trans (hθ a b)
    rw [abs_mul, abs_mul, mul_assoc (Real.cos (κ a)), abs_mul]
    have hc := Real.abs_cos_le_one (κ a)
    have hsd := abs_sin_mul_sin_le_latticeLaplaceSymbol κ b d
    calc |θ a b| * |θ a d| * (|Real.cos (κ a)| * |Real.sin (κ b) * Real.sin (κ d)|)
        ≤ F * F * (1 * latticeLaplaceSymbol κ) := by
          gcongr
          · exact hθ a b
          · exact hθ a d
      _ = F ^ 2 * latticeLaplaceSymbol κ := by ring

/-- `|R| ≤ 4 d² F²` for the lattice Laplace symbol and `|θ_{ab}| ≤ F`. -/
theorem abs_curvR_latticeLaplaceSymbol_le {θ : ι → ι → ℝ} {F : ℝ} (hθ : ∀ a b, |θ a b| ≤ F)
    (κ : ι → ℝ) :
    |curvR θ latticeLaplaceSymbol κ| ≤ 4 * ((Fintype.card ι : ℝ) ^ 2 * F ^ 2) := by
  rw [curvR_latticeLaplaceSymbol, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  have h2 := abs_sum_le_card_mul fun a ↦ abs_sum_le_card_mul fun b ↦
    (?_ : |θ a b * θ a b * (Real.cos (κ a) * Real.cos (κ b))| ≤ F ^ 2)
  · exact h2.trans_eq (by ring)
  · have hF : 0 ≤ F := (abs_nonneg _).trans (hθ a b)
    rw [abs_mul, abs_mul, abs_mul]
    calc |θ a b| * |θ a b| * (|Real.cos (κ a)| * |Real.cos (κ b)|) ≤ F * F * (1 * 1) := by
          gcongr
          · exact hθ a b
          · exact hθ a b
          · exact Real.abs_cos_le_one _
          · exact Real.abs_cos_le_one _
      _ = F ^ 2 := by ring

end MagneticSymbol


namespace MagneticSymbol

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {n : Type*} [Fintype n] [DecidableEq n]

/-- The integrand of `funCoeff` is continuous for continuous `H₁`, `H₂` and `φ'`, `φ''`, `φ'''`
continuous on `[0, ∞)`. -/
theorem continuous_re_trace_funCalc_c₂ (θ : ι → ι → ℝ) {H₁ H₂ : (ι → ℝ) → Matrix n n ℂ}
    (hH₁ : Continuous H₁) (hH₂ : Continuous H₂) {φ : Jet3} (h₁ : ContinuousOn φ.f₁ (Ici 0))
    (h₂ : ContinuousOn φ.f₂ (Ici 0)) (h₃ : ContinuousOn φ.f₃ (Ici 0)) :
    Continuous fun κ ↦ (Matrix.trace ((funCalc θ latticeLaplaceSymbol H₁ H₂ φ).c₂ κ)).re := by
  have hε := contDiff_latticeLaplaceSymbol (ι := ι)
  have hpos (κ : ι → ℝ) : latticeLaplaceSymbol κ ∈ Ici (0 : ℝ) := latticeLaplaceSymbol_nonneg κ
  have c₁ : Continuous fun κ ↦ φ.f₁ (latticeLaplaceSymbol κ) :=
    h₁.comp_continuous hε.continuous hpos
  have c₂ : Continuous fun κ ↦ φ.f₂ (latticeLaplaceSymbol κ) :=
    h₂.comp_continuous hε.continuous hpos
  have c₃ : Continuous fun κ ↦ φ.f₃ (latticeLaplaceSymbol κ) :=
    h₃.comp_continuous hε.continuous hpos
  have cS : Continuous (curvS θ latticeLaplaceSymbol) := (contDiff_curvS hε).continuous
  have cR : Continuous (curvR θ latticeLaplaceSymbol) := (contDiff_curvR hε).continuous
  have t₂ : Continuous fun κ ↦ (Matrix.trace (H₂ κ)).re :=
    Complex.continuous_re.comp hH₂.matrix_trace
  have t₁ : Continuous fun κ ↦ (Matrix.trace (H₁ κ * H₁ κ)).re :=
    Complex.continuous_re.comp (hH₁.mul hH₁).matrix_trace
  simp_rw [re_trace_funCalc_c₂]
  fun_prop

/-- **Two functional calculi with nearby derivatives have nearby coefficients, uniformly at the
massless end.** In `d ≥ 4` dimensions there is `K`, depending only on `d`, such that for
`0 < t ≤ 1` and jets `φ`, `ψ` with `|φ^{(j)}(λ) - ψ^{(j)}(λ)| ≤ C₀ t/(λ + t)^{j+1}`
(`j = 1, 2, 3`, `λ ≥ 0`), and for `|Re tr H₂| ≤ A ε`, `|Re tr H₁²| ≤ B`, `|θ_{ab}| ≤ F`,
`|funCoeff θ H₁ H₂ φ - funCoeff θ H₁ H₂ ψ| ≤ K C₀ (A + B + n F²)`: the coefficients of
`t/(ε + t)³` integrate to `O(1)` over the Brillouin zone. -/
theorem exists_abs_funCoeff_sub_le (hd : 4 ≤ Fintype.card ι) : ∃ K, 0 ≤ K ∧
    ∀ (θ : ι → ι → ℝ) (H₁ H₂ : (ι → ℝ) → Matrix n n ℂ) (φ ψ : Jet3) {t C₀ A B F : ℝ},
      0 < t → t ≤ 1 → 0 ≤ C₀ → 0 ≤ A → 0 ≤ B → Continuous H₁ → Continuous H₂ →
      ContinuousOn φ.f₁ (Ici 0) → ContinuousOn φ.f₂ (Ici 0) → ContinuousOn φ.f₃ (Ici 0) →
      ContinuousOn ψ.f₁ (Ici 0) → ContinuousOn ψ.f₂ (Ici 0) → ContinuousOn ψ.f₃ (Ici 0) →
      (∀ a b, |θ a b| ≤ F) → (∀ κ, |(Matrix.trace (H₂ κ)).re| ≤ A * latticeLaplaceSymbol κ) →
      (∀ κ, |(Matrix.trace (H₁ κ * H₁ κ)).re| ≤ B) →
      (∀ x, 0 ≤ x → |φ.f₁ x - ψ.f₁ x| ≤ C₀ * (t / (x + t) ^ 2) ∧
        |φ.f₂ x - ψ.f₂ x| ≤ C₀ * (t / (x + t) ^ 3) ∧
        |φ.f₃ x - ψ.f₃ x| ≤ C₀ * (t / (x + t) ^ 4)) →
      |funCoeff θ H₁ H₂ φ - funCoeff θ H₁ H₂ ψ| ≤
        K * C₀ * (A + B + Fintype.card n * F ^ 2) := by
  obtain ⟨Kl, hKl⟩ := exists_integral_brillouinZone_inv_pow_le (ι := ι) (j := 3) (by norm_num)
    (by omega)
  set d : ℝ := (Fintype.card ι : ℝ)
  set V := (volume (brillouinZone ι)).toReal
  have hV : 0 ≤ V := ENNReal.toReal_nonneg
  have hd1 : (1 : ℝ) ≤ d := by
    have : (4 : ℝ) ≤ d := by simp only [d]; exact_mod_cast hd
    linarith
  have : Nonempty ι := Fintype.card_pos_iff.1 (by omega)
  have hKl0 : 0 ≤ Kl := by
    have h := hKl 1 one_pos le_rfl
    have h0 : 0 ≤ ∫ κ in brillouinZone ι, ((latticeLaplaceSymbol κ + 1) ^ 3)⁻¹ :=
      setIntegral_nonneg isClosed_brillouinZone.measurableSet fun κ _ ↦ by
        have := latticeLaplaceSymbol_nonneg κ
        positivity
    rw [div_one] at h
    linarith
  refine ⟨((2 * π) ^ Fintype.card ι)⁻¹ * (V + Kl * (1 + 4 * d ^ 3)), by positivity, ?_⟩
  intro θ H₁ H₂ φ ψ t C₀ A B F ht ht1 hC₀ hA hB hH₁ hH₂ hφ₁ hφ₂ hφ₃ hψ₁ hψ₂ hψ₃ hθ hH₂b hH₁b hΔ
  have hF : 0 ≤ F := (abs_nonneg _).trans (hθ (Classical.arbitrary ι) (Classical.arbitrary ι))
  set N : ℝ := (Fintype.card n : ℝ)
  have hN : 0 ≤ N := Nat.cast_nonneg _
  set I : Jet3 → (ι → ℝ) → ℝ := fun χ κ ↦
    (Matrix.trace ((funCalc θ latticeLaplaceSymbol H₁ H₂ χ).c₂ κ)).re
  have hIφ : Continuous (I φ) := continuous_re_trace_funCalc_c₂ θ hH₁ hH₂ hφ₁ hφ₂ hφ₃
  have hIψ : Continuous (I ψ) := continuous_re_trace_funCalc_c₂ θ hH₁ hH₂ hψ₁ hψ₂ hψ₃
  set Q : (ι → ℝ) → ℝ := fun κ ↦ t * ((latticeLaplaceSymbol κ + t) ^ 3)⁻¹
  have hQc : Continuous Q := by
    have := continuous_latticeLaplaceSymbol (ι := ι)
    refine continuous_const.mul (Continuous.inv₀ (by fun_prop) fun κ ↦ ?_)
    have := latticeLaplaceSymbol_nonneg κ
    positivity
  set c : ℝ := C₀ * (B + N * F ^ 2 * (4 * d ^ 3))
  have hc : 0 ≤ c := by positivity
  -- the pointwise bound
  have hpt (κ : ι → ℝ) : |I φ κ - I ψ κ| ≤ C₀ * A + c * Q κ := by
    simp only [I, re_trace_funCalc_c₂]
    set x := latticeLaplaceSymbol κ
    have hx : 0 ≤ x := latticeLaplaceSymbol_nonneg κ
    have hxt : 0 < x + t := by linarith
    obtain ⟨d₁, d₂, d₃⟩ := hΔ x hx
    have hS := abs_curvS_latticeLaplaceSymbol_le hθ κ
    have hR := abs_curvR_latticeLaplaceSymbol_le hθ κ
    have hT₂ := hH₂b κ
    have hT₁ := hH₁b κ
    set S := curvS θ latticeLaplaceSymbol κ
    set R := curvR θ latticeLaplaceSymbol κ
    set T₂ := (Matrix.trace (H₂ κ)).re
    set T₁ := (Matrix.trace (H₁ κ * H₁ κ)).re
    have e : φ.f₁ x * T₂ + φ.f₂ x / 2 * T₁ - N * (φ.f₃ x / 6 * S + φ.f₂ x / 4 * R) -
        (ψ.f₁ x * T₂ + ψ.f₂ x / 2 * T₁ - N * (ψ.f₃ x / 6 * S + ψ.f₂ x / 4 * R)) =
        (φ.f₁ x - ψ.f₁ x) * T₂ + (φ.f₂ x - ψ.f₂ x) / 2 * T₁ -
          N * ((φ.f₃ x - ψ.f₃ x) / 6 * S + (φ.f₂ x - ψ.f₂ x) / 4 * R) := by ring
    rw [e]
    have hQx : Q κ = t / (x + t) ^ 3 := by simp only [Q, x]; rw [div_eq_mul_inv]
    have k₁ : |(φ.f₁ x - ψ.f₁ x) * T₂| ≤ C₀ * A := by
      rw [abs_mul]
      calc |φ.f₁ x - ψ.f₁ x| * |T₂| ≤ C₀ * (t / (x + t) ^ 2) * (A * x) := by gcongr
        _ = C₀ * A * (t * x / (x + t) ^ 2) := by ring
        _ ≤ C₀ * A * 1 := by
            gcongr
            rw [div_le_one (by positivity)]
            nlinarith
        _ = C₀ * A := mul_one _
    have k₂ : |(φ.f₂ x - ψ.f₂ x) / 2 * T₁| ≤ C₀ * B * Q κ := by
      rw [abs_mul, abs_div, abs_two, hQx]
      calc |φ.f₂ x - ψ.f₂ x| / 2 * |T₁| ≤ C₀ * (t / (x + t) ^ 3) / 2 * B := by gcongr
        _ ≤ C₀ * (t / (x + t) ^ 3) * B := by
            have : 0 ≤ C₀ * (t / (x + t) ^ 3) * B := by positivity
            linarith
        _ = C₀ * B * (t / (x + t) ^ 3) := by ring
    have k₃ : |(φ.f₃ x - ψ.f₃ x) / 6 * S| ≤ C₀ * F ^ 2 * (2 * d ^ 3) * Q κ := by
      rw [abs_mul, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 6), hQx]
      calc |φ.f₃ x - ψ.f₃ x| / 6 * |S| ≤
            C₀ * (t / (x + t) ^ 4) / 6 * (8 * (d ^ 3 * (F ^ 2 * x))) := by gcongr
        _ = C₀ * F ^ 2 * (4 / 3 * d ^ 3) * (t / (x + t) ^ 3) * (x / (x + t)) := by
            field_simp
            ring
        _ ≤ C₀ * F ^ 2 * (4 / 3 * d ^ 3) * (t / (x + t) ^ 3) * 1 := by
            gcongr
            rw [div_le_one hxt]
            linarith
        _ ≤ C₀ * F ^ 2 * (2 * d ^ 3) * (t / (x + t) ^ 3) := by
            rw [mul_one]
            gcongr
            linarith
    have k₄ : |(φ.f₂ x - ψ.f₂ x) / 4 * R| ≤ C₀ * F ^ 2 * (2 * d ^ 3) * Q κ := by
      rw [abs_mul, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4), hQx]
      calc |φ.f₂ x - ψ.f₂ x| / 4 * |R| ≤ C₀ * (t / (x + t) ^ 3) / 4 * (4 * (d ^ 2 * F ^ 2)) := by
            gcongr
        _ = C₀ * F ^ 2 * d ^ 2 * (t / (x + t) ^ 3) := by ring
        _ ≤ C₀ * F ^ 2 * (2 * d ^ 3) * (t / (x + t) ^ 3) := by
            gcongr
            nlinarith
    have hQ0 : 0 ≤ Q κ := by simp only [Q]; positivity
    calc |(φ.f₁ x - ψ.f₁ x) * T₂ + (φ.f₂ x - ψ.f₂ x) / 2 * T₁ -
          N * ((φ.f₃ x - ψ.f₃ x) / 6 * S + (φ.f₂ x - ψ.f₂ x) / 4 * R)|
        ≤ |(φ.f₁ x - ψ.f₁ x) * T₂| + |(φ.f₂ x - ψ.f₂ x) / 2 * T₁| +
            N * (|(φ.f₃ x - ψ.f₃ x) / 6 * S| + |(φ.f₂ x - ψ.f₂ x) / 4 * R|) := by
          refine (abs_sub _ _).trans (add_le_add (abs_add_le _ _) ?_)
          rw [abs_mul, abs_of_nonneg hN]
          exact mul_le_mul_of_nonneg_left (abs_add_le _ _) hN
      _ ≤ C₀ * A + C₀ * B * Q κ + N * (C₀ * F ^ 2 * (2 * d ^ 3) * Q κ +
            C₀ * F ^ 2 * (2 * d ^ 3) * Q κ) := by gcongr
      _ = C₀ * A + c * Q κ := by simp only [c]; ring
  -- integrate
  have hint : IntegrableOn (fun κ ↦ C₀ * A + c * Q κ) (brillouinZone ι) :=
    integrableOn_brillouinZone (continuous_const.add (continuous_const.mul hQc))
  have hQi : ∫ κ in brillouinZone ι, Q κ ≤ Kl := by
    simp only [Q]
    rw [integral_const_mul]
    have h := hKl t ht ht1
    calc t * ∫ κ in brillouinZone ι, ((latticeLaplaceSymbol κ + t) ^ 3)⁻¹ ≤ t * (Kl / t) :=
          mul_le_mul_of_nonneg_left h ht.le
      _ = Kl := by field_simp
  have hdiff : funCoeff θ H₁ H₂ φ - funCoeff θ H₁ H₂ ψ =
      ((2 * π) ^ Fintype.card ι)⁻¹ * ∫ κ in brillouinZone ι, (I φ κ - I ψ κ) := by
    rw [integral_sub (integrableOn_brillouinZone hIφ) (integrableOn_brillouinZone hIψ),
      mul_sub]
    rfl
  have hb : ‖∫ κ in brillouinZone ι, (I φ κ - I ψ κ)‖ ≤
      ∫ κ in brillouinZone ι, (C₀ * A + c * Q κ) :=
    norm_integral_le_of_norm_le hint
      (Eventually.of_forall fun κ ↦ by rw [Real.norm_eq_abs]; exact hpt κ)
  have hgI : ∫ κ in brillouinZone ι, (C₀ * A + c * Q κ) ≤ C₀ * A * V + c * Kl := by
    rw [integral_add (f := fun _ ↦ C₀ * A) (g := fun κ ↦ c * Q κ)
      (integrableOn_brillouinZone continuous_const)
      (integrableOn_brillouinZone (continuous_const.mul hQc)), setIntegral_const,
      integral_const_mul, smul_eq_mul, measureReal_def]
    rw [mul_comm V]
    gcongr
  have hP : (0 : ℝ) < ((2 * π) ^ Fintype.card ι)⁻¹ := by positivity
  rw [hdiff, abs_mul, abs_of_pos hP]
  rw [Real.norm_eq_abs] at hb
  calc ((2 * π) ^ Fintype.card ι)⁻¹ * |∫ κ in brillouinZone ι, (I φ κ - I ψ κ)|
      ≤ ((2 * π) ^ Fintype.card ι)⁻¹ * (C₀ * A * V + c * Kl) := by
        gcongr
        exact hb.trans hgI
    _ ≤ ((2 * π) ^ Fintype.card ι)⁻¹ * ((V + Kl * (1 + 4 * d ^ 3)) * C₀ *
          (A + B + N * F ^ 2)) := by
        refine mul_le_mul_of_nonneg_left ?_ hP.le
        have e : (V + Kl * (1 + 4 * d ^ 3)) * C₀ * (A + B + N * F ^ 2) - (C₀ * A * V + c * Kl) =
            C₀ * (V * B + V * N * F ^ 2 + Kl * A + Kl * N * F ^ 2 + 4 * Kl * d ^ 3 * A +
              4 * Kl * d ^ 3 * B) := by
          simp only [c]
          ring
        have : 0 ≤ C₀ * (V * B + V * N * F ^ 2 + Kl * A + Kl * N * F ^ 2 + 4 * Kl * d ^ 3 * A +
            4 * Kl * d ^ 3 * B) := by positivity
        linarith
    _ = ((2 * π) ^ Fintype.card ι)⁻¹ * (V + Kl * (1 + 4 * d ^ 3)) * C₀ *
          (A + B + N * F ^ 2) := by ring

end MagneticSymbol
