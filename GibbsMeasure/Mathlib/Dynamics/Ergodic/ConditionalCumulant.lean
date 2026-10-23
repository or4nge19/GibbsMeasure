/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Dynamics.Ergodic.DistinctProducts

/-!
# The conditional fourth cumulant from Wick-subtracted conditional means

Let `X ∈ L⁴` be a real function on a finite measure space `(Ω, μ)` and `m` a sub-σ-algebra. For
`v g c₂ c₄ : ℝ`, the Hermite polynomials of variance `v`, `H₂(x) = x² - v` and
`H₄(x) = x⁴ - 6 v x² + 3 v²`, give the Wick variables

`G₂ = (X ^ 2 - v) / g ^ 2 - c₂`,  `G₄ = (X ^ 4 - 6 v X ^ 2 + 3 v ^ 2) / g ^ 4 - c₄`.

The variance cancels from `μ[H₄(X) | m] - 3 μ[H₂(X) | m] ^ 2`, so with `d_k = μ[G_k | m]`

`(μ[X ^ 4 | m] - 3 μ[X ^ 2 | m] ^ 2) / g ^ 4 = (c₄ + d₄) - 3 (c₂ + d₂) ^ 2` almost everywhere,

and bounds `|d_k| ≤ u_k` give, almost everywhere,

`|(μ[X ^ 4 | m] - 3 μ[X ^ 2 | m] ^ 2) / g ^ 4 - (c₄ - 3 c₂ ^ 2)| ≤ u₄ + 6 |c₂| u₂ + 3 u₂ ^ 2`.

If `μ[X | m] = 0`, the numerator `μ[X ^ 4 | m] - 3 μ[X ^ 2 | m] ^ 2` is the conditional fourth
cumulant `μ[X⁴|m] - 4 μ[X³|m] μ[X|m] - 3 μ[X²|m]² + 12 μ[X²|m] μ[X|m]² - 6 μ[X|m]⁴`. For the
invariant σ-algebra of a measure-preserving action, the bounds `|d_k| ≤ u_k` follow from
correlation bounds on `G_k` at distinct points
(`MeasureTheory.ae_abs_condExp_smulInvariants_le_of_integral_prod_le`).

## Main statements

All declarations are in the namespace `MeasureTheory`.

* `MemLp.pow`: if `f ∈ L^(k p)` and `k ≠ 0`, then `f ^ k ∈ L^p`;
* `memLp_polynomial_eval_of_forall`: on a finite measure space, the functions lying in every
  `L^n`, `n : ℕ`, are closed under polynomials;
* `condExp_pow_four_sub_three_mul_sq_div_ae_eq`: the identity above;
* `condExp_pow_four_sub_three_mul_sq_ae_eq_of_condExp_ae_eq_zero`: the identification with the
  conditional fourth cumulant when `μ[X | m] = 0`;
* `ae_abs_condExp_pow_four_sub_three_mul_sq_div_sub_le`: the bound above;
* `ae_abs_condExp_pow_four_sub_three_mul_sq_div_sub_le_mul`: the small-coupling form
  `|(μ[X ^ 4 | m] - 3 μ[X ^ 2 | m] ^ 2) / g ^ 4 - b| ≤ (8 C + 3 C ^ 2) ε` when `u₄`,
  `(1 + |c₂|) u₂` and `|c₄ - 3 c₂ ^ 2 - b|` are at most `C ε` and `0 ≤ ε ≤ 1`;
* `ae_abs_condExp_pow_four_sub_three_mul_sq_div_sub_le_of_integral_prod_le`: the bound for the
  invariant σ-algebra of a group action, along a Følner sequence, from correlations of `G₂` and
  `G₄` at distinct points;
* `ae_abs_condExp_pow_four_sub_three_mul_sq_div_sub_le_of_integral_prod_vadd_le_pi_int` and
  `ae_abs_condExp_pow_four_sub_three_mul_sq_div_sub_le_mul_of_integral_prod_vadd_le_pi_int`:
  the bound and its small-coupling form for translations by `ℤ^d = ι → ℤ`, `d ≥ 1`.

## Hypotheses actually used

* Neither `μ[X | m] = 0` nor `g ≠ 0` enters the identity or the bounds: centring only identifies
  the numerator with the cumulant, and for `g = 0` both sides of the identity vanish.
* `MemLp X 4 μ`, `IsFiniteMeasure μ` and `m ≤ m₀`: the conditional expectation is linear on
  `X ^ 4`, `X ^ 2` and the constants, and fixes the constants.
* `0 ≤ u₂` is not assumed: it is read off from `|d₂| ≤ u₂`. The small-coupling form uses
  `0 ≤ ε ≤ 1` through `ε ^ 2 ≤ ε`, and no sign of `C`.
* The ergodic forms need `X` in every `L^n` and `0 ≤ u_k`, as
  `MeasureTheory.ae_abs_condExp_smulInvariants_le_of_integral_prod_le` does.
-/

@[expose] public section

open Filter
open scoped Topology Pointwise symmDiff ENNReal

namespace MeasureTheory

section Pow

variable {α 𝕜 : Type*} {m : MeasurableSpace α} {μ : Measure α} [NormedCommRing 𝕜] {f : α → 𝕜}

/-- **Powers in `L^p`.** If `f ∈ L^(k p)` with `k ≠ 0`, then `f ^ k ∈ L^p`: Hölder's inequality
`MeasureTheory.MemLp.prod` for `k` copies of `f`. -/
theorem MemLp.pow {p : ℝ≥0∞} {k : ℕ} (hk : k ≠ 0) (hf : MemLp f (k * p) μ) :
    MemLp (f ^ k) p μ := by
  have h := MemLp.prod (s := Finset.range k) (f := fun _ ↦ f) (p := fun _ ↦ (k : ℝ≥0∞) * p)
    fun _ _ ↦ hf
  have hk0 : (k : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.2 hk
  simp only [Finset.prod_const, Finset.card_range, Finset.sum_const, nsmul_eq_mul] at h
  rwa [ENNReal.mul_inv (.inl hk0) (.inl (ENNReal.natCast_ne_top k)), inv_inv, ← mul_assoc,
    ENNReal.inv_mul_cancel hk0 (ENNReal.natCast_ne_top k), one_mul] at h

/-- **Polynomials of a function with all moments.** On a finite measure space, if `f` lies in
`L^n` for every `n : ℕ`, then so does `x ↦ P (f x)` for every polynomial `P`. -/
theorem memLp_polynomial_eval_of_forall [IsFiniteMeasure μ] (hf : ∀ n : ℕ, MemLp f n μ)
    (P : Polynomial 𝕜) (n : ℕ) : MemLp (fun x ↦ P.eval (f x)) n μ := by
  simp_rw [Polynomial.eval_eq_sum_range]
  refine memLp_finsetSum _ fun i _ ↦ ?_
  rcases eq_or_ne i 0 with rfl | hi
  · simpa using memLp_const (P.coeff 0)
  · exact (MemLp.pow hi (by exact_mod_cast hf (i * n))).const_mul (P.coeff i)

end Pow

section Cumulant

variable {Ω : Type*} {m m₀ : MeasurableSpace Ω} {μ : Measure[m₀] Ω} {X : Ω → ℝ}
  {v g c₂ c₄ u₂ u₄ : ℝ}

/-- An error at most half of a positive coefficient gives the sharp positive lower bound for a
fourth-order quantity. This is the final algebraic step in the component cumulant argument. -/
theorem fourthCumulant_ge_half_of_abs_div_sub_le {κ g b E : ℝ} (hg : 0 < g) (hb : 0 < b)
    (hE : E ≤ b / 2) (hκ : |κ / g ^ 4 - b| ≤ E) :
    g ^ 4 * b / 2 ≤ κ ∧ 0 < κ := by
  have hg4 : 0 < g ^ 4 := pow_pos hg _
  have hdiv : b / 2 ≤ κ / g ^ 4 := by
    have := (abs_le.1 hκ).1
    linarith
  have hmul := (le_div_iff₀ hg4).1 hdiv
  have hhalf : g ^ 4 * b / 2 ≤ κ := by
    convert hmul using 1
    all_goals ring
  exact ⟨hhalf, lt_of_lt_of_le (by positivity) hhalf⟩

/-- **Wick-subtracted conditional means determine `μ[X ^ 4 | m] - 3 μ[X ^ 2 | m] ^ 2`.** For
`X ∈ L⁴` on a finite measure space, `d₂ = μ[(X ^ 2 - v) / g ^ 2 - c₂ | m]` and
`d₄ = μ[(X ^ 4 - 6 v X ^ 2 + 3 v ^ 2) / g ^ 4 - c₄ | m]`, almost everywhere
`(μ[X ^ 4 | m] - 3 μ[X ^ 2 | m] ^ 2) / g ^ 4 = (c₄ + d₄) - 3 (c₂ + d₂) ^ 2`. The variance `v`
cancels, and no condition on `g` is needed. -/
theorem condExp_pow_four_sub_three_mul_sq_div_ae_eq [IsFiniteMeasure μ] (hm : m ≤ m₀)
    (hX : MemLp X 4 μ) (v g c₂ c₄ : ℝ) :
    (fun ω ↦ (μ[X ^ 4 | m] ω - 3 * μ[X ^ 2 | m] ω ^ 2) / g ^ 4) =ᵐ[μ]
      fun ω ↦ (c₄ + μ[fun ω ↦ (X ω ^ 4 - 6 * v * X ω ^ 2 + 3 * v ^ 2) / g ^ 4 - c₄ | m] ω) -
        3 * (c₂ + μ[fun ω ↦ (X ω ^ 2 - v) / g ^ 2 - c₂ | m] ω) ^ 2 := by
  have h4 : Integrable (X ^ 4) μ :=
    memLp_one_iff_integrable.1 (MemLp.pow four_ne_zero (by simpa using hX))
  have hX2 : MemLp X 2 μ := hX.mono_exponent (by norm_num)
  have h2 : Integrable (X ^ 2) μ :=
    memLp_one_iff_integrable.1 (MemLp.pow two_ne_zero (by simpa using hX2))
  have key : ∀ a b c : ℝ, μ[a • X ^ 4 + b • X ^ 2 + fun _ ↦ c | m] =ᵐ[μ]
      a • μ[X ^ 4 | m] + b • μ[X ^ 2 | m] + fun _ ↦ c := fun a b c ↦ by
    refine (condExp_add ((h4.smul a).add (h2.smul b)) (integrable_const c) m).trans ?_
    rw [condExp_const hm]
    exact ((condExp_add (h4.smul a) (h2.smul b) m).trans
      ((condExp_smul a _ m).add (condExp_smul b _ m))).add EventuallyEq.rfl
  have hG₄ : (fun ω ↦ (X ω ^ 4 - 6 * v * X ω ^ 2 + 3 * v ^ 2) / g ^ 4 - c₄) =
      (g ^ 4)⁻¹ • X ^ 4 + (-(6 * v) / g ^ 4) • X ^ 2 + fun _ ↦ 3 * v ^ 2 / g ^ 4 - c₄ := by
    funext ω
    simp only [Pi.add_apply, Pi.smul_apply, Pi.pow_apply, smul_eq_mul]
    ring
  have hG₂ : (fun ω ↦ (X ω ^ 2 - v) / g ^ 2 - c₂) =
      (0 : ℝ) • X ^ 4 + (g ^ 2)⁻¹ • X ^ 2 + fun _ ↦ -v / g ^ 2 - c₂ := by
    funext ω
    simp only [Pi.add_apply, Pi.smul_apply, Pi.pow_apply, smul_eq_mul]
    ring
  rw [hG₄, hG₂]
  filter_upwards [key (g ^ 4)⁻¹ (-(6 * v) / g ^ 4) (3 * v ^ 2 / g ^ 4 - c₄),
    key 0 (g ^ 2)⁻¹ (-v / g ^ 2 - c₂)] with ω h₄ h₂
  rw [h₄, h₂]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- **The fourth cumulant of a conditionally centred variable.** If `μ[X | m] = 0` almost
everywhere, then `μ[X ^ 4 | m] - 3 μ[X ^ 2 | m] ^ 2` agrees almost everywhere with the conditional
fourth cumulant
`μ[X⁴|m] - 4 μ[X³|m] μ[X|m] - 3 μ[X²|m]² + 12 μ[X²|m] μ[X|m]² - 6 μ[X|m]⁴`. -/
theorem condExp_pow_four_sub_three_mul_sq_ae_eq_of_condExp_ae_eq_zero
    (h : μ[X | m] =ᵐ[μ] 0) :
    (fun ω ↦ μ[X ^ 4 | m] ω - 3 * μ[X ^ 2 | m] ω ^ 2) =ᵐ[μ]
      fun ω ↦ μ[X ^ 4 | m] ω - 4 * μ[X ^ 3 | m] ω * μ[X | m] ω - 3 * μ[X ^ 2 | m] ω ^ 2 +
        12 * μ[X ^ 2 | m] ω * μ[X | m] ω ^ 2 - 6 * μ[X | m] ω ^ 4 := by
  filter_upwards [h] with ω hω
  simp [hω]

/-- **Wick-subtracted conditional means bound `μ[X ^ 4 | m] - 3 μ[X ^ 2 | m] ^ 2`.** Let `X ∈ L⁴`
on a finite measure space. If `|μ[(X ^ 2 - v) / g ^ 2 - c₂ | m]| ≤ u₂` and
`|μ[(X ^ 4 - 6 v X ^ 2 + 3 v ^ 2) / g ^ 4 - c₄ | m]| ≤ u₄` almost everywhere, then almost everywhere
`|(μ[X ^ 4 | m] - 3 μ[X ^ 2 | m] ^ 2) / g ^ 4 - (c₄ - 3 c₂ ^ 2)| ≤ u₄ + 6 |c₂| u₂ + 3 u₂ ^ 2`.
For `μ[X | m] = 0` the numerator is the conditional fourth cumulant
(`condExp_pow_four_sub_three_mul_sq_ae_eq_of_condExp_ae_eq_zero`). -/
theorem ae_abs_condExp_pow_four_sub_three_mul_sq_div_sub_le [IsFiniteMeasure μ] (hm : m ≤ m₀)
    (hX : MemLp X 4 μ) (hd₂ : ∀ᵐ ω ∂μ, |μ[fun ω ↦ (X ω ^ 2 - v) / g ^ 2 - c₂ | m] ω| ≤ u₂)
    (hd₄ : ∀ᵐ ω ∂μ,
      |μ[fun ω ↦ (X ω ^ 4 - 6 * v * X ω ^ 2 + 3 * v ^ 2) / g ^ 4 - c₄ | m] ω| ≤ u₄) :
    ∀ᵐ ω ∂μ, |(μ[X ^ 4 | m] ω - 3 * μ[X ^ 2 | m] ω ^ 2) / g ^ 4 - (c₄ - 3 * c₂ ^ 2)| ≤
      u₄ + 6 * |c₂| * u₂ + 3 * u₂ ^ 2 := by
  filter_upwards [condExp_pow_four_sub_three_mul_sq_div_ae_eq hm hX v g c₂ c₄, hd₂, hd₄]
    with ω h h₂ h₄
  rw [h]
  set d₂ := μ[fun ω ↦ (X ω ^ 2 - v) / g ^ 2 - c₂ | m] ω
  set d₄ := μ[fun ω ↦ (X ω ^ 4 - 6 * v * X ω ^ 2 + 3 * v ^ 2) / g ^ 4 - c₄ | m] ω
  have hcd : |c₂ * d₂| ≤ |c₂| * u₂ := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left h₂ (abs_nonneg _)
  have hdd : d₂ ^ 2 ≤ u₂ ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) h₂ 2
  rw [show c₄ + d₄ - 3 * (c₂ + d₂) ^ 2 - (c₄ - 3 * c₂ ^ 2) = d₄ - 6 * (c₂ * d₂) - 3 * d₂ ^ 2 by
    ring]
  obtain ⟨h₄l, h₄u⟩ := abs_le.1 h₄
  obtain ⟨hcdl, hcdu⟩ := abs_le.1 hcd
  rw [abs_le]
  constructor <;> linarith [sq_nonneg d₂]

/-- **Wick-subtracted conditional means bound `μ[X ^ 4 | m] - 3 μ[X ^ 2 | m] ^ 2`,
small-coupling form.** Under the hypotheses of
`ae_abs_condExp_pow_four_sub_three_mul_sq_div_sub_le`, if `u₄ ≤ C ε`, `(1 + |c₂|) u₂ ≤ C ε`,
`|c₄ - 3 c₂ ^ 2 - b| ≤ C ε` and `0 ≤ ε ≤ 1`, then almost everywhere
`|(μ[X ^ 4 | m] - 3 μ[X ^ 2 | m] ^ 2) / g ^ 4 - b| ≤ (8 C + 3 C ^ 2) ε`. -/
theorem ae_abs_condExp_pow_four_sub_three_mul_sq_div_sub_le_mul [IsFiniteMeasure μ]
    (hm : m ≤ m₀) (hX : MemLp X 4 μ)
    (hd₂ : ∀ᵐ ω ∂μ, |μ[fun ω ↦ (X ω ^ 2 - v) / g ^ 2 - c₂ | m] ω| ≤ u₂)
    (hd₄ : ∀ᵐ ω ∂μ,
      |μ[fun ω ↦ (X ω ^ 4 - 6 * v * X ω ^ 2 + 3 * v ^ 2) / g ^ 4 - c₄ | m] ω| ≤ u₄)
    {b C ε : ℝ} (hu₂C : (1 + |c₂|) * u₂ ≤ C * ε) (hu₄C : u₄ ≤ C * ε)
    (hb : |c₄ - 3 * c₂ ^ 2 - b| ≤ C * ε) (hε₀ : 0 ≤ ε) (hε₁ : ε ≤ 1) :
    ∀ᵐ ω ∂μ, |(μ[X ^ 4 | m] ω - 3 * μ[X ^ 2 | m] ω ^ 2) / g ^ 4 - b| ≤
      (8 * C + 3 * C ^ 2) * ε := by
  filter_upwards [ae_abs_condExp_pow_four_sub_three_mul_sq_div_sub_le hm hX hd₂ hd₄, hd₂]
    with ω h h₂
  have hu₂0 : 0 ≤ u₂ := (abs_nonneg _).trans h₂
  have hu₂ε : u₂ ≤ C * ε := by nlinarith [abs_nonneg c₂]
  have hsq : u₂ ^ 2 ≤ C ^ 2 * ε :=
    calc u₂ ^ 2 ≤ (C * ε) ^ 2 := pow_le_pow_left₀ hu₂0 hu₂ε 2
      _ = C ^ 2 * ε ^ 2 := by ring
      _ ≤ C ^ 2 * ε :=
          mul_le_mul_of_nonneg_left (pow_le_of_le_one hε₀ hε₁ two_ne_zero) (sq_nonneg C)
  calc _ ≤ _ := abs_sub_le _ (c₄ - 3 * c₂ ^ 2) b
    _ ≤ u₄ + 6 * |c₂| * u₂ + 3 * u₂ ^ 2 + C * ε := add_le_add h hb
    _ ≤ (8 * C + 3 * C ^ 2) * ε := by linarith

end Cumulant

section Ergodic

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ] {X : Ω → ℝ}
  {v g c₂ c₄ u₂ u₄ : ℝ}

/-- **Correlations at distinct points bound `μ[X ^ 4 | 𝓘] - 3 μ[X ^ 2 | 𝓘] ^ 2`.** Let a group `G`
act on a finite measure space `(Ω, μ)` by measure-preserving maps, let `F` be a Følner sequence
with `|F n| → ∞`, and let `X` lie in every `L^n`. If the Wick variables
`G₂ = (X ^ 2 - v) / g ^ 2 - c₂` and `G₄ = (X ^ 4 - 6 v X ^ 2 + 3 v ^ 2) / g ^ 4 - c₄` satisfy
`∫ ∏_a G_k (y a • ω) dμ ≤ u_k ^ J` for every even `J ≥ 2` and every injective `y : Fin J → G`,
with `0 ≤ u_k`, then almost everywhere
`|(μ[X ^ 4 | 𝓘] - 3 μ[X ^ 2 | 𝓘] ^ 2) / g ^ 4 - (c₄ - 3 c₂ ^ 2)| ≤ u₄ + 6 |c₂| u₂ + 3 u₂ ^ 2`,
where `𝓘 = MeasurableSpace.smulInvariants G Ω`. -/
theorem ae_abs_condExp_pow_four_sub_three_mul_sq_div_sub_le_of_integral_prod_le {G : Type*}
    [Group G] [MulAction G Ω] [MeasurableConstSMul G Ω] [SMulInvariantMeasure G Ω μ]
    [Countable G] [DecidableEq G] {F : ℕ → Finset G}
    (hF : ∀ x : G, Tendsto (fun n ↦ (((x • F n) ∆ F n).card : ℝ) / (F n).card) atTop (𝓝 0))
    (hcard : Tendsto (fun n ↦ (F n).card) atTop atTop) (hX : ∀ n : ℕ, MemLp X n μ)
    (hu₂ : 0 ≤ u₂) (hu₄ : 0 ≤ u₄)
    (h₂ : ∀ J : ℕ, Even J → 2 ≤ J → ∀ y : Fin J → G, Function.Injective y →
      ∫ ω, ∏ a, ((X (y a • ω) ^ 2 - v) / g ^ 2 - c₂) ∂μ ≤ u₂ ^ J)
    (h₄ : ∀ J : ℕ, Even J → 2 ≤ J → ∀ y : Fin J → G, Function.Injective y →
      ∫ ω, ∏ a, ((X (y a • ω) ^ 4 - 6 * v * X (y a • ω) ^ 2 + 3 * v ^ 2) / g ^ 4 - c₄) ∂μ ≤
        u₄ ^ J) :
    ∀ᵐ ω ∂μ, |(μ[X ^ 4 | MeasurableSpace.smulInvariants G Ω] ω -
        3 * μ[X ^ 2 | MeasurableSpace.smulInvariants G Ω] ω ^ 2) / g ^ 4 - (c₄ - 3 * c₂ ^ 2)| ≤
      u₄ + 6 * |c₂| * u₂ + 3 * u₂ ^ 2 := by
  have hP := memLp_polynomial_eval_of_forall hX
  refine ae_abs_condExp_pow_four_sub_three_mul_sq_div_sub_le MeasurableSpace.smulInvariants_le
    (by simpa using hX 4)
    (ae_abs_condExp_smulInvariants_le_of_integral_prod_le hF hcard (fun n ↦ ?_) hu₂ h₂)
    (ae_abs_condExp_smulInvariants_le_of_integral_prod_le hF hcard (fun n ↦ ?_) hu₄ h₄)
  · have h := hP ((.X ^ 2 - .C v) * .C (g ^ 2)⁻¹ - .C c₂) n
    simpa [div_eq_mul_inv, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow] using h
  · have h := hP ((.X ^ 4 - .C (6 * v) * .X ^ 2 + .C (3 * v ^ 2)) * .C (g ^ 4)⁻¹ - .C c₄) n
    simpa [div_eq_mul_inv, Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_pow, mul_assoc] using h

/-- **Correlations at distinct points bound `μ[X ^ 4 | 𝓘] - 3 μ[X ^ 2 | 𝓘] ^ 2`, on `ℤ^d`.** Let
`ℤ^d = ι → ℤ`, `d = |ι| ≥ 1`, act on a finite measure space `(Ω, μ)` by measure-preserving
translations, and let `X` lie in every `L^n`. If the Wick variables
`G₂ = (X ^ 2 - v) / g ^ 2 - c₂` and `G₄ = (X ^ 4 - 6 v X ^ 2 + 3 v ^ 2) / g ^ 4 - c₄` satisfy
`∫ ∏_a G_k (y a +ᵥ ω) dμ ≤ u_k ^ J` for every even `J ≥ 2` and all distinct
`y 0, …, y (J - 1) ∈ ℤ^d`, with `0 ≤ u_k`, then almost everywhere
`|(μ[X ^ 4 | 𝓘] - 3 μ[X ^ 2 | 𝓘] ^ 2) / g ^ 4 - (c₄ - 3 c₂ ^ 2)| ≤ u₄ + 6 |c₂| u₂ + 3 u₂ ^ 2`,
where `𝓘 = MeasurableSpace.smulInvariants (Multiplicative (ι → ℤ)) Ω`. -/
theorem ae_abs_condExp_pow_four_sub_three_mul_sq_div_sub_le_of_integral_prod_vadd_le_pi_int
    {ι : Type*} [Finite ι] [Nonempty ι] [AddAction (ι → ℤ) Ω] [MeasurableConstVAdd (ι → ℤ) Ω]
    [VAddInvariantMeasure (ι → ℤ) Ω μ] (hX : ∀ n : ℕ, MemLp X n μ) (hu₂ : 0 ≤ u₂)
    (hu₄ : 0 ≤ u₄)
    (h₂ : ∀ J : ℕ, Even J → 2 ≤ J → ∀ y : Fin J → ι → ℤ, Function.Injective y →
      ∫ ω, ∏ a, ((X (y a +ᵥ ω) ^ 2 - v) / g ^ 2 - c₂) ∂μ ≤ u₂ ^ J)
    (h₄ : ∀ J : ℕ, Even J → 2 ≤ J → ∀ y : Fin J → ι → ℤ, Function.Injective y →
      ∫ ω, ∏ a, ((X (y a +ᵥ ω) ^ 4 - 6 * v * X (y a +ᵥ ω) ^ 2 + 3 * v ^ 2) / g ^ 4 - c₄) ∂μ ≤
        u₄ ^ J) :
    ∀ᵐ ω ∂μ, |(μ[X ^ 4 | MeasurableSpace.smulInvariants (Multiplicative (ι → ℤ)) Ω] ω -
        3 * μ[X ^ 2 | MeasurableSpace.smulInvariants (Multiplicative (ι → ℤ)) Ω] ω ^ 2) / g ^ 4 -
          (c₄ - 3 * c₂ ^ 2)| ≤ u₄ + 6 * |c₂| * u₂ + 3 * u₂ ^ 2 := by
  have hP := memLp_polynomial_eval_of_forall hX
  refine ae_abs_condExp_pow_four_sub_three_mul_sq_div_sub_le MeasurableSpace.smulInvariants_le
    (by simpa using hX 4)
    (ae_abs_condExp_smulInvariants_le_of_integral_prod_vadd_le_pi_int (fun n ↦ ?_) hu₂ h₂)
    (ae_abs_condExp_smulInvariants_le_of_integral_prod_vadd_le_pi_int (fun n ↦ ?_) hu₄ h₄)
  · have h := hP ((.X ^ 2 - .C v) * .C (g ^ 2)⁻¹ - .C c₂) n
    simpa [div_eq_mul_inv, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow] using h
  · have h := hP ((.X ^ 4 - .C (6 * v) * .X ^ 2 + .C (3 * v ^ 2)) * .C (g ^ 4)⁻¹ - .C c₄) n
    simpa [div_eq_mul_inv, Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_pow, mul_assoc] using h

/-- **Correlations at distinct points bound `μ[X ^ 4 | 𝓘] - 3 μ[X ^ 2 | 𝓘] ^ 2` on `ℤ^d`,
small-coupling form.** Under the hypotheses of
`ae_abs_condExp_pow_four_sub_three_mul_sq_div_sub_le_of_integral_prod_vadd_le_pi_int`, if
`u₄ ≤ C ε`, `(1 + |c₂|) u₂ ≤ C ε`, `|c₄ - 3 c₂ ^ 2 - b| ≤ C ε` and `0 ≤ ε ≤ 1`, then almost
everywhere `|(μ[X ^ 4 | 𝓘] - 3 μ[X ^ 2 | 𝓘] ^ 2) / g ^ 4 - b| ≤ (8 C + 3 C ^ 2) ε`, where
`𝓘 = MeasurableSpace.smulInvariants (Multiplicative (ι → ℤ)) Ω`. -/
theorem ae_abs_condExp_pow_four_sub_three_mul_sq_div_sub_le_mul_of_integral_prod_vadd_le_pi_int
    {ι : Type*} [Finite ι] [Nonempty ι] [AddAction (ι → ℤ) Ω] [MeasurableConstVAdd (ι → ℤ) Ω]
    [VAddInvariantMeasure (ι → ℤ) Ω μ] (hX : ∀ n : ℕ, MemLp X n μ) (hu₂ : 0 ≤ u₂)
    (hu₄ : 0 ≤ u₄)
    (h₂ : ∀ J : ℕ, Even J → 2 ≤ J → ∀ y : Fin J → ι → ℤ, Function.Injective y →
      ∫ ω, ∏ a, ((X (y a +ᵥ ω) ^ 2 - v) / g ^ 2 - c₂) ∂μ ≤ u₂ ^ J)
    (h₄ : ∀ J : ℕ, Even J → 2 ≤ J → ∀ y : Fin J → ι → ℤ, Function.Injective y →
      ∫ ω, ∏ a, ((X (y a +ᵥ ω) ^ 4 - 6 * v * X (y a +ᵥ ω) ^ 2 + 3 * v ^ 2) / g ^ 4 - c₄) ∂μ ≤
        u₄ ^ J)
    {b C ε : ℝ} (hu₂C : (1 + |c₂|) * u₂ ≤ C * ε) (hu₄C : u₄ ≤ C * ε)
    (hb : |c₄ - 3 * c₂ ^ 2 - b| ≤ C * ε) (hε₀ : 0 ≤ ε) (hε₁ : ε ≤ 1) :
    ∀ᵐ ω ∂μ, |(μ[X ^ 4 | MeasurableSpace.smulInvariants (Multiplicative (ι → ℤ)) Ω] ω -
        3 * μ[X ^ 2 | MeasurableSpace.smulInvariants (Multiplicative (ι → ℤ)) Ω] ω ^ 2) / g ^ 4 -
          b| ≤ (8 * C + 3 * C ^ 2) * ε := by
  have hP := memLp_polynomial_eval_of_forall hX
  refine ae_abs_condExp_pow_four_sub_three_mul_sq_div_sub_le_mul
    MeasurableSpace.smulInvariants_le (by simpa using hX 4)
    (ae_abs_condExp_smulInvariants_le_of_integral_prod_vadd_le_pi_int (fun n ↦ ?_) hu₂ h₂)
    (ae_abs_condExp_smulInvariants_le_of_integral_prod_vadd_le_pi_int (fun n ↦ ?_) hu₄ h₄)
    hu₂C hu₄C hb hε₀ hε₁
  · have h := hP ((.X ^ 2 - .C v) * .C (g ^ 2)⁻¹ - .C c₂) n
    simpa [div_eq_mul_inv, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow] using h
  · have h := hP ((.X ^ 4 - .C (6 * v) * .X ^ 2 + .C (3 * v ^ 2)) * .C (g ^ 4)⁻¹ - .C c₄) n
    simpa [div_eq_mul_inv, Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_pow, mul_assoc] using h

/-- **Distinct products give a positive conditional fourth cumulant on one full-measure set.**
Under the small-coupling hypotheses, if `g > 0`, `b > 0` and the error
`(8 C + 3 C²) ε` is at most `b/2`, then almost everywhere
`g⁴b/2 ≤ μ[X⁴|𝓘] - 3 μ[X²|𝓘]²`, and this quantity is positive. If
`μ[X|𝓘] = 0`, `condExp_pow_four_sub_three_mul_sq_ae_eq_of_condExp_ae_eq_zero` identifies it with
the conditional fourth cumulant. The single `∀ᵐ` conclusion supplies one common full-measure set
for the lower bound and positivity. This proves the analytic implication in VTM1
`prop:UV-component-cumulant`, lines 1657--1703, and `thm:vtm-main`, lines 323--330. -/
theorem ae_condExp_pow_four_sub_three_mul_sq_ge_half_of_integral_prod_vadd_le_pi_int
    {ι : Type*} [Finite ι] [Nonempty ι] [AddAction (ι → ℤ) Ω]
    [MeasurableConstVAdd (ι → ℤ) Ω] [VAddInvariantMeasure (ι → ℤ) Ω μ]
    (hX : ∀ n : ℕ, MemLp X n μ) (hu₂ : 0 ≤ u₂) (hu₄ : 0 ≤ u₄)
    (h₂ : ∀ J : ℕ, Even J → 2 ≤ J →
      ∀ y : Fin J → ι → ℤ, Function.Injective y →
      ∫ ω, ∏ a, ((X (y a +ᵥ ω) ^ 2 - v) / g ^ 2 - c₂) ∂μ ≤ u₂ ^ J)
    (h₄ : ∀ J : ℕ, Even J → 2 ≤ J →
      ∀ y : Fin J → ι → ℤ, Function.Injective y →
      ∫ ω, ∏ a, ((X (y a +ᵥ ω) ^ 4 - 6 * v * X (y a +ᵥ ω) ^ 2 + 3 * v ^ 2) /
        g ^ 4 - c₄) ∂μ ≤ u₄ ^ J)
    {b C ε : ℝ} (hu₂C : (1 + |c₂|) * u₂ ≤ C * ε) (hu₄C : u₄ ≤ C * ε)
    (hb : |c₄ - 3 * c₂ ^ 2 - b| ≤ C * ε) (hε₀ : 0 ≤ ε) (hε₁ : ε ≤ 1)
    (hg : 0 < g) (hbpos : 0 < b) (hsmall : (8 * C + 3 * C ^ 2) * ε ≤ b / 2) :
    ∀ᵐ ω ∂μ,
      g ^ 4 * b / 2 ≤
          μ[X ^ 4 | MeasurableSpace.smulInvariants (Multiplicative (ι → ℤ)) Ω] ω -
          3 * μ[X ^ 2 | MeasurableSpace.smulInvariants (Multiplicative (ι → ℤ)) Ω] ω ^ 2 ∧
        0 < μ[X ^ 4 | MeasurableSpace.smulInvariants (Multiplicative (ι → ℤ)) Ω] ω -
          3 * μ[X ^ 2 | MeasurableSpace.smulInvariants
            (Multiplicative (ι → ℤ)) Ω] ω ^ 2 := by
  filter_upwards
    [ae_abs_condExp_pow_four_sub_three_mul_sq_div_sub_le_mul_of_integral_prod_vadd_le_pi_int
      hX hu₂ hu₄ h₂ h₄ hu₂C hu₄C hb hε₀ hε₁] with ω hω
  exact fourthCumulant_ge_half_of_abs_div_sub_le hg hbpos hsmall hω

end Ergodic

end MeasureTheory
