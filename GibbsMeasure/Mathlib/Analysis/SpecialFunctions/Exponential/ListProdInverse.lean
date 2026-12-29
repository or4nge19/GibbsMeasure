/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.SpecialFunctions.Exponential.ListProd
public import GibbsMeasure.Mathlib.Analysis.Normed.Group.List

/-!
# A product of exponentials and its inverse to second order

For `x₁, …, xₘ` in a complete normed `ℂ`-algebra, `E = exp (i x₁) ⋯ exp (i xₘ)` has the inverse
`E′ = exp (-i xₘ) ⋯ exp (-i x₁)`. The second derivatives `f''(0)` (`List.expProdDeriv₂`) of the
list and of its reverse add up to `2 (∑ xᵢ)²` (`List.expProdDeriv₂_add_expProdDeriv₂_reverse`), so
in the holomorphic imaginary part `(E S - S′ E′) / 2i` of a product `E S` with `S′` near `S⁻¹`
the squares cancel and only the commutators `f''(0) - (∑ xᵢ)² = ∑_{i<j} [xᵢ, xⱼ]` remain
(`List.exists_two_I_inv_smul_prod_exp_mul_sub`):

`(2i)⁻¹ ((E S - S′ E′) - (S - S′)) - ∑ xᵢ = -(2i)⁻¹ (f''(0) - (∑ xᵢ)²) + X`,
`‖X‖ ≤ (e^σ - 1 - σ - σ² / 2) + (σ + e^σ - 1 - σ) ε`, `σ = ∑ ‖xᵢ‖`, `‖S - 1‖, ‖S′ - 1‖ ≤ ε`.

No self-adjointness is assumed: the `xᵢ` are complex (`𝔤^c`-valued) increments.

**Products with fixed factors.** For `F = v₁ exp z₁ u₁ ⋯ vₘ exp zₘ uₘ` the remainder after the
parts of degree `≤ 2` in the `zₖ` is at most `ρ (e^s - 1 - s - s² / 2)`, `ρ = ∏ ‖vₖ‖ ‖uₖ‖`,
`s = ∑ ‖zₖ‖`: the norms of the factors themselves, not of the conjugated generators. One factor
of the induction is `List.norm_mul_exp_mul_mul_sub_taylor_le`. When moreover
`F(t) = P_l f(t) P_r` with `f(t) = exp (t x₁) ⋯ exp (t xₙ)` (the transport identity), the parts
of degree `1, 2` are `P_l (∑ xᵢ) P_r` and `P_l f''(0) P_r / 2`
(`List.norm_sub_mul_taylor_mul_le_of_forall_eq`), since the coefficients of a second-order
expansion are unique (`eq_zero_of_forall_norm_smul_add_sq_smul_le`). Also `‖f''(0)‖ ≤ σ²`
(`List.norm_expProdDeriv₂_le`) and the scaled bound `List.norm_expProd_sub_taylor_le`.
-/

@[expose] public section

open NormedSpace
open Complex (I)

namespace List

variable {𝔸 : Type*} [NormedRing 𝔸]

theorem expProdDeriv₂_append (X Y : List 𝔸) :
    expProdDeriv₂ (X ++ Y) =
      expProdDeriv₂ X + (X.sum * Y.sum + X.sum * Y.sum) + expProdDeriv₂ Y := by
  induction X with
  | nil => simp [expProdDeriv₂]
  | cons x X ih =>
    simp only [cons_append, expProdDeriv₂, ih, sum_cons, sum_append, mul_add, add_mul]
    abel

/-- **The second derivatives of a list and of its reverse add up to twice the square of the
sum**: `f''_X(0) + f''_{X.reverse}(0) = 2 (∑ X)²`. -/
theorem expProdDeriv₂_add_expProdDeriv₂_reverse (X : List 𝔸) :
    expProdDeriv₂ X + expProdDeriv₂ X.reverse = X.sum * X.sum + X.sum * X.sum := by
  induction X with
  | nil => simp [expProdDeriv₂]
  | cons x X ih =>
    have h := expProdDeriv₂_append X.reverse [x]
    simp only [sum_reverse, sum_cons, sum_nil, add_zero, expProdDeriv₂, mul_zero] at h
    rw [reverse_cons, h, expProdDeriv₂, sum_cons]
    have ih' : expProdDeriv₂ X.reverse = X.sum * X.sum + X.sum * X.sum - expProdDeriv₂ X := by
      rw [← ih]; abel
    rw [ih']
    simp only [mul_add, add_mul]
    abel

theorem expProdDeriv₂_map_smul {𝕜 : Type*} [CommSemiring 𝕜] [Module 𝕜 𝔸]
    [IsScalarTower 𝕜 𝔸 𝔸] [SMulCommClass 𝕜 𝔸 𝔸] (c : 𝕜) (X : List 𝔸) :
    expProdDeriv₂ (X.map (c • ·)) = (c * c) • expProdDeriv₂ X := by
  induction X with
  | nil => simp [expProdDeriv₂]
  | cons x X ih =>
    have hs : (X.map (c • ·)).sum = c • X.sum := (List.smul_sum ..).symm
    simp only [map_cons, expProdDeriv₂, ih, hs, smul_mul_smul_comm, smul_add]

/-- **The second derivative of a product of exponentials at `0` is bounded by `σ²`**,
`σ = ∑ ‖xᵢ‖`. -/
theorem norm_expProdDeriv₂_le (X : List 𝔸) : ‖expProdDeriv₂ X‖ ≤ (X.map (‖·‖)).sum ^ 2 := by
  induction X with
  | nil => simp [expProdDeriv₂]
  | cons x X ih =>
    have hS := norm_sum_le_sum_map_norm X
    have hx := norm_mul_le x x
    have hxS := norm_mul_le x X.sum
    have h0 : 0 ≤ ‖x‖ := norm_nonneg x
    have m := mul_le_mul_of_nonneg_left hS h0
    simp only [expProdDeriv₂, map_cons, sum_cons]
    refine (norm_add_le _ _).trans ?_
    refine (add_le_add ((norm_add_le _ _).trans (add_le_add le_rfl (norm_add_le _ _))) ih).trans ?_
    nlinarith

/-- **The commutators of a four-letter word** `(a₁, a₂, -a₃, -a₄)`: `f''(0) - (∑)²` is
`2 [a₁, a₂] - [a₁ + 2 a₂, u] - [a₂ - u, v]`, `u = a₃ - a₁`, `v = a₄ - a₂`. -/
theorem expProdDeriv₂_four_sub_sum_mul_sum (a₁ a₂ a₃ a₄ : 𝔸) :
    expProdDeriv₂ [a₁, a₂, -a₃, -a₄] - [a₁, a₂, -a₃, -a₄].sum * [a₁, a₂, -a₃, -a₄].sum =
      2 • (a₁ * a₂ - a₂ * a₁) -
        ((a₁ + 2 • a₂) * (a₃ - a₁) - (a₃ - a₁) * (a₁ + 2 • a₂)) -
        ((a₂ - (a₃ - a₁)) * (a₄ - a₂) - (a₄ - a₂) * (a₂ - (a₃ - a₁))) := by
  simp only [expProdDeriv₂, sum_cons, sum_nil]
  noncomm_ring

/-- **The commutators of a four-letter word, up to the leading one** (rs19 §31.1): for letters of
norm at most `H`, `‖f''(0) - (∑)² - 2 [a₁, a₂]‖ ≤ 6 H (‖a₃ - a₁‖ + ‖a₄ - a₂‖)` for the word
`(a₁, a₂, -a₃, -a₄)`: linear in the differences, with no quadratic term. -/
theorem norm_expProdDeriv₂_four_sub_le {a₁ a₂ a₃ a₄ : 𝔸} {H : ℝ} (h₁ : ‖a₁‖ ≤ H) (h₂ : ‖a₂‖ ≤ H)
    (h₃ : ‖a₃‖ ≤ H) :
    ‖expProdDeriv₂ [a₁, a₂, -a₃, -a₄] - [a₁, a₂, -a₃, -a₄].sum * [a₁, a₂, -a₃, -a₄].sum -
        2 • (a₁ * a₂ - a₂ * a₁)‖ ≤ 6 * H * (‖a₃ - a₁‖ + ‖a₄ - a₂‖) := by
  have k (x y : 𝔸) : ‖x * y - y * x‖ ≤ 2 * ‖x‖ * ‖y‖ := by
    have := norm_sub_le (x * y) (y * x)
    have := norm_mul_le x y
    have := norm_mul_le y x
    linarith
  have hx : ‖a₁ + 2 • a₂‖ ≤ 3 * H := by
    refine (norm_add_le _ _).trans ?_
    rw [two_nsmul]
    linarith [norm_add_le a₂ a₂]
  have hy : ‖a₂ - (a₃ - a₁)‖ ≤ 3 * H := by
    have e : a₂ - (a₃ - a₁) = a₁ + a₂ - a₃ := by abel
    rw [e]
    linarith [norm_sub_le (a₁ + a₂) a₃, norm_add_le a₁ a₂]
  rw [expProdDeriv₂_four_sub_sum_mul_sum]
  set C := 2 • (a₁ * a₂ - a₂ * a₁)
  set P := (a₁ + 2 • a₂) * (a₃ - a₁) - (a₃ - a₁) * (a₁ + 2 • a₂)
  set Q := (a₂ - (a₃ - a₁)) * (a₄ - a₂) - (a₄ - a₂) * (a₂ - (a₃ - a₁))
  have e : C - P - Q - C = -(P + Q) := by abel
  rw [e, norm_neg]
  refine (norm_add_le _ _).trans ?_
  have m₁ := mul_le_mul_of_nonneg_right hx (norm_nonneg (a₃ - a₁))
  have m₂ := mul_le_mul_of_nonneg_right hy (norm_nonneg (a₄ - a₂))
  linarith [k (a₁ + 2 • a₂) (a₃ - a₁), k (a₂ - (a₃ - a₁)) (a₄ - a₂)]

variable [NormedAlgebra ℂ 𝔸]

variable [CompleteSpace 𝔸]

/-- **The holomorphic imaginary part of a product of exponentials to second order**: for
`E = exp (i x₁) ⋯ exp (i xₘ)`, its inverse `E′ = exp (-i xₘ) ⋯ exp (-i x₁)` and `S, S′` within
`ε` of `1`, `(2i)⁻¹ ((E S - S′ E′) - (S - S′)) - ∑ xᵢ = -(2i)⁻¹ (f''(0) - (∑ xᵢ)²) + X` with
`‖X‖ ≤ (e^σ - 1 - σ - σ² / 2) + (σ + (e^σ - 1 - σ)) ε`, `σ = ∑ ‖xᵢ‖`. -/
theorem exists_two_I_inv_smul_prod_exp_mul_sub (H : List 𝔸) {S S' : 𝔸} {ε : ℝ}
    (hS : ‖S - 1‖ ≤ ε) (hS' : ‖S' - 1‖ ≤ ε) :
    ∃ X : 𝔸, (2 * I)⁻¹ • ((((H.map (I • ·)).map exp).prod * S -
        S' * ((H.reverse.map ((-I) • ·)).map exp).prod) - (S - S')) - H.sum =
      -((2 * I)⁻¹ • (expProdDeriv₂ H - H.sum * H.sum)) + X ∧
      ‖X‖ ≤ (Real.exp (H.map (‖·‖)).sum - 1 - (H.map (‖·‖)).sum - (H.map (‖·‖)).sum ^ 2 / 2) +
        ((H.map (‖·‖)).sum + (Real.exp (H.map (‖·‖)).sum - 1 - (H.map (‖·‖)).sum)) * ε := by
  have hsσ : ‖H.sum‖ ≤ (H.map (‖·‖)).sum := by
    clear hS hS'
    induction H with
    | nil => simp
    | cons h H ih =>
      simp only [sum_cons, map_cons]
      exact (norm_add_le _ _).trans (add_le_add le_rfl ih)
  set σ := (H.map (‖·‖)).sum with hσ
  set s := H.sum with hsdef
  set D := expProdDeriv₂ H with hDdef
  have hn : ((H.map (I • ·)).map (‖·‖)).sum = σ := by
    simp [hσ, Function.comp_def, norm_smul]
  have hn' : ((H.reverse.map ((-I) • ·)).map (‖·‖)).sum = σ := by
    simp [hσ, Function.comp_def, norm_smul, List.map_reverse, List.sum_reverse]
  have hs : (H.map (I • ·)).sum = I • s := (List.smul_sum ..).symm
  have hs' : (H.reverse.map ((-I) • ·)).sum = (-I) • s := by
    rw [← List.smul_sum, List.sum_reverse]
  have hD : expProdDeriv₂ (H.map (I • ·)) = -D := by
    rw [expProdDeriv₂_map_smul, Complex.I_mul_I, neg_one_smul]
  have hrev := expProdDeriv₂_add_expProdDeriv₂_reverse H
  have hD' : expProdDeriv₂ (H.reverse.map ((-I) • ·)) = -(s * s + s * s - D) := by
    rw [expProdDeriv₂_map_smul, neg_mul_neg, Complex.I_mul_I, neg_one_smul, ← hrev]
    abel
  have hR₁ := List.norm_prod_exp_sub_taylor_le (H.map (I • ·))
  have hR₂ := List.norm_prod_exp_sub_taylor_le (H.reverse.map ((-I) • ·))
  rw [hn, hs, hD] at hR₁
  rw [hn', hs', hD'] at hR₂
  have hE₁ := NormedSpace.norm_prod_exp_sub_one_sub_sum_le (H.map (I • ·))
  have hE₂ := NormedSpace.norm_prod_exp_sub_one_sub_sum_le (H.reverse.map ((-I) • ·))
  rw [hn, hs] at hE₁
  rw [hn', hs'] at hE₂
  set E := ((H.map (I • ·)).map exp).prod
  set E' := ((H.reverse.map ((-I) • ·)).map exp).prod
  set R₁ := E - 1 - I • s - (2 : ℝ)⁻¹ • -D with hR₁def
  set R₂ := E' - 1 - (-I) • s - (2 : ℝ)⁻¹ • -(s * s + s * s - D) with hR₂def
  refine ⟨(2 * I)⁻¹ • (R₁ - R₂ + (E - 1) * (S - 1) - (S' - 1) * (E' - 1)), ?_, ?_⟩
  · have key : (E * S - S' * E') - (S - S') = (2 * I) • s - (D - s * s) +
        (R₁ - R₂ + (E - 1) * (S - 1) - (S' - 1) * (E' - 1)) := by
      rw [hR₁def, hR₂def]
      simp only [mul_sub, sub_mul, one_mul, mul_one, ← Complex.coe_smul]
      push_cast
      module
    have h2I : (2 * I)⁻¹ * (2 * I) = 1 := inv_mul_cancel₀ (by simp)
    rw [key, smul_add, smul_sub, smul_smul, h2I, one_smul]
    abel
  · have hn2 : ‖(2 * I : ℂ)⁻¹‖ = 2⁻¹ := by simp
    have hε : 0 ≤ ε := (norm_nonneg _).trans hS
    have hE : ‖E - 1‖ ≤ σ + (Real.exp σ - 1 - σ) := by
      have e₁ : E - 1 = (E - 1 - I • s) + I • s := by abel
      rw [e₁]
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, Complex.norm_I, one_mul]
      linarith
    have hE' : ‖E' - 1‖ ≤ σ + (Real.exp σ - 1 - σ) := by
      have e₁ : E' - 1 = (E' - 1 - (-I) • s) + (-I) • s := by abel
      rw [e₁]
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, norm_neg, Complex.norm_I, one_mul]
      linarith
    rw [norm_smul, hn2]
    have k₁ := norm_mul_le (E - 1) (S - 1)
    have k₂ := norm_mul_le (S' - 1) (E' - 1)
    have m₁ := mul_le_mul hE hS (norm_nonneg _) ((norm_nonneg (E - 1)).trans hE)
    have m₂ := mul_le_mul hS' hE' (norm_nonneg _) hε
    have t₁ := norm_sub_le (R₁ - R₂ + (E - 1) * (S - 1)) ((S' - 1) * (E' - 1))
    have t₂ := norm_add_le (R₁ - R₂) ((E - 1) * (S - 1))
    have t₃ := norm_sub_le R₁ R₂
    linarith

end List

namespace Real

/-- `e^x - 1 - x ≤ x² / 2 · e^x` for `x ≥ 0` (`NormedSpace.norm_exp_sub_one_sub_expSubOneTaylor_le`
on `ℝ`). -/
theorem exp_sub_one_sub_le_mul_exp {x : ℝ} (hx : 0 ≤ x) :
    exp x - 1 - x ≤ x ^ 2 / 2 * exp x := by
  have h := NormedSpace.norm_exp_sub_one_sub_expSubOneTaylor_le (𝔸 := ℝ) 1 x
  simp only [NormedSpace.expSubOneTaylor, Finset.sum_range_one, zero_add, Nat.factorial_one,
    Nat.cast_one, inv_one, one_smul, pow_one, ← Real.exp_eq_exp_ℝ, Real.norm_of_nonneg hx,
    Nat.reduceAdd, Nat.factorial_two, Nat.cast_ofNat] at h
  linarith [le_abs_self (exp x - 1 - x), Real.norm_eq_abs (exp x - 1 - x)]

/-- `e^x - 1 - x - x² / 2 ≤ x³ / 6 · e^x` for `x ≥ 0`. -/
theorem exp_sub_one_sub_sub_le_mul_exp {x : ℝ} (hx : 0 ≤ x) :
    exp x - 1 - x - x ^ 2 / 2 ≤ x ^ 3 / 6 * exp x := by
  have h := NormedSpace.norm_exp_sub_one_sub_expSubOneTaylor_le (𝔸 := ℝ) 2 x
  simp only [NormedSpace.expSubOneTaylor, Finset.sum_range_succ, Finset.sum_range_zero,
    zero_add, Nat.factorial, ← Real.exp_eq_exp_ℝ,
    Real.norm_of_nonneg hx, smul_eq_mul] at h
  norm_num at h
  have e : exp x - 1 - (x + 1 / 2 * x ^ 2) = exp x - 1 - x - x ^ 2 / 2 := by ring
  rw [e] at h
  have := le_abs_self (exp x - 1 - x - x ^ 2 / 2)
  linarith

end Real

/-! ### Second-order coefficients and products of exponentials with fixed factors -/

section Uniqueness

open Filter Topology

/-- **The coefficients of a second-order expansion are unique**: if `‖t b + t² c‖ ≤ K t³` for
`0 < t ≤ 1`, then `b = 0` and `c = 0`. -/
theorem eq_zero_of_forall_norm_smul_add_sq_smul_le {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {b c : E} {K : ℝ}
    (h : ∀ t : ℝ, 0 < t → t ≤ 1 → ‖t • b + t ^ 2 • c‖ ≤ K * t ^ 3) : b = 0 ∧ c = 0 := by
  have hdiv {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) : ‖b + t • c‖ ≤ K * t ^ 2 := by
    have e : t • b + t ^ 2 • c = t • (b + t • c) := by rw [smul_add, smul_smul, sq]
    have h₁ := h t ht ht1
    rw [e, norm_smul, Real.norm_of_nonneg ht.le] at h₁
    have h₂ : t * ‖b + t • c‖ ≤ t * (K * t ^ 2) := by linarith
    exact le_of_mul_le_mul_left h₂ ht
  have hb : b = 0 := by
    refine norm_le_zero_iff.1 (ge_of_tendsto (x := 𝓝[>] (0 : ℝ))
      (f := fun t : ℝ ↦ K * t ^ 2 + t * ‖c‖) ?_ ?_)
    · have hc : Continuous fun t : ℝ ↦ K * t ^ 2 + t * ‖c‖ := by fun_prop
      simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
    · filter_upwards [Ioo_mem_nhdsGT one_pos] with t ht
      have e : b = (b + t • c) - t • c := by abel
      calc ‖b‖ = ‖(b + t • c) - t • c‖ := by rw [← e]
        _ ≤ ‖b + t • c‖ + ‖t • c‖ := norm_sub_le _ _
        _ ≤ K * t ^ 2 + t * ‖c‖ := by
          rw [norm_smul, Real.norm_of_nonneg ht.1.le]
          linarith [hdiv ht.1 ht.2.le]
  refine ⟨hb, norm_le_zero_iff.1 (ge_of_tendsto (x := 𝓝[>] (0 : ℝ)) (f := fun t : ℝ ↦ K * t) ?_ ?_)⟩
  · have hc : Continuous fun t : ℝ ↦ K * t := by fun_prop
    simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  · filter_upwards [Ioo_mem_nhdsGT one_pos] with t ht
    have h₁ := hdiv ht.1 ht.2.le
    rw [hb, zero_add, norm_smul, Real.norm_of_nonneg ht.1.le] at h₁
    have h₂ : t * ‖c‖ ≤ t * (K * t) := by nlinarith
    exact le_of_mul_le_mul_left h₂ ht.1

end Uniqueness

namespace List

section Sandwich

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸]

/-- **A product of exponentials to second order, scaled**: for `0 ≤ t ≤ 1`,
`‖f(t) - 1 - t ∑ xᵢ - t² f''(0) / 2‖ ≤ t³ σ³ e^σ / 6`, `σ = ∑ ‖xᵢ‖`. -/
theorem norm_expProd_sub_taylor_le (X : List 𝔸) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    ‖expProd X t - 1 - t • X.sum - (t ^ 2 / 2) • expProdDeriv₂ X‖ ≤
      t ^ 3 * ((X.map (‖·‖)).sum ^ 3 / 6 * Real.exp (X.map (‖·‖)).sum) := by
  set σ := (X.map (‖·‖)).sum
  have hσ : 0 ≤ σ := List.sum_nonneg (by simp)
  have h := norm_prod_exp_sub_taylor_le (X.map (t • ·))
  have hn : ((X.map (t • ·)).map (‖·‖)).sum = t * σ := by
    simp only [List.map_map, Function.comp_def, norm_smul, Real.norm_of_nonneg ht0, σ]
    rw [← List.sum_map_mul_left]
  have hs : (X.map (t • ·)).sum = t • X.sum := (List.smul_sum ..).symm
  have hp : ((X.map (t • ·)).map exp).prod = expProd X t := by
    simp only [expProd, List.map_map, Function.comp_def]
  rw [hn, hs, hp, expProdDeriv₂_map_smul, smul_smul] at h
  have e : (2 : ℝ)⁻¹ * (t * t) = t ^ 2 / 2 := by ring
  rw [e] at h
  have h₁ := Real.exp_sub_one_sub_sub_le_mul_exp (mul_nonneg ht0 hσ)
  have h₂ : Real.exp (t * σ) ≤ Real.exp σ :=
    Real.exp_le_exp.2 (mul_le_of_le_one_left hσ ht1)
  have h₃ : (t * σ) ^ 3 / 6 * Real.exp (t * σ) ≤ t ^ 3 * (σ ^ 3 / 6 * Real.exp σ) := by
    rw [mul_pow]
    have := mul_le_mul_of_nonneg_left h₂ (by positivity : 0 ≤ t ^ 3 * σ ^ 3 / 6)
    linarith
  linarith

/-- **One factor `v exp z u` of a product, to second order**: if `F = P + L + Q + R` with the
majorants `‖P‖ ≤ ρ`, `‖L‖ ≤ ρ s`, `‖Q‖ ≤ ρ s² / 2`, `‖R‖ ≤ ρ (e^s - 1 - s - s² / 2)` (those of a
product of exponentials of norm-sum `s`), then `v exp z u F` has the parts `v u P`,
`v u L + v z u P`, `v u Q + v z u L + v z² u P / 2` of degrees `0, 1, 2`, with the majorants at
`c ρ` and `‖z‖ + s`, `‖v‖ ‖u‖ ≤ c`. -/
theorem norm_mul_exp_mul_mul_sub_taylor_le {v z u F P L Q : 𝔸} {c ρ s : ℝ}
    (hc : ‖v‖ * ‖u‖ ≤ c) (hP : ‖P‖ ≤ ρ) (hL : ‖L‖ ≤ ρ * s) (hQ : ‖Q‖ ≤ ρ * (s ^ 2 / 2))
    (hF : ‖F - P - L - Q‖ ≤ ρ * (Real.exp s - 1 - s - s ^ 2 / 2)) :
    ‖v * u * L + v * z * u * P‖ ≤ c * ρ * (‖z‖ + s) ∧
      ‖v * u * Q + v * z * u * L + (2 : ℝ)⁻¹ • (v * (z * z) * u * P)‖ ≤
        c * ρ * ((‖z‖ + s) ^ 2 / 2) ∧
      ‖v * exp z * u * F - v * u * P - (v * u * L + v * z * u * P) -
          (v * u * Q + v * z * u * L + (2 : ℝ)⁻¹ • (v * (z * z) * u * P))‖ ≤
        c * ρ * (Real.exp (‖z‖ + s) - 1 - (‖z‖ + s) - (‖z‖ + s) ^ 2 / 2) := by
  have hc0 : 0 ≤ c := (mul_nonneg (norm_nonneg _) (norm_nonneg _)).trans hc
  have hm (x y : 𝔸) : ‖v * x * u * y‖ ≤ c * (‖x‖ * ‖y‖) := by
    calc ‖v * x * u * y‖ ≤ ‖v‖ * ‖x‖ * ‖u‖ * ‖y‖ := by
          refine (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
          exact (norm_mul_le _ _).trans
            (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
      _ = (‖v‖ * ‖u‖) * (‖x‖ * ‖y‖) := by ring
      _ ≤ c * (‖x‖ * ‖y‖) := mul_le_mul_of_nonneg_right hc (by positivity)
  have hm' (y : 𝔸) : ‖v * u * y‖ ≤ c * ‖y‖ :=
    (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right ((norm_mul_le _ _).trans hc)
      (norm_nonneg _))
  set a := ‖z‖ with ha
  have ha0 : 0 ≤ a := norm_nonneg z
  have hzz : ‖(2 : ℝ)⁻¹ • (z * z)‖ ≤ a ^ 2 / 2 := by
    rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
    nlinarith [norm_mul_le z z]
  set E := exp z - 1 - z - (2 : ℝ)⁻¹ • (z * z) with hE
  set R := F - P - L - Q with hR
  have hEn : ‖E‖ ≤ Real.exp a - 1 - a - a ^ 2 / 2 := NormedSpace.norm_exp_sub_one_sub_sub_le z
  have hE0 : 0 ≤ Real.exp a - 1 - a - a ^ 2 / 2 := (norm_nonneg _).trans hEn
  have hFn : ‖F‖ ≤ ρ * Real.exp s := by
    have e : F = P + L + Q + R := by rw [hR]; abel
    rw [e]
    have : ‖P + L + Q + R‖ ≤ ‖P‖ + ‖L‖ + ‖Q‖ + ‖R‖ := norm_add₄_le
    linarith
  refine ⟨?_, ?_, ?_⟩
  · refine (norm_add_le _ _).trans ?_
    have h₁ := hm' L
    have h₂ := hm z P
    have k₁ := mul_le_mul_of_nonneg_left hL hc0
    have k₂ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hP ha0) hc0
    nlinarith
  · have e : (2 : ℝ)⁻¹ • (v * (z * z) * u * P) = v * ((2 : ℝ)⁻¹ • (z * z)) * u * P := by
      rw [mul_smul_comm, smul_mul_assoc, smul_mul_assoc]
    rw [e]
    refine norm_add₃_le.trans ?_
    have h₁ := hm' Q
    have h₂ := hm z L
    have h₃ := hm ((2 : ℝ)⁻¹ • (z * z)) P
    have k₁ := mul_le_mul_of_nonneg_left hQ hc0
    have k₂ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hL ha0) hc0
    have k₃ := mul_le_mul_of_nonneg_left (mul_le_mul hzz hP (norm_nonneg _) (by positivity)) hc0
    nlinarith
  · have key : v * exp z * u * F - v * u * P - (v * u * L + v * z * u * P) -
        (v * u * Q + v * z * u * L + (2 : ℝ)⁻¹ • (v * (z * z) * u * P)) =
        v * u * R + v * z * u * (Q + R) + v * ((2 : ℝ)⁻¹ • (z * z)) * u * (L + Q + R) +
          v * E * u * F := by
      rw [hE, hR]
      simp only [mul_add, mul_sub, sub_mul, mul_one, smul_mul_assoc, mul_smul_comm]
      abel
    rw [key]
    have i₁ := hm' R
    have i₂ := hm z (Q + R)
    have i₃ := hm ((2 : ℝ)⁻¹ • (z * z)) (L + Q + R)
    have i₄ := hm E F
    have n₂ : ‖Q + R‖ ≤ ρ * (s ^ 2 / 2) + ρ * (Real.exp s - 1 - s - s ^ 2 / 2) :=
      (norm_add_le _ _).trans (add_le_add hQ hF)
    have n₃ : ‖L + Q + R‖ ≤
        ρ * s + ρ * (s ^ 2 / 2) + ρ * (Real.exp s - 1 - s - s ^ 2 / 2) :=
      (norm_add₃_le).trans (add_le_add (add_le_add hL hQ) hF)
    have j : ‖R‖ + a * ‖Q + R‖ + ‖(2 : ℝ)⁻¹ • (z * z)‖ * ‖L + Q + R‖ + ‖E‖ * ‖F‖ ≤
        ρ * (Real.exp s - 1 - s - s ^ 2 / 2) +
          a * (ρ * (s ^ 2 / 2) + ρ * (Real.exp s - 1 - s - s ^ 2 / 2)) +
          a ^ 2 / 2 * (ρ * s + ρ * (s ^ 2 / 2) + ρ * (Real.exp s - 1 - s - s ^ 2 / 2)) +
          (Real.exp a - 1 - a - a ^ 2 / 2) * (ρ * Real.exp s) := by
      gcongr
    have hid : ρ * (Real.exp s - 1 - s - s ^ 2 / 2) +
          a * (ρ * (s ^ 2 / 2) + ρ * (Real.exp s - 1 - s - s ^ 2 / 2)) +
          a ^ 2 / 2 * (ρ * s + ρ * (s ^ 2 / 2) + ρ * (Real.exp s - 1 - s - s ^ 2 / 2)) +
          (Real.exp a - 1 - a - a ^ 2 / 2) * (ρ * Real.exp s) =
        ρ * (Real.exp (a + s) - 1 - (a + s) - (a + s) ^ 2 / 2) := by
      rw [Real.exp_add]
      ring
    have j' := mul_le_mul_of_nonneg_left (j.trans hid.le) hc0
    calc _ ≤ ‖v * u * R‖ + ‖v * z * u * (Q + R)‖ +
          ‖v * ((2 : ℝ)⁻¹ • (z * z)) * u * (L + Q + R)‖ + ‖v * E * u * F‖ := norm_add₄_le ..
      _ ≤ c * ‖R‖ + c * (a * ‖Q + R‖) + c * (‖(2 : ℝ)⁻¹ • (z * z)‖ * ‖L + Q + R‖) +
          c * (‖E‖ * ‖F‖) := by gcongr
      _ ≤ c * ρ * (Real.exp (a + s) - 1 - (a + s) - (a + s) ^ 2 / 2) := by nlinarith

/-- **A product with fixed factors to second order, in the generators**: if `F t` is within
`ρ (e^{tσ} - 1 - tσ - (tσ)² / 2)` of `P + t L + t² Q` for `t ≥ 0` (a product of factors
`v exp (t z) u`, `norm_mul_exp_mul_mul_sub_taylor_le`) and `F t = P_l f(t) P_r` for `0 ≤ t ≤ 1`,
`f(t) = exp (t x₁) ⋯ exp (t xₘ)`, then `‖F 1 - P_l (1 + ∑ xᵢ + f''(0) / 2) P_r‖ ≤
ρ (e^σ - 1 - σ - σ² / 2)`: the coefficients of the two expansions agree
(`eq_zero_of_forall_norm_smul_add_sq_smul_le`). -/
theorem norm_sub_mul_taylor_mul_le_of_forall_eq {F : ℝ → 𝔸} {P L Q Pl Pr : 𝔸} {X : List 𝔸}
    {ρ σ : ℝ} (hρ : 0 ≤ ρ) (hσ : 0 ≤ σ)
    (hF : ∀ t : ℝ, 0 ≤ t → ‖F t - P - t • L - t ^ 2 • Q‖ ≤
      ρ * (Real.exp (t * σ) - 1 - t * σ - (t * σ) ^ 2 / 2))
    (hX : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → F t = Pl * expProd X t * Pr) :
    ‖F 1 - Pl * (1 + X.sum + (2 : ℝ)⁻¹ • expProdDeriv₂ X) * Pr‖ ≤
      ρ * (Real.exp σ - 1 - σ - σ ^ 2 / 2) := by
  have hP : P = Pl * Pr := by
    have h0 := hF 0 le_rfl
    rw [hX 0 le_rfl zero_le_one, expProd_zero, mul_one] at h0
    simp only [zero_mul, Real.exp_zero, sub_self, zero_smul, sub_zero, ne_eq,
      OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div, mul_zero] at h0
    exact (sub_eq_zero.1 (norm_le_zero_iff.1 h0)).symm
  set σX := (X.map (‖·‖)).sum
  set D := expProdDeriv₂ X
  have hcube {t : ℝ} (ht : 0 ≤ t) (ht1 : t ≤ 1) :
      Real.exp (t * σ) - 1 - t * σ - (t * σ) ^ 2 / 2 ≤ t ^ 3 * (σ ^ 3 / 6 * Real.exp σ) := by
    have h₁ := Real.exp_sub_one_sub_sub_le_mul_exp (mul_nonneg ht hσ)
    have h₂ : Real.exp (t * σ) ≤ Real.exp σ :=
      Real.exp_le_exp.2 (mul_le_of_le_one_left hσ ht1)
    have h₃ := mul_le_mul_of_nonneg_left h₂ (by positivity : 0 ≤ t ^ 3 * σ ^ 3 / 6)
    rw [mul_pow] at h₁
    linarith
  obtain ⟨hb, hc⟩ := eq_zero_of_forall_norm_smul_add_sq_smul_le
    (b := L - Pl * X.sum * Pr) (c := Q - (2 : ℝ)⁻¹ • (Pl * D * Pr))
    (K := ‖Pl‖ * ‖Pr‖ * (σX ^ 3 / 6 * Real.exp σX) + ρ * (σ ^ 3 / 6 * Real.exp σ))
    fun t ht ht1 ↦ by
      have h₁ := norm_expProd_sub_taylor_le X ht.le ht1
      have h₂ := (hF t ht.le).trans (mul_le_mul_of_nonneg_left (hcube ht.le ht1) hρ)
      have h₃ : ‖Pl * (expProd X t - 1 - t • X.sum - (t ^ 2 / 2) • D) * Pr‖ ≤
          ‖Pl‖ * ‖Pr‖ * (t ^ 3 * (σX ^ 3 / 6 * Real.exp σX)) := by
        refine (norm_mul_le _ _).trans ?_
        have := mul_le_mul_of_nonneg_left h₁ (norm_nonneg Pl)
        have k := mul_le_mul_of_nonneg_right ((norm_mul_le Pl _).trans this) (norm_nonneg Pr)
        linarith
      have e : t • (L - Pl * X.sum * Pr) + t ^ 2 • (Q - (2 : ℝ)⁻¹ • (Pl * D * Pr)) =
          Pl * (expProd X t - 1 - t • X.sum - (t ^ 2 / 2) • D) * Pr -
            (F t - P - t • L - t ^ 2 • Q) := by
        rw [hX t ht.le ht1, hP]
        simp only [mul_sub, sub_mul, mul_one, mul_smul_comm, smul_mul_assoc, smul_sub]
        module
      rw [e]
      refine (norm_sub_le _ _).trans ?_
      linarith
  have e : F 1 - Pl * (1 + X.sum + (2 : ℝ)⁻¹ • D) * Pr =
      F 1 - P - (1 : ℝ) • L - (1 : ℝ) ^ 2 • Q := by
    rw [sub_eq_zero.1 hb, sub_eq_zero.1 hc, hP]
    simp only [mul_add, add_mul, mul_one, one_smul, one_pow, mul_smul_comm, smul_mul_assoc]
    abel
  rw [e]
  simpa using hF 1 zero_le_one

end Sandwich

end List
