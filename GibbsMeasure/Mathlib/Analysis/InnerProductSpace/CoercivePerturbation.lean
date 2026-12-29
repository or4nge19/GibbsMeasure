/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.Analytic.Contraction
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.LaxMilgram
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Coercive operators perturbed by a small Lipschitz map

Let `K` be a continuous linear operator on a real Hilbert space `E`, coercive with constant
`m > 0`: `m ‖x‖² ≤ ⟪x, K x⟫` for every `x`. Neither self-adjointness of `K` nor finite dimension
of `E` is used.

* `ContinuousLinearMap.mul_norm_le_norm_apply_of_coercive`: `m ‖x‖ ≤ ‖K x‖`, so the inverse has
  norm at most `m⁻¹`; `ContinuousLinearMap.surjective_of_coercive`: `K` is onto (Lax–Milgram,
  `IsCoercive.continuousLinearEquivOfBilin`).
* `ContinuousLinearMap.existsUnique_apply_add_eq_zero_of_coercive`: if `N` is `L`-Lipschitz on
  the closed ball of radius `R`, `0 ≤ L < m` and `‖N 0‖ ≤ (m - L) R`, then `K b + N b = 0` has
  exactly one solution in that ball (Banach's fixed point theorem for `x ↦ -K⁻¹ (N x)`).
* `StarConvex.add_mul_norm_sub_sq_le_of_hasGradientAt`: **quadratic growth**. If `A` has gradient
  `G` on a set star-shaped about `b` and `μ ‖x - b‖² ≤ ⟪G x, x - b⟫` there, then
  `A b + μ / 2 ‖c - b‖² ≤ A c` on that set. Only first derivatives are used.
* `ContinuousLinearMap.sub_mul_norm_sub_sq_le_inner_of_coercive` (strong monotonicity of `K + N`)
  and `ContinuousLinearMap.add_mul_norm_sub_sq_le_of_coercive`: if `A` has gradient `K x + N x`
  on the ball, a zero `b` of `K + N` in the ball satisfies `A b + (m - L)/2 ‖c - b‖² ≤ A c` there.
* The form with a source term, `N 0 = 0`, `2 L ≤ m` and `2 ‖f‖ ≤ m R`:
  `ContinuousLinearMap.existsUnique_apply_add_add_eq_zero_of_coercive` (exactly one solution of
  `K b + f + N b = 0` in the ball) and
  `ContinuousLinearMap.add_div_four_mul_norm_sub_sq_le_of_coercive` (it is a strict minimum of
  the action, `A b + m / 4 ‖c - b‖² ≤ A c`).
* **A-priori reduction on a wide ball**:
  `ContinuousLinearMap.sub_mul_norm_le_norm_of_apply_add_eq_zero` (`(m - L) ‖b‖ ≤ ‖N 0‖` for a
  zero `b`), `ContinuousLinearMap.norm_le_of_apply_add_add_eq_zero_of_coercive` (a zero in the
  wide ball of radius `r` has `‖b‖ ≤ 2 ‖f‖ / m`), and
  `ContinuousLinearMap.exists_unique_zero_add_div_four_mul_norm_sub_sq_le_of_coercive`: if
  `2 ‖f‖ / m ≤ r` and `N` is `L`-Lipschitz on the wide ball with `2 L ≤ m`, the zero `b⋆` in the
  ball of radius `2 ‖f‖ / m` is the only zero in the wide ball and
  `A b⋆ + m / 4 ‖b - b⋆‖² ≤ A b` on the whole wide ball.
* **Complex form**: `ContinuousLinearMap.exists_inverse_of_re_inner_coercive` (on a complex
  Hilbert space, `m ‖z‖² ≤ re ⟪z, K z⟫` gives a two-sided inverse of norm at most `m⁻¹`) and
  `ContinuousLinearMap.mul_norm_sq_le_re_inner_of_complexification` (the complexification
  `K (ι x) = ι (K_ℝ x)` along `ι` with `⟪ι a, ι b⟫ = ⟪a, b⟫`, `F = ι E + i ι E`, of an operator
  with `m ‖x‖² ≤ ⟪x, K_ℝ x⟫` has `m ‖z‖² ≤ re ⟪z, K z⟫`: the same constant); the hypotheses on `ι`
  hold for `ofReal : ℝ → ℂ` (`Complex.ofRealCLM_complexification`).
* Norm conversion on `PiLp 2`: `PiLp.norm_le_sqrt_card_mul` (`‖x‖ ≤ √(card ι) C` when every
  coordinate has norm at most `C`), `PiLp.norm_ofLp_le` and
  `PiLp.norm_le_sqrt_card_mul_norm_ofLp` (the sup norm against the square-sum norm), and
  `PiLp.norm_sub_le_of_norm_ofLp_sub_le` (a sup-norm Lipschitz bound on sup-balls gives a
  square-sum Lipschitz bound with an extra `√(card ι)` on square-sum balls).

## Source

This is the abstract core of the critical-point construction of Bałaban's large-field operation:
T. Bałaban, *Large field renormalization II*, Comm. Math. Phys. 122 (1989) 355–392, (1.9) and
(1.12)–(1.13). The source passes from the sup bound on the current `f` to an `ℓ²` bound without
the factor `√(card ι)` of `PiLp.norm_le_sqrt_card_mul`.
-/

@[expose] public section

open Metric Set
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

namespace ContinuousLinearMap

/-- **A coercive operator is bounded below by its coercivity constant**: if
`m ‖x‖² ≤ ⟪x, K x⟫` for every `x`, then `m ‖x‖ ≤ ‖K x‖` (Cauchy–Schwarz). -/
theorem mul_norm_le_norm_apply_of_coercive {K : E →L[ℝ] E} {m : ℝ}
    (hK : ∀ x, m * ‖x‖ ^ 2 ≤ ⟪x, K x⟫) (x : E) : m * ‖x‖ ≤ ‖K x‖ := by
  rcases (norm_nonneg x).eq_or_lt with h | h
  · rw [← h, mul_zero]
    exact norm_nonneg _
  · refine (mul_le_mul_iff_left₀ h).mp ?_
    calc m * ‖x‖ * ‖x‖ = m * ‖x‖ ^ 2 := by ring
      _ ≤ ⟪x, K x⟫ := hK x
      _ ≤ ‖x‖ * ‖K x‖ := real_inner_le_norm _ _
      _ = ‖K x‖ * ‖x‖ := mul_comm _ _

/-- **Lax–Milgram for operators**: an operator `K` on a real Hilbert space with
`m ‖x‖² ≤ ⟪x, K x⟫`, `m > 0`, is surjective. -/
theorem surjective_of_coercive [CompleteSpace E] {K : E →L[ℝ] E} {m : ℝ} (hm : 0 < m)
    (hK : ∀ x, m * ‖x‖ ^ 2 ≤ ⟪x, K x⟫) : Function.Surjective K := by
  have hB : IsCoercive ((innerSL ℝ).comp K) := by
    refine ⟨m, hm, fun u => ?_⟩
    have h := hK u
    rw [real_inner_comm] at h
    simpa [sq, mul_assoc] using h
  intro y
  obtain ⟨x, hx⟩ := hB.continuousLinearEquivOfBilin.surjective y
  refine ⟨x, ?_⟩
  rw [← hx]
  exact hB.unique_continuousLinearEquivOfBilin fun w => by simp

/-- **Small Lipschitz perturbations of a coercive operator** (Banach's fixed point theorem for
`x ↦ -K⁻¹ (N x)`): if `m ‖x‖² ≤ ⟪x, K x⟫`, `N` is `L`-Lipschitz on the closed ball of radius `R`
with `0 ≤ L < m`, and `‖N 0‖ ≤ (m - L) R`, then `K b + N b = 0` has exactly one solution `b` in
that ball. -/
theorem existsUnique_apply_add_eq_zero_of_coercive [CompleteSpace E] {K : E →L[ℝ] E}
    {N : E → E} {m L R : ℝ} (hK : ∀ x, m * ‖x‖ ^ 2 ≤ ⟪x, K x⟫) (hL : 0 ≤ L) (hLm : L < m)
    (hN : ∀ x ∈ closedBall (0 : E) R, ∀ y ∈ closedBall (0 : E) R, ‖N x - N y‖ ≤ L * ‖x - y‖)
    (hN0 : ‖N 0‖ ≤ (m - L) * R) :
    ∃! b, b ∈ closedBall (0 : E) R ∧ K b + N b = 0 := by
  have hm : 0 < m := hL.trans_lt hLm
  have hmL : 0 < m - L := sub_pos.2 hLm
  have hR : 0 ≤ R := by nlinarith [norm_nonneg (N 0)]
  choose S hS using surjective_of_coercive hm hK
  have hSnorm (y : E) : ‖S y‖ ≤ m⁻¹ * ‖y‖ := by
    have h := mul_norm_le_norm_apply_of_coercive hK (S y)
    rw [hS] at h
    rw [inv_mul_eq_div, le_div_iff₀ hm]
    linarith
  have hSsub (y z : E) : ‖S y - S z‖ ≤ m⁻¹ * ‖y - z‖ := by
    have h := mul_norm_le_norm_apply_of_coercive hK (S y - S z)
    rw [map_sub, hS, hS] at h
    rw [inv_mul_eq_div, le_div_iff₀ hm]
    linarith
  have hinj (x y : E) (h : K x = K y) : x = y := by
    have h' := mul_norm_le_norm_apply_of_coercive hK (x - y)
    rw [map_sub, h, sub_self, norm_zero] at h'
    have : ‖x - y‖ ≤ 0 := by nlinarith [norm_nonneg (x - y)]
    exact sub_eq_zero.1 (norm_le_zero_iff.1 this)
  have hfix (x : E) : S (-N x) = x ↔ K x + N x = 0 := by
    constructor
    · intro h
      have h' := hS (-N x)
      rw [h] at h'
      rw [h', neg_add_cancel]
    · intro h
      exact hinj _ _ (by rw [hS]; exact (eq_neg_of_add_eq_zero_left h).symm)
  have hθ0 : 0 ≤ m⁻¹ * L := mul_nonneg (inv_nonneg.2 hm.le) hL
  have hθ1 : m⁻¹ * L < 1 := by rwa [inv_mul_lt_iff₀ hm, mul_one]
  have hlip : ∀ x ∈ closedBall (0 : E) R, ∀ y ∈ closedBall (0 : E) R,
      ‖S (-N x) - S (-N y)‖ ≤ m⁻¹ * L * ‖x - y‖ := by
    intro x hx y hy
    calc ‖S (-N x) - S (-N y)‖ ≤ m⁻¹ * ‖-N x - -N y‖ := hSsub _ _
      _ = m⁻¹ * ‖N x - N y‖ := by rw [neg_sub_neg, norm_sub_rev]
      _ ≤ m⁻¹ * (L * ‖x - y‖) := mul_le_mul_of_nonneg_left (hN x hx y hy) (by positivity)
      _ = m⁻¹ * L * ‖x - y‖ := by ring
  have h0 : (0 : E) ∈ closedBall (0 : E) R := mem_closedBall_self hR
  have hmaps : ∀ x ∈ closedBall (0 : E) R, S (-N x) ∈ closedBall (0 : E) R := by
    intro x hx
    have hx' : ‖x‖ ≤ R := mem_closedBall_zero_iff.1 hx
    rw [mem_closedBall_zero_iff]
    calc ‖S (-N x)‖ = ‖(S (-N x) - S (-N 0)) + S (-N 0)‖ := by rw [sub_add_cancel]
      _ ≤ ‖S (-N x) - S (-N 0)‖ + ‖S (-N 0)‖ := norm_add_le _ _
      _ ≤ m⁻¹ * L * ‖x - 0‖ + m⁻¹ * ‖-N 0‖ := add_le_add (hlip x hx 0 h0) (hSnorm _)
      _ ≤ m⁻¹ * L * R + m⁻¹ * ((m - L) * R) := by
          rw [sub_zero, norm_neg]
          exact add_le_add (mul_le_mul_of_nonneg_left hx' hθ0)
            (mul_le_mul_of_nonneg_left hN0 (by positivity))
      _ = R := by field_simp; ring
  obtain ⟨b, hb, hTb, huniq, -⟩ := exists_unique_fixedPoint_closedBall hR hθ0 hθ1 hmaps hlip
  exact ⟨b, ⟨hb, (hfix b).1 hTb⟩, fun b' hb' => huniq b' hb'.1 ((hfix b').2 hb'.2)⟩

/-- **Strong monotonicity of a coercive operator plus a Lipschitz map**: if
`m ‖z‖² ≤ ⟪z, K z⟫` for every `z` and `‖N x - N y‖ ≤ L ‖x - y‖`, then
`(m - L) ‖x - y‖² ≤ ⟪(K x + N x) - (K y + N y), x - y⟫`. -/
theorem sub_mul_norm_sub_sq_le_inner_of_coercive {K : E →L[ℝ] E} {N : E → E} {m L : ℝ}
    {x y : E} (hK : ∀ z, m * ‖z‖ ^ 2 ≤ ⟪z, K z⟫) (hN : ‖N x - N y‖ ≤ L * ‖x - y‖) :
    (m - L) * ‖x - y‖ ^ 2 ≤ ⟪K x + N x - (K y + N y), x - y⟫ := by
  have h1 := hK (x - y)
  rw [real_inner_comm] at h1
  have h2 : -(L * ‖x - y‖ ^ 2) ≤ ⟪N x - N y, x - y⟫ := by
    calc -(L * ‖x - y‖ ^ 2) = -(L * ‖x - y‖ * ‖x - y‖) := by ring
      _ ≤ -(‖N x - N y‖ * ‖x - y‖) :=
          neg_le_neg (mul_le_mul_of_nonneg_right hN (norm_nonneg _))
      _ ≤ ⟪N x - N y, x - y⟫ := (abs_le.1 (abs_real_inner_le_norm _ _)).1
  have h3 : ⟪K x + N x - (K y + N y), x - y⟫ = ⟪K (x - y), x - y⟫ + ⟪N x - N y, x - y⟫ := by
    rw [← inner_add_left, map_sub]
    congr 1
    abel
  rw [h3]
  linarith

end ContinuousLinearMap

/-- **Quadratic growth from a strongly monotone gradient**: if `A` has gradient `G x` at every
point `x` of a set `s` star-shaped about `b`, and `μ ‖x - b‖² ≤ ⟪G x, x - b⟫` on `s`, then
`A b + μ / 2 ‖c - b‖² ≤ A c` for every `c ∈ s`. (Along the segment from `b` to `c`, the
derivative of `t ↦ A (b + t (c - b)) - μ t² ‖c - b‖² / 2` is nonnegative.) -/
theorem StarConvex.add_mul_norm_sub_sq_le_of_hasGradientAt [CompleteSpace E] {s : Set E}
    {A : E → ℝ}
    {G : E → E} {b c : E} {μ : ℝ} (hs : StarConvex ℝ b s) (hc : c ∈ s)
    (hA : ∀ x ∈ s, HasGradientAt A (G x) x) (hG : ∀ x ∈ s, μ * ‖x - b‖ ^ 2 ≤ ⟪G x, x - b⟫) :
    A b + μ / 2 * ‖c - b‖ ^ 2 ≤ A c := by
  have hmem : ∀ t ∈ Icc (0 : ℝ) 1, b + t • (c - b) ∈ s := by
    intro t ht
    have h := hs hc (sub_nonneg.2 ht.2) ht.1 (sub_add_cancel 1 t)
    convert h using 1
    rw [smul_sub, sub_smul, one_smul]
    abel
  have hline (t : ℝ) : HasDerivAt (fun t : ℝ => b + t • (c - b)) (c - b) t := by
    simpa using ((hasDerivAt_id t).smul_const (c - b)).const_add b
  have hφ : ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivAt (fun t : ℝ => A (b + t • (c - b)) - μ / 2 * ‖c - b‖ ^ 2 * t ^ 2)
        (⟪G (b + t • (c - b)), c - b⟫ - μ * ‖c - b‖ ^ 2 * t) t := by
    intro t ht
    have h1 := (hA _ (hmem t ht)).hasFDerivAt.comp_hasDerivAt t (hline t)
    have h2 := (hasDerivAt_pow 2 t).const_mul (μ / 2 * ‖c - b‖ ^ 2)
    refine (h1.sub h2).congr_deriv ?_
    simp only [InnerProductSpace.toDual_apply_apply, Nat.cast_ofNat]
    ring
  have hmono : MonotoneOn (fun t : ℝ => A (b + t • (c - b)) - μ / 2 * ‖c - b‖ ^ 2 * t ^ 2)
      (Icc 0 1) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 1)
      (f' := fun t => ⟪G (b + t • (c - b)), c - b⟫ - μ * ‖c - b‖ ^ 2 * t)
      (fun t ht => (hφ t ht).continuousAt.continuousWithinAt) (fun t ht => ?_) (fun t ht => ?_)
    · rw [interior_Icc] at ht
      exact (hφ t (Ioo_subset_Icc_self ht)).hasDerivWithinAt
    · rw [interior_Icc] at ht
      have hx := hG _ (hmem t (Ioo_subset_Icc_self ht))
      rw [add_sub_cancel_left, real_inner_smul_right, norm_smul, Real.norm_of_nonneg ht.1.le,
        mul_pow] at hx
      have ht0 := ht.1
      change 0 ≤ ⟪G (b + t • (c - b)), c - b⟫ - μ * ‖c - b‖ ^ 2 * t
      nlinarith
  have h : A (b + (0 : ℝ) • (c - b)) - μ / 2 * ‖c - b‖ ^ 2 * 0 ^ 2 ≤
      A (b + (1 : ℝ) • (c - b)) - μ / 2 * ‖c - b‖ ^ 2 * 1 ^ 2 :=
    hmono ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ zero_le_one
  rw [_root_.zero_smul, add_zero, one_smul, add_sub_cancel] at h
  norm_num at h
  linarith

namespace ContinuousLinearMap

/-- **A zero of a coercive operator plus a Lipschitz map is a quadratic minimum of the
action**: if `m ‖x‖² ≤ ⟪x, K x⟫`, `N` is `L`-Lipschitz on the closed ball of radius `R`, `A` has
gradient `K x + N x` at every point of the ball, and `K b + N b = 0` with `b` in the ball, then
`A b + (m - L) / 2 ‖c - b‖² ≤ A c` for every `c` in the ball. -/
theorem add_mul_norm_sub_sq_le_of_coercive [CompleteSpace E] {K : E →L[ℝ] E} {N : E → E} {A : E → ℝ}
    {m L R : ℝ} {b c : E} (hK : ∀ x, m * ‖x‖ ^ 2 ≤ ⟪x, K x⟫)
    (hN : ∀ x ∈ closedBall (0 : E) R, ∀ y ∈ closedBall (0 : E) R, ‖N x - N y‖ ≤ L * ‖x - y‖)
    (hA : ∀ x ∈ closedBall (0 : E) R, HasGradientAt A (K x + N x) x)
    (hb : b ∈ closedBall (0 : E) R) (hb0 : K b + N b = 0) (hc : c ∈ closedBall (0 : E) R) :
    A b + (m - L) / 2 * ‖c - b‖ ^ 2 ≤ A c :=
  ((convex_closedBall 0 R).starConvex hb).add_mul_norm_sub_sq_le_of_hasGradientAt hc hA
    fun x hx => by
      have h := sub_mul_norm_sub_sq_le_inner_of_coercive hK (hN x hx b hb)
      rwa [hb0, sub_zero] at h

/-- **A-priori bound for zeros of a coercive operator plus a Lipschitz map**: if
`m ‖x‖² ≤ ⟪x, K x⟫`, `‖N b - N 0‖ ≤ L ‖b‖` and `K b + N b = 0`, then
`(m - L) ‖b‖ ≤ ‖N 0‖`. -/
theorem sub_mul_norm_le_norm_of_apply_add_eq_zero {K : E →L[ℝ] E} {N : E → E} {m L : ℝ} {b : E}
    (hK : ∀ x, m * ‖x‖ ^ 2 ≤ ⟪x, K x⟫) (hN : ‖N b - N 0‖ ≤ L * ‖b‖) (hb : K b + N b = 0) :
    (m - L) * ‖b‖ ≤ ‖N 0‖ := by
  have h := mul_norm_le_norm_apply_of_coercive hK b
  have hKb : K b = -(N b - N 0) - N 0 := by
    rw [eq_neg_of_add_eq_zero_left hb]
    abel
  have h' : ‖K b‖ ≤ ‖N b - N 0‖ + ‖N 0‖ := by
    rw [hKb]
    exact (norm_sub_le _ _).trans_eq (by rw [norm_neg])
  linarith

/-- **Coercive operator, source and small nonlinearity: existence and uniqueness** (the
contraction lemma of the large-field critical point). If `m ‖x‖² ≤ ⟪x, K x⟫`, `N 0 = 0`,
`N` is `L`-Lipschitz on the closed ball of radius `R`, `2 L ≤ m` and `2 ‖f‖ ≤ m R`, then
`K b + f + N b = 0` has exactly one solution in that ball. With `‖f‖ ≤ s` this applies to the
radius `R = 2 m⁻¹ s`, for a Lipschitz constant `L = L_N R` as soon as `m⁻¹ L_N R ≤ 1 / 2`. -/
theorem existsUnique_apply_add_add_eq_zero_of_coercive [CompleteSpace E] {K : E →L[ℝ] E}
    {N : E → E} {f : E} {m L R : ℝ} (hm : 0 < m) (hK : ∀ x, m * ‖x‖ ^ 2 ≤ ⟪x, K x⟫)
    (hL : 0 ≤ L) (hN0 : N 0 = 0)
    (hN : ∀ x ∈ closedBall (0 : E) R, ∀ y ∈ closedBall (0 : E) R, ‖N x - N y‖ ≤ L * ‖x - y‖)
    (hsmall : 2 * L ≤ m) (hf : 2 * ‖f‖ ≤ m * R) :
    ∃! b, b ∈ closedBall (0 : E) R ∧ K b + f + N b = 0 := by
  have hR : 0 ≤ R := by nlinarith [norm_nonneg f]
  have h := existsUnique_apply_add_eq_zero_of_coercive (N := fun x => f + N x) hK hL
    (by linarith) (fun x hx y hy => by rw [add_sub_add_left_eq_sub]; exact hN x hx y hy)
    (by rw [hN0, add_zero]; nlinarith)
  simpa only [add_assoc] using h

/-- **Coercive operator, source and small nonlinearity: strict minimum**. If
`m ‖x‖² ≤ ⟪x, K x⟫`, `N` is `L`-Lipschitz on the closed ball of radius `R` with `2 L ≤ m`, `A`
has gradient `K x + f + N x` at every point of the ball and `K b + f + N b = 0` with `b` in the
ball, then `A b + m / 4 ‖c - b‖² ≤ A c` for every `c` in the ball. -/
theorem add_div_four_mul_norm_sub_sq_le_of_coercive [CompleteSpace E] {K : E →L[ℝ] E}
    {N : E → E} {f : E} {A : E → ℝ} {m L R : ℝ} {b c : E} (hK : ∀ x, m * ‖x‖ ^ 2 ≤ ⟪x, K x⟫)
    (hN : ∀ x ∈ closedBall (0 : E) R, ∀ y ∈ closedBall (0 : E) R, ‖N x - N y‖ ≤ L * ‖x - y‖)
    (hsmall : 2 * L ≤ m) (hA : ∀ x ∈ closedBall (0 : E) R, HasGradientAt A (K x + f + N x) x)
    (hb : b ∈ closedBall (0 : E) R) (hb0 : K b + f + N b = 0) (hc : c ∈ closedBall (0 : E) R) :
    A b + m / 4 * ‖c - b‖ ^ 2 ≤ A c := by
  have h := add_mul_norm_sub_sq_le_of_coercive (N := fun x => f + N x) (A := A) hK
    (fun x hx y hy => by rw [add_sub_add_left_eq_sub]; exact hN x hx y hy)
    (fun x hx => by simpa only [add_assoc] using hA x hx) hb
    (by simpa only [add_assoc] using hb0) hc
  nlinarith [sq_nonneg ‖c - b‖]

/-- **A-priori reduction on a wide ball** (zeros in the wide ball lie in the small ball): if
`m ‖x‖² ≤ ⟪x, K x⟫` with `m > 0`, `N 0 = 0`, `N` is `L`-Lipschitz on the closed ball of radius
`r` with `2 L ≤ m`, and `K b + f + N b = 0` with `‖b‖ ≤ r`, then `‖b‖ ≤ 2 ‖f‖ / m`. -/
theorem norm_le_of_apply_add_add_eq_zero_of_coercive {K : E →L[ℝ] E} {N : E → E} {f b : E}
    {m L r : ℝ} (hm : 0 < m) (hK : ∀ x, m * ‖x‖ ^ 2 ≤ ⟪x, K x⟫) (hN0 : N 0 = 0)
    (hN : ∀ x ∈ closedBall (0 : E) r, ∀ y ∈ closedBall (0 : E) r, ‖N x - N y‖ ≤ L * ‖x - y‖)
    (hsmall : 2 * L ≤ m) (hb : b ∈ closedBall (0 : E) r) (hb0 : K b + f + N b = 0) :
    ‖b‖ ≤ 2 * ‖f‖ / m := by
  have h0 : (0 : E) ∈ closedBall (0 : E) r :=
    mem_closedBall_self ((norm_nonneg b).trans (mem_closedBall_zero_iff.1 hb))
  have h := sub_mul_norm_le_norm_of_apply_add_eq_zero (N := fun x => f + N x) (b := b) hK
    (by rw [add_sub_add_left_eq_sub]; simpa using hN b hb 0 h0)
    (by simpa only [add_assoc] using hb0)
  rw [hN0, add_zero] at h
  rw [le_div_iff₀ hm]
  nlinarith [norm_nonneg b]

/-- **Wide-ball critical point of a coercive action** (a-priori reduction): let
`m ‖x‖² ≤ ⟪x, K x⟫` with `m > 0`, `N 0 = 0`, `N` `L`-Lipschitz on the wide closed ball of radius
`r` with `0 ≤ L` and `2 L ≤ m`, `2 ‖f‖ / m ≤ r`, and let `A` have gradient `K x + f + N x` on
the wide ball. Then there is a zero `b⋆` of `K + f + N` with `‖b⋆‖ ≤ 2 ‖f‖ / m`; it is the only
zero in the wide ball; and `A b⋆ + m / 4 ‖b - b⋆‖² ≤ A b` on the wide ball (a strict minimum). -/
theorem exists_unique_zero_add_div_four_mul_norm_sub_sq_le_of_coercive [CompleteSpace E]
    {K : E →L[ℝ] E} {N : E → E} {f : E} {A : E → ℝ} {m L r : ℝ} (hm : 0 < m)
    (hK : ∀ x, m * ‖x‖ ^ 2 ≤ ⟪x, K x⟫) (hL : 0 ≤ L) (hN0 : N 0 = 0)
    (hN : ∀ x ∈ closedBall (0 : E) r, ∀ y ∈ closedBall (0 : E) r, ‖N x - N y‖ ≤ L * ‖x - y‖)
    (hsmall : 2 * L ≤ m) (hr : 2 * ‖f‖ / m ≤ r)
    (hA : ∀ x ∈ closedBall (0 : E) r, HasGradientAt A (K x + f + N x) x) :
    ∃ b₀ ∈ closedBall (0 : E) (2 * ‖f‖ / m), K b₀ + f + N b₀ = 0 ∧
      (∀ b ∈ closedBall (0 : E) r, K b + f + N b = 0 → b = b₀) ∧
      ∀ b ∈ closedBall (0 : E) r, A b₀ + m / 4 * ‖b - b₀‖ ^ 2 ≤ A b := by
  have hsub : closedBall (0 : E) (2 * ‖f‖ / m) ⊆ closedBall (0 : E) r :=
    closedBall_subset_closedBall hr
  obtain ⟨b₀, ⟨hb₀, hb₀0⟩, huniq⟩ := existsUnique_apply_add_add_eq_zero_of_coercive hm hK hL hN0
    (fun x hx y hy => hN x (hsub hx) y (hsub hy)) hsmall (by rw [mul_div_cancel₀ _ hm.ne'])
  refine ⟨b₀, hb₀, hb₀0, fun b hb hb0 => huniq b ⟨?_, hb0⟩, fun b hb =>
    add_div_four_mul_norm_sub_sq_le_of_coercive hK hN hsmall hA (hsub hb₀) hb₀0 hb⟩
  exact mem_closedBall_zero_iff.2
    (norm_le_of_apply_add_add_eq_zero_of_coercive hm hK hN0 hN hsmall hb hb0)

/-! ### Complex coercive operators and complexifications -/

section Complex

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]

/-- **A complex operator with coercive real part is invertible**: if `m ‖z‖² ≤ re ⟪z, K z⟫` for
every `z`, `m > 0`, on a complex Hilbert space, then `K` has a two-sided continuous inverse of
norm at most `m⁻¹` (Lax–Milgram for the underlying real Hilbert space,
`InnerProductSpace.complexToReal`, `surjective_of_coercive`). -/
theorem exists_inverse_of_re_inner_coercive [CompleteSpace F] {K : F →L[ℂ] F} {m : ℝ}
    (hm : 0 < m) (hK : ∀ z, m * ‖z‖ ^ 2 ≤ RCLike.re (inner ℂ z (K z))) :
    ∃ Kinv : F →L[ℂ] F, (∀ x, K (Kinv x) = x) ∧ (∀ x, Kinv (K x) = x) ∧ ‖Kinv‖ ≤ m⁻¹ := by
  let _ : InnerProductSpace ℝ F := InnerProductSpace.complexToReal
  have hKr : ∀ z, m * ‖z‖ ^ 2 ≤ ⟪z, (K.restrictScalars ℝ) z⟫ := fun z ↦ hK z
  have hlow := mul_norm_le_norm_apply_of_coercive hKr
  have hinj : Function.Injective K := fun x y hxy ↦ by
    have h := hlow (x - y)
    rw [coe_restrictScalars', map_sub, hxy, sub_self, norm_zero] at h
    exact sub_eq_zero.1 (norm_le_zero_iff.1 (nonpos_of_mul_nonpos_right h hm))
  have hsurj : Function.Surjective K := surjective_of_coercive hm hKr
  let e := ContinuousLinearEquiv.ofBijective K (LinearMap.ker_eq_bot.2 hinj)
    (LinearMap.range_eq_top.2 hsurj)
  refine ⟨e.symm.toContinuousLinearMap, fun x ↦ e.apply_symm_apply x,
    fun x ↦ e.symm_apply_apply x, opNorm_le_bound _ (inv_nonneg.2 hm.le) fun y ↦ ?_⟩
  have h := hlow (e.symm y)
  rw [coe_restrictScalars'] at h
  change m * ‖e.symm y‖ ≤ ‖e (e.symm y)‖ at h
  rw [e.apply_symm_apply] at h
  rw [ContinuousLinearEquiv.coe_coe, inv_mul_eq_div, le_div_iff₀ hm, mul_comm]
  exact h

/-- **The complexification of a coercive operator is coercive, with the same constant**: let
`ι : E → F` carry a real inner product space into a complex one with `⟪ι a, ι b⟫ = ⟪a, b⟫` and
`F = ι E + i ι E`, and let `K (ι x) = ι (K_ℝ x)`. If `m ‖x‖² ≤ ⟪x, K_ℝ x⟫` on `E`, then
`m ‖z‖² ≤ re ⟪z, K z⟫` on `F`: for `z = ι x + i ι y`, `‖z‖² = ‖x‖² + ‖y‖²` and
`re ⟪z, K z⟫ = ⟪x, K_ℝ x⟫ + ⟪y, K_ℝ y⟫`. -/
theorem mul_norm_sq_le_re_inner_of_complexification {ι : E → F}
    (hι : ∀ a b, inner ℂ (ι a) (ι b) = ((⟪a, b⟫ : ℝ) : ℂ))
    (hspan : ∀ z, ∃ x y, z = ι x + Complex.I • ι y)
    {K : F →L[ℂ] F} {Kℝ : E → E} (hKι : ∀ x, K (ι x) = ι (Kℝ x)) {m : ℝ}
    (hK : ∀ x, m * ‖x‖ ^ 2 ≤ ⟪x, Kℝ x⟫) (z : F) : m * ‖z‖ ^ 2 ≤ RCLike.re (inner ℂ z (K z)) := by
  have hre : ∀ a b c d, RCLike.re (inner ℂ (ι a + Complex.I • ι b) (ι c + Complex.I • ι d)) =
      ⟪a, c⟫ + ⟪b, d⟫ := fun a b c d ↦ by
    simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right, hι,
      Complex.conj_I, RCLike.re_to_complex, Complex.add_re, Complex.mul_re, Complex.neg_re,
      Complex.neg_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.mul_im, Complex.add_im]
    ring
  obtain ⟨x, y, rfl⟩ := hspan z
  have hz : ‖ι x + Complex.I • ι y‖ ^ 2 = ‖x‖ ^ 2 + ‖y‖ ^ 2 := by
    rw [@norm_sq_eq_re_inner ℂ, hre, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
  rw [map_add, map_smul, hKι, hKι, hre, hz, mul_add]
  exact add_le_add (hK x) (hK y)

/-- **The complexification hypotheses are satisfiable**: `ι = ofReal : ℝ → ℂ`, with left inverse
`re`, has `⟪ι a, ι b⟫ = ⟪a, b⟫` and `ℂ = ι ℝ + i ι ℝ`. -/
theorem _root_.Complex.ofRealCLM_complexification :
    (∀ a b : ℝ, inner ℂ (Complex.ofRealCLM a) (Complex.ofRealCLM b) = ((⟪a, b⟫ : ℝ) : ℂ)) ∧
      (∀ z : ℂ, ∃ x y : ℝ, z = Complex.ofRealCLM x + Complex.I • Complex.ofRealCLM y) ∧
      ∀ x : ℝ, Complex.reCLM (Complex.ofRealCLM x) = x := by
  refine ⟨fun a b ↦ ?_, fun z ↦ ⟨z.re, z.im, ?_⟩, fun x ↦ by simp⟩
  · rw [Complex.ofRealCLM_apply, Complex.ofRealCLM_apply, RCLike.inner_apply, RCLike.inner_apply,
      Complex.conj_ofReal, conj_trivial, Complex.ofReal_mul]
  · rw [Complex.ofRealCLM_apply, Complex.ofRealCLM_apply, smul_eq_mul, mul_comm]
    exact (Complex.re_add_im z).symm

end Complex

end ContinuousLinearMap

namespace PiLp

variable {ι : Type*} [Fintype ι] {β : ι → Type*} [∀ i, SeminormedAddCommGroup (β i)]

/-- **Square-sum norm against coordinate bounds**: if every coordinate of `x : PiLp 2 β` has
norm at most `C`, then `‖x‖ ≤ √(card ι) C`. -/
theorem norm_le_sqrt_card_mul {x : PiLp 2 β} {C : ℝ} (h : ∀ i, ‖x i‖ ≤ C) :
    ‖x‖ ≤ √(Fintype.card ι) * C := by
  rcases isEmpty_or_nonempty ι with hι | ⟨⟨i⟩⟩
  · rw [norm_eq_of_L2]
    simp
  · have hC : 0 ≤ C := (norm_nonneg _).trans (h i)
    rw [norm_eq_of_L2, ← Real.sqrt_sq hC, ← Real.sqrt_mul (Nat.cast_nonneg _)]
    gcongr
    calc ∑ j, ‖x j‖ ^ 2 ≤ ∑ _j : ι, C ^ 2 :=
          Finset.sum_le_sum fun j _ => pow_le_pow_left₀ (norm_nonneg _) (h j) 2
      _ = Fintype.card ι * C ^ 2 := by simp

/-- The sup norm of a vector of `PiLp p β` is at most its `L^p` norm. -/
theorem norm_ofLp_le {p : ENNReal} [Fact (1 ≤ p)] (x : PiLp p β) : ‖WithLp.ofLp x‖ ≤ ‖x‖ :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg x)).2 fun i => norm_apply_le x i

/-- The square-sum norm of a vector of `PiLp 2 β` is at most `√(card ι)` times its sup norm. -/
theorem norm_le_sqrt_card_mul_norm_ofLp (x : PiLp 2 β) :
    ‖x‖ ≤ √(Fintype.card ι) * ‖WithLp.ofLp x‖ :=
  norm_le_sqrt_card_mul fun i => norm_le_pi_norm (WithLp.ofLp x) i

/-- **Sup-norm Lipschitz bounds give square-sum Lipschitz bounds**: if
`‖N x - N y‖_∞ ≤ C ‖x - y‖_∞` whenever `‖x‖_∞, ‖y‖_∞ ≤ r`, then
`‖N x - N y‖ ≤ √(card ι) C ‖x - y‖` whenever `‖x‖, ‖y‖ ≤ r` in the square-sum norm. -/
theorem norm_sub_le_of_norm_ofLp_sub_le {γ : ι → Type*} [∀ i, SeminormedAddCommGroup (γ i)]
    {N : PiLp 2 β → PiLp 2 γ} {C r : ℝ} (hC : 0 ≤ C)
    (hN : ∀ x y : PiLp 2 β, ‖WithLp.ofLp x‖ ≤ r → ‖WithLp.ofLp y‖ ≤ r →
      ‖WithLp.ofLp (N x - N y)‖ ≤ C * ‖WithLp.ofLp (x - y)‖)
    {x y : PiLp 2 β} (hx : ‖x‖ ≤ r) (hy : ‖y‖ ≤ r) :
    ‖N x - N y‖ ≤ √(Fintype.card ι) * C * ‖x - y‖ := by
  calc ‖N x - N y‖ ≤ √(Fintype.card ι) * ‖WithLp.ofLp (N x - N y)‖ :=
        norm_le_sqrt_card_mul_norm_ofLp _
    _ ≤ √(Fintype.card ι) * (C * ‖WithLp.ofLp (x - y)‖) := by
        gcongr
        exact hN x y ((norm_ofLp_le x).trans hx) ((norm_ofLp_le y).trans hy)
    _ ≤ √(Fintype.card ι) * (C * ‖x - y‖) := by
        gcongr
        exact norm_ofLp_le _
    _ = √(Fintype.card ι) * C * ‖x - y‖ := by ring

end PiLp
