/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.Analytic.Contraction
public import GibbsMeasure.Mathlib.Analysis.InnerProductSpace.CoercivePerturbation
public import GibbsMeasure.Mathlib.Analysis.CStarAlgebra.UnitaryTelescoping

/-!
# The core minimizer of the large-field operation and the `M⁷` core bound

T. Bałaban, CMP 122 (1989) 175, p. 194, states that the minimizer `V_Λ` of the action on a
large-field box `Λ` (side at most `D = 100 M`) has `‖V_Λ(∂p') - 1‖ < B₅ M⁵ ε`. The proof in
CMP 122 (1989) 355, pp. 358–359, inserts the pointwise current bound `‖f‖_∞ ≤ C_J ε` into the
`ℓ²` bound `‖K⁻¹‖ ≤ K_M = 2 d D⁵ / γ₀` without the conversion factor `√(card bonds) ≤ 8 D²`;
that inference is false at norm level (RS8 §2.2). With the factor the field is `O(D⁷ ε)` and the
bound is `M⁷` (RS4 Theorem 3, RS8 (1.1)). This file proves the abstract form of RS4 Theorem 3
with the wide-ball reduction of RS8 Theorem 3.1, and the holomorphy clause on a complex Banach
space (`exists_analyticOnNhd_apply_add_add_eq_zero`).

* `exists_coreCritical_of_coercive` (RS4 Lemma 3, (3.13c)–(3.13d); RS8 Theorem 3.1): on
  `E = PiLp 2 β` (a finite product of real Hilbert spaces with the square-sum norm), let
  `m ‖x‖² ≤ ⟪x, K x⟫` with `m = γ₀ / (2 d D⁵)`, `‖f‖ ≤ F`, `N 0 = 0`, `N` `C_N r`-Lipschitz on
  the wide closed ball of radius `r`, `K_M C_N r ≤ 1 / 2` with `K_M = 2 d D⁵ / γ₀`, and
  `R = 2 K_M F ≤ r`; let `A` have gradient `K x + f + N x` on the wide ball. Then there is a zero
  `b` of `K + f + N` in the ball of radius `R`; it is the only zero in the wide ball; it satisfies
  `A b + γ₀ / (8 d D⁵) ‖c - b‖² ≤ A c` on the wide ball (a strict minimum); and `‖b i‖ ≤ R` for
  every coordinate. RS4 Theorem 3 is the case `r = R`.
* `exists_coreCritical_of_coercive_of_norm_apply_le` (RS4 (3.10)–(3.13a)): the same with the
  pointwise source bound `‖f i‖ ≤ C_J ε` and at most `64 D⁴` coordinates
  (`four_mul_add_one_pow_four_le`, RS4 (3.11)), so `F = 8 D² C_J ε`
  (`norm_le_eight_mul_sq_mul_of_card_le`, RS4 (3.12), RS8 `source_norm_two_le_of_pointwise`).
* `norm_sub_le_of_norm_ofLp_sub_le_of_card_le` (RS4 (3.13'')): a sup-norm Lipschitz bound with
  constant `C` gives the square-sum Lipschitz bound with constant `8 D² C`.
* `exists_coreCritical_of_coercive_of_ceiling` (research note rs100 (3.3)–(3.4)): the same at
  `R = 512 B₃² D⁷ ε / γ₀` from a sup-norm bound `C_N s` on `N` for `s ≤ r₀` and the explicit
  coupling ceilings `512 B₃² D⁷ ε ≤ γ₀ r₀`, `65536 C_N B₃² D¹⁴ ε ≤ γ₀²` (contraction `1 / 2`).
* `exists_analyticOnNhd_apply_add_add_eq_zero` (RS4 Theorem 3, holomorphy clause; rs100 §3.2):
  on a complex Banach space, with `‖K⁻¹‖ ≤ K_M`, `f` and `N` analytic in a parameter `p ∈ P` open,
  `N (0, p) = 0`, `N` `Λ`-Lipschitz on the ball of radius `R`, `K_M Λ ≤ 1 / 2`, `2 K_M ‖f‖ ≤ R`:
  the zero of `K b + f p + N (b, p)` in the ball is unique and analytic in `p`
  (`exists_analyticOnNhd_fixedPoint`).
* `exists_analyticOnNhd_coreCritical_of_complexification` (the real/complex identification, a
  reduction of the analytic-extension clause of CMP 122 (1989) 175, Proposition 1): for a real
  Hilbert chart space complexified by `ι` (`⟪ι a, ι b⟫ = ⟪a, b⟫`, `F = ι E + i ι E`) and complex
  data restricting to the real data at real parameters, the real coercivity `m ‖x‖² ≤ ⟪x, K_ℝ x⟫`
  gives `‖K⁻¹‖ ≤ m⁻¹` on `F` (`ContinuousLinearMap.mul_norm_sq_le_re_inner_of_complexification`,
  `ContinuousLinearMap.exists_inverse_of_re_inner_coercive`); the analytic zero at a real
  parameter is `ι` of the real zero, which is the strict minimum in the ball and real-analytic in
  the parameter.
* `norm_coreHolonomy_sub_one_le_pow_seven` (RS4 (3.13e), (3.13f), (3.2)): if the four transports
  of a plaquette are `exp (i xⱼ) vⱼ` with `‖xⱼ‖ ≤ R_ε = 512 B₃² D⁷ ε / γ₀` (`coreRadius_eq`),
  `D = 100 M`, `M ≥ 1`, and `‖v(∂p') - 1‖ ≤ C_av ε`, then `‖V(∂p') - 1‖ ≤ B₇ M⁷ ε` with
  `B₇ = C_av + 2048 · 100⁷ γ₀⁻¹ B₃²` (`add_four_mul_coreRadius_le`); at the consumer value
  `C_av = 3` (RS8 (1.1)) this is `norm_coreHolonomy_sub_one_le_pow_seven_of_three`.
* `norm_coreHolonomy_sub_one_le_pow_nine` (RS4 (3.18)): at the reference parameter
  `ε_ref = C_ext B₃ M² ε` the bound is `B₉ M⁹ ε` with `B₉ = C_ext B₃ B₇`.

The `M⁵` form needs the extra volume-free source bound `‖P₀ H* J‖₂ ≤ 4 B₃² ε` (RS4 (3.14), RS8
(1.2)); it is `exists_coreCritical_of_coercive` with `F = 4 B₃² ε`, and no `M⁵` statement is made
here without that hypothesis.

**Owed for the box** (register rows, none assumed here): the coercivity (3.8) from CMP 122 (1989)
355, (1.7)–(1.9) and the tree Poincaré inequality; the current bound (3.10); the nonlinear
estimate (3.13') from CMP 102 (1985) 277, Proposition 4; the reference regularity (3.1a)
(`referenceExtension_coarsePlaquette_le`, RS8 §4.1 with `BoxAverageCompatibility`); the
physical complexified box operators (complexified `H_{1,k,Z}`, `J_{k,Z}` and remainder, analytic
in the exterior data, restricting to the real ones), whose abstract identification with the real
critical point is `exists_analyticOnNhd_coreCritical_of_complexification`; that every critical
orbit of the regular component has a representative in one common wide chart (RS8 §3.2–3.3, box
critical tightening).
-/

@[expose] public section

open Metric
open scoped RealInnerProductSpace

namespace LatticeGauge.LargeField

/-- **Positive bonds of a box** (RS4 (3.11)): `4 (D + 1)⁴ ≤ 64 D⁴` for `D ≥ 1`. -/
theorem four_mul_add_one_pow_four_le {D : ℝ} (hD : 1 ≤ D) : 4 * (D + 1) ^ 4 ≤ 64 * D ^ 4 := by
  have h : D + 1 ≤ 2 * D := by linarith
  calc 4 * (D + 1) ^ 4 ≤ 4 * (2 * D) ^ 4 := by gcongr
    _ = 64 * D ^ 4 := by ring

/-- **The `ℓ²`/sup conversion factor of a box** (RS4 (3.12)): `n ≤ 64 D⁴` implies
`√n ≤ 8 D²`. -/
theorem sqrt_le_eight_mul_sq {n D : ℝ} (hn : n ≤ 64 * D ^ 4) : √n ≤ 8 * D ^ 2 := by
  rw [show (64 : ℝ) * D ^ 4 = (8 * D ^ 2) ^ 2 by ring] at hn
  exact (Real.sqrt_le_sqrt hn).trans_eq (Real.sqrt_sq (by positivity))

/-- **The radius of the core minimizer** (RS4 (3.13a), RS8 (2.10), (2.12)): for `d = 4` and
`C_J = 4 B₃²`, `2 K_M F_ε = 512 B₃² D⁷ ε / γ₀`, where `K_M = 2 d D⁵ / γ₀` and
`F_ε = 8 D² C_J ε`. -/
theorem coreRadius_eq (γ₀ D B₃ ε : ℝ) :
    2 * (2 * 4 * D ^ 5 / γ₀) * (8 * D ^ 2 * (4 * B₃ ^ 2) * ε) =
      512 * B₃ ^ 2 * D ^ 7 * ε / γ₀ := by
  ring

variable {ι : Type*} [Fintype ι]

section Norms

variable {β : ι → Type*} [∀ i, SeminormedAddCommGroup (β i)]

/-- **The source in square-sum norm** (RS4 (3.12), RS8 `source_norm_two_le_of_pointwise`): with at
most `64 D⁴` coordinates, each of norm at most `C`, the square-sum norm is at most `8 D² C`. -/
theorem norm_le_eight_mul_sq_mul_of_card_le {x : PiLp 2 β} {D C : ℝ}
    (hcard : (Fintype.card ι : ℝ) ≤ 64 * D ^ 4) (hC : 0 ≤ C) (hx : ∀ i, ‖x i‖ ≤ C) :
    ‖x‖ ≤ 8 * D ^ 2 * C :=
  (PiLp.norm_le_sqrt_card_mul hx).trans
    (mul_le_mul_of_nonneg_right (sqrt_le_eight_mul_sq hcard) hC)

/-- **The nonlinear estimate in square-sum norm** (RS4 (3.13'')): with at most `64 D⁴`
coordinates, if `‖N x - N y‖_∞ ≤ C ‖x - y‖_∞` on the sup-ball of radius `r`, then
`‖N x - N y‖ ≤ 8 D² C ‖x - y‖` on the square-sum ball of radius `r`. -/
theorem norm_sub_le_of_norm_ofLp_sub_le_of_card_le {γ : ι → Type*}
    [∀ i, SeminormedAddCommGroup (γ i)] {N : PiLp 2 β → PiLp 2 γ} {D C r : ℝ}
    (hcard : (Fintype.card ι : ℝ) ≤ 64 * D ^ 4) (hC : 0 ≤ C)
    (hN : ∀ x y : PiLp 2 β, ‖WithLp.ofLp x‖ ≤ r → ‖WithLp.ofLp y‖ ≤ r →
      ‖WithLp.ofLp (N x - N y)‖ ≤ C * ‖WithLp.ofLp (x - y)‖)
    {x y : PiLp 2 β} (hx : ‖x‖ ≤ r) (hy : ‖y‖ ≤ r) :
    ‖N x - N y‖ ≤ 8 * D ^ 2 * C * ‖x - y‖ :=
  (PiLp.norm_sub_le_of_norm_ofLp_sub_le hC hN hx hy).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (sqrt_le_eight_mul_sq hcard) hC)
      (norm_nonneg _))

end Norms

variable {β : ι → Type*} [∀ i, NormedAddCommGroup (β i)] [∀ i, InnerProductSpace ℝ (β i)]
  [∀ i, CompleteSpace (β i)]

/-- **RS4 Theorem 3 / RS8 Theorem 3.1, analytic core**: on a finite product of real Hilbert
spaces with the square-sum norm, let `γ₀ / (2 d D⁵) ‖x‖² ≤ ⟪x, K x⟫`, `‖f‖ ≤ F`, `N 0 = 0`,
`‖N x - N y‖ ≤ C_N r ‖x - y‖` on the wide closed ball of radius `r`, `K_M C_N r ≤ 1 / 2` with
`K_M = 2 d D⁵ / γ₀`, and `R = 2 K_M F ≤ r`; let `A` have gradient `K x + f + N x` on the wide
ball. Then `K b + f + N b = 0` has a solution `b` with `‖b‖ ≤ R`, it is the only solution in the
wide ball, `A b + γ₀ / (8 d D⁵) ‖c - b‖² ≤ A c` on the wide ball, and `‖b i‖ ≤ R` for every
`i`. -/
theorem exists_coreCritical_of_coercive {K : PiLp 2 β →L[ℝ] PiLp 2 β} {f : PiLp 2 β}
    {N : PiLp 2 β → PiLp 2 β} {A : PiLp 2 β → ℝ} {γ₀ d D F C_N R r : ℝ} (hγ₀ : 0 < γ₀)
    (hd : 0 < d) (hD : 0 < D) (hC_N : 0 ≤ C_N)
    (hK : ∀ x, γ₀ / (2 * d * D ^ 5) * ‖x‖ ^ 2 ≤ ⟪x, K x⟫) (hf : ‖f‖ ≤ F)
    (hR : R = 2 * (2 * d * D ^ 5 / γ₀) * F) (hRr : R ≤ r) (hN0 : N 0 = 0)
    (hN : ∀ x ∈ closedBall (0 : PiLp 2 β) r, ∀ y ∈ closedBall (0 : PiLp 2 β) r,
      ‖N x - N y‖ ≤ C_N * r * ‖x - y‖)
    (hsmall : 2 * d * D ^ 5 / γ₀ * (C_N * r) ≤ 1 / 2)
    (hA : ∀ x ∈ closedBall (0 : PiLp 2 β) r, HasGradientAt A (K x + f + N x) x) :
    ∃ b ∈ closedBall (0 : PiLp 2 β) R, K b + f + N b = 0 ∧
      (∀ b' ∈ closedBall (0 : PiLp 2 β) r, K b' + f + N b' = 0 → b' = b) ∧
      (∀ c ∈ closedBall (0 : PiLp 2 β) r, A b + γ₀ / (8 * d * D ^ 5) * ‖c - b‖ ^ 2 ≤ A c) ∧
      ∀ i, ‖b i‖ ≤ R := by
  set m := γ₀ / (2 * d * D ^ 5) with hm_def
  have hm : 0 < m := by positivity
  have hKM : 2 * d * D ^ 5 / γ₀ = m⁻¹ := (inv_div _ _).symm
  have hRF : 2 * ‖f‖ / m ≤ R := by
    rw [hR, hKM, div_eq_mul_inv, mul_right_comm]
    exact mul_le_mul_of_nonneg_left hf (mul_nonneg zero_le_two (inv_nonneg.2 hm.le))
  have hr0 : 0 ≤ r := (div_nonneg (by positivity) hm.le).trans (hRF.trans hRr)
  have hsmall' : 2 * (C_N * r) ≤ m := by
    rw [hKM, inv_mul_le_iff₀ hm] at hsmall
    linarith
  obtain ⟨b, hb, hb0, huniq, hmin⟩ :=
    ContinuousLinearMap.exists_unique_zero_add_div_four_mul_norm_sub_sq_le_of_coercive hm hK
      (mul_nonneg hC_N hr0) hN0 hN hsmall' (hRF.trans hRr) hA
  have hbR : ‖b‖ ≤ R := (mem_closedBall_zero_iff.1 hb).trans hRF
  have h4 : m / 4 = γ₀ / (8 * d * D ^ 5) := by
    rw [hm_def]
    field_simp
    ring
  refine ⟨b, mem_closedBall_zero_iff.2 hbR, hb0, huniq, fun c hc => ?_,
    fun i => (PiLp.norm_apply_le b i).trans hbR⟩
  rw [← h4]
  exact hmin c hc

/-- **RS4 Theorem 3, analytic core, from the pointwise current bound** (RS4 (3.10)–(3.13a)):
`exists_coreCritical_of_coercive` with at most `64 D⁴` coordinates and `‖f i‖ ≤ C_J ε` for every
`i`, so `‖f‖ ≤ F_ε = 8 D² C_J ε`, and the radius `R_ε = 2 K_M F_ε`. -/
theorem exists_coreCritical_of_coercive_of_norm_apply_le {K : PiLp 2 β →L[ℝ] PiLp 2 β}
    {f : PiLp 2 β} {N : PiLp 2 β → PiLp 2 β} {A : PiLp 2 β → ℝ} {γ₀ d D C_J C_N ε R r : ℝ}
    (hγ₀ : 0 < γ₀) (hd : 0 < d) (hD : 0 < D) (hC_J : 0 ≤ C_J) (hε : 0 ≤ ε) (hC_N : 0 ≤ C_N)
    (hK : ∀ x, γ₀ / (2 * d * D ^ 5) * ‖x‖ ^ 2 ≤ ⟪x, K x⟫)
    (hcard : (Fintype.card ι : ℝ) ≤ 64 * D ^ 4) (hf : ∀ i, ‖f i‖ ≤ C_J * ε)
    (hR : R = 2 * (2 * d * D ^ 5 / γ₀) * (8 * D ^ 2 * C_J * ε)) (hRr : R ≤ r) (hN0 : N 0 = 0)
    (hN : ∀ x ∈ closedBall (0 : PiLp 2 β) r, ∀ y ∈ closedBall (0 : PiLp 2 β) r,
      ‖N x - N y‖ ≤ C_N * r * ‖x - y‖)
    (hsmall : 2 * d * D ^ 5 / γ₀ * (C_N * r) ≤ 1 / 2)
    (hA : ∀ x ∈ closedBall (0 : PiLp 2 β) r, HasGradientAt A (K x + f + N x) x) :
    ∃ b ∈ closedBall (0 : PiLp 2 β) R, K b + f + N b = 0 ∧
      (∀ b' ∈ closedBall (0 : PiLp 2 β) r, K b' + f + N b' = 0 → b' = b) ∧
      (∀ c ∈ closedBall (0 : PiLp 2 β) r, A b + γ₀ / (8 * d * D ^ 5) * ‖c - b‖ ^ 2 ≤ A c) ∧
      ∀ i, ‖b i‖ ≤ R := by
  have hF : ‖f‖ ≤ 8 * D ^ 2 * C_J * ε := by
    rw [mul_assoc]
    exact norm_le_eight_mul_sq_mul_of_card_le hcard (mul_nonneg hC_J hε) hf
  exact exists_coreCritical_of_coercive hγ₀ hd hD hC_N hK hF hR hRr hN0 hN hsmall hA

/-- **RS4 Theorem 3 at the explicit coupling ceiling** (research note rs100 (3.3)–(3.4)): in
dimension `4`, with `γ₀ / (8 D⁵) ‖x‖² ≤ ⟪x, K x⟫`, at most `64 D⁴` coordinates,
`‖f i‖ ≤ 4 B₃² ε`, `N 0 = 0` and the sup-norm bound `‖N x - N y‖_∞ ≤ C_N s ‖x - y‖_∞` for
`‖x‖_∞, ‖y‖_∞ ≤ s ≤ r₀`, the two ceilings `512 B₃² D⁷ ε ≤ γ₀ r₀` and
`65536 C_N B₃² D¹⁴ ε ≤ γ₀²` (rs100: `ε ≤ γ₀ r₀ / (512 B₃² D⁷)`, `ε ≤ γ₀² / (65536 C_N B₃² D¹⁴)`,
the second void at `C_N = 0`) make `R = 512 B₃² D⁷ ε / γ₀` admissible and the iteration
`-K⁻¹ (f + N ·)` a `1 / 2`-contraction of its ball: `K b + f + N b = 0` has a solution with
`‖b‖ ≤ R`, the only one in that ball, `A b + γ₀ / (32 D⁵) ‖c - b‖² ≤ A c` there, and
`‖b i‖ ≤ R`. The sup-norm bound passes to the square-sum norm with the factor `8 D²`
(`norm_sub_le_of_norm_ofLp_sub_le_of_card_le`). The physical instances of the hypotheses are owed
(`BoxOperators`); the capture of every critical orbit in this ball is not concluded. -/
theorem exists_coreCritical_of_coercive_of_ceiling {K : PiLp 2 β →L[ℝ] PiLp 2 β}
    {f : PiLp 2 β} {N : PiLp 2 β → PiLp 2 β} {A : PiLp 2 β → ℝ} {γ₀ D B₃ C_N ε r₀ : ℝ}
    (hγ₀ : 0 < γ₀) (hD : 0 < D) (hε : 0 ≤ ε) (hC_N : 0 ≤ C_N)
    (hK : ∀ x, γ₀ / (8 * D ^ 5) * ‖x‖ ^ 2 ≤ ⟪x, K x⟫)
    (hcard : (Fintype.card ι : ℝ) ≤ 64 * D ^ 4) (hf : ∀ i, ‖f i‖ ≤ 4 * B₃ ^ 2 * ε)
    (hN0 : N 0 = 0)
    (hN : ∀ s ≤ r₀, ∀ x y : PiLp 2 β, ‖WithLp.ofLp x‖ ≤ s → ‖WithLp.ofLp y‖ ≤ s →
      ‖WithLp.ofLp (N x - N y)‖ ≤ C_N * s * ‖WithLp.ofLp (x - y)‖)
    (hr₀ : 512 * B₃ ^ 2 * D ^ 7 * ε ≤ γ₀ * r₀) (hceil : 65536 * C_N * B₃ ^ 2 * D ^ 14 * ε ≤ γ₀ ^ 2)
    (hA : ∀ x ∈ closedBall (0 : PiLp 2 β) (512 * B₃ ^ 2 * D ^ 7 * ε / γ₀),
      HasGradientAt A (K x + f + N x) x) :
    ∃ b ∈ closedBall (0 : PiLp 2 β) (512 * B₃ ^ 2 * D ^ 7 * ε / γ₀), K b + f + N b = 0 ∧
      (∀ b' ∈ closedBall (0 : PiLp 2 β) (512 * B₃ ^ 2 * D ^ 7 * ε / γ₀),
        K b' + f + N b' = 0 → b' = b) ∧
      (∀ c ∈ closedBall (0 : PiLp 2 β) (512 * B₃ ^ 2 * D ^ 7 * ε / γ₀),
        A b + γ₀ / (32 * D ^ 5) * ‖c - b‖ ^ 2 ≤ A c) ∧
      ∀ i, ‖b i‖ ≤ 512 * B₃ ^ 2 * D ^ 7 * ε / γ₀ := by
  have hR0 : 0 ≤ 512 * B₃ ^ 2 * D ^ 7 * ε / γ₀ := by positivity
  have hRr₀ : 512 * B₃ ^ 2 * D ^ 7 * ε / γ₀ ≤ r₀ := by
    rw [div_le_iff₀ hγ₀]
    linarith
  have hK' : ∀ x, γ₀ / (2 * 4 * D ^ 5) * ‖x‖ ^ 2 ≤ ⟪x, K x⟫ := fun x ↦ by
    have h := hK x
    rwa [show (8 : ℝ) * D ^ 5 = 2 * 4 * D ^ 5 by ring] at h
  have hN' : ∀ x ∈ closedBall (0 : PiLp 2 β) (512 * B₃ ^ 2 * D ^ 7 * ε / γ₀),
      ∀ y ∈ closedBall (0 : PiLp 2 β) (512 * B₃ ^ 2 * D ^ 7 * ε / γ₀),
      ‖N x - N y‖ ≤ 8 * D ^ 2 * C_N * (512 * B₃ ^ 2 * D ^ 7 * ε / γ₀) * ‖x - y‖ :=
    fun x hx y hy ↦ (norm_sub_le_of_norm_ofLp_sub_le_of_card_le hcard (mul_nonneg hC_N hR0)
      (hN _ hRr₀) (mem_closedBall_zero_iff.1 hx) (mem_closedBall_zero_iff.1 hy)).trans_eq
        (by ring)
  have hsmall : 2 * 4 * D ^ 5 / γ₀ * (8 * D ^ 2 * C_N * (512 * B₃ ^ 2 * D ^ 7 * ε / γ₀)) ≤
      1 / 2 := by
    have e : 2 * 4 * D ^ 5 / γ₀ * (8 * D ^ 2 * C_N * (512 * B₃ ^ 2 * D ^ 7 * ε / γ₀)) =
        32768 * C_N * B₃ ^ 2 * D ^ 14 * ε / γ₀ ^ 2 := by
      ring
    rw [e, div_le_iff₀ (by positivity)]
    linarith
  obtain ⟨b, hb, hb0, huniq, hmin, hi⟩ :=
    exists_coreCritical_of_coercive_of_norm_apply_le (d := 4) (C_J := 4 * B₃ ^ 2) hγ₀
      (by norm_num) hD (by positivity) hε (by positivity) hK' hcard hf
      (coreRadius_eq γ₀ D B₃ ε).symm le_rfl hN0 hN' hsmall hA
  refine ⟨b, hb, hb0, huniq, fun c hc ↦ ?_, hi⟩
  have h := hmin c hc
  rwa [show (8 : ℝ) * 4 * D ^ 5 = 32 * D ^ 5 by ring] at h

/-- **The `M⁷` constant** (RS4 (3.13f), RS8 (2.12)): with `D = 100 M`, `M ≥ 1` and the core
radius `R_ε = 512 B₃² D⁷ ε / γ₀`, `C_av ε + 4 R_ε ≤ B₇ M⁷ ε` for
`B₇ = C_av + 2048 · 100⁷ γ₀⁻¹ B₃²`. -/
theorem add_four_mul_coreRadius_le {C_av γ₀ B₃ M ε : ℝ} (hC_av : 0 ≤ C_av) (hM : 1 ≤ M)
    (hε : 0 ≤ ε) :
    C_av * ε + 4 * (512 * B₃ ^ 2 * (100 * M) ^ 7 * ε / γ₀) ≤
      (C_av + 2048 * 100 ^ 7 * γ₀⁻¹ * B₃ ^ 2) * M ^ 7 * ε := by
  have hM7 : 1 ≤ M ^ 7 := one_le_pow₀ hM
  have h := mul_le_mul_of_nonneg_left hM7 (mul_nonneg hC_av hε)
  have he : 4 * (512 * B₃ ^ 2 * (100 * M) ^ 7 * ε / γ₀) =
      2048 * 100 ^ 7 * γ₀⁻¹ * B₃ ^ 2 * M ^ 7 * ε := by ring
  rw [he]
  nlinarith

variable {A : Type*} [CStarAlgebra A]

/-- **Core regularity `M⁷`** (RS4 (3.13e), (3.13f), (3.2)): if the four transports of a plaquette
are `exp (i xⱼ) vⱼ` with `‖xⱼ‖ ≤ 512 B₃² (100 M)⁷ ε / γ₀`, `M ≥ 1`, and the reference plaquette
has `‖v₀ v₁ v₂⁻¹ v₃⁻¹ - 1‖ ≤ C_av ε`, then the plaquette is within `B₇ M⁷ ε` of `1`,
`B₇ = C_av + 2048 · 100⁷ γ₀⁻¹ B₃²`. -/
theorem norm_coreHolonomy_sub_one_le_pow_seven {x : Fin 4 → selfAdjoint A}
    {v : Fin 4 → unitary A} {C_av γ₀ B₃ M ε : ℝ} (hC_av : 0 ≤ C_av) (hM : 1 ≤ M) (hε : 0 ≤ ε)
    (hv : ‖((v 0 * v 1 * (v 2)⁻¹ * (v 3)⁻¹ : unitary A) : A) - 1‖ ≤ C_av * ε)
    (hx : ∀ j, ‖x j‖ ≤ 512 * B₃ ^ 2 * (100 * M) ^ 7 * ε / γ₀) :
    ‖((selfAdjoint.expUnitary (x 0) * v 0 * (selfAdjoint.expUnitary (x 1) * v 1) *
        (selfAdjoint.expUnitary (x 2) * v 2)⁻¹ * (selfAdjoint.expUnitary (x 3) * v 3)⁻¹ :
          unitary A) : A) - 1‖ ≤
      (C_av + 2048 * 100 ^ 7 * γ₀⁻¹ * B₃ ^ 2) * M ^ 7 * ε := by
  refine (Unitary.norm_coe_expUnitary_mul_mul_inv_mul_inv_sub_one_le _ _ _ _ _ _ _ _).trans ?_
  refine le_trans ?_ (add_four_mul_coreRadius_le hC_av hM hε (γ₀ := γ₀) (B₃ := B₃))
  linarith [hx 0, hx 1, hx 2, hx 3]

/-- **Core regularity `M⁷` at the consumer reference constant** (RS8 (1.1)): with
`‖v₀ v₁ v₂⁻¹ v₃⁻¹ - 1‖ ≤ 3 ε`, the plaquette is within `(3 + 2048 · 100⁷ γ₀⁻¹ B₃²) M⁷ ε`
of `1`. -/
theorem norm_coreHolonomy_sub_one_le_pow_seven_of_three {x : Fin 4 → selfAdjoint A}
    {v : Fin 4 → unitary A} {γ₀ B₃ M ε : ℝ} (hM : 1 ≤ M) (hε : 0 ≤ ε)
    (hv : ‖((v 0 * v 1 * (v 2)⁻¹ * (v 3)⁻¹ : unitary A) : A) - 1‖ ≤ 3 * ε)
    (hx : ∀ j, ‖x j‖ ≤ 512 * B₃ ^ 2 * (100 * M) ^ 7 * ε / γ₀) :
    ‖((selfAdjoint.expUnitary (x 0) * v 0 * (selfAdjoint.expUnitary (x 1) * v 1) *
        (selfAdjoint.expUnitary (x 2) * v 2)⁻¹ * (selfAdjoint.expUnitary (x 3) * v 3)⁻¹ :
          unitary A) : A) - 1‖ ≤
      (3 + 2048 * 100 ^ 7 * γ₀⁻¹ * B₃ ^ 2) * M ^ 7 * ε :=
  norm_coreHolonomy_sub_one_le_pow_seven (by norm_num) hM hε hv hx

/-- **Core regularity `M⁹` from the exterior hypothesis** (RS4 (3.17), (3.18)): the bound of
`norm_coreHolonomy_sub_one_le_pow_seven` at the reference parameter `ε_ref = C_ext B₃ M² ε` is
`B₉ M⁹ ε` with `B₉ = C_ext B₃ B₇`. -/
theorem norm_coreHolonomy_sub_one_le_pow_nine {x : Fin 4 → selfAdjoint A}
    {v : Fin 4 → unitary A} {C_av γ₀ B₃ C_ext M ε : ℝ} (hC_av : 0 ≤ C_av) (hCB : 0 ≤ C_ext * B₃)
    (hM : 1 ≤ M) (hε : 0 ≤ ε)
    (hv : ‖((v 0 * v 1 * (v 2)⁻¹ * (v 3)⁻¹ : unitary A) : A) - 1‖ ≤
      C_av * (C_ext * B₃ * M ^ 2 * ε))
    (hx : ∀ j, ‖x j‖ ≤ 512 * B₃ ^ 2 * (100 * M) ^ 7 * (C_ext * B₃ * M ^ 2 * ε) / γ₀) :
    ‖((selfAdjoint.expUnitary (x 0) * v 0 * (selfAdjoint.expUnitary (x 1) * v 1) *
        (selfAdjoint.expUnitary (x 2) * v 2)⁻¹ * (selfAdjoint.expUnitary (x 3) * v 3)⁻¹ :
          unitary A) : A) - 1‖ ≤
      C_ext * B₃ * (C_av + 2048 * 100 ^ 7 * γ₀⁻¹ * B₃ ^ 2) * M ^ 9 * ε := by
  have href : 0 ≤ C_ext * B₃ * M ^ 2 * ε := mul_nonneg (mul_nonneg hCB (sq_nonneg M)) hε
  refine (norm_coreHolonomy_sub_one_le_pow_seven hC_av hM href hv hx).trans_eq ?_
  ring

section Holomorphy

variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup G] [NormedSpace ℂ G]

/-- **RS4 Theorem 3, holomorphy clause** (research note rs100 §3.2, complex contraction on the
same ball): on a complex Banach space let `K` have the two-sided inverse `K⁻¹`, `‖K⁻¹‖ ≤ K_M`,
let the source `f` and the remainder `N` depend analytically on a parameter of the open set `P`
(`N` analytic on `closedBall 0 R ×ˢ P`), `‖f p‖ ≤ F`, `N (0, p) = 0`,
`‖N (x, p) - N (y, p)‖ ≤ Λ ‖x - y‖` on the ball, `K_M Λ ≤ 1 / 2` and `2 K_M F ≤ R`. Then
`K b + f p + N (b, p) = 0` has a solution `b p` in the ball of radius `R`, the only one there, and
`b` is analytic on `P` (`exists_analyticOnNhd_fixedPoint` for `-K⁻¹ (f + N)`, contraction `1 / 2`).
The identification of this solution with the real core critical point at real parameters is
`exists_analyticOnNhd_coreCritical_of_complexification`; the physical complexified box operators
of CMP 122 (1989) 355 are owed. -/
theorem exists_analyticOnNhd_apply_add_add_eq_zero {K Kinv : E →L[ℂ] E}
    (hKK : ∀ x, K (Kinv x) = x) (hKK' : ∀ x, Kinv (K x) = x) {f : G → E} {N : E × G → E}
    {P : Set G} (hP : IsOpen P) {K_M F Λ R : ℝ} (hKinv : ‖Kinv‖ ≤ K_M)
    (hfa : AnalyticOnNhd ℂ f P) (hf : ∀ p ∈ P, ‖f p‖ ≤ F)
    (hNa : AnalyticOnNhd ℂ N (closedBall (0 : E) R ×ˢ P)) (hN0 : ∀ p ∈ P, N (0, p) = 0)
    (hN : ∀ p ∈ P, ∀ x ∈ closedBall (0 : E) R, ∀ y ∈ closedBall (0 : E) R,
      ‖N (x, p) - N (y, p)‖ ≤ Λ * ‖x - y‖)
    (hsmall : K_M * Λ ≤ 1 / 2) (hR : 2 * K_M * F ≤ R) :
    ∃ b : G → E, (∀ p ∈ P, b p ∈ closedBall (0 : E) R ∧ K (b p) + f p + N (b p, p) = 0 ∧
      ∀ c ∈ closedBall (0 : E) R, K c + f p + N (c, p) = 0 → c = b p) ∧
      AnalyticOnNhd ℂ b P := by
  rcases P.eq_empty_or_nonempty with hPe | ⟨p₀, hp₀⟩
  · subst hPe
    exact ⟨0, fun p hp ↦ by simp at hp, fun p hp ↦ by simp at hp⟩
  have hKM0 : 0 ≤ K_M := (norm_nonneg _).trans hKinv
  have hr0 : 0 ≤ R :=
    (mul_nonneg (mul_nonneg zero_le_two hKM0) ((norm_nonneg _).trans (hf p₀ hp₀))).trans hR
  let T : E × G → E := fun q ↦ -Kinv (f q.2 + N q)
  have hTdef : ∀ q, T q = -Kinv (f q.2 + N q) := fun _ ↦ rfl
  have hT : AnalyticOnNhd ℂ T (closedBall (0 : E) R ×ˢ P) := by
    have h1 : AnalyticOnNhd ℂ (fun q : E × G ↦ f q.2) (closedBall (0 : E) R ×ˢ P) :=
      fun q hq ↦ (hfa q.2 hq.2).comp analyticAt_snd
    have h2 := h1.add hNa
    exact fun q hq ↦ ((Kinv.analyticAt _).comp (h2 q hq)).neg
  have hmaps : ∀ p ∈ P, ∀ ξ ∈ closedBall (0 : E) R, T (ξ, p) ∈ closedBall (0 : E) R := by
    intro p hp ξ hξ
    have hξ' : ‖ξ‖ ≤ R := mem_closedBall_zero_iff.1 hξ
    have h2 : ‖N (ξ, p)‖ ≤ Λ * ‖ξ‖ := by
      have h := hN p hp ξ hξ 0 (mem_closedBall_self hr0)
      rwa [hN0 p hp, sub_zero, sub_zero] at h
    have h3 : ‖f p + N (ξ, p)‖ ≤ F + Λ * ‖ξ‖ := (norm_add_le _ _).trans (add_le_add (hf p hp) h2)
    rw [mem_closedBall_zero_iff, hTdef, norm_neg]
    calc ‖Kinv (f (ξ, p).2 + N (ξ, p))‖ ≤ K_M * (F + Λ * ‖ξ‖) :=
          (Kinv.le_of_opNorm_le hKinv _).trans (mul_le_mul_of_nonneg_left h3 hKM0)
      _ ≤ R := by nlinarith [norm_nonneg ξ]
  have hlip : ∀ p ∈ P, ∀ ξ ∈ closedBall (0 : E) R, ∀ ξ' ∈ closedBall (0 : E) R,
      ‖T (ξ, p) - T (ξ', p)‖ ≤ 1 / 2 * ‖ξ - ξ'‖ := by
    intro p hp ξ hξ ξ' hξ'
    have e : T (ξ, p) - T (ξ', p) = -Kinv (N (ξ, p) - N (ξ', p)) := by
      rw [hTdef, hTdef, map_sub, map_add, map_add]
      abel
    calc ‖T (ξ, p) - T (ξ', p)‖ = ‖Kinv (N (ξ, p) - N (ξ', p))‖ := by rw [e, norm_neg]
      _ ≤ K_M * (Λ * ‖ξ - ξ'‖) := (Kinv.le_of_opNorm_le hKinv _).trans
          (mul_le_mul_of_nonneg_left (hN p hp ξ hξ ξ' hξ') hKM0)
      _ ≤ 1 / 2 * ‖ξ - ξ'‖ := by nlinarith [norm_nonneg (ξ - ξ')]
  have hiff : ∀ p c, K c + f p + N (c, p) = 0 ↔ T (c, p) = c := by
    intro p c
    constructor
    · intro h
      have hK : K c = -(f p + N (c, p)) := eq_neg_of_add_eq_zero_left (by rw [← add_assoc]; exact h)
      rw [hTdef, ← map_neg, ← hK, hKK']
    · intro h
      have hK : K c = -(f p + N (c, p)) :=
        calc K c = K (T (c, p)) := by rw [h]
          _ = -(f p + N (c, p)) := by rw [hTdef, map_neg, hKK]
      rw [hK]
      abel
  obtain ⟨b, hb, hban, -⟩ :=
    exists_analyticOnNhd_fixedPoint hP hr0 (by norm_num) (by norm_num) hT hmaps hlip
  exact ⟨b, fun p hp ↦ ⟨(hb p hp).1, (hiff p (b p)).2 (hb p hp).2.1,
    fun c hc h ↦ (hb p hp).2.2 c hc ((hiff p c).1 h)⟩, hban⟩

/-- **RS4 Theorem 3 with the holomorphy clause and the real/complex identification** (research
note rs100 §3.2). Let the real chart space `E` (a real Hilbert space) be complexified by
`ι : E →L[ℝ] F`, `⟪ι a, ι b⟫ = ⟪a, b⟫`, `F = ι E + i ι E`, with a real-linear left inverse `π`;
let the complex operator `K` extend the real `K_ℝ`, `K (ι x) = ι (K_ℝ x)`, with
`m ‖x‖² ≤ ⟪x, K_ℝ x⟫`, `m > 0`; let `f` and `N` be analytic in the parameter `p ∈ P` (`P` open),
`‖f p‖ ≤ F₀`, `N (0, p) = 0`, `N` `Λ`-Lipschitz on the ball of radius `R`, `0 ≤ Λ`, `2 Λ ≤ m`,
`2 F₀ ≤ m R`; and let the real data at `q ∈ j⁻¹ P` (`j : H →L[ℝ] G` the real parameters) be the
restrictions, `f (j q) = ι (f_ℝ q)` and `N (ι x, j q) = ι (N_ℝ q x)` on the ball, with `A q` of
gradient `K_ℝ x + f_ℝ q + N_ℝ q x` there. Then the zero `b p` of `K b + f p + N (b, p)` in the
ball is unique and analytic on `P`; at real parameters it is the complexification
`ι (b_ℝ q)` of the real zero `b_ℝ q`, which is the only real zero in the ball, a strict minimum
`A q (b_ℝ q) + m / 4 ‖c - b_ℝ q‖² ≤ A q c` there, and real-analytic in `q`.

This is the form of the analytic extension clause of T. Bałaban, CMP 122 (1989) 175,
Proposition 1 (`1104178393/sections/1. The Basic Step of the Operation ℝ.md`:630, the extension
to `𝕍_k = exp (i B') V_k`, `B' ∈ 𝔤^c` small), reduced to abstract complexified box data: NOT the
source statement. The complexified physical box operators (`H_{1,k,Z}`, `J_{k,Z}`, the full
remainder of the fixed-exterior chart, `BoxOperators`) and their bounds are owed (Divergences row
CMP122a Prop 1 (1.78)). -/
theorem exists_analyticOnNhd_coreCritical_of_complexification {E F G H : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] [NormedAddCommGroup F]
    [InnerProductSpace ℂ F] [CompleteSpace F] [NormedAddCommGroup G] [NormedSpace ℂ G]
    [NormedAddCommGroup H] [NormedSpace ℝ H] {ι : E →L[ℝ] F} {π : F →L[ℝ] E}
    (hπ : ∀ x, π (ι x) = x) (hι : ∀ a b, inner ℂ (ι a) (ι b) = ((⟪a, b⟫ : ℝ) : ℂ))
    (hspan : ∀ z, ∃ x y, z = ι x + Complex.I • ι y) {Kℝ : E →L[ℝ] E} {K : F →L[ℂ] F}
    (hKι : ∀ x, K (ι x) = ι (Kℝ x)) {m : ℝ} (hm : 0 < m) (hK : ∀ x, m * ‖x‖ ^ 2 ≤ ⟪x, Kℝ x⟫)
    {f : G → F} {N : F × G → F} {P : Set G} (hP : IsOpen P) {F₀ Λ R : ℝ}
    (hfa : AnalyticOnNhd ℂ f P) (hf : ∀ p ∈ P, ‖f p‖ ≤ F₀)
    (hNa : AnalyticOnNhd ℂ N (closedBall (0 : F) R ×ˢ P)) (hN0 : ∀ p ∈ P, N (0, p) = 0)
    (hN : ∀ p ∈ P, ∀ x ∈ closedBall (0 : F) R, ∀ y ∈ closedBall (0 : F) R,
      ‖N (x, p) - N (y, p)‖ ≤ Λ * ‖x - y‖)
    (hΛ : 0 ≤ Λ) (hsmall : 2 * Λ ≤ m) (hR : 2 * F₀ ≤ m * R) {j : H →L[ℝ] G} {fℝ : H → E}
    {Nℝ : H → E → E} {A : H → E → ℝ} (hfj : ∀ q ∈ j ⁻¹' P, f (j q) = ι (fℝ q))
    (hNj : ∀ q ∈ j ⁻¹' P, ∀ x ∈ closedBall (0 : E) R, N (ι x, j q) = ι (Nℝ q x))
    (hA : ∀ q ∈ j ⁻¹' P, ∀ x ∈ closedBall (0 : E) R,
      HasGradientAt (A q) (Kℝ x + fℝ q + Nℝ q x) x) :
    ∃ b : G → F, (∀ p ∈ P, b p ∈ closedBall (0 : F) R ∧ K (b p) + f p + N (b p, p) = 0 ∧
      ∀ c ∈ closedBall (0 : F) R, K c + f p + N (c, p) = 0 → c = b p) ∧
      AnalyticOnNhd ℂ b P ∧ ∃ bℝ : H → E, (∀ q ∈ j ⁻¹' P, ι (bℝ q) = b (j q) ∧
        bℝ q ∈ closedBall (0 : E) R ∧ Kℝ (bℝ q) + fℝ q + Nℝ q (bℝ q) = 0 ∧
        (∀ c ∈ closedBall (0 : E) R, Kℝ c + fℝ q + Nℝ q c = 0 → c = bℝ q) ∧
        ∀ c ∈ closedBall (0 : E) R, A q (bℝ q) + m / 4 * ‖c - bℝ q‖ ^ 2 ≤ A q c) ∧
      AnalyticOnNhd ℝ bℝ (j ⁻¹' P) := by
  have hnorm : ∀ x, ‖ι x‖ = ‖x‖ := fun x ↦ by
    have h := congrArg Complex.re (hι x x)
    rw [Complex.ofReal_re, real_inner_self_eq_norm_sq, ← RCLike.re_to_complex,
      ← @norm_sq_eq_re_inner ℂ] at h
    exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 h
  have hball : ∀ x ∈ closedBall (0 : E) R, ι x ∈ closedBall (0 : F) R := fun x hx ↦ by
    rw [mem_closedBall_zero_iff, hnorm]
    exact mem_closedBall_zero_iff.1 hx
  obtain ⟨Kinv, hKK, hKK', hKinv⟩ := ContinuousLinearMap.exists_inverse_of_re_inner_coercive hm
    (ContinuousLinearMap.mul_norm_sq_le_re_inner_of_complexification hι hspan hKι hK)
  have hsmall' : m⁻¹ * Λ ≤ 1 / 2 := by
    rw [inv_mul_le_iff₀ hm]
    linarith only [hsmall]
  have hR' : 2 * m⁻¹ * F₀ ≤ R := by
    rw [show 2 * m⁻¹ * F₀ = m⁻¹ * (2 * F₀) by ring, inv_mul_le_iff₀ hm]
    linarith only [hR]
  obtain ⟨b, hb, hban⟩ :=
    exists_analyticOnNhd_apply_add_add_eq_zero hKK hKK' hP hKinv hfa hf hNa hN0 hN hsmall' hR'
  refine ⟨b, hb, hban, fun q ↦ π (b (j q)), fun q hq ↦ ?_,
    fun q hq ↦ (π.analyticAt _).comp (analyticOnNhd_real_comp hban j q hq)⟩
  have hF₀ : 0 ≤ F₀ := (norm_nonneg _).trans (hf _ hq)
  have hR0 : 0 ≤ R := (mul_nonneg_iff_of_pos_left hm).1 (by linarith only [hR, hF₀])
  have hN0ℝ : Nℝ q 0 = 0 := by
    have h := hNj q hq 0 (mem_closedBall_self hR0)
    rw [map_zero, hN0 _ hq] at h
    rw [← hπ (Nℝ q 0), ← h, map_zero]
  have hfℝ : 2 * ‖fℝ q‖ ≤ m * R := by
    rw [← hnorm, ← hfj q hq]
    linarith only [hf _ hq, hR]
  have hNℝ : ∀ x ∈ closedBall (0 : E) R, ∀ y ∈ closedBall (0 : E) R,
      ‖Nℝ q x - Nℝ q y‖ ≤ Λ * ‖x - y‖ := fun x hx y hy ↦ by
    have h := hN _ hq _ (hball x hx) _ (hball y hy)
    rwa [hNj q hq x hx, hNj q hq y hy, ← map_sub, ← map_sub, hnorm, hnorm] at h
  obtain ⟨b', ⟨hb', hb'0⟩, huniq⟩ :=
    ContinuousLinearMap.existsUnique_apply_add_add_eq_zero_of_coercive hm hK hΛ hN0ℝ hNℝ hsmall
      hfℝ
  have hιb : ι b' = b (j q) := by
    refine (hb _ hq).2.2 _ (hball _ hb') ?_
    rw [hKι, hfj q hq, hNj q hq _ hb', ← map_add, ← map_add, hb'0, map_zero]
  have hbq : π (b (j q)) = b' := by rw [← hιb, hπ]
  simp only [hbq]
  exact ⟨hιb, hb', hb'0, fun c hc hc0 ↦ huniq c ⟨hc, hc0⟩, fun c hc ↦
    ContinuousLinearMap.add_div_four_mul_norm_sub_sq_le_of_coercive hK hNℝ hsmall (hA q hq) hb'
      hb'0 hc⟩

end Holomorphy

end LatticeGauge.LargeField
