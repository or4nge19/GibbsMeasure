/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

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
with the wide-ball reduction of RS8 Theorem 3.1, without the holomorphy clause.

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
(`referenceExtension_coarsePlaquette_le`, RS8 §4.1 with `BoxAverageCompatibility`); holomorphic
dependence on the exterior data; that every critical orbit of the regular component has a
representative in one common wide chart (RS8 §3.2–3.3, box critical tightening).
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

end LatticeGauge.LargeField
