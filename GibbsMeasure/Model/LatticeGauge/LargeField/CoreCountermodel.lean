/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Coercivity and a pointwise source do not give a volume-free field bound

The printed `M⁵` core bound of the large-field operation (T. Bałaban, CMP 122 (1989) 175,
p. 194, proof in CMP 122 (1989) 355, pp. 358–359) inserts the pointwise current bound
`‖f‖_∞ ≤ C ε` into the `ℓ²` bound `‖K⁻¹‖ ≤ 2 d D⁵ / γ₀` of a coercive operator. This file shows
that these two hypotheses do not bound the solution of `K b + f = 0` pointwise by `O(D⁵ ε)`
(RS8 §2.2): coordinates of size `D⁷ ε` occur, which is the `M⁷` of the repaired bound.

* `inner_two_smul_sub_smul_smulRight_comm` and `mul_norm_sq_le_inner_two_smul_sub_smul_smulRight`:
  for every `w`, the operator `K = 2 c - (c / ‖w‖²) w ⟪w, ·⟫` is symmetric and
  `c ‖x‖² ≤ ⟪x, K x⟫` when `c ≥ 0`.
* `two_smul_sub_smul_smulRight_apply_add_eq_zero`: for `c ≠ 0`, `w ≠ 0`, the solution of
  `K b + g = 0` is `b = -(2 c)⁻¹ (g + (⟪w, g⟫ / ‖w‖²) w)`.
* `exists_coercive_isSelfAdjoint_le_norm_apply`: for every natural `D ≥ 2` there are `n ≤ D⁴`,
  a self-adjoint `K` on `ℝⁿ` with `γ₀ / (2 d D⁵) ‖x‖² ≤ ⟪x, K x⟫`, a source with every coordinate
  equal to `C ε`, and the solution `b` of `K b + f = 0`, with a coordinate of size at least
  `d C D⁷ ε / (2 γ₀)` (`w = (D² - 1, 1, …, 1)`, `n = (D² - 1)² + 1`).
* `exists_coercive_isSelfAdjoint_mul_pow_five_lt_norm_apply`: hence no bound
  `‖b‖_∞ ≤ B D⁵ ε` with `B` independent of `D` follows from those hypotheses.
-/

@[expose] public section

open scoped RealInnerProductSpace

namespace LatticeGauge.LargeField

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The operator `2 c - (c / ‖w‖²) w ⟪w, ·⟫` is symmetric. -/
theorem inner_two_smul_sub_smul_smulRight_comm (c : ℝ) (w x y : E) :
    ⟪((2 * c) • ContinuousLinearMap.id ℝ E - (c / ‖w‖ ^ 2) • (innerSL ℝ w).smulRight w) x, y⟫ =
      ⟪x,
        ((2 * c) • ContinuousLinearMap.id ℝ E - (c / ‖w‖ ^ 2) • (innerSL ℝ w).smulRight w) y⟫ := by
  simp only [sub_apply, smul_apply,
    ContinuousLinearMap.id_apply, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply,
    inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right, RCLike.conj_to_real]
  rw [real_inner_comm w x]
  ring

/-- The operator `2 c - (c / ‖w‖²) w ⟪w, ·⟫` is coercive with constant `c ≥ 0`. -/
theorem mul_norm_sq_le_inner_two_smul_sub_smul_smulRight {c : ℝ} (hc : 0 ≤ c) (w x : E) :
    c * ‖x‖ ^ 2 ≤
      ⟪x,
        ((2 * c) • ContinuousLinearMap.id ℝ E - (c / ‖w‖ ^ 2) • (innerSL ℝ w).smulRight w) x⟫ := by
  simp only [sub_apply, smul_apply,
    ContinuousLinearMap.id_apply, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply,
    inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq]
  rcases eq_or_ne w 0 with rfl | hw
  · simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, div_zero,
      zero_mul, sub_zero]
    nlinarith [sq_nonneg ‖x‖]
  · have hw2 : 0 < ‖w‖ ^ 2 := by positivity
    have hcs : ⟪w, x⟫ * ⟪x, w⟫ ≤ ‖w‖ ^ 2 * ‖x‖ ^ 2 := by
      rw [real_inner_comm w x, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
      exact real_inner_mul_inner_self_le w x
    have h : c / ‖w‖ ^ 2 * (⟪w, x⟫ * ⟪x, w⟫) ≤ c * ‖x‖ ^ 2 := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hw2]
      nlinarith
    nlinarith

/-- The solution of `(2 c - (c / ‖w‖²) w ⟪w, ·⟫) b + g = 0` is
`b = -(2 c)⁻¹ (g + (⟪w, g⟫ / ‖w‖²) w)`. -/
theorem two_smul_sub_smul_smulRight_apply_add_eq_zero {c : ℝ} (hc : c ≠ 0) {w : E} (hw : w ≠ 0)
    (g : E) :
    ((2 * c) • ContinuousLinearMap.id ℝ E - (c / ‖w‖ ^ 2) • (innerSL ℝ w).smulRight w)
        (-(2 * c)⁻¹ • (g + (⟪w, g⟫ / ‖w‖ ^ 2) • w)) + g = 0 := by
  have hw2 : ‖w‖ ^ 2 ≠ 0 := by positivity
  simp only [sub_apply, smul_apply,
    ContinuousLinearMap.id_apply, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply,
    inner_smul_right, inner_add_right, real_inner_self_eq_norm_sq]
  match_scalars <;> field_simp <;> ring

/-- **Coercivity and a pointwise source give coordinates of size `D⁷ ε`** (RS8 §2.2): for every
natural `D ≥ 2` there are `n ≤ D⁴`, a self-adjoint operator `K` on `ℝⁿ` with
`γ₀ / (2 d D⁵) ‖x‖² ≤ ⟪x, K x⟫`, a source `f` with every coordinate of norm `C ε`, and `b` with
`K b + f = 0` having a coordinate of norm at least `d C D⁷ ε / (2 γ₀)`. -/
theorem exists_coercive_isSelfAdjoint_le_norm_apply {γ₀ d C ε : ℝ} (hγ₀ : 0 < γ₀) (hd : 0 < d)
    (hC : 0 ≤ C) (hε : 0 ≤ ε) {D : ℕ} (hD : 2 ≤ D) :
    ∃ n ≤ D ^ 4, ∃ K : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n),
      IsSelfAdjoint K ∧ (∀ x, γ₀ / (2 * d * (D : ℝ) ^ 5) * ‖x‖ ^ 2 ≤ ⟪x, K x⟫) ∧
      ∃ f b : EuclideanSpace ℝ (Fin n), (∀ i, ‖f i‖ = C * ε) ∧ K b + f = 0 ∧
        ∃ i, d * C / (2 * γ₀) * (D : ℝ) ^ 7 * ε ≤ ‖b i‖ := by
  set k : ℕ := D ^ 2 - 1 with hk_def
  have hD1 : 1 ≤ D ^ 2 := Nat.one_le_pow _ _ (by omega)
  have hk : (k : ℝ) = (D : ℝ) ^ 2 - 1 := by
    rw [hk_def, Nat.cast_sub hD1]
    push_cast
    ring
  have hk3 : (3 : ℝ) ≤ k := by
    rw [hk]
    have : (2 : ℝ) ≤ D := by exact_mod_cast hD
    nlinarith
  have hn : k ^ 2 + 1 ≤ D ^ 4 := by
    have h4 : (k : ℝ) ^ 2 + 1 ≤ (D : ℝ) ^ 4 := by
      rw [hk]
      have : (2 : ℝ) ≤ D := by exact_mod_cast hD
      nlinarith
    exact_mod_cast h4
  set c : ℝ := γ₀ / (2 * d * (D : ℝ) ^ 5) with hc_def
  have hDpos : (0 : ℝ) < D := by exact_mod_cast (show 0 < D by omega)
  have hc : 0 < c := by positivity
  set w : EuclideanSpace ℝ (Fin (k ^ 2 + 1)) :=
    WithLp.toLp 2 (fun i => if i = 0 then (k : ℝ) else 1) with hw_def
  set g : EuclideanSpace ℝ (Fin (k ^ 2 + 1)) := WithLp.toLp 2 (fun _ => C * ε) with hg_def
  have hw2 : ‖w‖ ^ 2 = 2 * (k : ℝ) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_succ]
    simp [hw_def, Fin.succ_ne_zero]
    ring
  have hwg : ⟪w, g⟫ = C * ε * ((k : ℝ) + (k : ℝ) ^ 2) := by
    rw [PiLp.inner_apply, Fin.sum_univ_succ]
    simp [hw_def, hg_def, Fin.succ_ne_zero]
    ring
  have hk0 : (k : ℝ) ≠ 0 := by linarith
  have hw0 : w ≠ 0 := by
    intro h
    have : ‖w‖ ^ 2 = 0 := by rw [h, norm_zero]; ring
    rw [hw2] at this
    exact hk0 (by nlinarith)
  set K := (2 * c) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin (k ^ 2 + 1))) -
    (c / ‖w‖ ^ 2) • (innerSL ℝ w).smulRight w with hK_def
  refine ⟨k ^ 2 + 1, hn, K, ?_, mul_norm_sq_le_inner_two_smul_sub_smul_smulRight hc.le w, g,
    -(2 * c)⁻¹ • (g + (⟪w, g⟫ / ‖w‖ ^ 2) • w), ?_,
    two_smul_sub_smul_smulRight_apply_add_eq_zero hc.ne' hw0 g, 0, ?_⟩
  · exact LinearMap.IsSymmetric.isSelfAdjoint fun x y =>
      inner_two_smul_sub_smul_smulRight_comm c w x y
  · intro i
    simp [hg_def, abs_of_nonneg hC, abs_of_nonneg hε]
  · have hg0 : g 0 = C * ε := rfl
    have hw0' : w 0 = k := by simp [hw_def]
    have hb0 : (-(2 * c)⁻¹ • (g + (⟪w, g⟫ / ‖w‖ ^ 2) • w)) 0 =
        -(C * ε * ((k : ℝ) + 3) / (4 * c)) := by
      rw [PiLp.smul_apply, PiLp.add_apply, PiLp.smul_apply, hg0, hw0', hwg, hw2, smul_eq_mul,
        smul_eq_mul]
      field_simp
      ring
    rw [hb0, norm_neg, Real.norm_eq_abs, abs_of_nonneg (by positivity), hk, hc_def]
    have hCε : 0 ≤ C * ε := mul_nonneg hC hε
    have key : C * ε * ((D : ℝ) ^ 2 - 1 + 3) / (4 * (γ₀ / (2 * d * (D : ℝ) ^ 5))) -
        d * C / (2 * γ₀) * (D : ℝ) ^ 7 * ε = d * C * ε * (D : ℝ) ^ 5 / γ₀ := by
      field_simp
      ring
    have hpos : 0 ≤ d * C * ε * (D : ℝ) ^ 5 / γ₀ := by positivity
    linarith

/-- **No volume-free `D⁵` bound** (RS8 §2.2, (2.8)): for every `B` and `C ε > 0` there are a
natural `D ≥ 2`, `n ≤ D⁴`, a self-adjoint `K` on `ℝⁿ` with `γ₀ / (2 d D⁵) ‖x‖² ≤ ⟪x, K x⟫`, a
source with every coordinate of norm `C ε`, and `b` with `K b + f = 0` and a coordinate of norm
greater than `B D⁵ ε`. -/
theorem exists_coercive_isSelfAdjoint_mul_pow_five_lt_norm_apply {γ₀ d C ε : ℝ} (hγ₀ : 0 < γ₀)
    (hd : 0 < d) (hC : 0 < C) (hε : 0 < ε) (B : ℝ) :
    ∃ D : ℕ, 2 ≤ D ∧ ∃ n ≤ D ^ 4, ∃ K : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n),
      IsSelfAdjoint K ∧ (∀ x, γ₀ / (2 * d * (D : ℝ) ^ 5) * ‖x‖ ^ 2 ≤ ⟪x, K x⟫) ∧
      ∃ f b : EuclideanSpace ℝ (Fin n), (∀ i, ‖f i‖ = C * ε) ∧ K b + f = 0 ∧
        ∃ i, B * (D : ℝ) ^ 5 * ε < ‖b i‖ := by
  obtain ⟨D₀, hD₀⟩ := exists_nat_gt (2 * γ₀ * B / (d * C))
  refine ⟨max D₀ 2, le_max_right _ _, ?_⟩
  obtain ⟨n, hn, K, hK, hKc, f, b, hf, hb, i, hi⟩ :=
    exists_coercive_isSelfAdjoint_le_norm_apply hγ₀ hd hC.le hε.le (le_max_right D₀ 2)
  refine ⟨n, hn, K, hK, hKc, f, b, hf, hb, i, lt_of_lt_of_le ?_ hi⟩
  set D : ℝ := ((max D₀ 2 : ℕ) : ℝ) with hD_def
  have hD2 : (2 : ℝ) ≤ D := by rw [hD_def]; exact_mod_cast le_max_right D₀ 2
  have hDD₀ : (D₀ : ℝ) ≤ D := by rw [hD_def]; exact_mod_cast le_max_left D₀ 2
  have hX : 2 * γ₀ * B / (d * C) < D ^ 2 := by nlinarith
  have hX' : 2 * γ₀ * B < D ^ 2 * (d * C) := (div_lt_iff₀ (by positivity)).1 hX
  have hD5 : 0 < D ^ 5 := by positivity
  have h : B * D ^ 5 * ε * (2 * γ₀) < d * C * D ^ 7 * ε := by
    have : B * (2 * γ₀) < d * C * D ^ 2 := by linarith
    have h2 := mul_lt_mul_of_pos_right this (mul_pos hD5 hε)
    nlinarith
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, lt_div_iff₀ (by positivity)]
  linarith

end LatticeGauge.LargeField
