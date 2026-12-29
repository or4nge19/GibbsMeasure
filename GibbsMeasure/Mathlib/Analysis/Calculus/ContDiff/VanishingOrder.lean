/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.Calculus.ContDiff.Bounds
public import GibbsMeasure.Mathlib.Analysis.Calculus.ContDiff.RingInverse
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Power bounds for iterated derivatives at a zero of finite order

A function `f` **vanishes to order `a` at `x`** if `Dⁱ f(x) = 0` for `i < a`. This file owns the
power bounds of the iterated derivatives that this gives near `x = 0`, and the power bounds of the
derivatives of an inverse; with `norm_iteratedFDeriv_mul_le_of_le_zpow` (products) they give the
symbol estimates `‖Dʲ σ(θ)‖ ≤ C ‖θ‖^(α - j)` of quotients `σ = P / Q` of smooth functions with
isolated zeros.

## Main results

* `iteratedFDeriv_mul_eq_zero_of_lt_add`: vanishing orders add under products.
* `norm_iteratedFDeriv_le_mul_norm_pow_of_eq_zero`: if `f` is `Cᵃ` and vanishes to order `a` at
  `0`, and `‖Dᵃ f‖ ≤ C` on the ball `‖y‖ ≤ ρ`, then `‖Dʲ f(y)‖ ≤ C ‖y‖^(a - j)` there, `j ≤ a`
  (mean value inequality, by descending induction on `j`);
  `exists_norm_iteratedFDeriv_le_zpow_of_eq_zero`: in finite dimension, for every order `m`, a
  constant `K` with `‖Dʲ f(y)‖ ≤ K ‖y‖^(a - j)` for `j ≤ m` and `0 < ‖y‖ ≤ ρ`.
* `norm_iteratedFDeriv_inv_le_zpow`: if `‖Dⁱ F(x)‖ ≤ A t^(β - i)` for `1 ≤ i ≤ n` and
  `‖F(x)⁻¹‖ ≤ A t^(-β)`, `A ≥ 1`, then `‖Dⁿ(F⁻¹)(x)‖ ≤ n! n! A^(2n+1) t^(-β-n)`: inverses of
  symbols of order `β` have order `-β` (Faà di Bruno at the rescaled function `t^(-β) F`,
  `norm_iteratedFDeriv_ringInverse_comp_le`).

Searched (pin `d13f23b7`): `Mathlib/Analysis/Calculus/Taylor.lean` (one variable),
`Mathlib/Analysis/Calculus/ContDiff/Bounds.lean` (Leibniz and Faà di Bruno, unweighted); the
carrier's `ContDiff/Bounds` (`norm_iteratedFDeriv_mul_le_of_le_zpow`, products with power weights)
and `ContDiff/RingInverse` (unweighted inverse): no bound from a zero of finite order, no weighted
inverse.
-/

@[expose] public section

open Set Metric Nat
open scoped ContDiff

section Vanishing

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {E : Type*} [NormedAddCommGroup E]
  [NormedSpace 𝕜 E] {A : Type*} [NormedRing A] [NormedAlgebra 𝕜 A]

/-- **Vanishing orders add under products**: if `Dⁱ f(x) = 0` for `i < a` and `Dⁱ g(x) = 0` for
`i < b`, then `Dⁱ (f g)(x) = 0` for `i < a + b`. -/
theorem iteratedFDeriv_mul_eq_zero_of_lt_add {f g : E → A} {N : WithTop ℕ∞}
    (hf : ContDiff 𝕜 N f) (hg : ContDiff 𝕜 N g) {x : E} {a b : ℕ}
    (hfa : ∀ i < a, iteratedFDeriv 𝕜 i f x = 0) (hgb : ∀ i < b, iteratedFDeriv 𝕜 i g x = 0)
    {n : ℕ} (hn : n < a + b) (hnN : n ≤ N) :
    iteratedFDeriv 𝕜 n (fun y ↦ f y * g y) x = 0 := by
  refine norm_le_zero_iff.1 ((norm_iteratedFDeriv_mul_le hf hg x hnN).trans_eq ?_)
  refine Finset.sum_eq_zero fun i hi ↦ ?_
  have hi' := Finset.mem_range.1 hi
  rcases lt_or_ge i a with h | h
  · rw [hfa i h, norm_zero, mul_zero, zero_mul]
  · rw [hgb (n - i) (by omega), norm_zero, mul_zero]

end Vanishing

section Bounds

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F]

/-- **Power bound at a zero of order `a`**: if `f` is `Cᵃ`, `Dⁱ f(0) = 0` for `i < a`, and
`‖Dᵃ f‖ ≤ C` on the ball `‖y‖ ≤ ρ`, then `‖Dʲ f(y)‖ ≤ C ‖y‖^(a - j)` on that ball for `j ≤ a`. -/
theorem norm_iteratedFDeriv_le_mul_norm_pow_of_eq_zero {f : E → F} {a : ℕ}
    (hf : ContDiff ℝ a f) (h0 : ∀ i < a, iteratedFDeriv ℝ i f 0 = 0) {ρ C : ℝ}
    (hC : ∀ y ∈ closedBall (0 : E) ρ, ‖iteratedFDeriv ℝ a f y‖ ≤ C) :
    ∀ j ≤ a, ∀ y ∈ closedBall (0 : E) ρ, ‖iteratedFDeriv ℝ j f y‖ ≤ C * ‖y‖ ^ (a - j) := by
  suffices h : ∀ i j, a - j = i → j ≤ a → ∀ y ∈ closedBall (0 : E) ρ,
      ‖iteratedFDeriv ℝ j f y‖ ≤ C * ‖y‖ ^ (a - j) from fun j hj ↦ h _ j rfl hj
  intro i
  induction i with
  | zero =>
    intro j hij hj y hy
    have hja : j = a := by omega
    subst hja
    simpa using hC y hy
  | succ i ih =>
    intro j hij hj y hy
    have hja : j < a := by omega
    have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC y hy)
    have hdiff : Differentiable ℝ (iteratedFDeriv ℝ j f) :=
      hf.differentiable_iteratedFDeriv (by exact_mod_cast hja)
    have hyρ : ‖y‖ ≤ ρ := by simpa using hy
    have hbound : ∀ z ∈ closedBall (0 : E) ‖y‖,
        ‖fderiv ℝ (iteratedFDeriv ℝ j f) z‖ ≤ C * ‖y‖ ^ i := by
      intro z hz
      have hz' : ‖z‖ ≤ ‖y‖ := by simpa using hz
      rw [norm_fderiv_iteratedFDeriv]
      have h1 := ih (j + 1) (by omega) (by omega) z (by simpa using hz'.trans hyρ)
      have he : a - (j + 1) = i := by omega
      rw [he] at h1
      exact h1.trans (by gcongr)
    have hmv := (convex_closedBall (0 : E) ‖y‖).norm_image_sub_le_of_norm_fderiv_le
      (fun z _ ↦ hdiff z) hbound (by simp : (0 : E) ∈ closedBall 0 ‖y‖)
      (by simp : y ∈ closedBall (0 : E) ‖y‖)
    rw [h0 j hja, sub_zero, sub_zero] at hmv
    refine hmv.trans_eq ?_
    rw [hij, pow_succ, mul_assoc]

/-- **Power bounds at a zero of order `a`, all orders**: in finite dimension, if `f` is smooth and
`Dⁱ f(0) = 0` for `i < a`, then for every order `m` and radius `ρ` there is `K` with
`‖Dʲ f(y)‖ ≤ K ‖y‖^(a - j)` for `j ≤ m` and `0 < ‖y‖ ≤ ρ`. -/
theorem exists_norm_iteratedFDeriv_le_zpow_of_eq_zero [FiniteDimensional ℝ E] {f : E → F}
    {a : ℕ} (hf : ContDiff ℝ ∞ f) (h0 : ∀ i < a, iteratedFDeriv ℝ i f 0 = 0) (m : ℕ) (ρ : ℝ) :
    ∃ K, ∀ j ≤ m, ∀ y : E, y ≠ 0 → ‖y‖ ≤ ρ →
      ‖iteratedFDeriv ℝ j f y‖ ≤ K * ‖y‖ ^ ((a : ℤ) - j) := by
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : E) ρ).exists_bound_iteratedFDeriv (N := max a m)
    isOpen_univ (hf.of_le (by exact_mod_cast le_top)).contDiffOn (subset_univ _)
  have hA := norm_iteratedFDeriv_le_mul_norm_pow_of_eq_zero (hf.of_le (by exact_mod_cast le_top))
    h0 (fun y hy ↦ hC a (le_max_left _ _) y hy)
  refine ⟨C * max 1 ρ ^ m, fun j hj y hy0 hyρ ↦ ?_⟩
  have hy : y ∈ closedBall (0 : E) ρ := by simpa using hyρ
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0 (Nat.zero_le _) y hy)
  have hpos : 0 < ‖y‖ := norm_pos_iff.2 hy0
  have h1 : 1 ≤ max 1 ρ ^ m := one_le_pow₀ (le_max_left _ _)
  rcases le_or_gt j a with hja | hja
  · have h := hA j hja y hy
    rw [show ((a : ℤ) - j) = ((a - j : ℕ) : ℤ) by push_cast [hja]; ring, zpow_natCast]
    calc ‖iteratedFDeriv ℝ j f y‖ ≤ C * ‖y‖ ^ (a - j) := h
      _ ≤ C * max 1 ρ ^ m * ‖y‖ ^ (a - j) := by
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (by positivity) h1) hC0
  · have h := hC j (le_max_of_le_right hj) y hy
    have hz : ((a : ℤ) - j) = -((j - a : ℕ) : ℤ) := by push_cast [hja.le]; ring
    rw [hz, zpow_neg, zpow_natCast]
    have hle : ‖y‖ ^ (j - a) ≤ max 1 ρ ^ m :=
      (pow_le_pow_left₀ (norm_nonneg _) (hyρ.trans (le_max_right _ _)) _).trans
        (pow_le_pow_right₀ (le_max_left _ _) (by omega))
    have hp : 0 < ‖y‖ ^ (j - a) := pow_pos hpos _
    rw [← div_eq_mul_inv, le_div_iff₀ hp]
    calc ‖iteratedFDeriv ℝ j f y‖ * ‖y‖ ^ (j - a) ≤ C * max 1 ρ ^ m :=
          mul_le_mul h hle hp.le hC0

end Bounds

section Inverse

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Inverses of symbols of order `β` have order `-β`**: if `F : E → ℂ` is `Cⁿ` on an open set
`s` on which it does not vanish, `x ∈ s`, `t > 0`, `A ≥ 1`, `‖Dⁱ F(x)‖ ≤ A t^(β - i)` for
`1 ≤ i ≤ n` and `‖F(x)⁻¹‖ ≤ A t^(-β)`, then `‖Dⁿ(F⁻¹)(x)‖ ≤ n! n! A^(2n+1) t^(-β-n)`. -/
theorem norm_iteratedFDeriv_inv_le_zpow {F : E → ℂ} {s : Set E} (hs : IsOpen s) {n : ℕ}
    (hF : ContDiffOn ℝ n F s) (hFs : ∀ y ∈ s, F y ≠ 0) {x : E} (hx : x ∈ s) {t A : ℝ}
    (ht : 0 < t) (hA : 1 ≤ A) {β : ℤ}
    (hD : ∀ i, 1 ≤ i → i ≤ n → ‖iteratedFDeriv ℝ i F x‖ ≤ A * t ^ (β - i))
    (hinv : ‖(F x)⁻¹‖ ≤ A * t ^ (-β)) :
    ‖iteratedFDeriv ℝ n (fun y ↦ (F y)⁻¹) x‖ ≤ n ! * n ! * A ^ (2 * n + 1) * t ^ (-β - n) := by
  set c : ℝ := t ^ (-β) with hc
  have hc0 : 0 < c := zpow_pos ht _
  set G : E → ℂ := fun y ↦ c • F y with hG
  have hGc : ContDiffOn ℝ n G s := hF.const_smul c
  have hGs : ∀ y ∈ s, IsUnit (G y) := fun y hy ↦
    (smul_ne_zero hc0.ne' (hFs y hy)).isUnit
  have hFx : ContDiffAt ℝ n F x := hF.contDiffAt (hs.mem_nhds hx)
  -- the rescaled function has derivatives bounded by `(A / t)^i` and inverse bounded by `A`
  have hDG : ∀ i, 1 ≤ i → i ≤ n → ‖iteratedFDeriv ℝ i G x‖ ≤ (A / t) ^ i := by
    intro i hi1 hin
    have hFi : ContDiffAt ℝ i F x := hFx.of_le (by exact_mod_cast hin)
    rw [hG, iteratedFDeriv_const_smul_apply' hFi, norm_smul, Real.norm_of_nonneg hc0.le]
    calc c * ‖iteratedFDeriv ℝ i F x‖ ≤ c * (A * t ^ (β - i)) :=
          mul_le_mul_of_nonneg_left (hD i hi1 hin) hc0.le
      _ = A * t ^ (-(i : ℤ)) := by
          rw [hc, ← mul_assoc, mul_comm (t ^ (-β)), mul_assoc, ← zpow_add₀ ht.ne']
          ring_nf
      _ ≤ A ^ i * t ^ (-(i : ℤ)) := by
          gcongr
          exact le_self_pow₀ hA (by omega)
      _ = (A / t) ^ i := by rw [zpow_neg, zpow_natCast, div_pow, div_eq_mul_inv]
  have hGinv : ‖Ring.inverse (G x)‖ ≤ A := by
    rw [Ring.inverse_eq_inv, hG, smul_inv₀, norm_smul, norm_inv, Real.norm_of_nonneg hc0.le]
    calc c⁻¹ * ‖(F x)⁻¹‖ ≤ c⁻¹ * (A * c) :=
          mul_le_mul_of_nonneg_left hinv (inv_nonneg.2 hc0.le)
      _ = A := by field_simp
  have hmain := norm_iteratedFDeriv_ringInverse_comp_le hs hGc hGs hx hDG
  -- `F⁻¹ = c • G⁻¹`
  have hfun : (fun y ↦ (F y)⁻¹) = c • fun y ↦ Ring.inverse (G y) := by
    funext y
    simp only [Pi.smul_apply, Ring.inverse_eq_inv, hG, smul_inv₀, smul_smul,
      mul_inv_cancel₀ hc0.ne', one_smul]
  have hGx : ContDiffAt ℝ n (fun y ↦ Ring.inverse (G y)) x :=
    (hGc.ringInverse hGs).contDiffAt (hs.mem_nhds hx)
  rw [hfun, iteratedFDeriv_const_smul_apply hGx, norm_smul, Real.norm_of_nonneg hc0.le]
  have hmax : max 1 ‖Ring.inverse (G x)‖ ^ (n + 1) ≤ A ^ (n + 1) :=
    pow_le_pow_left₀ (by positivity) (max_le hA hGinv) _
  calc c * ‖iteratedFDeriv ℝ n (fun y ↦ Ring.inverse (G y)) x‖
      ≤ c * (n ! * (n ! * A ^ (n + 1)) * (A / t) ^ n) := by
        refine mul_le_mul_of_nonneg_left (hmain.trans ?_) hc0.le
        gcongr
    _ = n ! * n ! * A ^ (2 * n + 1) * t ^ (-β - n) := by
        have ht' : t ^ (-β - (n : ℤ)) = c * (t ^ n)⁻¹ := by
          rw [hc, sub_eq_add_neg, zpow_add₀ ht.ne', zpow_neg t (n : ℤ), zpow_natCast]
        rw [ht', div_pow, show (2 * n + 1) = (n + 1) + n by ring, pow_add]
        ring

end Inverse
