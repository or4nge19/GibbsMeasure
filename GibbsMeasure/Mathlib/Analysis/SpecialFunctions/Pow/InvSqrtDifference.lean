/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Differences of a squared-normalised family

For a finite family of functions `b_γ` with values in `[−1, 1]` and square sum
`W = ∑_γ b_γ² ≥ 1/2`, the normalised functions `f / √W` (`|f| ≤ 1`) have first differences at most
`C (ν + 1) a` and mixed second differences at most `C (ν + 1)² (e + a²)`, where `ν` counts the
members not vanishing on the stencil, `a` bounds their first and `e` their second differences
(`exists_abs_div_sqrt_sum_sq_sub_le`, `exists_abs_div_sqrt_sum_sq_second_le`; one `C` for all
families). The inputs are
* the four-point Taylor bound `|φ w₃ − φ w₁ − φ w₂ + φ w₀| ≤ C₁ |w₃ − w₁ − w₂ + w₀| +
  C₂ ∑ᵢ (wᵢ − w₀)²` for `|φ'| ≤ C₁`, `|φ''| ≤ C₂` on a convex set
  (`Convex.abs_second_sub_le_of_hasDerivWithinAt`);
* the bounds of `t ↦ (√t)⁻¹` on `[1/2, ∞)` (`Real.exists_inv_sqrt_bounds`).

This is the discrete quotient rule for the squared normalisation `h = b / √W` of a partition of
unity (T. Bałaban, CMP 95 (1984), (1.118); rs61 (3.1), (3.5)).
-/

@[expose] public section

open Finset Set

/-- **The four-point second difference of a `C²` function on a convex set.** If
`|φ'| ≤ C₁` and `|φ''| ≤ C₂` on a convex `S ∋ w₀, w₁, w₂, w₃`, then
`|φ w₃ − φ w₁ − φ w₂ + φ w₀| ≤ C₁ |w₃ − w₁ − w₂ + w₀| + C₂ ((w₁ − w₀)² + (w₂ − w₀)² + (w₃ − w₀)²)`:
the first-order Taylor remainders at `w₀` are at most `C₂ (wᵢ − w₀)²`. Intended home:
`Mathlib/Analysis/Calculus/MeanValue.lean`. -/
theorem Convex.abs_second_sub_le_of_hasDerivWithinAt {φ φ' φ'' : ℝ → ℝ} {S : Set ℝ}
    (hS : Convex ℝ S) (h1 : ∀ t ∈ S, HasDerivWithinAt φ (φ' t) S t)
    (h2 : ∀ t ∈ S, HasDerivWithinAt φ' (φ'' t) S t) {C₁ C₂ : ℝ} (hC₁ : ∀ t ∈ S, |φ' t| ≤ C₁)
    (hC₂ : ∀ t ∈ S, |φ'' t| ≤ C₂) {w₀ w₁ w₂ w₃ : ℝ} (h₀ : w₀ ∈ S) (h₁ : w₁ ∈ S) (h₂ : w₂ ∈ S)
    (h₃ : w₃ ∈ S) :
    |φ w₃ - φ w₁ - φ w₂ + φ w₀| ≤
      C₁ * |w₃ - w₁ - w₂ + w₀| + C₂ * ((w₁ - w₀) ^ 2 + (w₂ - w₀) ^ 2 + (w₃ - w₀) ^ 2) := by
  have hlip : ∀ s ∈ S, ∀ t ∈ S, |φ' s - φ' t| ≤ C₂ * |s - t| := fun s hs t ht ↦ by
    have h := hS.norm_image_sub_le_of_norm_hasDerivWithin_le h2
      (fun u hu ↦ by rw [Real.norm_eq_abs]; exact hC₂ u hu) ht hs
    simpa [Real.norm_eq_abs] using h
  have htay : ∀ y ∈ S, |φ y - φ w₀ - φ' w₀ * (y - w₀)| ≤ C₂ * (y - w₀) ^ 2 := fun y hy ↦ by
    have hsub : Set.uIcc w₀ y ⊆ S := by
      rw [← segment_eq_uIcc]; exact hS.segment_subset h₀ hy
    have hd : ∀ t ∈ Set.uIcc w₀ y, HasDerivWithinAt (fun u ↦ φ u - φ' w₀ * u)
        (φ' t - φ' w₀) (Set.uIcc w₀ y) t := fun t ht ↦ by
      exact ((h1 t (hsub ht)).mono hsub).sub
        (((hasDerivWithinAt_id t _).const_mul (φ' w₀)).congr_deriv (mul_one _))
    have h := (convex_uIcc w₀ y).norm_image_sub_le_of_norm_hasDerivWithin_le hd
      (C := C₂ * |y - w₀|) (fun t ht ↦ by
        rw [Real.norm_eq_abs]
        refine (hlip t (hsub ht) w₀ h₀).trans ?_
        have hC₂0 : 0 ≤ C₂ := (abs_nonneg _).trans (hC₂ w₀ h₀)
        exact mul_le_mul_of_nonneg_left (abs_sub_left_of_mem_uIcc ht) hC₂0)
      Set.left_mem_uIcc Set.right_mem_uIcc
    rw [Real.norm_eq_abs, Real.norm_eq_abs, mul_assoc, abs_mul_abs_self, ← sq] at h
    calc |φ y - φ w₀ - φ' w₀ * (y - w₀)| = |φ y - φ' w₀ * y - (φ w₀ - φ' w₀ * w₀)| := by
          ring_nf
      _ ≤ C₂ * (y - w₀) ^ 2 := h
  have e : φ w₃ - φ w₁ - φ w₂ + φ w₀ = (φ w₃ - φ w₀ - φ' w₀ * (w₃ - w₀)) -
      (φ w₁ - φ w₀ - φ' w₀ * (w₁ - w₀)) - (φ w₂ - φ w₀ - φ' w₀ * (w₂ - w₀)) +
      φ' w₀ * (w₃ - w₁ - w₂ + w₀) := by ring
  rw [e]
  have t1 := htay w₁ h₁
  have t2 := htay w₂ h₂
  have t3 := htay w₃ h₃
  have t4 : |φ' w₀ * (w₃ - w₁ - w₂ + w₀)| ≤ C₁ * |w₃ - w₁ - w₂ + w₀| := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_right (hC₁ w₀ h₀) (abs_nonneg _)
  have a1 := abs_add_le ((φ w₃ - φ w₀ - φ' w₀ * (w₃ - w₀)) - (φ w₁ - φ w₀ - φ' w₀ * (w₁ - w₀)) -
    (φ w₂ - φ w₀ - φ' w₀ * (w₂ - w₀))) (φ' w₀ * (w₃ - w₁ - w₂ + w₀))
  have a2 := abs_sub ((φ w₃ - φ w₀ - φ' w₀ * (w₃ - w₀)) - (φ w₁ - φ w₀ - φ' w₀ * (w₁ - w₀)))
    (φ w₂ - φ w₀ - φ' w₀ * (w₂ - w₀))
  have a3 := abs_sub (φ w₃ - φ w₀ - φ' w₀ * (w₃ - w₀)) (φ w₁ - φ w₀ - φ' w₀ * (w₁ - w₀))
  linarith

/-- **The inverse square root on `[1/2, ∞)`**: one `K ≥ 0` bounds `(√t)⁻¹`, its Lipschitz
constant and its four-point second differences there (`t ↦ t^{−1/2}`, derivatives
`−t^{−3/2}/2` and `3 t^{−5/2}/4`; `Convex.abs_second_sub_le_of_hasDerivWithinAt`). Intended home:
`Mathlib/Analysis/SpecialFunctions/Pow/Deriv.lean`. -/
theorem Real.exists_inv_sqrt_bounds : ∃ K : ℝ, 0 ≤ K ∧ (∀ t : ℝ, 1 / 2 ≤ t → (√t)⁻¹ ≤ K) ∧
    (∀ s t : ℝ, 1 / 2 ≤ s → 1 / 2 ≤ t → |(√s)⁻¹ - (√t)⁻¹| ≤ K * |s - t|) ∧
    ∀ w₀ w₁ w₂ w₃ : ℝ, 1 / 2 ≤ w₀ → 1 / 2 ≤ w₁ → 1 / 2 ≤ w₂ → 1 / 2 ≤ w₃ →
      |(√w₃)⁻¹ - (√w₁)⁻¹ - (√w₂)⁻¹ + (√w₀)⁻¹| ≤
        K * (|w₃ - w₁ - w₂ + w₀| + ((w₁ - w₀) ^ 2 + (w₂ - w₀) ^ 2 + (w₃ - w₀) ^ 2)) := by
  have hφ : ∀ t : ℝ, 0 ≤ t → (√t)⁻¹ = t ^ (-(1 / 2) : ℝ) := fun t ht ↦ by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_neg ht]
  have hpow : ∀ q : ℝ, q ≤ 0 → ∀ t : ℝ, 1 / 2 ≤ t → t ^ q ≤ (1 / 2 : ℝ) ^ q := fun q hq t ht ↦
    Real.rpow_le_rpow_of_nonpos (by norm_num) ht hq
  set K₀ : ℝ := (1 / 2 : ℝ) ^ (-(1 / 2) : ℝ)
  set K₁ : ℝ := |(-(1 / 2) : ℝ)| * (1 / 2 : ℝ) ^ ((-(1 / 2) : ℝ) - 1)
  set K₂ : ℝ := |(-(1 / 2) : ℝ) * ((-(1 / 2) : ℝ) - 1)| * (1 / 2 : ℝ) ^ ((-(1 / 2) : ℝ) - 1 - 1)
  have hK₀ : 0 ≤ K₀ := by positivity
  have hK₁ : 0 ≤ K₁ := by positivity
  have hK₂ : 0 ≤ K₂ := by positivity
  have hS : Convex ℝ (Set.Ici (1 / 2 : ℝ)) := convex_Ici _
  have hne : ∀ t ∈ Set.Ici (1 / 2 : ℝ), t ≠ 0 := fun t ht ↦ by
    have : (1 / 2 : ℝ) ≤ t := ht
    positivity
  have h1 : ∀ t ∈ Set.Ici (1 / 2 : ℝ), HasDerivWithinAt (fun u : ℝ ↦ u ^ (-(1 / 2) : ℝ))
      ((-(1 / 2) : ℝ) * t ^ ((-(1 / 2) : ℝ) - 1)) (Set.Ici (1 / 2)) t := fun t ht ↦
    (Real.hasDerivAt_rpow_const (Or.inl (hne t ht))).hasDerivWithinAt
  have h2 : ∀ t ∈ Set.Ici (1 / 2 : ℝ), HasDerivWithinAt
      (fun u : ℝ ↦ (-(1 / 2) : ℝ) * u ^ ((-(1 / 2) : ℝ) - 1))
      ((-(1 / 2) : ℝ) * (((-(1 / 2) : ℝ) - 1) * t ^ ((-(1 / 2) : ℝ) - 1 - 1)))
      (Set.Ici (1 / 2)) t :=
    fun t ht ↦ ((Real.hasDerivAt_rpow_const (Or.inl (hne t ht))).const_mul _).hasDerivWithinAt
  have hb1 : ∀ t ∈ Set.Ici (1 / 2 : ℝ), |(-(1 / 2) : ℝ) * t ^ ((-(1 / 2) : ℝ) - 1)| ≤ K₁ :=
    fun t ht ↦ by
      have h0 : 0 ≤ t := le_trans (by norm_num) (show (1 / 2 : ℝ) ≤ t from ht)
      rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg h0 _)]
      exact mul_le_mul_of_nonneg_left (hpow _ (by norm_num) t ht) (abs_nonneg _)
  have hb2 : ∀ t ∈ Set.Ici (1 / 2 : ℝ),
      |(-(1 / 2) : ℝ) * (((-(1 / 2) : ℝ) - 1) * t ^ ((-(1 / 2) : ℝ) - 1 - 1))| ≤ K₂ :=
    fun t ht ↦ by
      have h0 : 0 ≤ t := le_trans (by norm_num) (show (1 / 2 : ℝ) ≤ t from ht)
      rw [← mul_assoc, abs_mul, abs_of_nonneg (Real.rpow_nonneg h0 _)]
      exact mul_le_mul_of_nonneg_left (hpow _ (by norm_num) t ht) (abs_nonneg _)
  refine ⟨K₀ + K₁ + K₂, by positivity, fun t ht ↦ ?_, fun s t hs ht ↦ ?_,
    fun w₀ w₁ w₂ w₃ h₀ h₁ h₂ h₃ ↦ ?_⟩
  · rw [hφ t (le_trans (by norm_num) ht)]
    linarith [hpow (-(1 / 2)) (by norm_num) t ht]
  · rw [hφ s (le_trans (by norm_num) hs), hφ t (le_trans (by norm_num) ht)]
    have h := hS.norm_image_sub_le_of_norm_hasDerivWithin_le h1
      (fun u hu ↦ by rw [Real.norm_eq_abs]; exact hb1 u hu) (show t ∈ Set.Ici (1 / 2) from ht)
      (show s ∈ Set.Ici (1 / 2) from hs)
    rw [Real.norm_eq_abs, Real.norm_eq_abs] at h
    exact h.trans (mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _))
  · rw [hφ w₀ (le_trans (by norm_num) h₀), hφ w₁ (le_trans (by norm_num) h₁),
      hφ w₂ (le_trans (by norm_num) h₂), hφ w₃ (le_trans (by norm_num) h₃)]
    refine (hS.abs_second_sub_le_of_hasDerivWithinAt h1 h2 hb1 hb2 h₀ h₁ h₂ h₃).trans ?_
    have hD := abs_nonneg (w₃ - w₁ - w₂ + w₀)
    have hQ : 0 ≤ (w₁ - w₀) ^ 2 + (w₂ - w₀) ^ 2 + (w₃ - w₀) ^ 2 := by positivity
    nlinarith

/-- **The discrete Leibniz rule for mixed second differences**: for values `fᵢ`, `gᵢ` at
`x, x + u, x + v, x + u + v`, `|Δ²(f g)| ≤ |Δ²f| |g₃| + |f₂ − f₀| |g₃ − g₂| + |f₁ − f₀| |g₃ − g₁|
+ |f₀| |Δ²g|`. -/
theorem abs_mul_sub_mul_sub_mul_add_mul_le (f₀ f₁ f₂ f₃ g₀ g₁ g₂ g₃ : ℝ) :
    |f₃ * g₃ - f₁ * g₁ - f₂ * g₂ + f₀ * g₀| ≤ |f₃ - f₁ - f₂ + f₀| * |g₃| +
      |f₂ - f₀| * |g₃ - g₂| + |f₁ - f₀| * |g₃ - g₁| + |f₀| * |g₃ - g₁ - g₂ + g₀| := by
  have e : f₃ * g₃ - f₁ * g₁ - f₂ * g₂ + f₀ * g₀ = (f₃ - f₁ - f₂ + f₀) * g₃ +
      (f₂ - f₀) * (g₃ - g₂) + (f₁ - f₀) * (g₃ - g₁) + f₀ * (g₃ - g₁ - g₂ + g₀) := by ring
  rw [e, ← abs_mul, ← abs_mul, ← abs_mul, ← abs_mul]
  exact (abs_add_le _ _).trans (add_le_add_left ((abs_add_le _ _).trans
    (add_le_add_left (abs_add_le _ _) _)) _) |>.trans_eq (by ring)

/-- **Mixed second differences of `1 − (1 − P)(1 − Q)`** (the Leibniz rule
`abs_mul_sub_mul_sub_mul_add_mul_le` for `(1 − P)(1 − Q)`): for `|1 − P₀|, |1 − Q₃| ≤ 1`,
`|Δ²(1 − (1 − P)(1 − Q))| ≤ |Δ²P| + |P₂ − P₀| |Q₃ − Q₂| + |P₁ − P₀| |Q₃ − Q₁| + |Δ²Q|`. -/
theorem abs_one_sub_one_sub_mul_second_le {P₀ P₁ P₂ P₃ Q₀ Q₁ Q₂ Q₃ : ℝ} (hP₀ : |1 - P₀| ≤ 1)
    (hQ₃ : |1 - Q₃| ≤ 1) :
    |(1 - (1 - P₃) * (1 - Q₃)) - (1 - (1 - P₁) * (1 - Q₁)) - (1 - (1 - P₂) * (1 - Q₂)) +
        (1 - (1 - P₀) * (1 - Q₀))| ≤ |P₃ - P₁ - P₂ + P₀| + |P₂ - P₀| * |Q₃ - Q₂| +
      |P₁ - P₀| * |Q₃ - Q₁| + |Q₃ - Q₁ - Q₂ + Q₀| := by
  have h := abs_mul_sub_mul_sub_mul_add_mul_le (1 - P₀) (1 - P₁) (1 - P₂) (1 - P₃) (1 - Q₀)
    (1 - Q₁) (1 - Q₂) (1 - Q₃)
  rw [show (1 - (1 - P₃) * (1 - Q₃)) - (1 - (1 - P₁) * (1 - Q₁)) - (1 - (1 - P₂) * (1 - Q₂)) +
      (1 - (1 - P₀) * (1 - Q₀)) = -((1 - P₃) * (1 - Q₃) - (1 - P₁) * (1 - Q₁) -
        (1 - P₂) * (1 - Q₂) + (1 - P₀) * (1 - Q₀)) by ring, abs_neg]
  refine h.trans ?_
  rw [show (1 - P₃) - (1 - P₁) - (1 - P₂) + (1 - P₀) = -(P₃ - P₁ - P₂ + P₀) by ring,
    show (1 - Q₃) - (1 - Q₁) - (1 - Q₂) + (1 - Q₀) = -(Q₃ - Q₁ - Q₂ + Q₀) by ring,
    show (1 - P₂) - (1 - P₀) = -(P₂ - P₀) by ring, show (1 - P₁) - (1 - P₀) = -(P₁ - P₀) by ring,
    show (1 - Q₃) - (1 - Q₂) = -(Q₃ - Q₂) by ring, show (1 - Q₃) - (1 - Q₁) = -(Q₃ - Q₁) by ring]
  simp only [abs_neg]
  have h1 := mul_le_of_le_one_right (abs_nonneg (P₃ - P₁ - P₂ + P₀)) hQ₃
  have h2 := mul_le_of_le_one_left (abs_nonneg (Q₃ - Q₁ - Q₂ + Q₀)) hP₀
  linarith

/-- **Mixed second differences of `(1 − Q) B`** (`abs_mul_sub_mul_sub_mul_add_mul_le`): for
`|1 − Q₀|, |B₃| ≤ 1`, `|Δ²((1 − Q) B)| ≤ |Δ²Q| + |Q₂ − Q₀| |B₃ − B₂| + |Q₁ − Q₀| |B₃ − B₁| +
|Δ²B|`. -/
theorem abs_one_sub_mul_second_le {Q₀ Q₁ Q₂ Q₃ B₀ B₁ B₂ B₃ : ℝ} (hQ₀ : |1 - Q₀| ≤ 1)
    (hB₃ : |B₃| ≤ 1) :
    |(1 - Q₃) * B₃ - (1 - Q₁) * B₁ - (1 - Q₂) * B₂ + (1 - Q₀) * B₀| ≤
      |Q₃ - Q₁ - Q₂ + Q₀| + |Q₂ - Q₀| * |B₃ - B₂| + |Q₁ - Q₀| * |B₃ - B₁| +
        |B₃ - B₁ - B₂ + B₀| := by
  refine (abs_mul_sub_mul_sub_mul_add_mul_le (1 - Q₀) (1 - Q₁) (1 - Q₂) (1 - Q₃) B₀ B₁ B₂
    B₃).trans ?_
  rw [show (1 - Q₃) - (1 - Q₁) - (1 - Q₂) + (1 - Q₀) = -(Q₃ - Q₁ - Q₂ + Q₀) by ring,
    show (1 - Q₂) - (1 - Q₀) = -(Q₂ - Q₀) by ring, show (1 - Q₁) - (1 - Q₀) = -(Q₁ - Q₀) by ring]
  simp only [abs_neg]
  have h1 := mul_le_of_le_one_right (abs_nonneg (Q₃ - Q₁ - Q₂ + Q₀)) hB₃
  have h2 := mul_le_of_le_one_left (abs_nonneg (B₃ - B₁ - B₂ + B₀)) hQ₀
  linarith

/-- **A sum with few nonzero terms**: if the terms off `{γ ∈ s | P γ}` vanish, at most `ν` members
satisfy `P` and those terms are at most `B` in absolute value, then `|∑_{γ ∈ s} F γ| ≤ ν B`. -/
theorem Finset.abs_sum_le_mul_of_card_filter_le {κ : Type*} {s : Finset κ} {P : κ → Prop}
    [DecidablePred P] {F : κ → ℝ} {ν : ℕ} {B : ℝ} (hν : #(s.filter P) ≤ ν)
    (h0 : ∀ γ ∈ s, ¬ P γ → F γ = 0) (hB : ∀ γ ∈ s, P γ → |F γ| ≤ B) (hB0 : 0 ≤ B) :
    |∑ γ ∈ s, F γ| ≤ ν * B := by
  rw [← sum_filter_of_ne fun γ hγ hF ↦ by_contra fun hP ↦ hF (h0 γ hγ hP)]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  refine (sum_le_sum fun γ hγ ↦ hB γ (mem_filter.1 hγ).1 (mem_filter.1 hγ).2).trans ?_
  rw [sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hν) hB0

/-- **First differences of a squared-normalised family.** One `C ≥ 0` for every finite family
`b_γ` (`γ ∈ s`) of functions on `G` with `|b_γ| ≤ 1`: if `W = ∑_{γ ∈ s} b_γ² ≥ 1/2` at `x` and
`x + u`, at most `ν` members do not vanish at both points, their differences along `u` at `x` are
at most `a`, and `|f x| ≤ 1`, `|f (x + u) − f x| ≤ a`, then
`|f (x + u) / √W(x + u) − f x / √W(x)| ≤ C (ν + 1) a`. -/
theorem exists_abs_div_sqrt_sum_sq_sub_le : ∃ C : ℝ, 0 ≤ C ∧
    ∀ {κ G : Type*} [Add G] (s : Finset κ) (b : κ → G → ℝ) (f : G → ℝ) (x u : G) (ν : ℕ)
      (a : ℝ), (∀ γ ∈ s, ∀ y, |b γ y| ≤ 1) →
      #(s.filter fun γ ↦ b γ x ≠ 0 ∨ b γ (x + u) ≠ 0) ≤ ν →
      (∀ γ ∈ s, b γ x ≠ 0 ∨ b γ (x + u) ≠ 0 → |b γ (x + u) - b γ x| ≤ a) →
      |f x| ≤ 1 → |f (x + u) - f x| ≤ a →
      1 / 2 ≤ ∑ γ ∈ s, b γ x ^ 2 → 1 / 2 ≤ ∑ γ ∈ s, b γ (x + u) ^ 2 →
      |f (x + u) / √(∑ γ ∈ s, b γ (x + u) ^ 2) - f x / √(∑ γ ∈ s, b γ x ^ 2)| ≤
        C * (ν + 1) * a := by
  obtain ⟨K, hK0, hK, hKl, -⟩ := Real.exists_inv_sqrt_bounds
  refine ⟨3 * K, by positivity, fun {κ G} _ s b f x u ν a hb hν ha hf hfa hW₀ hW₁ ↦ ?_⟩
  have ha0 : 0 ≤ a := (abs_nonneg _).trans hfa
  have hWd : |∑ γ ∈ s, b γ (x + u) ^ 2 - ∑ γ ∈ s, b γ x ^ 2| ≤ ν * (2 * a) := by
    rw [← sum_sub_distrib]
    refine abs_sum_le_mul_of_card_filter_le hν (fun γ _ hP ↦ ?_) (fun γ hγ hP ↦ ?_) (by positivity)
    · push Not at hP
      rw [hP.1, hP.2]; ring
    · rw [sq_sub_sq, abs_mul, mul_comm]
      have h2 : |b γ (x + u) + b γ x| ≤ 2 :=
        (abs_add_le _ _).trans (by linarith [hb γ hγ (x + u), hb γ hγ x])
      exact (mul_le_mul (ha γ hγ hP) h2 (abs_nonneg _) ha0).trans_eq (mul_comm _ _)
  generalize ∑ γ ∈ s, b γ (x + u) ^ 2 = W₁ at hW₁ hWd ⊢
  generalize ∑ γ ∈ s, b γ x ^ 2 = W₀ at hW₀ hWd ⊢
  have hg₁ : |(√W₁)⁻¹| ≤ K := by
    rw [abs_of_nonneg (inv_nonneg.2 (Real.sqrt_nonneg _))]; exact hK W₁ hW₁
  have hgd := hKl W₁ W₀ hW₁ hW₀
  have e : f (x + u) / √W₁ - f x / √W₀ =
      (f (x + u) - f x) * (√W₁)⁻¹ + f x * ((√W₁)⁻¹ - (√W₀)⁻¹) := by ring
  rw [e]
  have hn : (0 : ℝ) ≤ ν := Nat.cast_nonneg ν
  calc _ ≤ |f (x + u) - f x| * |(√W₁)⁻¹| + |f x| * |(√W₁)⁻¹ - (√W₀)⁻¹| := by
        rw [← abs_mul, ← abs_mul]; exact abs_add_le _ _
    _ ≤ a * K + 1 * (K * (ν * (2 * a))) := by
        gcongr
        exact hgd.trans (mul_le_mul_of_nonneg_left hWd hK0)
    _ ≤ 3 * K * (ν + 1) * a := by nlinarith [mul_nonneg hK0 ha0, mul_nonneg (mul_nonneg hK0 ha0) hn]

/-- **Mixed second differences of a squared-normalised family.** One `C ≥ 0` for every finite
family `b_γ` (`γ ∈ s`) of functions on `G` with `|b_γ| ≤ 1`: if `W = ∑_{γ ∈ s} b_γ² ≥ 1/2` at the
four sites `x, x + u, x + v, x + u + v`, at most `ν` members do not vanish on them, the four edge
differences of each such member are at most `a` and its mixed second difference at most `e`, and
`|f x| ≤ 1`, `|f (x + u) − f x|, |f (x + v) − f x| ≤ a`, `|Δ²f| ≤ e`, then the normalised
`h = f / √W` has `|h(x + u + v) − h(x + u) − h(x + v) + h(x)| ≤ C (ν + 1)² (e + a²)`. -/
theorem exists_abs_div_sqrt_sum_sq_second_le : ∃ C : ℝ, 0 ≤ C ∧
    ∀ {κ G : Type*} [Add G] (s : Finset κ) (b : κ → G → ℝ) (f : G → ℝ) (x u v : G) (ν : ℕ)
      (a e : ℝ), (∀ γ ∈ s, ∀ y, |b γ y| ≤ 1) →
      #(s.filter fun γ ↦ b γ x ≠ 0 ∨ b γ (x + u) ≠ 0 ∨ b γ (x + v) ≠ 0 ∨ b γ (x + u + v) ≠ 0) ≤
        ν →
      (∀ γ ∈ s, b γ x ≠ 0 ∨ b γ (x + u) ≠ 0 ∨ b γ (x + v) ≠ 0 ∨ b γ (x + u + v) ≠ 0 →
        |b γ (x + u) - b γ x| ≤ a ∧ |b γ (x + v) - b γ x| ≤ a ∧
        |b γ (x + u + v) - b γ (x + u)| ≤ a ∧ |b γ (x + u + v) - b γ (x + v)| ≤ a ∧
        |b γ (x + u + v) - b γ (x + u) - b γ (x + v) + b γ x| ≤ e) →
      |f x| ≤ 1 → |f (x + u) - f x| ≤ a → |f (x + v) - f x| ≤ a →
      |f (x + u + v) - f (x + u) - f (x + v) + f x| ≤ e →
      1 / 2 ≤ ∑ γ ∈ s, b γ x ^ 2 → 1 / 2 ≤ ∑ γ ∈ s, b γ (x + u) ^ 2 →
      1 / 2 ≤ ∑ γ ∈ s, b γ (x + v) ^ 2 → 1 / 2 ≤ ∑ γ ∈ s, b γ (x + u + v) ^ 2 →
      |f (x + u + v) / √(∑ γ ∈ s, b γ (x + u + v) ^ 2) -
          f (x + u) / √(∑ γ ∈ s, b γ (x + u) ^ 2) - f (x + v) / √(∑ γ ∈ s, b γ (x + v) ^ 2) +
          f x / √(∑ γ ∈ s, b γ x ^ 2)| ≤ C * (ν + 1) ^ 2 * (e + a ^ 2) := by
  obtain ⟨K, hK0, hK, hKl, hK2⟩ := Real.exists_inv_sqrt_bounds
  refine ⟨24 * K, by positivity, fun {κ G} _ s b f x u v ν a e hb hν hbd hf hfu hfv hfe
    hW₀ hW₁ hW₂ hW₃ ↦ ?_⟩
  have ha0 : 0 ≤ a := (abs_nonneg _).trans hfu
  have he0 : 0 ≤ e := (abs_nonneg _).trans hfe
  have hn : (0 : ℝ) ≤ ν := Nat.cast_nonneg ν
  have hz : ∀ γ ∈ s, ¬ (b γ x ≠ 0 ∨ b γ (x + u) ≠ 0 ∨ b γ (x + v) ≠ 0 ∨ b γ (x + u + v) ≠ 0) →
      b γ x = 0 ∧ b γ (x + u) = 0 ∧ b γ (x + v) = 0 ∧ b γ (x + u + v) = 0 := fun γ _ hP ↦ by
    push Not at hP; exact hP
  have hedge : ∀ y z : G, (∀ γ ∈ s, ¬ (b γ x ≠ 0 ∨ b γ (x + u) ≠ 0 ∨ b γ (x + v) ≠ 0 ∨
      b γ (x + u + v) ≠ 0) → b γ z = 0 ∧ b γ y = 0) →
      (∀ γ ∈ s, (b γ x ≠ 0 ∨ b γ (x + u) ≠ 0 ∨ b γ (x + v) ≠ 0 ∨ b γ (x + u + v) ≠ 0) →
        |b γ z - b γ y| ≤ a) →
      |∑ γ ∈ s, b γ z ^ 2 - ∑ γ ∈ s, b γ y ^ 2| ≤ ν * (2 * a) := fun y z h0 h1 ↦ by
    rw [← sum_sub_distrib]
    refine abs_sum_le_mul_of_card_filter_le hν (fun γ hγ hP ↦ ?_) (fun γ hγ hP ↦ ?_)
      (by positivity)
    · rw [(h0 γ hγ hP).1, (h0 γ hγ hP).2]; ring
    · rw [sq_sub_sq, abs_mul, mul_comm]
      have h2 : |b γ z + b γ y| ≤ 2 :=
        (abs_add_le _ _).trans (by linarith [hb γ hγ z, hb γ hγ y])
      exact (mul_le_mul (h1 γ hγ hP) h2 (abs_nonneg _) ha0).trans_eq (mul_comm _ _)
  have e₁₀ := hedge x (x + u) (fun γ hγ hP ↦ ⟨(hz γ hγ hP).2.1, (hz γ hγ hP).1⟩)
    fun γ hγ hP ↦ (hbd γ hγ hP).1
  have e₂₀ := hedge x (x + v) (fun γ hγ hP ↦ ⟨(hz γ hγ hP).2.2.1, (hz γ hγ hP).1⟩)
    fun γ hγ hP ↦ (hbd γ hγ hP).2.1
  have e₃₁ := hedge (x + u) (x + u + v) (fun γ hγ hP ↦ ⟨(hz γ hγ hP).2.2.2, (hz γ hγ hP).2.1⟩)
    fun γ hγ hP ↦ (hbd γ hγ hP).2.2.1
  have e₃₂ := hedge (x + v) (x + u + v)
    (fun γ hγ hP ↦ ⟨(hz γ hγ hP).2.2.2, (hz γ hγ hP).2.2.1⟩) fun γ hγ hP ↦ (hbd γ hγ hP).2.2.2.1
  have hDW : |∑ γ ∈ s, b γ (x + u + v) ^ 2 - ∑ γ ∈ s, b γ (x + u) ^ 2 -
      ∑ γ ∈ s, b γ (x + v) ^ 2 + ∑ γ ∈ s, b γ x ^ 2| ≤ ν * (2 * e + 2 * a ^ 2) := by
    rw [← sum_sub_distrib, ← sum_sub_distrib, ← sum_add_distrib]
    refine abs_sum_le_mul_of_card_filter_le hν (fun γ hγ hP ↦ ?_) (fun γ hγ hP ↦ ?_)
      (by positivity)
    · obtain ⟨h0, h1, h2, h3⟩ := hz γ hγ hP
      rw [h0, h1, h2, h3]; ring
    · obtain ⟨d1, d2, d3, d4, d5⟩ := hbd γ hγ hP
      have h := abs_mul_sub_mul_sub_mul_add_mul_le (b γ x) (b γ (x + u)) (b γ (x + v))
        (b γ (x + u + v)) (b γ x) (b γ (x + u)) (b γ (x + v)) (b γ (x + u + v))
      simp only [← sq] at h
      refine h.trans ?_
      have hb3 := hb γ hγ (x + u + v)
      have hb0 := hb γ hγ x
      have hd5 := abs_nonneg (b γ (x + u + v) - b γ (x + u) - b γ (x + v) + b γ x)
      calc _ ≤ e * 1 + a * a + a * a + 1 * e := by gcongr
        _ = 2 * e + 2 * a ^ 2 := by ring
  generalize ∑ γ ∈ s, b γ (x + u + v) ^ 2 = W₃ at hW₃ e₃₁ e₃₂ hDW ⊢
  generalize ∑ γ ∈ s, b γ (x + u) ^ 2 = W₁ at hW₁ e₁₀ e₃₁ hDW ⊢
  generalize ∑ γ ∈ s, b γ (x + v) ^ 2 = W₂ at hW₂ e₂₀ e₃₂ hDW ⊢
  generalize ∑ γ ∈ s, b γ x ^ 2 = W₀ at hW₀ e₁₀ e₂₀ hDW ⊢
  have e₃₀ : |W₃ - W₀| ≤ 2 * (ν * (2 * a)) := by
    calc |W₃ - W₀| = |(W₃ - W₁) + (W₁ - W₀)| := by ring_nf
      _ ≤ |W₃ - W₁| + |W₁ - W₀| := abs_add_le _ _
      _ ≤ _ := by linarith
  have hsq : ∀ t B : ℝ, |t| ≤ B → t ^ 2 ≤ B ^ 2 := fun t B h ↦ by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h 2
  have hDg : |(√W₃)⁻¹ - (√W₁)⁻¹ - (√W₂)⁻¹ + (√W₀)⁻¹| ≤
      K * (ν * (2 * e + 2 * a ^ 2) + ((ν * (2 * a)) ^ 2 + (ν * (2 * a)) ^ 2 +
        (2 * (ν * (2 * a))) ^ 2)) := by
    refine (hK2 W₀ W₁ W₂ W₃ hW₀ hW₁ hW₂ hW₃).trans (mul_le_mul_of_nonneg_left ?_ hK0)
    exact add_le_add hDW (add_le_add (add_le_add (hsq _ _ e₁₀) (hsq _ _ e₂₀)) (hsq _ _ e₃₀))
  have hg₃ : |(√W₃)⁻¹| ≤ K := by
    rw [abs_of_nonneg (inv_nonneg.2 (Real.sqrt_nonneg _))]; exact hK W₃ hW₃
  have hg₃₂ := (hKl W₃ W₂ hW₃ hW₂).trans (mul_le_mul_of_nonneg_left e₃₂ hK0)
  have hg₃₁ := (hKl W₃ W₁ hW₃ hW₁).trans (mul_le_mul_of_nonneg_left e₃₁ hK0)
  simp only [div_eq_mul_inv]
  refine (abs_mul_sub_mul_sub_mul_add_mul_le _ _ _ _ _ _ _ _).trans ?_
  calc _ ≤ e * K + a * (K * (ν * (2 * a))) + a * (K * (ν * (2 * a))) +
        1 * (K * (ν * (2 * e + 2 * a ^ 2) + ((ν * (2 * a)) ^ 2 + (ν * (2 * a)) ^ 2 +
          (2 * (ν * (2 * a))) ^ 2))) := by gcongr
    _ ≤ 24 * K * (ν + 1) ^ 2 * (e + a ^ 2) := by
        have : 24 * K * (ν + 1) ^ 2 * (e + a ^ 2) - (e * K + a * (K * (ν * (2 * a))) +
            a * (K * (ν * (2 * a))) + 1 * (K * (ν * (2 * e + 2 * a ^ 2) +
              ((ν * (2 * a)) ^ 2 + (ν * (2 * a)) ^ 2 + (2 * (ν * (2 * a))) ^ 2)))) =
            K * (e * (24 * ν ^ 2 + 46 * ν + 23) + a ^ 2 * (42 * ν + 24)) := by ring
        have h0 : 0 ≤ K * (e * (24 * ν ^ 2 + 46 * ν + 23) + a ^ 2 * (42 * ν + 24)) := by
          positivity
        linarith
