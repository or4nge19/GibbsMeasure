/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.SpecialFunctions.MulExpNeg
public import Mathlib.Analysis.Calculus.MeanValue

/-!
# The uniform increment from a depth-free response kernel

The increment of an observable along a twisted path, `Φ(e^{i ξ A} U) - Φ(U)`, is the integral of
`d/dt Φ(U_t) = ∑_{b} ℓ_b^d K_t(b) σ_t(b)`: a response kernel `K` (the derivative of the coarse
observable, DFK) paired with the potential-normalized block differential `σ` of the recentered
field (research note RS2 §2.3, (2.15b)). This file proves the estimate of RS2 (2.19)–(2.26) from
three hypotheses on that representation:

* **DFK** (RS6 Theorem 1): `‖K_t(b)‖ ≤ C_K ℓ_b^{-d} e^{-κ D(b)}`, `D(b)` the hierarchy distance
  of the source `b` to the observation, `κ` at most the response rate;
* **near sources** (RS2 (2.19)): `‖σ_t(b)‖ ≤ 4 d c_Q α λ² (D(b) + d + 1)`;
* **far sources** (RS2 (2.16), (2.18), (2.22)): `‖σ_t(b)‖ ≤ 2 c_Q ℓ_b C_A (1 + M) α λ` and
  `D(b) ≥ M / (2 λ) - d`;

with the source sum `∑_b e^{-(κ/2) D(b)} ≤ S` (RS2 (2.9), on the tower
`LatticeGauge.TruncatedResponseTower.sum_exp_neg_dist_le`), `0 < λ ≤ 1`, `ℓ_b ≤ 1` and
`κ M ≥ 4` (the floor `δ₀ M ≥ 32` for `κ = δ₀ / 8`). Then
(`LatticeGauge.uniformIncrement_of_depthFreeKernel`)

  `‖Φ(1) - Φ(0)‖ ≤ (C_near + C_far) α λ² ≤ ½ C_IV α λ²`,

with the constants of RS2 (2.10) (`LatticeGauge.nearIncrementConstant`,
`LatticeGauge.farIncrementConstant`, `LatticeGauge.incrementConstant`), which contain neither `M`
nor the depth. The two scale checks are the source-volume cancellation `ℓ^d ℓ^{-d} = 1` and the
far tail `e^{-q/λ} ≤ e^{-q/2} λ` (`Real.exp_neg_div_le_exp_neg_half_mul`).

**Not in this file:** the hypotheses themselves on the actual objects: DFK (RS6 Theorem 1, the
CMP 102b analytic data on nested domains), the block-average differential bound (2.16)
(CMP 98 Propositions 6–7), the recentered field bounds (2.17)–(2.18) and the recentering (2.15)
by the gauge covariance of the minimizer, which give CMP 109 condition (iv).

## References

* T. Bałaban, CMP 109 (1987), 249, condition (iv), (1.15)–(1.16).
-/

@[expose] public section

open Finset Real Set

namespace LatticeGauge

/-- **The near constant** of RS2 (2.10): `4 d c_Q C_K S (d + 1 + 2 (e κ)⁻¹)`. -/
noncomputable def nearIncrementConstant (d : ℕ) (cQ CK S κ : ℝ) : ℝ :=
  4 * d * cQ * CK * S * (d + 1 + 2 * (exp 1 * κ)⁻¹)

/-- **The far constant** of RS2 (2.10): `2 c_Q C_K C_A S e^{κ d / 2} (1 + 8 (e κ)⁻¹)`. -/
noncomputable def farIncrementConstant (d : ℕ) (cQ CK CA S κ : ℝ) : ℝ :=
  2 * cQ * CK * CA * S * exp (κ * d / 2) * (1 + 8 * (exp 1 * κ)⁻¹)

/-- **The increment constant** `C_IV = max (4 C₁₄) (2 (C_near + C_far))` of RS2 (2.10), with the
real-factor constant `C₁₄ = 9 (2 d + 2)` of [CA]. -/
noncomputable def incrementConstant (d : ℕ) (cQ CK CA S κ : ℝ) : ℝ :=
  max (4 * (9 * (2 * d + 2))) (2 * (nearIncrementConstant d cQ CK S κ +
    farIncrementConstant d cQ CK CA S κ))

variable {β F G : Type*} [Fintype β] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- **One source** (RS2 (2.19)–(2.25)): under DFK and the near/far bounds, the contribution of a
source is at most `(N_near + N_far) α λ² e^{-(κ/2) D(b)}`, `N = C / S`. -/
theorem norm_smul_apply_le_of_near_far {d : ℕ} {cQ CK CA κ M l α ℓ D : ℝ} (K : G →L[ℝ] F)
    (σ : G) (near : Prop) (hκ : 0 < κ) (hcQ : 0 ≤ cQ) (hCK : 0 ≤ CK) (hCA : 0 ≤ CA)
    (hα : 0 ≤ α) (hl : 0 < l) (hl1 : l ≤ 1) (hM : 0 ≤ M) (hMκ : 4 ≤ κ * M) (hℓ : 0 < ℓ)
    (hℓ1 : ℓ ≤ 1) (hD : 0 ≤ D) (hK : ‖K‖ ≤ CK * (ℓ ^ d)⁻¹ * exp (-(κ * D)))
    (hnear : near → ‖σ‖ ≤ 4 * d * cQ * α * l ^ 2 * (D + d + 1))
    (hfar : ¬ near → ‖σ‖ ≤ 2 * cQ * ℓ * CA * (1 + M) * α * l)
    (hfarD : ¬ near → M / (2 * l) - d ≤ D) :
    ‖ℓ ^ d • K σ‖ ≤ (4 * d * cQ * CK * (d + 1 + 2 * (exp 1 * κ)⁻¹) +
      2 * cQ * CK * CA * exp (κ * d / 2) * (1 + 8 * (exp 1 * κ)⁻¹)) * α * l ^ 2 *
        exp (-(κ / 2 * D)) := by
  have hℓd : 0 < ℓ ^ d := pow_pos hℓ d
  have he := exp_pos (-(κ / 2 * D))
  have hNn : 0 ≤ 4 * d * cQ * CK * (d + 1 + 2 * (exp 1 * κ)⁻¹) := by positivity
  have hNf : 0 ≤ 2 * cQ * CK * CA * exp (κ * d / 2) * (1 + 8 * (exp 1 * κ)⁻¹) := by positivity
  -- the source-volume cancellation
  have h₀ : ‖ℓ ^ d • K σ‖ ≤ CK * exp (-(κ * D)) * ‖σ‖ := by
    rw [norm_smul, Real.norm_of_nonneg hℓd.le]
    calc ℓ ^ d * ‖K σ‖ ≤ ℓ ^ d * (CK * (ℓ ^ d)⁻¹ * exp (-(κ * D)) * ‖σ‖) :=
          mul_le_mul_of_nonneg_left ((K.le_opNorm σ).trans
            (mul_le_mul_of_nonneg_right hK (norm_nonneg _))) hℓd.le
      _ = CK * exp (-(κ * D)) * ‖σ‖ := by field_simp
  by_cases hn : near
  · -- a near source
    have h₁ := add_mul_exp_neg_mul_le hκ hD (by positivity : (0 : ℝ) ≤ d + 1)
    refine h₀.trans ?_
    calc CK * exp (-(κ * D)) * ‖σ‖
        ≤ CK * exp (-(κ * D)) * (4 * d * cQ * α * l ^ 2 * (D + d + 1)) := by
          gcongr
          exact hnear hn
      _ = 4 * d * cQ * CK * α * l ^ 2 * ((D + (d + 1)) * exp (-(κ * D))) := by ring
      _ ≤ 4 * d * cQ * CK * α * l ^ 2 *
          ((d + 1 + 2 * (exp 1 * κ)⁻¹) * exp (-(κ / 2 * D))) := by gcongr
      _ = 4 * d * cQ * CK * (d + 1 + 2 * (exp 1 * κ)⁻¹) * α * l ^ 2 * exp (-(κ / 2 * D)) := by
          ring
      _ ≤ _ := by gcongr; linarith
  · -- a far source
    have hsplit : exp (-(κ * D)) = exp (-(κ / 2 * D)) * exp (-(κ / 2 * D)) := by
      rw [← exp_add]
      ring_nf
    have hq : 1 ≤ κ * M / 4 := by linarith
    have hfarexp : exp (-(κ / 2 * D)) ≤ exp (κ * d / 2) * (exp (-(κ * M / 8)) * l) := by
      have h₂ := exp_neg_div_le_exp_neg_half_mul hq hl hl1
      calc exp (-(κ / 2 * D)) ≤ exp (-(κ / 2 * (M / (2 * l) - d))) :=
            exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_left (hfarD hn) (by positivity)))
        _ = exp (κ * d / 2) * exp (-(κ * M / 4 / l)) := by
            rw [← exp_add]
            congr 1
            field_simp
            ring
        _ ≤ exp (κ * d / 2) * (exp (-(κ * M / 4 / 2)) * l) := by gcongr
        _ = exp (κ * d / 2) * (exp (-(κ * M / 8)) * l) := by ring_nf
    have hM₁ := add_one_mul_exp_neg_mul_le (by positivity : 0 < κ / 8) hM
    have hM₁' : (1 + M) * exp (-(κ * M / 8)) ≤ 1 + 8 * (exp 1 * κ)⁻¹ := by
      have e₁ : κ / 8 * M = κ * M / 8 := by ring
      have e₂ : (exp 1 * (κ / 8))⁻¹ = 8 * (exp 1 * κ)⁻¹ := by field_simp
      rwa [e₁, e₂] at hM₁
    refine h₀.trans ?_
    calc CK * exp (-(κ * D)) * ‖σ‖
        ≤ CK * exp (-(κ * D)) * (2 * cQ * 1 * CA * (1 + M) * α * l) := by
          gcongr
          exact (hfar hn).trans (by gcongr)
      _ = 2 * cQ * CK * CA * α * l * exp (-(κ / 2 * D)) * ((1 + M) * exp (-(κ / 2 * D))) := by
          rw [hsplit]
          ring
      _ ≤ 2 * cQ * CK * CA * α * l * exp (-(κ / 2 * D)) *
          ((1 + M) * (exp (κ * d / 2) * (exp (-(κ * M / 8)) * l))) := by gcongr
      _ = 2 * cQ * CK * CA * exp (κ * d / 2) * ((1 + M) * exp (-(κ * M / 8))) * α * l ^ 2 *
          exp (-(κ / 2 * D)) := by ring
      _ ≤ 2 * cQ * CK * CA * exp (κ * d / 2) * (1 + 8 * (exp 1 * κ)⁻¹) * α * l ^ 2 *
          exp (-(κ / 2 * D)) := by gcongr
      _ ≤ _ := by gcongr; linarith

/-- **The kernel sum** (RS2 (2.20)–(2.26)): under DFK, the near/far bounds and the source sum
`∑_b e^{-(κ/2) D(b)} ≤ S`, `‖∑_b ℓ_b^d K(b) σ(b)‖ ≤ (C_near + C_far) α λ²`. -/
theorem norm_sum_smul_apply_le_of_near_far {d : ℕ} {cQ CK CA S κ M l α : ℝ}
    (K : β → G →L[ℝ] F) (σ : β → G) (ℓ D : β → ℝ) (near : β → Prop) (hκ : 0 < κ)
    (hcQ : 0 ≤ cQ) (hCK : 0 ≤ CK) (hCA : 0 ≤ CA) (hα : 0 ≤ α) (hl : 0 < l) (hl1 : l ≤ 1)
    (hM : 0 ≤ M) (hMκ : 4 ≤ κ * M) (hℓ : ∀ b, 0 < ℓ b) (hℓ1 : ∀ b, ℓ b ≤ 1)
    (hD : ∀ b, 0 ≤ D b) (hK : ∀ b, ‖K b‖ ≤ CK * (ℓ b ^ d)⁻¹ * exp (-(κ * D b)))
    (hS : ∑ b, exp (-(κ / 2 * D b)) ≤ S)
    (hnear : ∀ b, near b → ‖σ b‖ ≤ 4 * d * cQ * α * l ^ 2 * (D b + d + 1))
    (hfar : ∀ b, ¬ near b → ‖σ b‖ ≤ 2 * cQ * ℓ b * CA * (1 + M) * α * l)
    (hfarD : ∀ b, ¬ near b → M / (2 * l) - d ≤ D b) :
    ‖∑ b, ℓ b ^ d • K b (σ b)‖ ≤
      (nearIncrementConstant d cQ CK S κ + farIncrementConstant d cQ CK CA S κ) * α * l ^ 2 := by
  set N := 4 * d * cQ * CK * (d + 1 + 2 * (exp 1 * κ)⁻¹) +
    2 * cQ * CK * CA * exp (κ * d / 2) * (1 + 8 * (exp 1 * κ)⁻¹)
  have hN : 0 ≤ N := by positivity
  calc ‖∑ b, ℓ b ^ d • K b (σ b)‖ ≤ ∑ b, ‖ℓ b ^ d • K b (σ b)‖ := norm_sum_le _ _
    _ ≤ ∑ b, N * α * l ^ 2 * exp (-(κ / 2 * D b)) := sum_le_sum fun b _ ↦
        norm_smul_apply_le_of_near_far (K b) (σ b) (near b) hκ hcQ hCK hCA hα hl hl1 hM hMκ
          (hℓ b) (hℓ1 b) (hD b) (hK b) (hnear b) (hfar b) (hfarD b)
    _ = N * α * l ^ 2 * ∑ b, exp (-(κ / 2 * D b)) := by rw [mul_sum]
    _ ≤ N * α * l ^ 2 * S := by gcongr
    _ = _ := by
        simp only [N, nearIncrementConstant, farIncrementConstant]
        ring

/-- **The uniform increment from a depth-free kernel** (RS2 §2.3, (2.26); [CA] 4.5
lem-uniform-increment, the CA-O4 leaf): if along `t ∈ [0, 1]` the observable has derivative
`∑_b ℓ_b^d K_t(b) σ_t(b)` with DFK and the near/far bounds uniformly in `t`, then
`‖Φ(1) - Φ(0)‖ ≤ ½ C_IV α λ²`, with `C_IV` independent of `M` and of the depth. -/
theorem uniformIncrement_of_depthFreeKernel {d : ℕ} {cQ CK CA S κ M l α : ℝ} {Φ : ℝ → F}
    (K : ℝ → β → G →L[ℝ] F) (σ : ℝ → β → G) (ℓ D : β → ℝ) (near : β → Prop) (hκ : 0 < κ)
    (hcQ : 0 ≤ cQ) (hCK : 0 ≤ CK) (hCA : 0 ≤ CA) (hα : 0 ≤ α) (hl : 0 < l) (hl1 : l ≤ 1)
    (hM : 0 ≤ M) (hMκ : 4 ≤ κ * M) (hℓ : ∀ b, 0 < ℓ b) (hℓ1 : ∀ b, ℓ b ≤ 1)
    (hD : ∀ b, 0 ≤ D b) (hS : ∑ b, exp (-(κ / 2 * D b)) ≤ S)
    (hΦ : ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt Φ (∑ b, ℓ b ^ d • K t b (σ t b)) (Icc (0 : ℝ) 1) t)
    (hK : ∀ t ∈ Icc (0 : ℝ) 1, ∀ b, ‖K t b‖ ≤ CK * (ℓ b ^ d)⁻¹ * exp (-(κ * D b)))
    (hnear : ∀ t ∈ Icc (0 : ℝ) 1, ∀ b, near b →
      ‖σ t b‖ ≤ 4 * d * cQ * α * l ^ 2 * (D b + d + 1))
    (hfar : ∀ t ∈ Icc (0 : ℝ) 1, ∀ b, ¬ near b →
      ‖σ t b‖ ≤ 2 * cQ * ℓ b * CA * (1 + M) * α * l)
    (hfarD : ∀ b, ¬ near b → M / (2 * l) - d ≤ D b) :
    ‖Φ 1 - Φ 0‖ ≤ incrementConstant d cQ CK CA S κ / 2 * α * l ^ 2 := by
  have h := norm_image_sub_le_of_norm_deriv_le_segment_01' hΦ fun t ht ↦
    norm_sum_smul_apply_le_of_near_far (K t) (σ t) ℓ D near hκ hcQ hCK hCA hα hl hl1 hM hMκ hℓ
      hℓ1 hD (hK t (Ico_subset_Icc_self ht)) hS (hnear t (Ico_subset_Icc_self ht))
      (hfar t (Ico_subset_Icc_self ht)) hfarD
  refine h.trans ?_
  gcongr
  rw [le_div_iff₀ (by norm_num), mul_comm]
  exact le_max_right _ _

end LatticeGauge
