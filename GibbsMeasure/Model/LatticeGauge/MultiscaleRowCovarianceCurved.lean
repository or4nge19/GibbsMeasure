/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.MultiscaleGaugeComplementCurved
public import GibbsMeasure.Model.LatticeGauge.MultiscaleRowCovariance

/-!
# The class of rows at the print's averages and `Δ' - Ξ` at a curved background

T. Bałaban, CMP 99 (1985), 389. The class theorems of the operator of the `1`-forms
(`IsUniformAveragingFrame.exists_isUnit_and_blockNorm_inv_add_le_of_rows` and those of
`MultiscaleRowCovariance`) take the rows `Q` and the part `E` as hypotheses. Here they are
instantiated at the print's objects: the frame family of the print's average in the adjoint
representation (`exists_isUniformAveragingFrame_contourFrame`), the rows the print's averages on
the bonds of the levels (conclusions (1) and (2) of `exists_towerLevelLineSum_rows_of_plaquette`)
and `E = Δ' - Ξ` (`exists_isHermitian_and_supForm_hessianCurlDefect_sub_of_plaquette`), with every
hypothesis discharged except the bound of the multiplier of `Ξ`, which stays a premise.

* `exists_rate_forall_log_div_sub_one_le`, `exists_pos_decayRate_smallness`,
  `exists_pos_rowsBudget_smallness`: the rate `ν` and its separation, chosen before the separation;
  the decay rate `t` of the budget; the comparison parameter of the rows and the smallness of `ε`
  and of the multiplier;
* `exists_isUnit_and_blockNorm_inv_hessianCurlDefect_sub_le_of_plaquette` (REDUCTION to the bound
  of the multiplier): `T = G⁻¹(Q) + Δ' - Ξ` is invertible and the blocks of `S⁻¹ T⁻¹ S⁻¹` decay
  as `2 (4 K₀) e^{2 d t} e^{-t D}`;
* `isUnit_and_blockNorm_inv_hessianCurlDefect_sub_curved_witness`: its hypotheses hold jointly at
  a curved background with a nonzero real multiplier, and its conclusion holds there.
* `exists_pos_bootstrapSmallness_local_le`, `exists_forall_rowsRightInverseEnergy_le`,
  `min_div_four_mul_mul_le_of_le`, `counting_le_of_one_add_le`,
  `mul_log_div_sub_one_le_half_of_one_add_le`: the smallness of the bootstrap at a part of constant
  `c₁ ε + c₂ B`; the energy `c(ε)` of the right inverse of the rows, positive and at most its value
  at `ε_*`; the rate `t_C` antitone in `c`; the counting and separation conditions at a rate from a
  large separation;
* `exists_pointwise_inv_hessianCurlDefect_sub_le` (REDUCTION to the bound of the multiplier): the
  value and covariant gradient bounds of `T⁻¹` of the class theorem of (3.42), with `C` and the rate
  chosen before the plaquette constant;
* `exists_blockNorm_inv_lineCovariance_hessianCurlDefect_sub_le`,
  `exists_blockNorm_scale_inv_lineCovariance_hessianCurlDefect_sub_le`,
  `exists_blockSchurNorm_constrainedMinimizer_hessianCurlDefect_sub_le` (REDUCTIONS to the bound of
  the multiplier): (3.132) in the normalised coordinates and in the print's weights, and the first
  bound of (3.133) in the block Schur algebra, with the constants and rates chosen before the
  plaquette constant;
* `pointwise_inv_hessianCurlDefect_sub_curved_witness`,
  `blockNorm_inv_lineCovariance_hessianCurlDefect_sub_curved_witness`,
  `blockNorm_scale_inv_lineCovariance_hessianCurlDefect_sub_curved_witness`,
  `blockSchurNorm_constrainedMinimizer_hessianCurlDefect_sub_curved_witness`: their hypotheses hold
  jointly at a curved background with a nonzero real multiplier, and their conclusions hold there.

AGAINST THE PRINT, FIRST: the print's operators are on a domain `Ω₀` with Dirichlet conditions
(p. 417), here all links of the torus; the hypothesis on the background is the plaquettes only, in
the place of (3.35); the averages of the `1`-forms are a READING of `Q_j(U)` of (3.15); in the
print the multiplier of `Ξ` is `(L^jη)^{d+1} (H*J)(b)` of (3.136), bounded there from (3.36) and
(3.133).

## References

* T. Bałaban, *Propagators for lattice gauge theories in a background field*, Comm. Math. Phys.
  99 (1985), 389–434, (3.130)–(3.137), pp. 421–423.
-/

@[expose] public section

open Finset Matrix
open scoped ComplexOrder Real

namespace LatticeGauge.Multiscale

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {κ : Type*} [Fintype κ] [DecidableEq κ]

attribute [local instance] instDecidableEqLevelBondRows

/-- **One rate for every larger separation**: for `d ≥ 1`, `L > 1` and rates `λ, λ_K > 0` there are
a rate `ν > 0` with `4 ν ≤ λ`, `4 ν ≤ λ_K` and a separation `ϱ_ν > 1`, both chosen before the
separation, such that every `ϱ ≥ ϱ_ν` has `log L / (ϱ - 1) ≤ ν` and the counting condition
`2 d log L ≤ (ν / 2) (ϱ - 1)`: `Multiscale.exists_rate_of_one_add_le` at
`ϱ_ν = 1 + 16 d log L / min λ λ_K`, and both conditions are monotone in `ϱ`. -/
theorem exists_rate_forall_log_div_sub_one_le {d : ℕ} (hd : 1 ≤ d) {L lam lamK : ℝ}
    (hL : 1 < L) (hlam : 0 < lam) (hlamK : 0 < lamK) :
    ∃ ν ϱν : ℝ, 0 < ν ∧ 4 * ν ≤ lam ∧ 4 * ν ≤ lamK ∧ 1 < ϱν ∧ ∀ ϱ : ℝ, ϱν ≤ ϱ →
      Real.log L / (ϱ - 1) ≤ ν ∧ 2 * d * Real.log L ≤ ν / 2 * (ϱ - 1) := by
  obtain ⟨ν, hν, hνl, hνK, hθ, hc⟩ := exists_rate_of_one_add_le hd hL hlam hlamK
    (le_refl (1 + 16 * d * Real.log L / min lam lamK))
  have hm : 0 < min lam lamK := lt_min hlam hlamK
  have hlog : 0 < Real.log L := Real.log_pos hL
  have hd' : (0 : ℝ) < d := Nat.cast_pos.2 hd
  have hpos : 0 < 16 * d * Real.log L / min lam lamK := by positivity
  refine ⟨ν, 1 + 16 * d * Real.log L / min lam lamK, hν, hνl, hνK, by linarith,
    fun ϱ hϱ ↦ ?_⟩
  have h0 : 0 < 1 + 16 * d * Real.log L / min lam lamK - 1 := by linarith
  have h1 : 1 + 16 * d * Real.log L / min lam lamK - 1 ≤ ϱ - 1 := by linarith
  exact ⟨(div_le_div_of_nonneg_left hlog.le h0 h1).trans hθ,
    hc.trans (mul_le_mul_of_nonneg_left h1 (by positivity))⟩

/-- **A decay rate for the budget of the class of rows**: for `ν, M > 0` and nonnegative constants
there is a rate `t > 0` with `t ≤ 1 / 2` and `t ≤ ν / 2` such that
`2 d e t² + β (C ε) t + t P (Y + γ e' δ δ') ≤ M` for every `0 ≤ ε ≤ ε₀` and `0 ≤ e' ≤ e₀`
(the shape of the budget of `IsUniformAveragingFrame.exists_isUnit_and_blockNorm_inv_add_le_of_rows`
at `C = C_ρ` and the part `E` of constant `e'`): `t = min (1/2) (min (ν/2) (M / X))` with `X` the
bracket at `ε₀`, `e₀` plus `1`, and `t² ≤ t`. -/
theorem exists_pos_decayRate_smallness (d : ℕ) {ν M ε₀ e₀ β C P Y γ δ δ' : ℝ} (hν : 0 < ν)
    (hM : 0 < M) (hε₀ : 0 ≤ ε₀) (he₀ : 0 ≤ e₀) (hβ : 0 ≤ β) (hC : 0 ≤ C) (hP : 0 ≤ P)
    (hY : 0 ≤ Y) (hγ : 0 ≤ γ) (hδ : 0 ≤ δ) (hδ' : 0 ≤ δ') :
    ∃ t : ℝ, 0 < t ∧ t ≤ 1 / 2 ∧ t ≤ ν / 2 ∧ ∀ ε e : ℝ, 0 ≤ ε → ε ≤ ε₀ → 0 ≤ e → e ≤ e₀ →
      2 * d * Real.exp 1 * t ^ 2 + β * (C * ε) * t + t * P * (Y + γ * e * δ * δ') ≤ M := by
  obtain ⟨X, hX⟩ : ∃ X : ℝ, X = 2 * d * Real.exp 1 + β * (C * ε₀) +
      P * (Y + γ * e₀ * δ * δ') + 1 := ⟨_, rfl⟩
  have hX1 : 0 ≤ 2 * d * Real.exp 1 + β * (C * ε₀) + P * (Y + γ * e₀ * δ * δ') :=
    add_nonneg (add_nonneg (by positivity) (mul_nonneg hβ (mul_nonneg hC hε₀)))
      (mul_nonneg hP (add_nonneg hY (mul_nonneg (mul_nonneg (mul_nonneg hγ he₀) hδ) hδ')))
  have hX0 : 0 < X := by
    rw [hX]
    exact add_pos_of_nonneg_of_pos hX1 one_pos
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t = min (1 / 2) (min (ν / 2) (M / X)) := ⟨_, rfl⟩
  have ht0 : 0 < t := by
    rw [ht]
    exact lt_min (by norm_num) (lt_min (half_pos hν) (div_pos hM hX0))
  have ht1 : t ≤ 1 / 2 := by
    rw [ht]
    exact min_le_left _ _
  have htν : t ≤ ν / 2 := by
    rw [ht]
    exact (min_le_right _ _).trans (min_le_left _ _)
  have htX : t * X ≤ M := (le_div_iff₀ hX0).1 (by
    rw [ht]
    exact (min_le_right _ _).trans (min_le_right _ _))
  refine ⟨t, ht0, ht1, htν, fun ε e hε0 hε he0 he ↦ ?_⟩
  have ht2 : t ^ 2 ≤ t := pow_le_of_le_one ht0.le (ht1.trans (by norm_num)) two_ne_zero
  have h1 : 2 * d * Real.exp 1 * t ^ 2 ≤ 2 * d * Real.exp 1 * t :=
    mul_le_mul_of_nonneg_left ht2 (by positivity)
  have h2 : β * (C * ε) * t ≤ β * (C * ε₀) * t :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hε hC) hβ)
      ht0.le
  have h3 : t * P * (Y + γ * e * δ * δ') ≤ t * P * (Y + γ * e₀ * δ * δ') :=
    mul_le_mul_of_nonneg_left (add_le_add le_rfl (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he hγ) hδ) hδ'))
      (mul_nonneg ht0.le hP)
  have h4 : t * X = 2 * d * Real.exp 1 * t + β * (C * ε₀) * t +
      t * P * (Y + γ * e₀ * δ * δ') + t := by
    rw [hX]
    ring
  linarith

/-- **The comparison parameter of the rows and the smallness of the part `E`**: for `a, X, γ ≥ 0`,
`c₁, c₂ ≥ 0`, `m > 0` and a cap `q₀ > 0` there are `0 < q ≤ q₀`, `ε₀ > 0` and `B₀ > 0` such that
`a q² X + γ (c₁ ε + c₂ B) ≤ m` for every `0 ≤ ε ≤ ε₀` and `0 ≤ B ≤ B₀` (the first budget of the
class of rows at `e = c₁ ε + c₂ B`): `q = min q₀ (min 1 (m / (2 (a X + 1))))`,
`ε₀ = m / (4 (γ + 1)(c₁ + 1))`, `B₀ = m / (4 (γ + 1)(c₂ + 1))`. -/
theorem exists_pos_rowsBudget_smallness {a X γ m c₁ c₂ q₀ : ℝ} (ha : 0 ≤ a) (hX : 0 ≤ X)
    (hγ : 0 ≤ γ) (hm : 0 < m) (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂) (hq₀ : 0 < q₀) :
    ∃ q ε₀ B₀ : ℝ, 0 < q ∧ q ≤ q₀ ∧ 0 < ε₀ ∧ 0 < B₀ ∧ ∀ ε B : ℝ, 0 ≤ ε → ε ≤ ε₀ → 0 ≤ B →
      B ≤ B₀ → a * (q ^ 2 * X) + γ * (c₁ * ε + c₂ * B) ≤ m := by
  obtain ⟨q, hq⟩ : ∃ q : ℝ, q = min q₀ (min 1 (m / (2 * (a * X + 1)))) := ⟨_, rfl⟩
  have haX : 0 ≤ a * X := mul_nonneg ha hX
  have hq0 : 0 < q := by
    rw [hq]
    exact lt_min hq₀ (lt_min one_pos (by positivity))
  have hqq : q ≤ q₀ := by
    rw [hq]
    exact min_le_left _ _
  have hq1 : q ≤ 1 := by
    rw [hq]
    exact (min_le_right _ _).trans (min_le_left _ _)
  have hqm : q * (2 * (a * X + 1)) ≤ m := (le_div_iff₀ (by positivity)).1 (by
    rw [hq]
    exact (min_le_right _ _).trans (min_le_right _ _))
  refine ⟨q, m / (4 * ((γ + 1) * (c₁ + 1))), m / (4 * ((γ + 1) * (c₂ + 1))), hq0, hqq,
    by positivity, by positivity, fun ε B hε0 hε hB0 hB ↦ ?_⟩
  have hq2 : q ^ 2 ≤ q := pow_le_of_le_one hq0.le hq1 two_ne_zero
  have e1 : q * (2 * (a * X + 1)) = 2 * (a * (q * X)) + 2 * q := by ring
  have e2 : a * (q ^ 2 * X) ≤ a * (q * X) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hq2 hX) ha
  have hε' : ε * (4 * ((γ + 1) * (c₁ + 1))) ≤ m := (le_div_iff₀ (by positivity)).1 hε
  have hB' : B * (4 * ((γ + 1) * (c₂ + 1))) ≤ m := (le_div_iff₀ (by positivity)).1 hB
  have k1 : ε * (4 * ((γ + 1) * (c₁ + 1))) = 4 * (γ * (c₁ * ε)) + 4 * (ε * (γ + c₁ + 1)) := by
    ring
  have k2 : B * (4 * ((γ + 1) * (c₂ + 1))) = 4 * (γ * (c₂ * B)) + 4 * (B * (γ + c₂ + 1)) := by
    ring
  have k3 : 0 ≤ ε * (γ + c₁ + 1) := mul_nonneg hε0 (by positivity)
  have k4 : 0 ≤ B * (γ + c₂ + 1) := mul_nonneg hB0 (by positivity)
  have e3 : γ * (c₁ * ε + c₂ * B) = γ * (c₁ * ε) + γ * (c₂ * B) := by ring
  rw [e3]
  linarith

/-- **The smallness of the bootstrap at a small plaquette constant and a small multiplier**: for
`c, κ, d, L₂, C_ρ, m, s, c₁, c₂ ≥ 0` and exponents `x`, `y` there are `ε₀, B₀ > 0` such that
`c κ (d L₂ (C_ρ ε) e^x + m (s L₂ e) e^y) ≤ 1/2` at `e = c₁ ε + c₂ B` for every `0 ≤ ε ≤ ε₀` and
`0 ≤ B ≤ B₀` (the shape of the smallness of the bootstrap of
`IsUniformAveragingFrame.exists_pointwise_inv_add_le_of_rows` at a part `E` of constant
`e = c₁ ε + c₂ B`): the expression is `X ε + Y B` with `X, Y ≥ 0`, and
`ε₀ = 1 / (4 (X + 1))`, `B₀ = 1 / (4 (Y + 1))` make each part at most `1/4`. -/
theorem exists_pos_bootstrapSmallness_local_le {c κ d L₂ Cρ x m s y c₁ c₂ : ℝ} (hc : 0 ≤ c)
    (hκ : 0 ≤ κ) (hd : 0 ≤ d) (hL₂ : 0 ≤ L₂) (hCρ : 0 ≤ Cρ) (hm : 0 ≤ m) (hs : 0 ≤ s)
    (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂) :
    ∃ ε₀ B₀ : ℝ, 0 < ε₀ ∧ 0 < B₀ ∧ ∀ ε B : ℝ, 0 ≤ ε → ε ≤ ε₀ → 0 ≤ B → B ≤ B₀ →
      c * κ * (d * L₂ * (Cρ * ε) * Real.exp x +
        m * (s * L₂ * (c₁ * ε + c₂ * B)) * Real.exp y) ≤ 1 / 2 := by
  obtain ⟨X, hX⟩ : ∃ X : ℝ, X = c * κ * (d * L₂ * Cρ * Real.exp x +
      m * (s * L₂ * c₁) * Real.exp y) := ⟨_, rfl⟩
  obtain ⟨Y, hY⟩ : ∃ Y : ℝ, Y = c * κ * (m * (s * L₂ * c₂) * Real.exp y) := ⟨_, rfl⟩
  have hX0 : 0 ≤ X := by
    rw [hX]
    positivity
  have hY0 : 0 ≤ Y := by
    rw [hY]
    positivity
  refine ⟨1 / (4 * (X + 1)), 1 / (4 * (Y + 1)), by positivity, by positivity,
    fun ε B hε0 hε hB0 hB ↦ ?_⟩
  have e : c * κ * (d * L₂ * (Cρ * ε) * Real.exp x +
      m * (s * L₂ * (c₁ * ε + c₂ * B)) * Real.exp y) = X * ε + Y * B := by
    rw [hX, hY]
    ring
  rw [e]
  have h1 := (le_div_iff₀ (by positivity : (0 : ℝ) < 4 * (X + 1))).1 hε
  have h2 := (le_div_iff₀ (by positivity : (0 : ℝ) < 4 * (Y + 1))).1 hB
  nlinarith [mul_nonneg hX0 hε0, mul_nonneg hY0 hB0]

/-- **The energy of the right inverse of the rows, uniformly in a small plaquette constant**: for
`d, L`, `C_ρ ≥ 0`, `a > 0`, `q₂, C₂ ≥ 0` and `ε_*` with `δ₁(ε_*) + q₂ C₂ < 1`, `δ₁(ε)` the
parameter of the right inverse of the rows at the plaquette constant `C_ρ ε`
(`exists_pos_rowsRightInverse_smallness`), there is `c_*` such that for every `0 ≤ ε ≤ ε_*`:
`δ₁(ε) + q₂ C₂ < 1`, and the energy `c(ε) = 2 (P(ε) + a (1 + δ₁ + δ₂)²) (1 - (δ₁ + δ₂))⁻²` at
`δ₂ = q₂ C₂` (the constant `c` of
`IsUniformAveragingFrame.exists_blockNorm_inv_lineCovariance_add_le_of_rows`) is positive and at
most `c_*`: `c_* = c(ε_*)`; `δ₁`, `P` and `c` are monotone in `ε`. -/
theorem exists_forall_rowsRightInverseEnergy_le (d L : ℕ) {Cρ a q₂ C₂ εs : ℝ} (hCρ : 0 ≤ Cρ)
    (ha : 0 < a) (hq₂ : 0 ≤ q₂) (hC₂ : 0 ≤ C₂)
    (hδ : √(((d + 1) * (L : ℝ) ^ (d + 2) * (14 * d * (L : ℝ) ^ 3 * (Cρ * εs)) *
          (2 * 6 ^ d * (1 + 2 * 6 ^ d))) *
        ((d + 1) * L * (1 + L) * (12 ^ d * (1 + 12 ^ d)) * (14 * d * (L : ℝ) ^ 3 * (Cρ * εs)))) +
      q₂ * C₂ < 1) :
    ∃ cs : ℝ, ∀ ε : ℝ, 0 ≤ ε → ε ≤ εs →
      let δ₁ := √(((d + 1) * (L : ℝ) ^ (d + 2) * (14 * d * (L : ℝ) ^ 3 * (Cρ * ε)) *
          (2 * 6 ^ d * (1 + 2 * 6 ^ d))) *
        ((d + 1) * L * (1 + L) * (12 ^ d * (1 + 12 ^ d)) * (14 * d * (L : ℝ) ^ 3 * (Cρ * ε))))
      δ₁ + q₂ * C₂ < 1 ∧
      0 < 2 * (((2 + d) * (2 * (8 * (d * (2 * 73 ^ 2 * 16 ^ (d - 1) + 1152 * 16 ^ (d - 2))) *
          (1 + 2 * 6 ^ d * 12 ^ d) + d * (14 * d * (L : ℝ) ^ 3 * (Cρ * ε)) ^ 2 *
          (2 * 6 ^ d * (1 + 2 * 6 ^ d)) * (12 ^ d * (1 + 12 ^ d)))) +
        a * (1 + δ₁ + q₂ * C₂) ^ 2) * ((1 - (δ₁ + q₂ * C₂))⁻¹) ^ 2) ∧
      2 * (((2 + d) * (2 * (8 * (d * (2 * 73 ^ 2 * 16 ^ (d - 1) + 1152 * 16 ^ (d - 2))) *
          (1 + 2 * 6 ^ d * 12 ^ d) + d * (14 * d * (L : ℝ) ^ 3 * (Cρ * ε)) ^ 2 *
          (2 * 6 ^ d * (1 + 2 * 6 ^ d)) * (12 ^ d * (1 + 12 ^ d)))) +
        a * (1 + δ₁ + q₂ * C₂) ^ 2) * ((1 - (δ₁ + q₂ * C₂))⁻¹) ^ 2) ≤ cs := by
  obtain ⟨δs, hδs⟩ : ∃ δs : ℝ, δs = √(((d + 1) * (L : ℝ) ^ (d + 2) *
      (14 * d * (L : ℝ) ^ 3 * (Cρ * εs)) * (2 * 6 ^ d * (1 + 2 * 6 ^ d))) *
        ((d + 1) * L * (1 + L) * (12 ^ d * (1 + 12 ^ d)) *
          (14 * d * (L : ℝ) ^ 3 * (Cρ * εs)))) := ⟨_, rfl⟩
  rw [← hδs] at hδ
  refine ⟨2 * (((2 + d) * (2 * (8 * (d * (2 * 73 ^ 2 * 16 ^ (d - 1) + 1152 * 16 ^ (d - 2))) *
      (1 + 2 * 6 ^ d * 12 ^ d) + d * (14 * d * (L : ℝ) ^ 3 * (Cρ * εs)) ^ 2 *
      (2 * 6 ^ d * (1 + 2 * 6 ^ d)) * (12 ^ d * (1 + 12 ^ d)))) +
    a * (1 + δs + q₂ * C₂) ^ 2) * ((1 - (δs + q₂ * C₂))⁻¹) ^ 2), fun ε hε0 hε ↦ ?_⟩
  intro δ₁
  have hqC : 0 ≤ q₂ * C₂ := mul_nonneg hq₂ hC₂
  have hδ₁0 : 0 ≤ δ₁ := Real.sqrt_nonneg _
  have hεs0 : 0 ≤ εs := hε0.trans hε
  have hmono : δ₁ ≤ δs := by
    rw [hδs]
    exact Real.sqrt_le_sqrt (by gcongr)
  have h1 : 0 < 1 - (δ₁ + q₂ * C₂) := by linarith
  have h1s : 0 < 1 - (δs + q₂ * C₂) := by linarith
  have hP : (2 + (d : ℝ)) * (2 * (8 * (d * (2 * 73 ^ 2 * 16 ^ (d - 1) + 1152 * 16 ^ (d - 2))) *
      (1 + 2 * 6 ^ d * 12 ^ d) + d * (14 * d * (L : ℝ) ^ 3 * (Cρ * ε)) ^ 2 *
      (2 * 6 ^ d * (1 + 2 * 6 ^ d)) * (12 ^ d * (1 + 12 ^ d)))) ≤
      (2 + (d : ℝ)) * (2 * (8 * (d * (2 * 73 ^ 2 * 16 ^ (d - 1) + 1152 * 16 ^ (d - 2))) *
      (1 + 2 * 6 ^ d * 12 ^ d) + d * (14 * d * (L : ℝ) ^ 3 * (Cρ * εs)) ^ 2 *
      (2 * 6 ^ d * (1 + 2 * 6 ^ d)) * (12 ^ d * (1 + 12 ^ d)))) := by
    gcongr
  have hA : (1 + δ₁ + q₂ * C₂) ^ 2 ≤ (1 + δs + q₂ * C₂) ^ 2 :=
    pow_le_pow_left₀ (by linarith) (by linarith) 2
  have hS : ((1 - (δ₁ + q₂ * C₂))⁻¹) ^ 2 ≤ ((1 - (δs + q₂ * C₂))⁻¹) ^ 2 :=
    pow_le_pow_left₀ (inv_nonneg.2 h1.le) (inv_anti₀ h1s (by linarith)) 2
  have hX : 0 < (2 + (d : ℝ)) * (2 * (8 * (d * (2 * 73 ^ 2 * 16 ^ (d - 1) +
      1152 * 16 ^ (d - 2))) * (1 + 2 * 6 ^ d * 12 ^ d) + d * (14 * d * (L : ℝ) ^ 3 * (Cρ * ε)) ^ 2 *
      (2 * 6 ^ d * (1 + 2 * 6 ^ d)) * (12 ^ d * (1 + 12 ^ d)))) +
      a * (1 + δ₁ + q₂ * C₂) ^ 2 := by
    positivity
  refine ⟨by linarith, mul_pos two_pos (mul_pos hX (pow_pos (inv_pos.2 h1) 2)), ?_⟩
  exact mul_le_mul_of_nonneg_left (mul_le_mul (add_le_add hP (mul_le_mul_of_nonneg_left hA ha.le))
    hS (by positivity) (by positivity)) two_pos.le

/-- **The decay rate of the coarse covariance is antitone in the energy**: for `ν ≥ 0`, `Z > 0` and
`0 < c ≤ c'`, `min (ν/2) (e ν / (4 c' Z)) ≤ min (ν/2) (e ν / (4 c Z))` (the rate
`t_C = min (ν'/2) (e ν' / (4 c y₀² a₀))` of
`IsUniformAveragingFrame.exists_blockNorm_inv_lineCovariance_add_le_of_rows` at a larger energy is
smaller). -/
theorem min_div_four_mul_mul_le_of_le {ν c c' Z : ℝ} (hν : 0 ≤ ν) (hc : 0 < c) (hcc : c ≤ c')
    (hZ : 0 < Z) :
    min (ν / 2) (Real.exp 1 * ν / (4 * c' * Z)) ≤ min (ν / 2) (Real.exp 1 * ν / (4 * c * Z)) :=
  min_le_min le_rfl (div_le_div_of_nonneg_left (by positivity) (by positivity)
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcc (by norm_num)) hZ.le))

/-- **The counting condition at a rate from a large separation**: for `s > 0` and
`ϱ ≥ 1 + 4 d log L / s`, `2 d log L ≤ (s / 2) (ϱ - 1)` (the counting condition of the class
theorems at the rate `s`; no sign condition on `log L`). -/
theorem counting_le_of_one_add_le (d : ℕ) {L s ϱ : ℝ} (hs : 0 < s)
    (hϱ : 1 + 4 * d * Real.log L / s ≤ ϱ) : 2 * d * Real.log L ≤ s / 2 * (ϱ - 1) := by
  have h : 4 * d * Real.log L / s ≤ ϱ - 1 := by linarith
  have h2 := (div_le_iff₀ hs).1 h
  linarith

/-- **The separation condition of the scaled coarse kernel from a large separation**: for `r > 0`,
`ϱ > 1` and `ϱ ≥ 1 + 2 A log L / r`, `A (log L / (ϱ - 1)) ≤ r / 2` (the condition
`|1 - d/2| θ ≤ t_C / 2`, `θ = log L / (ϱ - 1)`, of
`IsUniformAveragingFrame.exists_blockNorm_scale_inv_lineCovariance_scale_le_of_rows` at `A`
and the rate `r`). -/
theorem mul_log_div_sub_one_le_half_of_one_add_le {A L r ϱ : ℝ} (hr : 0 < r) (hϱ1 : 1 < ϱ)
    (hϱ : 1 + 2 * A * Real.log L / r ≤ ϱ) : A * (Real.log L / (ϱ - 1)) ≤ r / 2 := by
  have h : 2 * A * Real.log L / r ≤ ϱ - 1 := by linarith
  have h2 := (div_le_iff₀ hr).1 h
  rw [mul_div_assoc', div_le_iff₀ (by linarith)]
  linarith

section Regime

variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  (b : Module.Basis κ ℝ (selfAdjoint A)) (τ : A →ₚ[ℂ] ℂ) (htr : ∀ x y, τ (x * y) = τ (y * x))
  (hb : ∀ c c', Complex.reCLM.comp (ContinuousLinearMap.restrictScalars ℝ
    (PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ)) ((b c : A) * b c') =
      if c = c' then 1 else 0)

/-- The real part of the trace. -/
local notation "τᵣ" => Complex.reCLM.comp
  (ContinuousLinearMap.restrictScalars ℝ (PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ))

/-- The adjoint representation in the coordinates of `b`, at the real part of the trace. -/
local notation "𝒜" =>
  selfAdjoint.adjointColour b τᵣ (fun x y ↦ congrArg Complex.re (htr x y)) hb

open scoped Matrix.Norms.L2Operator in
/-- Said first: a REDUCTION of the invertibility of the operator of the `1`-forms plus `Δ' - Ξ` at
the print's averages to the bound of the multiplier of `Ξ`, which is a premise (`B_φ ≤ B_*`): in
the print the multiplier is `(L^jη)^{d+1} (H*J)(b)` of (3.136) (T. Bałaban, CMP 99 (1985), 389),
bounded there from (3.36) and (3.133). The print's averages (3.15) at the contour family are read as
the carrier's tower block-sum averages (a READING of `Q_j(U)`); all links of the torus stand in the
place of a domain with Dirichlet conditions (p. 417) and the plaquette bound in the place of (3.35);
`L ≥ 3`. NO PRINTED COUNTERPART: toward Theorem 3.12, p. 423, (3.133), p. 422, as for the class
theorem `IsUniformAveragingFrame.exists_isUnit_and_blockNorm_inv_add_le_of_rows`.

**`G⁻¹(Q) + Δ' - Ξ` is invertible with decaying blocks at the print's averages and small
plaquettes**: for `L ≥ 3` and `a > 0` there are `K₀ > 0`, a rate `t > 0`, `B_* > 0`, `ε_* > 0`,
`ϱ_*` and `ν_*`, depending on `d`, `L`, `a` and the colour algebra with `b`, `τ`, bound before the
volume, the depth, the geometry, the separation, the background and the multiplier, such that on
every multiscale geometry `(k, Ω)` of the tower torus with `k ≤ K`, `N ≥ ν_*`, separated at
`ϱ ≥ ϱ_*`, at every background `W` with `‖W(∂p) - 1‖ ≤ ε ℓ(p)⁻²`, `0 ≤ ε ≤ ε_*`, with `Qb` the
matrix of the averages on the bonds of the levels, for every real multiplier `φ` with
`‖φ_c‖ ≤ B_φ L^{d j(c)} / L^{4 j(c)}`, `0 ≤ B_φ ≤ B_*`, and `Ξ` its matrix of second jets at `0`
of the rows (the print's `Δ^{(2)}` of (3.134), (3.136), at the carrier's real coordinate
`towerNewCoord`): `T = G⁻¹(Qb) + (Δ' - Ξ)` is invertible, `G⁻¹(Qb)` the operator of the `1`-forms
at the colour field `Ad W` with the print's kernel (`gaugeAverageKernel`) and coupling `a`, and the
blocks of `S⁻¹ T⁻¹ S⁻¹` between the cells of the corners `y`, `z` are at most
`2 (4 K₀) e^{2 d t} e^{-t D(y, z)}`. Proof: the class theorem at the frame family of the print's
average in the adjoint representation (`exists_isUniformAveragingFrame_contourFrame`,
`selfAdjoint.norm_adjointColour_sub_one_le_mul_norm`, `φ = id`), the radius `R = 2 (d + 1) L`, the
rows from conclusions (1) and (2) of `exists_towerLevelLineSum_rows_of_plaquette` at the comparison
parameter of `exists_pos_rowsBudget_smallness`, the part `Δ' - Ξ` from
`exists_isHermitian_and_supForm_hessianCurlDefect_sub_of_plaquette` with `e = c_H ε + C_Ξ B_φ`,
the rates `σ = ν` of `exists_rate_forall_log_div_sub_one_le`, `t` of
`exists_pos_decayRate_smallness`, and the volume from `le_towerSize_of_twelve_mul_add_le`. -/
theorem exists_isUnit_and_blockNorm_inv_hessianCurlDefect_sub_le_of_plaquette [Nonempty ι]
    [Nonempty κ] [FiniteDimensional ℂ A] {L : ℕ} [NeZero L] (hL : 3 ≤ L) {a : ℝ} (ha : 0 < a) :
    ∃ K₀ t : ℝ, 0 < K₀ ∧ 0 < t ∧ ∃ Bs εs ϱs : ℝ, ∃ νs : ℕ, 0 < Bs ∧ 0 < εs ∧
    ∀ (N K : ℕ) [NeZero N] (k : ℕ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))),
      IsMultiscaleGeometry L k Ω → k ≤ K → νs ≤ N →
    ∀ ϱ : ℝ, ϱs ≤ ϱ →
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j <
        ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist x y : ℝ)) →
    ∀ (W : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) (ε : ℝ), 0 ≤ ε → ε ≤ εs →
      (∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
        ‖((plaquetteHolonomy (Pi.single · 1) W p : unitary A) : A) - 1‖ ≤
          ε / layerScale L k Ω p.site ^ 2) →
    ∀ Qb : Matrix (LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ)
        (((ι → ZMod (towerSize L N K)) × ι) × κ) ℂ,
      Qb = Matrix.of (fun r p ↦ ((((L : ℝ) ^ (Fintype.card ι * (r.1.1.1.1 : ℕ)) *
        LinearMap.toMatrix (levelBasis b K) (levelBasis b (K - r.1.1.1.1))
          (towerBlockSumAverage contourFamily W (K - r.1.1.1.1))
            (⟨towerIndex L N K (K - r.1.1.1.1) r.1.1.1.2, r.1.1.2⟩, r.2) (⟨p.1.1, p.1.2⟩, p.2) :
              ℝ) : ℂ))) →
    ∀ (φm : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω → κ → ℂ) (Bφ : ℝ),
      0 ≤ Bφ → Bφ ≤ Bs → (∀ c i, ‖φm c i‖ ≤ Bφ * (((L : ℝ) ^ Fintype.card ι) ^ (c.1.1.1 : ℕ) /
        ((L : ℝ) ^ (c.1.1.1 : ℕ)) ^ 4)) → (∀ c i, star (φm c i) = φm c i) →
    ∀ Ξ : Matrix (((ι → ZMod (towerSize L N K)) × ι) × κ)
        (((ι → ZMod (towerSize L N K)) × ι) × κ) ℂ,
      Ξ = Matrix.of (fun p q : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦
        ∑ c, ∑ i : κ, φm c i * ((b.repr (fderiv ℝ (fun Yf : FineField ι A L N K ↦
          fderiv ℝ (fun Y : FineField ι A L N K ↦ towerNewCoord contourFamily W
            (K - (c.1.1.1 : ℕ)) Y ⟨towerIndex L N K (K - (c.1.1.1 : ℕ)) c.1.1.2, c.1.2⟩) Yf)
              0 (Pi.single ⟨p.1.1, p.1.2⟩ (b p.2)) (Pi.single ⟨q.1.1, q.1.2⟩ (b q.2))) i :
                ℝ) : ℂ)) →
      IsUnit (multiscaleOneFormOperator univ L k Ω (fun l ↦ 𝒜 (W l))
          (cellKernelMatrix L k Ω (fun c z ↦ gaugeAverageKernel L N K contourFamily k Ω W c z 𝒜))
          Qb a + (hessianCurlDefect b τ htr hb W - Ξ).submatrix Subtype.val Subtype.val) ∧
      ∀ y z : ι → ZMod (towerSize L N K), layerCorner L k Ω z = z →
        blockNorm (fun i : BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ ↦
            layerCorner L k Ω i.1.1.1)
          (fun i : BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ ↦
            layerCorner L k Ω i.1.1.1)
          (diagonal (fun i : BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ ↦
              (((layerScale L k Ω i.1.1.1)⁻¹ : ℝ) : ℂ)) *
            (multiscaleOneFormOperator univ L k Ω (fun l ↦ 𝒜 (W l))
              (cellKernelMatrix L k Ω
                (fun c z ↦ gaugeAverageKernel L N K contourFamily k Ω W c z 𝒜)) Qb a +
              (hessianCurlDefect b τ htr hb W - Ξ).submatrix Subtype.val Subtype.val)⁻¹ *
            diagonal (fun i : BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ ↦
              (((layerScale L k Ω i.1.1.1)⁻¹ : ℝ) : ℂ))) y z ≤
          2 * (4 * K₀) * Real.exp (2 * Fintype.card ι * t) *
            Real.exp (-(t * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
              (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω y z)) := by
  have hL2 : 2 ≤ L := by omega
  have hd : 1 ≤ Fintype.card ι := Fintype.card_pos
  have hL1 : (1 : ℝ) < L := by exact_mod_cast (show 1 < L by omega)
  have hCad : 0 ≤ 4 * ∑ i, ∑ j, ‖τᵣ‖ * ‖(b i : A)‖ * ‖(b j : A)‖ := by positivity
  have hρ := selfAdjoint.norm_adjointColour_sub_one_le_mul_norm b (τ := τᵣ)
    (fun x y ↦ congrArg Complex.re (htr x y)) hb
  obtain ⟨γ, ε₀, ϱ₁, hγ, hε₀, hΦ⟩ :=
    exists_isUniformAveragingFrame_contourFrame (ι := ι) 𝒜 hCad hρ hL2 ha
  have hC : 0 ≤ (4 * ∑ i, ∑ j, ‖τᵣ‖ * ‖(b i : A)‖ * ‖(b j : A)‖) *
      gaugeAverageConst (Fintype.card ι) * (L : ℝ) ^ 2 := by
    have : 0 ≤ gaugeAverageConst (Fintype.card ι) := by unfold gaugeAverageConst; positivity
    positivity
  obtain ⟨K₀, c_g, c_K, lam, lamK, ϱK, εK, hK₀, hcg, hcK, hlam, hlamK, -, hεK, H⟩ :=
    hΦ.exists_isUnit_and_blockNorm_inv_add_le_of_rows hγ hε₀ hC hCad hρ hL2 ha
  obtain ⟨ν, ϱν, hν, hνl, hνK, -, Hν⟩ := exists_rate_forall_log_div_sub_one_le hd hL1 hlam hlamK
  obtain ⟨cH, CΞ, hcH, hCΞ, α₁, ϱ₂, ν₁, hα₁, HE⟩ :=
    exists_isHermitian_and_supForm_hessianCurlDefect_sub_of_plaquette b τ htr hb (ι := ι)
      (κ := κ) hL
  have hK4 : 0 < (4 * K₀)⁻¹ := inv_pos.2 (by positivity)
  have hκν := layerSumConst_nonneg (Fintype.card ι) L ν
  obtain ⟨q₂, ε₃, B₀, hq₂, -, hε₃, hB₀, HQ⟩ := exists_pos_rowsBudget_smallness ha.le
    (X := 2 * Fintype.card ι * layerSumConst (Fintype.card ι) L ν *
      Real.exp (ν * ((((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) + 1) * L)) * (L : ℝ) ^ 2)
    (by positivity) (γ := (L : ℝ) * √(Fintype.card κ)) (by positivity) hK4 hcH hCΞ one_pos
  obtain ⟨_KQ, _CΞ', -, -, H7⟩ := exists_towerLevelLineSum_rows_of_plaquette b τ htr hb
    (ι := ι) (κ := κ) hL one_pos
  obtain ⟨α₂, ϱ₃, ν₂, hα₂, H7q⟩ := H7 q₂ hq₂
  have hεs : 0 < min (min εK α₁) (min α₂ ε₃) := lt_min (lt_min hεK hα₁) (lt_min hα₂ hε₃)
  obtain ⟨t, ht0, ht1, htν, HB⟩ := exists_pos_decayRate_smallness (Fintype.card ι)
    (M := (4 * K₀)⁻¹ / 4) (ε₀ := min (min εK α₁) (min α₂ ε₃))
    (e₀ := cH * min (min εK α₁) (min α₂ ε₃) + CΞ * B₀)
    (β := 4 * Fintype.card ι * (L : ℝ) ^ 2)
    (C := 4 * ∑ i, ∑ j, ‖τᵣ‖ * ‖(b i : A)‖ * ‖(b j : A)‖)
    (P := Real.exp (2 * Fintype.card ι * ν) * (2 * Fintype.card ι + 2 / ν))
    (Y := (√(2 * a * (1 + q₂ ^ 2 * (L : ℝ) ^ 2)) *
        Real.exp ((ν + ν) * ((((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) + 1) * L +
          Fintype.card ι)) *
        ((1 + 2 * Fintype.card ι) * layerSumConst (Fintype.card ι) L ν)) ^ 2 +
      (c_g * L * layerSumConst (Fintype.card ι) L ν) ^ 2 *
        (c_K * layerSumConst (Fintype.card ι) L ν))
    (γ := (L : ℝ) * √(Fintype.card κ))
    (δ := Real.exp (2 * ν * (((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) * L +
      2 * Fintype.card ι)))
    (δ' := layerSumConst (Fintype.card ι) L ν) hν (div_pos hK4 four_pos) hεs.le
    (add_nonneg (mul_nonneg hcH hεs.le) (mul_nonneg hCΞ hB₀.le)) (by positivity) hCad
    (by positivity) (by positivity) (by positivity) (by positivity) hκν
  refine ⟨K₀, t, hK₀, ht0, B₀, min (min εK α₁) (min α₂ ε₃),
    max (max ϱK ϱν) (max (max ϱ₂ ϱ₃)
      (2 * ((((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ)) + 1) * L)),
    max (max ν₁ ν₂) (12 * L + 16 * Fintype.card ι + 16), hB₀, hεs,
    fun N K _ k Ω hgeom hkK hN ϱ hϱ hsep W ε hε0 hεs' hW Qb hQb φm Bφ hBφ0 hBφ hφ hφr Ξ hΞ ↦ ?_⟩
  simp only [max_le_iff] at hϱ hN
  obtain ⟨⟨hϱK, hϱν⟩, ⟨hϱ₂, hϱ₃⟩, hϱR⟩ := hϱ
  obtain ⟨⟨hN₁, hN₂⟩, hN₃⟩ := hN
  have hεK' : ε ≤ εK := hεs'.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hεα₁ : ε ≤ α₁ := hεs'.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hεα₂ : ε ≤ α₂ := hεs'.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hεε₃ : ε ≤ ε₃ := hεs'.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hV := le_towerSize_of_twelve_mul_add_le (L := L) (N := N) (Fintype.card ι) hkK hN₃
  have hW2 : ∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
      ‖((plaquetteHolonomy (Pi.single · 1) W p : unitary A) : A) - 1‖ ≤
        α₂ / layerScale L k Ω p.site ^ 2 := fun p ↦
    (hW p).trans (div_le_div_of_nonneg_right hεα₂ (sq_nonneg _))
  have Hc := H7q N K k Ω hgeom hkK hN₂ ϱ hϱ₃ hsep univ.toList (nodup_toList _)
    (fun μ ↦ mem_toList.2 (mem_univ μ)) W hW2 Qb hQb
  have He := HE N K k Ω hgeom hkK hN₁ ϱ hϱ₂ hsep W ε hε0 hεα₁ hW φm Bφ hBφ0 hφ hφr Ξ hΞ
  obtain ⟨hrl, hrc⟩ := Hν ϱ hϱν
  have he0 : 0 ≤ cH * ε + CΞ * Bφ := add_nonneg (mul_nonneg hcH hε0) (mul_nonneg hCΞ hBφ0)
  have he1 : cH * ε + CΞ * Bφ ≤ cH * min (min εK α₁) (min α₂ ε₃) + CΞ * B₀ :=
    add_le_add (mul_le_mul_of_nonneg_left hεs' hcH) (mul_le_mul_of_nonneg_left hBφ hCΞ)
  exact H N K k Ω univ.toList hgeom hkK (Nat.zero_le _) hV.2.2.1 (nodup_toList _)
    (fun μ ↦ mem_toList.2 (mem_univ μ)) ϱ hϱK hsep contourFamily isContourChoice_contourFamily
    W ε hε0 hεK' hW (2 * (Fintype.card ι + 1) * L) hϱR ν hν hrc ν hν hνl hνK hrl hrc Qb q₂
    Hc.1 Hc.2.1 (hessianCurlDefect b τ htr hb W - Ξ) (cH * ε + CΞ * Bφ) he0 He.1 He.2
    (HQ ε Bφ hε0 hεε₃ hBφ0 hBφ) t ht0.le ht1 htν (HB ε _ hε0 hεs' he0 he1)

open scoped Matrix.Norms.L2Operator in
/-- Said first: a REDUCTION to the bound of the multiplier of `Ξ`, which is a premise
(`B_φ ≤ B_*`): in the print the multiplier is `(L^jη)^{d+1} (H*J)(b)` of (3.136) (T. Bałaban,
CMP 99 (1985), 389), bounded there from (3.36) and (3.133). The print's averages (3.15) at the
contour family are read as the carrier's tower block-sum averages (a READING of `Q_j(U)`); all links
of the torus stand in the place of a domain with Dirichlet conditions (p. 417) and the plaquette
bound in the place of (3.35); `L ≥ 3`. NO PRINTED COUNTERPART for the operator with `Δ' - Ξ`: the
print's (3.42), entries 1 and 2, p. 397, are stated for `G` (Theorem 3.3, p. 399); here they are
the bounds of `IsUniformAveragingFrame.exists_pointwise_inv_add_le_of_rows` at `E = Δ' - Ξ`.

**The value and covariant gradient bounds of `(G⁻¹(Q) + Δ' - Ξ)⁻¹` at the print's averages and
small plaquettes**: for `L ≥ 3` and `a > 0` there are `C ≥ 0`, a rate `δ₀ > 0`, `B_* > 0`,
`ε_* > 0`, `ϱ_*` and `ν_*`, depending on `d`, `L`, `a` and the colour algebra with `b`, `τ`, bound
before the volume, the depth, the geometry, the separation, the background and the multiplier, such
that on every multiscale geometry `(k, Ω)` of the tower torus with `k ≤ K`, `N ≥ ν_*`, separated at
`ϱ ≥ ϱ_*`, at every background `W` with `‖W(∂p) - 1‖ ≤ ε ℓ(p)⁻²`, `0 ≤ ε ≤ ε_*`, with `Qb` the
matrix of the averages on the bonds of the levels, for every real multiplier `φ` with
`‖φ_c‖ ≤ B_φ L^{d j(c)} / L^{4 j(c)}`, `0 ≤ B_φ ≤ B_*`, and `Ξ` its matrix of second jets at `0`
of the rows (the print's `Δ^{(2)}` of (3.134), (3.136)): `T = G⁻¹(Qb) + (Δ' - Ξ)` is invertible
and, for every datum `f` supported in the cell of a corner `c` with `‖f‖ ≤ M₀`,
`‖(T⁻¹ f)(x)‖ ≤ C M₀ ℓ(x)² e^{-δ₀ D(y_x, c)}` and the covariant differences of `T⁻¹ f` are at most
`C M₀ ℓ(x) e^{-δ₀ D(y_x, c)}`. Proof: the class theorem at the frame family of the print's average
in the adjoint representation (`exists_isUniformAveragingFrame_contourFrame`, `φ = id`), the
radius `R = 2 (d + 1) L`, the rows from conclusions (1)-(3) of
`exists_towerLevelLineSum_rows_of_plaquette` (`K_Q` its constant), `Δ' - Ξ` from
`exists_isHermitian_and_supForm_hessianCurlDefect_sub_of_plaquette` with `e = c_H ε + C_Ξ B_φ`,
the rates `σ = ν` of `exists_rate_forall_log_div_sub_one_le`, `t` of
`exists_pos_decayRate_smallness`, `μ = min t (min (δ/8) (ν/2))` fixed before the separation, the
rate conditions at `μ` from `Multiscale.bootstrap_rate_conditions_of_one_add_le`, the smallness of
the bootstrap from `exists_pos_bootstrapSmallness_local_le`, and the volume from
`le_towerSize_of_twelve_mul_add_le`; `C = 2 c_p κ_{μ/4} F₀`, `δ₀ = μ / 4`. -/
theorem exists_pointwise_inv_hessianCurlDefect_sub_le [Nonempty ι] [Nonempty κ]
    [FiniteDimensional ℂ A] {L : ℕ} [NeZero L] (hL : 3 ≤ L) {a : ℝ} (ha : 0 < a) :
    ∃ C δ₀ : ℝ, 0 ≤ C ∧ 0 < δ₀ ∧ ∃ Bs εs ϱs : ℝ, ∃ νs : ℕ, 0 < Bs ∧ 0 < εs ∧
    ∀ (N K : ℕ) [NeZero N] (k : ℕ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))),
      IsMultiscaleGeometry L k Ω → k ≤ K → νs ≤ N →
    ∀ ϱ : ℝ, ϱs ≤ ϱ →
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j <
        ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist x y : ℝ)) →
    ∀ (W : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) (ε : ℝ), 0 ≤ ε → ε ≤ εs →
      (∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
        ‖((plaquetteHolonomy (Pi.single · 1) W p : unitary A) : A) - 1‖ ≤
          ε / layerScale L k Ω p.site ^ 2) →
    ∀ Qb : Matrix (LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ)
        (((ι → ZMod (towerSize L N K)) × ι) × κ) ℂ,
      Qb = Matrix.of (fun r p ↦ ((((L : ℝ) ^ (Fintype.card ι * (r.1.1.1.1 : ℕ)) *
        LinearMap.toMatrix (levelBasis b K) (levelBasis b (K - r.1.1.1.1))
          (towerBlockSumAverage contourFamily W (K - r.1.1.1.1))
            (⟨towerIndex L N K (K - r.1.1.1.1) r.1.1.1.2, r.1.1.2⟩, r.2) (⟨p.1.1, p.1.2⟩, p.2) :
              ℝ) : ℂ))) →
    ∀ (φm : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω → κ → ℂ) (Bφ : ℝ),
      0 ≤ Bφ → Bφ ≤ Bs → (∀ c i, ‖φm c i‖ ≤ Bφ * (((L : ℝ) ^ Fintype.card ι) ^ (c.1.1.1 : ℕ) /
        ((L : ℝ) ^ (c.1.1.1 : ℕ)) ^ 4)) → (∀ c i, star (φm c i) = φm c i) →
    ∀ Ξ : Matrix (((ι → ZMod (towerSize L N K)) × ι) × κ)
        (((ι → ZMod (towerSize L N K)) × ι) × κ) ℂ,
      Ξ = Matrix.of (fun p q : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦
        ∑ c, ∑ i : κ, φm c i * ((b.repr (fderiv ℝ (fun Yf : FineField ι A L N K ↦
          fderiv ℝ (fun Y : FineField ι A L N K ↦ towerNewCoord contourFamily W
            (K - (c.1.1.1 : ℕ)) Y ⟨towerIndex L N K (K - (c.1.1.1 : ℕ)) c.1.1.2, c.1.2⟩) Yf)
              0 (Pi.single ⟨p.1.1, p.1.2⟩ (b p.2)) (Pi.single ⟨q.1.1, q.1.2⟩ (b q.2))) i :
                ℝ) : ℂ)) →
      let T := multiscaleOneFormOperator univ L k Ω (fun l ↦ 𝒜 (W l))
          (cellKernelMatrix L k Ω (fun c z ↦ gaugeAverageKernel L N K contourFamily k Ω W c z 𝒜))
          Qb a + (hessianCurlDefect b τ htr hb W - Ξ).submatrix Subtype.val Subtype.val
      IsUnit T ∧
      ∀ (c : ι → ZMod (towerSize L N K)), layerCorner L k Ω c = c →
      ∀ f : BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ → ℂ,
      (∀ i, f i ≠ 0 → layerCorner L k Ω i.1.1.1 = c) → ∀ M₀ : ℝ,
      (∀ p, ‖euclideanField (fun y ↦ f ⟨y, Or.inl (mem_univ _)⟩) p‖ ≤ M₀) →
      ∀ (x : ι → ZMod (towerSize L N K)) (ν' : ι),
      ‖euclideanField (fun y ↦ (T⁻¹ *ᵥ f) ⟨y, Or.inl (mem_univ _)⟩) (x, ν')‖ ≤
        C * M₀ * layerScale L k Ω x ^ 2 *
          Real.exp (-(δ₀ * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω (layerCorner L k Ω x) c)) ∧
      ∀ μ' : ι, ‖euclideanField (torusDiffMatrix (fun l ↦ 𝒜 (W l)) *ᵥ
          fun s ↦ (T⁻¹ *ᵥ f) ⟨((s.1, ν'), s.2), Or.inl (mem_univ _)⟩) (x, μ')‖ ≤
        C * M₀ * layerScale L k Ω x *
          Real.exp (-(δ₀ * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω
            (layerCorner L k Ω x) c)) := by
  have hL2 : 2 ≤ L := by omega
  have hd : 1 ≤ Fintype.card ι := Fintype.card_pos
  have hL1 : (1 : ℝ) < L := by exact_mod_cast (show 1 < L by omega)
  have hCad : 0 ≤ 4 * ∑ i, ∑ j, ‖τᵣ‖ * ‖(b i : A)‖ * ‖(b j : A)‖ := by positivity
  have hρ := selfAdjoint.norm_adjointColour_sub_one_le_mul_norm b (τ := τᵣ)
    (fun x y ↦ congrArg Complex.re (htr x y)) hb
  obtain ⟨γ, ε₀, ϱ₁, hγ, hε₀, hΦ⟩ :=
    exists_isUniformAveragingFrame_contourFrame (ι := ι) 𝒜 hCad hρ hL2 ha
  have hC : 0 ≤ (4 * ∑ i, ∑ j, ‖τᵣ‖ * ‖(b i : A)‖ * ‖(b j : A)‖) *
      gaugeAverageConst (Fintype.card ι) * (L : ℝ) ^ 2 := by
    have : 0 ≤ gaugeAverageConst (Fintype.card ι) := by unfold gaugeAverageConst; positivity
    positivity
  obtain ⟨K₀, c_p, δ, c_g, c_K, lam, lamK, ϱK, εK, ν₀, hK₀, hcp, hδ, hcg, hcK, hlam, hlamK, -,
    hεK, H⟩ := hΦ.exists_pointwise_inv_add_le_of_rows hγ hε₀ hC hCad hρ hL2 ha
  obtain ⟨ν, ϱν, hν, hνl, hνK, -, Hν⟩ := exists_rate_forall_log_div_sub_one_le hd hL1 hlam hlamK
  obtain ⟨cH, CΞ, hcH, hCΞ, α₁, ϱ₂, ν₁, hα₁, HE⟩ :=
    exists_isHermitian_and_supForm_hessianCurlDefect_sub_of_plaquette b τ htr hb (ι := ι)
      (κ := κ) hL
  have hK4 : 0 < (4 * K₀)⁻¹ := inv_pos.2 (by positivity)
  have hκν := layerSumConst_nonneg (Fintype.card ι) L ν
  obtain ⟨q₂, ε₃, B₀, hq₂, -, hε₃, hB₀, HQ⟩ := exists_pos_rowsBudget_smallness ha.le
    (X := 2 * Fintype.card ι * layerSumConst (Fintype.card ι) L ν *
      Real.exp (ν * ((((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) + 1) * L)) * (L : ℝ) ^ 2)
    (by positivity) (γ := (L : ℝ) * √(Fintype.card κ)) (by positivity) hK4 hcH hCΞ one_pos
  obtain ⟨KQ, _CΞ', hKQ, -, H7⟩ := exists_towerLevelLineSum_rows_of_plaquette b τ htr hb
    (ι := ι) (κ := κ) hL one_pos
  obtain ⟨α₂, ϱ₃, ν₂, hα₂, H7q⟩ := H7 q₂ hq₂
  have hεs : 0 < min (min εK α₁) (min α₂ ε₃) := lt_min (lt_min hεK hα₁) (lt_min hα₂ hε₃)
  obtain ⟨t, ht0, ht1, htν, HB⟩ := exists_pos_decayRate_smallness (Fintype.card ι)
    (M := (4 * K₀)⁻¹ / 4) (ε₀ := min (min εK α₁) (min α₂ ε₃))
    (e₀ := cH * min (min εK α₁) (min α₂ ε₃) + CΞ * B₀)
    (β := 4 * Fintype.card ι * (L : ℝ) ^ 2)
    (C := 4 * ∑ i, ∑ j, ‖τᵣ‖ * ‖(b i : A)‖ * ‖(b j : A)‖)
    (P := Real.exp (2 * Fintype.card ι * ν) * (2 * Fintype.card ι + 2 / ν))
    (Y := (√(2 * a * (1 + q₂ ^ 2 * (L : ℝ) ^ 2)) *
        Real.exp ((ν + ν) * ((((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) + 1) * L +
          Fintype.card ι)) *
        ((1 + 2 * Fintype.card ι) * layerSumConst (Fintype.card ι) L ν)) ^ 2 +
      (c_g * L * layerSumConst (Fintype.card ι) L ν) ^ 2 *
        (c_K * layerSumConst (Fintype.card ι) L ν))
    (γ := (L : ℝ) * √(Fintype.card κ))
    (δ := Real.exp (2 * ν * (((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) * L +
      2 * Fintype.card ι)))
    (δ' := layerSumConst (Fintype.card ι) L ν) hν (div_pos hK4 four_pos) hεs.le
    (add_nonneg (mul_nonneg hcH hεs.le) (mul_nonneg hCΞ hB₀.le)) (by positivity) hCad
    (by positivity) (by positivity) (by positivity) (by positivity) hκν
  obtain ⟨μ, hμ_def⟩ : ∃ μ : ℝ, μ = min t (min (δ / 8) (ν / 2)) := ⟨_, rfl⟩
  have hμ : 0 < μ := by
    rw [hμ_def]
    exact lt_min ht0 (lt_min (by positivity) (half_pos hν))
  have hμt : μ ≤ t := by
    rw [hμ_def]
    exact min_le_left _ _
  have hμδ : μ ≤ δ / 8 := by
    rw [hμ_def]
    exact (min_le_right _ _).trans (min_le_left _ _)
  have hμν : μ ≤ ν / 2 := by
    rw [hμ_def]
    exact (min_le_right _ _).trans (min_le_right _ _)
  have hκμ := layerSumConst_nonneg (Fintype.card ι) L (μ / 4)
  have hκμ2 := layerSumConst_nonneg (Fintype.card ι) L (μ / 2)
  obtain ⟨ε₄, B₄, hε₄, hB₄, HS⟩ := exists_pos_bootstrapSmallness_local_le hcp hκμ
    (Nat.cast_nonneg (Fintype.card ι)) (sq_nonneg (L : ℝ)) hCad
    (Nat.cast_nonneg (Fintype.card κ)) (Real.sqrt_nonneg (Fintype.card κ)) hcH hCΞ
    (x := μ / 4 * (2 * Fintype.card ι + 2))
    (y := μ / 4 * ((((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ)) * L + 2 * Fintype.card ι))
  refine ⟨2 * c_p * layerSumConst (Fintype.card ι) L (μ / 4) *
      (1 + √(Fintype.card ι) * (2 / (4 * K₀)⁻¹ * Real.exp (2 * Fintype.card ι * t)) *
        (√a * KQ * √((L : ℝ) ^ (Fintype.card ι + 2)) * √(2 * a * (1 + q₂ ^ 2 * (L : ℝ) ^ 2)) *
            Real.exp (2 * μ * ((((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) + 1) * L +
              Fintype.card ι)) *
            (2 * Fintype.card ι * layerSumConst (Fintype.card ι) L ν *
              Real.exp (ν * ((((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) + 1) * L +
                Fintype.card ι))) +
          c_p * √((L : ℝ) ^ (Fintype.card ι + 4)) * (c_K * layerSumConst (Fintype.card ι) L ν) *
          (c_g * L * layerSumConst (Fintype.card ι) L ν) *
          layerSumConst (Fintype.card ι) L μ ^ 2 + a) *
        layerSumConst (Fintype.card ι) L (μ / 2) * √((L : ℝ) ^ (Fintype.card ι + 2))),
    μ / 4, by positivity, by positivity, min B₀ B₄, min (min (min εK α₁) (min α₂ ε₃)) ε₄,
    max (max ϱK ϱν) (max (max ϱ₂ ϱ₃)
      (max (2 * ((((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ)) + 1) * L)
        (1 + 16 * Fintype.card ι * Real.log L / μ))),
    max (max ν₁ ν₂) (max ν₀ (12 * L + 16 * Fintype.card ι + 16)), lt_min hB₀ hB₄,
    lt_min hεs hε₄,
    fun N K _ k Ω hgeom hkK hN ϱ hϱ hsep W ε hε0 hεs' hW Qb hQb φm Bφ hBφ0 hBφ hφ hφr Ξ hΞ ↦ ?_⟩
  simp only [max_le_iff] at hϱ hN
  obtain ⟨⟨hϱK, hϱν⟩, ⟨hϱ₂, hϱ₃⟩, hϱR, hϱμ⟩ := hϱ
  obtain ⟨⟨hN₁, hN₂⟩, hN₀, hN₃⟩ := hN
  have hε' : ε ≤ min (min εK α₁) (min α₂ ε₃) := hεs'.trans (min_le_left _ _)
  have hεε₄ : ε ≤ ε₄ := hεs'.trans (min_le_right _ _)
  have hBφB₀ : Bφ ≤ B₀ := hBφ.trans (min_le_left _ _)
  have hBφB₄ : Bφ ≤ B₄ := hBφ.trans (min_le_right _ _)
  have hεK' : ε ≤ εK := hε'.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hεα₁ : ε ≤ α₁ := hε'.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hεα₂ : ε ≤ α₂ := hε'.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hεε₃ : ε ≤ ε₃ := hε'.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hV := le_towerSize_of_twelve_mul_add_le (L := L) (N := N) (Fintype.card ι) hkK hN₃
  have hW2 : ∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
      ‖((plaquetteHolonomy (Pi.single · 1) W p : unitary A) : A) - 1‖ ≤
        α₂ / layerScale L k Ω p.site ^ 2 := fun p ↦
    (hW p).trans (div_le_div_of_nonneg_right hεα₂ (sq_nonneg _))
  have Hc := H7q N K k Ω hgeom hkK hN₂ ϱ hϱ₃ hsep univ.toList (nodup_toList _)
    (fun μ ↦ mem_toList.2 (mem_univ μ)) W hW2 Qb hQb
  have He := HE N K k Ω hgeom hkK hN₁ ϱ hϱ₂ hsep W ε hε0 hεα₁ hW φm Bφ hBφ0 hφ hφr Ξ hΞ
  obtain ⟨hrl, hrc⟩ := Hν ϱ hϱν
  obtain ⟨hθμ, hcondμ⟩ := Multiscale.bootstrap_rate_conditions_of_one_add_le hd hL1 hμ hϱμ
  have he0 : 0 ≤ cH * ε + CΞ * Bφ := add_nonneg (mul_nonneg hcH hε0) (mul_nonneg hCΞ hBφ0)
  have he1 : cH * ε + CΞ * Bφ ≤ cH * min (min εK α₁) (min α₂ ε₃) + CΞ * B₀ :=
    add_le_add (mul_le_mul_of_nonneg_left hε' hcH) (mul_le_mul_of_nonneg_left hBφB₀ hCΞ)
  have key := H N K k Ω univ.toList hgeom hkK (Nat.zero_le _) hV.2.2.1 hN₀ (nodup_toList _)
    (fun μ ↦ mem_toList.2 (mem_univ μ)) ϱ hϱK hsep contourFamily isContourChoice_contourFamily
    W ε hε0 hεK' hW (2 * (Fintype.card ι + 1) * L) hϱR ν hν hrc ν hν hνl hνK hrl hrc Qb q₂ KQ
    hKQ Hc.1 Hc.2.1 Hc.2.2.1 (hessianCurlDefect b τ htr hb W - Ξ) (cH * ε + CΞ * Bφ) he0 He.1
    He.2 (HQ ε Bφ hε0 hεε₃ hBφ0 hBφB₀) t ht0.le ht1 htν (HB ε _ hε0 hε' he0 he1) μ hμ hμt
    (by linarith) (by linarith) hθμ hcondμ (HS ε Bφ hε0 hεε₄ hBφ0 hBφB₄)
  have aux : ∀ x F M s e : ℝ, x * (F * M) * s * e = x * F * M * s * e := fun _ _ _ _ _ ↦ by
    ring
  intro T
  exact ⟨key.1, fun c hc f hf M₀ hM₀ x ν' ↦
    ⟨(key.2 c hc f hf M₀ hM₀ x ν').1.trans_eq (aux _ _ _ _ _),
      fun μ' ↦ ((key.2 c hc f hf M₀ hM₀ x ν').2 μ').trans_eq (aux _ _ _ _ _)⟩⟩

open scoped Matrix.Norms.L2Operator in
/-- Said first: a REDUCTION to the bound of the multiplier of `Ξ`, which is a premise
(`B_φ ≤ B_*`): in the print the multiplier is `(L^jη)^{d+1} (H*J)(b)` of (3.136) (T. Bałaban,
CMP 99 (1985), 389), bounded there from (3.36) and (3.133). The print's averages (3.15) at the
contour family are read as the carrier's tower block-sum averages (a READING of `Q_j(U)`); all links
of the torus stand in the place of a domain with Dirichlet conditions (p. 417) and the plaquette
bound in the place of (3.35); `L ≥ 3`. The class theorem
`IsUniformAveragingFrame.exists_blockNorm_inv_lineCovariance_add_le_of_rows` states (3.132), p. 422,
in the normalised coarse coordinates; the print gives no proof of (3.132) at a background (p. 422).

**The blocks of the inverse of the normalised coarse covariance decay at the print's averages and
small plaquettes, with constants chosen before the plaquette constant**: for `L ≥ 3` and `a > 0`
there are `C ≥ 0`, a rate `δ₀ > 0`, `B_* > 0`, `ε_* > 0`, `ϱ_*` and `ν_*`, depending on `d`, `L`,
`a` and the colour algebra with `b`, `τ`, bound before the volume, the depth, the geometry, the
separation, the background and the multiplier, such that on every multiscale geometry `(k, Ω)` of
the tower torus with `k ≤ K`, `N ≥ ν_*`, separated at `ϱ ≥ ϱ_*`, at every background `W` with
`‖W(∂p) - 1‖ ≤ ε ℓ(p)⁻²`, `0 ≤ ε ≤ ε_*`, with `Qb` the matrix of the averages on the bonds of the
levels, for every real multiplier `φ` with `‖φ_c‖ ≤ B_φ L^{d j(c)} / L^{4 j(c)}`,
`0 ≤ B_φ ≤ B_*`, and `Ξ` its matrix of second jets at `0` of the rows: the blocks of
`Ĉ⁻¹ = (W₁^{1/2} Qb (G⁻¹(Qb) + Δ' - Ξ)⁻¹ Qb* W₁^{1/2})⁻¹` between the coarse bonds `c₁`, `c₂` are
at most `C e^{-δ₀ D(r(c₁), r(c₂))}`, `r` the anchor of a coarse bond. Proof: the class theorem at
the data of `exists_isUnit_and_blockNorm_inv_hessianCurlDefect_sub_le_of_plaquette`, the
comparison parameter capped by that of `exists_pos_rowsRightInverse_smallness` (so
`δ₁ + δ₂ < 1`), `ν' = t / 2`, and the energy `c(ε) ≤ c_*` of
`exists_forall_rowsRightInverseEnergy_le` at `ε_*`: `C = 2 c_*`,
`δ₀ = min (ν'/2) (e ν' / (4 c_* y₀² a₀)) ≤ t_C` (`min_div_four_mul_mul_le_of_le`), and the layer
distance is nonnegative. -/
theorem exists_blockNorm_inv_lineCovariance_hessianCurlDefect_sub_le [Nonempty ι]
    [Nonempty κ] [FiniteDimensional ℂ A] {L : ℕ} [NeZero L] (hL : 3 ≤ L) {a : ℝ} (ha : 0 < a) :
    ∃ C δ₀ : ℝ, 0 ≤ C ∧ 0 < δ₀ ∧ ∃ Bs εs ϱs : ℝ, ∃ νs : ℕ, 0 < Bs ∧ 0 < εs ∧
    ∀ (N K : ℕ) [NeZero N] (k : ℕ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))),
      IsMultiscaleGeometry L k Ω → k ≤ K → νs ≤ N →
    ∀ ϱ : ℝ, ϱs ≤ ϱ →
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j <
        ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist x y : ℝ)) →
    ∀ (W : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) (ε : ℝ), 0 ≤ ε → ε ≤ εs →
      (∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
        ‖((plaquetteHolonomy (Pi.single · 1) W p : unitary A) : A) - 1‖ ≤
          ε / layerScale L k Ω p.site ^ 2) →
    ∀ Qb : Matrix (LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ)
        (((ι → ZMod (towerSize L N K)) × ι) × κ) ℂ,
      Qb = Matrix.of (fun r p ↦ ((((L : ℝ) ^ (Fintype.card ι * (r.1.1.1.1 : ℕ)) *
        LinearMap.toMatrix (levelBasis b K) (levelBasis b (K - r.1.1.1.1))
          (towerBlockSumAverage contourFamily W (K - r.1.1.1.1))
            (⟨towerIndex L N K (K - r.1.1.1.1) r.1.1.1.2, r.1.1.2⟩, r.2) (⟨p.1.1, p.1.2⟩, p.2) :
              ℝ) : ℂ))) →
    ∀ (φm : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω → κ → ℂ) (Bφ : ℝ),
      0 ≤ Bφ → Bφ ≤ Bs → (∀ c i, ‖φm c i‖ ≤ Bφ * (((L : ℝ) ^ Fintype.card ι) ^ (c.1.1.1 : ℕ) /
        ((L : ℝ) ^ (c.1.1.1 : ℕ)) ^ 4)) → (∀ c i, star (φm c i) = φm c i) →
    ∀ Ξ : Matrix (((ι → ZMod (towerSize L N K)) × ι) × κ)
        (((ι → ZMod (towerSize L N K)) × ι) × κ) ℂ,
      Ξ = Matrix.of (fun p q : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦
        ∑ c, ∑ i : κ, φm c i * ((b.repr (fderiv ℝ (fun Yf : FineField ι A L N K ↦
          fderiv ℝ (fun Y : FineField ι A L N K ↦ towerNewCoord contourFamily W
            (K - (c.1.1.1 : ℕ)) Y ⟨towerIndex L N K (K - (c.1.1.1 : ℕ)) c.1.1.2, c.1.2⟩) Yf)
              0 (Pi.single ⟨p.1.1, p.1.2⟩ (b p.2)) (Pi.single ⟨q.1.1, q.1.2⟩ (b q.2))) i :
                ℝ) : ℂ)) →
      ∀ c₁ c₂ : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω,
        blockNorm Prod.fst Prod.fst
          (diagonal (fun r : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ ↦
              ((√(levelBondWeight (Fintype.card ι) L r.1.1.1.1 1) : ℝ) : ℂ)) *
            (Qb.submatrix id
                (Subtype.val : BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ → _) *
              (multiscaleOneFormOperator univ L k Ω (fun l ↦ 𝒜 (W l))
                (cellKernelMatrix L k Ω
                  (fun c z ↦ gaugeAverageKernel L N K contourFamily k Ω W c z 𝒜)) Qb a +
                (hessianCurlDefect b τ htr hb W - Ξ).submatrix Subtype.val Subtype.val)⁻¹ *
              (Qb.submatrix id
                (Subtype.val : BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ → _))ᴴ) *
            diagonal (fun r : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ ↦
              ((√(levelBondWeight (Fintype.card ι) L r.1.1.1.1 1) : ℝ) : ℂ)))⁻¹ c₁ c₂ ≤
          C * Real.exp (-(δ₀ * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
              (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω
              (if layer k Ω c₁.1.1.2 = c₁.1.1.1 then c₁.1.1.2
                else c₁.1.1.2 + (L ^ (c₁.1.1.1 : ℕ)) •
                  (Pi.single c₁.1.2 1 : ι → ZMod (towerSize L N K)))
              (if layer k Ω c₂.1.1.2 = c₂.1.1.1 then c₂.1.1.2
                else c₂.1.1.2 + (L ^ (c₂.1.1.1 : ℕ)) •
                  (Pi.single c₂.1.2 1 : ι → ZMod (towerSize L N K))))) := by
  have hL2 : 2 ≤ L := by omega
  have hd : 1 ≤ Fintype.card ι := Fintype.card_pos
  have hL1 : (1 : ℝ) < L := by exact_mod_cast (show 1 < L by omega)
  have hCad : 0 ≤ 4 * ∑ i, ∑ j, ‖τᵣ‖ * ‖(b i : A)‖ * ‖(b j : A)‖ := by positivity
  have hρ := selfAdjoint.norm_adjointColour_sub_one_le_mul_norm b (τ := τᵣ)
    (fun x y ↦ congrArg Complex.re (htr x y)) hb
  obtain ⟨γ, ε₀, ϱ₁, hγ, hε₀, hΦ⟩ :=
    exists_isUniformAveragingFrame_contourFrame (ι := ι) 𝒜 hCad hρ hL2 ha
  have hC : 0 ≤ (4 * ∑ i, ∑ j, ‖τᵣ‖ * ‖(b i : A)‖ * ‖(b j : A)‖) *
      gaugeAverageConst (Fintype.card ι) * (L : ℝ) ^ 2 := by
    have : 0 ≤ gaugeAverageConst (Fintype.card ι) := by unfold gaugeAverageConst; positivity
    positivity
  obtain ⟨K₀, c_g, c_K, lam, lamK, ϱK, εK, hK₀, hcg, hcK, hlam, hlamK, hϱK1, hεK, H⟩ :=
    hΦ.exists_blockNorm_inv_lineCovariance_add_le_of_rows hγ hε₀ hC hCad hρ hL2 ha
  obtain ⟨ν, ϱν, hν, hνl, hνK, -, Hν⟩ := exists_rate_forall_log_div_sub_one_le hd hL1 hlam hlamK
  obtain ⟨cH, CΞ, hcH, hCΞ, α₁, ϱ₂, ν₁, hα₁, HE⟩ :=
    exists_isHermitian_and_supForm_hessianCurlDefect_sub_of_plaquette b τ htr hb (ι := ι)
      (κ := κ) hL
  have hK4 : 0 < (4 * K₀)⁻¹ := inv_pos.2 (by positivity)
  have hκν := layerSumConst_nonneg (Fintype.card ι) L ν
  obtain ⟨qr, ε₅, hqr, hε₅, HR⟩ := exists_pos_rowsRightInverse_smallness (Fintype.card ι) L
    (2 * (Fintype.card ι + 1) * L) ν (4 * ∑ i, ∑ j, ‖τᵣ‖ * ‖(b i : A)‖ * ‖(b j : A)‖)
  obtain ⟨q₂, ε₃, B₀, hq₂, hq₂r, hε₃, hB₀, HQ⟩ := exists_pos_rowsBudget_smallness ha.le
    (X := 2 * Fintype.card ι * layerSumConst (Fintype.card ι) L ν *
      Real.exp (ν * ((((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) + 1) * L)) * (L : ℝ) ^ 2)
    (by positivity) (γ := (L : ℝ) * √(Fintype.card κ)) (by positivity) hK4 hcH hCΞ hqr
  obtain ⟨_KQ, _CΞ', -, -, H7⟩ := exists_towerLevelLineSum_rows_of_plaquette b τ htr hb
    (ι := ι) (κ := κ) hL one_pos
  obtain ⟨α₂, ϱ₃, ν₂, hα₂, H7q⟩ := H7 q₂ hq₂
  have hεs : 0 < min (min εK α₁) (min α₂ (min ε₃ ε₅)) :=
    lt_min (lt_min hεK hα₁) (lt_min hα₂ (lt_min hε₃ hε₅))
  obtain ⟨t, ht0, ht1, htν, HB⟩ := exists_pos_decayRate_smallness (Fintype.card ι)
    (M := (4 * K₀)⁻¹ / 4) (ε₀ := min (min εK α₁) (min α₂ (min ε₃ ε₅)))
    (e₀ := cH * min (min εK α₁) (min α₂ (min ε₃ ε₅)) + CΞ * B₀)
    (β := 4 * Fintype.card ι * (L : ℝ) ^ 2)
    (C := 4 * ∑ i, ∑ j, ‖τᵣ‖ * ‖(b i : A)‖ * ‖(b j : A)‖)
    (P := Real.exp (2 * Fintype.card ι * ν) * (2 * Fintype.card ι + 2 / ν))
    (Y := (√(2 * a * (1 + q₂ ^ 2 * (L : ℝ) ^ 2)) *
        Real.exp ((ν + ν) * ((((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) + 1) * L +
          Fintype.card ι)) *
        ((1 + 2 * Fintype.card ι) * layerSumConst (Fintype.card ι) L ν)) ^ 2 +
      (c_g * L * layerSumConst (Fintype.card ι) L ν) ^ 2 *
        (c_K * layerSumConst (Fintype.card ι) L ν))
    (γ := (L : ℝ) * √(Fintype.card κ))
    (δ := Real.exp (2 * ν * (((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) * L +
      2 * Fintype.card ι)))
    (δ' := layerSumConst (Fintype.card ι) L ν) hν (div_pos hK4 four_pos) hεs.le
    (add_nonneg (mul_nonneg hcH hεs.le) (mul_nonneg hCΞ hB₀.le)) (by positivity) hCad
    (by positivity) (by positivity) (by positivity) (by positivity) hκν
  have hR := HR _ hεs.le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  obtain ⟨cs, Hcs⟩ := exists_forall_rowsRightInverseEnergy_le (Fintype.card ι) L hCad ha hq₂.le
    (Real.sqrt_nonneg _) (lt_of_le_of_lt (add_le_add le_rfl
      (mul_le_mul_of_nonneg_right hq₂r (Real.sqrt_nonneg _))) hR)
  have hcs : 0 < cs := (Hcs 0 le_rfl hεs.le).2.1.trans_le (Hcs 0 le_rfl hεs.le).2.2
  have hκν' := layerSumConst_pos (Fintype.card ι) L (by omega) hν
  have hκt := layerSumConst_pos (Fintype.card ι) L (by omega) (half_pos ht0)
  obtain ⟨y₀, hy₀⟩ : ∃ y₀ : ℝ, y₀ = √(2 * (1 + q₂ ^ 2 * (L : ℝ) ^ 2)) *
      Real.exp ((t / 2 + ν) * ((((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) + 1) * L +
        Fintype.card ι)) * ((1 + 2 * Fintype.card ι) * layerSumConst (Fintype.card ι) L ν) :=
    ⟨_, rfl⟩
  obtain ⟨a₀, ha₀⟩ : ∃ a₀ : ℝ, a₀ = 2 * (4 * K₀) * Real.exp (2 * Fintype.card ι * t) *
      layerSumConst (Fintype.card ι) L (t / 2) := ⟨_, rfl⟩
  have hy₀0 : 0 < y₀ := by
    rw [hy₀]
    positivity
  have ha₀0 : 0 < a₀ := by
    rw [ha₀]
    positivity
  have hZ : 0 < y₀ ^ 2 * a₀ := by positivity
  have htS : 0 < min (t / 2 / 2) (Real.exp 1 * (t / 2) / (4 * cs * (y₀ ^ 2 * a₀))) :=
    lt_min (by positivity) (div_pos (by positivity) (by positivity))
  refine ⟨2 * cs, min (t / 2 / 2) (Real.exp 1 * (t / 2) / (4 * cs * (y₀ ^ 2 * a₀))),
    by positivity, htS, B₀, min (min εK α₁) (min α₂ (min ε₃ ε₅)),
    max (max ϱK ϱν) (max (max ϱ₂ ϱ₃)
      (max (2 * ((((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ)) + 1) * L)
        (max (2 * Fintype.card ι * ((L : ℝ) + 2) + 3) (max (4 * Fintype.card ι * (L : ℝ))
          (max (2 * (Fintype.card ι * (6 * (L : ℝ) + 1)) * L)
            (1 + 4 * Fintype.card ι * Real.log L / (t / 2))))))),
    max (max ν₁ ν₂) (12 * L + 16 * Fintype.card ι + 16), hB₀, hεs,
    fun N K _ k Ω hgeom hkK hN ϱ hϱ hsep W ε hε0 hεs' hW Qb hQb φm Bφ hBφ0 hBφ hφ hφr Ξ hΞ ↦ ?_⟩
  simp only [max_le_iff] at hϱ hN
  obtain ⟨⟨hϱK, hϱν⟩, ⟨hϱ₂, hϱ₃⟩, hϱR, hϱA, hϱA₂, hϱA₃, hϱν'⟩ := hϱ
  obtain ⟨⟨hN₁, hN₂⟩, hN₃⟩ := hN
  have hεK' : ε ≤ εK := hεs'.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hεα₁ : ε ≤ α₁ := hεs'.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hεα₂ : ε ≤ α₂ := hεs'.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hεε₃ : ε ≤ ε₃ :=
    hεs'.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hV := le_towerSize_of_twelve_mul_add_le (L := L) (N := N) (Fintype.card ι) hkK hN₃
  have hW2 : ∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
      ‖((plaquetteHolonomy (Pi.single · 1) W p : unitary A) : A) - 1‖ ≤
        α₂ / layerScale L k Ω p.site ^ 2 := fun p ↦
    (hW p).trans (div_le_div_of_nonneg_right hεα₂ (sq_nonneg _))
  have Hc := H7q N K k Ω hgeom hkK hN₂ ϱ hϱ₃ hsep univ.toList (nodup_toList _)
    (fun μ ↦ mem_toList.2 (mem_univ μ)) W hW2 Qb hQb
  have He := HE N K k Ω hgeom hkK hN₁ ϱ hϱ₂ hsep W ε hε0 hεα₁ hW φm Bφ hBφ0 hφ hφr Ξ hΞ
  obtain ⟨hrl, hrc⟩ := Hν ϱ hϱν
  have hcond' := counting_le_of_one_add_le (Fintype.card ι) (half_pos ht0) hϱν'
  have he0 : 0 ≤ cH * ε + CΞ * Bφ := add_nonneg (mul_nonneg hcH hε0) (mul_nonneg hCΞ hBφ0)
  have he1 : cH * ε + CΞ * Bφ ≤ cH * min (min εK α₁) (min α₂ (min ε₃ ε₅)) + CΞ * B₀ :=
    add_le_add (mul_le_mul_of_nonneg_left hεs' hcH) (mul_le_mul_of_nonneg_left hBφ hCΞ)
  have hHc := Hcs ε hε0 hεs'
  have key := H N K k Ω univ.toList hgeom hkK (Nat.zero_le _) hV.2.2.2 (nodup_toList _)
    (fun μ ↦ mem_toList.2 (mem_univ μ)) ϱ hϱK (by linarith) hϱA₂ hϱA₃ hsep contourFamily
    isContourChoice_contourFamily W ε hε0 hεK' hW (2 * (Fintype.card ι + 1) * L) hϱR ν hν hrc
    ν hν hνl hνK hrl hrc Qb q₂ hq₂.le Hc.1 Hc.2.1 (hessianCurlDefect b τ htr hb W - Ξ)
    (cH * ε + CΞ * Bφ) he0 He.1 He.2 (HQ ε Bφ hε0 hεε₃ hBφ0 hBφ) t ht0.le ht1 htν
    (HB ε _ hε0 hεs' he0 he1) _ _ rfl rfl hHc.1 (t / 2) (half_pos ht0) (by linarith) hcond' _
    y₀ a₀ rfl hy₀ ha₀
  exact fun c₁ c₂ ↦ (key c₁ c₂).trans (mul_le_mul (mul_le_mul_of_nonneg_left hHc.2.2 two_pos.le)
    (Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_right
      (min_div_four_mul_mul_le_of_le (half_pos ht0).le hHc.2.1 hHc.2.2 hZ)
      (layerDist_nonneg (Nat.cast_nonneg L) _ _)))) (Real.exp_pos _).le (by positivity))

open scoped Matrix.Norms.L2Operator in
/-- Said first: a REDUCTION to the bound of the multiplier of `Ξ`, which is a premise
(`B_φ ≤ B_*`): in the print the multiplier is `(L^jη)^{d+1} (H*J)(b)` of (3.136) (T. Bałaban,
CMP 99 (1985), 389), bounded there from (3.36) and (3.133). The print's averages (3.15) at the
contour family are read as the carrier's tower block-sum averages (a READING of `Q_j(U)`); all links
of the torus stand in the place of a domain with Dirichlet conditions (p. 417) and the plaquette
bound in the place of (3.35); `L ≥ 3`; the print gives no proof of (3.132) at a background
(p. 422).

**The coarse kernel `m (Qb (G⁻¹(Qb) + Δ' - Ξ)⁻¹ Qb*)⁻¹ m` in the weights of (3.132) at the print's
averages and small plaquettes, with constants chosen before the plaquette constant**: for `L ≥ 3`
and `a > 0` there are `C ≥ 0`, a rate `δ₀ > 0`, `B_* > 0`, `ε_* > 0`, `ϱ_*` and `ν_*`, depending
on `d`, `L`, `a` and the colour algebra with `b`, `τ`, bound before the volume, the depth, the
geometry, the separation, the background and the multiplier, such that under the hypotheses of
`exists_blockNorm_inv_lineCovariance_hessianCurlDefect_sub_le` the colour blocks of
the kernel between the coarse bonds `c₁`, `c₂` (`m = L^{lev}`) are at most
`C L^{|1 - d/2|} m_{c₁}⁻² m_{c₂}^{-d} e^{-δ₀ D(r(c₁), r(c₂))}`, `r` the anchor of a coarse bond
(the print's weights `(L^j)^{-2} (L^{j'})^{-d}` of (3.132)). Proof: the class theorem
`IsUniformAveragingFrame.exists_blockNorm_scale_inv_lineCovariance_scale_le_of_rows` at the data
of that theorem, its separation condition `|1 - d/2| θ ≤ t_C / 2` from
`mul_log_div_sub_one_le_half_of_one_add_le` at the rate `t_*` chosen before the separation and
`t_* ≤ t_C` (`min_div_four_mul_mul_le_of_le`); `C = 2 c_*`, `δ₀ = t_* / 2`. -/
theorem exists_blockNorm_scale_inv_lineCovariance_hessianCurlDefect_sub_le
    [Nonempty ι] [Nonempty κ] [FiniteDimensional ℂ A] {L : ℕ} [NeZero L] (hL : 3 ≤ L) {a : ℝ}
    (ha : 0 < a) :
    ∃ C δ₀ : ℝ, 0 ≤ C ∧ 0 < δ₀ ∧ ∃ Bs εs ϱs : ℝ, ∃ νs : ℕ, 0 < Bs ∧ 0 < εs ∧
    ∀ (N K : ℕ) [NeZero N] (k : ℕ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))),
      IsMultiscaleGeometry L k Ω → k ≤ K → νs ≤ N →
    ∀ ϱ : ℝ, ϱs ≤ ϱ →
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j <
        ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist x y : ℝ)) →
    ∀ (W : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) (ε : ℝ), 0 ≤ ε → ε ≤ εs →
      (∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
        ‖((plaquetteHolonomy (Pi.single · 1) W p : unitary A) : A) - 1‖ ≤
          ε / layerScale L k Ω p.site ^ 2) →
    ∀ Qb : Matrix (LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ)
        (((ι → ZMod (towerSize L N K)) × ι) × κ) ℂ,
      Qb = Matrix.of (fun r p ↦ ((((L : ℝ) ^ (Fintype.card ι * (r.1.1.1.1 : ℕ)) *
        LinearMap.toMatrix (levelBasis b K) (levelBasis b (K - r.1.1.1.1))
          (towerBlockSumAverage contourFamily W (K - r.1.1.1.1))
            (⟨towerIndex L N K (K - r.1.1.1.1) r.1.1.1.2, r.1.1.2⟩, r.2) (⟨p.1.1, p.1.2⟩, p.2) :
              ℝ) : ℂ))) →
    ∀ (φm : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω → κ → ℂ) (Bφ : ℝ),
      0 ≤ Bφ → Bφ ≤ Bs → (∀ c i, ‖φm c i‖ ≤ Bφ * (((L : ℝ) ^ Fintype.card ι) ^ (c.1.1.1 : ℕ) /
        ((L : ℝ) ^ (c.1.1.1 : ℕ)) ^ 4)) → (∀ c i, star (φm c i) = φm c i) →
    ∀ Ξ : Matrix (((ι → ZMod (towerSize L N K)) × ι) × κ)
        (((ι → ZMod (towerSize L N K)) × ι) × κ) ℂ,
      Ξ = Matrix.of (fun p q : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦
        ∑ c, ∑ i : κ, φm c i * ((b.repr (fderiv ℝ (fun Yf : FineField ι A L N K ↦
          fderiv ℝ (fun Y : FineField ι A L N K ↦ towerNewCoord contourFamily W
            (K - (c.1.1.1 : ℕ)) Y ⟨towerIndex L N K (K - (c.1.1.1 : ℕ)) c.1.1.2, c.1.2⟩) Yf)
              0 (Pi.single ⟨p.1.1, p.1.2⟩ (b p.2)) (Pi.single ⟨q.1.1, q.1.2⟩ (b q.2))) i :
                ℝ) : ℂ)) →
      ∀ c₁ c₂ : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω,
        blockNorm Prod.fst Prod.fst
          (diagonal (fun r : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ ↦
              (((L : ℝ) ^ (r.1.1.1.1 : ℕ) : ℝ) : ℂ)) *
            (Qb.submatrix id
                (Subtype.val : BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ → _) *
              (multiscaleOneFormOperator univ L k Ω (fun l ↦ 𝒜 (W l))
                (cellKernelMatrix L k Ω
                  (fun c z ↦ gaugeAverageKernel L N K contourFamily k Ω W c z 𝒜)) Qb a +
                (hessianCurlDefect b τ htr hb W - Ξ).submatrix Subtype.val Subtype.val)⁻¹ *
              (Qb.submatrix id
                (Subtype.val : BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ → _))ᴴ)⁻¹ *
            diagonal (fun r : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ ↦
              (((L : ℝ) ^ (r.1.1.1.1 : ℕ) : ℝ) : ℂ))) c₁ c₂ ≤
          C * (L : ℝ) ^ |1 - (Fintype.card ι : ℝ) / 2| * (((L : ℝ) ^ (c₁.1.1.1 : ℕ)) ^ 2)⁻¹ *
            (((L : ℝ) ^ (c₂.1.1.1 : ℕ)) ^ Fintype.card ι)⁻¹ *
            Real.exp (-(δ₀ * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
                (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω
                (if layer k Ω c₁.1.1.2 = c₁.1.1.1 then c₁.1.1.2
                  else c₁.1.1.2 + (L ^ (c₁.1.1.1 : ℕ)) •
                    (Pi.single c₁.1.2 1 : ι → ZMod (towerSize L N K)))
                (if layer k Ω c₂.1.1.2 = c₂.1.1.1 then c₂.1.1.2
                  else c₂.1.1.2 + (L ^ (c₂.1.1.1 : ℕ)) •
                    (Pi.single c₂.1.2 1 : ι → ZMod (towerSize L N K))))) := by
  have hL2 : 2 ≤ L := by omega
  have hd : 1 ≤ Fintype.card ι := Fintype.card_pos
  have hL1 : (1 : ℝ) < L := by exact_mod_cast (show 1 < L by omega)
  have hCad : 0 ≤ 4 * ∑ i, ∑ j, ‖τᵣ‖ * ‖(b i : A)‖ * ‖(b j : A)‖ := by positivity
  have hρ := selfAdjoint.norm_adjointColour_sub_one_le_mul_norm b (τ := τᵣ)
    (fun x y ↦ congrArg Complex.re (htr x y)) hb
  obtain ⟨γ, ε₀, ϱ₁, hγ, hε₀, hΦ⟩ :=
    exists_isUniformAveragingFrame_contourFrame (ι := ι) 𝒜 hCad hρ hL2 ha
  have hC : 0 ≤ (4 * ∑ i, ∑ j, ‖τᵣ‖ * ‖(b i : A)‖ * ‖(b j : A)‖) *
      gaugeAverageConst (Fintype.card ι) * (L : ℝ) ^ 2 := by
    have : 0 ≤ gaugeAverageConst (Fintype.card ι) := by unfold gaugeAverageConst; positivity
    positivity
  obtain ⟨K₀, c_g, c_K, lam, lamK, ϱK, εK, hK₀, hcg, hcK, hlam, hlamK, hϱK1, hεK, H⟩ :=
    hΦ.exists_blockNorm_scale_inv_lineCovariance_scale_le_of_rows hγ hε₀ hC hCad hρ hL2 ha
  obtain ⟨ν, ϱν, hν, hνl, hνK, -, Hν⟩ := exists_rate_forall_log_div_sub_one_le hd hL1 hlam hlamK
  obtain ⟨cH, CΞ, hcH, hCΞ, α₁, ϱ₂, ν₁, hα₁, HE⟩ :=
    exists_isHermitian_and_supForm_hessianCurlDefect_sub_of_plaquette b τ htr hb (ι := ι)
      (κ := κ) hL
  have hK4 : 0 < (4 * K₀)⁻¹ := inv_pos.2 (by positivity)
  have hκν := layerSumConst_nonneg (Fintype.card ι) L ν
  obtain ⟨qr, ε₅, hqr, hε₅, HR⟩ := exists_pos_rowsRightInverse_smallness (Fintype.card ι) L
    (2 * (Fintype.card ι + 1) * L) ν (4 * ∑ i, ∑ j, ‖τᵣ‖ * ‖(b i : A)‖ * ‖(b j : A)‖)
  obtain ⟨q₂, ε₃, B₀, hq₂, hq₂r, hε₃, hB₀, HQ⟩ := exists_pos_rowsBudget_smallness ha.le
    (X := 2 * Fintype.card ι * layerSumConst (Fintype.card ι) L ν *
      Real.exp (ν * ((((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) + 1) * L)) * (L : ℝ) ^ 2)
    (by positivity) (γ := (L : ℝ) * √(Fintype.card κ)) (by positivity) hK4 hcH hCΞ hqr
  obtain ⟨_KQ, _CΞ', -, -, H7⟩ := exists_towerLevelLineSum_rows_of_plaquette b τ htr hb
    (ι := ι) (κ := κ) hL one_pos
  obtain ⟨α₂, ϱ₃, ν₂, hα₂, H7q⟩ := H7 q₂ hq₂
  have hεs : 0 < min (min εK α₁) (min α₂ (min ε₃ ε₅)) :=
    lt_min (lt_min hεK hα₁) (lt_min hα₂ (lt_min hε₃ hε₅))
  obtain ⟨t, ht0, ht1, htν, HB⟩ := exists_pos_decayRate_smallness (Fintype.card ι)
    (M := (4 * K₀)⁻¹ / 4) (ε₀ := min (min εK α₁) (min α₂ (min ε₃ ε₅)))
    (e₀ := cH * min (min εK α₁) (min α₂ (min ε₃ ε₅)) + CΞ * B₀)
    (β := 4 * Fintype.card ι * (L : ℝ) ^ 2)
    (C := 4 * ∑ i, ∑ j, ‖τᵣ‖ * ‖(b i : A)‖ * ‖(b j : A)‖)
    (P := Real.exp (2 * Fintype.card ι * ν) * (2 * Fintype.card ι + 2 / ν))
    (Y := (√(2 * a * (1 + q₂ ^ 2 * (L : ℝ) ^ 2)) *
        Real.exp ((ν + ν) * ((((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) + 1) * L +
          Fintype.card ι)) *
        ((1 + 2 * Fintype.card ι) * layerSumConst (Fintype.card ι) L ν)) ^ 2 +
      (c_g * L * layerSumConst (Fintype.card ι) L ν) ^ 2 *
        (c_K * layerSumConst (Fintype.card ι) L ν))
    (γ := (L : ℝ) * √(Fintype.card κ))
    (δ := Real.exp (2 * ν * (((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) * L +
      2 * Fintype.card ι)))
    (δ' := layerSumConst (Fintype.card ι) L ν) hν (div_pos hK4 four_pos) hεs.le
    (add_nonneg (mul_nonneg hcH hεs.le) (mul_nonneg hCΞ hB₀.le)) (by positivity) hCad
    (by positivity) (by positivity) (by positivity) (by positivity) hκν
  have hR := HR _ hεs.le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  obtain ⟨cs, Hcs⟩ := exists_forall_rowsRightInverseEnergy_le (Fintype.card ι) L hCad ha hq₂.le
    (Real.sqrt_nonneg _) (lt_of_le_of_lt (add_le_add le_rfl
      (mul_le_mul_of_nonneg_right hq₂r (Real.sqrt_nonneg _))) hR)
  have hcs : 0 < cs := (Hcs 0 le_rfl hεs.le).2.1.trans_le (Hcs 0 le_rfl hεs.le).2.2
  have hκν' := layerSumConst_pos (Fintype.card ι) L (by omega) hν
  have hκt := layerSumConst_pos (Fintype.card ι) L (by omega) (half_pos ht0)
  obtain ⟨y₀, hy₀⟩ : ∃ y₀ : ℝ, y₀ = √(2 * (1 + q₂ ^ 2 * (L : ℝ) ^ 2)) *
      Real.exp ((t / 2 + ν) * ((((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) + 1) * L +
        Fintype.card ι)) * ((1 + 2 * Fintype.card ι) * layerSumConst (Fintype.card ι) L ν) :=
    ⟨_, rfl⟩
  obtain ⟨a₀, ha₀⟩ : ∃ a₀ : ℝ, a₀ = 2 * (4 * K₀) * Real.exp (2 * Fintype.card ι * t) *
      layerSumConst (Fintype.card ι) L (t / 2) := ⟨_, rfl⟩
  have hy₀0 : 0 < y₀ := by
    rw [hy₀]
    positivity
  have ha₀0 : 0 < a₀ := by
    rw [ha₀]
    positivity
  have hZ : 0 < y₀ ^ 2 * a₀ := by positivity
  have htS : 0 < min (t / 2 / 2) (Real.exp 1 * (t / 2) / (4 * cs * (y₀ ^ 2 * a₀))) :=
    lt_min (by positivity) (div_pos (by positivity) (by positivity))
  refine ⟨2 * cs, min (t / 2 / 2) (Real.exp 1 * (t / 2) / (4 * cs * (y₀ ^ 2 * a₀))) / 2,
    by positivity, half_pos htS, B₀, min (min εK α₁) (min α₂ (min ε₃ ε₅)),
    max (max ϱK ϱν) (max (max ϱ₂ ϱ₃)
      (max (2 * ((((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ)) + 1) * L)
        (max (2 * Fintype.card ι * ((L : ℝ) + 2) + 3) (max (4 * Fintype.card ι * (L : ℝ))
          (max (2 * (Fintype.card ι * (6 * (L : ℝ) + 1)) * L)
            (max (1 + 4 * Fintype.card ι * Real.log L / (t / 2))
              (1 + 2 * |1 - (Fintype.card ι : ℝ) / 2| * Real.log L /
                min (t / 2 / 2) (Real.exp 1 * (t / 2) / (4 * cs * (y₀ ^ 2 * a₀)))))))))),
    max (max ν₁ ν₂) (12 * L + 16 * Fintype.card ι + 16), hB₀, hεs,
    fun N K _ k Ω hgeom hkK hN ϱ hϱ hsep W ε hε0 hεs' hW Qb hQb φm Bφ hBφ0 hBφ hφ hφr Ξ hΞ ↦ ?_⟩
  simp only [max_le_iff] at hϱ hN
  obtain ⟨⟨hϱK, hϱν⟩, ⟨hϱ₂, hϱ₃⟩, hϱR, hϱA, hϱA₂, hϱA₃, hϱν', hϱθ⟩ := hϱ
  obtain ⟨⟨hN₁, hN₂⟩, hN₃⟩ := hN
  have hεK' : ε ≤ εK := hεs'.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hεα₁ : ε ≤ α₁ := hεs'.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hεα₂ : ε ≤ α₂ := hεs'.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hεε₃ : ε ≤ ε₃ :=
    hεs'.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hV := le_towerSize_of_twelve_mul_add_le (L := L) (N := N) (Fintype.card ι) hkK hN₃
  have hW2 : ∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
      ‖((plaquetteHolonomy (Pi.single · 1) W p : unitary A) : A) - 1‖ ≤
        α₂ / layerScale L k Ω p.site ^ 2 := fun p ↦
    (hW p).trans (div_le_div_of_nonneg_right hεα₂ (sq_nonneg _))
  have Hc := H7q N K k Ω hgeom hkK hN₂ ϱ hϱ₃ hsep univ.toList (nodup_toList _)
    (fun μ ↦ mem_toList.2 (mem_univ μ)) W hW2 Qb hQb
  have He := HE N K k Ω hgeom hkK hN₁ ϱ hϱ₂ hsep W ε hε0 hεα₁ hW φm Bφ hBφ0 hφ hφr Ξ hΞ
  obtain ⟨hrl, hrc⟩ := Hν ϱ hϱν
  have hcond' := counting_le_of_one_add_le (Fintype.card ι) (half_pos ht0) hϱν'
  have he0 : 0 ≤ cH * ε + CΞ * Bφ := add_nonneg (mul_nonneg hcH hε0) (mul_nonneg hCΞ hBφ0)
  have he1 : cH * ε + CΞ * Bφ ≤ cH * min (min εK α₁) (min α₂ (min ε₃ ε₅)) + CΞ * B₀ :=
    add_le_add (mul_le_mul_of_nonneg_left hεs' hcH) (mul_le_mul_of_nonneg_left hBφ hCΞ)
  have hHc := Hcs ε hε0 hεs'
  have key := H N K k Ω univ.toList hgeom hkK (Nat.zero_le _) hV.2.2.2 (nodup_toList _)
    (fun μ ↦ mem_toList.2 (mem_univ μ)) ϱ hϱK (by linarith) hϱA₂ hϱA₃ hsep contourFamily
    isContourChoice_contourFamily W ε hε0 hεK' hW (2 * (Fintype.card ι + 1) * L) hϱR ν hν hrc
    ν hν hνl hνK hrl hrc Qb q₂ hq₂.le Hc.1 Hc.2.1 (hessianCurlDefect b τ htr hb W - Ξ)
    (cH * ε + CΞ * Bφ) he0 He.1 He.2 (HQ ε Bφ hε0 hεε₃ hBφ0 hBφ) t ht0.le ht1 htν
    (HB ε _ hε0 hεs' he0 he1) _ _ rfl rfl hHc.1 (t / 2) (half_pos ht0) (by linarith) hcond' _
    y₀ a₀ rfl hy₀ ha₀
  have hϱ1 : 1 < ϱ := hϱK1.trans_le hϱK
  have hst := min_div_four_mul_mul_le_of_le (half_pos ht0).le hHc.2.1 hHc.2.2 hZ
  have hθC := (mul_log_div_sub_one_le_half_of_one_add_le htS hϱ1 hϱθ).trans
    (div_le_div_of_nonneg_right hst two_pos.le)
  exact fun c₁ c₂ ↦ (key hθC c₁ c₂).trans (mul_le_mul (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hHc.2.2 two_pos.le) (by positivity)) (by positivity))
      (by positivity))
    (Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right hst two_pos.le) (layerDist_nonneg (Nat.cast_nonneg L) _ _))))
    (Real.exp_pos _).le (by positivity))

open scoped Matrix.Norms.L2Operator in
/-- Said first: a REDUCTION to the bound of the multiplier of `Ξ`, which is a premise
(`B_φ ≤ B_*`): in the print the multiplier is `(L^jη)^{d+1} (H*J)(b)` of (3.136) (T. Bałaban,
CMP 99 (1985), 389), bounded there from (3.36) and (3.133). The print's averages (3.15) at the
contour family are read as the carrier's tower block-sum averages (a READING of `Q_j(U)`); all links
of the torus stand in the place of a domain with Dirichlet conditions (p. 417) and the plaquette
bound in the place of (3.35); `L ≥ 3`. The class theorem
`IsUniformAveragingFrame.exists_blockSchurNorm_constrainedMinimizer_add_le_of_rows` states the first
bound of (3.133), p. 422, in the block Schur algebra; the print states (3.133) pointwise.

**The first bound of (3.133) for the constrained minimiser at the print's averages and small
plaquettes, with the rate and the constant chosen before the plaquette constant**: for `L ≥ 3` and
`a > 0` there are a rate `σ' > 0`, `C ≥ 0`, `B_* > 0`, `ε_* > 0`, `ϱ_*` and `ν_*`, depending on
`d`, `L`, `a` and the colour algebra with `b`, `τ`, bound before the volume, the depth, the
geometry, the separation, the background and the multiplier, such that under the hypotheses of
`exists_blockNorm_inv_lineCovariance_hessianCurlDefect_sub_le`:
`Ĉ = W₁^{1/2} Qb (G⁻¹(Qb) + Δ' - Ξ)⁻¹ Qb* W₁^{1/2}` is invertible and the constrained minimiser
`H = (G⁻¹ + Δ' - Ξ)⁻¹ Qb* (Qb (G⁻¹ + Δ' - Ξ)⁻¹ Qb*)⁻¹` (the print's `H` of (3.126)) has
`𝒩_{σ'}(S⁻¹ H W₁^{-1/2}) ≤ C`. Proof: the class theorem at the data of that theorem,
`σ' = t_* / 2` with `t_* ≤ t_C` (`min_div_four_mul_mul_le_of_le`) and its counting condition from
`counting_le_of_one_add_le`, both chosen before the separation, and `c(ε) ≤ c_*`
(`exists_forall_rowsRightInverseEnergy_le`): `C = a₀ y₀ 4 d c_* κ_{σ'}`. -/
theorem exists_blockSchurNorm_constrainedMinimizer_hessianCurlDefect_sub_le
    [Nonempty ι] [Nonempty κ] [FiniteDimensional ℂ A] {L : ℕ} [NeZero L] (hL : 3 ≤ L) {a : ℝ}
    (ha : 0 < a) :
    ∃ σ' C : ℝ, 0 < σ' ∧ 0 ≤ C ∧ ∃ Bs εs ϱs : ℝ, ∃ νs : ℕ, 0 < Bs ∧ 0 < εs ∧
    ∀ (N K : ℕ) [NeZero N] (k : ℕ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))),
      IsMultiscaleGeometry L k Ω → k ≤ K → νs ≤ N →
    ∀ ϱ : ℝ, ϱs ≤ ϱ →
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j <
        ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist x y : ℝ)) →
    ∀ (W : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) (ε : ℝ), 0 ≤ ε → ε ≤ εs →
      (∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
        ‖((plaquetteHolonomy (Pi.single · 1) W p : unitary A) : A) - 1‖ ≤
          ε / layerScale L k Ω p.site ^ 2) →
    ∀ Qb : Matrix (LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ)
        (((ι → ZMod (towerSize L N K)) × ι) × κ) ℂ,
      Qb = Matrix.of (fun r p ↦ ((((L : ℝ) ^ (Fintype.card ι * (r.1.1.1.1 : ℕ)) *
        LinearMap.toMatrix (levelBasis b K) (levelBasis b (K - r.1.1.1.1))
          (towerBlockSumAverage contourFamily W (K - r.1.1.1.1))
            (⟨towerIndex L N K (K - r.1.1.1.1) r.1.1.1.2, r.1.1.2⟩, r.2) (⟨p.1.1, p.1.2⟩, p.2) :
              ℝ) : ℂ))) →
    ∀ (φm : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω → κ → ℂ) (Bφ : ℝ),
      0 ≤ Bφ → Bφ ≤ Bs → (∀ c i, ‖φm c i‖ ≤ Bφ * (((L : ℝ) ^ Fintype.card ι) ^ (c.1.1.1 : ℕ) /
        ((L : ℝ) ^ (c.1.1.1 : ℕ)) ^ 4)) → (∀ c i, star (φm c i) = φm c i) →
    ∀ Ξ : Matrix (((ι → ZMod (towerSize L N K)) × ι) × κ)
        (((ι → ZMod (towerSize L N K)) × ι) × κ) ℂ,
      Ξ = Matrix.of (fun p q : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦
        ∑ c, ∑ i : κ, φm c i * ((b.repr (fderiv ℝ (fun Yf : FineField ι A L N K ↦
          fderiv ℝ (fun Y : FineField ι A L N K ↦ towerNewCoord contourFamily W
            (K - (c.1.1.1 : ℕ)) Y ⟨towerIndex L N K (K - (c.1.1.1 : ℕ)) c.1.1.2, c.1.2⟩) Yf)
              0 (Pi.single ⟨p.1.1, p.1.2⟩ (b p.2)) (Pi.single ⟨q.1.1, q.1.2⟩ (b q.2))) i :
                ℝ) : ℂ)) →
      IsUnit (diagonal (fun r : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ ↦
            ((√(levelBondWeight (Fintype.card ι) L r.1.1.1.1 1) : ℝ) : ℂ)) *
          (Qb.submatrix id
              (Subtype.val : BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ → _) *
            (multiscaleOneFormOperator univ L k Ω (fun l ↦ 𝒜 (W l))
              (cellKernelMatrix L k Ω
                (fun c z ↦ gaugeAverageKernel L N K contourFamily k Ω W c z 𝒜)) Qb a +
              (hessianCurlDefect b τ htr hb W - Ξ).submatrix Subtype.val Subtype.val)⁻¹ *
            (Qb.submatrix id
              (Subtype.val : BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ → _))ᴴ) *
          diagonal (fun r : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ ↦
            ((√(levelBondWeight (Fintype.card ι) L r.1.1.1.1 1) : ℝ) : ℂ))) ∧
      (blockSchurNorm (expWeight σ' fun u v : (ι → ZMod (towerSize L N K)) ⊕
          LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω ↦
          layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω
            (Sum.elim id (fun c : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω ↦
              if layer k Ω c.1.1.2 = c.1.1.1 then c.1.1.2
              else c.1.1.2 + (L ^ (c.1.1.1 : ℕ)) •
                (Pi.single c.1.2 1 : ι → ZMod (towerSize L N K))) u)
            (Sum.elim id (fun c : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω ↦
              if layer k Ω c.1.1.2 = c.1.1.1 then c.1.1.2
              else c.1.1.2 + (L ^ (c.1.1.1 : ℕ)) •
                (Pi.single c.1.2 1 : ι → ZMod (towerSize L N K))) v))
        (fun i : BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ ↦
          (Sum.inl (layerCorner L k Ω i.1.1.1) : (ι → ZMod (towerSize L N K)) ⊕
            LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω))
        (fun r : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ ↦
          (Sum.inr r.1 : (ι → ZMod (towerSize L N K)) ⊕
            LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω))
        (diagonal (fun i : BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ ↦
            ((layerScale L k Ω i.1.1.1 : ℝ) : ℂ)⁻¹) *
          constrainedMinimizer (multiscaleOneFormOperator univ L k Ω (fun l ↦ 𝒜 (W l))
              (cellKernelMatrix L k Ω
                (fun c z ↦ gaugeAverageKernel L N K contourFamily k Ω W c z 𝒜)) Qb a +
              (hessianCurlDefect b τ htr hb W - Ξ).submatrix Subtype.val Subtype.val)⁻¹
            (Qb.submatrix id
              (Subtype.val : BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ → _)) *
          diagonal (fun r : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ ↦
            ((√(levelBondWeight (Fintype.card ι) L r.1.1.1.1 1) : ℝ) : ℂ)⁻¹)) : ℝ) ≤ C := by
  have hL2 : 2 ≤ L := by omega
  have hd : 1 ≤ Fintype.card ι := Fintype.card_pos
  have hL1 : (1 : ℝ) < L := by exact_mod_cast (show 1 < L by omega)
  have hCad : 0 ≤ 4 * ∑ i, ∑ j, ‖τᵣ‖ * ‖(b i : A)‖ * ‖(b j : A)‖ := by positivity
  have hρ := selfAdjoint.norm_adjointColour_sub_one_le_mul_norm b (τ := τᵣ)
    (fun x y ↦ congrArg Complex.re (htr x y)) hb
  obtain ⟨γ, ε₀, ϱ₁, hγ, hε₀, hΦ⟩ :=
    exists_isUniformAveragingFrame_contourFrame (ι := ι) 𝒜 hCad hρ hL2 ha
  have hC : 0 ≤ (4 * ∑ i, ∑ j, ‖τᵣ‖ * ‖(b i : A)‖ * ‖(b j : A)‖) *
      gaugeAverageConst (Fintype.card ι) * (L : ℝ) ^ 2 := by
    have : 0 ≤ gaugeAverageConst (Fintype.card ι) := by unfold gaugeAverageConst; positivity
    positivity
  obtain ⟨K₀, c_g, c_K, lam, lamK, ϱK, εK, hK₀, hcg, hcK, hlam, hlamK, hϱK1, hεK, H⟩ :=
    hΦ.exists_blockSchurNorm_constrainedMinimizer_add_le_of_rows hγ hε₀ hC hCad hρ hL2 ha
  obtain ⟨ν, ϱν, hν, hνl, hνK, -, Hν⟩ := exists_rate_forall_log_div_sub_one_le hd hL1 hlam hlamK
  obtain ⟨cH, CΞ, hcH, hCΞ, α₁, ϱ₂, ν₁, hα₁, HE⟩ :=
    exists_isHermitian_and_supForm_hessianCurlDefect_sub_of_plaquette b τ htr hb (ι := ι)
      (κ := κ) hL
  have hK4 : 0 < (4 * K₀)⁻¹ := inv_pos.2 (by positivity)
  have hκν := layerSumConst_nonneg (Fintype.card ι) L ν
  obtain ⟨qr, ε₅, hqr, hε₅, HR⟩ := exists_pos_rowsRightInverse_smallness (Fintype.card ι) L
    (2 * (Fintype.card ι + 1) * L) ν (4 * ∑ i, ∑ j, ‖τᵣ‖ * ‖(b i : A)‖ * ‖(b j : A)‖)
  obtain ⟨q₂, ε₃, B₀, hq₂, hq₂r, hε₃, hB₀, HQ⟩ := exists_pos_rowsBudget_smallness ha.le
    (X := 2 * Fintype.card ι * layerSumConst (Fintype.card ι) L ν *
      Real.exp (ν * ((((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) + 1) * L)) * (L : ℝ) ^ 2)
    (by positivity) (γ := (L : ℝ) * √(Fintype.card κ)) (by positivity) hK4 hcH hCΞ hqr
  obtain ⟨_KQ, _CΞ', -, -, H7⟩ := exists_towerLevelLineSum_rows_of_plaquette b τ htr hb
    (ι := ι) (κ := κ) hL one_pos
  obtain ⟨α₂, ϱ₃, ν₂, hα₂, H7q⟩ := H7 q₂ hq₂
  have hεs : 0 < min (min εK α₁) (min α₂ (min ε₃ ε₅)) :=
    lt_min (lt_min hεK hα₁) (lt_min hα₂ (lt_min hε₃ hε₅))
  obtain ⟨t, ht0, ht1, htν, HB⟩ := exists_pos_decayRate_smallness (Fintype.card ι)
    (M := (4 * K₀)⁻¹ / 4) (ε₀ := min (min εK α₁) (min α₂ (min ε₃ ε₅)))
    (e₀ := cH * min (min εK α₁) (min α₂ (min ε₃ ε₅)) + CΞ * B₀)
    (β := 4 * Fintype.card ι * (L : ℝ) ^ 2)
    (C := 4 * ∑ i, ∑ j, ‖τᵣ‖ * ‖(b i : A)‖ * ‖(b j : A)‖)
    (P := Real.exp (2 * Fintype.card ι * ν) * (2 * Fintype.card ι + 2 / ν))
    (Y := (√(2 * a * (1 + q₂ ^ 2 * (L : ℝ) ^ 2)) *
        Real.exp ((ν + ν) * ((((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) + 1) * L +
          Fintype.card ι)) *
        ((1 + 2 * Fintype.card ι) * layerSumConst (Fintype.card ι) L ν)) ^ 2 +
      (c_g * L * layerSumConst (Fintype.card ι) L ν) ^ 2 *
        (c_K * layerSumConst (Fintype.card ι) L ν))
    (γ := (L : ℝ) * √(Fintype.card κ))
    (δ := Real.exp (2 * ν * (((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) * L +
      2 * Fintype.card ι)))
    (δ' := layerSumConst (Fintype.card ι) L ν) hν (div_pos hK4 four_pos) hεs.le
    (add_nonneg (mul_nonneg hcH hεs.le) (mul_nonneg hCΞ hB₀.le)) (by positivity) hCad
    (by positivity) (by positivity) (by positivity) (by positivity) hκν
  have hR := HR _ hεs.le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  obtain ⟨cs, Hcs⟩ := exists_forall_rowsRightInverseEnergy_le (Fintype.card ι) L hCad ha hq₂.le
    (Real.sqrt_nonneg _) (lt_of_le_of_lt (add_le_add le_rfl
      (mul_le_mul_of_nonneg_right hq₂r (Real.sqrt_nonneg _))) hR)
  have hcs : 0 < cs := (Hcs 0 le_rfl hεs.le).2.1.trans_le (Hcs 0 le_rfl hεs.le).2.2
  have hκν' := layerSumConst_pos (Fintype.card ι) L (by omega) hν
  have hκt := layerSumConst_pos (Fintype.card ι) L (by omega) (half_pos ht0)
  obtain ⟨y₀, hy₀⟩ : ∃ y₀ : ℝ, y₀ = √(2 * (1 + q₂ ^ 2 * (L : ℝ) ^ 2)) *
      Real.exp ((t / 2 + ν) * ((((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) + 1) * L +
        Fintype.card ι)) * ((1 + 2 * Fintype.card ι) * layerSumConst (Fintype.card ι) L ν) :=
    ⟨_, rfl⟩
  obtain ⟨a₀, ha₀⟩ : ∃ a₀ : ℝ, a₀ = 2 * (4 * K₀) * Real.exp (2 * Fintype.card ι * t) *
      layerSumConst (Fintype.card ι) L (t / 2) := ⟨_, rfl⟩
  have hy₀0 : 0 < y₀ := by
    rw [hy₀]
    positivity
  have ha₀0 : 0 < a₀ := by
    rw [ha₀]
    positivity
  have hZ : 0 < y₀ ^ 2 * a₀ := by positivity
  have htS : 0 < min (t / 2 / 2) (Real.exp 1 * (t / 2) / (4 * cs * (y₀ ^ 2 * a₀))) :=
    lt_min (by positivity) (div_pos (by positivity) (by positivity))
  refine ⟨min (t / 2 / 2) (Real.exp 1 * (t / 2) / (4 * cs * (y₀ ^ 2 * a₀))) / 2,
    a₀ * y₀ * (4 * Fintype.card ι * cs * layerSumConst (Fintype.card ι) L
      (min (t / 2 / 2) (Real.exp 1 * (t / 2) / (4 * cs * (y₀ ^ 2 * a₀))) / 2)),
    half_pos htS, mul_nonneg (by positivity) (mul_nonneg (by positivity)
      (layerSumConst_nonneg _ _ _)), B₀, min (min εK α₁) (min α₂ (min ε₃ ε₅)),
    max (max ϱK ϱν) (max (max ϱ₂ ϱ₃)
      (max (2 * ((((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ)) + 1) * L)
        (max (2 * Fintype.card ι * ((L : ℝ) + 2) + 3) (max (4 * Fintype.card ι * (L : ℝ))
          (max (2 * (Fintype.card ι * (6 * (L : ℝ) + 1)) * L)
            (max (1 + 4 * Fintype.card ι * Real.log L / (t / 2))
              (1 + 4 * Fintype.card ι * Real.log L /
                (min (t / 2 / 2) (Real.exp 1 * (t / 2) / (4 * cs * (y₀ ^ 2 * a₀))) / 2)))))))),
    max (max ν₁ ν₂) (12 * L + 16 * Fintype.card ι + 16), hB₀, hεs,
    fun N K _ k Ω hgeom hkK hN ϱ hϱ hsep W ε hε0 hεs' hW Qb hQb φm Bφ hBφ0 hBφ hφ hφr Ξ hΞ ↦ ?_⟩
  simp only [max_le_iff] at hϱ hN
  obtain ⟨⟨hϱK, hϱν⟩, ⟨hϱ₂, hϱ₃⟩, hϱR, hϱA, hϱA₂, hϱA₃, hϱν', hϱσ⟩ := hϱ
  obtain ⟨⟨hN₁, hN₂⟩, hN₃⟩ := hN
  have hεK' : ε ≤ εK := hεs'.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hεα₁ : ε ≤ α₁ := hεs'.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hεα₂ : ε ≤ α₂ := hεs'.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hεε₃ : ε ≤ ε₃ :=
    hεs'.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hV := le_towerSize_of_twelve_mul_add_le (L := L) (N := N) (Fintype.card ι) hkK hN₃
  have hW2 : ∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
      ‖((plaquetteHolonomy (Pi.single · 1) W p : unitary A) : A) - 1‖ ≤
        α₂ / layerScale L k Ω p.site ^ 2 := fun p ↦
    (hW p).trans (div_le_div_of_nonneg_right hεα₂ (sq_nonneg _))
  have Hc := H7q N K k Ω hgeom hkK hN₂ ϱ hϱ₃ hsep univ.toList (nodup_toList _)
    (fun μ ↦ mem_toList.2 (mem_univ μ)) W hW2 Qb hQb
  have He := HE N K k Ω hgeom hkK hN₁ ϱ hϱ₂ hsep W ε hε0 hεα₁ hW φm Bφ hBφ0 hφ hφr Ξ hΞ
  obtain ⟨hrl, hrc⟩ := Hν ϱ hϱν
  have hcond' := counting_le_of_one_add_le (Fintype.card ι) (half_pos ht0) hϱν'
  have he0 : 0 ≤ cH * ε + CΞ * Bφ := add_nonneg (mul_nonneg hcH hε0) (mul_nonneg hCΞ hBφ0)
  have he1 : cH * ε + CΞ * Bφ ≤ cH * min (min εK α₁) (min α₂ (min ε₃ ε₅)) + CΞ * B₀ :=
    add_le_add (mul_le_mul_of_nonneg_left hεs' hcH) (mul_le_mul_of_nonneg_left hBφ hCΞ)
  have hHc := Hcs ε hε0 hεs'
  have key := H N K k Ω univ.toList hgeom hkK (Nat.zero_le _) hV.2.2.2 (nodup_toList _)
    (fun μ ↦ mem_toList.2 (mem_univ μ)) ϱ hϱK (by linarith) hϱA₂ hϱA₃ hsep contourFamily
    isContourChoice_contourFamily W ε hε0 hεK' hW (2 * (Fintype.card ι + 1) * L) hϱR ν hν hrc
    ν hν hνl hνK hrl hrc Qb q₂ hq₂.le Hc.1 Hc.2.1 (hessianCurlDefect b τ htr hb W - Ξ)
    (cH * ε + CΞ * Bφ) he0 He.1 He.2 (HQ ε Bφ hε0 hεε₃ hBφ0 hBφ) t ht0.le ht1 htν
    (HB ε _ hε0 hεs' he0 he1) _ _ rfl rfl hHc.1 (t / 2) (half_pos ht0) (by linarith) hcond' _
    y₀ a₀ rfl hy₀ ha₀
  have hst := min_div_four_mul_mul_le_of_le (half_pos ht0).le hHc.2.1 hHc.2.2 hZ
  have hσ := counting_le_of_one_add_le (Fintype.card ι) (half_pos htS) hϱσ
  have key2 := key (min (t / 2 / 2) (Real.exp 1 * (t / 2) / (4 * cs * (y₀ ^ 2 * a₀))) / 2)
    (half_pos htS) (by linarith) hσ
  exact ⟨key2.1, key2.2.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hHc.2.2 (by positivity)) (layerSumConst_nonneg _ _ _))
    (by positivity))⟩

end Regime

section Witness

open scoped Matrix.Norms.L2Operator MatrixOrder

variable (b : Module.Basis κ ℝ (selfAdjoint (Matrix (Fin 2) (Fin 2) ℂ)))
  (τ : Matrix (Fin 2) (Fin 2) ℂ →ₚ[ℂ] ℂ) (htr : ∀ x y, τ (x * y) = τ (y * x))
  (hb : ∀ c c', Complex.reCLM.comp (ContinuousLinearMap.restrictScalars ℝ
    (PositiveContinuousLinearMap.ofClass τ : Matrix (Fin 2) (Fin 2) ℂ →L[ℂ] ℂ))
      ((b c : Matrix (Fin 2) (Fin 2) ℂ) * b c') = if c = c' then 1 else 0)

/-- The real part of the trace. -/
local notation "τᵣ" => Complex.reCLM.comp (ContinuousLinearMap.restrictScalars ℝ
  (PositiveContinuousLinearMap.ofClass τ : Matrix (Fin 2) (Fin 2) ℂ →L[ℂ] ℂ))

/-- The adjoint representation in the coordinates of `b`, at the real part of the trace. -/
local notation "𝒜" =>
  selfAdjoint.adjointColour b τᵣ (fun x y ↦ congrArg Complex.re (htr x y)) hb

/-- Said first: a WITNESS, at the colour algebra of the complex `2 × 2` matrices with `b`, `τ` as in
`gaugeComplementHessian_premises_curved_witness`; depth `K = k = 1`; the data of
`towerLevelLineSum_rows_of_plaquette_witness` at the theorem's `ε_*` and `B_*`.

**The hypotheses of `exists_isUnit_and_blockNorm_inv_hessianCurlDefect_sub_le_of_plaquette` hold
together at a curved background with a nonzero real multiplier, and its conclusion holds there**:
for `L ≥ 3`, directions `μ₀ < ν₀` and `a > 0`, with the theorem's `K₀` and rate `t > 0`, there are
a base `N + 1`, a geometry `Ω` whose domains are the whole torus, a background `W` of `2 × 2`
unitaries whose plaquette in the plane `(μ₀, ν₀)` is not `1` at any site, and a real multiplier
`φ` that vanishes nowhere, such that `T = G⁻¹(Qb) + (Δ' - Ξ)` at the print's averages `Qb` and the
second jets `Ξ` of `φ` is invertible and the blocks of `S⁻¹ T⁻¹ S⁻¹` are at most
`2 (4 K₀) e^{2 d t} e^{-t D}`. The theorem is applied at `N = ν_*`, `ϱ = ϱ_*`, `ε = ε_*` and
`B_φ = B_*`.

Exercises: (i) premise satisfiability of the reduction, jointly, at one curved background with a
nonzero multiplier at the bound `B_*`; the regime-dependent hypotheses of the class theorem (the
separation, the rate and counting conditions, the volume, the smallness of `ε`, of the comparison
parameter and of `e`, the budget at `t`) are compiled implications inside the theorem;
(iii) non-degeneracy: the curvature and the nonvanishing of the multiplier are stated in the same
example. Not (ii). NOT shown: `Ξ ≠ 0` or `Δ' ≠ 0` at this background. -/
theorem isUnit_and_blockNorm_inv_hessianCurlDefect_sub_curved_witness [Nonempty κ] {L : ℕ}
    [NeZero L] (hL : 3 ≤ L) {μ₀ ν₀ : ι} (hμν : μ₀ < ν₀) {a : ℝ} (ha : 0 < a) :
    ∃ K₀ t : ℝ, 0 < K₀ ∧ 0 < t ∧ ∃ (N : ℕ) (Ω : ℕ → Finset (ι → ZMod (towerSize L (N + 1) 1)))
      (W : LatticeLink (ι → ZMod (towerSize L (N + 1) 1)) ι →
        unitary (Matrix (Fin 2) (Fin 2) ℂ))
      (φm : LevelBond (univ : Finset (ι → ZMod (towerSize L (N + 1) 1))) L 1 Ω → κ → ℂ),
      (∀ x, plaquetteHolonomy (Pi.single · 1) W ⟨x, μ₀, ν₀, hμν⟩ ≠ 1) ∧ (∀ c i, φm c i ≠ 0) ∧
      (∀ c i, star (φm c i) = φm c i) ∧
      (let Qb : Matrix (LevelBond (univ : Finset (ι → ZMod (towerSize L (N + 1) 1))) L 1 Ω × κ)
          (((ι → ZMod (towerSize L (N + 1) 1)) × ι) × κ) ℂ :=
        Matrix.of fun r p ↦ ((((L : ℝ) ^ (Fintype.card ι * (r.1.1.1.1 : ℕ)) *
          LinearMap.toMatrix (levelBasis b 1) (levelBasis b (1 - r.1.1.1.1))
            (towerBlockSumAverage contourFamily W (1 - r.1.1.1.1))
              (⟨towerIndex L (N + 1) 1 (1 - r.1.1.1.1) r.1.1.1.2, r.1.1.2⟩, r.2)
                (⟨p.1.1, p.1.2⟩, p.2) : ℝ) : ℂ))
      let Ξ : Matrix (((ι → ZMod (towerSize L (N + 1) 1)) × ι) × κ)
          (((ι → ZMod (towerSize L (N + 1) 1)) × ι) × κ) ℂ :=
        Matrix.of (fun p q : ((ι → ZMod (towerSize L (N + 1) 1)) × ι) × κ ↦
          ∑ c, ∑ i : κ, φm c i * ((b.repr (fderiv ℝ
            (fun Yf : FineField ι (Matrix (Fin 2) (Fin 2) ℂ) L (N + 1) 1 ↦ fderiv ℝ
              (fun Y : FineField ι (Matrix (Fin 2) (Fin 2) ℂ) L (N + 1) 1 ↦
                towerNewCoord contourFamily W (1 - (c.1.1.1 : ℕ)) Y
                  ⟨towerIndex L (N + 1) 1 (1 - (c.1.1.1 : ℕ)) c.1.1.2, c.1.2⟩) Yf)
              0 (Pi.single ⟨p.1.1, p.1.2⟩ (b p.2)) (Pi.single ⟨q.1.1, q.1.2⟩ (b q.2))) i :
                ℝ) : ℂ))
      let T := multiscaleOneFormOperator univ L 1 Ω (fun l ↦ 𝒜 (W l))
          (cellKernelMatrix L 1 Ω
            (fun c z ↦ gaugeAverageKernel L (N + 1) 1 contourFamily 1 Ω W c z 𝒜)) Qb a +
        (hessianCurlDefect b τ htr hb W - Ξ).submatrix Subtype.val Subtype.val
      IsUnit T ∧ ∀ y z : ι → ZMod (towerSize L (N + 1) 1), layerCorner L 1 Ω z = z →
        blockNorm (fun i : BondOn (univ : Finset (ι → ZMod (towerSize L (N + 1) 1))) κ ↦
            layerCorner L 1 Ω i.1.1.1)
          (fun i : BondOn (univ : Finset (ι → ZMod (towerSize L (N + 1) 1))) κ ↦
            layerCorner L 1 Ω i.1.1.1)
          (diagonal (fun i : BondOn (univ : Finset (ι → ZMod (towerSize L (N + 1) 1))) κ ↦
              (((layerScale L 1 Ω i.1.1.1)⁻¹ : ℝ) : ℂ)) * T⁻¹ *
            diagonal (fun i : BondOn (univ : Finset (ι → ZMod (towerSize L (N + 1) 1))) κ ↦
              (((layerScale L 1 Ω i.1.1.1)⁻¹ : ℝ) : ℂ))) y z ≤
          2 * (4 * K₀) * Real.exp (2 * Fintype.card ι * t) *
            Real.exp (-(t * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
              (Pi.single μ 1 : ι → ZMod (towerSize L (N + 1) 1)))) (L : ℝ) 1 Ω y z))) := by
  have : Nonempty ι := ⟨μ₀⟩
  obtain ⟨K₀, t, hK₀, ht, Bs, εs, ϱs, νs, hBs, hεs, H⟩ :=
    exists_isUnit_and_blockNorm_inv_hessianCurlDefect_sub_le_of_plaquette b τ htr hb (ι := ι)
      (κ := κ) hL ha
  obtain ⟨Ω, W, φm, hgeom, hsep, -, -, hW, hφ, hφr, hcurv, -, hφ0⟩ :=
    towerLevelLineSum_rows_of_plaquette_witness (κ := κ) (L := L) hμν νs hεs hBs
  refine ⟨K₀, t, hK₀, ht, νs, Ω, W, φm, hcurv, hφ0, hφr, ?_⟩
  intro Qb Ξ T
  exact H (νs + 1) 1 1 Ω hgeom le_rfl (Nat.le_succ νs) ϱs le_rfl (hsep ϱs) W εs hεs.le le_rfl hW
    Qb rfl φm Bs hBs.le le_rfl hφ hφr Ξ rfl

/-- Said first: a WITNESS, at the colour algebra of the complex `2 × 2` matrices with `b`, `τ` as in
`gaugeComplementHessian_premises_curved_witness`; depth `K = k = 1`; the data of
`towerLevelLineSum_rows_of_plaquette_witness` at the theorem's `ε_*` and `B_*`.

**The hypotheses of `exists_pointwise_inv_hessianCurlDefect_sub_le` hold together at
a curved background with a nonzero real multiplier, and its conclusion holds there**: for `L ≥ 3`,
directions `μ₀ < ν₀` and `a > 0`, with the theorem's `C` and rate `δ₀ > 0`, there are a base
`N + 1`, a geometry `Ω` whose domains are the whole torus, a background `W` of `2 × 2` unitaries
whose plaquette in the plane `(μ₀, ν₀)` is not `1` at any site, and a real multiplier `φ` that
vanishes nowhere, such that `T = G⁻¹(Qb) + (Δ' - Ξ)` at the print's averages `Qb` and the second
jets `Ξ` of `φ` is invertible and `T⁻¹` has the value and covariant gradient bounds
`C M₀ ℓ(x)² e^{-δ₀ D}` and `C M₀ ℓ(x) e^{-δ₀ D}`. The theorem is applied at `N = ν_*`, `ϱ = ϱ_*`,
`ε = ε_*` and `B_φ = B_*`.

Exercises: (i) premise satisfiability of the reduction, jointly, at one curved background with a
nonzero multiplier at the bound `B_*`; the regime-dependent hypotheses of the class theorem (the
separation, the rate and counting conditions at `ν` and `μ`, the volume, the smallness of `ε`, of
the comparison parameter, of `e` and of the bootstrap, the budget at `t`) are compiled implications
inside the theorem; (iii) non-degeneracy: the curvature and the nonvanishing of the multiplier are
stated in the same example. Not (ii). NOT shown: `Ξ ≠ 0` or `Δ' ≠ 0` at this background. -/
theorem pointwise_inv_hessianCurlDefect_sub_curved_witness
    [Nonempty κ] {L : ℕ} [NeZero L] (hL : 3 ≤ L) {μ₀ ν₀ : ι} (hμν : μ₀ < ν₀) {a : ℝ} (ha : 0 < a) :
    ∃ C δ₀ : ℝ, 0 ≤ C ∧ 0 < δ₀ ∧ ∃ (N : ℕ) (Ω : ℕ → Finset (ι → ZMod (towerSize L (N + 1) 1)))
      (W : LatticeLink (ι → ZMod (towerSize L (N + 1) 1)) ι →
        unitary (Matrix (Fin 2) (Fin 2) ℂ))
      (φm : LevelBond (univ : Finset (ι → ZMod (towerSize L (N + 1) 1))) L 1 Ω → κ → ℂ),
      (∀ x, plaquetteHolonomy (Pi.single · 1) W ⟨x, μ₀, ν₀, hμν⟩ ≠ 1) ∧ (∀ c i, φm c i ≠ 0) ∧
      (∀ c i, star (φm c i) = φm c i) ∧
      (let Qb : Matrix (LevelBond (univ : Finset (ι → ZMod (towerSize L (N + 1) 1))) L 1 Ω × κ)
          (((ι → ZMod (towerSize L (N + 1) 1)) × ι) × κ) ℂ :=
        Matrix.of fun r p ↦ ((((L : ℝ) ^ (Fintype.card ι * (r.1.1.1.1 : ℕ)) *
          LinearMap.toMatrix (levelBasis b 1) (levelBasis b (1 - r.1.1.1.1))
            (towerBlockSumAverage contourFamily W (1 - r.1.1.1.1))
              (⟨towerIndex L (N + 1) 1 (1 - r.1.1.1.1) r.1.1.1.2, r.1.1.2⟩, r.2)
                (⟨p.1.1, p.1.2⟩, p.2) : ℝ) : ℂ))
      let Ξ : Matrix (((ι → ZMod (towerSize L (N + 1) 1)) × ι) × κ)
          (((ι → ZMod (towerSize L (N + 1) 1)) × ι) × κ) ℂ :=
        Matrix.of (fun p q : ((ι → ZMod (towerSize L (N + 1) 1)) × ι) × κ ↦
          ∑ c, ∑ i : κ, φm c i * ((b.repr (fderiv ℝ
            (fun Yf : FineField ι (Matrix (Fin 2) (Fin 2) ℂ) L (N + 1) 1 ↦ fderiv ℝ
              (fun Y : FineField ι (Matrix (Fin 2) (Fin 2) ℂ) L (N + 1) 1 ↦
                towerNewCoord contourFamily W (1 - (c.1.1.1 : ℕ)) Y
                  ⟨towerIndex L (N + 1) 1 (1 - (c.1.1.1 : ℕ)) c.1.1.2, c.1.2⟩) Yf)
              0 (Pi.single ⟨p.1.1, p.1.2⟩ (b p.2)) (Pi.single ⟨q.1.1, q.1.2⟩ (b q.2))) i :
                ℝ) : ℂ))
      let T := multiscaleOneFormOperator univ L 1 Ω (fun l ↦ 𝒜 (W l))
          (cellKernelMatrix L 1 Ω
              (fun c z ↦ gaugeAverageKernel L (N + 1) 1 contourFamily 1 Ω W c z 𝒜))
          Qb a + (hessianCurlDefect b τ htr hb W - Ξ).submatrix Subtype.val Subtype.val
      IsUnit T ∧
      ∀ (c : ι → ZMod (towerSize L (N + 1) 1)), layerCorner L 1 Ω c = c →
      ∀ f : BondOn (univ : Finset (ι → ZMod (towerSize L (N + 1) 1))) κ → ℂ,
      (∀ i, f i ≠ 0 → layerCorner L 1 Ω i.1.1.1 = c) → ∀ M₀ : ℝ,
      (∀ p, ‖euclideanField (fun y ↦ f ⟨y, Or.inl (mem_univ _)⟩) p‖ ≤ M₀) →
      ∀ (x : ι → ZMod (towerSize L (N + 1) 1)) (ν' : ι),
      ‖euclideanField (fun y ↦ (T⁻¹ *ᵥ f) ⟨y, Or.inl (mem_univ _)⟩) (x, ν')‖ ≤
        C * M₀ * layerScale L 1 Ω x ^ 2 *
          Real.exp (-(δ₀ * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod (towerSize L (N + 1) 1)))) (L : ℝ) 1 Ω
                (layerCorner L 1 Ω x) c)) ∧
      ∀ μ' : ι, ‖euclideanField (torusDiffMatrix (fun l ↦ 𝒜 (W l)) *ᵥ
          fun s ↦ (T⁻¹ *ᵥ f) ⟨((s.1, ν'), s.2), Or.inl (mem_univ _)⟩) (x, μ')‖ ≤
        C * M₀ * layerScale L 1 Ω x *
          Real.exp (-(δ₀ * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod (towerSize L (N + 1) 1)))) (L : ℝ) 1 Ω
            (layerCorner L 1 Ω x) c))) := by
  have : Nonempty ι := ⟨μ₀⟩
  obtain ⟨C, δ₀, hX, hY, Bs, εs, ϱs, νs, hBs, hεs, H⟩ :=
    exists_pointwise_inv_hessianCurlDefect_sub_le b τ htr hb
      (ι := ι) (κ := κ) hL ha
  obtain ⟨Ω, W, φm, hgeom, hsep, -, -, hW, hφ, hφr, hcurv, -, hφ0⟩ :=
    towerLevelLineSum_rows_of_plaquette_witness (κ := κ) (L := L) hμν νs hεs hBs
  refine ⟨C, δ₀, hX, hY, νs, Ω, W, φm, hcurv, hφ0, hφr, ?_⟩
  intro Qb Ξ
  exact H (νs + 1) 1 1 Ω hgeom le_rfl (Nat.le_succ νs) ϱs le_rfl (hsep ϱs) W εs hεs.le le_rfl hW
    Qb rfl φm Bs hBs.le le_rfl hφ hφr Ξ rfl

/-- Said first: a WITNESS, at the colour algebra of the complex `2 × 2` matrices with `b`, `τ` as in
`gaugeComplementHessian_premises_curved_witness`; depth `K = k = 1`; the data of
`towerLevelLineSum_rows_of_plaquette_witness` at the theorem's `ε_*` and `B_*`.

**The hypotheses of `exists_blockNorm_inv_lineCovariance_hessianCurlDefect_sub_le`
hold together at a curved background with a nonzero real multiplier, and its conclusion holds
there**: for `L ≥ 3`, directions `μ₀ < ν₀` and `a > 0`, with the theorem's `C` and rate `δ₀ > 0`,
there are a base `N + 1`, a geometry `Ω` whose domains are the whole torus, a background `W` of
`2 × 2` unitaries whose plaquette in the plane `(μ₀, ν₀)` is not `1` at any site, and a real
multiplier `φ` that vanishes nowhere, such that the blocks of the inverse of the normalised coarse
covariance of `G⁻¹(Qb) + (Δ' - Ξ)` are at most `C e^{-δ₀ D}`. The theorem is applied at
`N = ν_*`, `ϱ = ϱ_*`, `ε = ε_*` and `B_φ = B_*`.

Exercises: (i) premise satisfiability of the reduction, jointly, at one curved background with a
nonzero multiplier at the bound `B_*`; the regime-dependent hypotheses of the class theorem (the
separation, the counting conditions at `ν` and `ν'`, the volume, the smallness of `ε`, of the
comparison parameter and of `e`, the budget at `t`, `δ₁ + δ₂ < 1`) are compiled implications inside
the theorem; (iii) non-degeneracy: the curvature and the nonvanishing of the multiplier are stated
in the same example. Not (ii). NOT shown: `Ξ ≠ 0` or `Δ' ≠ 0` at this background. -/
theorem blockNorm_inv_lineCovariance_hessianCurlDefect_sub_curved_witness
    [Nonempty κ] {L : ℕ} [NeZero L] (hL : 3 ≤ L) {μ₀ ν₀ : ι} (hμν : μ₀ < ν₀) {a : ℝ} (ha : 0 < a) :
    ∃ C δ₀ : ℝ, 0 ≤ C ∧ 0 < δ₀ ∧ ∃ (N : ℕ) (Ω : ℕ → Finset (ι → ZMod (towerSize L (N + 1) 1)))
      (W : LatticeLink (ι → ZMod (towerSize L (N + 1) 1)) ι →
        unitary (Matrix (Fin 2) (Fin 2) ℂ))
      (φm : LevelBond (univ : Finset (ι → ZMod (towerSize L (N + 1) 1))) L 1 Ω → κ → ℂ),
      (∀ x, plaquetteHolonomy (Pi.single · 1) W ⟨x, μ₀, ν₀, hμν⟩ ≠ 1) ∧ (∀ c i, φm c i ≠ 0) ∧
      (∀ c i, star (φm c i) = φm c i) ∧
      (let Qb : Matrix (LevelBond (univ : Finset (ι → ZMod (towerSize L (N + 1) 1))) L 1 Ω × κ)
          (((ι → ZMod (towerSize L (N + 1) 1)) × ι) × κ) ℂ :=
        Matrix.of fun r p ↦ ((((L : ℝ) ^ (Fintype.card ι * (r.1.1.1.1 : ℕ)) *
          LinearMap.toMatrix (levelBasis b 1) (levelBasis b (1 - r.1.1.1.1))
            (towerBlockSumAverage contourFamily W (1 - r.1.1.1.1))
              (⟨towerIndex L (N + 1) 1 (1 - r.1.1.1.1) r.1.1.1.2, r.1.1.2⟩, r.2)
                (⟨p.1.1, p.1.2⟩, p.2) : ℝ) : ℂ))
      let Ξ : Matrix (((ι → ZMod (towerSize L (N + 1) 1)) × ι) × κ)
          (((ι → ZMod (towerSize L (N + 1) 1)) × ι) × κ) ℂ :=
        Matrix.of (fun p q : ((ι → ZMod (towerSize L (N + 1) 1)) × ι) × κ ↦
          ∑ c, ∑ i : κ, φm c i * ((b.repr (fderiv ℝ
            (fun Yf : FineField ι (Matrix (Fin 2) (Fin 2) ℂ) L (N + 1) 1 ↦ fderiv ℝ
              (fun Y : FineField ι (Matrix (Fin 2) (Fin 2) ℂ) L (N + 1) 1 ↦
                towerNewCoord contourFamily W (1 - (c.1.1.1 : ℕ)) Y
                  ⟨towerIndex L (N + 1) 1 (1 - (c.1.1.1 : ℕ)) c.1.1.2, c.1.2⟩) Yf)
              0 (Pi.single ⟨p.1.1, p.1.2⟩ (b p.2)) (Pi.single ⟨q.1.1, q.1.2⟩ (b q.2))) i :
                ℝ) : ℂ))
      ∀ c₁ c₂ : LevelBond (univ : Finset (ι → ZMod (towerSize L (N + 1) 1))) L 1 Ω,
        blockNorm Prod.fst Prod.fst
          (diagonal (fun r : LevelBond (univ : Finset (ι → ZMod (towerSize L (N + 1) 1))) L 1 Ω
              × κ ↦
              ((√(levelBondWeight (Fintype.card ι) L r.1.1.1.1 1) : ℝ) : ℂ)) *
            (Qb.submatrix id
                (Subtype.val : BondOn (univ : Finset (ι → ZMod (towerSize L (N + 1) 1))) κ → _) *
              (multiscaleOneFormOperator univ L 1 Ω (fun l ↦ 𝒜 (W l))
                (cellKernelMatrix L 1 Ω
                  (fun c z ↦ gaugeAverageKernel L (N + 1) 1 contourFamily 1 Ω W c z 𝒜)) Qb a +
                (hessianCurlDefect b τ htr hb W - Ξ).submatrix Subtype.val Subtype.val)⁻¹ *
              (Qb.submatrix id
                (Subtype.val : BondOn (univ : Finset (ι → ZMod (towerSize L (N + 1) 1))) κ → _))ᴴ) *
            diagonal (fun r : LevelBond (univ : Finset (ι → ZMod (towerSize L (N + 1) 1))) L 1 Ω
                × κ ↦
              ((√(levelBondWeight (Fintype.card ι) L r.1.1.1.1 1) : ℝ) : ℂ)))⁻¹ c₁ c₂ ≤
          C * Real.exp (-(δ₀ * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
              (Pi.single μ 1 : ι → ZMod (towerSize L (N + 1) 1)))) (L : ℝ) 1 Ω
              (if layer 1 Ω c₁.1.1.2 = c₁.1.1.1 then c₁.1.1.2
                else c₁.1.1.2 + (L ^ (c₁.1.1.1 : ℕ)) •
                  (Pi.single c₁.1.2 1 : ι → ZMod (towerSize L (N + 1) 1)))
              (if layer 1 Ω c₂.1.1.2 = c₂.1.1.1 then c₂.1.1.2
                else c₂.1.1.2 + (L ^ (c₂.1.1.1 : ℕ)) •
                  (Pi.single c₂.1.2 1 : ι → ZMod (towerSize L (N + 1) 1)))))) := by
  have : Nonempty ι := ⟨μ₀⟩
  obtain ⟨C, δ₀, hX, hY, Bs, εs, ϱs, νs, hBs, hεs, H⟩ :=
    exists_blockNorm_inv_lineCovariance_hessianCurlDefect_sub_le b τ htr hb
      (ι := ι) (κ := κ) hL ha
  obtain ⟨Ω, W, φm, hgeom, hsep, -, -, hW, hφ, hφr, hcurv, -, hφ0⟩ :=
    towerLevelLineSum_rows_of_plaquette_witness (κ := κ) (L := L) hμν νs hεs hBs
  refine ⟨C, δ₀, hX, hY, νs, Ω, W, φm, hcurv, hφ0, hφr, ?_⟩
  intro Qb Ξ
  exact H (νs + 1) 1 1 Ω hgeom le_rfl (Nat.le_succ νs) ϱs le_rfl (hsep ϱs) W εs hεs.le le_rfl hW
    Qb rfl φm Bs hBs.le le_rfl hφ hφr Ξ rfl

/-- Said first: a WITNESS, at the colour algebra of the complex `2 × 2` matrices with `b`, `τ` as in
`gaugeComplementHessian_premises_curved_witness`; depth `K = k = 1`; the data of
`towerLevelLineSum_rows_of_plaquette_witness` at the theorem's `ε_*` and `B_*`.

**The hypotheses of
`exists_blockNorm_scale_inv_lineCovariance_hessianCurlDefect_sub_le` hold together at
a curved background with a nonzero real multiplier, and its conclusion holds there**: for `L ≥ 3`,
directions `μ₀ < ν₀` and `a > 0`, with the theorem's `C` and rate `δ₀ > 0`, there are a base
`N + 1`, a geometry `Ω` whose domains are the whole torus, a background `W` of `2 × 2` unitaries
whose plaquette in the plane `(μ₀, ν₀)` is not `1` at any site, and a real multiplier `φ` that
vanishes nowhere, such that the colour blocks of the coarse kernel `m (Qb T⁻¹ Qb*)⁻¹ m`,
`T = G⁻¹(Qb) + (Δ' - Ξ)`, are at most `C L^{|1 - d/2|} m_{c₁}⁻² m_{c₂}^{-d} e^{-δ₀ D}`. The
statement is applied at `N = ν_*`, `ϱ = ϱ_*`, `ε = ε_*` and `B_φ = B_*`.

Exercises: (i) premise satisfiability of the reduction, jointly, at one curved background with a
nonzero multiplier at the bound `B_*`; the regime-dependent hypotheses of the class theorem (as for
`blockNorm_inv_lineCovariance_hessianCurlDefect_sub_curved_witness`, and the separation condition
`|1 - d/2| θ ≤ t_C / 2`) are compiled implications inside the theorem; (iii) non-degeneracy: the
curvature and the nonvanishing of the multiplier are stated in the same example. Not (ii). NOT
shown: `Ξ ≠ 0` or `Δ' ≠ 0` at this background. -/
theorem blockNorm_scale_inv_lineCovariance_hessianCurlDefect_sub_curved_witness
    [Nonempty κ] {L : ℕ} [NeZero L] (hL : 3 ≤ L) {μ₀ ν₀ : ι} (hμν : μ₀ < ν₀) {a : ℝ} (ha : 0 < a) :
    ∃ C δ₀ : ℝ, 0 ≤ C ∧ 0 < δ₀ ∧ ∃ (N : ℕ) (Ω : ℕ → Finset (ι → ZMod (towerSize L (N + 1) 1)))
      (W : LatticeLink (ι → ZMod (towerSize L (N + 1) 1)) ι →
        unitary (Matrix (Fin 2) (Fin 2) ℂ))
      (φm : LevelBond (univ : Finset (ι → ZMod (towerSize L (N + 1) 1))) L 1 Ω → κ → ℂ),
      (∀ x, plaquetteHolonomy (Pi.single · 1) W ⟨x, μ₀, ν₀, hμν⟩ ≠ 1) ∧ (∀ c i, φm c i ≠ 0) ∧
      (∀ c i, star (φm c i) = φm c i) ∧
      (let Qb : Matrix (LevelBond (univ : Finset (ι → ZMod (towerSize L (N + 1) 1))) L 1 Ω × κ)
          (((ι → ZMod (towerSize L (N + 1) 1)) × ι) × κ) ℂ :=
        Matrix.of fun r p ↦ ((((L : ℝ) ^ (Fintype.card ι * (r.1.1.1.1 : ℕ)) *
          LinearMap.toMatrix (levelBasis b 1) (levelBasis b (1 - r.1.1.1.1))
            (towerBlockSumAverage contourFamily W (1 - r.1.1.1.1))
              (⟨towerIndex L (N + 1) 1 (1 - r.1.1.1.1) r.1.1.1.2, r.1.1.2⟩, r.2)
                (⟨p.1.1, p.1.2⟩, p.2) : ℝ) : ℂ))
      let Ξ : Matrix (((ι → ZMod (towerSize L (N + 1) 1)) × ι) × κ)
          (((ι → ZMod (towerSize L (N + 1) 1)) × ι) × κ) ℂ :=
        Matrix.of (fun p q : ((ι → ZMod (towerSize L (N + 1) 1)) × ι) × κ ↦
          ∑ c, ∑ i : κ, φm c i * ((b.repr (fderiv ℝ
            (fun Yf : FineField ι (Matrix (Fin 2) (Fin 2) ℂ) L (N + 1) 1 ↦ fderiv ℝ
              (fun Y : FineField ι (Matrix (Fin 2) (Fin 2) ℂ) L (N + 1) 1 ↦
                towerNewCoord contourFamily W (1 - (c.1.1.1 : ℕ)) Y
                  ⟨towerIndex L (N + 1) 1 (1 - (c.1.1.1 : ℕ)) c.1.1.2, c.1.2⟩) Yf)
              0 (Pi.single ⟨p.1.1, p.1.2⟩ (b p.2)) (Pi.single ⟨q.1.1, q.1.2⟩ (b q.2))) i :
                ℝ) : ℂ))
      ∀ c₁ c₂ : LevelBond (univ : Finset (ι → ZMod (towerSize L (N + 1) 1))) L 1 Ω,
        blockNorm Prod.fst Prod.fst
          (diagonal (fun r : LevelBond (univ : Finset (ι → ZMod (towerSize L (N + 1) 1))) L 1 Ω
              × κ ↦
              (((L : ℝ) ^ (r.1.1.1.1 : ℕ) : ℝ) : ℂ)) *
            (Qb.submatrix id
                (Subtype.val : BondOn (univ : Finset (ι → ZMod (towerSize L (N + 1) 1))) κ → _) *
              (multiscaleOneFormOperator univ L 1 Ω (fun l ↦ 𝒜 (W l))
                (cellKernelMatrix L 1 Ω
                  (fun c z ↦ gaugeAverageKernel L (N + 1) 1 contourFamily 1 Ω W c z 𝒜)) Qb a +
                (hessianCurlDefect b τ htr hb W - Ξ).submatrix Subtype.val Subtype.val)⁻¹ *
              (Qb.submatrix id
                (Subtype.val : BondOn (univ : Finset (ι → ZMod (towerSize L (N + 1) 1)))
                    κ → _))ᴴ)⁻¹ *
            diagonal (fun r : LevelBond (univ : Finset (ι → ZMod (towerSize L (N + 1) 1))) L 1 Ω
                × κ ↦
              (((L : ℝ) ^ (r.1.1.1.1 : ℕ) : ℝ) : ℂ))) c₁ c₂ ≤
          C * (L : ℝ) ^ |1 - (Fintype.card ι : ℝ) / 2| * (((L : ℝ) ^ (c₁.1.1.1 : ℕ)) ^ 2)⁻¹ *
            (((L : ℝ) ^ (c₂.1.1.1 : ℕ)) ^ Fintype.card ι)⁻¹ *
            Real.exp (-(δ₀ * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
                (Pi.single μ 1 : ι → ZMod (towerSize L (N + 1) 1)))) (L : ℝ) 1 Ω
                (if layer 1 Ω c₁.1.1.2 = c₁.1.1.1 then c₁.1.1.2
                  else c₁.1.1.2 + (L ^ (c₁.1.1.1 : ℕ)) •
                    (Pi.single c₁.1.2 1 : ι → ZMod (towerSize L (N + 1) 1)))
                (if layer 1 Ω c₂.1.1.2 = c₂.1.1.1 then c₂.1.1.2
                  else c₂.1.1.2 + (L ^ (c₂.1.1.1 : ℕ)) •
                    (Pi.single c₂.1.2 1 : ι → ZMod (towerSize L (N + 1) 1)))))) := by
  have : Nonempty ι := ⟨μ₀⟩
  obtain ⟨C, δ₀, hX, hY, Bs, εs, ϱs, νs, hBs, hεs, H⟩ :=
    exists_blockNorm_scale_inv_lineCovariance_hessianCurlDefect_sub_le b τ htr hb
      (ι := ι) (κ := κ) hL ha
  obtain ⟨Ω, W, φm, hgeom, hsep, -, -, hW, hφ, hφr, hcurv, -, hφ0⟩ :=
    towerLevelLineSum_rows_of_plaquette_witness (κ := κ) (L := L) hμν νs hεs hBs
  refine ⟨C, δ₀, hX, hY, νs, Ω, W, φm, hcurv, hφ0, hφr, ?_⟩
  intro Qb Ξ
  exact H (νs + 1) 1 1 Ω hgeom le_rfl (Nat.le_succ νs) ϱs le_rfl (hsep ϱs) W εs hεs.le le_rfl hW
    Qb rfl φm Bs hBs.le le_rfl hφ hφr Ξ rfl

/-- Said first: a WITNESS, at the colour algebra of the complex `2 × 2` matrices with `b`, `τ` as in
`gaugeComplementHessian_premises_curved_witness`; depth `K = k = 1`; the data of
`towerLevelLineSum_rows_of_plaquette_witness` at the theorem's `ε_*` and `B_*`.

**The hypotheses of
`exists_blockSchurNorm_constrainedMinimizer_hessianCurlDefect_sub_le` hold together at
a curved background with a nonzero real multiplier, and its conclusion holds there**: for `L ≥ 3`,
directions `μ₀ < ν₀` and `a > 0`, with the theorem's rate `σ' > 0` and `C`, there are a base
`N + 1`, a geometry `Ω` whose domains are the whole torus, a background `W` of `2 × 2` unitaries
whose plaquette in the plane `(μ₀, ν₀)` is not `1` at any site, and a real multiplier `φ` that
vanishes nowhere, such that the normalised coarse covariance `Ĉ` of
`T = G⁻¹(Qb) + (Δ' - Ξ)` is invertible and the constrained minimiser has
`𝒩_{σ'}(S⁻¹ H W₁^{-1/2}) ≤ C`. The theorem is applied at `N = ν_*`, `ϱ = ϱ_*`, `ε = ε_*` and
`B_φ = B_*`.

Exercises: (i) premise satisfiability of the reduction, jointly, at one curved background with a
nonzero multiplier at the bound `B_*`; the regime-dependent hypotheses of the class theorem (as for
`blockNorm_inv_lineCovariance_hessianCurlDefect_sub_curved_witness`, and `2 σ' ≤ t_C` with the
counting condition at `σ'`) are compiled implications inside the theorem; (iii) non-degeneracy:
the curvature and the nonvanishing of the multiplier are stated in the same example. Not (ii). NOT
shown: `Ξ ≠ 0` or `Δ' ≠ 0` at this background. -/
theorem blockSchurNorm_constrainedMinimizer_hessianCurlDefect_sub_curved_witness
    [Nonempty κ] {L : ℕ} [NeZero L] (hL : 3 ≤ L) {μ₀ ν₀ : ι} (hμν : μ₀ < ν₀) {a : ℝ} (ha : 0 < a) :
    ∃ σ' C : ℝ, 0 < σ' ∧ 0 ≤ C ∧ ∃ (N : ℕ) (Ω : ℕ → Finset (ι → ZMod (towerSize L (N + 1) 1)))
      (W : LatticeLink (ι → ZMod (towerSize L (N + 1) 1)) ι →
        unitary (Matrix (Fin 2) (Fin 2) ℂ))
      (φm : LevelBond (univ : Finset (ι → ZMod (towerSize L (N + 1) 1))) L 1 Ω → κ → ℂ),
      (∀ x, plaquetteHolonomy (Pi.single · 1) W ⟨x, μ₀, ν₀, hμν⟩ ≠ 1) ∧ (∀ c i, φm c i ≠ 0) ∧
      (∀ c i, star (φm c i) = φm c i) ∧
      (let Qb : Matrix (LevelBond (univ : Finset (ι → ZMod (towerSize L (N + 1) 1))) L 1 Ω × κ)
          (((ι → ZMod (towerSize L (N + 1) 1)) × ι) × κ) ℂ :=
        Matrix.of fun r p ↦ ((((L : ℝ) ^ (Fintype.card ι * (r.1.1.1.1 : ℕ)) *
          LinearMap.toMatrix (levelBasis b 1) (levelBasis b (1 - r.1.1.1.1))
            (towerBlockSumAverage contourFamily W (1 - r.1.1.1.1))
              (⟨towerIndex L (N + 1) 1 (1 - r.1.1.1.1) r.1.1.1.2, r.1.1.2⟩, r.2)
                (⟨p.1.1, p.1.2⟩, p.2) : ℝ) : ℂ))
      let Ξ : Matrix (((ι → ZMod (towerSize L (N + 1) 1)) × ι) × κ)
          (((ι → ZMod (towerSize L (N + 1) 1)) × ι) × κ) ℂ :=
        Matrix.of (fun p q : ((ι → ZMod (towerSize L (N + 1) 1)) × ι) × κ ↦
          ∑ c, ∑ i : κ, φm c i * ((b.repr (fderiv ℝ
            (fun Yf : FineField ι (Matrix (Fin 2) (Fin 2) ℂ) L (N + 1) 1 ↦ fderiv ℝ
              (fun Y : FineField ι (Matrix (Fin 2) (Fin 2) ℂ) L (N + 1) 1 ↦
                towerNewCoord contourFamily W (1 - (c.1.1.1 : ℕ)) Y
                  ⟨towerIndex L (N + 1) 1 (1 - (c.1.1.1 : ℕ)) c.1.1.2, c.1.2⟩) Yf)
              0 (Pi.single ⟨p.1.1, p.1.2⟩ (b p.2)) (Pi.single ⟨q.1.1, q.1.2⟩ (b q.2))) i :
                ℝ) : ℂ))
      IsUnit (diagonal (fun r : LevelBond (univ : Finset (ι → ZMod (towerSize L (N + 1) 1))) L 1 Ω
          × κ ↦
            ((√(levelBondWeight (Fintype.card ι) L r.1.1.1.1 1) : ℝ) : ℂ)) *
          (Qb.submatrix id
              (Subtype.val : BondOn (univ : Finset (ι → ZMod (towerSize L (N + 1) 1))) κ → _) *
            (multiscaleOneFormOperator univ L 1 Ω (fun l ↦ 𝒜 (W l))
              (cellKernelMatrix L 1 Ω
                (fun c z ↦ gaugeAverageKernel L (N + 1) 1 contourFamily 1 Ω W c z 𝒜)) Qb a +
              (hessianCurlDefect b τ htr hb W - Ξ).submatrix Subtype.val Subtype.val)⁻¹ *
            (Qb.submatrix id
              (Subtype.val : BondOn (univ : Finset (ι → ZMod (towerSize L (N + 1) 1))) κ → _))ᴴ) *
          diagonal (fun r : LevelBond (univ : Finset (ι → ZMod (towerSize L (N + 1) 1))) L 1 Ω × κ ↦
            ((√(levelBondWeight (Fintype.card ι) L r.1.1.1.1 1) : ℝ) : ℂ))) ∧
      (blockSchurNorm (expWeight σ' fun u v : (ι → ZMod (towerSize L (N + 1) 1)) ⊕
          LevelBond (univ : Finset (ι → ZMod (towerSize L (N + 1) 1))) L 1 Ω ↦
          layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod (towerSize L (N + 1) 1)))) (L : ℝ) 1 Ω
            (Sum.elim id (fun c : LevelBond (univ : Finset (ι → ZMod (towerSize L (N + 1) 1)))
                L 1 Ω ↦
              if layer 1 Ω c.1.1.2 = c.1.1.1 then c.1.1.2
              else c.1.1.2 + (L ^ (c.1.1.1 : ℕ)) •
                (Pi.single c.1.2 1 : ι → ZMod (towerSize L (N + 1) 1))) u)
            (Sum.elim id (fun c : LevelBond (univ : Finset (ι → ZMod (towerSize L (N + 1) 1)))
                L 1 Ω ↦
              if layer 1 Ω c.1.1.2 = c.1.1.1 then c.1.1.2
              else c.1.1.2 + (L ^ (c.1.1.1 : ℕ)) •
                (Pi.single c.1.2 1 : ι → ZMod (towerSize L (N + 1) 1))) v))
        (fun i : BondOn (univ : Finset (ι → ZMod (towerSize L (N + 1) 1))) κ ↦
          (Sum.inl (layerCorner L 1 Ω i.1.1.1) : (ι → ZMod (towerSize L (N + 1) 1)) ⊕
            LevelBond (univ : Finset (ι → ZMod (towerSize L (N + 1) 1))) L 1 Ω))
        (fun r : LevelBond (univ : Finset (ι → ZMod (towerSize L (N + 1) 1))) L 1 Ω × κ ↦
          (Sum.inr r.1 : (ι → ZMod (towerSize L (N + 1) 1)) ⊕
            LevelBond (univ : Finset (ι → ZMod (towerSize L (N + 1) 1))) L 1 Ω))
        (diagonal (fun i : BondOn (univ : Finset (ι → ZMod (towerSize L (N + 1) 1))) κ ↦
            ((layerScale L 1 Ω i.1.1.1 : ℝ) : ℂ)⁻¹) *
          constrainedMinimizer (multiscaleOneFormOperator univ L 1 Ω (fun l ↦ 𝒜 (W l))
              (cellKernelMatrix L 1 Ω
                (fun c z ↦ gaugeAverageKernel L (N + 1) 1 contourFamily 1 Ω W c z 𝒜)) Qb a +
              (hessianCurlDefect b τ htr hb W - Ξ).submatrix Subtype.val Subtype.val)⁻¹
            (Qb.submatrix id
              (Subtype.val : BondOn (univ : Finset (ι → ZMod (towerSize L (N + 1) 1))) κ → _)) *
          diagonal (fun r : LevelBond (univ : Finset (ι → ZMod (towerSize L (N + 1) 1))) L 1 Ω × κ ↦
            ((√(levelBondWeight (Fintype.card ι) L r.1.1.1.1 1) : ℝ) : ℂ)⁻¹)) : ℝ) ≤ C) := by
  have : Nonempty ι := ⟨μ₀⟩
  obtain ⟨σ', C, hX, hY, Bs, εs, ϱs, νs, hBs, hεs, H⟩ :=
    exists_blockSchurNorm_constrainedMinimizer_hessianCurlDefect_sub_le b τ htr hb
      (ι := ι) (κ := κ) hL ha
  obtain ⟨Ω, W, φm, hgeom, hsep, -, -, hW, hφ, hφr, hcurv, -, hφ0⟩ :=
    towerLevelLineSum_rows_of_plaquette_witness (κ := κ) (L := L) hμν νs hεs hBs
  refine ⟨σ', C, hX, hY, νs, Ω, W, φm, hcurv, hφ0, hφr, ?_⟩
  intro Qb Ξ
  exact H (νs + 1) 1 1 Ω hgeom le_rfl (Nat.le_succ νs) ϱs le_rfl (hsep ϱs) W εs hεs.le le_rfl hW
    Qb rfl φm Bs hBs.le le_rfl hφ hφr Ξ rfl

end Witness

end LatticeGauge.Multiscale

/-! ### Axiom guards -/

/-- info:
'LatticeGauge.Multiscale.exists_rate_forall_log_div_sub_one_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.exists_rate_forall_log_div_sub_one_le

/-- info:
'LatticeGauge.Multiscale.exists_pos_decayRate_smallness'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.exists_pos_decayRate_smallness

/-- info:
'LatticeGauge.Multiscale.exists_pos_rowsBudget_smallness'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.exists_pos_rowsBudget_smallness

/-- info:
'LatticeGauge.Multiscale.exists_isUnit_and_blockNorm_inv_hessianCurlDefect_sub_le_of_plaquette'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.exists_isUnit_and_blockNorm_inv_hessianCurlDefect_sub_le_of_plaquette

/-- info:
'LatticeGauge.Multiscale.isUnit_and_blockNorm_inv_hessianCurlDefect_sub_curved_witness'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.isUnit_and_blockNorm_inv_hessianCurlDefect_sub_curved_witness

/-- info:
'LatticeGauge.Multiscale.exists_pos_bootstrapSmallness_local_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.exists_pos_bootstrapSmallness_local_le

/-- info:
'LatticeGauge.Multiscale.exists_forall_rowsRightInverseEnergy_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.exists_forall_rowsRightInverseEnergy_le

/-- info:
'LatticeGauge.Multiscale.min_div_four_mul_mul_le_of_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.min_div_four_mul_mul_le_of_le

/-- info:
'LatticeGauge.Multiscale.counting_le_of_one_add_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.counting_le_of_one_add_le

/-- info:
'LatticeGauge.Multiscale.mul_log_div_sub_one_le_half_of_one_add_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.mul_log_div_sub_one_le_half_of_one_add_le

/-- info:
'LatticeGauge.Multiscale.exists_pointwise_inv_hessianCurlDefect_sub_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.exists_pointwise_inv_hessianCurlDefect_sub_le

/-- info:
'LatticeGauge.Multiscale.exists_blockNorm_inv_lineCovariance_hessianCurlDefect_sub_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.exists_blockNorm_inv_lineCovariance_hessianCurlDefect_sub_le

/-- info:
'LatticeGauge.Multiscale.exists_blockNorm_scale_inv_lineCovariance_hessianCurlDefect_sub_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.exists_blockNorm_scale_inv_lineCovariance_hessianCurlDefect_sub_le

/-- info:
'LatticeGauge.Multiscale.exists_blockSchurNorm_constrainedMinimizer_hessianCurlDefect_sub_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.exists_blockSchurNorm_constrainedMinimizer_hessianCurlDefect_sub_le

/-- info:
'LatticeGauge.Multiscale.pointwise_inv_hessianCurlDefect_sub_curved_witness'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.pointwise_inv_hessianCurlDefect_sub_curved_witness

/-- info:
'LatticeGauge.Multiscale.blockNorm_inv_lineCovariance_hessianCurlDefect_sub_curved_witness'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.blockNorm_inv_lineCovariance_hessianCurlDefect_sub_curved_witness

/-- info:
'LatticeGauge.Multiscale.blockNorm_scale_inv_lineCovariance_hessianCurlDefect_sub_curved_witness'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.blockNorm_scale_inv_lineCovariance_hessianCurlDefect_sub_curved_witness

/-- info:
'LatticeGauge.Multiscale.blockSchurNorm_constrainedMinimizer_hessianCurlDefect_sub_curved_witness'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.blockSchurNorm_constrainedMinimizer_hessianCurlDefect_sub_curved_witness
