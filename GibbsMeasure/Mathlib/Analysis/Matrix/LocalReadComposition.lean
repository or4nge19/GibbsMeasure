/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.Matrix.WeightedNorm

/-!
# The inverse of a perturbed identity composed with a local kernel

For a finite index set `m` with a distance function `ρ` (zero on the diagonal, triangle
inequality), a matrix `R` whose row norm weighted by `exp (ν ρ)` is at most `q ≤ 1/2`, and a
kernel `F : Matrix m β R` that is **local**: its column `b` is supported in a finite read patch
`S b`, within `ρ`-distance `R₀` of a site `y b`, with entries at most `Φ b` and
`∑_{u ∈ S b} exp (-ν ρ(u, y b)) ≤ κ`:

* `norm_ringInverse_one_add_apply_le`: `‖(1 + R)⁻¹ c u‖ ≤ 2 exp (-ν ρ(c, u))` (the Neumann series
  in the weighted row norm);
* `norm_ringInverse_one_add_mul_apply_le`: `‖((1 + R)⁻¹ F) c b‖ ≤
  2 Φ(b) κ e^{2 ν R₀} exp (-ν ρ(c, y b))`.

This is the composition of T. Bałaban, CMP 102 (1985), 277, Sect. C, (69)–(73)
(`D′ = (I + 𝓡)⁻¹ F`, the off-diagonal derivative of the background field), in the counting
normalisation `𝓡̂_{cu} = m_u 𝓡(c, u)` of research note rs17 §8, (8.4)–(8.6): the four steps are the
weighted inverse, the triangle inequality to the read patch, its count, and the entry bound. The
local bound `Φ` (CMP 98 Proposition 5, CMP 102b (72)) and the read patch geometry are inputs of
the consumer, not of this lemma.
-/

@[expose] public section

open scoped NNReal

namespace Matrix

variable {m β R : Type*} [Fintype m] [DecidableEq m] [NormedRing R] [CompleteSpace R]
  [IsStablyFiniteRing R] [NormOneClass R]

/-- **The inverse of a perturbed identity decays** (rs17 (8.4), counting normalisation): if the
row norm of `R` weighted by `exp (ν ρ)` is at most `q ≤ 1/2`, `ν ≥ 0`, `ρ` zero on the diagonal
with the triangle inequality, then `‖(1 + R)⁻¹ c u‖ ≤ 2 exp (-ν ρ(c, u))`. -/
theorem norm_ringInverse_one_add_apply_le {ρ : m → m → ℝ} (hρ0 : ∀ u, ρ u u = 0)
    (hρ : ∀ x y z, ρ x z ≤ ρ x y + ρ y z) {ν : ℝ} (hν : 0 ≤ ν) {Rm : Matrix m m R} {q : ℝ≥0}
    (hq : q ≤ 1 / 2) (hR : weightedRowNorm (expWeight ν ρ) Rm ≤ q) (c u : m) :
    ‖Ring.inverse (1 + Rm) c u‖ ≤ 2 * Real.exp (-(ν * ρ c u)) := by
  have hw := expWeight_le_mul hν hρ
  have hq1 : q < 1 := hq.trans_lt (by norm_num)
  have h1 : weightedRowNorm (expWeight ν ρ) (1 : Matrix m m R) ≤ 1 := by
    refine Finset.sup_le fun i _ ↦ ?_
    rw [Finset.sum_eq_single i (fun j _ hji ↦ by rw [one_apply_ne' hji, nnNorm_zero, mul_zero])
      (by simp), one_apply_eq, nnNorm_one, mul_one]
    rw [← NNReal.coe_le_coe, coe_expWeight, hρ0, mul_zero, Real.exp_zero, NNReal.coe_one]
  have hneg : weightedRowNorm (expWeight ν ρ) (-Rm) ≤ q := by
    simpa [weightedRowNorm] using hR
  have hAS : (1 + Rm) * 1 = 1 - -Rm := by rw [mul_one, sub_neg_eq_add]
  have h := (isUnit_and_weightedRowNorm_ringInverse_le (expWeight_ne_zero ν ρ) hw hAS h1 hneg
    hq1).2.2
  have he := (nnnorm_le_weightedRowNorm_div c u (expWeight_ne_zero ν ρ c u)
    (A := Ring.inverse (1 + Rm))).trans (div_le_div_of_nonneg_right h zero_le)
  have h2 : (1 : ℝ≥0) / (1 - q) ≤ 2 := by
    rw [div_le_iff₀ (tsub_pos_of_lt hq1), ← NNReal.coe_le_coe, NNReal.coe_mul,
      NNReal.coe_sub hq1.le]
    have : (q : ℝ) ≤ 1 / 2 := by exact_mod_cast hq
    push_cast
    linarith
  have he' := he.trans (div_le_div_of_nonneg_right h2 zero_le)
  rw [← NNReal.coe_le_coe, NNReal.coe_div, coe_nnNorm, coe_expWeight] at he'
  rw [Real.exp_neg, ← div_eq_mul_inv]
  simpa using he'

/-- **The composition with a local kernel** (rs17 (8.6); CMP 102b Sect. C (69)–(73)): with
`R` as in `norm_ringInverse_one_add_apply_le` and `F` supported in the read patches `S b`, within
`R₀` of `y b`, `‖F u b‖ ≤ Φ b` and `∑_{u ∈ S b} exp (-ν ρ(u, y b)) ≤ κ`,
`‖((1 + R)⁻¹ F) c b‖ ≤ 2 Φ(b) κ e^{2 ν R₀} exp (-ν ρ(c, y b))`. -/
theorem norm_ringInverse_one_add_mul_apply_le [Fintype β] {ρ : m → m → ℝ}
    (hρ0 : ∀ u, ρ u u = 0) (hρ : ∀ x y z, ρ x z ≤ ρ x y + ρ y z) {ν : ℝ} (hν : 0 ≤ ν)
    {Rm : Matrix m m R} {q : ℝ≥0} (hq : q ≤ 1 / 2) (hR : weightedRowNorm (expWeight ν ρ) Rm ≤ q)
    (F : Matrix m β R) (S : β → Finset m) (y : β → m) {R₀ κ : ℝ} {Φ : β → ℝ}
    (hΦ : ∀ b, 0 ≤ Φ b) (hF0 : ∀ b u, u ∉ S b → F u b = 0)
    (hloc : ∀ b, ∀ u ∈ S b, ρ u (y b) ≤ R₀) (hF : ∀ b, ∀ u ∈ S b, ‖F u b‖ ≤ Φ b)
    (hκ : ∀ b, ∑ u ∈ S b, Real.exp (-(ν * ρ u (y b))) ≤ κ) (c : m) (b : β) :
    ‖(Ring.inverse (1 + Rm) * F) c b‖ ≤
      2 * Φ b * κ * Real.exp (2 * (ν * R₀)) * Real.exp (-(ν * ρ c (y b))) := by
  set E := Real.exp (-(ν * ρ c (y b)))
  have hterm : ∀ u ∈ S b, ‖Ring.inverse (1 + Rm) c u * F u b‖ ≤
      2 * Φ b * (Real.exp (ν * R₀) * E) * (Real.exp (ν * R₀) * Real.exp (-(ν * ρ u (y b)))) := by
    intro u hu
    have hinv := norm_ringInverse_one_add_apply_le hρ0 hρ hν hq hR c u
    have htri : Real.exp (-(ν * ρ c u)) ≤ Real.exp (ν * R₀) * E := by
      rw [← Real.exp_add, Real.exp_le_exp]
      have := hρ c u (y b)
      have := hloc b u hu
      nlinarith
    have hone : 1 ≤ Real.exp (ν * R₀) * Real.exp (-(ν * ρ u (y b))) := by
      rw [← Real.exp_add]
      exact Real.one_le_exp (by nlinarith [hloc b u hu])
    calc ‖Ring.inverse (1 + Rm) c u * F u b‖
        ≤ ‖Ring.inverse (1 + Rm) c u‖ * ‖F u b‖ := norm_mul_le _ _
      _ ≤ (2 * (Real.exp (ν * R₀) * E)) * Φ b := by
          gcongr
          · exact hinv.trans (by gcongr)
          · exact hF b u hu
      _ = 2 * Φ b * (Real.exp (ν * R₀) * E) * 1 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hone (by have := hΦ b; positivity)
  rw [Matrix.mul_apply, ← Finset.sum_subset (Finset.subset_univ (S b)) (fun u _ hu ↦ by
    rw [hF0 b u hu, mul_zero])]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum hterm).trans ?_)
  have hΦb := hΦ b
  calc ∑ u ∈ S b, 2 * Φ b * (Real.exp (ν * R₀) * E) *
        (Real.exp (ν * R₀) * Real.exp (-(ν * ρ u (y b))))
      = 2 * Φ b * (Real.exp (ν * R₀) * E) * Real.exp (ν * R₀) *
          ∑ u ∈ S b, Real.exp (-(ν * ρ u (y b))) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun u _ ↦ by ring
    _ ≤ 2 * Φ b * (Real.exp (ν * R₀) * E) * Real.exp (ν * R₀) * κ :=
        mul_le_mul_of_nonneg_left (hκ b) (by positivity)
    _ = _ := by
        rw [show 2 * (ν * R₀) = ν * R₀ + ν * R₀ by ring, Real.exp_add]
        ring

end Matrix
