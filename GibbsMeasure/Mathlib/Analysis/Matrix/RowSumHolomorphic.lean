/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.Matrix.HolderQuotient
public import Mathlib.Analysis.Complex.Schwarz
public import Mathlib.Analysis.Normed.Lp.PiLp

/-!
# Row sums of holomorphic families and of Hölder quotients

The row norm `|O|_{1,∞} = sup_a ∑_b |O(a, b)|` is the `ℓ¹` norm of a row. This file proves three
row estimates.

* `Complex.sum_norm_sub_le_div_mul_of_differentiableOn` (the Cauchy step in the row norm): a
  holomorphic family of rows `t ↦ g t` on the disc `|t - c| < R` whose `ℓ¹` norms are at most `S`
  satisfies `∑_j |g z j - g c j| ≤ 2 S |z - c| / R`. This is the Schwarz lemma
  (`Complex.dist_le_div_mul_dist_of_mapsTo_ball`) in `PiLp 1`.
  `Matrix.sum_norm_sub_apply_le_div_mul_of_differentiableOn` is its form for matrix families.
* `Matrix.sum_norm_holderQuotient_mul_apply_le_div`: the row of a Hölder quotient
  `(U A(snd q) - A(fst q)) / D q` is at most `(|U q| |A(snd q)|₁ + |A(fst q)|₁) / D q`; for long
  pairs, `D q ≥ 1` and `|U q| ≤ u`, this is at most `(u + 1)` times the row bound of `A`
  (`Matrix.sum_norm_holderQuotient_mul_apply_le_of_one_le`).
* `Matrix.sum_norm_apply_le_of_norm_le_mul_exp`: a kernel bounded by `C e^{-γ d(a, b)}` has row
  sums at most `C c_γ`, `c_γ` a bound of `∑_b e^{-γ d(a, b)}` (kernel summation).
-/

@[expose] public section

open Finset Metric Set

namespace Complex

/-- **The Cauchy step in the row norm**: a holomorphic family of rows on the disc `|t - c| < R`
with `ℓ¹` norms at most `S` changes by at most `2 S |z - c| / R` in `ℓ¹` norm. -/
theorem sum_norm_sub_le_div_mul_of_differentiableOn {ι : Type*} [Fintype ι] {g : ℂ → ι → ℂ}
    {c z : ℂ} {R S : ℝ} (hd : ∀ j, DifferentiableOn ℂ (fun t ↦ g t j) (ball c R))
    (hS : ∀ t ∈ ball c R, ∑ j, ‖g t j‖ ≤ S) (hz : z ∈ ball c R) :
    ∑ j, ‖g z j - g c j‖ ≤ 2 * S / R * ‖z - c‖ := by
  have hR : 0 < R := nonempty_ball.mp ⟨z, hz⟩
  have hc : c ∈ ball c R := mem_ball_self hR
  let e := (PiLp.continuousLinearEquiv 1 ℂ (fun _ : ι ↦ ℂ)).symm
  have hnorm : ∀ t, ‖e (g t) - e (g c)‖ = ∑ j, ‖g t j - g c j‖ := fun t ↦ by
    rw [← map_sub, PiLp.norm_eq_of_L1]
    rfl
  have hdf : DifferentiableOn ℂ (fun t ↦ e (g t)) (ball c R) :=
    e.differentiable.comp_differentiableOn (differentiableOn_pi.2 hd)
  have hmaps : MapsTo (fun t ↦ e (g t)) (ball c R) (closedBall (e (g c)) (2 * S)) := by
    intro t ht
    rw [mem_closedBall, dist_eq_norm, hnorm]
    calc ∑ j, ‖g t j - g c j‖ ≤ ∑ j, (‖g t j‖ + ‖g c j‖) :=
          sum_le_sum fun j _ ↦ norm_sub_le _ _
      _ = ∑ j, ‖g t j‖ + ∑ j, ‖g c j‖ := sum_add_distrib
      _ ≤ S + S := add_le_add (hS t ht) (hS c hc)
      _ = 2 * S := by ring
  have h := dist_le_div_mul_dist_of_mapsTo_ball hdf hmaps hz
  rwa [dist_eq_norm, hnorm, dist_eq_norm] at h

end Complex

namespace Matrix

/-- **The Cauchy step for the rows of a matrix family**: if every entry of `t ↦ A t` is
holomorphic on the disc `|t - c| < R` and every row of `A t` has sum at most `S` there, then every
row of `A z - A c` has sum at most `2 S |z - c| / R`. -/
theorem sum_norm_sub_apply_le_div_mul_of_differentiableOn {m n : Type*} [Fintype n]
    {A : ℂ → Matrix m n ℂ} {c z : ℂ} {R S : ℝ}
    (hd : ∀ i j, DifferentiableOn ℂ (fun t ↦ A t i j) (ball c R))
    (hS : ∀ t ∈ ball c R, ∀ i, ∑ j, ‖A t i j‖ ≤ S) (hz : z ∈ ball c R) (i : m) :
    ∑ j, ‖(A z - A c) i j‖ ≤ 2 * S / R * ‖z - c‖ :=
  Complex.sum_norm_sub_le_div_mul_of_differentiableOn (g := fun t ↦ A t i) (hd i)
    (fun t ht ↦ hS t ht i) hz

variable {Q V s n 𝕜 : Type*} [DecidableEq V] [DecidableEq s] [RCLike 𝕜] [Fintype V] [Fintype s]
  [Fintype n]

/-- **The row of a Hölder quotient**: `∑_b |(δ_U A)(q, σ) b| ≤
(|U q| ∑_b |A(snd q, σ) b| + ∑_b |A(fst q, σ) b|) / D q`. -/
theorem sum_norm_holderQuotient_mul_apply_le_div (fst snd : Q → V) (D : Q → ℝ) (U : Q → 𝕜)
    (A : Matrix (V × s) n 𝕜) (q : Q × s) (hD : 0 < D q.1) :
    ∑ b, ‖(holderQuotient (s := s) fst snd D U * A) q b‖ ≤
      (‖U q.1‖ * ∑ b, ‖A (snd q.1, q.2) b‖ + ∑ b, ‖A (fst q.1, q.2) b‖) / D q.1 := by
  simp only [holderQuotient_mul_apply, norm_div, RCLike.norm_ofReal, abs_of_pos hD]
  rw [← sum_div, mul_sum, ← sum_add_distrib]
  gcongr with b
  exact (norm_sub_le _ _).trans (by rw [norm_mul])

/-- **The row of a Hölder quotient on a long pair**: if `1 ≤ D q`, `|U q| ≤ u` and every row of
`A` has sum at most `C`, the row of `δ_U A` at `q` has sum at most `(u + 1) C`. -/
theorem sum_norm_holderQuotient_mul_apply_le_of_one_le (fst snd : Q → V) (D : Q → ℝ)
    (U : Q → 𝕜) (A : Matrix (V × s) n 𝕜) (q : Q × s) (hD : 1 ≤ D q.1) {u C : ℝ}
    (hU : ‖U q.1‖ ≤ u) (hA : ∀ a, ∑ b, ‖A a b‖ ≤ C) :
    ∑ b, ‖(holderQuotient (s := s) fst snd D U * A) q b‖ ≤ (u + 1) * C := by
  have hC : 0 ≤ C := (sum_nonneg fun b _ ↦ norm_nonneg _).trans (hA (fst q.1, q.2))
  refine (sum_norm_holderQuotient_mul_apply_le_div fst snd D U A q
    (zero_lt_one.trans_le hD)).trans ?_
  rw [div_le_iff₀ (zero_lt_one.trans_le hD)]
  calc ‖U q.1‖ * ∑ b, ‖A (snd q.1, q.2) b‖ + ∑ b, ‖A (fst q.1, q.2) b‖
      ≤ u * C + C := add_le_add (mul_le_mul hU (hA _) (sum_nonneg fun b _ ↦ norm_nonneg _)
        ((norm_nonneg _).trans hU)) (hA _)
    _ = (u + 1) * C * 1 := by ring
    _ ≤ (u + 1) * C * D q.1 :=
        mul_le_mul_of_nonneg_left hD (mul_nonneg ((norm_nonneg _).trans hU |>.trans
          (le_add_of_nonneg_right zero_le_one)) hC)

/-- **Kernel summation**: if `|O(a, b)| ≤ C e^{-γ d(a, b)}` and `∑_b e^{-γ d(a, b)} ≤ c_γ` for
every row `a`, the rows of `O` have sums at most `C c_γ`. -/
theorem sum_norm_apply_le_of_norm_le_mul_exp {m : Type*} (O : Matrix m n 𝕜) (d : m → n → ℝ)
    {C γ cγ : ℝ} (hC : 0 ≤ C) (hO : ∀ a b, ‖O a b‖ ≤ C * Real.exp (-(γ * d a b)))
    (hsum : ∀ a, ∑ b, Real.exp (-(γ * d a b)) ≤ cγ) (a : m) :
    ∑ b, ‖O a b‖ ≤ C * cγ :=
  calc ∑ b, ‖O a b‖ ≤ ∑ b, C * Real.exp (-(γ * d a b)) := sum_le_sum fun b _ ↦ hO a b
    _ = C * ∑ b, Real.exp (-(γ * d a b)) := (mul_sum _ _ _).symm
    _ ≤ C * cγ := mul_le_mul_of_nonneg_left (hsum a) hC

end Matrix
