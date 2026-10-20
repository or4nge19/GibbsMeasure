/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Combinatorics.SimpleGraph.LapMatrix
public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import GibbsMeasure.Mathlib.Analysis.Matrix.Parametrix

/-!
# Exponential decay of the massive graph Green's function

Let `G` be a finite connected graph with degrees at most `Δ`, `L = G.lapMatrix ℝ` its Laplacian
and `μ > 0` a mass. The **parametrix of unit cubes** of `L + μ` takes single sites as cubes, the
coordinate projections as the partition of unity and `1 / (deg x + μ)` as the local inverses; it
is the diagonal `S = diagonal (deg + μ)⁻¹`, and the parametrix identity reads

`(L + μ) S = 1 - Adj S` (`SimpleGraph.lapMatrix_add_smul_one_mul_diagonal`),

the defect of the site `y` being `⁅h_y, L + μ⁆ S_y h_y = Adj S_y`
(`SimpleGraph.lie_single_mul_single_mul_single`). In the column norm weighted by
`exp (α d_G(x, y))` the parametrix has norm at most `1 / μ` and the defect at most
`Δ e^α / (Δ + μ)`, since `t ↦ t / (t + μ)` is increasing. The uniform weighted-kernel inverse
then gives, for `Δ e^α < Δ + μ`,

`|(L + μ)⁻¹ x y| ≤ (Δ + μ) / (μ (Δ + μ - Δ e^α)) · exp (-α d_G(x, y))`

(`SimpleGraph.abs_inv_lapMatrix_add_smul_one_apply_le`), with constants depending on `Δ`, `μ`
and `α` only, not on the number of vertices; and `(L + μ)⁻¹` is the absolutely convergent sum
over walks of sites of `S_{ω₀} (Adj S_{ω₁}) ⋯ (Adj S_{ωₙ})`, which vanish unless consecutive
sites are adjacent: the random-walk representation of the massive Green's function
(`SimpleGraph.hasSum_walkProd_inv_lapMatrix_add_smul_one`). For the discrete torus
`(ℤ/N)ᵈ` (degree at most `2d`, `SimpleGraph.degree_addCayley_range_single_le`) this is the
exponential decay of `(-Δ + m²)⁻¹` uniformly in `N`, the simplest case of the propagator bounds
of Bałaban and Dimock.

Searched (pin `d13f23b7`): `Mathlib/Combinatorics/SimpleGraph/LapMatrix.lean` (`lapMatrix`,
positive semidefiniteness, kernel), `SimpleGraph.dist` (`Mathlib/Combinatorics/SimpleGraph/Metric`);
no inverse of `L + μ` and no decay. The lattice Laplacian `GaussianField.finiteLaplacian`
(gaussian-field) is `-(lapMatrix)` of the torus graph for `N ≥ 3`; that identification lives with
its consumer.
-/

@[expose] public section

open Matrix
open scoped NNReal

namespace SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

theorem lapMatrix_add_smul_one_eq (μ : ℝ) :
    G.lapMatrix ℝ + μ • 1 = diagonal (fun x ↦ (G.degree x : ℝ) + μ) - G.adjMatrix ℝ := by
  rw [lapMatrix, degMatrix, smul_one_eq_diagonal, sub_add_eq_add_sub, diagonal_add]

/-- **The parametrix identity of unit cubes**: `(L + μ) S = 1 - Adj S` for the diagonal
`S = diagonal (deg + μ)⁻¹`. -/
theorem lapMatrix_add_smul_one_mul_diagonal {μ : ℝ} (hμ : 0 < μ) :
    (G.lapMatrix ℝ + μ • 1) * diagonal (fun x ↦ ((G.degree x : ℝ) + μ)⁻¹) =
      1 - G.adjMatrix ℝ * diagonal (fun x ↦ ((G.degree x : ℝ) + μ)⁻¹) := by
  rw [lapMatrix_add_smul_one_eq, Matrix.sub_mul, diagonal_mul_diagonal]
  congr 1
  rw [← diagonal_one]
  exact congrArg diagonal (funext fun x ↦ mul_inv_cancel₀ (by positivity))

/-- **The defect of a unit cube** is a column of `Adj S`: with `h_y = single y y 1` and the local
inverse `S_y = single y y (deg y + μ)⁻¹`, `⁅h_y, L + μ⁆ S_y h_y = Adj S_y`. -/
theorem lie_single_mul_single_mul_single {μ : ℝ} (hμ : 0 < μ) (y : V) :
    ⁅single y y (1 : ℝ), G.lapMatrix ℝ + μ • 1⁆ * single y y ((G.degree y : ℝ) + μ)⁻¹ *
        single y y 1 = G.adjMatrix ℝ * single y y ((G.degree y : ℝ) + μ)⁻¹ := by
  have hd : ((G.degree y : ℝ) + μ) * ((G.degree y : ℝ) + μ)⁻¹ = 1 :=
    mul_inv_cancel₀ (by positivity)
  rw [Ring.lie_def, mul_assoc _ (single y y _), single_mul_single_same, mul_one, Matrix.sub_mul,
    single_mul_mul_single, mul_assoc (G.lapMatrix ℝ + μ • 1), single_mul_single_same, one_mul,
    one_mul]
  ext i j
  by_cases hj : j = y
  · subst hj
    rw [Matrix.sub_apply, mul_single_apply_same, mul_single_apply_same, lapMatrix_add_smul_one_eq]
    by_cases hi : i = j
    · subst hi
      simp [single, hd, adjMatrix_apply]
    · simp [single, hi, Ne.symm hi, adjMatrix_apply]
  · rw [Matrix.sub_apply, mul_single_apply_of_ne (hbj := hj), mul_single_apply_of_ne (hbj := hj)]
    simp [single, Ne.symm hj]

variable {G}

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
theorem expWeight_dist_le_mul (hG : G.Connected) {α : ℝ} (hα : 0 ≤ α) (x y z : V) :
    expWeight α (fun u v ↦ (G.dist u v : ℝ)) x z ≤
      expWeight α (fun u v ↦ (G.dist u v : ℝ)) x y *
        expWeight α (fun u v ↦ (G.dist u v : ℝ)) y z :=
  expWeight_le_mul hα (fun _ _ _ ↦ by exact_mod_cast hG.dist_triangle) x y z

/-- The parametrix of unit cubes has weighted column norm at most `1 / μ`. -/
theorem weightedColNorm_diagonal_le {μ : ℝ} (hμ : 0 < μ) (α : ℝ) :
    weightedColNorm (expWeight α fun u v ↦ (G.dist u v : ℝ))
      (diagonal fun x ↦ ((G.degree x : ℝ) + μ)⁻¹) ≤ μ⁻¹.toNNReal := by
  refine weightedColNorm_le_iff.2 fun j ↦ ?_
  rw [Finset.sum_eq_single j (fun i _ hij ↦ by simp [diagonal_apply_ne _ hij]) (by simp),
    Real.le_toNNReal_iff_coe_le (inv_pos.2 hμ).le]
  simp only [NNReal.coe_mul, coe_expWeight, dist_self, CharP.cast_eq_zero, mul_zero,
    Real.exp_zero, one_mul, coe_nnnorm, diagonal_apply_eq]
  rw [Real.norm_of_nonneg (by positivity)]
  exact inv_anti₀ hμ (le_add_of_nonneg_left (Nat.cast_nonneg _))

/-- The defect of the parametrix of unit cubes has weighted column norm at most
`Δ e^α / (Δ + μ)`: the column of `y` sums `e^α / (deg y + μ)` over the `deg y ≤ Δ` neighbours. -/
theorem weightedColNorm_adjMatrix_mul_diagonal_le {Δ : ℕ} (hΔ : ∀ v, G.degree v ≤ Δ) {μ : ℝ}
    (hμ : 0 < μ) (α : ℝ) :
    weightedColNorm (expWeight α fun u v ↦ (G.dist u v : ℝ))
      (G.adjMatrix ℝ * diagonal fun x ↦ ((G.degree x : ℝ) + μ)⁻¹) ≤
        (Δ * Real.exp α / (Δ + μ)).toNNReal := by
  refine weightedColNorm_le_iff.2 fun j ↦ ?_
  rw [Real.le_toNNReal_iff_coe_le (by positivity)]
  push_cast
  have hterm : ∀ i, Real.exp (α * G.dist i j) *
      ‖(G.adjMatrix ℝ * diagonal fun x ↦ ((G.degree x : ℝ) + μ)⁻¹) i j‖ =
        (if G.Adj j i then 1 else 0) * (Real.exp α * ((G.degree j : ℝ) + μ)⁻¹) := by
    intro i
    rw [mul_diagonal, adjMatrix_apply]
    by_cases h : G.Adj i j
    · simp only [h, h.symm, ↓reduceIte, dist_eq_one_iff_adj.2 h, one_mul, Nat.cast_one, mul_one]
      rw [Real.norm_of_nonneg (by positivity)]
    · have h' : ¬G.Adj j i := fun h' ↦ h h'.symm
      simp [h, h']
  simp_rw [hterm]
  rw [← Finset.sum_mul, ← G.degree_eq_sum_if_adj j]
  have hdeg : (G.degree j : ℝ) ≤ Δ := by exact_mod_cast hΔ j
  have hfrac : (G.degree j : ℝ) * ((G.degree j : ℝ) + μ)⁻¹ ≤ Δ * ((Δ : ℝ) + μ)⁻¹ := by
    rw [← div_eq_mul_inv, ← div_eq_mul_inv, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  calc (G.degree j : ℝ) * (Real.exp α * ((G.degree j : ℝ) + μ)⁻¹)
      = Real.exp α * ((G.degree j : ℝ) * ((G.degree j : ℝ) + μ)⁻¹) := by ring
    _ ≤ Real.exp α * (Δ * ((Δ : ℝ) + μ)⁻¹) := mul_le_mul_of_nonneg_left hfrac (Real.exp_pos _).le
    _ = Δ * Real.exp α / (Δ + μ) := by ring

/-- **Exponential decay of the massive Green's function of a graph, uniformly in the volume.**
For a finite connected graph with degrees at most `Δ`, a mass `μ > 0` and a rate `α ≥ 0` with
`Δ e^α < Δ + μ`,
`|(L + μ)⁻¹ x y| ≤ (Δ + μ) / (μ (Δ + μ - Δ e^α)) · exp (-α d_G(x, y))`. -/
theorem abs_inv_lapMatrix_add_smul_one_apply_le (hG : G.Connected) {Δ : ℕ}
    (hΔ : ∀ v, G.degree v ≤ Δ) {μ α : ℝ} (hμ : 0 < μ) (hα : 0 ≤ α)
    (hq : Δ * Real.exp α < Δ + μ) (x y : V) :
    |(G.lapMatrix ℝ + μ • 1)⁻¹ x y| ≤
      (Δ + μ) / (μ * (Δ + μ - Δ * Real.exp α)) * Real.exp (-(α * G.dist x y)) := by
  have hq1 : (Δ * Real.exp α / (Δ + μ)).toNNReal < 1 := by
    rw [Real.toNNReal_lt_one, div_lt_one (by positivity)]
    exact hq
  obtain ⟨-, -, hbd⟩ := isUnit_and_weightedColNorm_ringInverse_le (expWeight_ne_zero α _)
    (expWeight_dist_le_mul hG hα) (G.lapMatrix_add_smul_one_mul_diagonal hμ)
    (weightedColNorm_diagonal_le hμ α) (weightedColNorm_adjMatrix_mul_diagonal_le hΔ hμ α) hq1
  have he := (nnnorm_le_weightedColNorm_div x y (expWeight_ne_zero α _ x y)
    (A := Ring.inverse (G.lapMatrix ℝ + μ • 1))).trans (div_le_div_of_nonneg_right hbd zero_le)
  rw [← NNReal.coe_le_coe, coe_nnnorm, NNReal.coe_div, NNReal.coe_div, coe_expWeight,
    NNReal.coe_sub hq1.le, NNReal.coe_one, Real.coe_toNNReal _ (inv_pos.2 hμ).le,
    Real.coe_toNNReal _ (by positivity)] at he
  rw [nonsing_inv_eq_ringInverse, ← Real.norm_eq_abs]
  refine he.trans_eq ?_
  have h1 : (Δ : ℝ) + μ ≠ 0 := by positivity
  have h2 : (Δ : ℝ) + μ - Δ * Real.exp α ≠ 0 := by linarith
  rw [Real.exp_neg, ← div_eq_mul_inv]
  congr 1
  field_simp

variable (G) in
/-- **The random-walk representation of the massive Green's function**: on every finite graph,
`(L + μ)⁻¹` is the absolutely convergent sum over all walks `ω = (ω₀, …, ωₙ)` of sites of
`S_{ω₀} (Adj S_{ω₁}) ⋯ (Adj S_{ωₙ})`, `S_x = single x x (deg x + μ)⁻¹`; the terms vanish unless
consecutive sites are adjacent. -/
theorem hasSum_walkProd_inv_lapMatrix_add_smul_one {μ : ℝ} (hμ : 0 < μ) :
    HasSum (fun ω : (n : ℕ) × (Fin (n + 1) → V) ↦ Parametrix.walkProd
        (fun x ↦ single x x ((G.degree x : ℝ) + μ)⁻¹)
        (fun y ↦ G.adjMatrix ℝ * single y y ((G.degree y : ℝ) + μ)⁻¹) ω.2)
      (G.lapMatrix ℝ + μ • 1)⁻¹ := by
  have hw : ∀ x y z : V, expWeight 0 (fun u v ↦ (G.dist u v : ℝ)) x z ≤
      expWeight 0 (fun u v ↦ (G.dist u v : ℝ)) x y *
        expWeight 0 (fun u v ↦ (G.dist u v : ℝ)) y z := fun x y z ↦ by
    simp [← NNReal.coe_le_coe]
  have hAS : (G.lapMatrix ℝ + μ • 1) * ∑ x, single x x ((G.degree x : ℝ) + μ)⁻¹ =
      1 - ∑ y, G.adjMatrix ℝ * single y y ((G.degree y : ℝ) + μ)⁻¹ := by
    rw [sum_single_eq_diagonal, ← Finset.mul_sum, sum_single_eq_diagonal]
    exact G.lapMatrix_add_smul_one_mul_diagonal hμ
  have hq : ((Fintype.card V : ℕ) * Real.exp 0 / (Fintype.card V + μ)).toNNReal < 1 := by
    rw [Real.toNNReal_lt_one, div_lt_one (by positivity), Real.exp_zero, mul_one]
    linarith
  have hP : weightedColNorm (expWeight 0 fun u v ↦ (G.dist u v : ℝ))
      (∑ x, (single x x ((G.degree x : ℝ) + μ)⁻¹).map (‖·‖)) ≤ μ⁻¹.toNNReal := by
    rw [sum_map_norm_single_eq, weightedColNorm_map_norm]
    exact weightedColNorm_diagonal_le hμ 0
  have hT : weightedColNorm (expWeight 0 fun u v ↦ (G.dist u v : ℝ))
      (∑ y, (G.adjMatrix ℝ * single y y ((G.degree y : ℝ) + μ)⁻¹).map (‖·‖)) ≤
        ((Fintype.card V : ℕ) * Real.exp 0 / (Fintype.card V + μ)).toNNReal := by
    rw [sum_map_norm_mul_single_eq, weightedColNorm_map_norm]
    exact weightedColNorm_adjMatrix_mul_diagonal_le (fun v ↦ (G.degree_lt_card_verts v).le) hμ 0
  obtain ⟨-, h, -⟩ :=
    isUnit_and_hasSum_walkProd_of_weightedColNorm (expWeight_ne_zero 0 _) hw hAS hP hT hq
  rwa [nonsing_inv_eq_ringInverse]

end SimpleGraph
