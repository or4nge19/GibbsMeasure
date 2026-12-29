/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Analysis.Complex.Basic

/-!
# Analytic families of matrices

For a family `x ↦ A x` of complex matrices on a normed space whose entries are analytic on a set
`s`, the entries of products, the determinant, and the entries of the inverse (where it exists)
are analytic on `s`: the determinant and the adjugate are polynomials in the entries
(`Matrix.det_apply`, `Matrix.adjugate_apply`), and `A⁻¹ = (det A)⁻¹ • adj A`
(`Matrix.inv_def`). These are the analytic counterparts, in several complex variables, of
`Matrix.differentiableOn_mul_apply`, `Matrix.differentiableOn_det` and
`Matrix.differentiableOn_ringInverse_apply` (`Parametrix/Holomorphic`).

Searched (pin `d13f23b7`): Mathlib has the analytic combinators (`AnalyticOnNhd.mul`,
`Finset.analyticOnNhd_sum`, `Finset.analyticOnNhd_fun_prod`, `AnalyticOnNhd.inv`) and no
statement for the determinant or the inverse of an analytic matrix family; the carrier's
`Matrix.analyticAt_det_one_add` is the case `x ↦ 1 + x` at a point.
-/

@[expose] public section

open Finset

namespace Matrix

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {s : Set E} {l m n : Type*}

/-- **Products of matrices with analytic entries have analytic entries.** -/
theorem analyticOnNhd_mul_apply [Fintype m] {A : E → Matrix l m ℂ} {B : E → Matrix m n ℂ}
    (hA : ∀ i j, AnalyticOnNhd ℂ (fun x ↦ A x i j) s)
    (hB : ∀ i j, AnalyticOnNhd ℂ (fun x ↦ B x i j) s) (i : l) (j : n) :
    AnalyticOnNhd ℂ (fun x ↦ (A x * B x) i j) s := by
  simp only [Matrix.mul_apply]
  exact Finset.analyticOnNhd_fun_sum _ fun k _ ↦ (hA i k).mul (hB k j)

/-- **The determinant of a matrix with analytic entries is analytic.** -/
theorem analyticOnNhd_det [Fintype m] [DecidableEq m] {A : E → Matrix m m ℂ}
    (hA : ∀ i j, AnalyticOnNhd ℂ (fun x ↦ A x i j) s) :
    AnalyticOnNhd ℂ (fun x ↦ (A x).det) s := by
  simp only [det_apply]
  refine Finset.analyticOnNhd_fun_sum _ fun σ _ ↦ ?_
  simp only [Units.smul_def, zsmul_eq_mul]
  exact analyticOnNhd_const.mul (Finset.analyticOnNhd_fun_prod _ fun i _ ↦ hA _ _)

/-- **The inverse of an invertible matrix with analytic entries has analytic entries**
(Cramer's rule). -/
theorem analyticOnNhd_ringInverse_apply [Fintype m] [DecidableEq m] {A : E → Matrix m m ℂ}
    (hA : ∀ i j, AnalyticOnNhd ℂ (fun x ↦ A x i j) s) (hunit : ∀ x ∈ s, IsUnit (A x))
    (i j : m) : AnalyticOnNhd ℂ (fun x ↦ Ring.inverse (A x) i j) s := by
  have hdet : AnalyticOnNhd ℂ (fun x ↦ (A x).det⁻¹) s :=
    (analyticOnNhd_det hA).inv fun x hx ↦ ((isUnit_iff_isUnit_det _).1 (hunit x hx)).ne_zero
  have hadj : AnalyticOnNhd ℂ (fun x ↦ (A x).adjugate i j) s := by
    simp only [adjugate_apply]
    refine analyticOnNhd_det fun k l ↦ ?_
    simp only [updateRow_apply]
    split_ifs
    · exact analyticOnNhd_const
    · exact hA k l
  have heq : (fun x ↦ Ring.inverse (A x) i j) = fun x ↦ (A x).det⁻¹ * (A x).adjugate i j := by
    funext x
    rw [← nonsing_inv_eq_ringInverse, inv_def, Ring.inverse_eq_inv, Matrix.smul_apply, smul_eq_mul]
  rw [heq]
  exact hdet.mul hadj

end Matrix
