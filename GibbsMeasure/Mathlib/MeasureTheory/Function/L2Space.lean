/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.PositiveDefiniteKernel
public import GibbsMeasure.Mathlib.MeasureTheory.ReflectionPositivity.Gram
public import Mathlib.MeasureTheory.Function.L2Space

/-!
# Gram kernels of square-integrable functions

A family `g : V → Ω → 𝕜` of square-integrable functions defines the kernel
`(x, y) ↦ ∫ conj (g x) * g y`, the Gram matrix of the `g x` in `L²(ρ)`; it is positive
semidefinite on any index type (`Matrix.posSemidef_integral_conj_mul`, from
`Matrix.posSemidef_gram'` and `MeasureTheory.L2.inner_def`). Real-valued families give
`(x, y) ↦ ∫ g x * g y` (`Matrix.posSemidef_integral_mul`). A kernel written as an integral of
products over an auxiliary measure space is positive semidefinite this way, without any finite
sum manipulation.

Integrating out a variable also preserves positive semidefiniteness: for a positive semidefinite
kernel `M` on `V × Y` and a finite measure `ν` on `Y`, the kernel
`(x, y) ↦ ∫∫ M (x, a) (y, b) dν(a) dν(b)` is positive semidefinite on `V`
(`Matrix.PosSemidef.integral_prod`). For each finitely supported vector on `V` the contracted
kernel on `Y` is positive semidefinite, and a positive semidefinite kernel defines a positive
integral operator (`MeasureTheory.integral_conj_mul_mul_nonneg_of_posSemidef`).
-/

@[expose] public section

open MeasureTheory
open scoped ComplexConjugate ComplexOrder

namespace Matrix

variable {𝕜 V Ω : Type*} [RCLike 𝕜] [MeasurableSpace Ω] {ρ : Measure Ω}

/-- **The `L²` Gram kernel is positive semidefinite**: for square-integrable `g x`,
`(x, y) ↦ ∫ conj (g x) * g y` is the Gram matrix of the `g x` in `L²(ρ)`. -/
theorem posSemidef_integral_conj_mul {g : V → Ω → 𝕜} (hg : ∀ x, MemLp (g x) 2 ρ) :
    (of fun x y ↦ ∫ ω, conj (g x ω) * g y ω ∂ρ).PosSemidef := by
  convert posSemidef_gram' (𝕜 := 𝕜) fun x ↦ (hg x).toLp (g x) using 1
  ext x y
  rw [of_apply, gram, of_apply, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [(hg x).coeFn_toLp, (hg y).coeFn_toLp] with ω hx hy
  rw [hx, hy, RCLike.inner_apply, mul_comm]

/-- **The real `L²` Gram kernel is positive semidefinite**: for square-integrable real `g x`,
`(x, y) ↦ ∫ g x * g y`, as a `𝕜`-valued kernel. -/
theorem posSemidef_integral_mul {g : V → Ω → ℝ} (hg : ∀ x, MemLp (g x) 2 ρ) :
    (of fun x y ↦ ((∫ ω, g x ω * g y ω ∂ρ : ℝ) : 𝕜)).PosSemidef := by
  convert posSemidef_integral_conj_mul (𝕜 := 𝕜) (g := fun x ω ↦ (g x ω : 𝕜))
    fun x ↦ (hg x).ofReal using 1
  ext x y
  rw [of_apply, of_apply, ← integral_ofReal]
  simp

/-- **Integrating out a variable preserves positive semidefiniteness**: for a positive
semidefinite kernel `M` on `V × Y`, bounded and measurable in the `Y`-variables, and a finite
measure `ν` on `Y`, `(x, y) ↦ ∫∫ M (x, a) (y, b) dν(a) dν(b)` is positive semidefinite. -/
theorem PosSemidef.integral_prod {Y : Type*} [MeasurableSpace Y] {ν : Measure Y}
    [IsFiniteMeasure ν] {M : V × Y → V × Y → 𝕜} (hM : (of M).PosSemidef)
    (hm : ∀ x y, AEStronglyMeasurable (fun p : Y × Y ↦ M (x, p.1) (y, p.2)) (ν.prod ν))
    (hmd : ∀ x y, AEStronglyMeasurable (fun a : Y ↦ M (x, a) (y, a)) ν)
    {C : ℝ} (hC : ∀ i j, ‖M i j‖ ≤ C) :
    (of fun x y ↦ ∫ p, M (x, p.1) (y, p.2) ∂ν.prod ν).PosSemidef := by
  classical
  have hint (x y : V) : Integrable (fun p : Y × Y ↦ M (x, p.1) (y, p.2)) (ν.prod ν) :=
    (integrable_const C).mono' (hm x y) (ae_of_all _ fun p ↦ hC _ _)
  have hH (i j : V × Y) : star (M i j) = M j i := by
    simpa using (hM.1.apply j i)
  rw [posSemidef_iff_forall_finset_submatrix]
  intro s
  refine PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun v ↦ ?_
  · ext x y
    simp only [conjTranspose_apply, submatrix_apply, of_apply]
    have h1 : star (∫ p, M (y, p.1) (x, p.2) ∂ν.prod ν) =
        ∫ p, M (x, p.2) (y, p.1) ∂ν.prod ν := by
      rw [RCLike.star_def, ← integral_conj]
      exact integral_congr_ae (ae_of_all _ fun p ↦ hH _ _)
    rw [h1]
    exact integral_prod_swap fun p : Y × Y ↦ M (x, p.1) (y, p.2)
  -- the kernel on `Y` contracted with `v`
  set K : Y → Y → 𝕜 := fun a b ↦ ∑ x : s, ∑ y : s, star (v x) * M (x, a) (y, b) * v y
  have hK : (of K).PosSemidef := by
    rw [posSemidef_iff_forall_finset_submatrix]
    intro t
    -- `K` on `t` is the compression of `M` on `s × t` by `B (x, a) a' = v x [a = a']`
    set B : Matrix (s × t) t 𝕜 := of fun q a ↦ if q.2 = a then v q.1 else 0
    convert (hM.submatrix fun q : s × t ↦ ((q.1 : V), (q.2 : Y))).conjTranspose_mul_mul_same B
      using 1
    ext a b
    simp only [K, B, submatrix_apply, of_apply, Matrix.mul_apply, conjTranspose_apply,
      Fintype.sum_prod_type, apply_ite star, star_zero, ite_mul, zero_mul, mul_ite, mul_zero]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_mul]
    rw [Finset.sum_comm]
  have hKt (x y : s) : Integrable (fun p : Y × Y ↦ star (v x) * M (x, p.1) (y, p.2) * v y)
      (ν.prod ν) :=
    ((hint x y).const_mul _).mul_const _
  have hsum : star v ⬝ᵥ ((of fun x y ↦ ∫ p, M (x, p.1) (y, p.2) ∂ν.prod ν).submatrix
      ((↑) : s → V) (↑) *ᵥ v) = ∫ p, K p.1 p.2 ∂ν.prod ν := by
    calc star v ⬝ᵥ ((of fun x y ↦ ∫ p, M (x, p.1) (y, p.2) ∂ν.prod ν).submatrix
          ((↑) : s → V) (↑) *ᵥ v)
        = ∑ x : s, ∑ y : s, ∫ p, star (v x) * M (x, p.1) (y, p.2) * v y ∂ν.prod ν := by
          simp only [dotProduct, mulVec, submatrix_apply, of_apply, Pi.star_apply,
            Finset.mul_sum]
          refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
          rw [integral_mul_const, integral_const_mul, mul_assoc]
      _ = ∫ p, K p.1 p.2 ∂ν.prod ν := by
          rw [integral_finsetSum _ fun x _ ↦ integrable_finsetSum _ fun y _ ↦ hKt x y]
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          rw [integral_finsetSum _ fun y _ ↦ hKt x y]
  rw [hsum]
  have h := integral_conj_mul_mul_nonneg_of_posSemidef (ν := ν) hK (f := fun _ ↦ 1)
    (by
      simp only [map_one, one_mul, of_apply]
      exact integrable_finsetSum _ fun x _ ↦ integrable_finsetSum _ fun y _ ↦ hKt x y)
    (by
      simp only [map_one, one_mul, of_apply]
      refine integrable_finsetSum _ fun x _ ↦ integrable_finsetSum _ fun y _ ↦ ?_
      exact (((integrable_const C).mono' (hmd x y) (ae_of_all _ fun a ↦ hC _ _)).const_mul
        _).mul_const _)
  simpa using h

end Matrix
