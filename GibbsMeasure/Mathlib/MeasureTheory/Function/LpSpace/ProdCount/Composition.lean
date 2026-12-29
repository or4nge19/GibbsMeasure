/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.MeasureTheory.Function.LpSpace.ProdCount

/-!
# Composition of matrix fields on finite fibres

Essentially bounded rectangular matrix fields act multiplicatively on the existing
product L² spaces. Their adjoints are the pointwise conjugate transposes.
-/

@[expose] public section

noncomputable section

open Matrix
open scoped ENNReal InnerProductSpace

namespace MeasureTheory.Lp

variable {α I J K 𝕜 : Type*} [MeasurableSpace α] {μ : Measure α} [SFinite μ]
  [MeasurableSpace I] [MeasurableSingletonClass I] [Fintype I]
  [MeasurableSpace J] [MeasurableSingletonClass J] [Fintype J]
  [MeasurableSpace K] [MeasurableSingletonClass K] [Fintype K] [RCLike 𝕜]

omit [SFinite μ] [MeasurableSpace I] [MeasurableSingletonClass I] [Fintype I]
  [MeasurableSpace J] [MeasurableSingletonClass J] [MeasurableSpace K]
  [MeasurableSingletonClass K] [Fintype K] in
/-- Products of essentially bounded rectangular matrix fields remain essentially bounded
entry by entry. -/
theorem memLp_matrix_mul (m : α → Matrix I J 𝕜) (n : α → Matrix J K 𝕜)
    (hm : ∀ i j, MemLp (fun x ↦ m x i j) ∞ μ)
    (hn : ∀ j k, MemLp (fun x ↦ n x j k) ∞ μ) (i : I) (k : K) :
    MemLp (fun x ↦ (m x * n x) i k) ∞ μ := by
  exact memLp_finsetSum _ fun j _ ↦ (hm i j).mul (hn j k)

/-- Multiplication of matrix fields is composition of their fibre operators. -/
theorem fibreMatrixMul_mul (m : α → Matrix I J 𝕜) (n : α → Matrix J K 𝕜)
    (hm : ∀ i j, MemLp (fun x ↦ m x i j) ∞ μ)
    (hn : ∀ j k, MemLp (fun x ↦ n x j k) ∞ μ) :
    fibreMatrixMul μ (fun x ↦ m x * n x) (memLp_matrix_mul m n hm hn) =
      fibreMatrixMul μ m hm ∘L fibreMatrixMul μ n hn := by
  ext1 f
  refine Lp.ext (ae_prod_count_iff.2 fun i ↦ ?_)
  have hmid : ∀ᵐ x ∂μ, ∀ j, fibreMatrixMul μ n hn f (x, j) =
      ∑ k, n x j k * f (x, k) :=
    ae_all_iff.2 fun j ↦ ae_prod_count_iff.1 (coeFn_fibreMatrixMul n hn f) j
  filter_upwards [ae_prod_count_iff.1 (coeFn_fibreMatrixMul
      (fun x ↦ m x * n x) (memLp_matrix_mul m n hm hn) f) i,
    ae_prod_count_iff.1 (coeFn_fibreMatrixMul m hm (fibreMatrixMul μ n hn f)) i,
    hmid] with x h1 h2 h3
  simp only [ContinuousLinearMap.comp_apply, h1, h2, h3, Matrix.mul_apply,
    Finset.sum_mul, Finset.mul_sum, mul_assoc]
  exact Finset.sum_comm

/-- The adjoint of an essentially bounded rectangular matrix field is its pointwise
conjugate transpose. -/
theorem adjoint_fibreMatrixMul (m : α → Matrix I J 𝕜)
    (hm : ∀ i j, MemLp (fun x ↦ m x i j) ∞ μ) :
    ContinuousLinearMap.adjoint (fibreMatrixMul μ m hm) =
      fibreMatrixMul μ (fun x ↦ (m x)ᴴ) (fun j i ↦ (hm i j).star) := by
  refine ((ContinuousLinearMap.eq_adjoint_iff _ _).2 fun f g ↦ ?_).symm
  rw [L2.inner_def, L2.inner_def, integral_prod_count (L2.integrable_inner _ _),
    integral_prod_count (L2.integrable_inner _ _)]
  have hleft := ae_prod_count_iff.1 (coeFn_fibreMatrixMul
    (fun x ↦ (m x)ᴴ) (fun j i ↦ (hm i j).star) f)
  have hright := ae_prod_count_iff.1 (coeFn_fibreMatrixMul m hm g)
  have ht (i : I) (j : J) : Integrable
      (fun x ↦ star (f (x, i)) * m x i j * g (x, j)) μ := by
    have hi := ((Lp.memLp f).fibre i).star.integrable_mul
      ((hm i j).mul ((Lp.memLp g).fibre j) : MemLp _ 2 μ)
    exact hi.congr (ae_of_all _ fun x ↦ mul_assoc _ _ _ |>.symm)
  calc
    _ = ∑ j, ∑ i, ∫ x, star (f (x, i)) * m x i j * g (x, j) ∂μ := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      refine Eq.trans (integral_congr_ae ?_) (integral_finsetSum _ fun i _ ↦ ht i j)
      filter_upwards [hleft j] with x hx
      simp only [hx, Matrix.conjTranspose_apply, RCLike.inner_apply, starRingEnd_apply,
        map_sum, map_mul,
        star_star, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    _ = ∑ i, ∑ j, ∫ x, star (f (x, i)) * m x i j * g (x, j) ∂μ :=
      Finset.sum_comm
    _ = _ := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      refine (integral_finsetSum _ fun j _ ↦ ht i j).symm.trans (integral_congr_ae ?_)
      filter_upwards [hright i] with x hx
      simp only [hx, RCLike.inner_apply, starRingEnd_apply, Finset.sum_mul]
      exact Finset.sum_congr rfl fun j _ ↦ by ring

/-- Almost everywhere equal matrix fields define the same fibre operator. -/
theorem fibreMatrixMul_congr (m n : α → Matrix I J 𝕜)
    (hm : ∀ i j, MemLp (fun x ↦ m x i j) ∞ μ)
    (hn : ∀ i j, MemLp (fun x ↦ n x i j) ∞ μ)
    (h : ∀ i j, ∀ᵐ x ∂μ, m x i j = n x i j) :
    fibreMatrixMul μ m hm = fibreMatrixMul μ n hn := by
  ext1 f
  refine Lp.ext (ae_prod_count_iff.2 fun i ↦ ?_)
  filter_upwards [ae_prod_count_iff.1 (coeFn_fibreMatrixMul m hm f) i,
    ae_prod_count_iff.1 (coeFn_fibreMatrixMul n hn f) i, ae_all_iff.2 (h i)] with x h1 h2 h3
  rw [h1, h2]
  exact Finset.sum_congr rfl fun j _ ↦ congrArg (fun z ↦ z * f (x, j)) (h3 j)

/-- A unitary finite matrix acts unitarily on every scalar L² product space. -/
theorem fibreMatrix_mem_unitary [DecidableEq I] (M : Matrix I I 𝕜)
    (hM : M ∈ unitary (Matrix I I 𝕜)) :
    fibreMatrix (E := 𝕜) (μ := μ) M ∈ unitary _ := by
  classical
  have hstar : star (fibreMatrix (E := 𝕜) (μ := μ) M) = fibreMatrix Mᴴ :=
    adjoint_fibreMatrix M
  constructor
  · rw [hstar, ContinuousLinearMap.mul_def, ← fibreMatrix_mul]
    exact (congrArg (fibreMatrix (E := 𝕜) (μ := μ)) hM.1).trans fibreMatrix_one
  · rw [hstar, ContinuousLinearMap.mul_def, ← fibreMatrix_mul]
    exact (congrArg (fibreMatrix (E := 𝕜) (μ := μ)) hM.2).trans fibreMatrix_one

end MeasureTheory.Lp

namespace MeasureTheory.Lp


variable {α β I J 𝕜 : Type*} [MeasurableSpace α] [MeasurableSpace β]
  {μ : Measure α} {ν : Measure β} [SFinite μ] [SFinite ν]
  [MeasurableSpace I] [MeasurableSingletonClass I] [Fintype I]
  [MeasurableSpace J] [MeasurableSingletonClass J] [Fintype J] [RCLike 𝕜]

/-- Pulling back a matrix field along a measure-preserving map intertwines its rectangular
fibre multiplier with the corresponding L² pullbacks. -/
theorem fibreMatrixMul_compMeasurePreserving {φ : α → β} (hφ : MeasurePreserving φ μ ν)
    (m : β → Matrix I J 𝕜) (hm : ∀ i j, MemLp (fun x ↦ m x i j) ∞ ν) :
    (compMeasurePreservingₗᵢ 𝕜 (fun p : α × I ↦ (φ p.1, p.2))
      (hφ.prod (MeasurePreserving.id Measure.count))).toContinuousLinearMap ∘L
        fibreMatrixMul ν m hm =
      fibreMatrixMul μ (fun x ↦ m (φ x))
        (fun i j ↦ (hm i j).comp_measurePreserving hφ) ∘L
        (compMeasurePreservingₗᵢ 𝕜 (fun p : α × J ↦ (φ p.1, p.2))
          (hφ.prod (MeasurePreserving.id Measure.count))).toContinuousLinearMap := by
  ext1 f
  change compMeasurePreserving _ _ (fibreMatrixMul ν m hm f) =
    fibreMatrixMul μ (fun x ↦ m (φ x))
      (fun i j ↦ (hm i j).comp_measurePreserving hφ) (compMeasurePreserving _ _ f)
  refine Lp.ext (ae_prod_count_iff.2 fun i ↦ ?_)
  have hleft := (hφ.prod (MeasurePreserving.id (Measure.count : Measure I)))
    |>.quasiMeasurePreserving.ae_eq_comp (coeFn_fibreMatrixMul m hm f)
  have hright : ∀ᵐ x ∂μ, ∀ j,
      compMeasurePreserving (fun p : α × J ↦ (φ p.1, p.2))
        (hφ.prod (MeasurePreserving.id Measure.count)) f (x, j) = f (φ x, j) :=
    ae_all_iff.2 (ae_prod_count_iff.1 (coeFn_compMeasurePreserving f
      (hφ.prod (MeasurePreserving.id Measure.count))))
  filter_upwards [ae_prod_count_iff.1 (coeFn_compMeasurePreserving
      (fibreMatrixMul ν m hm f) (hφ.prod (MeasurePreserving.id Measure.count))) i,
    ae_prod_count_iff.1 hleft i,
    ae_prod_count_iff.1 (coeFn_fibreMatrixMul (fun x ↦ m (φ x))
      (fun i j ↦ (hm i j).comp_measurePreserving hφ)
      (compMeasurePreserving _ (hφ.prod (MeasurePreserving.id Measure.count)) f)) i,
    hright] with x h1 h2 h3 h4
  exact h1.trans (h2.trans ((Finset.sum_congr rfl fun j _ ↦
    congrArg (fun z : 𝕜 ↦ m (φ x) i j * z) (h4 j).symm).trans h3.symm))

end MeasureTheory.Lp
