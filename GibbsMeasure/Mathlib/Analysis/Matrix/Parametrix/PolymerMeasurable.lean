/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.Matrix.Parametrix.Polymer
public import GibbsMeasure.Mathlib.Analysis.Matrix.MeasurableMul

/-!
# Polymer kernels depending measurably on a parameter, and their entry sums

The polymer kernels `S(Z) = ∑_{supp ω = Z} D G_ω` of `Matrix.polymerKernel` are series of walk
products. When the local factors depend measurably on a parameter (the resolvent parameter `y` of
FBM1 §6) and the series converges at every parameter, the kernels are measurable in it:

* `Measurable.matrix_list_prod_ofFn`, `Parametrix.measurable_walkProd`: finite products;
* `Matrix.measurable_polymerKernel`: the series (`Measurable.matrix_tsum`);
* `Measurable.matrix_ringInverse`: the inverse of a measurable complex matrix
  (`Matrix.inv_def`), which is how local inverses enter.

For the trace bounds of FBM1 (polymer-determinant-trace-bound),
`Matrix.sum_sum_norm_le_card_mul_weightedRowNorm` bounds the total entry sum of a matrix whose
nonzero rows lie in a finite set `R` by `#R` times a weighted row norm with weights `≥ 1`.

Searched (pin `d13f23b7`): no measurability of matrix products, inverses or series in Mathlib
(see `GibbsMeasure/Mathlib/Analysis/Matrix/MeasurableMul.lean`); `Matrix.inv_def`,
`Matrix.nonsing_inv_eq_ringInverse`, `Continuous.matrix_det`, `Continuous.matrix_adjugate` are
consumed.
-/

@[expose] public section

open Finset Parametrix
open scoped NNReal

variable {α : Type*} [MeasurableSpace α]

/-- **A finite ordered product of measurable square-matrix-valued functions is measurable.** -/
theorem Measurable.matrix_list_prod_ofFn {X R : Type*} [Fintype X] [DecidableEq X] [Semiring R]
    [MeasurableSpace R] [MeasurableMul₂ R] [MeasurableAdd₂ R] {m : ℕ}
    {A : Fin m → α → Matrix X X R} (hA : ∀ k, Measurable (A k)) :
    Measurable fun a ↦ (List.ofFn fun k ↦ A k a).prod := by
  induction m with
  | zero => simp
  | succ m ih =>
    simp only [List.ofFn_succ, List.prod_cons]
    exact (hA 0).matrix_mul (ih fun k ↦ hA k.succ)

/-- **A walk product of measurable local factors is measurable.** -/
theorem Parametrix.measurable_walkProd {ι X R : Type*} [Fintype X] [DecidableEq X] [Semiring R]
    [MeasurableSpace R] [MeasurableMul₂ R] [MeasurableAdd₂ R] {P T : α → ι → Matrix X X R}
    (hP : ∀ i, Measurable fun a ↦ P a i) (hT : ∀ i, Measurable fun a ↦ T a i) {m : ℕ}
    (ω : Fin (m + 1) → ι) : Measurable fun a ↦ walkProd (P a) (T a) ω :=
  (hP (ω 0)).matrix_mul (Measurable.matrix_list_prod_ofFn fun k ↦ hT (ω k.succ))

/-- **The inverse of a measurable complex matrix is measurable.** -/
theorem Measurable.matrix_ringInverse {n : Type*} [Fintype n] [DecidableEq n]
    {M : α → Matrix n n ℂ} (hM : Measurable M) : Measurable fun a ↦ Ring.inverse (M a) := by
  have h : (fun a ↦ Ring.inverse (M a)) = fun a ↦ (M a).det⁻¹ • (M a).adjugate := by
    funext a
    rw [← Matrix.nonsing_inv_eq_ringInverse, Matrix.inv_def, Ring.inverse_eq_inv']
  rw [h]
  exact ((continuous_id.matrix_det.measurable.comp hM).inv).matrix_smul
    (continuous_id.matrix_adjugate.measurable.comp hM)

namespace Matrix

/-- **Polymer kernels of measurable local factors are measurable**, when the walk series
converges at every parameter. -/
theorem measurable_polymerKernel {ι κ X Y : Type*} [Finite ι] [Fintype X] [DecidableEq X]
    [DecidableEq κ] (supp : (k : ℕ) × (Fin (k + 1) → ι) → Finset κ)
    (D : Matrix Y X ℂ) {P T : α → ι → Matrix X X ℂ} (hP : ∀ i, Measurable fun a ↦ P a i)
    (hT : ∀ i, Measurable fun a ↦ T a i) (Z : Finset κ)
    (hs : ∀ a, Summable fun ω : (k : ℕ) × (Fin (k + 1) → ι) ↦
      if supp ω = Z then D * walkProd (P a) (T a) ω.2 else 0) :
    Measurable fun a ↦ polymerKernel supp D (P a) (T a) Z := by
  refine Measurable.matrix_tsum (fun ω ↦ ?_) hs
  split_ifs
  · exact measurable_const.matrix_mul (measurable_walkProd hP hT ω.2)
  · exact measurable_const

/-- **The entry sum of a matrix with rows in `R`**: if the nonzero entries of `A` lie in the rows
of a finite set `R` and the weights are at least `1`, `∑ᵢⱼ ‖Aᵢⱼ‖ ≤ #R · ‖A‖_w`. -/
theorem sum_sum_norm_le_card_mul_weightedRowNorm {m n E : Type*} [Fintype m] [Fintype n]
    [SeminormedAddCommGroup E] {w : m → n → ℝ≥0} (hw : ∀ i j, 1 ≤ w i j) {A : Matrix m n E}
    (R : Finset m) (hA : ∀ i j, A i j ≠ 0 → i ∈ R) :
    ∑ i, ∑ j, ‖A i j‖ ≤ #R * (weightedRowNorm w A : ℝ) := by
  have hrow : ∀ i, i ∉ R → ∑ j, ‖A i j‖ = 0 := fun i hi ↦
    Finset.sum_eq_zero fun j _ ↦ by
      by_contra h
      exact hi (hA i j fun h0 ↦ h (by rw [h0, norm_zero]))
  rw [← Finset.sum_subset (Finset.subset_univ R) fun i _ hi ↦ hrow i hi, ← nsmul_eq_mul,
    ← Finset.sum_const]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  calc ∑ j, ‖A i j‖ ≤ ∑ j, ((w i j * ‖A i j‖₊ : ℝ≥0) : ℝ) := by
        refine Finset.sum_le_sum fun j _ ↦ ?_
        rw [NNReal.coe_mul, coe_nnnorm]
        exact le_mul_of_one_le_left (norm_nonneg _) (by exact_mod_cast hw i j)
    _ ≤ weightedRowNorm w A := by
        rw [← NNReal.coe_sum]
        exact NNReal.coe_le_coe.2 (sum_le_weightedRowNorm (w := w) (A := A) i)

end Matrix
