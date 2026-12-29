/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.Matrix.WeightedNorm
public import GibbsMeasure.Mathlib.LinearAlgebra.Matrix.WeightedImage
public import Mathlib.LinearAlgebra.Matrix.AbsoluteValue
public import Mathlib.Analysis.Normed.Ring.Units
public import Mathlib.Analysis.Normed.Unbundled.RingSeminorm

/-!
# Row norms of weighted images, and limits of inverses

**Images.** For a projection `π : Y → X` of index types, `A` on `Y` is the image of `B` on `X`
with weight one (`Matrix.IsWeightedImage π 1 A B`: `∑_{π t = j} A(s, t) = B(π s, j)`, i.e.
`A (v ∘ π) = (B v) ∘ π`). The rows of `B` are fibre sums of rows of `A`, so a weight that does
not grow under `π` gives `‖B‖_{w_X} ≤ ‖A‖_{w_Y}` (`Matrix.weightedRowNorm_le_of_sum_fiber_eq`,
`Matrix.IsWeightedImage.weightedRowNorm_le`); with `Matrix.IsWeightedImage.inv` this bounds the
inverse of a twisted operator on a torus by the inverse of its untwisted operator on a covering
torus (the periodic-moduli argument).

**Limits.** If a continuous family `F` of complex matrices is invertible on a dense set with
uniformly bounded inverse entries, it is invertible everywhere (`Matrix.isUnit_of_dense`: the
determinants of the inverses are bounded, `Matrix.det_le`), its inverse is continuous
(`Matrix.continuous_inv_of_forall_isUnit`), and every weighted row bound of a continuous family
holding on the dense set holds everywhere (`Matrix.weightedRowNorm_le_of_dense`).

Searched (pin `d13f23b7` and the carrier): `Matrix.IsWeightedImage` (images, `.isUnit`, `.inv`;
no norms), `continuousAt_matrix_inv`, `Matrix.det_le`.
-/

@[expose] public section

open Finset Function
open scoped NNReal

namespace Matrix

variable {X Y Q : Type*} [Fintype X] [Fintype Y]

section RowNorm

variable {R : Type*} [NormedRing R] [Fintype Q] {π : Y → X}

/-- **Row norms do not grow under fibre sums**: if `S(q, x) = ∑_{π y = x} T(q, y)` and
`w_X q (π y) ≤ w_Y q y`, then `‖S‖_{w_X} ≤ ‖T‖_{w_Y}`. -/
theorem weightedRowNorm_le_of_sum_fiber_eq {T : Matrix Q Y R} {S : Matrix Q X R}
    [DecidableEq X] (hS : ∀ q x, ∑ y with π y = x, T q y = S q x) {wX : Q → X → ℝ≥0}
    {wY : Q → Y → ℝ≥0} (hw : ∀ q y, wX q (π y) ≤ wY q y) :
    weightedRowNorm wX S ≤ weightedRowNorm wY T := by
  refine weightedRowNorm_le_iff.2 fun q ↦ ?_
  calc ∑ x, wX q x * ‖S q x‖₊
      ≤ ∑ x, ∑ y ∈ univ.filter fun y ↦ π y = x, wX q (π y) * ‖T q y‖₊ := by
        refine sum_le_sum fun x _ ↦ ?_
        rw [← hS]
        calc wX q x * ‖∑ y ∈ univ.filter fun y ↦ π y = x, T q y‖₊
            ≤ wX q x * ∑ y ∈ univ.filter fun y ↦ π y = x, ‖T q y‖₊ := by
              gcongr
              exact nnnorm_sum_le _ _
          _ = ∑ y ∈ univ.filter fun y ↦ π y = x, wX q (π y) * ‖T q y‖₊ := by
              rw [mul_sum]
              exact sum_congr rfl fun y hy ↦ by rw [(mem_filter.1 hy).2]
    _ = ∑ y, wX q (π y) * ‖T q y‖₊ := sum_fiberwise univ π _
    _ ≤ ∑ y, wY q y * ‖T q y‖₊ := sum_le_sum fun y _ ↦ by gcongr; exact hw q y
    _ ≤ weightedRowNorm wY T := sum_le_weightedRowNorm q

omit [Fintype Q] in
/-- **The image of a matrix of weight one has at most its row norm** along a surjective `π`, for
a weight that does not grow under `π`: `‖B‖_{w_X} ≤ ‖A‖_{w_Y}`. -/
theorem IsWeightedImage.weightedRowNorm_le {K : Type*} [NormedField K] [DecidableEq X]
    (hπ : Surjective π) {A : Matrix Y Y K} {B : Matrix X X K}
    (h : IsWeightedImage π 1 A B) {wX : X → X → ℝ≥0} {wY : Y → Y → ℝ≥0}
    (hw : ∀ y y', wX (π y) (π y') ≤ wY y y') :
    weightedRowNorm wX B ≤ weightedRowNorm wY A := by
  set σ := surjInv hπ
  have hσ : ∀ x, π (σ x) = x := surjInv_eq hπ
  refine (weightedRowNorm_le_of_sum_fiber_eq (T := A.submatrix σ id) (π := π)
    (wY := fun x y ↦ wY (σ x) y) (fun x j ↦ ?_) fun x y ↦ ?_).trans
    (weightedRowNorm_submatrix_le A σ injective_id)
  · have := h (σ x) j
    simp only [Pi.one_apply, mul_one, one_mul, hσ] at this
    exact this
  · simpa only [hσ] using hw (σ x) y

end RowNorm

section Limits

variable {n T : Type*} [Fintype n] [DecidableEq n] [TopologicalSpace T]

/-- **Invertibility passes to the closure**: a continuous family of complex matrices that is
invertible on a dense set, with inverse entries bounded by `b` there, is invertible everywhere
(the determinants of the inverses are at most `|n|! b^|n|`). -/
theorem isUnit_of_dense {D : Set T} (hD : Dense D) {F : T → Matrix n n ℂ} (hF : Continuous F)
    {b : ℝ} (hb : ∀ x ∈ D, IsUnit (F x) ∧ ∀ i j, ‖(F x)⁻¹ i j‖ ≤ b) (x : T) : IsUnit (F x) := by
  set c : ℝ := (Fintype.card n).factorial • b ^ Fintype.card n
  have hD' : D ⊆ {x | 1 ≤ ‖(F x).det‖ * c} := fun x hx ↦ by
    obtain ⟨hU, hle⟩ := hb x hx
    have hdet : (F x).det * (F x)⁻¹.det = 1 := by
      rw [← det_mul, mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).1 hU), det_one]
    have hc : ‖(F x)⁻¹.det‖ ≤ c :=
      det_le (abv := NormedField.toAbsoluteValue ℂ) fun i j ↦ hle i j
    calc (1 : ℝ) = ‖(F x).det‖ * ‖(F x)⁻¹.det‖ := by rw [← norm_mul, hdet, norm_one]
      _ ≤ ‖(F x).det‖ * c := mul_le_mul_of_nonneg_left hc (norm_nonneg _)
  have hcl : IsClosed {x | 1 ≤ ‖(F x).det‖ * c} :=
    isClosed_le continuous_const ((continuous_norm.comp hF.matrix_det).mul continuous_const)
  have hx : 1 ≤ ‖(F x).det‖ * c := by
    have := closure_minimal hD' hcl
    rw [hD.closure_eq] at this
    exact this (Set.mem_univ x)
  refine (isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 fun h ↦ ?_)
  rw [h, norm_zero, zero_mul] at hx
  exact absurd hx (by norm_num)

/-- **The inverse of an everywhere invertible continuous family is continuous.** -/
theorem continuous_inv_of_forall_isUnit {F : T → Matrix n n ℂ} (hF : Continuous F)
    (hU : ∀ x, IsUnit (F x)) : Continuous fun x ↦ (F x)⁻¹ := by
  refine continuous_iff_continuousAt.2 fun x ↦ ?_
  have hd := (isUnit_iff_isUnit_det _).1 (hU x)
  have h := continuousAt_matrix_inv (F x) (by
    rw [← hd.unit_spec]
    exact NormedRing.inverse_continuousAt hd.unit)
  exact h.comp hF.continuousAt

/-- **Weighted row bounds pass to the closure**: a bound `‖M x‖_w ≤ c` of a continuous family of
matrices on a dense set holds everywhere. -/
theorem weightedRowNorm_le_of_dense {m m' R : Type*} [Fintype m] [Fintype m']
    [SeminormedAddCommGroup R] {D : Set T} (hD : Dense D) {M : T → Matrix m m' R}
    (hM : Continuous M) (w : m → m' → ℝ≥0) {c : ℝ≥0} (hc : ∀ x ∈ D, weightedRowNorm w (M x) ≤ c)
    (x : T) : weightedRowNorm w (M x) ≤ c := by
  have hcl : IsClosed {x | weightedRowNorm w (M x) ≤ c} := by
    have : {x | weightedRowNorm w (M x) ≤ c} = ⋂ i, {x | ∑ j, w i j * ‖M x i j‖₊ ≤ c} := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_iInter, weightedRowNorm_le_iff]
    rw [this]
    refine isClosed_iInter fun i ↦ isClosed_le ?_ continuous_const
    refine continuous_finsetSum _ fun j _ ↦ continuous_const.mul ?_
    exact continuous_nnnorm.comp ((continuous_apply j).comp ((continuous_apply i).comp hM))
  have := closure_minimal (show D ⊆ {x | weightedRowNorm w (M x) ≤ c} from
    fun x hx ↦ hc x hx) hcl
  rw [hD.closure_eq] at this
  exact this (Set.mem_univ x)

end Limits

end Matrix
