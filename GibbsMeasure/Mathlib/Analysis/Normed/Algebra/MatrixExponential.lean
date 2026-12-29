/-
Copyright (c) 2025 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import GibbsMeasure.Mathlib.LinearAlgebra.Matrix.Block
public import GibbsMeasure.Mathlib.LinearAlgebra.Matrix.SchurTriangulation
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Topology.UniformSpace.Matrix

/-!
# Lie's trace formula `det (exp A) = exp (trace A)`

This file proves `Matrix.det_exp`: for a square matrix `A` over `𝕂` with `RCLike 𝕂`,
`(exp A).det = exp A.trace`. This is the TODO of
`Mathlib/Analysis/Normed/Algebra/MatrixExponential.lean`.

The proof is by Schur triangulation. For an upper-triangular `A`, `exp A` is upper triangular
(`Matrix.BlockTriangular.exp`) with diagonal `exp A.diag`, so its determinant is
`∏ i, exp (A i i) = exp (trace A)`. Over `ℂ` every `A` is `U * T * star U` with `U` unitary and `T`
upper triangular (`Matrix.exists_unitaryGroup_blockTriangular`), and `det`, `trace` and `exp` all
commute with conjugation by a unit. A general `RCLike` field embeds into `ℂ` by the continuous
injective ring homomorphism `x ↦ re x + im x * I`, along which the matrix exponential commutes
(`Matrix.exp_map`).

## Main results

* `Matrix.exp_series_hasSum_exp'`: the exponential series of a matrix sums to its exponential.
* `Matrix.exp_map`: a continuous ring homomorphism commutes with the matrix exponential.
* `Matrix.diag_exp_of_isUpperTriangular`: `(exp A).diag = exp A.diag` for upper-triangular `A`.
* `Matrix.det_exp_of_isUpperTriangular`: Lie's trace formula for upper-triangular `A`.
* `Matrix.det_exp_of_isAlgClosed`: Lie's trace formula over an algebraically closed `RCLike`
  field and a linearly ordered index type, by Schur triangulation.
* `Matrix.det_exp`: **Lie's trace formula**, `(exp A).det = exp A.trace`.

## Provenance

Ported from physlib `Physlib/Mathematics/DataStructures/Matrix/LieTrace.lean`, rebased from
physlib's `Physlib.Mathematics.SchurTriangulation` onto `Matrix.exists_unitaryGroup_blockTriangular`
(Mathlib PR #39837, staged as `GibbsMeasure.Mathlib.LinearAlgebra.Matrix.SchurTriangulation`).
physlib's `Matrix.det_exp` assumes `[IsAlgClosed 𝕂]` and a `LinearOrder` on the index type; here
it holds for every `RCLike 𝕂` and every finite index type, which also covers physlib's
`Matrix.det_exp_real` (`𝕂 = ℝ`, with `Real.exp_eq_exp_ℝ`). Names:

* `Matrix.det_exp` (`[IsAlgClosed 𝕂] [LinearOrder m]`) ↦ `Matrix.det_exp_of_isAlgClosed`, same
  statement;
* `diag_exp_of_blockTriangular_id` ↦ `Matrix.diag_exp_of_isUpperTriangular`, stated as
  `(exp A).diag = exp A.diag`;
* `det_exp_of_blockTriangular_id` ↦ `Matrix.det_exp_of_isUpperTriangular`;
* `NormedSpace.exp_map_algebraMap` (`ℝ → ℂ` only) ↦ `Matrix.exp_map` (any continuous ring hom);
* `blockTriangular_exp_of_blockTriangular_id` ↦ the pin's `Matrix.BlockTriangular.exp`;
* `trace_unitary_conj`, `det_unitary_conj`, `exp_unitary_conj`, `det_exp_unitary_conj` ↦ the pin's
  `Matrix.trace_units_conj`, `Matrix.det_units_conj`, `Matrix.exp_units_conj` at
  `Unitary.toUnits U`;
* the `UniformSpace (Matrix m n 𝕂)` instance, `Matrix.tsum_eq_zero`, `Matrix.matrix_tsum_apply`,
  `Matrix.map_tsum`, `exp_series_diag_term_eq`, `matrix_exp_series_diag_eq_scalar_series`,
  `diag_pow_entry_eq_pow_diag_entry` ↦ the pin's `Matrix.instUniformSpace`, `tsum_zero`,
  `Pi.tsum_apply`, `HasSum.map`, `HasSum.matrix_diag`, `Matrix.diag_smul`, and
  `Matrix.diag_pow_of_isUpperTriangular` (staged in
  `GibbsMeasure.Mathlib.LinearAlgebra.Matrix.Block`).

Mathlib PR #43159 (closed, unmerged) put `Matrix.det_exp` with the same statement in
`Mathlib/Analysis/Normed/Algebra/MatrixExponential.lean`, proved through the derivative of `det` at
`1` and #43163 (`MonoidHom.map_exp_of_hasFDerivAt_one`, closed); neither is used here.
-/

public section

open NormedSpace
open scoped Nat

namespace Matrix

variable {m 𝔸 𝔹 : Type*} [Fintype m] [DecidableEq m]

section Normed

variable [NormedRing 𝔸] [NormedAlgebra ℚ 𝔸] [CompleteSpace 𝔸]

/-- The exponential series of a matrix sums to its exponential. A version of
`NormedSpace.exp_series_hasSum_exp'` that hides the choice of a matrix norm. -/
theorem exp_series_hasSum_exp' (A : Matrix m m 𝔸) :
    HasSum (fun n => (n !⁻¹ : ℚ) • A ^ n) (exp A) := by
  -- Under `Norms.Operator` only `CompleteSpace` fails to match the `Pi` uniformity at instance
  -- transparency (the pin's `Matrix.exp_*` switch off `backward.isDefEq.respectTransparency`).
  open scoped Norms.Operator in
  have : @CompleteSpace (Matrix m m 𝔸) PseudoMetricSpace.toUniformSpace := by
    with_unfolding_all exact (inferInstance : CompleteSpace (Matrix m m 𝔸))
  exact NormedSpace.exp_series_hasSum_exp' A

/-- A continuous ring homomorphism commutes with the matrix exponential. -/
theorem exp_map [Ring 𝔹] [TopologicalSpace 𝔹] [IsTopologicalRing 𝔹] [T2Space 𝔹] [Algebra ℚ 𝔹]
    {F : Type*} [FunLike F 𝔸 𝔹] [RingHomClass F 𝔸 𝔹] (f : F) (hf : Continuous f)
    (A : Matrix m m 𝔸) : exp (A.map f) = (exp A).map f := by
  have hs := (exp_series_hasSum_exp' A).map ((f : 𝔸 →+* 𝔹).mapMatrix : Matrix m m 𝔸 →+* _)
    (continuous_id.matrix_map hf)
  rw [RingHom.mapMatrix_apply, RingHom.coe_coe] at hs
  rw [← hs.tsum_eq, exp_eq_tsum_rat]
  refine tsum_congr fun n => ?_
  rw [Function.comp_apply, map_rat_smul, map_pow, RingHom.mapMatrix_apply]
  rfl

variable [LinearOrder m]

/-- The diagonal of the exponential of an upper-triangular matrix is the exponential of its
diagonal. -/
theorem diag_exp_of_isUpperTriangular {A : Matrix m m 𝔸} (hA : A.IsUpperTriangular) :
    (exp A).diag = exp A.diag := by
  rw [← (exp_series_hasSum_exp' A).matrix_diag.tsum_eq, exp_eq_tsum_rat]
  simp only [diag_smul, diag_pow_of_isUpperTriangular hA]

end Normed

/-- **Lie's trace formula** for an upper-triangular matrix. -/
theorem det_exp_of_isUpperTriangular [LinearOrder m] [NormedCommRing 𝔸] [NormedAlgebra ℚ 𝔸]
    [CompleteSpace 𝔸] {A : Matrix m m 𝔸} (hA : A.IsUpperTriangular) :
    (exp A).det = exp A.trace := by
  rw [det_of_isUpperTriangular hA.exp, trace, exp_sum]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [← diag_apply (exp A), diag_exp_of_isUpperTriangular hA, Pi.coe_exp]

/-- **Lie's trace formula** over an algebraically closed `RCLike` field, for a linearly ordered
index type: physlib's `Matrix.det_exp`, generalized by `Matrix.det_exp`. -/
theorem det_exp_of_isAlgClosed {𝕂 n : Type*} [RCLike 𝕂] [IsAlgClosed 𝕂] [Fintype n]
    [LinearOrder n] (A : Matrix n n 𝕂) : (exp A).det = exp A.trace := by
  obtain ⟨U, T, hT, rfl⟩ := exists_unitaryGroup_blockTriangular A
  let u : (Matrix n n 𝕂)ˣ := Unitary.toUnits U
  have hU : (U : Matrix n n 𝕂) * T * star (U : Matrix n n 𝕂) = u.val * T * u⁻¹.val := rfl
  rw [hU, exp_units_conj, det_units_conj, trace_units_conj, det_exp_of_isUpperTriangular hT]

/-- **Lie's trace formula**: the determinant of the exponential of a matrix is the exponential of
its trace. -/
theorem det_exp {𝕂 : Type*} [RCLike 𝕂] (A : Matrix m m 𝕂) : (exp A).det = exp A.trace := by
  have hℂ (B : Matrix m m ℂ) : (exp B).det = exp B.trace := by
    let _ : LinearOrder m := LinearOrder.lift' _ (Fintype.equivFin m).injective
    convert det_exp_of_isAlgClosed B
  let e : 𝕂 →+* ℂ :=
    { toFun := RCLike.map 𝕂 ℂ
      map_one' := by simp
      map_mul' := fun x y => by
        simp only [RCLike.map_apply, RCLike.mul_re, RCLike.mul_im, RCLike.I_to_complex]
        push_cast
        ring_nf
        rw [Complex.I_sq]
        ring
      map_zero' := map_zero _
      map_add' := map_add _ }
  have he : Continuous e := (RCLike.map 𝕂 ℂ).continuous
  have hinj : Function.Injective e := by
    refine (injective_iff_map_eq_zero e).2 fun x hx => norm_eq_zero.1 ?_
    rw [← RCLike.norm_to_complex x]
    exact norm_eq_zero.2 hx
  apply hinj
  rw [RingHom.map_det, RingHom.mapMatrix_apply, ← exp_map e he, hℂ, map_exp e he,
    AddMonoidHom.map_trace]

end Matrix
