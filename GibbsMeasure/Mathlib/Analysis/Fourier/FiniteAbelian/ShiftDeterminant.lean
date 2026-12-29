/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.Fourier.FiniteAbelian.BlochDeterminant
public import Mathlib.FieldTheory.KummerExtension
public import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# The determinant of a block shift on the discrete torus

On the fields `(ℤ/M)^ι × s` of the discrete torus with fibre `s`, the block shift
`(S f)(x, i) = ∑_j E i j f(x + e_μ, j)` along one coordinate `μ` is translation invariant, with
Bloch symbol `e^{2πi p_μ / M} E` at the momentum `p`. The `M`-th roots of unity give
`∏_{a ∈ ℤ/M} (1 - e^{2πi a / M} X) = 1 - X^M` (`Polynomial.prod_one_sub_zmod_mul_X`), hence

  `det (1 + v S) = det (1 - (-v)^M E^M) ^ (M ^ (|ι| - 1))`

(`Matrix.det_one_add_smul_shift`): each of the `M^(|ι| - 1)` lines along `μ` is a cycle of length
`M` with transfer matrix `E`.
-/

@[expose] public section

open Polynomial Finset ZMod Complex
open scoped Real

namespace Polynomial

/-- **`∏_{a ∈ ℤ/M} (1 - e^{2πi a / M} X) = 1 - X^M`**. -/
theorem prod_one_sub_zmod_mul_X (M : ℕ) [NeZero M] :
    ∏ a : ZMod M, (1 - C ((AddChar.zmod M a 1 : Circle) : ℂ) * X) = 1 - X ^ M := by
  set ζ : ℂ := Complex.exp (2 * π * I / M)
  have hζ : IsPrimitiveRoot ζ M := Complex.isPrimitiveRoot_exp M (NeZero.ne M)
  have hval (a : ZMod M) : ((AddChar.zmod M a 1 : Circle) : ℂ) = ζ ^ a.val := by
    have h := AddChar.zmod_intCast M (a.val : ℤ) 1
    simp only [Int.cast_natCast, ZMod.natCast_zmod_val, Int.cast_one] at h
    rw [h, Circle.coe_exp, ← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  have hprod := X_pow_sub_C_eq_prod (R := ℂ[X]) (hζ.map_of_injective C_injective) (α := X)
    (a := X ^ M) (Nat.pos_of_ne_zero (NeZero.ne M)) rfl
  have h1 := congrArg (Polynomial.eval (1 : ℂ[X])) hprod
  simp only [eval_sub, eval_pow, eval_X, eval_C, one_pow, eval_prod] at h1
  rw [h1]
  refine Finset.prod_nbij' (fun a : ZMod M ↦ a.val) (fun k ↦ (k : ZMod M))
    (fun a _ ↦ Finset.mem_range.2 a.val_lt) (fun _ _ ↦ Finset.mem_univ _)
    (fun a _ ↦ ZMod.natCast_zmod_val a)
    (fun k hk ↦ ZMod.val_natCast_of_lt (Finset.mem_range.1 hk)) fun a _ ↦ ?_
  rw [hval, map_pow]

end Polynomial

namespace Matrix

variable {ι s : Type*} [Fintype ι] [DecidableEq ι] [Fintype s] [DecidableEq s] {M : ℕ} [NeZero M]

/-- **The determinant of a block shift**: on `(ℤ/M)^ι × s`,
`det (1 + v S) = det (1 - (-v)^M E^M) ^ (M ^ (|ι| - 1))` for
`(S f)(x, i) = ∑_j E i j f(x + e_μ, j)`. -/
theorem det_one_add_smul_shift (μ : ι) (E : Matrix s s ℂ) (v : ℂ) :
    det (1 + v • of fun a b : (ι → ZMod M) × s ↦
        if b.1 = a.1 + Pi.single μ 1 then E a.2 b.2 else 0) =
      det (1 - (-v) ^ M • E ^ M) ^ (M ^ (Fintype.card ι - 1)) := by
  set S : Matrix ((ι → ZMod M) × s) ((ι → ZMod M) × s) ℂ :=
    of fun a b ↦ if b.1 = a.1 + Pi.single μ 1 then E a.2 b.2 else 0 with hSdef
  have hS : S.IsTorusInvariant := fun x y z i j ↦ by
    simp only [hSdef, of_apply, add_right_comm x z, add_left_inj]
  have hT : (1 + v • S).IsTorusInvariant := isTorusInvariant_one.add (hS.smul v)
  have hchar (p : ι → ZMod M) :
      star (torusChar M p (-Pi.single μ 1)) = ((AddChar.zmod M (p μ) 1 : Circle) : ℂ) := by
    rw [torusChar, Finset.prod_eq_single μ (fun ν _ hν ↦ by
        rw [Pi.neg_apply, Pi.single_eq_of_ne hν, neg_zero, AddChar.map_zero_eq_one,
          Circle.coe_one]) (fun h ↦ absurd (Finset.mem_univ _) h),
      Pi.neg_apply, Pi.single_eq_same, AddChar.map_neg_eq_inv, Circle.coe_inv_eq_conj,
      Complex.star_def, Complex.conj_conj]
  have hsym (p : ι → ZMod M) : (1 + v • S).blochSymbol p =
      1 + (v * ((AddChar.zmod M (p μ) 1 : Circle) : ℂ)) • E := by
    rw [blochSymbol_add, blochSymbol_one, blochSymbol_smul, mul_smul]
    congr 2
    ext i j
    rw [blochSymbol_apply, Finset.sum_eq_single (-Pi.single μ 1)]
    · simp only [hSdef, of_apply, neg_add_cancel, ite_true, Matrix.smul_apply, smul_eq_mul, hchar]
    · intro x _ hx
      simp only [hSdef, of_apply]
      rw [ite_eq_right fun h ↦ hx (by rw [eq_neg_iff_add_eq_zero, ← h]), mul_zero]
    · exact fun h ↦ absurd (Finset.mem_univ _) h
  have hfib : ∏ p : ι → ZMod M, det (1 + (v * ((AddChar.zmod M (p μ) 1 : Circle) : ℂ)) • E) =
      (∏ a : ZMod M, det (1 + (v * ((AddChar.zmod M a 1 : Circle) : ℂ)) • E)) ^
        (M ^ (Fintype.card ι - 1)) := by
    rw [← Finset.prod_fiberwise Finset.univ (fun p : ι → ZMod M ↦ p μ), ← Finset.prod_pow]
    refine Finset.prod_congr rfl fun a _ ↦ ?_
    have hc : #{p : ι → ZMod M | p μ = a} = M ^ (Fintype.card ι - 1) := by
      have := Fintype.card_filter_piFinset_const (Finset.univ : Finset (ZMod M)) μ a
      rwa [Fintype.piFinset_univ, ite_eq_left (Finset.mem_univ a), Finset.card_univ,
        ZMod.card] at this
    rw [Finset.prod_eq_pow_card (b := det (1 + (v * ((AddChar.zmod M a 1 : Circle) : ℂ)) • E))
      fun p hp ↦ by rw [(Finset.mem_filter.1 hp).2], hc]
  let φ : ℂ[X] →* ℂ := (detMonoidHom : Matrix s s ℂ →* ℂ).comp
    (aeval ((-v) • E) : ℂ[X] →ₐ[ℂ] Matrix s s ℂ).toRingHom.toMonoidHom
  have hφ (c : ℂ) : φ (1 - C c * X) = det (1 + (v * c) • E) := by
    change det (aeval ((-v) • E) (1 - C c * X)) = _
    rw [map_sub, map_one, map_mul, aeval_C, aeval_X, Algebra.algebraMap_eq_smul_one,
      smul_mul_assoc, Matrix.one_mul, smul_smul, sub_eq_add_neg, ← neg_smul,
      show -(c * -v) = v * c by ring]
  have hφM : φ (1 - X ^ M) = det (1 - (-v) ^ M • E ^ M) := by
    change det (aeval ((-v) • E) (1 - X ^ M)) = _
    rw [map_sub, map_one, map_pow, aeval_X, smul_pow]
  rw [hT.det_eq_prod_blochSymbol]
  simp only [hsym]
  rw [hfib, ← hφM, ← Polynomial.prod_one_sub_zmod_mul_X M, map_prod]
  simp only [hφ]

end Matrix
