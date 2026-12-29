/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.Fourier.FiniteAbelian.Bloch
public import GibbsMeasure.Mathlib.LinearAlgebra.Matrix.TraceProductSquare

/-!
# Schatten-four norms on the discrete torus through the Bloch symbols

For a torus-invariant matrix `T` on the fields of `(ℤ/M)^ι` with fibre `m`
(`Matrix.IsTorusInvariant`) and its Bloch symbols `T̂_p` (`Matrix.blochSymbol`):

* `Matrix.isTorusInvariant_and_blochSymbol_eq_of_blochCoeff_mulVec`: a matrix diagonalized by the
  Bloch coefficients, `(T v)^_p = S_p v̂_p`, is torus invariant with Bloch symbols `S_p`
  (`Matrix.apply_eq_of_blochCoeff_mulVec`:
  `T (x, i) (y, j) = M^{-d} ∑_p e_p(x) S_p i j \bar e_p(y)`);
* `Matrix.IsTorusInvariant.sum_diag_eq`: the fibre trace of the diagonal block at any site is the
  average of the traces of the Bloch symbols, `∑_i T (x, i) (x, i) = M^{-d} ∑_p tr T̂_p`
  (Fourier inversion at `0`);
* `Matrix.IsTorusInvariant.schattenNorm_four_pow_mul_diagonal_le` (**the Schatten-four ideal
  bound on the torus**, [PR1] eq:response-four-ideal-lattice): for a function `v` of the sites,
  `‖T diag(v)‖₄⁴ ≤ (∑_x |v_x|⁴) M^{-d} ∑_p ‖T̂_p‖₄⁴`, from
  `‖A diag(v)‖₄⁴ ≤ ∑ |v|⁴ ((A† A)²)_{xx}` (`Matrix.schattenNorm_four_pow_mul_diagonal_le`) and
  `((T† T)²)^_p = (T̂_p† T̂_p)²`.

## References

* [PR1] *Positive probes and free response* (`QED3/Submanuscripts/Positive probes and free
  response (PR1)/PRM1.tex`), §4, eq:response-four-ideal-lattice.
-/

@[expose] public section

open Finset ZMod

namespace Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {M : ℕ} [NeZero M] {m : Type*} [Fintype m]

/-- **The fibre trace of a diagonal block is the average of the Bloch traces**:
`∑_i T (x, i) (x, i) = M^{-d} ∑_p tr T̂_p`. -/
theorem IsTorusInvariant.sum_diag_eq {T : Matrix ((ι → ZMod M) × m) ((ι → ZMod M) × m) ℂ}
    (hT : T.IsTorusInvariant) (x : ι → ZMod M) :
    ∑ i, T (x, i) (x, i) = ((M : ℂ) ^ Fintype.card ι)⁻¹ * ∑ p, (T.blochSymbol p).trace := by
  have hM : ((M : ℂ) ^ Fintype.card ι) ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 (NeZero.ne M))
  have hinv : ∀ i, ∑ p, T.blochSymbol p i i = (M : ℂ) ^ Fintype.card ι * T (0, i) (0, i) :=
    fun i ↦ by
      have h := sum_fourierCoeff_mul_torusChar (fun y ↦ T (y, i) (0, i)) 0
      simp only [torusChar_zero_right, mul_one] at h
      rw [← h]
      exact sum_congr rfl fun p _ ↦ (blochSymbol_apply T p i i)
  rw [eq_inv_mul_iff_mul_eq₀ hM]
  simp only [trace, diag]
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [hinv i, hT.apply_eq, sub_self]

omit [Fintype m] in
/-- **A matrix diagonalized by the Bloch coefficients is an inverse Bloch transform**: if
`(T v)^_p = S_p v̂_p` for every field `v`, then `T (x, i) (y, j) = M^{-d} ∑_p e_p(x) S_p i j
\bar e_p(y)`. -/
theorem apply_eq_of_blochCoeff_mulVec {m' : Type*} [Fintype m'] [DecidableEq m']
    {T : Matrix ((ι → ZMod M) × m) ((ι → ZMod M) × m') ℂ} {S : (ι → ZMod M) → Matrix m m' ℂ}
    (h : ∀ v p, blochCoeff (T *ᵥ v) p = S p *ᵥ blochCoeff v p) (x y : ι → ZMod M) (i : m)
    (j : m') : T (x, i) (y, j) = ((M : ℂ) ^ Fintype.card ι)⁻¹ *
      ∑ p, torusChar M p x * S p i j * star (torusChar M p y) := by
  classical
  have hM : ((M : ℂ) ^ Fintype.card ι) ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 (NeZero.ne M))
  set v : (ι → ZMod M) × m' → ℂ := Pi.single (y, j) 1
  have hv : ∀ p, blochCoeff v p = Pi.single j (star (torusChar M p y)) := fun p ↦ by
    funext j'
    rw [blochCoeff_apply]
    by_cases hj : j' = j
    · subst hj
      rw [Pi.single_eq_same, Finset.sum_eq_single y]
      · simp [v]
      · intro x' _ hx'
        simp [v, hx']
      · simp
    · rw [Pi.single_eq_of_ne hj]
      refine Finset.sum_eq_zero fun x' _ ↦ ?_
      simp [v, hj]
  have hTv : (T *ᵥ v) (x, i) = T (x, i) (y, j) := by
    simp [v, mulVec_single]
  have hcol : ∀ p, (S p *ᵥ Pi.single j (star (torusChar M p y))) i =
      S p i j * star (torusChar M p y) := fun p ↦ by
    simp [mulVec_single]
  have hinv := congrFun (sum_blochWave_blochCoeff (T *ᵥ v)) (x, i)
  simp only [Finset.sum_apply, blochWave_apply, h, hv, hcol, Pi.smul_apply, smul_eq_mul,
    hTv] at hinv
  rw [eq_inv_mul_iff_mul_eq₀ hM, ← hinv]
  exact Finset.sum_congr rfl fun p _ ↦ by ring

omit [Fintype m] in
/-- **A matrix diagonalized by the Bloch coefficients is torus invariant, with those symbols.** -/
theorem isTorusInvariant_and_blochSymbol_eq_of_blochCoeff_mulVec {m' : Type*} [Fintype m']
    [DecidableEq m'] {T : Matrix ((ι → ZMod M) × m) ((ι → ZMod M) × m') ℂ}
    {S : (ι → ZMod M) → Matrix m m' ℂ}
    (h : ∀ v p, blochCoeff (T *ᵥ v) p = S p *ᵥ blochCoeff v p) :
    T.IsTorusInvariant ∧ ∀ p, T.blochSymbol p = S p := by
  have hM : ((M : ℂ) ^ Fintype.card ι) ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 (NeZero.ne M))
  refine ⟨fun x y z i j ↦ ?_, fun p ↦ ?_⟩
  · rw [apply_eq_of_blochCoeff_mulVec h, apply_eq_of_blochCoeff_mulVec h]
    congr 1
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [torusChar_add_right, torusChar_add_right, star_mul']
    have := star_torusChar_mul_self p z
    linear_combination (torusChar M p x * S p i j * star (torusChar M p y)) * this
  · ext i j
    rw [blochSymbol_apply]
    simp only [apply_eq_of_blochCoeff_mulVec h, torusChar_zero_right, star_one, mul_one,
      Finset.mul_sum]
    rw [Finset.sum_comm]
    have horth : ∀ q, ∑ x, star (torusChar M p x) * (((M : ℂ) ^ Fintype.card ι)⁻¹ *
        (torusChar M q x * S q i j)) =
          ((M : ℂ) ^ Fintype.card ι)⁻¹ * S q i j *
            ∑ x, star (torusChar M p x) * torusChar M q x := fun q ↦ by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun x _ ↦ by ring
    simp only [horth, sum_star_torusChar_mul_torusChar, mul_ite, mul_zero,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    field_simp

variable [DecidableEq m]

/-- **The Schatten-four ideal bound on the torus** ([PR1] eq:response-four-ideal-lattice): for a
torus-invariant `T` and a function `v` of the sites,
`‖T diag(v)‖₄⁴ ≤ (∑_x |v_x|⁴) M^{-d} ∑_p ‖T̂_p‖₄⁴`. -/
theorem IsTorusInvariant.schattenNorm_four_pow_mul_diagonal_le
    {T : Matrix ((ι → ZMod M) × m) ((ι → ZMod M) × m) ℂ} (hT : T.IsTorusInvariant)
    (v : (ι → ZMod M) → ℂ) :
    (toEuclideanLin (T * diagonal fun a ↦ v a.1)).schattenNorm 4 ^ 4 ≤
      (∑ x, ‖v x‖ ^ 4) * (((M : ℝ) ^ Fintype.card ι)⁻¹ *
        ∑ p, (toEuclideanLin (T.blochSymbol p)).schattenNorm 4 ^ 4) := by
  set B := Tᴴ * T * (Tᴴ * T)
  have hTT : (Tᴴ * T).IsTorusInvariant := hT.conjTranspose.mul hT
  have hB : B.IsTorusInvariant := hTT.mul hTT
  have hBp : ∀ p, B.blochSymbol p =
      (T.blochSymbol p)ᴴ * T.blochSymbol p * ((T.blochSymbol p)ᴴ * T.blochSymbol p) := fun p ↦ by
    rw [hTT.blochSymbol_mul, hT.conjTranspose.blochSymbol_mul, hT.blochSymbol_conjTranspose]
  have hnorm : ∀ p, ((B.blochSymbol p).trace).re =
      (toEuclideanLin (T.blochSymbol p)).schattenNorm 4 ^ 4 := fun p ↦ by
    rw [hBp, schattenNorm_four_pow_eq_sum, re_trace_mul_self_eq_sum_sum_norm_sq
      (isHermitian_conjTranspose_mul_self _)]
  refine (_root_.Matrix.schattenNorm_four_pow_mul_diagonal_le T _).trans_eq ?_
  rw [Fintype.sum_prod_type, sum_mul]
  refine sum_congr rfl fun x _ ↦ ?_
  have hd := hB.sum_diag_eq x
  have hre : ∑ i, (B (x, i) (x, i)).re =
      ((M : ℝ) ^ Fintype.card ι)⁻¹ * ∑ p, ((B.blochSymbol p).trace).re := by
    rw [← Complex.re_sum, hd, ← Complex.ofReal_natCast, ← Complex.ofReal_pow,
      ← Complex.ofReal_inv, Complex.re_ofReal_mul, Complex.re_sum]
  calc ∑ i, ‖v (x, i).1‖ ^ 4 * (B (x, i) (x, i)).re
      = ‖v x‖ ^ 4 * ∑ i, (B (x, i) (x, i)).re := by rw [mul_sum]
    _ = _ := by rw [hre]; simp only [hnorm]

end Matrix
