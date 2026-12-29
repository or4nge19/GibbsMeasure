/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
public import Mathlib.RingTheory.RootsOfUnity.Complex
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import GibbsMeasure.Mathlib.LinearAlgebra.Matrix.Charpoly.SquareZero

/-!
# Principal-minor sums of a matrix twisted along a cut

Let `A` be a square complex matrix whose index set carries a height `H : n → ℤ`, and let
`wind x y ∈ ℤ` count the crossings of a cut by the pair `(x, y)`, so that
`δ x y = H y - H x + N wind x y` is the height increment of `(x, y)` on the `N`-periodic cover.
The twisted matrix `A_z = (z ^ wind x y A x y)` (a boundary character `z` on the cut) is, for
`w ^ N = z`, the matrix `(A x y w ^ δ x y)` conjugated by the diagonal `w ^ H`. If every nonzero
entry has `|δ| ≤ d`, the sum `e_j(A_z)` of the `j × j` principal minors (the coefficient of `X ^ j`
in `det (1 + X • A_z)`, `Matrix.coeff_det_one_add_X_smul_eq_sum_minors`) times `w ^ (d j)` is a
polynomial in `w` of degree at most `2 d j` whose coefficient `q_k` vanishes unless `N ∣ k - d j`
(rotating `w` by an `N`-th root of unity does not change `z`). Hence `e_j(A_z)` does not depend on
`z` when `d j < N`, and when `d j = N` it is `e_j(A⁻) z⁻¹ + c + e_j(A⁺) z`, `A^±` the entries with
`δ = ±d`. A determinant whose boundary dependence starts at order `N / d` in the hopping is the
typical consumer: a periodic and an antiperiodic torus determinant first differ there.

## Main results

* `Matrix.exists_sum_det_submatrix_twist`: the polynomial and the support of its coefficients.
* `Matrix.sum_det_submatrix_twist_of_mul_lt`: `d j < N`, no dependence on the twist.
* `Matrix.sum_det_submatrix_twist_of_mul_eq`: `d j = N`,
  `e_j(A_z) = e_j(A⁻) z⁻¹ + (e_j(A) - e_j(A⁻) - e_j(A⁺)) + e_j(A⁺) z`.

Also here (homes of inputs): `Matrix.trace_pow_smul_one_add_smul`,
`Matrix.sum_det_submatrix_transpose`, `Matrix.finite_setOf_det_smul_one_add_eq` (two determinants
`det (m + A)`, `det (m + B)` agree at finitely many `m ≠ 0` when one principal-minor sum differs).
-/

@[expose] public section

noncomputable section

open Polynomial Finset

namespace Matrix

variable {n : Type*} [Fintype n] [DecidableEq n]

section CommRing

variable {R : Type*} [CommRing R]

omit [Fintype n] in
/-- **A principal minor of a rescaled matrix**: scaling the rows by `a`, the columns by `b` with
`a x b x = 1` and the whole matrix by `c` multiplies a principal minor on `S` by `c ^ |S|`. -/
theorem det_submatrix_mul_mul_of_mul_eq_one (S : Finset n) (c : R) (a b : n → R)
    (hab : ∀ x, a x * b x = 1) (B : Matrix n n R) :
    ((of fun x y ↦ c * (a x * B x y * b y)).submatrix (Subtype.val : S → n) Subtype.val).det =
      c ^ S.card * (B.submatrix (Subtype.val : S → n) Subtype.val).det := by
  have h : (of fun x y ↦ c * (a x * B x y * b y)).submatrix (Subtype.val : S → n) Subtype.val =
      c • (diagonal (fun i : S ↦ a i) * B.submatrix Subtype.val Subtype.val *
        diagonal (fun i : S ↦ b i)) := by
    ext i k
    simp only [submatrix_apply, of_apply, Matrix.smul_apply, mul_diagonal, diagonal_mul,
        smul_eq_mul]
  rw [h, det_smul, det_mul, det_mul, det_diagonal, det_diagonal, Fintype.card_coe]
  have hp : (∏ i : S, a i) * ∏ i : S, b i = 1 := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_eq_one fun i _ ↦ hab i
  linear_combination (c ^ S.card * (B.submatrix (Subtype.val : S → n) Subtype.val).det) * hp

omit [Fintype n] [DecidableEq n] in
/-- **The degree of a polynomial determinant**: entries of degree at most `D` give a determinant
of degree at most `|m| D`. -/
theorem natDegree_det_le_card_mul {m : Type*} [Fintype m] [DecidableEq m] (M : Matrix m m R[X])
    {D : ℕ} (hM : ∀ x y, (M x y).natDegree ≤ D) :
    M.det.natDegree ≤ Fintype.card m * D := by
  rw [det_apply]
  refine natDegree_sum_le_of_forall_le _ _ fun g _ ↦ ?_
  calc natDegree (Equiv.Perm.sign g • ∏ i, M (g i) i) ≤ natDegree (∏ i, M (g i) i) := by
        rcases Int.units_eq_one_or (Equiv.Perm.sign g) with sg | sg
        · rw [sg, one_smul]
        · rw [sg, Units.neg_smul, one_smul, natDegree_neg]
    _ ≤ ∑ i, natDegree (M (g i) i) := natDegree_prod_le _ _
    _ ≤ Finset.univ.card • D := Finset.sum_le_card_nsmul _ _ D fun i _ ↦ hM _ _
    _ = Fintype.card m * D := by rw [Finset.card_univ, smul_eq_mul]

omit [Fintype n] in
/-- **A principal minor of a monomial matrix, evaluated**: the minor of `(C (A x y) X ^ k x y)` at
`w` is the minor of `(A x y w ^ k x y)`. -/
theorem eval_det_submatrix_of_pow (A : Matrix n n R) (k : n → n → ℕ) (S : Finset n) (w : R) :
    ((of fun x y ↦ C (A x y) * (X : R[X]) ^ k x y).submatrix (Subtype.val : S → n)
      Subtype.val).det.eval w =
    ((of fun x y ↦ A x y * w ^ k x y).submatrix (Subtype.val : S → n) Subtype.val).det := by
  rw [← coe_evalRingHom, RingHom.map_det]
  congr 1
  ext i i'
  simp

end CommRing

/-- **The twisted principal-minor sums as a polynomial**: if every nonzero entry of `A` has
height increment `δ = H y - H x + N wind` with `|δ| ≤ d` on the `N`-periodic cover, then
`w ^ (d j) e_j(A_{w^N}) = ∑_{k ≤ 2 d j} q_k w^k` for all `w ≠ 0`, with `q_k = 0` unless
`N ∣ k - d j`, and `q_0 = e_j(A⁻)`. -/
theorem exists_sum_det_submatrix_twist (A : Matrix n n ℂ) (H : n → ℤ) (wind : n → n → ℤ)
    {N d : ℕ} (j : ℕ) (hN : 0 < N) (hA : ∀ x y, A x y ≠ 0 → |H y - H x + N * wind x y| ≤ d) :
    ∃ q : ℕ → ℂ, (∀ k, q k ≠ 0 → k ≤ 2 * (d * j) ∧ (N : ℤ) ∣ (k : ℤ) - (d * j : ℕ)) ∧
      q 0 = ∑ S ∈ univ.powersetCard j, ((of fun x y ↦
        if H y - H x + N * wind x y = -d then A x y else 0).submatrix (Subtype.val : S → n)
          Subtype.val).det ∧
      ∀ w : ℂ, w ≠ 0 →
        w ^ (d * j) * ∑ S ∈ univ.powersetCard j,
          ((of fun x y ↦ (w ^ N) ^ wind x y * A x y).submatrix (Subtype.val : S → n)
            Subtype.val).det = ∑ k ∈ range (2 * (d * j) + 1), q k * w ^ k := by
  let Q : ℂ[X] := ∑ S ∈ univ.powersetCard j,
    ((of fun x y ↦ C (A x y) * (X : ℂ[X]) ^ (H y - H x + N * wind x y + d).toNat).submatrix
      (Subtype.val : S → n) Subtype.val).det
  have hdeg : Q.natDegree ≤ 2 * (d * j) := by
    refine natDegree_sum_le_of_forall_le _ _ fun S hS ↦ ?_
    rw [mem_powersetCard] at hS
    refine (natDegree_det_le_card_mul _ (D := 2 * d) fun x y ↦ ?_).trans ?_
    · simp only [submatrix_apply, of_apply]
      by_cases h : A x.1 y.1 = 0
      · simp [h]
      · refine (natDegree_C_mul_X_pow_le _ _).trans ?_
        have := hA _ _ h
        rw [abs_le] at this
        omega
    · rw [Fintype.card_coe, hS.2]
      exact le_of_eq (by ring)
  have heval : ∀ w : ℂ, w ≠ 0 → Q.eval w = w ^ (d * j) * ∑ S ∈ univ.powersetCard j,
      ((of fun x y ↦ (w ^ N) ^ wind x y * A x y).submatrix (Subtype.val : S → n)
        Subtype.val).det := by
    intro w hw
    rw [eval_finsetSum, mul_sum]
    refine sum_congr rfl fun S hS ↦ ?_
    rw [mem_powersetCard] at hS
    rw [eval_det_submatrix_of_pow, ← hS.2]
    rw [pow_mul, ← det_submatrix_mul_mul_of_mul_eq_one S (w ^ d) (fun x ↦ w ^ (-H x))
      (fun x ↦ w ^ H x) (fun x ↦ by rw [← zpow_add₀ hw, neg_add_cancel, zpow_zero])]
    congr 2
    ext x y
    simp only [of_apply]
    by_cases h : A x y = 0
    · simp [h]
    have h1 := hA x y h
    rw [abs_le] at h1
    have h2 : ((H y - H x + N * wind x y + d).toNat : ℤ) = H y - H x + N * wind x y + d :=
      Int.toNat_of_nonneg (by omega)
    rw [← zpow_natCast, h2, ← zpow_natCast w N, ← _root_.zpow_mul, zpow_add₀ hw, zpow_add₀ hw,
      zpow_sub₀ hw, _root_.zpow_neg, zpow_natCast]
    ring
  refine ⟨fun k ↦ Q.coeff k, fun k hk ↦ ?_, ?_, fun w hw ↦ ?_⟩
  · have hk2 : k ≤ 2 * (d * j) := by
      by_contra hc
      exact hk (coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hdeg (by omega)))
    refine ⟨hk2, ?_⟩
    set ω : ℂ := Complex.exp (2 * Real.pi * Complex.I / N) with hω
    have hprim : IsPrimitiveRoot ω N := Complex.isPrimitiveRoot_exp N hN.ne'
    have hω0 : ω ≠ 0 := Complex.exp_ne_zero _
    let R : ℂ[X] :=
      ∑ i ∈ range (2 * (d * j) + 1), monomial i (Q.coeff i * (ω ^ i - ω ^ (d * j)))
    have hR : R = 0 := by
      refine eq_zero_of_infinite_isRoot R
        (((Set.finite_singleton (0 : ℂ)).infinite_compl).mono fun w hw ↦ ?_)
      have hw0 : w ≠ 0 := hw
      have e1 := heval (ω * w) (mul_ne_zero hω0 hw0)
      have e2 := heval w hw0
      rw [mul_pow ω w N, hprim.pow_eq_one, one_mul] at e1
      rw [eval_eq_sum_range' (Nat.lt_succ_of_le hdeg)] at e1 e2
      simp only [Set.mem_ofPred_eq, IsRoot.def, R, eval_finsetSum, eval_monomial]
      calc ∑ i ∈ range (2 * (d * j) + 1), Q.coeff i * (ω ^ i - ω ^ (d * j)) * w ^ i
          = ∑ i ∈ range (2 * (d * j) + 1), Q.coeff i * (ω * w) ^ i -
              ω ^ (d * j) * ∑ i ∈ range (2 * (d * j) + 1), Q.coeff i * w ^ i := by
            rw [mul_sum, ← sum_sub_distrib]
            exact sum_congr rfl fun i _ ↦ by ring
        _ = 0 := by rw [e1, e2]; ring
    have hc := congrArg (fun P : ℂ[X] ↦ P.coeff k) hR
    simp only [R, finsetSum_coeff, coeff_monomial_apply, sum_ite_eq', mem_range, coeff_zero] at hc
    rw [ite_eq_left (by omega)] at hc
    have hωk : ω ^ k = ω ^ (d * j) := sub_eq_zero.1 ((mul_eq_zero.1 hc).resolve_left hk)
    have h1 : ω ^ ((k : ℤ) - (d * j : ℕ)) = 1 := by
      rw [zpow_sub₀ hω0, zpow_natCast, zpow_natCast, hωk, div_self (pow_ne_zero _ hω0)]
    exact (hprim.zpow_eq_one_iff_dvd _).1 h1
  · change Q.coeff 0 = _
    rw [coeff_zero_eq_eval_zero, eval_finsetSum]
    refine sum_congr rfl fun S _ ↦ ?_
    rw [eval_det_submatrix_of_pow]
    congr 2
    ext x y
    simp only [of_apply]
    by_cases h : A x y = 0
    · simp [h]
    have h1 := hA x y h
    rw [abs_le] at h1
    by_cases h0 : H y - H x + N * wind x y = -d
    · rw [ite_eq_left h0, show (H y - H x + N * wind x y + d).toNat = 0 by omega, pow_zero, mul_one]
    · rw [ite_eq_right h0, zero_pow (by omega), mul_zero]
  · rw [← heval w hw, eval_eq_sum_range' (Nat.lt_succ_of_le hdeg)]

/-- **`d j < N`: the twisted principal-minor sum does not see the twist.** -/
theorem sum_det_submatrix_twist_of_mul_lt (A : Matrix n n ℂ) (H : n → ℤ) (wind : n → n → ℤ)
    {N d j : ℕ} (hN : 0 < N) (hA : ∀ x y, A x y ≠ 0 → |H y - H x + N * wind x y| ≤ d)
    (hj : d * j < N) {z : ℂ} (hz : z ≠ 0) :
    ∑ S ∈ univ.powersetCard j, ((of fun x y ↦ z ^ wind x y * A x y).submatrix
      (Subtype.val : S → n) Subtype.val).det =
      ∑ S ∈ univ.powersetCard j, (A.submatrix (Subtype.val : S → n) Subtype.val).det := by
  obtain ⟨q, hq, -, hrep⟩ := exists_sum_det_submatrix_twist A H wind j hN hA
  have key : ∀ w : ℂ, ∑ k ∈ range (2 * (d * j) + 1), q k * w ^ k = q (d * j) * w ^ (d * j) := by
    intro w
    refine sum_eq_single (d * j) (fun k _ hk ↦ ?_) fun h ↦ absurd (mem_range.2 (by omega)) h
    by_cases hq0 : q k = 0
    · rw [hq0, zero_mul]
    obtain ⟨h1, hd⟩ := hq k hq0
    have hx := Int.eq_zero_of_abs_lt_dvd hd (by rw [abs_lt]; constructor <;> omega)
    omega
  obtain ⟨w, hw⟩ := IsAlgClosed.exists_pow_nat_eq z hN
  have hw0 : w ≠ 0 := by
    rintro rfl
    exact hz (by rw [← hw, zero_pow hN.ne'])
  have e1 := hrep w hw0
  have e2 := hrep 1 one_ne_zero
  rw [hw, key] at e1
  rw [key, one_pow, one_pow, one_mul, mul_one] at e2
  simp only [_root_.one_zpow, one_mul] at e2
  have e2' : (∑ S ∈ univ.powersetCard j, (A.submatrix (Subtype.val : S → n) Subtype.val).det) =
      q (d * j) := e2
  rw [e2']
  exact mul_left_cancel₀ (pow_ne_zero _ hw0) (e1.trans (mul_comm _ _))

/-- The principal-minor sum at `j d = N` is `a z⁻¹ + b + c z` with `a = e_j(A⁻)`. -/
theorem exists_sum_det_submatrix_twist_of_mul_eq (A : Matrix n n ℂ) (H : n → ℤ)
    (wind : n → n → ℤ) {N d j : ℕ} (hN : 0 < N)
    (hA : ∀ x y, A x y ≠ 0 → |H y - H x + N * wind x y| ≤ d) (hj : d * j = N) :
    ∃ b c : ℂ, ∀ z : ℂ, z ≠ 0 →
      ∑ S ∈ univ.powersetCard j, ((of fun x y ↦ z ^ wind x y * A x y).submatrix
        (Subtype.val : S → n) Subtype.val).det =
      (∑ S ∈ univ.powersetCard j, ((of fun x y ↦
        if H y - H x + N * wind x y = -d then A x y else 0).submatrix (Subtype.val : S → n)
          Subtype.val).det) * z⁻¹ + b + c * z := by
  obtain ⟨q, hq, hq0, hrep⟩ := exists_sum_det_submatrix_twist A H wind j hN hA
  refine ⟨q N, q (2 * N), fun z hz ↦ ?_⟩
  have key : ∀ w : ℂ, ∑ k ∈ range (2 * (d * j) + 1), q k * w ^ k =
      q 0 + q N * w ^ N + q (2 * N) * w ^ (2 * N) := by
    intro w
    have hsub : ∀ k ∈ range (2 * (d * j) + 1), k ∉ ({0, N, 2 * N} : Finset ℕ) →
        q k * w ^ k = 0 := by
      intro k _ hk
      by_cases hqk : q k = 0
      · rw [hqk, zero_mul]
      obtain ⟨h1, c, hc⟩ := hq k hqk
      exfalso
      simp only [mem_insert, mem_singleton, not_or] at hk
      rw [hj] at hc h1
      have hN' : (0 : ℤ) < N := by exact_mod_cast hN
      have hc1 : c ≤ 1 := by
        by_contra hcon
        have : (N : ℤ) * 2 ≤ N * c := mul_le_mul_of_nonneg_left (by omega) hN'.le
        omega
      have hc2 : -1 ≤ c := by
        by_contra hcon
        have : (N : ℤ) * c ≤ N * (-2) := mul_le_mul_of_nonneg_left (by omega) hN'.le
        omega
      interval_cases c <;> omega
    rw [← sum_subset (fun k hk ↦ by
      simp only [mem_insert, mem_singleton] at hk
      rw [mem_range, hj]
      omega) hsub]
    rw [sum_insert (by simp; omega), sum_insert (by simp; omega), sum_singleton, pow_zero,
      mul_one, add_assoc]
  obtain ⟨w, hw⟩ := IsAlgClosed.exists_pow_nat_eq z hN
  have hw0 : w ≠ 0 := by
    rintro rfl
    exact hz (by rw [← hw, zero_pow hN.ne'])
  have e1 := hrep w hw0
  rw [hw, key, hj, hw, pow_mul', hw] at e1
  have hzz : z * z⁻¹ = 1 := mul_inv_cancel₀ hz
  apply mul_left_cancel₀ hz
  rw [e1, ← hq0]
  linear_combination (-q 0) * hzz

/-- **`d j = N`: the twisted principal-minor sum is `e_j(A⁻) z⁻¹ + c + e_j(A⁺) z`** with
`A^±` the entries of height increment `±d`, and `c` fixed by `z = 1`. -/
theorem sum_det_submatrix_twist_of_mul_eq (A : Matrix n n ℂ) (H : n → ℤ) (wind : n → n → ℤ)
    {N d j : ℕ} (hN : 0 < N) (hA : ∀ x y, A x y ≠ 0 → |H y - H x + N * wind x y| ≤ d)
    (hj : d * j = N) {z : ℂ} (hz : z ≠ 0) :
    ∑ S ∈ univ.powersetCard j, ((of fun x y ↦ z ^ wind x y * A x y).submatrix
      (Subtype.val : S → n) Subtype.val).det =
      (∑ S ∈ univ.powersetCard j, ((of fun x y ↦
        if H y - H x + N * wind x y = -d then A x y else 0).submatrix (Subtype.val : S → n)
          Subtype.val).det) * z⁻¹ +
      ((∑ S ∈ univ.powersetCard j, (A.submatrix (Subtype.val : S → n) Subtype.val).det) -
        (∑ S ∈ univ.powersetCard j, ((of fun x y ↦
          if H y - H x + N * wind x y = -d then A x y else 0).submatrix (Subtype.val : S → n)
            Subtype.val).det) -
        (∑ S ∈ univ.powersetCard j, ((of fun x y ↦
          if H y - H x + N * wind x y = d then A x y else 0).submatrix (Subtype.val : S → n)
            Subtype.val).det)) +
      (∑ S ∈ univ.powersetCard j, ((of fun x y ↦
        if H y - H x + N * wind x y = d then A x y else 0).submatrix (Subtype.val : S → n)
          Subtype.val).det) * z := by
  obtain ⟨b, c, h⟩ := exists_sum_det_submatrix_twist_of_mul_eq A H wind hN hA hj
  have hA' : ∀ x y, A x y ≠ 0 → |-H y - -H x + N * -wind x y| ≤ d := fun x y hxy ↦ by
    have := hA x y hxy
    rw [abs_le] at this ⊢
    constructor <;> linarith
  obtain ⟨b', c', h'⟩ := exists_sum_det_submatrix_twist_of_mul_eq A (fun x ↦ -H x)
    (fun x y ↦ -wind x y) hN hA' hj
  have hm : (of fun x y ↦ if -H y - -H x + N * -wind x y = -d then A x y else 0) =
      of fun x y ↦ if H y - H x + N * wind x y = d then A x y else 0 := by
    ext x y
    simp only [of_apply]
    congr 1
    apply propext
    constructor <;> intro h <;> linarith
  have hflip : ∀ z : ℂ, (of fun x y ↦ z⁻¹ ^ (-wind x y) * A x y) =
      of fun x y ↦ z ^ wind x y * A x y := fun z ↦ by
    ext x y
    simp only [of_apply, _root_.zpow_neg, _root_.inv_zpow, inv_inv]
  set em := ∑ S ∈ univ.powersetCard j, ((of fun x y ↦
    if H y - H x + N * wind x y = -d then A x y else 0).submatrix (Subtype.val : S → n)
      Subtype.val).det with hem
  set ep := ∑ S ∈ univ.powersetCard j, ((of fun x y ↦
    if H y - H x + N * wind x y = d then A x y else 0).submatrix (Subtype.val : S → n)
      Subtype.val).det with hep
  have hcmp : ∀ z : ℂ, z ≠ 0 → em + b * z + c * z ^ 2 = c' + b' * z + ep * z ^ 2 := by
    intro z hz
    have e1 := h z hz
    have e2 := h' z⁻¹ (inv_ne_zero hz)
    rw [hflip z, hm, inv_inv, ← hep] at e2
    rw [e2] at e1
    have hzz : z * z⁻¹ = 1 := mul_inv_cancel₀ hz
    linear_combination (-z) * e1 + (c' - em) * hzz
  let P : ℂ[X] := C (em - c') + C (b - b') * X + C (c - ep) * X ^ 2
  have hP : P = 0 := by
    refine eq_zero_of_infinite_isRoot P
      (((Set.finite_singleton (0 : ℂ)).infinite_compl).mono fun w hw ↦ ?_)
    simp only [Set.mem_ofPred_eq, IsRoot.def, P, eval_add, eval_mul, eval_C, eval_X, eval_pow]
    linear_combination hcmp w hw
  have hc : c = ep := by
    have := congrArg (fun P : ℂ[X] ↦ P.coeff 2) hP
    simp only [P, coeff_add, coeff_C_mul, coeff_X_pow, coeff_C, coeff_X, coeff_zero] at this
    norm_num at this
    exact sub_eq_zero.1 this
  have h1 : (∑ S ∈ univ.powersetCard j, (A.submatrix (Subtype.val : S → n) Subtype.val).det) =
      em + b + c := by
    have := h 1 one_ne_zero
    simp only [_root_.one_zpow, one_mul, inv_one, mul_one] at this
    exact this
  rw [h z hz]
  linear_combination -h1 + (z - 1) * hc

section TracePow

variable {s : Type*} [Fintype s] [DecidableEq s]

/-- **Traces of powers of `a + b G` for an involution `G`**:
`tr ((a + b G)^k) = ((a + b)^k (tr 1 + tr G) + (a - b)^k (tr 1 - tr G)) / 2`. -/
theorem trace_pow_smul_one_add_smul {G : Matrix s s ℂ} (hG : G * G = 1) (a b : ℂ) (k : ℕ) :
    trace ((a • (1 : Matrix s s ℂ) + b • G) ^ k) =
      ((a + b) ^ k * (trace (1 : Matrix s s ℂ) + trace G) +
        (a - b) ^ k * (trace (1 : Matrix s s ℂ) - trace G)) / 2 := by
  have hpow : ∀ k : ℕ, (a • (1 : Matrix s s ℂ) + b • G) ^ k =
      (((a + b) ^ k + (a - b) ^ k) / 2) • (1 : Matrix s s ℂ) +
        (((a + b) ^ k - (a - b) ^ k) / 2) • G := by
    intro k
    induction k with
    | zero =>
      rw [pow_zero, pow_zero, pow_zero, sub_self, zero_div, zero_smul, add_zero]
      norm_num
    | succ k ih =>
      rw [pow_succ, ih]
      simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
        Matrix.one_mul, Matrix.mul_one, hG]
      rw [← sub_eq_zero]
      module
  rw [hpow, trace_add, trace_smul, trace_smul, smul_eq_mul, smul_eq_mul]
  ring

omit [Fintype s] in
/-- **Principal-minor sums are invariant under transposition.** -/
theorem sum_det_submatrix_transpose {R : Type*} [CommRing R] [Fintype s] (A : Matrix s s R)
    (j : ℕ) :
    ∑ S ∈ univ.powersetCard j, (Aᵀ.submatrix (Subtype.val : S → s) Subtype.val).det =
      ∑ S ∈ univ.powersetCard j, (A.submatrix (Subtype.val : S → s) Subtype.val).det :=
  Finset.sum_congr rfl fun S _ ↦ by rw [← transpose_submatrix, det_transpose]

end TracePow

/-- **Two determinants `det (m + A)`, `det (m + B)` agree at finitely many `m ≠ 0`** as soon as
one principal-minor sum `e_j` of `A` and `B` differs: `det (m + A) = m^n det (1 + m⁻¹ A)` and
`det (1 + X A) - det (1 + X B)` is a nonzero polynomial. -/
theorem finite_setOf_det_smul_one_add_eq {n : Type*} [Fintype n] [DecidableEq n]
    {A B : Matrix n n ℂ} {j : ℕ}
    (h : ∑ S ∈ univ.powersetCard j, (A.submatrix (Subtype.val : S → n) Subtype.val).det ≠
      ∑ S ∈ univ.powersetCard j, (B.submatrix (Subtype.val : S → n) Subtype.val).det) :
    {m : ℂ | m ≠ 0 ∧ det (m • 1 + A) = det (m • 1 + B)}.Finite := by
  set Q := det (1 + (X : ℂ[X]) • A.map Polynomial.C) - det (1 + (X : ℂ[X]) • B.map Polynomial.C)
  have hQ : Q ≠ 0 := fun hQ ↦ h (by
    have := congrArg (fun P : ℂ[X] ↦ P.coeff j) hQ
    simp only [Q, coeff_sub, coeff_det_one_add_X_smul_eq_sum_minors, coeff_zero] at this
    exact sub_eq_zero.1 this)
  have hdet (m : ℂ) (hm : m ≠ 0) (C : Matrix n n ℂ) :
      det (m • 1 + C) = m ^ Fintype.card n * det (1 + m⁻¹ • C) := by
    rw [← det_smul, smul_add, smul_smul, mul_inv_cancel₀ hm, one_smul]
  refine ((finite_setOfPred_isRoot hQ).image fun r ↦ r⁻¹).subset fun m hm ↦ ?_
  refine ⟨m⁻¹, ?_, inv_inv m⟩
  have h2 := hm.2
  rw [hdet m hm.1, hdet m hm.1] at h2
  have h3 := mul_left_cancel₀ (pow_ne_zero _ hm.1) h2
  change Q.IsRoot m⁻¹
  rw [IsRoot, eval_sub, eval_det_one_add_X_smul, eval_det_one_add_X_smul, h3, sub_self]

end Matrix
