/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.LinearAlgebra.Matrix.Hermitian
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Orthonormal real coordinates of Hermitian matrices

For a linearly ordered finite index type `n`, the real coordinates
`hermitianCoord (j, k) F` of an `n × n` complex matrix are `re F_jj` on the diagonal,
`√2 re F_jk` for `j < k` and `√2 im F_kj` for `j > k`. On Hermitian matrices they are
orthonormal for the trace form: `re tr (F F) = ∑_{(j, k)} (hermitianCoord (j, k) F)²`
(`Matrix.re_trace_mul_self_eq_sum_sq`), and every real vector of coordinates is attained by a
Hermitian matrix (`Matrix.hermitianOfCoord`, `Matrix.hermitianCoord_hermitianOfCoord`). They are
the `n²` coordinates of the Lie algebra `u(n)` (up to the factor `i`) in an orthonormal basis.

The coordinates determine the matrix (`Matrix.hermitianOfCoord_hermitianCoord`), polarise to
`re tr (F G) = ∑ c_p(F) c_p(G)` (`Matrix.re_trace_mul_eq_sum_mul`), and give a real basis of the
Hermitian matrices orthonormal for the trace form (`Matrix.hermitianBasis`,
`Matrix.re_trace_hermitianBasis_mul`).

The complex matrix `E (j, k) p = (b p)_jk` of the entries of a family `b` of Hermitian matrices
orthonormal for `re tr`:

* `Matrix.conjTranspose_entries_mul_entries_eq_one`: `Eᴴ E = 1` (its entries are `tr (b p b q)`,
  which is real);
* `Matrix.entries_mul_conjTranspose_entries_eq_one`: `E Eᴴ = 1` for a basis (it has `n²`
  elements, `Matrix.hermitianBasis`, so `E` is square).

Searched: Mathlib at the pin (`Matrix.IsHermitian`, `Matrix.trace_conjTranspose_mul_self`; no
real coordinates of Hermitian matrices, no orthonormal basis of `u(n)` or `su(n)`). For the
matrix of the entries: the nearest Mathlib statements are
`OrthonormalBasis.toMatrix_orthonormalBasis_conjTranspose_mul_self` and
`OrthonormalBasis.toMatrix_orthonormalBasis_self_mul_conjTranspose`
(`Analysis/InnerProductSpace/PiL2`), on the change of basis between two orthonormal bases of one
inner product space: a different statement (here a real form on the Hermitian matrices, read in
complex coordinates).
-/

@[expose] public section

open Complex Finset

namespace Matrix

variable {n : Type*} [Fintype n] [LinearOrder n]

/-- **The real coordinates of a complex matrix** adapted to Hermitian matrices: `re F_jj`,
`√2 re F_jk` (`j < k`), `√2 im F_kj` (`j > k`). -/
noncomputable def hermitianCoord (p : n × n) : Matrix n n ℂ →ₗ[ℝ] ℝ where
  toFun F := if p.1 = p.2 then (F p.1 p.1).re else if p.1 < p.2 then √2 * (F p.1 p.2).re
    else √2 * (F p.2 p.1).im
  map_add' F G := by simp only [Matrix.add_apply, add_re, add_im]; split_ifs <;> ring
  map_smul' c F := by
    simp only [Matrix.smul_apply, RingHom.id_apply, smul_eq_mul, Complex.real_smul, re_ofReal_mul,
      im_ofReal_mul]
    split_ifs <;> ring

omit [Fintype n] in
theorem hermitianCoord_apply (p : n × n) (F : Matrix n n ℂ) :
    hermitianCoord p F = if p.1 = p.2 then (F p.1 p.1).re else if p.1 < p.2 then
      √2 * (F p.1 p.2).re else √2 * (F p.2 p.1).im :=
  rfl

omit [Fintype n] in
/-- The coordinates of a Hermitian matrix in a pair `(j, k)` and its swap carry the norms of the
entries `F_jk` and `F_kj`. -/
theorem hermitianCoord_sq_add_swap {F : Matrix n n ℂ} (hF : F.IsHermitian) (p : n × n) :
    hermitianCoord p F ^ 2 + hermitianCoord p.swap F ^ 2 =
      normSq (F p.1 p.2) + normSq (F p.2 p.1) := by
  obtain ⟨j, k⟩ := p
  have hjk : F k j = (starRingEnd ℂ) (F j k) := (hF.apply k j).symm
  simp only [hermitianCoord_apply, Prod.swap_prod_mk]
  rcases lt_trichotomy j k with h | rfl | h
  · rw [ite_eq_right h.ne, ite_eq_left h, ite_eq_right h.ne', ite_eq_right (not_lt.2 h.le), hjk,
      normSq_conj, normSq_apply, mul_pow, mul_pow, Real.sq_sqrt (by norm_num)]
    ring
  · have him : (F j j).im = 0 := by
      have := congrArg Complex.im hjk
      rw [conj_im] at this
      linarith
    simp only [ite_true, normSq_apply, him, mul_zero, add_zero]
    ring
  · rw [ite_eq_right h.ne', ite_eq_right (not_lt.2 h.le), ite_eq_right h.ne, ite_eq_left h, hjk,
      normSq_conj, normSq_apply, mul_pow, mul_pow, Real.sq_sqrt (by norm_num), conj_re, conj_im]
    ring

/-- **The coordinates are orthonormal for the trace form on Hermitian matrices**:
`re tr (F F) = ∑_{(j, k)} (hermitianCoord (j, k) F)²`. -/
theorem re_trace_mul_self_eq_sum_sq {F : Matrix n n ℂ} (hF : F.IsHermitian) :
    (F * F).trace.re = ∑ p : n × n, hermitianCoord p F ^ 2 := by
  have htr : (F * F).trace.re = ∑ p : n × n, normSq (F p.1 p.2) := by
    rw [trace, ← Finset.univ_product_univ, Finset.sum_product, re_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [diag_apply, Matrix.mul_apply, re_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← hF.apply k j, Complex.star_def, Complex.mul_conj, ofReal_re]
  have hswap (f : n × n → ℝ) : ∑ p : n × n, f (Prod.swap p) = ∑ p, f p :=
    (Equiv.prodComm n n).sum_comp f
  have h2 : 2 * ∑ p : n × n, hermitianCoord p F ^ 2 = 2 * ∑ p : n × n, normSq (F p.1 p.2) := by
    calc 2 * ∑ p : n × n, hermitianCoord p F ^ 2
        = ∑ p : n × n, (hermitianCoord p F ^ 2 + hermitianCoord p.swap F ^ 2) := by
          rw [sum_add_distrib, hswap (fun p ↦ hermitianCoord p F ^ 2)]; ring
      _ = ∑ p : n × n, (normSq (F p.1 p.2) + normSq (F p.2 p.1)) :=
          sum_congr rfl fun p _ ↦ hermitianCoord_sq_add_swap hF p
      _ = 2 * ∑ p : n × n, normSq (F p.1 p.2) := by
          have h₃ : ∑ p : n × n, normSq (F p.2 p.1) = ∑ p : n × n, normSq (F p.1 p.2) :=
            hswap (fun p ↦ normSq (F p.1 p.2))
          rw [sum_add_distrib, h₃]; ring
  rw [htr]
  linarith

/-- **The Hermitian matrix with given coordinates**: `c (j, j)` on the diagonal,
`(c (j, k) + i c (k, j)) / √2` above it and the conjugate below. -/
noncomputable def hermitianOfCoord (c : n × n → ℝ) : Matrix n n ℂ :=
  fun j k ↦ if j = k then (c (j, j) : ℂ) else if j < k then (c (j, k) + c (k, j) * I) / √2
    else (c (k, j) - c (j, k) * I) / √2

omit [Fintype n] in
theorem isHermitian_hermitianOfCoord (c : n × n → ℝ) : (hermitianOfCoord c).IsHermitian := by
  ext j k
  simp only [conjTranspose_apply, hermitianOfCoord]
  rcases lt_trichotomy j k with h | rfl | h
  · rw [ite_eq_right h.ne', ite_eq_right (not_lt.2 h.le), ite_eq_right h.ne, ite_eq_left h]
    simp [conj_ofReal, sub_eq_add_neg]
  · simp [conj_ofReal]
  · rw [ite_eq_right h.ne, ite_eq_left h, ite_eq_right h.ne', ite_eq_right (not_lt.2 h.le)]
    simp [conj_ofReal, sub_eq_add_neg]

omit [Fintype n] in
theorem hermitianCoord_hermitianOfCoord (c : n × n → ℝ) (p : n × n) :
    hermitianCoord p (hermitianOfCoord c) = c p := by
  obtain ⟨j, k⟩ := p
  have h2 : (√2 : ℝ) ≠ 0 := by positivity
  simp only [hermitianCoord_apply, hermitianOfCoord]
  rcases lt_trichotomy j k with h | rfl | h
  · rw [ite_eq_right h.ne, ite_eq_left h, ite_eq_right h.ne, ite_eq_left h, div_ofReal_re]
    simp only [add_re, ofReal_re, mul_re, ofReal_im, I_re, I_im, mul_zero, mul_one, sub_zero,
      add_zero]
    field_simp
  · simp
  · rw [ite_eq_right h.ne, ite_eq_right (not_lt.2 h.le), ite_eq_right h.ne', ite_eq_left h,
      div_ofReal_im]
    simp only [add_im, ofReal_im, mul_im, ofReal_re, I_re, I_im, mul_zero, mul_one, zero_add,
      add_zero]
    field_simp

omit [Fintype n] in
/-- **The coordinates determine a Hermitian matrix**: `hermitianOfCoord (hermitianCoord · F) = F`
for `F` Hermitian. -/
theorem hermitianOfCoord_hermitianCoord {F : Matrix n n ℂ} (hF : F.IsHermitian) :
    hermitianOfCoord (fun p ↦ hermitianCoord p F) = F := by
  ext j k
  have h2 : (√2 : ℝ) ≠ 0 := by positivity
  have h2' : (√2 : ℂ) ≠ 0 := by exact_mod_cast h2
  simp only [hermitianOfCoord, hermitianCoord_apply]
  rcases lt_trichotomy j k with h | rfl | h
  · rw [ite_eq_right h.ne, ite_eq_left h, ite_eq_right h.ne, ite_eq_left h, ite_eq_right h.ne',
      ite_eq_right (not_lt.2 h.le)]
    rw [div_eq_iff h2']
    apply Complex.ext <;> simp [mul_comm]
  · have hjj : (F j j).im = 0 := by
      have := congrArg Complex.im (hF.apply j j)
      simp only [Complex.star_def, Complex.conj_im] at this
      linarith
    simp only [ite_true]
    exact Complex.ext (by simp) (by simp [hjj])
  · rw [ite_eq_right h.ne, ite_eq_right (not_lt.2 h.le), ite_eq_right h.ne', ite_eq_left h]
    have hkj : F j k = star (F k j) := (hF.apply j k).symm
    rw [div_eq_iff h2', hkj]
    apply Complex.ext <;> simp [mul_comm, h.ne', not_lt.2 h.le]

/-- **Polarisation**: `re tr (F G) = ∑_p (hermitianCoord p F) (hermitianCoord p G)` for Hermitian
`F`, `G`. -/
theorem re_trace_mul_eq_sum_mul {F G : Matrix n n ℂ} (hF : F.IsHermitian) (hG : G.IsHermitian) :
    (F * G).trace.re = ∑ p : n × n, hermitianCoord p F * hermitianCoord p G := by
  have hFG := re_trace_mul_self_eq_sum_sq (hF.add hG)
  have hF2 := re_trace_mul_self_eq_sum_sq hF
  have hG2 := re_trace_mul_self_eq_sum_sq hG
  have hc : (G * F).trace = (F * G).trace := trace_mul_comm G F
  simp only [add_mul, mul_add, trace_add, add_re, map_add, add_sq, sum_add_distrib] at hFG
  rw [hc] at hFG
  have e : ∑ p : n × n, 2 * hermitianCoord p F * hermitianCoord p G =
      2 * ∑ p : n × n, hermitianCoord p F * hermitianCoord p G := by
    rw [mul_sum]
    exact sum_congr rfl fun _ _ ↦ by ring
  linarith

/-- **The real basis of the Hermitian matrices** of the coordinates `hermitianCoord`
(`hermitianBasis_repr_apply`). -/
noncomputable def hermitianBasis : Module.Basis (n × n) ℝ (selfAdjoint (Matrix n n ℂ)) :=
  Module.Basis.ofEquivFun
    { toFun := fun F p ↦ hermitianCoord p (F : Matrix n n ℂ)
      invFun := fun c ↦ ⟨hermitianOfCoord c, isHermitian_hermitianOfCoord c⟩
      map_add' := fun F G ↦ funext fun p ↦ by simp
      map_smul' := fun r F ↦ funext fun p ↦ by simp [selfAdjoint.val_smul]
      left_inv := fun F ↦ Subtype.ext (hermitianOfCoord_hermitianCoord F.2)
      right_inv := fun c ↦ funext fun p ↦ hermitianCoord_hermitianOfCoord c p }

theorem hermitianBasis_repr_apply (F : selfAdjoint (Matrix n n ℂ)) (p : n × n) :
    hermitianBasis.repr F p = hermitianCoord p (F : Matrix n n ℂ) :=
  rfl

/-- **The basis is orthonormal for the trace form**:
`re tr (b_p b_q) = δ_{pq}`. -/
theorem re_trace_hermitianBasis_mul (p q : n × n) :
    ((hermitianBasis p : Matrix n n ℂ) * hermitianBasis q).trace.re = if p = q then 1 else 0 := by
  rw [re_trace_mul_eq_sum_mul (hermitianBasis p).2 (hermitianBasis q).2]
  simp_rw [← hermitianBasis_repr_apply, Module.Basis.repr_self, Finsupp.single_apply]
  simp

end Matrix

/-! ### The matrix of the entries of an orthonormal family -/

namespace Matrix

section Entries

variable {n : Type*} [Fintype n] [DecidableEq n]

omit [DecidableEq n] in
/-- **The matrix of the entries of a family of Hermitian matrices orthonormal for `re tr` is an
isometry**: if the Hermitian matrices `b p` satisfy `re tr (b p b q) = δ_{pq}`, the complex
matrix `E (j, k) p = (b p)_jk` satisfies `Eᴴ E = 1`: its entry `(p, q)` is
`tr ((b p)ᴴ b q) = tr (b p b q)`, which is real (`Matrix.trace_conjTranspose`). -/
theorem conjTranspose_entries_mul_entries_eq_one {κ : Type*} [DecidableEq κ]
    (b : κ → selfAdjoint (Matrix n n ℂ))
    (hb : ∀ p q, (trace ((b p : Matrix n n ℂ) * (b q : Matrix n n ℂ))).re =
      if p = q then 1 else 0) :
    (Matrix.of fun (x : n × n) (p : κ) ↦ (b p : Matrix n n ℂ) x.1 x.2)ᴴ *
      Matrix.of (fun (x : n × n) (p : κ) ↦ (b p : Matrix n n ℂ) x.1 x.2) = 1 := by
  have hH : ∀ p, (b p : Matrix n n ℂ).IsHermitian := fun p ↦ (b p).2
  ext p q
  have htr : ((Matrix.of fun (x : n × n) (p : κ) ↦ (b p : Matrix n n ℂ) x.1 x.2)ᴴ *
      Matrix.of (fun (x : n × n) (p : κ) ↦ (b p : Matrix n n ℂ) x.1 x.2)) p q =
      trace ((b p : Matrix n n ℂ) * (b q : Matrix n n ℂ)) := by
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.trace, Matrix.diag_apply,
      Matrix.conjTranspose_apply, Matrix.of_apply, (hH p).apply]
    exact Finset.sum_comm
  have hreal : (trace ((b p : Matrix n n ℂ) * (b q : Matrix n n ℂ))).im = 0 := by
    have h := Matrix.trace_conjTranspose ((b p : Matrix n n ℂ) * (b q : Matrix n n ℂ))
    rw [Matrix.conjTranspose_mul, (hH p).eq, (hH q).eq, Matrix.trace_mul_comm] at h
    have him := congrArg Complex.im h
    rw [Complex.star_def, Complex.conj_im] at him
    linarith
  rw [htr, Matrix.one_apply]
  refine Complex.ext ?_ ?_
  · rw [hb p q]
    split_ifs <;> simp
  · rw [hreal]
    split_ifs <;> simp

/-- **The matrix of the entries of a basis of the Hermitian matrices orthonormal for `re tr` is a
right inverse of its conjugate transpose**: for a real basis `b` of the Hermitian `n × n`
matrices with `re tr (b p b q) = δ_{pq}`, the complex matrix `E (j, k) p = (b p)_jk` satisfies
`E Eᴴ = 1`: the basis has `n²` elements (`Matrix.hermitianBasis`), so `E` is square
(`Matrix.mul_eq_one_comm_of_card_eq`), and `Eᴴ E = 1` is
`Matrix.conjTranspose_entries_mul_entries_eq_one`. -/
theorem entries_mul_conjTranspose_entries_eq_one {κ : Type*} [Fintype κ] [DecidableEq κ]
    (b : Module.Basis κ ℝ (selfAdjoint (Matrix n n ℂ)))
    (hb : ∀ p q, (trace ((b p : Matrix n n ℂ) * (b q : Matrix n n ℂ))).re =
      if p = q then 1 else 0) :
    Matrix.of (fun (x : n × n) (p : κ) ↦ (b p : Matrix n n ℂ) x.1 x.2) *
      (Matrix.of fun (x : n × n) (p : κ) ↦ (b p : Matrix n n ℂ) x.1 x.2)ᴴ = 1 := by
  have hcard : Fintype.card (n × n) = Fintype.card κ := by
    let _ : LinearOrder n := LinearOrder.lift' (Fintype.equivFin n) (Fintype.equivFin n).injective
    rw [← Module.finrank_eq_card_basis b, Module.finrank_eq_card_basis Matrix.hermitianBasis]
  exact (Matrix.mul_eq_one_comm_of_card_eq (n × n) κ ℂ hcard).2
    (conjTranspose_entries_mul_entries_eq_one (fun p ↦ b p) hb)

end Entries

end Matrix

/-! ### Axiom guards -/

/-- info:
'Matrix.conjTranspose_entries_mul_entries_eq_one' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Matrix.conjTranspose_entries_mul_entries_eq_one

/-- info:
'Matrix.entries_mul_conjTranspose_entries_eq_one' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Matrix.entries_mul_conjTranspose_entries_eq_one
