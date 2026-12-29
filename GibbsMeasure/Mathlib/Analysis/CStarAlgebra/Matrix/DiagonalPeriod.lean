/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.CStarAlgebra.Matrix.DiagonalExp
public import GibbsMeasure.Mathlib.Analysis.CStarAlgebra.Unitary.DetConj
public import GibbsMeasure.Mathlib.LinearAlgebra.Matrix.HermitianCoordinates

/-!
# The one-parameter group of a real diagonal self-adjoint matrix: periods and charges

For a self-adjoint matrix `t₀` that is the diagonal matrix of a real vector `d`:

* `Matrix.coe_expUnitary_smul_of_coe_eq_diagonal`: `exp (i r t₀) = diag (exp (i r d))` for every
  real `r`;
* `Matrix.expUnitary_smul_eq_one_iff_of_coe_eq_diagonal`: **the periods**, `exp (i r t₀) = 1`
  exactly when `r d_k ∈ 2πℤ` for every `k`;
* `Matrix.expUnitary_two_pi_smul_eq_one_of_coe_eq_diagonal`: for an integer vector `d`,
  `exp (2πi t₀) = 1`;

by `Matrix.exp_I_smul_diagonal_ofReal`, `Complex.exp_eq_one_iff` and
`Complex.exp_int_mul_two_pi_mul_I`. The conjugation `F ↦ exp (i r t₀) F exp (i r t₀)⋆`:

* `Matrix.expUnitary_smul_mul_mul_star_apply_of_coe_eq_diagonal`,
  `Matrix.expUnitary_smul_mul_single_mul_star_of_coe_eq_diagonal`: **the charges**: the entry
  `(j, k)` of `exp (i r t₀) F exp (i r t₀)⋆` is `exp (i r (d_j - d_k)) F_jk`, for every matrix
  `F`; the matrix unit `E_jk` is an eigenvector with the eigenvalue `exp (i r (d_j - d_k))`;
* `Matrix.sum_toMatrix_unitaryConjLinear_expUnitary_smul_mul_apply`: in any real basis `b` of the
  Hermitian matrices, the entries of the basis matrices intertwine the matrix `M` of the
  conjugation with the phases of the charges, `∑_p M p q (b p)_jk = exp (i r (d_j - d_k)) (b q)_jk`;
* `Matrix.hermitianCoord_expUnitary_smul_mul_mul_star`,
  `Matrix.toMatrix_hermitianBasis_unitaryConjLinear_expUnitary_smul`: in the Hermitian
  coordinates the conjugation rotates the two coordinates of a pair `(j, k)`, `(k, j)` by the
  angle `r (d_j - d_k)` and fixes the coordinates on the diagonal; its matrix in
  `Matrix.hermitianBasis` has the entries `cos (r (d_j - d_k)) δ_{p q} - sin (r (d_j - d_k))
  δ_{p.swap q}`.

Searched: Mathlib at the pin (`Matrix.exp_diagonal`, `Complex.exp_eq_one_iff`,
`Complex.exp_int_mul_two_pi_mul_I` used; no statement on `selfAdjoint.expUnitary` of a diagonal
matrix); `Matrix.exp_I_smul_diagonal_ofReal` (`Analysis/CStarAlgebra/Matrix/DiagonalExp`),
`selfAdjoint.expUnitary_intCast_mul_two_pi_smul_one`, `selfAdjoint.expUnitary_smul_one_ne_one`
(`Analysis/CStarAlgebra/Exponential`: the generator `1`). For the conjugation: Mathlib at the pin
(`Matrix.diagonal_mul`, `Matrix.mul_diagonal` used); the carrier:
`Matrix.diagonal_mul_single_mul_star` (`LinearAlgebra/Matrix/ConjInvariantForm`: a matrix unit
conjugated by any complex diagonal matrix), `selfAdjoint.unitaryConjLinear`
(`Analysis/CStarAlgebra/Unitary/DetConj`), `selfAdjoint.sum_smul_adjointColour`
(`Analysis/CStarAlgebra/Unitary/AdjointColour`: the reconstruction in an orthonormal basis
intertwines the complexified adjoint representation with the conjugation), `Matrix.hermitianBasis`
(`LinearAlgebra/Matrix/HermitianCoordinates`); no statement on the conjugation by
`selfAdjoint.expUnitary` of a diagonal matrix, on its eigenvalues, or on the Hermitian coordinates
under a conjugation.
-/

@[expose] public section

open Complex
open scoped Matrix.Norms.L2Operator

namespace Matrix

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- **The diagonal matrix of an integer vector has period `2π`**: if the self-adjoint matrix
`t₀` is the diagonal matrix `diag d` of an integer vector `d`, then `exp (2πi t₀) = 1`
(`exp_I_smul_diagonal_ofReal`). It is `expUnitary_smul_eq_one_iff_of_coe_eq_diagonal` at
`r = 2π` and the real vector `(d k : ℝ)`. -/
theorem expUnitary_two_pi_smul_eq_one_of_coe_eq_diagonal {t₀ : selfAdjoint (Matrix n n ℂ)}
    {d : n → ℤ} (ht : (t₀ : Matrix n n ℂ) = diagonal fun k ↦ ((d k : ℝ) : ℂ)) :
    selfAdjoint.expUnitary ((2 * Real.pi) • t₀) = 1 := by
  apply Subtype.ext
  rw [selfAdjoint.expUnitary_coe, selfAdjoint.val_smul, ht]
  have e : (I • ((2 * Real.pi) • diagonal fun k ↦ ((d k : ℝ) : ℂ)) : Matrix n n ℂ) =
      I • diagonal fun k ↦ ((2 * Real.pi * d k : ℝ) : ℂ) := by
    congr 1
    ext i j
    simp only [Matrix.smul_apply, diagonal_apply]
    split_ifs
    · rw [Complex.real_smul]
      push_cast
      ring
    · simp
  rw [e, exp_I_smul_diagonal_ofReal, OneMemClass.coe_one, ← diagonal_one]
  congr 1
  funext k
  have e2 : I * ((2 * Real.pi * d k : ℝ) : ℂ) = (d k : ℂ) * (2 * Real.pi * I) := by
    push_cast
    ring
  rw [e2, Complex.exp_int_mul_two_pi_mul_I]

/-- **The one-parameter group of a real diagonal generator**: if the self-adjoint matrix `t₀` is
the diagonal matrix of a real vector `d`, then `exp (i r t₀) = diag (exp (i r d))` for every real
`r` (`exp_I_smul_diagonal_ofReal`). -/
theorem coe_expUnitary_smul_of_coe_eq_diagonal {t₀ : selfAdjoint (Matrix n n ℂ)} {d : n → ℝ}
    (ht : (t₀ : Matrix n n ℂ) = diagonal fun k ↦ (d k : ℂ)) (r : ℝ) :
    ((selfAdjoint.expUnitary (r • t₀) : unitary (Matrix n n ℂ)) : Matrix n n ℂ) =
      diagonal fun k ↦ Complex.exp (I * ((r * d k : ℝ) : ℂ)) := by
  rw [selfAdjoint.expUnitary_coe, selfAdjoint.val_smul, ht]
  have e : (I • (r • diagonal fun k ↦ (d k : ℂ)) : Matrix n n ℂ) =
      I • diagonal fun k ↦ ((r * d k : ℝ) : ℂ) := by
    congr 1
    ext i j
    simp only [Matrix.smul_apply, diagonal_apply]
    split_ifs
    · rw [Complex.real_smul, Complex.ofReal_mul]
    · simp
  rw [e, exp_I_smul_diagonal_ofReal]

/-- **The periods of the one-parameter group of a real diagonal generator**: if `t₀ = diag d`
for a real vector `d`, then `exp (i r t₀) = 1` exactly when `r d_k ∈ 2πℤ` for every `k`
(`coe_expUnitary_smul_of_coe_eq_diagonal`, `Complex.exp_eq_one_iff`). -/
theorem expUnitary_smul_eq_one_iff_of_coe_eq_diagonal {t₀ : selfAdjoint (Matrix n n ℂ)}
    {d : n → ℝ} (ht : (t₀ : Matrix n n ℂ) = diagonal fun k ↦ (d k : ℂ)) (r : ℝ) :
    selfAdjoint.expUnitary (r • t₀) = 1 ↔ ∀ k, ∃ m : ℤ, r * d k = m * (2 * Real.pi) := by
  constructor
  · intro h k
    have h' := congrArg (fun u : unitary (Matrix n n ℂ) ↦ (u : Matrix n n ℂ) k k) h
    simp only [coe_expUnitary_smul_of_coe_eq_diagonal ht, OneMemClass.coe_one, diagonal_apply_eq,
      one_apply_eq] at h'
    obtain ⟨m, hm⟩ := Complex.exp_eq_one_iff.1 h'
    refine ⟨m, ?_⟩
    have h2 := congrArg Complex.im hm
    simpa using h2
  · intro h
    apply Subtype.ext
    rw [coe_expUnitary_smul_of_coe_eq_diagonal ht, OneMemClass.coe_one, ← diagonal_one]
    congr 1
    funext k
    obtain ⟨m, hm⟩ := h k
    have e2 : I * ((r * d k : ℝ) : ℂ) = (m : ℂ) * (2 * Real.pi * I) := by
      rw [hm]
      push_cast
      ring
    rw [e2, Complex.exp_int_mul_two_pi_mul_I]

/-! ### The charges: the conjugation by the one-parameter group on the entries -/

/-- **Conjugation by the one-parameter group of a real diagonal generator multiplies the entries
by the phases of the charges**: if the self-adjoint matrix `t₀` is the diagonal matrix of a real
vector `d`, then for every matrix `F` and every real `r` the entry `(j, k)` of
`exp (i r t₀) F exp (i r t₀)⋆` is `exp (i r (d_j - d_k)) F_jk`
(`coe_expUnitary_smul_of_coe_eq_diagonal`). The differences `d_j - d_k` are the eigenvalues of
`ad t₀`, the charges of the entries. -/
theorem expUnitary_smul_mul_mul_star_apply_of_coe_eq_diagonal {t₀ : selfAdjoint (Matrix n n ℂ)}
    {d : n → ℝ} (ht : (t₀ : Matrix n n ℂ) = diagonal fun k ↦ (d k : ℂ)) (r : ℝ)
    (F : Matrix n n ℂ) (j k : n) :
    (((selfAdjoint.expUnitary (r • t₀) : unitary (Matrix n n ℂ)) : Matrix n n ℂ) * F *
      star ((selfAdjoint.expUnitary (r • t₀) : unitary (Matrix n n ℂ)) : Matrix n n ℂ)) j k =
      Complex.exp (I * ((r * (d j - d k) : ℝ) : ℂ)) * F j k := by
  have e : star (Complex.exp (I * ((r * d k : ℝ) : ℂ))) =
      Complex.exp (-I * ((r * d k : ℝ) : ℂ)) := by
    rw [Complex.star_def, ← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal]
  have e' : I * ((r * (d j - d k) : ℝ) : ℂ) =
      I * ((r * d j : ℝ) : ℂ) + -I * ((r * d k : ℝ) : ℂ) := by
    push_cast
    ring
  rw [coe_expUnitary_smul_of_coe_eq_diagonal ht, star_eq_conjTranspose, diagonal_conjTranspose,
    mul_diagonal, diagonal_mul, e', Complex.exp_add]
  change _ * _ * star (Complex.exp (I * ((r * d k : ℝ) : ℂ))) = _
  rw [e]
  ring

/-- **The matrix units are eigenvectors of the conjugation by the one-parameter group of a real
diagonal generator**: if `t₀` is the diagonal matrix of a real vector `d`, then
`exp (i r t₀) E_jk exp (i r t₀)⋆ = exp (i r (d_j - d_k)) E_jk`, the charge of `E_jk` being
`d_j - d_k` (`expUnitary_smul_mul_mul_star_apply_of_coe_eq_diagonal`). -/
theorem expUnitary_smul_mul_single_mul_star_of_coe_eq_diagonal {t₀ : selfAdjoint (Matrix n n ℂ)}
    {d : n → ℝ} (ht : (t₀ : Matrix n n ℂ) = diagonal fun k ↦ (d k : ℂ)) (r : ℝ) (j k : n)
    (c : ℂ) :
    ((selfAdjoint.expUnitary (r • t₀) : unitary (Matrix n n ℂ)) : Matrix n n ℂ) * single j k c *
      star ((selfAdjoint.expUnitary (r • t₀) : unitary (Matrix n n ℂ)) : Matrix n n ℂ) =
      single j k (Complex.exp (I * ((r * (d j - d k) : ℝ) : ℂ)) * c) := by
  ext a b
  rw [expUnitary_smul_mul_mul_star_apply_of_coe_eq_diagonal ht, single_apply, single_apply]
  split_ifs with h
  · obtain ⟨rfl, rfl⟩ := h
    rfl
  · rw [mul_zero]

/-- **The charge sectors of the conjugation by the one-parameter group of a real diagonal
generator, in any basis**: for a real basis `b` of the Hermitian matrices and `t₀` the diagonal
matrix of a real vector `d`, the entries of the basis matrices intertwine the matrix `M` of
`F ↦ exp (i r t₀) F exp (i r t₀)⋆` in the basis `b` with the phases of the charges:
`∑_p M p q (b p)_jk = exp (i r (d_j - d_k)) (b q)_jk`. With `E` the complex matrix of the entries,
`E (j, k) p = (b p)_jk`, this is `E M = diag (exp (i r (d_j - d_k))) E`: in the coordinates of
the entries the conjugation is diagonal, the entry `(j, k)` carrying the charge `d_j - d_k`
(`Module.Basis.sum_repr`, `expUnitary_smul_mul_mul_star_apply_of_coe_eq_diagonal`). -/
theorem sum_toMatrix_unitaryConjLinear_expUnitary_smul_mul_apply {κ : Type*} [Fintype κ]
    [DecidableEq κ] (b : Module.Basis κ ℝ (selfAdjoint (Matrix n n ℂ)))
    {t₀ : selfAdjoint (Matrix n n ℂ)} {d : n → ℝ}
    (ht : (t₀ : Matrix n n ℂ) = diagonal fun k ↦ (d k : ℂ)) (r : ℝ) (q : κ) (j k : n) :
    ∑ p, ((LinearMap.toMatrix b b
        (selfAdjoint.unitaryConjLinear (selfAdjoint.expUnitary (r • t₀))) p q : ℝ) : ℂ) *
        (b p : Matrix n n ℂ) j k =
      Complex.exp (I * ((r * (d j - d k) : ℝ) : ℂ)) * (b q : Matrix n n ℂ) j k := by
  have h := congrArg (fun z : selfAdjoint (Matrix n n ℂ) ↦ (z : Matrix n n ℂ) j k)
    (b.sum_repr (selfAdjoint.unitaryConjLinear (selfAdjoint.expUnitary (r • t₀)) (b q)))
  simp only [AddSubmonoidClass.coe_finsetSum, selfAdjoint.val_smul, Matrix.sum_apply,
    Matrix.smul_apply, Complex.real_smul, selfAdjoint.coe_unitaryConjLinear_apply] at h
  rw [expUnitary_smul_mul_mul_star_apply_of_coe_eq_diagonal ht] at h
  rw [← h]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [LinearMap.toMatrix_apply]

end Matrix

/-! ### The Hermitian coordinates under the conjugation -/

namespace Matrix

variable {n : Type*} [Fintype n] [LinearOrder n]

/-- **The Hermitian coordinates under the conjugation by the one-parameter group of a real
diagonal generator**: if `t₀` is the diagonal matrix of a real vector `d`, then for every
matrix `F` the coordinate of `exp (i r t₀) F exp (i r t₀)⋆` at the pair `p = (j, k)` is
`cos (r (d_j - d_k)) c_p(F) - sin (r (d_j - d_k)) c_{p.swap}(F)`: the two coordinates of a pair
and its swap are rotated by the angle `r (d_j - d_k)`, the charge of the pair times `r`, and the
coordinates on the diagonal are fixed
(`expUnitary_smul_mul_mul_star_apply_of_coe_eq_diagonal`). -/
theorem hermitianCoord_expUnitary_smul_mul_mul_star {t₀ : selfAdjoint (Matrix n n ℂ)}
    {d : n → ℝ} (ht : (t₀ : Matrix n n ℂ) = diagonal fun k ↦ (d k : ℂ)) (r : ℝ) (p : n × n)
    (F : Matrix n n ℂ) :
    hermitianCoord p
        (((selfAdjoint.expUnitary (r • t₀) : unitary (Matrix n n ℂ)) : Matrix n n ℂ) * F *
          star ((selfAdjoint.expUnitary (r • t₀) : unitary (Matrix n n ℂ)) : Matrix n n ℂ)) =
      Real.cos (r * (d p.1 - d p.2)) * hermitianCoord p F -
        Real.sin (r * (d p.1 - d p.2)) * hermitianCoord p.swap F := by
  obtain ⟨a, b⟩ := p
  have hre : ∀ (x : ℝ) (z : ℂ), (Complex.exp (I * (x : ℂ)) * z).re =
      Real.cos x * z.re - Real.sin x * z.im := fun x z ↦ by
    rw [mul_comm I, Complex.mul_re, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
  have him : ∀ (x : ℝ) (z : ℂ), (Complex.exp (I * (x : ℂ)) * z).im =
      Real.cos x * z.im + Real.sin x * z.re := fun x z ↦ by
    rw [mul_comm I, Complex.mul_im, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
  have hab := expUnitary_smul_mul_mul_star_apply_of_coe_eq_diagonal ht r F a b
  have hba := expUnitary_smul_mul_mul_star_apply_of_coe_eq_diagonal ht r F b a
  have e : r * (d b - d a) = -(r * (d a - d b)) := by ring
  simp only [hermitianCoord_apply, Prod.swap_prod_mk]
  rcases lt_trichotomy a b with h | rfl | h
  · rw [ite_eq_right h.ne, ite_eq_left h, ite_eq_right h.ne, ite_eq_left h, ite_eq_right h.ne',
      ite_eq_right (not_lt.2 h.le), hab, hre]
    ring
  · rw [ite_eq_left (Eq.refl a), ite_eq_left (Eq.refl a), hab, hre, sub_self, mul_zero,
      Real.cos_zero, Real.sin_zero]
    ring
  · rw [ite_eq_right h.ne', ite_eq_right (not_lt.2 h.le), ite_eq_right h.ne',
      ite_eq_right (not_lt.2 h.le), ite_eq_right h.ne, ite_eq_left h, hba, him, e, Real.cos_neg,
      Real.sin_neg]
    ring

/-- **The matrix, in the basis of the Hermitian coordinates, of the conjugation by the
one-parameter group of a real diagonal generator**: if `t₀` is the diagonal matrix of a real
vector `d`, the matrix of `F ↦ exp (i r t₀) F exp (i r t₀)⋆` in `hermitianBasis` has the entry
`cos (r (d_j - d_k)) δ_{p q} - sin (r (d_j - d_k)) δ_{p.swap q}` at `p = (j, k)` and `q`: it is
block diagonal over the unordered pairs `{j, k}`, with the rotation by the angle `r (d_j - d_k)`
in the plane of the coordinates `(j, k)` and `(k, j)` and the entry `1` at the diagonal pairs
(`hermitianCoord_expUnitary_smul_mul_mul_star`). -/
theorem toMatrix_hermitianBasis_unitaryConjLinear_expUnitary_smul
    {t₀ : selfAdjoint (Matrix n n ℂ)} {d : n → ℝ}
    (ht : (t₀ : Matrix n n ℂ) = diagonal fun k ↦ (d k : ℂ)) (r : ℝ) (p q : n × n) :
    LinearMap.toMatrix hermitianBasis hermitianBasis
        (selfAdjoint.unitaryConjLinear (selfAdjoint.expUnitary (r • t₀))) p q =
      Real.cos (r * (d p.1 - d p.2)) * (if p = q then 1 else 0) -
        Real.sin (r * (d p.1 - d p.2)) * (if p.swap = q then 1 else 0) := by
  have hc : ∀ p' : n × n, hermitianCoord p' (hermitianBasis q : Matrix n n ℂ) =
      if p' = q then 1 else 0 := fun p' ↦ by
    rw [← hermitianBasis_repr_apply, Module.Basis.repr_self, Finsupp.single_apply]
    exact if_congr eq_comm rfl rfl
  rw [LinearMap.toMatrix_apply, hermitianBasis_repr_apply,
    selfAdjoint.coe_unitaryConjLinear_apply, hermitianCoord_expUnitary_smul_mul_mul_star ht, hc,
    hc]

end Matrix

/-! ### Axiom guards -/

/-- info:
'Matrix.expUnitary_two_pi_smul_eq_one_of_coe_eq_diagonal' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Matrix.expUnitary_two_pi_smul_eq_one_of_coe_eq_diagonal

/-- info:
'Matrix.coe_expUnitary_smul_of_coe_eq_diagonal' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Matrix.coe_expUnitary_smul_of_coe_eq_diagonal

/-- info:
'Matrix.expUnitary_smul_eq_one_iff_of_coe_eq_diagonal' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Matrix.expUnitary_smul_eq_one_iff_of_coe_eq_diagonal

/-- info:
'Matrix.expUnitary_smul_mul_mul_star_apply_of_coe_eq_diagonal' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Matrix.expUnitary_smul_mul_mul_star_apply_of_coe_eq_diagonal

/-- info:
'Matrix.expUnitary_smul_mul_single_mul_star_of_coe_eq_diagonal' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Matrix.expUnitary_smul_mul_single_mul_star_of_coe_eq_diagonal

/-- info:
'Matrix.sum_toMatrix_unitaryConjLinear_expUnitary_smul_mul_apply' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Matrix.sum_toMatrix_unitaryConjLinear_expUnitary_smul_mul_apply

/-- info:
'Matrix.hermitianCoord_expUnitary_smul_mul_mul_star' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Matrix.hermitianCoord_expUnitary_smul_mul_mul_star

/-- info:
'Matrix.toMatrix_hermitianBasis_unitaryConjLinear_expUnitary_smul' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Matrix.toMatrix_hermitianBasis_unitaryConjLinear_expUnitary_smul
