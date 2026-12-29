/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Data.Matrix.PEquiv
public import Mathlib.Data.Finset.Basic
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose

/-!
# The partial equivalence of a map injective on a finite set; restriction and extension

`PEquiv.ofInjOn f s hf : α ≃. β` is the partial equivalence of a map `f` injective on the finite
set `s`: `a ↦ f a` on `s`, undefined elsewhere. With `π = ofInjOn f s hf`, the matrix
`π.toMatrix : Matrix α β R` is the **extension by zero** along `f` (`(π.toMatrix v) a = v (f a)` on
`s`), and `π.symm.toMatrix` is the **restriction** to the image `f '' s`. The compression
`π.symm.toMatrix * M * π.toMatrix` of a matrix `M` on `α` has the entries of `M` over the image and
vanishes elsewhere (`toMatrix_symm_mul_mul_toMatrix_apply_of_eq_some`,
`toMatrix_symm_mul_mul_toMatrix_apply_of_symm_eq_none_left`, `…_right`); the transport
`π.toMatrix * A * π.symm.toMatrix` of a matrix `A` on `β` has the entries of `A` along `f` on `s`
(`toMatrix_mul_mul_toMatrix_symm_apply_of_eq_some`). A partial equivalence intertwines diagonals
that agree along it (`toMatrix_mul_diagonal_eq`, `diagonal_mul_toMatrix_symm_eq`), so transport and
compression commute with diagonal conjugations (`toMatrix_mul_conj_diagonal_mul_toMatrix_symm`,
`toMatrix_symm_mul_conj_diagonal_mul_toMatrix`). A diagonal reads only the range of `π`
(`toMatrix_mul_diagonal_mul_toMatrix_symm_mul_toMatrix`: `π D (π⁻¹ π) = π D`), and its transport
`π D π⁻¹` is diagonal (`toMatrix_mul_diagonal_mul_toMatrix_symm`).

Searched (pin `d13f23b7`): `PEquiv.toMatrix`, `PEquiv.toMatrix_mul_apply`,
`PEquiv.mul_toMatrix_apply`, `PEquiv.toMatrix_symm`, `PEquiv.ofSet`, `Equiv.toPEquiv`; no partial
equivalence of a map injective on a set.
-/

@[expose] public section

noncomputable section

namespace PEquiv

open Matrix

variable {α β : Type*} [DecidableEq α]

/-- **The partial equivalence of a map injective on a finite set** `s`: `a ↦ f a` on `s`,
undefined off `s`. -/
def ofInjOn (f : α → β) (s : Finset α) (hf : Set.InjOn f s) : α ≃. β where
  toFun a := if a ∈ s then some (f a) else none
  invFun b := haveI := Classical.propDecidable (∃ a ∈ s, f a = b)
    if h : ∃ a ∈ s, f a = b then some h.choose else none
  inv a b := by
    constructor
    · intro h
      split_ifs at h with hb
      obtain ⟨hmem, hfa⟩ := hb.choose_spec
      rw [Option.some_inj] at h
      subst h
      simp [hmem, hfa]
    · intro h
      split_ifs at h with ha
      rw [Option.some_inj] at h
      have hex : ∃ a' ∈ s, f a' = b := ⟨a, ha, h⟩
      simp only [hex, ↓reduceDIte, Option.some_inj]
      exact hf hex.choose_spec.1 ha (hex.choose_spec.2.trans h.symm)

variable {f : α → β} {s : Finset α} {hf : Set.InjOn f s}

theorem ofInjOn_eq_some_iff {a : α} {b : β} : ofInjOn f s hf a = some b ↔ a ∈ s ∧ f a = b := by
  change (if a ∈ s then some (f a) else none) = some b ↔ _
  split_ifs with ha <;> simp [ha]

theorem ofInjOn_symm_eq_some_iff {a : α} {b : β} :
    (ofInjOn f s hf).symm b = some a ↔ a ∈ s ∧ f a = b :=
  (eq_some_iff _).trans ofInjOn_eq_some_iff

theorem ofInjOn_apply_of_mem {a : α} (ha : a ∈ s) : ofInjOn f s hf a = some (f a) :=
  ofInjOn_eq_some_iff.2 ⟨ha, rfl⟩

theorem ofInjOn_apply_of_notMem {a : α} (ha : a ∉ s) : ofInjOn f s hf a = none := by
  change (if a ∈ s then some (f a) else none) = none
  simp [ha]

theorem ofInjOn_symm_apply_of_notMem {b : β} (hb : ∀ a ∈ s, f a ≠ b) :
    (ofInjOn f s hf).symm b = none :=
  Option.eq_none_iff_forall_ne_some.2 fun a h ↦ hb a (ofInjOn_symm_eq_some_iff.1 h).1
    (ofInjOn_symm_eq_some_iff.1 h).2

/-! ### Compressions and transports -/

variable {m m' R : Type*} [DecidableEq m] [Semiring R]

/-- **The compression `π.symm.toMatrix * M * π.toMatrix` has the entries of `M` over the image of
`π`.** -/
theorem toMatrix_symm_mul_mul_toMatrix_apply_of_eq_some [Fintype m'] [DecidableEq m']
    (π : m' ≃. m) (M : Matrix m' m' R) {x y : m'} {a b : m} (hx : π x = some a)
    (hy : π y = some b) : (π.symm.toMatrix * M * π.toMatrix : Matrix m m R) a b = M x y := by
  rw [mul_toMatrix_apply, (eq_some_iff π).2 hy]
  change (π.symm.toMatrix * M : Matrix m m' R) a y = M x y
  rw [toMatrix_mul_apply, (eq_some_iff π).2 hx]

theorem toMatrix_symm_mul_mul_toMatrix_apply_of_symm_eq_none_left [Fintype m'] [DecidableEq m']
    (π : m' ≃. m) (M : Matrix m' m' R) {a : m} (ha : π.symm a = none) (b : m) :
    (π.symm.toMatrix * M * π.toMatrix : Matrix m m R) a b = 0 := by
  rw [Matrix.mul_assoc, toMatrix_mul_apply, ha]

theorem toMatrix_symm_mul_mul_toMatrix_apply_of_symm_eq_none_right [Fintype m'] [DecidableEq m']
    (π : m' ≃. m) (M : Matrix m' m' R) (a : m) {b : m} (hb : π.symm b = none) :
    (π.symm.toMatrix * M * π.toMatrix : Matrix m m R) a b = 0 := by
  rw [mul_toMatrix_apply, hb]

omit [DecidableEq m] in
/-- The row of a matrix times the restriction. -/
theorem mul_toMatrix_symm_apply [Fintype m] [DecidableEq m'] (π : m' ≃. m) (A : Matrix m m R)
    (a : m) (y : m') :
    (A * π.symm.toMatrix : Matrix m m' R) a y = Option.casesOn (π y) 0 (A a) := by
  rw [mul_toMatrix_apply, symm_symm]

/-- **The transport `π.toMatrix * A * π.symm.toMatrix` has the rows of `A * π.symm.toMatrix` along
`π`.** -/
theorem toMatrix_mul_mul_toMatrix_symm_apply_of_eq_some [Fintype m] [DecidableEq m']
    (π : m' ≃. m) (A : Matrix m m R) {x : m'} {a : m} (hx : π x = some a) (y : m') :
    (π.toMatrix * A * π.symm.toMatrix : Matrix m' m' R) x y =
      (A * π.symm.toMatrix : Matrix m m' R) a y := by
  rw [Matrix.mul_assoc, toMatrix_mul_apply, hx]

/-- The columns of the transport `π.toMatrix * A * π.symm.toMatrix` along `π`. -/
theorem toMatrix_mul_mul_toMatrix_symm_apply_of_eq_some_right [Fintype m] [DecidableEq m']
    (π : m' ≃. m) (A : Matrix m m R) (x : m') {y : m'} {b : m} (hy : π y = some b) :
    (π.toMatrix * A * π.symm.toMatrix : Matrix m' m' R) x y =
      (π.toMatrix * A : Matrix m' m R) x b := by
  rw [mul_toMatrix_apply, symm_symm, hy]

section Diagonal

variable {m m' R : Type*} [Fintype m] [Fintype m'] [DecidableEq m] [DecidableEq m'] [Semiring R]

/-- **A partial equivalence intertwines compatible diagonals**: if `d' x = d b` whenever
`π x = some b`, then `π.toMatrix diag(d) = diag(d') π.toMatrix`. -/
theorem toMatrix_mul_diagonal_eq (π : m' ≃. m) {d : m → R} {d' : m' → R}
    (h : ∀ x b, π x = some b → d' x = d b) :
    (π.toMatrix : Matrix m' m R) * diagonal d = diagonal d' * π.toMatrix := by
  ext x b
  rw [mul_diagonal, diagonal_mul, toMatrix_apply]
  split_ifs with hxb
  · rw [one_mul, mul_one, h x b hxb]
  · rw [zero_mul, mul_zero]

/-- `diag(d) π.symm.toMatrix = π.symm.toMatrix diag(d')` for compatible diagonals. -/
theorem diagonal_mul_toMatrix_symm_eq (π : m' ≃. m) {d : m → R} {d' : m' → R}
    (h : ∀ x b, π x = some b → d' x = d b) :
    diagonal d * (π.symm.toMatrix : Matrix m m' R) = π.symm.toMatrix * diagonal d' := by
  ext b x
  rw [diagonal_mul, mul_diagonal, toMatrix_apply]
  split_ifs with hbx
  · rw [one_mul, mul_one, h x b ((eq_some_iff π).1 hbx)]
  · rw [zero_mul, mul_zero]

/-- **A partial equivalence reads a diagonal matrix on its range**: `π D (π⁻¹ π) = π D`. -/
theorem toMatrix_mul_diagonal_mul_toMatrix_symm_mul_toMatrix (π : m' ≃. m) (f : m → R) :
    (π.toMatrix : Matrix m' m R) * (diagonal f * (π.symm.toMatrix * π.toMatrix)) =
      π.toMatrix * diagonal f := by
  ext x b
  rw [← toMatrix_trans, symm_trans_self, mul_diagonal, Matrix.mul_apply]
  rcases hx : π x with - | a
  · simp [toMatrix_apply, hx]
  · rw [Finset.sum_eq_single a]
    · have ha : (π.symm a).isSome := by simp [(eq_some_iff π).2 hx]
      by_cases hab : a = b
      · subst hab
        simp [toMatrix_apply, hx, ofSet_eq_some_iff, ha]
      · simp [toMatrix_apply, hx, hab, Ne.symm hab, ofSet_eq_some_iff]
    · intro c _ hc
      simp [toMatrix_apply, hx, Ne.symm hc]
    · simp

omit [Fintype m'] in
/-- **The conjugate of a diagonal matrix by a partial equivalence is diagonal.** -/
theorem toMatrix_mul_diagonal_mul_toMatrix_symm (π : m' ≃. m) (f : m → R) :
    (π.toMatrix * diagonal f * π.symm.toMatrix : Matrix m' m' R) =
      diagonal fun x ↦ ∑ a, (π.toMatrix : Matrix m' m R) x a * f a := by
  ext x y
  rw [Matrix.mul_apply, PEquiv.toMatrix_symm]
  simp only [mul_diagonal, transpose_apply]
  by_cases hxy : x = y
  · subst hxy
    rw [diagonal_apply_eq]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    simp only [toMatrix_apply]
    split_ifs <;> simp
  · rw [diagonal_apply_ne _ hxy]
    refine Finset.sum_eq_zero fun a _ ↦ ?_
    simp only [toMatrix_apply]
    split_ifs with h₁ h₂
    · exact absurd (π.inj h₁ h₂) hxy
    all_goals simp

variable [StarRing R]

/-- **The transport of a diagonal conjugation** is the conjugation by the compatible diagonal. -/
theorem toMatrix_mul_conj_diagonal_mul_toMatrix_symm (π : m' ≃. m) {d : m → R} {d' : m' → R}
    (h : ∀ x b, π x = some b → d' x = d b) (A : Matrix m m R) :
    (π.toMatrix : Matrix m' m R) * ((diagonal d)ᴴ * A * diagonal d) * π.symm.toMatrix =
      (diagonal d')ᴴ * (π.toMatrix * A * π.symm.toMatrix) * diagonal d' := by
  have e1 : (π.toMatrix : Matrix m' m R) * (diagonal d)ᴴ = (diagonal d')ᴴ * π.toMatrix := by
    rw [diagonal_conjTranspose, diagonal_conjTranspose]
    exact toMatrix_mul_diagonal_eq π fun x b hx ↦ by rw [Pi.star_apply, Pi.star_apply, h x b hx]
  simp only [← Matrix.mul_assoc]
  rw [e1, Matrix.mul_assoc _ (diagonal d), diagonal_mul_toMatrix_symm_eq π h]
  simp only [← Matrix.mul_assoc]

/-- **The compression of a diagonal conjugation** is the conjugation by the compatible
diagonal. -/
theorem toMatrix_symm_mul_conj_diagonal_mul_toMatrix (π : m' ≃. m) {d : m → R} {d' : m' → R}
    (h : ∀ x b, π x = some b → d' x = d b) (A : Matrix m' m' R) :
    (π.symm.toMatrix : Matrix m m' R) * ((diagonal d')ᴴ * A * diagonal d') * π.toMatrix =
      (diagonal d)ᴴ * (π.symm.toMatrix * A * π.toMatrix) * diagonal d := by
  have e1 : (π.symm.toMatrix : Matrix m m' R) * (diagonal d')ᴴ =
      (diagonal d)ᴴ * π.symm.toMatrix := by
    rw [diagonal_conjTranspose, diagonal_conjTranspose]
    exact (diagonal_mul_toMatrix_symm_eq π fun x b hx ↦ by
      rw [Pi.star_apply, Pi.star_apply, h x b hx]).symm
  simp only [← Matrix.mul_assoc]
  rw [e1, Matrix.mul_assoc _ (diagonal d'), ← toMatrix_mul_diagonal_eq π h]
  simp only [← Matrix.mul_assoc]

end Diagonal

end PEquiv
