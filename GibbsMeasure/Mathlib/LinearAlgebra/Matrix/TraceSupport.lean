/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Topology.Instances.Matrix
public import Mathlib.Topology.Algebra.InfiniteSum.Constructions
public import Mathlib.Topology.Algebra.InfiniteSum.Ring

/-!
# Products, series and traces restricted along an injection

The finite-row comparison of two matrices on different index types through a common finite index
set `T` with injections `e : T → m`, `e' : T → m'`: restriction along `e` is `A.submatrix e e`.

* `Matrix.submatrix_mul_of_row_support`, `Matrix.submatrix_mul_of_col_support`: if the rows of
  `A` at `e(T)` (or the columns of `B` at `g(V)`) vanish off the range of an injection `f`, then
  `(A B)|_{e × g} = A|_{e × f} B|_{f × g}`. Mathlib's `Matrix.submatrix_mul` is the case of a
  bijective `f`.
* `Matrix.submatrix_list_prod_of_row_support`: the same for a list product whose factors have
  their rows at `f(U)` in `f(U)`.
* `Matrix.submatrix_tsum_of_support`: a series of matrices supported on `f(U) × f(U)` restricts
  termwise (the two series converge together); `Matrix.tsum_units_conj`: conjugation by a unit
  commutes with series.
* `Matrix.trace_mul_eq_sum_of_support`: if the entries of `G` vanish outside `S × S`, then
  `tr (G W) = ∑_{a, b ∈ S} G a b W b a`.
* `Matrix.trace_mul_eq_trace_submatrix`: if `G` is supported on `e(T) × e(T)`,
  `tr (G W) = tr (G|_e W|_e)`.
* `Matrix.trace_mul_eq_of_submatrix`: two traces `tr (G W)`, `tr (G' W')` on different index types
  agree when `G`, `G'` are supported on `e(T)`, `e'(T)` and the restrictions are conjugates
  `V K V⁻¹`, `V O V⁻¹` and `V' K V'⁻¹`, `V' O V'⁻¹` of one pair `K`, `O` (the conjugations, e.g.
  the antiperiodic signs of two tori, cancel in the trace).

Searched (pin `d13f23b7`): `Mathlib/LinearAlgebra/Matrix/Trace.lean` (`trace_mul_comm`,
`trace_units_conj`), `Mathlib/Data/Matrix/Mul.lean` (`submatrix_mul` for bijective reindexing),
`Mathlib/Topology/Instances/Matrix.lean` (series of transposes only); no product, series or trace
restricted through a support.
-/

@[expose] public section

open Finset Function

namespace Matrix

variable {l m m' n o p T U R : Type*}

section Product

variable [Fintype n] [Fintype U] [NonUnitalNonAssocSemiring R]

/-- **A product restricted through the row support of its left factor**: if the rows of `A` at
`e(l)` vanish off the range of the injection `f`, `(A B)|_{e × g} = A|_{e × f} B|_{f × g}`. -/
theorem submatrix_mul_of_row_support (A : Matrix m n R) (B : Matrix n p R) {e : l → m}
    {f : U → n} (g : o → p) (hf : Injective f) (hA : ∀ t j, A (e t) j ≠ 0 → j ∈ Set.range f) :
    (A * B).submatrix e g = A.submatrix e f * B.submatrix f g := by
  ext t v
  simp only [submatrix_apply, Matrix.mul_apply]
  refine (Fintype.sum_of_injective f hf _ _ (fun j hj ↦ ?_) fun _ ↦ rfl).symm
  by_contra h
  exact hj (hA t j (left_ne_zero_of_mul h))

/-- **A product restricted through the column support of its right factor**: if the columns of
`B` at `g(o)` vanish off the range of the injection `f`,
`(A B)|_{e × g} = A|_{e × f} B|_{f × g}`. -/
theorem submatrix_mul_of_col_support (A : Matrix m n R) (B : Matrix n p R) (e : l → m)
    {f : U → n} {g : o → p} (hf : Injective f) (hB : ∀ j v, B j (g v) ≠ 0 → j ∈ Set.range f) :
    (A * B).submatrix e g = A.submatrix e f * B.submatrix f g := by
  ext t v
  simp only [submatrix_apply, Matrix.mul_apply]
  refine (Fintype.sum_of_injective f hf _ _ (fun j hj ↦ ?_) fun _ ↦ rfl).symm
  by_contra h
  exact hj (hB j v (right_ne_zero_of_mul h))

/-- **A list product restricted along an injection** through the row supports of its factors: if
the rows of every factor at `f(U)` lie in `f(U)`, `(∏ Aᵢ)|_f = ∏ Aᵢ|_f`. -/
theorem submatrix_list_prod_of_row_support {R : Type*} [Semiring R] [DecidableEq n]
    [DecidableEq U] {f : U → n} (hf : Injective f) (l : List (Matrix n n R))
    (hl : ∀ A ∈ l, ∀ t j, A (f t) j ≠ 0 → j ∈ Set.range f) :
    l.prod.submatrix f f = (l.map (·.submatrix f f)).prod := by
  induction l with
  | nil => simp [submatrix_one f hf]
  | cons A l ih =>
    rw [List.prod_cons, submatrix_mul_of_row_support A _ f hf (hl A List.mem_cons_self),
      ih fun B hB ↦ hl B (List.mem_cons_of_mem A hB), List.map_cons, List.prod_cons]

end Product

section Series

variable {α : Type*}

/-- **A series restricted along an injection through its support**: if every term is supported on
`f(U) × f(U)`, `(∑' a, F a)|_f = ∑' a, (F a)|_f` (the series converge together). -/
theorem submatrix_tsum_of_support [TopologicalSpace R] [AddCommMonoid R] [T2Space R]
    {F : α → Matrix m m R} {f : U → m}
    (hF : ∀ a i j, F a i j ≠ 0 → i ∈ Set.range f ∧ j ∈ Set.range f) :
    (∑' a, F a).submatrix f f = ∑' a, (F a).submatrix f f := by
  have hent : ∀ i j, (∀ a, F a i j = 0) ∨ ∃ t t', i = f t ∧ j = f t' := by
    intro i j
    by_cases h : ∀ a, F a i j = 0
    · exact Or.inl h
    · push Not at h
      obtain ⟨a, ha⟩ := h
      obtain ⟨⟨t, rfl⟩, ⟨t', rfl⟩⟩ := hF a i j ha
      exact Or.inr ⟨t, t', rfl, rfl⟩
  have hs : Summable F ↔ Summable fun a ↦ (F a).submatrix f f := by
    change Summable (fun a i j ↦ F a i j : α → m → m → R) ↔
      Summable (fun a t t' ↦ F a (f t) (f t') : α → U → U → R)
    simp only [Pi.summable]
    refine ⟨fun h t t' ↦ h (f t) (f t'), fun h i j ↦ ?_⟩
    rcases hent i j with h0 | ⟨t, t', rfl, rfl⟩
    · simp only [h0]; exact summable_zero
    · exact h t t'
  by_cases hF' : Summable F
  · have h1 : Summable (fun a i j ↦ F a i j : α → m → m → R) := hF'
    have h2 : Summable (fun a t t' ↦ F a (f t) (f t') : α → U → U → R) := hs.1 hF'
    ext t t'
    change (∑' a, (fun i j ↦ F a i j : m → m → R)) (f t) (f t') =
      (∑' a, (fun t t' ↦ F a (f t) (f t') : U → U → R)) t t'
    rw [Pi.tsum_apply h1, Pi.tsum_apply (Pi.summable.1 h1 (f t)), Pi.tsum_apply h2,
      Pi.tsum_apply (Pi.summable.1 h2 t)]
  · rw [tsum_eq_zero_of_not_summable hF', tsum_eq_zero_of_not_summable (hs.not.1 hF')]
    rfl

/-- **Conjugation commutes with series** of square matrices (the series converge together). -/
theorem tsum_units_conj [Fintype T] [DecidableEq T] [Ring R] [TopologicalSpace R]
    [IsTopologicalRing R] [T2Space R] (D : (Matrix T T R)ˣ) (K : α → Matrix T T R) :
    ∑' a, (D : Matrix T T R) * K a * (↑D⁻¹ : Matrix T T R) =
      (D : Matrix T T R) * (∑' a, K a) * (↑D⁻¹ : Matrix T T R) := by
  by_cases hK : Summable K
  · rw [Summable.tsum_mul_right _ (hK.mul_left _), Summable.tsum_mul_left _ hK]
  · have h : ¬ Summable fun a ↦ (D : Matrix T T R) * K a * (↑D⁻¹ : Matrix T T R) := fun h ↦
      hK (((h.mul_left (↑D⁻¹ : Matrix T T R)).mul_right (D : Matrix T T R)).congr fun a ↦ by
        simp only [Matrix.mul_assoc, Units.inv_mul, Matrix.mul_one, Units.inv_mul_cancel_left])
    rw [tsum_eq_zero_of_not_summable h, tsum_eq_zero_of_not_summable hK, Matrix.mul_zero,
      Matrix.zero_mul]

end Series

section Trace

variable [Fintype m] [Fintype m'] [CommSemiring R]

/-- **The trace of a product with a factor supported on `S × S`.** -/
theorem trace_mul_eq_sum_of_support (G W : Matrix m m R) (S : Finset m)
    (hG : ∀ a b, G a b ≠ 0 → a ∈ S ∧ b ∈ S) :
    (G * W).trace = ∑ a ∈ S, ∑ b ∈ S, G a b * W b a := by
  simp only [trace, diag, Matrix.mul_apply]
  rw [← sum_subset (subset_univ S) fun a _ ha ↦ sum_eq_zero fun b _ ↦ ?_]
  · refine sum_congr rfl fun a _ ↦ (sum_subset (subset_univ S) fun b _ hb ↦ ?_).symm
    by_contra h
    exact hb (hG a b (left_ne_zero_of_mul h)).2
  · by_contra h
    exact ha (hG a b (left_ne_zero_of_mul h)).1

variable [Fintype T]

/-- **The trace of a product with a factor supported on `e(T) × e(T)`** is the trace of the
product of the restrictions along `e`. -/
theorem trace_mul_eq_trace_submatrix (G W : Matrix m m R) {e : T → m} (he : Injective e)
    (hG : ∀ a b, G a b ≠ 0 → a ∈ Set.range e ∧ b ∈ Set.range e) :
    (G * W).trace = (G.submatrix e e * W.submatrix e e).trace := by
  rw [← submatrix_mul_of_row_support G W e he fun t j h ↦ (hG _ j h).2]
  simp only [trace, diag, submatrix_apply]
  refine (Fintype.sum_of_injective e he _ _ (fun a ha ↦ ?_) fun _ ↦ rfl).symm
  simp only [Matrix.mul_apply]
  refine sum_eq_zero fun b _ ↦ ?_
  by_contra h
  exact ha (hG a b (left_ne_zero_of_mul h)).1

/-- **Traces along two injections of one finite index set**: if `G`, `G'` are supported on
`e(T) × e(T)`, `e'(T) × e'(T)` and their restrictions and those of `W`, `W'` are the conjugates
`V K V⁻¹`, `V O V⁻¹` and `V' K V'⁻¹`, `V' O V'⁻¹` of one pair `K`, `O`, then
`tr (G W) = tr (G' W')` (both are `tr (K O)`). -/
theorem trace_mul_eq_of_submatrix [DecidableEq T] {e : T → m} {e' : T → m'} (he : Injective e)
    (he' : Injective e') {G W : Matrix m m R} {G' W' : Matrix m' m' R} {K O : Matrix T T R}
    (V V' : (Matrix T T R)ˣ)
    (hG : ∀ a b, G a b ≠ 0 → a ∈ Set.range e ∧ b ∈ Set.range e)
    (hG' : ∀ a b, G' a b ≠ 0 → a ∈ Set.range e' ∧ b ∈ Set.range e')
    (hK : G.submatrix e e = (V : Matrix T T R) * K * (↑V⁻¹ : Matrix T T R))
    (hO : W.submatrix e e = (V : Matrix T T R) * O * (↑V⁻¹ : Matrix T T R))
    (hK' : G'.submatrix e' e' = (V' : Matrix T T R) * K * (↑V'⁻¹ : Matrix T T R))
    (hO' : W'.submatrix e' e' = (V' : Matrix T T R) * O * (↑V'⁻¹ : Matrix T T R)) :
    (G * W).trace = (G' * W').trace := by
  have key : ∀ X : (Matrix T T R)ˣ, ((X : Matrix T T R) * K * (↑X⁻¹ : Matrix T T R) *
      ((X : Matrix T T R) * O * (↑X⁻¹ : Matrix T T R))).trace = (K * O).trace := fun X ↦ by
    rw [show (X : Matrix T T R) * K * (↑X⁻¹ : Matrix T T R) *
        ((X : Matrix T T R) * O * (↑X⁻¹ : Matrix T T R)) =
          (X : Matrix T T R) * (K * O) * (↑X⁻¹ : Matrix T T R) by
      simp only [Matrix.mul_assoc, Units.inv_mul_cancel_left], trace_units_conj]
  rw [trace_mul_eq_trace_submatrix G W he hG, trace_mul_eq_trace_submatrix G' W' he' hG', hK, hO,
    hK', hO', key, key]

end Trace

end Matrix
