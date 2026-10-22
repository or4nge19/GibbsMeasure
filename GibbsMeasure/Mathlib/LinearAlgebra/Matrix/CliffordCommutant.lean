/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Data.Matrix.Basis
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.Algebra.Algebra.Subalgebra.Centralizer

/-!
# The commutant of a Clifford family of full dimension is scalar

Let `γ₀, …, γ_{n-1}` be square matrices over a field `K` with `2 ≠ 0` satisfying the Clifford
relations `γᵢ² = 1`, `γᵢγⱼ = -γⱼγᵢ` (`i ≠ j`), with `n` even and `(card s)² = 2ⁿ` (the Dirac
matrices `γ₁, γ₂, γ₃, γ₅` on `ℂ⁴`). Then a matrix commuting with every `γᵢ` is scalar
(`Matrix.mem_range_scalar_of_commute_clifford`).

The proof is by trace orthogonality. Conjugation by `γⱼ` multiplies a word in the `γ`'s by
`(-1)^{#letters ≠ j}` (`Matrix.mul_cliffordWord_mul`), so the trace of a word vanishes unless every
letter occurs an even number of times (`Matrix.trace_cliffordWord_eq_zero`, using that `n` is
even). The ordered monomials `γ_I` (`I ⊆ Fin n`) are therefore orthogonal for
`(X, Y) ↦ tr(X Yʳ)`, `Yʳ` the reversed word, with `γ_I γ_Iʳ = 1`; they are linearly independent
(`Matrix.linearIndependent_cliffordMonomial`), hence span all matrices by dimension, and a matrix
commuting with them is central.

Searched (pin `d13f23b7`): `Mathlib/LinearAlgebra/CliffordAlgebra/*` (no matrix representations
or commutants), `Data/Matrix/Basis.lean` (`mem_range_scalar_of_commute_single`, used here),
`rg "commute.*clifford|Clifford.*scalar"`: nothing.

## References

* RNM1 (*Relevant extraction and contraction of local interactions*), proof of
  Proposition 3.1 (`prop:rg-scalar-counterterms`): the commutant of `γ₁, γ₂, γ₃, γ₅` is scalar.
-/

@[expose] public section

open Finset

namespace Matrix

variable {K s : Type*} [Field K] [Fintype s] [DecidableEq s] {n : ℕ}

/-- The product `γ_{w₀} γ_{w₁} ⋯` of a word `w` in a family of matrices. -/
def cliffordWord (γ : Fin n → Matrix s s K) (w : List (Fin n)) : Matrix s s K :=
  (w.map γ).prod

/-- The ordered monomial `γ_I = ∏_{i ∈ I} γᵢ`, the indices in increasing order. -/
def cliffordMonomial (γ : Fin n → Matrix s s K) (I : Finset (Fin n)) : Matrix s s K :=
  cliffordWord γ (I.sort (· ≤ ·))

variable {γ : Fin n → Matrix s s K} (hsq : ∀ i, γ i * γ i = 1)
  (hanti : ∀ i j, i ≠ j → γ i * γ j = -(γ j * γ i))

include hsq hanti in
/-- **Conjugation of a word by a generator**: `γⱼ w γⱼ = (-1)^{#letters ≠ j} w`. -/
theorem mul_cliffordWord_mul (j : Fin n) (w : List (Fin n)) :
    γ j * cliffordWord γ w * γ j = (-1) ^ w.countP (· ≠ j) • cliffordWord γ w := by
  induction w with
  | nil => simp [cliffordWord, hsq]
  | cons a w ih =>
    simp only [cliffordWord, List.map_cons, List.prod_cons] at ih ⊢
    set P := (w.map γ).prod
    by_cases ha : a = j
    · subst ha
      rw [List.countP_cons_of_neg (by simp)]
      calc γ a * (γ a * P) * γ a = γ a * (γ a * P * γ a) := by simp only [mul_assoc]
        _ = _ := by rw [ih, mul_smul_comm]
    · rw [List.countP_cons_of_pos (by simpa using ha), pow_succ]
      calc γ j * (γ a * P) * γ j = (γ j * γ a) * (P * γ j) := by simp only [mul_assoc]
        _ = -(γ a * (γ j * P * γ j)) := by
          rw [hanti j a (Ne.symm ha)]
          simp only [neg_mul, mul_assoc]
        _ = _ := by rw [ih, mul_smul_comm, ← neg_smul, mul_neg_one]

include hsq hanti in
/-- **The trace of a word vanishes** if, for some generator `j`, an odd number of its letters
differ from `j`. -/
theorem trace_cliffordWord_eq_zero (h2 : (2 : K) ≠ 0) (j : Fin n) (w : List (Fin n))
    (hj : Odd (w.countP (· ≠ j))) : trace (cliffordWord γ w) = 0 := by
  have h := congrArg trace (mul_cliffordWord_mul hsq hanti j w)
  rw [hj.neg_one_pow, neg_one_smul, trace_neg, mul_assoc, trace_mul_comm, mul_assoc, hsq,
    mul_one] at h
  have h' : (2 : K) * trace (cliffordWord γ w) = 0 := by rw [two_mul]; nth_rw 1 [h]; ring
  exact (mul_eq_zero.1 h').resolve_left h2

theorem cliffordWord_append (w w' : List (Fin n)) :
    cliffordWord γ (w ++ w') = cliffordWord γ w * cliffordWord γ w' := by
  simp [cliffordWord, List.map_append, List.prod_append]

include hsq in
/-- A word times its reverse is one. -/
theorem cliffordWord_mul_cliffordWord_reverse (w : List (Fin n)) :
    cliffordWord γ w * cliffordWord γ w.reverse = 1 := by
  induction w with
  | nil => simp [cliffordWord]
  | cons a w ih =>
    rw [List.reverse_cons, cliffordWord_append]
    simp only [cliffordWord, List.map_cons, List.prod_cons, List.map_nil, List.prod_nil,
      mul_one] at ih ⊢
    calc γ a * (w.map γ).prod * ((w.reverse.map γ).prod * γ a)
        = γ a * ((w.map γ).prod * (w.reverse.map γ).prod) * γ a := by simp only [mul_assoc]
      _ = 1 := by rw [ih, mul_one, hsq]

theorem countP_ne_sort (I : Finset (Fin n)) (j : Fin n) :
    (I.sort (· ≤ ·)).countP (· ≠ j) = (I.erase j).card := by
  rw [← Multiset.coe_countP, Finset.sort_eq, Multiset.countP_eq_card_filter,
    ← Finset.filter_val, Finset.card_val, Finset.filter_ne']

/-- **Two distinct monomials have a generator** for which the word `I (rev J)` has an odd number
of other letters, when the number of generators is even. -/
theorem exists_odd_countP_ne (hn : Even n) {I J : Finset (Fin n)} (hIJ : I ≠ J) :
    ∃ j, Odd ((I.sort (· ≤ ·) ++ (J.sort (· ≤ ·)).reverse).countP (· ≠ j)) := by
  simp only [List.countP_append, List.countP_reverse, countP_ne_sort, Nat.odd_iff]
  have hcard (K' : Finset (Fin n)) (j : Fin n) :
      (K'.erase j).card + (if j ∈ K' then 1 else 0) = K'.card := by
    split_ifs with h
    · exact Finset.card_erase_add_one h
    · rw [Finset.erase_eq_of_notMem h, add_zero]
  by_cases ht : (I.card + J.card) % 2 = 0
  · obtain ⟨j, hj⟩ : ∃ j, (j ∈ I ∧ j ∉ J) ∨ (j ∉ I ∧ j ∈ J) := by
      by_contra h
      push Not at h
      exact hIJ (Finset.ext fun j ↦ ⟨fun hI ↦ (h j).1 hI, fun hJ ↦ by
        by_contra hI; exact (h j).2 hI hJ⟩)
    refine ⟨j, ?_⟩
    have h1 := hcard I j
    have h2 := hcard J j
    rcases hj with ⟨hI, hJ⟩ | ⟨hI, hJ⟩ <;> simp only [hI, hJ, ite_true, ite_false] at h1 h2 <;>
      omega
  · obtain ⟨j, hj⟩ : ∃ j, (j ∈ I ↔ j ∈ J) := by
      by_contra h
      push Not at h
      have hsum : I.card + J.card = n := by
        have hI : I.card = ∑ j, if j ∈ I then 1 else 0 := by simp
        have hJ : J.card = ∑ j, if j ∈ J then 1 else 0 := by simp
        have h1 (j : Fin n) : ((if j ∈ I then 1 else 0) + if j ∈ J then 1 else 0 : ℕ) = 1 := by
          rcases h j with ⟨hI', hJ'⟩ | ⟨hI', hJ'⟩ <;> simp [hI', hJ']
        rw [hI, hJ, ← Finset.sum_add_distrib, Finset.sum_congr rfl fun j _ ↦ h1 j]
        simp
      obtain ⟨m, hm⟩ := hn
      omega
    refine ⟨j, ?_⟩
    have h1 := hcard I j
    have h2 := hcard J j
    by_cases hI : j ∈ I
    · have hJ := hj.1 hI
      simp only [hI, hJ, ite_true] at h1 h2
      omega
    · have hJ : j ∉ J := fun h ↦ hI (hj.2 h)
      simp only [hI, hJ, ite_false] at h1 h2
      omega

include hsq hanti in
/-- **The ordered monomials are linearly independent**: they are orthogonal for
`(X, Y) ↦ tr (X Yʳ)`. -/
theorem linearIndependent_cliffordMonomial (h2 : (2 : K) ≠ 0) (hn : Even n)
    (hs : (Fintype.card s : K) ≠ 0) : LinearIndependent K (cliffordMonomial γ) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg J
  have h := congrArg (fun X ↦ trace (X * cliffordWord γ (J.sort (· ≤ ·)).reverse)) hg
  simp only [Finset.sum_mul, trace_sum, smul_mul_assoc, trace_smul, zero_mul, trace_zero,
    smul_eq_mul] at h
  rw [Finset.sum_eq_single J (fun I _ hI ↦ ?_) (by simp)] at h
  · rw [cliffordMonomial, cliffordWord_mul_cliffordWord_reverse hsq, trace_one] at h
    exact (mul_eq_zero.1 h).resolve_right hs
  · obtain ⟨j, hj⟩ := exists_odd_countP_ne hn hI
    rw [cliffordMonomial, ← cliffordWord_append, trace_cliffordWord_eq_zero hsq hanti h2 j _ hj,
      mul_zero]

include hsq hanti in
/-- **The commutant of a Clifford family of full dimension is scalar**: over a field with
`2 ≠ 0`, for `n` even generators with `γᵢ² = 1`, `γᵢγⱼ = -γⱼγᵢ` and `(card s)² = 2ⁿ`, a matrix
commuting with every `γᵢ` is scalar. -/
theorem mem_range_scalar_of_commute_clifford (h2 : (2 : K) ≠ 0) (hn : Even n)
    (hs : Fintype.card s ^ 2 = 2 ^ n) {A : Matrix s s K} (hA : ∀ i, Commute A (γ i)) :
    A ∈ Set.range (scalar s) := by
  have hs' : (Fintype.card s : K) ≠ 0 := by
    intro h
    have : ((Fintype.card s ^ 2 : ℕ) : K) = 0 := by push_cast; rw [h]; ring
    rw [hs] at this
    push_cast at this
    exact pow_ne_zero n h2 this
  have hspan :=
    (linearIndependent_cliffordMonomial hsq hanti h2 hn hs').span_eq_top_of_card_eq_finrank (by
      rw [Module.finrank_matrix, Module.finrank_self, mul_one, Fintype.card_finset,
        Fintype.card_fin, ← hs, sq])
  refine mem_range_scalar_of_commute_single fun i j _ ↦ ?_
  have hmem : single i j (1 : K) ∈ Submodule.span K (Set.range (cliffordMonomial γ)) := by
    rw [hspan]
    exact Submodule.mem_top
  have key : ∀ X ∈ Submodule.span K (Set.range (cliffordMonomial γ)), Commute X A := by
    intro X hX
    induction hX using Submodule.span_induction with
    | mem X hX =>
      obtain ⟨I, rfl⟩ := hX
      exact Commute.list_prod_left _ _ fun x hx ↦ by
        obtain ⟨a, -, rfl⟩ := List.mem_map.1 hx
        exact (hA a).symm
    | zero => exact Commute.zero_left _
    | add X Y _ _ hX hY => exact hX.add_left hY
    | smul c X _ hX => exact hX.smul_left c
  exact key _ hmem

end Matrix
