/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Specification.ReflectionPositivity
public import Mathlib.Analysis.Matrix.PosDef
public import GibbsMeasure.Mathlib.Analysis.InnerProductSpace.TraceClass.HilbertSchmidt
public import GibbsMeasure.Mathlib.Analysis.InnerProductSpace.TraceClass.Positive

/-!
# The trace Hölder inequality, from the chessboard estimate

For a trace `τ` on a monoid with an adjoint, cyclic and satisfying Cauchy–Schwarz on a right ideal
`P` closed under the adjoint, and letters `Y₀, …, Y_{2N-1}` in `P`,

`|τ(Y₀ Y₁ ⋯ Y_{2N-1})|^{2N} ≤ ∏ⱼ |τ((Yⱼ⋆ Yⱼ)^N)|`
(`MeasureTheory.GibbsMeasure.norm_prod_ofFn_pow_le_of_cyclic'`).

Two traces satisfy the hypotheses: the matrix trace (`P` everything;
`Matrix.norm_trace_prod_ofFn_pow_le`), and the diagonal sum `∑ᵢ ⟪eᵢ, T eᵢ⟫` in a Hilbert basis of
an arbitrary Hilbert space, on the Hilbert–Schmidt operators
(`ContinuousLinearMap.norm_tsum_inner_prod_ofFn_pow_le`). Since `τ((Y⋆ Y)^N) = ‖Y‖_{S_{2N}}^{2N}`
(for matrices `Matrix.norm_trace_conjTranspose_mul_self_pow`), this is Hölder's inequality
`|τ(Y₀ ⋯ Y_{r-1})| ≤ ∏ⱼ ‖Yⱼ‖_{S_r}` with all `r = 2N` exponents equal to `r`, in root-free form.
That is the case used by every chessboard and transfer-operator argument: Schatten's inequality in
*The Field-Strength Osterwalder–Schrader Axioms for QED in Three Dimensions* ([Q] (3.19)) and its
manuscript ([M] Lemma 8.1), applied with all exponents `2k` to the reflected folds of [M]
Proposition 8.3 / [Q] Proposition 3.2, and with all exponents `2n₁` in the Gaussian domination of
[M] Theorem 9.2 / [Q] Theorem 3.5. The transfer operators there act on `L²`-spaces of slice
connections with all flux sectors, so the infinite-dimensional statement is the one used.

## The proof is Georgii's Lemma (17.9)

On words `α : ℤ/2N → A(N)` over Georgii's alphabet `A(N) = {0, …, 2N-1} × {0, 1}` (the letter
`(j, 0)` is `Yⱼ`, the letter `(j, 1)` is `Yⱼ⋆`, and the colour change is the adjoint) put
`D α = ‖τ(α 0 ⋯ α (2N-1))‖`. Then

* `D` is invariant under the cyclic shift: cyclicity of the trace;
* cutting the word into `Q = α 0 ⋯ α (N-1)` and `R = α N ⋯ α (2N-1)`, the folded words
  `foldPos α`, `foldNeg α` evaluate to `Q Q⋆` and `R⋆ R`, so Georgii's hypothesis (ii)
  `D α ^ 2 ≤ D (foldPos α) D (foldNeg α)` is the Cauchy–Schwarz inequality
  `|τ(Q R)|² ≤ |τ(Q Q⋆)| |τ(R⋆ R)|`;
* the alternating word `(Y, Y⋆, Y, Y⋆, …)` evaluates to `(Y Y⋆)^N`.

So the inequality is `MeasureTheory.GibbsMeasure.pow_le_prod_of_chessboard` for this `D`. No
spectral theory and no finite-rank approximation enter: for Hilbert–Schmidt operators the two
hypotheses are `ContinuousLinearMap.tsum_inner_comp_apply_comm` and
`ContinuousLinearMap.norm_tsum_inner_mul_apply_sq_le`, both in one fixed Hilbert basis.

## Different spaces and a unitary closing factor

[M] Lemma 8.1 allows `Yⱼ : H_{j-1} → H_j` between different spaces and a unitary closing map.

* A unitary closing factor is absorbed into the first letter
  (`MeasureTheory.GibbsMeasure.norm_unitary_mul_prod_ofFn_pow_le_of_cyclic`,
  `ContinuousLinearMap.norm_tsum_inner_unitary_mul_prod_ofFn_pow_le`): the shape of [M]
  Proposition 8.3.
* Two spaces alternating — the Gaussian-domination trace `Tr_{H^l}(∏ⱼ Uⱼ Xⱼ Xⱼ⋆)` with
  `Xⱼ : H^s → H^l` ([M] (9.4), [Q] (3.45)) — reduce to one space through the square roots
  `Sⱼ = (Xⱼ Xⱼ⋆)^{1/2}`: the `2n` letters `Uⱼ Sⱼ`, `Sⱼ` are Hilbert–Schmidt on `H^l`
  (`ContinuousLinearMap.norm_tsum_inner_prod_ofFn_unitary_mul_pow_le`, any `n`). For matrices the
  same inequality is also proved with the block embeddings `fromBlocks 0 B 0 0`,
  `fromBlocks 0 0 C 0` of `Matrix (m ⊕ n) (m ⊕ n)` (`Matrix.norm_trace_prod_ofFn_mul_pow_le`,
  `Matrix.norm_trace_prod_ofFn_unitary_mul_pow_le`).

## Not here

* Hölder with unequal exponents `∑ 1/pⱼ = 1`, odd numbers of factors in the general form, and the
  Schatten norm as a function `p ↦ ‖A‖_p`: Physlib's `schattenNorm` and `schattenNorm_mul_le`
  (Meiburg, through weak log-majorization of singular values) is that object for matrices; it is
  not a dependency of this library.
-/

@[expose] public section

open MeasureTheory.GibbsMeasure

/-- An ordered product of alternating letters `b 0, c 0, b 1, c 1, …` is the ordered product of
the pairs `b j * c j`. -/
theorem List.prod_ofFn_ite_even {M : Type*} [Monoid M] (b c : ℕ → M) (N : ℕ) :
    (List.ofFn fun i : Fin (2 * N) ↦ if Even (i : ℕ) then b (i / 2) else c (i / 2)).prod =
      (List.ofFn fun j : Fin N ↦ b j * c j).prod := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [List.ofFn_congr (show 2 * (N + 1) = 2 * N + 2 by ring), List.ofFn_add,
      List.prod_append, List.ofFn_succ_last (n := N), List.prod_append]
    simp only [Fin.val_cast, Fin.val_castLE, Fin.natAdd, Fin.val_castSucc, Fin.val_last]
    rw [ih]
    simp [List.ofFn_succ, Nat.even_add_one, parity_simps,
      show (2 * N + 1) / 2 = N by omega, show 2 * N / 2 = N by omega]

/-! ### The trace Hölder inequality for a cyclic trace on a star monoid -/

/-- The adjoint of an ordered product is the reversed product of the adjoints. -/
theorem star_list_prod {R : Type*} [Monoid R] [StarMul R] (l : List R) :
    star l.prod = (l.map star).reverse.prod := by
  induction l with
  | nil => simp
  | cons a l ih => simp [ih]

namespace MeasureTheory.GibbsMeasure

/-- A product of a nonempty list of elements of a right ideal `P` lies in `P`. -/
theorem prod_mem_of_ne_nil {R : Type*} [Monoid R] {P : R → Prop} (hP : ∀ a b, P a → P (a * b))
    {l : List R} (hl : l ≠ []) (h : ∀ x ∈ l, P x) : P l.prod := by
  obtain ⟨a, l, rfl⟩ := List.exists_cons_of_ne_nil hl
  rw [List.prod_cons]
  exact hP _ _ (h a List.mem_cons_self)

/-- Multiplying an ordered product on the left changes its first letter. -/
theorem mul_list_prod_ofFn_eq {R : Type*} [Monoid R] {k : ℕ} (w : R) (Y : Fin (k + 1) → R) :
    w * (List.ofFn Y).prod = (List.ofFn (Function.update Y 0 (w * Y 0))).prod := by
  rw [List.ofFn_succ, List.ofFn_succ, List.prod_cons, List.prod_cons, ← mul_assoc,
    Function.update_self]
  congr 2

variable {R F : Type*} [Monoid R] [StarMul R] [SeminormedAddCommGroup F]

/-- **The trace Hölder inequality with equal even exponents, for a cyclic trace.** Let `τ` be a
function on a monoid with an adjoint (`StarMul`), and `P` a right ideal closed under the adjoint
(the Hilbert–Schmidt operators; all matrices) on which `τ` is cyclic, `τ (a b) = τ (b a)`, and
satisfies Cauchy–Schwarz, `|τ (a b)|² ≤ |τ (a a⋆)| |τ (b⋆ b)|`. Then for `2N` letters in `P`,
`|τ (Y₀ ⋯ Y_{2N-1})|^{2N} ≤ ∏ⱼ |τ ((Yⱼ Yⱼ⋆)^N)|`.

This is Georgii's chessboard estimate (17.9) for `D α = |τ (α 0 ⋯ α (2N-1))|` on words in the
`Yⱼ` and their adjoints: `D` is shift invariant by cyclicity, and cutting a word into
`Q = α 0 ⋯ α (N-1)` and `R = α N ⋯ α (2N-1)`, the folded words evaluate to `Q Q⋆` and `R⋆ R`, so
Georgii's hypothesis (ii) is the Cauchy–Schwarz inequality. -/
theorem norm_prod_ofFn_pow_le_of_cyclic (τ : R → F) {P : R → Prop}
    (hP : ∀ a b, P a → P (a * b)) (hPstar : ∀ a, P a → P (star a))
    (hcomm : ∀ a b, P a → P b → τ (a * b) = τ (b * a))
    (hCS : ∀ a b, P a → P b → ‖τ (a * b)‖ ^ 2 ≤ ‖τ (a * star a)‖ * ‖τ (star b * b)‖)
    (N : ℕ) (Y : Fin (2 * N) → R) (hY : ∀ j, P (Y j)) :
    ‖τ (List.ofFn Y).prod‖ ^ (2 * N) ≤ ∏ j, ‖τ ((Y j * star (Y j)) ^ N)‖ := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  have : NeZero N := ⟨hN.ne'⟩
  have hofFn : ∀ {k : ℕ} (w : ℕ → R), 0 < k → (∀ i, P (w i)) →
      P (List.ofFn fun i : Fin k ↦ w i).prod := fun {k} w hk hw ↦
    prod_mem_of_ne_nil hP (by simp [List.ofFn_eq_nil_iff, hk.ne']) fun x hx ↦ by
      obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hx
      exact hw i
  -- the list identities used below, for an arbitrary word `w`
  have hsplit : ∀ w : ℕ → R, (List.ofFn fun i : Fin (2 * N) ↦ w i).prod =
      (List.ofFn fun i : Fin N ↦ w i).prod * (List.ofFn fun j : Fin N ↦ w (N + j)).prod := by
    intro w
    rw [List.ofFn_congr (two_mul N), List.ofFn_add, List.prod_append]
    simp [add_comm]
  have hrev : ∀ w : ℕ → R, (List.ofFn fun i : Fin N ↦ star (w (N - 1 - i))).prod =
      star (List.ofFn fun i : Fin N ↦ w i).prod := by
    intro w
    rw [star_list_prod, List.map_ofFn]
    congr 1
    apply List.ext_getElem (by simp)
    intro i h1 h2
    simp only [List.getElem_ofFn, List.getElem_reverse, Function.comp_apply, List.length_ofFn]
  have halt : ∀ a b : R,
      (List.ofFn fun i : Fin (2 * N) ↦ if Even (i : ℕ) then a else b).prod = (a * b) ^ N := by
    intro a b
    rw [List.prod_ofFn_ite_even (fun _ ↦ a) (fun _ ↦ b), List.ofFn_const, List.prod_replicate]
  have hshift : ∀ (k : ℕ) (w : ℕ → R), (∀ i, P (w i)) → w k = w 0 →
      τ (List.ofFn fun i : Fin k ↦ w (i + 1)).prod = τ (List.ofFn fun i : Fin k ↦ w i).prod := by
    intro k w hw hk
    rcases k with _ | _ | k
    · simp
    · simp [hk]
    conv_lhs => rw [List.ofFn_succ_last]
    conv_rhs => rw [List.ofFn_succ]
    simp only [List.prod_append, List.prod_cons, List.prod_nil, mul_one, Fin.val_castSucc,
      Fin.val_last, Fin.val_succ, Fin.val_zero]
    rw [hk, hcomm _ _ (hofFn (fun i ↦ w (i + 1)) (by omega) fun i ↦ hw _) (hw 0)]
  -- Georgii's alphabet `A(N) = {0, …, 2N - 1} × {0, 1}`, the colour change, and the letters
  set t : Fin (2 * N) × Bool → Fin (2 * N) × Bool := fun a ↦ (a.1, !a.2) with ht
  set L : Fin (2 * N) × Bool → R := fun a ↦ bif a.2 then star (Y a.1) else Y a.1 with hL
  have hLt : ∀ a, L (t a) = star (L a) := by
    rintro ⟨j, b⟩; cases b <;> simp [hL, ht]
  have hLP : ∀ a, P (L a) := by
    rintro ⟨j, b⟩; cases b
    · exact hY j
    · exact hPstar _ (hY j)
  set D : (ZMod (2 * N) → Fin (2 * N) × Bool) → ℝ :=
    fun α ↦ ‖τ (List.ofFn fun i : Fin (2 * N) ↦ L (α (i : ℕ))).prod‖ with hD
  have hval : ∀ k : ℕ, k < 2 * N → ((k : ZMod (2 * N))).val = k :=
    fun k hk ↦ ZMod.val_natCast_of_lt hk
  -- (i) shift invariance: cyclicity of the trace
  have hsh : ∀ α, D (fun z ↦ α (z + 1)) = D α := by
    intro α
    simp only [hD]
    have := hshift (2 * N) (fun k ↦ L (α (k : ZMod (2 * N)))) (fun _ ↦ hLP _) (by simp)
    simp only [Nat.cast_add, Nat.cast_one] at this
    rw [this]
  -- (ii) Cauchy–Schwarz for the trace, across the cut `{0, …, N - 1} | {N, …, 2N - 1}`
  have hCS' : ∀ α, D α ^ 2 ≤ D (foldPos N t α) * D (foldNeg N t α) := by
    intro α
    set w : ℕ → R := fun k ↦ L (α (k : ZMod (2 * N))) with hw
    have hwP : ∀ i, P (w i) := fun _ ↦ hLP _
    have hpos : (List.ofFn fun i : Fin (2 * N) ↦ L (foldPos N t α (i : ℕ))).prod =
        (List.ofFn fun i : Fin N ↦ w i).prod * star (List.ofFn fun i : Fin N ↦ w i).prod := by
      rw [hsplit (fun k ↦ L (foldPos N t α (k : ZMod (2 * N)))), ← hrev w]
      congr 2 <;> refine List.ofFn_inj.2 (funext fun i ↦ ?_)
      · simp only [hw, foldPos, hval i (by omega), i.2, ite_true]
      · have hj : N + (i : ℕ) < 2 * N := by omega
        simp only [hw, foldPos, hval _ hj, show ¬ (N + (i : ℕ) < N) by omega, ite_false, hLt,
          ZMod.neg_one_sub_natCast hj, show 2 * N - 1 - (N + (i : ℕ)) = N - 1 - i by omega]
    have hneg : (List.ofFn fun i : Fin (2 * N) ↦ L (foldNeg N t α (i : ℕ))).prod =
        star (List.ofFn fun j : Fin N ↦ w (N + j)).prod *
          (List.ofFn fun j : Fin N ↦ w (N + j)).prod := by
      rw [hsplit (fun k ↦ L (foldNeg N t α (k : ZMod (2 * N)))), ← hrev (fun k ↦ w (N + k))]
      congr 2 <;> refine List.ofFn_inj.2 (funext fun i ↦ ?_)
      · have hi : (i : ℕ) < 2 * N := by omega
        simp only [hw, foldNeg, hval i hi, i.2, ite_true, hLt, ZMod.neg_one_sub_natCast hi,
          show 2 * N - 1 - (i : ℕ) = N + (N - 1 - i) by omega]
      · have hj : N + (i : ℕ) < 2 * N := by omega
        simp only [hw, foldNeg, hval _ hj, show ¬ (N + (i : ℕ) < N) by omega, ite_false]
    simp only [hD]
    rw [hpos, hneg, show (List.ofFn fun i : Fin (2 * N) ↦ L (α (i : ℕ))) =
      List.ofFn fun i ↦ w i from rfl, hsplit w]
    exact hCS _ _ (hofFn w hN hwP) (hofFn (fun k ↦ w (N + k)) hN fun _ ↦ hwP _)
  -- Georgii's Lemma (17.9) at the word `(Y₀, Y₁, …, Y_{2N-1})`
  set α₀ : ZMod (2 * N) → Fin (2 * N) × Bool := fun z ↦ (⟨z.val, z.val_lt⟩, false) with hα₀
  have key : D α₀ ^ (2 * N) ≤ ∏ z, D (altConfig N t (α₀ z)) :=
    pow_le_prod_of_chessboard hN (fun a ↦ by simp [ht]) (fun α ↦ norm_nonneg _) hsh hCS' α₀
  have hlhs : D α₀ = ‖τ (List.ofFn Y).prod‖ := by
    simp only [hD]
    congr 3
    refine List.ofFn_inj.2 (funext fun i ↦ ?_)
    simp only [hα₀, hL, Bool.cond_false]
    congr 1
    exact Fin.ext (hval i i.2)
  have hrhs : ∀ z, D (altConfig N t (α₀ z)) =
      ‖τ ((Y ⟨z.val, z.val_lt⟩ * star (Y ⟨z.val, z.val_lt⟩)) ^ N)‖ := by
    intro z
    simp only [hD]
    rw [← halt]
    congr 3
    refine List.ofFn_inj.2 (funext fun i ↦ ?_)
    simp only [altConfig_apply, hval i i.2]
    split_ifs <;> simp [hα₀, hL, ht]
  rw [hlhs] at key
  refine key.trans (le_of_eq ?_)
  simp only [hrhs]
  exact Fintype.prod_bijective (fun z : ZMod (2 * N) ↦ (⟨z.val, z.val_lt⟩ : Fin (2 * N)))
    ⟨fun a b h ↦ ZMod.val_injective _ (Fin.ext_iff.1 h), fun j ↦ ⟨(j : ℕ), Fin.ext (hval j j.2)⟩⟩
    _ _ fun _ ↦ rfl

omit [SeminormedAddCommGroup F] in
/-- For a cyclic trace, `τ ((a a⋆)^{k+1}) = τ ((a⋆ a)^{k+1})`. -/
theorem trace_mul_star_pow_succ_eq {τ : R → F} {P : R → Prop} (hP : ∀ a b, P a → P (a * b))
    (hPstar : ∀ a, P a → P (star a)) (hcomm : ∀ a b, P a → P b → τ (a * b) = τ (b * a))
    {a : R} (ha : P a) (k : ℕ) : τ ((a * star a) ^ (k + 1)) = τ ((star a * a) ^ (k + 1)) := by
  rw [pow_succ', mul_assoc, hcomm _ _ ha (hP _ _ (hPstar _ ha)), mul_assoc, mul_pow_mul,
    ← mul_assoc, ← pow_succ']

/-- **The trace Hölder inequality for a cyclic trace**, with the Schatten form `(Yⱼ⋆ Yⱼ)^N` of
the right side: `|τ (Y₀ ⋯ Y_{2N-1})|^{2N} ≤ ∏ⱼ |τ ((Yⱼ⋆ Yⱼ)^N)|`. -/
theorem norm_prod_ofFn_pow_le_of_cyclic' (τ : R → F) {P : R → Prop}
    (hP : ∀ a b, P a → P (a * b)) (hPstar : ∀ a, P a → P (star a))
    (hcomm : ∀ a b, P a → P b → τ (a * b) = τ (b * a))
    (hCS : ∀ a b, P a → P b → ‖τ (a * b)‖ ^ 2 ≤ ‖τ (a * star a)‖ * ‖τ (star b * b)‖)
    (N : ℕ) (Y : Fin (2 * N) → R) (hY : ∀ j, P (Y j)) :
    ‖τ (List.ofFn Y).prod‖ ^ (2 * N) ≤ ∏ j, ‖τ ((star (Y j) * Y j) ^ N)‖ := by
  refine (norm_prod_ofFn_pow_le_of_cyclic τ hP hPstar hcomm hCS N Y hY).trans (le_of_eq ?_)
  rcases N with _ | N
  · simp
  · exact Finset.prod_congr rfl fun j _ ↦ by
      rw [trace_mul_star_pow_succ_eq hP hPstar hcomm (hY j)]

/-- **The trace Hölder inequality with a unitary closing factor** ([M] Lemma 8.1 with all
exponents `2N`, as used in [M] Proposition 8.3): for a unitary `W`,
`|τ (W Y₀ ⋯ Y_{2N-1})|^{2N} ≤ ∏ⱼ |τ ((Yⱼ⋆ Yⱼ)^N)|`. The unitary is absorbed into the first
letter, which does not change `Y₀⋆ Y₀`. -/
theorem norm_unitary_mul_prod_ofFn_pow_le_of_cyclic (τ : R → F) {P : R → Prop}
    (hP : ∀ a b, P a → P (a * b)) (hPstar : ∀ a, P a → P (star a))
    (hPmul : ∀ a b, P b → P (a * b))
    (hcomm : ∀ a b, P a → P b → τ (a * b) = τ (b * a))
    (hCS : ∀ a b, P a → P b → ‖τ (a * b)‖ ^ 2 ≤ ‖τ (a * star a)‖ * ‖τ (star b * b)‖)
    (W : unitary R) (N : ℕ) (Y : Fin (2 * N) → R) (hY : ∀ j, P (Y j)) :
    ‖τ ((W : R) * (List.ofFn Y).prod)‖ ^ (2 * N) ≤ ∏ j, ‖τ ((star (Y j) * Y j) ^ N)‖ := by
  rcases N with _ | N
  · simp
  have hprod := mul_list_prod_ofFn_eq (k := 2 * N + 1) (W : R) Y
  set Y' : Fin (2 * N + 1 + 1) → R := Function.update Y 0 ((W : R) * Y 0) with hY'
  have hW : ∀ j, star (Y' j) * Y' j = star (Y j) * Y j := fun j ↦ by
    rcases eq_or_ne j 0 with rfl | hj
    · rw [hY', Function.update_self, star_mul, mul_assoc, ← mul_assoc (star (W : R)),
        Unitary.coe_star_mul_self, one_mul]
    · rw [hY', Function.update_of_ne hj]
  have hP' : ∀ j, P (Y' j) := fun j ↦ by
    rcases eq_or_ne j 0 with rfl | hj
    · rw [hY', Function.update_self]
      exact hPmul _ _ (hY 0)
    · rw [hY', Function.update_of_ne hj]
      exact hY j
  rw [hprod]
  exact (norm_prod_ofFn_pow_le_of_cyclic' τ hP hPstar hcomm hCS (N + 1) Y' hP').trans
    (le_of_eq (Finset.prod_congr rfl fun j _ ↦ by rw [hW]))

end MeasureTheory.GibbsMeasure

namespace Matrix

variable {m n 𝕜 : Type*} [Fintype m] [Fintype n] [RCLike 𝕜]

/-! ### The trace form -/

/-- The trace form `tr(A Aᴴ)` is the sum of the squared moduli of the entries. -/
theorem trace_mul_conjTranspose_eq_sum (A : Matrix m n 𝕜) :
    trace (A * Aᴴ) = ∑ i, ∑ k, ((‖A i k‖ ^ 2 : ℝ) : 𝕜) := by
  simp only [trace, diag_apply, mul_apply, conjTranspose_apply, RCLike.star_def, RCLike.mul_conj]
  push_cast
  rfl

theorem norm_trace_mul_conjTranspose (A : Matrix m n 𝕜) :
    ‖trace (A * Aᴴ)‖ = ∑ i, ∑ k, ‖A i k‖ ^ 2 := by
  rw [trace_mul_conjTranspose_eq_sum]
  simp_rw [← RCLike.ofReal_sum, RCLike.norm_ofReal]
  exact abs_of_nonneg (by positivity)

theorem norm_trace_conjTranspose_mul (A : Matrix m n 𝕜) :
    ‖trace (Aᴴ * A)‖ = ∑ i, ∑ k, ‖A i k‖ ^ 2 := by
  rw [trace_mul_comm, norm_trace_mul_conjTranspose]

/-- **Cauchy–Schwarz for the trace form**: `|tr(A B)|² ≤ tr(A Aᴴ) tr(Bᴴ B)`. -/
theorem norm_trace_mul_sq_le (A : Matrix m n 𝕜) (B : Matrix n m 𝕜) :
    ‖trace (A * B)‖ ^ 2 ≤ ‖trace (A * Aᴴ)‖ * ‖trace (Bᴴ * B)‖ := by
  rw [norm_trace_mul_conjTranspose, norm_trace_conjTranspose_mul]
  have h1 : ‖trace (A * B)‖ ≤ ∑ p : m × n, ‖A p.1 p.2‖ * ‖B p.2 p.1‖ := by
    rw [Fintype.sum_prod_type]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
    simp only [diag_apply, mul_apply]
    refine (norm_sum_le _ _).trans (le_of_eq ?_)
    simp
  have h2 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun p : m × n ↦ ‖A p.1 p.2‖)
    (fun p : m × n ↦ ‖B p.2 p.1‖)
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Fintype.sum_prod_type,
    Finset.sum_comm (f := fun i k ↦ ‖B k i‖ ^ 2)] at h2
  refine (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans ?_
  rw [Fintype.sum_prod_type]
  exact h2

section Semiring

variable {R : Type*}

/-- The trace of a block matrix is the sum of the traces of its diagonal blocks. -/
theorem trace_fromBlocks [AddCommMonoid R] (A : Matrix m m R) (B : Matrix m n R)
    (C : Matrix n m R) (D : Matrix n n R) : trace (fromBlocks A B C D) = trace A + trace D := by
  simp [trace, Fintype.sum_sum_type]

variable [DecidableEq m] [DecidableEq n]

/-- Products of block-diagonal matrices are block-diagonal. -/
theorem prod_ofFn_fromBlocks_zero [Semiring R] {k : ℕ} (A : Fin k → Matrix m m R)
    (D : Fin k → Matrix n n R) :
    (List.ofFn fun j ↦ fromBlocks (A j) 0 0 (D j)).prod =
      fromBlocks (List.ofFn A).prod 0 0 (List.ofFn D).prod := by
  induction k with
  | zero => simp [fromBlocks_one]
  | succ k ih =>
    rw [List.ofFn_succ, List.prod_cons, ih, List.ofFn_succ, List.ofFn_succ, List.prod_cons,
      List.prod_cons, fromBlocks_multiply]
    simp

/-- `(A B)^k A = A (B A)^k`, for rectangular `A` and `B`. -/
theorem mul_pow_mul_eq [Semiring R] (A : Matrix m n R) (B : Matrix n m R) (k : ℕ) :
    (A * B) ^ k * A = A * (B * A) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    calc (A * B) ^ (k + 1) * A = (A * B) ^ k * A * (B * A) := by
          simp only [pow_succ, Matrix.mul_assoc]
      _ = A * (B * A) ^ (k + 1) := by rw [ih, pow_succ, Matrix.mul_assoc]

/-- `tr((A B)^{k+1}) = tr((B A)^{k+1})`, for rectangular `A` and `B`. -/
theorem trace_mul_pow_succ_comm [CommSemiring R] (A : Matrix m n R) (B : Matrix n m R) (k : ℕ) :
    trace ((A * B) ^ (k + 1)) = trace ((B * A) ^ (k + 1)) := by
  rw [pow_succ, ← Matrix.mul_assoc, mul_pow_mul_eq, Matrix.mul_assoc, trace_mul_comm,
    Matrix.mul_assoc, ← pow_succ]

end Semiring

/-! ### The trace Hölder inequality with equal even exponents -/

variable [DecidableEq m] [DecidableEq n]

/-- **The trace Hölder inequality** (Schatten's inequality with all `2N` exponents equal to `2N`),
in root-free form: `|tr(Y₀ Y₁ ⋯ Y_{2N-1})|^{2N} ≤ ∏ⱼ tr((Yⱼ Yⱼᴴ)^N)`. This is
`MeasureTheory.GibbsMeasure.norm_prod_ofFn_pow_le_of_cyclic` for the trace, which is cyclic
(`Matrix.trace_mul_comm`) and satisfies Cauchy–Schwarz (`Matrix.norm_trace_mul_sq_le`). -/
theorem norm_trace_prod_ofFn_pow_le_mul_conjTranspose (N : ℕ) (Y : Fin (2 * N) → Matrix n n 𝕜) :
    ‖trace (List.ofFn Y).prod‖ ^ (2 * N) ≤ ∏ j, ‖trace ((Y j * (Y j)ᴴ) ^ N)‖ := by
  simpa only [star_eq_conjTranspose] using norm_prod_ofFn_pow_le_of_cyclic trace
    (P := fun _ ↦ True) (fun _ _ _ ↦ trivial) (fun _ _ ↦ trivial)
    (fun a b _ _ ↦ trace_mul_comm a b)
    (fun a b _ _ ↦ by simpa only [star_eq_conjTranspose] using norm_trace_mul_sq_le a b) N Y
    fun _ ↦ trivial

/-- **The trace Hölder inequality** with all `2N` exponents equal to `2N`:
`|tr(Y₀ Y₁ ⋯ Y_{2N-1})|^{2N} ≤ ∏ⱼ tr((Yⱼᴴ Yⱼ)^N) = ∏ⱼ ‖Yⱼ‖_{S_{2N}}^{2N}`
([M] Lemma 8.1, [Q] (3.19), for matrices). -/
theorem norm_trace_prod_ofFn_pow_le (N : ℕ) (Y : Fin (2 * N) → Matrix n n 𝕜) :
    ‖trace (List.ofFn Y).prod‖ ^ (2 * N) ≤ ∏ j, ‖trace (((Y j)ᴴ * Y j) ^ N)‖ := by
  refine (norm_trace_prod_ofFn_pow_le_mul_conjTranspose N Y).trans (le_of_eq ?_)
  rcases N with _ | N
  · simp
  · exact Finset.prod_congr rfl fun j _ ↦ by rw [trace_mul_pow_succ_comm]

/-! ### Two alternating spaces -/

/-- **The trace Hölder inequality for two alternating spaces**: for `Bⱼ : Matrix m n`,
`Cⱼ : Matrix n m`, `|tr(B₀ C₀ B₁ C₁ ⋯ B_{N-1} C_{N-1})|^{2N} ≤ ∏ⱼ tr((Bⱼᴴ Bⱼ)^N) tr((Cⱼᴴ Cⱼ)^N)`.
This is `Matrix.norm_trace_prod_ofFn_pow_le` on `Matrix (m ⊕ n) (m ⊕ n)` for the extensions by
zero `fromBlocks 0 Bⱼ 0 0` and `fromBlocks 0 0 Cⱼ 0`, which have the singular values of `Bⱼ` and
`Cⱼ` ([M] Lemma 8.1, different spaces). -/
theorem norm_trace_prod_ofFn_mul_pow_le (N : ℕ) (B : Fin N → Matrix m n 𝕜)
    (C : Fin N → Matrix n m 𝕜) :
    ‖trace (List.ofFn fun j ↦ B j * C j).prod‖ ^ (2 * N) ≤
      ∏ j, ‖trace (((B j)ᴴ * B j) ^ N)‖ * ‖trace (((C j)ᴴ * C j) ^ N)‖ := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  set b : ℕ → Matrix (m ⊕ n) (m ⊕ n) 𝕜 :=
    fun j ↦ if h : j < N then fromBlocks 0 (B ⟨j, h⟩) 0 0 else 0 with hb
  set c : ℕ → Matrix (m ⊕ n) (m ⊕ n) 𝕜 :=
    fun j ↦ if h : j < N then fromBlocks 0 0 (C ⟨j, h⟩) 0 else 0 with hc
  set Y : Fin (2 * N) → Matrix (m ⊕ n) (m ⊕ n) 𝕜 :=
    fun i ↦ if Even (i : ℕ) then b (i / 2) else c (i / 2) with hY
  have h0 : (0 : Matrix m m 𝕜) ^ N = 0 := zero_pow hN.ne'
  have h0' : (0 : Matrix n n 𝕜) ^ N = 0 := zero_pow hN.ne'
  have key := norm_trace_prod_ofFn_pow_le N Y
  have hlhs : (List.ofFn Y).prod =
      fromBlocks (List.ofFn fun j ↦ B j * C j).prod 0 0 (List.ofFn fun _ : Fin N ↦ 0).prod := by
    rw [hY, List.prod_ofFn_ite_even, ← prod_ofFn_fromBlocks_zero]
    congr 1
    refine List.ofFn_inj.2 (funext fun j ↦ ?_)
    simp [hb, hc, j.2, fromBlocks_multiply]
  have hprod0 : (List.ofFn fun _ : Fin N ↦ (0 : Matrix n n 𝕜)).prod = 0 := by
    obtain ⟨N', rfl⟩ := Nat.exists_eq_add_of_lt hN
    simp [List.ofFn_succ]
  rw [hlhs, hprod0, trace_fromBlocks, trace_zero, add_zero] at key
  refine key.trans (le_of_eq ?_)
  -- regroup the `2N` factors into the pairs `(2j, 2j + 1)`
  set e : Fin N × Fin 2 ≃ Fin (2 * N) := finProdFinEquiv.trans (finCongr (mul_comm N 2)) with he
  rw [← Fintype.prod_equiv e (fun p ↦ ‖trace (((Y (e p))ᴴ * Y (e p)) ^ N)‖) _ fun _ ↦ rfl,
    Fintype.prod_prod_type]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [Fin.prod_univ_two]
  have hj := j.2
  have he0 : ((e (j, 0) : Fin (2 * N)) : ℕ) = 2 * j := by simp [he]
  have he1 : ((e (j, 1) : Fin (2 * N)) : ℕ) = 2 * j + 1 := by simp [he]; ring
  simp only [hY, he0, he1, hb, hc, Nat.even_add_one, even_two_mul, not_true, ite_true, ite_false,
    show (2 * (j : ℕ)) / 2 = j by omega, show (2 * (j : ℕ) + 1) / 2 = j by omega, hj, dite_true]
  simp [fromBlocks_conjTranspose, fromBlocks_multiply, fromBlocks_diagonal_pow, h0, h0',
    trace_fromBlocks]

/-- **[M] (9.4) / [Q] (3.45) in finite dimensions**: for unitaries `Uⱼ` and `Xⱼ : Matrix m n`,
`|tr(U₀ X₀ X₀ᴴ ⋯ U_{N-1} X_{N-1} X_{N-1}ᴴ)|^N ≤ ∏ⱼ tr((Xⱼᴴ Xⱼ)^N)`. -/
theorem norm_trace_prod_ofFn_unitary_mul_pow_le (N : ℕ) (U : Fin N → unitary (Matrix m m 𝕜))
    (X : Fin N → Matrix m n 𝕜) :
    ‖trace (List.ofFn fun j ↦ (U j : Matrix m m 𝕜) * X j * (X j)ᴴ).prod‖ ^ N ≤
      ∏ j, ‖trace (((X j)ᴴ * X j) ^ N)‖ := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  have key := norm_trace_prod_ofFn_mul_pow_le N (fun j ↦ (U j : Matrix m m 𝕜) * X j)
    (fun j ↦ (X j)ᴴ)
  have hU : ∀ j, ((U j : Matrix m m 𝕜) * X j)ᴴ * ((U j : Matrix m m 𝕜) * X j) = (X j)ᴴ * X j := by
    intro j
    rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (U j : Matrix m m 𝕜)ᴴ,
      ← star_eq_conjTranspose, Unitary.coe_star_mul_self, Matrix.one_mul]
  simp only [hU, conjTranspose_conjTranspose] at key
  have hXX : ∀ j, ‖trace ((X j * (X j)ᴴ) ^ N)‖ = ‖trace (((X j)ᴴ * X j) ^ N)‖ := by
    intro j
    obtain ⟨N', rfl⟩ := Nat.exists_eq_add_of_lt hN
    rw [trace_mul_pow_succ_comm]
  simp only [hXX, ← sq, Finset.prod_pow] at key
  rw [mul_comm 2 N, pow_mul] at key
  exact le_of_pow_le_pow_left₀ two_ne_zero (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)
    (by simpa [Matrix.mul_assoc] using key)

/-! ### Bridge to the singular values -/

omit [DecidableEq m] in
/-- `tr(A^k) = ∑ᵢ λᵢ^k` for a Hermitian matrix with eigenvalues `λᵢ`. -/
theorem IsHermitian.trace_pow {A : Matrix n n 𝕜} (hA : A.IsHermitian) (k : ℕ) :
    trace (A ^ k) = ∑ i, ((hA.eigenvalues i ^ k : ℝ) : 𝕜) := by
  conv_lhs => rw [hA.spectral_theorem, ← map_pow, Unitary.conjStarAlgAut_apply, trace_mul_cycle,
    Unitary.coe_star_mul_self, Matrix.one_mul, diagonal_pow, trace_diagonal]
  simp

omit [DecidableEq m] in
/-- `tr((Aᴴ A)^k) = ∑ᵢ sᵢ(A)^{2k}`: with `sᵢ(A)² = λᵢ(Aᴴ A)`, the right side of the trace
Hölder inequality is `‖A‖_{S_{2k}}^{2k}`. -/
theorem norm_trace_conjTranspose_mul_self_pow (A : Matrix m n 𝕜) (k : ℕ) :
    ‖trace ((Aᴴ * A) ^ k)‖ = ∑ i, (isHermitian_conjTranspose_mul_self A).eigenvalues i ^ k := by
  rw [(isHermitian_conjTranspose_mul_self A).trace_pow, ← RCLike.ofReal_sum, RCLike.norm_ofReal,
    abs_of_nonneg]
  exact Finset.sum_nonneg fun i _ ↦ pow_nonneg (eigenvalues_conjTranspose_mul_self_nonneg A i) _

end Matrix

/-! ### Hilbert–Schmidt operators -/

namespace ContinuousLinearMap

open MeasureTheory.GibbsMeasure
open scoped ENNReal InnerProductSpace

section RCLike

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
  {ι : Type*}

/-- The Hilbert–Schmidt operators form a right ideal for composition. -/
theorem tsum_enorm_mul_apply_sq_ne_top {a : E →L[𝕜] E} (c : E →L[𝕜] E) (b : HilbertBasis ι 𝕜 E)
    (ha : ∑' i, ‖a (b i)‖ₑ ^ 2 ≠ ∞) : ∑' i, ‖(a * c) (b i)‖ₑ ^ 2 ≠ ∞ :=
  ne_top_of_le_ne_top (ENNReal.mul_ne_top (by simp) ha) (tsum_enorm_apply_comp_sq_le a c b b)

omit [CompleteSpace E] in
/-- The Hilbert–Schmidt operators form a left ideal for composition. -/
theorem tsum_enorm_mul_apply_sq_ne_top' (a : E →L[𝕜] E) {c : E →L[𝕜] E} (b : HilbertBasis ι 𝕜 E)
    (hc : ∑' i, ‖c (b i)‖ₑ ^ 2 ≠ ∞) : ∑' i, ‖(a * c) (b i)‖ₑ ^ 2 ≠ ∞ :=
  ne_top_of_le_ne_top (ENNReal.mul_ne_top (by simp) hc) (tsum_enorm_comp_apply_sq_le a c b)

/-- The adjoint of a Hilbert–Schmidt operator is Hilbert–Schmidt. -/
theorem tsum_enorm_star_apply_sq_ne_top {a : E →L[𝕜] E} (b : HilbertBasis ι 𝕜 E)
    (ha : ∑' i, ‖a (b i)‖ₑ ^ 2 ≠ ∞) : ∑' i, ‖(star a) (b i)‖ₑ ^ 2 ≠ ∞ := by
  rwa [star_eq_adjoint, ← tsum_enorm_apply_sq_eq_adjoint a b b]

/-- **Cauchy–Schwarz for the trace of a product of Hilbert–Schmidt operators**:
`|tr (a c)|² ≤ |tr (a a⋆)| |tr (c⋆ c)|`, the traces in one Hilbert basis. -/
theorem norm_tsum_inner_mul_apply_sq_le {a c : E →L[𝕜] E} (b : HilbertBasis ι 𝕜 E)
    (ha : ∑' i, ‖a (b i)‖ₑ ^ 2 ≠ ∞) (hc : ∑' i, ‖c (b i)‖ₑ ^ 2 ≠ ∞) :
    ‖∑' i, ⟪b i, (a * c) (b i)⟫_𝕜‖ ^ 2 ≤
      ‖∑' i, ⟪b i, (a * star a) (b i)⟫_𝕜‖ * ‖∑' i, ⟪b i, (star c * c) (b i)⟫_𝕜‖ := by
  have h1 := enorm_tsum_inner_comp_apply_sq_le a c b
  have ha' : ∑' i, ‖adjoint a (b i)‖ₑ ^ 2 ≠ ∞ := by
    rwa [← tsum_enorm_apply_sq_eq_adjoint a b b]
  have h2 := enorm_tsum_inner_adjoint_comp_apply b ha'
  have h3 := enorm_tsum_inner_adjoint_comp_apply b hc
  rw [adjoint_adjoint] at h2
  rw [← h2, ← h3, ← mul_def, ← star_eq_adjoint, ← mul_def] at h1
  rw [mul_def a (star a), star_eq_adjoint, ← mul_def] at h1
  simp only [← ofReal_norm] at h1
  rw [← ENNReal.ofReal_pow (norm_nonneg _), ← ENNReal.ofReal_mul (norm_nonneg _)] at h1
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 h1

/-- **The trace Hölder inequality for Hilbert–Schmidt operators** ([M] Lemma 8.1 with all `2N`
exponents equal to `2N`, in infinite dimension): for Hilbert–Schmidt `Y₀, …, Y_{2N-1}` on a
Hilbert space and traces in one Hilbert basis,
`|tr (Y₀ ⋯ Y_{2N-1})|^{2N} ≤ ∏ⱼ tr ((Yⱼ⋆ Yⱼ)^N) = ∏ⱼ ‖Yⱼ‖_{S_{2N}}^{2N}`. The trace is cyclic on
Hilbert–Schmidt operators (`tsum_inner_comp_apply_comm`) and satisfies Cauchy–Schwarz
(`norm_tsum_inner_mul_apply_sq_le`), so this is
`MeasureTheory.GibbsMeasure.norm_prod_ofFn_pow_le_of_cyclic'`; no finite-rank approximation
enters. -/
theorem norm_tsum_inner_prod_ofFn_pow_le (b : HilbertBasis ι 𝕜 E) (N : ℕ)
    (Y : Fin (2 * N) → E →L[𝕜] E) (hY : ∀ j, ∑' i, ‖Y j (b i)‖ₑ ^ 2 ≠ ∞) :
    ‖∑' i, ⟪b i, (List.ofFn Y).prod (b i)⟫_𝕜‖ ^ (2 * N) ≤
      ∏ j, ‖∑' i, ⟪b i, ((adjoint (Y j) * Y j) ^ N) (b i)⟫_𝕜‖ := by
  simpa only [star_eq_adjoint] using norm_prod_ofFn_pow_le_of_cyclic'
    (fun T : E →L[𝕜] E ↦ ∑' i, ⟪b i, T (b i)⟫_𝕜)
    (P := fun T : E →L[𝕜] E ↦ ∑' i, ‖T (b i)‖ₑ ^ 2 ≠ ∞)
    (fun _ c ha ↦ tsum_enorm_mul_apply_sq_ne_top c b ha)
    (fun _ ha ↦ tsum_enorm_star_apply_sq_ne_top b ha)
    (fun _ _ ha hc ↦ tsum_inner_comp_apply_comm b b ha hc)
    (fun _ _ ha hc ↦ norm_tsum_inner_mul_apply_sq_le b ha hc) N Y hY

/-- **The trace Hölder inequality with a unitary closing factor**, for Hilbert–Schmidt
operators ([M] Lemma 8.1 as applied in [M] Proposition 8.3):
`|tr (W Y₀ ⋯ Y_{2N-1})|^{2N} ≤ ∏ⱼ tr ((Yⱼ⋆ Yⱼ)^N)` for a unitary `W`. -/
theorem norm_tsum_inner_unitary_mul_prod_ofFn_pow_le (b : HilbertBasis ι 𝕜 E)
    (W : unitary (E →L[𝕜] E)) (N : ℕ) (Y : Fin (2 * N) → E →L[𝕜] E)
    (hY : ∀ j, ∑' i, ‖Y j (b i)‖ₑ ^ 2 ≠ ∞) :
    ‖∑' i, ⟪b i, ((W : E →L[𝕜] E) * (List.ofFn Y).prod) (b i)⟫_𝕜‖ ^ (2 * N) ≤
      ∏ j, ‖∑' i, ⟪b i, ((adjoint (Y j) * Y j) ^ N) (b i)⟫_𝕜‖ := by
  simpa only [star_eq_adjoint] using norm_unitary_mul_prod_ofFn_pow_le_of_cyclic
    (fun T : E →L[𝕜] E ↦ ∑' i, ⟪b i, T (b i)⟫_𝕜)
    (P := fun T : E →L[𝕜] E ↦ ∑' i, ‖T (b i)‖ₑ ^ 2 ≠ ∞)
    (fun _ c ha ↦ tsum_enorm_mul_apply_sq_ne_top c b ha)
    (fun _ ha ↦ tsum_enorm_star_apply_sq_ne_top b ha)
    (fun a _ hc ↦ tsum_enorm_mul_apply_sq_ne_top' a b hc)
    (fun _ _ ha hc ↦ tsum_inner_comp_apply_comm b b ha hc)
    (fun _ _ ha hc ↦ norm_tsum_inner_mul_apply_sq_le b ha hc) W N Y hY

end RCLike


section Complex

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F] {ι κ : Type*}

/-- The positive square root of `X X⋆` has `‖√(X X⋆) y‖ = ‖X⋆ y‖`. -/
theorem norm_cfcSqrt_comp_adjoint_apply (X : E →L[ℂ] F) (y : F) :
    ‖CFC.sqrt (X ∘L adjoint X) y‖ = ‖adjoint X y‖ := by
  set S := CFC.sqrt (X ∘L adjoint X) with hSdef
  have h0 : 0 ≤ X ∘L adjoint X := nonneg_iff_isPositive.2 (isPositive_self_comp_adjoint X)
  have hS : S * S = X ∘L adjoint X := CFC.sqrt_mul_sqrt_self _ h0
  have hSa : adjoint S = S := by
    rw [← star_eq_adjoint]
    exact (CFC.sqrt_nonneg _).isSelfAdjoint.star_eq
  have h : ⟪S y, S y⟫_ℂ = ⟪adjoint X y, adjoint X y⟫_ℂ := by
    rw [← adjoint_inner_left S, hSa, ← mul_apply_eq_comp, hS, comp_apply,
      ← adjoint_inner_left (adjoint X), adjoint_adjoint]
  rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at h
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 (by exact_mod_cast h)

/-- **The trace Hölder inequality for a transfer chain through two spaces with unitary
insertions** ([M] (9.4) / [Q] (3.45), infinite dimension): for Hilbert–Schmidt
`Xⱼ : E → F` and unitaries `Uⱼ` on `F`,
`|tr_F (U₀ X₀ X₀⋆ ⋯ U_{n-1} X_{n-1} X_{n-1}⋆)|^n ≤ ∏ⱼ tr_F ((Xⱼ Xⱼ⋆)^n)`. The `2n` letters
`Uⱼ Sⱼ`, `Sⱼ` with `Sⱼ = (Xⱼ Xⱼ⋆)^{1/2}` are Hilbert–Schmidt on `F`, with `(Uⱼ Sⱼ)⋆ (Uⱼ Sⱼ) =
Sⱼ⋆ Sⱼ = Xⱼ Xⱼ⋆`, so this is `norm_tsum_inner_prod_ofFn_pow_le` with all exponents `2n`; no
parity of `n` is needed. -/
theorem norm_tsum_inner_prod_ofFn_unitary_mul_pow_le (b : HilbertBasis ι ℂ E)
    (c : HilbertBasis κ ℂ F) (n : ℕ) (U : Fin n → unitary (F →L[ℂ] F)) (X : Fin n → E →L[ℂ] F)
    (hX : ∀ j, ∑' i, ‖X j (b i)‖ₑ ^ 2 ≠ ∞) :
    ‖∑' k, ⟪c k, (List.ofFn fun j ↦ (U j : F →L[ℂ] F) * (X j ∘L adjoint (X j))).prod (c k)⟫_ℂ‖ ^
        n ≤ ∏ j, ‖∑' k, ⟪c k, ((X j ∘L adjoint (X j)) ^ n) (c k)⟫_ℂ‖ := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  set S : Fin n → F →L[ℂ] F := fun j ↦ CFC.sqrt (X j ∘L adjoint (X j)) with hSdef
  have hS2 : ∀ j, S j * S j = X j ∘L adjoint (X j) := fun j ↦
    CFC.sqrt_mul_sqrt_self _ (nonneg_iff_isPositive.2 (isPositive_self_comp_adjoint (X j)))
  have hSa : ∀ j, adjoint (S j) = S j := fun j ↦ by
    rw [← star_eq_adjoint]
    exact (CFC.sqrt_nonneg _).isSelfAdjoint.star_eq
  have hShs : ∀ j, ∑' k, ‖S j (c k)‖ₑ ^ 2 ≠ ∞ := fun j ↦ by
    have : ∑' k, ‖S j (c k)‖ₑ ^ 2 = ∑' k, ‖adjoint (X j) (c k)‖ₑ ^ 2 :=
      tsum_congr fun k ↦ by rw [← ofReal_norm, ← ofReal_norm, norm_cfcSqrt_comp_adjoint_apply]
    rw [this, ← tsum_enorm_apply_sq_eq_adjoint (X j) b c]
    exact hX j
  set u : ℕ → F →L[ℂ] F :=
    fun j ↦ if h : j < n then (U ⟨j, h⟩ : F →L[ℂ] F) * S ⟨j, h⟩ else 0 with hu
  set s : ℕ → F →L[ℂ] F := fun j ↦ if h : j < n then S ⟨j, h⟩ else 0 with hs
  set Y : Fin (2 * n) → F →L[ℂ] F := fun i ↦ if Even (i : ℕ) then u (i / 2) else s (i / 2)
    with hY
  have hlt : ∀ i : Fin (2 * n), (i : ℕ) / 2 < n := fun i ↦ by omega
  have hYhs : ∀ i, ∑' k, ‖Y i (c k)‖ₑ ^ 2 ≠ ∞ := fun i ↦ by
    simp only [hY, hu, hs, hlt i, dite_true]
    split_ifs
    · exact tsum_enorm_mul_apply_sq_ne_top' _ c (hShs _)
    · exact hShs _
  have hYY : ∀ i : Fin (2 * n), adjoint (Y i) * Y i =
      X ⟨i / 2, hlt i⟩ ∘L adjoint (X ⟨i / 2, hlt i⟩) := fun i ↦ by
    simp only [hY, hu, hs, hlt i, dite_true]
    split_ifs
    · rw [← star_eq_adjoint, star_mul, mul_assoc, ← mul_assoc (star (U _ : F →L[ℂ] F)),
        Unitary.coe_star_mul_self, one_mul, star_eq_adjoint, hSa, hS2]
    · rw [hSa, hS2]
  have hprod : (List.ofFn Y).prod =
      (List.ofFn fun j ↦ (U j : F →L[ℂ] F) * (X j ∘L adjoint (X j))).prod := by
    rw [hY, List.prod_ofFn_ite_even u s n]
    congr 1
    refine List.ofFn_inj.2 (funext fun j ↦ ?_)
    simp only [hu, hs, j.2, dite_true, Fin.eta, mul_assoc, hS2]
  have key := norm_tsum_inner_prod_ofFn_pow_le c n Y hYhs
  rw [hprod] at key
  set f : Fin n → ℝ := fun j ↦ ‖∑' k, ⟪c k, ((X j ∘L adjoint (X j)) ^ n) (c k)⟫_ℂ‖ with hf
  have hrhs : ∏ i, ‖∑' k, ⟪c k, ((adjoint (Y i) * Y i) ^ n) (c k)⟫_ℂ‖ = (∏ j, f j) ^ 2 := by
    simp only [hYY]
    set e : Fin n × Fin 2 ≃ Fin (2 * n) := finProdFinEquiv.trans (finCongr (mul_comm n 2))
      with he
    rw [← Fintype.prod_equiv e (fun p ↦ f p.1) _ fun p ↦ ?_, Fintype.prod_prod_type,
      ← Finset.prod_pow]
    · exact Finset.prod_congr rfl fun j _ ↦ by rw [Fin.prod_univ_two, sq]
    · have hp : ((e p : Fin (2 * n)) : ℕ) / 2 = p.1 := by
        simp only [he, Equiv.trans_apply, finCongr_apply, Fin.val_cast, finProdFinEquiv_apply_val]
        omega
      have hp' : (⟨((e p : Fin (2 * n)) : ℕ) / 2, hlt (e p)⟩ : Fin n) = p.1 := Fin.ext hp
      simp only [hf, hp']
  rw [hrhs, mul_comm 2 n, pow_mul] at key
  exact le_of_pow_le_pow_left₀ two_ne_zero (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _) key

end Complex

end ContinuousLinearMap
