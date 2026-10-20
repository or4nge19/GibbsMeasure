/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Specification.ReflectionPositivity
public import Mathlib.Analysis.Matrix.PosDef

/-!
# The trace Hölder inequality, from the chessboard estimate

For square matrices `Y₀, …, Y_{2N-1}` over `ℝ` or `ℂ`,

`|tr(Y₀ Y₁ ⋯ Y_{2N-1})|^{2N} ≤ ∏ⱼ tr((Yⱼᴴ Yⱼ)^N)`        (`Matrix.norm_trace_prod_ofFn_pow_le`).

Since `tr((Yᴴ Y)^N) = ∑ᵢ sᵢ(Y)^{2N}` (`Matrix.norm_trace_conjTranspose_mul_self_pow`, `sᵢ` the
singular values), this is Hölder's inequality `|tr(Y₀ ⋯ Y_{r-1})| ≤ ∏ⱼ ‖Yⱼ‖_{S_r}` for Schatten
norms with all `r = 2N` exponents equal to `r`, in root-free form. That is the case used by every
chessboard and transfer-operator argument: Schatten's inequality in *The Field-Strength
Osterwalder–Schrader Axioms for QED in Three Dimensions* ([Q] (3.19)) and its manuscript ([M]
Lemma 8.1), applied with all exponents `2k` to the reflected folds of [M] Proposition 8.3 /
[Q] Proposition 3.2, and with all exponents `2n₁` in the Gaussian domination of [M] Theorem 9.2 /
[Q] Theorem 3.5.

## The proof is Georgii's Lemma (17.9)

The trace form `(A, B) ↦ tr(Aᴴ B)` is a positive inner product, and the adjoint is its
reflection. On words `α : ℤ/2N → A(N)` over Georgii's alphabet `A(N) = {0, …, 2N-1} × {0, 1}`
(the letter `(j, 0)` is `Yⱼ`, the letter `(j, 1)` is `Yⱼᴴ`, and the colour change is the adjoint)
put `D α = ‖tr(α 0 ⋯ α (2N-1))‖`. Then

* `D` is invariant under the cyclic shift: cyclicity of the trace;
* cutting the word into `Q = α 0 ⋯ α (N-1)` and `R = α N ⋯ α (2N-1)`, the folded words
  `foldPos α`, `foldNeg α` evaluate to `Q Qᴴ` and `Rᴴ R`, so Georgii's hypothesis (ii)
  `D α ^ 2 ≤ D (foldPos α) D (foldNeg α)` is the Cauchy–Schwarz inequality
  `|tr(Q R)|² ≤ tr(Q Qᴴ) tr(Rᴴ R)` (`Matrix.norm_trace_mul_sq_le`);
* the alternating word `(Y, Yᴴ, Y, Yᴴ, …)` evaluates to `(Y Yᴴ)^N`.

So `Matrix.norm_trace_prod_ofFn_pow_le` is `MeasureTheory.GibbsMeasure.pow_le_prod_of_chessboard`
for this `D`. No spectral theory enters the inequality itself; the bridge to singular values is a
separate identity.

## Different spaces and a unitary closing factor

[M] Lemma 8.1 allows `Yⱼ : H_{j-1} → H_j` between different spaces and a unitary closing map,
reducing to one space by extending each map by zero on the orthogonal direct sum. For two spaces
alternating — the shape of the Gaussian-domination trace `Tr_{H^l}(∏ⱼ Uⱼ Xⱼ Xⱼ*)` with
`Xⱼ : H^s → H^l` ([M] (9.4), [Q] (3.45)) — this is `Matrix.norm_trace_prod_ofFn_mul_pow_le`, with
the block embeddings `fromBlocks 0 B 0 0`, `fromBlocks 0 0 C 0` of `Matrix (m ⊕ n) (m ⊕ n)`.
Its corollary `Matrix.norm_trace_prod_ofFn_unitary_mul_pow_le` is the finite-dimensional
inequality `|Tr(∏ⱼ Uⱼ Xⱼ Xⱼᴴ)| ≤ ∏ⱼ (Tr (Xⱼᴴ Xⱼ)^N)^{1/N}`, `Uⱼ` unitary.

## Not here

* Hölder with unequal exponents `∑ 1/pⱼ = 1`, odd numbers of factors, and the Schatten norm as a
  function `p ↦ ‖A‖_p`: Physlib's `schattenNorm` and `schattenNorm_mul_le` (Meiburg, through
  weak log-majorization of singular values) is that object; it is not a dependency of this
  library.
* Infinite-dimensional Hilbert–Schmidt and trace-class operators, which [M] §§7–9 use on
  `L²`-spaces of slice connections with all flux sectors: the finite-rank approximation step of
  [M] Lemma 8.1 is not formalised.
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
in root-free form: `|tr(Y₀ Y₁ ⋯ Y_{2N-1})|^{2N} ≤ ∏ⱼ tr((Yⱼ Yⱼᴴ)^N)`. This is Georgii's chessboard
estimate (17.9) for the functional `D α = |tr(α 0 ⋯ α (2N-1))|` on words in the `Yⱼ` and their
adjoints, whose Cauchy–Schwarz hypothesis is `Matrix.norm_trace_mul_sq_le`. -/
theorem norm_trace_prod_ofFn_pow_le_mul_conjTranspose (N : ℕ) (Y : Fin (2 * N) → Matrix n n 𝕜) :
    ‖trace (List.ofFn Y).prod‖ ^ (2 * N) ≤ ∏ j, ‖trace ((Y j * (Y j)ᴴ) ^ N)‖ := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  have : NeZero N := ⟨hN.ne'⟩
  -- the list identities used below, for an arbitrary word `w` of matrices
  have hsplit : ∀ w : ℕ → Matrix n n 𝕜, (List.ofFn fun i : Fin (2 * N) ↦ w i).prod =
      (List.ofFn fun i : Fin N ↦ w i).prod * (List.ofFn fun j : Fin N ↦ w (N + j)).prod := by
    intro w
    rw [List.ofFn_congr (two_mul N), List.ofFn_add, List.prod_append]
    simp [add_comm]
  have hrev : ∀ w : ℕ → Matrix n n 𝕜, (List.ofFn fun i : Fin N ↦ (w (N - 1 - i))ᴴ).prod =
      ((List.ofFn fun i : Fin N ↦ w i).prod)ᴴ := by
    intro w
    rw [conjTranspose_list_prod, List.map_ofFn]
    congr 1
    apply List.ext_getElem (by simp)
    intro i h1 h2
    simp only [List.getElem_ofFn, List.getElem_reverse, Function.comp_apply, List.length_ofFn]
  have halt : ∀ a b : Matrix n n 𝕜,
      (List.ofFn fun i : Fin (2 * N) ↦ if Even (i : ℕ) then a else b).prod = (a * b) ^ N := by
    intro a b
    rw [List.prod_ofFn_ite_even (fun _ ↦ a) (fun _ ↦ b), List.ofFn_const, List.prod_replicate]
  have hshift : ∀ (k : ℕ) (w : ℕ → Matrix n n 𝕜), w k = w 0 →
      trace (List.ofFn fun i : Fin k ↦ w (i + 1)).prod =
        trace (List.ofFn fun i : Fin k ↦ w i).prod := by
    intro k w hw
    cases k with
    | zero => simp
    | succ k =>
      conv_lhs => rw [List.ofFn_succ_last]
      conv_rhs => rw [List.ofFn_succ]
      simp only [List.prod_append, List.prod_cons, List.prod_nil, mul_one, Fin.val_castSucc,
        Fin.val_last, Fin.val_succ, Fin.val_zero]
      rw [hw, trace_mul_comm]
  -- Georgii's alphabet `A(N) = {0, …, 2N - 1} × {0, 1}`, the colour change, and the letters
  set t : Fin (2 * N) × Bool → Fin (2 * N) × Bool := fun a ↦ (a.1, !a.2) with ht
  set L : Fin (2 * N) × Bool → Matrix n n 𝕜 := fun a ↦ bif a.2 then (Y a.1)ᴴ else Y a.1 with hL
  have hLt : ∀ a, L (t a) = (L a)ᴴ := by
    rintro ⟨j, b⟩; cases b <;> simp [hL, ht]
  set D : (ZMod (2 * N) → Fin (2 * N) × Bool) → ℝ :=
    fun α ↦ ‖trace (List.ofFn fun i : Fin (2 * N) ↦ L (α (i : ℕ))).prod‖ with hD
  have hval : ∀ k : ℕ, k < 2 * N → ((k : ZMod (2 * N))).val = k :=
    fun k hk ↦ ZMod.val_natCast_of_lt hk
  -- (i) shift invariance: cyclicity of the trace
  have hsh : ∀ α, D (fun z ↦ α (z + 1)) = D α := by
    intro α
    simp only [hD]
    have := hshift (2 * N) (fun k ↦ L (α (k : ZMod (2 * N)))) (by simp)
    simp only [Nat.cast_add, Nat.cast_one] at this
    rw [this]
  -- (ii) Cauchy–Schwarz for the trace form, across the cut `{0, …, N - 1} | {N, …, 2N - 1}`
  have hCS : ∀ α, D α ^ 2 ≤ D (foldPos N t α) * D (foldNeg N t α) := by
    intro α
    set w : ℕ → Matrix n n 𝕜 := fun k ↦ L (α (k : ZMod (2 * N))) with hw
    have hpos : (List.ofFn fun i : Fin (2 * N) ↦ L (foldPos N t α (i : ℕ))).prod =
        (List.ofFn fun i : Fin N ↦ w i).prod * ((List.ofFn fun i : Fin N ↦ w i).prod)ᴴ := by
      rw [hsplit (fun k ↦ L (foldPos N t α (k : ZMod (2 * N)))), ← hrev w]
      congr 2 <;> refine List.ofFn_inj.2 (funext fun i ↦ ?_)
      · simp only [hw, foldPos, hval i (by omega), i.2, ite_true]
      · have hj : N + (i : ℕ) < 2 * N := by omega
        simp only [hw, foldPos, hval _ hj, show ¬ (N + (i : ℕ) < N) by omega, ite_false, hLt,
          ZMod.neg_one_sub_natCast hj, show 2 * N - 1 - (N + (i : ℕ)) = N - 1 - i by omega]
    have hneg : (List.ofFn fun i : Fin (2 * N) ↦ L (foldNeg N t α (i : ℕ))).prod =
        ((List.ofFn fun j : Fin N ↦ w (N + j)).prod)ᴴ *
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
    exact norm_trace_mul_sq_le _ _
  -- Georgii's Lemma (17.9) at the word `(Y₀, Y₁, …, Y_{2N-1})`
  set α₀ : ZMod (2 * N) → Fin (2 * N) × Bool := fun z ↦ (⟨z.val, z.val_lt⟩, false) with hα₀
  have key : D α₀ ^ (2 * N) ≤ ∏ z, D (altConfig N t (α₀ z)) :=
    pow_le_prod_of_chessboard hN (fun a ↦ by simp [ht]) (fun α ↦ norm_nonneg _) hsh hCS α₀
  have hlhs : D α₀ = ‖trace (List.ofFn Y).prod‖ := by
    simp only [hD]
    congr 3
    refine List.ofFn_inj.2 (funext fun i ↦ ?_)
    simp only [hα₀, hL, Bool.cond_false]
    congr 1
    exact Fin.ext (hval i i.2)
  have hrhs : ∀ z, D (altConfig N t (α₀ z)) =
      ‖trace ((Y ⟨z.val, z.val_lt⟩ * (Y ⟨z.val, z.val_lt⟩)ᴴ) ^ N)‖ := by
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
