/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.Analysis.InnerProductSpace.Basic

/-!
# The Poincaré inequality on a discrete box

Let `f` be a function on the discrete box `ι → Fin n` (`d = #ι` directions, side `n`) with values
in a seminormed group `E`. Its **energy along `μ`** is the sum of `‖f (x + e μ) - f x‖ ^ 2` over
the bonds `x → x + e μ` of the box, `x μ + 1 < n` (`boxEnergy`). The **pair form** of the
Poincaré inequality (`sum_sum_norm_sub_sq_le_boxEnergy`) is

  `∑_x ∑_y ‖f y - f x‖ ^ 2 ≤ d n ^ (d + 2) ∑_μ boxEnergy μ f`.

For a real inner product space (such as `ℂ` or any `RCLike` field), the pair sum is `2 n ^ d`
times the sum of `‖f x - m‖ ^ 2`, `m` the mean of `f`
(`sum_sum_norm_sub_sq_eq_mul_sum_norm_sub_mean_sq`), so (`sum_norm_sub_mean_sq_le_boxEnergy`)

  `∑_x ‖f x - m‖ ^ 2 ≤ (d / 2) n ^ 2 ∑_μ boxEnergy μ f`,

and `∑_x ‖f x‖ ^ 2 = ∑_x ‖f x - m‖ ^ 2 + n ^ d ‖m‖ ^ 2` (`sum_norm_sq_eq_sum_norm_sub_sq_add`). On a
block of side `n` of a lattice of spacing `1 / n` the energy carries the factor `n ^ 2`, and the
inequality says that the Laplacian with free boundary conditions on the block is at least `2 / d`
on the functions of mean zero, uniformly in `n`.

The proof is elementary. Along one line, `f` at two points differs by the sum of at most `n`
bond differences, whence `‖f a - f b‖ ^ 2 ≤ n ∑_line ‖bond‖ ^ 2` by Cauchy–Schwarz
(`norm_update_sub_update_sq_le`, `sum_sum_norm_update_sub_sq_le`). The directions are then added
one at a time: the pair sum over the points that differ only in the directions of
`insert μ s` splits into a step along `μ` and a step in the directions of `s`, with the weights
`(k + 1, (k + 1) / k)`, `k = #s` (`sum_sum_norm_piecewise_sub_sq_le`); the second step is
reindexed by the involution exchanging the `μ`-coordinates of the two points.

## Provenance

The method (pair sums, Cauchy–Schwarz along lines, the weights `(k + 1, (k + 1) / k)`) is that of
balaban-lean `Balaban/Green/BlockPoincare.lean` at `7721834` (Scott Armstrong, Apache 2.0), there
for real fields on the blocks of a torus; this file is an independent formalization on the box
`ι → Fin n`, for seminormed groups and real inner product spaces.
-/

@[expose] public section

open Finset Function

/-! ### Elementary inequalities -/

/-- `(p + q) ^ 2 ≤ (k + 1) p ^ 2 + ((k + 1) / k) q ^ 2` for `k > 0`, or for `q = 0`. -/
theorem add_sq_le_succ_mul_sq_add_div {p q k : ℝ} (hk : 0 ≤ k) (hkq : 0 < k ∨ q = 0) :
    (p + q) ^ 2 ≤ (k + 1) * p ^ 2 + (k + 1) / k * q ^ 2 := by
  rcases hkq with hk0 | rfl
  · have h : 2 * p * q ≤ k * p ^ 2 + q ^ 2 / k := by
      rw [← sub_nonneg]
      have : k * p ^ 2 + q ^ 2 / k - 2 * p * q = (k * p - q) ^ 2 / k := by
        field_simp
        ring
      rw [this]
      positivity
    have h' : (k + 1) / k * q ^ 2 = q ^ 2 + q ^ 2 / k := by
      field_simp
    rw [h']
    nlinarith
  · nlinarith [sq_nonneg p]

/-- **The discrete fundamental theorem along a path**:
`‖g a - g b‖ ^ 2 ≤ (a - b) ∑_{b ≤ k < a} ‖g (k + 1) - g k‖ ^ 2`. -/
theorem norm_sub_sq_le_mul_sum_Ico {E : Type*} [SeminormedAddCommGroup E] (g : ℕ → E) {a b : ℕ}
    (hba : b ≤ a) :
    ‖g a - g b‖ ^ 2 ≤ (a - b : ℕ) * ∑ k ∈ Ico b a, ‖g (k + 1) - g k‖ ^ 2 := by
  have htel : g a - g b = ∑ k ∈ Ico b a, (g (k + 1) - g k) := by
    rw [sum_Ico_eq_sum_range]
    have h := sum_range_sub (fun i ↦ g (b + i)) (a - b)
    simp only [Nat.add_sub_cancel' hba, add_zero, ← add_assoc] at h
    exact h.symm
  rw [htel]
  calc ‖∑ k ∈ Ico b a, (g (k + 1) - g k)‖ ^ 2 ≤ (∑ k ∈ Ico b a, ‖g (k + 1) - g k‖) ^ 2 := by
        gcongr
        exact norm_sum_le _ _
    _ ≤ #(Ico b a) * ∑ k ∈ Ico b a, ‖g (k + 1) - g k‖ ^ 2 := sq_sum_le_card_mul_sum_sq
    _ = (a - b : ℕ) * ∑ k ∈ Ico b a, ‖g (k + 1) - g k‖ ^ 2 := by rw [Nat.card_Ico]

/-! ### Reindexing sums over a box -/

section Reindex

variable {ι β : Type*} [Fintype ι] [DecidableEq ι] [Fintype β]

omit [Fintype ι] [Fintype β] in
theorem update_eq_funSplitAt_symm (x : ι → β) (μ : ι) (b : β) :
    update x μ b = (Equiv.funSplitAt μ β).symm (b, (Equiv.funSplitAt μ β x).2) := by
  funext j
  by_cases hj : j = μ
  · subst hj
    simp
  · simp [hj]

/-- Resetting one coordinate in all possible ways covers the box `#β` times:
`∑_x ∑_b G (update x μ b) = #β ∑_z G z`. -/
theorem sum_sum_update_eq {M : Type*} [AddCommMonoid M] (G : (ι → β) → M) (μ : ι) :
    ∑ x, ∑ b, G (update x μ b) = Fintype.card β • ∑ z, G z := by
  set e := Equiv.funSplitAt μ β
  have hx : ∑ x, ∑ b, G (update x μ b) = ∑ p : β × ({j // j ≠ μ} → β), ∑ b, G (e.symm (b, p.2)) :=
    by
      rw [← e.symm.sum_comp]
      refine sum_congr rfl fun p _ ↦ sum_congr rfl fun b _ ↦ ?_
      rw [update_eq_funSplitAt_symm, Equiv.apply_symm_apply]
  have hz : ∑ z, G z = ∑ p : β × ({j // j ≠ μ} → β), G (e.symm p) := (e.symm.sum_comp G).symm
  rw [hx, hz]
  simp only [Fintype.sum_prod_type]
  simp only [sum_const, card_univ]
  congr 1
  exact sum_comm

/-- A function of one coordinate, summed over the box:
`∑_y F (y μ) = #β ^ (#ι - 1) ∑_a F a`. -/
theorem sum_apply_eq_pow_card_smul {M : Type*} [AddCommMonoid M] (F : β → M) (μ : ι) :
    ∑ y : ι → β, F (y μ) = Fintype.card β ^ (Fintype.card ι - 1) • ∑ a, F a := by
  rw [← (Equiv.funSplitAt μ β).symm.sum_comp, Fintype.sum_prod_type]
  have h : ∀ (a : β) (r : {j // j ≠ μ} → β), (Equiv.funSplitAt μ β).symm (a, r) μ = a :=
    fun a r ↦ by simp
  simp only [h, sum_const, card_univ, Fintype.card_fun, Fintype.card_subtype_compl,
    Fintype.card_unique, ← smul_sum]

end Reindex

/-! ### The energy and the Poincaré inequality -/

variable {ι E : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ}

section Seminormed

variable [SeminormedAddCommGroup E]

/-- The **energy along the direction `μ`** of a function on the box `ι → Fin n`: the sum of
`‖f (x + e μ) - f x‖ ^ 2` over the bonds `x → x + e μ` of the box, `x μ + 1 < n`. -/
noncomputable def boxEnergy (μ : ι) (f : (ι → Fin n) → E) : ℝ :=
  ∑ x, if h : (x μ : ℕ) + 1 < n then ‖f (update x μ ⟨x μ + 1, h⟩) - f x‖ ^ 2 else 0

theorem boxEnergy_nonneg (μ : ι) (f : (ι → Fin n) → E) : 0 ≤ boxEnergy μ f :=
  sum_nonneg fun _ _ ↦ by split_ifs <;> positivity

/-- The values of `f` along the line through `x` in the direction `μ`, indexed by `ℕ` (and equal
to `f x` beyond the box). -/
noncomputable def boxLine (μ : ι) (f : (ι → Fin n) → E) (x : ι → Fin n) (k : ℕ) : E :=
  if h : k < n then f (update x μ ⟨k, h⟩) else f x

omit [Fintype ι] [SeminormedAddCommGroup E] in
theorem boxLine_val (μ : ι) (f : (ι → Fin n) → E) (x : ι → Fin n) (a : Fin n) :
    boxLine μ f x a = f (update x μ a) := by
  simp [boxLine, a.2]

/-- The energy of the line through `x` in the direction `μ`. -/
noncomputable def boxLineEnergy (μ : ι) (f : (ι → Fin n) → E) (x : ι → Fin n) : ℝ :=
  ∑ k ∈ range n, if k + 1 < n then ‖boxLine μ f x (k + 1) - boxLine μ f x k‖ ^ 2 else 0

omit [Fintype ι] in
theorem boxLineEnergy_nonneg (μ : ι) (f : (ι → Fin n) → E) (x : ι → Fin n) :
    0 ≤ boxLineEnergy μ f x :=
  sum_nonneg fun _ _ ↦ by split_ifs <;> positivity

/-- Every site lies on one line in each direction: the line energies sum to `n` times the
energy. -/
theorem sum_boxLineEnergy (μ : ι) (f : (ι → Fin n) → E) :
    ∑ x, boxLineEnergy μ f x = n * boxEnergy μ f := by
  have h := sum_sum_update_eq (fun z : ι → Fin n ↦ if h : (z μ : ℕ) + 1 < n then
    ‖f (update z μ ⟨z μ + 1, h⟩) - f z‖ ^ 2 else 0) μ
  simp only [update_self, update_idem, Fintype.card_fin, nsmul_eq_mul] at h
  rw [boxEnergy, ← h]
  refine sum_congr rfl fun x _ ↦ ?_
  rw [boxLineEnergy, ← Fin.sum_univ_eq_sum_range (fun k ↦ if k + 1 < n then
    ‖boxLine μ f x (k + 1) - boxLine μ f x k‖ ^ 2 else 0)]
  refine sum_congr rfl fun b _ ↦ ?_
  by_cases hb : (b : ℕ) + 1 < n
  · simp [hb, boxLine, b.2]
  · simp [hb]

omit [Fintype ι] in
/-- **One line.** Two values of `f` on the line through `x` in the direction `μ` differ by at
most `n` times the energy of the line. -/
theorem norm_update_sub_update_sq_le (μ : ι) (f : (ι → Fin n) → E) (x : ι → Fin n)
    (a b : Fin n) :
    ‖f (update x μ a) - f (update x μ b)‖ ^ 2 ≤ n * boxLineEnergy μ f x := by
  have key : ∀ a b : Fin n, (b : ℕ) ≤ a →
      ‖boxLine μ f x a - boxLine μ f x b‖ ^ 2 ≤ n * boxLineEnergy μ f x := fun a b hba ↦ by
    refine (norm_sub_sq_le_mul_sum_Ico (boxLine μ f x) hba).trans ?_
    have hsub : ∑ k ∈ Ico (b : ℕ) a, ‖boxLine μ f x (k + 1) - boxLine μ f x k‖ ^ 2 ≤
        boxLineEnergy μ f x := by
      calc ∑ k ∈ Ico (b : ℕ) a, ‖boxLine μ f x (k + 1) - boxLine μ f x k‖ ^ 2
          = ∑ k ∈ Ico (b : ℕ) a, (if k + 1 < n then
              ‖boxLine μ f x (k + 1) - boxLine μ f x k‖ ^ 2 else 0) := by
            refine sum_congr rfl fun k hk ↦ ?_
            have : k + 1 < n := by
              have := (mem_Ico.1 hk).2
              omega
            simp [this]
        _ ≤ _ := sum_le_sum_of_subset_of_nonneg
            (fun k hk ↦ mem_range.2 ((mem_Ico.1 hk).2.trans a.2))
            fun _ _ _ ↦ by split_ifs <;> positivity
    have hab : ((a - b : ℕ) : ℝ) ≤ n := by
      exact_mod_cast (Nat.sub_le _ _).trans a.2.le
    exact mul_le_mul hab hsub (sum_nonneg fun _ _ ↦ by positivity) (Nat.cast_nonneg _)
  rw [← boxLine_val μ f x a, ← boxLine_val μ f x b]
  rcases le_total (b : ℕ) a with h | h
  · exact key a b h
  · rw [norm_sub_rev]
    exact key b a h

/-- **One direction.** `∑_x ∑_a ‖f (update x μ a) - f x‖ ^ 2 ≤ n ^ 3 boxEnergy μ f`. -/
theorem sum_sum_norm_update_sub_sq_le (μ : ι) (f : (ι → Fin n) → E) :
    ∑ x, ∑ a : Fin n, ‖f (update x μ a) - f x‖ ^ 2 ≤ n ^ 3 * boxEnergy μ f := by
  calc ∑ x, ∑ a : Fin n, ‖f (update x μ a) - f x‖ ^ 2
      ≤ ∑ x, ∑ _a : Fin n, n * boxLineEnergy μ f x := by
        refine sum_le_sum fun x _ ↦ sum_le_sum fun a _ ↦ ?_
        have h := norm_update_sub_update_sq_le μ f x a (x μ)
        rwa [update_eq_self] at h
    _ = n * n * ∑ x, boxLineEnergy μ f x := by
        simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_sum]
        refine sum_congr rfl fun x _ ↦ ?_
        ring
    _ = n ^ 3 * boxEnergy μ f := by
        rw [sum_boxLineEnergy]
        ring

/-- **Adding directions.** The pair sum over the points that differ only in the directions of
`s` is at most `#s n ^ (d + 2)` times the energy along `s`. -/
theorem sum_sum_norm_piecewise_sub_sq_le (f : (ι → Fin n) → E) (s : Finset ι) :
    ∑ x, ∑ y, ‖f (s.piecewise y x) - f x‖ ^ 2 ≤
      #s * (n ^ (Fintype.card ι + 2) * ∑ μ ∈ s, boxEnergy μ f) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert μ s hμ ih =>
    set k := #s
    have hd : 1 ≤ Fintype.card ι := Fintype.card_pos_iff.2 ⟨μ⟩
    have hpw : ∀ x y : ι → Fin n,
        (insert μ s).piecewise y x = s.piecewise y (update x μ (y μ)) := fun x y ↦ by
      funext j
      by_cases hj : j ∈ s
      · simp [hj]
      · by_cases hjμ : j = μ
        · subst hjμ
          simp [hj]
        · simp [hj, hjμ]
    -- the step in the directions of `s`, reindexed by the involution
    set σ : (ι → Fin n) × (ι → Fin n) → (ι → Fin n) × (ι → Fin n) :=
      fun p ↦ (update p.1 μ (p.2 μ), update p.2 μ (p.1 μ))
    have hσ : Involutive σ := fun p ↦ by
      ext j <;> by_cases hj : j = μ <;> simp [σ, hj]
    have hA : ∑ x, ∑ y, ‖f (s.piecewise y (update x μ (y μ))) - f (update x μ (y μ))‖ ^ 2 =
        ∑ x, ∑ y, ‖f (s.piecewise y x) - f x‖ ^ 2 := by
      rw [← Fintype.sum_prod_type', ← Fintype.sum_prod_type']
      rw [← Equiv.sum_comp (hσ.toPerm σ)]
      refine Fintype.sum_congr _ _ fun p ↦ ?_
      have h1 : update (update p.1 μ (p.2 μ)) μ (update p.2 μ (p.1 μ) μ) = p.1 := by simp
      have h2 : s.piecewise (update p.2 μ (p.1 μ)) p.1 = s.piecewise p.2 p.1 := by
        funext j
        by_cases hj : j ∈ s
        · have hjμ : j ≠ μ := fun h ↦ hμ (h ▸ hj)
          simp [hj, hjμ]
        · simp [hj]
      simp only [Involutive.coe_toPerm, σ]
      rw [h1, h2]
    have hB : ∑ x, ∑ y : ι → Fin n, ‖f (update x μ (y μ)) - f x‖ ^ 2 ≤
        n ^ (Fintype.card ι + 2) * boxEnergy μ f := by
      have h1 : ∀ x, ∑ y : ι → Fin n, ‖f (update x μ (y μ)) - f x‖ ^ 2 =
          n ^ (Fintype.card ι - 1) * ∑ a, ‖f (update x μ a) - f x‖ ^ 2 := fun x ↦ by
        rw [sum_apply_eq_pow_card_smul (fun a ↦ ‖f (update x μ a) - f x‖ ^ 2) μ,
          nsmul_eq_mul, Fintype.card_fin]
        push_cast
        ring
      simp only [h1, ← mul_sum]
      calc (n : ℝ) ^ (Fintype.card ι - 1) * ∑ x, ∑ a, ‖f (update x μ a) - f x‖ ^ 2
          ≤ n ^ (Fintype.card ι - 1) * (n ^ 3 * boxEnergy μ f) := by
            gcongr
            exact sum_sum_norm_update_sub_sq_le μ f
        _ = n ^ (Fintype.card ι + 2) * boxEnergy μ f := by
            rw [← mul_assoc, ← pow_add]
            congr 2
            omega
    have hpt : ∀ x y : ι → Fin n, ‖f ((insert μ s).piecewise y x) - f x‖ ^ 2 ≤
        (k + 1) * ‖f (update x μ (y μ)) - f x‖ ^ 2 + (k + 1) / k *
          ‖f (s.piecewise y (update x μ (y μ))) - f (update x μ (y μ))‖ ^ 2 := fun x y ↦ by
      rw [hpw]
      have htri : ‖f (s.piecewise y (update x μ (y μ))) - f x‖ ≤
          ‖f (update x μ (y μ)) - f x‖ +
            ‖f (s.piecewise y (update x μ (y μ))) - f (update x μ (y μ))‖ := by
        rw [add_comm]
        exact norm_sub_le_norm_sub_add_norm_sub _ _ _
      refine (pow_le_pow_left₀ (norm_nonneg _) htri 2).trans
        (add_sq_le_succ_mul_sq_add_div (Nat.cast_nonneg _) ?_)
      rcases Nat.eq_zero_or_pos k with hk | hk
      · right
        rw [Finset.card_eq_zero.1 hk, piecewise_empty, sub_self, norm_zero]
      · left
        exact_mod_cast hk
    calc ∑ x, ∑ y, ‖f ((insert μ s).piecewise y x) - f x‖ ^ 2
        ≤ ∑ x, ∑ y, ((k + 1) * ‖f (update x μ (y μ)) - f x‖ ^ 2 + (k + 1) / k *
            ‖f (s.piecewise y (update x μ (y μ))) - f (update x μ (y μ))‖ ^ 2) :=
          sum_le_sum fun x _ ↦ sum_le_sum fun y _ ↦ hpt x y
      _ = (k + 1) * ∑ x, ∑ y : ι → Fin n, ‖f (update x μ (y μ)) - f x‖ ^ 2 +
            (k + 1) / k * ∑ x, ∑ y, ‖f (s.piecewise y x) - f x‖ ^ 2 := by
          rw [← hA, mul_sum, mul_sum, ← sum_add_distrib]
          refine sum_congr rfl fun x _ ↦ ?_
          rw [mul_sum, mul_sum, ← sum_add_distrib]
      _ ≤ (k + 1) * (n ^ (Fintype.card ι + 2) * boxEnergy μ f) +
            (k + 1) / k * (k * (n ^ (Fintype.card ι + 2) * ∑ ν ∈ s, boxEnergy ν f)) := by
          gcongr
      _ = #(insert μ s) * (n ^ (Fintype.card ι + 2) * ∑ ν ∈ insert μ s, boxEnergy ν f) := by
          rw [card_insert_of_notMem hμ, sum_insert hμ]
          push_cast
          rcases Nat.eq_zero_or_pos k with hk | hk
          · have : s = ∅ := Finset.card_eq_zero.1 hk
            simp [k, this]
          · have hk' : (k : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
            field_simp
            ring

/-- **The Poincaré inequality on a box, pair form**:
`∑_x ∑_y ‖f y - f x‖ ^ 2 ≤ d n ^ (d + 2) ∑_μ boxEnergy μ f`, `d = #ι`. -/
theorem sum_sum_norm_sub_sq_le_boxEnergy (f : (ι → Fin n) → E) :
    ∑ x, ∑ y, ‖f y - f x‖ ^ 2 ≤
      Fintype.card ι * n ^ (Fintype.card ι + 2) * ∑ μ, boxEnergy μ f := by
  have h := sum_sum_norm_piecewise_sub_sq_le f univ
  simp only [piecewise_univ, card_univ] at h
  rwa [← mul_assoc] at h

end Seminormed

/-! ### Inner product spaces: the mean -/

section Inner

variable [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **The pair sum is twice the variance**:
`∑_x ∑_y ‖f y - f x‖ ^ 2 = 2 #α ∑_x ‖f x‖ ^ 2 - 2 ‖∑_x f x‖ ^ 2`. -/
theorem sum_sum_norm_sub_sq_eq {α : Type*} [Fintype α] (f : α → E) :
    ∑ x, ∑ y, ‖f y - f x‖ ^ 2 =
      2 * Fintype.card α * ∑ x, ‖f x‖ ^ 2 - 2 * ‖∑ x, f x‖ ^ 2 := by
  simp only [norm_sub_sq_real, sum_add_distrib, sum_sub_distrib, sum_const, card_univ,
    nsmul_eq_mul]
  have h : ∑ x, ∑ y, 2 * inner ℝ (f y) (f x) = 2 * ‖∑ x, f x‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, sum_inner, mul_sum, sum_comm]
    refine sum_congr rfl fun y _ ↦ ?_
    rw [inner_sum, mul_sum]
  rw [h, ← mul_sum]
  ring

/-- **Pythagoras for the mean**: with `m = #α⁻¹ ∑ f`,
`∑_x ‖f x‖ ^ 2 = ∑_x ‖f x - m‖ ^ 2 + #α ‖m‖ ^ 2`. -/
theorem sum_norm_sq_eq_sum_norm_sub_sq_add {α : Type*} [Fintype α] (f : α → E) :
    ∑ x, ‖f x‖ ^ 2 = ∑ x, ‖f x - ((Fintype.card α : ℝ)⁻¹ • ∑ y, f y)‖ ^ 2 +
      Fintype.card α * ‖(Fintype.card α : ℝ)⁻¹ • ∑ y, f y‖ ^ 2 := by
  set m : E := (Fintype.card α : ℝ)⁻¹ • ∑ y, f y
  rcases isEmpty_or_nonempty α with hα | hα
  · simp
  have hN : (Fintype.card α : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have hsum : ∑ y, f y = (Fintype.card α : ℝ) • m := by
    rw [smul_inv_smul₀ hN]
  have hinner : ∑ x, inner ℝ (f x) m = Fintype.card α * ‖m‖ ^ 2 := by
    rw [← sum_inner, hsum, real_inner_smul_left, real_inner_self_eq_norm_sq]
  simp only [norm_sub_sq_real, sum_add_distrib, sum_sub_distrib, sum_const, card_univ,
    nsmul_eq_mul, ← mul_sum, hinner]
  ring

/-- **The pair sum and the mean**: `∑_x ∑_y ‖f y - f x‖ ^ 2 = 2 #α ∑_x ‖f x - m‖ ^ 2`. -/
theorem sum_sum_norm_sub_sq_eq_mul_sum_norm_sub_mean_sq {α : Type*} [Fintype α] (f : α → E) :
    ∑ x, ∑ y, ‖f y - f x‖ ^ 2 =
      2 * Fintype.card α * ∑ x, ‖f x - ((Fintype.card α : ℝ)⁻¹ • ∑ y, f y)‖ ^ 2 := by
  rcases isEmpty_or_nonempty α with hα | hα
  · simp
  have hN : (Fintype.card α : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have h := sum_norm_sq_eq_sum_norm_sub_sq_add f
  have hm : ‖∑ y, f y‖ = Fintype.card α * ‖(Fintype.card α : ℝ)⁻¹ • ∑ y, f y‖ := by
    rw [norm_smul, norm_inv, Real.norm_natCast, ← mul_assoc, mul_inv_cancel₀ hN, one_mul]
  rw [sum_sum_norm_sub_sq_eq, h, hm]
  ring

/-- **The Poincaré inequality on a box**: with `m` the mean of `f` over the `n ^ d` sites,
`∑_x ‖f x - m‖ ^ 2 ≤ (d / 2) n ^ 2 ∑_μ boxEnergy μ f`. -/
theorem sum_norm_sub_mean_sq_le_boxEnergy [NeZero n] (f : (ι → Fin n) → E) :
    ∑ x, ‖f x - ((Fintype.card (ι → Fin n) : ℝ)⁻¹ • ∑ y, f y)‖ ^ 2 ≤
      Fintype.card ι / 2 * n ^ 2 * ∑ μ, boxEnergy μ f := by
  have h := sum_sum_norm_sub_sq_le_boxEnergy f
  rw [sum_sum_norm_sub_sq_eq_mul_sum_norm_sub_mean_sq, Fintype.card_fun, Fintype.card_fin] at h
  rw [Fintype.card_fun, Fintype.card_fin]
  have hn : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_neZero n
  have hpow : (0 : ℝ) < ((n ^ Fintype.card ι : ℕ) : ℝ) := by
    push_cast
    positivity
  have key : 2 * ((n ^ Fintype.card ι : ℕ) : ℝ) *
      (Fintype.card ι / 2 * n ^ 2 * ∑ μ, boxEnergy μ f) =
        Fintype.card ι * n ^ (Fintype.card ι + 2) * ∑ μ, boxEnergy μ f := by
    push_cast
    ring
  rw [← key] at h
  exact le_of_mul_le_mul_left h (by positivity)

end Inner
