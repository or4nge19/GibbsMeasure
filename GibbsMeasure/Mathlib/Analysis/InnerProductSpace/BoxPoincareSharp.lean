/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.InnerProductSpace.BoxPoincare

/-!
# The Poincaré inequality on a discrete box with the constant `n ^ 2 / 8`

For a function `f` on the box `ι → Fin n` with values in a real inner product space `E` (such as
`ℂ` or any `RCLike` field), with mean `m` over the `n ^ d` sites,

  `∑_x ‖f x - m‖ ^ 2 ≤ (n ^ 2 / 8) ∑_μ boxEnergy μ f`

(`sum_norm_sub_mean_sq_le_div_eight_mul_boxEnergy`): the constant does not depend on the number
`d` of directions. This sharpens `sum_norm_sub_mean_sq_le_boxEnergy` (constant `(d / 2) n ^ 2`).

## Main results

* `sum_sum_norm_sub_sq_le_range`: in one dimension, for `g : ℕ → E` on `[0, n)` (any seminormed
  group), `∑_{x, y < n} ‖g y - g x‖ ^ 2 ≤ (n ^ 3 / 4) ∑_{j + 1 < n} ‖g (j + 1) - g j‖ ^ 2`.
  Each difference is the sum of the bond differences between its ends (Cauchy–Schwarz,
  `norm_sub_sq_le_mul_sum_Ico`); the bond `j → j + 1` then carries the weight
  `∑_{x ≤ j < y < n} (y - x) = (j + 1) (n - 1 - j) n / 2 ≤ n ^ 3 / 8`
  (`sum_range_sum_Ico_sub_eq`).
* `sum_norm_sub_mean_sq_le_range`: its mean form,
  `∑_{x < n} ‖g x - m‖ ^ 2 ≤ (n ^ 2 / 8) ∑_{j + 1 < n} ‖g (j + 1) - g j‖ ^ 2`.
* `sum_norm_sub_boxPartialMean_sq_le`: for every set `s` of directions, the distance of `f` to
  its mean over the directions of `s` (`boxPartialMean`) is at most `n ^ 2 / 8` times the energy
  along `s`. The proof adds the directions one at a time: the line mean `P_μ f = boxLineMean μ f`
  is constant along `μ` and `f - P_μ f` is orthogonal to the functions constant along `μ`
  (`sum_inner_boxLineMean`), so `‖f - P_{insert μ s} f‖² = ‖f - P_μ f‖² + ‖P_μ f - P_s P_μ f‖²`
  (`sum_norm_sub_sq_eq_add_boxLineMean`, `boxPartialMean_insert`); the first term is the
  one-dimensional bound along the lines of direction `μ` (`sum_norm_sub_boxLineMean_sq_le`),
  and averaging along `μ` does not increase the energy in
  the other directions (`boxEnergy_boxLineMean_le`).
* `sum_norm_sub_mean_sq_le_div_eight_mul_boxEnergy`: the case `s = univ`.

Searched: Mathlib (`Poincar`, `sum_div_card_sq_le_sum_sq_div_card`, `sq_sum_le_card_mul_sum_sq`)
has no discrete Poincaré inequality; the box, its energy and the pair-sum identities are those of
`Mathlib/Analysis/InnerProductSpace/BoxPoincare`.

## References

* FBM1: *Chamber fermion locality and local integration*, Proposition 2.4, proof of
  (`chamber-poincare`): the scalar bound `‖ξ - P_E ξ‖² ≤ ℓ_E² ‖∇ξ‖² / 8`, bond coefficient
  `j (n - j) / 2 ≤ n² / 8`, successive line averages with orthogonal remainders.
-/

@[expose] public section

open Finset Function

/-! ### One dimension -/

/-- **The bond weight**: `∑_{x ≤ j < y < n} (y - x) = (j + 1) (n - 1 - j) n / 2`. -/
theorem sum_range_sum_Ico_sub_eq {n j : ℕ} (hj : j < n) :
    ∑ x ∈ range (j + 1), ∑ y ∈ Ico (j + 1) n, ((y : ℝ) - x) =
      (j + 1) * (n - 1 - j) * n / 2 := by
  have hs : ∀ m : ℕ, ∑ k ∈ range m, (k : ℝ) = m * (m - 1) / 2 := fun m ↦ by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [sum_range_succ, ih]
      push_cast
      ring
  simp only [sum_sub_distrib, sum_const, Nat.card_Ico, card_range, nsmul_eq_mul, ← mul_sum]
  rw [sum_Ico_eq_sub _ (by omega : j + 1 ≤ n), Nat.cast_sub (by omega : j + 1 ≤ n)]
  simp only [hs]
  push_cast
  ring

/-- **The one-dimensional pair bound with the sharp bond weights**:
`∑_{x, y < n} ‖g y - g x‖ ^ 2 ≤ (n ^ 3 / 4) ∑_{j + 1 < n} ‖g (j + 1) - g j‖ ^ 2`. -/
theorem sum_sum_norm_sub_sq_le_range {E : Type*} [SeminormedAddCommGroup E] (g : ℕ → E)
    (n : ℕ) :
    ∑ x ∈ range n, ∑ y ∈ range n, ‖g y - g x‖ ^ 2 ≤
      n ^ 3 / 4 * ∑ j ∈ range (n - 1), ‖g (j + 1) - g j‖ ^ 2 := by
  set D : ℕ → ℝ := fun j ↦ ‖g (j + 1) - g j‖ ^ 2 with hD
  set K : ℕ → ℕ → ℕ → ℝ := fun x y j ↦ if x ≤ j ∧ j < y then (y : ℝ) - x else 0 with hK
  have hD0 : ∀ j, 0 ≤ D j := fun j ↦ by positivity
  have hrev : ∀ x y j, y ≤ x → K x y j = 0 := fun x y j h ↦
    ite_eq_right_iff.2 fun h' ↦ absurd h' (by omega)
  -- an ordered pair: the bonds between the ends, with the weight `y - x`
  have hord : ∀ x y, x ≤ y → y < n →
      ‖g y - g x‖ ^ 2 ≤ ∑ j ∈ range (n - 1), K x y j * D j := by
    intro x y hxy hy
    have hsub : Ico x y ⊆ range (n - 1) := fun j hj ↦ by
      rw [mem_Ico] at hj
      rw [mem_range]
      omega
    rw [← sum_subset hsub fun j _ hj ↦ ?_]
    · refine (norm_sub_sq_le_mul_sum_Ico g hxy).trans_eq ?_
      rw [mul_sum]
      refine sum_congr rfl fun j hj ↦ ?_
      rw [mem_Ico] at hj
      simp only [hK, hj, and_self, ite_true, Nat.cast_sub hxy, hD]
    · have : ¬(x ≤ j ∧ j < y) := by rwa [mem_Ico] at hj
      simp only [hK, this, ite_false, zero_mul]
  have hpair : ∀ x ∈ range n, ∀ y ∈ range n,
      ‖g y - g x‖ ^ 2 ≤ ∑ j ∈ range (n - 1), (K x y j + K y x j) * D j := by
    intro x hx y hy
    rw [mem_range] at hx hy
    rcases le_total x y with h | h
    · simp only [hrev y x _ h, add_zero]
      exact hord x y h hy
    · simp only [hrev x y _ h, zero_add]
      rw [norm_sub_rev]
      exact hord y x h hx
  -- the weight of a bond
  have hc : ∀ j ∈ range (n - 1), ∑ x ∈ range n, ∑ y ∈ range n, K x y j ≤ n ^ 3 / 8 := by
    intro j hj
    rw [mem_range] at hj
    have h1 : ∑ x ∈ range (j + 1), ∑ y ∈ Ico (j + 1) n, ((y : ℝ) - x) =
        ∑ x ∈ range n, ∑ y ∈ range n, K x y j := by
      have hsx : range (j + 1) ⊆ range n := range_subset_range.2 (by omega)
      have hsy : Ico (j + 1) n ⊆ range n := fun y hy ↦ by
        rw [mem_Ico] at hy
        rw [mem_range]
        omega
      rw [← sum_subset hsx fun x _ hx ↦ ?_]
      · refine sum_congr rfl fun x hx ↦ ?_
        rw [mem_range] at hx
        rw [← sum_subset hsy fun y hy' hy ↦ ?_]
        · refine sum_congr rfl fun y hy ↦ ?_
          rw [mem_Ico] at hy
          have : x ≤ j ∧ j < y := ⟨by omega, by omega⟩
          simp only [hK, this, and_self, ite_true]
        · have : ¬(x ≤ j ∧ j < y) := by
            rw [mem_Ico] at hy
            rw [mem_range] at hy'
            omega
          simp only [hK, this, ite_false]
      · rw [mem_range] at hx
        refine sum_eq_zero fun y _ ↦ ?_
        have : ¬(x ≤ j ∧ j < y) := by omega
        simp only [hK, this, ite_false]
    rw [← h1, sum_range_sum_Ico_sub_eq (by omega : j < n)]
    have hjn : (j : ℝ) + 1 ≤ n := by exact_mod_cast (by omega : j + 1 ≤ n)
    nlinarith [mul_nonneg (Nat.cast_nonneg n : (0 : ℝ) ≤ n)
      (sq_nonneg ((j : ℝ) + 1 - (n - 1 - j)))]
  -- assembling the bonds
  have hswap : ∑ x ∈ range n, ∑ y ∈ range n, ∑ j ∈ range (n - 1), K y x j * D j =
      ∑ x ∈ range n, ∑ y ∈ range n, ∑ j ∈ range (n - 1), K x y j * D j := sum_comm
  have hexch : ∑ x ∈ range n, ∑ y ∈ range n, ∑ j ∈ range (n - 1), K x y j * D j =
      ∑ j ∈ range (n - 1), (∑ x ∈ range n, ∑ y ∈ range n, K x y j) * D j := by
    simp only [sum_mul]
    calc ∑ x ∈ range n, ∑ y ∈ range n, ∑ j ∈ range (n - 1), K x y j * D j
        = ∑ x ∈ range n, ∑ j ∈ range (n - 1), ∑ y ∈ range n, K x y j * D j :=
          sum_congr rfl fun x _ ↦ sum_comm
      _ = _ := sum_comm
  calc ∑ x ∈ range n, ∑ y ∈ range n, ‖g y - g x‖ ^ 2
      ≤ ∑ x ∈ range n, ∑ y ∈ range n, ∑ j ∈ range (n - 1), (K x y j + K y x j) * D j :=
        sum_le_sum fun x hx ↦ sum_le_sum fun y hy ↦ hpair x hx y hy
    _ = 2 * ∑ j ∈ range (n - 1), (∑ x ∈ range n, ∑ y ∈ range n, K x y j) * D j := by
        simp only [add_mul, sum_add_distrib]
        rw [hswap, hexch]
        ring
    _ ≤ 2 * ∑ j ∈ range (n - 1), n ^ 3 / 8 * D j := by
        gcongr with j hj
        exact hc j hj
    _ = n ^ 3 / 4 * ∑ j ∈ range (n - 1), ‖g (j + 1) - g j‖ ^ 2 := by
        rw [← mul_sum]
        ring

section Inner

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **The one-dimensional Poincaré inequality with the constant `n ^ 2 / 8`**: with `m` the mean
of `g` on `[0, n)`, `∑_{x < n} ‖g x - m‖ ^ 2 ≤ (n ^ 2 / 8) ∑_{j + 1 < n} ‖g (j + 1) - g j‖ ^ 2`. -/
theorem sum_norm_sub_mean_sq_le_range (g : ℕ → E) (n : ℕ) :
    ∑ x ∈ range n, ‖g x - (n : ℝ)⁻¹ • ∑ y ∈ range n, g y‖ ^ 2 ≤
      n ^ 2 / 8 * ∑ j ∈ range (n - 1), ‖g (j + 1) - g j‖ ^ 2 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have h := sum_sum_norm_sub_sq_eq_mul_sum_norm_sub_mean_sq (fun x : Fin n ↦ g x)
  simp only [Fintype.card_fin] at h
  rw [Fin.sum_univ_eq_sum_range (fun y ↦ g y) n,
    Fin.sum_univ_eq_sum_range (fun x ↦ ‖g x - (n : ℝ)⁻¹ • ∑ y ∈ range n, g y‖ ^ 2) n] at h
  have h' : ∑ x : Fin n, ∑ y : Fin n, ‖g y - g x‖ ^ 2 =
      ∑ x ∈ range n, ∑ y ∈ range n, ‖g y - g x‖ ^ 2 := by
    rw [← Fin.sum_univ_eq_sum_range (fun x ↦ ∑ y ∈ range n, ‖g y - g x‖ ^ 2) n]
    exact sum_congr rfl fun x _ ↦ Fin.sum_univ_eq_sum_range (fun y ↦ ‖g y - g x‖ ^ 2) n
  rw [h'] at h
  have hb := sum_sum_norm_sub_sq_le_range g n
  rw [h] at hb
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have key : 2 * (n : ℝ) * (n ^ 2 / 8 * ∑ j ∈ range (n - 1), ‖g (j + 1) - g j‖ ^ 2) =
      n ^ 3 / 4 * ∑ j ∈ range (n - 1), ‖g (j + 1) - g j‖ ^ 2 := by ring
  rw [← key] at hb
  exact le_of_mul_le_mul_left hb (by positivity)

/-! ### Line means and partial means on the box -/

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ}

/-- The **line mean** of `f`: its mean over the line through `x` in the direction `μ`. -/
noncomputable def boxLineMean (μ : ι) (f : (ι → Fin n) → E) (x : ι → Fin n) : E :=
  (n : ℝ)⁻¹ • ∑ a : Fin n, f (update x μ a)

/-- The **partial mean** of `f` over the directions of `s`, `(n ^ d)⁻¹ ∑_y f (s.piecewise y x)`:
`boxPartialMean ∅ f = f` (`boxPartialMean_empty`), `boxPartialMean univ f` is the mean of `f`
(`boxPartialMean_univ`), and adding a direction composes with its line mean
(`boxPartialMean_insert`). -/
noncomputable def boxPartialMean (s : Finset ι) (f : (ι → Fin n) → E) (x : ι → Fin n) : E :=
  (Fintype.card (ι → Fin n) : ℝ)⁻¹ • ∑ y, f (s.piecewise y x)

omit [Fintype ι] in
theorem boxLineMean_update (μ : ι) (f : (ι → Fin n) → E) (x : ι → Fin n) (a : Fin n) :
    boxLineMean μ f (update x μ a) = boxLineMean μ f x := by
  simp only [boxLineMean, update_idem]

theorem boxPartialMean_empty [NeZero n] (f : (ι → Fin n) → E) : boxPartialMean ∅ f = f := by
  funext x
  have hN : (Fintype.card (ι → Fin n) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  simp only [boxPartialMean, piecewise_empty, sum_const, card_univ]
  rw [← Nat.cast_smul_eq_nsmul ℝ, inv_smul_smul₀ hN]

theorem boxPartialMean_univ (f : (ι → Fin n) → E) (x : ι → Fin n) :
    boxPartialMean univ f x = (Fintype.card (ι → Fin n) : ℝ)⁻¹ • ∑ y, f y := by
  simp only [boxPartialMean, piecewise_univ]

/-- The partial mean over `s` is constant along the directions of `s`. -/
theorem boxPartialMean_update_of_mem {s : Finset ι} {μ : ι} (hμ : μ ∈ s)
    (f : (ι → Fin n) → E) (x : ι → Fin n) (a : Fin n) :
    boxPartialMean s f (update x μ a) = boxPartialMean s f x := by
  simp only [boxPartialMean]
  congr 1
  refine sum_congr rfl fun y _ ↦ congrArg f ?_
  funext j
  by_cases hj : j ∈ s
  · simp [hj]
  · have : j ≠ μ := fun h ↦ hj (h ▸ hμ)
    simp [hj, this]

/-- **Adding a direction**: for `μ ∉ s`, `P_{insert μ s} = P_s ∘ P_μ`. -/
theorem boxPartialMean_insert [NeZero n] {s : Finset ι} {μ : ι} (hμ : μ ∉ s)
    (f : (ι → Fin n) → E) :
    boxPartialMean (insert μ s) f = boxPartialMean s (boxLineMean μ f) := by
  funext x
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne n)
  have hpw : ∀ (y : ι → Fin n) (a : Fin n),
      update (s.piecewise y x) μ a = (insert μ s).piecewise (update y μ a) x := by
    intro y a
    funext j
    by_cases hjμ : j = μ
    · subst hjμ
      simp [hμ]
    · by_cases hj : j ∈ s <;> simp [hj, hjμ]
  have h := sum_sum_update_eq (fun z ↦ f ((insert μ s).piecewise z x)) μ
  rw [Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ] at h
  rw [boxPartialMean, boxPartialMean]
  congr 1
  simp only [boxLineMean, ← smul_sum, hpw]
  rw [h, inv_smul_smul₀ hn]

/-- **The line mean is orthogonal to the functions constant along `μ`**: if
`g (update x μ a) = g x`, then `∑_x ⟪P_μ f x, g x⟫ = ∑_x ⟪f x, g x⟫`. -/
theorem sum_inner_boxLineMean [NeZero n] (μ : ι) (f g : (ι → Fin n) → E)
    (hg : ∀ x a, g (update x μ a) = g x) :
    ∑ x, inner ℝ (boxLineMean μ f x) (g x) = ∑ x, inner ℝ (f x) (g x) := by
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne n)
  have h := sum_sum_update_eq (fun z ↦ inner ℝ (f z) (g z)) μ
  simp only [Fintype.card_fin, hg, nsmul_eq_mul] at h
  simp only [boxLineMean, real_inner_smul_left, sum_inner, ← mul_sum, h,
    inv_mul_cancel_left₀ hn]

/-- **Pythagoras for the line mean**: if `c` is constant along `μ`, then
`∑_x ‖f x - c x‖ ^ 2 = ∑_x ‖f x - P_μ f x‖ ^ 2 + ∑_x ‖P_μ f x - c x‖ ^ 2`. -/
theorem sum_norm_sub_sq_eq_add_boxLineMean [NeZero n] (μ : ι) (f c : (ι → Fin n) → E)
    (hc : ∀ x a, c (update x μ a) = c x) :
    ∑ x, ‖f x - c x‖ ^ 2 =
      ∑ x, ‖f x - boxLineMean μ f x‖ ^ 2 + ∑ x, ‖boxLineMean μ f x - c x‖ ^ 2 := by
  have hg : ∀ x a, (boxLineMean μ f - c) (update x μ a) = (boxLineMean μ f - c) x :=
    fun x a ↦ by simp only [Pi.sub_apply, boxLineMean_update, hc]
  have h := sum_inner_boxLineMean μ f (boxLineMean μ f - c) hg
  simp only [Pi.sub_apply] at h
  have h0 : ∑ x, inner ℝ (f x - boxLineMean μ f x) (boxLineMean μ f x - c x) = 0 := by
    simp only [inner_sub_left, sum_sub_distrib]
    rw [h, sub_self]
  calc ∑ x, ‖f x - c x‖ ^ 2
      = ∑ x, ‖(f x - boxLineMean μ f x) + (boxLineMean μ f x - c x)‖ ^ 2 := by
        simp only [sub_add_sub_cancel]
    _ = _ := by
        simp only [norm_add_sq_real, sum_add_distrib, ← mul_sum, h0]
        ring

/-- **One direction, with the constant `n ^ 2 / 8`**: the distance of `f` to its line means in
the direction `μ` is at most `n ^ 2 / 8` times the energy along `μ`. -/
theorem sum_norm_sub_boxLineMean_sq_le [NeZero n] (μ : ι) (f : (ι → Fin n) → E) :
    ∑ x, ‖f x - boxLineMean μ f x‖ ^ 2 ≤ n ^ 2 / 8 * boxEnergy μ f := by
  have hn : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_neZero n
  have h := sum_sum_update_eq (fun z ↦ ‖f z - boxLineMean μ f z‖ ^ 2) μ
  simp only [Fintype.card_fin, boxLineMean_update, nsmul_eq_mul] at h
  have hline : ∀ x, ∑ a : Fin n, ‖f (update x μ a) - boxLineMean μ f x‖ ^ 2 ≤
      n ^ 2 / 8 * boxLineEnergy μ f x := by
    intro x
    have hL : boxLineMean μ f x = (n : ℝ)⁻¹ • ∑ y ∈ range n, boxLine μ f x y := by
      rw [boxLineMean, ← Fin.sum_univ_eq_sum_range (boxLine μ f x) n]
      simp only [boxLine_val]
    have hS : ∑ a : Fin n, ‖f (update x μ a) - boxLineMean μ f x‖ ^ 2 =
        ∑ k ∈ range n, ‖boxLine μ f x k - (n : ℝ)⁻¹ • ∑ y ∈ range n, boxLine μ f x y‖ ^ 2 := by
      rw [← hL, ← Fin.sum_univ_eq_sum_range (fun k ↦ ‖boxLine μ f x k - boxLineMean μ f x‖ ^ 2)]
      simp only [boxLine_val]
    have hE : boxLineEnergy μ f x =
        ∑ j ∈ range (n - 1), ‖boxLine μ f x (j + 1) - boxLine μ f x j‖ ^ 2 := by
      rw [boxLineEnergy, ← sum_filter]
      congr 1
      ext k
      simp only [mem_filter, mem_range]
      omega
    rw [hS, hE]
    exact sum_norm_sub_mean_sq_le_range (boxLine μ f x) n
  calc ∑ x, ‖f x - boxLineMean μ f x‖ ^ 2
      = (n : ℝ)⁻¹ * ∑ x, ∑ a : Fin n, ‖f (update x μ a) - boxLineMean μ f x‖ ^ 2 := by
        rw [h, inv_mul_cancel_left₀ hn.ne']
    _ ≤ (n : ℝ)⁻¹ * ∑ x, n ^ 2 / 8 * boxLineEnergy μ f x := by
        gcongr with x
        exact hline x
    _ = n ^ 2 / 8 * boxEnergy μ f := by
        rw [← mul_sum, sum_boxLineEnergy]
        field_simp

/-- **Averaging along `μ` does not increase the energy along `ν ≠ μ`** (Jensen). -/
theorem boxEnergy_boxLineMean_le [NeZero n] {μ ν : ι} (hνμ : ν ≠ μ) (f : (ι → Fin n) → E) :
    boxEnergy ν (boxLineMean μ f) ≤ boxEnergy ν f := by
  have hn : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_neZero n
  set G : (ι → Fin n) → ℝ := fun z ↦
    if h : (z ν : ℕ) + 1 < n then ‖f (update z ν ⟨z ν + 1, h⟩) - f z‖ ^ 2 else 0 with hG
  have h := sum_sum_update_eq G μ
  simp only [Fintype.card_fin, nsmul_eq_mul] at h
  have hJ : ∀ v : Fin n → E, ‖(n : ℝ)⁻¹ • ∑ a, v a‖ ^ 2 ≤ (n : ℝ)⁻¹ * ∑ a, ‖v a‖ ^ 2 :=
    fun v ↦ by
      rw [norm_smul, mul_pow, norm_inv, Real.norm_natCast]
      calc (n : ℝ)⁻¹ ^ 2 * ‖∑ a, v a‖ ^ 2 ≤ (n : ℝ)⁻¹ ^ 2 * (n * ∑ a, ‖v a‖ ^ 2) := by
            gcongr
            calc ‖∑ a, v a‖ ^ 2 ≤ (∑ a, ‖v a‖) ^ 2 := by
                  gcongr
                  exact norm_sum_le _ _
              _ ≤ #(univ : Finset (Fin n)) * ∑ a, ‖v a‖ ^ 2 := sq_sum_le_card_mul_sum_sq
              _ = n * ∑ a, ‖v a‖ ^ 2 := by rw [card_univ, Fintype.card_fin]
        _ = (n : ℝ)⁻¹ * ∑ a, ‖v a‖ ^ 2 := by
            field_simp
  have hpt : ∀ x, (if h : (x ν : ℕ) + 1 < n then
      ‖boxLineMean μ f (update x ν ⟨x ν + 1, h⟩) - boxLineMean μ f x‖ ^ 2 else 0) ≤
        (n : ℝ)⁻¹ * ∑ a, G (update x μ a) := by
    intro x
    have hGa : ∀ a, G (update x μ a) = if h : (x ν : ℕ) + 1 < n then
        ‖f (update (update x μ a) ν ⟨x ν + 1, h⟩) - f (update x μ a)‖ ^ 2 else 0 := fun a ↦ by
      simp only [hG, update_of_ne hνμ]
    simp only [hGa]
    split_ifs with hx
    · have hdiff : boxLineMean μ f (update x ν ⟨x ν + 1, hx⟩) - boxLineMean μ f x =
          (n : ℝ)⁻¹ • ∑ a, (f (update (update x μ a) ν ⟨x ν + 1, hx⟩) - f (update x μ a)) := by
        simp only [boxLineMean, sum_sub_distrib, smul_sub, update_comm hνμ]
      rw [hdiff]
      exact hJ _
    · simp
  calc boxEnergy ν (boxLineMean μ f) ≤ ∑ x, (n : ℝ)⁻¹ * ∑ a, G (update x μ a) :=
        sum_le_sum fun x _ ↦ hpt x
    _ = boxEnergy ν f := by
        rw [← mul_sum, h, inv_mul_cancel_left₀ hn.ne']
        rfl

/-- **The Poincaré inequality over the directions of `s`, with the constant `n ^ 2 / 8`**:
`∑_x ‖f x - P_s f x‖ ^ 2 ≤ (n ^ 2 / 8) ∑_{μ ∈ s} boxEnergy μ f`. -/
theorem sum_norm_sub_boxPartialMean_sq_le [NeZero n] (s : Finset ι) (f : (ι → Fin n) → E) :
    ∑ x, ‖f x - boxPartialMean s f x‖ ^ 2 ≤ n ^ 2 / 8 * ∑ μ ∈ s, boxEnergy μ f := by
  induction s using Finset.induction_on generalizing f with
  | empty => simp [boxPartialMean_empty]
  | insert μ s hμ ih =>
    have hc : ∀ x a, boxPartialMean (insert μ s) f (update x μ a) =
        boxPartialMean (insert μ s) f x :=
      fun x a ↦ boxPartialMean_update_of_mem (mem_insert_self μ s) f x a
    rw [sum_norm_sub_sq_eq_add_boxLineMean μ f _ hc, boxPartialMean_insert hμ, sum_insert hμ,
      mul_add]
    have h1 := sum_norm_sub_boxLineMean_sq_le μ f
    have h2 := ih (boxLineMean μ f)
    have h3 : ∑ ν ∈ s, boxEnergy ν (boxLineMean μ f) ≤ ∑ ν ∈ s, boxEnergy ν f :=
      sum_le_sum fun ν hν ↦ boxEnergy_boxLineMean_le (by rintro rfl; exact hμ hν) f
    have hn : (0 : ℝ) ≤ n ^ 2 / 8 := by positivity
    linarith [mul_le_mul_of_nonneg_left h3 hn]

/-- **The Poincaré inequality on a box with the constant `n ^ 2 / 8`**: with `m` the mean of `f`
over the `n ^ d` sites, `∑_x ‖f x - m‖ ^ 2 ≤ (n ^ 2 / 8) ∑_μ boxEnergy μ f`, for every number
`d = #ι` of directions. -/
theorem sum_norm_sub_mean_sq_le_div_eight_mul_boxEnergy [NeZero n] (f : (ι → Fin n) → E) :
    ∑ x, ‖f x - ((Fintype.card (ι → Fin n) : ℝ)⁻¹ • ∑ y, f y)‖ ^ 2 ≤
      n ^ 2 / 8 * ∑ μ, boxEnergy μ f := by
  simpa only [boxPartialMean_univ] using sum_norm_sub_boxPartialMean_sq_le univ f

end Inner
