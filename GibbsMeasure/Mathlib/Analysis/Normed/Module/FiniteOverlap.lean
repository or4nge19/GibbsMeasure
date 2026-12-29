/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.Analysis.Normed.Module.Basic

/-!
# `ℓ²` bounds of finitely overlapping sums

Two Cauchy–Schwarz counts for finite sums of vectors in a real normed space `E`.

* **Finite overlap of columns** (`sum_norm_sum_smul_sq_le`): if at every point `x` at most `N` of
  the real columns `Ψ c` are nonzero, then
  `∑ₓ ‖∑_c Ψ_c(x) • b_c‖² ≤ N ∑_c ‖b_c‖² ∑ₓ Ψ_c(x)²`. The pointwise form is
  `norm_sum_smul_sq_le_card_mul`.
* **Jensen for sums along injective maps** (`sum_norm_sum_sum_sq_le`): for cells
  `{x ∈ S | π x = c}` of at most `N` points and maps `τ s`, `s < T`, injective on `S` and mapping
  `S` into `S`, if `‖f x s‖ ≤ g (τ s x)` then
  `∑_c ‖∑_{x ∈ S, π x = c} ∑_{s < T} f x s‖² ≤ N T² ∑_{x ∈ S} g(x)²`.
  On a lattice, with the blocks as cells and the translations along a direction as `τ`, this is
  the `ℓ²` bound of the line averages of a block.

Searched (pin `d13f23b7`): `sq_sum_le_card_mul_sum_sq` (`Mathlib/Algebra/Order/Chebyshev.lean`)
is the scalar Cauchy–Schwarz used here; `Finset.sum_le_sum_of_injOn` the reindexing; the carrier's
`sum_norm_sq_apply_le_of_local` (`Normed/Module/LocalSchur`) is the Schur test for an operator
norm, not for a family of columns.

Intended home: `Mathlib/Analysis/Normed/Module/`.
-/

@[expose] public section

open Finset

variable {X C E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]

/-- **A sum with few nonzero coefficients** (Cauchy–Schwarz on the nonzero terms):
`‖∑_{c ∈ s} a_c • b_c‖² ≤ #{c ∈ s | a_c ≠ 0} ∑_{c ∈ s} a_c² ‖b_c‖²`. -/
theorem norm_sum_smul_sq_le_card_mul (s : Finset C) (a : C → ℝ) (b : C → E) :
    ‖∑ c ∈ s, a c • b c‖ ^ 2 ≤ #{c ∈ s | a c ≠ 0} * ∑ c ∈ s, a c ^ 2 * ‖b c‖ ^ 2 := by
  set t := {c ∈ s | a c ≠ 0}
  have hsum : ∑ c ∈ s, a c • b c = ∑ c ∈ t, a c • b c :=
    (sum_subset (filter_subset _ s) fun c hc hct ↦ by
      rw [show a c = 0 from by_contra fun h ↦ hct (mem_filter.2 ⟨hc, h⟩), zero_smul]).symm
  have hle : ‖∑ c ∈ t, a c • b c‖ ≤ ∑ c ∈ t, |a c| * ‖b c‖ :=
    (norm_sum_le _ _).trans (sum_le_sum fun c _ ↦ by rw [norm_smul, Real.norm_eq_abs])
  have hsq : (∑ c ∈ t, |a c| * ‖b c‖) ^ 2 ≤ #t * ∑ c ∈ t, (|a c| * ‖b c‖) ^ 2 :=
    sq_sum_le_card_mul_sum_sq
  have hsub : ∑ c ∈ t, (|a c| * ‖b c‖) ^ 2 ≤ ∑ c ∈ s, a c ^ 2 * ‖b c‖ ^ 2 := by
    refine (sum_le_sum_of_subset_of_nonneg (filter_subset _ s) fun _ _ _ ↦ sq_nonneg _).trans_eq
      (sum_congr rfl fun c _ ↦ ?_)
    rw [mul_pow, sq_abs]
  rw [hsum]
  calc ‖∑ c ∈ t, a c • b c‖ ^ 2 ≤ (∑ c ∈ t, |a c| * ‖b c‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hle 2
    _ ≤ #t * ∑ c ∈ t, (|a c| * ‖b c‖) ^ 2 := hsq
    _ ≤ #t * ∑ c ∈ s, a c ^ 2 * ‖b c‖ ^ 2 := mul_le_mul_of_nonneg_left hsub (Nat.cast_nonneg _)

/-- **Finitely overlapping columns**: if at every point of `t` at most `N` of the columns
`Ψ c` are nonzero, `∑_{x ∈ t} ‖∑_c Ψ_c(x) • b_c‖² ≤ N ∑_c ‖b_c‖² ∑_{x ∈ t} Ψ_c(x)²`. -/
theorem sum_norm_sum_smul_sq_le [Fintype C] (t : Finset X) (Ψ : C → X → ℝ) (b : C → E) {N : ℕ}
    (hN : ∀ x ∈ t, #{c | Ψ c x ≠ 0} ≤ N) :
    ∑ x ∈ t, ‖∑ c, Ψ c x • b c‖ ^ 2 ≤ N * ∑ c, ‖b c‖ ^ 2 * ∑ x ∈ t, Ψ c x ^ 2 := by
  calc ∑ x ∈ t, ‖∑ c, Ψ c x • b c‖ ^ 2
      ≤ ∑ x ∈ t, (N : ℝ) * ∑ c, Ψ c x ^ 2 * ‖b c‖ ^ 2 := sum_le_sum fun x hx ↦
        (norm_sum_smul_sq_le_card_mul univ (Ψ · x) b).trans (mul_le_mul_of_nonneg_right
          (by exact_mod_cast hN x hx) (sum_nonneg fun _ _ ↦ by positivity))
    _ = N * ∑ c, ‖b c‖ ^ 2 * ∑ x ∈ t, Ψ c x ^ 2 := by
        rw [← mul_sum, sum_comm]
        congr 1
        exact sum_congr rfl fun c _ ↦ by
          rw [mul_sum]; exact sum_congr rfl fun x _ ↦ mul_comm _ _

omit [NormedSpace ℝ E] in
/-- **Jensen for sums along injective maps**: for cells `{x ∈ S | π x = c}` of at most `N` points
and maps `τ s`, `s < T`, injective on `S` and mapping `S` into itself, if `‖f x s‖ ≤ g (τ s x)`,
then `∑_{c ∈ P} ‖∑_{x ∈ S, π x = c} ∑_{s < T} f x s‖² ≤ N T² ∑_{x ∈ S} g(x)²`. -/
theorem sum_norm_sum_sum_sq_le [DecidableEq C] (S : Finset X) (P : Finset C)
    (π : X → C) {N T : ℕ} (hN : ∀ c ∈ P, #{x ∈ S | π x = c} ≤ N) (τ : ℕ → X → X)
    (hτS : ∀ s < T, ∀ x ∈ S, τ s x ∈ S) (hτ : ∀ s < T, Set.InjOn (τ s) S)
    (f : X → ℕ → E) (g : X → ℝ) (hfg : ∀ x ∈ S, ∀ s < T, ‖f x s‖ ≤ g (τ s x)) :
    ∑ c ∈ P, ‖∑ x ∈ S with π x = c, ∑ s ∈ range T, f x s‖ ^ 2 ≤
      N * T ^ 2 * ∑ x ∈ S, g x ^ 2 := by
  classical
  have hcell : ∀ c ∈ P, ‖∑ x ∈ S with π x = c, ∑ s ∈ range T, f x s‖ ^ 2 ≤
      N * T * ∑ x ∈ S with π x = c, ∑ s ∈ range T, g (τ s x) ^ 2 := by
    intro c hc
    rw [← sum_product']
    have h1 : ‖∑ p ∈ (S.filter fun x ↦ π x = c) ×ˢ range T, f p.1 p.2‖ ≤
        ∑ p ∈ (S.filter fun x ↦ π x = c) ×ˢ range T, g (τ p.2 p.1) :=
      (norm_sum_le _ _).trans (sum_le_sum fun p hp ↦ by
        rw [mem_product, mem_filter, mem_range] at hp
        exact hfg p.1 hp.1.1 p.2 hp.2)
    have h2 := sq_sum_le_card_mul_sum_sq (s := (S.filter fun x ↦ π x = c) ×ˢ range T)
      (f := fun p ↦ g (τ p.2 p.1))
    rw [card_product, card_range] at h2
    have hc' : ((#{x ∈ S | π x = c} * T : ℕ) : ℝ) ≤ N * T := by
      exact_mod_cast Nat.mul_le_mul_right T (hN c hc)
    calc ‖∑ p ∈ (S.filter fun x ↦ π x = c) ×ˢ range T, f p.1 p.2‖ ^ 2
        ≤ (∑ p ∈ (S.filter fun x ↦ π x = c) ×ˢ range T, g (τ p.2 p.1)) ^ 2 := by
          refine pow_le_pow_left₀ (norm_nonneg _) h1 2
      _ ≤ _ := h2
      _ ≤ N * T * ∑ p ∈ (S.filter fun x ↦ π x = c) ×ˢ range T, g (τ p.2 p.1) ^ 2 :=
          mul_le_mul_of_nonneg_right hc' (sum_nonneg fun _ _ ↦ sq_nonneg _)
      _ = N * T * ∑ x ∈ S with π x = c, ∑ s ∈ range T, g (τ s x) ^ 2 := by
          rw [sum_product]
  have hfib : ∑ c ∈ P, ∑ x ∈ S with π x = c, ∑ s ∈ range T, g (τ s x) ^ 2 ≤
      ∑ x ∈ S, ∑ s ∈ range T, g (τ s x) ^ 2 := by
    have e : ∀ c ∈ P, (S.filter fun x ↦ π x = c) =
        ((S.filter fun x ↦ π x ∈ P).filter fun x ↦ π x = c) := by
      intro c hc
      ext x
      simp only [mem_filter]
      exact ⟨fun h ↦ ⟨⟨h.1, h.2 ▸ hc⟩, h.2⟩, fun h ↦ ⟨h.1.1, h.2⟩⟩
    calc ∑ c ∈ P, ∑ x ∈ S with π x = c, ∑ s ∈ range T, g (τ s x) ^ 2
        = ∑ c ∈ P, ∑ x ∈ (S.filter fun x ↦ π x ∈ P) with π x = c,
            ∑ s ∈ range T, g (τ s x) ^ 2 := sum_congr rfl fun c hc ↦ by rw [e c hc]
      _ = ∑ x ∈ S with π x ∈ P, ∑ s ∈ range T, g (τ s x) ^ 2 :=
          sum_fiberwise_of_maps_to (fun x hx ↦ (mem_filter.1 hx).2) _
      _ ≤ ∑ x ∈ S, ∑ s ∈ range T, g (τ s x) ^ 2 :=
          sum_le_sum_of_subset_of_nonneg (filter_subset _ S) fun _ _ _ ↦
            sum_nonneg fun _ _ ↦ sq_nonneg _
  have hshift : ∑ x ∈ S, ∑ s ∈ range T, g (τ s x) ^ 2 ≤ T * ∑ x ∈ S, g x ^ 2 := by
    calc ∑ x ∈ S, ∑ s ∈ range T, g (τ s x) ^ 2 = ∑ s ∈ range T, ∑ x ∈ S, g (τ s x) ^ 2 :=
          sum_comm
      _ ≤ ∑ _s ∈ range T, ∑ x ∈ S, g x ^ 2 := sum_le_sum fun s hs ↦ by
          refine sum_le_sum_of_injOn (τ s) (hτ s (mem_range.1 hs)) (fun a ha ↦ ?_)
            (fun x _ ↦ le_rfl) fun _ _ _ ↦ sq_nonneg _
          obtain ⟨y, hy, rfl⟩ := mem_image.1 ha
          exact hτS s (mem_range.1 hs) y hy
      _ = T * ∑ x ∈ S, g x ^ 2 := by rw [sum_const, card_range, nsmul_eq_mul]
  calc ∑ c ∈ P, ‖∑ x ∈ S with π x = c, ∑ s ∈ range T, f x s‖ ^ 2
      ≤ ∑ c ∈ P, N * T * ∑ x ∈ S with π x = c, ∑ s ∈ range T, g (τ s x) ^ 2 :=
        sum_le_sum hcell
    _ = N * T * ∑ c ∈ P, ∑ x ∈ S with π x = c, ∑ s ∈ range T, g (τ s x) ^ 2 := by
        rw [mul_sum]
    _ ≤ N * T * (T * ∑ x ∈ S, g x ^ 2) := by
        gcongr
        exact hfib.trans hshift
    _ = N * T ^ 2 * ∑ x ∈ S, g x ^ 2 := by ring
