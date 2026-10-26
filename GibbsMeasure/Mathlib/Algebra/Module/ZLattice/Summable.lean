/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Algebra.Module.ZLattice.Summable

/-!
# Summable powers and quadratic weights on integer lattices

Transport the host lattice summability theorem to the sup norm on `ι → ℤ`.
The regularized weight `(1 + a ‖l‖²)⁻ᵖ` is summable whenever `a > 0` and `2p > |ι|`.

Fourier decay and resolvent estimates consume the same lattice theorem.
-/

@[expose] public section

open Finset

/-! ### The lattice `p`-series -/

/-- A nonzero point of `ℤ^ι` has sup norm at least `1`. -/
theorem Int.one_le_norm_pi_of_ne_zero {ι : Type*} [Fintype ι] {l : ι → ℤ} (hl : l ≠ 0) :
    1 ≤ ‖l‖ := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hl
  refine le_trans ?_ (norm_le_pi_norm l i)
  rw [Int.norm_eq_abs, ← Int.cast_abs]
  exact_mod_cast Int.one_le_abs hi

/-- **The lattice `p`-series** `∑_{l ∈ ℤ^ι} ‖l‖^p < ∞` for `p < -|ι|` (sup norm; the `l = 0`
term is `0 ^ p = 0`): `ZLattice.summable_norm_rpow` for the standard lattice of `ℝ^ι`. -/
theorem summable_norm_rpow_int {ι : Type*} [Fintype ι] {p : ℝ}
    (hp : p < -(Fintype.card ι : ℝ)) : Summable fun l : ι → ℤ ↦ ‖l‖ ^ p := by
  set b := Pi.basisFun ℝ ι
  set L := Submodule.span ℤ (Set.range b)
  have hmem : ∀ l : ι → ℤ, (fun i ↦ (l i : ℝ)) ∈ L := fun l ↦
    (b.mem_span_iff_repr_mem ℤ _).2 fun i ↦ ⟨l i, by simp [b]⟩
  set φ : (ι → ℤ) → L := fun l ↦ ⟨fun i ↦ (l i : ℝ), hmem l⟩
  have hφ : Function.Injective φ := fun l l' h ↦ funext fun i ↦ by
    have : (l i : ℝ) = l' i := congrFun (congrArg Subtype.val h) i
    exact_mod_cast this
  have hrank : Module.finrank ℤ L = Fintype.card ι :=
    Module.finrank_eq_card_basis (b.restrictScalars ℤ)
  refine ((ZLattice.summable_norm_rpow L p (by rwa [hrank])).comp_injective hφ).congr fun l ↦ ?_
  change ‖(fun i ↦ (l i : ℝ))‖ ^ p = ‖l‖ ^ p
  congr 1

/-- A positive quadratic weight to power `-p` is summable on an integer lattice of dimension
strictly less than `2p`. -/
theorem summable_one_add_mul_norm_sq_rpow {ι : Type*} [Fintype ι] {a p : ℝ}
    (ha : 0 < a) (hp : (Fintype.card ι : ℝ) < 2 * p) :
    Summable fun l : ι → ℤ ↦ (1 + a * ‖l‖ ^ 2) ^ (-p) := by
  have hp0 : 0 < p := by
    have : (0 : ℝ) ≤ Fintype.card ι := Nat.cast_nonneg _
    linarith
  have hg : Summable fun l : ι → ℤ ↦
      a ^ (-p) * ‖l‖ ^ (-(2 * p)) + if l = 0 then 1 else 0 :=
    ((summable_norm_rpow_int (by linarith : -(2 * p) < -(Fintype.card ι : ℝ))).mul_left _).add
      (hasSum_ite_eq 0 (1 : ℝ)).summable
  refine hg.of_nonneg_of_le (fun l ↦ Real.rpow_nonneg (by positivity) _) fun l ↦ ?_
  by_cases hl : l = 0
  · subst l
    simp [Real.zero_rpow (by linarith : -(2 * p) ≠ 0)]
  · have hl0 : 0 < ‖l‖ := norm_pos_iff.2 hl
    rw [ite_eq_right_iff.mpr (fun h ↦ (hl h).elim), add_zero]
    calc (1 + a * ‖l‖ ^ 2) ^ (-p) ≤ (a * ‖l‖ ^ 2) ^ (-p) :=
          Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by linarith)
      _ = a ^ (-p) * ‖l‖ ^ (-(2 * p)) := by
          rw [Real.mul_rpow ha.le (sq_nonneg _), ← Real.rpow_natCast,
            ← Real.rpow_mul (norm_nonneg _)]
          congr 2
          push_cast
          ring
