/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Specification.ReflectionPositivity
public import GibbsMeasure.Specification.ReflectionPositivity.SlabTransfer

/-!
# The chessboard estimate from the Cauchy–Schwarz inequality at every wall

On a circle of `2N` cells, a word `α` assigns a letter to every cell. The **fold at the wall `w`**
(between the cells `w - 1` and `w`) keeps the word on the half `w, …, w + N - 1` and reflects it
onto the other half, `z ↦ 2w - 1 - z` (`wallFold`, `wallFold'` keeping the other half). If a
nonnegative functional `D` of the words satisfies the Cauchy–Schwarz inequality at **every** wall,
`D(α)² ≤ D(fold_w α) D(fold'_w α)`, then every word is dominated by the constant words of its
letters (`pow_le_prod_of_wallFold`):

`D(α)^{2N} ≤ ∏_z D(α_z, α_z, …, α_z)`.

No translation of the circle enters: the folds at all walls double a constant block until it fills
the circle (`isBlock_wallFold`, `const_of_wallFold`), Georgii's argument for Lemma (17.9) with the
shift replaced by the choice of the wall. This is the form needed when the walls are of two kinds
alternating around the circle (the coordinate walls at the multiples of a half-integer width,
alternately site planes and link planes; [VT] `eq:transfer-general`), whose wall group has no
translation by one cell but acts simply transitively on the cells. The extremal-word argument is
the chessboard estimate for a family of folds (`pow_card_le_prod_of_folds`,
`ReflectionPositivity/Chessboard.lean`), of which this and Georgii's Lemma (17.9) are instances.

For a functional `Z` on a commutative monoid, cell contents `Y_j` moved to the cell `z` by maps
`g j z`, and reflections `Θ_w` with `Θ_w (g j z x) = g j (2w - 1 - z) x`, the Cauchy–Schwarz
inequality of `Z` at every wall for the products of moved contents in the half above the wall
(at the folded words: the reflection split `sq_le_mul_of_reflection_split`, with
`prod_wallPlace_eq` its splitting) gives **the chessboard estimate in one direction**
(`norm_pow_prod_le_prod_wallPlace`):

`‖Z(∏_z g z z Y_z)‖^{2N} ≤ ∏_z ‖Z(∏_{z'} g z z' Y_z)‖`.

## References

* [Geo] H.-O. Georgii, *Gibbs Measures and Phase Transitions*, 2nd ed., Lemma (17.9).
* [FILS78] J. Fröhlich, R. Israel, E. H. Lieb, B. Simon, *Phase transitions and reflection
  positivity. I*, Comm. Math. Phys. 62 (1978), §4.
* [VT] *Volume transfer and component cumulants for lattice QED in three dimensions*
  (`QED3/Submanuscripts/Volume transfer (VT1)/VTM1.tex`), §3.1 (the cells of half-integer width,
  L586–614).
-/

@[expose] public section

open Finset

namespace MeasureTheory.GibbsMeasure

/-! ### Folds at the walls of a circle -/

section Combinatorics

variable {A : Type*} {N : ℕ}

/-- **The fold at the wall `w`** (between the cells `w - 1` and `w`): the word kept on the half
`w, …, w + N - 1` and reflected onto the other half by `z ↦ 2w - 1 - z`. -/
def wallFold (N : ℕ) (w : ZMod (2 * N)) (α : ZMod (2 * N) → A) : ZMod (2 * N) → A :=
  fun z ↦ if (z - w).val < N then α z else α (2 * w - 1 - z)

/-- **The fold at the wall `w` keeping the other half** `w - N, …, w - 1`. -/
def wallFold' (N : ℕ) (w : ZMod (2 * N)) (α : ZMod (2 * N) → A) : ZMod (2 * N) → A :=
  fun z ↦ if (z - w).val < N then α (2 * w - 1 - z) else α z

/-- **A block of `ℓ` letters `a`** starting at the cell `w`. -/
def IsBlock (N : ℕ) (a : A) (w : ZMod (2 * N)) (ℓ : ℕ) (α : ZMod (2 * N) → A) : Prop :=
  ∀ i < ℓ, α (w + i) = a

variable [NeZero N]

omit [NeZero N] in
theorem val_neg_natCast_of_pos {k : ℕ} (hk0 : 0 < k) (hk : k ≤ 2 * N) :
    (-(k : ZMod (2 * N))).val = 2 * N - k := by
  have h : -(k : ZMod (2 * N)) = ((2 * N - k : ℕ) : ZMod (2 * N)) := by
    rw [Nat.cast_sub hk, ZMod.natCast_self, zero_sub]
  rw [h]
  exact ZMod.val_natCast_of_lt (by omega)

/-- **The reflection at a wall exchanges the two halves**: `z` is above the wall `w` iff
`2w - 1 - z` is not. -/
theorem val_sub_lt_iff_reflect (w z : ZMod (2 * N)) :
    (2 * w - 1 - z - w).val < N ↔ ¬(z - w).val < N := by
  rw [show 2 * w - 1 - z - w = -1 - (z - w) by ring, val_neg_one_sub]
  have := ZMod.val_lt (z - w)
  omega

omit [NeZero N] in
/-- **The fold at a wall doubles a block** starting at the wall. -/
theorem isBlock_wallFold {a : A} {w : ZMod (2 * N)} {ℓ : ℕ} {α : ZMod (2 * N) → A} (hℓ : ℓ ≤ N)
    (h : IsBlock N a w ℓ α) : IsBlock N a (w - ℓ) (2 * ℓ) (wallFold N w α) := by
  intro i hi
  unfold wallFold
  by_cases hil : ℓ ≤ i
  · have e : w - ℓ + i = w + ((i - ℓ : ℕ) : ZMod (2 * N)) := by
      rw [Nat.cast_sub hil]
      ring
    rw [e, add_sub_cancel_left, ZMod.val_natCast_of_lt (by omega), ite_eq_left (by omega)]
    exact h _ (by omega)
  · have e : w - ℓ + i - w = -((ℓ - i : ℕ) : ZMod (2 * N)) := by
      rw [Nat.cast_sub (by omega)]
      ring
    rw [e, val_neg_natCast_of_pos (by omega) (by omega), ite_eq_right (by omega)]
    have e2 : 2 * w - 1 - (w - ℓ + i) = w + ((ℓ - i - 1 : ℕ) : ZMod (2 * N)) := by
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
      ring
    rw [e2]
    exact h _ (by omega)

/-- **A block filling the half above a wall folds to the constant word.** -/
theorem wallFold_eq_const {a : A} {w : ZMod (2 * N)} {α : ZMod (2 * N) → A}
    (h : IsBlock N a w N α) : wallFold N w α = fun _ ↦ a := by
  funext z
  unfold wallFold
  split_ifs with hz
  · have e : z = w + ((z - w).val : ZMod (2 * N)) := by
      rw [ZMod.natCast_zmod_val]
      ring
    rw [e]
    exact h _ hz
  · have hz' := (val_sub_lt_iff_reflect w z).2 hz
    have e : 2 * w - 1 - z = w + ((2 * w - 1 - z - w).val : ZMod (2 * N)) := by
      rw [ZMod.natCast_zmod_val]
      ring
    rw [e]
    exact h _ hz'

/-- **The inductive core**: a predicate on words stable under the folds at all walls holds at the
constant word of every letter of a word satisfying it. -/
theorem const_of_wallFold {P : (ZMod (2 * N) → A) → Prop}
    (hfold : ∀ w α, P α → P (wallFold N w α)) {α : ZMod (2 * N) → A} (hα : P α)
    (z₀ : ZMod (2 * N)) : P (fun _ ↦ α z₀) := by
  have hN : 0 < N := NeZero.pos N
  have key : ∀ k : ℕ, ∃ w γ, P γ ∧ IsBlock N (α z₀) w (min (2 ^ k) N) γ := by
    intro k
    induction k with
    | zero =>
      refine ⟨z₀, α, hα, fun i hi ↦ ?_⟩
      have : i = 0 := by simp at hi; omega
      subst this
      simp
    | succ k ih =>
      obtain ⟨w, γ, hγ, hb⟩ := ih
      refine ⟨w - (min (2 ^ k) N : ℕ), wallFold N w γ, hfold w γ hγ, fun i hi ↦
        isBlock_wallFold (min_le_right _ _) hb i ?_⟩
      have : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
      omega
  obtain ⟨w, γ, hγ, hb⟩ := key N
  rw [min_eq_right (Nat.lt_two_pow_self).le] at hb
  have h := hfold w γ hγ
  rwa [wallFold_eq_const hb] at h

/-- The reflection `z ↦ 2w - 1 - z` does not change a product over the circle. -/
theorem prod_reflect_eq (w : ZMod (2 * N)) (f : ZMod (2 * N) → ℝ) :
    ∏ z : ZMod (2 * N), f (2 * w - 1 - z) = ∏ z : ZMod (2 * N), f z :=
  Equiv.prod_comp (Equiv.subLeft (2 * w - 1)) f

/-- **The reference product is unchanged by folding at a wall.** -/
theorem prod_wallFold_mul_prod_wallFold' (Q : A → ℝ) (w : ZMod (2 * N)) (α : ZMod (2 * N) → A) :
    (∏ z, Q (wallFold N w α z)) * (∏ z, Q (wallFold' N w α z)) = (∏ z, Q (α z)) ^ 2 := by
  rw [← prod_mul_distrib]
  have h : ∀ z, Q (wallFold N w α z) * Q (wallFold' N w α z) =
      Q (α z) * Q (α (2 * w - 1 - z)) := fun z ↦ by
    unfold wallFold wallFold'
    split_ifs
    · rfl
    · ring
  rw [prod_congr rfl fun z _ ↦ h z, prod_mul_distrib, prod_reflect_eq w fun z ↦ Q (α z), sq]

variable {D : (ZMod (2 * N) → A) → ℝ}

/-- **The chessboard estimate from the Cauchy–Schwarz inequality at every wall**: for a nonnegative
functional `D` of the words over a finite alphabet with `D(α)² ≤ D(fold_w α) D(fold'_w α)` at
every wall `w`, `D(α)^{2N} ≤ ∏_z D(α_z, …, α_z)`. This is the chessboard estimate for a family of
folds (`pow_card_le_prod_of_folds`) at the folding pairs `(wallFold N w, wallFold' N w)` with the
constant reference words. -/
theorem pow_le_prod_of_wallFold [Finite A] (hD : ∀ α, 0 ≤ D α)
    (hCS : ∀ w α, D α ^ 2 ≤ D (wallFold N w α) * D (wallFold' N w α))
    (α : ZMod (2 * N) → A) :
    D α ^ (2 * N) ≤ ∏ z : ZMod (2 * N), D (fun _ ↦ α z) := by
  have h := pow_card_le_prod_of_folds (fun a _ ↦ a) (wallFold N) (wallFold' N) hD hCS
    (fun w β ↦ prod_wallFold_mul_prod_wallFold' (fun a ↦ D fun _ ↦ a) w β)
    (fun a ↦ by simp only [prod_const, card_univ])
    (fun β z ↦ const_of_wallFold
      (P := Relation.ReflTransGen (fun β γ ↦ ∃ w, γ = wallFold N w β) β)
      (fun w _ h ↦ h.tail ⟨w, rfl⟩) .refl z) α
  rwa [ZMod.card] at h

end Combinatorics

/-! ### The chessboard estimate in one direction from the walls -/

section Place

variable {𝒜 E : Type*} [CommMonoid 𝒜] [SeminormedAddCommGroup E] {N : ℕ} [NeZero N]

variable (N) in
/-- **The cells above the wall `w`**: `w, …, w + N - 1`. -/
def wallHalf (w : ZMod (2 * N)) : Finset (ZMod (2 * N)) :=
  univ.filter fun z ↦ (z - w).val < N

theorem mem_wallHalf {w z : ZMod (2 * N)} : z ∈ wallHalf N w ↔ (z - w).val < N := by
  simp [wallHalf]

/-- **A product over the circle of moved contents** is the reflection of the moved contents of the
reflected word above the wall times the moved contents above the wall: the reflection split
(`prod_eq_map_prod_filter_mul_prod_filter`) at the reflection `z ↦ 2w - 1 - z` of the cells. -/
theorem prod_wallPlace_eq (g : ZMod (2 * N) → ZMod (2 * N) → 𝒜 → 𝒜)
    (Θ : MulAut 𝒜) (w : ZMod (2 * N)) (hΘg : ∀ j z x, Θ (g j z x) = g j (2 * w - 1 - z) x)
    (Y : ZMod (2 * N) → 𝒜) (β : ZMod (2 * N) → ZMod (2 * N)) :
    ∏ z, g (β z) z (Y (β z)) =
      Θ (∏ z ∈ wallHalf N w, g (β (2 * w - 1 - z)) z (Y (β (2 * w - 1 - z)))) *
        ∏ z ∈ wallHalf N w, g (β z) z (Y (β z)) :=
  prod_eq_map_prod_filter_mul_prod_filter (fun z ↦ (z - w).val < N)
    (σ := fun z ↦ 2 * w - 1 - z) (t := id) (P := fun z j ↦ g j z (Y j))
    (fun z ↦ show 2 * w - 1 - (2 * w - 1 - z) = z by ring) (val_sub_lt_iff_reflect w)
    (fun _ ↦ rfl) (fun z j ↦ hΘg j z (Y j)) β

/-- **The chessboard estimate in one direction from the Cauchy–Schwarz inequality at every
wall** ([FILS78, §4], [Geo] Lemma (17.9)): for contents `Y_j` moved to the cell `z` by `g j z`,
reflections `Θ_w` with `Θ_w (g j z x) = g j (2w - 1 - z) x`, and the Cauchy–Schwarz inequality of
`Z` at every wall on the products of moved contents above it,
`‖Z(∏_z g z z Y_z)‖^{2N} ≤ ∏_z ‖Z(∏_{z'} g z z' Y_z)‖`. -/
theorem norm_pow_prod_le_prod_wallPlace (Z : 𝒜 → E) (g : ZMod (2 * N) → ZMod (2 * N) → 𝒜 → 𝒜)
    (Θ : ZMod (2 * N) → MulAut 𝒜) (hΘg : ∀ w j z x, Θ w (g j z x) = g j (2 * w - 1 - z) x)
    (Y : ZMod (2 * N) → 𝒜)
    (hCS : ∀ w (a b : ZMod (2 * N) → ZMod (2 * N)),
      ‖Z (Θ w (∏ z ∈ wallHalf N w, g (b z) z (Y (b z))) *
          ∏ z ∈ wallHalf N w, g (a z) z (Y (a z)))‖ ^ 2 ≤
        ‖Z (Θ w (∏ z ∈ wallHalf N w, g (a z) z (Y (a z))) *
          ∏ z ∈ wallHalf N w, g (a z) z (Y (a z)))‖ *
        ‖Z (Θ w (∏ z ∈ wallHalf N w, g (b z) z (Y (b z))) *
          ∏ z ∈ wallHalf N w, g (b z) z (Y (b z)))‖) :
    ‖Z (∏ z, g z z (Y z))‖ ^ (2 * N) ≤ ∏ z, ‖Z (∏ z', g z z' (Y z))‖ := by
  set D : (ZMod (2 * N) → ZMod (2 * N)) → ℝ := fun α ↦ ‖Z (∏ z, g (α z) z (Y (α z)))‖ with hD
  -- the Cauchy–Schwarz inequality at every wall for the folded words: the reflection split
  have h := pow_le_prod_of_wallFold (D := D) (fun α ↦ norm_nonneg _) (fun w α ↦
    sq_le_mul_of_reflection_split (fun x ↦ ‖Z x‖) (fun z ↦ (z - w).val < N)
      (σ := fun z ↦ 2 * w - 1 - z) (t := id) (Θ := Θ w) (P := fun z j ↦ g j z (Y j))
      (fun z ↦ show 2 * w - 1 - (2 * w - 1 - z) = z by ring) (val_sub_lt_iff_reflect w)
      (fun _ ↦ rfl) (fun z j ↦ hΘg w j z (Y j)) (hCS w) α) id
  simpa [hD] using h

end Place

end MeasureTheory.GibbsMeasure
