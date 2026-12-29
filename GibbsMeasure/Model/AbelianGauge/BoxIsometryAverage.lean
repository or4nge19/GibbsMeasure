/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Specification.RandomField.WallGroup
public import GibbsMeasure.Mathlib.Analysis.SpecialFunctions.Pow.LatticeSum

/-!
# The box averages over the lattice isometries

The lattice isometries `x ↦ v + r x` of `ℤ^d` (`AffineSignedPerm (Fin d)`, `v ∈ ℤ^d`, `r` a signed
permutation) act on `k`-cochain fields by the oriented pullback `g^* F = fieldPull g k F`, a right
action (`fieldPull_mul`); a function `Ψ` of fields is moved by `(g Ψ)(F) = Ψ (g^* F)`, a left
action. For the box `Λ_ℓ = [-ℓ, ℓ]^d` (`LatticeSum.box d ℓ`) this file defines the average of
the moved functions over the isometries `τ_x g₀` with translation part `x ∈ Λ_ℓ` and linear part
`g₀` in the point group `O = SignedPerm (Fin d)` (`boxIsometryAverage`),

  `(h_ℓ Ψ)(F) = (|O| |Λ_ℓ|)⁻¹ ∑_{g₀ ∈ O} ∑_{x ∈ Λ_ℓ} Ψ ((τ_x g₀)^* F)`,

the weights `h_{α,ℓ}` of [QCM1, Theorem 7.4, proof Step 3] (`QED3/QED3_supplement.tex`
L6033–6036, with the action of L6005; there `d = 3`, `k = 2` and `|O| = |O_cub| = 48`), and
proves their first properties:

* `card_signedPerm_fin_three`: `|O_cub| = 48`; `boxIsometryAverage_eq_printed`: at `d = 3` the
  normaliser is the printed `48 |Λ_ℓ|`, `|Λ_ℓ| = (2ℓ + 1)³`;
* `boxIsometryAverage_const`, `boxIsometryAverage_mono`, `sum_boxIsometryAverage`: the average of a
  constant is the constant; the average is monotone and additive in `Ψ`;
* `boxIsometryAverage_nonneg`, `sum_boxIsometryAverage_le_one`: **`h_α ≥ 0` and
  `∑_α h_α ≤ 1`** for `Ψ_α ≥ 0` with `∑_α Ψ_α ≤ 1` ([QCM1, Theorem 7.4, proof Step 3], L6037);
* `boxIsometryAverage_inv_one_add_sq`: a witness: for `Ψ(F) = (1 + F_σ²)⁻¹` the weight is `1` at
  `F = 0` and `1/2` at the field equal to `1` on every cell.

The definition carries no hypothesis on `Ψ`; the locality of `Ψ` ([QCM1] L6003) enters only the
derivative bounds of the weights.
-/

@[expose] public section

open Finset SemidirectProduct CubicalCochain

namespace AffineSignedPerm

/-- **The box average over the lattice isometries**: for a function `Ψ` of `k`-cochain fields on
`ℤ^d`, `(h_ℓ Ψ)(F) = (|O| |Λ_ℓ|)⁻¹ ∑_{g₀ ∈ O} ∑_{x ∈ Λ_ℓ} Ψ ((τ_x g₀)^* F)`, the average of the
moved functions `(τ_x g₀) Ψ = Ψ ∘ (τ_x g₀)^*` over the signed permutations `g₀` and the
translations `τ_x` by the points of the box `Λ_ℓ = [-ℓ, ℓ]^d`. At `d = 3`, `k = 2` these are the
weights `h_{α,ℓ}` of [QCM1, Theorem 7.4, proof Step 3] (`QED3/QED3_supplement.tex` L6033–6036;
`boxIsometryAverage_eq_printed`).

Label RV115-f. "AS PRINTED at d = 3, k = 2; GENERALISATION; READING on C(n). QCM1 Theorem 7.4,
proof Step 3, L6033–6036 with L6005, L5996: h_ℓΨ(F) = (48|Λ_ℓ|)⁻¹ Σ_{g₀ ∈ O_cub} Σ_{x ∈ Λ_ℓ}
Ψ((τ_x g₀)^*F), g^* the oriented pullback. Defined in every dimension and degree, with no
hypothesis on Ψ. READING: on C(n) the field is the periodic extension of the torus field strength
(L6004, L2402–2405), on even sides n = 2N." -/
noncomputable def boxIsometryAverage (d ℓ k : ℕ)
    (Ψ : (CubicalCell (Fin d → ℤ) (Fin d) k → ℝ) → ℝ)
    (F : CubicalCell (Fin d → ℤ) (Fin d) k → ℝ) : ℝ :=
  ((Fintype.card (SignedPerm (Fin d)) * #(LatticeSum.box d ℓ) : ℕ) : ℝ)⁻¹ *
    ∑ g₀ : SignedPerm (Fin d), ∑ x ∈ LatticeSum.box d ℓ,
      Ψ (fieldPull ((inl (Multiplicative.ofAdd x) * inr g₀ : AffineSignedPerm (Fin d))) k F)

/-- The point group and the box are non-empty: the normaliser of `boxIsometryAverage` is
positive. -/
theorem card_signedPerm_mul_card_box_pos (d ℓ : ℕ) :
    0 < Fintype.card (SignedPerm (Fin d)) * #(LatticeSum.box d ℓ) :=
  Nat.mul_pos Fintype.card_pos (card_pos.2 ⟨0, LatticeSum.mem_box.2 fun i ↦ by simp⟩)

/-- **The order of the cubic group** `O_cub = SignedPerm (Fin 3)`: `2³ · 3! = 48`. -/
theorem card_signedPerm_fin_three : Fintype.card (SignedPerm (Fin 3)) = 48 := by
  rw [← Nat.card_eq_fintype_card, SignedPerm.card, Nat.card_eq_fintype_card, Fintype.card_fin]
  rfl

variable {d : ℕ}

/-- **The printed normaliser** ([QCM1, Theorem 7.4, proof Step 3], L6035): at `d = 3`,
`h_ℓ Ψ = (48 |Λ_ℓ|)⁻¹ ∑_{g₀ ∈ O_cub} ∑_{x ∈ Λ_ℓ} (τ_x g₀) Ψ` with `|Λ_ℓ| = (2ℓ + 1)³`. -/
theorem boxIsometryAverage_eq_printed (ℓ k : ℕ)
    (Ψ : (CubicalCell (Fin 3 → ℤ) (Fin 3) k → ℝ) → ℝ) (F : CubicalCell (Fin 3 → ℤ) (Fin 3) k → ℝ) :
    boxIsometryAverage 3 ℓ k Ψ F = (48 * (2 * ℓ + 1) ^ 3 : ℝ)⁻¹ *
      ∑ g₀ : SignedPerm (Fin 3), ∑ x ∈ LatticeSum.box 3 ℓ,
        Ψ (fieldPull ((inl (Multiplicative.ofAdd x) * inr g₀ : AffineSignedPerm (Fin 3))) k F) := by
  rw [boxIsometryAverage, card_signedPerm_fin_three, LatticeSum.card_box_eq]
  push_cast
  rfl

/-- **The average of a constant** is the constant. -/
theorem boxIsometryAverage_const (ℓ k : ℕ) (c : ℝ) (F : CubicalCell (Fin d → ℤ) (Fin d) k → ℝ) :
    boxIsometryAverage d ℓ k (fun _ ↦ c) F = c := by
  have hA : ((Fintype.card (SignedPerm (Fin d)) * #(LatticeSum.box d ℓ) : ℕ) : ℝ) ≠ 0 := by
    exact_mod_cast (card_signedPerm_mul_card_box_pos d ℓ).ne'
  have hs : ∑ _g₀ : SignedPerm (Fin d), ∑ _x ∈ LatticeSum.box d ℓ, c =
      ((Fintype.card (SignedPerm (Fin d)) * #(LatticeSum.box d ℓ) : ℕ) : ℝ) * c := by
    simp only [sum_const, card_univ, nsmul_eq_mul, Nat.cast_mul, mul_assoc]
  rw [boxIsometryAverage, hs, ← mul_assoc, inv_mul_cancel₀ hA, one_mul]

/-- The average is `c` when every moved value is `c`. -/
theorem boxIsometryAverage_eq_of_forall (ℓ k : ℕ)
    {Ψ : (CubicalCell (Fin d → ℤ) (Fin d) k → ℝ) → ℝ} {F : CubicalCell (Fin d → ℤ) (Fin d) k → ℝ}
    {c : ℝ} (h : ∀ g : AffineSignedPerm (Fin d), Ψ (fieldPull g k F) = c) :
    boxIsometryAverage d ℓ k Ψ F = c := by
  have e : boxIsometryAverage d ℓ k Ψ F = boxIsometryAverage d ℓ k (fun _ ↦ c) F := by
    simp only [boxIsometryAverage, h]
  rw [e, boxIsometryAverage_const]

/-- **Monotonicity** in `Ψ`. -/
theorem boxIsometryAverage_mono (ℓ k : ℕ)
    {Ψ Φ : (CubicalCell (Fin d → ℤ) (Fin d) k → ℝ) → ℝ} (h : ∀ G, Ψ G ≤ Φ G)
    (F : CubicalCell (Fin d → ℤ) (Fin d) k → ℝ) :
    boxIsometryAverage d ℓ k Ψ F ≤ boxIsometryAverage d ℓ k Φ F :=
  mul_le_mul_of_nonneg_left (sum_le_sum fun _ _ ↦ sum_le_sum fun _ _ ↦ h _) (by positivity)

/-- **Additivity** in `Ψ`: the sum of the averages is the average of the sum. -/
theorem sum_boxIsometryAverage {α : Type*} (s : Finset α) (ℓ k : ℕ)
    (Ψ : α → (CubicalCell (Fin d → ℤ) (Fin d) k → ℝ) → ℝ)
    (F : CubicalCell (Fin d → ℤ) (Fin d) k → ℝ) :
    ∑ a ∈ s, boxIsometryAverage d ℓ k (Ψ a) F =
      boxIsometryAverage d ℓ k (fun G ↦ ∑ a ∈ s, Ψ a G) F := by
  simp only [boxIsometryAverage, ← mul_sum]
  congr 1
  rw [sum_comm]
  exact sum_congr rfl fun _ _ ↦ sum_comm

/-- **`h_α ≥ 0`** ([QCM1, Theorem 7.4, proof Step 3], L6037): the average of a nonnegative
function is nonnegative. -/
theorem boxIsometryAverage_nonneg (ℓ k : ℕ) {Ψ : (CubicalCell (Fin d → ℤ) (Fin d) k → ℝ) → ℝ}
    (h : ∀ G, 0 ≤ Ψ G) (F : CubicalCell (Fin d → ℤ) (Fin d) k → ℝ) :
    0 ≤ boxIsometryAverage d ℓ k Ψ F := by
  simpa only [boxIsometryAverage_const] using
    boxIsometryAverage_mono ℓ k (Ψ := fun _ ↦ 0) h F

/-- **`∑_α h_α ≤ 1`** ([QCM1, Theorem 7.4, proof Step 3], L6037): if `∑_α Ψ_α ≤ 1`, the averages
satisfy `∑_α h_ℓ Ψ_α ≤ 1`. -/
theorem sum_boxIsometryAverage_le_one {α : Type*} (s : Finset α) (ℓ k : ℕ)
    {Ψ : α → (CubicalCell (Fin d → ℤ) (Fin d) k → ℝ) → ℝ} (h : ∀ G, ∑ a ∈ s, Ψ a G ≤ 1)
    (F : CubicalCell (Fin d → ℤ) (Fin d) k → ℝ) :
    ∑ a ∈ s, boxIsometryAverage d ℓ k (Ψ a) F ≤ 1 := by
  rw [sum_boxIsometryAverage]
  simpa only [boxIsometryAverage_const] using
    boxIsometryAverage_mono ℓ k (Φ := fun _ ↦ 1) h F

/-- **A witness**: for the local function `Ψ(F) = (1 + F_σ²)⁻¹` (`0 < Ψ ≤ 1`) the weight is `1`
at `F = 0` and `1/2` at the field equal to `1` on every cell (the pulled-back field is `±1`). -/
theorem boxIsometryAverage_inv_one_add_sq (ℓ k : ℕ) (σ : CubicalCell (Fin d → ℤ) (Fin d) k) :
    boxIsometryAverage d ℓ k (fun G ↦ (1 + G σ ^ 2)⁻¹) 0 = 1 ∧
      boxIsometryAverage d ℓ k (fun G ↦ (1 + G σ ^ 2)⁻¹) (fun _ ↦ 1) = 1 / 2 := by
  refine ⟨boxIsometryAverage_eq_of_forall ℓ k fun g ↦ by simp, ?_⟩
  refine boxIsometryAverage_eq_of_forall ℓ k fun g ↦ ?_
  rcases orientation_eq_one_or_neg_one (dirs g) (signs g) (σ.dirs : Finset (Fin d)) with h | h <;>
    · rw [fieldPull_apply, h]
      norm_num

end AffineSignedPerm
