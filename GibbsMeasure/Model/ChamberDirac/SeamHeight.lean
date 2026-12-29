/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.ChamberDirac.SeamTwist

/-!
# Block heights of the level-zero operator across a seam

On `ℤ/N`, `N = L N'`, with blocks of side `L`, the **block height**
`H(v) = 2 (L - 1) ⌊v / L⌋ + (v mod L)` (`ZMod.blockHeight`) rises by `1` along a step inside a
block and by `L - 1` along a step into the next block; a step across the seam `-1 → 0` lowers it by
`2 (N' - 1)(L - 1) + (L - 1)`, which the period `2 N' (L - 1)` times `ZMod.seamWind` restores
(`ZMod.blockHeight_add_one`). For the zero-field level-zero operator
`K = D + c Π_L` (`chamberDiracC` at the link field `1`, unit-phase block means of aligned blocks of
side `L`, `IsTorusBlocks`), every nonzero entry `(a, b)` has height increment
`δ(a, b) = H(b) - H(a) + 2 N' (L - 1) seamWind(a, b)` (in the coordinate `μ₀`) of absolute value at
most `L - 1` (`abs_blockHeight_sub_le`). The entries with `δ = L - 1` are the penalty entries from
the first layer `x_{μ₀} ≡ 0` to the last layer `x_{μ₀} ≡ L - 1` of a block and the hops out of
the last layer into the next block along `+e_{μ₀}` (`ite_blockHeight_eq_penalty_add_crossing`,
`L ≥ 3`). This is step (G-c) of the certificate of Divergences QED3-CHAR-EVENNESS: with
`Matrix.sum_det_submatrix_twist_of_mul_eq` at `d = L - 1`, `j = 2 N'`, the principal-minor sums
`e_j` of the operator twisted by a character along `μ₀` do not depend on the character for
`j < 2 N'`, and at `j = 2 N'` they depend on it only through these entries.

## Main results

* `ZMod.blockHeight`, `ZMod.blockHeight_add_one`, `ZMod.blockHeight_sub_one`,
  `ZMod.blockHeight_of_div_eq` (in `AbelianGauge/QuasiPeriodic`).
* `chamberNeighbor_fst_apply_cases`: the `μ₀`-coordinate along a chamber bond.
* `abs_blockHeight_sub_le`, `ite_blockHeight_eq_penalty_add_crossing`.

Inputs at their homes: `chamberDiracC_apply_eq_zero`, `chamberDiracC_one_apply_of_last`
(`ChamberDirac/ComplexLinkField`). `chamberNeighbor_fst_apply_cases` stays here: it is stated at
the torus projection `torusCast N`, which `Model/ChamberDirac` does not import.
-/

@[expose] public section

noncomputable section

open Finset Function Matrix CubicalCell ZMod

namespace ZMod

variable {N : ℕ}

end ZMod

namespace AffineSignedPerm

section Height

variable {n N : ℕ}

/-- **The `μ₀`-coordinate along a chamber bond**: it rises by one along an external bond moving
along `+e_{μ₀}`, drops by one along `-e_{μ₀}`, and is unchanged otherwise. -/
theorem chamberNeighbor_fst_apply_cases (x : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)))
    (i : Fin (n + 2)) (μ₀ : Fin (n + 1)) :
    (i = Fin.last (n + 1) ∧ x.2.right 0 = μ₀ ∧ x.2.left μ₀ = 1 ∧
        (chamberNeighbor (torusCast N) x i).1 μ₀ = x.1 μ₀ + 1) ∨
      (i = Fin.last (n + 1) ∧ x.2.right 0 = μ₀ ∧ x.2.left μ₀ = -1 ∧
        (chamberNeighbor (torusCast N) x i).1 μ₀ = x.1 μ₀ - 1) ∨
      (¬(i = Fin.last (n + 1) ∧ x.2.right 0 = μ₀) ∧
        (chamberNeighbor (torusCast N) x i).1 μ₀ = x.1 μ₀) := by
  by_cases hi : i = Fin.last (n + 1)
  · subst hi
    have hy := chamberNeighbor_last_fst (torusCast N) x
    rw [torusCast_single] at hy
    by_cases hμ : x.2.right 0 = μ₀
    · rw [hμ] at hy
      rcases Int.units_eq_one_or (x.2.left μ₀) with hs | hs
      · refine Or.inl ⟨rfl, hμ, hs, ?_⟩
        rw [hy, hs]
        simp
      · refine Or.inr (Or.inl ⟨rfl, hμ, hs, ?_⟩)
        rw [hy, hs]
        simp [sub_eq_add_neg]
    · refine Or.inr (Or.inr ⟨fun h ↦ hμ h.2, ?_⟩)
      rw [hy, Pi.add_apply, Pi.smul_apply, Pi.single_eq_of_ne (Ne.symm hμ), smul_zero, add_zero]
  · exact Or.inr (Or.inr ⟨fun h ↦ hi h.1, by rw [chamberNeighbor_fst_of_ne _ x hi]⟩)

variable {s : Type*} [DecidableEq s]
  (γ : Fin (n + 1) → Matrix s s ℂ) (w : Fin (n + 2) → ℝ) (ρ M : ℝ)

variable [NeZero N] {B : Type*} [DecidableEq B] {β : (Fin (n + 1) → ZMod N) → B}

/-- **The height increments of the level-zero operator are at most `L - 1`**: every nonzero entry
`(a, b)` of `D + c Π_L` (zero field, aligned blocks of side `L`, `N = L N'`, `N' ≥ 2`) has
`|H(b) - H(a) + 2 N' (L - 1) seamWind(a, b)| ≤ L - 1` in the coordinate `μ₀`. -/
theorem abs_blockHeight_sub_le {L N' : ℕ} (hL : 2 ≤ L) (hN' : 2 ≤ N') (hNL : L * N' = N)
    (hβ : IsTorusBlocks L β) (μ₀ : Fin (n + 1)) (c : ℂ)
    (a b : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s)
    (h : (chamberDiracC (torusCast N) γ w ρ M (fun _ ↦ 1) + c • blockMeanUnits (s := s)
      (fun v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) ↦ β v.1) 1) a b ≠ 0) :
    |blockHeight L (b.1.1 μ₀) - blockHeight L (a.1.1 μ₀) +
      ((2 * N' * (L - 1) : ℕ) : ℤ) * seamWind (a.1.1 μ₀) (b.1.1 μ₀)| ≤ ((L - 1 : ℕ) : ℤ) := by
  have hN : 2 < N := by
    have := Nat.mul_le_mul hL hN'
    omega
  have hL0 : 0 < L := by omega
  have hL1 : (1 : ℤ) ≤ ((L - 1 : ℕ) : ℤ) := by omega
  rw [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] at h
  by_cases hb : β a.1.1 = β b.1.1
  · rw [blockHeight_of_div_eq hN' hL0 hNL ((hβ.2 _ _).1 hb μ₀)]
    have := Nat.mod_lt (a.1.1 μ₀).val hL0
    have := Nat.mod_lt (b.1.1 μ₀).val hL0
    rw [abs_le]
    constructor <;> omega
  · have hbm : blockMeanUnits (s := s)
        (fun v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) ↦ β v.1) 1 a b = 0 := by
      simp only [blockMeanUnits_apply, hb, false_and, ite_false]
    rw [hbm, mul_zero, add_zero] at h
    by_cases hab : a = b
    · subst hab
      rw [sub_self, seamWind_self (by omega), mul_zero, add_zero, abs_zero]
      omega
    by_cases hex : ∃ i, chamberNeighbor (torusCast N) a.1 i = b.1
    · obtain ⟨i, hi⟩ := hex
      rcases chamberNeighbor_fst_apply_cases a.1 i μ₀ with
        ⟨-, -, -, h1⟩ | ⟨-, -, -, h1⟩ | ⟨-, h1⟩ <;> rw [hi] at h1 <;> rw [h1]
      · rw [blockHeight_add_one hN hL0 hNL]
        split_ifs <;> rw [abs_le] <;> constructor <;> omega
      · rw [blockHeight_sub_one hN hL0 hNL]
        split_ifs <;> rw [abs_le] <;> constructor <;> omega
      · rw [sub_self, seamWind_self (by omega), mul_zero, add_zero, abs_zero]
        omega
    · exact absurd (chamberDiracC_apply_eq_zero γ w ρ M _ _ hab fun i hi ↦ hex ⟨i, hi⟩) h

/-- **The entries of height increment `L - 1`** (`L ≥ 3`, `N' ≥ 2`): an entry `(a, b)` of
`D + c Π_L` with `δ(a, b) = L - 1` is either a penalty entry inside a block from the layer
`x_{μ₀} ≡ 0` to the layer `x_{μ₀} ≡ L - 1`, or the hop of a site of the layer `L - 1` whose external
bond moves along `+e_{μ₀}` (into the next block), with entry `-w(x, x^{(n+1)})`. -/
theorem ite_blockHeight_eq_penalty_add_crossing {L N' : ℕ} (hL : 3 ≤ L) (hN' : 2 ≤ N')
    (hNL : L * N' = N) (hβ : IsTorusBlocks L β) (μ₀ : Fin (n + 1)) (c : ℂ)
    (a b : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s) :
    (if blockHeight L (b.1.1 μ₀) - blockHeight L (a.1.1 μ₀) +
        ((2 * N' * (L - 1) : ℕ) : ℤ) * seamWind (a.1.1 μ₀) (b.1.1 μ₀) = ((L - 1 : ℕ) : ℤ) then
      (chamberDiracC (torusCast N) γ w ρ M (fun _ ↦ 1) + c • blockMeanUnits (s := s)
        (fun v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) ↦ β v.1) 1) a b else 0) =
      (if β a.1.1 = β b.1.1 ∧ (a.1.1 μ₀).val % L = 0 ∧ (b.1.1 μ₀).val % L = L - 1 then
        c * blockMeanUnits (s := s)
          (fun v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) ↦ β v.1) 1 a b else 0) +
      (if (a.1.1 μ₀).val % L = L - 1 ∧ a.1.2.right 0 = μ₀ ∧ a.1.2.left μ₀ = 1 ∧
          chamberNeighbor (torusCast N) a.1 (Fin.last (n + 1)) = b.1 then
        -bondHopping γ w ρ a.1.2 (Fin.last (n + 1)) a.2 b.2 else 0) := by
  have hN : 2 < N := by
    have := Nat.mul_le_mul (show 2 ≤ L by omega) hN'
    omega
  have hL0 : 0 < L := by omega
  have hL1 : (2 : ℤ) ≤ ((L - 1 : ℕ) : ℤ) := by omega
  have hra := Nat.mod_lt (a.1.1 μ₀).val hL0
  have hrb := Nat.mod_lt (b.1.1 μ₀).val hL0
  rw [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  -- the crossing condition forces the step `+1` from the last layer
  have hcross : ∀ i, chamberNeighbor (torusCast N) a.1 i = b.1 →
      blockHeight L (b.1.1 μ₀) - blockHeight L (a.1.1 μ₀) +
        ((2 * N' * (L - 1) : ℕ) : ℤ) * seamWind (a.1.1 μ₀) (b.1.1 μ₀) = ((L - 1 : ℕ) : ℤ) →
      i = Fin.last (n + 1) ∧ a.1.2.right 0 = μ₀ ∧ a.1.2.left μ₀ = 1 ∧
        (a.1.1 μ₀).val % L = L - 1 := by
    intro i hi hδ
    rcases chamberNeighbor_fst_apply_cases a.1 i μ₀ with
      ⟨h1, h2, h3, h4⟩ | ⟨-, -, -, h4⟩ | ⟨-, h4⟩ <;> rw [hi] at h4 <;> rw [h4] at hδ
    · rw [blockHeight_add_one hN hL0 hNL] at hδ
      refine ⟨h1, h2, h3, ?_⟩
      by_contra hr
      rw [ite_eq_right hr] at hδ
      omega
    · rw [blockHeight_sub_one hN hL0 hNL] at hδ
      split_ifs at hδ
      omega
    · rw [sub_self, seamWind_self (by omega), mul_zero, add_zero] at hδ
      omega
  by_cases hb : β a.1.1 = β b.1.1
  · have hδ := blockHeight_of_div_eq hN' hL0 hNL ((hβ.2 _ _).1 hb μ₀)
    rw [hδ]
    have hC : ¬((a.1.1 μ₀).val % L = L - 1 ∧ a.1.2.right 0 = μ₀ ∧ a.1.2.left μ₀ = 1 ∧
        chamberNeighbor (torusCast N) a.1 (Fin.last (n + 1)) = b.1) := by
      rintro ⟨hr, h2, h3, h4⟩
      rcases chamberNeighbor_fst_apply_cases a.1 (Fin.last (n + 1)) μ₀ with
        ⟨-, -, -, h5⟩ | ⟨-, -, h6, -⟩ | ⟨h6, -⟩
      · rw [h4] at h5
        have h7 := blockHeight_add_one hN hL0 hNL (a.1.1 μ₀)
        rw [← h5, hδ, ite_eq_left hr] at h7
        omega
      · rw [h3] at h6
        exact absurd h6 (by decide)
      · exact h6 ⟨rfl, h2⟩
    rw [ite_eq_right hC, add_zero]
    by_cases hr : (a.1.1 μ₀).val % L = 0 ∧ (b.1.1 μ₀).val % L = L - 1
    · rw [ite_eq_left (show ((b.1.1 μ₀).val % L : ℕ) - (((a.1.1 μ₀).val % L : ℕ) : ℤ) =
        ((L - 1 : ℕ) : ℤ) by omega), ite_eq_left ⟨hb, hr⟩]
      have hab : a ≠ b := fun h ↦ by rw [h] at hr; omega
      rw [chamberDiracC_apply_eq_zero γ w ρ M _ _ hab fun i hi ↦ ?_, zero_add]
      have := hcross i hi (by rw [hδ]; omega)
      omega
    · rw [ite_eq_right (show ¬(((b.1.1 μ₀).val % L : ℕ) - (((a.1.1 μ₀).val % L : ℕ) : ℤ) =
        ((L - 1 : ℕ) : ℤ)) by omega),
        ite_eq_right (show ¬(β a.1.1 = β b.1.1 ∧ (a.1.1 μ₀).val % L = 0 ∧
          (b.1.1 μ₀).val % L = L - 1) from fun h ↦ hr ⟨h.2.1, h.2.2⟩)]
  · have hbm : blockMeanUnits (s := s)
        (fun v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) ↦ β v.1) 1 a b = 0 := by
      simp only [blockMeanUnits_apply, hb, false_and, ite_false]
    rw [hbm, mul_zero, add_zero, ite_eq_right (show ¬(β a.1.1 = β b.1.1 ∧
      (a.1.1 μ₀).val % L = 0 ∧ (b.1.1 μ₀).val % L = L - 1) from fun h ↦ hb h.1), zero_add]
    have hab : a.1.1 ≠ b.1.1 := fun h ↦ hb (by rw [h])
    by_cases hC : (a.1.1 μ₀).val % L = L - 1 ∧ a.1.2.right 0 = μ₀ ∧ a.1.2.left μ₀ = 1 ∧
        chamberNeighbor (torusCast N) a.1 (Fin.last (n + 1)) = b.1
    · rw [ite_eq_left hC, chamberDiracC_one_apply_of_last γ w ρ M _ hC.2.2.2 hab]
      rcases chamberNeighbor_fst_apply_cases a.1 (Fin.last (n + 1)) μ₀ with
        ⟨-, -, -, h5⟩ | ⟨-, -, h6, -⟩ | ⟨h6, -⟩
      · rw [hC.2.2.2] at h5
        rw [h5, blockHeight_add_one hN hL0 hNL, ite_eq_left hC.1, ite_eq_left rfl]
      · rw [hC.2.2.1] at h6
        exact absurd h6 (by decide)
      · exact absurd ⟨rfl, hC.2.1⟩ h6
    · rw [ite_eq_right hC]
      split_ifs with hδ
      · refine chamberDiracC_apply_eq_zero γ w ρ M _ _ (fun h ↦ hab (by rw [h])) fun i hi ↦ ?_
        obtain ⟨rfl, h2, h3, h4⟩ := hcross i hi hδ
        exact hC ⟨h4, h2, h3, hi⟩
      · rfl

end Height

end AffineSignedPerm
