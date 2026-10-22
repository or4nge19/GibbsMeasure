/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.InnerProductSpace.TreeLength.Torus

/-!
# Reblocking the cubes of a discrete torus

Group the cubes of the torus `(ℤ/LN')^ι` into blocks of `Lᵈ` cubes, the cube `x` lying in the
block `torusCoarse L N' x = ⌊x / L⌋` of the coarse torus `(ℤ/N')^ι`. Reduction mod `LN'` followed
by blocking is blocking followed by reduction mod `N'` (`torusCoarse_intCast`), so the scaling of
the linear size on `ℤ^ι` (`treeLength_coarse_le`) passes to the torus: the blocks `X'` met by `X`
have `L d(X') ≤ d(X)` (`torusTreeLength_coarse_le`; [RN1, eq:polymer-reblock-tree], CMP 116
(1.31)). Every block has `Lᵈ` cubes (`card_filter_torusCoarse_le`).

## References

* [RN1] *Relevant extraction and contraction of local interactions* (`RNM1.tex` of the paper
  host), App. B.
-/

@[expose] public section

open MeasureTheory Set SimpleGraph
open scoped ENNReal NNReal

namespace EuclideanSpace

variable {ι : Type*} {L N' : ℕ}

/-- **The block of a cube of the torus** `(ℤ/LN')^ι`: `⌊x / L⌋` in `(ℤ/N')^ι`. -/
def torusCoarse (L N' : ℕ) (x : ι → ZMod (L * N')) : ι → ZMod N' :=
  fun i ↦ (((x i).val / L : ℕ) : ZMod N')

/-- **Blocking commutes with the reduction**: for `n ∈ ℤ`, the block of `n mod LN'` is
`⌊n / L⌋ mod N'`. -/
theorem torusCoarse_intCast [NeZero L] [NeZero N'] (n : ι → ℤ) :
    torusCoarse L N' (fun i ↦ (n i : ZMod (L * N'))) = fun i ↦ ((n i / (L : ℤ) : ℤ) : ZMod N') := by
  funext i
  have hL : (L : ℤ) ≠ 0 := by exact_mod_cast NeZero.ne L
  have hv : (((n i : ZMod (L * N')).val : ℕ) : ℤ) = n i % ((L * N' : ℕ) : ℤ) := ZMod.val_intCast _
  have hdiv : n i / (L : ℤ) = n i % ((L * N' : ℕ) : ℤ) / L + n i / ((L * N' : ℕ) : ℤ) * N' := by
    have hn : n i = n i % ((L * N' : ℕ) : ℤ) + (n i / ((L * N' : ℕ) : ℤ) * N') * L := by
      have := Int.mul_ediv_add_emod (n i) ((L * N' : ℕ) : ℤ)
      push_cast at this ⊢
      linarith
    conv_lhs => rw [hn]
    rw [Int.add_mul_ediv_right _ _ hL]
  simp only [torusCoarse]
  rw [hdiv, ← hv]
  push_cast
  rw [ZMod.natCast_self, mul_zero, add_zero]
  norm_cast

variable [Fintype ι]

/-- **Reblocking on the torus** ([RN1, eq:polymer-reblock-tree], CMP 116 (1.31)): the blocks met by
`X` have `d(X') ≤ L⁻¹ d(X)`. -/
theorem torusTreeLength_coarse_le [NeZero L] [NeZero N'] (X : Finset (ι → ZMod (L * N'))) :
    torusTreeLength N' (X.image (torusCoarse L N')) ≤
      (L : ℝ≥0∞)⁻¹ * torusTreeLength (L * N') X := by
  have hL : 0 < L := Nat.pos_of_ne_zero (NeZero.ne L)
  have h0 : (L : ℝ≥0∞)⁻¹ ≠ 0 := ENNReal.inv_ne_zero.2 (ENNReal.natCast_ne_top L)
  have h1 : (L : ℝ≥0∞)⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.2 (by exact_mod_cast NeZero.ne L)
  have key : ∀ Z : Finset (ι → ℤ), Z.image (fun n i ↦ (n i : ZMod (L * N'))) = X →
      torusTreeLength N' (X.image (torusCoarse L N')) ≤
        (L : ℝ≥0∞)⁻¹ * treeLength (⋃ n ∈ Z, unitCube n) (unitCube '' Z) := by
    intro Z hZ
    have hZ' : (Z.image fun k i ↦ k i / (L : ℤ)).image (fun n i => (n i : ZMod N')) =
        X.image (torusCoarse L N') := by
      subst hZ
      rw [Finset.image_image, Finset.image_image]
      exact Finset.image_congr fun n _ ↦ (torusCoarse_intCast n).symm
    exact (torusTreeLength_le hZ').trans (treeLength_coarse_le hL Z)
  have hT : torusTreeLength (L * N') X = ⨅ (Z : Finset (ι → ℤ))
      (_ : Z.image (fun n i ↦ (n i : ZMod (L * N'))) = X),
      treeLength (⋃ n ∈ Z, unitCube n) (unitCube '' (Z : Set (ι → ℤ))) := rfl
  rw [hT, ENNReal.mul_iInf_of_ne h0 h1]
  refine le_iInf fun Z ↦ ?_
  rw [ENNReal.mul_iInf_of_ne h0 h1]
  exact le_iInf fun hZ ↦ key Z hZ

/-- **Each block holds at most `Lᵈ` cubes.** -/
theorem card_filter_torusCoarse_le [DecidableEq ι] [NeZero L] [NeZero N'] (y : ι → ZMod N') :
    (Finset.univ.filter fun x : ι → ZMod (L * N') ↦ torusCoarse L N' x = y).card ≤
      L ^ Fintype.card ι := by
  classical
  have hsub : (Finset.univ.filter fun x : ι → ZMod (L * N') ↦ torusCoarse L N' x = y) ⊆
      (Finset.univ : Finset (ι → Fin L)).image
        fun k i ↦ (((L * (y i).val + k i : ℕ)) : ZMod (L * N')) := by
    intro x hx
    rw [Finset.mem_filter] at hx
    rw [Finset.mem_image]
    refine ⟨fun i ↦ ⟨(x i).val % L, Nat.mod_lt _ (Nat.pos_of_ne_zero (NeZero.ne L))⟩,
      Finset.mem_univ _, funext fun i ↦ ?_⟩
    have hyi := congrFun hx.2 i
    simp only [torusCoarse] at hyi
    have hlt : (x i).val / L < N' := Nat.div_lt_of_lt_mul (ZMod.val_lt (x i))
    have hval : (x i).val / L = (y i).val := by
      rw [← hyi, ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
    simp only
    rw [← hval, Nat.div_add_mod, ZMod.natCast_zmod_val]
  calc _ ≤ _ := Finset.card_le_card hsub
    _ ≤ (Finset.univ : Finset (ι → Fin L)).card := Finset.card_image_le
    _ = L ^ Fintype.card ι := by simp

end EuclideanSpace
