/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.InnerProductSpace.TreeLength.Torus
public import GibbsMeasure.Mathlib.Combinatorics.SimpleGraph.CubeWallGraph

/-!
# Free networks versus networks inside the cubes

The linear size `torusTreeLength N X` of a set of torus cubes measures connected networks lying in
the union of the cubes (Bałaban's tree graphs "contained in `X`"). The manuscripts' net length
`d_M(X)` ([RN1, App. B], [CA] I) lets the net leave the polymer: it is
`torusFreeTreeLength N X`, the same infimum over lifts with networks anywhere in `ℝ^ι`. The two
are comparable:

* `torusFreeTreeLength_le_torusTreeLength`: a network inside the cubes is a free network;
* `card_le_three_pow_mul_torusFreeTreeLength_add_one`: the volume bound `#X ≤ 3ᵈ (d_free + 1)`
  already holds for free networks (a connected set of length `ℓ` meets at most `3ᵈ (ℓ + 1)`
  cubes, `card_le_three_pow_mul_treeLength_add_one` for the ambient set `univ`);
* `torusTreeLength_add_one_le_three_pow_mul_torusFreeTreeLength_add_one`: for a wall-connected
  `X`, `d(X) + 1 ≤ #X ≤ 3ᵈ (d_free(X) + 1)`;
* `treeLength_univ_image_add`: free networks are translation invariant (`treeLength_image_add`
  for networks inside the cubes).

So `d_free ≤ d ≤ 3ᵈ (d_free + 1) - 1`, and the estimates stated for one size hold for the other
with the constants changed accordingly.

## References

* [RN1] *Relevant extraction and contraction of local interactions* (`RNM1.tex` of the paper
  host), App. B.
-/

@[expose] public section

open MeasureTheory Set SimpleGraph
open scoped ENNReal NNReal

namespace EuclideanSpace

variable {ι : Type*} [Fintype ι] {N : ℕ}

/-- **The free-net size of a set of torus cubes**: the least length of a connected network of
`ℝ^ι`, anywhere, meeting every cube of a set of cubes of `ℤ^ι` projecting onto `X`. -/
noncomputable def torusFreeTreeLength (N : ℕ) (X : Finset (ι → ZMod N)) : ℝ≥0∞ :=
  ⨅ (Z : Finset (ι → ℤ)) (_ : Z.image (fun n i => (n i : ZMod N)) = X),
    treeLength (univ : Set (EuclideanSpace ℝ ι)) (unitCube '' (Z : Set (ι → ℤ)))

/-- A set of cubes of `ℤ^ι` projecting onto `X` bounds the free-net size of `X`. -/
theorem torusFreeTreeLength_le_treeLength {X : Finset (ι → ZMod N)} {Z : Finset (ι → ℤ)}
    (hZ : Z.image (fun n i => (n i : ZMod N)) = X) :
    torusFreeTreeLength N X ≤
      treeLength (Set.univ : Set (EuclideanSpace ℝ ι)) (unitCube '' (Z : Set (ι → ℤ))) :=
  iInf₂_le Z hZ

/-- A lower bound valid for every set `Z` of cubes of `ℤ^ι` projecting onto `X` holds for the
free-net size of `X`. -/
theorem le_torusFreeTreeLength {X : Finset (ι → ZMod N)} {b : ℝ≥0∞}
    (h : ∀ Z : Finset (ι → ℤ), Z.image (fun n i => (n i : ZMod N)) = X →
      b ≤ treeLength (Set.univ : Set (EuclideanSpace ℝ ι)) (unitCube '' (Z : Set (ι → ℤ)))) :
    b ≤ torusFreeTreeLength N X :=
  le_iInf₂ h

/-- A free network is no longer than the shortest network inside the cubes. -/
theorem torusFreeTreeLength_le_torusTreeLength (X : Finset (ι → ZMod N)) :
    torusFreeTreeLength N X ≤ torusTreeLength N X := by
  rw [torusFreeTreeLength, torusTreeLength_def]
  exact iInf₂_mono fun _ _ ↦ treeLength_anti (subset_univ _)

/-- **The volume bound for free networks**: `#X ≤ 3ᵈ (d_free(X) + 1)`. -/
theorem card_le_three_pow_mul_torusFreeTreeLength_add_one (X : Finset (ι → ZMod N)) :
    (X.card : ℝ≥0∞) ≤ 3 ^ Fintype.card ι * (torusFreeTreeLength N X + 1) := by
  have h3 : (3 : ℝ≥0∞) ^ Fintype.card ι ≠ 0 := pow_ne_zero _ (by norm_num)
  have h3' : (3 : ℝ≥0∞) ^ Fintype.card ι ≠ ⊤ := ENNReal.pow_ne_top (by norm_num)
  simp only [torusFreeTreeLength, ENNReal.iInf_add, ENNReal.mul_iInf_of_ne h3 h3']
  refine le_iInf₂ fun Z hZ => ?_
  calc (X.card : ℝ≥0∞) ≤ Z.card := by
        rw [← hZ]
        exact_mod_cast Finset.card_image_le
    _ ≤ _ := card_le_three_pow_mul_treeLength_add_one _ Z

/-- **Translation invariance of the free-net size**: `d_free(X + t) = d_free(X)` for `t ∈ ℤ^ι`. -/
theorem treeLength_univ_image_add (X : Finset (ι → ℤ)) (t : ι → ℤ) :
    treeLength (univ : Set (EuclideanSpace ℝ ι)) (unitCube '' ↑(X.image (· + t))) =
      treeLength univ (unitCube '' (X : Set (ι → ℤ))) := by
  classical
  have key : ∀ (X : Finset (ι → ℤ)) (t : ι → ℤ),
      treeLength (univ : Set (EuclideanSpace ℝ ι)) (unitCube '' ↑(X.image (· + t))) ≤
        treeLength univ (unitCube '' (X : Set (ι → ℤ))) := by
    intro X t
    set v : EuclideanSpace ℝ ι := WithLp.toLp 2 (fun i => (t i : ℝ))
    have h𝒬 : unitCube '' ↑(X.image (· + t)) = ((v + ·) '' ·) '' (unitCube '' X) := by
      rw [Finset.coe_image, image_image, image_image]
      exact image_congr fun n _ => (image_add_unitCube n t).symm
    rw [h𝒬]
    have h := treeLength_image_le (AffineEquiv.constVAdd ℝ (EuclideanSpace ℝ ι) v).toAffineMap
      one_ne_zero (AffineIsometryEquiv.constVAdd ℝ (EuclideanSpace ℝ ι) v).lipschitz
      (S := univ) (𝒬 := unitCube '' (X : Set (ι → ℤ)))
    simpa [vadd_eq_add] using h
  refine le_antisymm (key X t) ?_
  have h := key (X.image (· + t)) (-t)
  rwa [Finset.image_image, show ((· + -t) ∘ (· + t) : (ι → ℤ) → ι → ℤ) = id from
    funext fun n => by simp, Finset.image_id] at h

/-- **The two sizes are comparable**: for a wall-connected `X`,
`d(X) + 1 ≤ 3ᵈ (d_free(X) + 1)`. -/
theorem torusTreeLength_add_one_le_three_pow_mul_torusFreeTreeLength_add_one
    [DecidableEq ι] {X : Finset (ι → ZMod N)}
    (hX : ((cubeWallGraph ι (ZMod N)).induce
      (X : Set (ι → ZMod N))).Connected) :
    torusTreeLength N X + 1 ≤ 3 ^ Fintype.card ι * (torusFreeTreeLength N X + 1) :=
  (torusTreeLength_add_one_le_card hX).trans (card_le_three_pow_mul_torusFreeTreeLength_add_one X)

end EuclideanSpace
