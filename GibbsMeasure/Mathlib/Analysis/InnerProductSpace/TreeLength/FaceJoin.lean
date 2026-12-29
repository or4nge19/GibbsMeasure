/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Combinatorics.SimpleGraph.ClusterExpansion.TorusFreeLogarithm
public import GibbsMeasure.Mathlib.Combinatorics.SimpleGraph.Connectivity
public import GibbsMeasure.Mathlib.Combinatorics.SimpleGraph.Finite

/-!
# Adding a cube across a face costs at most one

NLM1 Lemma 5.2 (`lem:rgnl-resummation`): "order the cubes of `Y ∖ X` by graph distance from `X`.
Each added cube is adjacent to a preceding one. Extend a net by a segment from a point of that
preceding closed cube to their common face, of length at most `M`": `d_M(Y) ≤ d_M(X) + |Y ∖ X|_M`.

* `EuclideanSpace.treeLength_insert_unitCube_add_single_le`,
  `EuclideanSpace.treeLength_insert_unitCube_sub_single_le`: a unit cube across a face of a cube
  of `𝒬` costs at most `1` (move one coordinate of the net point to the common face;
  `treeLength_insert_le`);
* `EuclideanSpace.torusFreeTreeLength_insert_le`: on the torus, adding a cube face-adjacent to a
  cube of `X` raises the free-net size by at most `1`;
* `EuclideanSpace.torusFreeTreeLength_le_add_card_sdiff`: for a wall-connected `X ⊆ Y` with `Y`
  wall-connected, `d(Y) ≤ d(X) + |Y ∖ X|`.

The general junction lemma `torusFreeTreeLength_union_le` joins two nets at a cost `√(d + 3)`;
the cost-one form here is the one of NLM1.

## References

* NLM1 (*The nonlinear renormalization step*), §5.1, Lemma 5.2 `lem:rgnl-resummation`.
-/

@[expose] public section

open MeasureTheory Set SimpleGraph
open scoped ENNReal NNReal

namespace EuclideanSpace

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Moving one coordinate of a point of a unit cube to a face of the cube is a step of length at
most one inside the cube. -/
theorem edist_update_le_one {n : ι → ℤ} {y : EuclideanSpace ℝ ι} (hy : y ∈ unitCube n) (i : ι)
    {c : ℝ} (hc0 : (n i : ℝ) ≤ c) (hc1 : c ≤ n i + 1) :
    edist y (WithLp.toLp 2 (Function.update (WithLp.ofLp y) i c)) ≤ 1 := by
  rw [edist_dist, ENNReal.ofReal_le_one, EuclideanSpace.dist_eq]
  have hsum : ∑ j, dist (y j) ((WithLp.toLp 2 (Function.update (WithLp.ofLp y) i c)) j) ^ 2 =
      dist (y i) c ^ 2 := by
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hj
      simp [Function.update_of_ne hj]
    · simp
  rw [hsum, Real.sqrt_sq dist_nonneg, Real.dist_eq, abs_le]
  have := (mem_unitCube.1 hy i)
  constructor <;> linarith

/-- **A unit cube across the face `x_i = n_i + 1` costs at most one.** -/
theorem treeLength_insert_unitCube_add_single_le {𝒬 : Set (Set (EuclideanSpace ℝ ι))}
    {n : ι → ℤ} (hn : unitCube n ∈ 𝒬) (i : ι) :
    treeLength (univ : Set (EuclideanSpace ℝ ι)) (insert (unitCube (n + Pi.single i 1)) 𝒬) ≤
      treeLength univ 𝒬 + 1 := by
  refine treeLength_insert_le subset_rfl hn fun y hy ↦ ⟨WithLp.toLp 2
    (Function.update (WithLp.ofLp y) i ((n i : ℝ) + 1)), ?_, subset_univ _,
    edist_update_le_one hy.1 i (by linarith) le_rfl⟩
  rw [mem_unitCube]
  intro j
  by_cases hj : j = i
  · subst hj
    simp
  · have := mem_unitCube.1 hy.1 j
    simp [hj, this]

/-- **A unit cube across the face `x_i = n_i` costs at most one.** -/
theorem treeLength_insert_unitCube_sub_single_le {𝒬 : Set (Set (EuclideanSpace ℝ ι))}
    {n : ι → ℤ} (hn : unitCube n ∈ 𝒬) (i : ι) :
    treeLength (univ : Set (EuclideanSpace ℝ ι)) (insert (unitCube (n - Pi.single i 1)) 𝒬) ≤
      treeLength univ 𝒬 + 1 := by
  refine treeLength_insert_le subset_rfl hn fun y hy ↦ ⟨WithLp.toLp 2
    (Function.update (WithLp.ofLp y) i (n i : ℝ)), ?_, subset_univ _,
    edist_update_le_one hy.1 i le_rfl (by linarith)⟩
  rw [mem_unitCube]
  intro j
  by_cases hj : j = i
  · subst hj
    simp
  · have := mem_unitCube.1 hy.1 j
    simp [hj, this]

variable {N : ℕ}

/-- **Adding a face-adjacent cube on the torus** raises the free-net size by at most one. -/
theorem torusFreeTreeLength_insert_le {X : Finset (ι → ZMod N)} {x c : ι → ZMod N} (hx : x ∈ X)
    (hc : (cubeWallGraph ι (ZMod N)).Adj c x) :
    torusFreeTreeLength N (insert c X) ≤ torusFreeTreeLength N X + 1 := by
  refine EuclideanSpace.le_torusFreeTreeLength_add fun Z hZ ↦ ?_
  obtain ⟨z, hzZ, hzx⟩ := Finset.mem_image.1 (hZ ▸ hx : x ∈ Z.image fun n i ↦ (n i : ZMod N))
  obtain ⟨-, i, hi | hi⟩ := cubeWallGraph_adj_iff.1 hc
  · -- `x = c + e_i`, so `c = x - e_i` lifts to `z - e_i`
    have hc' : (fun j ↦ (((z - Pi.single i (1 : ℤ) : ι → ℤ) j : ℤ) : ZMod N)) = c := by
      funext j
      have := congr_fun hi j
      have hz := congr_fun hzx j
      by_cases hj : j = i
      · subst hj
        simp only [Pi.sub_apply, Pi.single_eq_same, Int.cast_sub, Int.cast_one, hz]
        rw [← this]
        simp
      · simp only [Pi.sub_apply, Pi.single_eq_of_ne hj, sub_zero, hz]
        rw [← this]
        simp [Pi.single_eq_of_ne hj]
    have hZ' : (insert (z - Pi.single i (1 : ℤ)) Z).image (fun n i ↦ (n i : ZMod N)) =
        insert c X := by
      rw [Finset.image_insert, hZ, hc']
    refine (torusFreeTreeLength_le_treeLength hZ').trans ?_
    rw [Finset.coe_insert, Set.image_insert_eq]
    exact treeLength_insert_unitCube_sub_single_le (Set.mem_image_of_mem _ hzZ) i
  · -- `c = x + e_i`, which lifts to `z + e_i`
    have hc' : (fun j ↦ (((z + Pi.single i (1 : ℤ) : ι → ℤ) j : ℤ) : ZMod N)) = c := by
      funext j
      have := congr_fun hi j
      have hz := congr_fun hzx j
      by_cases hj : j = i
      · subst hj
        simp only [Pi.add_apply, Pi.single_eq_same, Int.cast_add, Int.cast_one, hz]
        rw [this]
        simp
      · simp only [Pi.add_apply, Pi.single_eq_of_ne hj, add_zero, hz]
        rw [this]
        simp [Pi.single_eq_of_ne hj]
    have hZ' : (insert (z + Pi.single i (1 : ℤ)) Z).image (fun n i ↦ (n i : ZMod N)) =
        insert c X := by
      rw [Finset.image_insert, hZ, hc']
    refine (torusFreeTreeLength_le_treeLength hZ').trans ?_
    rw [Finset.coe_insert, Set.image_insert_eq]
    exact treeLength_insert_unitCube_add_single_le (Set.mem_image_of_mem _ hzZ) i

/-- **NLM1 Lemma 5.2, the size of a grown polymer**: for wall-connected `X ⊆ Y`,
`d(Y) ≤ d(X) + |Y ∖ X|`. -/
theorem torusFreeTreeLength_le_add_card_sdiff [NeZero N] {X Y : Finset (ι → ZMod N)}
    (hX : ((cubeWallGraph ι (ZMod N)).induce (X : Set (ι → ZMod N))).Connected)
    (hY : ((cubeWallGraph ι (ZMod N)).induce (Y : Set (ι → ZMod N))).Connected) (hXY : X ⊆ Y) :
    torusFreeTreeLength N Y ≤ torusFreeTreeLength N X + (Y \ X).card := by
  classical
  refine connected_induction (G := cubeWallGraph ι (ZMod N))
    (P := fun Λ ↦ X ⊆ Λ → torusFreeTreeLength N Λ ≤ torusFreeTreeLength N X + (Λ \ X).card)
    hX hY hXY (fun _ ↦ by simp) (fun Λ _ hXΛ _ i _ hi ih _ ↦ ?_) hXY
  obtain ⟨hiΛ, j, hj, hij⟩ := (mem_outerBoundary _).1 hi
  have hiX : i ∉ X := fun h ↦ hiΛ (hXΛ h)
  have hcard : (insert i Λ \ X).card = (Λ \ X).card + 1 := by
    rw [Finset.insert_sdiff_of_notMem _ hiX, Finset.card_insert_of_notMem
      (fun h ↦ hiΛ (Finset.mem_sdiff.1 h).1)]
  calc torusFreeTreeLength N (insert i Λ) ≤ torusFreeTreeLength N Λ + 1 :=
        torusFreeTreeLength_insert_le hj hij
    _ ≤ torusFreeTreeLength N X + (Λ \ X).card + 1 := by gcongr; exact ih hXΛ
    _ = torusFreeTreeLength N X + (insert i Λ \ X).card := by
        rw [hcard, Nat.cast_add, Nat.cast_one, add_assoc]

end EuclideanSpace
