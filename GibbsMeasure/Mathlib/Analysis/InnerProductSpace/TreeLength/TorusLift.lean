/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.InnerProductSpace.TreeLength.Torus
public import GibbsMeasure.Mathlib.Combinatorics.SimpleGraph.InfiniteCluster

/-!
# Nonwrapping lifts of small sets of torus cubes

Write `π : ℤ^ι → (ℤ/N)^ι`, `π(n)ᵢ = nᵢ mod N`, for the covering map of the cubes of the torus, and
`d(Z) = treeLength (⋃ n ∈ Z, unitCube n) (unitCube '' Z)` for the tree length of a finite set
`Z ⊆ ℤ^ι`. The torus tree length `torusTreeLength N X` is the infimum of `d(Z)` over the `Z` with
`π(Z) = X`. Small sets of torus cubes are copies of sets of cubes of `ℤ^ι`:

* **attainment** `exists_image_eq_treeLength_eq_torusTreeLength`: for every `N`, a finite torus
  tree length is the tree length of a lift (near-optimal lifts through a fixed cube lie in a
  fixed box, because their coordinates spread by at most `d + 1`, so the infimum is a minimum
  over finitely many sets); `exists_mem_image_eq_treeLength_eq_torusTreeLength` lifts through
  any prescribed `z₀` over a cube of `X`, with coordinates spread by at most
  `torusTreeLength N X + 1`;
* **uniqueness** `eq_of_image_intCast_eq_of_abs_add_abs_lt`: two sets with the same reduction
  agree when `|zᵢ - z₀ᵢ| + |wᵢ - z₀ᵢ| < N` across them for some `z₀`; in tree lengths,
  `eq_of_image_intCast_eq_of_treeLength_add_lt`: two lifts through a common point `z₀` with
  `(d(Z) + 1) + (d(W) + 1) < N` agree;
* **injectivity** `injOn_intCast_of_abs_sub_lt`, `injOn_intCast_of_treeLength_add_one_lt`,
  `card_image_intCast_of_treeLength_add_one_lt` (`d(Z) + 1 < N`);
* **walls** `intCast_eq_or_adj_of_adj` (a wall of `ℤ^ι` reduces to a wall or a point, for every
  `N`) and `cubeWallGraph_adj_intCast_iff` (a wall between reductions lifts, when
  `|yᵢ - zᵢ| + 1 < N`), `cubeWallGraph_adj_intCast_iff_of_two_mul_abs_sub_le` (when
  `2 |yᵢ - zᵢ| ≤ N`, `N ≥ 2`, including `N = 2` where `±eₗ` coincide); hence
  **connectedness** `connected_induce_image_intCast` (every `N`) and
  `connected_induce_image_intCast_iff`,
  `connected_induce_image_intCast_iff_of_treeLength_add_two_lt` (`d(Z) + 2 < N`);
* **the bijection** `torusCoveringEquiv`: for `L : ℝ≥0∞` with `2 (L + 1) < N` and `q ∈ ℤ^ι`, the
  wall-connected `Z ∋ q` with `d(Z) ≤ L` and the wall-connected `X ∋ π(q)` with
  `torusTreeLength N X ≤ L` correspond by `Z ↦ π(Z)`, the inverse being the lift through `q`.
  Along it the tree length (`torusTreeLength_torusCoveringEquiv_apply`) and the number of cubes
  (`card_torusCoveringEquiv_apply`) are preserved. For two tori `(ℤ/N₁)^ι`, `(ℤ/N₂)^ι` with
  `2 (L + 1) < Nⱼ`, the composite `(torusCoveringEquiv h₁ q).symm.trans (torusCoveringEquiv h₂ q)`
  identifies the small polymers through `π₁(q)` and through `π₂(q)` with the same tree length
  (`torusTreeLength_torusCoveringEquiv_symm_trans_apply`) and the same number of cubes
  (`card_torusCoveringEquiv_symm_trans_apply`).

The condition `2 (L + 1) < N` is strict: two lifts through `q` of length `≤ L` spread by at most
`L + 1` each, and their corners over the same torus cube must differ by less than `N`.

## References

* [RN1] *Relevant extraction and contraction of local interactions* (`RNM1.tex` of the paper
  host), App. B, the nonwrapping lifts of polymers; [CVM1] §5: fixing a covering cube identifies
  the small polymers containing its image on either torus.
* [CA] I (g2), (g3): the spread bound and the non-wrapping domains
  (`ofReal_abs_sub_le_treeLength_add_one`, `torusTreeLength_eq_of_two_mul_le`).

## Searches

Pinned Mathlib (`d13f23b7`): no covering-map or lift API for `ι → ZMod N` beyond
`ZMod.intCast_eq_intCast_iff_dvd_sub`, `Int.eq_zero_of_abs_lt_dvd`, `ZMod.intCast_surjective`;
consumed with `Function.invFunOn`, `Set.InjOn.leftInvOn_invFunOn`, `Finset.exists_min_image`,
`Fintype.piFinset`. GibbsMeasure (`wave-d`): `TreeLength/Torus.lean` (`torusTreeLength`,
`exists_lift_adj`, `intCast_single_one`, `image_image_add_of_intCast_eq_zero`,
`torusTreeLength_eq_of_two_mul_le`), `TreeLength.lean` (`ofReal_abs_sub_le_treeLength_add_one`,
`treeLength_image_add`), `InfiniteCluster.lean` (`Connected.induce_image_of_forall_adj`).
`ClusterExpansion/UnitCube/InfiniteVolume.lean` consumes `injOn_intCast_of_abs_sub_lt` and
`cubeWallGraph_adj_intCast_iff_of_two_mul_abs_sub_le` under its spread bound `2 |yᵢ - zᵢ| ≤ N`,
`2 ≤ N` (its former copies were collapsed here). `Model/LatticeGauge/TorusFamily.lean`
(`torusProj`, `eq_zero_of_torusProj_eq_zero`) and `Model/AbelianGauge/Renormalization/OddCover.lean`
(`existsUnique_lift_of_injOn`) are model layers. No attainment of `torusTreeLength`, no uniqueness
of lifts through a point and no transfer of wall-connectedness was found.
-/

@[expose] public section

open Set SimpleGraph
open scoped ENNReal

namespace EuclideanSpace

variable {ι : Type*} {N : ℕ}

/-! ### Reduction mod `N` on sets of small spread -/

section Reduction

/-- **Integer points with the same reduction mod `N` and coordinates closer than `N` agree.** -/
theorem eq_of_intCast_eq_of_abs_sub_lt {y z : ι → ℤ}
    (h : (fun i => (y i : ZMod N)) = fun i => (z i : ZMod N)) (hyz : ∀ i, |y i - z i| < N) :
    y = z := by
  funext i
  have hdvd : (N : ℤ) ∣ z i - y i := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 (congrFun h i)
  have := Int.eq_zero_of_abs_lt_dvd hdvd (by rw [abs_sub_comm]; exact hyz i)
  omega

/-- **Reduction mod `N` is injective on a set of coordinate spread `< N`.** -/
theorem injOn_intCast_of_abs_sub_lt {s : Set (ι → ℤ)}
    (hs : ∀ y ∈ s, ∀ z ∈ s, ∀ i, |y i - z i| < N) :
    InjOn (fun (n : ι → ℤ) (i : ι) => (n i : ZMod N)) s :=
  fun y hy z hz h => eq_of_intCast_eq_of_abs_sub_lt h (hs y hy z hz)

/-- Points with the same reduction mod `N` differ by a period. -/
theorem intCast_sub_eq_zero_of_intCast_eq {y z : ι → ℤ}
    (h : (fun i => (y i : ZMod N)) = fun i => (z i : ZMod N)) :
    (fun i => ((y - z) i : ZMod N)) = 0 := by
  funext i
  have e := congrFun h i
  simp [e]

variable [DecidableEq ι]

/-- Reduction mod `N` commutes with a unit step. -/
theorem intCast_add_single (y : ι → ℤ) (l : ι) :
    (fun i => ((y + Pi.single l 1 : ι → ℤ) i : ZMod N)) =
      (fun i => (y i : ZMod N)) + Pi.single l 1 := by
  rw [← intCast_single_one (N := N) l]
  funext i
  simp

/-- **A wall of `ℤ^ι` reduces to a wall of the torus, or to a single cube**, for every `N`. -/
theorem intCast_eq_or_adj_of_adj {y z : ι → ℤ} (h : (cubeWallGraph ι ℤ).Adj y z) :
    (fun i => (y i : ZMod N)) = (fun i => (z i : ZMod N)) ∨
      (cubeWallGraph ι (ZMod N)).Adj (fun i => (y i : ZMod N)) (fun i => (z i : ZMod N)) := by
  obtain ⟨-, l, hl⟩ := cubeWallGraph_adj_iff.1 h
  by_cases he : (fun i => (y i : ZMod N)) = (fun i => (z i : ZMod N))
  · exact Or.inl he
  · refine Or.inr (cubeWallGraph_adj_iff.2 ⟨he, l, ?_⟩)
    rcases hl with rfl | rfl
    · exact Or.inl (intCast_add_single y l).symm
    · exact Or.inr (intCast_add_single z l)

/-- **A wall between reductions lifts**: if `π(y)` and `π(z)` share a wall and
`|yᵢ - zᵢ| + 1 < N` in every coordinate, then `y` and `z` share a wall. -/
theorem cubeWallGraph_adj_of_adj_intCast {y z : ι → ℤ}
    (h : (cubeWallGraph ι (ZMod N)).Adj (fun i => (y i : ZMod N)) (fun i => (z i : ZMod N)))
    (hyz : ∀ i, |y i - z i| + 1 < N) : (cubeWallGraph ι ℤ).Adj y z := by
  obtain ⟨hne, l, hl⟩ := cubeWallGraph_adj_iff.1 h
  have hs : ∀ i, |(Pi.single l (1 : ℤ) : ι → ℤ) i| ≤ 1 := fun i => by
    by_cases hi : i = l
    · subst hi
      simp
    · simp [hi]
  refine cubeWallGraph_adj_iff.2 ⟨fun h' => hne (by rw [h']), l, ?_⟩
  rcases hl with hl | hl
  · refine Or.inl (eq_of_intCast_eq_of_abs_sub_lt (by rw [intCast_add_single]; exact hl)
      fun i => ?_)
    have e : (y + Pi.single l (1 : ℤ) : ι → ℤ) i - z i =
        (y i - z i) + (Pi.single l (1 : ℤ) : ι → ℤ) i := by
      simp only [Pi.add_apply]
      ring
    rw [e]
    exact (abs_add_le _ _).trans_lt (by linarith [hs i, hyz i])
  · refine Or.inr (eq_of_intCast_eq_of_abs_sub_lt (by rw [intCast_add_single]; exact hl)
      fun i => ?_)
    have e : y i - (z + Pi.single l (1 : ℤ) : ι → ℤ) i =
        (y i - z i) + -(Pi.single l (1 : ℤ) : ι → ℤ) i := by
      simp only [Pi.add_apply]
      ring
    rw [e]
    exact (abs_add_le _ _).trans_lt (by rw [abs_neg]; linarith [hs i, hyz i])

/-- **Reduction mod `N` is an isomorphism of wall graphs at spread `< N - 1`**: if
`|yᵢ - zᵢ| + 1 < N` in every coordinate, `π(y) ~ π(z)` iff `y ~ z`. -/
theorem cubeWallGraph_adj_intCast_iff {y z : ι → ℤ} (hyz : ∀ i, |y i - z i| + 1 < N) :
    (cubeWallGraph ι (ZMod N)).Adj (fun i => (y i : ZMod N)) (fun i => (z i : ZMod N)) ↔
      (cubeWallGraph ι ℤ).Adj y z :=
  ⟨fun h => cubeWallGraph_adj_of_adj_intCast h hyz, fun h =>
    (intCast_eq_or_adj_of_adj h).resolve_left fun he =>
      h.ne (eq_of_intCast_eq_of_abs_sub_lt he fun i => by linarith [hyz i])⟩

/-- **A torus step between reductions at spread at most `N / 2` is a step of `ℤ^ι`** (`N ≥ 2`;
for `N = 2` the step `+eₗ` of the torus may lift to `-eₗ`): if `π(y) + eₗ = π(z)` and
`2 |yᵢ - zᵢ| ≤ N`, then `y` and `z` share a wall. -/
theorem cubeWallGraph_adj_of_intCast_add_single_eq (hN : 2 ≤ N) {y z : ι → ℤ}
    (hyz : ∀ i, 2 * |y i - z i| ≤ N) {l : ι}
    (hl : (fun i => (y i : ZMod N)) + Pi.single l 1 = fun i => (z i : ZMod N)) :
    (cubeWallGraph ι ℤ).Adj y z := by
  have hb : ∀ i, -(N : ℤ) ≤ 2 * (z i - y i) ∧ 2 * (z i - y i) ≤ N := fun i =>
    abs_le.1 (by rw [abs_mul, abs_two, abs_sub_comm]; exact hyz i)
  have hoff : ∀ i, i ≠ l → z i = y i := by
    intro i hi
    have h1 := congrFun hl i
    simp only [Pi.add_apply, Pi.single_eq_of_ne hi, add_zero] at h1
    have hdvd : (N : ℤ) ∣ z i - y i := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 h1
    have hbi := hb i
    have := Int.eq_zero_of_abs_lt_dvd hdvd (abs_lt.2 ⟨by omega, by omega⟩)
    omega
  have hzl : z l = y l + 1 ∨ z l = y l - 1 := by
    have h1 := congrFun hl l
    simp only [Pi.add_apply, Pi.single_eq_same] at h1
    have h2 : ((y l + 1 : ℤ) : ZMod N) = ((z l : ℤ) : ZMod N) := by
      push_cast
      exact h1
    have hdvd : (N : ℤ) ∣ z l - (y l + 1) := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 h2
    have hbl := hb l
    by_cases hu : -(N : ℤ) < z l - (y l + 1) ∧ z l - (y l + 1) < N
    · have := Int.eq_zero_of_abs_lt_dvd hdvd (abs_lt.2 hu)
      omega
    · omega
  refine cubeWallGraph_adj_iff.2 ⟨fun h => ?_, l, ?_⟩
  · have := congrFun h l
    omega
  rcases hzl with hzl | hzl
  · refine Or.inl (funext fun i => ?_)
    by_cases hi : i = l
    · subst hi
      simp only [Pi.add_apply, Pi.single_eq_same]
      omega
    · simp only [Pi.add_apply, Pi.single_eq_of_ne hi, add_zero, hoff i hi]
  · refine Or.inr (funext fun i => ?_)
    by_cases hi : i = l
    · subst hi
      simp only [Pi.add_apply, Pi.single_eq_same]
      omega
    · simp only [Pi.add_apply, Pi.single_eq_of_ne hi, add_zero, hoff i hi]

/-- **Reduction mod `N` is an isomorphism of wall graphs at spread at most `N / 2`**, `N ≥ 2`: if
`2 |yᵢ - zᵢ| ≤ N` in every coordinate, `π(y) ~ π(z)` iff `y ~ z`. -/
theorem cubeWallGraph_adj_intCast_iff_of_two_mul_abs_sub_le (hN : 2 ≤ N) {y z : ι → ℤ}
    (hyz : ∀ i, 2 * |y i - z i| ≤ N) :
    (cubeWallGraph ι (ZMod N)).Adj (fun i => (y i : ZMod N)) (fun i => (z i : ZMod N)) ↔
      (cubeWallGraph ι ℤ).Adj y z := by
  refine ⟨fun h => ?_, fun h => (intCast_eq_or_adj_of_adj h).resolve_left fun he =>
    h.ne (eq_of_intCast_eq_of_abs_sub_lt he fun i => by linarith [hyz i, abs_nonneg (y i - z i)])⟩
  obtain ⟨-, l, hl | hl⟩ := cubeWallGraph_adj_iff.1 h
  · exact cubeWallGraph_adj_of_intCast_add_single_eq hN hyz hl
  · exact (cubeWallGraph_adj_of_intCast_add_single_eq hN
      (fun i => by rw [abs_sub_comm]; exact hyz i) hl.symm).symm

end Reduction

variable [Fintype ι]

/-! ### Spread, uniqueness and injectivity in tree lengths -/

/-- **The spread bound in integers** ([CA] I (g2)): for `y, z ∈ Z`, a natural number `c` and
`d(Z) + 1 + c < k`, `|yᵢ - zᵢ| + c < k`. -/
theorem abs_sub_add_lt_of_treeLength_add_lt {Z : Finset (ι → ℤ)} {y z : ι → ℤ} (hy : y ∈ Z)
    (hz : z ∈ Z) (i : ι) {k c : ℕ}
    (h : treeLength (⋃ n ∈ Z, unitCube n) (unitCube '' Z) + 1 + c < k) :
    |y i - z i| + c < k := by
  have h1 := ofReal_abs_sub_le_treeLength_add_one (⋃ n ∈ Z, unitCube n) hy hz i
  have h2 : ENNReal.ofReal (|(y i : ℝ) - z i| + c) < k := by
    rw [ENNReal.ofReal_add (abs_nonneg _) (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
    exact (add_le_add_left h1 _).trans_lt h
  rw [← ENNReal.ofReal_natCast k, ENNReal.ofReal_lt_ofReal_iff'] at h2
  have h3 : (((|y i - z i| + c : ℤ)) : ℝ) < ((k : ℤ) : ℝ) := by
    push_cast
    exact h2.1
  exact_mod_cast h3

/-- **The spread bound for two sets** ([CA] I (g2)): for `z, z₀ ∈ Z`, `w, w₀ ∈ W` and
`(d(Z) + 1) + (d(W) + 1) < k`, `|zᵢ - z₀ᵢ| + |wᵢ - w₀ᵢ| < k`. -/
theorem abs_sub_add_abs_sub_lt_of_treeLength_add_lt {Z W : Finset (ι → ℤ)} {z z₀ w w₀ : ι → ℤ}
    (hz : z ∈ Z) (hz₀ : z₀ ∈ Z) (hw : w ∈ W) (hw₀ : w₀ ∈ W) (i : ι) {k : ℕ}
    (h : treeLength (⋃ n ∈ Z, unitCube n) (unitCube '' Z) + 1 +
      (treeLength (⋃ n ∈ W, unitCube n) (unitCube '' W) + 1) < k) :
    |z i - z₀ i| + |w i - w₀ i| < k := by
  have h1 := ofReal_abs_sub_le_treeLength_add_one (⋃ n ∈ Z, unitCube n) hz hz₀ i
  have h1' := ofReal_abs_sub_le_treeLength_add_one (⋃ n ∈ W, unitCube n) hw hw₀ i
  have h2 : ENNReal.ofReal (|(z i : ℝ) - z₀ i| + |(w i : ℝ) - w₀ i|) < k := by
    rw [ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)]
    exact (add_le_add h1 h1').trans_lt h
  rw [← ENNReal.ofReal_natCast k, ENNReal.ofReal_lt_ofReal_iff'] at h2
  have h3 : (((|z i - z₀ i| + |w i - w₀ i| : ℤ)) : ℝ) < ((k : ℤ) : ℝ) := by
    push_cast
    exact h2.1
  exact_mod_cast h3

/-- **Uniqueness of a lift of small spread.** Two sets `Z, W ⊆ ℤ^ι` with the same reduction
mod `N` agree if, for some `z₀`, `|zᵢ - z₀ᵢ| + |wᵢ - z₀ᵢ| < N` for `z ∈ Z`, `w ∈ W`: corners over
the same torus cube then differ by less than `N`. -/
theorem eq_of_image_intCast_eq_of_abs_add_abs_lt {Z W : Finset (ι → ℤ)}
    (h : Z.image (fun n i => (n i : ZMod N)) = W.image fun n i => (n i : ZMod N)) {z₀ : ι → ℤ}
    (hs : ∀ z ∈ Z, ∀ w ∈ W, ∀ i, |z i - z₀ i| + |w i - z₀ i| < N) :
    Z = W := by
  have key : ∀ z ∈ Z, ∀ w ∈ W,
      (fun i => (z i : ZMod N)) = (fun i => (w i : ZMod N)) → z = w :=
    fun z hz w hw hzw => eq_of_intCast_eq_of_abs_sub_lt hzw fun i => by
      have e : z i - w i = (z i - z₀ i) - (w i - z₀ i) := by ring
      rw [e]
      exact (abs_sub _ _).trans_lt (hs z hz w hw i)
  ext x
  constructor
  · intro hx
    have hx' : (fun i => (x i : ZMod N)) ∈ W.image fun n i => (n i : ZMod N) := by
      rw [← h]
      exact Finset.mem_image_of_mem _ hx
    obtain ⟨w, hw, hwx⟩ := Finset.mem_image.1 hx'
    rwa [key x hx w hw hwx.symm]
  · intro hx
    have hx' : (fun i => (x i : ZMod N)) ∈ Z.image fun n i => (n i : ZMod N) := by
      rw [h]
      exact Finset.mem_image_of_mem _ hx
    obtain ⟨z, hz, hzx⟩ := Finset.mem_image.1 hx'
    rwa [← key z hz x hx hzx]

/-- **Uniqueness of the lift through a point, in tree lengths**: if `Z, W ⊆ ℤ^ι` have the same
reduction mod `N`, share a point and `(d(Z) + 1) + (d(W) + 1) < N`, then `Z = W`. -/
theorem eq_of_image_intCast_eq_of_treeLength_add_lt {Z W : Finset (ι → ℤ)}
    (h : Z.image (fun n i => (n i : ZMod N)) = W.image fun n i => (n i : ZMod N)) {z₀ : ι → ℤ}
    (hZ : z₀ ∈ Z) (hW : z₀ ∈ W)
    (hN : treeLength (⋃ n ∈ Z, unitCube n) (unitCube '' Z) + 1 +
      (treeLength (⋃ n ∈ W, unitCube n) (unitCube '' W) + 1) < N) :
    Z = W :=
  eq_of_image_intCast_eq_of_abs_add_abs_lt h fun _ hz _ hw i =>
    abs_sub_add_abs_sub_lt_of_treeLength_add_lt hz hZ hw hW i hN

/-- **Reduction mod `N` is injective on a set of tree length `d(Z) < N - 1`.** -/
theorem injOn_intCast_of_treeLength_add_one_lt {Z : Finset (ι → ℤ)}
    (hN : treeLength (⋃ n ∈ Z, unitCube n) (unitCube '' Z) + 1 < N) :
    InjOn (fun (n : ι → ℤ) (i : ι) => (n i : ZMod N)) Z :=
  injOn_intCast_of_abs_sub_lt fun _ hy _ hz i => by
    simpa using abs_sub_add_lt_of_treeLength_add_lt hy hz i (c := 0) (by simpa using hN)

/-- A set of tree length `d(Z) < N - 1` has as many cubes as its reduction mod `N`. -/
theorem card_image_intCast_of_treeLength_add_one_lt {Z : Finset (ι → ℤ)}
    (hN : treeLength (⋃ n ∈ Z, unitCube n) (unitCube '' Z) + 1 < N) :
    (Z.image fun n i => (n i : ZMod N)).card = Z.card :=
  Finset.card_image_of_injOn (injOn_intCast_of_treeLength_add_one_lt hN)

/-! ### Connectedness -/

section Connected

variable [DecidableEq ι]

/-- **The reduction of a wall-connected set of cubes of `ℤ^ι` is wall-connected**, for every
`N`. -/
theorem connected_induce_image_intCast {Z : Finset (ι → ℤ)}
    (hZ : ((cubeWallGraph ι ℤ).induce (Z : Set (ι → ℤ))).Connected) :
    ((cubeWallGraph ι (ZMod N)).induce
      ((Z.image fun n i => (n i : ZMod N) : Finset (ι → ZMod N)) :
        Set (ι → ZMod N))).Connected := by
  rw [Finset.coe_image]
  exact hZ.induce_image_of_forall_adj fun _ _ _ _ h => intCast_eq_or_adj_of_adj h

/-- **A set of spread `< N - 1` with wall-connected reduction is wall-connected**: walls between
reductions lift (`cubeWallGraph_adj_of_adj_intCast`), and the reduction is injective. -/
theorem connected_induce_of_connected_induce_image_intCast {Z : Finset (ι → ℤ)}
    (hs : ∀ y ∈ Z, ∀ z ∈ Z, ∀ i, |y i - z i| + 1 < N)
    (hX : ((cubeWallGraph ι (ZMod N)).induce
      ((Z.image fun n i => (n i : ZMod N) : Finset (ι → ZMod N)) : Set (ι → ZMod N))).Connected) :
    ((cubeWallGraph ι ℤ).induce (Z : Set (ι → ℤ))).Connected := by
  have hinj : InjOn (fun (n : ι → ℤ) (i : ι) => (n i : ZMod N)) Z :=
    injOn_intCast_of_abs_sub_lt fun y hy z hz i => by linarith [hs y hy z hz i]
  have hg := hinj.leftInvOn_invFunOn.image_image
  rw [Finset.coe_image] at hX
  rw [← hg]
  refine hX.induce_image_of_forall_adj fun a b ha hb h => Or.inr ?_
  have ea : (fun i => (Function.invFunOn (fun (n : ι → ℤ) (i : ι) => (n i : ZMod N)) Z a i :
      ZMod N)) = a := Function.invFunOn_eq ha
  have eb : (fun i => (Function.invFunOn (fun (n : ι → ℤ) (i : ι) => (n i : ZMod N)) Z b i :
      ZMod N)) = b := Function.invFunOn_eq hb
  refine cubeWallGraph_adj_of_adj_intCast ?_
    (hs _ (Function.invFunOn_mem ha) _ (Function.invFunOn_mem hb))
  rw [ea, eb]
  exact h

/-- **Wall-connectedness transfers along the covering map at spread `< N - 1`.** -/
theorem connected_induce_image_intCast_iff {Z : Finset (ι → ℤ)}
    (hs : ∀ y ∈ Z, ∀ z ∈ Z, ∀ i, |y i - z i| + 1 < N) :
    ((cubeWallGraph ι ℤ).induce (Z : Set (ι → ℤ))).Connected ↔
      ((cubeWallGraph ι (ZMod N)).induce
        ((Z.image fun n i => (n i : ZMod N) : Finset (ι → ZMod N)) :
          Set (ι → ZMod N))).Connected :=
  ⟨connected_induce_image_intCast, connected_induce_of_connected_induce_image_intCast hs⟩

/-- **Wall-connectedness transfers along the covering map for `d(Z) + 2 < N`.** -/
theorem connected_induce_image_intCast_iff_of_treeLength_add_two_lt {Z : Finset (ι → ℤ)}
    (hN : treeLength (⋃ n ∈ Z, unitCube n) (unitCube '' Z) + 2 < N) :
    ((cubeWallGraph ι ℤ).induce (Z : Set (ι → ℤ))).Connected ↔
      ((cubeWallGraph ι (ZMod N)).induce
        ((Z.image fun n i => (n i : ZMod N) : Finset (ι → ZMod N)) :
          Set (ι → ZMod N))).Connected :=
  connected_induce_image_intCast_iff fun _ hy _ hz i => by
    simpa using abs_sub_add_lt_of_treeLength_add_lt hy hz i (c := 1)
      (by rwa [Nat.cast_one, add_assoc, one_add_one_eq_two])

end Connected

/-! ### Lifts realizing the torus tree length -/

/-- A torus tree length `< b` is witnessed by a lift of tree length `< b`. -/
theorem exists_image_eq_of_torusTreeLength_lt {X : Finset (ι → ZMod N)} {b : ℝ≥0∞}
    (h : torusTreeLength N X < b) :
    ∃ Z : Finset (ι → ℤ), Z.image (fun n i => (n i : ZMod N)) = X ∧
      treeLength (⋃ n ∈ Z, unitCube n) (unitCube '' Z) < b := by
  simp only [torusTreeLength, iInf_lt_iff] at h
  obtain ⟨Z, hZ, hZb⟩ := h
  exact ⟨Z, hZ, hZb⟩

/-- **Translating a lift through a prescribed point**: if `w₀ ∈ Z` and `π(z₀) = π(w₀)`, the
translate `Z + (z₀ - w₀)` contains `z₀`, has the reduction of `Z` and the tree length of `Z`. -/
theorem exists_mem_image_eq_treeLength_eq_of_mem {Z : Finset (ι → ℤ)} {w₀ z₀ : ι → ℤ}
    (hw₀ : w₀ ∈ Z) (h : (fun i => (z₀ i : ZMod N)) = fun i => (w₀ i : ZMod N)) :
    ∃ W : Finset (ι → ℤ), z₀ ∈ W ∧
      W.image (fun n i => (n i : ZMod N)) = Z.image (fun n i => (n i : ZMod N)) ∧
      treeLength (⋃ n ∈ W, unitCube n) (unitCube '' W) =
        treeLength (⋃ n ∈ Z, unitCube n) (unitCube '' Z) := by
  classical
  exact ⟨Z.image (· + (z₀ - w₀)), Finset.mem_image.2 ⟨w₀, hw₀, add_sub_cancel _ _⟩,
    image_image_add_of_intCast_eq_zero Z (intCast_sub_eq_zero_of_intCast_eq h),
    treeLength_image_add Z _⟩

/-- **The torus tree length is attained** for every `N`: a finite torus tree length is the tree
length of a lift. Lifts of length `< s` (`s ∈ ℕ` above the torus tree length) through a fixed
corner `z₀` spread by at most `s` (`ofReal_abs_sub_le_treeLength_add_one`), so they lie in the box
of radius `s` about `z₀`; every lift translates by a period to one of them
(`treeLength_image_add`), and the infimum is the least of finitely many tree lengths. -/
theorem exists_image_eq_treeLength_eq_torusTreeLength {X : Finset (ι → ZMod N)}
    (hX : torusTreeLength N X ≠ ⊤) :
    ∃ Z : Finset (ι → ℤ), Z.image (fun n i => (n i : ZMod N)) = X ∧
      treeLength (⋃ n ∈ Z, unitCube n) (unitCube '' Z) = torusTreeLength N X := by
  classical
  rcases X.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
  · refine ⟨∅, Finset.image_empty _, le_antisymm (le_torusTreeLength fun Z hZ => ?_)
      (torusTreeLength_le (Finset.image_empty _))⟩
    rw [Finset.image_eq_empty.1 hZ]
  obtain ⟨z₀, hz₀⟩ : ∃ z₀ : ι → ℤ, (fun i => (z₀ i : ZMod N)) = x₀ :=
    ⟨fun i => (ZMod.intCast_surjective (x₀ i)).choose,
      funext fun i => (ZMod.intCast_surjective (x₀ i)).choose_spec⟩
  obtain ⟨s, hs⟩ := exists_nat_gt (torusTreeLength N X).toReal
  have hXs : torusTreeLength N X < s := by
    have := (ENNReal.lt_ofReal_iff_toReal_lt hX).2 hs
    rwa [ENNReal.ofReal_natCast] at this
  set F := (Fintype.piFinset fun i => Finset.Icc (z₀ i - s) (z₀ i + s)).powerset.filter
    fun Z => Z.image (fun n i => (n i : ZMod N)) = X
  -- every lift of length `< s` is, up to a period, a member of `F`
  have key : ∀ W : Finset (ι → ℤ), W.image (fun n i => (n i : ZMod N)) = X →
      treeLength (⋃ n ∈ W, unitCube n) (unitCube '' W) < s →
      ∃ Z ∈ F, treeLength (⋃ n ∈ Z, unitCube n) (unitCube '' Z) =
        treeLength (⋃ n ∈ W, unitCube n) (unitCube '' W) := by
    intro W hW hWs
    have hx₀W : x₀ ∈ W.image fun n i => (n i : ZMod N) := by rw [hW]; exact hx₀
    obtain ⟨w₀, hw₀, hw₀x⟩ := Finset.mem_image.1 hx₀W
    have ht := intCast_sub_eq_zero_of_intCast_eq (N := N) (y := z₀) (z := w₀)
      (hz₀.trans hw₀x.symm)
    refine ⟨W.image (· + (z₀ - w₀)), Finset.mem_filter.2 ⟨Finset.mem_powerset.2 fun z hz => ?_,
      by rw [image_image_add_of_intCast_eq_zero W ht, hW]⟩, treeLength_image_add W _⟩
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 hz
    rw [Fintype.mem_piFinset]
    intro i
    have h := abs_sub_add_lt_of_treeLength_add_lt hw hw₀ i (k := s + 1) (c := 0) (by
      rw [Nat.cast_zero, add_zero, Nat.cast_add, Nat.cast_one]
      exact ENNReal.add_lt_add_right ENNReal.one_ne_top hWs)
    simp only [Nat.cast_zero, add_zero, Nat.cast_add, Nat.cast_one] at h
    have h' := abs_lt.1 h
    rw [Finset.mem_Icc]
    simp only [Pi.add_apply, Pi.sub_apply]
    constructor <;> omega
  obtain ⟨W₁, hW₁, hW₁s⟩ := exists_image_eq_of_torusTreeLength_lt hXs
  obtain ⟨Z₁, hZ₁F, -⟩ := key W₁ hW₁ hW₁s
  obtain ⟨Z, hZF, hZmin⟩ := F.exists_min_image
    (fun Z => treeLength (⋃ n ∈ Z, unitCube n) (unitCube '' Z)) ⟨Z₁, hZ₁F⟩
  have hZX := (Finset.mem_filter.1 hZF).2
  refine ⟨Z, hZX, le_antisymm ?_ (torusTreeLength_le hZX)⟩
  by_contra hlt
  rw [not_le] at hlt
  obtain ⟨b, hb₁, hb₂⟩ := exists_between (lt_min hlt hXs)
  obtain ⟨W, hW, hWb⟩ := exists_image_eq_of_torusTreeLength_lt hb₁
  obtain ⟨Z', hZ'F, hZ'W⟩ := key W hW (hWb.trans (hb₂.trans_le (min_le_right _ _)))
  have hle : treeLength (⋃ n ∈ Z, unitCube n) (unitCube '' Z) ≤
      treeLength (⋃ n ∈ Z', unitCube n) (unitCube '' Z') := hZmin Z' hZ'F
  rw [hZ'W] at hle
  exact absurd (hWb.trans (hb₂.trans_le (min_le_left _ _))) (not_lt.2 hle)

/-- **A lift through a prescribed corner realizing the torus tree length**, with coordinates
spread by at most `torusTreeLength N X + 1` ([CA] I (g2)). -/
theorem exists_mem_image_eq_treeLength_eq_torusTreeLength {X : Finset (ι → ZMod N)}
    (hX : torusTreeLength N X ≠ ⊤) {z₀ : ι → ℤ} (hz₀ : (fun i => (z₀ i : ZMod N)) ∈ X) :
    ∃ Z : Finset (ι → ℤ), z₀ ∈ Z ∧ Z.image (fun n i => (n i : ZMod N)) = X ∧
      treeLength (⋃ n ∈ Z, unitCube n) (unitCube '' Z) = torusTreeLength N X ∧
      ∀ z ∈ Z, ∀ z' ∈ Z, ∀ i, ENNReal.ofReal |(z i : ℝ) - z' i| ≤ torusTreeLength N X + 1 := by
  obtain ⟨W, hW, hWd⟩ := exists_image_eq_treeLength_eq_torusTreeLength hX
  have hz₀W : (fun i => (z₀ i : ZMod N)) ∈ W.image fun n i => (n i : ZMod N) := by
    rw [hW]
    exact hz₀
  obtain ⟨w₀, hw₀, hw₀z⟩ := Finset.mem_image.1 hz₀W
  obtain ⟨Z, hz₀Z, hZW, hZd⟩ := exists_mem_image_eq_treeLength_eq_of_mem hw₀ hw₀z.symm
  refine ⟨Z, hz₀Z, hZW.trans hW, hZd.trans hWd, fun z hz z' hz' i => ?_⟩
  rw [← hWd, ← hZd]
  exact ofReal_abs_sub_le_treeLength_add_one _ hz hz' i

/-! ### Small polymers through a cube: the torus and `ℤ^ι` -/

section Equiv

variable [DecidableEq ι] {L : ℝ≥0∞}

/-- **The reduction of a small polymer through `q`** (`2 (L + 1) < N`): a wall-connected
`Z ∋ q` of cubes of `ℤ^ι` with `d(Z) ≤ L` reduces to a wall-connected `π(Z) ∋ π(q)` with
`torusTreeLength N (π(Z)) = d(Z) ≤ L` (`torusTreeLength_eq_of_two_mul_le`) and `#π(Z) = #Z`. -/
theorem image_intCast_of_two_mul_add_one_lt (hN : 2 * (L + 1) < N) {q : ι → ℤ}
    {Z : Finset (ι → ℤ)}
    (hZ : q ∈ Z ∧ ((cubeWallGraph ι ℤ).induce (Z : Set (ι → ℤ))).Connected ∧
      treeLength (⋃ n ∈ Z, unitCube n) (unitCube '' Z) ≤ L) :
    ((fun i => (q i : ZMod N)) ∈ Z.image (fun n i => (n i : ZMod N)) ∧
      ((cubeWallGraph ι (ZMod N)).induce
        ((Z.image fun n i => (n i : ZMod N) : Finset (ι → ZMod N)) :
          Set (ι → ZMod N))).Connected ∧
      torusTreeLength N (Z.image fun n i => (n i : ZMod N)) ≤ L) ∧
    torusTreeLength N (Z.image fun n i => (n i : ZMod N)) =
      treeLength (⋃ n ∈ Z, unitCube n) (unitCube '' Z) ∧
    (Z.image fun n i => (n i : ZMod N)).card = Z.card := by
  obtain ⟨hq, hconn, hZL⟩ := hZ
  have hd : torusTreeLength N (Z.image fun n i => (n i : ZMod N)) =
      treeLength (⋃ n ∈ Z, unitCube n) (unitCube '' Z) :=
    torusTreeLength_eq_of_two_mul_le rfl
      ((by gcongr : 2 * (treeLength (⋃ n ∈ Z, unitCube n) (unitCube '' Z) + 1) ≤
        2 * (L + 1)).trans hN.le)
  have hL : L + 1 < N := (le_mul_of_one_le_left' one_le_two).trans_lt hN
  exact ⟨⟨Finset.mem_image_of_mem _ hq, connected_induce_image_intCast hconn, hd.trans_le hZL⟩,
    hd, card_image_intCast_of_treeLength_add_one_lt ((add_le_add_left hZL 1).trans_lt hL)⟩

/-- **The lift through `q` of a small torus polymer through `π(q)`** (`2 (L + 1) < N`): a
wall-connected `X ∋ π(q)` with `torusTreeLength N X ≤ L` is the reduction of a wall-connected
`Z ∋ q` with `d(Z) = torusTreeLength N X`. -/
theorem exists_lift_of_two_mul_add_one_lt (hN : 2 * (L + 1) < N) (q : ι → ℤ)
    {X : Finset (ι → ZMod N)}
    (hX : (fun i => (q i : ZMod N)) ∈ X ∧
      ((cubeWallGraph ι (ZMod N)).induce (X : Set (ι → ZMod N))).Connected ∧
      torusTreeLength N X ≤ L) :
    ∃ Z : Finset (ι → ℤ), (q ∈ Z ∧ ((cubeWallGraph ι ℤ).induce (Z : Set (ι → ℤ))).Connected ∧
      treeLength (⋃ n ∈ Z, unitCube n) (unitCube '' Z) ≤ L) ∧
      Z.image (fun n i => (n i : ZMod N)) = X ∧
      treeLength (⋃ n ∈ Z, unitCube n) (unitCube '' Z) = torusTreeLength N X := by
  obtain ⟨hq, hconn, hXL⟩ := hX
  have hL : L < N := (le_self_add.trans (le_mul_of_one_le_left' one_le_two)).trans_lt hN
  obtain ⟨Z, hqZ, hZX, hZd, -⟩ :=
    exists_mem_image_eq_treeLength_eq_torusTreeLength (ne_top_of_lt (hXL.trans_lt hL)) hq
  have hZL : treeLength (⋃ n ∈ Z, unitCube n) (unitCube '' Z) ≤ L := hZd.le.trans hXL
  have h2 : treeLength (⋃ n ∈ Z, unitCube n) (unitCube '' Z) + 2 < N :=
    calc _ ≤ 2 * L + 2 := by
          gcongr
          exact hZL.trans (le_mul_of_one_le_left' one_le_two)
      _ = 2 * (L + 1) := by ring
      _ < N := hN
  refine ⟨Z, ⟨hqZ, ?_, hZL⟩, hZX, hZd⟩
  rw [connected_induce_image_intCast_iff_of_treeLength_add_two_lt h2, hZX]
  exact hconn

/-- **Small polymers through a cube are the same on the torus and on `ℤ^ι`** ([RN1, App. B],
[CVM1, §5]). For `2 (L + 1) < N` and `q ∈ ℤ^ι`, reduction mod `N` is a bijection from the
wall-connected sets `Z ∋ q` of cubes of `ℤ^ι` with `d(Z) ≤ L` onto the wall-connected sets
`X ∋ π(q)` of cubes of `(ℤ/N)^ι` with `torusTreeLength N X ≤ L`; the inverse is the lift through
`q` (`exists_lift_of_two_mul_add_one_lt`), unique by `eq_of_image_intCast_eq_of_treeLength_add_lt`.
-/
noncomputable def torusCoveringEquiv (hN : 2 * (L + 1) < N) (q : ι → ℤ) :
    {Z : Finset (ι → ℤ) // q ∈ Z ∧ ((cubeWallGraph ι ℤ).induce (Z : Set (ι → ℤ))).Connected ∧
      treeLength (⋃ n ∈ Z, unitCube n) (unitCube '' Z) ≤ L} ≃
    {X : Finset (ι → ZMod N) // (fun i => (q i : ZMod N)) ∈ X ∧
      ((cubeWallGraph ι (ZMod N)).induce (X : Set (ι → ZMod N))).Connected ∧
      torusTreeLength N X ≤ L} where
  toFun Z := ⟨Z.1.image fun n i => (n i : ZMod N), (image_intCast_of_two_mul_add_one_lt hN Z.2).1⟩
  invFun X := ⟨(exists_lift_of_two_mul_add_one_lt hN q X.2).choose,
    (exists_lift_of_two_mul_add_one_lt hN q X.2).choose_spec.1⟩
  left_inv Z := by
    obtain ⟨⟨hq, -, hL⟩, hX, -⟩ := (exists_lift_of_two_mul_add_one_lt hN q
      (image_intCast_of_two_mul_add_one_lt hN Z.2).1).choose_spec
    have hZL := Z.2.2.2
    exact Subtype.ext (eq_of_image_intCast_eq_of_treeLength_add_lt hX hq Z.2.1
      (calc _ ≤ L + 1 + (L + 1) := by gcongr
        _ = 2 * (L + 1) := (two_mul _).symm
        _ < N := hN))
  right_inv X := Subtype.ext (exists_lift_of_two_mul_add_one_lt hN q X.2).choose_spec.2.1

variable (hN : 2 * (L + 1) < N) (q : ι → ℤ)

/-- The bijection is the reduction mod `N`. -/
@[simp]
theorem coe_torusCoveringEquiv_apply (Z) :
    (torusCoveringEquiv hN q Z : Finset (ι → ZMod N)) = Z.1.image fun n i => (n i : ZMod N) :=
  rfl

/-- The lift through `q` reduces to the torus polymer. -/
@[simp]
theorem image_coe_torusCoveringEquiv_symm_apply (X) :
    ((torusCoveringEquiv hN q).symm X).1.image (fun n i => (n i : ZMod N)) = X.1 := by
  have := congrArg Subtype.val ((torusCoveringEquiv hN q).apply_symm_apply X)
  rwa [coe_torusCoveringEquiv_apply] at this

/-- **The tree length is preserved by the reduction of small polymers**:
`torusTreeLength N (π(Z)) = d(Z)`. -/
theorem torusTreeLength_torusCoveringEquiv_apply (Z) :
    torusTreeLength N (torusCoveringEquiv hN q Z).1 =
      treeLength (⋃ n ∈ Z.1, unitCube n) (unitCube '' Z.1) :=
  (image_intCast_of_two_mul_add_one_lt hN Z.2).2.1

/-- **The number of cubes is preserved by the reduction of small polymers.** -/
theorem card_torusCoveringEquiv_apply (Z) :
    (torusCoveringEquiv hN q Z).1.card = Z.1.card :=
  (image_intCast_of_two_mul_add_one_lt hN Z.2).2.2

/-- The lift through `q` has the torus tree length. -/
theorem treeLength_torusCoveringEquiv_symm_apply (X) :
    treeLength (⋃ n ∈ ((torusCoveringEquiv hN q).symm X).1, unitCube n)
        (unitCube '' ((torusCoveringEquiv hN q).symm X).1) = torusTreeLength N X.1 := by
  rw [← torusTreeLength_torusCoveringEquiv_apply hN q, Equiv.apply_symm_apply]

/-- The lift through `q` has as many cubes as the torus polymer. -/
theorem card_torusCoveringEquiv_symm_apply (X) :
    ((torusCoveringEquiv hN q).symm X).1.card = X.1.card := by
  rw [← card_torusCoveringEquiv_apply hN q, Equiv.apply_symm_apply]

variable {N₁ N₂ : ℕ} (h₁ : 2 * (L + 1) < N₁) (h₂ : 2 * (L + 1) < N₂)

/-- **Small polymers through a cube are the same on any two large tori** ([CVM1, §5]): the
composite of the lift through `q` from `(ℤ/N₁)^ι` and the reduction to `(ℤ/N₂)^ι` preserves the
torus tree length. -/
theorem torusTreeLength_torusCoveringEquiv_symm_trans_apply (X) :
    torusTreeLength N₂ (((torusCoveringEquiv h₁ q).symm.trans (torusCoveringEquiv h₂ q)) X).1 =
      torusTreeLength N₁ X.1 := by
  rw [Equiv.trans_apply, torusTreeLength_torusCoveringEquiv_apply,
    treeLength_torusCoveringEquiv_symm_apply]

/-- The identification of small polymers through `q` on two tori preserves the number of
cubes. -/
theorem card_torusCoveringEquiv_symm_trans_apply (X) :
    (((torusCoveringEquiv h₁ q).symm.trans (torusCoveringEquiv h₂ q)) X).1.card = X.1.card := by
  rw [Equiv.trans_apply, card_torusCoveringEquiv_apply, card_torusCoveringEquiv_symm_apply]

end Equiv

end EuclideanSpace
