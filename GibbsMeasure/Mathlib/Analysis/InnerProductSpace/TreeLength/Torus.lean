/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.InnerProductSpace.TreeLength
public import Mathlib.Data.ZMod.Basic
public import GibbsMeasure.Mathlib.Combinatorics.SimpleGraph.CubeWallGraph

/-!
# Tree lengths of sets of cubes of the discrete torus

The cubes of the flat torus `ℝ^ι / Nℤ^ι` are indexed by `(ℤ/N)^ι`, and the covering map
`ℤ^ι → (ℤ/N)^ι` is reduction mod `N` in each coordinate. For a finite set `X` of torus cubes,

  `torusTreeLength N X := ⨅ {d(X̂) | X̂ ⊆ ℤ^ι finite, X̂ mod N = X}`

is the least linear size (`d(X̂) = treeLength (⋃ n ∈ X̂, unitCube n) (unitCube '' X̂)`) of a set of
cubes of `ℤ^ι` projecting onto `X`; the projection need not be injective on `X̂`. It is the
region `R = unitCube` case of `torusTreeLengthIn R N X`, the same infimum over networks in
`⋃ n ∈ X̂, R n` (`torusTreeLengthIn_mono`: a larger region gives a smaller size;
`card_le_three_pow_mul_torusTreeLengthIn_add_one`: the volume bound holds in every region).
Bałaban's lattices are tori (CMP 109 §0), and [CA] I (g1)–(g3) measures `d_j` there by tree graphs
of the flat torus. The flat torus is not a normed space, so `treeLength` does not apply to it, and
the covering map is used instead. (A network of the flat torus lifts, along a spanning tree, to a
network of `ℝ^ι` meeting a set of cubes that projects onto `X`, and networks of `ℝ^ι` project;
this comparison is not formalized.) With `d = #ι` and the torus wall graph
`SimpleGraph.cubeWallGraph ι (ZMod N)` (`addCayley (range fun i => Pi.single i 1)`) on
`ι → ZMod N`, for every `N`:

* **volume bound** `card_le_three_pow_mul_torusTreeLength_add_one`: `#X ≤ 3ᵈ (d(X) + 1)`;
* **upper bound** `torusTreeLength_add_one_le_card`: `d(X) + 1 ≤ #X` for wall-connected `X`
  (lift a spanning tree step by step, `exists_lift_adj`);
* **domain count** (CMP 109 (0.26), [CA] (g1) "on every `𝕋_ς`"):
  `summable_exp_neg_mul_torusTreeLength`, `tsum_exp_neg_mul_torusTreeLength_le`, with the
  constants of `ℤᵈ`;
* **family sum** (CMP 116 (2.29)): `sum_cover_prod_exp_neg_mul_torusTreeLength_le_one`;
* **composition** (CMP 116 (2.27)): `torusTreeLength_union_le`,
  `torusTreeLength_biUnion_add_le` (`d(⋃ D) + a ≤ ∑ (d(Y) + a)`, `a ≥ √(d + 3)`), by translating
  lifts by periods so that they touch.

None of these needs `N` large. The size condition enters only in comparing with `ℤᵈ`:

* **non-wrapping domains** ([CA] I (g3)) `torusTreeLength_eq_of_two_mul_le`: if `X̂` projects onto
  `X` and `2 (d(X̂) + 1) ≤ N`, then `torusTreeLength N X = d(X̂)`. Any other `Ŷ` projecting onto `X`
  with `d(Ŷ) < d(X̂)` would have, like `X̂`, coordinates spread by at most `d + 1` ([CA] (g2),
  `ofReal_abs_sub_le_treeLength_add_one`), hence differences of corners `< N` in absolute value,
  hence be a translate of `X̂` by a period, of the same size. [CA] asks for `X` inside a cube of
  side `N/4`; `d(X̂) ≤ N/2 - 1` suffices.
-/

@[expose] public section

open MeasureTheory Set SimpleGraph
open scoped ENNReal NNReal

namespace EuclideanSpace

variable {ι : Type*} {N : ℕ}

section Lift

variable [DecidableEq ι]

/-- Reduction mod `N` of a unit step of `ℤ^ι` is the unit step of `(ℤ/N)^ι`. -/
theorem intCast_single_one (l : ι) :
    (fun i => ((Pi.single l (1 : ℤ) : ι → ℤ) i : ZMod N)) = Pi.single l 1 := by
  funext i
  by_cases h : i = l
  · subst h
    simp
  · simp [h]

/-- **Lifting a step of the torus wall graph.** If `x ~ y` on the torus and `x'` lifts `x`, then
some `y'` adjacent to `x'` in `ℤ^ι` lifts `y`. -/
theorem exists_lift_adj {x y : ι → ZMod N}
    (h : (cubeWallGraph ι (ZMod N)).Adj x y) {x' : ι → ℤ}
    (hx' : (fun i => (x' i : ZMod N)) = x) :
    ∃ y' : ι → ℤ, (fun i => (y' i : ZMod N)) = y ∧
      (cubeWallGraph ι ℤ).Adj x' y' := by
  obtain ⟨-, hmem⟩ := (addCayley_adj_iff_neg_add_mem _).1 h
  have hne : ∀ l : ι, (Pi.single l (1 : ℤ) : ι → ℤ) ≠ 0 := fun l h => by
    simpa using congrFun h l
  rcases hmem with ⟨l, hl⟩ | ⟨l, hl⟩
  · refine ⟨x' + Pi.single l 1, ?_, (addCayley_adj_iff_neg_add_mem _).2
      ⟨fun h => hne l (add_eq_left.1 h), Or.inl ⟨l, by simp⟩⟩⟩
    have hl' : (Pi.single l (1 : ZMod N) : ι → ZMod N) = -x + y := hl
    calc (fun i => ((x' + Pi.single l (1 : ℤ) : ι → ℤ) i : ZMod N))
        = (fun i => (x' i : ZMod N)) + fun i => ((Pi.single l (1 : ℤ) : ι → ℤ) i : ZMod N) := by
          funext i
          simp
      _ = y := by rw [hx', intCast_single_one, hl', add_neg_cancel_left]
  · refine ⟨x' - Pi.single l 1, ?_, (addCayley_adj_iff_neg_add_mem _).2
      ⟨fun h => hne l (sub_eq_self.1 h), Or.inr ⟨l, by simp⟩⟩⟩
    have hl' : (Pi.single l (1 : ZMod N) : ι → ZMod N) = -(-x + y) := hl
    calc (fun i => ((x' - Pi.single l (1 : ℤ) : ι → ℤ) i : ZMod N))
        = (fun i => (x' i : ZMod N)) - fun i => ((Pi.single l (1 : ℤ) : ι → ℤ) i : ZMod N) := by
          funext i
          simp
      _ = y := by
          rw [hx', intCast_single_one, hl']
          abel

end Lift

variable [Fintype ι]

/-- The **tree length of a set of cubes of the discrete torus in a network region** `R`: the least
`treeLength (⋃ n ∈ Z, R n) (unitCube '' Z)` over the finite sets `Z` of cubes of `ℤ^ι` whose
reduction mod `N` is `X`, the networks lying in the union of the regions `R n`, `n ∈ Z`, and
meeting every cube of `Z`. `R = unitCube` is Bałaban's size (networks inside the cubes,
`torusTreeLength`); `R = cubeSkeleton` is the size by connected unions of cube edges
(`TreeLength/Skeleton.lean`). -/
noncomputable def torusTreeLengthIn (R : (ι → ℤ) → Set (EuclideanSpace ℝ ι)) (N : ℕ)
    (X : Finset (ι → ZMod N)) : ℝ≥0∞ :=
  ⨅ (Z : Finset (ι → ℤ)) (_ : Z.image (fun n i => (n i : ZMod N)) = X),
    treeLength (⋃ n ∈ Z, R n) (unitCube '' Z)

/-- The **tree length of a set of cubes of the discrete torus** `(ℤ/N)^ι`: the least tree length
`d(Z)` of a finite set `Z` of cubes of `ℤ^ι` whose reduction mod `N` is `X`, the networks lying
inside the cubes (`torusTreeLengthIn` at the region `unitCube`; formula `torusTreeLength_def`). -/
noncomputable def torusTreeLength (N : ℕ) (X : Finset (ι → ZMod N)) : ℝ≥0∞ :=
  torusTreeLengthIn unitCube N X

/-- The defining formula of the torus tree length. -/
theorem torusTreeLength_def (N : ℕ) (X : Finset (ι → ZMod N)) :
    torusTreeLength N X = ⨅ (Z : Finset (ι → ℤ)) (_ : Z.image (fun n i => (n i : ZMod N)) = X),
      treeLength (⋃ n ∈ Z, unitCube n) (unitCube '' Z) :=
  rfl

section Region

variable {R R' : (ι → ℤ) → Set (EuclideanSpace ℝ ι)}

/-- A set of cubes of `ℤ^ι` projecting onto `X` bounds the torus tree length of `X` in a
region. -/
theorem torusTreeLengthIn_le {X : Finset (ι → ZMod N)} {Z : Finset (ι → ℤ)}
    (hZ : Z.image (fun n i => (n i : ZMod N)) = X) :
    torusTreeLengthIn R N X ≤ treeLength (⋃ n ∈ Z, R n) (unitCube '' Z) :=
  iInf₂_le Z hZ

/-- A lower bound valid for every set of cubes of `ℤ^ι` projecting onto `X` holds for the torus
tree length of `X` in a region. -/
theorem le_torusTreeLengthIn {X : Finset (ι → ZMod N)} {b : ℝ≥0∞}
    (h : ∀ Z : Finset (ι → ℤ), Z.image (fun n i => (n i : ZMod N)) = X →
      b ≤ treeLength (⋃ n ∈ Z, R n) (unitCube '' Z)) :
    b ≤ torusTreeLengthIn R N X :=
  le_iInf₂ h

/-- A lower bound `b ≤ d_R(Z) + c`, valid for every set `Z` of cubes of `ℤ^ι` projecting onto
`X`, holds for the torus tree length of `X` in the region `R`. -/
theorem le_torusTreeLengthIn_add {X : Finset (ι → ZMod N)} {b c : ℝ≥0∞}
    (h : ∀ Z : Finset (ι → ℤ), Z.image (fun n i => (n i : ZMod N)) = X →
      b ≤ treeLength (⋃ n ∈ Z, R n) (unitCube '' Z) + c) :
    b ≤ torusTreeLengthIn R N X + c := by
  simp only [torusTreeLengthIn, ENNReal.iInf_add]
  exact le_iInf₂ h

/-- **Monotonicity in the region**: a larger region admits more networks, so a smaller size. -/
theorem torusTreeLengthIn_mono (h : ∀ n, R n ⊆ R' n) (N : ℕ) (X : Finset (ι → ZMod N)) :
    torusTreeLengthIn R' N X ≤ torusTreeLengthIn R N X :=
  le_torusTreeLengthIn fun _ hZ => (torusTreeLengthIn_le hZ).trans
    (treeLength_anti (iUnion₂_mono fun n _ => h n))

/-- **Volume bound on the torus in any region**: `#X ≤ 3ᵈ (d_R(X) + 1)` for every set `X` of torus
cubes, from the volume bound on `ℤᵈ` (in any ambient set) for any set of cubes projecting onto
`X`. -/
theorem card_le_three_pow_mul_torusTreeLengthIn_add_one (R : (ι → ℤ) → Set (EuclideanSpace ℝ ι))
    (X : Finset (ι → ZMod N)) :
    (X.card : ℝ≥0∞) ≤ 3 ^ Fintype.card ι * (torusTreeLengthIn R N X + 1) := by
  have h3 : (3 : ℝ≥0∞) ^ Fintype.card ι ≠ 0 := pow_ne_zero _ (by norm_num)
  have h3' : (3 : ℝ≥0∞) ^ Fintype.card ι ≠ ⊤ := ENNReal.pow_ne_top (by norm_num)
  simp only [torusTreeLengthIn, ENNReal.iInf_add, ENNReal.mul_iInf_of_ne h3 h3']
  refine le_iInf₂ fun Z hZ => ?_
  calc (X.card : ℝ≥0∞) ≤ Z.card := by
        rw [← hZ]
        exact_mod_cast Finset.card_image_le
    _ ≤ _ := card_le_three_pow_mul_treeLength_add_one _ Z

end Region

/-- A set of cubes of `ℤ^ι` projecting onto `X` bounds the torus tree length of `X`. -/
theorem torusTreeLength_le {X : Finset (ι → ZMod N)} {Z : Finset (ι → ℤ)}
    (hZ : Z.image (fun n i => (n i : ZMod N)) = X) :
    torusTreeLength N X ≤ treeLength (⋃ n ∈ Z, unitCube n) (unitCube '' Z) :=
  torusTreeLengthIn_le hZ

/-- A lower bound valid for every set of cubes of `ℤ^ι` projecting onto `X` holds for the torus
tree length of `X`. -/
theorem le_torusTreeLength {X : Finset (ι → ZMod N)} {b : ℝ≥0∞}
    (h : ∀ Z : Finset (ι → ℤ), Z.image (fun n i => (n i : ZMod N)) = X →
      b ≤ treeLength (⋃ n ∈ Z, unitCube n) (unitCube '' Z)) :
    b ≤ torusTreeLength N X :=
  le_torusTreeLengthIn h

/-- **Volume bound on the torus**: `#X ≤ 3ᵈ (d(X) + 1)` for every set `X` of torus cubes, from the
volume bound on `ℤᵈ` for any set of cubes projecting onto `X`. -/
theorem card_le_three_pow_mul_torusTreeLength_add_one (X : Finset (ι → ZMod N)) :
    (X.card : ℝ≥0∞) ≤ 3 ^ Fintype.card ι * (torusTreeLength N X + 1) :=
  card_le_three_pow_mul_torusTreeLengthIn_add_one unitCube X

/-- A lower bound `b ≤ d(Z) + c`, valid for every set `Z` of cubes of `ℤ^ι` projecting onto `X`,
holds for the torus tree length of `X`. -/
theorem le_torusTreeLength_add {X : Finset (ι → ZMod N)} {b c : ℝ≥0∞}
    (h : ∀ Z : Finset (ι → ℤ), Z.image (fun n i => (n i : ZMod N)) = X →
      b ≤ treeLength (⋃ n ∈ Z, unitCube n) (unitCube '' Z) + c) :
    b ≤ torusTreeLength N X + c :=
  le_torusTreeLengthIn_add h

/-- **Non-wrapping domains** ([CA] I (g3)). If `Z` projects onto `X` and `2 (d(Z) + 1) ≤ N`, then
the torus tree length of `X` is `d(Z)`: a set `W` projecting onto `X` with `d(W) < d(Z)` would be
the translate of `Z` by the period `w₀ - z₀`, since corners of `W` and of `Z` over the same torus
cube differ by that period up to a multiple of `N` of absolute value
`< (d(W) + 1) + (d(Z) + 1) ≤ N` (`ofReal_abs_sub_le_treeLength_add_one`), and translates have
the same tree length (`treeLength_image_add`). -/
theorem torusTreeLength_eq_of_two_mul_le {X : Finset (ι → ZMod N)} {Z : Finset (ι → ℤ)}
    (hZ : Z.image (fun n i => (n i : ZMod N)) = X)
    (hN : 2 * (treeLength (⋃ n ∈ Z, unitCube n) (unitCube '' Z) + 1) ≤ N) :
    torusTreeLength N X = treeLength (⋃ n ∈ Z, unitCube n) (unitCube '' Z) := by
  classical
  refine le_antisymm (torusTreeLength_le hZ) (le_torusTreeLength fun W hW => ?_)
  by_contra hlt
  rw [not_le] at hlt
  set dZ := treeLength (⋃ n ∈ Z, unitCube n) (unitCube '' Z) with hdZ_def
  have hdZ : dZ ≠ ⊤ := by
    intro h
    rw [h, top_add, ENNReal.mul_top two_ne_zero, top_le_iff] at hN
    exact ENNReal.natCast_ne_top N hN
  have hN₀ : (0 : ℝ) < N := by
    have h2 : (0 : ℝ≥0∞) < N := lt_of_lt_of_le (by positivity) hN
    exact_mod_cast h2
  obtain ⟨z₀, hz₀⟩ : Z.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    rintro rfl
    simp [hdZ_def] at hdZ
  have hx₀ : (fun i => (z₀ i : ZMod N)) ∈ W.image (fun n i => (n i : ZMod N)) := by
    rw [hW, ← hZ]
    exact Finset.mem_image_of_mem _ hz₀
  obtain ⟨w₀, hw₀, hw₀z⟩ := Finset.mem_image.1 hx₀
  -- corners over the same torus cube differ by the period `w₀ - z₀`
  have key : ∀ w ∈ W, ∀ z ∈ Z, (fun i => (w i : ZMod N)) = (fun i => (z i : ZMod N)) →
      w = z + (w₀ - z₀) := by
    intro w hw z hz hwz
    funext i
    have h1 := ofReal_abs_sub_le_treeLength_add_one (⋃ n ∈ W, unitCube n) hw hw₀ i
    have h2 := ofReal_abs_sub_le_treeLength_add_one (⋃ n ∈ Z, unitCube n) hz hz₀ i
    have hsum : ENNReal.ofReal (|(w i : ℝ) - w₀ i| + |(z i : ℝ) - z₀ i|) < N := by
      rw [ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)]
      calc _ < (dZ + 1) + (dZ + 1) :=
            ENNReal.add_lt_add_of_lt_of_le ENNReal.ofReal_ne_top
              (h1.trans_lt (ENNReal.add_lt_add_right ENNReal.one_ne_top hlt)) h2
        _ = 2 * (dZ + 1) := (two_mul _).symm
        _ ≤ N := hN
    rw [← ENNReal.ofReal_natCast, ENNReal.ofReal_lt_ofReal_iff hN₀] at hsum
    have hu : (N : ℤ) ∣ (w i - w₀ i) - (z i - z₀ i) := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      have e1 : (w i : ZMod N) = z i := congrFun hwz i
      have e2 : (w₀ i : ZMod N) = z₀ i := congrFun hw₀z i
      push_cast
      rw [e1, ← e2]
      ring
    have hu' : |(w i - w₀ i) - (z i - z₀ i)| < N := by
      have : |(((w i - w₀ i) - (z i - z₀ i) : ℤ) : ℝ)| < N := by
        push_cast
        exact (abs_sub _ _).trans_lt hsum
      exact_mod_cast this
    have := Int.eq_zero_of_abs_lt_dvd hu hu'
    simp only [Pi.add_apply, Pi.sub_apply]
    omega
  have hWZ : W = Z.image (· + (w₀ - z₀)) := by
    ext w
    constructor
    · intro hw
      have hwX : (fun i => (w i : ZMod N)) ∈ Z.image (fun n i => (n i : ZMod N)) := by
        rw [hZ, ← hW]
        exact Finset.mem_image_of_mem _ hw
      obtain ⟨z, hz, hzw⟩ := Finset.mem_image.1 hwX
      exact Finset.mem_image.2 ⟨z, hz, (key w hw z hz hzw.symm).symm⟩
    · intro hw
      obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hw
      have hzX : (fun i => (z i : ZMod N)) ∈ W.image (fun n i => (n i : ZMod N)) := by
        rw [hW, ← hZ]
        exact Finset.mem_image_of_mem _ hz
      obtain ⟨w, hw', hwz⟩ := Finset.mem_image.1 hzX
      rw [← key w hw' z hz hwz]
      exact hw'
  rw [hWZ, treeLength_image_add] at hlt
  exact lt_irrefl _ hlt

/-- Translating a set of cubes of `ℤ^ι` by a period does not change its projection to the
torus. -/
theorem image_image_add_of_intCast_eq_zero (Z : Finset (ι → ℤ)) {t : ι → ℤ}
    (ht : (fun i => (t i : ZMod N)) = 0) :
    (Z.image (· + t)).image (fun n i => (n i : ZMod N)) = Z.image (fun n i => (n i : ZMod N)) := by
  rw [Finset.image_image]
  refine Finset.image_congr fun n _ => ?_
  funext i
  have : (t i : ZMod N) = 0 := congrFun ht i
  simp [this]

variable [DecidableEq ι]

/-- **Lifting a junction.** If the torus cubes `y`, `z` are equal or adjacent and `y'`, `z'` lift
them, some period `t` (`t ≡ 0 mod N`) makes `z' + t` equal or adjacent to `y'`. -/
theorem exists_period_sum_abs_sub_le_one {y z : ι → ZMod N}
    (h : y = z ∨ (cubeWallGraph ι (ZMod N)).Adj y z)
    {y' z' : ι → ℤ} (hy' : (fun i => (y' i : ZMod N)) = y)
    (hz' : (fun i => (z' i : ZMod N)) = z) :
    ∃ t : ι → ℤ, (fun i => (t i : ZMod N)) = 0 ∧ ∑ i, |(z' + t) i - y' i| ≤ 1 := by
  rcases h with rfl | hadj
  · refine ⟨y' - z', ?_, by simp⟩
    funext i
    have := congrFun (hy'.trans hz'.symm) i
    simp only [Pi.sub_apply, Int.cast_sub, Pi.zero_apply] at this ⊢
    rw [this, sub_self]
  · obtain ⟨w, hw, hadjw⟩ := exists_lift_adj hadj hy'
    refine ⟨w - z', ?_, ?_⟩
    · funext i
      have := congrFun (hw.trans hz'.symm) i
      simp only [Pi.sub_apply, Int.cast_sub, Pi.zero_apply] at this ⊢
      rw [this, sub_self]
    · rw [add_sub_cancel]
      exact (sum_abs_sub_eq_one_of_adj hadjw).le

/-- **Upper bound on the torus**: a wall-connected set of `M` torus cubes has tree length at most
`M - 1`. A spanning tree is lifted to `ℤ^ι` one step at a time (`exists_lift_adj`), each step
costing at most `1` (`treeLength_insert_le_add_one`). -/
theorem torusTreeLength_add_one_le_card {X : Finset (ι → ZMod N)}
    (hX : ((cubeWallGraph ι (ZMod N)).induce
      (X : Set (ι → ZMod N))).Connected) :
    torusTreeLength N X + 1 ≤ X.card := by
  classical
  obtain ⟨x, hx⟩ := hX.induce_nonempty
  suffices h : ∃ Z : Finset (ι → ℤ), Z.image (fun n i => (n i : ZMod N)) = X ∧
      treeLength (⋃ n ∈ Z, unitCube n) (unitCube '' Z) + 1 ≤ X.card by
    obtain ⟨Z, hZ, h⟩ := h
    calc torusTreeLength N X + 1 ≤ treeLength (⋃ n ∈ Z, unitCube n) (unitCube '' Z) + 1 := by
          gcongr
          exact torusTreeLength_le hZ
      _ ≤ X.card := h
  refine connected_induction (G := cubeWallGraph ι (ZMod N))
    (Λ₀ := {x}) (P := fun Λ => ∃ Z : Finset (ι → ℤ), Z.image (fun n i => (n i : ZMod N)) = Λ ∧
      treeLength (⋃ n ∈ Z, unitCube n) (unitCube '' Z) + 1 ≤ Λ.card) ?_ hX
    (Finset.singleton_subset_iff.2 hx) ?_ ?_
  · rw [connected_induce_iff_forall_exists_walk]
    refine ⟨⟨x, by simp⟩, fun u hu v hv => ?_⟩
    simp only [Finset.coe_singleton, mem_singleton_iff] at hu hv
    subst hu hv
    exact ⟨Walk.nil, by simp⟩
  · refine ⟨{fun i => (ZMod.intCast_surjective (x i)).choose}, ?_, ?_⟩
    · rw [Finset.image_singleton]
      exact congrArg _ (funext fun i => (ZMod.intCast_surjective (x i)).choose_spec)
    · rw [Finset.set_biUnion_singleton, Finset.coe_singleton, image_singleton,
        treeLength_singleton ⟨_, toLp_mem_unitCube _, toLp_mem_unitCube _⟩]
      simp
  · rintro Λ - - - i - hi ⟨Z, hZ, hP⟩
    obtain ⟨hiΛ, j, hj, hij⟩ := (mem_outerBoundary _).1 hi
    obtain ⟨j', hj'Z, hj'⟩ := Finset.mem_image.1 (hZ ▸ hj : j ∈ Z.image _)
    obtain ⟨i', hi', hadj⟩ := exists_lift_adj hij.symm hj'
    refine ⟨insert i' Z, by rw [Finset.image_insert, hZ, hi'], ?_⟩
    rw [Finset.card_insert_of_notMem hiΛ, Nat.cast_add, Nat.cast_one]
    calc _ ≤ treeLength (⋃ n ∈ Z, unitCube n) (unitCube '' Z) + 1 + 1 := by
          gcongr
          exact treeLength_insert_le_add_one hj'Z hadj
      _ ≤ _ := by gcongr

/-- The torus volume bound in real numbers for a wall-connected `X`, whose torus tree length is
finite: `#X ≤ 3ᵈ (d(X) + 1)`. -/
theorem card_le_three_pow_mul_toReal_torusTreeLength_add_one {X : Finset (ι → ZMod N)}
    (hX : ((cubeWallGraph ι (ZMod N)).induce
      (X : Set (ι → ZMod N))).Connected) :
    (X.card : ℝ) ≤ 3 ^ Fintype.card ι * ((torusTreeLength N X).toReal + 1) := by
  have htop : torusTreeLength N X ≠ ⊤ :=
    ne_top_of_le_ne_top (ENNReal.natCast_ne_top X.card)
      (le_self_add.trans (torusTreeLength_add_one_le_card hX))
  have h := ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.pow_ne_top (by norm_num))
    (ENNReal.add_ne_top.2 ⟨htop, ENNReal.one_ne_top⟩))
    (card_le_three_pow_mul_torusTreeLength_add_one (N := N) X)
  simpa [ENNReal.toReal_mul, ENNReal.toReal_add htop ENNReal.one_ne_top] using h

/-! ### Bałaban's domain count and family sum on the torus -/

/-- **Bałaban's domain count on the torus is summable** ([CA] (g1)): for every `N`, the
wall-connected sets `X ∋ x` of cubes of `(ℤ/N)ᵈ`, weighted by `exp (-κ d(X))`, form a summable
family for `κ ≥ κ(d) = 5ᵈ (2 log 2d + 1)`. -/
theorem summable_exp_neg_mul_torusTreeLength {d : ℕ} (hd : 1 ≤ d) (x : Fin d → ZMod N) {κ : ℝ}
    (hκ : 5 ^ d * (2 * Real.log (2 * d) + 1) ≤ κ) :
    Summable fun X : {X : Finset (Fin d → ZMod N) // x ∈ X ∧
        ((cubeWallGraph (Fin d) (ZMod N)).induce
          (X : Set (Fin d → ZMod N))).Connected} =>
      Real.exp (-κ * (torusTreeLength N X.1).toReal) := by
  have hcast : ((2 * d : ℕ) : ℝ) = 2 * d := by norm_cast
  refine SimpleGraph.summable_exp_neg_mul_of_card_le (Δ := 2 * d) (c := 5 ^ d) (by omega)
    (fun v => (degree_addCayley_range_single_le v).trans_eq (by rw [Fintype.card_fin])) x
    (fun X => (torusTreeLength N X).toReal)
    (fun _ _ _ => ENNReal.toReal_nonneg) (fun X _ hX => ?_) (by rwa [hcast])
  refine (card_le_three_pow_mul_toReal_torusTreeLength_add_one hX).trans ?_
  rw [Fintype.card_fin]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) (by norm_num) d)
    (add_nonneg ENNReal.toReal_nonneg zero_le_one)

/-- **Bałaban's domain count on the torus** (CMP 109 (0.26), [CA] (g1) "on every `𝕋_ς`"), with
the constants of `ℤᵈ` and no condition on `N`: for `κ ≥ κ(d) = 5ᵈ (2 log 2d + 1)`,
`∑_{X ∋ x wall-connected} exp (-κ d(X)) ≤ e^{κ(d)} / (4 d² (e - 1))`. -/
theorem tsum_exp_neg_mul_torusTreeLength_le {d : ℕ} (hd : 1 ≤ d) (x : Fin d → ZMod N) {κ : ℝ}
    (hκ : 5 ^ d * (2 * Real.log (2 * d) + 1) ≤ κ) :
    ∑' X : {X : Finset (Fin d → ZMod N) // x ∈ X ∧
        ((cubeWallGraph (Fin d) (ZMod N)).induce
          (X : Set (Fin d → ZMod N))).Connected},
      Real.exp (-κ * (torusTreeLength N X.1).toReal) ≤
      Real.exp (5 ^ d * (2 * Real.log (2 * d) + 1)) / (4 * d ^ 2 * (Real.exp 1 - 1)) := by
  refine SimpleGraph.tsum_exp_neg_mul_le_of_card_le_five_pow hd x
    (fun X => (torusTreeLength N X).toReal)
    (fun _ _ _ => ENNReal.toReal_nonneg) (fun X _ hX => ?_) hκ
  refine (card_le_three_pow_mul_toReal_torusTreeLength_add_one hX).trans ?_
  rw [Fintype.card_fin]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) (by norm_num) d)
    (add_nonneg ENNReal.toReal_nonneg zero_le_one)

/-- **Bałaban's family sum on the torus** (CMP 116 (2.29)), with the constants of
`sum_cover_prod_exp_neg_mul_treeLength_le_one` and no condition on `N`: for a finite family `𝒞` of
wall-connected sets of torus cubes and every `Y₀`, `∑_D ∏_{Y ∈ D} α e^{-κ d(Y)} ≤ 1` over the
subfamilies `D ⊆ 𝒞` with union `Y₀`. -/
theorem sum_cover_prod_exp_neg_mul_torusTreeLength_le_one [Nonempty ι]
    {𝒞 : Finset (Finset (ι → ZMod N))}
    (h𝒞 : ∀ Y ∈ 𝒞, ((cubeWallGraph ι (ZMod N)).induce
      (Y : Set (ι → ZMod N))).Connected) {α κ : ℝ} (hα₀ : 0 ≤ α)
    (hα : α ≤ Real.exp (-3 ^ Fintype.card ι *
      (Real.exp (3 ^ Fintype.card ι * (2 * Real.log (2 * Fintype.card ι) + 1)) /
        (4 * Fintype.card ι ^ 2 * (Real.exp 1 - 1)))))
    (hκ₀ : 2 * (3 ^ Fintype.card ι * (2 * Real.log (2 * Fintype.card ι) + 1)) ≤ κ)
    (hκ : 2 * 3 ^ Fintype.card ι *
      (Real.exp (3 ^ Fintype.card ι * (2 * Real.log (2 * Fintype.card ι) + 1)) /
        (4 * Fintype.card ι ^ 2 * (Real.exp 1 - 1))) ≤ κ)
    (Y₀ : Finset (ι → ZMod N)) :
    ∑ D ∈ 𝒞.powerset with D.biUnion id = Y₀, ∏ Y ∈ D,
      α * Real.exp (-κ * (torusTreeLength N Y).toReal) ≤ 1 := by
  have hcast : ((2 * Fintype.card ι : ℕ) : ℝ) = 2 * Fintype.card ι := by push_cast; ring
  have hsq : ((2 : ℝ) * Fintype.card ι) ^ 2 = 4 * Fintype.card ι ^ 2 := by ring
  refine SimpleGraph.sum_cover_prod_exp_neg_mul_le_one (Δ := 2 * Fintype.card ι)
    (c := 3 ^ Fintype.card ι) (by have := Fintype.card_pos (α := ι); omega)
    (fun v => degree_addCayley_range_single_le v) h𝒞 (fun Y => (torusTreeLength N Y).toReal)
    (fun _ _ => ENNReal.toReal_nonneg)
    (fun Y hY => card_le_three_pow_mul_toReal_torusTreeLength_add_one (h𝒞 Y hY)) hα₀ ?_ ?_ ?_ Y₀
  · rwa [hcast, hsq]
  · rwa [hcast]
  · rwa [hcast, hsq]

/-! ### Composition on the torus -/

/-- **Joining two sets of torus cubes** (CMP 116 (2.27) for two sets). If some `y ∈ A` and
`z ∈ B` are equal or adjacent, then `d(A ∪ B) ≤ d(A) + d(B) + a` for every `a ≥ √(d + 3)`: lifts of
`A` and of `B` are joined after translating the second by a period
(`exists_period_sum_abs_sub_le_one`, `treeLength_image_add`). -/
theorem torusTreeLength_union_le {A B : Finset (ι → ZMod N)} {y z : ι → ZMod N} (hy : y ∈ A)
    (hz : z ∈ B)
    (hyz : y = z ∨ (cubeWallGraph ι (ZMod N)).Adj y z)
    {a : ℝ≥0∞} (ha : ENNReal.ofReal √(Fintype.card ι + 3) ≤ a) :
    torusTreeLength N (A ∪ B) ≤ torusTreeLength N A + torusTreeLength N B + a := by
  classical
  rw [add_right_comm, add_comm]
  refine le_torusTreeLength_add fun ZB hZB => ?_
  rw [add_comm, add_assoc]
  refine le_torusTreeLength_add fun ZA hZA => ?_
  obtain ⟨y', hy'A, hy'⟩ := Finset.mem_image.1 (hZA ▸ hy : y ∈ ZA.image _)
  obtain ⟨z', hz'B, hz'⟩ := Finset.mem_image.1 (hZB ▸ hz : z ∈ ZB.image _)
  obtain ⟨t, ht, hsum⟩ := exists_period_sum_abs_sub_le_one hyz hy' hz'
  set ZB' := ZB.image (· + t)
  have hproj : (ZA ∪ ZB').image (fun n i => (n i : ZMod N)) = A ∪ B := by
    rw [Finset.image_union, image_image_add_of_intCast_eq_zero ZB ht, hZA, hZB]
  have hjoin := treeLength_union_le (S₁ := ⋃ n ∈ ZA, unitCube n) (S₂ := ⋃ n ∈ ZB', unitCube n)
    (𝒬₁ := unitCube '' ZA) (𝒬₂ := unitCube '' ZB') (a := a)
    (mem_image_of_mem _ (Finset.mem_coe.2 hy'A))
    (mem_image_of_mem _ (Finset.mem_coe.2 (Finset.mem_image_of_mem (· + t) hz'B)))
    fun p hp q hq => by
      obtain ⟨h₁, h₂⟩ := segment_subset_unitCube_union_and_edist_le hsum hp hq
      exact ⟨h₁.trans (union_subset_union (Finset.subset_set_biUnion_of_mem hy'A)
        (Finset.subset_set_biUnion_of_mem (Finset.mem_image_of_mem (· + t) hz'B))), h₂.trans ha⟩
  calc torusTreeLength N (A ∪ B)
      ≤ treeLength (⋃ n ∈ ZA ∪ ZB', unitCube n) (unitCube '' ↑(ZA ∪ ZB')) :=
        torusTreeLength_le hproj
    _ ≤ treeLength (⋃ n ∈ ZA, unitCube n) (unitCube '' ZA) +
          treeLength (⋃ n ∈ ZB', unitCube n) (unitCube '' ZB') + a := by
        rw [Finset.set_biUnion_union, Finset.coe_union, image_union]
        exact hjoin
    _ = _ := by
        rw [treeLength_image_add]
        ring

/-- **Composition of linear sizes on the torus** (CMP 116 (2.27)), for every `N`. Let `Y ∈ D` be
nonempty sets of torus cubes whose union is wall-connected. Then
`d(⋃ D) + a ≤ ∑_{Y ∈ D} (d(Y) + a)` for every `a ≥ √(d + 3)`: the overlap graph of `D` is
connected (`connected_induce_overlap`), and the sets are joined one at a time along it
(`torusTreeLength_union_le`). -/
theorem torusTreeLength_biUnion_add_le {D : Finset (Finset (ι → ZMod N))}
    (hD₀ : ∀ Y ∈ D, Y.Nonempty)
    (hD : ((cubeWallGraph ι (ZMod N)).induce
      (D.biUnion id : Set (ι → ZMod N))).Connected) {a : ℝ≥0∞}
    (ha : ENNReal.ofReal √(Fintype.card ι + 3) ≤ a) :
    torusTreeLength N (D.biUnion id) + a ≤ ∑ Y ∈ D, (torusTreeLength N Y + a) := by
  classical
  set G := cubeWallGraph ι (ZMod N)
  have e : ((D.biUnion id : Finset (ι → ZMod N)) : Set (ι → ZMod N)) =
      ⋃ Y ∈ D, (Y : Set (ι → ZMod N)) := by
    ext
    simp
  rw [e] at hD
  have hD' := connected_induce_overlap hD₀ hD
  set H := fromRel fun Y Z : Finset (ι → ZMod N) => ∃ y ∈ Y, ∃ z ∈ Z, y = z ∨ G.Adj y z
  suffices key : ∀ s : Finset (Finset (ι → ZMod N)), (H.induce (s : Set _)).Connected →
      torusTreeLength N (s.biUnion id) + a ≤ ∑ Y ∈ s, (torusTreeLength N Y + a) from key D hD'
  intro s hs
  induction s using Finset.strongInduction with
  | H s ih =>
  obtain ⟨⟨Y₀, hY₀⟩⟩ := hs.nonempty
  rcases le_or_gt s.card 1 with hs₁ | hs₁
  · obtain rfl : s = {Y₀} := Finset.eq_singleton_iff_unique_mem.2
      ⟨hY₀, fun Z hZ => Finset.card_le_one.1 hs₁ Z hZ Y₀ hY₀⟩
    simp
  obtain ⟨k, hk, j, hj, hjk, hconn⟩ := hs.exists_adj_connected_induce_erase hs₁
  have ih' := ih (s.erase k) (Finset.erase_ssubset hk) hconn
  obtain ⟨y, hy, z, hz, hyz⟩ : ∃ y ∈ (s.erase k).biUnion id, ∃ z ∈ k, y = z ∨ G.Adj y z := by
    obtain ⟨-, ⟨y, hy, z, hz, hyz⟩ | ⟨z, hz, y, hy, hzy⟩⟩ := (fromRel_adj _ _ _).1 hjk
    · exact ⟨y, Finset.mem_biUnion.2 ⟨j, hj, hy⟩, z, hz, hyz⟩
    · refine ⟨y, Finset.mem_biUnion.2 ⟨j, hj, hy⟩, z, hz, ?_⟩
      rcases hzy with rfl | h
      · exact Or.inl rfl
      · exact Or.inr h.symm
  have hsk : s.biUnion id = (s.erase k).biUnion id ∪ k := by
    conv_lhs => rw [← Finset.insert_erase hk, Finset.biUnion_insert]
    exact Finset.union_comm _ _
  rw [hsk, ← Finset.sum_erase_add _ _ hk]
  calc torusTreeLength N ((s.erase k).biUnion id ∪ k) + a
      ≤ torusTreeLength N ((s.erase k).biUnion id) + torusTreeLength N k + a + a := by
        gcongr
        exact torusTreeLength_union_le hy hz hyz ha
    _ = (torusTreeLength N ((s.erase k).biUnion id) + a) + (torusTreeLength N k + a) := by ring
    _ ≤ _ := by gcongr

end EuclideanSpace
