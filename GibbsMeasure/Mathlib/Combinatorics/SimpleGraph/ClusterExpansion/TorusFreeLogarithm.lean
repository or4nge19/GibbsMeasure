/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Combinatorics.SimpleGraph.ClusterExpansion.TorusLogarithm
public import GibbsMeasure.Mathlib.Analysis.InnerProductSpace.TreeLength.FreeNet

/-!
# The logarithm of a factorizing integral on the torus, with the free-net size

The linear size of a set `X` of cubes of the torus `(ℤ/n)³` is here the free-net length
`d(X) = (torusFreeTreeLength n X).toReal`: the least length of a connected network of `ℝ³`,
anywhere, meeting every cube of a lift of `X`. The hypotheses of
`SimpleGraph.map_exp_sum_eq_exp_sum_localClusterSum_of_degree_le_six` on this size are theorems.

* `EuclideanSpace.torusFreeTreeLength_union_le`, `EuclideanSpace.torusFreeTreeLength_biUnion_add_le`
  give the union estimate with junction cost `a ≥ √(d + 3)` (CMP 116 (2.27)). The proof is the
  lift-and-join argument for networks inside the cubes, with the joining segment anywhere and the
  translation invariance `EuclideanSpace.treeLength_univ_image_add` (`TreeLength/FreeNet.lean`).
* `EuclideanSpace.card_le_three_pow_mul_toReal_torusFreeTreeLength_add_one` gives the volume bound
  `#X ≤ 27 (d(X) + 1)` for wall-connected `X`. On those `X` the size is finite
  (`EuclideanSpace.torusFreeTreeLength_ne_top`).
* `EuclideanSpace.sum_exp_neg_mul_toReal_torusFreeTreeLength_le` gives the count
  `∑_{X ∋ x} e^{-κ₀ d(X)} ≤ e^{27 (2 log 6 + 1)} / (36 (e - 1))`.

`SimpleGraph.map_exp_sum_eq_exp_sum_localClusterSum_torusFree` is the logarithm at the polymer
constants `c_X = 54`, `κ₀ = 54 log 72`, `K₀ = e^{κ₀} / 36`. It gives:
* the identity `ℐ (exp ∑_t V t) = exp ∑_X 𝐄(X)`;
* the absolute convergence of each series `𝐄(X)`;
* the bound `‖𝐄(X)‖ ≤ 14 c_X² K₀² e^{3κ} H e^{-(κ - 5κ₀ - 4) d(X)}` on every wall-connected `X`;
* the tail bound: the terms of order `> N` sum to at most `2^{-N}` times that bound.

`SimpleGraph.norm_map_mayerActivity_le_and_summable_localClusterTermAbs_torusFree` gives, at the
same constants, the majorant `ε e^{-(κ - 3κ₀ - 3) d(Y)}` of the integrated Mayer activities for
every family of local terms obeying the bound, and the summability of its absolute local series:
both depend only on the constants, as needed for holomorphy in a parameter of the local terms.
The count and the union estimate for the local terms are
`SimpleGraph.sum_exp_neg_mul_toReal_torusFreeTreeLength_sup_le` and
`SimpleGraph.toReal_torusFreeTreeLength_biUnion_sup_le`.

`SimpleGraph.exists_pos_smallness` provides an `H > 0` satisfying the smallness conditions, and
`κ ≥ 7κ₀ + 7` gives `κ - 5κ₀ - 4 ≥ 0`.

## References

* NLM1, Proposition 6.1 `prop:rgnl-cluster-logarithm` (eq:rgnl-log-identity, eq:rgnl-log-bound and
  the tail of its last assertion), with the net length `d_M` and the polymer constants of RNM1
  Appendix B (`c_X = 54`, `κ₀ = 54 log 72`, `K₀ = e^{κ₀}/36`). The torus has `n = ℓ / M` cubes per
  side; the cubes are the `M`-cubes of the paper in units of `M`.
-/

@[expose] public section

noncomputable section

open Finset SimpleGraph
open scoped ENNReal

namespace EuclideanSpace

variable {ι : Type*} [Fintype ι] {N : ℕ}

/-- A lower bound `b ≤ d(Z) + c`, valid for every set `Z` of cubes of `ℤ^ι` projecting onto `X`,
holds for the free-net size of `X`. -/
theorem le_torusFreeTreeLength_add {X : Finset (ι → ZMod N)} {b c : ℝ≥0∞}
    (h : ∀ Z : Finset (ι → ℤ), Z.image (fun n i => (n i : ZMod N)) = X →
      b ≤ treeLength (Set.univ : Set (EuclideanSpace ℝ ι)) (unitCube '' (Z : Set (ι → ℤ))) + c) :
    b ≤ torusFreeTreeLength N X + c := by
  simp only [torusFreeTreeLength, ENNReal.iInf_add]
  exact le_iInf₂ h

/-- The free-net size of a wall-connected set of torus cubes is finite. -/
theorem torusFreeTreeLength_ne_top [DecidableEq ι] {X : Finset (ι → ZMod N)}
    (hX : ((cubeWallGraph ι (ZMod N)).induce (X : Set (ι → ZMod N))).Connected) :
    torusFreeTreeLength N X ≠ ⊤ :=
  ne_top_of_le_ne_top (torusTreeLength_ne_top hX) (torusFreeTreeLength_le_torusTreeLength X)

/-- **The volume bound for free nets in real numbers**: `#X ≤ 3ᵈ (d(X) + 1)` for a wall-connected
set `X` of torus cubes. -/
theorem card_le_three_pow_mul_toReal_torusFreeTreeLength_add_one [DecidableEq ι]
    {X : Finset (ι → ZMod N)}
    (hX : ((cubeWallGraph ι (ZMod N)).induce (X : Set (ι → ZMod N))).Connected) :
    (X.card : ℝ) ≤ 3 ^ Fintype.card ι * ((torusFreeTreeLength N X).toReal + 1) := by
  have h := card_le_three_pow_mul_torusFreeTreeLength_add_one (N := N) X
  have hfin : (3 : ℝ≥0∞) ^ Fintype.card ι * (torusFreeTreeLength N X + 1) ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.pow_ne_top (by norm_num))
      (ENNReal.add_ne_top.2 ⟨torusFreeTreeLength_ne_top hX, ENNReal.one_ne_top⟩)
  have h' := (ENNReal.toReal_le_toReal (ENNReal.natCast_ne_top _) hfin).2 h
  rwa [ENNReal.toReal_natCast, ENNReal.toReal_mul, ENNReal.toReal_pow,
    ENNReal.toReal_add (torusFreeTreeLength_ne_top hX) ENNReal.one_ne_top, ENNReal.toReal_one,
    ENNReal.toReal_ofNat] at h'

variable [DecidableEq ι]

/-- **Joining two sets of torus cubes by free nets** (CMP 116 (2.27) for two sets): if some
`y ∈ A` and `z ∈ B` are equal or adjacent, `d(A ∪ B) ≤ d(A) + d(B) + a` for every `a ≥ √(d + 3)`. -/
theorem torusFreeTreeLength_union_le {A B : Finset (ι → ZMod N)} {y z : ι → ZMod N} (hy : y ∈ A)
    (hz : z ∈ B) (hyz : y = z ∨ (cubeWallGraph ι (ZMod N)).Adj y z)
    {a : ℝ≥0∞} (ha : ENNReal.ofReal √(Fintype.card ι + 3) ≤ a) :
    torusFreeTreeLength N (A ∪ B) ≤ torusFreeTreeLength N A + torusFreeTreeLength N B + a := by
  classical
  rw [add_right_comm, add_comm]
  refine le_torusFreeTreeLength_add fun ZB hZB => ?_
  rw [add_comm, add_assoc]
  refine le_torusFreeTreeLength_add fun ZA hZA => ?_
  obtain ⟨y', hy'A, hy'⟩ := Finset.mem_image.1 (hZA ▸ hy : y ∈ ZA.image _)
  obtain ⟨z', hz'B, hz'⟩ := Finset.mem_image.1 (hZB ▸ hz : z ∈ ZB.image _)
  obtain ⟨t, ht, hsum⟩ := exists_period_sum_abs_sub_le_one hyz hy' hz'
  set ZB' := ZB.image (· + t)
  have hproj : (ZA ∪ ZB').image (fun n i => (n i : ZMod N)) = A ∪ B := by
    rw [Finset.image_union, image_image_add_of_intCast_eq_zero ZB ht, hZA, hZB]
  have hjoin := treeLength_union_le (S₁ := (Set.univ : Set (EuclideanSpace ℝ ι)))
    (S₂ := Set.univ) (𝒬₁ := unitCube '' (ZA : Set (ι → ℤ)))
    (𝒬₂ := unitCube '' (ZB' : Set (ι → ℤ))) (a := a)
    (Set.mem_image_of_mem _ (Finset.mem_coe.2 hy'A))
    (Set.mem_image_of_mem _ (Finset.mem_coe.2 (Finset.mem_image_of_mem (· + t) hz'B)))
    fun p hp q hq => ⟨fun _ _ => Or.inl (Set.mem_univ _),
      (segment_subset_unitCube_union_and_edist_le hsum hp hq).2.trans ha⟩
  rw [Set.union_self] at hjoin
  calc torusFreeTreeLength N (A ∪ B)
      ≤ treeLength Set.univ (unitCube '' ((ZA ∪ ZB' : Finset (ι → ℤ)) : Set (ι → ℤ))) :=
        torusFreeTreeLength_le_treeLength hproj
    _ ≤ treeLength Set.univ (unitCube '' (ZA : Set (ι → ℤ))) +
          treeLength Set.univ (unitCube '' (ZB' : Set (ι → ℤ))) + a := by
        rw [Finset.coe_union, Set.image_union]
        exact hjoin
    _ = _ := by
        rw [treeLength_univ_image_add]
        ring

/-- **Composition of free-net sizes on the torus** (CMP 116 (2.27)): for nonempty sets `Y ∈ D` of
torus cubes with wall-connected union, `d(⋃ D) + a ≤ ∑_{Y ∈ D} (d(Y) + a)` for `a ≥ √(d + 3)`. -/
theorem torusFreeTreeLength_biUnion_add_le {D : Finset (Finset (ι → ZMod N))}
    (hD₀ : ∀ Y ∈ D, Y.Nonempty)
    (hD : ((cubeWallGraph ι (ZMod N)).induce
      (D.biUnion id : Set (ι → ZMod N))).Connected) {a : ℝ≥0∞}
    (ha : ENNReal.ofReal √(Fintype.card ι + 3) ≤ a) :
    torusFreeTreeLength N (D.biUnion id) + a ≤ ∑ Y ∈ D, (torusFreeTreeLength N Y + a) := by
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
      torusFreeTreeLength N (s.biUnion id) + a ≤ ∑ Y ∈ s, (torusFreeTreeLength N Y + a) from
    key D hD'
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
  calc torusFreeTreeLength N ((s.erase k).biUnion id ∪ k) + a
      ≤ torusFreeTreeLength N ((s.erase k).biUnion id) + torusFreeTreeLength N k + a + a := by
        gcongr
        exact torusFreeTreeLength_union_le hy hz hyz ha
    _ = (torusFreeTreeLength N ((s.erase k).biUnion id) + a) + (torusFreeTreeLength N k + a) := by
        ring
    _ ≤ _ := by gcongr

/-- **Composition of free-net sizes in real numbers**: for wall-connected sets `Y ∈ D` with
wall-connected union and `a ≥ √(d + 3)`, `d(⋃ D) + a ≤ ∑_{Y ∈ D} (d(Y) + a)`. -/
theorem toReal_torusFreeTreeLength_biUnion_add_le_of_sqrt_le
    {D : Finset (Finset (ι → ZMod N))}
    (hD₀ : ∀ Y ∈ D, ((cubeWallGraph ι (ZMod N)).induce (Y : Set (ι → ZMod N))).Connected)
    (hD : ((cubeWallGraph ι (ZMod N)).induce
      (D.biUnion id : Set (ι → ZMod N))).Connected) {a : ℝ} (ha : √(Fintype.card ι + 3) ≤ a) :
    (torusFreeTreeLength N (D.biUnion id)).toReal + a ≤
      ∑ Y ∈ D, ((torusFreeTreeLength N Y).toReal + a) := by
  have ha0 : 0 ≤ a := (Real.sqrt_nonneg _).trans ha
  have h := torusFreeTreeLength_biUnion_add_le (N := N) (fun Y hY => (hD₀ Y hY).nonempty.elim
    fun y => ⟨y, y.2⟩) hD (ENNReal.ofReal_le_ofReal ha)
  have hfin : ∀ Y ∈ D, torusFreeTreeLength N Y + ENNReal.ofReal a ≠ ⊤ := fun Y hY =>
    ENNReal.add_ne_top.2 ⟨torusFreeTreeLength_ne_top (hD₀ Y hY), ENNReal.ofReal_ne_top⟩
  have h' := ENNReal.toReal_mono (ENNReal.sum_ne_top.2 hfin) h
  rw [ENNReal.toReal_add (torusFreeTreeLength_ne_top hD) ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal ha0, ENNReal.toReal_sum hfin] at h'
  refine h'.trans (le_of_eq (sum_congr rfl fun Y hY => ?_))
  rw [ENNReal.toReal_add (torusFreeTreeLength_ne_top (hD₀ Y hY)) ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal ha0]

/-- **The domain count for free nets on the three-dimensional torus**: a finite family of
wall-connected sets of cubes of `(ℤ/N)³` containing `x` has
`∑ e^{-κ₀ d(X)} ≤ e^{27 (2 log 6 + 1)} / (36 (e - 1))` for `κ₀ ≥ 27 (2 log 6 + 1)`. -/
theorem sum_exp_neg_mul_toReal_torusFreeTreeLength_le [NeZero N] (x : Fin 3 → ZMod N)
    (𝒮 : Finset (Finset (Fin 3 → ZMod N)))
    (h𝒮 : ∀ S ∈ 𝒮, x ∈ S ∧ ((cubeWallGraph (Fin 3) (ZMod N)).induce
      (S : Set (Fin 3 → ZMod N))).Connected) {κ₀ : ℝ}
    (hκ₀ : 27 * (2 * Real.log 6 + 1) ≤ κ₀) :
    ∑ S ∈ 𝒮, Real.exp (-κ₀ * (torusFreeTreeLength N S).toReal) ≤
      Real.exp (27 * (2 * Real.log 6 + 1)) / (36 * (Real.exp 1 - 1)) := by
  classical
  have h := sum_exp_neg_mul_le_of_card_le (G := cubeWallGraph (Fin 3) (ZMod N)) (Δ := 6)
    (by norm_num)
    (fun v => (degree_addCayley_range_single_le v).trans_eq (by rw [Fintype.card_fin])) x 𝒮 h𝒮
    (fun S => (torusFreeTreeLength N S).toReal) (c := 27) (fun _ _ => ENNReal.toReal_nonneg)
    (fun S hS => (card_le_three_pow_mul_toReal_torusFreeTreeLength_add_one (h𝒮 S hS).2).trans_eq
      (by rw [Fintype.card_fin]; norm_num))
    (by simpa using hκ₀)
  refine h.trans (le_of_eq ?_)
  norm_num

end EuclideanSpace

namespace SimpleGraph

open EuclideanSpace

variable {T : Type*} {N : ℕ}

/-- **The smallness conditions have a witness**: `κ ≥ 7κ₀ + 7` gives `κ - 5κ₀ - 4 ≥ 0`, and some
`H > 0` satisfies `H ≤ 1`, `4 H K₀ c_X e^{3(κ - 3κ₀ - 2)} ≤ 1` and
`28 (7 c_X K₀ e^{3(κ - 3κ₀ - 2)} H) e^{κ₀} K₀ e^{3(κ - 5κ₀ - 3)} ≤ 1/2`. -/
theorem exists_pos_smallness {κ κ₀ K₀ c_X : ℝ} (hκ₀ : 0 ≤ κ₀) (hK₀ : 0 ≤ K₀) (hcX : 0 ≤ c_X)
    (hκ : 7 * κ₀ + 7 ≤ κ) :
    0 ≤ κ - 5 * κ₀ - 4 ∧ ∃ H_cl : ℝ, 0 < H_cl ∧ H_cl ≤ 1 ∧
      4 * H_cl * K₀ * c_X * Real.exp (3 * (κ - 3 * κ₀ - 2)) ≤ 1 ∧
      28 * (7 * c_X * K₀ * Real.exp (3 * (κ - 3 * κ₀ - 2)) * H_cl) * Real.exp κ₀ * K₀ *
        Real.exp (3 * (κ - 5 * κ₀ - 3)) ≤ 1 / 2 := by
  refine ⟨by linarith, ?_⟩
  have he : ∀ x, 0 ≤ Real.exp x := fun x => (Real.exp_pos x).le
  obtain ⟨A, hA0, hAeq⟩ : ∃ A : ℝ, 0 ≤ A ∧ A = 4 * K₀ * c_X * Real.exp (3 * (κ - 3 * κ₀ - 2)) :=
    ⟨_, mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hK₀) hcX) (he _), rfl⟩
  obtain ⟨B, hB0, hBeq⟩ : ∃ B : ℝ, 0 ≤ B ∧ B = 196 * c_X * K₀ * Real.exp (3 * (κ - 3 * κ₀ - 2)) *
      Real.exp κ₀ * K₀ * Real.exp (3 * (κ - 5 * κ₀ - 3)) :=
    ⟨_, mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num)
      hcX) hK₀) (he _)) (he _)) hK₀) (he _), rfl⟩
  have hD : 0 < 2 * (1 + A + B) := by linarith
  refine ⟨1 / (2 * (1 + A + B)), by positivity, ?_, ?_, ?_⟩
  · rw [div_le_one hD]
    linarith
  · calc 4 * (1 / (2 * (1 + A + B))) * K₀ * c_X * Real.exp (3 * (κ - 3 * κ₀ - 2))
        = A / (2 * (1 + A + B)) := by rw [hAeq]; ring
      _ ≤ 1 := by rw [div_le_one hD]; linarith
  · calc 28 * (7 * c_X * K₀ * Real.exp (3 * (κ - 3 * κ₀ - 2)) * (1 / (2 * (1 + A + B)))) *
          Real.exp κ₀ * K₀ * Real.exp (3 * (κ - 5 * κ₀ - 3))
        = B / (2 * (1 + A + B)) := by rw [hBeq]; ring
      _ ≤ 1 / 2 := by rw [div_le_iff₀ hD]; linarith

/-- **The count of the local terms through a cube** at `κ₀ = 54 log 72`: local terms with
distinct wall-connected supports satisfy `∑_{t, b ∈ sup t} e^{-κ₀ d(sup t)} ≤ e^{κ₀}/36`,
`d = toReal ∘ torusFreeTreeLength N`. -/
theorem sum_exp_neg_mul_toReal_torusFreeTreeLength_sup_le [NeZero N] [Fintype T]
    {sup : T → Finset (Fin 3 → ZMod N)}
    (hsupc : ∀ t, ((cubeWallGraph (Fin 3) (ZMod N)).induce
      (sup t : Set (Fin 3 → ZMod N))).Connected) (hsupi : Function.Injective sup)
    (b : Fin 3 → ZMod N) :
    ∑ t with b ∈ sup t,
        Real.exp (-(54 * Real.log 72) * (torusFreeTreeLength N (sup t)).toReal) ≤
      Real.exp (54 * Real.log 72) / 36 := by
  classical
  obtain ⟨-, -, h3, h4⟩ := polymerConstants_le
  have himg : ∑ t with b ∈ sup t,
      Real.exp (-(54 * Real.log 72) * (torusFreeTreeLength N (sup t)).toReal) =
      ∑ S ∈ ((univ : Finset T).filter fun t => b ∈ sup t).image sup,
        Real.exp (-(54 * Real.log 72) * (torusFreeTreeLength N S).toReal) :=
    (sum_image (f := fun S => Real.exp (-(54 * Real.log 72) *
      (torusFreeTreeLength N S).toReal)) fun t _ s _ h => hsupi h).symm
  rw [himg]
  refine (sum_exp_neg_mul_toReal_torusFreeTreeLength_le b _ (fun S hS => ?_) h3).trans h4
  obtain ⟨t, ht, rfl⟩ := mem_image.1 hS
  exact ⟨(mem_filter.1 ht).2, hsupc t⟩

/-- **The union estimate along connected families of local terms**, with union constant `3`:
local terms with distinct wall-connected supports have
`d(⋃_{t ∈ C} sup t) ≤ ∑_{t ∈ C} d(sup t) + 3 (#C - 1)` for every family `C` connected in the
cluster graph of the supports. -/
theorem toReal_torusFreeTreeLength_biUnion_sup_le {sup : T → Finset (Fin 3 → ZMod N)}
    (hsupc : ∀ t, ((cubeWallGraph (Fin 3) (ZMod N)).induce
      (sup t : Set (Fin 3 → ZMod N))).Connected) (hsupi : Function.Injective sup)
    (C : Finset T) (hC : (((cubeWallGraph (Fin 3) (ZMod N)).overlapGraph.clusterGraph sup).induce
      (C : Set T)).Connected) :
    (torusFreeTreeLength N (C.biUnion sup)).toReal ≤
      ∑ t ∈ C, (torusFreeTreeLength N (sup t)).toReal + 3 * (#C - 1) := by
  classical
  have h3' : √((Fintype.card (Fin 3) : ℝ) + 3) ≤ 3 := by
    rw [Fintype.card_fin, Real.sqrt_le_left (by norm_num)]; norm_num
  have hu := connected_induce_biUnion_of_connected_induce hsupc hC
  have hD : C.biUnion sup = (C.image sup).biUnion id := by
    ext b; simp
  have h := toReal_torusFreeTreeLength_biUnion_add_le_of_sqrt_le (N := N) (D := C.image sup)
    (fun Y hY => by obtain ⟨t, -, rfl⟩ := mem_image.1 hY; exact hsupc t) (hD ▸ hu) h3'
  rw [← hD, sum_image fun t _ s _ h => hsupi h, sum_add_distrib, sum_const, nsmul_eq_mul] at h
  have hC0 : (1 : ℝ) ≤ #C := by
    obtain ⟨⟨t, ht⟩⟩ := hC.nonempty
    exact_mod_cast card_pos.2 ⟨t, ht⟩
  linarith

/-- **Summability of the absolute local terms of a gas of connected sets, from the entropy
estimate of the stars**: under the hypotheses of
`sum_tsum_localClusterTermAbs_overlapGraph_mul_exp_le_of_entropy`, the absolute local series of
the majorant `ε e^{-κ size X}` converge for every vertex set `X`. -/
theorem summable_localClusterTermAbs_overlapGraph_of_entropy {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} [G.LocallyFinite] {size : Finset V → ℝ} {Λ : Finset (Finset V)}
    (hsize₀ : ∀ S, 0 ≤ size S) (hΛ : ∀ X ∈ Λ, (G.induce (X : Set V)).Connected)
    {ε κ κ' c₃ A : ℝ} (hε : 0 ≤ ε) (hκ' : 0 ≤ κ') (hc₃ : 0 ≤ c₃)
    (hent : ∀ b : V ⊕ Sym2 V, ∑ X ∈ Λ with b ∈ G.starFinset X,
      sizeMajorant id size ε κ κ' c₃ X * Real.exp (A * #(G.starFinset X)) ≤ A) (X : Finset V) :
    Summable (G.overlapGraph.localClusterTermAbs id (fun Y => ε * Real.exp (-κ * size Y)) Λ X) := by
  have h := summable_localClusterTermAbs_of_entropy (G := G.overlapGraph) (supp := G.starFinset)
    (d := fun S => size S.toLeft) (fun X hX => starFinset_nonempty (hΛ X hX))
    (fun X _ Y _ h => (overlapGraph_adj_iff_not_disjoint_starFinset.1 h).2) hε hκ' hc₃
    (fun _ => hsize₀ _) (fun b => by simpa only [sizeMajorant_starFinset] using hent b) id X
  simpa only [toLeft_starFinset] using h

/-- **The majorant of the integrated Mayer activities, uniform in the local terms** (the bound
behind `map_exp_sum_eq_exp_sum_localClusterSum_torusFree`, NLM1 eq:rgnl-Mayer-bound): at the
polymer constants `c_X = 54`, `κ₀ = 54 log 72`, `K₀ = e^{κ₀}/36` and under the conditions on `κ`
and `H_cl` of that theorem, every family of local terms `V` with
`‖V t‖ ≤ H_cl e^{-(κ - 2κ₀ - 2) d(sup t)}` has `‖ℐ (mayerActivity Y)‖ ≤ ε e^{-(κ - 3κ₀ - 3) d(Y)}`
on every wall-connected `Y`, `ε = 2 e^{1/2} (2 H_cl K₀ e^{3(κ - 3κ₀ - 2)}) c_X`; and the absolute
local series of this majorant, which does not depend on `V`, converge for every `X`. -/
theorem norm_map_mayerActivity_le_and_summable_localClusterTermAbs_torusFree [NeZero N]
    [Fintype T] {sup : T → Finset (Fin 3 → ZMod N)} {𝔹 𝔸 : Type*} [NormedCommRing 𝔹]
    [NormedAlgebra ℂ 𝔹] [NormOneClass 𝔹] [CompleteSpace 𝔹] [SeminormedAddCommGroup 𝔸]
    (ℐ : 𝔹 →+ 𝔸) (hℐ₁ : ∀ x, ‖ℐ x‖ ≤ ‖x‖)
    (hsupc : ∀ t, ((cubeWallGraph (Fin 3) (ZMod N)).induce
      (sup t : Set (Fin 3 → ZMod N))).Connected) (hsupi : Function.Injective sup)
    {κ κ₀ K₀ c_X H_cl : ℝ} (hcX : c_X = 54) (hκ₀ : κ₀ = 54 * Real.log 72)
    (hK₀ : K₀ = Real.exp κ₀ / 36) (hH : 0 ≤ H_cl) (ha₃ : 0 ≤ κ - 5 * κ₀ - 4)
    (hsmall₁ : H_cl ≤ 1) (hsmall₂ : 4 * H_cl * K₀ * c_X * Real.exp (3 * (κ - 3 * κ₀ - 2)) ≤ 1)
    (hsmall₃ : 28 * (7 * c_X * K₀ * Real.exp (3 * (κ - 3 * κ₀ - 2)) * H_cl) * Real.exp κ₀ * K₀ *
      Real.exp (3 * (κ - 5 * κ₀ - 3)) ≤ 1 / 2) {Λ : Finset (Finset (Fin 3 → ZMod N))}
    (hΛ : ∀ Y, Y ∈ Λ ↔ ((cubeWallGraph (Fin 3) (ZMod N)).induce
      (Y : Set (Fin 3 → ZMod N))).Connected) :
    (∀ V : T → 𝔹, (∀ t, ‖V t‖ ≤
        H_cl * Real.exp (-(κ - 2 * κ₀ - 2) * (torusFreeTreeLength N (sup t)).toReal)) →
      ∀ Y ∈ Λ, ‖ℐ (mayerActivity (cubeWallGraph (Fin 3) (ZMod N)) sup
          (fun t => NormedSpace.exp (V t) - 1) Y)‖ ≤
        2 * Real.exp (1 / 2) * (2 * H_cl * K₀ * Real.exp ((κ - 3 * κ₀ - 2) * 3)) * c_X *
          Real.exp (-(κ - 3 * κ₀ - 3) * (torusFreeTreeLength N Y).toReal)) ∧
    ∀ X, Summable ((cubeWallGraph (Fin 3) (ZMod N)).overlapGraph.localClusterTermAbs id
      (fun Y => 2 * Real.exp (1 / 2) * (2 * H_cl * K₀ * Real.exp ((κ - 3 * κ₀ - 2) * 3)) * c_X *
        Real.exp (-(κ - 3 * κ₀ - 3) * (torusFreeTreeLength N Y).toReal)) Λ X) := by
  classical
  obtain ⟨-, h2, h3, h4⟩ := polymerConstants_le
  have hcount := sum_exp_neg_mul_toReal_torusFreeTreeLength_sup_le hsupc hsupi
  have hG3 := toReal_torusFreeTreeLength_biUnion_sup_le (N := N) hsupc hsupi
  subst hcX hκ₀ hK₀
  have hΔ : ∀ v, (cubeWallGraph (Fin 3) (ZMod N)).degree v ≤ 6 := fun v =>
    (degree_addCayley_range_single_le v).trans_eq (by rw [Fintype.card_fin])
  have hne : ∀ t, (sup t).Nonempty := fun t => (hsupc t).nonempty.elim fun y => ⟨y, y.2⟩
  have hd : ∀ Y : Finset (Fin 3 → ZMod N), 0 ≤ (torusFreeTreeLength N Y).toReal :=
    fun _ => ENNReal.toReal_nonneg
  have hK₀0 : 0 ≤ Real.exp (54 * Real.log 72) / 36 := by positivity
  have hκ₀0 : (0 : ℝ) ≤ 54 * Real.log 72 := by linarith
  have hvol : ∀ Y ∈ Λ, (#Y : ℝ) ≤ 54 * ((torusFreeTreeLength N Y).toReal + 1) := by
    intro Y hY
    refine (card_le_three_pow_mul_toReal_torusFreeTreeLength_add_one ((hΛ Y).1 hY)).trans ?_
    rw [Fintype.card_fin]
    exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
  have hcountΛ : ∀ v, ∑ Y ∈ Λ with v ∈ Y,
      Real.exp (-(54 * Real.log 72) * (torusFreeTreeLength N Y).toReal) ≤
        Real.exp (54 * Real.log 72) / 36 := fun v =>
    (sum_exp_neg_mul_toReal_torusFreeTreeLength_le v _ (fun S hS =>
      ⟨(mem_filter.1 hS).2, (hΛ S).1 (mem_filter.1 hS).1⟩) h3).trans h4
  have hq : 2 * H_cl * (Real.exp (54 * Real.log 72) / 36) *
      Real.exp ((κ - 3 * (54 * Real.log 72) - 2) * 3) * 54 ≤ 1 / 2 := by
    rw [mul_comm (κ - 3 * (54 * Real.log 72) - 2) 3]; linarith
  have he : -((κ - 3 * (54 * Real.log 72) - 2) - 1) = -(κ - 3 * (54 * Real.log 72) - 3) := by
    ring
  refine ⟨fun V hVb Y hY => ?_, fun X => ?_⟩
  · have h := norm_map_mayerActivity_exp_sub_one_le (H := cubeWallGraph (Fin 3) (ZMod N))
      (sup := sup) ℐ hℐ₁ hne (fun Y => (torusFreeTreeLength N Y).toReal) hd hcount hG3 hH hsmall₁
      (fun t => by
        have h := hVb t
        rwa [show -(κ - 2 * (54 * Real.log 72) - 2) =
          -((κ - 3 * (54 * Real.log 72) - 2) + 54 * Real.log 72) by ring] at h)
      hκ₀0 hK₀0 (by linarith) (by norm_num) (by norm_num) hq (hvol Y hY)
    rwa [he] at h
  · have hθ := Logarithm.budget_le hH (by norm_num) h2 hsmall₃
    have hent := sum_sizeMajorant_starFinset_mul_exp_le_of_count
      (G := cubeWallGraph (Fin 3) (ZMod N)) (fun Y => (torusFreeTreeLength N Y).toReal) hΔ hd
      hvol hcountΛ (by positivity) hK₀0 (κ := κ - 3 * (54 * Real.log 72) - 3)
      (κ' := κ - 5 * (54 * Real.log 72) - 4) (θ := 1) (c₃ := 3) (by linarith)
      (hθ.trans (by norm_num))
    exact summable_localClusterTermAbs_overlapGraph_of_entropy hd (fun Y hY => (hΛ Y).1 hY)
      (by positivity) ha₃ (by norm_num) hent X

/-- **The logarithm of a factorizing integral on the three-dimensional torus, with the free-net
size, at the polymer constants** `c_X = 54`, `κ₀ = 54 log 72`, `K₀ = e^{κ₀}/36` (NLM1
Proposition 6.1, RNM1 Appendix B). The setting:
* the terms `t : T` have distinct wall-connected supports `sup t`, and `V t ∈ S (sup t)` with
  `‖V t‖ ≤ H e^{-(κ - 2κ₀ - 2) d(sup t)}`, `d = toReal ∘ torusFreeTreeLength N`;
* `ℐ` is norm nonincreasing and factorizes over non-touching block sets;
* `Λ` is the set of wall-connected sets of cubes;
* `κ - 5κ₀ - 4 ≥ 0`, together with the smallness conditions.

Then `ℐ (exp ∑_t V t) = exp ∑_X 𝐄(X)`, and the series of norms defining each `𝐄(X)` converges.
Every wall-connected `X` has `‖𝐄(X)‖ ≤ 14 c_X² K₀² e^{3κ} H e^{-(κ - 5κ₀ - 4) d(X)}`, and the
terms of order `> n` sum in norm to at most `2^{-n}` times that bound. -/
theorem map_exp_sum_eq_exp_sum_localClusterSum_torusFree [NeZero N] [Fintype T]
    {sup : T → Finset (Fin 3 → ZMod N)}
    {𝔹 𝔸 : Type*} [NormedCommRing 𝔹] [NormedAlgebra ℂ 𝔹] [NormOneClass 𝔹] [CompleteSpace 𝔹]
    [NormedCommRing 𝔸] [NormedAlgebra ℂ 𝔸] [NormOneClass 𝔸] [CompleteSpace 𝔸]
    (ℐ : 𝔹 →+ 𝔸) (hℐ₁ : ∀ x, ‖ℐ x‖ ≤ ‖x‖)
    {S : Finset (Fin 3 → ZMod N) → Subalgebra ℂ 𝔹} (hS : Monotone S)
    (hSc : ∀ Y, IsClosed (S Y : Set 𝔹))
    (hℐ : ∀ Γ : Finset (Finset (Fin 3 → ZMod N)),
      (cubeWallGraph (Fin 3) (ZMod N)).overlapGraph.IsIndepSet
        (Γ : Set (Finset (Fin 3 → ZMod N))) →
      ∀ g : Finset (Fin 3 → ZMod N) → 𝔹, (∀ Y ∈ Γ, g Y ∈ S Y) →
        ℐ (∏ Y ∈ Γ, g Y) = ∏ Y ∈ Γ, ℐ (g Y))
    (hsupc : ∀ t, ((cubeWallGraph (Fin 3) (ZMod N)).induce
      (sup t : Set (Fin 3 → ZMod N))).Connected) (hsupi : Function.Injective sup)
    {V : T → 𝔹} (hV : ∀ t, V t ∈ S (sup t)) {κ κ₀ K₀ c_X H_cl : ℝ} (hcX : c_X = 54)
    (hκ₀ : κ₀ = 54 * Real.log 72) (hK₀ : K₀ = Real.exp κ₀ / 36) (hH : 0 ≤ H_cl)
    (hVb : ∀ t, ‖V t‖ ≤
      H_cl * Real.exp (-(κ - 2 * κ₀ - 2) * (torusFreeTreeLength N (sup t)).toReal))
    (ha₃ : 0 ≤ κ - 5 * κ₀ - 4)
    (hsmall₁ : H_cl ≤ 1) (hsmall₂ : 4 * H_cl * K₀ * c_X * Real.exp (3 * (κ - 3 * κ₀ - 2)) ≤ 1)
    (hsmall₃ : 28 * (7 * c_X * K₀ * Real.exp (3 * (κ - 3 * κ₀ - 2)) * H_cl) * Real.exp κ₀ * K₀ *
      Real.exp (3 * (κ - 5 * κ₀ - 3)) ≤ 1 / 2) {Λ : Finset (Finset (Fin 3 → ZMod N))}
    (hΛ : ∀ Y, Y ∈ Λ ↔ ((cubeWallGraph (Fin 3) (ZMod N)).induce
      (Y : Set (Fin 3 → ZMod N))).Connected) :
    ℐ (NormedSpace.exp (∑ t, V t)) = NormedSpace.exp (∑ X ∈ (Λ.biUnion id).powerset,
      localClusterSum (cubeWallGraph (Fin 3) (ZMod N)).overlapGraph
        id (fun Y => ℐ (mayerActivity (cubeWallGraph (Fin 3) (ZMod N))
          sup (fun t => NormedSpace.exp (V t) - 1) Y)) Λ X) ∧
    (∀ X, Summable fun n =>
      ‖localClusterTerm
        (cubeWallGraph (Fin 3) (ZMod N)).overlapGraph id
        (fun Y => ℐ (mayerActivity (cubeWallGraph (Fin 3) (ZMod N))
          sup (fun t => NormedSpace.exp (V t) - 1) Y)) Λ X n‖) ∧
    ∀ X : Finset (Fin 3 → ZMod N),
      ((cubeWallGraph (Fin 3) (ZMod N)).induce (X : Set (Fin 3 → ZMod N))).Connected →
      ‖localClusterSum
        (cubeWallGraph (Fin 3) (ZMod N)).overlapGraph id
        (fun Y => ℐ (mayerActivity (cubeWallGraph (Fin 3) (ZMod N))
          sup (fun t => NormedSpace.exp (V t) - 1) Y)) Λ X‖ ≤
        14 * c_X ^ 2 * K₀ ^ 2 * Real.exp (3 * κ) * H_cl *
          Real.exp (-(κ - 5 * κ₀ - 4) * (torusFreeTreeLength N X).toReal) ∧
      ∀ n : ℕ, ∑' k, ‖localClusterTerm
        (cubeWallGraph (Fin 3) (ZMod N)).overlapGraph id
        (fun Y => ℐ (mayerActivity (cubeWallGraph (Fin 3) (ZMod N))
          sup (fun t => NormedSpace.exp (V t) - 1) Y)) Λ X (k + (n + 1))‖ ≤
        (2 : ℝ)⁻¹ ^ n * (14 * c_X ^ 2 * K₀ ^ 2 * Real.exp (3 * κ) * H_cl *
          Real.exp (-(κ - 5 * κ₀ - 4) * (torusFreeTreeLength N X).toReal)) := by
  classical
  obtain ⟨-, h2, h3, h4⟩ := polymerConstants_le
  have hcount := sum_exp_neg_mul_toReal_torusFreeTreeLength_sup_le hsupc hsupi
  have hG3 := toReal_torusFreeTreeLength_biUnion_sup_le (N := N) hsupc hsupi
  subst hcX hκ₀ hK₀
  set H := cubeWallGraph (Fin 3) (ZMod N) with hH_def
  have hΔ : ∀ v, H.degree v ≤ 6 := fun v =>
    (degree_addCayley_range_single_le v).trans_eq (by rw [Fintype.card_fin])
  have hne : ∀ t, (sup t).Nonempty := fun t => (hsupc t).nonempty.elim fun y => ⟨y, y.2⟩
  have hmemΛ : ∀ {Y}, Y ∈ Λ ↔ (H.induce (Y : Set (Fin 3 → ZMod N))).Connected := hΛ _
  have h3' : √((Fintype.card (Fin 3) : ℝ) + 3) ≤ 3 := by
    rw [Fintype.card_fin, Real.sqrt_le_left (by norm_num)]; norm_num
  have hK₀0 : 0 ≤ Real.exp (54 * Real.log 72) / 36 := by positivity
  have hd : ∀ Y : Finset (Fin 3 → ZMod N), 0 ≤ (torusFreeTreeLength N Y).toReal :=
    fun _ => ENNReal.toReal_nonneg
  have hcount' : ∀ x (𝒮 : Finset (Finset (Fin 3 → ZMod N))),
      (∀ S ∈ 𝒮, x ∈ S ∧ (H.induce (S : Set (Fin 3 → ZMod N))).Connected) →
      ∑ S ∈ 𝒮, Real.exp (-(54 * Real.log 72) * (torusFreeTreeLength N S).toReal) ≤
        Real.exp (54 * Real.log 72) / 36 := fun x 𝒮 h𝒮 =>
    (sum_exp_neg_mul_toReal_torusFreeTreeLength_le x 𝒮 h𝒮 h3).trans h4
  have hΛ' : ∀ C : Finset T, ((H.overlapGraph.clusterGraph sup).induce (C : Set T)).Connected →
      C.biUnion sup ∈ Λ := fun C hC =>
    hmemΛ.2 (connected_induce_biUnion_of_connected_induce hsupc hC)
  have hΛc : ∀ Y ∈ Λ, (H.induce (Y : Set (Fin 3 → ZMod N))).Connected := fun Y hY => hmemΛ.1 hY
  have hvol : ∀ Y ∈ Λ, (#Y : ℝ) ≤ 54 * ((torusFreeTreeLength N Y).toReal + 1) := by
    intro Y hY
    refine (card_le_three_pow_mul_toReal_torusFreeTreeLength_add_one (hmemΛ.1 hY)).trans ?_
    rw [Fintype.card_fin]
    exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
  have hcountΛ : ∀ v, ∑ Y ∈ Λ with v ∈ Y,
      Real.exp (-(54 * Real.log 72) * (torusFreeTreeLength N Y).toReal) ≤
        Real.exp (54 * Real.log 72) / 36 := fun v =>
    hcount' v _ fun S hS => ⟨(mem_filter.1 hS).2, hmemΛ.1 (mem_filter.1 hS).1⟩
  have hcomp : ∀ D ⊆ Λ, (H.induce ((D.biUnion id : Finset _) : Set (Fin 3 → ZMod N))).Connected →
      (torusFreeTreeLength N (D.biUnion id)).toReal + 3 ≤
        ∑ Y ∈ D, ((torusFreeTreeLength N Y).toReal + 3) := fun D hDΛ hD =>
    toReal_torusFreeTreeLength_biUnion_add_le_of_sqrt_le (fun Y hY => hmemΛ.1 (hDΛ hY)) hD h3'
  obtain ⟨e1, e2, e3⟩ := map_exp_sum_eq_exp_sum_localClusterSum_of_degree_le_six (H := H)
    (sup := sup) ℐ hℐ₁ hS hSc hℐ hΔ hne (fun Y => (torusFreeTreeLength N Y).toReal) hd hcount
    hG3 hΛ' hΛc hvol hcountΛ hcomp hV hH hVb hK₀0 (by norm_num) h2 ha₃ hsmall₁ hsmall₂ hsmall₃
  refine ⟨e1, e2, fun X hX => ?_⟩
  have hXne : X.Nonempty := hX.nonempty.elim fun x => ⟨x.1, x.2⟩
  exact ⟨e3 X hXne, fun n => tsum_norm_localClusterTerm_mayer_add_le_of_degree_le_six (H := H)
    (sup := sup) ℐ hℐ₁ hΔ hne _ hd hcount hG3 hΛc hvol hcountΛ hcomp hH hVb hK₀0 (by norm_num) h2
    ha₃ hsmall₁ hsmall₂ hsmall₃ hXne n⟩

end SimpleGraph
