/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Combinatorics.SimpleGraph.ClusterExpansion.InfiniteVolume
public import GibbsMeasure.Mathlib.Combinatorics.SimpleGraph.ClusterExpansion.Pressure
public import GibbsMeasure.Mathlib.Combinatorics.SimpleGraph.ClusterExpansion.UnitCube

/-!
# Bałaban's polymer gas of localization domains on `ℤᵈ`, in infinite volume

The polymers are the finite sets `X` of unit cubes of `ℤᵈ` (`ClusterExpansion/UnitCube.lean`),
incompatible when they share a cube or a wall (`SimpleGraph.overlapGraph` of the wall graph
`addCayley (range fun i => Pi.single i 1)`), with size `d(X) = treeLength (⋃ X) {cubes of X}`. The
activities `w` live on localization domains: `w X = 0` unless `X` is wall-connected, and
`‖w X‖ ≤ ε e^{-κ d(X)}` on domains. The **infinite-volume local terms**
`𝐄(X) = (overlapGraph).infiniteLocalClusterSum id w X` collect all clusters of domains of `ℤᵈ`
with union `X` (`SimpleGraph.infiniteLocalClusterSum`). With
`κ_d = 3ᵈ (2 log 2d + 2d + 2)` and `C_d = e^{κ_d} / (2 d² (e - 1))`:

* `EuclideanSpace.tsum_norm_infiniteLocalClusterSum_mul_exp_treeLength_le`: if `κ ≥ κ' + κ_d` and
  `ε C_d e^{κ' √(d + 3)} ≤ 1`, `∑_{X ∋ x} ‖𝐄(X)‖ e^{κ' d(X)} ≤ ε C_d`, the sum over all finite
  `X ∋ x` (CMP 116 (2.39)–(2.40) on `ℤᵈ`), with
  `EuclideanSpace.summable_norm_infiniteLocalClusterSum_mul_exp_treeLength`;
  `EuclideanSpace.norm_infiniteLocalClusterSum_le_treeLength`: `‖𝐄(X)‖ ≤ ε C_d e^{-κ' d(X)}`
  ((2.41)); `SimpleGraph.infiniteLocalClusterSum_overlapGraph_eq_zero`: `𝐄(X) = 0` unless `X` is
  connected.
* `EuclideanSpace.indepPartitionFunction_eq_exp_sum_infiniteLocalClusterSum`: for the gas `Λ` of
  all domains inside a finite volume `V`, `Z_Λ = exp ∑_{X ⊆ V} 𝐄(X)` (`κ ≥ κ_d`, `ε C_d ≤ 1`);
  for real activities `EuclideanSpace.log_indepPartitionFunction_eq_re_sum_infiniteLocalClusterSum`:
  `log Z_Λ = Re ∑_{X ⊆ V} 𝐄(X)` (the local terms are real).
* `EuclideanSpace.norm_sum_infiniteLocalClusterSum_sub_sum_tsum_le`: **the boundary bound**:
  `‖∑_{X ⊆ V} 𝐄(X) - ∑_{x ∈ V} ∑_{X ∋ x} |X|⁻¹ 𝐄(X)‖ ≤ ε C_d #∂V`, `∂V` the outer boundary of `V` in
  the wall graph. For translation-invariant activities the site share `∑_{X ∋ x} |X|⁻¹ 𝐄(X)` is
  `p = ∑_{X ∋ 0} |X|⁻¹ 𝐄(X)` at every `x` (`EuclideanSpace.infiniteLocalClusterSum_vadd`), and
  `EuclideanSpace.norm_sum_infiniteLocalClusterSum_sub_card_smul_le`:
  `‖∑_{X ⊆ V} 𝐄(X) - |V| p‖ ≤ ε C_d #∂V`, i.e. `Z_V = exp (|V| p + R_V)`, `‖R_V‖ ≤ ε C_d #∂V`.
* `EuclideanSpace.tendsto_inv_card_smul_sum_infiniteLocalClusterSum`: **the pressure**: for
  translation-invariant activities, `|V_i|⁻¹ ∑_{X ⊆ V_i} 𝐄(X) → p = ∑_{X ∋ 0} |X|⁻¹ 𝐄(X)` along
  every van Hove net `V_i`; in particular along Følner nets
  (`EuclideanSpace.tendsto_inv_card_smul_sum_infiniteLocalClusterSum_of_isAddFoelner`) and boxes
  all of whose sides tend to infinity
  (`EuclideanSpace.tendsto_inv_card_smul_sum_infiniteLocalClusterSum_Icc`);
  for real activities `EuclideanSpace.tendsto_log_indepPartitionFunction_div_card`:
  `log Z_{V_i} / |V_i| → p`.
* `EuclideanSpace.infiniteLocalClusterSum_torus_image_eq`: **torus agreement**: if
  `2 (d(X) + 1) ≤ N` and the torus activities of the reductions mod `N` of the subsets of `X` are
  those of `ℤᵈ`, then the local term of the torus gas `(ℤ/N)ᵈ` at the reduction of `X` is `𝐄(X)`
  (`EuclideanSpace.localClusterSum_torus_eq_infiniteLocalClusterSum` for any finite family of torus
  polymers containing the active ones), and by [CA] I (g3) (`torusTreeLength_eq_of_two_mul_le`)
  the torus size of the reduction is `d(X)`. The reduction is injective on `X` and an isomorphism
  of wall graphs there (`EuclideanSpace.injOn_intCast_of_two_mul_abs_sub_le`,
  `EuclideanSpace.addCayley_adj_intCast_iff`), since coordinates of `X` spread by at most
  `d(X) + 1 ≤ N / 2` ([CA] I (g2), `ofReal_abs_sub_le_treeLength_add_one`).

The activities are data; the bound on them is the hypothesis. That Bałaban's activities satisfy it
is not proved here (HT-B…E).
-/

@[expose] public section

noncomputable section

open Filter Finset SimpleGraph Topology
open scoped ENNReal Pointwise

namespace SimpleGraph

variable {V V' : Type*}

/-- A map injective on `s` and preserving adjacency there preserves the overlap of subsets of
`s`. -/
theorem overlapGraph_adj_image_iff [DecidableEq V'] {G : SimpleGraph V} {G' : SimpleGraph V'}
    {f : V → V'} {s : Set V} (hf : Set.InjOn f s)
    (hadj : ∀ y ∈ s, ∀ z ∈ s, G'.Adj (f y) (f z) ↔ G.Adj y z) {Y Z : Finset V}
    (hY : (Y : Set V) ⊆ s) (hZ : (Z : Set V) ⊆ s) :
    G'.overlapGraph.Adj (Y.image f) (Z.image f) ↔ G.overlapGraph.Adj Y Z := by
  rw [overlapGraph_adj, overlapGraph_adj]
  refine and_congr ?_ ⟨?_, ?_⟩
  · rw [Ne, Ne, ← coe_inj, coe_image, coe_image, hf.image_eq_image_iff hY hZ, coe_inj]
  · rintro ⟨_, hy, _, hz, h⟩
    obtain ⟨y, hyY, rfl⟩ := mem_image.1 hy
    obtain ⟨z, hzZ, rfl⟩ := mem_image.1 hz
    exact ⟨y, hyY, z, hzZ, h.imp (fun h => hf (hY hyY) (hZ hzZ) h)
      fun h => (hadj _ (hY hyY) _ (hZ hzZ)).1 h⟩
  · rintro ⟨y, hyY, z, hzZ, h⟩
    exact ⟨f y, mem_image_of_mem f hyY, f z, mem_image_of_mem f hzZ, h.imp (congrArg f)
      fun h => (hadj _ (hY hyY) _ (hZ hzZ)).2 h⟩

/-- Translations are automorphisms of the overlap graph of a Cayley graph. -/
theorem overlapGraph_addCayley_adj_vadd_iff {M : Type*} [AddGroup M] [DecidableEq M] {s : Set M}
    (t : M) {Y Z : Finset M} :
    (addCayley s).overlapGraph.Adj (t +ᵥ Y) (t +ᵥ Z) ↔ (addCayley s).overlapGraph.Adj Y Z := by
  rw [vadd_finset_def, vadd_finset_def]
  exact overlapGraph_adj_image_iff (s := Set.univ) (add_right_injective t).injOn
    (fun y _ z _ => addCayley_adj_add_iff_right) (Set.subset_univ _) (Set.subset_univ _)

/-- **The infinite-volume local terms of a gas of connected sets live on connected sets**: if the
activities vanish off the connected sets, `𝐄(Y) = 0` unless `Y` induces a connected subgraph. -/
theorem infiniteLocalClusterSum_overlapGraph_eq_zero [DecidableEq V] {G : SimpleGraph V}
    {w : Finset V → ℂ} (hw0 : ∀ X : Finset V, ¬ (G.induce (X : Set V)).Connected → w X = 0)
    {Y : Finset V} (hY : ¬ (G.induce (Y : Set V)).Connected) :
    G.overlapGraph.infiniteLocalClusterSum id w Y = 0 := by
  classical
  rw [infiniteLocalClusterSum_eq_localClusterSum (supp := id)
    (Λ := Y.powerset.filter fun X => w X ≠ 0)
    fun X hX hwX => mem_filter.2 ⟨mem_powerset.2 hX, hwX⟩]
  exact localClusterSum_overlapGraph_eq_zero
    (fun X hX => not_not.1 (mt (hw0 X) (mem_filter.1 hX).2)) hY w

end SimpleGraph

namespace EuclideanSpace

/-! ### The gas on `ℤᵈ` in infinite volume -/

section InfiniteVolume

variable {d : ℕ} {ε κ κ' : ℝ} {w : Finset (Fin d → ℤ) → ℂ}

/-- **Bałaban's localized cluster expansion on `ℤᵈ` in infinite volume** (CMP 116 (2.39)–(2.40)):
for activities vanishing off the domains and bounded by `ε e^{-κ d(X)}` on them, `κ ≥ κ' + κ_d`
and `ε C_d e^{κ' √(d + 3)} ≤ 1`, the family `‖𝐄(X)‖ e^{κ' d(X)}`, `X ∋ x`, is summable. -/
theorem summable_norm_infiniteLocalClusterSum_mul_exp_treeLength (hd : 1 ≤ d)
    (hw0 : ∀ X : Finset (Fin d → ℤ), ¬ ((addCayley (Set.range fun i : Fin d =>
      Pi.single i (1 : ℤ))).induce (X : Set (Fin d → ℤ))).Connected → w X = 0)
    (hw : ∀ X : Finset (Fin d → ℤ), ((addCayley (Set.range fun i : Fin d =>
      Pi.single i (1 : ℤ))).induce (X : Set (Fin d → ℤ))).Connected → ‖w X‖ ≤
        ε * Real.exp (-κ * (treeLength (⋃ n ∈ X, unitCube n) (unitCube '' X)).toReal))
    (hε : 0 ≤ ε) (hκ' : 0 ≤ κ') (hκ : κ' + 3 ^ d * (2 * Real.log (2 * d) + 2 * d + 2) ≤ κ)
    (hA : ε * (Real.exp (3 ^ d * (2 * Real.log (2 * d) + 2 * d + 2)) /
      (2 * d ^ 2 * (Real.exp 1 - 1))) * Real.exp (κ' * √(d + 3)) ≤ 1) (x : Fin d → ℤ) :
    Summable fun X : {X : Finset (Fin d → ℤ) // x ∈ X} =>
      ‖infiniteLocalClusterSum (addCayley (Set.range fun i : Fin d =>
        Pi.single i (1 : ℤ))).overlapGraph id w X‖ *
        Real.exp (κ' * (treeLength (⋃ n ∈ X.1, unitCube n) (unitCube '' X.1)).toReal) :=
  summable_norm_infiniteLocalClusterSum_mul
    (g := fun X => Real.exp (κ' * (treeLength (⋃ n ∈ X, unitCube n) (unitCube '' X)).toReal))
    (fun Y => Y.powerset.finite_toSet.subset fun _ hX => mem_coe.2 (mem_powerset.2 hX.1))
    (fun _ => (Real.exp_pos _).le) fun _ hΛ =>
      sum_norm_localClusterSum_mul_exp_treeLength_le hd
        (fun X hX => not_not.1 (mt (hw0 X) (hΛ X hX))) hε hκ' hκ hA
        (fun X hX => hw X (not_not.1 (mt (hw0 X) (hΛ X hX)))) x

/-- **Bałaban's localized cluster expansion on `ℤᵈ` in infinite volume** (CMP 116 (2.39)–(2.40)):
under the hypotheses of `summable_norm_infiniteLocalClusterSum_mul_exp_treeLength`,
`∑_{X ∋ x} ‖𝐄(X)‖ e^{κ' d(X)} ≤ ε C_d`, the sum over all finite sets of cubes containing `x`. -/
theorem tsum_norm_infiniteLocalClusterSum_mul_exp_treeLength_le (hd : 1 ≤ d)
    (hw0 : ∀ X : Finset (Fin d → ℤ), ¬ ((addCayley (Set.range fun i : Fin d =>
      Pi.single i (1 : ℤ))).induce (X : Set (Fin d → ℤ))).Connected → w X = 0)
    (hw : ∀ X : Finset (Fin d → ℤ), ((addCayley (Set.range fun i : Fin d =>
      Pi.single i (1 : ℤ))).induce (X : Set (Fin d → ℤ))).Connected → ‖w X‖ ≤
        ε * Real.exp (-κ * (treeLength (⋃ n ∈ X, unitCube n) (unitCube '' X)).toReal))
    (hε : 0 ≤ ε) (hκ' : 0 ≤ κ') (hκ : κ' + 3 ^ d * (2 * Real.log (2 * d) + 2 * d + 2) ≤ κ)
    (hA : ε * (Real.exp (3 ^ d * (2 * Real.log (2 * d) + 2 * d + 2)) /
      (2 * d ^ 2 * (Real.exp 1 - 1))) * Real.exp (κ' * √(d + 3)) ≤ 1) (x : Fin d → ℤ) :
    ∑' X : {X : Finset (Fin d → ℤ) // x ∈ X},
      ‖infiniteLocalClusterSum (addCayley (Set.range fun i : Fin d =>
        Pi.single i (1 : ℤ))).overlapGraph id w X‖ *
        Real.exp (κ' * (treeLength (⋃ n ∈ X.1, unitCube n) (unitCube '' X.1)).toReal) ≤
      ε * (Real.exp (3 ^ d * (2 * Real.log (2 * d) + 2 * d + 2)) /
        (2 * d ^ 2 * (Real.exp 1 - 1))) :=
  tsum_norm_infiniteLocalClusterSum_mul_le
    (g := fun X => Real.exp (κ' * (treeLength (⋃ n ∈ X, unitCube n) (unitCube '' X)).toReal))
    (fun Y => Y.powerset.finite_toSet.subset fun _ hX => mem_coe.2 (mem_powerset.2 hX.1))
    (fun _ => (Real.exp_pos _).le) fun _ hΛ =>
      sum_norm_localClusterSum_mul_exp_treeLength_le hd
        (fun X hX => not_not.1 (mt (hw0 X) (hΛ X hX))) hε hκ' hκ hA
        (fun X hX => hw X (not_not.1 (mt (hw0 X) (hΛ X hX)))) x

/-- **Bałaban's bound on the infinite-volume effective activities on `ℤᵈ`** (CMP 116 (2.41)):
under the hypotheses of `summable_norm_infiniteLocalClusterSum_mul_exp_treeLength`, every finite
set `X` of cubes has `‖𝐄(X)‖ ≤ ε C_d e^{-κ' d(X)}`. -/
theorem norm_infiniteLocalClusterSum_le_treeLength (hd : 1 ≤ d)
    (hw0 : ∀ X : Finset (Fin d → ℤ), ¬ ((addCayley (Set.range fun i : Fin d =>
      Pi.single i (1 : ℤ))).induce (X : Set (Fin d → ℤ))).Connected → w X = 0)
    (hw : ∀ X : Finset (Fin d → ℤ), ((addCayley (Set.range fun i : Fin d =>
      Pi.single i (1 : ℤ))).induce (X : Set (Fin d → ℤ))).Connected → ‖w X‖ ≤
        ε * Real.exp (-κ * (treeLength (⋃ n ∈ X, unitCube n) (unitCube '' X)).toReal))
    (hε : 0 ≤ ε) (hκ' : 0 ≤ κ') (hκ : κ' + 3 ^ d * (2 * Real.log (2 * d) + 2 * d + 2) ≤ κ)
    (hA : ε * (Real.exp (3 ^ d * (2 * Real.log (2 * d) + 2 * d + 2)) /
      (2 * d ^ 2 * (Real.exp 1 - 1))) * Real.exp (κ' * √(d + 3)) ≤ 1) (X : Finset (Fin d → ℤ)) :
    ‖infiniteLocalClusterSum (addCayley (Set.range fun i : Fin d =>
        Pi.single i (1 : ℤ))).overlapGraph id w X‖ ≤
      ε * (Real.exp (3 ^ d * (2 * Real.log (2 * d) + 2 * d + 2)) /
        (2 * d ^ 2 * (Real.exp 1 - 1))) *
        Real.exp (-κ' * (treeLength (⋃ n ∈ X, unitCube n) (unitCube '' X)).toReal) := by
  classical
  rw [infiniteLocalClusterSum_eq_localClusterSum (supp := id)
    (Λ := X.powerset.filter fun Z => w Z ≠ 0)
    fun Z hZ hwZ => mem_filter.2 ⟨mem_powerset.2 hZ, hwZ⟩]
  exact norm_localClusterSum_le_treeLength hd
    (fun Z hZ => not_not.1 (mt (hw0 Z) (mem_filter.1 hZ).2)) hε hκ' hκ hA
    (fun Z hZ => hw Z (not_not.1 (mt (hw0 Z) (mem_filter.1 hZ).2))) X

/-- The infinite-volume rooted bound without weight (CMP 116 (2.40) at `κ' = 0`): if `κ ≥ κ_d` and
`ε C_d ≤ 1`, the family `‖𝐄(X)‖`, `X ∋ x`, is summable. -/
theorem summable_norm_infiniteLocalClusterSum (hd : 1 ≤ d)
    (hw0 : ∀ X : Finset (Fin d → ℤ), ¬ ((addCayley (Set.range fun i : Fin d =>
      Pi.single i (1 : ℤ))).induce (X : Set (Fin d → ℤ))).Connected → w X = 0)
    (hw : ∀ X : Finset (Fin d → ℤ), ((addCayley (Set.range fun i : Fin d =>
      Pi.single i (1 : ℤ))).induce (X : Set (Fin d → ℤ))).Connected → ‖w X‖ ≤
        ε * Real.exp (-κ * (treeLength (⋃ n ∈ X, unitCube n) (unitCube '' X)).toReal))
    (hε : 0 ≤ ε) (hκ : 3 ^ d * (2 * Real.log (2 * d) + 2 * d + 2) ≤ κ)
    (hA : ε * (Real.exp (3 ^ d * (2 * Real.log (2 * d) + 2 * d + 2)) /
      (2 * d ^ 2 * (Real.exp 1 - 1))) ≤ 1) (x : Fin d → ℤ) :
    Summable fun X : {X : Finset (Fin d → ℤ) // x ∈ X} =>
      ‖infiniteLocalClusterSum (addCayley (Set.range fun i : Fin d =>
        Pi.single i (1 : ℤ))).overlapGraph id w X‖ := by
  simpa using summable_norm_infiniteLocalClusterSum_mul_exp_treeLength (κ' := 0) hd hw0 hw hε
    le_rfl (by simpa using hκ) (by simpa using hA) x

/-- The infinite-volume rooted bound without weight (CMP 116 (2.40) at `κ' = 0`): if `κ ≥ κ_d` and
`ε C_d ≤ 1`, `∑_{X ∋ x} ‖𝐄(X)‖ ≤ ε C_d`. -/
theorem tsum_norm_infiniteLocalClusterSum_le (hd : 1 ≤ d)
    (hw0 : ∀ X : Finset (Fin d → ℤ), ¬ ((addCayley (Set.range fun i : Fin d =>
      Pi.single i (1 : ℤ))).induce (X : Set (Fin d → ℤ))).Connected → w X = 0)
    (hw : ∀ X : Finset (Fin d → ℤ), ((addCayley (Set.range fun i : Fin d =>
      Pi.single i (1 : ℤ))).induce (X : Set (Fin d → ℤ))).Connected → ‖w X‖ ≤
        ε * Real.exp (-κ * (treeLength (⋃ n ∈ X, unitCube n) (unitCube '' X)).toReal))
    (hε : 0 ≤ ε) (hκ : 3 ^ d * (2 * Real.log (2 * d) + 2 * d + 2) ≤ κ)
    (hA : ε * (Real.exp (3 ^ d * (2 * Real.log (2 * d) + 2 * d + 2)) /
      (2 * d ^ 2 * (Real.exp 1 - 1))) ≤ 1) (x : Fin d → ℤ) :
    ∑' X : {X : Finset (Fin d → ℤ) // x ∈ X},
      ‖infiniteLocalClusterSum (addCayley (Set.range fun i : Fin d =>
        Pi.single i (1 : ℤ))).overlapGraph id w X‖ ≤
      ε * (Real.exp (3 ^ d * (2 * Real.log (2 * d) + 2 * d + 2)) /
        (2 * d ^ 2 * (Real.exp 1 - 1))) := by
  simpa using tsum_norm_infiniteLocalClusterSum_mul_exp_treeLength_le (κ' := 0) hd hw0 hw hε
    le_rfl (by simpa using hκ) (by simpa using hA) x

/-- **Translation invariance**: translation-invariant activities give translation-invariant
infinite-volume local terms, `𝐄(t + X) = 𝐄(X)`. -/
theorem infiniteLocalClusterSum_vadd (hinv : ∀ (t : Fin d → ℤ) X, w (t +ᵥ X) = w X)
    (t : Fin d → ℤ) (X : Finset (Fin d → ℤ)) :
    infiniteLocalClusterSum (addCayley (Set.range fun i : Fin d =>
        Pi.single i (1 : ℤ))).overlapGraph id w (t +ᵥ X) =
      infiniteLocalClusterSum (addCayley (Set.range fun i : Fin d =>
        Pi.single i (1 : ℤ))).overlapGraph id w X :=
  SimpleGraph.infiniteLocalClusterSum_vadd (fun t _ _ => overlapGraph_addCayley_adj_vadd_iff t)
    (fun _ _ => rfl) hinv t X

/-- `𝐄(∅) = 0` for activities vanishing off the domains. -/
theorem infiniteLocalClusterSum_empty_of_domains
    (hw0 : ∀ X : Finset (Fin d → ℤ), ¬ ((addCayley (Set.range fun i : Fin d =>
      Pi.single i (1 : ℤ))).induce (X : Set (Fin d → ℤ))).Connected → w X = 0) :
    infiniteLocalClusterSum (addCayley (Set.range fun i : Fin d =>
      Pi.single i (1 : ℤ))).overlapGraph id w ∅ = 0 :=
  infiniteLocalClusterSum_empty fun X hX => by
    obtain ⟨⟨x, hx⟩⟩ := (not_not.1 (mt (hw0 X) hX)).nonempty
    exact ⟨x, hx⟩

/-! ### Finite volumes: no boundary in the local terms, boundary in the site shares -/

/-- **The gas of the domains of a finite volume** (CMP 116 (2.11)–(2.13)): if `Λ` is the family
of the domains contained in `V`, `κ ≥ κ_d` and `ε C_d ≤ 1`, then `Z_Λ = exp ∑_{X ⊆ V} 𝐄(X)` with the
infinite-volume local terms. -/
theorem indepPartitionFunction_eq_exp_sum_infiniteLocalClusterSum (hd : 1 ≤ d)
    (hw0 : ∀ X : Finset (Fin d → ℤ), ¬ ((addCayley (Set.range fun i : Fin d =>
      Pi.single i (1 : ℤ))).induce (X : Set (Fin d → ℤ))).Connected → w X = 0)
    (hw : ∀ X : Finset (Fin d → ℤ), ((addCayley (Set.range fun i : Fin d =>
      Pi.single i (1 : ℤ))).induce (X : Set (Fin d → ℤ))).Connected → ‖w X‖ ≤
        ε * Real.exp (-κ * (treeLength (⋃ n ∈ X, unitCube n) (unitCube '' X)).toReal))
    (hε : 0 ≤ ε) (hκ : 3 ^ d * (2 * Real.log (2 * d) + 2 * d + 2) ≤ κ)
    (hA : ε * (Real.exp (3 ^ d * (2 * Real.log (2 * d) + 2 * d + 2)) /
      (2 * d ^ 2 * (Real.exp 1 - 1))) ≤ 1) {V : Finset (Fin d → ℤ)}
    {Λ : Finset (Finset (Fin d → ℤ))} (hΛ : ∀ X, X ∈ Λ ↔ X ⊆ V ∧ ((addCayley (Set.range
      fun i : Fin d => Pi.single i (1 : ℤ))).induce (X : Set (Fin d → ℤ))).Connected) :
    (addCayley (Set.range fun i : Fin d => Pi.single i (1 : ℤ))).overlapGraph.indepPartitionFunction
        w Λ =
      Complex.exp (∑ X ∈ V.powerset, infiniteLocalClusterSum (addCayley (Set.range
        fun i : Fin d => Pi.single i (1 : ℤ))).overlapGraph id w X) := by
  rw [indepPartitionFunction_eq_exp_sum_localClusterSum hd (fun X hX => ((hΛ X).1 hX).2) hε hκ hA
    (fun X hX => hw X ((hΛ X).1 hX).2), sum_localClusterSum_eq_sum_infiniteLocalClusterSum
    (supp := id) (fun X hX => ((hΛ X).1 hX).1) fun X hXV hwX =>
      (hΛ X).2 ⟨hXV, not_not.1 (mt (hw0 X) hwX)⟩]

/-- **The boundary bound** for the gas of the domains of a finite volume: if `κ ≥ κ_d` and
`ε C_d ≤ 1`, the sum of the local terms of `V` differs from the sum of the site shares
`∑_{X ∋ x} |X|⁻¹ 𝐄(X)` over `x ∈ V` by at most `ε C_d #∂V`, `∂V` the outer boundary of `V` in the
wall graph. -/
theorem norm_sum_infiniteLocalClusterSum_sub_sum_tsum_le (hd : 1 ≤ d)
    (hw0 : ∀ X : Finset (Fin d → ℤ), ¬ ((addCayley (Set.range fun i : Fin d =>
      Pi.single i (1 : ℤ))).induce (X : Set (Fin d → ℤ))).Connected → w X = 0)
    (hw : ∀ X : Finset (Fin d → ℤ), ((addCayley (Set.range fun i : Fin d =>
      Pi.single i (1 : ℤ))).induce (X : Set (Fin d → ℤ))).Connected → ‖w X‖ ≤
        ε * Real.exp (-κ * (treeLength (⋃ n ∈ X, unitCube n) (unitCube '' X)).toReal))
    (hε : 0 ≤ ε) (hκ : 3 ^ d * (2 * Real.log (2 * d) + 2 * d + 2) ≤ κ)
    (hA : ε * (Real.exp (3 ^ d * (2 * Real.log (2 * d) + 2 * d + 2)) /
      (2 * d ^ 2 * (Real.exp 1 - 1))) ≤ 1) (V : Finset (Fin d → ℤ)) :
    ‖∑ X ∈ V.powerset, infiniteLocalClusterSum (addCayley (Set.range fun i : Fin d =>
        Pi.single i (1 : ℤ))).overlapGraph id w X -
      ∑ x ∈ V, ∑' X : {X : Finset (Fin d → ℤ) // x ∈ X}, (#X.1 : ℝ)⁻¹ •
        infiniteLocalClusterSum (addCayley (Set.range fun i : Fin d =>
          Pi.single i (1 : ℤ))).overlapGraph id w X‖ ≤
      ε * (Real.exp (3 ^ d * (2 * Real.log (2 * d) + 2 * d + 2)) /
        (2 * d ^ 2 * (Real.exp 1 - 1))) *
        #((addCayley (Set.range fun i : Fin d => Pi.single i (1 : ℤ))).outerBoundary V) := by
  refine (norm_sum_powerset_sub_sum_tsum_le_outerBoundary _
    (infiniteLocalClusterSum_empty_of_domains hw0)
    (summable_norm_infiniteLocalClusterSum hd hw0 hw hε hκ hA)
    (fun X hX => not_not.1 (mt (infiniteLocalClusterSum_overlapGraph_eq_zero hw0) hX))
    V).trans ?_
  refine (sum_le_sum fun z _ => tsum_norm_infiniteLocalClusterSum_le hd hw0 hw hε hκ hA z).trans
    (le_of_eq ?_)
  rw [sum_const, nsmul_eq_mul, mul_comm]

/-- **The boundary bound for translation-invariant activities**: `log Z_V = |V| p + R_V` with
`‖R_V‖ ≤ ε C_d #∂V`. Under the hypotheses of `norm_sum_infiniteLocalClusterSum_sub_sum_tsum_le`
and translation invariance, `‖∑_{X ⊆ V} 𝐄(X) - |V| p‖ ≤ ε C_d #∂V`, `p = ∑_{X ∋ 0} |X|⁻¹ 𝐄(X)`;
with `indepPartitionFunction_eq_exp_sum_infiniteLocalClusterSum`, `Z_V = exp (|V| p + R_V)`. -/
theorem norm_sum_infiniteLocalClusterSum_sub_card_smul_le (hd : 1 ≤ d)
    (hw0 : ∀ X : Finset (Fin d → ℤ), ¬ ((addCayley (Set.range fun i : Fin d =>
      Pi.single i (1 : ℤ))).induce (X : Set (Fin d → ℤ))).Connected → w X = 0)
    (hw : ∀ X : Finset (Fin d → ℤ), ((addCayley (Set.range fun i : Fin d =>
      Pi.single i (1 : ℤ))).induce (X : Set (Fin d → ℤ))).Connected → ‖w X‖ ≤
        ε * Real.exp (-κ * (treeLength (⋃ n ∈ X, unitCube n) (unitCube '' X)).toReal))
    (hε : 0 ≤ ε) (hκ : 3 ^ d * (2 * Real.log (2 * d) + 2 * d + 2) ≤ κ)
    (hA : ε * (Real.exp (3 ^ d * (2 * Real.log (2 * d) + 2 * d + 2)) /
      (2 * d ^ 2 * (Real.exp 1 - 1))) ≤ 1) (hinv : ∀ (t : Fin d → ℤ) X, w (t +ᵥ X) = w X)
    (V : Finset (Fin d → ℤ)) :
    ‖∑ X ∈ V.powerset, infiniteLocalClusterSum (addCayley (Set.range fun i : Fin d =>
        Pi.single i (1 : ℤ))).overlapGraph id w X -
      (#V : ℝ) • ∑' X : {X : Finset (Fin d → ℤ) // (0 : Fin d → ℤ) ∈ X}, (#X.1 : ℝ)⁻¹ •
        infiniteLocalClusterSum (addCayley (Set.range fun i : Fin d =>
          Pi.single i (1 : ℤ))).overlapGraph id w X‖ ≤
      ε * (Real.exp (3 ^ d * (2 * Real.log (2 * d) + 2 * d + 2)) /
        (2 * d ^ 2 * (Real.exp 1 - 1))) *
        #((addCayley (Set.range fun i : Fin d => Pi.single i (1 : ℤ))).outerBoundary V) := by
  have h := norm_sum_infiniteLocalClusterSum_sub_sum_tsum_le hd hw0 hw hε hκ hA V
  simp_rw [Finset.tsum_inv_card_smul_of_vadd_invariant (infiniteLocalClusterSum_vadd hinv),
    sum_const, ← Nat.cast_smul_eq_nsmul ℝ] at h
  exact h

/-- **The gas of the domains of a finite volume, real activities**: under the hypotheses of
`indepPartitionFunction_eq_exp_sum_infiniteLocalClusterSum` for real activities `u`,
`log Z_Λ = ∑_{X ⊆ V} 𝐄(X)` (the local terms are real). -/
theorem log_indepPartitionFunction_eq_re_sum_infiniteLocalClusterSum (hd : 1 ≤ d)
    {u : Finset (Fin d → ℤ) → ℝ}
    (hu0 : ∀ X : Finset (Fin d → ℤ), ¬ ((addCayley (Set.range fun i : Fin d =>
      Pi.single i (1 : ℤ))).induce (X : Set (Fin d → ℤ))).Connected → u X = 0)
    (hu : ∀ X : Finset (Fin d → ℤ), ((addCayley (Set.range fun i : Fin d =>
      Pi.single i (1 : ℤ))).induce (X : Set (Fin d → ℤ))).Connected → |u X| ≤
        ε * Real.exp (-κ * (treeLength (⋃ n ∈ X, unitCube n) (unitCube '' X)).toReal))
    (hε : 0 ≤ ε) (hκ : 3 ^ d * (2 * Real.log (2 * d) + 2 * d + 2) ≤ κ)
    (hA : ε * (Real.exp (3 ^ d * (2 * Real.log (2 * d) + 2 * d + 2)) /
      (2 * d ^ 2 * (Real.exp 1 - 1))) ≤ 1) {V : Finset (Fin d → ℤ)}
    {Λ : Finset (Finset (Fin d → ℤ))} (hΛ : ∀ X, X ∈ Λ ↔ X ⊆ V ∧ ((addCayley (Set.range
      fun i : Fin d => Pi.single i (1 : ℤ))).induce (X : Set (Fin d → ℤ))).Connected) :
    Real.log (indepPartitionFunction
        (addCayley (Set.range fun i : Fin d => Pi.single i (1 : ℤ))).overlapGraph u Λ) =
      (∑ X ∈ V.powerset, infiniteLocalClusterSum (addCayley (Set.range
        fun i : Fin d => Pi.single i (1 : ℤ))).overlapGraph id (fun X => (u X : ℂ)) X).re := by
  have hZ := indepPartitionFunction_eq_exp_sum_infiniteLocalClusterSum
    (w := fun X => (u X : ℂ)) hd (fun X hX => by rw [hu0 X hX, Complex.ofReal_zero])
    (fun X hX => by rw [Complex.norm_real, Real.norm_eq_abs]; exact hu X hX) hε hκ hA hΛ
  set L := ∑ X ∈ V.powerset, infiniteLocalClusterSum (addCayley (Set.range
    fun i : Fin d => Pi.single i (1 : ℤ))).overlapGraph id (fun X => (u X : ℂ)) X with hL
  have hLim : L.im = 0 := by
    rw [hL, Complex.im_sum]
    exact sum_eq_zero fun X _ => infiniteLocalClusterSum_ofReal_im u X
  have hLre : L = (L.re : ℂ) := Complex.ext (by simp) (by simp [hLim])
  have hZ' : ((indepPartitionFunction (addCayley (Set.range fun i : Fin d =>
      Pi.single i (1 : ℤ))).overlapGraph u Λ : ℝ) : ℂ) = Complex.exp L := by
    rw [← hZ]
    exact map_indepPartitionFunction Complex.ofRealHom u Λ
  rw [hLre, ← Complex.ofReal_exp, Complex.ofReal_inj] at hZ'
  rw [hZ', Real.log_exp]

/-! ### The pressure -/

/-- **The pressure of Bałaban's gas on `ℤᵈ`**: for translation-invariant activities vanishing off
the domains and bounded by `ε e^{-κ d(X)}` on them, `κ ≥ κ_d` and `ε C_d ≤ 1`, along every van Hove
net of eventually nonempty finite volumes `V_i`,
`|V_i|⁻¹ ∑_{X ⊆ V_i} 𝐄(X) → p = ∑_{X ∋ 0} |X|⁻¹ 𝐄(X)`; with
`indepPartitionFunction_eq_exp_sum_infiniteLocalClusterSum`, `Z_{V_i} = exp (|V_i| (p + o(1)))`. -/
theorem tendsto_inv_card_smul_sum_infiniteLocalClusterSum (hd : 1 ≤ d)
    (hw0 : ∀ X : Finset (Fin d → ℤ), ¬ ((addCayley (Set.range fun i : Fin d =>
      Pi.single i (1 : ℤ))).induce (X : Set (Fin d → ℤ))).Connected → w X = 0)
    (hw : ∀ X : Finset (Fin d → ℤ), ((addCayley (Set.range fun i : Fin d =>
      Pi.single i (1 : ℤ))).induce (X : Set (Fin d → ℤ))).Connected → ‖w X‖ ≤
        ε * Real.exp (-κ * (treeLength (⋃ n ∈ X, unitCube n) (unitCube '' X)).toReal))
    (hε : 0 ≤ ε) (hκ : 3 ^ d * (2 * Real.log (2 * d) + 2 * d + 2) ≤ κ)
    (hA : ε * (Real.exp (3 ^ d * (2 * Real.log (2 * d) + 2 * d + 2)) /
      (2 * d ^ 2 * (Real.exp 1 - 1))) ≤ 1) (hinv : ∀ (t : Fin d → ℤ) X, w (t +ᵥ X) = w X)
    {ι : Type*} {l : Filter ι} {F : ι → Finset (Fin d → ℤ)} (hne : ∀ᶠ i in l, (F i).Nonempty)
    (hF : ∀ D : Finset (Fin d → ℤ),
      Tendsto (fun i => (#{x ∈ F i | ¬ x +ᵥ D ⊆ F i} : ℝ) / #(F i)) l (𝓝 0)) :
    Tendsto (fun i => (#(F i) : ℝ)⁻¹ • ∑ X ∈ (F i).powerset, infiniteLocalClusterSum
        (addCayley (Set.range fun i : Fin d => Pi.single i (1 : ℤ))).overlapGraph id w X) l
      (𝓝 (∑' X : {X : Finset (Fin d → ℤ) // (0 : Fin d → ℤ) ∈ X}, (#X.1 : ℝ)⁻¹ •
        infiniteLocalClusterSum (addCayley (Set.range fun i : Fin d =>
          Pi.single i (1 : ℤ))).overlapGraph id w X)) :=
  Finset.tendsto_inv_card_smul_sum_powerset _ (infiniteLocalClusterSum_empty_of_domains hw0)
    (infiniteLocalClusterSum_vadd hinv) (summable_norm_infiniteLocalClusterSum hd hw0 hw hε hκ hA 0)
    hne hF

/-- **The pressure of Bałaban's gas on `ℤᵈ` along Følner nets** (Mathlib's `IsAddFoelner` for
the counting measure): the statement of `tendsto_inv_card_smul_sum_infiniteLocalClusterSum`. -/
theorem tendsto_inv_card_smul_sum_infiniteLocalClusterSum_of_isAddFoelner (hd : 1 ≤ d)
    (hw0 : ∀ X : Finset (Fin d → ℤ), ¬ ((addCayley (Set.range fun i : Fin d =>
      Pi.single i (1 : ℤ))).induce (X : Set (Fin d → ℤ))).Connected → w X = 0)
    (hw : ∀ X : Finset (Fin d → ℤ), ((addCayley (Set.range fun i : Fin d =>
      Pi.single i (1 : ℤ))).induce (X : Set (Fin d → ℤ))).Connected → ‖w X‖ ≤
        ε * Real.exp (-κ * (treeLength (⋃ n ∈ X, unitCube n) (unitCube '' X)).toReal))
    (hε : 0 ≤ ε) (hκ : 3 ^ d * (2 * Real.log (2 * d) + 2 * d + 2) ≤ κ)
    (hA : ε * (Real.exp (3 ^ d * (2 * Real.log (2 * d) + 2 * d + 2)) /
      (2 * d ^ 2 * (Real.exp 1 - 1))) ≤ 1) (hinv : ∀ (t : Fin d → ℤ) X, w (t +ᵥ X) = w X)
    {ι : Type*} {l : Filter ι} {F : ι → Finset (Fin d → ℤ)}
    (hF : IsAddFoelner (Fin d → ℤ) (MeasureTheory.Measure.count : MeasureTheory.Measure (Fin d → ℤ))
      l fun i => (F i : Set (Fin d → ℤ))) :
    Tendsto (fun i => (#(F i) : ℝ)⁻¹ • ∑ X ∈ (F i).powerset, infiniteLocalClusterSum
        (addCayley (Set.range fun i : Fin d => Pi.single i (1 : ℤ))).overlapGraph id w X) l
      (𝓝 (∑' X : {X : Finset (Fin d → ℤ) // (0 : Fin d → ℤ) ∈ X}, (#X.1 : ℝ)⁻¹ •
        infiniteLocalClusterSum (addCayley (Set.range fun i : Fin d =>
          Pi.single i (1 : ℤ))).overlapGraph id w X)) :=
  Finset.tendsto_inv_card_smul_sum_powerset_of_isAddFoelner _
    (infiniteLocalClusterSum_empty_of_domains hw0) (infiniteLocalClusterSum_vadd hinv)
    (summable_norm_infiniteLocalClusterSum hd hw0 hw hε hκ hA 0) hF

/-- **The pressure of Bałaban's gas on `ℤᵈ` along boxes** all of whose sides tend to infinity: the
statement of `tendsto_inv_card_smul_sum_infiniteLocalClusterSum`. -/
theorem tendsto_inv_card_smul_sum_infiniteLocalClusterSum_Icc (hd : 1 ≤ d)
    (hw0 : ∀ X : Finset (Fin d → ℤ), ¬ ((addCayley (Set.range fun i : Fin d =>
      Pi.single i (1 : ℤ))).induce (X : Set (Fin d → ℤ))).Connected → w X = 0)
    (hw : ∀ X : Finset (Fin d → ℤ), ((addCayley (Set.range fun i : Fin d =>
      Pi.single i (1 : ℤ))).induce (X : Set (Fin d → ℤ))).Connected → ‖w X‖ ≤
        ε * Real.exp (-κ * (treeLength (⋃ n ∈ X, unitCube n) (unitCube '' X)).toReal))
    (hε : 0 ≤ ε) (hκ : 3 ^ d * (2 * Real.log (2 * d) + 2 * d + 2) ≤ κ)
    (hA : ε * (Real.exp (3 ^ d * (2 * Real.log (2 * d) + 2 * d + 2)) /
      (2 * d ^ 2 * (Real.exp 1 - 1))) ≤ 1) (hinv : ∀ (t : Fin d → ℤ) X, w (t +ᵥ X) = w X)
    {ι : Type*} {l : Filter ι} {m n : ι → Fin d → ℤ}
    (h : ∀ k, Tendsto (fun j => n j k - m j k) l atTop) :
    Tendsto (fun j => (#(Icc (m j) (n j)) : ℝ)⁻¹ • ∑ X ∈ (Icc (m j) (n j)).powerset,
        infiniteLocalClusterSum (addCayley (Set.range fun i : Fin d =>
          Pi.single i (1 : ℤ))).overlapGraph id w X) l
      (𝓝 (∑' X : {X : Finset (Fin d → ℤ) // (0 : Fin d → ℤ) ∈ X}, (#X.1 : ℝ)⁻¹ •
        infiniteLocalClusterSum (addCayley (Set.range fun i : Fin d =>
          Pi.single i (1 : ℤ))).overlapGraph id w X)) :=
  Finset.tendsto_inv_card_smul_sum_powerset_Icc h _ (infiniteLocalClusterSum_empty_of_domains hw0)
    (infiniteLocalClusterSum_vadd hinv) (summable_norm_infiniteLocalClusterSum hd hw0 hw hε hκ hA 0)

/-- **The pressure of Bałaban's gas on `ℤᵈ`, real activities**: for translation-invariant real
activities vanishing off the domains and bounded by `ε e^{-κ d(X)}` on them, `κ ≥ κ_d`,
`ε C_d ≤ 1`, and the gases `Λ_i` of the domains of a van Hove net of eventually nonempty volumes
`V_i`, `log Z_{Λ_i} / |V_i| → p = ∑_{X ∋ 0} |X|⁻¹ 𝐄(X)`. -/
theorem tendsto_log_indepPartitionFunction_div_card (hd : 1 ≤ d) {u : Finset (Fin d → ℤ) → ℝ}
    (hu0 : ∀ X : Finset (Fin d → ℤ), ¬ ((addCayley (Set.range fun i : Fin d =>
      Pi.single i (1 : ℤ))).induce (X : Set (Fin d → ℤ))).Connected → u X = 0)
    (hu : ∀ X : Finset (Fin d → ℤ), ((addCayley (Set.range fun i : Fin d =>
      Pi.single i (1 : ℤ))).induce (X : Set (Fin d → ℤ))).Connected → |u X| ≤
        ε * Real.exp (-κ * (treeLength (⋃ n ∈ X, unitCube n) (unitCube '' X)).toReal))
    (hε : 0 ≤ ε) (hκ : 3 ^ d * (2 * Real.log (2 * d) + 2 * d + 2) ≤ κ)
    (hA : ε * (Real.exp (3 ^ d * (2 * Real.log (2 * d) + 2 * d + 2)) /
      (2 * d ^ 2 * (Real.exp 1 - 1))) ≤ 1) (hinv : ∀ (t : Fin d → ℤ) X, u (t +ᵥ X) = u X)
    {ι : Type*} {l : Filter ι} {F : ι → Finset (Fin d → ℤ)} {Λ : ι → Finset (Finset (Fin d → ℤ))}
    (hΛ : ∀ i X, X ∈ Λ i ↔ X ⊆ F i ∧ ((addCayley (Set.range
      fun i : Fin d => Pi.single i (1 : ℤ))).induce (X : Set (Fin d → ℤ))).Connected)
    (hne : ∀ᶠ i in l, (F i).Nonempty)
    (hF : ∀ D : Finset (Fin d → ℤ),
      Tendsto (fun i => (#{x ∈ F i | ¬ x +ᵥ D ⊆ F i} : ℝ) / #(F i)) l (𝓝 0)) :
    Tendsto (fun i => Real.log ((addCayley (Set.range fun i : Fin d =>
        Pi.single i (1 : ℤ))).overlapGraph.indepPartitionFunction u (Λ i)) / #(F i)) l
      (𝓝 (∑' X : {X : Finset (Fin d → ℤ) // (0 : Fin d → ℤ) ∈ X}, (#X.1 : ℝ)⁻¹ •
        infiniteLocalClusterSum (addCayley (Set.range fun i : Fin d =>
          Pi.single i (1 : ℤ))).overlapGraph id (fun X => (u X : ℂ)) X).re) := by
  have h := tendsto_inv_card_smul_sum_infiniteLocalClusterSum (w := fun X => (u X : ℂ)) hd
    (fun X hX => by rw [hu0 X hX, Complex.ofReal_zero])
    (fun X hX => by rw [Complex.norm_real, Real.norm_eq_abs]; exact hu X hX) hε hκ hA
    (fun t X => by rw [hinv]) hne hF
  refine ((Complex.continuous_re.tendsto _).comp h).congr fun i => ?_
  rw [Function.comp_apply, Complex.smul_re, smul_eq_mul, div_eq_inv_mul,
    log_indepPartitionFunction_eq_re_sum_infiniteLocalClusterSum hd hu0 hu hε hκ hA (hΛ i)]

end InfiniteVolume

/-! ### The torus and `ℤᵈ` agree on small polymers -/

section Torus

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {N : ℕ}

omit [DecidableEq ι] in
theorem two_le_of_two_mul_treeLength_add_one_le {X : Finset (ι → ℤ)}
    (hN : 2 * (treeLength (⋃ n ∈ X, unitCube n) (unitCube '' X) + 1) ≤ N) : 2 ≤ N := by
  have h : (2 : ℝ≥0∞) ≤ N := (le_mul_of_one_le_right' le_add_self).trans hN
  exact_mod_cast h

omit [DecidableEq ι] in
/-- The coordinates of a set of cubes `X` with `2 (d(X) + 1) ≤ N` spread by at most `N / 2`
([CA] I (g2)). -/
theorem two_mul_abs_sub_le_of_two_mul_treeLength_add_one_le {X : Finset (ι → ℤ)}
    (hN : 2 * (treeLength (⋃ n ∈ X, unitCube n) (unitCube '' X) + 1) ≤ N) {y z : ι → ℤ}
    (hy : y ∈ X) (hz : z ∈ X) (i : ι) : 2 * |y i - z i| ≤ N := by
  have h := ofReal_abs_sub_le_treeLength_add_one (⋃ n ∈ X, unitCube n) hy hz i
  have h1 : ENNReal.ofReal (2 * |(y i : ℝ) - z i|) ≤ N := by
    rw [ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat]
    calc 2 * ENNReal.ofReal |(y i : ℝ) - z i|
        ≤ 2 * (treeLength (⋃ n ∈ X, unitCube n) (unitCube '' X) + 1) := by gcongr
      _ ≤ N := hN
  rw [← ENNReal.ofReal_natCast, ENNReal.ofReal_le_ofReal_iff (Nat.cast_nonneg _)] at h1
  have h2 : ((2 * |y i - z i| : ℤ) : ℝ) ≤ ((N : ℤ) : ℝ) := by push_cast; exact h1
  exact_mod_cast h2

omit [Fintype ι] [DecidableEq ι] in
/-- **Reduction mod `N` is injective on a set of coordinate spread at most `N / 2`.** -/
theorem injOn_intCast_of_two_mul_abs_sub_le {s : Set (ι → ℤ)} (hN : 2 ≤ N)
    (hs : ∀ y ∈ s, ∀ z ∈ s, ∀ i, 2 * |y i - z i| ≤ N) :
    Set.InjOn (fun (n : ι → ℤ) (i : ι) => (n i : ZMod N)) s := by
  intro y hy z hz h
  funext i
  have hdvd : (N : ℤ) ∣ z i - y i :=
    (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 (congrFun h i)
  have hb := abs_le.1 (show |2 * (z i - y i)| ≤ N by rw [abs_mul, abs_two]; exact hs z hz y hy i)
  have := Int.eq_zero_of_abs_lt_dvd hdvd (abs_lt.2 ⟨by omega, by omega⟩)
  omega

omit [Fintype ι] in
/-- A step `π(z) - π(y) = eₗ` of the torus between the reductions of two points of a set of
coordinate spread at most `N / 2` is a step of `ℤ^ι` (possibly `-eₗ`, when `N = 2`). -/
theorem addCayley_adj_of_neg_add_intCast_eq_single {s : Set (ι → ℤ)} (hN : 2 ≤ N)
    (hs : ∀ y ∈ s, ∀ z ∈ s, ∀ i, 2 * |y i - z i| ≤ N) {y z : ι → ℤ} (hy : y ∈ s) (hz : z ∈ s)
    {l : ι} (hl : -(fun i => (y i : ZMod N)) + (fun i => (z i : ZMod N)) = Pi.single l 1) :
    (addCayley (Set.range fun i : ι => Pi.single i (1 : ℤ))).Adj y z := by
  have hoff : ∀ i, i ≠ l → z i = y i := by
    intro i hi
    have h1 := congrFun hl i
    simp only [Pi.add_apply, Pi.neg_apply, Pi.single_eq_of_ne hi] at h1
    have hdvd : (N : ℤ) ∣ z i - y i :=
      (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 (neg_add_eq_zero.1 h1)
    have hb := abs_le.1 (show |2 * (z i - y i)| ≤ N by rw [abs_mul, abs_two]; exact hs z hz y hy i)
    have := Int.eq_zero_of_abs_lt_dvd hdvd (abs_lt.2 ⟨by omega, by omega⟩)
    omega
  have hzl : z l = y l + 1 ∨ z l = y l - 1 := by
    have h1 := congrFun hl l
    simp only [Pi.add_apply, Pi.neg_apply, Pi.single_eq_same] at h1
    have h2 : ((y l + 1 : ℤ) : ZMod N) = ((z l : ℤ) : ZMod N) := by
      push_cast
      linear_combination -h1
    have hdvd : (N : ℤ) ∣ z l - (y l + 1) := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 h2
    have hb := abs_le.1 (show |2 * (z l - y l)| ≤ N by rw [abs_mul, abs_two]; exact hs z hz y hy l)
    by_cases hu : -(N : ℤ) < z l - (y l + 1) ∧ z l - (y l + 1) < N
    · have := Int.eq_zero_of_abs_lt_dvd hdvd (abs_lt.2 hu)
      omega
    · omega
  rw [addCayley_adj_iff_neg_add_mem]
  refine ⟨fun h => ?_, ?_⟩
  · have := congrFun h l
    omega
  rcases hzl with hzl | hzl
  · refine Or.inl ⟨l, funext fun i => ?_⟩
    by_cases hi : i = l
    · subst hi
      simp only [Pi.single_eq_same, Pi.add_apply, Pi.neg_apply]
      omega
    · simp only [Pi.single_eq_of_ne hi, Pi.add_apply, Pi.neg_apply, hoff i hi]
      omega
  · refine Or.inr ⟨l, funext fun i => ?_⟩
    by_cases hi : i = l
    · subst hi
      simp only [Pi.single_eq_same, Pi.neg_apply, Pi.add_apply]
      omega
    · simp only [Pi.single_eq_of_ne hi, Pi.neg_apply, Pi.add_apply, hoff i hi]
      omega

omit [Fintype ι] in
/-- **Reduction mod `N` is an isomorphism of wall graphs on a set of coordinate spread at most
`N / 2`.** -/
theorem addCayley_adj_intCast_iff {s : Set (ι → ℤ)} (hN : 2 ≤ N)
    (hs : ∀ y ∈ s, ∀ z ∈ s, ∀ i, 2 * |y i - z i| ≤ N) {y z : ι → ℤ} (hy : y ∈ s) (hz : z ∈ s) :
    (addCayley (Set.range fun i : ι => Pi.single i (1 : ZMod N))).Adj
        (fun i => (y i : ZMod N)) (fun i => (z i : ZMod N)) ↔
      (addCayley (Set.range fun i : ι => Pi.single i (1 : ℤ))).Adj y z := by
  have hπ : -(fun i => (y i : ZMod N)) + (fun i => (z i : ZMod N)) =
      fun i => (((-y + z) i : ℤ) : ZMod N) := by
    funext i
    simp
  constructor
  · intro h
    obtain ⟨-, hmem⟩ := (addCayley_adj_iff_neg_add_mem _).1 h
    rcases hmem with ⟨l, hl⟩ | ⟨l, hl⟩
    · exact addCayley_adj_of_neg_add_intCast_eq_single hN hs hy hz hl.symm
    · refine (addCayley_adj_of_neg_add_intCast_eq_single hN hs hz hy (l := l) ?_).symm
      have hl' : (Pi.single l (1 : ZMod N) : ι → ZMod N) =
          -(-(fun i => (y i : ZMod N)) + fun i => (z i : ZMod N)) := hl
      rw [hl']
      abel
  · intro h
    obtain ⟨hne, hmem⟩ := (addCayley_adj_iff_neg_add_mem _).1 h
    refine (addCayley_adj_iff_neg_add_mem _).2
      ⟨fun h' => hne (injOn_intCast_of_two_mul_abs_sub_le hN hs hz hy h'), ?_⟩
    rw [hπ]
    rcases hmem with ⟨l, hl⟩ | ⟨l, hl⟩
    · exact Or.inl ⟨l, by rw [← hl, intCast_single_one]⟩
    · refine Or.inr ⟨l, ?_⟩
      have hl' : (Pi.single l (1 : ℤ) : ι → ℤ) = -(-y + z) := hl
      change (Pi.single l (1 : ZMod N) : ι → ZMod N) = _
      rw [← intCast_single_one (N := N) l, hl']
      funext i
      simp

/-- **Torus agreement of the local terms** ([CA] I (g3) for the cluster expansion). If a set `X`
of cubes of `ℤᵈ` has `2 (d(X) + 1) ≤ N` and the torus activities of the reductions mod `N` of the
subsets of `X` are those of `ℤᵈ`, then the infinite-volume local term of the gas of `(ℤ/N)ᵈ` at
the reduction of `X` is the infinite-volume local term `𝐄(X)` of `ℤᵈ`. By
`torusTreeLength_eq_of_two_mul_le` the torus size of the reduction is `d(X)`. -/
theorem infiniteLocalClusterSum_torus_image_eq {d : ℕ} {X : Finset (Fin d → ℤ)}
    (hN : 2 * (treeLength (⋃ n ∈ X, unitCube n) (unitCube '' X) + 1) ≤ N)
    {w : Finset (Fin d → ℤ) → ℂ} {w' : Finset (Fin d → ZMod N) → ℂ}
    (hw : ∀ Z ⊆ X, w' (Z.image fun n i => (n i : ZMod N)) = w Z) :
    infiniteLocalClusterSum (addCayley (Set.range fun i : Fin d =>
        Pi.single i (1 : ZMod N))).overlapGraph id w' (X.image fun n i => (n i : ZMod N)) =
      infiniteLocalClusterSum (addCayley (Set.range fun i : Fin d =>
        Pi.single i (1 : ℤ))).overlapGraph id w X := by
  have hs : ∀ y ∈ (X : Set (Fin d → ℤ)), ∀ z ∈ (X : Set (Fin d → ℤ)), ∀ i, 2 * |y i - z i| ≤ N :=
    fun y hy z hz i => two_mul_abs_sub_le_of_two_mul_treeLength_add_one_le hN hy hz i
  have hN2 := two_le_of_two_mul_treeLength_add_one_le hN
  have hinj := injOn_intCast_of_two_mul_abs_sub_le hN2 hs
  rw [infiniteLocalClusterSum_eq_localClusterSum (supp := id) (Λ := X.powerset)
      fun Z hZ _ => mem_powerset.2 hZ,
    infiniteLocalClusterSum_eq_localClusterSum (supp := id)
      (Λ := (X.image fun n i => (n i : ZMod N)).powerset) fun Z hZ _ => mem_powerset.2 hZ,
    powerset_image]
  refine localClusterSum_image
    (f := fun Z : Finset (Fin d → ℤ) => Z.image fun (n : Fin d → ℤ) i => (n i : ZMod N))
    (fun A hA B hB h => ?_) (fun A hA B hB => ?_) (hinj.mono ?_) (fun _ _ => rfl)
    fun A hA => hw A (mem_powerset.1 hA)
  · rw [← coe_inj] at h ⊢
    rw [coe_image, coe_image] at h
    exact (hinj.image_eq_image_iff (coe_subset.2 (mem_powerset.1 hA))
      (coe_subset.2 (mem_powerset.1 hB))).1 h
  · exact overlapGraph_adj_image_iff hinj
      (fun y hy z hz => addCayley_adj_intCast_iff hN2 hs hy hz)
      (coe_subset.2 (mem_powerset.1 hA)) (coe_subset.2 (mem_powerset.1 hB))
  · exact coe_subset.2 (union_subset subset_rfl (biUnion_subset.2 fun Z hZ => mem_powerset.1 hZ))

/-- **The torus gas reproduces `𝐄(X)` on small polymers**: under the hypotheses of
`infiniteLocalClusterSum_torus_image_eq`, for every finite family `Λ` of torus polymers containing
the active polymers inside the reduction of `X` (e.g. all domains of `(ℤ/N)ᵈ`), the local term of
`Λ` at the reduction of `X` is `𝐄(X)`. -/
theorem localClusterSum_torus_eq_infiniteLocalClusterSum {d : ℕ} {X : Finset (Fin d → ℤ)}
    (hN : 2 * (treeLength (⋃ n ∈ X, unitCube n) (unitCube '' X) + 1) ≤ N)
    {w : Finset (Fin d → ℤ) → ℂ} {w' : Finset (Fin d → ZMod N) → ℂ}
    (hw : ∀ Z ⊆ X, w' (Z.image fun n i => (n i : ZMod N)) = w Z)
    {Λ : Finset (Finset (Fin d → ZMod N))}
    (hΛ : ∀ Z ⊆ X.image fun n i => (n i : ZMod N), w' Z ≠ 0 → Z ∈ Λ) :
    localClusterSum (addCayley (Set.range fun i : Fin d =>
        Pi.single i (1 : ZMod N))).overlapGraph id w' Λ (X.image fun n i => (n i : ZMod N)) =
      infiniteLocalClusterSum (addCayley (Set.range fun i : Fin d =>
        Pi.single i (1 : ℤ))).overlapGraph id w X := by
  rw [← infiniteLocalClusterSum_eq_localClusterSum (supp := id) hΛ,
    infiniteLocalClusterSum_torus_image_eq hN hw]

end Torus

end EuclideanSpace
