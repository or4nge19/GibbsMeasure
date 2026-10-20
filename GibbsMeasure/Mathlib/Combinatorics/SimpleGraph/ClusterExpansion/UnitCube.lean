/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.InnerProductSpace.TreeLength.Torus
public import GibbsMeasure.Mathlib.Combinatorics.SimpleGraph.ClusterExpansion.Animal

/-!
# Bałaban's polymer gas of localization domains

A localization domain at scale `j` (Bałaban, CMP 109 p. 257) is a finite union of cubes of side
`M` connected through common walls. In units of `M` it is a finite set `X` of unit cubes of `ℤᵈ`
(`EuclideanSpace.unitCube`), or of the discrete torus `(ℤ/N)ᵈ`, connected in the wall graph
`addCayley (range fun i => Pi.single i 1)`, and its linear size is
`d(X) = treeLength (⋃ X) {cubes of X}` (on the torus `torusTreeLength N X`). Two domains are
incompatible when their intersection contains a cube or a wall (CMP 116 (2.11)). A wall is
transcribed as the edge of the wall graph joining the two cubes it separates; with this
transcription, sharing a cube or a wall is adjacency in `SimpleGraph.overlapGraph` of the wall
graph (`SimpleGraph.overlapGraph_adj_iff_not_disjoint_starFinset`: the stars, cubes together with
their walls, overlap).

For a finite family `Λ` of domains and activities `H : Finset (Fin d → ℤ) → ℂ` with
`‖H Z‖ ≤ ε e^{-κ d(Z)}` on `Λ`, the local terms of CMP 116 (2.13),

`𝐄(X) = ∑ₙ (n!)⁻¹ ∑_{(Z₁, …, Zₙ) ∈ Λⁿ, ⋃ Zᵢ = X} ρᵀ(Z₁, …, Zₙ) H(Z₁) ⋯ H(Zₙ)`

(`SimpleGraph.localClusterSum id H Λ X` for the overlap graph; tuples with repetitions,
`ρᵀ = SimpleGraph.clusterCoeff`), satisfy, with

`κ_d = 3ᵈ (2 log 2d + 2d + 2)`, `C_d = e^{κ_d} / (2 d² (e - 1))`,

* `EuclideanSpace.indepPartitionFunction_eq_exp_sum_localClusterSum`: if `κ ≥ κ_d` and
  `ε C_d ≤ 1`, `Z_Λ = exp (∑_X 𝐄(X))` (CMP 116 (2.11)–(2.13));
* `EuclideanSpace.sum_norm_localClusterSum_mul_exp_treeLength_le`: if `κ ≥ κ' + κ_d` and
  `ε C_d e^{κ' √(d + 3)} ≤ 1`, `∑_{X ∋ x} ‖𝐄(X)‖ e^{κ' d(X)} ≤ ε C_d` (CMP 116 (2.39)–(2.40));
* `EuclideanSpace.norm_localClusterSum_le_treeLength`: under the same conditions
  `‖𝐄(X)‖ ≤ ε C_d e^{-κ' d(X)}` (CMP 116 (2.41));

and the same three on every torus `(ℤ/N)ᵈ`, with no condition on `N`
(`EuclideanSpace.indepPartitionFunction_eq_exp_sum_localClusterSum_torus`,
`EuclideanSpace.sum_norm_localClusterSum_mul_exp_torusTreeLength_le`,
`EuclideanSpace.norm_localClusterSum_le_torusTreeLength`). Both are instances of the statements for
any size on the wall graph of `Fin d → R` obeying the volume bound `#X ≤ 3ᵈ (size X + 1)` and the
composition inequality with `√(d + 3)` (`SimpleGraph.indepPartitionFunction_addCayley_eq_exp_sum`,
`SimpleGraph.sum_norm_localClusterSum_addCayley_mul_exp_le`). The activities are data; the bound
on them is the hypothesis. That Bałaban's activities satisfy it is not proved here.

## Constants

Bałaban passes from `|H(Z)| ≤ C₃ ε₁ e^{-(1 - 8δ) L κ d(Z) / 2}` (CMP 116 (2.38)) to
`|𝐄(X)| ≤ O(1) C₃ ε₁ e^{-(1 - 10δ) L κ d(X) / 2}` (2.41) by "the considerations of" Cammarota, for
`κ` large and `ε₁` small, without constants. Here the input rate `κ` and the output rate `κ'`
differ by at least `κ_d`, which depends only on `d` (for Bałaban's rates, input
`(1 - 8δ) L κ / 2` and output `(1 - 10δ) L κ / 2`, this is `δ L κ ≥ κ_d`); the `O(1)` is `C_d`;
and the smallness is the explicit inequality `ε C_d e^{√(d + 3) κ'} ≤ 1`, in place of [CA] II
Definition 5.2 (d3) ("the activity `α₆⁻¹ C₃ ε₁ e^{5ρ₉}` is small enough for the Kotecký–Preiss
criterion"). The merge cost per polymer of the composition inequality (2.27) is `e^{√(d + 3) κ'}`
rather than `e^{5ρ}`: `√(d + 3)` is the diameter of two cubes sharing a wall, and Bałaban's `5` is
admissible for `d ≤ 22`. The factor `α₆⁻¹` of [CA] II (d2) belongs to the input constant `ε`.

## Proof

`SimpleGraph.sum_norm_localClusterSum_overlapGraph_mul_exp_le` and its corollaries for the wall
graph (degree `2d`), with the volume bound `#X ≤ 3ᵈ (d(X) + 1)`
(`EuclideanSpace.card_le_three_pow_mul_toReal_treeLength_add_one`, CMP 116 (1.28) corrected), and
the composition inequality with `c₃ = √(d + 3)`
(`EuclideanSpace.treeLength_biUnion_add_le_of_cubes`, CMP 116 (2.27)), here in real numbers
(`EuclideanSpace.toReal_treeLength_biUnion_add_le_of_cubes`; on the torus
`EuclideanSpace.card_le_three_pow_mul_toReal_torusTreeLength_add_one`,
`EuclideanSpace.toReal_torusTreeLength_biUnion_add_le`). The constants are
`κ₀ + (Δ + 1) c = 3ᵈ (2 log 2d + 1) + (2d + 1) 3ᵈ = κ_d` and
`2 K₀ e^{(Δ + 1) c} = 2 e^{3ᵈ (2 log 2d + 1)} e^{(2d + 1) 3ᵈ} / ((2d)² (e - 1)) = C_d`.
-/

@[expose] public section

noncomputable section

open Finset Set SimpleGraph
open scoped ENNReal

namespace ENNReal

/-- An `ℝ≥0∞`-valued composition inequality between finite quantities, in real numbers. -/
theorem toReal_add_le_sum_toReal_add {β : Type*} {D : Finset β} {f : β → ℝ≥0∞} {x : ℝ≥0∞}
    {a : ℝ} (ha : 0 ≤ a) (hx : x ≠ ⊤) (hf : ∀ Y ∈ D, f Y ≠ ⊤)
    (h : x + ENNReal.ofReal a ≤ ∑ Y ∈ D, (f Y + ENNReal.ofReal a)) :
    x.toReal + a ≤ ∑ Y ∈ D, ((f Y).toReal + a) := by
  have hfin : ∑ Y ∈ D, (f Y + ENNReal.ofReal a) ≠ ⊤ :=
    ENNReal.sum_ne_top.2 fun Y hY => ENNReal.add_ne_top.2 ⟨hf Y hY, ENNReal.ofReal_ne_top⟩
  have h' := ENNReal.toReal_mono hfin h
  rwa [ENNReal.toReal_add hx ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal ha,
    ENNReal.toReal_sum fun Y hY => ENNReal.add_ne_top.2 ⟨hf Y hY, ENNReal.ofReal_ne_top⟩,
    sum_congr rfl fun Y hY => by
      rw [ENNReal.toReal_add (hf Y hY) ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal ha]] at h'

end ENNReal

namespace SimpleGraph

/-- The constants of Bałaban's polymer gas: `2 K₀ e^{(Δ + 1) c} = C_d` for `Δ = 2d`, `c = 3ᵈ`. -/
theorem two_mul_exp_div_mul_exp_eq {d : ℕ} (hd : 1 ≤ d) :
    2 * (Real.exp (3 ^ d * (2 * Real.log ((2 * d : ℕ) : ℝ) + 1)) /
        (((2 * d : ℕ) : ℝ) ^ 2 * (Real.exp 1 - 1))) * Real.exp ((((2 * d : ℕ) : ℝ) + 1) * 3 ^ d) =
      Real.exp (3 ^ d * (2 * Real.log (2 * d) + 2 * d + 2)) / (2 * d ^ 2 * (Real.exp 1 - 1)) := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have he : 0 < Real.exp 1 - 1 := by linarith [Real.add_one_lt_exp (one_ne_zero (α := ℝ))]
  push_cast
  rw [mul_div_assoc', div_mul_eq_mul_div, mul_assoc 2, ← Real.exp_add]
  have e : 3 ^ d * (2 * Real.log (2 * d) + 1) + (2 * d + 1) * 3 ^ d =
      3 ^ d * (2 * Real.log (2 * d) + 2 * d + 2) := by ring
  rw [e]
  field_simp

/-! ### The polymer gas of the wall graph, for a size with Bałaban's two inequalities -/

section WallGraph

variable {d : ℕ} {R : Type*} [Ring R] [DecidableEq R] {size : Finset (Fin d → R) → ℝ}
  {Λ : Finset (Finset (Fin d → R))} {ε κ κ' : ℝ} {w : Finset (Fin d → R) → ℂ}

/-- The cluster expansion of the polymer gas of wall-connected sets of `Fin d → R` with a size
obeying the volume bound `#X ≤ 3ᵈ (size X + 1)`: `Z_Λ = exp (∑_X 𝐄(X))` when `κ ≥ κ_d` and
`ε C_d ≤ 1`. -/
theorem indepPartitionFunction_addCayley_eq_exp_sum (hd : 1 ≤ d) (hsize₀ : ∀ S, 0 ≤ size S)
    (hΛ : ∀ X ∈ Λ, ((addCayley (Set.range fun i : Fin d => Pi.single i (1 : R))).induce
      (X : Set (Fin d → R))).Connected)
    (hvol : ∀ X ∈ Λ, (#X : ℝ) ≤ 3 ^ d * (size X + 1)) (hε : 0 ≤ ε)
    (hκ : 3 ^ d * (2 * Real.log (2 * d) + 2 * d + 2) ≤ κ)
    (hA : ε * (Real.exp (3 ^ d * (2 * Real.log (2 * d) + 2 * d + 2)) /
      (2 * d ^ 2 * (Real.exp 1 - 1))) ≤ 1)
    (hw : ∀ X ∈ Λ, ‖w X‖ ≤ ε * Real.exp (-κ * size X)) :
    (addCayley (Set.range fun i : Fin d => Pi.single i (1 : R))).overlapGraph.indepPartitionFunction
        w Λ =
      Complex.exp (∑ X ∈ (Λ.biUnion id).powerset,
        (addCayley (Set.range fun i : Fin d => Pi.single i (1 : R))).overlapGraph.localClusterSum
          id w Λ X) := by
  have hΔ := fun v : Fin d → R =>
    (degree_addCayley_range_single_le v).trans_eq (by rw [Fintype.card_fin])
  have hκ' : 3 ^ d * (2 * Real.log ((2 * d : ℕ) : ℝ) + 1) + (((2 * d : ℕ) : ℝ) + 1) * 3 ^ d ≤
      κ := by
    push_cast
    linarith
  have hA' : ε * (2 * (Real.exp (3 ^ d * (2 * Real.log ((2 * d : ℕ) : ℝ) + 1)) /
      (((2 * d : ℕ) : ℝ) ^ 2 * (Real.exp 1 - 1)))) * Real.exp ((((2 * d : ℕ) : ℝ) + 1) * 3 ^ d) ≤
      1 := by
    rwa [mul_assoc, two_mul_exp_div_mul_exp_eq hd]
  rw [indepPartitionFunction_overlapGraph_eq_exp (by omega) hΔ hsize₀ hΛ hvol hε hκ' hA' hw,
    tsum_clusterTerm_overlapGraph_eq_sum_localClusterSum (by omega) hΔ hsize₀ hΛ hvol hε hκ' hA'
      hw]

/-- The localized cluster expansion of the polymer gas of wall-connected sets of `Fin d → R`
with a size obeying the volume bound `#X ≤ 3ᵈ (size X + 1)` and the composition inequality
`size (⋃ D) + √(d + 3) ≤ ∑_{Y ∈ D} (size Y + √(d + 3))`: if `κ ≥ κ' + κ_d` and
`ε C_d e^{κ' √(d + 3)} ≤ 1`, then `∑_{X ∋ x} ‖𝐄(X)‖ e^{κ' size X} ≤ ε C_d` and
`‖𝐄(X)‖ ≤ ε C_d e^{-κ' size X}`. -/
theorem sum_norm_localClusterSum_addCayley_mul_exp_le (hd : 1 ≤ d) (hsize₀ : ∀ S, 0 ≤ size S)
    (hΛ : ∀ X ∈ Λ, ((addCayley (Set.range fun i : Fin d => Pi.single i (1 : R))).induce
      (X : Set (Fin d → R))).Connected)
    (hvol : ∀ X ∈ Λ, (#X : ℝ) ≤ 3 ^ d * (size X + 1))
    (hcomp : ∀ D ⊆ Λ, ((addCayley (Set.range fun i : Fin d => Pi.single i (1 : R))).induce
      ((D.biUnion id : Finset (Fin d → R)) : Set (Fin d → R))).Connected →
      size (D.biUnion id) + √(d + 3) ≤ ∑ Y ∈ D, (size Y + √(d + 3)))
    (hε : 0 ≤ ε) (hκ' : 0 ≤ κ') (hκ : κ' + 3 ^ d * (2 * Real.log (2 * d) + 2 * d + 2) ≤ κ)
    (hA : ε * (Real.exp (3 ^ d * (2 * Real.log (2 * d) + 2 * d + 2)) /
      (2 * d ^ 2 * (Real.exp 1 - 1))) * Real.exp (κ' * √(d + 3)) ≤ 1)
    (hw : ∀ X ∈ Λ, ‖w X‖ ≤ ε * Real.exp (-κ * size X)) :
    (∀ x : Fin d → R, ∑ X ∈ (Λ.biUnion id).powerset with x ∈ X,
        ‖(addCayley (Set.range fun i : Fin d => Pi.single i (1 : R))).overlapGraph.localClusterSum
          id w Λ X‖ * Real.exp (κ' * size X) ≤
      ε * (Real.exp (3 ^ d * (2 * Real.log (2 * d) + 2 * d + 2)) /
        (2 * d ^ 2 * (Real.exp 1 - 1)))) ∧
    ∀ X : Finset (Fin d → R),
      ‖(addCayley (Set.range fun i : Fin d => Pi.single i (1 : R))).overlapGraph.localClusterSum
          id w Λ X‖ ≤
        ε * (Real.exp (3 ^ d * (2 * Real.log (2 * d) + 2 * d + 2)) /
          (2 * d ^ 2 * (Real.exp 1 - 1))) * Real.exp (-κ' * size X) := by
  have hΔ := fun v : Fin d → R =>
    (degree_addCayley_range_single_le v).trans_eq (by rw [Fintype.card_fin])
  have hκ'' : κ' + 3 ^ d * (2 * Real.log ((2 * d : ℕ) : ℝ) + 1) +
      (((2 * d : ℕ) : ℝ) + 1) * 3 ^ d ≤ κ := by
    push_cast
    linarith
  have hA' : ε * (2 * (Real.exp (3 ^ d * (2 * Real.log ((2 * d : ℕ) : ℝ) + 1)) /
      (((2 * d : ℕ) : ℝ) ^ 2 * (Real.exp 1 - 1)))) *
        Real.exp ((((2 * d : ℕ) : ℝ) + 1) * 3 ^ d + κ' * √(d + 3)) ≤ 1 := by
    rwa [Real.exp_add, ← mul_assoc, mul_assoc ε, two_mul_exp_div_mul_exp_eq hd]
  refine ⟨fun x => ?_, fun X => ?_⟩
  · have h := sum_norm_localClusterSum_overlapGraph_mul_exp_le (by omega) hΔ hsize₀ hΛ hvol hcomp
      hε hκ' (Real.sqrt_nonneg _) hκ'' hA' hw x
    rwa [mul_assoc, two_mul_exp_div_mul_exp_eq hd] at h
  · have h := norm_localClusterSum_overlapGraph_le (by omega) hΔ hsize₀ hΛ hvol hcomp hε hκ'
      (Real.sqrt_nonneg _) hκ'' hA' hw X
    rwa [mul_assoc ε, two_mul_exp_div_mul_exp_eq hd] at h

end WallGraph

end SimpleGraph

namespace EuclideanSpace

/-! ### Composition in real numbers -/

section Composition

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Composition of linear sizes, in real numbers** (CMP 116 (2.27)): for wall-connected sets
`Y ∈ D` of cubes of `ℤ^ι` with wall-connected union,
`d(⋃ D) + √(d + 3) ≤ ∑_{Y ∈ D} (d(Y) + √(d + 3))`, `d = #ι`. -/
theorem toReal_treeLength_biUnion_add_le_of_cubes {D : Finset (Finset (ι → ℤ))}
    (hD₀ : ∀ Y ∈ D, ((addCayley (Set.range fun i : ι => Pi.single i (1 : ℤ))).induce
      (Y : Set (ι → ℤ))).Connected)
    (hD : ((addCayley (Set.range fun i : ι => Pi.single i (1 : ℤ))).induce
      (D.biUnion id : Set (ι → ℤ))).Connected) :
    (treeLength (⋃ n ∈ D.biUnion id, unitCube n) (unitCube '' ↑(D.biUnion id))).toReal +
        √(Fintype.card ι + 3) ≤
      ∑ Y ∈ D, ((treeLength (⋃ n ∈ Y, unitCube n) (unitCube '' Y)).toReal +
        √(Fintype.card ι + 3)) := by
  have hfin : ∀ {X : Finset (ι → ℤ)}, ((addCayley (Set.range fun i : ι =>
      Pi.single i (1 : ℤ))).induce (X : Set (ι → ℤ))).Connected →
      treeLength (⋃ n ∈ X, unitCube n) (unitCube '' X) ≠ ⊤ := fun hX =>
    ne_top_of_le_ne_top (ENNReal.natCast_ne_top _)
      (le_self_add.trans (treeLength_add_one_le_card hX))
  exact ENNReal.toReal_add_le_sum_toReal_add (Real.sqrt_nonneg _) (hfin hD)
    (fun Y hY => hfin (hD₀ Y hY))
    (treeLength_biUnion_add_le_of_cubes (fun Y hY => by
      obtain ⟨⟨y, hy⟩⟩ := (hD₀ Y hY).nonempty
      exact ⟨y, hy⟩) hD le_rfl)

/-- **Composition of linear sizes on the torus, in real numbers** (CMP 116 (2.27)), for every
`N`. -/
theorem toReal_torusTreeLength_biUnion_add_le {N : ℕ} {D : Finset (Finset (ι → ZMod N))}
    (hD₀ : ∀ Y ∈ D, ((addCayley (Set.range fun i : ι => Pi.single i (1 : ZMod N))).induce
      (Y : Set (ι → ZMod N))).Connected)
    (hD : ((addCayley (Set.range fun i : ι => Pi.single i (1 : ZMod N))).induce
      (D.biUnion id : Set (ι → ZMod N))).Connected) :
    (torusTreeLength N (D.biUnion id)).toReal + √(Fintype.card ι + 3) ≤
      ∑ Y ∈ D, ((torusTreeLength N Y).toReal + √(Fintype.card ι + 3)) := by
  have hfin : ∀ {X : Finset (ι → ZMod N)}, ((addCayley (Set.range fun i : ι =>
      Pi.single i (1 : ZMod N))).induce (X : Set (ι → ZMod N))).Connected →
      torusTreeLength N X ≠ ⊤ := fun hX =>
    ne_top_of_le_ne_top (ENNReal.natCast_ne_top _)
      (le_self_add.trans (torusTreeLength_add_one_le_card hX))
  exact ENNReal.toReal_add_le_sum_toReal_add (Real.sqrt_nonneg _) (hfin hD)
    (fun Y hY => hfin (hD₀ Y hY))
    (torusTreeLength_biUnion_add_le (fun Y hY => by
      obtain ⟨⟨y, hy⟩⟩ := (hD₀ Y hY).nonempty
      exact ⟨y, hy⟩) hD le_rfl)

end Composition

/-! ### The polymer gas on `ℤᵈ` -/

section Lattice

variable {d : ℕ} {Λ : Finset (Finset (Fin d → ℤ))} {ε κ κ' : ℝ} {w : Finset (Fin d → ℤ) → ℂ}

theorem card_le_three_pow_mul_toReal_treeLength_add_one_fin {X : Finset (Fin d → ℤ)}
    (hX : ((addCayley (Set.range fun i : Fin d => Pi.single i (1 : ℤ))).induce
      (X : Set (Fin d → ℤ))).Connected) :
    (#X : ℝ) ≤ 3 ^ d * ((treeLength (⋃ n ∈ X, unitCube n) (unitCube '' X)).toReal + 1) := by
  have := card_le_three_pow_mul_toReal_treeLength_add_one hX
  rwa [Fintype.card_fin] at this

/-- **Bałaban's cluster expansion on `ℤᵈ`** (CMP 116 (2.11)–(2.13)): for a finite family `Λ` of
wall-connected sets of cubes with activities `‖w X‖ ≤ ε e^{-κ d(X)}`, `κ ≥ κ_d` and `ε C_d ≤ 1`
(`κ_d = 3ᵈ (2 log 2d + 2d + 2)`, `C_d = e^{κ_d} / (2 d² (e - 1))`), the partition function of the
polymer gas is `Z_Λ = exp (∑_X 𝐄(X))`, `𝐄(X)` the clusters of `Λ` whose union is `X`. -/
theorem indepPartitionFunction_eq_exp_sum_localClusterSum (hd : 1 ≤ d)
    (hΛ : ∀ X ∈ Λ, ((addCayley (Set.range fun i : Fin d => Pi.single i (1 : ℤ))).induce
      (X : Set (Fin d → ℤ))).Connected) (hε : 0 ≤ ε)
    (hκ : 3 ^ d * (2 * Real.log (2 * d) + 2 * d + 2) ≤ κ)
    (hA : ε * (Real.exp (3 ^ d * (2 * Real.log (2 * d) + 2 * d + 2)) /
      (2 * d ^ 2 * (Real.exp 1 - 1))) ≤ 1)
    (hw : ∀ X ∈ Λ, ‖w X‖ ≤
      ε * Real.exp (-κ * (treeLength (⋃ n ∈ X, unitCube n) (unitCube '' X)).toReal)) :
    (addCayley (Set.range fun i : Fin d => Pi.single i (1 : ℤ))).overlapGraph.indepPartitionFunction
        w Λ =
      Complex.exp (∑ X ∈ (Λ.biUnion id).powerset,
        (addCayley (Set.range fun i : Fin d => Pi.single i (1 : ℤ))).overlapGraph.localClusterSum
          id w Λ X) :=
  indepPartitionFunction_addCayley_eq_exp_sum hd (fun _ => ENNReal.toReal_nonneg) hΛ
    (fun X hX => card_le_three_pow_mul_toReal_treeLength_add_one_fin (hΛ X hX)) hε hκ hA hw

/-- **Bałaban's localized cluster expansion on `ℤᵈ`** (CMP 116 (2.39)–(2.40)): for a finite
family `Λ` of wall-connected sets of cubes with activities `‖w X‖ ≤ ε e^{-κ d(X)}`,
`κ ≥ κ' + κ_d` and `ε C_d e^{κ' √(d + 3)} ≤ 1` (`κ_d = 3ᵈ (2 log 2d + 2d + 2)`,
`C_d = e^{κ_d} / (2 d² (e - 1))`), the local terms containing a cube `x` satisfy
`∑_{X ∋ x} ‖𝐄(X)‖ e^{κ' d(X)} ≤ ε C_d`. -/
theorem sum_norm_localClusterSum_mul_exp_treeLength_le (hd : 1 ≤ d)
    (hΛ : ∀ X ∈ Λ, ((addCayley (Set.range fun i : Fin d => Pi.single i (1 : ℤ))).induce
      (X : Set (Fin d → ℤ))).Connected) (hε : 0 ≤ ε) (hκ' : 0 ≤ κ')
    (hκ : κ' + 3 ^ d * (2 * Real.log (2 * d) + 2 * d + 2) ≤ κ)
    (hA : ε * (Real.exp (3 ^ d * (2 * Real.log (2 * d) + 2 * d + 2)) /
      (2 * d ^ 2 * (Real.exp 1 - 1))) * Real.exp (κ' * √(d + 3)) ≤ 1)
    (hw : ∀ X ∈ Λ, ‖w X‖ ≤
      ε * Real.exp (-κ * (treeLength (⋃ n ∈ X, unitCube n) (unitCube '' X)).toReal))
    (x : Fin d → ℤ) :
    ∑ X ∈ (Λ.biUnion id).powerset with x ∈ X,
        ‖(addCayley (Set.range fun i : Fin d => Pi.single i (1 : ℤ))).overlapGraph.localClusterSum
          id w Λ X‖ * Real.exp (κ' * (treeLength (⋃ n ∈ X, unitCube n) (unitCube '' X)).toReal) ≤
      ε * (Real.exp (3 ^ d * (2 * Real.log (2 * d) + 2 * d + 2)) /
        (2 * d ^ 2 * (Real.exp 1 - 1))) :=
  (sum_norm_localClusterSum_addCayley_mul_exp_le hd (fun _ => ENNReal.toReal_nonneg) hΛ
    (fun X hX => card_le_three_pow_mul_toReal_treeLength_add_one_fin (hΛ X hX))
    (fun D hD hconn => by
      simpa using toReal_treeLength_biUnion_add_le_of_cubes (fun Y hY => hΛ Y (hD hY)) hconn)
    hε hκ' hκ hA hw).1 x

/-- **Bałaban's bound on the effective activities on `ℤᵈ`** (CMP 116 (2.41)): under the
hypotheses of `sum_norm_localClusterSum_mul_exp_treeLength_le`, every set `X` of cubes has
`‖𝐄(X)‖ ≤ ε C_d e^{-κ' d(X)}`. -/
theorem norm_localClusterSum_le_treeLength (hd : 1 ≤ d)
    (hΛ : ∀ X ∈ Λ, ((addCayley (Set.range fun i : Fin d => Pi.single i (1 : ℤ))).induce
      (X : Set (Fin d → ℤ))).Connected) (hε : 0 ≤ ε) (hκ' : 0 ≤ κ')
    (hκ : κ' + 3 ^ d * (2 * Real.log (2 * d) + 2 * d + 2) ≤ κ)
    (hA : ε * (Real.exp (3 ^ d * (2 * Real.log (2 * d) + 2 * d + 2)) /
      (2 * d ^ 2 * (Real.exp 1 - 1))) * Real.exp (κ' * √(d + 3)) ≤ 1)
    (hw : ∀ X ∈ Λ, ‖w X‖ ≤
      ε * Real.exp (-κ * (treeLength (⋃ n ∈ X, unitCube n) (unitCube '' X)).toReal))
    (X : Finset (Fin d → ℤ)) :
    ‖(addCayley (Set.range fun i : Fin d => Pi.single i (1 : ℤ))).overlapGraph.localClusterSum
        id w Λ X‖ ≤
      ε * (Real.exp (3 ^ d * (2 * Real.log (2 * d) + 2 * d + 2)) /
        (2 * d ^ 2 * (Real.exp 1 - 1))) *
        Real.exp (-κ' * (treeLength (⋃ n ∈ X, unitCube n) (unitCube '' X)).toReal) :=
  (sum_norm_localClusterSum_addCayley_mul_exp_le hd (fun _ => ENNReal.toReal_nonneg) hΛ
    (fun X hX => card_le_three_pow_mul_toReal_treeLength_add_one_fin (hΛ X hX))
    (fun D hD hconn => by
      simpa using toReal_treeLength_biUnion_add_le_of_cubes (fun Y hY => hΛ Y (hD hY)) hconn)
    hε hκ' hκ hA hw).2 X

end Lattice

/-! ### The polymer gas on the torus `(ℤ/N)ᵈ` -/

section Torus

variable {d N : ℕ} {Λ : Finset (Finset (Fin d → ZMod N))} {ε κ κ' : ℝ}
  {w : Finset (Fin d → ZMod N) → ℂ}

theorem card_le_three_pow_mul_toReal_torusTreeLength_add_one_fin {X : Finset (Fin d → ZMod N)}
    (hX : ((addCayley (Set.range fun i : Fin d => Pi.single i (1 : ZMod N))).induce
      (X : Set (Fin d → ZMod N))).Connected) :
    (#X : ℝ) ≤ 3 ^ d * ((torusTreeLength N X).toReal + 1) := by
  have := card_le_three_pow_mul_toReal_torusTreeLength_add_one hX
  rwa [Fintype.card_fin] at this

/-- **Bałaban's cluster expansion on the torus** `(ℤ/N)ᵈ`, for every `N` (CMP 116
(2.11)–(2.13)): the statement of `indepPartitionFunction_eq_exp_sum_localClusterSum` with the
torus tree length. -/
theorem indepPartitionFunction_eq_exp_sum_localClusterSum_torus (hd : 1 ≤ d)
    (hΛ : ∀ X ∈ Λ, ((addCayley (Set.range fun i : Fin d => Pi.single i (1 : ZMod N))).induce
      (X : Set (Fin d → ZMod N))).Connected) (hε : 0 ≤ ε)
    (hκ : 3 ^ d * (2 * Real.log (2 * d) + 2 * d + 2) ≤ κ)
    (hA : ε * (Real.exp (3 ^ d * (2 * Real.log (2 * d) + 2 * d + 2)) /
      (2 * d ^ 2 * (Real.exp 1 - 1))) ≤ 1)
    (hw : ∀ X ∈ Λ, ‖w X‖ ≤ ε * Real.exp (-κ * (torusTreeLength N X).toReal)) :
    indepPartitionFunction
        (addCayley (Set.range fun i : Fin d => Pi.single i (1 : ZMod N))).overlapGraph w Λ =
      Complex.exp (∑ X ∈ (Λ.biUnion id).powerset, localClusterSum
        (addCayley (Set.range fun i : Fin d => Pi.single i (1 : ZMod N))).overlapGraph id w Λ X) :=
  indepPartitionFunction_addCayley_eq_exp_sum hd (fun _ => ENNReal.toReal_nonneg) hΛ
    (fun X hX => card_le_three_pow_mul_toReal_torusTreeLength_add_one_fin (hΛ X hX)) hε hκ hA hw

/-- **Bałaban's localized cluster expansion on the torus** `(ℤ/N)ᵈ`, for every `N` (CMP 116
(2.39)–(2.40)): the statement of `sum_norm_localClusterSum_mul_exp_treeLength_le` with the torus
tree length. -/
theorem sum_norm_localClusterSum_mul_exp_torusTreeLength_le (hd : 1 ≤ d)
    (hΛ : ∀ X ∈ Λ, ((addCayley (Set.range fun i : Fin d => Pi.single i (1 : ZMod N))).induce
      (X : Set (Fin d → ZMod N))).Connected) (hε : 0 ≤ ε) (hκ' : 0 ≤ κ')
    (hκ : κ' + 3 ^ d * (2 * Real.log (2 * d) + 2 * d + 2) ≤ κ)
    (hA : ε * (Real.exp (3 ^ d * (2 * Real.log (2 * d) + 2 * d + 2)) /
      (2 * d ^ 2 * (Real.exp 1 - 1))) * Real.exp (κ' * √(d + 3)) ≤ 1)
    (hw : ∀ X ∈ Λ, ‖w X‖ ≤ ε * Real.exp (-κ * (torusTreeLength N X).toReal))
    (x : Fin d → ZMod N) :
    ∑ X ∈ (Λ.biUnion id).powerset with x ∈ X,
        ‖localClusterSum
          (addCayley (Set.range fun i : Fin d => Pi.single i (1 : ZMod N))).overlapGraph
          id w Λ X‖ * Real.exp (κ' * (torusTreeLength N X).toReal) ≤
      ε * (Real.exp (3 ^ d * (2 * Real.log (2 * d) + 2 * d + 2)) /
        (2 * d ^ 2 * (Real.exp 1 - 1))) :=
  (sum_norm_localClusterSum_addCayley_mul_exp_le hd (fun _ => ENNReal.toReal_nonneg) hΛ
    (fun X hX => card_le_three_pow_mul_toReal_torusTreeLength_add_one_fin (hΛ X hX))
    (fun D hD hconn => by
      simpa using toReal_torusTreeLength_biUnion_add_le (fun Y hY => hΛ Y (hD hY)) hconn)
    hε hκ' hκ hA hw).1 x

/-- **Bałaban's bound on the effective activities on the torus** `(ℤ/N)ᵈ`, for every `N` (CMP 116
(2.41)): the statement of `norm_localClusterSum_le_treeLength` with the torus tree length. -/
theorem norm_localClusterSum_le_torusTreeLength (hd : 1 ≤ d)
    (hΛ : ∀ X ∈ Λ, ((addCayley (Set.range fun i : Fin d => Pi.single i (1 : ZMod N))).induce
      (X : Set (Fin d → ZMod N))).Connected) (hε : 0 ≤ ε) (hκ' : 0 ≤ κ')
    (hκ : κ' + 3 ^ d * (2 * Real.log (2 * d) + 2 * d + 2) ≤ κ)
    (hA : ε * (Real.exp (3 ^ d * (2 * Real.log (2 * d) + 2 * d + 2)) /
      (2 * d ^ 2 * (Real.exp 1 - 1))) * Real.exp (κ' * √(d + 3)) ≤ 1)
    (hw : ∀ X ∈ Λ, ‖w X‖ ≤ ε * Real.exp (-κ * (torusTreeLength N X).toReal))
    (X : Finset (Fin d → ZMod N)) :
    ‖localClusterSum
        (addCayley (Set.range fun i : Fin d => Pi.single i (1 : ZMod N))).overlapGraph
        id w Λ X‖ ≤
      ε * (Real.exp (3 ^ d * (2 * Real.log (2 * d) + 2 * d + 2)) /
        (2 * d ^ 2 * (Real.exp 1 - 1))) * Real.exp (-κ' * (torusTreeLength N X).toReal) :=
  (sum_norm_localClusterSum_addCayley_mul_exp_le hd (fun _ => ENNReal.toReal_nonneg) hΛ
    (fun X hX => card_le_three_pow_mul_toReal_torusTreeLength_add_one_fin (hΛ X hX))
    (fun D hD hconn => by
      simpa using toReal_torusTreeLength_biUnion_add_le (fun Y hY => hΛ Y (hD hY)) hconn)
    hε hκ' hκ hA hw).2 X

end Torus

end EuclideanSpace
