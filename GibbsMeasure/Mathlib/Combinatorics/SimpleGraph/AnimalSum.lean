/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Combinatorics.SimpleGraph.Animal
public import GibbsMeasure.Mathlib.Combinatorics.SimpleGraph.Cayley
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Exponentially weighted sums over lattice animals

Let `G` be a graph of maximal degree at most `Δ ≥ 1`, `x` a vertex, and `size` a nonnegative
function on the connected vertex sets `S ∋ x` that controls the cardinality linearly,
`#S ≤ c (size S + 1)`. Then for `κ ≥ κ₀ := c (2 log Δ + 1)`

  `∑_{S ∋ x connected} exp (-κ size S) ≤ K₀ := exp κ₀ / (Δ² (e - 1))`,

uniformly in the graph and in the family summed over:

* `SimpleGraph.sum_exp_neg_mul_le_of_card_le`: any finite family of connected sets containing `x`;
* `SimpleGraph.summable_exp_neg_mul_of_card_le`, `SimpleGraph.tsum_exp_neg_mul_le_of_card_le`:
  the family of all of them (infinite when `G` is infinite and connected);
* `SimpleGraph.tsum_exp_neg_mul_le_of_card_le_five_pow`: the case of the nearest-neighbour graph
  of `Fin d → R` (`ℤᵈ` for `R = ℤ`, the discrete tori for `R = ZMod N`; degree `≤ 2d`) and
  `c = 5^d`, with Bałaban's constants `κ(d) = 5^d (2 log 2d + 1)`, `K₀ = e^{κ(d)} / (4d² (e - 1))`.

Proof: the sets with `#S = m + 1` are lattice animals, at most `Δ ^ (2m)` of them
(`SimpleGraph.card_animals_le`), and each contributes at most
`exp (κ₀ - (2 log Δ + 1)(m + 1))`; the layer sums are `exp κ₀ Δ⁻² e⁻¹ e⁻ᵐ`, a geometric series.

This is Bałaban's domain count (CMP 109 (0.26), CMP 116 (1.26)) for an abstract size: for his
localization domains the graph is the wall graph of the cubes (nearest neighbours of the lattice
of cube centres, `Δ = 2d`) and `size` is the linear size `d_j`, for which the volume bound with
`c = 5^d` is a separate theorem (Bałaban's (1.28) corrected; not proved in this file).

Each hypothesis is needed for a bound of this shape. On `ℤᵈ`, `d ≥ 1`, there are infinitely
many connected sets containing `x`: with `size = 0` (no volume bound), or with `κ = 0` (the
threshold `κ₀` is not sharp, but some threshold is needed), every term is `1`. A negative
`size {x}` makes the term of `{x}` unbounded in `κ`. For `Δ = 0` the right-hand side is `0`. No
sign of `c` is assumed: for `c ≤ 0` no set satisfies the volume bound.
-/

@[expose] public section

namespace SimpleGraph

variable {V : Type*} {G : SimpleGraph V}

/-- **Bałaban's domain count** at graph generality: a finite family of connected vertex sets
containing `x`, weighted by `exp (-κ size S)`, sums to at most `exp κ₀ / (Δ² (e - 1))`,
`κ₀ = c (2 log Δ + 1)`, as soon as `κ ≥ κ₀` and `#S ≤ c (size S + 1)`, `size S ≥ 0`. -/
theorem sum_exp_neg_mul_le_of_card_le [G.LocallyFinite] {Δ : ℕ} (hΔ₁ : 1 ≤ Δ)
    (hΔ : ∀ v, G.degree v ≤ Δ) (x : V) (𝒮 : Finset (Finset V))
    (h𝒮 : ∀ S ∈ 𝒮, x ∈ S ∧ (G.induce (S : Set V)).Connected)
    (size : Finset V → ℝ) {c κ : ℝ}
    (hsize₀ : ∀ S ∈ 𝒮, 0 ≤ size S) (hsize : ∀ S ∈ 𝒮, (S.card : ℝ) ≤ c * (size S + 1))
    (hκ : c * (2 * Real.log Δ + 1) ≤ κ) :
    ∑ S ∈ 𝒮, Real.exp (-κ * size S) ≤
      Real.exp (c * (2 * Real.log Δ + 1)) / ((Δ : ℝ) ^ 2 * (Real.exp 1 - 1)) := by
  classical
  set a : ℝ := 2 * Real.log Δ + 1 with ha_def
  have hΔpos : (0 : ℝ) < Δ := by exact_mod_cast hΔ₁
  have ha : 0 ≤ a := by have := Real.log_nonneg (by exact_mod_cast hΔ₁ : (1 : ℝ) ≤ Δ); linarith
  -- each set of cardinality `n` contributes at most `exp (c a - a n)`
  have hterm : ∀ S ∈ 𝒮, Real.exp (-κ * size S) ≤ Real.exp (c * a - a * S.card) := by
    intro S hS
    refine Real.exp_le_exp.2 ?_
    have h₁ : c * a * size S ≤ κ * size S := mul_le_mul_of_nonneg_right hκ (hsize₀ S hS)
    have h₂ : a * (S.card - c) ≤ a * (c * size S) :=
      mul_le_mul_of_nonneg_left (by linarith [hsize S hS]) ha
    linarith
  set r : ℝ := Real.exp (-1) with hr_def
  have hr₀ : 0 ≤ r := (Real.exp_pos _).le
  have hr₁ : r < 1 := Real.exp_lt_one_iff.2 (by norm_num)
  set A : ℝ := Real.exp (c * a) * ((Δ : ℝ) ^ 2)⁻¹ * r with hA_def
  -- the layer `#S = m + 1` contributes at most `A r ^ m`
  have hlayer : ∀ m : ℕ,
      ∑ S ∈ 𝒮.filter (fun S => S.card - 1 = m), Real.exp (-κ * size S) ≤ A * r ^ m := by
    intro m
    have hcard : ∀ S ∈ 𝒮.filter (fun S => S.card - 1 = m), S.card = m + 1 := by
      intro S hS
      rw [Finset.mem_filter] at hS
      have := Finset.card_pos.2 ⟨x, (h𝒮 S hS.1).1⟩
      omega
    have hsub : 𝒮.filter (fun S => S.card - 1 = m) ⊆ G.animals x (m + 1) := fun S hS =>
      mem_animals.2 ⟨(h𝒮 S (Finset.mem_filter.1 hS).1).1, hcard S hS,
        (h𝒮 S (Finset.mem_filter.1 hS).1).2⟩
    have hnum : ((𝒮.filter (fun S => S.card - 1 = m)).card : ℝ) ≤ (Δ : ℝ) ^ (2 * m) := by
      have := (Finset.card_le_card hsub).trans (card_animals_le hΔ x (m + 1))
      rw [Nat.add_sub_cancel] at this
      exact_mod_cast this
    calc ∑ S ∈ 𝒮.filter (fun S => S.card - 1 = m), Real.exp (-κ * size S)
        ≤ ∑ _S ∈ 𝒮.filter (fun S => S.card - 1 = m), Real.exp (c * a - a * (m + 1)) := by
          refine Finset.sum_le_sum fun S hS => ?_
          have h := hterm S (Finset.mem_filter.1 hS).1
          rwa [hcard S hS, Nat.cast_add, Nat.cast_one] at h
      _ = ((𝒮.filter (fun S => S.card - 1 = m)).card : ℝ) *
            Real.exp (c * a - a * (m + 1)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (Δ : ℝ) ^ (2 * m) * Real.exp (c * a - a * (m + 1)) := by gcongr
      _ = A * r ^ m := by
          rw [hA_def, hr_def, ha_def, ← Real.exp_log hΔpos]
          simp only [← Real.exp_nat_mul, ← Real.exp_neg, ← Real.exp_add, Real.log_exp]
          congr 1
          push_cast
          ring
  have hsumm : Summable fun m : ℕ => A * r ^ m :=
    (summable_geometric_of_lt_one hr₀ hr₁).mul_left A
  have hA₀ : 0 ≤ A := by positivity
  calc ∑ S ∈ 𝒮, Real.exp (-κ * size S)
      = ∑ m ∈ 𝒮.image (fun S => S.card - 1),
          ∑ S ∈ 𝒮.filter (fun S => S.card - 1 = m), Real.exp (-κ * size S) :=
        (Finset.sum_fiberwise_of_maps_to (fun S hS => Finset.mem_image_of_mem _ hS) _).symm
    _ ≤ ∑ m ∈ 𝒮.image (fun S => S.card - 1), A * r ^ m := Finset.sum_le_sum fun m _ => hlayer m
    _ ≤ ∑' m : ℕ, A * r ^ m := hsumm.sum_le_tsum _ fun m _ => by positivity
    _ = A * (1 - r)⁻¹ := by rw [tsum_mul_left, tsum_geometric_of_lt_one hr₀ hr₁]
    _ = Real.exp (c * a) / ((Δ : ℝ) ^ 2 * (Real.exp 1 - 1)) := by
      have he : 1 < Real.exp 1 := Real.one_lt_exp_iff.2 one_pos
      have he₀ : Real.exp 1 - 1 ≠ 0 := by linarith
      rw [hA_def, hr_def, Real.exp_neg]
      field_simp

/-- The connected vertex sets containing `x`, weighted by `exp (-κ size S)`, form a summable
family under the hypotheses of `sum_exp_neg_mul_le_of_card_le`. -/
theorem summable_exp_neg_mul_of_card_le [G.LocallyFinite] {Δ : ℕ} (hΔ₁ : 1 ≤ Δ)
    (hΔ : ∀ v, G.degree v ≤ Δ) (x : V) (size : Finset V → ℝ) {c κ : ℝ}
    (hsize₀ : ∀ S : Finset V, x ∈ S → (G.induce (S : Set V)).Connected → 0 ≤ size S)
    (hsize : ∀ S : Finset V, x ∈ S → (G.induce (S : Set V)).Connected →
      (S.card : ℝ) ≤ c * (size S + 1))
    (hκ : c * (2 * Real.log Δ + 1) ≤ κ) :
    Summable (fun S : {S : Finset V // x ∈ S ∧ (G.induce (S : Set V)).Connected} =>
      Real.exp (-κ * size S)) :=
  summable_of_sum_le (fun _ => (Real.exp_pos _).le) fun u => by
    have h := sum_exp_neg_mul_le_of_card_le hΔ₁ hΔ x (u.map (.subtype _)) ?_ size ?_ ?_ hκ
    · rwa [Finset.sum_map] at h
    all_goals
      simp only [Finset.mem_map, Function.Embedding.coe_subtype]
      rintro _ ⟨S, -, rfl⟩
      first
        | exact S.2
        | exact hsize₀ S S.2.1 S.2.2
        | exact hsize S S.2.1 S.2.2

/-- **Bałaban's domain count, summed over all connected sets containing `x`.** -/
theorem tsum_exp_neg_mul_le_of_card_le [G.LocallyFinite] {Δ : ℕ} (hΔ₁ : 1 ≤ Δ)
    (hΔ : ∀ v, G.degree v ≤ Δ) (x : V) (size : Finset V → ℝ) {c κ : ℝ}
    (hsize₀ : ∀ S : Finset V, x ∈ S → (G.induce (S : Set V)).Connected → 0 ≤ size S)
    (hsize : ∀ S : Finset V, x ∈ S → (G.induce (S : Set V)).Connected →
      (S.card : ℝ) ≤ c * (size S + 1))
    (hκ : c * (2 * Real.log Δ + 1) ≤ κ) :
    ∑' S : {S : Finset V // x ∈ S ∧ (G.induce (S : Set V)).Connected},
        Real.exp (-κ * size S) ≤
      Real.exp (c * (2 * Real.log Δ + 1)) / ((Δ : ℝ) ^ 2 * (Real.exp 1 - 1)) :=
  Real.tsum_le_of_sum_le (fun _ => (Real.exp_pos _).le) fun u => by
    have h := sum_exp_neg_mul_le_of_card_le hΔ₁ hΔ x (u.map (.subtype _)) ?_ size ?_ ?_ hκ
    · rwa [Finset.sum_map] at h
    all_goals
      simp only [Finset.mem_map, Function.Embedding.coe_subtype]
      rintro _ ⟨S, -, rfl⟩
      first
        | exact S.2
        | exact hsize₀ S S.2.1 S.2.2
        | exact hsize S S.2.1 S.2.2

/-! ### Bałaban's constants on `ℤᵈ` and on the discrete tori -/

/-- **Bałaban's domain count on `ℤᵈ` and on every discrete torus** ([CA] (g1)). On the
nearest-neighbour graph of `Fin d → R` (`x ~ x ± Pi.single i 1`, degree `≤ 2d`: the lattice for
`R = ℤ`, see `MeasureTheory.GibbsMeasure.latticeGraph_eq_addCayley`, the torus for `R = ZMod N`),
a size with the volume bound `#S ≤ 5^d (size S + 1)` gives, for `κ ≥ κ(d) = 5^d (2 log 2d + 1)`,
`∑_{S ∋ x connected} exp (-κ size S) ≤ K₀ = exp κ(d) / (4 d² (e - 1))`. -/
theorem tsum_exp_neg_mul_le_of_card_le_five_pow {R : Type*} [Ring R] {d : ℕ}
    (hd : 1 ≤ d) (x : Fin d → R) (size : Finset (Fin d → R) → ℝ) {κ : ℝ}
    (hsize₀ : ∀ S : Finset (Fin d → R), x ∈ S →
      ((addCayley (Set.range fun i : Fin d => Pi.single i (1 : R))).induce
        (S : Set (Fin d → R))).Connected → 0 ≤ size S)
    (hsize : ∀ S : Finset (Fin d → R), x ∈ S →
      ((addCayley (Set.range fun i : Fin d => Pi.single i (1 : R))).induce
        (S : Set (Fin d → R))).Connected → (S.card : ℝ) ≤ 5 ^ d * (size S + 1))
    (hκ : 5 ^ d * (2 * Real.log (2 * d) + 1) ≤ κ) :
    ∑' S : {S : Finset (Fin d → R) // x ∈ S ∧
        ((addCayley (Set.range fun i : Fin d => Pi.single i (1 : R))).induce
          (S : Set (Fin d → R))).Connected}, Real.exp (-κ * size S) ≤
      Real.exp (5 ^ d * (2 * Real.log (2 * d) + 1)) / (4 * d ^ 2 * (Real.exp 1 - 1)) := by
  classical
  have hcast : ((2 * d : ℕ) : ℝ) = 2 * d := by norm_cast
  have h := tsum_exp_neg_mul_le_of_card_le (Δ := 2 * d) (κ := κ) (by omega)
    (fun v => (degree_addCayley_range_single_le v).trans_eq (by rw [Fintype.card_fin])) x size
    hsize₀ hsize (by rwa [hcast])
  rw [hcast] at h
  refine h.trans_eq ?_
  ring

end SimpleGraph
