/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Combinatorics.SimpleGraph.Animal
public import GibbsMeasure.Mathlib.Combinatorics.SimpleGraph.Cayley
public import GibbsMeasure.Mathlib.Combinatorics.SetFamily.CoverSum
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
  `c = 5^d`, with Bałaban's constants `κ(d) = 5^d (2 log 2d + 1)`, `K₀ = e^{κ(d)} / (4d² (e - 1))`;
* `SimpleGraph.sum_cover_prod_exp_neg_mul_le_one`: Bałaban's family sum (CMP 116 (2.29)),
  `∑_D ∏_{S ∈ D} α e^{-κ size S} ≤ 1` over the subfamilies `D` of a finite family of connected sets
  with a given union, for `α ≤ e^{-c K₀}` and `κ ≥ 2 max(κ₀, c K₀)`.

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

/-- **The domain count with a decay ratio** `r ∈ (0, 1)`: a finite family of connected vertex sets
containing `x`, weighted by `exp (-κ size S)`, sums to at most `exp κ₀ r / (Δ² (1 - r))`,
`κ₀ = c log (Δ² / r)`, as soon as `κ ≥ κ₀` and `#S ≤ c (size S + 1)`, `size S ≥ 0`. The layer of
the sets with `m + 1` vertices contributes at most `exp κ₀ (r / Δ²) rᵐ`. -/
theorem sum_exp_neg_mul_le_of_card_le_of_lt_one [G.LocallyFinite] {Δ : ℕ} (hΔ₁ : 1 ≤ Δ)
    (hΔ : ∀ v, G.degree v ≤ Δ) (x : V) (𝒮 : Finset (Finset V))
    (h𝒮 : ∀ S ∈ 𝒮, x ∈ S ∧ (G.induce (S : Set V)).Connected)
    (size : Finset V → ℝ) {c κ r : ℝ} (hr₀ : 0 < r) (hr₁ : r < 1)
    (hsize₀ : ∀ S ∈ 𝒮, 0 ≤ size S) (hsize : ∀ S ∈ 𝒮, (S.card : ℝ) ≤ c * (size S + 1))
    (hκ : c * Real.log ((Δ : ℝ) ^ 2 / r) ≤ κ) :
    ∑ S ∈ 𝒮, Real.exp (-κ * size S) ≤
      Real.exp (c * Real.log ((Δ : ℝ) ^ 2 / r)) * r / ((Δ : ℝ) ^ 2 * (1 - r)) := by
  classical
  set a : ℝ := Real.log ((Δ : ℝ) ^ 2 / r) with ha_def
  have hΔpos : (0 : ℝ) < Δ := by exact_mod_cast hΔ₁
  have hq : 1 ≤ (Δ : ℝ) ^ 2 / r := by
    rw [le_div_iff₀ hr₀, one_mul]
    have : (1 : ℝ) ≤ (Δ : ℝ) ^ 2 := one_le_pow₀ (by exact_mod_cast hΔ₁)
    linarith
  have ha : 0 ≤ a := Real.log_nonneg hq
  have hea : Real.exp a = (Δ : ℝ) ^ 2 / r := Real.exp_log (by linarith)
  -- each set of cardinality `n` contributes at most `exp (c a - a n)`
  have hterm : ∀ S ∈ 𝒮, Real.exp (-κ * size S) ≤ Real.exp (c * a - a * S.card) := by
    intro S hS
    refine Real.exp_le_exp.2 ?_
    have h₁ : c * a * size S ≤ κ * size S := mul_le_mul_of_nonneg_right hκ (hsize₀ S hS)
    have h₂ : a * (S.card - c) ≤ a * (c * size S) :=
      mul_le_mul_of_nonneg_left (by linarith [hsize S hS]) ha
    linarith
  set A : ℝ := Real.exp (c * a) * r / (Δ : ℝ) ^ 2 with hA_def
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
          have hexp : Real.exp (c * a - a * (m + 1)) =
              Real.exp (c * a) / ((Δ : ℝ) ^ 2 / r) ^ (m + 1) := by
            rw [Real.exp_sub, ← hea, ← Real.exp_nat_mul]
            push_cast
            ring_nf
          rw [hexp, hA_def, pow_mul, div_pow, pow_succ]
          field_simp
          ring
  have hsumm : Summable fun m : ℕ => A * r ^ m :=
    (summable_geometric_of_lt_one hr₀.le hr₁).mul_left A
  calc ∑ S ∈ 𝒮, Real.exp (-κ * size S)
      = ∑ m ∈ 𝒮.image (fun S => S.card - 1),
          ∑ S ∈ 𝒮.filter (fun S => S.card - 1 = m), Real.exp (-κ * size S) :=
        (Finset.sum_fiberwise_of_maps_to (fun S hS => Finset.mem_image_of_mem _ hS) _).symm
    _ ≤ ∑ m ∈ 𝒮.image (fun S => S.card - 1), A * r ^ m := Finset.sum_le_sum fun m _ => hlayer m
    _ ≤ ∑' m : ℕ, A * r ^ m := hsumm.sum_le_tsum _ fun m _ => by positivity
    _ = A * (1 - r)⁻¹ := by rw [tsum_mul_left, tsum_geometric_of_lt_one hr₀.le hr₁]
    _ = Real.exp (c * a) * r / ((Δ : ℝ) ^ 2 * (1 - r)) := by
      have h1r : 1 - r ≠ 0 := by linarith
      rw [hA_def]
      field_simp

/-- **Bałaban's domain count** at graph generality: a finite family of connected vertex sets
containing `x`, weighted by `exp (-κ size S)`, sums to at most `exp κ₀ / (Δ² (e - 1))`,
`κ₀ = c (2 log Δ + 1)`, as soon as `κ ≥ κ₀` and `#S ≤ c (size S + 1)`, `size S ≥ 0`
(`sum_exp_neg_mul_le_of_card_le_of_lt_one` with `r = e⁻¹`). -/
theorem sum_exp_neg_mul_le_of_card_le [G.LocallyFinite] {Δ : ℕ} (hΔ₁ : 1 ≤ Δ)
    (hΔ : ∀ v, G.degree v ≤ Δ) (x : V) (𝒮 : Finset (Finset V))
    (h𝒮 : ∀ S ∈ 𝒮, x ∈ S ∧ (G.induce (S : Set V)).Connected)
    (size : Finset V → ℝ) {c κ : ℝ}
    (hsize₀ : ∀ S ∈ 𝒮, 0 ≤ size S) (hsize : ∀ S ∈ 𝒮, (S.card : ℝ) ≤ c * (size S + 1))
    (hκ : c * (2 * Real.log Δ + 1) ≤ κ) :
    ∑ S ∈ 𝒮, Real.exp (-κ * size S) ≤
      Real.exp (c * (2 * Real.log Δ + 1)) / ((Δ : ℝ) ^ 2 * (Real.exp 1 - 1)) := by
  have hΔpos : (0 : ℝ) < Δ := by exact_mod_cast hΔ₁
  have hlog : Real.log ((Δ : ℝ) ^ 2 / Real.exp (-1)) = 2 * Real.log Δ + 1 := by
    rw [Real.log_div (by positivity) (Real.exp_pos _).ne', Real.log_pow, Real.log_exp]
    push_cast
    ring
  have h := sum_exp_neg_mul_le_of_card_le_of_lt_one hΔ₁ hΔ x 𝒮 h𝒮 size (κ := κ)
    (Real.exp_pos (-1)) (Real.exp_lt_one_iff.2 (by norm_num)) hsize₀ hsize (hlog ▸ hκ)
  refine h.trans (le_of_eq ?_)
  rw [hlog, Real.exp_neg]
  have he : Real.exp 1 - 1 ≠ 0 := by linarith [Real.add_one_lt_exp (one_ne_zero (α := ℝ))]
  have he' : 1 - (Real.exp 1)⁻¹ ≠ 0 := by
    rw [sub_ne_zero]
    exact fun h ↦ he (by rw [inv_eq_one.1 h.symm]; ring)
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

/-! ### Bałaban's family sum -/

/-- **Bałaban's family sum** (CMP 116 (2.29), stated there without proof) at graph generality. Let
`𝒞` be a finite family of connected vertex sets with a size `≥ 0` controlling the cardinality,
`#S ≤ c (size S + 1)`, in a graph of degree `≤ Δ`, and put `κ₀ = c (2 log Δ + 1)`,
`K₀ = e^{κ₀} / (Δ² (e - 1))` (the domain count `sum_exp_neg_mul_le_of_card_le`). If
`0 ≤ α ≤ e^{-c K₀}`, `κ ≥ 2κ₀` and `κ ≥ 2c K₀`, then for every finite set `U`, summing over the
subfamilies `D ⊆ 𝒞` with union `U`, `∑_D ∏_{S ∈ D} α e^{-κ size S} ≤ 1`.

Proof: `α e^{-κ size S} ≤ (e^{-K₀})^{#S} e^{-κ size S / 2}` by the volume bound, and the weights
`e^{-κ size S / 2}` of the sets through a point sum to at most `K₀`; apply
`Finset.sum_cover_prod_pow_card_mul_le_one` with `ε = e^{-K₀}`. Bałaban's `α₆`, `δκ`, `d_k` are
`α`, `κ`, `size`, his `Y₀` is `U` and his families are those of connected subdomains of `Y₀`;
"`κ` sufficiently large and `α₆` sufficiently small" is made explicit, and `U` need not be
connected. -/
theorem sum_cover_prod_exp_neg_mul_le_one [DecidableEq V] [G.LocallyFinite] {Δ : ℕ} (hΔ₁ : 1 ≤ Δ)
    (hΔ : ∀ v, G.degree v ≤ Δ) {𝒞 : Finset (Finset V)}
    (h𝒞 : ∀ S ∈ 𝒞, (G.induce (S : Set V)).Connected) (size : Finset V → ℝ) {c α κ : ℝ}
    (hsize₀ : ∀ S ∈ 𝒞, 0 ≤ size S) (hsize : ∀ S ∈ 𝒞, (S.card : ℝ) ≤ c * (size S + 1))
    (hα₀ : 0 ≤ α)
    (hα : α ≤ Real.exp (-c *
      (Real.exp (c * (2 * Real.log Δ + 1)) / ((Δ : ℝ) ^ 2 * (Real.exp 1 - 1)))))
    (hκ₀ : 2 * (c * (2 * Real.log Δ + 1)) ≤ κ)
    (hκ : 2 * c * (Real.exp (c * (2 * Real.log Δ + 1)) / ((Δ : ℝ) ^ 2 * (Real.exp 1 - 1))) ≤ κ)
    (U : Finset V) :
    ∑ D ∈ 𝒞.powerset with D.biUnion id = U, ∏ S ∈ D, α * Real.exp (-κ * size S) ≤ 1 := by
  set K₀ := Real.exp (c * (2 * Real.log Δ + 1)) / ((Δ : ℝ) ^ 2 * (Real.exp 1 - 1)) with hK₀
  have hK₀₀ : 0 ≤ K₀ := by
    have : 0 ≤ Real.exp 1 - 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    positivity
  have hterm : ∀ S ∈ 𝒞, α * Real.exp (-κ * size S) ≤
      Real.exp (-K₀) ^ S.card * Real.exp (-(κ / 2) * size S) := by
    intro S hS
    rw [← Real.exp_nat_mul, ← Real.exp_add]
    refine (mul_le_mul_of_nonneg_right hα (Real.exp_pos _).le).trans ?_
    rw [← Real.exp_add, Real.exp_le_exp]
    have h₁ : K₀ * S.card ≤ K₀ * (c * (size S + 1)) :=
      mul_le_mul_of_nonneg_left (hsize S hS) hK₀₀
    have h₂ : 2 * c * K₀ * size S ≤ κ * size S := mul_le_mul_of_nonneg_right hκ (hsize₀ S hS)
    nlinarith
  have hcount : ∀ v ∈ U, ∑ S ∈ 𝒞 with v ∈ S, Real.exp (-(κ / 2) * size S) ≤ K₀ := by
    intro v _
    refine sum_exp_neg_mul_le_of_card_le hΔ₁ hΔ v _ (fun S hS => ?_) size
      (fun S hS => hsize₀ S (Finset.mem_filter.1 hS).1)
      (fun S hS => hsize S (Finset.mem_filter.1 hS).1) (by linarith)
    exact ⟨(Finset.mem_filter.1 hS).2, h𝒞 S (Finset.mem_filter.1 hS).1⟩
  have hemp : ∅ ∉ 𝒞 := fun h => by
    obtain ⟨⟨x, hx⟩⟩ := (h𝒞 ∅ h).nonempty
    simp at hx
  refine (Finset.sum_le_sum fun D hD => Finset.prod_le_prod₀
    (fun S _ => mul_nonneg hα₀ (Real.exp_pos _).le)
    fun S hS => hterm S (Finset.mem_powerset.1 (Finset.mem_filter.1 hD).1 hS)).trans ?_
  refine Finset.sum_cover_prod_pow_card_mul_le_one hemp (fun S _ => (Real.exp_pos _).le) U
    (Real.exp_pos _).le ?_ hcount
  rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]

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
