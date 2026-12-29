/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Combinatorics.SimpleGraph.AnimalSum

/-!
# The domain count for sets with a connected cover

Bałaban's domain count `SimpleGraph.sum_exp_neg_mul_le_of_card_le` sums `e^{-κ size S}` over
connected vertex sets `S ∋ x` with `#S ≤ c (size S + 1)`. Here the sets need not be connected:
each lies in a connected set `C ∋ x` with `#C ≤ c (σ + 1)` (a Steiner cover). This is the case of
the cubes of a localization domain outside fixed large-field regions, met by one tree that may
cross the regions (T. Bałaban, CMP 122 (1989) 355, (1.67)), covered by the cubes the tree meets.

* `SimpleGraph.sum_exp_neg_mul_le_of_forall_subset_connected`: for pairwise distinct such sets
  and `κ ≥ c (2 log Δ + 1 + log 2)`, `∑ e^{-κ σ} ≤ 2^c e^{c (2 log Δ + 1)} / (Δ² (e - 1))`.

Proof: group the sets by their covers. At most `2^{#C} ≤ 2^{c (τ + 1)}` sets share a cover `C`,
where `τ(C) = max 0 (#C / c - 1) ≤ σ`, and the covers are connected sets through `x` counted by
`sum_exp_neg_mul_le_of_card_le` at the rate `κ - c log 2`.
-/

@[expose] public section

namespace SimpleGraph

variable {V : Type*} {G : SimpleGraph V}

/-- **The domain count for sets with a connected cover**: let the members `i` of a finite family
carry pairwise distinct vertex sets `S i`, each contained in a connected set `C ∋ x` with
`#C ≤ c (σ i + 1)`, `σ i ≥ 0`, `c > 0`. For `κ ≥ c (2 log Δ + 1 + log 2)`,
`∑ e^{-κ σ i} ≤ 2^c e^{c (2 log Δ + 1)} / (Δ² (e - 1))`. The sets `S i` need not be connected
(the cubes of a domain outside fixed regions, covered by the cubes a short tree meets). Grouped by
their covers, at most `2^{#C}` of them share a cover `C`, and the covers are counted by
`sum_exp_neg_mul_le_of_card_le` with the size `max 0 (#C / c - 1) ≤ σ i`. -/
theorem sum_exp_neg_mul_le_of_forall_subset_connected [G.LocallyFinite] {Δ : ℕ} (hΔ₁ : 1 ≤ Δ)
    (hΔ : ∀ v, G.degree v ≤ Δ) (x : V) {ι : Type*} (𝒮 : Finset ι) (S : ι → Finset V)
    (hS : Set.InjOn S 𝒮) (σ : ι → ℝ) {c κ : ℝ} (hc : 0 < c) (hσ₀ : ∀ i ∈ 𝒮, 0 ≤ σ i)
    (hcov : ∀ i ∈ 𝒮, ∃ C : Finset V, x ∈ C ∧ (G.induce (C : Set V)).Connected ∧ S i ⊆ C ∧
      (C.card : ℝ) ≤ c * (σ i + 1))
    (hκ : c * (2 * Real.log Δ + 1 + Real.log 2) ≤ κ) :
    ∑ i ∈ 𝒮, Real.exp (-κ * σ i) ≤ Real.exp (c * Real.log 2) *
      (Real.exp (c * (2 * Real.log Δ + 1)) / ((Δ : ℝ) ^ 2 * (Real.exp 1 - 1))) := by
  classical
  choose! C hxC hCconn hSC hCcard using hcov
  set τ : Finset V → ℝ := fun D => max 0 (D.card / c - 1) with hτ_def
  have hτσ : ∀ i ∈ 𝒮, τ (C i) ≤ σ i := fun i hi => max_le (hσ₀ i hi) (by
    have h := hCcard i hi
    rw [sub_le_iff_le_add, div_le_iff₀ hc]
    linarith)
  have hτcard : ∀ D : Finset V, (D.card : ℝ) ≤ c * (τ D + 1) := fun D => by
    have h : (D.card : ℝ) / c ≤ τ D + 1 := by
      have := le_max_right 0 ((D.card : ℝ) / c - 1)
      linarith
    rwa [div_le_iff₀ hc, mul_comm] at h
  have hfib : ∀ D : Finset V,
      ((𝒮.filter (C · = D)).card : ℝ) ≤ Real.exp (Real.log 2 * D.card) := by
    intro D
    have hle : (𝒮.filter (C · = D)).card ≤ D.powerset.card :=
      Finset.card_le_card_of_injOn S (fun i hi => by
        rw [Finset.mem_coe, Finset.mem_filter] at hi
        exact Finset.mem_coe.2 (Finset.mem_powerset.2 (hi.2 ▸ hSC i hi.1)))
        (hS.mono fun i hi => (Finset.mem_filter.1 hi).1)
    rw [Finset.card_powerset] at hle
    calc ((𝒮.filter (C · = D)).card : ℝ) ≤ ((2 ^ D.card : ℕ) : ℝ) := by exact_mod_cast hle
      _ = Real.exp (Real.log 2 * D.card) := by
          rw [mul_comm, Real.exp_nat_mul, Real.exp_log (by norm_num)]
          norm_cast
  have hκ0 : 0 ≤ κ := le_trans (by
    have := Real.log_nonneg (show (1 : ℝ) ≤ Δ by exact_mod_cast hΔ₁)
    have : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    positivity) hκ
  have hcount := sum_exp_neg_mul_le_of_card_le hΔ₁ hΔ x (𝒮.image C)
    (fun D hD => by
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hD
      exact ⟨hxC i hi, hCconn i hi⟩) τ (fun D _ => le_max_left _ _) (fun D _ => hτcard D)
    (κ := κ - c * Real.log 2) (by linarith)
  calc ∑ i ∈ 𝒮, Real.exp (-κ * σ i)
      = ∑ D ∈ 𝒮.image C, ∑ i ∈ 𝒮 with C i = D, Real.exp (-κ * σ i) :=
        (Finset.sum_fiberwise_of_maps_to (fun i hi => Finset.mem_image_of_mem C hi) _).symm
    _ ≤ ∑ D ∈ 𝒮.image C, ∑ _i ∈ 𝒮 with C _i = D, Real.exp (-κ * τ D) := by
        refine Finset.sum_le_sum fun D _ => Finset.sum_le_sum fun i hi => ?_
        obtain ⟨hi𝒮, hD⟩ := Finset.mem_filter.1 hi
        subst hD
        exact Real.exp_le_exp.2 (by nlinarith [hτσ i hi𝒮])
    _ ≤ ∑ D ∈ 𝒮.image C, Real.exp (c * Real.log 2) *
          Real.exp (-(κ - c * Real.log 2) * τ D) := by
        refine Finset.sum_le_sum fun D _ => ?_
        rw [Finset.sum_const, nsmul_eq_mul]
        refine (mul_le_mul_of_nonneg_right (hfib D) (Real.exp_pos _).le).trans ?_
        rw [← Real.exp_add, ← Real.exp_add]
        refine Real.exp_le_exp.2 ?_
        have := Real.log_nonneg (show (1 : ℝ) ≤ 2 by norm_num)
        nlinarith [hτcard D]
    _ = Real.exp (c * Real.log 2) * ∑ D ∈ 𝒮.image C, Real.exp (-(κ - c * Real.log 2) * τ D) :=
        (Finset.mul_sum ..).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left hcount (Real.exp_pos _).le

end SimpleGraph
