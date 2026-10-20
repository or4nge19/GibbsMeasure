/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Analysis.Complex.Exponential

/-!
# Weighted sums over the covers of a finite set

Let `𝒞` be a finite family of nonempty finite sets, `w ≥ 0` a weight on `𝒞` and `u` a finite set.
The *covers* of `u` from `𝒞` are the subfamilies `𝒟 ⊆ 𝒞` with `⋃ 𝒟 = u` (`𝒟.biUnion id = u`; no
disjointness, no order, no repetition). If every point of `u` lies in sets of `𝒞` of total weight
at most `K`, and each set `s` is further weighted by `ε ^ #s` with `0 ≤ ε ≤ 1`, then

* `Finset.sum_cover_prod_pow_card_mul_le`:
  `∑_{𝒟 cover of u} ∏_{s ∈ 𝒟} ε ^ #s w s ≤ (ε e^K) ^ #u`;
* `Finset.sum_cover_prod_pow_card_mul_le_one`: the sum is at most `1` when `ε e^K ≤ 1`.

Proof: a cover has `∑_{s ∈ 𝒟} #s ≥ #u`, so `∏ ε ^ #s ≤ ε ^ #u`; the covers are subfamilies of the
sets of `𝒞` inside `u`, and the sum of `∏_{s ∈ 𝒟} w s` over all those subfamilies is
`∏ (1 + w s) ≤ exp (∑ w s) ≤ exp (#u K)`, every nonempty `s ⊆ u` being counted at one of its
points.

This is the family sum of Bałaban, CMP 116 (2.29), `∑_D ∏_{Y ∈ D} α₆ e^{-δκ d_k(Y)} ≤ 1` over the
families `D` of distinct localization domains with union a fixed domain `Y₀` ("proved many times
… by a simple modification of the argument in [26]", not proved there). Neither connectedness of
`u` nor of the sets of `𝒞` is used: these enter only through `K`, which for connected sets of a
graph of bounded degree is the domain count (`SimpleGraph.sum_exp_neg_mul_le_of_card_le`, and
`SimpleGraph.sum_cover_prod_exp_neg_mul_le_one` for the form with a size function).

The hypotheses are needed. With `∅ ∈ 𝒞` the empty set may be added to any cover, multiplying the
sum by `1 + w ∅`. With `ε > 1` and `u = {a, b}`, `𝒞 = {{a}, {b}, u}`, the cover `𝒞` itself
contributes `ε ⁴ w {a} w {b} w u`, which exceeds `ε ² e^{2K}` for large `ε`.
-/

@[expose] public section

open scoped Finset

namespace Finset

variable {α : Type*} [DecidableEq α]

/-- **Weighted sum over the covers of a finite set** (Bałaban, CMP 116 (2.29)). Let `𝒞` be a
finite family of nonempty sets with weights `w ≥ 0`, of total weight at most `K` through each
point of `u`, and let `0 ≤ ε ≤ 1`. Then the subfamilies `𝒟 ⊆ 𝒞` with union `u` satisfy
`∑_𝒟 ∏_{s ∈ 𝒟} ε ^ #s w s ≤ (ε e^K) ^ #u`. -/
theorem sum_cover_prod_pow_card_mul_le {𝒞 : Finset (Finset α)} (h𝒞 : ∅ ∉ 𝒞)
    {w : Finset α → ℝ} (hw : ∀ s ∈ 𝒞, 0 ≤ w s) (u : Finset α) {ε K : ℝ} (hε₀ : 0 ≤ ε)
    (hε₁ : ε ≤ 1) (hK : ∀ a ∈ u, ∑ s ∈ 𝒞 with a ∈ s, w s ≤ K) :
    ∑ 𝒟 ∈ 𝒞.powerset with 𝒟.biUnion id = u, ∏ s ∈ 𝒟, ε ^ #s * w s ≤
      (ε * Real.exp K) ^ #u := by
  set 𝒞' := 𝒞.filter (· ⊆ u) with h𝒞'
  have hw' : ∀ s ∈ 𝒞', 0 ≤ w s := fun s hs => hw s (mem_filter.1 hs).1
  -- a cover pays `ε` at least once per point of `u`
  have hcover : ∀ 𝒟 ∈ {𝒟 ∈ 𝒞.powerset | 𝒟.biUnion id = u},
      ∏ s ∈ 𝒟, ε ^ #s * w s ≤ ε ^ #u * ∏ s ∈ 𝒟, w s := by
    intro 𝒟 h𝒟
    rw [mem_filter, mem_powerset] at h𝒟
    rw [prod_mul_distrib, prod_pow_eq_pow_sum]
    refine mul_le_mul_of_nonneg_right ?_ (prod_nonneg fun s hs => hw s (h𝒟.1 hs))
    exact pow_le_pow_of_le_one hε₀ hε₁ (h𝒟.2 ▸ card_biUnion_le)
  -- every set of `𝒞'` is counted at one of its points
  have hsum : ∑ s ∈ 𝒞', w s ≤ #u * K := by
    calc ∑ s ∈ 𝒞', w s ≤ ∑ s ∈ 𝒞', ∑ _a ∈ s, w s := by
          refine sum_le_sum fun s hs => ?_
          have hne : s.Nonempty := nonempty_iff_ne_empty.2 fun h =>
            h𝒞 (h ▸ (mem_filter.1 hs).1)
          rw [sum_const, nsmul_eq_mul]
          exact le_mul_of_one_le_left (hw' s hs) (by exact_mod_cast hne.card_pos)
      _ = ∑ a ∈ u, ∑ s ∈ 𝒞' with a ∈ s, w s := by
          refine sum_comm' fun s a => ?_
          simp only [h𝒞', mem_filter]
          constructor
          · rintro ⟨⟨hs, hsu⟩, ha⟩
            exact ⟨⟨⟨hs, hsu⟩, ha⟩, hsu ha⟩
          · rintro ⟨⟨⟨hs, hsu⟩, ha⟩, -⟩
            exact ⟨⟨hs, hsu⟩, ha⟩
      _ ≤ ∑ _a ∈ u, K := by
          refine sum_le_sum fun a ha => (sum_le_sum_of_subset_of_nonneg ?_ ?_).trans (hK a ha)
          · intro s hs
            simp only [h𝒞', mem_filter] at hs ⊢
            exact ⟨hs.1.1, hs.2⟩
          · intro s hs _
            exact hw s (mem_filter.1 hs).1
      _ = #u * K := by rw [sum_const, nsmul_eq_mul]
  calc ∑ 𝒟 ∈ 𝒞.powerset with 𝒟.biUnion id = u, ∏ s ∈ 𝒟, ε ^ #s * w s
      ≤ ∑ 𝒟 ∈ 𝒞.powerset with 𝒟.biUnion id = u, ε ^ #u * ∏ s ∈ 𝒟, w s := sum_le_sum hcover
    _ ≤ ∑ 𝒟 ∈ 𝒞'.powerset, ε ^ #u * ∏ s ∈ 𝒟, w s := by
        refine sum_le_sum_of_subset_of_nonneg (fun 𝒟 h𝒟 => ?_) fun 𝒟 h𝒟 _ =>
          mul_nonneg (pow_nonneg hε₀ _) (prod_nonneg fun s hs => hw' s (mem_powerset.1 h𝒟 hs))
        rw [mem_filter, mem_powerset] at h𝒟
        exact mem_powerset.2 fun s hs =>
          mem_filter.2 ⟨h𝒟.1 hs, h𝒟.2 ▸ subset_biUnion_of_mem id hs⟩
    _ = ε ^ #u * ∏ s ∈ 𝒞', (1 + w s) := by rw [← mul_sum, prod_one_add]
    _ ≤ ε ^ #u * Real.exp (#u * K) := by
        refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hε₀ _)
        calc ∏ s ∈ 𝒞', (1 + w s) ≤ ∏ s ∈ 𝒞', Real.exp (w s) :=
              prod_le_prod₀ (fun s hs => add_nonneg zero_le_one (hw' s hs))
                fun s _ => (add_comm 1 (w s)).le.trans (Real.add_one_le_exp _)
          _ = Real.exp (∑ s ∈ 𝒞', w s) := (Real.exp_sum _ _).symm
          _ ≤ Real.exp (#u * K) := Real.exp_le_exp.2 hsum
    _ = (ε * Real.exp K) ^ #u := by rw [mul_pow, ← Real.exp_nat_mul]

/-- **Weighted sum over the covers of a finite set, at most `1`** (Bałaban, CMP 116 (2.29)): under
the hypotheses of `sum_cover_prod_pow_card_mul_le` with `ε e^K ≤ 1` in place of `ε ≤ 1`. -/
theorem sum_cover_prod_pow_card_mul_le_one {𝒞 : Finset (Finset α)} (h𝒞 : ∅ ∉ 𝒞)
    {w : Finset α → ℝ} (hw : ∀ s ∈ 𝒞, 0 ≤ w s) (u : Finset α) {ε K : ℝ} (hε₀ : 0 ≤ ε)
    (hεK : ε * Real.exp K ≤ 1) (hK : ∀ a ∈ u, ∑ s ∈ 𝒞 with a ∈ s, w s ≤ K) :
    ∑ 𝒟 ∈ 𝒞.powerset with 𝒟.biUnion id = u, ∏ s ∈ 𝒟, ε ^ #s * w s ≤ 1 := by
  rcases u.eq_empty_or_nonempty with rfl | ⟨a, ha⟩
  · -- the only cover of `∅` is the empty family
    have h : {𝒟 ∈ 𝒞.powerset | 𝒟.biUnion id = ∅} = {∅} := by
      refine eq_singleton_iff_unique_mem.2 ⟨mem_filter.2 ⟨empty_mem_powerset 𝒞, rfl⟩, ?_⟩
      intro 𝒟 h𝒟
      rw [mem_filter, mem_powerset] at h𝒟
      refine eq_empty_of_forall_notMem fun s hs => h𝒞 ?_
      have hs' : s = ∅ := subset_empty.1 (h𝒟.2 ▸ subset_biUnion_of_mem id hs)
      exact hs' ▸ h𝒟.1 hs
    rw [h, sum_singleton, prod_empty]
  · have hK₀ : 0 ≤ K := (sum_nonneg fun s hs => hw s (mem_filter.1 hs).1).trans (hK a ha)
    have hε₁ : ε ≤ 1 := by
      have := mul_le_mul_of_nonneg_left (Real.one_le_exp hK₀) hε₀
      linarith
    exact (sum_cover_prod_pow_card_mul_le h𝒞 hw u hε₀ hε₁ hK).trans
      (pow_le_one₀ (mul_nonneg hε₀ (Real.exp_pos K).le) hεK)

end Finset
