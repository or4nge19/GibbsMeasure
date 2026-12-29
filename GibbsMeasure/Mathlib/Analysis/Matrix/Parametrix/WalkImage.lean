/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.Matrix.Parametrix
public import GibbsMeasure.Mathlib.LinearAlgebra.Matrix.WeightedImage

/-!
# Weighted images of walk products summed over the lifts of a walk

For a map `q : κ → κ₁` of index sets (the projection of the corners of a cover onto those of the
base), the lifts of a walk `ω` of `κ₁` are the walks `ω'` of `κ` with `q ∘ ω' = ω`. The sum over
the lifts of the walk products `P ω'₀ T ω'₁ ⋯ T ω'ₘ` is the product of the sums over the lifts of
the single corners (`Parametrix.sum_filter_comp_walkProd_cons`); hence, if the sums over the lifts
of a corner of the pieces and of the defects are the `w`-weighted images of those of the base, so
is the sum over the lifts of a walk of the walk products (`Matrix.IsWeightedImage.sum_walkProd`).
-/

@[expose] public section

open Finset

namespace Parametrix

variable {κ κ₁ 𝒜 : Type*} [Fintype κ] [DecidableEq κ₁] [Semiring 𝒜]

/-- **The lifts of a walk split at its first corner**: the sum over the lifts `ω'` of a walk `ω` of
length `m + 2` of `P ω'₀ T ω'₁ ⋯` is the sum over the lifts of `ω₀` of `P` times the sum over the
lifts of the tail of `ω` of the walk products of `T`. -/
theorem sum_filter_comp_walkProd_cons (q : κ → κ₁) (P T : κ → 𝒜) {m : ℕ} (ω : Fin (m + 2) → κ₁) :
    ∑ ω' ∈ univ.filter (fun ω' : Fin (m + 2) → κ ↦ q ∘ ω' = ω), walkProd P T ω' =
      (∑ k ∈ univ.filter (fun k ↦ q k = ω 0), P k) *
        ∑ ω' ∈ univ.filter (fun ω' : Fin (m + 1) → κ ↦ q ∘ ω' = Fin.tail ω), walkProd T T ω' := by
  have hiff : ∀ (k : κ) (ω' : Fin (m + 1) → κ),
      q ∘ (Fin.cons k ω' : Fin (m + 2) → κ) = ω ↔ q k = ω 0 ∧ q ∘ ω' = Fin.tail ω :=
    fun k ω' ↦ by
      constructor
      · intro h
        exact ⟨by simpa using congrFun h 0,
          funext fun i ↦ by simpa [Fin.tail] using congrFun h i.succ⟩
      · rintro ⟨h0, h1⟩
        funext i
        refine Fin.cases ?_ (fun i ↦ ?_) i
        · simpa using h0
        · simpa [Fin.tail] using congrFun h1 i
  have hL : ∑ ω' : Fin (m + 2) → κ, (if q ∘ ω' = ω then walkProd P T ω' else 0) =
      ∑ p : κ × (Fin (m + 1) → κ),
        if q ∘ (Fin.cons p.1 p.2 : Fin (m + 2) → κ) = ω then P p.1 * walkProd T T p.2 else 0 :=
    (Fintype.sum_equiv (Fin.consEquiv fun _ ↦ κ) _ _ fun p ↦ by
      simp only [Fin.consEquiv, Equiv.coe_fn_mk, walkProd_cons]).symm
  rw [Finset.sum_filter, hL, Fintype.sum_prod_type, Finset.sum_mul_sum, Finset.sum_filter]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  by_cases hk : q k = ω 0
  · rw [ite_eq_left hk, Finset.sum_filter]
    exact Finset.sum_congr rfl fun ω' _ ↦ by simp only [hiff, hk, true_and]
  · rw [ite_eq_right hk]
    exact Finset.sum_eq_zero fun ω' _ ↦ ite_eq_right fun h ↦ hk ((hiff k ω').1 h).1

end Parametrix

namespace Matrix

open Parametrix

variable {ι ι' R : Type*} [Fintype ι] [Fintype ι'] [DecidableEq ι] [DecidableEq ι'] [CommRing R]
  {π : ι' → ι}
  {w : ι' → R} {κ κ₁ : Type*} [Fintype κ] [DecidableEq κ₁]

/-- **The sum over the lifts of a walk of the walk products is a weighted image**: if for every
corner `k₁` the sums over its lifts of the pieces `P` and of the defects `T` are the `w`-weighted
images of `P₁ k₁` and `T₁ k₁`, then for every walk `ω` the sum over its lifts of
`P ω'₀ T ω'₁ ⋯ T ω'ₘ` is the `w`-weighted image of `P₁ ω₀ T₁ ω₁ ⋯ T₁ ωₘ`
(`IsWeightedImage.mul` along the walk). -/
theorem IsWeightedImage.sum_walkProd (q : κ → κ₁) {P T : κ → Matrix ι' ι' R}
    {P₁ T₁ : κ₁ → Matrix ι ι R}
    (hP : ∀ k₁, IsWeightedImage π w (∑ k ∈ univ.filter (fun k ↦ q k = k₁), P k) (P₁ k₁))
    (hT : ∀ k₁, IsWeightedImage π w (∑ k ∈ univ.filter (fun k ↦ q k = k₁), T k) (T₁ k₁))
    (m : ℕ) (ω : Fin (m + 1) → κ₁) :
    IsWeightedImage π w
      (∑ ω' ∈ univ.filter (fun ω' : Fin (m + 1) → κ ↦ q ∘ ω' = ω), walkProd P T ω')
      (walkProd P₁ T₁ ω) := by
  induction m generalizing P P₁ with
  | zero =>
    have h : ∑ ω' ∈ univ.filter (fun ω' : Fin 1 → κ ↦ q ∘ ω' = ω), walkProd P T ω' =
        ∑ k ∈ univ.filter (fun k ↦ q k = ω 0), P k := by
      rw [Finset.sum_filter, Finset.sum_filter]
      refine Fintype.sum_equiv (Equiv.funUnique (Fin 1) κ) _ _ fun ω' ↦ ?_
      have hi : q ∘ ω' = ω ↔ q (ω' 0) = ω 0 :=
        ⟨fun h ↦ congrFun h 0, fun h ↦ funext fun i ↦ by rw [Fin.fin_one_eq_zero i]; exact h⟩
      simp only [Equiv.funUnique_apply, Fin.default_eq_zero, hi, walkProd_zero]
    rw [h, walkProd_zero]
    exact hP (ω 0)
  | succ m ih =>
    have hω : walkProd P₁ T₁ ω = P₁ (ω 0) * walkProd T₁ T₁ (Fin.tail ω) := by
      conv_lhs => rw [← Fin.cons_self_tail ω]
      exact walkProd_cons P₁ T₁ (ω 0) (Fin.tail ω)
    rw [sum_filter_comp_walkProd_cons q P T ω, hω]
    exact (hP (ω 0)).mul (ih (P := T) (P₁ := T₁) hT (Fin.tail ω))

end Matrix
