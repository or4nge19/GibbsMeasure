/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.Matrix.Parametrix.ChartImage
public import GibbsMeasure.Mathlib.Analysis.Matrix.Parametrix.Left
public import GibbsMeasure.Mathlib.Analysis.Matrix.Parametrix.PolymerImage

/-!
# Weighted images of left walk expansions

The left walk terms `T ωₘ ⋯ T ω₁ P ω₀` of a left parametrix expansion, summed over the lifts of a
walk, are weighted images when the sums over the lifts of the single corners are
(`Matrix.IsWeightedImage.sum_walkProdLeft`, by the split at the first corner
`Parametrix.sum_filter_comp_walkProdLeft_cons`). With weights of square one the transpose of a
chart-supported family summed over the lifts is the weighted image of the transpose
(`Matrix.IsWeightedImage.transpose_sum_of_charts`): the hypotheses of
`Matrix.IsWeightedImage.sum_of_charts` are symmetric up to the weights. The left walk series at a
support converge (`Matrix.summable_polymerKernelLeft`).
-/

@[expose] public section

open Finset
open scoped NNReal

namespace Parametrix

variable {κ κ₁ 𝒜 : Type*} [Fintype κ] [DecidableEq κ₁] [Semiring 𝒜]

/-- **The lifts of a left walk split at its first corner**: the sum over the lifts `ω'` of a walk
`ω` of length `m + 2` of `T ω'ₘ ⋯ T ω'₁ P ω'₀` is the sum over the lifts of the tail of `ω` of the
left walk terms of `T` times the sum over the lifts of `ω₀` of `P`. -/
theorem sum_filter_comp_walkProdLeft_cons (q : κ → κ₁) (P T : κ → 𝒜) {m : ℕ}
    (ω : Fin (m + 2) → κ₁) :
    ∑ ω' ∈ univ.filter (fun ω' : Fin (m + 2) → κ ↦ q ∘ ω' = ω), walkProdLeft P T ω' =
      (∑ ω' ∈ univ.filter (fun ω' : Fin (m + 1) → κ ↦ q ∘ ω' = Fin.tail ω),
        walkProdLeft T T ω') * ∑ k ∈ univ.filter (fun k ↦ q k = ω 0), P k := by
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
  have hL : ∑ ω' : Fin (m + 2) → κ, (if q ∘ ω' = ω then walkProdLeft P T ω' else 0) =
      ∑ p : κ × (Fin (m + 1) → κ),
        if q ∘ (Fin.cons p.1 p.2 : Fin (m + 2) → κ) = ω then walkProdLeft T T p.2 * P p.1
        else 0 :=
    (Fintype.sum_equiv (Fin.consEquiv fun _ ↦ κ) _ _ fun p ↦ by
      simp only [Fin.consEquiv, Equiv.coe_fn_mk, walkProdLeft_cons]).symm
  rw [Finset.sum_filter, hL, Fintype.sum_prod_type]
  conv_rhs => rw [Finset.sum_mul_sum, Finset.sum_comm]
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  by_cases hk : q k = ω 0
  · rw [ite_eq_left hk, Finset.sum_filter]
    exact Finset.sum_congr rfl fun ω' _ ↦ by simp only [hiff, hk, true_and]
  · rw [ite_eq_right hk]
    exact Finset.sum_eq_zero fun ω' _ ↦ ite_eq_right fun h ↦ hk ((hiff k ω').1 h).1

end Parametrix

namespace Matrix

open Parametrix

section Walk

variable {ι ι' R : Type*} [Fintype ι] [Fintype ι'] [DecidableEq ι] [DecidableEq ι'] [CommRing R]
  {π : ι' → ι} {w : ι' → R} {κ κ₁ : Type*} [Fintype κ] [DecidableEq κ₁]

/-- **The sum over the lifts of a walk of the left walk terms is a weighted image**: if for every
corner `k₁` the sums over its lifts of the pieces `P` and of the defects `T` are the `w`-weighted
images of `P₁ k₁` and `T₁ k₁`, then for every walk `ω` the sum over its lifts of
`T ω'ₘ ⋯ T ω'₁ P ω'₀` is the `w`-weighted image of `T₁ ωₘ ⋯ T₁ ω₁ P₁ ω₀`
(`IsWeightedImage.mul` along the walk, from the last corner). -/
theorem IsWeightedImage.sum_walkProdLeft (q : κ → κ₁) {P T : κ → Matrix ι' ι' R}
    {P₁ T₁ : κ₁ → Matrix ι ι R}
    (hP : ∀ k₁, IsWeightedImage π w (∑ k ∈ univ.filter (fun k ↦ q k = k₁), P k) (P₁ k₁))
    (hT : ∀ k₁, IsWeightedImage π w (∑ k ∈ univ.filter (fun k ↦ q k = k₁), T k) (T₁ k₁))
    (m : ℕ) (ω : Fin (m + 1) → κ₁) :
    IsWeightedImage π w
      (∑ ω' ∈ univ.filter (fun ω' : Fin (m + 1) → κ ↦ q ∘ ω' = ω), walkProdLeft P T ω')
      (walkProdLeft P₁ T₁ ω) := by
  induction m generalizing P P₁ with
  | zero =>
    have h : ∑ ω' ∈ univ.filter (fun ω' : Fin 1 → κ ↦ q ∘ ω' = ω), walkProdLeft P T ω' =
        ∑ k ∈ univ.filter (fun k ↦ q k = ω 0), P k := by
      rw [Finset.sum_filter, Finset.sum_filter]
      refine Fintype.sum_equiv (Equiv.funUnique (Fin 1) κ) _ _ fun ω' ↦ ?_
      have hi : q ∘ ω' = ω ↔ q (ω' 0) = ω 0 :=
        ⟨fun h ↦ congrFun h 0, fun h ↦ funext fun i ↦ by rw [Fin.fin_one_eq_zero i]; exact h⟩
      simp only [Equiv.funUnique_apply, Fin.default_eq_zero, hi, walkProdLeft_zero]
    rw [h, walkProdLeft_zero]
    exact hP (ω 0)
  | succ m ih =>
    have hω : walkProdLeft P₁ T₁ ω = walkProdLeft T₁ T₁ (Fin.tail ω) * P₁ (ω 0) := by
      conv_lhs => rw [← Fin.cons_self_tail ω]
      exact walkProdLeft_cons P₁ T₁ (ω 0) (Fin.tail ω)
    rw [sum_filter_comp_walkProdLeft_cons q P T ω, hω]
    exact (ih (P := T) (P₁ := T₁) hT (Fin.tail ω)).mul (hP (ω 0))

end Walk

section Charts

variable {ι ι' m' κ R : Type*} [DecidableEq ι] [CommRing R]

/-- **The transpose of the sum over the lifts of a chart-supported family is a weighted image**:
under the hypotheses of `IsWeightedImage.sum_of_charts` and for weights of square one
(`w a w a = 1`), `(∑_{c ∈ S} A_c)ᵀ` is the `w`-weighted image of `A₁ᵀ`: the agreement along the
charts reads `A_c a b = w(a) w(b) A₁(π a, π b)`, which is symmetric in `(a, b)`. -/
theorem IsWeightedImage.transpose_sum_of_charts [Fintype ι'] {π : ι' → ι} {w : ι' → R}
    (S : Finset κ) (e : κ → m' ≃. ι') (e₁ : m' ≃. ι) {A : κ → Matrix ι' ι' R}
    {A₁ : Matrix ι ι R} (hw : ∀ a, w a * w a = 1)
    (hcompat : ∀ c ∈ S, ∀ x a, e c x = some a → e₁ x = some (π a))
    (hdom : ∀ c ∈ S, ∀ x i, e₁ x = some i → ∃ a, e c x = some a)
    (hex : ∀ x a, e₁ x = some (π a) → ∃ c ∈ S, e c x = some a)
    (huniq : ∀ c ∈ S, ∀ c' ∈ S, ∀ x a, e c x = some a → e c' x = some a → c = c')
    (hsupp : ∀ c ∈ S, ∀ a b, A c a b ≠ 0 → (∃ x, e c x = some a) ∧ ∃ y, e c y = some b)
    (hsupp₁ : ∀ i j, A₁ i j ≠ 0 → (∃ x, e₁ x = some i) ∧ ∃ y, e₁ y = some j)
    (halong : ∀ c ∈ S, ∀ x y a b, e c x = some a → e c y = some b →
      A c a b * w b = w a * A₁ (π a) (π b)) :
    IsWeightedImage π w (∑ c ∈ S, A c)ᵀ A₁ᵀ := by
  rw [Matrix.transpose_sum]
  refine IsWeightedImage.sum_of_charts S e e₁ hcompat hdom hex huniq
    (fun c hc a b h ↦ (hsupp c hc b a h).symm) (fun i j h ↦ (hsupp₁ j i h).symm)
    (fun c hc x y a b hx hy ↦ ?_)
  have h := halong c hc y x b a hy hx
  simp only [Matrix.transpose_apply]
  calc A c b a * w b = A c b a * w a * w a * w b := by rw [mul_assoc (A c b a), hw, mul_one]
    _ = w b * A₁ (π b) (π a) * w a * w b := by rw [h]
    _ = w a * A₁ (π b) (π a) * (w b * w b) := by ring
    _ = w a * A₁ (π b) (π a) := by rw [hw, mul_one]

end Charts

section Summable

variable {ι κ X R : Type*} [Fintype ι] [Fintype X] [DecidableEq X] [DecidableEq κ]
  [NormedRing R] [NormedSpace ℝ R] [CompleteSpace R] {w : X → X → ℝ≥0} {C q : ℝ≥0}

/-- **The series of a left polymer kernel converges absolutely**: for majorants
`‖∑ P‖_w ≤ C`, `‖∑ T‖_w ≤ q < 1` the left walk terms of support `Z` are summable. -/
theorem summable_polymerKernelLeft (hw0 : ∀ x y, w x y ≠ 0)
    (hw : ∀ x y z, w x z ≤ w x y * w y z) (supp : (k : ℕ) × (Fin (k + 1) → ι) → Finset κ)
    (P T : ι → Matrix X X R) (hP : weightedRowNorm w (∑ i, (P i).map (‖·‖)) ≤ C)
    (hT : weightedRowNorm w (∑ i, (T i).map (‖·‖)) ≤ q) (hq : q < 1) (Z : Finset κ) :
    Summable fun ω : (k : ℕ) × (Fin (k + 1) → ι) ↦
      if supp ω = Z then walkProdLeft P T ω.2 else 0 :=
  summable_polymerPart (γ := fun k ↦ Fin (k + 1) → ι) (G := fun ω ↦ walkProdLeft P T ω.2) hw0
    (weightedRowNorm_sum_map_norm_walkProdLeft_le_mul_pow hw P T hP hT) hq supp Z

end Summable

end Matrix
