/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.Matrix.Parametrix.WalkImage
public import GibbsMeasure.Mathlib.Analysis.Matrix.Parametrix.Polymer

/-!
# Weighted images of series and of polymer parts grouped by projection

For a projection `π : ι' → ι` and a weight `w`, the weighted images (`Matrix.IsWeightedImage`)
pass to summable series, and the polymer parts of a walk expansion on a cover, grouped by the
projection of their supports, are the weighted images of the polymer parts of the projected walk
expansion, as soon as the walk products are, walk by walk.

* `Matrix.IsWeightedImage.zero`: the image of `0`.
* `Matrix.IsWeightedImage.tsum`: termwise images of two summable families give the image of the
  sums.
* `Parametrix.walkSupport_comp`: the support of a projected walk is the image of the support,
  for cube supports compatible with the projection.
* `Matrix.IsWeightedImage.sum_polymerPart_image`: REDUCTION on the summability of the two walk
  series at the given supports (premises `hS`, `hS₁`): if for every walk `ω₁` of the base the sum
  over its lifts of the walk terms is the image of the walk term of `ω₁`, and the supports are
  compatible (`(supp ω).image p = supp₁ (q ∘ ω)`), then the sum of the polymer parts of the cover
  over the supports `Z` with `p Z = Z₁` is the image of the polymer part of the base at `Z₁`.
-/

@[expose] public section

open Finset

namespace Parametrix

variable {κ κ₁ c c₁ : Type*} [DecidableEq c] [DecidableEq c₁]

/-- **The support of a projected walk is the image of the support**: for cube supports with
`X₁ (q k) = p '' X k`, `X₁` along `q ∘ ω` is the image of `X` along `ω`. -/
theorem walkSupport_comp {X : κ → Finset c} {X₁ : κ₁ → Finset c₁} (q : κ → κ₁) (p : c → c₁)
    (hX : ∀ k, X₁ (q k) = (X k).image p) {m : ℕ} (ω : Fin (m + 1) → κ) :
    walkSupport X₁ (q ∘ ω) = (walkSupport X ω).image p := by
  unfold walkSupport
  rw [Finset.biUnion_image]
  exact Finset.biUnion_congr rfl fun i _ ↦ hX (ω i.succ)

/-- **The support of a projected walk with its first cube** is the image of the support:
`X₁ (q ω₀) ∪ X₁ along q ∘ ω` is the image of `X ω₀ ∪ X along ω` (the supports of
`Matrix.polymerKernel` in the walk expansion of a perturbation). -/
theorem image_union_walkSupport {X : κ → Finset c} {X₁ : κ₁ → Finset c₁} (q : κ → κ₁)
    (p : c → c₁) (hX : ∀ k, X₁ (q k) = (X k).image p) {m : ℕ} (ω : Fin (m + 1) → κ) :
    (X (ω 0) ∪ walkSupport X ω).image p = X₁ ((q ∘ ω) 0) ∪ walkSupport X₁ (q ∘ ω) := by
  rw [Finset.image_union, walkSupport_comp q p hX, Function.comp_apply, hX]

end Parametrix

namespace Matrix

variable {ι ι' R : Type*} [Fintype ι] [Fintype ι'] [DecidableEq ι] [DecidableEq ι']

section CommRing

variable [CommRing R] {π : ι' → ι} {w : ι' → R}

omit [Fintype ι] [DecidableEq ι'] in
/-- The image of `0` is `0`. -/
theorem IsWeightedImage.zero : IsWeightedImage π w (0 : Matrix ι' ι' R) 0 := fun s j ↦ by
  simp

omit [Fintype ι] [DecidableEq ι'] in
/-- **The image of a series**: if `A b` is the `w`-weighted image of `A₁ b` for every `b` and
both families are summable, then `∑' b, A b` is the weighted image of `∑' b, A₁ b`. -/
theorem IsWeightedImage.tsum [TopologicalSpace R] [IsTopologicalRing R] [T2Space R] {β : Type*}
    {A : β → Matrix ι' ι' R} {A₁ : β → Matrix ι ι R} (h : ∀ b, IsWeightedImage π w (A b) (A₁ b))
    (hA : Summable A) (hA₁ : Summable A₁) :
    IsWeightedImage π w (∑' b, A b) (∑' b, A₁ b) := by
  intro s j
  have hs : ∀ t, Summable fun b ↦ A b s t := fun t ↦ Pi.summable.1 (Pi.summable.1 hA s) t
  have hs₁ : Summable fun b ↦ A₁ b (π s) j := Pi.summable.1 (Pi.summable.1 hA₁ (π s)) j
  have hA' : ∀ t, (∑' b, A b) s t = ∑' b, A b s t := fun t ↦
    (congrFun (Pi.tsum_apply (x := s) hA) t).trans (Pi.tsum_apply (x := t) (Pi.summable.1 hA s))
  have hA₁' : (∑' b, A₁ b) (π s) j = ∑' b, A₁ b (π s) j :=
    (congrFun (Pi.tsum_apply (x := π s) hA₁) j).trans
      (Pi.tsum_apply (x := j) (Pi.summable.1 hA₁ (π s)))
  calc ∑ t with π t = j, (∑' b, A b) s t * w t
      = ∑ t with π t = j, ∑' b, A b s t * w t := Finset.sum_congr rfl fun t _ ↦ by
        rw [hA' t, (hs t).tsum_mul_right]
    _ = ∑' b, ∑ t with π t = j, A b s t * w t :=
        (Summable.tsum_finsetSum fun t _ ↦ (hs t).mul_right (w t)).symm
    _ = ∑' b, w s * A₁ b (π s) j := tsum_congr fun b ↦ h b s j
    _ = w s * (∑' b, A₁ b) (π s) j := by rw [hs₁.tsum_mul_left, hA₁']

end CommRing

section Polymer

variable {R : Type*} [NormedField R] [CompleteSpace R] {π : ι' → ι} {w : ι' → R}
  {κ κ₁ c c₁ : Type*} [Fintype κ] [Finite κ₁] [DecidableEq κ₁] [Fintype c] [DecidableEq c]
  [DecidableEq c₁]

omit [Fintype ι] [DecidableEq ι'] in
/-- **The polymer parts of a cover, grouped by the projection of their supports, are images**
(REDUCTION on the summability of the two walk series at the supports, premises `hS`, `hS₁`):
for walks `ω` of the cover and `ω₁` of the base (indexed by their length), supports compatible
with the projections (`(supp ω).image p = supp₁ (q ∘ ω)`), and walk terms whose sums over the
lifts of every walk of the base are the `w`-weighted images of its walk terms (`hG`), the sum of
the polymer parts `∑_{supp ω = Z} G ω` of the cover over the supports `Z` with `p Z = Z₁` is the
`w`-weighted image of the polymer part `∑_{supp₁ ω₁ = Z₁} G₁ ω₁` of the base. -/
theorem IsWeightedImage.sum_polymerPart_image [Finite ι] (q : κ → κ₁) (p : c → c₁)
    (supp : (m : ℕ) × (Fin (m + 1) → κ) → Finset c)
    (supp₁ : (m : ℕ) × (Fin (m + 1) → κ₁) → Finset c₁)
    (hsupp : ∀ m (ω : Fin (m + 1) → κ), (supp ⟨m, ω⟩).image p = supp₁ ⟨m, q ∘ ω⟩)
    {G : (m : ℕ) × (Fin (m + 1) → κ) → Matrix ι' ι' R}
    {G₁ : (m : ℕ) × (Fin (m + 1) → κ₁) → Matrix ι ι R}
    (hG : ∀ m (ω₁ : Fin (m + 1) → κ₁), IsWeightedImage π w
      (∑ ω ∈ univ.filter (fun ω : Fin (m + 1) → κ ↦ q ∘ ω = ω₁), G ⟨m, ω⟩) (G₁ ⟨m, ω₁⟩))
    (Z₁ : Finset c₁) (hS : ∀ Z, Summable fun ω ↦ if supp ω = Z then G ω else 0)
    (hS₁ : Summable fun ω ↦ if supp₁ ω = Z₁ then G₁ ω else 0) :
    IsWeightedImage π w
      (∑ Z ∈ univ.filter (fun Z : Finset c ↦ Z.image p = Z₁), Parametrix.polymerPart supp G Z)
      (Parametrix.polymerPart supp₁ G₁ Z₁) := by
  have := Fintype.ofFinite ι
  have := Fintype.ofFinite κ₁
  have hfin : ∀ ω, ∑ Z ∈ univ.filter (fun Z : Finset c ↦ Z.image p = Z₁),
      (if supp ω = Z then G ω else 0) = if (supp ω).image p = Z₁ then G ω else 0 := fun ω ↦ by
    simp only [Finset.sum_ite_eq, Finset.mem_filter, Finset.mem_univ, true_and]
  have hsum : Summable fun ω ↦ if (supp ω).image p = Z₁ then G ω else 0 :=
    (summable_sum fun Z _ ↦ hS Z).congr hfin
  have h1 : ∑ Z ∈ univ.filter (fun Z : Finset c ↦ Z.image p = Z₁),
      Parametrix.polymerPart supp G Z = ∑' ω, if (supp ω).image p = Z₁ then G ω else 0 := by
    unfold Parametrix.polymerPart
    rw [← Summable.tsum_finsetSum fun Z _ ↦ hS Z]
    exact tsum_congr hfin
  have hfib : ∀ m, ∑ ω : Fin (m + 1) → κ,
      (if (supp ⟨m, ω⟩).image p = Z₁ then G ⟨m, ω⟩ else 0) =
      ∑ ω₁ : Fin (m + 1) → κ₁, if supp₁ ⟨m, ω₁⟩ = Z₁ then
        ∑ ω ∈ univ.filter (fun ω : Fin (m + 1) → κ ↦ q ∘ ω = ω₁), G ⟨m, ω⟩ else 0 := fun m ↦ by
    rw [← Finset.sum_fiberwise univ (fun ω : Fin (m + 1) → κ ↦ q ∘ ω)]
    refine Finset.sum_congr rfl fun ω₁ _ ↦ ?_
    by_cases hZ : supp₁ ⟨m, ω₁⟩ = Z₁
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hZ)]
      refine Finset.sum_congr rfl fun ω hω ↦ ?_
      rw [hsupp, (Finset.mem_filter.1 hω).2, ite_eq_left_of_eq_true _ _ (eq_true hZ)]
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hZ)]
      refine Finset.sum_eq_zero fun ω hω ↦ ?_
      rw [hsupp, (Finset.mem_filter.1 hω).2, ite_eq_right_of_eq_false _ _ (eq_false hZ)]
  have hσ : Summable fun m ↦ ∑ ω : Fin (m + 1) → κ,
      (if (supp ⟨m, ω⟩).image p = Z₁ then G ⟨m, ω⟩ else 0) := by
    simpa only [tsum_fintype] using hsum.sigma
  have hσ₁ : Summable fun m ↦ ∑ ω₁ : Fin (m + 1) → κ₁,
      (if supp₁ ⟨m, ω₁⟩ = Z₁ then G₁ ⟨m, ω₁⟩ else 0) := by
    simpa only [tsum_fintype] using hS₁.sigma
  rw [h1, Parametrix.polymerPart, hsum.tsum_sigma, hS₁.tsum_sigma]
  simp only [tsum_fintype]
  refine IsWeightedImage.tsum (fun m ↦ ?_) hσ hσ₁
  rw [hfib m]
  refine IsWeightedImage.sum _ fun ω₁ _ ↦ ?_
  by_cases hZ : supp₁ ⟨m, ω₁⟩ = Z₁
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hZ), ite_eq_left_of_eq_true _ _ (eq_true hZ)]
    exact hG m ω₁
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hZ), ite_eq_right_of_eq_false _ _ (eq_false hZ)]
    exact IsWeightedImage.zero

end Polymer

end Matrix
