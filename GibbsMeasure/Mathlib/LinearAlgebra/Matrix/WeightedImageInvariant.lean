/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.LinearAlgebra.Matrix.WeightedImage

/-!
# Weighted images of invariant matrices

For a projection `π : ι' → ι` and a family of permutations `f : G → ι' ≃ ι'` that move every point
along its fibre and reach each point of a fibre from any other for exactly one index (a free and
transitive action on the fibres, as the deck transformations of a finite cover), an invariant
matrix `A` on `ι'` is the image with weight `1` (`Matrix.IsWeightedImage`) of the matrix `A₁` on
`ι` as soon as its sums over the products of two fibres are `|G|` times the entries of `A₁`.

* `Matrix.IsWeightedImage.of_sum_filter_sum_filter`.
* `Matrix.sum_filter_sum_filter_transpose_mul_mul`: the sums over pairs of fibres of a
  congruence `Q'ᵀ W' Q'` by a matrix that intertwines the sums over the fibres are those of
  `Qᵀ W Q` as soon as the sums of `W'` over pairs of fibres are those of `W`.
-/

@[expose] public section

namespace Matrix

variable {ι ι' R G : Type*} [Fintype ι] [Fintype ι'] [DecidableEq ι] [DecidableEq ι'] [Field R]
  [CharZero R] [Fintype G]

omit [Fintype ι] [DecidableEq ι'] in
/-- **The image of an invariant matrix from its sums over pairs of fibres**: let a family
`f : G → ι' ≃ ι'` of permutations, indexed by a finite type, move every point along its fibre of
`π` (`π (f g s) = π s`) and reach every point of the fibre of `s` from `s` for exactly one `g`,
and let `A` be invariant (`A (f g s) (f g t) = A s t`). If the sum of `A` over the product of the
fibres of `π s` and of `j` is `|G| A₁(π s, j)`, then `A` is the image of `A₁` with weight `1`:
`∑_{π t = j} A(s, t) = A₁(π s, j)`. The sum over the fibre of `π s` is `|G|` times the sum at `s`,
by the invariance. -/
theorem IsWeightedImage.of_sum_filter_sum_filter (π : ι' → ι) (f : G → ι' ≃ ι')
    (hπ : ∀ g s, π (f g s) = π s) (hfib : ∀ s s', π s' = π s → ∃! g, f g s = s')
    {A : Matrix ι' ι' R} {A₁ : Matrix ι ι R} (hA : ∀ g s t, A (f g s) (f g t) = A s t)
    (hsum : ∀ s j, ∑ s' with π s' = π s, ∑ t with π t = j, A s' t =
      (Fintype.card G : R) * A₁ (π s) j) :
    IsWeightedImage π 1 A A₁ := by
  intro s j
  simp only [Pi.one_apply, mul_one, one_mul]
  have hG : (Fintype.card G : R) ≠ 0 := by
    obtain ⟨g, -, -⟩ := hfib s s rfl
    have : Nonempty G := ⟨g⟩
    exact Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have hinv : ∀ g, ∑ t with π t = j, A (f g s) t = ∑ t with π t = j, A s t := by
    intro g
    refine Finset.sum_equiv (f g).symm (fun t ↦ ?_) (fun t _ ↦ ?_)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [← hπ g ((f g).symm t), Equiv.apply_symm_apply]
    · rw [← hA g s ((f g).symm t), Equiv.apply_symm_apply]
  have hfs : ∑ g : G, ∑ t with π t = j, A (f g s) t =
      ∑ s' with π s' = π s, ∑ t with π t = j, A s' t := by
    refine Finset.sum_bij (fun g _ ↦ f g s) (fun g _ ↦ ?_) (fun g₁ _ g₂ _ h ↦ ?_)
      (fun s' hs' ↦ ?_) (fun g _ ↦ rfl)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact hπ g s
    · exact (hfib s (f g₂ s) (hπ g₂ s)).unique h rfl
    · obtain ⟨g, hg, -⟩ := hfib s s' (Finset.mem_filter.1 hs').2
      exact ⟨g, Finset.mem_univ _, hg⟩
  have key := hsum s j
  rw [← hfs, Finset.sum_congr rfl fun g _ ↦ hinv g, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul] at key
  exact mul_left_cancel₀ hG key

open scoped Matrix in
/-- **Sums over pairs of fibres of a congruence**: let `π : α' → α`, `ρ : β' → β`, and let `Q'`
intertwine the sums over the fibres, `∑_{π t = y} Q' b t = Q (ρ b) y`. If the sums of `W'` over the
pairs of fibres of `ρ` are `g W`, the sums of `Q'ᵀ W' Q'` over the pairs of fibres of `π` are
`g Qᵀ W Q`: with the matrices `Π` of the fibres, `Πᵀ (Q'ᵀ W' Q') Π = (Q' Π)ᵀ W' (Q' Π)`. -/
theorem sum_filter_sum_filter_transpose_mul_mul {α α' β β' R : Type*} [Fintype α'] [Fintype β]
    [Fintype β'] [DecidableEq α] [DecidableEq β] [CommSemiring R] (π : α' → α) (ρ : β' → β)
    {Q' : Matrix β' α' R} {Q : Matrix β α R} {W' : Matrix β' β' R} {W : Matrix β β R} {g : R}
    (hQ : ∀ b y, ∑ t with π t = y, Q' b t = Q (ρ b) y)
    (hW : ∀ c c', ∑ b with ρ b = c, ∑ b' with ρ b' = c', W' b b' = g * W c c') (y y' : α) :
    ∑ t with π t = y, ∑ t' with π t' = y', (Q'ᵀ * W' * Q') t t' = g * (Qᵀ * W * Q) y y' := by
  let Pα : Matrix α' α R := Matrix.of fun t z ↦ if π t = z then 1 else 0
  let Pβ : Matrix β' β R := Matrix.of fun b c ↦ if ρ b = c then 1 else 0
  have hα : ∀ (X : Matrix α' α' R) (z z' : α),
      ∑ t with π t = z, ∑ t' with π t' = z', X t t' = (Pαᵀ * X * Pα) z z' := fun X z z' ↦ by
    simp only [Pα, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, ite_mul, one_mul,
      zero_mul, mul_ite, mul_one, mul_zero, ← Finset.sum_filter]
    exact Finset.sum_comm
  have hβ : ∀ (X : Matrix β' β' R) (z z' : β),
      ∑ t with ρ t = z, ∑ t' with ρ t' = z', X t t' = (Pβᵀ * X * Pβ) z z' := fun X z z' ↦ by
    simp only [Pβ, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, ite_mul, one_mul,
      zero_mul, mul_ite, mul_one, mul_zero, ← Finset.sum_filter]
    exact Finset.sum_comm
  have hQm : Q' * Pα = Pβ * Q := by
    ext b z
    have l1 : ∑ t, Q' b t * Pα t z = ∑ t with π t = z, Q' b t := by
      simp only [Pα, Matrix.of_apply, mul_ite, mul_one, mul_zero, ← Finset.sum_filter]
    have l2 : ∑ c, Pβ b c * Q c z = Q (ρ b) z := by
      simp only [Pβ, Matrix.of_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
        Finset.mem_univ, ↓reduceIte]
    rw [Matrix.mul_apply, Matrix.mul_apply, l1, l2, hQ]
  have hWm : Pβᵀ * W' * Pβ = g • W := by
    ext c c'
    rw [← hβ, hW, Matrix.smul_apply, smul_eq_mul]
  rw [hα]
  calc (Pαᵀ * (Q'ᵀ * W' * Q') * Pα) y y' = ((Q' * Pα)ᵀ * W' * (Q' * Pα)) y y' := by
        simp only [Matrix.transpose_mul, Matrix.mul_assoc]
    _ = ((Pβ * Q)ᵀ * W' * (Pβ * Q)) y y' := by rw [hQm]
    _ = (Qᵀ * (Pβᵀ * W' * Pβ) * Q) y y' := by simp only [Matrix.transpose_mul, Matrix.mul_assoc]
    _ = g * (Qᵀ * W * Q) y y' := by
        rw [hWm, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul]

end Matrix

/-! ### Axiom guards -/

/-- info:
'Matrix.IsWeightedImage.of_sum_filter_sum_filter' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Matrix.IsWeightedImage.of_sum_filter_sum_filter

/-- info:
'Matrix.sum_filter_sum_filter_transpose_mul_mul' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Matrix.sum_filter_sum_filter_transpose_mul_mul
