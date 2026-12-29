/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Analysis.Complex.Basic

/-!
# Unique solutions of real linear problems are real

For a real form `β` nondegenerate on `ker G`: `conj_eq_self_of_nondegenerate`,
`apply_conj_eq_conj_apply_of_nondegenerate`.
-/

@[expose] public section

variable {E F : Type*} [AddCommGroup E] [AddCommGroup F]

/-- The `β`-orthogonal representative of a real class is real. -/
theorem conj_eq_self_of_nondegenerate {σ : E → E} {σF : F → F} {G : E →+ F} {β : E → E → ℂ}
    (hσ : ∀ x, σ (σ x) = x) (hG : ∀ x, G (σ x) = σF (G x)) (hσF : σF 0 = 0)
    (hβ : ∀ δ x y, β δ (x - y) = β δ x - β δ y)
    (hβσ : ∀ δ x, β (σ δ) (σ x) = starRingEnd ℂ (β δ x))
    (hnd : ∀ x, G x = 0 → (∀ δ, G δ = 0 → β δ x = 0) → x = 0) {x : E} (hx : σF (G x) = G x)
    (hβx : ∀ δ, G δ = 0 → β δ x = 0) : σ x = x := by
  refine sub_eq_zero.1 (hnd _ ?_ fun δ hδ ↦ ?_)
  · rw [map_sub, hG, hx, sub_self]
  · have hσδ : G (σ δ) = 0 := by rw [hG, hδ, hσF]
    have h1 : β δ (σ x) = 0 := by
      calc β δ (σ x) = β (σ (σ δ)) (σ x) := by rw [hσ]
        _ = starRingEnd ℂ (β (σ δ) x) := hβσ _ _
        _ = 0 := by rw [hβx _ hσδ, map_zero]
    rw [hβ, h1, hβx δ hδ, sub_zero]

/-- A map into `ker G` with `β (δ, 𝔊 w) = p (δ, w)` on `ker G`, for real `β` and `p`, commutes
with the real structures. -/
theorem apply_conj_eq_conj_apply_of_nondegenerate {Y : Type*} {σ : E → E} {σY : Y → Y}
    {G : E →+ F} {β : E → E → ℂ} {p : E → Y → ℂ} {𝔊 : Y → E} (hσ : ∀ x, σ (σ x) = x)
    (hσY : ∀ w, σY (σY w) = w) (hG : ∀ x, G x = 0 → G (σ x) = 0)
    (hβ : ∀ δ x y, β δ (x - y) = β δ x - β δ y)
    (hβσ : ∀ δ x, β (σ δ) (σ x) = starRingEnd ℂ (β δ x))
    (hp : ∀ δ w, p (σ δ) (σY w) = starRingEnd ℂ (p δ w))
    (hnd : ∀ x, G x = 0 → (∀ δ, G δ = 0 → β δ x = 0) → x = 0) (h𝔊K : ∀ w, G (𝔊 w) = 0)
    (h𝔊 : ∀ δ, G δ = 0 → ∀ w, β δ (𝔊 w) = p δ w) (w : Y) : 𝔊 (σY w) = σ (𝔊 w) := by
  refine sub_eq_zero.1 (hnd _ ?_ fun δ hδ ↦ ?_)
  · rw [map_sub, h𝔊K, hG _ (h𝔊K w), sub_zero]
  · have hσδ : G (σ δ) = 0 := hG δ hδ
    have h1 : β δ (σ (𝔊 w)) = p δ (σY w) := by
      calc β δ (σ (𝔊 w)) = β (σ (σ δ)) (σ (𝔊 w)) := by rw [hσ]
        _ = starRingEnd ℂ (β (σ δ) (𝔊 w)) := hβσ _ _
        _ = starRingEnd ℂ (p (σ δ) (σY (σY w))) := by rw [h𝔊 _ hσδ, hσY]
        _ = p δ (σY w) := by rw [hp, Complex.conj_conj]
    rw [hβ, h𝔊 δ hδ, h1, sub_self]

/-- info:
'conj_eq_self_of_nondegenerate'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms conj_eq_self_of_nondegenerate

/-- info:
'apply_conj_eq_conj_apply_of_nondegenerate'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms apply_conj_eq_conj_apply_of_nondegenerate
