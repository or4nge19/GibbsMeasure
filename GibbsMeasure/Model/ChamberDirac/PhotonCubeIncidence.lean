/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.ChamberDirac.CubePoincare

/-! # The number of photon links incident to a cube -/

@[expose] public section

noncomputable section

open Finset Function

namespace AffineSignedPerm

/-- Each direction has at most `ℓ^(n+1)` links starting in the cube and another
`ℓ^n` arriving from outside across its lower face. Valid for any periodic quotient,
including quotients where the cube overlaps itself. -/
theorem card_links_meeting_photonCube_le {n : ℕ} {X : Type*} [AddCommGroup X]
    [Fintype X] [DecidableEq X] (p : (Fin (n + 1) → ℤ) →+ X) (x₀ : X) (ℓ : ℕ) [NeZero ℓ] :
    let E := photonCube p x₀ ℓ
    (univ.filter fun l : X × Fin (n + 1) ↦ l.1 ∈ E ∨ l.1 + p (Pi.single l.2 1) ∈ E).card ≤
      (n + 1) * (ℓ ^ (n + 1) + ℓ ^ n) := by
  intro E
  let F := fun c : Fin (n + 1) × (Fin n → Fin ℓ) ↦
    (photonCubeSite p x₀ ℓ (c.1.insertNth 0 c.2) - p (Pi.single c.1 1), c.1)
  let T := E ×ˢ (univ : Finset (Fin (n + 1)))
  have hcover : (univ.filter fun l : X × Fin (n + 1) ↦
      l.1 ∈ E ∨ l.1 + p (Pi.single l.2 1) ∈ E) ⊆ T ∪ univ.image F := by
    rintro ⟨x, μ⟩ hx
    apply mem_union.mpr
    rcases (mem_filter.mp hx).2 with hx | hx
    · exact Or.inl (mem_product.mpr ⟨hx, mem_univ μ⟩)
    · obtain ⟨z, _, hz⟩ := mem_image.mp hx
      by_cases h0 : z μ = 0
      · right
        refine mem_image.mpr ⟨(μ, μ.removeNth z), mem_univ _, ?_⟩
        have hi : μ.insertNth (0 : Fin ℓ) (μ.removeNth z) = z :=
          Fin.insertNth_eq_iff.2 ⟨h0.symm, rfl⟩
        simp only [F, hi, hz, add_sub_cancel_right]
      · left
        have hpos : 0 < (z μ : ℕ) := Nat.pos_of_ne_zero fun e ↦ h0 (Fin.ext e)
        let z' := update z μ (⟨(z μ : ℕ) - 1, (Nat.sub_le ..).trans_lt (z μ).isLt⟩ : Fin ℓ)
        have ha : (z' μ : ℕ) + 1 = z μ := by simp [z', Nat.sub_add_cancel hpos]
        have hm : (z' μ : ℕ) + 1 < ℓ := ha.trans_lt (z μ).isLt
        have he : update z' μ ⟨z' μ + 1, hm⟩ = z := by
          funext i
          by_cases hi : i = μ
          · subst i; exact Fin.ext (by simpa only [update_self])
          · simp [z', hi]
        have hh := photonCubeSite_update p x₀ z' μ hm
        rw [he, hz] at hh
        exact mem_product.mpr
          ⟨mem_image.mpr ⟨z', mem_univ _, (add_right_cancel hh).symm⟩, mem_univ _⟩
  have hE : E.card ≤ ℓ ^ (n + 1) := by
    calc
      _ ≤ (univ : Finset (Fin (n + 1) → Fin ℓ)).card := card_image_le
      _ = _ := by simp
  calc
    _ ≤ _ := card_le_card hcover
    _ ≤ T.card + (univ.image F).card := card_union_le ..
    _ ≤ T.card + (univ : Finset (Fin (n + 1) × (Fin n → Fin ℓ))).card :=
      Nat.add_le_add_left card_image_le _
    _ ≤ _ := by
      simp only [T, card_product, card_univ, Fintype.card_fin, Fintype.card_prod, Fintype.card_fun]
      nlinarith only [Nat.mul_le_mul_left (n + 1) hE]

end AffineSignedPerm

/-- info: 'AffineSignedPerm.card_links_meeting_photonCube_le'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms AffineSignedPerm.card_links_meeting_photonCube_le
