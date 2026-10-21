/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.ChamberGraph
public import GibbsMeasure.Mathlib.GroupTheory.SignedPerm.CoxeterLength

/-!
# Chamber labels over one photon site are at most nine internal bonds apart

In three dimensions the internal bonds of the chamber graph (types `0, 1, 2`, the walls through the
photon site) are the simple reflections of `B₃` (`AffineSignedPerm.wallReflection_castSucc_two`).
Two sites over the same photon site differ by a signed permutation
(`AffineSignedPerm.inv_mul_eq_inr_of_translationPart_eq`), and every signed permutation is a
product of at most `9` simple reflections (`SignedPerm.exists_length_le_nine_prod_eq`, the length
of the longest element of `B₃`). Hence any two chamber labels in one cluster are joined by at most
nine internal bonds (`AffineSignedPerm.exists_internal_word_of_translationPart_eq`), and their
graph distance is at most nine (`AffineSignedPerm.dist_chamberGraph_le_nine`).
-/

@[expose] public section

open Equiv SemidirectProduct

namespace AffineSignedPerm

/-- The internal wall reflections in three dimensions are the simple reflections of `B₃`. -/
theorem wallReflection_castSucc_two (i : Fin 3) :
    wallReflection (n := 2) i.castSucc = inr (SignedPerm.coxeterGenThree i) := by
  fin_cases i <;> rfl

/-- Two elements with the same translation part differ by a signed permutation. -/
theorem inv_mul_eq_inr_of_translationPart_eq {ι : Type*} {g h : AffineSignedPerm ι}
    (hgh : translationPart g = translationPart h) : g⁻¹ * h = inr (g⁻¹ * h).right := by
  have h0 : translationPart (g⁻¹ * h) = 0 := by
    rw [translationPart_mul, translationPart_inv, hgh, inv_right, neg_add_cancel]
  conv_lhs => rw [← inl_left_mul_inr_right (g⁻¹ * h)]
  have : (g⁻¹ * h).left = 1 := h0
  rw [this, map_one, one_mul]

/-- **Chamber labels in one cluster are joined by at most nine internal bonds**: if `g` and `h`
have the same photon site, then `h = g s_{i₁} ⋯ s_{i_k}` with `k ≤ 9` internal wall reflections. -/
theorem exists_internal_word_of_translationPart_eq {g h : AffineSignedPerm (Fin 3)}
    (hgh : translationPart g = translationPart h) :
    ∃ l : List (Fin 3), l.length ≤ 9 ∧
      g * (l.map fun i ↦ wallReflection (n := 2) i.castSucc).prod = h := by
  obtain ⟨l, hl, hprod⟩ := SignedPerm.exists_length_le_nine_prod_eq (g⁻¹ * h).right
  refine ⟨l, hl, ?_⟩
  have : (l.map fun i ↦ wallReflection (n := 2) i.castSucc).prod = g⁻¹ * h := by
    rw [inv_mul_eq_inr_of_translationPart_eq hgh, ← hprod, map_list_prod, List.map_map]
    congr 1
    exact List.map_congr_left fun i _ ↦ wallReflection_castSucc_two i
  rw [this, mul_inv_cancel_left]

/-- A word in the wall reflections is a walk in the chamber graph. -/
theorem exists_walk_length_eq {n : ℕ} (g : AffineSignedPerm (Fin (n + 1))) :
    ∀ l : List (Fin (n + 2)), ∃ p : (chamberGraph n).Walk g
      (g * (l.map wallReflection).prod), p.length = l.length
  | [] => ⟨SimpleGraph.Walk.nil.copy rfl (by simp), by simp⟩
  | i :: l => by
    obtain ⟨p, hp⟩ := exists_walk_length_eq (g * wallReflection i) l
    refine ⟨SimpleGraph.Walk.cons (chamberGraph_adj.2 ⟨i, rfl⟩) (p.copy rfl (by simp [mul_assoc])),
      by simp [hp]⟩

/-- The chamber labels over one photon site are at graph distance at most nine. -/
theorem dist_chamberGraph_le_nine {g h : AffineSignedPerm (Fin 3)}
    (hgh : translationPart g = translationPart h) : (chamberGraph 2).dist g h ≤ 9 := by
  obtain ⟨l, hl, rfl⟩ := exists_internal_word_of_translationPart_eq hgh
  obtain ⟨p, hp⟩ := exists_walk_length_eq g (l.map Fin.castSucc)
  have e : (l.map Fin.castSucc).map (wallReflection (n := 2)) =
      l.map fun i ↦ wallReflection (n := 2) i.castSucc := by rw [List.map_map]; rfl
  refine (SimpleGraph.dist_le (p.copy rfl (by rw [e]))).trans ?_
  rw [SimpleGraph.Walk.length_copy, hp, List.length_map]
  exact hl

end AffineSignedPerm
