/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Nat.ModEq
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Algebra.Group.Nat.Defs
public import Mathlib.Algebra.Module.NatInt

/-!
# A common shift of residues away from the ends

If `2 k q < ℓ`, some `a < ℓ` moves `k` residues `p i + a mod ℓ` into `[q, ℓ - 1 - q]`
(`Nat.exists_add_mod_margin`): each residue excludes at most `2q` of the `ℓ` shifts.
-/

@[expose] public section

namespace Nat

/-- **One direction of the placement**: if `2 k q < ℓ`, some `a < ℓ` moves the `k` residues
`p i + a mod ℓ` into `[q, ℓ - 1 - q]`. -/
theorem exists_add_mod_margin {k ℓ q : ℕ} (p : Fin k → ℕ) (h : k * (2 * q) < ℓ) :
    ∃ a < ℓ, ∀ i, q ≤ (p i + a) % ℓ ∧ (p i + a) % ℓ + q < ℓ := by
  classical
  have hℓ : 0 < ℓ := by omega
  by_contra hcon
  push Not at hcon
  set bad : Fin k → Finset ℕ := fun i ↦ (Finset.range ℓ).filter fun a ↦
    ¬ (q ≤ (p i + a) % ℓ ∧ (p i + a) % ℓ + q < ℓ) with hbad
  have hcover : Finset.range ℓ ⊆ Finset.univ.biUnion bad := by
    intro a ha
    obtain ⟨i, hi⟩ := hcon a (Finset.mem_range.1 ha)
    refine Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, Finset.mem_filter.2 ⟨ha, ?_⟩⟩
    intro h'
    exact absurd (hi h'.1) (not_le.2 h'.2)
  have hS : ((Finset.range ℓ).filter fun r ↦ ¬ (q ≤ r ∧ r + q < ℓ)).card ≤ 2 * q := by
    have hsub : ((Finset.range ℓ).filter fun r ↦ ¬ (q ≤ r ∧ r + q < ℓ)) ⊆
        Finset.range q ∪ Finset.Ico (ℓ - q) ℓ := by
      intro r hr
      simp only [Finset.mem_filter, Finset.mem_range, not_and_or, not_le, not_lt] at hr
      simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]
      omega
    refine (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans ?_)
    simp only [Finset.card_range, Nat.card_Ico]
    omega
  have hcard : ∀ i, (bad i).card ≤ 2 * q := fun i ↦ by
    refine (Finset.card_le_card_of_injOn (fun a ↦ (p i + a) % ℓ) (fun a ha ↦ ?_)
      (fun a ha a' ha' he ↦ ?_)).trans hS
    · simp only [hbad, Finset.coe_filter, Set.mem_ofPred_eq, Finset.mem_range] at ha
      simp only [Finset.coe_filter, Finset.mem_range, Set.mem_ofPred_eq]
      exact ⟨Nat.mod_lt _ hℓ, ha.2⟩
    · simp only [hbad, Finset.coe_filter, Finset.mem_range, Set.mem_ofPred_eq] at ha ha'
      have hm : a % ℓ = a' % ℓ := Nat.ModEq.add_left_cancel' (p i) he
      rwa [Nat.mod_eq_of_lt ha.1, Nat.mod_eq_of_lt ha'.1] at hm
  have := (Finset.card_le_card hcover).trans (Finset.card_biUnion_le.trans
    (Finset.sum_le_sum fun i _ ↦ hcard i))
  simp only [Finset.card_range, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul] at this
  omega

end Nat
