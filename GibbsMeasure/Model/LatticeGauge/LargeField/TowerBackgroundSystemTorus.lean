/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.ReducedRows

/-!
# The domain sequence with the torus as first domain

The source admits a first domain equal to the torus (T. Bałaban, CMP 96 (1984), 223, p. 224: "we
admit the case when some domains Ω_j are equal to T_η"); there the bonds with at least one end point
in the first domain, the source's bond set, are all bonds, which are also the inner bonds of the
torus. For a domain sequence `Ω`, the sequence `Function.update Ω 0 univ` with the first domain
replaced by the torus:

* `IsDomainSequence.update_zero_univ`: is a domain sequence with the same constants;
* `reducedRows_update_zero_univ`: its reduced rows are its retained rows.

Every statement on the background system of the new-average chart with the domain sequence a binder
(`LargeField.RegionActionGaugeIdentity`, `LargeField.TowerBackgroundSystemCurrent`) applies at this
sequence, where its reading of the bonds is the source's.
-/

@[expose] public section

open Finset

namespace LatticeGauge

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {L N k M : ℕ} [NeZero L] [NeZero N] {ϱ : ℝ}

/-- **The first domain replaced by the torus** (T. Bałaban, CMP 96 (1984), 223, p. 224: "we admit
the case when some domains Ω_j are equal to T_η"): if `Ω` is a domain sequence, so is
`Function.update Ω 0 univ`, with the same side `M` and separation `ϱ`. -/
theorem IsDomainSequence.update_zero_univ {Ω : ℕ → Finset (ι → ZMod (towerSize L N k))}
    (hΩ : IsDomainSequence L N k M ϱ Ω) :
    IsDomainSequence L N k M ϱ (Function.update Ω 0 univ) where
  antitone j hj := by
    rcases Nat.eq_zero_or_pos j with rfl | hpos
    · rw [Function.update_self]
      exact Finset.subset_univ _
    · rw [Function.update_of_ne (Nat.add_one_ne_zero j), Function.update_of_ne hpos.ne']
      exact hΩ.antitone j hj
  cubes j hj x y hxy hx := by
    rcases Nat.eq_zero_or_pos j with rfl | hpos
    · rw [Function.update_self]
      exact Finset.mem_univ y
    · rw [Function.update_of_ne hpos.ne'] at hx ⊢
      exact hΩ.cubes j hj x y hxy hx
  separated j hj x hx y hy := by
    rcases Nat.eq_zero_or_pos j with rfl | hpos
    · rw [Function.update_self] at hx
      exact absurd (Finset.mem_univ x) hx
    · rw [Function.update_of_ne hpos.ne'] at hx
      rw [Function.update_of_ne (Nat.add_one_ne_zero j)] at hy
      exact hΩ.separated j hj x hx y hy

namespace LargeField

/-- **With the torus as first domain the reduced rows are the retained rows**: every end point of a
retained bond of level `i` is a level-`i` site whose block meets the torus (the proof of
`reducedRows_univ`, which is the case of the constant sequence). -/
theorem reducedRows_update_zero_univ {K : ℕ} (Ω : ℕ → Finset (BareSite ι L N K)) :
    reducedRows L N K (Function.update Ω 0 univ) =
      retainedBonds L N K (Function.update Ω 0 univ) := by
  funext i
  refine Finset.filter_true_of_mem fun b _ ↦ ?_
  rw [Function.update_self]
  exact ⟨Finset.mem_image.2 ⟨levelEmbedN L N K i b.site, Finset.mem_univ _,
      towerIndex_levelEmbedN (Nat.le_of_lt_succ i.2) _⟩,
    Finset.mem_image.2 ⟨levelEmbedN L N K i (b.site + Pi.single b.dir 1), Finset.mem_univ _,
      towerIndex_levelEmbedN (Nat.le_of_lt_succ i.2) _⟩⟩

end LargeField

end LatticeGauge
