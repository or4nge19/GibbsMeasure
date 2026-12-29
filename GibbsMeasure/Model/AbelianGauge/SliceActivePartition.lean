/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.SliceWeyl
public import GibbsMeasure.Model.AbelianGauge.FluxSectorSplitting

/-!
# Active insertion links and their complement

Disjoint local link families at one time, together with the remaining torus links
lifted by their integer representatives, partition every spatial link.
-/

@[expose] public section

noncomputable section

open CubicalCell RandomField

namespace AbelianGauge

/-- The actual active subfamily and the integer lifts of its complementary links
partition all spatial links. Empty active families and empty supports are allowed. -/
theorem bijective_sum_elim_activeLinkCompl
    {T α : Type*} {n : ℕ} (m : Fin n → ℕ) [∀ i, NeZero (m i)]
    {S : α → Type*} (timeOf : α → T)
    (L : ∀ a, S a → (Fin n → ℤ) × Fin n)
    (hL : ∀ a, Function.Injective fun σ ↦ (linkEquiv
      (Fintype.linearCombination ℤ (torusSteps m) (L a σ).1, (L a σ).2) :
        CubicalCell (∀ i, ZMod (m i)) (Fin n) 1))
    (hdL : ∀ a b, timeOf a = timeOf b → a ≠ b → ∀ σ υ,
      (linkEquiv (Fintype.linearCombination ℤ (torusSteps m) (L a σ).1, (L a σ).2) :
        CubicalCell (∀ i, ZMod (m i)) (Fin n) 1) ≠
      linkEquiv (Fintype.linearCombination ℤ (torusSteps m) (L b υ).1, (L b υ).2))
    (time : T) :
    let Y := ∀ i, ZMod (m i)
    let φ := Fintype.linearCombination ℤ (torusSteps m)
    let links := fun a σ ↦ (linkEquiv (φ (L a σ).1, (L a σ).2) :
      CubicalCell Y (Fin n) 1)
    let Compl := {b : CubicalCell Y (Fin n) 1 |
      ¬ ∃ a, timeOf a = time ∧ ∃ σ, links a σ = b}
    Function.Bijective (Sum.elim
      (fun σ : Sigma (fun a : {a // timeOf a = time} ↦ S a.val) ↦ links σ.1.val σ.2)
      fun b : Compl ↦ (⟨φ (fun i ↦ (b.val.site i).val), b.val.dirs⟩ :
        CubicalCell Y (Fin n) 1)) := by
  intro Y φ links Compl
  have hrep (b : CubicalCell Y (Fin n) 1) :
      (⟨φ (fun i ↦ (b.site i).val), b.dirs⟩ : CubicalCell Y (Fin n) 1) = b := by
    congr 1
    ext i
    change (∑ j, ((b.site j).val : ℤ) • Pi.single j (1 : ZMod (m j))) i = b.site i
    rw [Finset.sum_apply, Finset.sum_eq_single i]
    · simp
    · intro j _ hji
      rw [Pi.smul_apply, Pi.single_eq_of_ne hji.symm, smul_zero]
    · simp
  have hinj : Function.Injective
      (fun σ : Sigma (fun a : {a // timeOf a = time} ↦ S a.val) ↦ links σ.1.val σ.2) := by
    rintro ⟨a, σ⟩ ⟨b, υ⟩ heq
    have hab : a = b := by
      apply Subtype.ext
      by_contra hne
      exact hdL a.val b.val (a.property.trans b.property.symm) hne σ υ heq
    subst b
    exact congrArg (Sigma.mk a) (hL a.val heq)
  refine ⟨?_, ?_⟩
  · rintro (σ | b) (υ | c) heq
    · exact congrArg Sum.inl (hinj heq)
    · exact (c.property ⟨σ.1.val, σ.1.property, σ.2, heq.trans (hrep c.val)⟩).elim
    · exact (b.property ⟨υ.1.val, υ.1.property, υ.2, heq.symm.trans (hrep b.val)⟩).elim
    · exact congrArg Sum.inr (Subtype.ext ((hrep b.val).symm.trans (heq.trans (hrep c.val))))
  · intro b
    by_cases hb : ∃ a, timeOf a = time ∧ ∃ σ, links a σ = b
    · obtain ⟨a, ha, σ, rfl⟩ := hb
      exact ⟨Sum.inl ⟨⟨a, ha⟩, σ⟩, rfl⟩
    · exact ⟨Sum.inr ⟨b, hb⟩, hrep b⟩

end AbelianGauge
