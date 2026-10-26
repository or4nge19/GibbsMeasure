/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.MeasureTheory.Constructions.Polish.Basic

/-!
# Borel graphs

A measurable set of pairs on which the first projection is injective is the graph of a measurable
function over its (measurable) projection, in standard Borel spaces
(`MeasurableSet.exists_measurable_eq_of_injOn_fst`); in particular a function with measurable
graph is measurable (`measurable_of_measurableSet_graph`). Both are consequences of the
Lusin–Souslin theorem (`Measurable.measurableEmbedding`).

This is the selection used when a minimiser is unique: no measurable selection theorem
(Kuratowski–Ryll-Nardzewski, not in Mathlib) is needed once the set of pairs `(datum, minimiser)`
is measurable and the minimiser is unique.
-/

@[expose] public section

open Set MeasureTheory

variable {α β : Type*} [MeasurableSpace α] [StandardBorelSpace α] [MeasurableSpace β]
  [StandardBorelSpace β]

/-- **A measurable set with injective first projection is a measurable graph** (Lusin–Souslin):
its projection is measurable, and it is contained in the graph of a measurable function. -/
theorem MeasurableSet.exists_measurable_eq_of_injOn_fst [Nonempty β] {s : Set (α × β)}
    (hs : MeasurableSet s) (hinj : InjOn Prod.fst s) :
    MeasurableSet (Prod.fst '' s) ∧ ∃ f : α → β, Measurable f ∧ ∀ p ∈ s, f p.1 = p.2 := by
  refine ⟨hs.image_of_measurable_injOn measurable_fst hinj, ?_⟩
  rcases isEmpty_or_nonempty s with hs0 | hs0
  · exact ⟨fun _ ↦ Classical.arbitrary β, measurable_const, fun p hp ↦ (hs0.false ⟨p, hp⟩).elim⟩
  have := hs.standardBorel
  have hg : MeasurableEmbedding fun q : s ↦ (q : α × β).1 :=
    (measurable_fst.comp measurable_subtype_coe).measurableEmbedding fun q q' h ↦
      Subtype.ext (hinj q.2 q'.2 h)
  obtain ⟨g', hg', hcomp⟩ := hg.exists_measurable_extend measurable_id fun _ ↦ hs0
  refine ⟨fun a ↦ ((g' a : s) : α × β).2,
    measurable_snd.comp (measurable_subtype_coe.comp hg'), fun p hp ↦ ?_⟩
  have h := congrFun hcomp ⟨p, hp⟩
  simp only [Function.comp_apply, id_eq] at h
  simp [h]

/-- **A function with measurable graph is measurable** (between standard Borel spaces). -/
theorem measurable_of_measurableSet_graph {f : α → β}
    (hf : MeasurableSet {p : α × β | p.2 = f p.1}) : Measurable f := by
  rcases isEmpty_or_nonempty α with hα | hα
  · exact Subsingleton.measurable
  have : Nonempty β := ⟨f (Classical.arbitrary α)⟩
  obtain ⟨-, g, hg, hgf⟩ := hf.exists_measurable_eq_of_injOn_fst fun p hp q hq h ↦ by
    simp only [mem_ofPred_eq] at hp hq
    exact Prod.ext h (by rw [hp, hq, h])
  have : g = f := funext fun a ↦ hgf (a, f a) rfl
  exact this ▸ hg
