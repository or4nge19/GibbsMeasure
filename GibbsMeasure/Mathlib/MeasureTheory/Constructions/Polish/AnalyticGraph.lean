/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.MeasureTheory.Constructions.Polish.Basic

/-!
# A function with an analytic graph is Borel

For `f : X → Y` between Polish spaces with their Borel σ-algebras, if the graph of `f` is an
analytic set then `f` is measurable (`measurable_of_analyticSet_graph`): the preimage of a Borel
set `s` is the projection of the analytic set `graph f ∩ (univ ×ˢ s)`, its complement the
projection of `graph f ∩ (univ ×ˢ sᶜ)`, and a set which is analytic with an analytic complement is
Borel (Suslin's theorem, `MeasureTheory.AnalyticSet.measurableSet_of_compl`). Conversely the graph
of a measurable function is analytic (`measurable_iff_analyticSet_graph`).

This makes a function Borel without a measurable selection theorem when it is the unique value of
a Borel relation: the image of a Borel set by a measurable map is analytic
(`MeasurableSet.analyticSet_image`).
-/

@[expose] public section

open Set MeasureTheory

variable {X Y : Type*} [TopologicalSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X]
  [TopologicalSpace Y] [PolishSpace Y] [MeasurableSpace Y] [BorelSpace Y]

/-- **The preimages of the Borel sets by a function with an analytic graph are analytic.** -/
theorem analyticSet_preimage_of_analyticSet_graph {f : X → Y}
    (hf : AnalyticSet (range fun x ↦ (x, f x))) {s : Set Y} (hs : MeasurableSet s) :
    AnalyticSet (f ⁻¹' s) := by
  have h1 : AnalyticSet ((range fun x ↦ (x, f x)) ∩ (univ ×ˢ s)) := by
    rw [inter_eq_iInter]
    refine AnalyticSet.iInter fun b ↦ ?_
    cases b
    · exact (MeasurableSet.univ.prod hs).analyticSet
    · exact hf
  have e : f ⁻¹' s = Prod.fst '' ((range fun x ↦ (x, f x)) ∩ (univ ×ˢ s)) := by
    ext x
    simp only [mem_preimage, mem_image, mem_inter_iff, mem_range, mem_prod, mem_univ, true_and]
    constructor
    · intro hx
      exact ⟨(x, f x), ⟨⟨x, rfl⟩, hx⟩, rfl⟩
    · rintro ⟨_, ⟨⟨y, rfl⟩, hy⟩, rfl⟩
      exact hy
  rw [e]
  exact h1.image_of_continuous continuous_fst

/-- **A function between Polish spaces with an analytic graph is measurable** (Suslin's theorem
on the preimages, `analyticSet_preimage_of_analyticSet_graph`). -/
theorem measurable_of_analyticSet_graph {f : X → Y}
    (hf : AnalyticSet (range fun x ↦ (x, f x))) : Measurable f := fun s hs ↦
  AnalyticSet.measurableSet_of_compl (analyticSet_preimage_of_analyticSet_graph hf hs)
    (by rw [← preimage_compl]; exact analyticSet_preimage_of_analyticSet_graph hf hs.compl)

/-- **The graph of a measurable function between Polish spaces is analytic**: it is the image of
`univ` by the measurable map `x ↦ (x, f x)` (`MeasurableSet.analyticSet_image`). -/
theorem analyticSet_graph_of_measurable {f : X → Y} (hf : Measurable f) :
    AnalyticSet (range fun x ↦ (x, f x)) := by
  rw [← image_univ]
  exact MeasurableSet.univ.analyticSet_image (measurable_id.prodMk hf)

/-- **A function between Polish spaces is measurable iff its graph is analytic.** -/
theorem measurable_iff_analyticSet_graph {f : X → Y} :
    Measurable f ↔ AnalyticSet (range fun x ↦ (x, f x)) :=
  ⟨analyticSet_graph_of_measurable, measurable_of_analyticSet_graph⟩
