/-
Copyright (c) 2026 Axiomatic AI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.MeasureTheory.MeasurableSpace.Embedding
public import Mathlib.Data.Set.Sigma

/-!
# Measurability on a disjoint union

The σ-algebra of `Σ a, β a` is `⨅ a, map (Sigma.mk a)`: a set is measurable exactly when every
fibre is, over an index type of any cardinality. Each `Sigma.mk a` is a measurable embedding, and a
function out of `Σ a, β a` is measurable exactly when each of its restrictions is.

Ported from QuantumlibCore, `QuantumlibCore/ToMathlib/MeasureTheory/MeasurableSpace/Sigma.lean`
(branch `minlos-pin`, commit `939d3ddd`); only the closure needed here is copied.
-/

@[expose] public section

open Set

variable {ι γ : Type*} {β : ι → Type*} [∀ a, MeasurableSpace (β a)] [MeasurableSpace γ]

theorem measurableSet_sigma_iff {s : Set (Σ a, β a)} :
    MeasurableSet s ↔ ∀ a, MeasurableSet (Sigma.mk a ⁻¹' s) :=
  MeasurableSpace.measurableSet_iInf

@[fun_prop]
theorem measurable_sigmaMk (a : ι) : Measurable (Sigma.mk (β := β) a) :=
  fun _ hs => measurableSet_sigma_iff.1 hs a

theorem measurable_sigma_iff {f : (Σ a, β a) → γ} :
    Measurable f ↔ ∀ a, Measurable fun b => f ⟨a, b⟩ :=
  ⟨fun hf a => hf.comp (measurable_sigmaMk a), fun hf _ ht =>
    measurableSet_sigma_iff.2 fun a => hf a ht⟩

theorem MeasurableSet.sigmaMk_image {a : ι} {t : Set (β a)} (ht : MeasurableSet t) :
    MeasurableSet (Sigma.mk a '' t) := by
  classical
  refine measurableSet_sigma_iff.2 fun b => ?_
  by_cases h : b = a
  · subst h
    rwa [preimage_image_eq _ sigma_mk_injective]
  · rw [preimage_image_sigmaMk_of_ne h]
    exact .empty

theorem measurableEmbedding_sigmaMk (a : ι) : MeasurableEmbedding (Sigma.mk (β := β) a) :=
  ⟨sigma_mk_injective, measurable_sigmaMk a, fun _ => MeasurableSet.sigmaMk_image⟩
