/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Logic.Function.DependsOn
public import Mathlib.Data.Set.Piecewise
public import Mathlib.Data.Set.Lattice.Bounded

/-!
# Gluing fields along an owner map

A family of fields `V : κ → Π i, α i` and an **owner map** `o : ι → κ` define the glued field
`fun i ↦ V (o i) i`, which takes at each coordinate the value of the piece owning it. A family of
**reads** is a family of predicates `P r` on fields, each depending only on its **read set** `S r`
(`DependsOn`). A read is **mixed** by `o` if no single piece owns its whole read set
(`mixedReads`), and the **interface set** of `o` is the union of the mixed read sets
(`glueInterface`).

* `forall_read_of_glue`: every read holds at the glued field if it holds at the owner of each
  unmixed read, and, for each mixed read, at some field agreeing with the glued field on its
  read set. The bounds are unchanged: there is no loss in gluing, and no factor from the number
  of pieces.
* `forall_read_of_glue_of_eqOn_glueInterface`: the same with one collar field `W` for all the
  mixed reads, agreeing with the glued field on the interface set; equivalently, no coordinate of
  the interface set is owned by a piece differing there from `W`.
* `forall_read_piecewise_of_eqOn`: two pieces, `f` on `s` and `g` off `s`, whose difference set
  misses every read set meeting both `s` and its complement.

A read meeting two pieces is not controlled by the reads of the pieces: the collar hypothesis
cannot be dropped (`GibbsMeasure/Model/LatticeGauge/RegularGlue.lean`,
`plaquetteHolonomy_cut_eq` for two flat lattice gauge fields with a nonflat cut;
`GibbsMeasure/Mathlib/Topology/MetricSpace/HolderGlue.lean` for Hölder seminorms).
-/

@[expose] public section

open Set

variable {ι κ R : Type*} {α : ι → Type*}

/-- The reads **mixed** by the owner map `o`: those whose read set is owned by no single piece. -/
def mixedReads (o : ι → κ) (S : R → Set ι) : Set R :=
  {r | ∀ k, ¬S r ⊆ o ⁻¹' {k}}

/-- The **interface set** of the owner map `o`: the union of the read sets of the mixed reads. -/
def glueInterface (o : ι → κ) (S : R → Set ι) : Set ι :=
  ⋃ r ∈ mixedReads o S, S r

theorem subset_glueInterface {o : ι → κ} {S : R → Set ι} {r : R} (hr : r ∈ mixedReads o S) :
    S r ⊆ glueInterface o S :=
  subset_biUnion_of_mem (u := S) hr

theorem not_mem_mixedReads_iff {o : ι → κ} {S : R → Set ι} {r : R} :
    r ∉ mixedReads o S ↔ ∃ k, S r ⊆ o ⁻¹' {k} := by
  simp [mixedReads]

/-- A function depending on `s` takes at the glued field the value it takes at the piece owning
all of `s`. -/
theorem DependsOn.apply_glue_eq {β : Type*} {f : (Π i, α i) → β} {s : Set ι} (hf : DependsOn f s)
    (V : κ → Π i, α i) {o : ι → κ} {k : κ} (hk : s ⊆ o ⁻¹' {k}) :
    f (fun i ↦ V (o i) i) = f (V k) :=
  hf fun i hi ↦ by rw [show o i = k from hk hi]

/-- **Gluing along an owner map** (read congruence). Let each read `P r` depend only on its read
set `S r`. If `P r` holds at the piece owning all of `S r` whenever there is one, and, for each
mixed read, at a collar field agreeing with the glued field on `S r`, then every read holds at the
glued field, with the same bounds. -/
theorem forall_read_of_glue {P : R → (Π i, α i) → Prop} {S : R → Set ι}
    (hP : ∀ r, DependsOn (P r) (S r)) (V : κ → Π i, α i) (o : ι → κ)
    (hmono : ∀ r k, S r ⊆ o ⁻¹' {k} → P r (V k))
    (hmix : ∀ r ∈ mixedReads o S, ∃ H : Π i, α i, P r H ∧ ∀ i ∈ S r, H i = V (o i) i)
    (r : R) : P r fun i ↦ V (o i) i := by
  by_cases h : r ∈ mixedReads o S
  · obtain ⟨H, hH, hHV⟩ := hmix r h
    have hHV' : ∀ i ∈ S r, H i = (fun i ↦ V (o i) i) i := hHV
    exact (hP r hHV').mp hH
  · obtain ⟨k, hk⟩ := not_mem_mixedReads_iff.1 h
    exact ((hP r).apply_glue_eq V hk).mpr (hmono r k hk)

/-- **Gluing with one collar field**: if `W` satisfies the mixed reads and every piece agrees with
`W` on the part of the interface set it owns, `C_o ∩ ⋃ k, (o⁻¹{k} ∩ {V k ≠ W}) = ∅`, then every
read holds at the glued field. -/
theorem forall_read_of_glue_of_eqOn_glueInterface {P : R → (Π i, α i) → Prop}
    {S : R → Set ι} (hP : ∀ r, DependsOn (P r) (S r)) (V : κ → Π i, α i) (o : ι → κ)
    (hmono : ∀ r k, S r ⊆ o ⁻¹' {k} → P r (V k)) (W : Π i, α i)
    (hW : ∀ r ∈ mixedReads o S, P r W) (hVW : ∀ i ∈ glueInterface o S, V (o i) i = W i)
    (r : R) : P r fun i ↦ V (o i) i :=
  forall_read_of_glue hP V o hmono
    (fun r hr ↦ ⟨W, hW r hr, fun i hi ↦ (hVW i (subset_glueInterface hr hi)).symm⟩) r

/-- **Gluing two pieces along a set**: `f` on `s`, `g` off `s`. If the reads inside `s` hold at
`f`, the reads off `s` hold at `g`, and every read meeting both `s` and `sᶜ` holds at `g` and
reads no coordinate at which `f` and `g` differ, then every read holds at `s.piecewise f g`. -/
theorem forall_read_piecewise_of_eqOn {P : R → (Π i, α i) → Prop} {S : R → Set ι}
    (hP : ∀ r, DependsOn (P r) (S r)) {s : Set ι} [∀ i, Decidable (i ∈ s)] (f g : Π i, α i)
    (hf : ∀ r, S r ⊆ s → P r f) (hg : ∀ r, S r ⊆ sᶜ → P r g)
    (hmix : ∀ r, (S r ∩ s).Nonempty → (S r \ s).Nonempty → P r g ∧ ∀ i ∈ S r, f i = g i)
    (r : R) : P r (s.piecewise f g) := by
  by_cases h₁ : (S r ∩ s).Nonempty
  · by_cases h₂ : (S r \ s).Nonempty
    · obtain ⟨hr, hfg⟩ := hmix r h₁ h₂
      have h : ∀ i ∈ S r, g i = s.piecewise f g i := fun i hi ↦ by
        by_cases his : i ∈ s
        · rw [piecewise_eq_of_mem _ _ _ his, hfg i hi]
        · rw [piecewise_eq_of_notMem _ _ _ his]
      exact (hP r h).mp hr
    · have hs : S r ⊆ s := fun i hi ↦ by_contra fun his ↦ h₂ ⟨i, hi, his⟩
      have h : ∀ i ∈ S r, f i = s.piecewise f g i := fun i hi ↦
        (piecewise_eq_of_mem _ _ _ (hs hi)).symm
      exact (hP r h).mp (hf r hs)
  · have hs : S r ⊆ sᶜ := fun i hi his ↦ h₁ ⟨i, hi, his⟩
    have h : ∀ i ∈ S r, g i = s.piecewise f g i := fun i hi ↦
      (piecewise_eq_of_notMem _ _ _ (hs hi)).symm
    exact (hP r h).mp (hg r hs)
