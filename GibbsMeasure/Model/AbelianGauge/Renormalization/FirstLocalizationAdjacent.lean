/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.FirstLocalization

/-!
# The component argument of the first localization with face-adjacent links

NLM1 prop:rgnl-finite-locality, the first-localization half of "The disconnected terms in both
localizations vanish" (QED3.tex 31a47c5 l.11593, proof l.11602–11717): "For each photon parameter
kind, take components linked by shared lattice sites; for the fermion kind `π_k`, take
face-connected components of the active partition `M`-cubes" (l.11607–11609), and "If `Y'` is
disconnected, choose an `M`-cube outside `Y'_1` […] The integrand is independent of that
parameter. Pairing the subsets […] proves that the term is zero" (l.11687–11692).

`Localization.interpolate_eq_zero_of_not_connected_cells` links two parameters only when their
cells meet, and the fermion parameter `π_k` of `Polymer.weakeningCells` meets one cube; its
locality premise asks the family to be independent of an active partition cube face-adjacent to
`X` that no linked chain reaches, while the fermion rows of `H_k(s'', B)` at a leg of `X` read the
parameters of the face-adjacent partition cubes (l.11637–11645). The print links the fermion kind
by face adjacency. This file proves the component argument with that link: two parameters are
linked when a cell of one meets or is adjacent to a cell of the other, and the active parameters
attached to `X'` are those with a cell meeting or adjacent to `X'`. The conclusion is unchanged
and the locality premise is weaker (it is asked only for sets closed under the larger relation).

* `Localization.interpolate_eq_zero_of_not_connected_cells_adj`: the generic statement.
* `Localization.forall_eq_adj_of_forall_eq_cells`: the premise of the overlap version implies
  the face-adjacent one (the new statement generalises the old).
* `AbelianGauge.Polymer.interpolate_weakeningCells_eq_zero_of_not_connected_adj`: at the cells of
  the three parameter kinds of the first localization on the wall graph of the `M`-cubes.
Label L7 (review RV112, coordinator ruling 30): "HOST GAP FILLED; ROUTE NOTE. QED3.tex 31a47c5
l.11607–11609 and l.11687–11692: the component argument of the first localization with the print's
links, photon kinds by shared sites and the fermion kind π_k by face adjacency. The carrier links
two parameters when a cell of one meets or is wall-adjacent to a cell of the other, which is coarser
than the print's links, so its locality premise is weaker than what the print's argument gives.
ROUTE NOTE: the overlap form (interpolate_eq_zero_of_not_connected_cells,
interpolate_weakeningCells_eq_zero_of_not_connected) is a true statement whose premise the fermion
rows cannot meet (the fermion cell is one cube; the rows of H_k(s″,·) read the face-adjacent
partition parameters, l.11637–11645); it has no consumer; h𝒴 goes through the adjacent form."
-/

@[expose] public section

noncomputable section

open Finset

namespace Localization

variable {ι E : Type*} [DecidableEq ι] [AddCommGroup E]

/-- **The interpolated terms of a disconnected block set vanish, with face-adjacent links**
(the component argument of [NL1, prop:rgnl-finite-locality] for the first localization, QED3.tex
31a47c5 l.11602–11692, with the photon kinds linked by shared sites and the fermion kind by face
adjacency, l.11607–11609). The cells `B` carry a graph `G`; each parameter `q` meets the cells
`N q` (preconnected); two parameters are linked when a cell of one meets or is `G`-adjacent to a
cell of the other. Let `X'` be connected, let every parameter of `P₀` meet `X'`, and let
`Y' = X' ∪ ⋃_{q ∈ P₀ ∪ P} N q` be disconnected. Suppose `F` only reads the parameters of the
components attached to `X'`: `F t = F t'` whenever a set `Y`, closed under stepping to linked
parameters active under `t` or `t'` and containing every active parameter with a cell meeting or
adjacent to `X'`, carries `t = t'`. Then the interpolated term vanishes. The premise is asked
at all parameter vectors; a family that reads a quantity extended by zero off a domain may fail
it; see the restricted form `interpolate_eq_zero_of_not_connected_cells_adj_of_mem`
(FirstLocalizationVertices). -/
theorem interpolate_eq_zero_of_not_connected_cells_adj [Finite ι] {B : Type*} [DecidableEq B]
    {G : SimpleGraph B} {N : ι → Finset B} (hNc : ∀ q, (G.induce (N q : Set B)).Preconnected)
    {X' : Finset B} (hX' : (G.induce (X' : Set B)).Connected) {P₀ P : Finset ι}
    (hP₀ : ∀ q ∈ P₀, (N q ∩ X').Nonempty)
    (hXP : ¬ (G.induce ((X' ∪ (P₀ ∪ P).biUnion N : Finset B) : Set B)).Connected)
    {F : (ι → ℂ) → E}
    (hF : ∀ (Y : Finset ι) (t t' : ι → ℂ),
      (∀ q ∈ Y, ∀ q', (∃ u ∈ N q, ∃ v ∈ N q', u = v ∨ G.Adj u v) → t q' ≠ 0 ∨ t' q' ≠ 0 →
        q' ∈ Y) →
      (∀ q ∈ Y, t q = t' q) →
      (∀ q, t q ≠ 0 ∨ t' q ≠ 0 → (∃ u ∈ N q, ∃ x ∈ X', u = x ∨ G.Adj u x) → q ∈ Y) →
        F t = F t') :
    interpolate P₀ P F = 0 := by
  classical
  have := Fintype.ofFinite ι
  -- the graph of linked parameters: a cell of one meets or is adjacent to a cell of the other
  set H : SimpleGraph ι :=
    SimpleGraph.fromRel fun q q' ↦ ∃ u ∈ N q, ∃ v ∈ N q', u = v ∨ G.Adj u v with hH
  set A : Set ι := ((P₀ ∪ P : Finset ι) : Set ι) with hA
  set Y' : Set B := ((X' ∪ (P₀ ∪ P).biUnion N : Finset B) : Set B) with hY'
  set R := G.induce Y'
  have hPA : ∀ q ∈ P, q ∈ A := fun q h ↦ mem_coe.2 (mem_union_right _ h)
  have hNY : ∀ q ∈ A, (N q : Set B) ⊆ Y' := fun q hq x hx ↦
    mem_coe.2 (mem_union_right _ (mem_biUnion.2 ⟨q, mem_coe.1 hq, hx⟩))
  have hXY : (X' : Set B) ⊆ Y' := fun x hx ↦ mem_coe.2 (mem_union_left _ hx)
  have htouch : ∀ (a b : B) (ha : a ∈ Y') (hb : b ∈ Y'), a = b ∨ G.Adj a b →
      R.Reachable ⟨a, ha⟩ ⟨b, hb⟩ := by
    rintro a b ha hb (rfl | h)
    · exact SimpleGraph.Reachable.refl _
    · exact (SimpleGraph.induce_adj.2 h).reachable
  have hcell : ∀ q (hq : q ∈ A) (u v : B) (hu : u ∈ N q) (hv : v ∈ N q),
      R.Reachable ⟨u, hNY q hq hu⟩ ⟨v, hNY q hq hv⟩ := fun q hq u v hu hv ↦
    (hNc q ⟨u, hu⟩ ⟨v, hv⟩).map (SimpleGraph.induceHomOfLE G (hNY q hq)).toHom
  have hX'r : ∀ (u v : B) (hu : u ∈ X') (hv : v ∈ X'), R.Reachable ⟨u, hXY hu⟩ ⟨v, hXY hv⟩ :=
    fun u v hu hv ↦ (hX'.preconnected ⟨u, hu⟩ ⟨v, hv⟩).map
      (SimpleGraph.induceHomOfLE G hXY).toHom
  have hchain : ∀ (q q' : A) (_ : (H.induce A).Walk q q') (u v : B) (hu : u ∈ N q)
      (hv : v ∈ N q'), R.Reachable ⟨u, hNY q q.2 hu⟩ ⟨v, hNY q' q'.2 hv⟩ := by
    intro q q' w
    induction w with
    | nil => exact fun u v hu hv ↦ hcell _ (Subtype.prop _) u v hu hv
    | @cons q y q' hadj _ ih =>
      intro u v hu hv
      have hm : ∃ a ∈ N q, ∃ b ∈ N y, a = b ∨ G.Adj a b := by
        have h := (SimpleGraph.fromRel_adj _ _ _).1 (SimpleGraph.induce_adj.1 hadj)
        rcases h.2 with h | ⟨b, hb, a, ha, hab⟩
        · exact h
        · exact ⟨a, ha, b, hb, hab.imp Eq.symm fun h ↦ h.symm⟩
      obtain ⟨a, ha, b, hb, hab⟩ := hm
      exact ((hcell _ q.2 u a hu ha).trans (htouch a b _ _ hab)).trans (ih b v hb hv)
  -- a parameter of `P` whose component has no cell meeting or adjacent to `X'`
  obtain ⟨p, hp, hpX⟩ : ∃ p, ∃ hp : p ∈ P, ∀ q (hq : q ∈ A),
      (H.induce A).Reachable ⟨p, hPA p hp⟩ ⟨q, hq⟩ →
        ¬ ∃ u ∈ N q, ∃ x ∈ X', u = x ∨ G.Adj u x := by
    by_contra hcon
    push Not at hcon
    obtain ⟨⟨x₀, hx₀⟩⟩ := hX'.nonempty
    refine hXP (SimpleGraph.induce_connected_of_patches x₀ (hXY hx₀) fun {v} hv ↦ ?_)
    refine ⟨Y', subset_rfl, hXY hx₀, hv, ?_⟩
    have hv' := mem_coe.1 hv
    rw [mem_union, mem_biUnion] at hv'
    rcases hv' with hv' | ⟨q, hq, hvq⟩
    · exact hX'r x₀ v hx₀ hv'
    have hqA : q ∈ A := mem_coe.2 hq
    rcases mem_union.1 hq with hq0 | hqP
    · obtain ⟨x, hx⟩ := hP₀ q hq0
      rw [mem_inter] at hx
      exact (hX'r x₀ x hx₀ hx.2).trans (hcell q hqA x v hx.1 hvq)
    · obtain ⟨q', hq', hr, u, hu, x, hx, hux⟩ := hcon q hqP
      obtain ⟨w⟩ := hr
      exact ((hX'r x₀ x hx₀ hx).trans (htouch x u _ _ (hux.imp Eq.symm fun h ↦ h.symm))).trans
        (hchain _ ⟨q, hqA⟩ w.reverse u v hu hvq)
  have hpA : p ∈ A := hPA p hp
  set Y : Finset ι := univ.filter fun c ↦ (∀ hc : c ∈ A,
    ¬ (H.induce A).Reachable ⟨p, hpA⟩ ⟨c, hc⟩) ∧
    ∀ d (hd : d ∈ A), (H.induce A).Reachable ⟨p, hpA⟩ ⟨d, hd⟩ → ¬ H.Adj c d with hY
  have hvert : ∀ (T : Finset ι), T ⊆ P → ∀ c, c ∉ A →
      (vertex P₀ + ∑ j ∈ T, Pi.single j (1 : ℂ)) c = 0 := by
    intro T hT c hc
    have hcX : c ∉ P₀ := fun h ↦ hc (mem_coe.2 (mem_union_left _ h))
    have hcT : c ∉ T := fun h ↦ hc (mem_coe.2 (mem_union_right _ (hT h)))
    simp [vertex, hcX, Finset.sum_apply, Pi.single_apply, hcT]
  refine interpolate_eq_zero_of_forall_eq hp fun T hT ↦ ?_
  have hTP : T ⊆ P := hT.trans (Finset.erase_subset p P)
  have hpT : p ∉ T := fun h ↦ (Finset.mem_erase.1 (hT h)).1 rfl
  have hact : ∀ c, (vertex P₀ + Pi.single p (1 : ℂ) + ∑ j ∈ T, Pi.single j (1 : ℂ) : ι → ℂ) c ≠ 0
      ∨ (vertex P₀ + ∑ j ∈ T, Pi.single j (1 : ℂ) : ι → ℂ) c ≠ 0 → c ∈ A := by
    intro c hne
    by_contra hc
    have h1 := hvert T hTP c hc
    have h2 := hvert (insert p T) (Finset.insert_subset hp hTP) c hc
    rw [Finset.sum_insert hpT, ← add_assoc] at h2
    rcases hne with h | h <;> exact h (by simpa only [Pi.add_apply] using ‹_›)
  refine hF Y _ _ ?_ ?_ ?_
  · intro c hc c' hm hne
    by_cases hcc : c = c'
    · rwa [← hcc]
    have hc'A := hact c' hne
    have hadj : H.Adj c c' := (SimpleGraph.fromRel_adj _ _ _).2 ⟨hcc, Or.inl hm⟩
    rw [hY, Finset.mem_filter] at hc ⊢
    exact ⟨mem_univ _, SimpleGraph.mem_compl_closure_of_adj hpA hc.2 hadj hc'A⟩
  · intro c hc
    have hcp : c ≠ p := by
      rintro rfl
      rw [hY, Finset.mem_filter] at hc
      exact hc.2.1 hpA (SimpleGraph.Reachable.refl _)
    simp [Pi.add_apply, Pi.single_apply, hcp]
  · intro q hne hqX
    have hqA := hact q hne
    rw [hY, Finset.mem_filter]
    refine ⟨mem_univ _, fun hq hr ↦ hpX q hq hr hqX, fun d hd hr hadj ↦ hpX q hqA ?_ hqX⟩
    exact hr.trans (SimpleGraph.Adj.reachable (SimpleGraph.induce_adj.2 hadj.symm))

omit [DecidableEq ι] [AddCommGroup E] in
/-- **The face-adjacent locality premise is weaker than the overlap one**: a family whose values
agree on every set closed under overlapping cells (the premise of
`interpolate_eq_zero_of_not_connected_cells`) agrees on every set closed under cells that meet or
are adjacent (the premise of `interpolate_eq_zero_of_not_connected_cells_adj`), since such a set
is closed under overlapping cells and contains the active parameters meeting `X'`. -/
theorem forall_eq_adj_of_forall_eq_cells {B : Type*} [DecidableEq B] {G : SimpleGraph B}
    {N : ι → Finset B} {X' : Finset B} {F : (ι → ℂ) → E}
    (hF : ∀ (Y : Finset ι) (t t' : ι → ℂ),
      (∀ q ∈ Y, ∀ q', (N q ∩ N q').Nonempty → t q' ≠ 0 ∨ t' q' ≠ 0 → q' ∈ Y) →
      (∀ q ∈ Y, t q = t' q) → (∀ q, t q ≠ 0 ∨ t' q ≠ 0 → (N q ∩ X').Nonempty → q ∈ Y) →
        F t = F t') :
    ∀ (Y : Finset ι) (t t' : ι → ℂ),
      (∀ q ∈ Y, ∀ q', (∃ u ∈ N q, ∃ v ∈ N q', u = v ∨ G.Adj u v) → t q' ≠ 0 ∨ t' q' ≠ 0 →
        q' ∈ Y) →
      (∀ q ∈ Y, t q = t' q) →
      (∀ q, t q ≠ 0 ∨ t' q ≠ 0 → (∃ u ∈ N q, ∃ x ∈ X', u = x ∨ G.Adj u x) → q ∈ Y) →
        F t = F t' := by
  intro Y t t' hc ha hat
  refine hF Y t t' (fun q hq q' hm hne ↦ hc q hq q' ?_ hne) ha (fun q hne hm ↦ hat q hne ?_)
  · obtain ⟨u, hu⟩ := hm
    exact ⟨u, (mem_inter.1 hu).1, u, (mem_inter.1 hu).2, Or.inl rfl⟩
  · obtain ⟨u, hu⟩ := hm
    exact ⟨u, (mem_inter.1 hu).1, u, (mem_inter.1 hu).2, Or.inl rfl⟩

end Localization

namespace AbelianGauge.Polymer

open SimpleGraph Localization

variable {n K L : ℕ} [NeZero n]

/-- **The disconnected interpolated terms of the first localization vanish, with face-adjacent
links** (NLM1 prop:rgnl-finite-locality, QED3.tex 31a47c5 l.11593 and l.11602–11692, with
`P₀(X)` the parameters whose cubes lie in `X`): if `Y'(X, P) = X ∪ ⋃_{q ∈ P} N q` is not
wall-connected and the family `F` only reads the parameters of the components attached to `X`
(it agrees at `t`, `t'` equal on a set `Y` of parameters that is closed under stepping to active
parameters with a cell meeting or wall-adjacent to a cell of a member, and contains the active
parameters with a cell meeting or wall-adjacent to `X`), then `T_P F = 0`. The premise is weaker
than that of `interpolate_weakeningCells_eq_zero_of_not_connected`: the fermion parameters of
face-adjacent partition cubes are linked, as printed (l.11607–11609). The premise is asked at
all parameter vectors; a family that reads a quantity extended by zero off a domain may fail it;
see the restricted form `interpolate_weakeningCells_eq_zero_of_not_connected_adj_of_mem`
(FirstLocalizationVertices). -/
theorem interpolate_weakeningCells_eq_zero_of_not_connected_adj {E : Type*} [AddCommGroup E]
    [NeZero K] {X : Finset (Fin 3 → ZMod n)}
    (hX : ((cubeWallGraph (Fin 3) (ZMod n)).induce (X : Set (Fin 3 → ZMod n))).Connected)
    {P : Finset (((Fin 3 → ZMod n) ⊕ (Fin 3 → ZMod K)) ⊕ (Fin 3 → ZMod n))}
    (hXP : ¬ ((cubeWallGraph (Fin 3) (ZMod n)).induce
      ((X ∪ P.biUnion (weakeningCells L) : Finset (Fin 3 → ZMod n)) :
        Set (Fin 3 → ZMod n))).Connected)
    {F : ((((Fin 3 → ZMod n) ⊕ (Fin 3 → ZMod K)) ⊕ (Fin 3 → ZMod n)) → ℂ) → E}
    (hF : ∀ (Y : Finset (((Fin 3 → ZMod n) ⊕ (Fin 3 → ZMod K)) ⊕ (Fin 3 → ZMod n)))
      (t t' : (((Fin 3 → ZMod n) ⊕ (Fin 3 → ZMod K)) ⊕ (Fin 3 → ZMod n)) → ℂ),
      (∀ q ∈ Y, ∀ q', (∃ u ∈ weakeningCells L q, ∃ v ∈ weakeningCells L q',
        u = v ∨ (cubeWallGraph (Fin 3) (ZMod n)).Adj u v) → t q' ≠ 0 ∨ t' q' ≠ 0 → q' ∈ Y) →
      (∀ q ∈ Y, t q = t' q) →
      (∀ q, t q ≠ 0 ∨ t' q ≠ 0 → (∃ u ∈ weakeningCells L q, ∃ x ∈ X,
        u = x ∨ (cubeWallGraph (Fin 3) (ZMod n)).Adj u x) → q ∈ Y) → F t = F t') :
    interpolate ({q | weakeningCells L q ⊆ X} : Finset _) P F = 0 := by
  classical
  refine interpolate_eq_zero_of_not_connected_cells_adj preconnected_induce_weakeningCells hX
    (fun q hq ↦ ?_) ?_ hF
  · rw [inter_eq_left.2 (mem_filter.1 hq).2]
    exact weakeningCells_nonempty q
  · have e : X ∪ (({q | weakeningCells L q ⊆ X} : Finset _) ∪ P).biUnion (weakeningCells L) =
        X ∪ P.biUnion (weakeningCells L) := by
      rw [union_biUnion, ← union_assoc, union_eq_left.2 (biUnion_subset.2 fun q hq ↦
        (mem_filter.1 hq).2)]
    rwa [e]

end AbelianGauge.Polymer
