/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.Complex.PolydiscLocalization
public import GibbsMeasure.Mathlib.Combinatorics.SimpleGraph.InducedNeighbourhood

/-!
# The localization operator `Loc`

[NL1, eq:rgnl-localization]: for activities `G X : (ι → ℂ) → E` of polymers `X ∈ 𝒳`, holomorphic
in the interpolation parameters, with the parameters `P₀ X` set to `1` and the block set `Y' X P`
reached when the parameters `P` are interpolated,

  `Loc G (Y) = ∑_{(X, P) : Y' X P = Y} T_P G (X)`,  `T_P G (X) = interpolate (P₀ X) P (G X)`.

`Localization.localize` is this sum: the sum of `sum_localize_eq` and `norm_localize_le`
(`Analysis/Complex/PolydiscLocalization`), whose statements are about `localize` unfolded.

* `sum_localize` ([NL1, eq:rgnl-localization-sum]): `∑_{Y ∈ 𝒴} Loc G (Y) = ∑_X G X 1` when every
  term reaching outside `𝒴` vanishes;
* `interpolate_sum`, `localize_sum`: both are additive in the family;
* `interpolate_eq_zero_of_forall_eq`: an interpolated term vanishes if the family is constant
  in one interpolated parameter. The premise of `sum_localize` for the terms whose `Y' X P` is
  disconnected is of this kind ([NL1, prop:rgnl-finite-locality]: such a term does not depend on a
  parameter cube outside the component of `X`).
* `interpolate_const_eq_zero_of_notMem`: families constant in the parameters satisfy that
  premise.
* `interpolate_eq_zero_of_not_connected_cells`: the same for several parameter kinds whose
  parameters meet sets of cells (the first localization, with the photon and fermion kinds);
* `interpolate_eq_zero_of_not_connected` (the component argument of [NL1,
  prop:rgnl-finite-locality]): for parameter cubes which are also the cells of the polymers,
  `P₀ X = X` and `Y' X P` the union of the neighbourhoods of `X ∪ P`, the interpolated term of a
  disconnected `Y' X P` vanishes as soon as the family only reads the parameters of the component
  of `X` among the active cubes.

## References

* [NL1] *Nonlinear renormalization step* (`NLM1.tex` of the paper host), §5.1,
  eq:rgnl-interpolation, eq:rgnl-localization, eq:rgnl-finite-difference and Lemma 5.2
  (`lem:rgnl-resummation`).
-/

@[expose] public section

noncomputable section

open Finset

namespace Localization

variable {B ι E : Type*} [DecidableEq B] [Fintype ι] [DecidableEq ι] [AddCommGroup E]

/-- **The localization** `Loc G (Y) = ∑_{(X, P) : Y' X P = Y} T_P G (X)` ([NL1,
eq:rgnl-localization]): the interpolated terms `T_P G (X)`, `P` outside the parameters `P₀ X` set to
`1`, that reach the block set `Y`. -/
def localize (𝒳 : Finset (Finset B)) (P₀ : Finset B → Finset ι)
    (Y' : Finset B → Finset ι → Finset B) (G : Finset B → (ι → ℂ) → E) (Y : Finset B) : E :=
  ∑ X ∈ 𝒳, ∑ P ∈ (univ \ P₀ X).powerset with Y' X P = Y, interpolate (P₀ X) P (G X)

/-- **The localization sum** ([NL1, eq:rgnl-localization-sum]): if every interpolated term
reaching a block set outside `𝒴` vanishes, `∑_{Y ∈ 𝒴} Loc G (Y) = ∑_{X ∈ 𝒳} G X 1`. -/
theorem sum_localize (𝒳 : Finset (Finset B)) (P₀ : Finset B → Finset ι)
    (Y' : Finset B → Finset ι → Finset B) (G : Finset B → (ι → ℂ) → E)
    (𝒴 : Finset (Finset B))
    (h𝒴 : ∀ X ∈ 𝒳, ∀ P ⊆ univ \ P₀ X, Y' X P ∉ 𝒴 → interpolate (P₀ X) P (G X) = 0) :
    ∑ Y ∈ 𝒴, localize 𝒳 P₀ Y' G Y = ∑ X ∈ 𝒳, G X 1 :=
  sum_localize_eq 𝒳 P₀ Y' G 𝒴 h𝒴

omit [Fintype ι] in
/-- **Additive maps commute with the interpolated terms.** -/
theorem map_interpolate {F : Type*} [AddCommGroup F] (f : E →+ F) (P₀ P : Finset ι)
    (G : (ι → ℂ) → E) : f (interpolate P₀ P G) = interpolate P₀ P (fun t ↦ f (G t)) := by
  simp only [interpolate, mixedFwdDiff, map_sum, map_zsmul]

/-- **Additive maps commute with the localization**: `f (Loc G (Y)) = Loc (f ∘ G) (Y)`. -/
theorem map_localize {F F' : Type*} [AddCommGroup F] [FunLike F' E F] [AddMonoidHomClass F' E F]
    (f : F') (𝒳 : Finset (Finset B)) (P₀ : Finset B → Finset ι)
    (Y' : Finset B → Finset ι → Finset B) (G : Finset B → (ι → ℂ) → E) (Y : Finset B) :
    f (localize 𝒳 P₀ Y' G Y) = localize 𝒳 P₀ Y' (fun X t ↦ f (G X t)) Y := by
  simp only [localize, interpolate, mixedFwdDiff, map_sum, map_zsmul]

omit [Fintype ι] in
/-- **The interpolated terms are additive in the family.** -/
theorem interpolate_sum {T : Type*} (t : Finset T) (P₀ P : Finset ι) (G : T → (ι → ℂ) → E) :
    interpolate P₀ P (fun s ↦ ∑ i ∈ t, G i s) = ∑ i ∈ t, interpolate P₀ P (G i) := by
  simp only [interpolate, mixedFwdDiff, smul_sum]
  exact sum_comm

/-- **The localization is additive in the family**: `Loc (∑ᵢ Gᵢ) = ∑ᵢ Loc Gᵢ`. -/
theorem localize_sum {T : Type*} (t : Finset T) (𝒳 : Finset (Finset B))
    (P₀ : Finset B → Finset ι) (Y' : Finset B → Finset ι → Finset B)
    (G : T → Finset B → (ι → ℂ) → E) (Y : Finset B) :
    localize 𝒳 P₀ Y' (fun X s ↦ ∑ i ∈ t, G i X s) Y = ∑ i ∈ t, localize 𝒳 P₀ Y' (G i) Y := by
  simp only [localize, interpolate_sum]
  calc ∑ X ∈ 𝒳, ∑ P ∈ (univ \ P₀ X).powerset with Y' X P = Y,
        ∑ i ∈ t, interpolate (P₀ X) P (G i X)
      = ∑ X ∈ 𝒳, ∑ i ∈ t, ∑ P ∈ (univ \ P₀ X).powerset with Y' X P = Y,
          interpolate (P₀ X) P (G i X) := sum_congr rfl fun X _ ↦ sum_comm
    _ = _ := sum_comm

omit [Fintype ι] in
/-- **An interpolated term vanishes** if the family does not change along one interpolated
parameter `p ∈ P` at the vertices of the cube of the other interpolated parameters. -/
theorem interpolate_eq_zero_of_forall_eq {P₀ P : Finset ι} {G : (ι → ℂ) → E} {p : ι} (hp : p ∈ P)
    (hG : ∀ t ⊆ P.erase p, G (vertex P₀ + Pi.single p 1 + ∑ j ∈ t, Pi.single j 1) =
      G (vertex P₀ + ∑ j ∈ t, Pi.single j 1)) :
    interpolate P₀ P G = 0 :=
  mixedFwdDiff_eq_zero_of_add_eq _ G hp hG

omit [Fintype ι] in
/-- A family constant in the parameters has no interpolated term with `P ≠ ∅`. -/
theorem interpolate_const_eq_zero (P₀ : Finset ι) {P : Finset ι} (hP : P.Nonempty) (c : E) :
    interpolate P₀ P (fun _ ↦ c) = 0 := by
  obtain ⟨p, hp⟩ := hP
  exact interpolate_eq_zero_of_forall_eq hp fun _ _ ↦ rfl

omit [DecidableEq B] in
/-- **Constant families satisfy the premise of `sum_localize`** when every polymer reaches a set of
`𝒴` without interpolation. -/
theorem interpolate_const_eq_zero_of_notMem {𝒳 𝒴 : Finset (Finset B)} {P₀ : Finset B → Finset ι}
    {Y' : Finset B → Finset ι → Finset B} (c : Finset B → E) (hY : ∀ X ∈ 𝒳, Y' X ∅ ∈ 𝒴) :
    ∀ X ∈ 𝒳, ∀ P ⊆ univ \ P₀ X, Y' X P ∉ 𝒴 → interpolate (P₀ X) P (fun _ ↦ c X) = 0 := by
  intro X hX P _ hP
  refine interpolate_const_eq_zero _ (nonempty_iff_ne_empty.2 ?_) _
  rintro rfl
  exact hP (hY X hX)

omit [Fintype ι] in
/-- **The interpolated terms of a disconnected block set vanish** (the component argument of
[NL1, prop:rgnl-finite-locality]). Let the parameters be the cells, with a graph `G` and
neighbourhoods `N a ∋ a` inducing preconnected graphs, and let `G` induce a connected graph on `X`.
Suppose the family `F` only reads the parameters of the component of `X`: `F t = F t'` whenever a
set `Y ⊇ X`, closed under stepping to adjacent cubes active under `t` or `t'`, carries `t = t'`.
If the union of the neighbourhoods of `X ∪ P` is not connected, the interpolated term vanishes. -/
theorem interpolate_eq_zero_of_not_connected [Finite ι] {G : SimpleGraph ι} {N : ι → Finset ι}
    (hN : ∀ a, a ∈ N a) (hNc : ∀ a, (G.induce (N a : Set ι)).Preconnected) {X P : Finset ι}
    (hX : (G.induce (X : Set ι)).Connected)
    (hXP : ¬ (G.induce ((X ∪ P).biUnion N : Set ι)).Connected) {F : (ι → ℂ) → E}
    (hF : ∀ (Y : Finset ι) (t t' : ι → ℂ),
      (∀ c ∈ Y, ∀ c', G.Adj c c' → t c' ≠ 0 ∨ t' c' ≠ 0 → c' ∈ Y) → (∀ c ∈ Y, t c = t' c) →
        X ⊆ Y → F t = F t') :
    interpolate X P F = 0 := by
  classical
  have := Fintype.ofFinite ι
  have hXP' : ¬ (G.induce (⋃ a ∈ (X : Set ι) ∪ P, (N a : Set ι))).Connected := by
    rwa [Finset.coe_biUnion, Finset.coe_union] at hXP
  obtain ⟨p, hp, hpX⟩ := SimpleGraph.exists_forall_not_reachable_of_not_connected_induce_biUnion
    hX hN hNc hXP'
  set A : Set ι := (X : Set ι) ∪ P with hA
  have hpA : p ∈ A := Or.inr hp
  -- the cubes neither reachable from `p` inside `A` nor adjacent to such a cube
  set Y : Finset ι := univ.filter fun c ↦ (∀ hc : c ∈ A, ¬ (G.induce A).Reachable ⟨p, hpA⟩ ⟨c, hc⟩)
    ∧ ∀ d (hd : d ∈ A), (G.induce A).Reachable ⟨p, hpA⟩ ⟨d, hd⟩ → ¬ G.Adj c d with hY
  have hvert : ∀ (T : Finset ι), T ⊆ P → ∀ c, c ∉ A →
      (vertex X + ∑ j ∈ T, Pi.single j (1 : ℂ)) c = 0 := by
    intro T hT c hc
    have hcX : c ∉ X := fun h ↦ hc (Or.inl h)
    have hcT : c ∉ T := fun h ↦ hc (Or.inr (Finset.mem_coe.2 (hT h)))
    simp [vertex, hcX, Finset.sum_apply, Pi.single_apply, hcT]
  refine interpolate_eq_zero_of_forall_eq hp fun T hT ↦ hF Y _ _ ?_ ?_ ?_
  · intro c hc c' hadj hne
    have hTP : T ⊆ P := hT.trans (Finset.erase_subset p P)
    have hc'A : c' ∈ A := by
      by_contra hc'
      have h1 := hvert T hTP c' hc'
      have h2 := hvert (insert p T) (Finset.insert_subset hp hTP) c' hc'
      have hpT : p ∉ T := fun h ↦ (Finset.mem_erase.1 (hT h)).1 rfl
      rw [Finset.sum_insert hpT, ← add_assoc] at h2
      rcases hne with h | h <;> exact h (by simpa only [Pi.add_apply] using ‹_›)
    rw [hY, Finset.mem_filter] at hc ⊢
    exact ⟨mem_univ _, SimpleGraph.mem_compl_closure_of_adj hpA hc.2 hadj hc'A⟩
  · intro c hc
    have hcp : c ≠ p := by
      rintro rfl
      rw [hY, Finset.mem_filter] at hc
      exact hc.2.1 hpA (SimpleGraph.Reachable.refl _)
    simp [Pi.add_apply, Pi.single_apply, hcp]
  · intro x hx
    rw [hY, Finset.mem_filter]
    refine ⟨mem_univ _, fun hxA hr ↦ hpX x hx hr.symm, fun d hd hr hadj ↦ hpX x hx ?_⟩
    exact (hr.trans (SimpleGraph.Adj.reachable (SimpleGraph.induce_adj.2 hadj.symm))).symm

omit [Fintype ι] in
/-- **The interpolated terms of a disconnected block set vanish, for several parameter kinds**
(the component argument of [NL1, prop:rgnl-finite-locality] for the first localization, with the
photon kinds `π_M`, `π_{LM}` and the fermion kind `π_k`). The cells `B` carry a graph `G`; each
parameter `q` meets the cells `N q` (preconnected); two parameters are linked when their cells
meet. Let `X'` be the cells meeting `X` (connected), let every parameter of `P₀` meet `X'`, and let
`Y' = X' ∪ ⋃_{q ∈ P₀ ∪ P} N q` be disconnected. Suppose `F` only reads the parameters of the
components attached to `X'`: `F t = F t'` whenever a set `Y`, closed under stepping to linked
parameters active under `t` or `t'` and containing every active parameter meeting `X'`, carries
`t = t'`. Then the interpolated term vanishes. Links by overlapping cells only; the print links the
fermion kind by face adjacency (QED3.tex 31a47c5 l.11607–11609); not usable for families with
fermion rows; see `interpolate_eq_zero_of_not_connected_cells_adj` (review RV112, E1). -/
theorem interpolate_eq_zero_of_not_connected_cells [Finite ι] {B : Type*} [DecidableEq B]
    {G : SimpleGraph B} {N : ι → Finset B} (hNc : ∀ q, (G.induce (N q : Set B)).Preconnected)
    {X' : Finset B} (hX' : (G.induce (X' : Set B)).Connected) {P₀ P : Finset ι}
    (hP₀ : ∀ q ∈ P₀, (N q ∩ X').Nonempty)
    (hXP : ¬ (G.induce ((X' ∪ (P₀ ∪ P).biUnion N : Finset B) : Set B)).Connected)
    {F : (ι → ℂ) → E}
    (hF : ∀ (Y : Finset ι) (t t' : ι → ℂ),
      (∀ q ∈ Y, ∀ q', (N q ∩ N q').Nonempty → t q' ≠ 0 ∨ t' q' ≠ 0 → q' ∈ Y) →
      (∀ q ∈ Y, t q = t' q) → (∀ q, t q ≠ 0 ∨ t' q ≠ 0 → (N q ∩ X').Nonempty → q ∈ Y) →
        F t = F t') :
    interpolate P₀ P F = 0 := by
  classical
  have := Fintype.ofFinite ι
  -- the graph of linked parameters
  set H : SimpleGraph ι := SimpleGraph.fromRel fun q q' ↦ (N q ∩ N q').Nonempty with hH
  set A : Set ι := ((P₀ ∪ P : Finset ι) : Set ι) with hA
  set Y' : Set B := ((X' ∪ (P₀ ∪ P).biUnion N : Finset B) : Set B) with hY'
  set R := G.induce Y'
  have hPA : ∀ q ∈ P, q ∈ A := fun q h ↦ mem_coe.2 (mem_union_right _ h)
  have hNY : ∀ q ∈ A, (N q : Set B) ⊆ Y' := fun q hq x hx ↦
    mem_coe.2 (mem_union_right _ (mem_biUnion.2 ⟨q, mem_coe.1 hq, hx⟩))
  have hXY : (X' : Set B) ⊆ Y' := fun x hx ↦ mem_coe.2 (mem_union_left _ hx)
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
      have hm : (N q ∩ N y).Nonempty := by
        have h := (SimpleGraph.fromRel_adj _ _ _).1 (SimpleGraph.induce_adj.1 hadj)
        rcases h.2 with h | h
        · exact h
        · rwa [inter_comm]
      obtain ⟨z, hz⟩ := hm
      rw [mem_inter] at hz
      exact (hcell _ q.2 u z hu hz.1).trans (ih z v hz.2 hv)
  -- a parameter of `P` whose component does not meet `X'`
  obtain ⟨p, hp, hpX⟩ : ∃ p, ∃ hp : p ∈ P, ∀ q (hq : q ∈ A),
      (H.induce A).Reachable ⟨p, hPA p hp⟩ ⟨q, hq⟩ → ¬ (N q ∩ X').Nonempty := by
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
    · obtain ⟨q', hq', hr, x, hx⟩ := hcon q hqP
      rw [mem_inter] at hx
      obtain ⟨w⟩ := hr
      exact (hX'r x₀ x hx₀ hx.2).trans (hchain _ ⟨q, hqA⟩ w.reverse x v hx.1 hvq)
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

end Localization
