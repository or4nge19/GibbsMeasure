/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.FirstLocalizationAdjacent

/-!
# The component argument of the first localization at the vertices

NLM1 eq:rgnl-finite-difference (QED3.tex 31a47c5 l.11435–11439): the interpolated term is the
alternating sum `T_P G(X) = ∑_{Q ⊆ P} (-1)^{|P| - |Q|} G(1_{P₀(X) ∪ Q}, X)`, and "coefficient
locality can be checked at indicator families" (l.11440–11441). The face-adjacent supplier
`Localization.interpolate_eq_zero_of_not_connected_cells_adj` asks its locality premise at all
parameter vectors, while its proof uses it only at the vertices `vertex P₀ + ∑_{j ∈ T} e_j`,
`T ⊆ P`. A family that reads a quantity extended by zero off a domain can fail the premise at
vectors away from the vertices (the incoming activity of the second first family `G₂` is extended
by zero off the connection domain): `Localization.not_forall_eq_adj_and_forall_mem_eq_indicator`
compiles a two-parameter instance. This file asks the premise only on a set of parameter vectors
that contains the vertices.

* `Localization.interpolate_eq_zero_of_not_connected_cells_adj_of_mem`: the generic statement;
  the unrestricted supplier is the case `S = Set.univ` (the `example` below).
* `Localization.norm_vertex_add_sum_single_le_one`: when `P₀` and `T` are disjoint, the vertex
  is the indicator of `P₀ ∪ T` and lies in the closed unit polydisc.
* `Localization.not_forall_eq_adj_and_forall_mem_eq_indicator`: the unrestricted premise fails
  and the premise on the unit polydisc holds for `1_{‖t 1‖ ≤ 1} t 0`.
* `AbelianGauge.Polymer.interpolate_weakeningCells_eq_zero_of_not_connected_adj_of_mem`: at the
  cells of the three parameter kinds of the first localization on the wall graph of the
  `M`-cubes.

## References

* NLM1 (*The nonlinear renormalization step*), §5.1, eq:rgnl-finite-difference, and §5.2,
  prop:rgnl-finite-locality.
-/

@[expose] public section

noncomputable section

open Finset

namespace Localization

variable {ι E : Type*} [DecidableEq ι] [AddCommGroup E]

/-- **The interpolated terms of a disconnected block set vanish, with face-adjacent links and the
locality premise asked at the vertices** (the component argument of [NL1,
prop:rgnl-finite-locality] for the first localization, QED3.tex 31a47c5 l.11602–11692, checked at
indicator families as in l.11435–11441). The data are those of
`interpolate_eq_zero_of_not_connected_cells_adj`; the premise that `F` only reads the parameters
of the components attached to `X'` is asked only for `t, t'` in a set `S` that contains every
vertex `vertex P₀ + ∑_{j ∈ T} e_j`, `T ⊆ P`. -/
theorem interpolate_eq_zero_of_not_connected_cells_adj_of_mem [Finite ι] {B : Type*}
    [DecidableEq B] {G : SimpleGraph B} {N : ι → Finset B}
    (hNc : ∀ q, (G.induce (N q : Set B)).Preconnected)
    {X' : Finset B} (hX' : (G.induce (X' : Set B)).Connected) {P₀ P : Finset ι}
    (hP₀ : ∀ q ∈ P₀, (N q ∩ X').Nonempty)
    (hXP : ¬ (G.induce ((X' ∪ (P₀ ∪ P).biUnion N : Finset B) : Set B)).Connected)
    {S : Set (ι → ℂ)} (hS : ∀ T ⊆ P, vertex P₀ + ∑ j ∈ T, Pi.single j (1 : ℂ) ∈ S)
    {F : (ι → ℂ) → E}
    (hF : ∀ (Y : Finset ι), ∀ t ∈ S, ∀ t' ∈ S,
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
  -- both vectors of the finite difference are vertices, so they lie in `S`
  have hS₁ : (vertex P₀ + Pi.single p (1 : ℂ) + ∑ j ∈ T, Pi.single j (1 : ℂ) : ι → ℂ) ∈ S := by
    have h := hS (insert p T) (Finset.insert_subset hp hTP)
    rwa [Finset.sum_insert hpT, ← add_assoc] at h
  refine hF Y _ hS₁ _ (hS T hTP) ?_ ?_ ?_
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

-- The unrestricted supplier `interpolate_eq_zero_of_not_connected_cells_adj` is the case
-- `S = Set.univ` of `interpolate_eq_zero_of_not_connected_cells_adj_of_mem`.
example [Finite ι] {B : Type*} [DecidableEq B] {G : SimpleGraph B} {N : ι → Finset B}
    (hNc : ∀ q, (G.induce (N q : Set B)).Preconnected)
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
    interpolate P₀ P F = 0 :=
  interpolate_eq_zero_of_not_connected_cells_adj_of_mem hNc hX' hP₀ hXP (S := Set.univ)
    (fun _ _ ↦ Set.mem_univ _) fun Y t _ t' _ ↦ hF Y t t'

/-- **The vertices of disjoint parameter sets lie in the closed unit polydisc**: if `P₀` and `T`
are disjoint, `vertex P₀ + ∑_{j ∈ T} e_j` is the indicator of `P₀ ∪ T` (the indicator families of
eq:rgnl-finite-difference, QED3.tex 31a47c5 l.11435–11441), so each entry has norm at most `1`. -/
theorem norm_vertex_add_sum_single_le_one {P₀ T : Finset ι} (h : Disjoint P₀ T)
    (q : ι) : ‖(vertex P₀ + ∑ j ∈ T, Pi.single j (1 : ℂ) : ι → ℂ) q‖ ≤ 1 := by
  by_cases h0 : q ∈ P₀
  · have hT : q ∉ T := Finset.disjoint_left.1 h h0
    simp [vertex, h0, Finset.sum_apply, Pi.single_apply, hT]
  · by_cases hT : q ∈ T
    · simp [vertex, h0, Finset.sum_apply, Pi.single_apply, hT]
    · simp [vertex, h0, Finset.sum_apply, Pi.single_apply, hT]

/-- **The unrestricted locality premise can fail for a family extended by zero off a domain, while
the premise on the unit polydisc holds** (the finding of lane C9 r184 on the face-adjacent
supplier, compiled). Two parameters, two cells, no adjacency, `N q = {q}`, `X' = {0}`, and
`F t = 1_{‖t 1‖ ≤ 1} t 0`: `F` reads the attached parameter `0` and is extended by zero off a
domain that is a condition on the far parameter `1`. The premise of
`interpolate_eq_zero_of_not_connected_cells_adj` fails at `Y = {0}`, `t = (1, 0)`, `t' = (1, 2)`;
the premise of `interpolate_eq_zero_of_not_connected_cells_adj_of_mem` on the closed unit
polydisc, which contains the vertices of disjoint parameter sets
(`norm_vertex_add_sum_single_le_one`), holds. Review RV115 (coordinator ruling 36): abstract
instance; does not show the chain's G₂ fails the unrestricted premise. -/
theorem not_forall_eq_adj_and_forall_mem_eq_indicator :
    ¬ (∀ (Y : Finset (Fin 2)) (t t' : Fin 2 → ℂ),
      (∀ q ∈ Y, ∀ q', (∃ u ∈ ({q} : Finset (Fin 2)), ∃ v ∈ ({q'} : Finset (Fin 2)),
        u = v ∨ (⊥ : SimpleGraph (Fin 2)).Adj u v) → t q' ≠ 0 ∨ t' q' ≠ 0 → q' ∈ Y) →
      (∀ q ∈ Y, t q = t' q) →
      (∀ q, t q ≠ 0 ∨ t' q ≠ 0 → (∃ u ∈ ({q} : Finset (Fin 2)), ∃ x ∈ ({0} : Finset (Fin 2)),
        u = x ∨ (⊥ : SimpleGraph (Fin 2)).Adj u x) → q ∈ Y) →
        Set.indicator {s : Fin 2 → ℂ | ‖s 1‖ ≤ 1} (fun s ↦ s 0) t =
          Set.indicator {s : Fin 2 → ℂ | ‖s 1‖ ≤ 1} (fun s ↦ s 0) t') ∧
    ∀ (Y : Finset (Fin 2)), ∀ t ∈ {s : Fin 2 → ℂ | ∀ q, ‖s q‖ ≤ 1},
      ∀ t' ∈ {s : Fin 2 → ℂ | ∀ q, ‖s q‖ ≤ 1},
      (∀ q ∈ Y, ∀ q', (∃ u ∈ ({q} : Finset (Fin 2)), ∃ v ∈ ({q'} : Finset (Fin 2)),
        u = v ∨ (⊥ : SimpleGraph (Fin 2)).Adj u v) → t q' ≠ 0 ∨ t' q' ≠ 0 → q' ∈ Y) →
      (∀ q ∈ Y, t q = t' q) →
      (∀ q, t q ≠ 0 ∨ t' q ≠ 0 → (∃ u ∈ ({q} : Finset (Fin 2)), ∃ x ∈ ({0} : Finset (Fin 2)),
        u = x ∨ (⊥ : SimpleGraph (Fin 2)).Adj u x) → q ∈ Y) →
        Set.indicator {s : Fin 2 → ℂ | ‖s 1‖ ≤ 1} (fun s ↦ s 0) t =
          Set.indicator {s : Fin 2 → ℂ | ‖s 1‖ ≤ 1} (fun s ↦ s 0) t' := by
  refine ⟨fun h ↦ ?_, fun Y t ht t' ht' _ ha hat ↦ ?_⟩
  · refine absurd (h {0} ![1, 0] ![1, 2] ?_ ?_ ?_) ?_
    · rintro q hq q' ⟨u, hu, v, hv, huv⟩ _
      rw [Finset.mem_singleton] at hq hu hv ⊢
      rcases huv with huv | huv
      · rw [← hv, ← huv, hu, hq]
      · exact ((SimpleGraph.bot_adj u v).1 huv).elim
    · intro q hq
      rw [Finset.mem_singleton] at hq
      subst hq
      simp
    · rintro q _ ⟨u, hu, x, hx, hux⟩
      rw [Finset.mem_singleton] at hu hx ⊢
      rcases hux with hux | hux
      · rw [← hu, hux, hx]
      · exact ((SimpleGraph.bot_adj u x).1 hux).elim
    · have h1 : (![1, 0] : Fin 2 → ℂ) ∈ {s : Fin 2 → ℂ | ‖s 1‖ ≤ 1} := by
        change ‖(![1, 0] : Fin 2 → ℂ) 1‖ ≤ 1
        simp
      have h2 : (![1, 2] : Fin 2 → ℂ) ∉ {s : Fin 2 → ℂ | ‖s 1‖ ≤ 1} := by
        change ¬ ‖(![1, 2] : Fin 2 → ℂ) 1‖ ≤ 1
        norm_num
      rw [Set.indicator_of_mem h1, Set.indicator_of_notMem h2]
      simp
  · rw [Set.indicator_of_mem (show t ∈ {s : Fin 2 → ℂ | ‖s 1‖ ≤ 1} from
        (show ∀ q, ‖t q‖ ≤ 1 from ht) 1),
      Set.indicator_of_mem (show t' ∈ {s : Fin 2 → ℂ | ‖s 1‖ ≤ 1} from
        (show ∀ q, ‖t' q‖ ≤ 1 from ht') 1)]
    by_cases h0 : t 0 ≠ 0 ∨ t' 0 ≠ 0
    · exact ha 0 (hat 0 h0 ⟨0, Finset.mem_singleton_self 0, 0, Finset.mem_singleton_self 0,
        Or.inl rfl⟩)
    · rw [not_or, not_not, not_not] at h0
      exact h0.1.trans h0.2.symm

end Localization

namespace AbelianGauge.Polymer

open SimpleGraph Localization

variable {n K L : ℕ} [NeZero n]

/-- **The disconnected interpolated terms of the first localization vanish, with face-adjacent
links and the locality premise asked at the vertices** (NLM1 prop:rgnl-finite-locality, QED3.tex
31a47c5 l.11593 and l.11602–11692, checked at indicator families as in l.11435–11441, with
`P₀(X)` the parameters whose cubes lie in `X`): the statement of
`interpolate_weakeningCells_eq_zero_of_not_connected_adj` with the premise that `F` only reads
the parameters of the components attached to `X` asked only for `t, t'` in a set `S` containing
every vertex `vertex P₀(X) + ∑_{j ∈ T} e_j`, `T ⊆ P`. -/
theorem interpolate_weakeningCells_eq_zero_of_not_connected_adj_of_mem {E : Type*}
    [AddCommGroup E] [NeZero K] {X : Finset (Fin 3 → ZMod n)}
    (hX : ((cubeWallGraph (Fin 3) (ZMod n)).induce (X : Set (Fin 3 → ZMod n))).Connected)
    {P : Finset (((Fin 3 → ZMod n) ⊕ (Fin 3 → ZMod K)) ⊕ (Fin 3 → ZMod n))}
    (hXP : ¬ ((cubeWallGraph (Fin 3) (ZMod n)).induce
      ((X ∪ P.biUnion (weakeningCells L) : Finset (Fin 3 → ZMod n)) :
        Set (Fin 3 → ZMod n))).Connected)
    {S : Set ((((Fin 3 → ZMod n) ⊕ (Fin 3 → ZMod K)) ⊕ (Fin 3 → ZMod n)) → ℂ)}
    (hS : ∀ T ⊆ P, vertex ({q | weakeningCells L q ⊆ X} : Finset _) +
      ∑ j ∈ T, Pi.single j (1 : ℂ) ∈ S)
    {F : ((((Fin 3 → ZMod n) ⊕ (Fin 3 → ZMod K)) ⊕ (Fin 3 → ZMod n)) → ℂ) → E}
    (hF : ∀ (Y : Finset (((Fin 3 → ZMod n) ⊕ (Fin 3 → ZMod K)) ⊕ (Fin 3 → ZMod n))),
      ∀ t ∈ S, ∀ t' ∈ S,
      (∀ q ∈ Y, ∀ q', (∃ u ∈ weakeningCells L q, ∃ v ∈ weakeningCells L q',
        u = v ∨ (cubeWallGraph (Fin 3) (ZMod n)).Adj u v) → t q' ≠ 0 ∨ t' q' ≠ 0 → q' ∈ Y) →
      (∀ q ∈ Y, t q = t' q) →
      (∀ q, t q ≠ 0 ∨ t' q ≠ 0 → (∃ u ∈ weakeningCells L q, ∃ x ∈ X,
        u = x ∨ (cubeWallGraph (Fin 3) (ZMod n)).Adj u x) → q ∈ Y) → F t = F t') :
    interpolate ({q | weakeningCells L q ⊆ X} : Finset _) P F = 0 := by
  classical
  refine interpolate_eq_zero_of_not_connected_cells_adj_of_mem preconnected_induce_weakeningCells
    hX (fun q hq ↦ ?_) ?_ hS hF
  · rw [inter_eq_left.2 (mem_filter.1 hq).2]
    exact weakeningCells_nonempty q
  · have e : X ∪ (({q | weakeningCells L q ⊆ X} : Finset _) ∪ P).biUnion (weakeningCells L) =
        X ∪ P.biUnion (weakeningCells L) := by
      rw [union_biUnion, ← union_assoc, union_eq_left.2 (biUnion_subset.2 fun q hq ↦
        (mem_filter.1 hq).2)]
    rwa [e]

end AbelianGauge.Polymer
