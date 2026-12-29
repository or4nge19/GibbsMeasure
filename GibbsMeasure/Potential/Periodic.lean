/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Algebra.Order.Group.PiLex
public import Mathlib.Data.Fintype.Pi
public import GibbsMeasure.Potential.FreeBoundary
public import GibbsMeasure.Potential.OfLocal
public import GibbsMeasure.Potential.Transformation
public import GibbsMeasure.Prereqs.ActionShift
public import GibbsMeasure.Topology.Subsequence

/-!
# Periodic boundary conditions

Georgii Example (4.20)(2): the `Δ`-periodic modification `Φ̃^Δ` of a shift-invariant potential,
and the fact that every cluster point of the finite-volume Gibbs distributions with periodic
boundary condition is a Gibbs measure for `Φ`.

**Sites acted on by a group of periods.** Georgii states (4.20)(2) on the lattice `ℤ^d` translated
by itself, but the construction uses no more than an additive group `P` of periods acting on the
sites `S`: a torus reduction `IsTorusReduction G Δ π` reduces the sites modulo a subgroup `G ≤ P`
acting freely, onto a fundamental domain `Δ`; an anchor (`IsEquivariantAnchor P`) is
`P`-equivariant; the potential is invariant under the shifts `actionShift E g`, `g ∈ P`, of the
action. The general form of the example is
`mem_GP_of_mapClusterPt_periodicModification_of_map_actionShift`. Georgii's case is the regular
action of an additive group of sites on itself (`IsTorusReduction.of_sub_mem`, `IsAnchor`,
`Potential.IsShiftInvariant`), for which the statement is
`mem_GP_of_mapClusterPt_periodicModification`; the bonds of `ℤ^d`, translated by `ℤ^d` through
their base sites, are a free action that is not regular
(`GibbsMeasure.Model.LatticeGauge.WilsonTorusLimit`).

The regular case is then instantiated twice: on `ℤ`, with the boxes `intBox` and the least-site
anchor `minAnchor`; and, as in the book, on the lattice `S = ℤ^d`, with the rectangular boxes
`piBox` seen as tori through the coordinatewise reduction `piIntReduce`, the lexicographic anchor
`lexAnchor`, and the cofinal sequence of cubes `latticeBox d n = [-(n+1), n+1)^d` in Georgii's
directed set `𝒮_□` of rectangular boxes.

The final section proves Georgii (4.20)'s statement that for a potential supported in `Δ` — the
free-boundary truncation `Φ^Δ` of Example (4.20)(1) as well as the periodic modification `Φ̃^Δ` —
the restriction of `γ^Ψ_Δ(·|ω)` to `𝓕_Δ` does not depend on `ω`.

Two hypotheses on `Φ` must be kept apart.  Absolute summability (2.11) is what bounds the
representative series `∑_{B ∈ ℛ(A)} Φ_B` by the sup-norms (2.12); it gives
`isAbsolutelySummable_periodicModification` and the Hamiltonian estimate
`abs_hamiltonian_periodicModification_sub_le`, hence the convergence
`Φ̃^Δ → Φ` of Georgii's argument.  All that `Φ̃^Δ` needs in order to *be* a potential is the
pointwise convergence of that series, `HasSummableRepSeries`, which is strictly weaker: over an
unbounded state space a shift-invariant pair potential `Φ_{{i,j}} = -J(i-j) σ_i·σ_j` has infinite
sup-norms while its representative series is dominated by `∑_m |J(m)|`.  So
`HasSummableRepSeries.isPotential` is stated with the latter, and
`isPotential_periodicModification` is its `ℬ` corollary; the Heisenberg potential of Georgii
(17.22) is the case in point (`GibbsMeasure.Specification.HeisenbergPeriodicModification`).
`isFiniteRange_periodicModification` needs neither hypothesis: `Φ̃^Δ` is supported in `Δ`.

Georgii Example (5.20)(3) builds on the same torus machinery: `periodizeSitesEquiv` and
`periodize` are the periodic modification `τ_N` of a transformation `τ` (for `τ` periodizable
along the torus, `IsPeriodizable`), `periodicExtend_periodize` is the key identity
`σ̃_Δ ∘ τ_N = τ ∘ σ̃_Δ`, `map_periodize_periodicModification` is Georgii's displayed computation
that `Φ̃^Δ` is `τ_N`-invariant, and `eventually_preimage_periodize_eq` is the convergence
`f ∘ τ_N → f ∘ τ` on the local events; the example itself is assembled in
`GibbsMeasure/Model/PeriodicSymmetry.lean`.
-/

@[expose] public section

open Filter Function MeasureTheory MeasureTheory.GibbsMeasure Set Topology
open scoped ENNReal Topology

noncomputable section

namespace Potential

/-! ### Georgii (4.20)(2): the torus `S / G` -/

section Torus

variable {P S : Type*} [AddGroup P] [AddAction P S]

/-- **Georgii (4.20)(2).** `π` reduces the sites modulo a group `G` of periods acting freely on
them, onto the finite fundamental domain `Δ`: Georgii's identification of the box `Δ` with the
torus `S / G`. Georgii's case is the lattice `S = ℤ^d` translated by itself, the regular action
(`IsTorusReduction.of_sub_mem`); the bonds of `ℤ^d`, translated through their base sites, are a
free action of `ℤ^d` that is not regular. -/
structure IsTorusReduction (G : AddSubgroup P) (Δ : Finset S) (π : S → S) : Prop where
  /-- `π` takes values in the box `Δ`. -/
  mapsTo : ∀ i, π i ∈ Δ
  /-- `π` is the identity on the box `Δ`. -/
  eq_self : ∀ i ∈ Δ, π i = i
  /-- `π i` is a period translate of `i`. -/
  exists_vadd_eq : ∀ i, ∃ g ∈ G, g +ᵥ i = π i
  /-- Period translates have the same reduction. -/
  apply_vadd : ∀ i, ∀ g ∈ G, π (g +ᵥ i) = π i
  /-- The periods act freely. -/
  eq_zero_of_vadd_eq : ∀ g ∈ G, ∀ i : S, g +ᵥ i = i → g = 0

namespace IsTorusReduction

variable {G : AddSubgroup P} {Δ : Finset S} {π : S → S} (hπ : IsTorusReduction G Δ π)
include hπ

lemma idem (i : S) : π (π i) = π i := hπ.eq_self _ (hπ.mapsTo i)

/-- `Δ` is a fundamental domain: a site of `Δ` that is a period translate of `i` is `π i`. -/
lemma eq_of_mem_of_vadd_eq {i j : S} {g : P} (hj : j ∈ Δ) (hg : g ∈ G) (h : g +ᵥ i = j) :
    π i = j := by
  rw [← hπ.apply_vadd i g hg, h, hπ.eq_self j hj]

end IsTorusReduction

end Torus

/-! ### The regular action: Georgii's torus of an additive group of sites -/

section TorusRegular

variable {S : Type*} [AddCommGroup S] {G : AddSubgroup S} {Δ : Finset S} {π : S → S}

namespace IsTorusReduction

/-- **Georgii (4.20)(2) on an additive group of sites**, in Georgii's form: `π` maps into the box
`Δ` and fixes it, `i ≡ π i`, and congruent sites have the same reduction, congruence modulo the
periods being `i - j ∈ G`. The translations of a group act freely on it. -/
lemma of_sub_mem (mapsTo : ∀ i, π i ∈ Δ) (eq_self : ∀ i ∈ Δ, π i = i)
    (sub_mem : ∀ i, i - π i ∈ G) (reduce_eq : ∀ i j, i - j ∈ G → π i = π j) :
    IsTorusReduction G Δ π where
  mapsTo := mapsTo
  eq_self := eq_self
  exists_vadd_eq i := ⟨π i - i, by simpa using G.neg_mem (sub_mem i), by
    rw [vadd_eq_add, sub_add_cancel]⟩
  apply_vadd i g hg := reduce_eq _ _ (by rwa [vadd_eq_add, add_sub_cancel_right])
  eq_zero_of_vadd_eq g _ i h := by simpa [vadd_eq_add] using h

variable (hπ : IsTorusReduction G Δ π)
include hπ

/-- `π i` is congruent to `i` modulo the periods. -/
lemma sub_mem (i : S) : i - π i ∈ G := by
  obtain ⟨g, hg, h⟩ := hπ.exists_vadd_eq i
  have h' : i - π i = -g := by
    rw [← h, vadd_eq_add]
    abel
  rw [h']
  exact G.neg_mem hg

/-- Congruent sites have the same reduction. -/
lemma reduce_eq (i j : S) (h : i - j ∈ G) : π i = π j := by
  have := hπ.apply_vadd j (i - j) h
  rwa [vadd_eq_add, sub_add_cancel] at this

lemma add_mem (i : S) {g : S} (hg : g ∈ G) : π (i + g) = π i :=
  hπ.reduce_eq _ _ (by simpa using G.neg_mem hg)

lemma sub_mem' (i : S) : π i - i ∈ G := by
  simpa using G.neg_mem (hπ.sub_mem i)

/-- `Δ` is a fundamental domain: a site of `Δ` congruent to `i` is `π i`. -/
lemma eq_of_mem_of_sub_mem {i j : S} (hj : j ∈ Δ) (h : i - j ∈ G) : π i = j := by
  rw [hπ.reduce_eq i j h, hπ.eq_self j hj]

end IsTorusReduction

end TorusRegular

/-! ### The periodic continuation `σ̃_Δ` and the projection `A ↦ A*` -/

section PeriodicExtend

variable {P S E : Type*} [MeasurableSpace E] [AddGroup P] [AddAction P S] [DecidableEq S]
  {G : AddSubgroup P} {Δ : Finset S} {π : S → S} {A B : Finset S} {g : P} {i : S}
  {η ζ : S → E}

/-- **Georgii (4.20)(2).** The periodic continuation `σ̃_Δ(ω) = (ω_{j(i)})_{i ∈ S}`, where `j(i)`
is the representative `π i ∈ Δ` of `i`. -/
def periodicExtend (π : S → S) (η : S → E) : S → E := fun i ↦ η (π i)

/-- **Georgii (4.20)(2).** `A* = {i ∈ Δ : i ≡ j for some j ∈ A}`. -/
def starImage (π : S → S) (A : Finset S) : Finset S := A.image π

@[simp] lemma mem_starImage {x : S} : x ∈ starImage π A ↔ ∃ a ∈ A, π a = x := Finset.mem_image

lemma starImage_subset (hπ : IsTorusReduction G Δ π) (A : Finset S) : starImage π A ⊆ Δ := by
  intro x hx
  obtain ⟨a, -, rfl⟩ := mem_starImage.1 hx
  exact hπ.mapsTo a

lemma starImage_eq_self (hπ : IsTorusReduction G Δ π) (hA : A ⊆ Δ) : starImage π A = A := by
  ext x
  refine ⟨fun hx ↦ ?_, fun hx ↦ mem_starImage.2 ⟨x, hx, hπ.eq_self x (hA hx)⟩⟩
  obtain ⟨a, ha, rfl⟩ := mem_starImage.1 hx
  rw [hπ.eq_self a (hA ha)]; exact ha

@[simp] lemma starImage_nonempty : (starImage π A).Nonempty ↔ A.Nonempty := by
  simp [starImage, Finset.image_nonempty]

@[simp] lemma starImage_pair {x y : S} :
    starImage π ({x, y} : Finset S) = ({π x, π y} : Finset S) := by
  simp [starImage]

/-- **A bond is determined by the fibres of `π` it meets.**  If `{x, y} = {x', y'}` and `π`
separates `x` from `y`, then matching values of `π` match the sites.  This is what makes the lift
of a *bond* of the torus unique, and hence the representatives `ℛ(A)` of Georgii (4.20)(2) over a
two-element `A` enumerable. -/
lemma eq_of_pair_eq_pair_of_apply_ne {x y x' y' : S} (hxy : π x ≠ π y) (hx : π x' = π x)
    (hy : π y' = π y) (h : ({x, y} : Finset S) = ({x', y'} : Finset S)) : x = x' ∧ y = y' := by
  have hx1 : x ∈ ({x', y'} : Finset S) := h ▸ Finset.mem_insert_self x {y}
  have hy1 : y ∈ ({x', y'} : Finset S) :=
    h ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self y)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx1 hy1
  refine ⟨?_, ?_⟩
  · rcases hx1 with h1 | h1
    · exact h1
    · exact absurd (by rw [h1, hy]) hxy
  · rcases hy1 with h1 | h1
    · exact absurd (by rw [← hx, ← h1]) hxy
    · exact h1

/-- **The two lifts of a bond of the torus.**  An interaction support which is a pair and whose
projection is `{i, j}` consists of a lift of `i` and a lift of `j`.  No distinctness is assumed:
for `i = j` this says that a pair projecting onto a single site is a pair of lifts of that site,
which is the source of the factor `1/2` on the diagonal of Georgii (17.24). -/
lemma exists_pair_of_starImage_eq_pair {i j x y : S}
    (h : starImage π ({x, y} : Finset S) = ({i, j} : Finset S)) :
    ∃ u v, π u = i ∧ π v = j ∧ ({x, y} : Finset S) = ({u, v} : Finset S) := by
  rw [starImage_pair] at h
  have hxm : π x ∈ ({i, j} : Finset S) := h ▸ Finset.mem_insert_self (π x) {π y}
  have hym : π y ∈ ({i, j} : Finset S) :=
    h ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self (π y))
  have him : i ∈ ({π x, π y} : Finset S) := h ▸ Finset.mem_insert_self i {j}
  have hjm : j ∈ ({π x, π y} : Finset S) :=
    h ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self j)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hxm hym him hjm
  rcases hxm with hx | hx
  · refine ⟨x, y, hx, ?_, rfl⟩
    rcases hjm with hj | hj
    · rcases hym with hy | hy
      · exact hy.trans (hj.trans hx).symm
      · exact hy
    · exact hj.symm
  · refine ⟨y, x, ?_, hx, Finset.pair_comm x y⟩
    rcases him with hi | hi
    · rcases hym with hy | hy
      · exact hy
      · exact hy.trans (hi.trans hx).symm
    · exact hi.symm

/-- Period translates have the same projection: `(g A)* = A*` for a period `g`. -/
lemma starImage_map_toPerm (hπ : IsTorusReduction G Δ π) (hg : g ∈ G) (A : Finset S) :
    starImage π (A.map (AddAction.toPerm g).toEmbedding) = starImage π A := by
  rw [starImage, starImage, Finset.map_eq_image, Finset.image_image]
  exact Finset.image_congr fun a _ ↦ hπ.apply_vadd a g hg

omit [MeasurableSpace E] [DecidableEq S] in
@[simp] lemma periodicExtend_apply (π : S → S) (η : S → E) (i : S) :
    periodicExtend π η i = η (π i) := rfl

omit [MeasurableSpace E] [DecidableEq S] in
lemma periodicExtend_of_mem (hπ : IsTorusReduction G Δ π) (hi : i ∈ Δ) (η : S → E) :
    periodicExtend π η i = η i := by rw [periodicExtend_apply, hπ.eq_self i hi]

variable {Φ : Potential S E}

omit [DecidableEq S] in
/-- Interactions inside the box are unaffected by the periodic continuation. -/
lemma apply_periodicExtend_of_subset [IsPotential Φ] (hπ : IsTorusReduction G Δ π)
    (hA : A ⊆ Δ) (η : S → E) : Φ A (periodicExtend π η) = Φ A η :=
  IsPotential.eq_of_eqOn fun _ hx ↦ periodicExtend_of_mem hπ (hA hx) η

/-- `Φ_B ∘ σ̃_Δ` depends only on the coordinates in `B*`. -/
lemma dependsOn_apply_periodicExtend [IsPotential Φ] (π : S → S) (B : Finset S) :
    DependsOn (fun η : S → E ↦ Φ B (periodicExtend π η)) (starImage π B : Set S) := by
  intro η ζ h
  refine IsPotential.eq_of_eqOn fun x hx ↦ ?_
  have hmem : π x ∈ (starImage π B : Set S) := by
    exact_mod_cast mem_starImage.2 ⟨x, hx, rfl⟩
  exact h (π x) hmem

omit [DecidableEq S] in
/-- **Georgii (5.8) for an action on the sites**: a potential invariant under the shifts
`actionShift E g` of the action satisfies `Φ_{g A}(η) = Φ_A(η(g ·))`. -/
lemma apply_map_toPerm_of_map_actionShift
    (hΦ : ∀ g : P, Potential.map (actionShift E g) Φ = Φ) (g : P) (A : Finset S) (η : S → E) :
    Φ (A.map (AddAction.toPerm g).toEmbedding) η = Φ A fun i ↦ η (g +ᵥ i) := by
  have h := (Potential.map_eq_iff (actionShift E g) Φ).1 (hΦ g) A fun i ↦ η (g +ᵥ i)
  have h1 : (actionShift E g).toFun (fun i ↦ η (g +ᵥ i)) = η :=
    funext fun i ↦ by rw [actionShift_toFun_apply, vadd_neg_vadd]
  rw [h1] at h
  exact h

omit [DecidableEq S] in
/-- A potential invariant under the shifts of the action has period-invariant sup-norms. -/
lemma iSup_enorm_map_toPerm_of_map_actionShift
    (hΦ : ∀ g : P, Potential.map (actionShift E g) Φ = Φ) (A : Finset S) (g : P) :
    ⨆ η, ‖Φ (A.map (AddAction.toPerm g).toEmbedding) η‖ₑ = ⨆ η, ‖Φ A η‖ₑ := by
  refine le_antisymm (iSup_le fun η ↦ ?_) (iSup_le fun η ↦ ?_)
  · rw [apply_map_toPerm_of_map_actionShift hΦ g A η]
    exact le_iSup (fun ζ ↦ ‖Φ A ζ‖ₑ) _
  · refine le_trans (le_of_eq ?_)
      (le_iSup (fun ζ ↦ ‖Φ (A.map (AddAction.toPerm g).toEmbedding) ζ‖ₑ) fun i ↦ η (-g +ᵥ i))
    rw [apply_map_toPerm_of_map_actionShift hΦ g A]
    simp only [neg_vadd_vadd]

end PeriodicExtend

/-! ### The regular action: translates `A + g` -/

section PeriodicExtendRegular

variable {S E : Type*} [MeasurableSpace E] [AddCommGroup S] [DecidableEq S]
  {G : AddSubgroup S} {Δ : Finset S} {π : S → S} {A B : Finset S} {g i : S} {η ζ : S → E}

omit [DecidableEq S] in
/-- The translate `A + g` is the image of `A` under the translation action of `g`. -/
lemma translate_eq_map_toPerm (A : Finset S) (g : S) :
    translate A g = A.map (AddAction.toPerm g).toEmbedding := by
  ext x
  simp [Finset.mem_map_equiv, AddAction.toPerm_symm_apply, vadd_eq_add, add_comm]

omit [MeasurableSpace E] in
lemma translate_pair (x y g : S) :
    translate ({x, y} : Finset S) g = ({x + g, y + g} : Finset S) := by
  simp [translate]

lemma starImage_translate (hπ : IsTorusReduction G Δ π) (hg : g ∈ G) (A : Finset S) :
    starImage π (translate A g) = starImage π A := by
  rw [translate_eq_map_toPerm]
  exact starImage_map_toPerm hπ hg A

variable {Φ : Potential S E}

omit [DecidableEq S] in
/-- **Georgii (5.8)** in translated form: `Φ_{A+g}(η) = Φ_A(η(· + g))`. This is
`Potential.IsShiftInvariant` unfolded along `translate`; the shift and the invariance predicate
themselves are defined for an arbitrary additive group of sites in
`GibbsMeasure/Potential/Transformation.lean`. -/
lemma IsShiftInvariant.translate_apply {Φ : Potential S E} (hΦ : Φ.IsShiftInvariant)
    (g : S) (A : Finset S) (η : S → E) : Φ (translate A g) η = Φ A fun i ↦ η (i + g) := by
  have h := congrFun (congrFun (hΦ g) (translate A g)) η
  rw [Potential.map_apply] at h
  have hmap : (translate A g).map
      (MeasureTheory.GibbsMeasure.shift E g).sites.symm.toEmbedding = A := by
    ext x
    simp [translate, MeasureTheory.GibbsMeasure.shift]
  have hinv : (MeasureTheory.GibbsMeasure.shift E g).inv.toFun η = fun i ↦ η (i + g) := by
    funext i
    simp
  rw [hmap, hinv] at h
  exact h.symm

omit [DecidableEq S] in
/-- A shift-invariant potential has translation-invariant sup-norms. -/
lemma iSup_enorm_translate (hΦ : Φ.IsShiftInvariant) (A : Finset S) (g : S) :
    ⨆ η, ‖Φ (translate A g) η‖ₑ = ⨆ η, ‖Φ A η‖ₑ := by
  refine le_antisymm (iSup_le fun η ↦ ?_) (iSup_le fun η ↦ ?_)
  · rw [hΦ.translate_apply g A η]
    exact le_iSup (fun ζ ↦ ‖Φ A ζ‖ₑ) _
  · refine le_trans (le_of_eq ?_) (le_iSup (fun ζ ↦ ‖Φ (translate A g) ζ‖ₑ) (fun i ↦ η (i - g)))
    rw [hΦ.translate_apply g A (fun i ↦ η (i - g))]
    simp

omit [DecidableEq S] in
/-- Shift-invariance and periodicity: `Φ_{B+g} ∘ σ̃_Δ = Φ_B ∘ σ̃_Δ` for a period `g`. -/
lemma apply_periodicExtend_translate (hπ : IsTorusReduction G Δ π)
    (hΦ : Φ.IsShiftInvariant) (hg : g ∈ G) (B : Finset S) (η : S → E) :
    Φ (translate B g) (periodicExtend π η) = Φ B (periodicExtend π η) := by
  rw [hΦ.translate_apply g B (periodicExtend π η)]
  congr 1
  funext i
  simp [hπ.add_mem i hg]

omit [DecidableEq S] in
/-- Shift invariance of a potential on a commutative group of sites is its invariance under the
shifts of the translation action (`shift_eq_actionShift`). -/
lemma IsShiftInvariant.map_actionShift (hΦ : Φ.IsShiftInvariant) (g : S) :
    Potential.map (actionShift E g) Φ = Φ := by
  rw [← shift_eq_actionShift]
  exact hΦ g

end PeriodicExtendRegular

/-! ### Georgii (4.20)(2): the representatives `ℛ(A)` -/

section Representatives

variable {S : Type*}

/-- An *anchor* for an action of `P` on the sites: a `P`-equivariant choice of a site in every
nonempty finite volume (for instance the least site for a `P`-invariant linear order). It selects
one representative in each class of period translates. -/
structure IsEquivariantAnchor (P : Type*) [AddGroup P] [AddAction P S] (anchor : Finset S → S) :
    Prop where
  /-- The anchor of a nonempty volume is one of its sites. -/
  mem : ∀ ⦃B : Finset S⦄, B.Nonempty → anchor B ∈ B
  /-- The anchor is `P`-equivariant on nonempty volumes. -/
  map_vadd : ∀ ⦃B : Finset S⦄, B.Nonempty → ∀ g : P,
    anchor (B.map (AddAction.toPerm g).toEmbedding) = g +ᵥ anchor B

/-- An *anchor* on an additive group of sites: a translation-equivariant choice of a site in every
nonempty finite volume, i.e. an anchor of the regular action (for instance the least site for a
translation-invariant linear order). -/
abbrev IsAnchor [AddCommGroup S] (anchor : Finset S → S) : Prop := IsEquivariantAnchor S anchor

variable {P : Type*} [AddGroup P] [AddAction P S] {G : AddSubgroup P} {Δ : Finset S} {π : S → S}
  {anchor : Finset S → S} {B B' : Finset S} {g : P}

/-- **Georgii (4.20)(2), the representatives `ℛ`.** `B` represents its class of period translates
when its anchor lies in the box `Δ`. -/
def IsRep (Δ : Finset S) (anchor : Finset S → S) (B : Finset S) : Prop :=
  B.Nonempty ∧ anchor B ∈ Δ

lemma map_toPerm_zero (B : Finset S) : B.map (AddAction.toPerm (0 : P)).toEmbedding = B := by
  ext x
  simp [Finset.mem_map_equiv, AddAction.toPerm_symm_apply]

/-- `h (g B) = (h + g) B`. -/
lemma map_toPerm_map_toPerm (B : Finset S) (g h : P) :
    (B.map (AddAction.toPerm g).toEmbedding).map (AddAction.toPerm h).toEmbedding =
      B.map (AddAction.toPerm (h + g)).toEmbedding := by
  ext x
  simp [Finset.mem_map_equiv, AddAction.toPerm_symm_apply, neg_add_rev, add_vadd]

lemma isRep_of_subset (ha : IsEquivariantAnchor P anchor) (hB : B.Nonempty) (hBΔ : B ⊆ Δ) :
    IsRep Δ anchor B := ⟨hB, hBΔ (ha.mem hB)⟩

/-- **Two representatives in the same class of period translates coincide**: their anchors lie in
`Δ` and are period translates of each other, hence equal, and the periods act freely. -/
lemma eq_of_isRep_of_map_toPerm (hπ : IsTorusReduction G Δ π)
    (ha : IsEquivariantAnchor P anchor) (hB : IsRep Δ anchor B) (hB' : IsRep Δ anchor B')
    (hg : g ∈ G) (hBB' : B' = B.map (AddAction.toPerm g).toEmbedding) : B' = B := by
  have hanchor : anchor B' = g +ᵥ anchor B := by rw [hBB', ha.map_vadd hB.1]
  have h0 : anchor B' = anchor B := by
    have h1 : π (anchor B') = π (anchor B) := by rw [hanchor, hπ.apply_vadd _ g hg]
    rwa [hπ.eq_self _ hB'.2, hπ.eq_self _ hB.2] at h1
  have hg0 : g = 0 := hπ.eq_zero_of_vadd_eq g hg _ (hanchor.symm.trans h0)
  rw [hBB', hg0, map_toPerm_zero]

/-- A representative that is not contained in the box has no period translate inside the box:
this is what makes Georgii's cancellation of the interior terms exact. -/
lemma not_subset_map_toPerm_of_isRep (hπ : IsTorusReduction G Δ π)
    (ha : IsEquivariantAnchor P anchor) (hB : IsRep Δ anchor B) (hBΔ : ¬ B ⊆ Δ) (hg : g ∈ G) :
    ¬ B.map (AddAction.toPerm g).toEmbedding ⊆ Δ := by
  intro hsub
  have heq : B.map (AddAction.toPerm g).toEmbedding = B :=
    eq_of_isRep_of_map_toPerm hπ ha hB
      (isRep_of_subset ha (Finset.map_nonempty.2 hB.1) hsub) hg rfl
  exact hBΔ (heq ▸ hsub)

/-- Georgii's "we can assume without loss that `B ∩ Λ ≠ ∅` for all `B ∈ ℛ(A)`": a volume whose
projection meets `Λ` has a period translate that meets `Λ` itself. -/
lemma exists_map_toPerm_not_disjoint [DecidableEq S] (hπ : IsTorusReduction G Δ π)
    {Λ : Finset S} (hBΛ : ¬ Disjoint (starImage π B) Λ) :
    ∃ g ∈ G, ¬ Disjoint (B.map (AddAction.toPerm g).toEmbedding) Λ := by
  obtain ⟨i, hiB, hiΛ⟩ := Finset.not_disjoint_iff.1 hBΛ
  obtain ⟨j, hjB, rfl⟩ := mem_starImage.1 hiB
  obtain ⟨g, hg, hgj⟩ := hπ.exists_vadd_eq j
  refine ⟨g, hg, Finset.not_disjoint_iff.2 ⟨π j, ?_, hiΛ⟩⟩
  rw [Finset.mem_map_equiv, AddAction.toPerm_symm_apply, ← hgj, neg_vadd_vadd]
  exact hjB

/-- **Georgii (4.20)(2), the reindexing estimate.** A period-invariant weight, summed over the
representatives whose projection meets `Λ`, is dominated by its sum over all volumes meeting `Λ`;
the side condition `q` is any property inherited by period translates of representatives. -/
lemma tsum_indicator_isRep_le [DecidableEq S] (hπ : IsTorusReduction G Δ π)
    (ha : IsEquivariantAnchor P anchor) (Λ : Finset S) (f : Finset S → ℝ≥0∞)
    (hf : ∀ (B : Finset S) (g : P), g ∈ G → f (B.map (AddAction.toPerm g).toEmbedding) = f B)
    (q : Finset S → Prop)
    (hq : ∀ (B : Finset S) (g : P), IsRep Δ anchor B → g ∈ G → q B →
      q (B.map (AddAction.toPerm g).toEmbedding)) :
    ∑' B : Finset S,
        {B : Finset S | IsRep Δ anchor B ∧ ¬ Disjoint (starImage π B) Λ ∧ q B}.indicator f B
      ≤ ∑' B : Finset S, {B : Finset S | ¬ Disjoint B Λ ∧ q B}.indicator f B := by
  classical
  set R : Set (Finset S) :=
    {B : Finset S | IsRep Δ anchor B ∧ ¬ Disjoint (starImage π B) Λ ∧ q B} with hR
  set Q : Set (Finset S) := {B : Finset S | ¬ Disjoint B Λ ∧ q B} with hQ
  have hex : ∀ B : R, ∃ g ∈ G, ¬ Disjoint ((B : Finset S).map (AddAction.toPerm g).toEmbedding) Λ
      ∧ q ((B : Finset S).map (AddAction.toPerm g).toEmbedding) := by
    rintro ⟨B, hB1, hB2, hB3⟩
    obtain ⟨g, hg, hgΛ⟩ := exists_map_toPerm_not_disjoint hπ hB2
    exact ⟨g, hg, hgΛ, hq B g hB1 hg hB3⟩
  choose gs hgs hgsΛ hgsq using hex
  have hsecQ : ∀ B : R, (B : Finset S).map (AddAction.toPerm (gs B)).toEmbedding ∈ Q :=
    fun B ↦ ⟨hgsΛ B, hgsq B⟩
  have hinj : Function.Injective fun B : R ↦
      (B : Finset S).map (AddAction.toPerm (gs B)).toEmbedding := by
    intro B₁ B₂ h
    have h' : (B₂ : Finset S) =
        (B₁ : Finset S).map (AddAction.toPerm (-gs B₂ + gs B₁)).toEmbedding := by
      have h2 := congrArg (fun C : Finset S ↦ C.map (AddAction.toPerm (-gs B₂)).toEmbedding) h
      simp only [map_toPerm_map_toPerm, neg_add_cancel, map_toPerm_zero] at h2
      exact h2.symm
    exact Subtype.ext (eq_of_isRep_of_map_toPerm hπ ha B₁.2.1 B₂.2.1
      (G.add_mem (G.neg_mem (hgs B₂)) (hgs B₁)) h').symm
  calc ∑' B : Finset S, R.indicator f B
      = ∑' B : R, f (B : Finset S) := (tsum_subtype R f).symm
    _ = ∑' B : R, Q.indicator f ((B : Finset S).map (AddAction.toPerm (gs B)).toEmbedding) := by
        refine tsum_congr fun B ↦ ?_
        rw [Set.indicator_of_mem (hsecQ B), hf _ _ (hgs B)]
    _ ≤ ∑' B' : Finset S, Q.indicator f B' :=
        ENNReal.tsum_comp_le_tsum_of_injective hinj _

/-- The reindexing estimate at a single site: `∑_{B ∈ ℛ, i ∈ B*} ‖Φ_B‖ ≤ ∑_{B ∋ i} ‖Φ_B‖`. -/
lemma tsum_indicator_isRep_le_of_mem [DecidableEq S] (hπ : IsTorusReduction G Δ π)
    (ha : IsEquivariantAnchor P anchor) (i : S) (f : Finset S → ℝ≥0∞)
    (hf : ∀ (B : Finset S) (g : P), g ∈ G → f (B.map (AddAction.toPerm g).toEmbedding) = f B) :
    ∑' B : Finset S, {B : Finset S | IsRep Δ anchor B ∧ i ∈ starImage π B}.indicator f B
      ≤ ∑' B : Finset S, {B : Finset S | i ∈ B}.indicator f B := by
  have h := tsum_indicator_isRep_le hπ ha {i} f hf (fun _ ↦ True) (fun _ _ _ _ _ ↦ trivial)
  have h1 : {B : Finset S | IsRep Δ anchor B ∧ ¬ Disjoint (starImage π B) ({i} : Finset S)
        ∧ True} = {B : Finset S | IsRep Δ anchor B ∧ i ∈ starImage π B} := by
    ext B
    simp [Finset.disjoint_singleton_right]
  have h2 : {B : Finset S | ¬ Disjoint B ({i} : Finset S) ∧ True} = {B : Finset S | i ∈ B} := by
    ext B
    simp [Finset.disjoint_singleton_right]
  rwa [h1, h2] at h

end Representatives

/-! ### The regular action: the reduction `red` of a volume to its representative -/

section RepresentativesRegular

variable {S : Type*} [AddCommGroup S] {G : AddSubgroup S} {Δ : Finset S} {π : S → S}
  {anchor : Finset S → S} {B B' : Finset S} {g : S}

/-- An anchor of the regular action, from Georgii's form `anchor (B + g) = anchor B + g`. -/
lemma IsAnchor.of_map_translate (mem : ∀ ⦃B : Finset S⦄, B.Nonempty → anchor B ∈ B)
    (map_translate : ∀ ⦃B : Finset S⦄, B.Nonempty → ∀ g : S,
      anchor (translate B g) = anchor B + g) : IsAnchor anchor :=
  ⟨mem, fun B hB g ↦ by
    rw [← translate_eq_map_toPerm, map_translate hB, vadd_eq_add, add_comm]⟩

/-- An anchor of the regular action is translation equivariant: `anchor (B + g) = anchor B + g`. -/
lemma IsAnchor.map_translate (ha : IsAnchor anchor) (hB : B.Nonempty) (g : S) :
    anchor (translate B g) = anchor B + g := by
  rw [translate_eq_map_toPerm, IsEquivariantAnchor.map_vadd ha hB, vadd_eq_add, add_comm]

/-- The unique translate of `B` modulo the periods that represents the class of `B`. -/
def red (π : S → S) (anchor : Finset S → S) (B : Finset S) : Finset S :=
  translate B (π (anchor B) - anchor B)

lemma red_vector_mem (hπ : IsTorusReduction G Δ π) (B : Finset S) :
    π (anchor B) - anchor B ∈ G := hπ.sub_mem' _

@[simp] lemma red_nonempty : (red π anchor B).Nonempty ↔ B.Nonempty := translate_nonempty

lemma isRep_red (hπ : IsTorusReduction G Δ π) (ha : IsAnchor anchor) (hB : B.Nonempty) :
    IsRep Δ anchor (red π anchor B) := by
  refine ⟨red_nonempty.2 hB, ?_⟩
  rw [red, ha.map_translate hB]
  simpa using hπ.mapsTo (anchor B)

lemma red_eq_self (hπ : IsTorusReduction G Δ π) (h : IsRep Δ anchor B) :
    red π anchor B = B := by
  rw [red, hπ.eq_self _ h.2]
  simp

lemma red_translate (hπ : IsTorusReduction G Δ π) (ha : IsAnchor anchor) (hg : g ∈ G)
    (hB : B.Nonempty) : red π anchor (translate B g) = red π anchor B := by
  rw [red, red, ha.map_translate hB, translate_translate, hπ.add_mem _ hg]
  congr 1
  abel

lemma starImage_red [DecidableEq S] (hπ : IsTorusReduction G Δ π) (B : Finset S) :
    starImage π (red π anchor B) = starImage π B :=
  starImage_translate hπ (red_vector_mem hπ B) B

/-- **Georgii (4.20)(2): `red` is a complete invariant of a class of translates.**  A
representative which is a period translate of `B` is the reduction `red π anchor B`; together
with `isRep_red` this says that every nonempty finite volume has exactly one representative in
its class modulo the periods. -/
lemma eq_red_of_isRep_of_eq_translate (hπ : IsTorusReduction G Δ π) (ha : IsAnchor anchor)
    (hB : B.Nonempty) (hB' : IsRep Δ anchor B') (hg : g ∈ G) (hBB' : B' = translate B g) :
    B' = red π anchor B := by
  rw [← red_eq_self hπ hB', hBB', red_translate hπ ha hg hB]

/-- Two representatives in the same class of translates coincide. -/
lemma eq_of_isRep_of_translate (hπ : IsTorusReduction G Δ π) (ha : IsAnchor anchor)
    (hB : IsRep Δ anchor B) (hB' : IsRep Δ anchor B') (hg : g ∈ G)
    (hBB' : B' = translate B g) : B' = B :=
  eq_of_isRep_of_map_toPerm hπ ha hB hB' hg (hBB'.trans (translate_eq_map_toPerm B g))

/-- A representative that is not contained in the box has no translate inside the box. -/
lemma not_subset_translate_of_isRep (hπ : IsTorusReduction G Δ π) (ha : IsAnchor anchor)
    (hB : IsRep Δ anchor B) (hBΔ : ¬ B ⊆ Δ) (hg : g ∈ G) : ¬ translate B g ⊆ Δ := by
  rw [translate_eq_map_toPerm]
  exact not_subset_map_toPerm_of_isRep hπ ha hB hBΔ hg

/-- Georgii's "we can assume without loss that `B ∩ Λ ≠ ∅` for all `B ∈ ℛ(A)`": a representative
whose projection meets `Λ` has a translate, in the same class, that meets `Λ` itself. -/
lemma exists_translate_not_disjoint [DecidableEq S] (hπ : IsTorusReduction G Δ π)
    (ha : IsAnchor anchor) {Λ : Finset S} (hB : IsRep Δ anchor B)
    (hBΛ : ¬ Disjoint (starImage π B) Λ) :
    ∃ g ∈ G, ¬ Disjoint (translate B g) Λ ∧ red π anchor (translate B g) = B := by
  obtain ⟨i, hiB, hiΛ⟩ := Finset.not_disjoint_iff.1 hBΛ
  obtain ⟨j, hjB, rfl⟩ := mem_starImage.1 hiB
  have hg : π j - j ∈ G := hπ.sub_mem' j
  refine ⟨π j - j, hg, ?_, ?_⟩
  · refine Finset.not_disjoint_iff.2 ⟨π j, ?_, hiΛ⟩
    simpa using mem_translate_of_mem (g := π j - j) hjB
  · rw [red_translate hπ ha hg hB.1, red_eq_self hπ hB]

end RepresentativesRegular

/-! ### Georgii (4.20)(2): the periodic modification `Φ̃^Δ` -/

section PeriodicModification

variable {P S E : Type*} [MeasurableSpace E] [AddGroup P] [AddAction P S] [DecidableEq S]
  {G : AddSubgroup P} {Δ : Finset S} {π : S → S} {anchor : Finset S → S}
  {Φ : Potential S E} {A B : Finset S} {i : S}

/-- **Georgii (4.20)(2).** The `Δ`-periodic modification `Φ̃^Δ_A = ∑_{B ∈ ℛ(A)} Φ_B ∘ σ̃_Δ`
of a potential; for `A ⊄ Δ` the sum is empty, so `Φ̃^Δ_A = 0`. -/
def periodicModification (Φ : Potential S E) (Δ : Finset S) (π : S → S)
    (anchor : Finset S → S) : Potential S E :=
  fun A η ↦ ∑' B : Finset S,
    {B : Finset S | IsRep Δ anchor B ∧ starImage π B = A}.indicator
      (fun B ↦ Φ B (periodicExtend π η)) B

/-- The total interaction weight `∑_{B ∈ ℛ(A)} ‖Φ_B‖` of the representatives over `A`. -/
def repWeight (Φ : Potential S E) (Δ : Finset S) (π : S → S) (anchor : Finset S → S)
    (A : Finset S) : ℝ≥0∞ :=
  ∑' B : Finset S, {B : Finset S | IsRep Δ anchor B ∧ starImage π B = A}.indicator
    (fun B ↦ ⨆ η, ‖Φ B η‖ₑ) B

lemma periodicModification_apply (Φ : Potential S E) (Δ : Finset S) (π : S → S)
    (anchor : Finset S → S) (A : Finset S) (η : S → E) :
    periodicModification Φ Δ π anchor A η = ∑' B : Finset S,
      {B : Finset S | IsRep Δ anchor B ∧ starImage π B = A}.indicator
        (fun B ↦ Φ B (periodicExtend π η)) B := rfl

/-- **`Φ̃^Δ_A = 0` for `A ⊄ Δ`**: every representative projects into the box. -/
lemma periodicModification_of_not_subset (hπ : IsTorusReduction G Δ π) (hA : ¬ A ⊆ Δ) :
    periodicModification Φ Δ π anchor A = 0 := by
  funext η
  rw [periodicModification_apply]
  have h0 : ∀ B : Finset S,
      {B : Finset S | IsRep Δ anchor B ∧ starImage π B = A}.indicator
        (fun B ↦ Φ B (periodicExtend π η)) B = (0 : ℝ) := by
    intro B
    refine Set.indicator_of_notMem (fun hmem ↦ hA ?_) _
    rw [← hmem.2]
    exact starImage_subset hπ B
  simp [h0]

/-- **The periodic modification is supported in the box, hence has finite range** (Georgii
(2.15)): all its interaction terms live on subsets of `Δ`.  No summability whatsoever is needed,
so the Hamiltonians of `Φ̃^Δ` are finite sums even when `Φ ∉ ℬ`. -/
lemma isFiniteRange_periodicModification (hπ : IsTorusReduction G Δ π) :
    IsFiniteRange (periodicModification Φ Δ π anchor) where
  exists_finset _ := ⟨Δ, fun A _ hA ↦ by
    by_contra hsub
    exact hA (periodicModification_of_not_subset hπ hsub)⟩

/-- The sup-norm of `Φ̃^Δ_A` is bounded by the weight of `ℛ(A)`. -/
lemma iSup_enorm_periodicModification_le (Φ : Potential S E) (Δ : Finset S) (π : S → S)
    (anchor : Finset S → S) (A : Finset S) :
    ⨆ η, ‖periodicModification Φ Δ π anchor A η‖ₑ ≤ repWeight Φ Δ π anchor A := by
  refine iSup_le fun η ↦ ?_
  rw [periodicModification_apply]
  refine le_trans enorm_tsum_le_tsum_enorm (ENNReal.tsum_le_tsum fun B ↦ ?_)
  by_cases hB : B ∈ {B : Finset S | IsRep Δ anchor B ∧ starImage π B = A}
  · rw [Set.indicator_of_mem hB, Set.indicator_of_mem hB]
    exact le_iSup (fun ζ ↦ ‖Φ B ζ‖ₑ) (periodicExtend π η)
  · rw [Set.indicator_of_notMem hB, Set.indicator_of_notMem hB]
    simp

/-- The weight of `ℛ(A)` is bounded by `‖Φ‖ᵢ` for any site `i` of `A`: Georgii's reindexing. -/
lemma repWeight_le_normAt (hπ : IsTorusReduction G Δ π) (ha : IsEquivariantAnchor P anchor)
    (hΦ : ∀ g : P, Potential.map (actionShift E g) Φ = Φ) (hi : i ∈ A) :
    repWeight Φ Δ π anchor A ≤ Φ.normAt i := by
  refine le_trans (ENNReal.tsum_le_tsum fun B ↦ ?_)
    (tsum_indicator_isRep_le_of_mem hπ ha i (fun B ↦ ⨆ η, ‖Φ B η‖ₑ)
      fun B g _ ↦ iSup_enorm_map_toPerm_of_map_actionShift hΦ B g)
  by_cases hB : B ∈ {C : Finset S | IsRep Δ anchor C ∧ starImage π C = A}
  · rw [Set.indicator_of_mem hB,
      Set.indicator_of_mem (show B ∈ {C : Finset S | IsRep Δ anchor C ∧ i ∈ starImage π C} from
        ⟨hB.1, hB.2 ▸ hi⟩)]
  · rw [Set.indicator_of_notMem hB]
    exact zero_le

lemma repWeight_ne_top [IsAbsolutelySummable Φ] (hπ : IsTorusReduction G Δ π)
    (ha : IsEquivariantAnchor P anchor) (hΦ : ∀ g : P, Potential.map (actionShift E g) Φ = Φ)
    (A : Finset S) :
    repWeight Φ Δ π anchor A ≠ ⊤ := by
  rcases A.eq_empty_or_nonempty with rfl | ⟨i, hi⟩
  · have h0 : ∀ B : Finset S,
        {B : Finset S | IsRep Δ anchor B ∧ starImage π B = (∅ : Finset S)}.indicator
          (fun B ↦ ⨆ η, ‖Φ B η‖ₑ) B = (0 : ℝ≥0∞) := by
      intro B
      refine Set.indicator_of_notMem (fun hmem ↦ ?_) _
      exact (starImage_nonempty.2 hmem.1.1).ne_empty hmem.2
    simp [repWeight, h0]
  · exact ne_top_of_le_ne_top (IsAbsolutelySummable.normAt_ne_top (Φ := Φ) i)
      (repWeight_le_normAt hπ ha hΦ hi)

/-- **Georgii (4.20)(2).** The periodic modification of a shift-invariant `Φ ∈ ℬ` has interaction
norms bounded by those of `Φ`: `‖Φ̃^Δ‖ᵢ ≤ ‖Φ‖ᵢ`. -/
lemma normAt_periodicModification_le (hπ : IsTorusReduction G Δ π)
    (ha : IsEquivariantAnchor P anchor)
    (hΦ : ∀ g : P, Potential.map (actionShift E g) Φ = Φ) (i : S) :
    (periodicModification Φ Δ π anchor).normAt i ≤ Φ.normAt i := by
  classical
  set w : Finset S → ℝ≥0∞ := fun B ↦ ⨆ η, ‖Φ B η‖ₑ with hw
  set g : Finset S → Finset S → ℝ≥0∞ := fun A B ↦
    if i ∈ A then {C : Finset S | IsRep Δ anchor C ∧ starImage π C = A}.indicator w B else 0
    with hg
  have step1 : (periodicModification Φ Δ π anchor).normAt i
      ≤ ∑' A : Finset S, ∑' B : Finset S, g A B := by
    refine ENNReal.tsum_le_tsum fun A ↦ ?_
    by_cases hA : i ∈ A
    · rw [Set.indicator_of_mem (show A ∈ {C : Finset S | i ∈ C} from hA)]
      have heq : ∑' B : Finset S, g A B = repWeight Φ Δ π anchor A := by
        simp only [hg, hA, ↓reduceIte]
        rfl
      rw [heq]
      exact iSup_enorm_periodicModification_le Φ Δ π anchor A
    · rw [Set.indicator_of_notMem (show A ∉ {C : Finset S | i ∈ C} from hA) _]
      exact zero_le
  have step2 : ∑' A : Finset S, ∑' B : Finset S, g A B
      = ∑' B : Finset S, {C : Finset S | IsRep Δ anchor C ∧ i ∈ starImage π C}.indicator w B := by
    rw [ENNReal.tsum_comm]
    refine tsum_congr fun B ↦ ?_
    rw [tsum_eq_single (starImage π B) ?_]
    · by_cases hB : B ∈ {C : Finset S | IsRep Δ anchor C ∧ i ∈ starImage π C}
      · rw [Set.indicator_of_mem hB, hg]
        simp only [hB.2, ↓reduceIte]
        rw [Set.indicator_of_mem (show B ∈ {C : Finset S | IsRep Δ anchor C
          ∧ starImage π C = starImage π B} from ⟨hB.1, rfl⟩)]
      · rw [Set.indicator_of_notMem hB, hg]
        by_cases hi : i ∈ starImage π B
        · simp only [hi, ↓reduceIte]
          apply Set.indicator_of_notMem
          exact fun hmem ↦ hB ⟨hmem.1, hi⟩
        · simp [hi]
    · intro A hA
      simp only [hg]
      split_ifs with h
      · apply Set.indicator_of_notMem
        exact fun hmem ↦ hA hmem.2.symm
      · rfl
  calc (periodicModification Φ Δ π anchor).normAt i
      ≤ ∑' A : Finset S, ∑' B : Finset S, g A B := step1
    _ = ∑' B : Finset S,
          {C : Finset S | IsRep Δ anchor C ∧ i ∈ starImage π C}.indicator w B := step2
    _ ≤ ∑' B : Finset S, {C : Finset S | i ∈ C}.indicator w B :=
        tsum_indicator_isRep_le_of_mem hπ ha i w fun B g _ ↦
          iSup_enorm_map_toPerm_of_map_actionShift hΦ B g
    _ = Φ.normAt i := rfl

/-- **Georgii (4.20)(2) for sites acted on by a group of periods.** The periodic modification of
a `Φ ∈ ℬ` invariant under the shifts of the action is again absolutely summable, hence
`λ`-admissible for every *finite* a priori measure `λ` (Georgii (2.14)). -/
lemma isAbsolutelySummable_periodicModification_of_map_actionShift
    [IsAbsolutelySummable Φ]
    (hπ : IsTorusReduction G Δ π) (ha : IsEquivariantAnchor P anchor)
    (hΦ : ∀ g : P, Potential.map (actionShift E g) Φ = Φ) :
    IsAbsolutelySummable (periodicModification Φ Δ π anchor) where
  normAt_ne_top i := ne_top_of_le_ne_top (IsAbsolutelySummable.normAt_ne_top (Φ := Φ) i)
    (normAt_periodicModification_le hπ ha hΦ i)

omit [DecidableEq S] in
lemma measurable_periodicExtend (π : S → S) :
    Measurable (periodicExtend π : (S → E) → S → E) :=
  Measurable.of_eval fun i ↦ measurable_pi_apply (π i)

variable (Φ Δ π anchor) in
/-- **The representative series of Georgii (4.20)(2) converges.**  `Φ̃^Δ_A` is *defined* by the
series `∑_{B ∈ ℛ(A)} Φ_B ∘ σ̃_Δ` over the representatives of the classes of translates projecting
onto `A`; that set is infinite as soon as the period group is, so the definition only says what
it should when the series converges.  This is that hypothesis, at every interaction support and
every configuration.

It is implied by absolute summability of `Φ`
(`hasSummableRepSeries_of_isAbsolutelySummable`) but is strictly weaker: over an unbounded state
space a shift-invariant pair potential `Φ_{{i,j}}(σ) = -J(i-j) σ_i·σ_j` has *infinite* sup-norms
(2.12), yet at a fixed configuration its representative series is dominated by `∑_m |J(m)|`. -/
def HasSummableRepSeries (Φ : Potential S E) (Δ : Finset S) (π : S → S)
    (anchor : Finset S → S) : Prop :=
  ∀ (A : Finset S) (η : S → E), Summable fun B : Finset S ↦
    {C : Finset S | IsRep Δ anchor C ∧ starImage π C = A}.indicator
      (fun B ↦ Φ B (periodicExtend π η)) B

/-- The representative series defining `Φ̃^Δ_A` converges absolutely. -/
lemma summable_periodicModification_terms [IsAbsolutelySummable Φ]
    (hπ : IsTorusReduction G Δ π) (ha : IsEquivariantAnchor P anchor)
    (hΦ : ∀ g : P, Potential.map (actionShift E g) Φ = Φ)
    (A : Finset S) (η : S → E) :
    Summable fun B : Finset S ↦
      {C : Finset S | IsRep Δ anchor C ∧ starImage π C = A}.indicator
        (fun B ↦ Φ B (periodicExtend π η)) B := by
  refine Summable.of_enorm (ne_of_lt (lt_of_le_of_lt ?_
    (lt_top_iff_ne_top.2 (repWeight_ne_top hπ ha hΦ A))))
  refine ENNReal.tsum_le_tsum fun B ↦ ?_
  by_cases hB : B ∈ {C : Finset S | IsRep Δ anchor C ∧ starImage π C = A}
  · rw [Set.indicator_of_mem hB, Set.indicator_of_mem hB]
    exact le_iSup (fun ζ ↦ ‖Φ B ζ‖ₑ) _
  · rw [Set.indicator_of_notMem hB _, Set.indicator_of_notMem hB _]
    simp

/-- **Georgii (4.20)(2).** An absolutely summable shift-invariant potential has a convergent
representative series. -/
lemma hasSummableRepSeries_of_isAbsolutelySummable [IsAbsolutelySummable Φ]
    (hπ : IsTorusReduction G Δ π) (ha : IsEquivariantAnchor P anchor)
    (hΦ : ∀ g : P, Potential.map (actionShift E g) Φ = Φ) :
    HasSummableRepSeries Φ Δ π anchor :=
  fun A η ↦ summable_periodicModification_terms hπ ha hΦ A η

/-- **Georgii (4.20)(2).** The periodic modification is a potential: `Φ̃^Δ_A` is
`𝓕_A`-measurable.  Convergence of the representative series is the only hypothesis; in
particular `Φ` need not lie in `ℬ`. -/
lemma HasSummableRepSeries.isPotential [Countable S] [IsPotential Φ]
    (hsum : HasSummableRepSeries Φ Δ π anchor) :
    IsPotential (periodicModification Φ Δ π anchor) where
  measurable A := by
    have hdep : DependsOn (periodicModification Φ Δ π anchor A) (A : Set S) := by
      intro η ζ h
      rw [periodicModification_apply, periodicModification_apply]
      refine tsum_congr fun B ↦ ?_
      by_cases hB : B ∈ {C : Finset S | IsRep Δ anchor C ∧ starImage π C = A}
      · rw [Set.indicator_of_mem hB, Set.indicator_of_mem hB]
        refine dependsOn_apply_periodicExtend π B ?_
        rw [hB.2]
        exact h
      · rw [Set.indicator_of_notMem hB _, Set.indicator_of_notMem hB _]
    refine Measurable.cylinderEvents_of_dependsOn ?_ hdep
    have hmeasB : ∀ B : Finset S, Measurable (fun η : S → E ↦ Φ B (periodicExtend π η)) :=
      fun B ↦ ((IsPotential.measurable (Φ := Φ) B).mono
        (cylinderEvents_le_pi (X := fun _ : S ↦ E) (Δ := (B : Set S))) le_rfl).comp
          (measurable_periodicExtend π)
    refine measurable_of_tendsto_metrizable' atTop
      (f := fun s : Finset (Finset S) ↦ fun η : S → E ↦ ∑ B ∈ s,
        {C : Finset S | IsRep Δ anchor C ∧ starImage π C = A}.indicator
          (fun B ↦ Φ B (periodicExtend π η)) B) (fun s ↦ ?_) ?_
    · refine Finset.measurable_sum _ fun B _ ↦ ?_
      by_cases hB : B ∈ {C : Finset S | IsRep Δ anchor C ∧ starImage π C = A}
      · simpa only [Set.indicator_of_mem hB] using hmeasB B
      · simpa only [Set.indicator_of_notMem hB] using measurable_const (a := (0 : ℝ))
    · exact tendsto_pi_nhds.2 fun η ↦ (hsum A η).hasSum

/-- **Georgii (4.20)(2) for sites acted on by a group of periods.** The periodic modification of
an absolutely summable potential invariant under the shifts of the action is a potential. -/
lemma isPotential_periodicModification_of_map_actionShift [Countable S] [IsPotential Φ]
    [IsAbsolutelySummable Φ]
    (hπ : IsTorusReduction G Δ π) (ha : IsEquivariantAnchor P anchor)
    (hΦ : ∀ g : P, Potential.map (actionShift E g) Φ = Φ) :
    IsPotential (periodicModification Φ Δ π anchor) :=
  (hasSummableRepSeries_of_isAbsolutelySummable hπ ha hΦ).isPotential

/-! ### Georgii (4.20)(2): the Hamiltonian estimate -/

/-- For `∅ ≠ A ⊆ Δ`, the term `B = A` of the representative series is `Φ_A` itself; the rest is
Georgii's error term. -/
lemma periodicModification_sub_eq [IsPotential Φ]
    (hπ : IsTorusReduction G Δ π) (ha : IsEquivariantAnchor P anchor)
    (hA : A.Nonempty) (hAΔ : A ⊆ Δ) (η : S → E)
    (hsum : Summable fun B : Finset S ↦
      {C : Finset S | IsRep Δ anchor C ∧ starImage π C = A}.indicator
        (fun B ↦ Φ B (periodicExtend π η)) B) :
    periodicModification Φ Δ π anchor A η - Φ A η
      = ∑' B : Finset S, {C : Finset S | IsRep Δ anchor C ∧ starImage π C = A ∧ C ≠ A}.indicator
          (fun B ↦ Φ B (periodicExtend π η)) B := by
  classical
  rw [periodicModification_apply, hsum.tsum_eq_add_tsum_ite A]
  have h1 : {C : Finset S | IsRep Δ anchor C ∧ starImage π C = A}.indicator
      (fun B ↦ Φ B (periodicExtend π η)) A = Φ A η := by
    rw [Set.indicator_of_mem
      (show A ∈ {C : Finset S | IsRep Δ anchor C ∧ starImage π C = A} from
        ⟨isRep_of_subset ha hA hAΔ, starImage_eq_self hπ hAΔ⟩)]
    exact apply_periodicExtend_of_subset hπ hAΔ η
  have h2 : ∀ B : Finset S, (if B = A then (0 : ℝ) else
      {C : Finset S | IsRep Δ anchor C ∧ starImage π C = A}.indicator
        (fun B ↦ Φ B (periodicExtend π η)) B)
      = {C : Finset S | IsRep Δ anchor C ∧ starImage π C = A ∧ C ≠ A}.indicator
          (fun B ↦ Φ B (periodicExtend π η)) B := by
    intro B
    by_cases hBA : B = A
    · subst hBA
      have hnot : B ∉ {C : Finset S | IsRep Δ anchor C ∧ starImage π C = B ∧ C ≠ B} :=
        fun h ↦ h.2.2 rfl
      rw [Set.indicator_of_notMem hnot _]
      simp
    · simp only [hBA, ↓reduceIte]
      by_cases hB : B ∈ {C : Finset S | IsRep Δ anchor C ∧ starImage π C = A}
      · rw [Set.indicator_of_mem hB,
          Set.indicator_of_mem (show B ∈ {C : Finset S | IsRep Δ anchor C
            ∧ starImage π C = A ∧ C ≠ A} from ⟨hB.1, hB.2, hBA⟩)]
      · rw [Set.indicator_of_notMem hB _,
          Set.indicator_of_notMem (show B ∉ {C : Finset S | IsRep Δ anchor C ∧
            starImage π C = A ∧ C ≠ A} from fun h ↦ hB ⟨h.1, h.2.1⟩) _]
  rw [h1, tsum_congr h2]
  ring

/-- The bound for the `A`-term of `H^{Φ̃^Δ}_Λ − H^Φ_Λ`: Georgii's two sums. -/
def periodicTermBound (Φ : Potential S E) (Δ : Finset S) (π : S → S) (anchor : Finset S → S)
    (Λ A : Finset S) : ℝ≥0∞ :=
  {C : Finset S | ¬ Disjoint C Λ ∧ ¬ C ⊆ Δ}.indicator (fun C ↦ ⨆ η, ‖Φ C η‖ₑ) A
    + ∑' B : Finset S,
        {C : Finset S | IsRep Δ anchor C ∧ starImage π C = A ∧ C ≠ A ∧ ¬ Disjoint A Λ}.indicator
          (fun C ↦ ⨆ η, ‖Φ C η‖ₑ) B

lemma enorm_hamiltonianTerms_periodicModification_sub_le [IsPotential Φ] [IsAbsolutelySummable Φ]
    (hπ : IsTorusReduction G Δ π) (ha : IsEquivariantAnchor P anchor)
    (hΦ : ∀ g : P, Potential.map (actionShift E g) Φ = Φ)
    (Λ A : Finset S) (η : S → E) :
    ‖(periodicModification Φ Δ π anchor).hamiltonianTerms Λ η A - Φ.hamiltonianTerms Λ η A‖ₑ
      ≤ periodicTermBound Φ Δ π anchor Λ A := by
  classical
  by_cases hd : Disjoint A Λ
  · rw [hamiltonianTerms_of_disjoint (Φ := periodicModification Φ Δ π anchor) hd,
      hamiltonianTerms_of_disjoint (Φ := Φ) hd]
    simp
  · rw [hamiltonianTerms_of_not_disjoint (Φ := periodicModification Φ Δ π anchor) hd,
      hamiltonianTerms_of_not_disjoint (Φ := Φ) hd]
    obtain ⟨x, hxA, -⟩ := Finset.not_disjoint_iff.1 hd
    have hAne : A.Nonempty := ⟨x, hxA⟩
    by_cases hAΔ : A ⊆ Δ
    · have h1 : {C : Finset S | ¬ Disjoint C Λ ∧ ¬ C ⊆ Δ}.indicator
          (fun C ↦ ⨆ η, ‖Φ C η‖ₑ) A = 0 :=
        Set.indicator_of_notMem
          (show A ∉ {C : Finset S | ¬ Disjoint C Λ ∧ ¬ C ⊆ Δ} from fun h ↦ h.2 hAΔ) _
      rw [periodicModification_sub_eq hπ ha hAne hAΔ η
          (summable_periodicModification_terms hπ ha hΦ A η),
        periodicTermBound, h1, zero_add]
      refine le_trans enorm_tsum_le_tsum_enorm (ENNReal.tsum_le_tsum fun B ↦ ?_)
      by_cases hB : B ∈ {C : Finset S | IsRep Δ anchor C ∧ starImage π C = A ∧ C ≠ A}
      · rw [Set.indicator_of_mem hB,
          Set.indicator_of_mem (show B ∈ {C : Finset S | IsRep Δ anchor C ∧ starImage π C = A
            ∧ C ≠ A ∧ ¬ Disjoint A Λ} from ⟨hB.1, hB.2.1, hB.2.2, hd⟩)]
        exact le_iSup (fun ζ ↦ ‖Φ B ζ‖ₑ) _
      · rw [Set.indicator_of_notMem hB _]
        simp
    · have h0 : periodicModification Φ Δ π anchor A η = 0 := by
        rw [periodicModification_of_not_subset (anchor := anchor) hπ hAΔ]
        rfl
      rw [h0, periodicTermBound,
        Set.indicator_of_mem (show A ∈ {C : Finset S | ¬ Disjoint C Λ ∧ ¬ C ⊆ Δ} from ⟨hd, hAΔ⟩)]
      refine le_trans ?_ le_self_add
      rw [zero_sub, enorm_neg]
      exact le_iSup (fun ζ ↦ ‖Φ A ζ‖ₑ) η

lemma tsum_periodicTermBound_le (hπ : IsTorusReduction G Δ π) (ha : IsEquivariantAnchor P anchor)
    (hΦ : ∀ g : P, Potential.map (actionShift E g) Φ = Φ) (Λ : Finset S) :
    ∑' A : Finset S, periodicTermBound Φ Δ π anchor Λ A ≤ 2 * Φ.tailWeight Δ Λ := by
  classical
  set w : Finset S → ℝ≥0∞ := fun B ↦ ⨆ η, ‖Φ B η‖ₑ with hw
  have hswap : ∑' A : Finset S, ∑' B : Finset S,
      {C : Finset S | IsRep Δ anchor C ∧ starImage π C = A ∧ C ≠ A
        ∧ ¬ Disjoint A Λ}.indicator w B
      ≤ Φ.tailWeight Δ Λ := by
    rw [ENNReal.tsum_comm]
    refine le_trans (ENNReal.tsum_le_tsum fun B ↦ ?_)
      (tsum_indicator_isRep_le hπ ha Λ w
        (fun B g _ ↦ iSup_enorm_map_toPerm_of_map_actionShift hΦ B g)
        (fun C ↦ ¬ C ⊆ Δ)
        (fun B g hB hg hq ↦ not_subset_map_toPerm_of_isRep hπ ha hB hq hg))
    rw [tsum_eq_single (starImage π B) ?_]
    · by_cases hB : B ∈ {C : Finset S | IsRep Δ anchor C ∧ starImage π C = starImage π B
        ∧ C ≠ starImage π B ∧ ¬ Disjoint (starImage π B) Λ}
      · rw [Set.indicator_of_mem hB,
          Set.indicator_of_mem (show B ∈ {C : Finset S | IsRep Δ anchor C
            ∧ ¬ Disjoint (starImage π C) Λ ∧ ¬ C ⊆ Δ} from
              ⟨hB.1, hB.2.2.2, fun hsub ↦ hB.2.2.1 (starImage_eq_self hπ hsub).symm⟩)]
      · rw [Set.indicator_of_notMem hB _]
        exact zero_le
    · intro A hA
      apply Set.indicator_of_notMem
      exact fun hmem ↦ hA hmem.2.1.symm
  calc ∑' A : Finset S, periodicTermBound Φ Δ π anchor Λ A
      = (∑' A : Finset S, {C : Finset S | ¬ Disjoint C Λ ∧ ¬ C ⊆ Δ}.indicator w A)
        + ∑' A : Finset S, ∑' B : Finset S,
          {C : Finset S | IsRep Δ anchor C ∧ starImage π C = A ∧ C ≠ A
            ∧ ¬ Disjoint A Λ}.indicator w B := ENNReal.tsum_add
    _ ≤ Φ.tailWeight Δ Λ + Φ.tailWeight Δ Λ := add_le_add le_rfl hswap
    _ = 2 * Φ.tailWeight Δ Λ := (two_mul _).symm

/-- **Georgii (4.20)(2), the Hamiltonian estimate.**
`‖H^{Φ̃^Δ − Φ}_Λ‖ ≤ 2 ∑_{A ∩ Λ ≠ ∅, A ⊄ Δ} ‖Φ_A‖`, in `ℝ≥0∞`. -/
theorem enorm_hamiltonian_periodicModification_sub_le [Countable S] [IsPotential Φ]
    [IsAbsolutelySummable Φ] (hπ : IsTorusReduction G Δ π) (ha : IsEquivariantAnchor P anchor)
    (hΦ : ∀ g : P, Potential.map (actionShift E g) Φ = Φ) (Λ : Finset S) (η : S → E) :
    ‖(periodicModification Φ Δ π anchor).hamiltonian Λ η - Φ.hamiltonian Λ η‖ₑ
      ≤ 2 * Φ.tailWeight Δ Λ := by
  have := isAbsolutelySummable_periodicModification_of_map_actionShift (Φ := Φ) hπ ha hΦ
  have hsT : Summable ((periodicModification Φ Δ π anchor).hamiltonianTerms Λ η) :=
    summable_hamiltonianTerms Λ η
  have hsΦ : Summable (Φ.hamiltonianTerms Λ η) := summable_hamiltonianTerms Λ η
  have hdiff : (periodicModification Φ Δ π anchor).hamiltonian Λ η - Φ.hamiltonian Λ η
      = ∑' B : Finset S, ((periodicModification Φ Δ π anchor).hamiltonianTerms Λ η B
          - Φ.hamiltonianTerms Λ η B) := by
    rw [hamiltonian_eq_tsum (Φ := periodicModification Φ Δ π anchor) Λ η,
      hamiltonian_eq_tsum (Φ := Φ) Λ η]
    exact (hsT.tsum_sub hsΦ).symm
  rw [hdiff]
  refine le_trans enorm_tsum_le_tsum_enorm (le_trans (ENNReal.tsum_le_tsum fun A ↦
    enorm_hamiltonianTerms_periodicModification_sub_le hπ ha hΦ Λ A η) ?_)
  exact tsum_periodicTermBound_le hπ ha hΦ Λ

/-- **Georgii (4.20)(2), the Hamiltonian estimate**, for sites acted on by a group of periods:
`|H^{Φ̃^Δ}_Λ(η) − H^Φ_Λ(η)| ≤ 2 ∑_{A ∩ Λ ≠ ∅, A ⊄ Δ} ‖Φ_A‖ = 2 · tail Δ Λ`. -/
theorem abs_hamiltonian_periodicModification_sub_le_of_map_actionShift [Countable S]
    [IsPotential Φ] [IsAbsolutelySummable Φ] (hπ : IsTorusReduction G Δ π)
    (ha : IsEquivariantAnchor P anchor)
    (hΦ : ∀ g : P, Potential.map (actionShift E g) Φ = Φ) (Λ : Finset S) (η : S → E) :
    |(periodicModification Φ Δ π anchor).hamiltonian Λ η - Φ.hamiltonian Λ η|
      ≤ 2 * Φ.tail Δ Λ := by
  have h := enorm_hamiltonian_periodicModification_sub_le hπ ha hΦ Λ η
  rw [← ENNReal.toReal_le_toReal (by simp)
    (ENNReal.mul_ne_top (by simp) (tailWeight_ne_top (Φ := Φ) Δ Λ))] at h
  simpa [Real.enorm_eq_ofReal_abs, ENNReal.toReal_ofReal (abs_nonneg _), tail,
    ENNReal.toReal_mul] using h

end PeriodicModification

/-! ### The regular action: Georgii's statements for shift-invariant potentials -/

section PeriodicModificationRegular

variable {S E : Type*} [MeasurableSpace E] [AddCommGroup S] [DecidableEq S]
  {G : AddSubgroup S} {Δ : Finset S} {π : S → S} {anchor : Finset S → S} {Φ : Potential S E}

/-- **Georgii (4.20)(2).** The periodic modification of a shift-invariant `Φ ∈ ℬ` is again
absolutely summable, hence `λ`-admissible for every *finite* a priori measure `λ`: by Georgii
(2.14), a `Φ ∈ ℬ` is `λ`-admissible if and only if `λ` is finite. -/
lemma isAbsolutelySummable_periodicModification [IsAbsolutelySummable Φ]
    (hπ : IsTorusReduction G Δ π) (ha : IsAnchor anchor) (hΦ : Φ.IsShiftInvariant) :
    IsAbsolutelySummable (periodicModification Φ Δ π anchor) :=
  isAbsolutelySummable_periodicModification_of_map_actionShift hπ ha hΦ.map_actionShift

/-- **Georgii (4.20)(2).** The periodic modification of an absolutely summable shift-invariant
potential is a potential. -/
lemma isPotential_periodicModification [Countable S] [IsPotential Φ] [IsAbsolutelySummable Φ]
    (hπ : IsTorusReduction G Δ π) (ha : IsAnchor anchor) (hΦ : Φ.IsShiftInvariant) :
    IsPotential (periodicModification Φ Δ π anchor) :=
  isPotential_periodicModification_of_map_actionShift hπ ha hΦ.map_actionShift

/-- **Georgii (4.20)(2), the Hamiltonian estimate.**
`|H^{Φ̃^Δ}_Λ(η) − H^Φ_Λ(η)| ≤ 2 ∑_{A ∩ Λ ≠ ∅, A ⊄ Δ} ‖Φ_A‖ = 2 · tail Δ Λ`. -/
theorem abs_hamiltonian_periodicModification_sub_le [Countable S] [IsPotential Φ]
    [IsAbsolutelySummable Φ] (hπ : IsTorusReduction G Δ π) (ha : IsAnchor anchor)
    (hΦ : Φ.IsShiftInvariant) (Λ : Finset S) (η : S → E) :
    |(periodicModification Φ Δ π anchor).hamiltonian Λ η - Φ.hamiltonian Λ η|
      ≤ 2 * Φ.tail Δ Λ :=
  abs_hamiltonian_periodicModification_sub_le_of_map_actionShift hπ ha hΦ.map_actionShift Λ η

end PeriodicModificationRegular

/-! ### Georgii (4.20)(2) for a potential of local terms: the periodic Hamiltonian of the box -/

section PeriodicModificationOfLocal

variable {P S E ι : Type*} [MeasurableSpace E] [AddGroup P] [AddAction P S] [DecidableEq S]
  {G : AddSubgroup P} {Δ : Finset S} {π : S → S} {anchor : Finset S → S}
  {supp : ι → Finset S} {φ : ι → (S → E) → ℝ}

/-- **The fibres of the periodic modification of a potential of local terms**: `Φ̃^Δ_A` is the sum
of the terms `φ_b ∘ σ̃_Δ` whose support is a representative projecting onto `A`, given a finite set
`t` of exactly the terms with a representative support. -/
lemma periodicModification_ofLocal_apply_eq_sum {t : Finset ι}
    (ht : ∀ b, b ∈ t ↔ IsRep Δ anchor (supp b)) (A : Finset S) (η : S → E) :
    periodicModification (ofLocal supp φ) Δ π anchor A η
      = ∑ b ∈ t with starImage π (supp b) = A, φ b (periodicExtend π η) := by
  classical
  set s := t.filter fun b ↦ starImage π (supp b) = A with hs
  have hsmem : ∀ b, b ∈ s ↔ IsRep Δ anchor (supp b) ∧ starImage π (supp b) = A := fun b ↦ by
    rw [hs, Finset.mem_filter, ht]
  rw [periodicModification_apply, tsum_eq_sum (s := s.image supp) fun B hB ↦ ?_,
    ← Finset.sum_fiberwise_of_maps_to (g := supp) (t := s.image supp)
      fun b hb ↦ Finset.mem_image_of_mem supp hb]
  · refine Finset.sum_congr rfl fun B hB ↦ ?_
    obtain ⟨b₀, hb₀, rfl⟩ := Finset.mem_image.1 hB
    rw [Set.indicator_of_mem (show supp b₀ ∈ {B : Finset S | IsRep Δ anchor B ∧
      starImage π B = A} from (hsmem b₀).1 hb₀), ofLocal_apply]
    refine finsum_mem_eq_sum_of_subset _ (fun b hb ↦ ?_) fun b hb ↦ ?_
    · have hbB : supp b = supp b₀ := hb.1
      rw [Finset.coe_filter]
      exact ⟨(hsmem b).2 (hbB ▸ (hsmem b₀).1 hb₀), hbB⟩
    · rw [Finset.coe_filter] at hb
      exact hb.2
  · by_cases hBm : B ∈ {B : Finset S | IsRep Δ anchor B ∧ starImage π B = A}
    · rw [Set.indicator_of_mem hBm, ofLocal_apply]
      refine finsum_mem_of_eqOn_zero fun b hb ↦ absurd ?_ hB
      have hbB : supp b = B := hb
      exact Finset.mem_image.2 ⟨b, (hsmem b).2 (hbB ▸ hBm), hbB⟩
    · exact Set.indicator_of_notMem hBm _

/-- **Georgii (4.20)(2) for a potential of local terms: the periodic Hamiltonian of the box.** If
every site lies in the supports of finitely many terms, the Hamiltonian of `Φ̃^Δ` in `Δ` is the
finite sum of the terms whose support is a representative, read through the periodic
continuation: `H^{Φ̃^Δ}_Δ = ∑_{b : supp b ∈ ℛ} φ_b ∘ σ̃_Δ`. -/
theorem hamiltonian_periodicModification_ofLocal (hπ : IsTorusReduction G Δ π)
    (ha : IsEquivariantAnchor P anchor) (hloc : ∀ i, {b | i ∈ supp b}.Finite) (η : S → E) :
    (periodicModification (ofLocal supp φ) Δ π anchor).hamiltonian Δ η
      = ∑ᶠ b ∈ {b | IsRep Δ anchor (supp b)}, φ b (periodicExtend π η) := by
  classical
  have hT := finite_setOf_not_disjoint hloc Δ
  set t : Finset ι := hT.toFinset.filter fun b ↦ IsRep Δ anchor (supp b) with htdef
  have ht : ∀ b, b ∈ t ↔ IsRep Δ anchor (supp b) := fun b ↦ by
    rw [htdef, Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨Finset.not_disjoint_iff.2 ⟨_, ha.mem h.1, h.2⟩, h⟩⟩
  have hfib := periodicModification_ofLocal_apply_eq_sum (π := π) (φ := φ) ht
  have hstar : ∀ b ∈ t, ¬ Disjoint (starImage π (supp b)) Δ := fun b hb ↦ by
    obtain ⟨x, hx⟩ := starImage_nonempty.2 ((ht b).1 hb).1
    exact Finset.not_disjoint_iff.2 ⟨x, hx, starImage_subset hπ _ hx⟩
  rw [finsum_mem_eq_sum_of_subset (s := {b | IsRep Δ anchor (supp b)}) (t := t) _
    (fun b hb ↦ (ht b).2 hb.1) fun b hb ↦ (ht b).1 hb]
  have hzero : ∀ A ∉ t.image fun b ↦ starImage π (supp b),
      (periodicModification (ofLocal supp φ) Δ π anchor).hamiltonianTerms Δ η A = 0 := by
    intro A hA
    by_cases hAΔ : Disjoint A Δ
    · exact hamiltonianTerms_of_disjoint hAΔ η
    · rw [hamiltonianTerms_of_not_disjoint hAΔ, hfib A]
      refine Finset.sum_eq_zero fun b hb ↦ absurd ?_ hA
      rw [Finset.mem_filter] at hb
      exact Finset.mem_image.2 ⟨b, hb.1, hb.2⟩
  have hsum : HasSum ((periodicModification (ofLocal supp φ) Δ π anchor).hamiltonianTerms Δ η)
      (∑ b ∈ t, φ b (periodicExtend π η)) := by
    have heq : ∑ b ∈ t, φ b (periodicExtend π η)
        = ∑ A ∈ t.image fun b ↦ starImage π (supp b),
            (periodicModification (ofLocal supp φ) Δ π anchor).hamiltonianTerms Δ η A := by
      rw [← Finset.sum_fiberwise_of_maps_to (g := fun b ↦ starImage π (supp b))
        (t := t.image fun b ↦ starImage π (supp b)) fun b hb ↦ Finset.mem_image_of_mem _ hb]
      refine Finset.sum_congr rfl fun A hA ↦ ?_
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 hA
      rw [hamiltonianTerms_of_not_disjoint (hstar b hb), hfib]
    rw [heq]
    exact hasSum_sum_of_ne_finset_zero hzero
  exact hsum.volume.tsum_eq

end PeriodicModificationOfLocal

/-! ### Georgii (5.20)(3): the periodic modification `τ_N` of a transformation -/

section PeriodizeSites

variable {S : Type*} [AddCommGroup S] {G : AddSubgroup S} {Δ : Finset S} {π : S → S}
  {e : S ≃ S} {g i : S}

/-- **Georgii (5.20)(3).** The periodic modification of a map `e` of the sites along the torus
reduction `π`: `i ↦ π (e (π i)) + (i - π i)`. For a congruence-respecting bijection `e` it
satisfies Georgii's two defining conditions: (i) it commutes with the period translations
(`periodizeSites_add_of_mem`), and (ii) on the box `Δ` it is the reduction of `e`
(`periodizeSites_of_mem`, `periodizeSites_mem`, `periodizeSites_sub_mem`). -/
def periodizeSites (π e : S → S) (i : S) : S := π (e (π i)) + (i - π i)

lemma periodizeSites_apply (π e : S → S) (i : S) :
    periodizeSites π e i = π (e (π i)) + (i - π i) := rfl

/-- Georgii (5.20)(3), condition (i): `τ_{N*}(i + g) = τ_{N*} i + g` for periods `g ∈ G`. -/
lemma periodizeSites_add_of_mem (hπ : IsTorusReduction G Δ π) (e : S → S) (hg : g ∈ G) (i : S) :
    periodizeSites π e (i + g) = periodizeSites π e i + g := by
  unfold periodizeSites
  rw [hπ.add_mem i hg]
  abel

/-- Georgii (5.20)(3), condition (ii): on the box, the periodic modification of `e` is the
reduction of `e`. -/
lemma periodizeSites_of_mem (hπ : IsTorusReduction G Δ π) (e : S → S) (hi : i ∈ Δ) :
    periodizeSites π e i = π (e i) := by
  unfold periodizeSites
  rw [hπ.eq_self i hi, sub_self, add_zero]

/-- Georgii (5.20)(3), condition (ii): `τ_{N*} i ∈ Δ` for `i ∈ Δ`. -/
lemma periodizeSites_mem (hπ : IsTorusReduction G Δ π) (e : S → S) (hi : i ∈ Δ) :
    periodizeSites π e i ∈ Δ := by
  rw [periodizeSites_of_mem hπ e hi]
  exact hπ.mapsTo _

/-- Georgii (5.20)(3), condition (ii): `τ_{N*} i ≡ τ_* i` for `i ∈ Δ`. -/
lemma periodizeSites_sub_mem (hπ : IsTorusReduction G Δ π) (e : S → S) (hi : i ∈ Δ) :
    periodizeSites π e i - e i ∈ G := by
  rw [periodizeSites_of_mem hπ e hi]
  exact hπ.sub_mem' _

/-- A congruence-respecting bijection descends through the reduction: `π (e (π i)) = π (e i)`. -/
lemma IsTorusReduction.pi_apply_pi (hπ : IsTorusReduction G Δ π)
    (hcong : ∀ i j : S, i - j ∈ G → e i - e j ∈ G) (i : S) : π (e (π i)) = π (e i) :=
  hπ.reduce_eq _ _ (hcong _ _ (hπ.sub_mem' i))

/-- `τ_{N*} ∘ π = π ∘ τ_*`: the periodic modification covers `e` through the reduction. -/
lemma periodizeSites_pi (hπ : IsTorusReduction G Δ π)
    (hcong : ∀ i j : S, i - j ∈ G → e i - e j ∈ G) (i : S) :
    periodizeSites π (⇑e) (π i) = π (e i) := by
  rw [periodizeSites_of_mem hπ _ (hπ.mapsTo i)]
  exact hπ.pi_apply_pi hcong i

lemma pi_periodizeSites (hπ : IsTorusReduction G Δ π)
    (hcong : ∀ i j : S, i - j ∈ G → e i - e j ∈ G) (i : S) :
    π (periodizeSites π (⇑e) i) = π (e i) := by
  unfold periodizeSites
  rw [hπ.add_mem _ (hπ.sub_mem i), hπ.idem]
  exact hπ.pi_apply_pi hcong i

/-- The reduction composed with a congruence-respecting bijection is injective on the box; this
is where the finiteness of the fundamental domain is used (a surjective self-map of a finite set
is injective). -/
lemma injOn_pi_comp (hπ : IsTorusReduction G Δ π)
    (hcong : ∀ i j : S, i - j ∈ G → e i - e j ∈ G) : Set.InjOn (fun x ↦ π (e x)) Δ := by
  refine Finset.injOn_of_surjOn_of_card_le _ (fun x _ ↦ Finset.mem_coe.2 (hπ.mapsTo _))
    (fun y hy ↦ ⟨π (e.symm y), Finset.mem_coe.2 (hπ.mapsTo _), ?_⟩) le_rfl
  change π (e (π (e.symm y))) = y
  rw [hπ.pi_apply_pi hcong, Equiv.apply_symm_apply, hπ.eq_self y (Finset.mem_coe.1 hy)]

lemma injective_periodizeSites (hπ : IsTorusReduction G Δ π)
    (hcong : ∀ i j : S, i - j ∈ G → e i - e j ∈ G) :
    Function.Injective (periodizeSites π (⇑e)) := by
  intro i i' h
  have hpi : π i = π i' := by
    refine injOn_pi_comp hπ hcong (Finset.mem_coe.2 (hπ.mapsTo i))
      (Finset.mem_coe.2 (hπ.mapsTo i')) ?_
    change π (e (π i)) = π (e (π i'))
    rw [hπ.pi_apply_pi hcong, hπ.pi_apply_pi hcong, ← pi_periodizeSites hπ hcong i,
      ← pi_periodizeSites hπ hcong i', h]
  have h' := h
  unfold periodizeSites at h'
  rw [hpi] at h'
  have h2 : i - π i' = i' - π i' := add_left_cancel h'
  have h3 := congrArg (· + π i') h2
  simpa using h3

/-- The periodic modifications of `e` and `e.symm` are inverse bijections. -/
lemma periodizeSites_symm_rightInverse (hπ : IsTorusReduction G Δ π)
    (hcong : ∀ i j : S, i - j ∈ G → e i - e j ∈ G) (y : S) :
    periodizeSites π (⇑e) (periodizeSites π (⇑e.symm) y) = y := by
  have hb : π (periodizeSites π (⇑e.symm) y) = π (e.symm (π y)) := by
    unfold periodizeSites
    rw [hπ.add_mem _ (hπ.sub_mem y), hπ.idem]
  rw [periodizeSites_apply π (⇑e), hb, hπ.pi_apply_pi hcong, Equiv.apply_symm_apply, hπ.idem,
    periodizeSites_apply]
  abel

/-- **Georgii (5.20)(3).** The periodic modification of a congruence-respecting bijection of the
sites is again a bijection of the sites: Georgii's `τ_{N*}`, with inverse the periodic
modification of `τ_*⁻¹`. -/
def periodizeSitesEquiv (hπ : IsTorusReduction G Δ π) (e : S ≃ S)
    (hcong : ∀ i j : S, i - j ∈ G → e i - e j ∈ G) : S ≃ S where
  toFun := periodizeSites π ⇑e
  invFun := periodizeSites π ⇑e.symm
  right_inv := periodizeSites_symm_rightInverse hπ hcong
  left_inv := fun _ ↦ injective_periodizeSites hπ hcong
    (periodizeSites_symm_rightInverse hπ hcong _)

@[simp] lemma periodizeSitesEquiv_apply (hπ : IsTorusReduction G Δ π)
    (hcong : ∀ i j : S, i - j ∈ G → e i - e j ∈ G) (i : S) :
    periodizeSitesEquiv hπ e hcong i = periodizeSites π (⇑e) i := rfl

@[simp] lemma periodizeSitesEquiv_symm_apply (hπ : IsTorusReduction G Δ π)
    (hcong : ∀ i j : S, i - j ∈ G → e i - e j ∈ G) (i : S) :
    (periodizeSitesEquiv hπ e hcong).symm i = periodizeSites π (⇑e.symm) i := rfl

/-- `τ_{N*}⁻¹ ∘ π = π ∘ τ_*⁻¹`: the inverse of the periodic modification covers `τ_*⁻¹` through
the reduction. -/
lemma periodizeSitesEquiv_symm_pi (hπ : IsTorusReduction G Δ π)
    (hcong : ∀ i j : S, i - j ∈ G → e i - e j ∈ G) (i : S) :
    (periodizeSitesEquiv hπ e hcong).symm (π i) = π (e.symm i) := by
  rw [periodizeSitesEquiv_symm_apply, periodizeSites_of_mem hπ _ (hπ.mapsTo i)]
  refine injOn_pi_comp hπ hcong (Finset.mem_coe.2 (hπ.mapsTo _))
    (Finset.mem_coe.2 (hπ.mapsTo _)) ?_
  change π (e (π (e.symm (π i)))) = π (e (π (e.symm i)))
  rw [hπ.pi_apply_pi hcong, hπ.pi_apply_pi hcong, Equiv.apply_symm_apply, Equiv.apply_symm_apply,
    hπ.idem]

/-- On the box, the periodic modification agrees with `e` wherever `e` stays in the box. -/
lemma periodizeSitesEquiv_apply_of_mem (hπ : IsTorusReduction G Δ π)
    (hcong : ∀ i j : S, i - j ∈ G → e i - e j ∈ G) (hi : i ∈ Δ) (hei : e i ∈ Δ) :
    periodizeSitesEquiv hπ e hcong i = e i := by
  rw [periodizeSitesEquiv_apply, periodizeSites_of_mem hπ _ hi, hπ.eq_self _ hei]

/-- On the box, the inverse of the periodic modification agrees with `e.symm` wherever `e.symm`
stays in the box. -/
lemma periodizeSitesEquiv_symm_apply_of_mem (hπ : IsTorusReduction G Δ π)
    (hcong : ∀ i j : S, i - j ∈ G → e i - e j ∈ G) (hi : i ∈ Δ) (hei : e.symm i ∈ Δ) :
    (periodizeSitesEquiv hπ e hcong).symm i = e.symm i := by
  rw [periodizeSitesEquiv_symm_apply, periodizeSites_of_mem hπ _ hi, hπ.eq_self _ hei]

/-- **Georgii (5.20)(3): `τ_{N*} Δ = Δ`** — the box is stable under the periodic modification. -/
lemma map_periodizeSitesEquiv_box (hπ : IsTorusReduction G Δ π) (e : S ≃ S)
    (hcong : ∀ i j : S, i - j ∈ G → e i - e j ∈ G) :
    Δ.map (periodizeSitesEquiv hπ e hcong).toEmbedding = Δ := by
  ext y
  rw [Finset.mem_map_equiv]
  constructor
  · intro h
    have h1 := periodizeSites_mem hπ (⇑e) h
    rwa [show periodizeSites π (⇑e) ((periodizeSitesEquiv hπ e hcong).symm y) = y from
      (periodizeSitesEquiv hπ e hcong).apply_symm_apply y] at h1
  · intro h
    exact periodizeSites_mem hπ (⇑e.symm) h

/-- The image of a `G`-translate under a bijection sending `G`-translations to `G`-translations
is a `G`-translate of the image. -/
lemma map_translate_of_forall_add {e : S ≃ S} {g g' : S} (h : ∀ i, e (i + g) = e i + g')
    (B : Finset S) :
    (translate B g).map e.toEmbedding = translate (B.map e.toEmbedding) g' := by
  ext y
  rw [Finset.mem_map_equiv, mem_translate, mem_translate, Finset.mem_map_equiv]
  have key : e.symm y - g = e.symm (y - g') := by
    have h1 : e (e.symm (y - g') + g) = y := by
      rw [h, Equiv.apply_symm_apply, sub_add_cancel]
    have h2 : e.symm y = e.symm (y - g') + g := by
      conv_lhs => rw [← h1]
      rw [Equiv.symm_apply_apply]
    rw [h2, add_sub_cancel_right]
  rw [key]

/-- Congruence-respecting bijections transport the projections `A ↦ A*`:
`(τ_* B)* = τ_{N*} B*` (Georgii's first justification of the displayed computation in
(5.20)(3)). -/
lemma starImage_map [DecidableEq S] (hπ : IsTorusReduction G Δ π) (e : S ≃ S)
    (hcong : ∀ i j : S, i - j ∈ G → e i - e j ∈ G) (B : Finset S) :
    starImage π (B.map e.toEmbedding)
      = (starImage π B).map (periodizeSitesEquiv hπ e hcong).toEmbedding := by
  rw [Finset.map_eq_image, Finset.map_eq_image, starImage, starImage, Finset.image_image,
    Finset.image_image]
  exact Finset.image_congr fun b _ ↦ (periodizeSites_pi hπ hcong b).symm

/-- The inverse form of `starImage_map`: `(τ_*⁻¹ B)* = τ_{N*}⁻¹ B*`. -/
lemma starImage_map_symm [DecidableEq S] (hπ : IsTorusReduction G Δ π) (e : S ≃ S)
    (hcong : ∀ i j : S, i - j ∈ G → e i - e j ∈ G) (B : Finset S) :
    starImage π (B.map e.symm.toEmbedding)
      = (starImage π B).map (periodizeSitesEquiv hπ e hcong).symm.toEmbedding := by
  rw [Finset.map_eq_image, Finset.map_eq_image, starImage, starImage, Finset.image_image,
    Finset.image_image]
  exact Finset.image_congr fun b _ ↦ (periodizeSitesEquiv_symm_pi hπ hcong b).symm

end PeriodizeSites

/-! ### Georgii (5.20)(3): periodizable transformations and the modification `τ_N` -/

section Periodize

variable {S E : Type*} [MeasurableSpace E] [AddCommGroup S] {G : AddSubgroup S} {Δ : Finset S}
  {π : S → S} {τ : Transformation S E} {g i : S}

/-- **Georgii (5.20)(3).** A transformation is *periodizable* along the torus `S / G` when its
spatial part maps `G`-translations to `G`-translations — in both directions, as the compositions
of translations, reflections and rotations in Georgii's group `T_λ^{(m)} ∘ R ∘ Θ` do — and its
spin parts are constant on the congruence classes modulo `G`, as `m`-periodic spins are whenever
the periods lie in `m·S`. Under these hypotheses Georgii's periodic modification `τ_N` of `τ` is
again a transformation (`Potential.periodize`), and the periodic modification `Φ̃^Δ` of a
`τ`-invariant potential is `τ_N`-invariant (`map_periodize_periodicModification`). -/
structure IsPeriodizable (G : AddSubgroup S) (τ : Transformation S E) : Prop where
  /-- The spins are constant on the congruence classes modulo the periods. -/
  spin_congr : ∀ ⦃i j : S⦄, i - j ∈ G → τ.spin i = τ.spin j
  /-- The spatial part maps the translation by a period to a translation by a period. -/
  exists_sites_add : ∀ g ∈ G, ∃ g' ∈ G, ∀ i, τ.sites (i + g) = τ.sites i + g'
  /-- The inverse spatial part maps the translation by a period to a translation by a period. -/
  exists_symm_add : ∀ g ∈ G, ∃ g' ∈ G, ∀ i, τ.sites.symm (i + g) = τ.sites.symm i + g'

namespace IsPeriodizable

variable (hτ : IsPeriodizable G τ)
include hτ

/-- The spatial part of a periodizable transformation respects the congruence. -/
lemma sites_sub_mem : ∀ i j : S, i - j ∈ G → τ.sites i - τ.sites j ∈ G := by
  intro i j hij
  obtain ⟨g', hg', h⟩ := hτ.exists_sites_add (i - j) hij
  have h1 : τ.sites i = τ.sites j + g' := by
    rw [← h j]
    congr 1
    abel
  rw [h1]
  simpa using hg'

/-- The inverse spatial part of a periodizable transformation respects the congruence. -/
lemma symm_sites_sub_mem : ∀ i j : S, i - j ∈ G → τ.sites.symm i - τ.sites.symm j ∈ G := by
  intro i j hij
  obtain ⟨g', hg', h⟩ := hτ.exists_symm_add (i - j) hij
  have h1 : τ.sites.symm i = τ.sites.symm j + g' := by
    rw [← h j]
    congr 1
    abel
  rw [h1]
  simpa using hg'

end IsPeriodizable

/-- Translations are periodizable along every torus (Georgii (5.20)(3): the lower bound
`Θ ⊆ I`). -/
lemma isPeriodizable_shift (G : AddSubgroup S) (t : S) : IsPeriodizable G (shift E t) where
  spin_congr _ _ _ := rfl
  exists_sites_add g hg := ⟨g, hg, fun i ↦ by
    simp only [MeasureTheory.GibbsMeasure.shift, Equiv.coe_addRight]
    abel⟩
  exists_symm_add g hg := ⟨g, hg, fun i ↦ by
    simp only [MeasureTheory.GibbsMeasure.shift, Equiv.addRight_symm, Equiv.coe_addRight]
    abel⟩

/-- **Georgii (5.20)(3).** The *periodic modification* `τ_N = (τ_{N*}; τ_i, i ∈ S)` of a
transformation `τ` along a torus reduction: the spatial part is the periodic modification
`periodizeSitesEquiv` of `τ_*`, the spins are those of `τ`. -/
def periodize (τ : Transformation S E) (hπ : IsTorusReduction G Δ π)
    (hτ : IsPeriodizable G τ) : Transformation S E where
  sites := periodizeSitesEquiv hπ τ.sites hτ.sites_sub_mem
  spin := τ.spin

@[simp] lemma periodize_sites (hπ : IsTorusReduction G Δ π) (hτ : IsPeriodizable G τ) :
    (periodize τ hπ hτ).sites = periodizeSitesEquiv hπ τ.sites hτ.sites_sub_mem := rfl

@[simp] lemma periodize_spin (hπ : IsTorusReduction G Δ π) (hτ : IsPeriodizable G τ) :
    (periodize τ hπ hτ).spin = τ.spin := rfl

/-- Georgii (5.20)(3): `τ_{N*} Δ = Δ` — the box is stable under the periodic modification of a
transformation. -/
lemma map_periodize_sites_box (hπ : IsTorusReduction G Δ π) (hτ : IsPeriodizable G τ) :
    Δ.map (periodize τ hπ hτ).sites.toEmbedding = Δ :=
  map_periodizeSitesEquiv_box hπ τ.sites hτ.sites_sub_mem

/-- **Georgii (5.20)(3), the key computation: `σ̃_Δ ∘ τ_N = τ ∘ σ̃_Δ`** — the periodic continuation
intertwines the periodic modification `τ_N` with `τ` itself. -/
lemma periodicExtend_periodize (hπ : IsTorusReduction G Δ π) (hτ : IsPeriodizable G τ)
    (ω : S → E) :
    periodicExtend π ((periodize τ hπ hτ).toFun ω) = τ.toFun (periodicExtend π ω) := by
  funext i
  change (periodize τ hπ hτ).spin (π i) (ω ((periodize τ hπ hτ).sites.symm (π i)))
      = τ.spin i (ω (π (τ.sites.symm i)))
  rw [periodize_spin, periodize_sites, periodizeSitesEquiv_symm_pi hπ hτ.sites_sub_mem,
    hτ.spin_congr (hπ.sub_mem' i)]

/-- The inverse form of `periodicExtend_periodize`: `σ̃_Δ ∘ τ_N⁻¹ = τ⁻¹ ∘ σ̃_Δ`. -/
lemma periodicExtend_periodize_inv (hπ : IsTorusReduction G Δ π) (hτ : IsPeriodizable G τ)
    (η : S → E) :
    periodicExtend π ((periodize τ hπ hτ).inv.toFun η) = τ.inv.toFun (periodicExtend π η) := by
  have h := periodicExtend_periodize hπ hτ ((periodize τ hπ hτ).inv.toFun η)
  rw [(periodize τ hπ hτ).toFun_inv_toFun] at h
  rw [h, τ.inv_toFun_toFun]

end Periodize

/-! ### Georgii (5.20)(3): `τ_N`-invariance of the periodic modification `Φ̃^Δ` -/

section MapPeriodize

variable {S E : Type*} [MeasurableSpace E] [AddCommGroup S] [DecidableEq S]
  {G : AddSubgroup S} {Δ : Finset S} {π : S → S} {anchor : Finset S → S}
  {Φ : Potential S E} {τ : Transformation S E}

omit [DecidableEq S] in
/-- The reindexing `B ↦ ℛ(e_* B)` of representatives along translation-respecting bijections is
inverted by `C ↦ ℛ(f_* C)` when `f` inverts `e`. -/
lemma red_map_red (hπ : IsTorusReduction G Δ π) (ha : IsAnchor anchor) {e f : S ≃ S}
    (hf : ∀ g ∈ G, ∃ g' ∈ G, ∀ i, f (i + g) = f i + g')
    (hef : ∀ C : Finset S, (C.map e.toEmbedding).map f.toEmbedding = C)
    {B : Finset S} (hB : IsRep Δ anchor B) :
    red π anchor ((red π anchor (B.map e.toEmbedding)).map f.toEmbedding) = B := by
  obtain ⟨v, hv, hmap⟩ := hf (π (anchor (B.map e.toEmbedding)) - anchor (B.map e.toEmbedding))
    (hπ.sub_mem' _)
  have h1 : (red π anchor (B.map e.toEmbedding)).map f.toEmbedding
      = translate ((B.map e.toEmbedding).map f.toEmbedding) v := by
    rw [red]
    exact map_translate_of_forall_add hmap _
  rw [h1, hef, red_translate hπ ha hv hB.1, red_eq_self hπ hB]

/-- **Georgii (5.20)(3), the reindexing step of the displayed computation**: for a
translation-respecting bijection `e` of the sites, `{ℛ(e_* B) : B ∈ ℛ, (e_* B)* = A}` is a
complete set of representatives over `A`, and the value `Φ_C ∘ σ̃_Δ` is constant on the classes,
so the two representative sums agree. -/
lemma tsum_indicator_isRep_starImage_map (hπ : IsTorusReduction G Δ π) (ha : IsAnchor anchor)
    (hΦs : Φ.IsShiftInvariant) {e : S ≃ S}
    (hadd : ∀ g ∈ G, ∃ g' ∈ G, ∀ i, e (i + g) = e i + g')
    (hsymm : ∀ g ∈ G, ∃ g' ∈ G, ∀ i, e.symm (i + g) = e.symm i + g')
    (A : Finset S) (η : S → E) :
    ∑' B : Finset S, {B : Finset S | IsRep Δ anchor B
        ∧ starImage π (B.map e.toEmbedding) = A}.indicator
          (fun B ↦ Φ (B.map e.toEmbedding) (periodicExtend π η)) B
      = ∑' B : Finset S, {B : Finset S | IsRep Δ anchor B ∧ starImage π B = A}.indicator
          (fun B ↦ Φ B (periodicExtend π η)) B := by
  classical
  set S₁ : Set (Finset S) :=
    {B : Finset S | IsRep Δ anchor B ∧ starImage π (B.map e.toEmbedding) = A} with hS₁
  set S₂ : Set (Finset S) := {B : Finset S | IsRep Δ anchor B ∧ starImage π B = A} with hS₂
  have hTo : ∀ B : Finset S, B ∈ S₁ → red π anchor (B.map e.toEmbedding) ∈ S₂ := by
    rintro B ⟨hBrep, hBstar⟩
    exact ⟨isRep_red hπ ha (Finset.map_nonempty.2 hBrep.1), by
      rw [starImage_red hπ]; exact hBstar⟩
  have hInv : ∀ C : Finset S, C ∈ S₂ → red π anchor (C.map e.symm.toEmbedding) ∈ S₁ := by
    rintro C ⟨hCrep, hCstar⟩
    refine ⟨isRep_red hπ ha (Finset.map_nonempty.2 hCrep.1), ?_⟩
    obtain ⟨v, hv, hmap⟩ := hadd (π (anchor (C.map e.symm.toEmbedding))
      - anchor (C.map e.symm.toEmbedding)) (hπ.sub_mem' _)
    have h1 : (red π anchor (C.map e.symm.toEmbedding)).map e.toEmbedding
        = translate ((C.map e.symm.toEmbedding).map e.toEmbedding) v := by
      rw [red]
      exact map_translate_of_forall_add hmap _
    rw [h1, Finset.map_map_symm, starImage_translate hπ hv]
    exact hCstar
  let Ω : S₁ ≃ S₂ :=
    { toFun := fun B ↦ ⟨red π anchor ((B : Finset S).map e.toEmbedding), hTo _ B.2⟩
      invFun := fun C ↦ ⟨red π anchor ((C : Finset S).map e.symm.toEmbedding), hInv _ C.2⟩
      left_inv := fun B ↦ Subtype.ext
        (red_map_red hπ ha hsymm (fun C ↦ Finset.map_symm_map e C) B.2.1)
      right_inv := fun C ↦ Subtype.ext
        (red_map_red hπ ha hadd (fun C ↦ Finset.map_map_symm e C) C.2.1) }
  calc ∑' B : Finset S, S₁.indicator (fun B ↦ Φ (B.map e.toEmbedding) (periodicExtend π η)) B
      = ∑' B : S₁, Φ ((B : Finset S).map e.toEmbedding) (periodicExtend π η) :=
        (tsum_subtype S₁ _).symm
    _ = ∑' B : S₁, Φ ((Ω B : Finset S)) (periodicExtend π η) :=
        tsum_congr fun B ↦
          (apply_periodicExtend_translate hπ hΦs (red_vector_mem hπ _) _ η).symm
    _ = ∑' C : S₂, Φ (C : Finset S) (periodicExtend π η) :=
        Ω.tsum_eq fun C : S₂ ↦ Φ (C : Finset S) (periodicExtend π η)
    _ = ∑' C : Finset S, S₂.indicator (fun C ↦ Φ C (periodicExtend π η)) C :=
        tsum_subtype S₂ fun C ↦ Φ C (periodicExtend π η)

/-- **Georgii (5.20)(3), the displayed computation:** the periodic modification `Φ̃^Δ` of a
`τ`-invariant shift-invariant potential `Φ` is invariant under the periodic modification `τ_N`
of `τ`: `Φ̃^Δ_{τ_{N*} A} ∘ τ_N = Φ̃^Δ_A`. -/
theorem map_periodize_periodicModification (hπ : IsTorusReduction G Δ π) (ha : IsAnchor anchor)
    (hΦs : Φ.IsShiftInvariant) (hτ : IsPeriodizable G τ) (hτΦ : Potential.map τ Φ = Φ) :
    Potential.map (periodize τ hπ hτ) (periodicModification Φ Δ π anchor)
      = periodicModification Φ Δ π anchor := by
  classical
  funext A η
  rw [Potential.map_apply, periodicModification_apply, periodicModification_apply]
  simp only [periodize_sites, periodicExtend_periodize_inv hπ hτ η]
  have hval : ∀ B : Finset S, Φ B (τ.inv.toFun (periodicExtend π η))
      = Φ (B.map τ.sites.toEmbedding) (periodicExtend π η) := by
    intro B
    have h := (map_eq_iff τ Φ).1 hτΦ B (τ.inv.toFun (periodicExtend π η))
    rw [τ.toFun_inv_toFun] at h
    exact h.symm
  have hsets : {B : Finset S | IsRep Δ anchor B ∧ starImage π B
      = A.map (periodizeSitesEquiv hπ τ.sites hτ.sites_sub_mem).symm.toEmbedding}
      = {B : Finset S | IsRep Δ anchor B
          ∧ starImage π (B.map τ.sites.toEmbedding) = A} := by
    ext B
    refine and_congr_right fun _ ↦ ?_
    rw [starImage_map hπ τ.sites hτ.sites_sub_mem]
    constructor
    · intro h
      rw [h, Finset.map_map_symm]
    · intro h
      rw [← h, Finset.map_symm_map]
  rw [hsets]
  simp only [hval]
  exact tsum_indicator_isRep_starImage_map hπ ha hΦs hτ.exists_sites_add hτ.exists_symm_add A η

end MapPeriodize

/-! ### Georgii (5.20)(3): `τ_N → τ` on the local events -/

section PeriodizeLocal

variable {S E : Type*} [MeasurableSpace E] [AddCommGroup S] [DecidableEq S]
  {G : AddSubgroup S} {Δ : Finset S} {π : S → S} {τ : Transformation S E}

omit [DecidableEq S] in
/-- On events seen through a volume that lies inside the box together with its `τ_*⁻¹`-image,
the periodic modification `τ_N` acts as `τ`. -/
lemma preimage_periodize_eq (hπ : IsTorusReduction G Δ π) (hτ : IsPeriodizable G τ)
    {Λ : Finset S} {A : Set (S → E)}
    (hA : MeasurableSet[cylinderEvents (X := fun _ : S ↦ E) (Λ : Set S)] A)
    (hΛ : Λ ⊆ Δ) (hΛ' : ∀ i ∈ Λ, τ.sites.symm i ∈ Δ) :
    (periodize τ hπ hτ).toFun ⁻¹' A = τ.toFun ⁻¹' A := by
  ext ω
  simp only [Set.mem_preimage]
  refine mem_congr_of_measurableSet_cylinderEvents hA fun i hi ↦ ?_
  have hiΛ : i ∈ Λ := hi
  change (periodize τ hπ hτ).spin i (ω ((periodize τ hπ hτ).sites.symm i))
      = τ.spin i (ω (τ.sites.symm i))
  rw [periodize_spin, periodize_sites,
    periodizeSitesEquiv_symm_apply_of_mem hπ hτ.sites_sub_mem (hΛ hiΛ) (hΛ' i hiΛ)]

omit [DecidableEq S] in
/-- **Georgii (5.20)(3): `f ∘ τ_N = f ∘ τ` eventually for `f ∈ 𝓛`.** Along an exhausting net of
boxes, the periodic modifications `τ_N` of `τ` eventually agree with `τ` on every local event —
the convergence hypothesis of Proposition (5.18) in its indicator form. -/
lemma eventually_preimage_periodize_eq {ι : Type*} {l : Filter ι} {Gs : ι → AddSubgroup S}
    {Δs : ι → Finset S} {πs : ι → S → S} (hπ : ∀ a, IsTorusReduction (Gs a) (Δs a) (πs a))
    (τ : Transformation S E) (hτ : ∀ a, IsPeriodizable (Gs a) τ)
    (hΔ : Filter.Tendsto Δs l Filter.atTop) {A : Set (S → E)} (hA : A ∈ localEvents S E) :
    ∀ᶠ a in l, (periodize τ (hπ a) (hτ a)).toFun ⁻¹' A = τ.toFun ⁻¹' A := by
  classical
  obtain ⟨Λ, hΛ⟩ := mem_localEvents_iff_cylinderEvents.1 hA
  filter_upwards [hΔ.eventually (Filter.eventually_ge_atTop (Λ ∪ Λ.image τ.sites.symm))]
    with a haΔ
  exact preimage_periodize_eq (hπ a) (hτ a) hΛ
    (fun i hi ↦ haΔ (Finset.mem_union_left _ hi))
    fun i hi ↦ haΔ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hi))

end PeriodizeLocal

/-! ### Georgii Example (4.20)(2): periodic boundary conditions -/

section PeriodicBoundary

variable {P S E : Type*} [Countable S] [MeasurableSpace E] [AddGroup P] [AddAction P S]
  [DecidableEq S] {Φ : Potential S E} [IsPotential Φ] [IsAbsolutelySummable Φ]
  {ι : Type*} {l : Filter ι} {G : ι → AddSubgroup P} {Δ : ι → Finset S} {π : ι → S → S}
  {anchor : Finset S → S}
  (ν : Measure E) [IsProbabilityMeasure ν] (β : ℝ)

/-- **Georgii (4.19) for the periodic modifications**: `γ^{Φ̃^Δ} → γ^Φ` uniformly in the
𝓛-topology as `Δ ↑ S`, with `D`-function `2 · tail Δ Λ`, for sites acted on by a group of
periods. -/
theorem tendsto_dist_action_periodicModification
    (hπ : ∀ i, IsTorusReduction (G i) (Δ i) (π i)) (ha : IsEquivariantAnchor P anchor)
    (hΦ : ∀ g : P, Potential.map (actionShift E g) Φ = Φ) (hΔ : Tendsto Δ l atTop) :
    haveI := fun i ↦
      isPotential_periodicModification_of_map_actionShift (Φ := Φ) (hπ i) ha hΦ
    haveI := fun i ↦
      isAbsolutelySummable_periodicModification_of_map_actionShift (Φ := Φ) (hπ i) ha hΦ
    ∀ (Λ : Finset S) ⦃f : lp (fun _ : S → E ↦ ℝ) ∞⦄, f ∈ localFunctions S E →
      Tendsto (fun i ↦ dist
        ((gibbsSpecificationOfAbsolutelySummable
          (Φ := periodicModification Φ (Δ i) (π i) anchor) ν β).action Λ f)
        ((gibbsSpecificationOfAbsolutelySummable (Φ := Φ) ν β).action Λ f)) l (𝓝 0) := by
  have := fun i ↦ isPotential_periodicModification_of_map_actionShift (Φ := Φ) (hπ i) ha hΦ
  have := fun i ↦
    isAbsolutelySummable_periodicModification_of_map_actionShift (Φ := Φ) (hπ i) ha hΦ
  exact tendsto_dist_action_gibbsSpecification_of_mem_localFunctions ν β
    (Φs := fun i ↦ periodicModification Φ (Δ i) (π i) anchor)
    (D := fun i Λ ↦ 2 * Φ.tail (Δ i) Λ)
    (fun i Λ η ↦
      abs_hamiltonian_periodicModification_sub_le_of_map_actionShift (hπ i) ha hΦ Λ η)
    (fun Λ ↦ by simpa using ((tendsto_tail_atTop (Φ := Φ) Λ).comp hΔ).const_mul 2)

/-- **Georgii Example (4.20)(2) for sites acted on by a group of periods.** Let a group `P` act on
the sites, `(G_i, Δ_i, π_i)` be torus reductions for subgroups `G_i ≤ P` acting freely with boxes
`Δ_i ↑ S`, and `anchor` be `P`-equivariant. Every cluster point of the periodic-boundary net
`i ↦ ν_i γ^{Φ̃^{Δ_i}}_{Δ_i}` is a Gibbs measure for a potential `Φ ∈ ℬ` invariant under the
shifts of the action. Georgii's statement, on an additive group of sites, is
`mem_GP_of_mapClusterPt_periodicModification`. -/
theorem mem_GP_of_mapClusterPt_periodicModification_of_map_actionShift [l.NeBot]
    (hπ : ∀ i, IsTorusReduction (G i) (Δ i) (π i)) (ha : IsEquivariantAnchor P anchor)
    (hΦ : ∀ g : P, Potential.map (actionShift E g) Φ = Φ) (hΔ : Tendsto Δ l atTop)
    (νs : ι → ProbabilityMeasure (S → E)) {μ : ProbabilityMeasure (S → E)}
    (hcp : haveI := fun i ↦
        isPotential_periodicModification_of_map_actionShift (Φ := Φ) (hπ i) ha hΦ
      haveI := fun i ↦
        isAbsolutelySummable_periodicModification_of_map_actionShift (Φ := Φ) (hπ i) ha hΦ
      MapClusterPt (WithSetwiseTopology.ofMeasure μ : WithLocalConvergence S E) l
      fun i ↦ WithSetwiseTopology.ofMeasure
        ((gibbsSpecificationOfAbsolutelySummable
          (Φ := periodicModification Φ (Δ i) (π i) anchor) ν β).bindPM (Δ i) (νs i))) :
    μ ∈ GP (gibbsSpecificationOfAbsolutelySummable (Φ := Φ) ν β) := by
  have := fun i ↦ isPotential_periodicModification_of_map_actionShift (Φ := Φ) (hπ i) ha hΦ
  have := fun i ↦
    isAbsolutelySummable_periodicModification_of_map_actionShift (Φ := Φ) (hπ i) ha hΦ
  exact mem_GP_of_mapClusterPt (isQuasilocal_gibbsSpecificationOfAbsolutelySummable (Φ := Φ) ν β)
    hΔ (tendsto_dist_action_periodicModification ν β hπ ha hΦ hΔ) hcp

end PeriodicBoundary

/-! ### Georgii Example (4.20)(2) on an additive group of sites -/

section PeriodicBoundaryRegular

variable {S E : Type*} [Countable S] [MeasurableSpace E] [AddCommGroup S] [DecidableEq S]
  {Φ : Potential S E} [IsPotential Φ] [IsAbsolutelySummable Φ]
  {ι : Type*} {l : Filter ι} {G : ι → AddSubgroup S} {Δ : ι → Finset S} {π : ι → S → S}
  {anchor : Finset S → S}
  (ν : Measure E) [IsProbabilityMeasure ν] (β : ℝ)

/-- **Georgii Example (4.20)(2).** Every cluster point of the periodic-boundary net
`Δ ↦ ν_Δ γ^{Φ̃^Δ}_Δ`, `Δ ↑ S`, is a Gibbs measure for the shift-invariant potential `Φ ∈ ℬ`: the
regular action in `mem_GP_of_mapClusterPt_periodicModification_of_map_actionShift`. -/
theorem mem_GP_of_mapClusterPt_periodicModification [l.NeBot]
    (hπ : ∀ i, IsTorusReduction (G i) (Δ i) (π i)) (ha : IsAnchor anchor)
    (hΦ : Φ.IsShiftInvariant) (hΔ : Tendsto Δ l atTop)
    (νs : ι → ProbabilityMeasure (S → E)) {μ : ProbabilityMeasure (S → E)}
    (hcp : haveI := fun i ↦ isPotential_periodicModification (Φ := Φ) (hπ i) ha hΦ
      haveI := fun i ↦ isAbsolutelySummable_periodicModification (Φ := Φ) (hπ i) ha hΦ
      MapClusterPt (WithSetwiseTopology.ofMeasure μ : WithLocalConvergence S E) l
      fun i ↦ WithSetwiseTopology.ofMeasure
        ((gibbsSpecificationOfAbsolutelySummable
          (Φ := periodicModification Φ (Δ i) (π i) anchor) ν β).bindPM (Δ i) (νs i))) :
    μ ∈ GP (gibbsSpecificationOfAbsolutelySummable (Φ := Φ) ν β) :=
  mem_GP_of_mapClusterPt_periodicModification_of_map_actionShift ν β hπ ha hΦ.map_actionShift
    hΔ νs hcp

/-- **Georgii Example (4.20)(2)** for a configurational boundary condition: every cluster point
of the net `(γ^{Φ̃^Δ}_Δ(·|ω))_Δ` of Gibbs distributions with periodic boundary condition belongs
to `𝒢(Φ)`. -/
theorem mem_GP_of_mapClusterPt_periodicModification_finiteVolumeDistributions [l.NeBot]
    (hπ : ∀ i, IsTorusReduction (G i) (Δ i) (π i)) (ha : IsAnchor anchor)
    (hΦ : Φ.IsShiftInvariant) (hΔ : Tendsto Δ l atTop) (ω : S → E)
    {μ : ProbabilityMeasure (S → E)}
    (hcp : haveI := fun i ↦ isPotential_periodicModification (Φ := Φ) (hπ i) ha hΦ
      haveI := fun i ↦ isAbsolutelySummable_periodicModification (Φ := Φ) (hπ i) ha hΦ
      MapClusterPt (WithSetwiseTopology.ofMeasure μ : WithLocalConvergence S E) l
      fun i ↦ WithSetwiseTopology.ofMeasure
        (finiteVolumeDistributions (gibbsSpecificationOfAbsolutelySummable
          (Φ := periodicModification Φ (Δ i) (π i) anchor) ν β) ω (Δ i))) :
    μ ∈ GP (gibbsSpecificationOfAbsolutelySummable (Φ := Φ) ν β) := by
  have := fun i ↦ isPotential_periodicModification (Φ := Φ) (hπ i) ha hΦ
  have := fun i ↦ isAbsolutelySummable_periodicModification (Φ := Φ) (hπ i) ha hΦ
  refine mem_GP_of_mapClusterPt_periodicModification ν β hπ ha hΦ hΔ
    (fun _ ↦ ⟨Measure.dirac ω, inferInstance⟩) ?_
  have h : ∀ i : ι,
      (gibbsSpecificationOfAbsolutelySummable
          (Φ := periodicModification Φ (Δ i) (π i) anchor) ν β).bindPM (Δ i)
          ⟨Measure.dirac ω, inferInstance⟩
        = finiteVolumeDistributions (gibbsSpecificationOfAbsolutelySummable
            (Φ := periodicModification Φ (Δ i) (π i) anchor) ν β) ω (Δ i) :=
    fun i ↦ Subtype.ext (Measure.dirac_bind
      ((gibbsSpecificationOfAbsolutelySummable
        (Φ := periodicModification Φ (Δ i) (π i) anchor) ν β).measurable_kernel_toMeasure (Δ i)) ω)
  simpa only [h] using hcp

end PeriodicBoundaryRegular

/-! ### The boxes of `ℤ` as tori: the hypotheses are satisfiable -/

section IntBoxes

/-- Reduction of `ℤ` modulo `p` onto the box `[m, m + p)`, Georgii's identification of a box
with the torus `ℤ / pℤ`. -/
def intReduce (m p : ℤ) : ℤ → ℤ := fun i ↦ m + (i - m) % p

/-- **Georgii (4.20)(2) on `ℤ`.** The box `[m, m + p)` is a fundamental domain for `pℤ`, with
reduction `intReduce m p`. -/
lemma isTorusReduction_intReduce {p : ℤ} (hp : 0 < p) (m : ℤ) :
    IsTorusReduction (AddSubgroup.zmultiples p) (Finset.Ico m (m + p)) (intReduce m p) := by
  refine .of_sub_mem (fun i ↦ ?_) (fun i hi ↦ ?_) (fun i ↦ ?_) fun i j h ↦ ?_
  · rw [Finset.mem_Ico, intReduce]
    constructor
    · simpa using Int.emod_nonneg (i - m) hp.ne'
    · have := Int.emod_lt_of_pos (i - m) hp
      omega
  · rw [Finset.mem_Ico] at hi
    rw [intReduce, Int.emod_eq_of_lt (by omega) (by omega)]
    ring
  · rw [AddSubgroup.mem_zmultiples_iff]
    refine ⟨(i - m) / p, ?_⟩
    rw [intReduce, smul_eq_mul, Int.emod_def]
    ring
  · rw [AddSubgroup.mem_zmultiples_iff] at h
    obtain ⟨k, hk⟩ := h
    rw [smul_eq_mul] at hk
    have hdvd : p ∣ (i - m) - (j - m) := ⟨k, by linear_combination -hk⟩
    rw [intReduce, intReduce]
    have : (i - m) % p = (j - m) % p :=
      Int.ModEq.symm (Int.modEq_iff_dvd.2 (by simpa using hdvd))
    rw [this]

/-- The least site of a nonempty volume: a translation-equivariant anchor on `ℤ`. -/
def minAnchor (B : Finset ℤ) : ℤ := if h : B.Nonempty then B.min' h else 0

/-- **Georgii (4.20)(2) on `ℤ`.** `minAnchor` selects one representative in each class of
translates, so the representative sets `ℛ(A)` exist. -/
lemma isAnchor_minAnchor : IsAnchor minAnchor := by
  refine .of_map_translate (fun B hB ↦ ?_) fun B hB g ↦ ?_
  · simp only [minAnchor, hB, ↓reduceDIte]
    exact B.min'_mem hB
  · have hBg : (translate B g).Nonempty := translate_nonempty.2 hB
    simp only [minAnchor, hB, hBg, ↓reduceDIte]
    refine le_antisymm (Finset.min'_le _ _ (mem_translate_of_mem (B.min'_mem hB))) ?_
    have hmem : (translate B g).min' hBg - g ∈ B :=
      mem_translate.1 ((translate B g).min'_mem hBg)
    have := B.min'_le _ hmem
    omega

end IntBoxes

/-! ### Shift-invariance on `ℤ^d` -/

section ShiftBridge

variable {E : Type*} [MeasurableSpace E] {d : ℕ}


end ShiftBridge

/-! ### Georgii (4.20)(2) on `ℤ`: the net of boxes -/

section IntPeriodicBoundary

/-- The left endpoint of the `n`-th box of `ℤ`. -/
def intBoxLeft (n : ℕ) : ℤ := -((n : ℤ) + 1)

/-- The side length of the `n`-th box of `ℤ`. -/
def intBoxLen (n : ℕ) : ℤ := 2 * ((n : ℤ) + 1)

lemma intBoxLen_pos (n : ℕ) : 0 < intBoxLen n := by
  rw [intBoxLen]; positivity

/-- A cofinal sequence in Georgii's directed set `𝒮_□` in dimension one: the boxes
`Δ_n = [-(n+1), n+1)`. -/
def intBox (n : ℕ) : Finset ℤ := Finset.Ico (intBoxLeft n) (intBoxLeft n + intBoxLen n)

/-- The `n`-th box of `ℤ`, viewed as the torus `ℤ / (2(n+1))ℤ`. -/
def intTorus (n : ℕ) : ℤ → ℤ := intReduce (intBoxLeft n) (intBoxLen n)

lemma isTorusReduction_intTorus (n : ℕ) :
    IsTorusReduction (AddSubgroup.zmultiples (intBoxLen n)) (intBox n) (intTorus n) :=
  isTorusReduction_intReduce (intBoxLen_pos n) _

/-- **`Δ_n ↑ ℤ`**: the boxes exhaust the lattice. -/
lemma tendsto_intBox_atTop : Filter.Tendsto intBox Filter.atTop Filter.atTop := by
  refine Filter.tendsto_atTop_atTop.2 fun Λ ↦ ⟨Λ.sup Int.natAbs, fun n hn x hx ↦ ?_⟩
  have hle : x.natAbs ≤ Λ.sup Int.natAbs := Finset.le_sup (f := Int.natAbs) hx
  rw [intBox, Finset.mem_Ico, intBoxLeft, intBoxLen]
  omega

variable {E : Type*} [MeasurableSpace E] {Φ : Potential ℤ E} [IsPotential Φ]
  [IsAbsolutelySummable Φ] (ν : Measure E) [IsProbabilityMeasure ν] (β : ℝ)

lemma isPotential_periodicModification_intBox (hΦ : Φ.IsShiftInvariant) (n : ℕ) :
    IsPotential (periodicModification Φ (intBox n) (intTorus n) minAnchor) :=
  isPotential_periodicModification (isTorusReduction_intTorus n) isAnchor_minAnchor hΦ

omit [IsPotential Φ] in
lemma isAbsolutelySummable_periodicModification_intBox (hΦ : Φ.IsShiftInvariant) (n : ℕ) :
    IsAbsolutelySummable (periodicModification Φ (intBox n) (intTorus n) minAnchor) :=
  isAbsolutelySummable_periodicModification (isTorusReduction_intTorus n) isAnchor_minAnchor hΦ

/-- **Georgii Example (4.20)(2) on `ℤ`.** Every cluster point of the periodic-boundary net
`(γ^{Φ̃^{Δ_n}}_{Δ_n})_n` over the boxes `Δ_n = [-(n+1), n+1)` is a Gibbs measure for the
shift-invariant potential `Φ ∈ ℬ`. -/
theorem mem_GP_of_mapClusterPt_intPeriodic
    (hΦ : Φ.IsShiftInvariant) (νs : ℕ → ProbabilityMeasure (ℤ → E))
    {μ : ProbabilityMeasure (ℤ → E)}
    (hcp : haveI := fun n ↦ isPotential_periodicModification_intBox (Φ := Φ) hΦ n
      haveI := fun n ↦ isAbsolutelySummable_periodicModification_intBox (Φ := Φ) hΦ n
      MapClusterPt (WithSetwiseTopology.ofMeasure μ : WithLocalConvergence ℤ E) atTop
      fun n : ℕ ↦ WithSetwiseTopology.ofMeasure
        ((gibbsSpecificationOfAbsolutelySummable
          (Φ := periodicModification Φ (intBox n) (intTorus n) minAnchor) ν β).bindPM
            (intBox n) (νs n))) :
    μ ∈ GP (gibbsSpecificationOfAbsolutelySummable (Φ := Φ) ν β) := by
  have := fun n ↦ isPotential_periodicModification_intBox (Φ := Φ) hΦ n
  have := fun n ↦ isAbsolutelySummable_periodicModification_intBox (Φ := Φ) hΦ n
  exact mem_GP_of_mapClusterPt_periodicModification ν β
    (G := fun n ↦ AddSubgroup.zmultiples (intBoxLen n)) isTorusReduction_intTorus
    isAnchor_minAnchor hΦ tendsto_intBox_atTop νs hcp

end IntPeriodicBoundary

/-! ### The boxes of `ℤ^d` as tori: Georgii's identification `Δ ≃ S / p·S` -/

section PiIntBoxes

variable {d : ℕ}

/-- **Georgii (4.20)(2) on `ℤ^d`.** The group of periods `p · S = ∏_k p_k ℤ`; two sites of
`ℤ^d` are congruent, `i ≡ j`, exactly when `i - j ∈ piPeriods p`, i.e. `i_k ≡ j_k (mod p_k)`
for every coordinate `k`. -/
def piPeriods (p : Fin d → ℤ) : AddSubgroup (Fin d → ℤ) :=
  AddSubgroup.pi Set.univ fun k ↦ AddSubgroup.zmultiples (p k)

@[simp] lemma mem_piPeriods {p g : Fin d → ℤ} :
    g ∈ piPeriods p ↔ ∀ k, g k ∈ AddSubgroup.zmultiples (p k) := by
  simp [piPeriods, AddSubgroup.mem_pi]

/-- **The periods of a cube.**  A vector is a period of the cube of side `p` exactly when it is
`p` times an integer vector; `r` is Georgii's relative period of Example (4.20)(2). -/
lemma mem_piPeriods_const_iff {p : ℤ} {g : Fin d → ℤ} :
    g ∈ piPeriods (fun _ ↦ p) ↔ ∃ r : Fin d → ℤ, g = p • r := by
  rw [mem_piPeriods]
  constructor
  · intro h
    choose r hr using fun k ↦ AddSubgroup.mem_zmultiples_iff.1 (h k)
    refine ⟨r, funext fun k ↦ ?_⟩
    have := hr k
    simp only [smul_eq_mul] at this
    simp only [Pi.smul_apply, smul_eq_mul, ← this, mul_comm]
  · rintro ⟨r, rfl⟩ k
    exact AddSubgroup.mem_zmultiples_iff.2 ⟨r k, by simp [mul_comm]⟩

/-- **Georgii (4.20)(2) on `ℤ^d`.** The rectangular box `Δ = ∏_k [m_k, m_k + p_k)`, a member of
Georgii's directed set `𝒮_□`. -/
def piBox (m p : Fin d → ℤ) : Finset (Fin d → ℤ) :=
  Fintype.piFinset fun k ↦ Finset.Ico (m k) (m k + p k)

@[simp] lemma mem_piBox {m p i : Fin d → ℤ} :
    i ∈ piBox m p ↔ ∀ k, i k ∈ Finset.Ico (m k) (m k + p k) := Fintype.mem_piFinset

/-- Coordinatewise reduction of `ℤ^d` modulo `∏_k p_k ℤ` onto the box `∏_k [m_k, m_k + p_k)`:
Georgii's map `i ↦ j(i)`. -/
def piIntReduce (m p : Fin d → ℤ) : (Fin d → ℤ) → Fin d → ℤ :=
  fun i k ↦ intReduce (m k) (p k) (i k)

@[simp] lemma piIntReduce_apply (m p i : Fin d → ℤ) (k : Fin d) :
    piIntReduce m p i k = intReduce (m k) (p k) (i k) := rfl

/-- **Georgii (4.20)(2) on `ℤ^d`.** The box `∏_k [m_k, m_k + p_k)` is a fundamental domain for
the period group `∏_k p_k ℤ`, with reduction `piIntReduce m p`: all four defining properties of
a torus reduction hold coordinatewise, by `isTorusReduction_intReduce` in each coordinate. -/
lemma isTorusReduction_piIntReduce {p : Fin d → ℤ} (hp : ∀ k, 0 < p k) (m : Fin d → ℤ) :
    IsTorusReduction (piPeriods p) (piBox m p) (piIntReduce m p) :=
  .of_sub_mem (fun i ↦ mem_piBox.2 fun k ↦ (isTorusReduction_intReduce (hp k) (m k)).mapsTo (i k))
    (fun i hi ↦
      funext fun k ↦ (isTorusReduction_intReduce (hp k) (m k)).eq_self (i k) (mem_piBox.1 hi k))
    (fun i ↦ mem_piPeriods.2 fun k ↦ (isTorusReduction_intReduce (hp k) (m k)).sub_mem (i k))
    fun i j h ↦ funext fun k ↦
      (isTorusReduction_intReduce (hp k) (m k)).reduce_eq (i k) (j k) (mem_piPeriods.1 h k)

/-! ### The lexicographic anchor on `ℤ^d` -/

variable (d) in
/-- The identification of `ℤ^d` with its lexicographically ordered copy, as an embedding of
site sets. The lexicographic order on `ℤ^d` is a translation-invariant linear order, so its
least element is a translation-equivariant anchor. -/
def toLexEmb : (Fin d → ℤ) ↪ Lex (Fin d → ℤ) := (toLex (α := Fin d → ℤ)).toEmbedding

@[simp] lemma toLexEmb_apply (i : Fin d → ℤ) : toLexEmb d i = toLex i := rfl

lemma map_toLexEmb_nonempty {B : Finset (Fin d → ℤ)} (hB : B.Nonempty) :
    (B.map (toLexEmb d)).Nonempty := by simpa using hB

/-- **Georgii (4.20)(2) on `ℤ^d`.** The lexicographically least site of a nonempty finite
volume; it selects one representative in each class of translates. -/
def lexAnchor (B : Finset (Fin d → ℤ)) : Fin d → ℤ :=
  if h : B.Nonempty then ofLex ((B.map (toLexEmb d)).min' (map_toLexEmb_nonempty h)) else 0

lemma lexAnchor_of_nonempty {B : Finset (Fin d → ℤ)} (hB : B.Nonempty)
    (h : (B.map (toLexEmb d)).Nonempty) :
    lexAnchor B = ofLex ((B.map (toLexEmb d)).min' h) := dite_eq_left hB

lemma lexAnchor_mem {B : Finset (Fin d → ℤ)} (hB : B.Nonempty) : lexAnchor B ∈ B := by
  obtain ⟨a, ha, hEq⟩ :=
    Finset.mem_map.1 ((B.map (toLexEmb d)).min'_mem (map_toLexEmb_nonempty hB))
  have hval : lexAnchor B = a := by
    rw [lexAnchor_of_nonempty hB (map_toLexEmb_nonempty hB), ← hEq]
    simp
  rwa [hval]

/-- The lexicographic order on `ℤ^d` is translation invariant, so the lexicographic anchor is
translation equivariant: `anchor (B + j) = anchor B + j`. -/
lemma lexAnchor_translate {B : Finset (Fin d → ℤ)} (hB : B.Nonempty) (g : Fin d → ℤ) :
    lexAnchor (translate B g) = lexAnchor B + g := by
  have hBg : (translate B g).Nonempty := translate_nonempty.2 hB
  have h1 := map_toLexEmb_nonempty hB
  have h2 := map_toLexEmb_nonempty hBg
  have key : ((translate B g).map (toLexEmb d)).min' h2
      = (B.map (toLexEmb d)).min' h1 + toLex g := by
    refine le_antisymm (Finset.min'_le _ _ ?_) ?_
    · obtain ⟨a, ha, hEq⟩ := Finset.mem_map.1 ((B.map (toLexEmb d)).min'_mem h1)
      refine Finset.mem_map.2 ⟨a + g, mem_translate_of_mem ha, ?_⟩
      rw [← hEq]
      rfl
    · obtain ⟨c, hc, hEq⟩ := Finset.mem_map.1 (((translate B g).map (toLexEmb d)).min'_mem h2)
      have hle : (B.map (toLexEmb d)).min' h1 ≤ toLex (c - g) :=
        Finset.min'_le _ _ (Finset.mem_map.2 ⟨c - g, mem_translate.1 hc, rfl⟩)
      have hcg : c - g + g = c := by abel
      calc (B.map (toLexEmb d)).min' h1 + toLex g ≤ toLex (c - g) + toLex g :=
            add_le_add hle le_rfl
        _ = toLexEmb d c := by
            change toLex (c - g + g) = toLex c
            rw [hcg]
        _ = ((translate B g).map (toLexEmb d)).min' h2 := hEq
  rw [lexAnchor_of_nonempty hBg h2, lexAnchor_of_nonempty hB h1, key]
  rfl

/-- **Georgii (4.20)(2) on `ℤ^d`.** `lexAnchor` is an anchor, so the representative sets
`ℛ(A)` exist on the lattice `ℤ^d`. -/
lemma isAnchor_lexAnchor : IsAnchor (lexAnchor (d := d)) :=
  .of_map_translate (fun _ hB ↦ lexAnchor_mem hB) fun _ hB g ↦ lexAnchor_translate hB g

end PiIntBoxes

/-! ### Georgii Example (4.20)(2) on `ℤ^d`: the net of cubes -/

section LatticePeriodicBoundary

variable {d : ℕ}

/-- A cofinal sequence in Georgii's directed set `𝒮_□` in dimension `d`: the cubes
`Δ_n = [-(n+1), n+1)^d`. -/
def latticeBox (d n : ℕ) : Finset (Fin d → ℤ) :=
  piBox (fun _ ↦ intBoxLeft n) fun _ ↦ intBoxLen n

/-- The `n`-th cube of `ℤ^d`, viewed as the torus `ℤ^d / 2(n+1)·ℤ^d`. -/
def latticeTorus (d n : ℕ) : (Fin d → ℤ) → Fin d → ℤ :=
  piIntReduce (fun _ ↦ intBoxLeft n) fun _ ↦ intBoxLen n

@[simp] lemma mem_latticeBox {n : ℕ} {x : Fin d → ℤ} :
    x ∈ latticeBox d n ↔ ∀ k, x k ∈ Finset.Ico (intBoxLeft n) (intBoxLeft n + intBoxLen n) :=
  mem_piBox

lemma isTorusReduction_latticeTorus (d n : ℕ) :
    IsTorusReduction (piPeriods fun _ : Fin d ↦ intBoxLen n) (latticeBox d n)
      (latticeTorus d n) :=
  isTorusReduction_piIntReduce (fun _ ↦ intBoxLen_pos n) _

/-- **`Δ_n ↑ ℤ^d`**: the cubes exhaust the lattice. -/
lemma tendsto_latticeBox_atTop : Tendsto (latticeBox d) atTop atTop := by
  refine Filter.tendsto_atTop_atTop.2 fun Λ ↦
    ⟨Λ.sup fun y ↦ Finset.univ.sup fun k ↦ (y k).natAbs, fun n hn x hx ↦ ?_⟩
  refine mem_latticeBox.2 fun k ↦ ?_
  have h1 : (x k).natAbs ≤ Finset.univ.sup fun k ↦ (x k).natAbs :=
    Finset.le_sup (f := fun k ↦ (x k).natAbs) (Finset.mem_univ k)
  have h2 : (Finset.univ.sup fun k ↦ (x k).natAbs)
      ≤ Λ.sup fun y : Fin d → ℤ ↦ Finset.univ.sup fun k ↦ (y k).natAbs :=
    Finset.le_sup (f := fun y : Fin d → ℤ ↦ Finset.univ.sup fun k ↦ (y k).natAbs) hx
  have h3 : (x k).natAbs ≤ n := (h1.trans h2).trans hn
  rw [Finset.mem_Ico, intBoxLeft, intBoxLen]
  omega

variable {E : Type*} [MeasurableSpace E] {Φ : Potential (Fin d → ℤ) E} [IsPotential Φ]
  [IsAbsolutelySummable Φ] (ν : Measure E) [IsProbabilityMeasure ν] (β : ℝ)

lemma isPotential_periodicModification_latticeBox (hΦ : Φ.IsShiftInvariant) (n : ℕ) :
    IsPotential (periodicModification Φ (latticeBox d n) (latticeTorus d n) lexAnchor) :=
  isPotential_periodicModification (isTorusReduction_latticeTorus d n) isAnchor_lexAnchor
    hΦ

omit [IsPotential Φ] in
lemma isAbsolutelySummable_periodicModification_latticeBox (hΦ : Φ.IsShiftInvariant) (n : ℕ) :
    IsAbsolutelySummable (periodicModification Φ (latticeBox d n) (latticeTorus d n) lexAnchor) :=
  isAbsolutelySummable_periodicModification (isTorusReduction_latticeTorus d n)
    isAnchor_lexAnchor hΦ

/-- **Georgii Example (4.20)(2) on `ℤ^d`.** Every cluster point of the periodic-boundary net
`(ν_n γ^{Φ̃^{Δ_n}}_{Δ_n})_n` over Georgii's cubes `Δ_n = [-(n+1), n+1)^d` is a Gibbs measure for
the shift-invariant potential `Φ ∈ ℬ`. -/
theorem mem_GP_of_mapClusterPt_latticePeriodic (hΦ : Φ.IsShiftInvariant)
    (νs : ℕ → ProbabilityMeasure ((Fin d → ℤ) → E))
    {μ : ProbabilityMeasure ((Fin d → ℤ) → E)}
    (hcp : haveI := fun n ↦ isPotential_periodicModification_latticeBox (Φ := Φ) hΦ n
      haveI := fun n ↦ isAbsolutelySummable_periodicModification_latticeBox (Φ := Φ) hΦ n
      MapClusterPt (WithSetwiseTopology.ofMeasure μ : WithLocalConvergence (Fin d → ℤ) E) atTop
      fun n : ℕ ↦ WithSetwiseTopology.ofMeasure
        ((gibbsSpecificationOfAbsolutelySummable
          (Φ := periodicModification Φ (latticeBox d n) (latticeTorus d n) lexAnchor)
            ν β).bindPM (latticeBox d n) (νs n))) :
    μ ∈ GP (gibbsSpecificationOfAbsolutelySummable (Φ := Φ) ν β) := by
  have := fun n ↦ isPotential_periodicModification_latticeBox (Φ := Φ) hΦ n
  have := fun n ↦ isAbsolutelySummable_periodicModification_latticeBox (Φ := Φ) hΦ n
  exact mem_GP_of_mapClusterPt_periodicModification ν β
    (G := fun n ↦ piPeriods fun _ : Fin d ↦ intBoxLen n)
    (fun n ↦ isTorusReduction_latticeTorus d n) isAnchor_lexAnchor
    hΦ tendsto_latticeBox_atTop νs hcp

/-- **Georgii Example (4.20)(2) on `ℤ^d`, with a configurational boundary condition.** For
every `ω`, each cluster point of the sequence `(γ^{Φ̃^{Δ_n}}_{Δ_n}(·|ω))_n` of Gibbs
distributions with periodic boundary condition over the cubes `Δ_n ↑ ℤ^d` belongs to `𝒢(Φ)`.
Georgii states this for the net over his whole directed set `𝒮_□` of rectangular boxes; that
form is `mem_GP_of_mapClusterPt_periodicModification_finiteVolumeDistributions`. -/
theorem mem_GP_of_mapClusterPt_latticePeriodic_finiteVolumeDistributions
    (hΦ : Φ.IsShiftInvariant) (ω : (Fin d → ℤ) → E)
    {μ : ProbabilityMeasure ((Fin d → ℤ) → E)}
    (hcp : haveI := fun n ↦ isPotential_periodicModification_latticeBox (Φ := Φ) hΦ n
      haveI := fun n ↦ isAbsolutelySummable_periodicModification_latticeBox (Φ := Φ) hΦ n
      MapClusterPt (WithSetwiseTopology.ofMeasure μ : WithLocalConvergence (Fin d → ℤ) E) atTop
      fun n : ℕ ↦ WithSetwiseTopology.ofMeasure
        (finiteVolumeDistributions (gibbsSpecificationOfAbsolutelySummable
          (Φ := periodicModification Φ (latticeBox d n) (latticeTorus d n) lexAnchor) ν β)
            ω (latticeBox d n))) :
    μ ∈ GP (gibbsSpecificationOfAbsolutelySummable (Φ := Φ) ν β) := by
  have := fun n ↦ isPotential_periodicModification_latticeBox (Φ := Φ) hΦ n
  have := fun n ↦ isAbsolutelySummable_periodicModification_latticeBox (Φ := Φ) hΦ n
  exact mem_GP_of_mapClusterPt_periodicModification_finiteVolumeDistributions ν β
    (G := fun n ↦ piPeriods fun _ : Fin d ↦ intBoxLen n)
    (fun n ↦ isTorusReduction_latticeTorus d n) isAnchor_lexAnchor
    hΦ tendsto_latticeBox_atTop ω hcp

end LatticePeriodicBoundary

/-! ### Georgii (4.20): the finite-volume Gibbs distribution with free / periodic boundary
condition -/

section SupportedIn

variable {S E : Type*} [Countable S] [MeasurableSpace E] {Ψ : Potential S E} {Δ : Finset S}
  (ν : Measure E) [IsProbabilityMeasure ν] (β : ℝ)

omit [Countable S] in
/-- Integrals of `𝓕_Δ`-measurable functions against the free kernel do not see the boundary
condition. -/
lemma lintegral_isssd_eq_of_cylinderEvents (Δ : Finset S) (ω : S → E) {f : (S → E) → ℝ≥0∞}
    (hf : Measurable[cylinderEvents (X := fun _ : S ↦ E) (Δ : Set S)] f) :
    ∫⁻ x, f x ∂(Specification.isssd (S := S) (E := E) ν Δ ω)
      = ∫⁻ x, f x ∂(Measure.infinitePi fun _ : S ↦ ν) := by
  have hm : cylinderEvents (X := fun _ : S ↦ E) (Δ : Set S) ≤ MeasurableSpace.pi :=
    cylinderEvents_le_pi (X := fun _ : S ↦ E)
  have htrim : (Specification.isssd (S := S) (E := E) ν Δ ω).trim hm
      = (Measure.infinitePi fun _ : S ↦ ν).trim hm := by
    refine @Measure.ext _ (cylinderEvents (X := fun _ : S ↦ E) (Δ : Set S)) _ _ fun A hA ↦ ?_
    rw [trim_measurableSet_eq hm hA, trim_measurableSet_eq hm hA]
    exact Specification.isssd_apply_of_mem_cylinderEvents ν Δ ω hA
  rw [← lintegral_trim hm hf, ← lintegral_trim hm hf, htrim]

omit [Countable S] in
/-- A potential supported in `Δ` has a Hamiltonian in `Δ` depending only on the sites of `Δ`. -/
lemma dependsOn_hamiltonian_of_supported [IsPotential Ψ]
    (hΨ : ∀ A : Finset S, ¬ A ⊆ Δ → Ψ A = 0) : DependsOn (Ψ.hamiltonian Δ) (Δ : Set S) := by
  intro x y hxy
  have hterms : Ψ.hamiltonianTerms Δ x = Ψ.hamiltonianTerms Δ y := by
    funext A
    by_cases hd : Disjoint A Δ
    · rw [hamiltonianTerms_of_disjoint hd, hamiltonianTerms_of_disjoint hd]
    · rw [hamiltonianTerms_of_not_disjoint hd, hamiltonianTerms_of_not_disjoint hd]
      by_cases hsub : A ⊆ Δ
      · exact IsPotential.eq_of_eqOn fun i hi ↦ hxy i (by exact_mod_cast hsub hi)
      · rw [hΨ A hsub]
        rfl
  rw [hamiltonian, hamiltonian, hterms]

lemma measurable_hamiltonian_of_supported [IsPotential Ψ] [IsSummable Ψ]
    (hΨ : ∀ A : Finset S, ¬ A ⊆ Δ → Ψ A = 0) :
    Measurable[cylinderEvents (X := fun _ : S ↦ E) (Δ : Set S)] (Ψ.hamiltonian Δ) :=
  (measurable_hamiltonian (Φ := Ψ) Δ).cylinderEvents_of_dependsOn
    (dependsOn_hamiltonian_of_supported hΨ)

lemma measurable_boltzmannFactor_of_supported [IsPotential Ψ] [IsSummable Ψ]
    (hΨ : ∀ A : Finset S, ¬ A ⊆ Δ → Ψ A = 0) :
    Measurable[cylinderEvents (X := fun _ : S ↦ E) (Δ : Set S)] (Ψ.boltzmannFactor β Δ) := by
  have hH := measurable_hamiltonian_of_supported (Ψ := Ψ) hΨ
  exact ((hH.const_mul (-β)).exp).ennreal_ofReal

/-- For a potential supported in `Δ`, the partition function in `Δ` does not depend on the
boundary condition. -/
lemma premodifierZ_eq_of_supported [IsPotential Ψ] [IsSummable Ψ]
    (hΨ : ∀ A : Finset S, ¬ A ⊆ Δ → Ψ A = 0) (ω : S → E) :
    Specification.premodifierZ (S := S) (E := E) ν (Ψ.boltzmannFactor β) Δ ω
      = ∫⁻ x, Ψ.boltzmannFactor β Δ x ∂(Measure.infinitePi fun _ : S ↦ ν) :=
  lintegral_isssd_eq_of_cylinderEvents ν Δ ω (measurable_boltzmannFactor_of_supported β hΨ)

/-- For a potential supported in `Δ`, the normalised Boltzmann factor is
`e^{-β H^Ψ_Δ} / ∫ e^{-β H^Ψ_Δ} dλ^S`, the same for every boundary condition. -/
lemma premodifierNorm_eq_of_supported [IsPotential Ψ] [IsSummable Ψ]
    (hΨ : ∀ A : Finset S, ¬ A ⊆ Δ → Ψ A = 0) :
    Specification.premodifierNorm (S := S) (E := E) ν (Ψ.boltzmannFactor β) Δ
      = fun x ↦ Ψ.boltzmannFactor β Δ x
        * (∫⁻ y, Ψ.boltzmannFactor β Δ y ∂(Measure.infinitePi fun _ : S ↦ ν))⁻¹ := by
  funext x
  rw [Specification.premodifierNorm, Specification.relNorm, Specification.relZ,
    lintegral_isssd_eq_of_cylinderEvents ν Δ x (measurable_boltzmannFactor_of_supported β hΨ),
    div_eq_mul_inv]

lemma measurable_premodifierNorm_of_supported [IsPotential Ψ] [IsSummable Ψ]
    (hΨ : ∀ A : Finset S, ¬ A ⊆ Δ → Ψ A = 0) :
    Measurable[cylinderEvents (X := fun _ : S ↦ E) (Δ : Set S)]
      (Specification.premodifierNorm (S := S) (E := E) ν (Ψ.boltzmannFactor β) Δ) := by
  rw [premodifierNorm_eq_of_supported ν β hΨ]
  exact (measurable_boltzmannFactor_of_supported β hΨ).mul_const _

/-- **Georgii (4.20): the finite-volume Gibbs distribution of a potential supported in `Δ`.** On
`𝓕_Δ` it is the law with density `e^{-β H^Ψ_Δ} / ∫ e^{-β H^Ψ_Δ} dλ^S` against the product `λ^S` of
the a priori measures, for every boundary condition `ω`. -/
theorem gibbsSpecificationOfAbsolutelySummable_apply_eq_lintegral_of_supported [IsPotential Ψ]
    [IsAbsolutelySummable Ψ] (hΨ : ∀ A : Finset S, ¬ A ⊆ Δ → Ψ A = 0) (ω : S → E)
    {A : Set (S → E)} (hA : MeasurableSet[cylinderEvents (X := fun _ : S ↦ E) (Δ : Set S)] A) :
    gibbsSpecificationOfAbsolutelySummable (Φ := Ψ) ν β Δ ω A
      = (∫⁻ x in A, Ψ.boltzmannFactor β Δ x ∂(Measure.infinitePi fun _ : S ↦ ν))
        * (∫⁻ x, Ψ.boltzmannFactor β Δ x ∂(Measure.infinitePi fun _ : S ↦ ν))⁻¹ := by
  have hAfull : MeasurableSet A := cylinderEvents_le_pi (X := fun _ : S ↦ E) _ hA
  have hρ := measurable_premodifierNorm_of_supported (Ψ := Ψ) ν β hΨ
  rw [gibbsSpecificationOfAbsolutelySummable, Specification.modification_apply,
    withDensity_apply _ hAfull, ← lintegral_indicator hAfull,
    lintegral_isssd_eq_of_cylinderEvents ν Δ ω (hρ.indicator hA),
    premodifierNorm_eq_of_supported ν β hΨ, lintegral_indicator hAfull,
    lintegral_mul_const _ (measurable_boltzmannFactor (Φ := Ψ) β Δ)]

/-- **Georgii (4.20).** For a potential supported in `Δ` — the free-boundary truncation `Φ^Δ` or
the periodic modification `Φ̃^Δ` — the restriction of `γ^Ψ_Δ(·|ω)` to `𝓕_Δ` does not depend on the
boundary condition `ω`. -/
theorem gibbsSpecificationOfAbsolutelySummable_apply_eq_of_supported [IsPotential Ψ]
    [IsAbsolutelySummable Ψ] (hΨ : ∀ A : Finset S, ¬ A ⊆ Δ → Ψ A = 0) (ω ω' : S → E)
    {A : Set (S → E)} (hA : MeasurableSet[cylinderEvents (X := fun _ : S ↦ E) (Δ : Set S)] A) :
    gibbsSpecificationOfAbsolutelySummable (Φ := Ψ) ν β Δ ω A
      = gibbsSpecificationOfAbsolutelySummable (Φ := Ψ) ν β Δ ω' A := by
  have hAfull : MeasurableSet A := cylinderEvents_le_pi (X := fun _ : S ↦ E) _ hA
  have hρ := measurable_premodifierNorm_of_supported (Ψ := Ψ) ν β hΨ
  have key : ∀ ζ : S → E, gibbsSpecificationOfAbsolutelySummable (Φ := Ψ) ν β Δ ζ A
      = ∫⁻ x, A.indicator
          (Specification.premodifierNorm (S := S) (E := E) ν (Ψ.boltzmannFactor β) Δ) x
          ∂(Measure.infinitePi fun _ : S ↦ ν) := by
    intro ζ
    rw [gibbsSpecificationOfAbsolutelySummable, Specification.modification_apply,
      withDensity_apply _ hAfull, ← lintegral_indicator hAfull]
    exact lintegral_isssd_eq_of_cylinderEvents ν Δ ζ (hρ.indicator hA)
  rw [key ω, key ω']

/-- **Georgii Example (4.20)(1).** The Gibbs distribution in `Δ` with free boundary condition:
the restriction of `γ^{Φ^Δ}_Δ(·|ω)` to `𝓕_Δ` does not depend on `ω`. -/
theorem gibbsSpecification_truncation_apply_eq {Φ : Potential S E} [IsPotential Φ]
    [IsAbsolutelySummable Φ] (Δ : Finset S) (ω ω' : S → E) {A : Set (S → E)}
    (hA : MeasurableSet[cylinderEvents (X := fun _ : S ↦ E) (Δ : Set S)] A) :
    gibbsSpecificationOfAbsolutelySummable (Φ := Φ.truncation Δ) ν β Δ ω A
      = gibbsSpecificationOfAbsolutelySummable (Φ := Φ.truncation Δ) ν β Δ ω' A :=
  gibbsSpecificationOfAbsolutelySummable_apply_eq_of_supported ν β
    (fun _ hB ↦ truncation_of_not_subset hB) ω ω' hA


/-- **Georgii Example (4.20)(2).** The Gibbs distribution in `Δ` with periodic boundary
condition: the restriction of `γ^{Φ̃^Δ}_Δ(·|ω)` to `𝓕_Δ` does not depend on `ω`. -/
theorem gibbsSpecification_periodicModification_apply_eq {P : Type*} [AddGroup P]
    [AddAction P S] [DecidableEq S] {Gp : AddSubgroup P} {π : S → S} {anchor : Finset S → S}
    {Φ : Potential S E}
    [IsPotential (periodicModification Φ Δ π anchor)]
    [IsAbsolutelySummable (periodicModification Φ Δ π anchor)]
    (hπ : IsTorusReduction Gp Δ π) (ω ω' : S → E) {A : Set (S → E)}
    (hA : MeasurableSet[cylinderEvents (X := fun _ : S ↦ E) (Δ : Set S)] A) :
    gibbsSpecificationOfAbsolutelySummable (Φ := periodicModification Φ Δ π anchor) ν β Δ ω A
      = gibbsSpecificationOfAbsolutelySummable
          (Φ := periodicModification Φ Δ π anchor) ν β Δ ω' A :=
  gibbsSpecificationOfAbsolutelySummable_apply_eq_of_supported ν β
    (fun _ hB ↦ periodicModification_of_not_subset hπ hB) ω ω' hA

end SupportedIn

end Potential

end

end
