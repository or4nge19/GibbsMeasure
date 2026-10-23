/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.RegularClass

/-!
# The regions of a renormalization step: enlargements, boxes and the creation recursion

The geometry of the large-field regions of T. Bałaban's step, CMP 119 (1988) 243, (1.10), (3.2)–
(3.5), (3.20) (review E8; the paper is not on disk) and CMP 122 (1989) 175, (1.10)–(1.13), as fixed
by the companion account [CA] I, Defs `4.15:def-enlargement-hull`,
`4.15:def-small-field-complement`, `4.15:def-creation-set` (Bałaban never defines the admissible
sequences of domains, ER-185; [CA] fixes the construction and this file follows it). The coarse
cubes of a step are the cells `ι → ZMod N` of a torus.

* **Touching** (`CellsTouch`): two cells touch when every coordinate differs by `-1`, `0` or `1`
  ([CA] Lemma `4.15:lem-replacement-maps` (a)); **components** of a region are the classes of
  chains of touching cells (`regionComponent`).
* **Enlargements** `X̃ᵃ = cubeNbhd a X` (carrier) distribute over unions
  (`cubeNbhd_union`), which gives **the small-field complement** of a step in the form
  `Ω_tᶜ = Q′̃² ∪ P′̃⁴ ∪ Ŷ̃⁸` from Bałaban's `Ω_t = (Q′̃² ∪ (B_t(P″_t)ᶜ)̃³)ᶜ`,
  `B_t(P″_t)ᶜ = P′̃¹ ∪ Ŷ̃⁵` (`compl_smallFieldDomain`; [CA] (4.15.a); CMP 119 (3.5)).
* **Boxes** (`regionBox`): the product of the coordinate ranges, containing the region
  (`subset_regionBox`); **one boxing step** `M₁ X = X ∪ ⋃ {box C | C a small component of X}`
  (`boxStep`, CMP 119 p. 269, (3.20): small components are replaced by the smallest rectangular
  parallelepiped containing them) and **the stabilised boxing map** `M X` (`boxing`), the
  iterate of `M₁` after which nothing changes: `X ⊆ M X`, `M₁ (M X) = M X`, `M (M X) = M X`
  (`subset_boxing`, `boxStep_boxing`, `boxing_boxing`).
* **The creation recursion** ([CA] Def `4.15:def-creation-set`): from the small-field complement
  `Ωᶜ`, the hull `R′` of the large-field set and the cube sets `A_n` found by the tests at the
  stages, `R_{n+1} = R_n ∪ A_n`, `Z^{[0]} = M Z[R′]`, `Z^{[n+1]} = M (Z^{[n]} ∪ Z[R_{n+1}])`,
  `Z[R] = (Ωᶜ)̃² ∪ R̃¹` (`stageRegion`, `creationCubes`, `creationStage`); the stages increase
  (`monotone_creationStage`), contain `(Ωᶜ)̃²` (`cubeNbhd_two_subset_creationStage`), and the
  creation set `P′ ∪ Q′ ∪ R_{n_*}` is `P′ ∪ Q′ ∪ R′ ∪ ⋃_{n < n_*} A_n` (`creationSet_eq`).
-/

@[expose] public section

open Finset

namespace LatticeGauge.LargeField

variable {ι : Type*} {N : ℕ}

/-! ### Enlargements and the small-field complement -/

/-- **Enlargements distribute over unions**: a cube is within `a` layers of `X ∪ Y` iff it is
within `a` layers of `X` or of `Y`. -/
theorem cubeNbhd_union (a : ℕ) (X Y : Set (ι → ZMod N)) :
    cubeNbhd a (X ∪ Y) = cubeNbhd a X ∪ cubeNbhd a Y := by
  ext c
  simp only [cubeNbhd, Set.mem_ofPred_eq, Set.mem_union]
  constructor
  · rintro ⟨t, ht, hX | hY⟩
    · exact Or.inl ⟨t, ht, hX⟩
    · exact Or.inr ⟨t, ht, hY⟩
  · rintro (⟨t, ht, h⟩ | ⟨t, ht, h⟩)
    · exact ⟨t, ht, Or.inl h⟩
    · exact ⟨t, ht, Or.inr h⟩

/-- **The small-field complement of a step** ([CA] (4.15.a); CMP 119 (3.5), p. 265, with the
gauge-fixing region `B_t(P″_t)ᶜ = P′̃¹ ∪ Ŷ̃⁵` of (3.4)): `Ω_t = (Q′̃² ∪ (P′̃¹ ∪ Ŷ̃⁵)̃³)ᶜ` has
complement `Q′̃² ∪ P′̃⁴ ∪ Ŷ̃⁸`, the enlargements of the hulls of the new large-field sets `P′`,
`Q′` and of the incoming region `Ŷ`. -/
theorem compl_smallFieldDomain (P' Q' Yhat : Set (ι → ZMod N)) :
    (cubeNbhd 2 Q' ∪ cubeNbhd 3 (cubeNbhd 1 P' ∪ cubeNbhd 5 Yhat))ᶜᶜ =
      cubeNbhd 2 Q' ∪ cubeNbhd 4 P' ∪ cubeNbhd 8 Yhat := by
  rw [compl_compl, cubeNbhd_union, cubeNbhd_cubeNbhd, cubeNbhd_cubeNbhd, ← Set.union_assoc]

/-! ### Touching, components and boxes -/

/-- **Two cells touch** ([CA] Lemma `4.15:lem-replacement-maps` (a)): every coordinate differs by
`-1`, `0` or `1`. -/
def CellsTouch (x y : ι → ZMod N) : Prop :=
  ∀ ν, y ν - x ν = -1 ∨ y ν - x ν = 0 ∨ y ν - x ν = 1

theorem cellsTouch_refl (x : ι → ZMod N) : CellsTouch x x := fun _ ↦ Or.inr (Or.inl (sub_self _))

theorem CellsTouch.symm {x y : ι → ZMod N} (h : CellsTouch x y) : CellsTouch y x := fun ν ↦ by
  rcases h ν with h | h | h
  · exact Or.inr (Or.inr (by rw [← neg_sub, h, neg_neg]))
  · exact Or.inr (Or.inl (by rw [← neg_sub, h, neg_zero]))
  · exact Or.inl (by rw [← neg_sub, h])

/-- **Joined by a chain in `X`**: a finite sequence of members of `X` with consecutive members
touching ([CA] Def `4.15:def-regions-components`). -/
def ChainIn (X : Set (ι → ZMod N)) : (ι → ZMod N) → (ι → ZMod N) → Prop :=
  Relation.ReflTransGen fun a b ↦ a ∈ X ∧ b ∈ X ∧ CellsTouch a b

/-- **The component of `x` in the region `X`**: the members of `X` joined to `x` by a chain in
`X`. -/
def regionComponent (X : Set (ι → ZMod N)) (x : ι → ZMod N) : Set (ι → ZMod N) :=
  {y | y ∈ X ∧ ChainIn X x y}

theorem regionComponent_subset (X : Set (ι → ZMod N)) (x : ι → ZMod N) :
    regionComponent X x ⊆ X := fun _ hy ↦ hy.1

theorem mem_regionComponent_self {X : Set (ι → ZMod N)} {x : ι → ZMod N} (hx : x ∈ X) :
    x ∈ regionComponent X x :=
  ⟨hx, Relation.ReflTransGen.refl⟩

/-- **The box of a region** ([CA] Def `4.15:def-enlargement-hull`): the cells all of whose
coordinates are coordinates of cells of the region, the product of its coordinate ranges. -/
def regionBox (C : Set (ι → ZMod N)) : Set (ι → ZMod N) :=
  {x | ∀ ν, ∃ c ∈ C, c ν = x ν}

theorem subset_regionBox (C : Set (ι → ZMod N)) : C ⊆ regionBox C :=
  fun c hc _ ↦ ⟨c, hc, rfl⟩

theorem regionBox_mono {C C' : Set (ι → ZMod N)} (h : C ⊆ C') : regionBox C ⊆ regionBox C' :=
  fun _ hx ν ↦ (hx ν).imp fun _ hc ↦ ⟨h hc.1, hc.2⟩

/-- **A small region** fits in `s` cells per axis: `C ⊆ y + {0, …, s - 1}^ι` for some cell `y`
(Bałaban's "contained in a cube of size `100 L M R_{k+1}`", CMP 119 (3.20), with `s = 100`). -/
def FitsIn (s : ℕ) (C : Set (ι → ZMod N)) : Prop :=
  ∃ y : ι → ZMod N, ∀ c ∈ C, ∀ ν, (c ν - y ν).val < s

open Classical in
/-- **One boxing step** `M₁` ([CA] (4.15.1); CMP 119 p. 269, (3.20)): every component of `X`
fitting in `s` cells per axis is replaced by its box. -/
noncomputable def boxStep (s : ℕ) (X : Set (ι → ZMod N)) : Set (ι → ZMod N) :=
  X ∪ ⋃ (x ∈ X) (_ : FitsIn s (regionComponent X x)), regionBox (regionComponent X x)

theorem subset_boxStep (s : ℕ) (X : Set (ι → ZMod N)) : X ⊆ boxStep s X :=
  Set.subset_union_left

theorem monotone_iterate_boxStep (s : ℕ) (X : Set (ι → ZMod N)) :
    Monotone fun q ↦ (boxStep s)^[q] X :=
  monotone_nat_of_le_succ fun q ↦ by
    rw [Function.iterate_succ_apply']
    exact subset_boxStep s _

/-! ### The creation recursion -/

/-- **The stage region** `Z[R] = (Ωᶜ)̃² ∪ R̃¹` of a set `R` of cubes ([CA] (4.15.3); for `R = R′`
the complement of Bałaban's `Λ_{k+1} = ((Ω^c_{k+1})̃² ∪ R′̃_{k+1})^c`, CMP 119 (3.20)). -/
def stageRegion (Ωc R : Set (ι → ZMod N)) : Set (ι → ZMod N) :=
  cubeNbhd 2 Ωc ∪ cubeNbhd 1 R

theorem stageRegion_mono {Ωc R R' : Set (ι → ZMod N)} (h : R ⊆ R') :
    stageRegion Ωc R ⊆ stageRegion Ωc R' :=
  Set.union_subset_union_right _ (cubeNbhd_mono 1 h)

/-- **The cube sets of the stages** ([CA] (4.15.4)): `R_0 = R′` and `R_{n+1} = R_n ∪ A_n`, where
`A_n = K(I_n) ∪ R^lo_n` are the cubes found by the bond and cube tests of stage `n` (the tests
are immaterial here, only the cube sets they produce enter). -/
def creationCubes (R' : Set (ι → ZMod N)) (A : ℕ → Set (ι → ZMod N)) : ℕ → Set (ι → ZMod N)
  | 0 => R'
  | n + 1 => creationCubes R' A n ∪ A n

theorem creationCubes_eq (R' : Set (ι → ZMod N)) (A : ℕ → Set (ι → ZMod N)) (n : ℕ) :
    creationCubes R' A n = R' ∪ ⋃ m < n, A m := by
  induction n with
  | zero => simp [creationCubes]
  | succ n ih =>
    ext x
    simp only [creationCubes, ih, Set.mem_union, Set.mem_iUnion, exists_prop]
    constructor
    · rintro ((h | ⟨m, hm, h⟩) | h)
      · exact Or.inl h
      · exact Or.inr ⟨m, by omega, h⟩
      · exact Or.inr ⟨n, by omega, h⟩
    · rintro (h | ⟨m, hm, h⟩)
      · exact Or.inl (Or.inl h)
      · rcases Nat.lt_succ_iff_lt_or_eq.1 hm with hm | rfl
        · exact Or.inl (Or.inr ⟨m, hm, h⟩)
        · exact Or.inr h

theorem monotone_creationCubes (R' : Set (ι → ZMod N)) (A : ℕ → Set (ι → ZMod N)) :
    Monotone (creationCubes R' A) :=
  monotone_nat_of_le_succ fun _ ↦ Set.subset_union_left

/-- **The creation set** `𝒲^∧_t = P′ ∪ Q′ ∪ R_{n_*}` of a step whose recursion stops at stage
`n_*` ([CA] (4.15.a)); by `creationCubes_eq` it is `P′ ∪ Q′ ∪ R′ ∪ ⋃_{n < n_*} A_n`
([CA] (4.15.b)). -/
def creationSet (P' Q' R' : Set (ι → ZMod N)) (A : ℕ → Set (ι → ZMod N)) (nstar : ℕ) :
    Set (ι → ZMod N) :=
  P' ∪ Q' ∪ creationCubes R' A nstar

theorem creationSet_eq (P' Q' R' : Set (ι → ZMod N)) (A : ℕ → Set (ι → ZMod N)) (nstar : ℕ) :
    creationSet P' Q' R' A nstar = P' ∪ Q' ∪ R' ∪ ⋃ m < nstar, A m := by
  rw [creationSet, creationCubes_eq, Set.union_assoc (P' ∪ Q')]

/-! ### The stabilised boxing map -/

section Stabilise

variable {α : Type*} [Finite α]

omit [Finite α] in
/-- **An inflationary map of the subsets of a finite type stabilises**: once two consecutive
iterates agree, all later ones do. -/
theorem iterate_eq_of_iterate_succ_eq {f : Set α → Set α} {X : Set α} {q : ℕ}
    (hq : f^[q + 1] X = f^[q] X) {q' : ℕ} (hq' : q ≤ q') : f^[q'] X = f^[q] X := by
  induction q', hq' using Nat.le_induction with
  | base => rfl
  | succ q' _ ih =>
    rw [Function.iterate_succ_apply', ih, ← Function.iterate_succ_apply' f q X, hq]

/-- **The stabilisation of an inflationary map** ([CA] proof of Def `4.15:def-enlargement-hull`:
the sets `X_q` grow strictly at most `#α` times): after `Nat.card α` iterations the iterate is a
fixed point. -/
theorem isFixedPt_iterate_natCard {f : Set α → Set α} (hf : ∀ X, X ⊆ f X) (X : Set α) :
    f (f^[Nat.card α] X) = f^[Nat.card α] X := by
  by_contra hne
  have hstrict : ∀ q ≤ Nat.card α, f^[q] X ⊂ f^[q + 1] X := by
    intro q hq
    refine Set.ssubset_iff_subset_ne.2 ⟨?_, fun h ↦ hne ?_⟩
    · rw [Function.iterate_succ_apply']
      exact hf _
    · rw [← Function.iterate_succ_apply' f (Nat.card α) X]
      exact (iterate_eq_of_iterate_succ_eq h.symm (Nat.le_succ_of_le hq)).trans
        (iterate_eq_of_iterate_succ_eq h.symm hq).symm
  have hcard : ∀ q ≤ Nat.card α + 1, q ≤ (f^[q] X).ncard := by
    intro q hq
    induction q with
    | zero => exact Nat.zero_le _
    | succ q ih =>
      have := Set.ncard_lt_ncard (hstrict q (by omega)) (Set.toFinite _)
      have := ih (by omega)
      omega
  have h1 := hcard (Nat.card α + 1) le_rfl
  have h2 := Set.ncard_le_card (f^[Nat.card α + 1] X)
  omega

end Stabilise

/-- **The stabilised boxing map** `M` ([CA] (4.15.2)): the iterate of `M₁` after which nothing
changes. -/
noncomputable def boxing [NeZero N] (s : ℕ) (X : Set (ι → ZMod N)) : Set (ι → ZMod N) :=
  (boxStep s)^[Nat.card (ι → ZMod N)] X

theorem subset_boxing [NeZero N] (s : ℕ) (X : Set (ι → ZMod N)) : X ⊆ boxing s X :=
  monotone_iterate_boxStep s X (Nat.zero_le _)

/-- **`M` is a fixed point of `M₁`**: no small component of `M X` is changed by boxing. -/
theorem boxStep_boxing [Finite ι] [NeZero N] (s : ℕ) (X : Set (ι → ZMod N)) :
    boxStep s (boxing s X) = boxing s X :=
  isFixedPt_iterate_natCard (subset_boxStep s) X

/-- **`M` is idempotent** ([CA] proof of Def `4.15:def-enlargement-hull`). -/
theorem boxing_boxing [Finite ι] [NeZero N] (s : ℕ) (X : Set (ι → ZMod N)) :
    boxing s (boxing s X) = boxing s X := by
  have h : ∀ q, (boxStep s)^[q] (boxing s X) = boxing s X := fun q ↦ by
    induction q with
    | zero => rfl
    | succ q ih => rw [Function.iterate_succ_apply', ih, boxStep_boxing]
  exact h _

/-- **The components of `M X` that fit in `s` cells per axis are boxes**: their box adds
nothing to `M X`. -/
theorem regionBox_subset_boxing [Finite ι] [NeZero N] {s : ℕ} {X : Set (ι → ZMod N)}
    {x : ι → ZMod N} (hx : x ∈ boxing s X) (hfit : FitsIn s (regionComponent (boxing s X) x)) :
    regionBox (regionComponent (boxing s X) x) ⊆ boxing s X := by
  intro y hy
  rw [← boxStep_boxing s X]
  exact Or.inr (Set.mem_iUnion₂.2 ⟨x, hx, Set.mem_iUnion.2 ⟨hfit, hy⟩⟩)

/-! ### The stage sets of the creation recursion -/

variable [NeZero N]

/-- **The stage sets of the creation recursion** ([CA] (4.15.4)): `Z^{[0]} = M Z[R′]` and
`Z^{[n+1]} = M (Z^{[n]} ∪ Z[R_{n+1}])`, with the boxing `M` of the components fitting in `s`
cells per axis (`s = 100`). The run stops at the first stage with no new cubes; its stage set is
the large-field region `Z_t` of the step ([CA] (4.15.5)). -/
noncomputable def creationStage (s : ℕ) (Ωc R' : Set (ι → ZMod N)) (A : ℕ → Set (ι → ZMod N)) :
    ℕ → Set (ι → ZMod N)
  | 0 => boxing s (stageRegion Ωc R')
  | n + 1 => boxing s (creationStage s Ωc R' A n ∪ stageRegion Ωc (creationCubes R' A (n + 1)))

/-- **The stage sets increase** ([CA] proof of (4.15.b)). -/
theorem monotone_creationStage (s : ℕ) (Ωc R' : Set (ι → ZMod N)) (A : ℕ → Set (ι → ZMod N)) :
    Monotone (creationStage s Ωc R' A) :=
  monotone_nat_of_le_succ fun _ ↦ Set.subset_union_left.trans (subset_boxing s _)

/-- **Every stage set contains the stage region of its cubes**: `Z[R_n] ⊆ Z^{[n]}`. -/
theorem stageRegion_subset_creationStage (s : ℕ) (Ωc R' : Set (ι → ZMod N))
    (A : ℕ → Set (ι → ZMod N)) (n : ℕ) :
    stageRegion Ωc (creationCubes R' A n) ⊆ creationStage s Ωc R' A n := by
  cases n with
  | zero => exact subset_boxing s _
  | succ n => exact Set.subset_union_right.trans (subset_boxing s _)

/-- **The small-field complement is covered by every stage set**, with two layers:
`(Ωᶜ)̃² ⊆ Z^{[n]}`. -/
theorem cubeNbhd_two_subset_creationStage (s : ℕ) (Ωc R' : Set (ι → ZMod N))
    (A : ℕ → Set (ι → ZMod N)) (n : ℕ) :
    cubeNbhd 2 Ωc ⊆ creationStage s Ωc R' A n :=
  Set.subset_union_left.trans (stageRegion_subset_creationStage s Ωc R' A n)

end LatticeGauge.LargeField
