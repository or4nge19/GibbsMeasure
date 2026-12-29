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
(3.5), (3.20), and CMP 122 (1989) 175, (1.10)–(1.13), as fixed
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
* Components are equal or disjoint (`regionComponent_eq_or_disjoint`), and an enlargement of a
  part of a region inside it stays in each component (`cubeNbhd_inter_regionComponent_subset`).
  A nonempty region closed under touching cells is the torus (`eq_univ_of_cubeNbhd_one_subset`,
  Codex rs26 §2.2), and the torus does not fit in `s < N` cells (`not_fitsIn_univ`).
* **Chains and seeds** (Codex rs26 §2.1): a map preserving touching maps chains to chains
  (`ChainIn.map`); the box of a component is chained to it (`chainIn_regionBox`); every cell of
  an enlargement, of a boxing and of a stage set of the creation recursion is chained to a seed
  (`exists_chainIn_cubeNbhd_of_forall`, `exists_chainIn_boxStep_of_forall`,
  `exists_chainIn_boxing_of_forall`, `exists_chainIn_creationStage_of_forall`).
* **Boxes** (`regionBox`): the product of the coordinate ranges, containing the region
  (`subset_regionBox`); **one boxing step** `M₁ X = X ∪ ⋃ {box C | C a small component of X}`
  (`boxStep`, CMP 119 p. 269, (3.20): small components are replaced by the smallest rectangular
  parallelepiped containing them) and **the stabilised boxing map** `M X` (`boxing`), the
  iterate of `M₁` after which nothing changes: `X ⊆ M X`, `M₁ (M X) = M X`, `M (M X) = M X`
  (`subset_boxing`, `boxStep_boxing`, `boxing_boxing`); a region containing its box is fixed
  (`boxing_eq_self_of_regionBox_subset`), e.g. the enlargement of a cell
  (`regionBox_cubeNbhd_singleton_subset`).
* **The creation recursion** ([CA] Def `4.15:def-creation-set`; YM3_main.tex II-4-11): from the
  small-field complement `Ωᶜ`, the hull `R′` of the large-field set and the cube sets `A_n` found
  by the tests at the stages, `R_{n+1} = R_n ∪ A_n`, `Z^{[0]} = 𝖼 Z[R′]`,
  `Z^{[n+1]} = 𝖼 (Z^{[n]} ∪ Z[R_{n+1}])`, `Z[R] = (Ωᶜ)̃² ∪ R̃¹` (`stageRegion`, `creationCubes`,
  `creationStage`), for a closure `𝖼`: the stabilised boxing `M` ([CA], CMP 119, YM4) or the
  identity (YM3, where `Z^{[n]} = Z[R_n]`, `creationStage_id`). For an inflationary closure the
  stages increase (`monotone_creationStage`) and contain `(Ωᶜ)̃²`
  (`cubeNbhd_two_subset_creationStage`); the creation set `P′ ∪ Q′ ∪ R_{n_*}` is
  `P′ ∪ Q′ ∪ R′ ∪ ⋃_{n < n_*} A_n` (`creationSet_eq`).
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

/-- **The enlargement of the empty region is empty.** -/
@[simp]
theorem cubeNbhd_empty (a : ℕ) : cubeNbhd a (∅ : Set (ι → ZMod N)) = ∅ :=
  Set.eq_empty_iff_forall_notMem.2 fun _ ⟨_, _, h⟩ ↦ h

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

theorem ChainIn.symm {X : Set (ι → ZMod N)} {a b : ι → ZMod N} (h : ChainIn X a b) :
    ChainIn X b a := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hbc ih => exact Relation.ReflTransGen.head ⟨hbc.2.1, hbc.1, hbc.2.2.symm⟩ ih

/-- **Components are the classes of the chain relation**: the component of a member of the
component of `x` is the component of `x`. -/
theorem regionComponent_eq_of_mem {X : Set (ι → ZMod N)} {x y : ι → ZMod N}
    (hy : y ∈ regionComponent X x) : regionComponent X y = regionComponent X x := by
  ext z
  constructor
  · rintro ⟨hz, hyz⟩
    exact ⟨hz, hy.2.trans hyz⟩
  · rintro ⟨hz, hxz⟩
    exact ⟨hz, hy.2.symm.trans hxz⟩

/-- **Two components are equal or disjoint.** -/
theorem regionComponent_eq_or_disjoint (X : Set (ι → ZMod N)) (x y : ι → ZMod N) :
    regionComponent X x = regionComponent X y ∨
      Disjoint (regionComponent X x) (regionComponent X y) := by
  by_cases h : ∃ z, z ∈ regionComponent X x ∧ z ∈ regionComponent X y
  · obtain ⟨z, hx, hy⟩ := h
    exact Or.inl ((regionComponent_eq_of_mem hx).symm.trans (regionComponent_eq_of_mem hy))
  · exact Or.inr (Set.disjoint_left.2 fun z hx hy ↦ h ⟨z, hx, hy⟩)

/-- **The cells within `r` of a cell are chained to it** inside any region containing them: if
`y + s ∈ X` for every `|s| ≤ r`, then `y` and `y + t`, `|t| ≤ r`, are joined by a chain in `X`
(through the cells `y + clamp_k t`, `k ≤ r`). -/
theorem chainIn_add_of_forall_mem {X : Set (ι → ZMod N)} {y : ι → ZMod N} {t : ι → ℤ} {r : ℕ}
    (ht : ∀ ν, |t ν| ≤ r)
    (hX : ∀ s : ι → ℤ, (∀ ν, |s ν| ≤ r) → (y + fun ν ↦ (s ν : ZMod N)) ∈ X) :
    ChainIn X y (y + fun ν ↦ (t ν : ZMod N)) := by
  set s : ℕ → ι → ℤ := fun k ν ↦ max (-(k : ℤ)) (min k (t ν)) with hs
  have hsb : ∀ k ≤ r, ∀ ν, |s k ν| ≤ r := fun k hk ν ↦ by
    have := abs_le.1 (ht ν)
    rw [abs_le]
    simp only [hs]
    constructor <;> omega
  have hsr : s r = t := funext fun ν ↦ by
    have := abs_le.1 (ht ν)
    simp only [hs]
    omega
  have key : ∀ k ≤ r, ChainIn X y (y + fun ν ↦ (s k ν : ZMod N)) := by
    intro k
    induction k with
    | zero =>
      intro _
      have e : (y + fun ν ↦ (s 0 ν : ZMod N)) = y := by
        funext ν
        simp [hs]
      rw [e]
      exact Relation.ReflTransGen.refl
    | succ k ih =>
      intro hk
      refine (ih (by omega)).tail ⟨hX _ (hsb k (by omega)), hX _ (hsb (k + 1) hk), fun ν ↦ ?_⟩
      have hd : s (k + 1) ν - s k ν = -1 ∨ s (k + 1) ν - s k ν = 0 ∨
          s (k + 1) ν - s k ν = 1 := by
        simp only [hs]
        push_cast
        omega
      simp only [Pi.add_apply, add_sub_add_left_eq_sub, ← Int.cast_sub]
      rcases hd with h | h | h <;> rw [h] <;> simp
  rw [← hsr]
  exact key r le_rfl

/-- **An enlargement inside a region stays in each component**: if the `r`-cell enlargement of
`A` lies in `X`, then the `r`-cell enlargement of the part of `A` in a component of `X` lies in
that component (research note RS18 r3 §3.4: "connectivity of a neighbourhood of a component
keeps it in the unique new component it meets"). -/
theorem cubeNbhd_inter_regionComponent_subset {X A : Set (ι → ZMod N)} {r : ℕ}
    (hA : cubeNbhd r A ⊆ X) (x : ι → ZMod N) :
    cubeNbhd r (A ∩ regionComponent X x) ⊆ regionComponent X x := by
  rintro z ⟨t, ht, hzt⟩
  set y : ι → ZMod N := z + fun ν ↦ (t ν : ZMod N) with hy
  have hz : z = y + fun ν ↦ ((-t ν : ℤ) : ZMod N) := by
    funext ν
    simp [hy]
  refine ⟨hA ⟨t, ht, hzt.1⟩, hzt.2.2.trans ?_⟩
  rw [hz]
  refine chainIn_add_of_forall_mem (fun ν ↦ by simpa using ht ν) fun s hs ↦
    hA ⟨-s, fun ν ↦ by simpa using hs ν, ?_⟩
  convert hzt.1 using 1
  funext ν
  simp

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

/-- **A region closed under neighbouring cells is the torus** (Codex rs26 §2.2): a nonempty set of
cells containing every cell touching one of its cells is everything, by coordinate steps. -/
theorem eq_univ_of_cubeNbhd_one_subset [NeZero N] {S : Set (ι → ZMod N)} (hS : S.Nonempty)
    (h1 : cubeNbhd 1 S ⊆ S) : S = Set.univ := by
  have hk : ∀ k, cubeNbhd k S ⊆ S := fun k ↦ by
    induction k with
    | zero =>
      rintro c ⟨t, ht, hc⟩
      have h0 : t = 0 := funext fun i ↦ abs_nonpos_iff.1 (by exact_mod_cast ht i)
      subst h0
      convert hc using 1
      funext i
      simp
    | succ k ih =>
      rw [show k + 1 = 1 + k by omega, ← cubeNbhd_cubeNbhd]
      exact (cubeNbhd_mono 1 ih).trans h1
  obtain ⟨c, hc⟩ := hS
  refine Set.eq_univ_of_forall fun y ↦ hk N ⟨fun μ ↦ ((c μ - y μ).val : ℤ), fun μ ↦ ?_, ?_⟩
  · simp only
    rw [abs_of_nonneg (by positivity)]
    exact_mod_cast (ZMod.val_lt _).le
  · convert hc using 1
    funext μ
    simp only [Pi.add_apply, Int.cast_natCast, ZMod.natCast_zmod_val]
    ring

/-- **The torus does not fit in fewer cells than its period**: for `s < N` and `ι` nonempty. -/
theorem not_fitsIn_univ [Nonempty ι] [NeZero N] {s : ℕ} (hs : s < N) :
    ¬ FitsIn s (Set.univ : Set (ι → ZMod N)) := by
  classical
  rintro ⟨y, hy⟩
  obtain ⟨ν⟩ := ‹Nonempty ι›
  have := hy (y + Pi.single ν (s : ZMod N) : ι → ZMod N) (Set.mem_univ _) ν
  rw [Pi.add_apply, Pi.single_eq_same, add_sub_cancel_left, ZMod.val_natCast,
    Nat.mod_eq_of_lt hs] at this
  exact lt_irrefl s this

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

/-! ### Chains, their images, and the seeds of components -/

/-- **Touching is lying within one layer**: `y` touches `x` iff `y ∈ {x}̃¹`. -/
theorem cellsTouch_iff_mem_cubeNbhd_one {x y : ι → ZMod N} :
    CellsTouch x y ↔ y ∈ cubeNbhd 1 ({x} : Set (ι → ZMod N)) := by
  constructor
  · intro h
    refine ⟨fun ν ↦ if y ν - x ν = -1 then 1 else if y ν - x ν = 0 then 0 else -1,
      fun ν ↦ by dsimp only; split_ifs <;> norm_num, ?_⟩
    rw [Set.mem_singleton_iff]
    funext ν
    simp only [Pi.add_apply]
    split_ifs with h1 h2
    · push_cast
      linear_combination h1
    · push_cast
      linear_combination h2
    · rcases h ν with h3 | h3 | h3
      · exact absurd h3 h1
      · exact absurd h3 h2
      · push_cast
        linear_combination h3
  · rintro ⟨t, ht, hxt⟩ ν
    have hν := congrFun (Set.mem_singleton_iff.1 hxt) ν
    simp only [Pi.add_apply] at hν
    have hb := abs_le.1 (ht ν)
    push_cast at hb
    rcases (by omega : t ν = -1 ∨ t ν = 0 ∨ t ν = 1) with h | h | h <;> rw [h] at hν <;>
      push_cast at hν
    · exact Or.inr (Or.inr (by linear_combination hν))
    · exact Or.inr (Or.inl (by linear_combination hν))
    · exact Or.inl (by linear_combination hν)

theorem ChainIn.mono {X Y : Set (ι → ZMod N)} (hXY : X ⊆ Y) {a b : ι → ZMod N}
    (h : ChainIn X a b) : ChainIn Y a b :=
  Relation.ReflTransGen.mono (fun _ _ hab ↦ ⟨hXY hab.1, hXY hab.2.1, hab.2.2⟩) _ _ h

/-- **The end of a chain from a member of `X` is in `X`.** -/
theorem ChainIn.mem {X : Set (ι → ZMod N)} {a b : ι → ZMod N} (h : ChainIn X a b) (ha : a ∈ X) :
    b ∈ X := by
  induction h with
  | refl => exact ha
  | tail _ hbc _ => exact hbc.2.1

/-- **A chain from `x` runs in the component of `x`.** -/
theorem ChainIn.inRegionComponent {X : Set (ι → ZMod N)} {x y : ι → ZMod N}
    (h : ChainIn X x y) : ChainIn (regionComponent X x) x y := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail hxa hab ih => exact ih.tail ⟨⟨hab.1, hxa⟩, ⟨hab.2.1, hxa.tail hab⟩, hab.2.2⟩

/-- **A map preserving touching maps chains to chains** (Codex rs26 §8.1 item 1: a finite path
maps to a finite path, equal successive images allowed, `CellsTouch` being reflexive). -/
theorem ChainIn.map {M : ℕ} {X : Set (ι → ZMod N)} {Y : Set (ι → ZMod M)}
    {f : (ι → ZMod N) → ι → ZMod M} (hf : ∀ a b, CellsTouch a b → CellsTouch (f a) (f b))
    (hXY : Set.MapsTo f X Y) {a b : ι → ZMod N} (h : ChainIn X a b) : ChainIn Y (f a) (f b) :=
  Relation.ReflTransGen.lift f (fun _ _ hab ↦ ⟨hXY hab.1, hXY hab.2.1, hf _ _ hab.2.2⟩) _ _ h

/-- **The box of a component is chained to it** (Codex rs26 §2.1): every cell of the box of the
component of `x` is joined to `x` by a chain in the box, changing one coordinate at a time along
the projection of a chain of the component. -/
theorem chainIn_regionBox [Finite ι] {X : Set (ι → ZMod N)} {x z : ι → ZMod N} (hx : x ∈ X)
    (hz : z ∈ regionBox (regionComponent X x)) :
    ChainIn (regionBox (regionComponent X x)) x z := by
  classical
  have := Fintype.ofFinite ι
  have hxD : x ∈ regionComponent X x := mem_regionComponent_self hx
  set w : Finset ι → ι → ZMod N := fun F ν ↦ if ν ∈ F then z ν else x ν with hw
  have key : ∀ F, ChainIn (regionBox (regionComponent X x)) x (w F) := by
    intro F
    induction F using Finset.induction_on with
    | empty =>
      have e : w ∅ = x := funext fun ν ↦ by simp [hw]
      rw [e]
      exact Relation.ReflTransGen.refl
    | insert ν F hν ih =>
      obtain ⟨c, hcD, hcν⟩ := hz ν
      set f : (ι → ZMod N) → ι → ZMod N := fun p ↦ Function.update (w F) ν (p ν) with hf
      have htouch : ∀ a b, CellsTouch a b → CellsTouch (f a) (f b) := fun a b hab μ ↦ by
        rcases eq_or_ne μ ν with rfl | hμ
        · simpa [hf] using hab μ
        · exact Or.inr (Or.inl (by simp [hf, Function.update_of_ne hμ]))
      have hmaps : Set.MapsTo f (regionComponent X x) (regionBox (regionComponent X x)) :=
        fun p hp μ ↦ by
          rcases eq_or_ne μ ν with rfl | hμ
          · exact ⟨p, hp, by simp [hf]⟩
          · simp only [hf, Function.update_of_ne hμ, hw]
            split_ifs
            · exact hz μ
            · exact ⟨x, hxD, rfl⟩
      have hchain := hcD.2.inRegionComponent.map htouch hmaps
      have hfx : f x = w F := funext fun μ ↦ by
        rcases eq_or_ne μ ν with rfl | hμ
        · simp [hf, hw, hν]
        · simp [hf, Function.update_of_ne hμ]
      have hfc : f c = w (insert ν F) := funext fun μ ↦ by
        rcases eq_or_ne μ ν with rfl | hμ
        · simp [hf, hw, hcν]
        · simp [hf, hw, Finset.mem_insert, hμ]
      rw [hfx, hfc] at hchain
      exact ih.trans hchain
  have e : w Finset.univ = z := funext fun ν ↦ by simp [hw]
  rw [← e]
  exact key _

/-- **Every cell of an enlargement is chained to a seed** (Codex rs26 §2.1): if every member of
`X` is joined in `X` to a member of `S`, so is every member of `X̃ʳ` in `X̃ʳ`. -/
theorem exists_chainIn_cubeNbhd_of_forall {X S : Set (ι → ZMod N)} {r : ℕ}
    (hX : ∀ x ∈ X, ∃ y ∈ S, ChainIn X x y) :
    ∀ c ∈ cubeNbhd r X, ∃ y ∈ S, ChainIn (cubeNbhd r X) c y := by
  rintro c ⟨t, ht, hct⟩
  obtain ⟨y, hyS, hxy⟩ := hX _ hct
  refine ⟨y, hyS, Relation.ReflTransGen.trans ?_ (hxy.mono (subset_cubeNbhd r X))⟩
  have h1 := chainIn_add_of_forall_mem (X := cubeNbhd r X) (y := c + fun ν ↦ (t ν : ZMod N))
    (t := -t) (r := r) (fun ν ↦ by simpa using ht ν) fun s hs ↦ ⟨-s, fun ν ↦ by simpa using hs ν,
      by
        have e : (((c + fun ν ↦ (t ν : ZMod N)) + fun ν ↦ (s ν : ZMod N)) +
            fun ν ↦ ((-s) ν : ZMod N)) = c + fun ν ↦ (t ν : ZMod N) := funext fun ν ↦ by simp
        rw [e]
        exact hct⟩
  have e : ((c + fun ν ↦ (t ν : ZMod N)) + fun ν ↦ ((-t) ν : ZMod N)) = c :=
    funext fun ν ↦ by simp
  rw [e] at h1
  exact h1.symm

/-- **Every cell of `S̃ʳ` is chained in `S̃ʳ` to a cell of `S`.** -/
theorem exists_chainIn_cubeNbhd (r : ℕ) (S : Set (ι → ZMod N)) :
    ∀ c ∈ cubeNbhd r S, ∃ y ∈ S, ChainIn (cubeNbhd r S) c y :=
  exists_chainIn_cubeNbhd_of_forall fun x hx ↦ ⟨x, hx, Relation.ReflTransGen.refl⟩

theorem exists_chainIn_union_of_forall {X₁ X₂ S₁ S₂ : Set (ι → ZMod N)}
    (h₁ : ∀ x ∈ X₁, ∃ y ∈ S₁, ChainIn X₁ x y) (h₂ : ∀ x ∈ X₂, ∃ y ∈ S₂, ChainIn X₂ x y) :
    ∀ x ∈ X₁ ∪ X₂, ∃ y ∈ S₁ ∪ S₂, ChainIn (X₁ ∪ X₂) x y := by
  rintro x (hx | hx)
  · obtain ⟨y, hy, hxy⟩ := h₁ x hx
    exact ⟨y, Or.inl hy, hxy.mono Set.subset_union_left⟩
  · obtain ⟨y, hy, hxy⟩ := h₂ x hx
    exact ⟨y, Or.inr hy, hxy.mono Set.subset_union_right⟩

/-- **Boxing keeps the seeds** (Codex rs26 §2.1): if every member of `X` is chained in `X` to `S`,
every member of `M₁ X` is chained in `M₁ X` to `S`; a new cell lies in the box of a component,
which is chained to the component (`chainIn_regionBox`). -/
theorem exists_chainIn_boxStep_of_forall [Finite ι] {s : ℕ} {X S : Set (ι → ZMod N)}
    (hX : ∀ x ∈ X, ∃ y ∈ S, ChainIn X x y) :
    ∀ z ∈ boxStep s X, ∃ y ∈ S, ChainIn (boxStep s X) z y := by
  rintro z (hz | hz)
  · obtain ⟨y, hy, hzy⟩ := hX z hz
    exact ⟨y, hy, hzy.mono (subset_boxStep s X)⟩
  · obtain ⟨x, hx, hz⟩ := Set.mem_iUnion₂.1 hz
    obtain ⟨hfit, hz⟩ := Set.mem_iUnion.1 hz
    have hsub : regionBox (regionComponent X x) ⊆ boxStep s X := fun w hw ↦
      Or.inr (Set.mem_iUnion₂.2 ⟨x, hx, Set.mem_iUnion.2 ⟨hfit, hw⟩⟩)
    obtain ⟨y, hy, hxy⟩ := hX x hx
    exact ⟨y, hy, ((chainIn_regionBox hx hz).symm.mono hsub).trans
      (hxy.mono (subset_boxStep s X))⟩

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
changes. No `NeZero N` is required: on `ZMod 0 = ℤ` (the levels beyond a tower of physical
cells, where `n / (M L^j) = 0`) the iteration count `Nat.card` is a junk value. -/
noncomputable def boxing (s : ℕ) (X : Set (ι → ZMod N)) : Set (ι → ZMod N) :=
  (boxStep s)^[Nat.card (ι → ZMod N)] X

theorem subset_boxing (s : ℕ) (X : Set (ι → ZMod N)) : X ⊆ boxing s X :=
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

/-- **A box is not changed by a boxing step**: if `X` contains its box, it contains the box of
each of its components. -/
theorem boxStep_eq_self_of_regionBox_subset {s : ℕ} {X : Set (ι → ZMod N)}
    (hX : regionBox X ⊆ X) : boxStep s X = X :=
  (Set.union_subset le_rfl (Set.iUnion₂_subset fun x _ ↦ Set.iUnion_subset fun _ ↦
    (regionBox_mono (regionComponent_subset X x)).trans hX)).antisymm (subset_boxStep s X)

/-- **A box is not changed by the stabilised boxing.** -/
theorem boxing_eq_self_of_regionBox_subset {s : ℕ} {X : Set (ι → ZMod N)}
    (hX : regionBox X ⊆ X) : boxing s X = X :=
  Function.iterate_fixed (boxStep_eq_self_of_regionBox_subset hX) _

/-- **The enlargement of a cell is a box**: `□̃^r` contains the cells all of whose coordinates are
coordinates of its cells. -/
theorem regionBox_cubeNbhd_singleton_subset (r : ℕ) (c : ι → ZMod N) :
    regionBox (cubeNbhd r {c}) ⊆ cubeNbhd r {c} := by
  intro x hx
  choose y hy hyx using hx
  choose t ht hyt using hy
  refine ⟨fun ν ↦ t ν ν, fun ν ↦ ht ν ν, funext fun ν ↦ ?_⟩
  have := congrFun (Set.mem_singleton_iff.1 (hyt ν)) ν
  simp only [Pi.add_apply] at this ⊢
  rwa [← hyx ν]

/-! ### The stage sets of the creation recursion -/

/-- **The stage sets of the creation recursion with a closure** `𝖼`: `Z^{[0]} = 𝖼 Z[R′]` and
`Z^{[n+1]} = 𝖼 (Z^{[n]} ∪ Z[R_{n+1}])`. The run stops at the first stage with no new cubes; its
stage set is the large-field region `Z_t` of the step. Two closures occur in the sources:

* the stabilised boxing `𝖼 = M = boxing s` of the components fitting in `s` cells per axis
  (`s = 100`): [CA] (4.15.4)–(4.15.5), CMP 119 (3.20), YM4_sketch_500.tex L17321–17323
  (`Z^{[0]} = 𝖻𝗑((Ω_tᶜ)̃² ∪ R′̃)`, `Z^{[n+1]} = 𝖻𝗑(Z^{[n]} ∪ …)`);
* the identity `𝖼 = id`: YM3_main.tex (upstream `5d883a6`) II-4-11, L33765–33789, where
  `Z^{[n]} = Z[𝖱_n] = (Ω_tᶜ)̃² ∪ 𝖱_n^∼` with no boxing (`creationStage_id`). -/
noncomputable def creationStage (close : Set (ι → ZMod N) → Set (ι → ZMod N))
    (Ωc R' : Set (ι → ZMod N)) (A : ℕ → Set (ι → ZMod N)) : ℕ → Set (ι → ZMod N)
  | 0 => close (stageRegion Ωc R')
  | n + 1 => close (creationStage close Ωc R' A n ∪ stageRegion Ωc (creationCubes R' A (n + 1)))

variable {close : Set (ι → ZMod N) → Set (ι → ZMod N)}

/-- **The stage sets increase** for an inflationary closure ([CA] proof of (4.15.b)). -/
theorem monotone_creationStage (hclose : ∀ X, X ⊆ close X) (Ωc R' : Set (ι → ZMod N))
    (A : ℕ → Set (ι → ZMod N)) : Monotone (creationStage close Ωc R' A) :=
  monotone_nat_of_le_succ fun _ ↦ Set.subset_union_left.trans (hclose _)

/-- **Every stage set contains the stage region of its cubes**: `Z[R_n] ⊆ Z^{[n]}`. -/
theorem stageRegion_subset_creationStage (hclose : ∀ X, X ⊆ close X) (Ωc R' : Set (ι → ZMod N))
    (A : ℕ → Set (ι → ZMod N)) (n : ℕ) :
    stageRegion Ωc (creationCubes R' A n) ⊆ creationStage close Ωc R' A n := by
  cases n with
  | zero => exact hclose _
  | succ n => exact Set.subset_union_right.trans (hclose _)

/-- **The small-field complement is covered by every stage set**, with two layers:
`(Ωᶜ)̃² ⊆ Z^{[n]}`. -/
theorem cubeNbhd_two_subset_creationStage (hclose : ∀ X, X ⊆ close X) (Ωc R' : Set (ι → ZMod N))
    (A : ℕ → Set (ι → ZMod N)) (n : ℕ) :
    cubeNbhd 2 Ωc ⊆ creationStage close Ωc R' A n :=
  Set.subset_union_left.trans (stageRegion_subset_creationStage hclose Ωc R' A n)

/-- **Without boxing the stage set is the stage region of its cubes** (YM3_main.tex II-4-11,
L33765–33767: `Z^{[n]} = Z[𝖱_n]`): `creationStage id Ωᶜ R′ A n = Z[R_n]`, since the cube sets
increase and `Z[·]` is monotone. -/
theorem creationStage_id (Ωc R' : Set (ι → ZMod N)) (A : ℕ → Set (ι → ZMod N)) (n : ℕ) :
    creationStage id Ωc R' A n = stageRegion Ωc (creationCubes R' A n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change creationStage id Ωc R' A n ∪ _ = _
    rw [ih]
    exact Set.union_eq_self_of_subset_left
      (stageRegion_mono (monotone_creationCubes R' A (Nat.le_succ n)))

/-- **The stabilised boxing keeps the seeds.** -/
theorem exists_chainIn_boxing_of_forall [Finite ι] {s : ℕ} {X S : Set (ι → ZMod N)}
    (hX : ∀ x ∈ X, ∃ y ∈ S, ChainIn X x y) :
    ∀ z ∈ boxing s X, ∃ y ∈ S, ChainIn (boxing s X) z y := by
  have key : ∀ q, ∀ z ∈ (boxStep s)^[q] X, ∃ y ∈ S, ChainIn ((boxStep s)^[q] X) z y := by
    intro q
    induction q with
    | zero => exact hX
    | succ q ih =>
      rw [Function.iterate_succ_apply']
      exact exists_chainIn_boxStep_of_forall ih
  exact key _

/-- **Every cell of a stage set is chained to a seed** (Codex rs26 §2.1, the creation recursion):
for a closure keeping the seeds (`exists_chainIn_boxing_of_forall` for the boxing; trivially for
`id`), if every member of `Ωᶜ` is chained in `Ωᶜ` to `S`, every member of `Z^{[n]}` is chained in
`Z^{[n]}` to `S ∪ R_n`. -/
theorem exists_chainIn_creationStage_of_forall {Ωc R' S : Set (ι → ZMod N)}
    {A : ℕ → Set (ι → ZMod N)}
    (hclose : ∀ X T : Set (ι → ZMod N), (∀ x ∈ X, ∃ y ∈ T, ChainIn X x y) →
      ∀ z ∈ close X, ∃ y ∈ T, ChainIn (close X) z y)
    (hΩ : ∀ x ∈ Ωc, ∃ y ∈ S, ChainIn Ωc x y) (n : ℕ) :
    ∀ z ∈ creationStage close Ωc R' A n, ∃ y ∈ S ∪ creationCubes R' A n,
      ChainIn (creationStage close Ωc R' A n) z y := by
  have hstage : ∀ R, ∀ z ∈ stageRegion Ωc R, ∃ y ∈ S ∪ R, ChainIn (stageRegion Ωc R) z y :=
    fun R ↦ exists_chainIn_union_of_forall (exists_chainIn_cubeNbhd_of_forall hΩ)
      (exists_chainIn_cubeNbhd 1 R)
  induction n with
  | zero => exact hclose _ _ (hstage R')
  | succ n ih =>
    refine hclose _ _ fun z hz ↦ ?_
    obtain ⟨y, hy, hzy⟩ := exists_chainIn_union_of_forall ih
      (hstage (creationCubes R' A (n + 1))) z hz
    refine ⟨y, ?_, hzy⟩
    rcases hy with (hy | hy) | (hy | hy)
    · exact Or.inl hy
    · exact Or.inr (monotone_creationCubes R' A (Nat.le_succ n) hy)
    · exact Or.inl hy
    · exact Or.inr hy

end LatticeGauge.LargeField
