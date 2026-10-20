/-
Copyright (c) 2026 AxiomaticX. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Data.Setoid.Basic
public import Mathlib.Data.Setoid.Partition
public import Mathlib.Order.Hom.Basic

/-!
# Basic bridges for equivalence relations

This file records small reusable facts about Mathlib's `Setoid` API.

## Tags

setoid, equivalence relation

Ported from ManyBody `ManyBody/ToMathlib/Data/Setoid/Basic.lean`
at `1a9977c0` (module patch `99c9a1fe`).
-/

@[expose] public section


namespace Setoid

variable {α : Type*}

/-- On a subsingleton type, there is at most one equivalence relation. -/
instance instSubsingleton [Subsingleton α] : Subsingleton (Setoid α) where
  allEq r s := by
    ext x y
    constructor <;> intro _ <;> rw [Subsingleton.elim x y]

/-- The equality and indiscrete equivalence relations coincide exactly on subsingleton types. -/
theorem bot_eq_top_iff_subsingleton : (⊥ : Setoid α) = ⊤ ↔ Subsingleton α := by
  constructor
  · intro h
    exact ⟨fun x y => by
      have hrel : (⊤ : Setoid α) x y := trivial
      rw [← h] at hrel
      exact hrel⟩
  · intro h
    ext x y
    constructor
    · intro _
      trivial
    · intro _
      exact h.elim x y

/-- Negated form of `Setoid.bot_eq_top_iff_subsingleton`. -/
theorem bot_ne_top_iff_not_subsingleton : (⊥ : Setoid α) ≠ ⊤ ↔ ¬ Subsingleton α := by
  rw [Ne, bot_eq_top_iff_subsingleton]

/-- A non-indiscrete equivalence relation can exist only on a nonempty type. -/
theorem nonempty_of_ne_top {r : Setoid α} (hr : r ≠ ⊤) : Nonempty α := by
  by_contra hα
  rw [not_nonempty_iff] at hα
  exact hr (Subsingleton.elim r ⊤)

/-- Restrict an equivalence relation on `α` to a class of another equivalence relation.

This is the block-restriction map used to decompose intervals below a partition into independent
partition lattices on each block. -/
abbrev restrictClass (s : Setoid α) {r : Setoid α} (c : r.classes) : Setoid (c : Set α) :=
  s.comap Subtype.val

@[simp]
theorem restrictClass_rel (s : Setoid α) {r : Setoid α} (c : r.classes) (x y : (c : Set α)) :
    restrictClass s c x y ↔ s x.1 y.1 :=
  Iff.rfl

/-- Block restriction is monotone in the restricted equivalence relation. -/
theorem restrictClass_mono {s t : Setoid α} (hst : s ≤ t) {r : Setoid α} (c : r.classes) :
    restrictClass s c ≤ restrictClass t c := fun _ _ hxy => hst hxy

@[simp]
theorem restrictClass_bot {r : Setoid α} (c : r.classes) :
    restrictClass (⊥ : Setoid α) c = ⊥ := by
  ext x y
  constructor
  · intro hxy
    exact Subtype.ext hxy
  · intro hxy
    exact congrArg Subtype.val hxy

@[simp]
theorem restrictClass_self {r : Setoid α} (c : r.classes) :
    restrictClass r c = ⊤ := by
  rcases c with ⟨c, z, rfl⟩
  ext x y
  constructor
  · intro _
    trivial
  · intro _
    exact r.trans' x.2 (r.symm' y.2)

/-- Restrict an element of the lower interval below `r` to one block of `r`. -/
abbrev lowerIntervalRestrictClass (r : Setoid α) (c : r.classes)
    (s : {t : Setoid α // t ≤ r}) : Setoid (c : Set α) :=
  restrictClass s.1 c

@[simp]
theorem lowerIntervalRestrictClass_apply (r : Setoid α) (c : r.classes)
    (s : {t : Setoid α // t ≤ r}) :
    lowerIntervalRestrictClass r c s = restrictClass s.1 c := rfl

/-- Restricting to a block is monotone on the lower interval below the ambient partition. -/
theorem lowerIntervalRestrictClass_mono {r : Setoid α} (c : r.classes)
    {s t : {u : Setoid α // u ≤ r}} (hst : s ≤ t) :
    lowerIntervalRestrictClass r c s ≤ lowerIntervalRestrictClass r c t :=
  restrictClass_mono hst c

@[simp]
theorem lowerIntervalRestrictClass_bot (r : Setoid α) (c : r.classes) :
    lowerIntervalRestrictClass r c (⟨⊥, bot_le⟩ : {t : Setoid α // t ≤ r}) = ⊥ := by
  simp [lowerIntervalRestrictClass]

@[simp]
theorem lowerIntervalRestrictClass_top (r : Setoid α) (c : r.classes) :
    lowerIntervalRestrictClass r c (⟨r, le_rfl⟩ : {t : Setoid α // t ≤ r}) = ⊤ := by
  simp [lowerIntervalRestrictClass]

/-- A type is equivalent to the sigma type of its equivalence classes together with a point in the
chosen class. -/
noncomputable def sigmaClassesEquiv (r : Setoid α) : (Σ c : r.classes, (c : Set α)) ≃ α where
  toFun x := x.2.1
  invFun x := ⟨⟨{y | r y x}, r.mem_classes x⟩, x, r.refl' x⟩
  left_inv x := by
    rcases x with ⟨c, x, hx⟩
    have hc : c = ⟨{y | r y x}, r.mem_classes x⟩ :=
      Subtype.ext (Setoid.eq_of_mem_classes c.2 hx (r.mem_classes x) (r.refl' x))
    subst hc
    rfl
  right_inv x := rfl

@[simp]
theorem sigmaClassesEquiv_apply (r : Setoid α) (x : Σ c : r.classes, (c : Set α)) :
    sigmaClassesEquiv r x = x.2.1 :=
  rfl

@[simp]
theorem sigmaClassesEquiv_symm_apply (r : Setoid α) (x : α) :
    (sigmaClassesEquiv r).symm x = ⟨⟨{y | r y x}, r.mem_classes x⟩, x, r.refl' x⟩ :=
  rfl

/-- The inverse of `Setoid.sigmaClassesEquiv` sends a point known to lie in a class to the
corresponding sigma pair over that class. -/
theorem sigmaClassesEquiv_symm_apply_coe (r : Setoid α) (c : r.classes) (x : (c : Set α)) :
    (sigmaClassesEquiv r).symm x.1 = ⟨c, x⟩ := by
  apply (sigmaClassesEquiv r).injective
  simp

/-- Below a relation `r`, order is detected blockwise on the equivalence classes of `r`. -/
theorem le_iff_forall_restrictClass_le {s t r : Setoid α} (hs : s ≤ r) :
    s ≤ t ↔ ∀ c : r.classes, restrictClass s c ≤ restrictClass t c := by
  constructor
  · intro hst c
    exact restrictClass_mono hst c
  · intro hblocks x y hxy
    let c : r.classes := ⟨{z | r z y}, r.mem_classes y⟩
    have hx : x ∈ (c : Set α) := hs hxy
    have hy : y ∈ (c : Set α) := r.refl' y
    have hrest : restrictClass t c (⟨x, hx⟩ : (c : Set α)) ⟨y, hy⟩ :=
      (hblocks c) hxy
    exact hrest

/-- Lower-interval order is detected by the family of block restrictions. -/
theorem lowerInterval_le_iff_forall_restrictClass_le {r : Setoid α}
    {s t : {u : Setoid α // u ≤ r}} :
    s ≤ t ↔ ∀ c : r.classes,
      lowerIntervalRestrictClass r c s ≤ lowerIntervalRestrictClass r c t := by
  exact le_iff_forall_restrictClass_le s.2

/-- Two relations below `r` are equal if all their restrictions to `r`-classes are equal. -/
theorem eq_of_forall_restrictClass_eq {s t r : Setoid α} (hs : s ≤ r) (ht : t ≤ r)
    (hblocks : ∀ c : r.classes, restrictClass s c = restrictClass t c) : s = t := by
  apply le_antisymm
  · rw [le_iff_forall_restrictClass_le hs]
    intro c
    rw [hblocks c]
  · rw [le_iff_forall_restrictClass_le ht]
    intro c
    rw [hblocks c]

/-- Lower-interval extensionality by block restrictions. -/
theorem lowerInterval_eq_of_forall_restrictClass_eq {r : Setoid α}
    {s t : {u : Setoid α // u ≤ r}}
    (hblocks : ∀ c : r.classes,
      lowerIntervalRestrictClass r c s = lowerIntervalRestrictClass r c t) : s = t := by
  apply Subtype.ext
  exact eq_of_forall_restrictClass_eq s.2 t.2 hblocks

/-- The family of block restrictions is injective on the lower interval below `r`. -/
theorem lowerIntervalRestrictClass_injective (r : Setoid α) :
    Function.Injective (fun s : {u : Setoid α // u ≤ r} =>
      fun c : r.classes => lowerIntervalRestrictClass r c s) := by
  intro s t hst
  exact lowerInterval_eq_of_forall_restrictClass_eq (fun c => congrFun hst c)

/-- Glue a family of equivalence relations on the blocks of `r` into a relation on `α`.

Two points are related exactly when they lie in a common `r`-class and are related by the chosen
equivalence relation on that class. -/
def glueClasses (r : Setoid α) (F : ∀ c : r.classes, Setoid (c : Set α)) : Setoid α where
  r x y := ∃ c : r.classes, ∃ hx : x ∈ (c : Set α), ∃ hy : y ∈ (c : Set α),
    F c ⟨x, hx⟩ ⟨y, hy⟩
  iseqv := by
    refine ⟨?refl, ?symm, ?trans⟩
    · intro x
      let c : r.classes := ⟨{z | r z x}, r.mem_classes x⟩
      exact ⟨c, r.refl' x, r.refl' x, (F c).refl _⟩
    · intro x y hxy
      rcases hxy with ⟨c, hx, hy, hxy⟩
      exact ⟨c, hy, hx, (F c).symm' hxy⟩
    · intro x y z hxy hyz
      rcases hxy with ⟨c, hx, hy, hxy⟩
      rcases hyz with ⟨d, hy', hz, hyz⟩
      have hcd : c = d := Subtype.ext (Setoid.eq_of_mem_classes c.2 hy d.2 hy')
      subst d
      exact ⟨c, hx, hz, (F c).trans' hxy hyz⟩

/-- The relation obtained by gluing blockwise relations refines the ambient block relation. -/
theorem glueClasses_le (r : Setoid α) (F : ∀ c : r.classes, Setoid (c : Set α)) :
    glueClasses r F ≤ r := by
  intro x y hxy
  rcases hxy with ⟨c, hx, hy, _hxy⟩
  rcases c with ⟨c, z, rfl⟩
  exact r.trans' hx (r.symm' hy)

@[simp]
theorem restrictClass_glueClasses (r : Setoid α)
    (F : ∀ c : r.classes, Setoid (c : Set α)) (c : r.classes) :
    restrictClass (glueClasses r F) c = F c := by
  ext x y
  constructor
  · intro hxy
    rcases hxy with ⟨d, hx, hy, hxy⟩
    have hdc : d = c := Subtype.ext (Setoid.eq_of_mem_classes d.2 hx c.2 x.2)
    subst d
    exact hxy
  · intro hxy
    exact ⟨c, x.2, y.2, hxy⟩

/-- Glue a family of block relations as an element of the lower interval below `r`. -/
def lowerIntervalGlueClasses (r : Setoid α)
    (F : ∀ c : r.classes, Setoid (c : Set α)) : {s : Setoid α // s ≤ r} :=
  ⟨glueClasses r F, glueClasses_le r F⟩

@[simp]
theorem lowerIntervalRestrictClass_glueClasses (r : Setoid α)
    (F : ∀ c : r.classes, Setoid (c : Set α)) (c : r.classes) :
    lowerIntervalRestrictClass r c (lowerIntervalGlueClasses r F) = F c :=
  restrictClass_glueClasses r F c

/-- Every family of block relations is the block restriction of a unique relation below `r`. -/
theorem lowerIntervalRestrictClass_surjective (r : Setoid α) :
    Function.Surjective (fun s : {u : Setoid α // u ≤ r} =>
      fun c : r.classes => lowerIntervalRestrictClass r c s) := by
  intro F
  exact ⟨lowerIntervalGlueClasses r F,
    funext fun c => lowerIntervalRestrictClass_glueClasses r F c⟩

/-- The lower interval below a partition is equivalent to the dependent family of partition
lattices on its blocks. -/
def lowerIntervalBlockEquiv (r : Setoid α) :
    {s : Setoid α // s ≤ r} ≃ (∀ c : r.classes, Setoid (c : Set α)) where
  toFun s := fun c => lowerIntervalRestrictClass r c s
  invFun F := lowerIntervalGlueClasses r F
  left_inv s := by
    apply lowerIntervalRestrictClass_injective r
    funext c
    exact lowerIntervalRestrictClass_glueClasses r (fun c => lowerIntervalRestrictClass r c s) c
  right_inv F := funext fun c => lowerIntervalRestrictClass_glueClasses r F c

/-- The lower interval below a partition is order-isomorphic to the dependent family of partition
lattices on its blocks. -/
def lowerIntervalBlockOrderIso (r : Setoid α) :
    {s : Setoid α // s ≤ r} ≃o (∀ c : r.classes, Setoid (c : Set α)) :=
  (lowerIntervalBlockEquiv r).toOrderIso
    (by
      intro s t hst c
      exact lowerIntervalRestrictClass_mono c hst)
    (by
      intro F G hFG
      rw [lowerInterval_le_iff_forall_restrictClass_le]
      intro c
      calc
        lowerIntervalRestrictClass r c ((lowerIntervalBlockEquiv r).symm F) =
            F c := by simp [lowerIntervalBlockEquiv]
        _ ≤ G c := hFG c
        _ = lowerIntervalRestrictClass r c ((lowerIntervalBlockEquiv r).symm G) := by
          simp [lowerIntervalBlockEquiv])

@[simp]
theorem lowerIntervalBlockOrderIso_apply (r : Setoid α) (s : {u : Setoid α // u ≤ r}) :
    lowerIntervalBlockOrderIso r s = fun c : r.classes => lowerIntervalRestrictClass r c s := rfl

@[simp]
theorem lowerIntervalBlockOrderIso_symm_apply (r : Setoid α)
    (F : ∀ c : r.classes, Setoid (c : Set α)) :
    (lowerIntervalBlockOrderIso r).symm F = lowerIntervalGlueClasses r F := rfl

end Setoid
