/-
Copyright (c) 2026 AxiomaticX. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Algebra.BigOperators.Pi
public import GibbsMeasure.Mathlib.Data.Setoid.Basic
public import GibbsMeasure.Mathlib.Data.Setoid.Finite
public import GibbsMeasure.Mathlib.GroupTheory.Perm.Sign

/-!
# Cycle-support setoids of permutations

Mathlib already defines `Equiv.Perm.SameCycle.setoid`, the equivalence relation whose classes are
the cycle supports of a permutation.  This file adds the first fiber computation needed for the
partition-lattice Möbius argument: over a finite type with at least two elements, the top
`SameCycle` setoid is exactly the type of full-support cyclic permutations.

It also records the block-invariance criterion for a relation above `SameCycle.setoid`: if
`SameCycle.setoid σ ≤ r`, then `σ` preserves each `r`-class, hence restricts to a permutation of
each block.

## Tags

permutation, cycle, setoid, finite count

Ported from ManyBody `ManyBody/ToMathlib/GroupTheory/Perm/Cycle/Setoid.lean`
at `1a9977c0` (module patch `99c9a1fe`).
Adapted to the Mathlib linter set: proof-local instances by `let`/`have`; `[DecidableEq α]`,
absent from the statement of `card_sameCycle_setoid_eq_top_eq_factorial_pred`, is omitted
(`classical` in the proof).
-/

@[expose] public section


open Equiv

namespace Equiv.Perm

variable {α : Type*}

/-- The `SameCycle` setoid of a permutation is top iff every pair of points lies in the same cycle.
-/
theorem sameCycle_setoid_eq_top_iff_forall_sameCycle (σ : Perm α) :
    SameCycle.setoid σ = ⊤ ↔ ∀ x y : α, σ.SameCycle x y := by
  constructor
  · intro h x y
    have : SameCycle.setoid σ x y := by
      rw [h]
      trivial
    exact this
  · intro h
    ext x y
    exact ⟨fun _ => trivial, fun _ => h x y⟩

/-- If each point is related to its image under `σ`, then it is related to every natural iterate. -/
theorem rel_pow_apply_of_forall_rel_apply {σ : Perm α} {r : Setoid α}
    (hstep : ∀ x : α, r x (σ x)) :
    ∀ (n : ℕ) (x : α), r x ((σ ^ n) x)
  | 0, x => r.refl' x
  | n + 1, x => by
      rw [pow_succ', mul_apply]
      exact r.trans' (rel_pow_apply_of_forall_rel_apply hstep n x) (hstep ((σ ^ n) x))

section Finite

variable [Finite α]

/-- In finite type, `SameCycle.setoid σ ≤ r` iff each point is `r`-related to its image under `σ`.

This is the invariant-class criterion needed to restrict `σ` to the blocks of `r`. -/
theorem sameCycle_setoid_le_iff_forall_rel_apply {σ : Perm α} {r : Setoid α} :
    SameCycle.setoid σ ≤ r ↔ ∀ x : α, r x (σ x) := by
  constructor
  · intro hle x
    exact hle ⟨(1 : ℤ), by simp⟩
  · intro hstep x y hxy
    obtain ⟨n, hn⟩ := hxy.exists_nat_pow_eq
    rw [← hn]
    exact rel_pow_apply_of_forall_rel_apply hstep n x

end Finite

/-- If `SameCycle.setoid σ ≤ r`, then `σ` preserves membership in each class of `r`. -/
theorem mem_class_apply_iff_of_sameCycle_setoid_le {σ : Perm α} {r : Setoid α}
    (hle : SameCycle.setoid σ ≤ r) (c : r.classes) (x : α) :
    σ x ∈ (c : Set α) ↔ x ∈ (c : Set α) := by
  have hxσ : r x (σ x) := hle ⟨(1 : ℤ), by simp⟩
  rcases c with ⟨_, z, rfl⟩
  constructor
  · intro hx
    exact r.trans' hxσ hx
  · intro hx
    exact r.trans' (r.symm' hxσ) hx

/-- Forward membership form of `Equiv.Perm.mem_class_apply_iff_of_sameCycle_setoid_le`. -/
theorem apply_mem_class_of_sameCycle_setoid_le {σ : Perm α} {r : Setoid α}
    (hle : SameCycle.setoid σ ≤ r) (c : r.classes) (x : (c : Set α)) :
    σ x.1 ∈ (c : Set α) :=
  (mem_class_apply_iff_of_sameCycle_setoid_le (σ := σ) hle c x.1).mpr x.2

/-- Restrict a permutation to a block of any coarser relation than its `SameCycle` setoid. -/
def subtypePermClassOfSameCycleSetoidLE {σ : Perm α} {r : Setoid α}
    (hle : SameCycle.setoid σ ≤ r) (c : r.classes) : Perm (c : Set α) :=
  σ.subtypePerm fun x => mem_class_apply_iff_of_sameCycle_setoid_le (σ := σ) hle c x

@[simp]
theorem subtypePermClassOfSameCycleSetoidLE_apply {σ : Perm α} {r : Setoid α}
    (hle : SameCycle.setoid σ ≤ r) (c : r.classes) (x : (c : Set α)) :
    subtypePermClassOfSameCycleSetoidLE (σ := σ) hle c x =
      ⟨σ x.1, apply_mem_class_of_sameCycle_setoid_le (σ := σ) hle c x⟩ := by
  rfl

/-- The `SameCycle` setoid of the restricted block permutation is the restriction of the original
`SameCycle` setoid to that block. -/
theorem sameCycle_setoid_subtypePermClass_eq_restrictClass {σ : Perm α} {r : Setoid α}
    (hle : SameCycle.setoid σ ≤ r) (c : r.classes) :
    SameCycle.setoid (subtypePermClassOfSameCycleSetoidLE (σ := σ) hle c) =
      Setoid.restrictClass (SameCycle.setoid σ) c := by
  ext x y
  change (subtypePermClassOfSameCycleSetoidLE (σ := σ) hle c).SameCycle x y ↔
    σ.SameCycle x.1 y.1
  unfold subtypePermClassOfSameCycleSetoidLE
  rw [sameCycle_subtypePerm]

/-- Exact equality of the cycle-support setoid with `r` is equivalent to top cycle-support setoids
on all restricted `r`-class permutations. -/
theorem sameCycle_setoid_eq_iff_forall_class_sameCycle_setoid_eq_top {σ : Perm α} {r : Setoid α}
    (hle : SameCycle.setoid σ ≤ r) :
    SameCycle.setoid σ = r ↔
      ∀ c : r.classes,
        SameCycle.setoid (subtypePermClassOfSameCycleSetoidLE (σ := σ) hle c) = ⊤ := by
  constructor
  · intro h c
    rw [sameCycle_setoid_subtypePermClass_eq_restrictClass, h]
    exact Setoid.restrictClass_self c
  · intro hblocks
    apply Setoid.eq_of_forall_restrictClass_eq hle le_rfl
    intro c
    rw [← sameCycle_setoid_subtypePermClass_eq_restrictClass (σ := σ) hle c, hblocks c]
    exact (Setoid.restrictClass_self c).symm

/-- Glue a family of permutations on the equivalence classes of `r` into a permutation of the
ambient type. -/
noncomputable def permOfClassPerms (r : Setoid α)
    (F : ∀ c : r.classes, Perm (c : Set α)) : Perm α :=
  (Setoid.sigmaClassesEquiv r).permCongr (Equiv.Perm.sigmaCongrRight F)

/-- The sign of a permutation glued from independent class permutations is the product of the class
signs. -/
theorem sign_permOfClassPerms [Fintype α] [DecidableEq α] (r : Setoid α)
    (F : ∀ c : r.classes, Perm (c : Set α)) :
    letI : Fintype (Quotient r) := Setoid.quotientFintype r
    letI : Fintype r.classes := Setoid.classesFintype r
    letI (c : r.classes) : Fintype (c : Set α) := by
      classical
      infer_instance
    letI (c : r.classes) : DecidableEq (c : Set α) := by
      classical
      infer_instance
    sign (permOfClassPerms r F) = ∏ c : r.classes, sign (F c) := by
  classical
  let : Fintype (Quotient r) := Setoid.quotientFintype r
  let : Fintype r.classes := Setoid.classesFintype r
  let : DecidableEq r.classes := Classical.decEq _
  let (c : r.classes) : Fintype (c : Set α) := by infer_instance
  let (c : r.classes) : DecidableEq (c : Set α) := by infer_instance
  rw [permOfClassPerms]
  rw [sign_permCongr]
  exact sign_sigmaCongrRight F

/-- A classwise-glued permutation sends every point into its own `r`-class. -/
theorem permOfClassPerms_apply_rel_self (r : Setoid α)
    (F : ∀ c : r.classes, Perm (c : Set α)) (x : α) :
    r ((permOfClassPerms r F) x) x := by
  change r ((Setoid.sigmaClassesEquiv r)
    ((Equiv.Perm.sigmaCongrRight F) ((Setoid.sigmaClassesEquiv r).symm x))) x
  exact ((F ⟨{y | r y x}, r.mem_classes x⟩) ⟨x, r.refl' x⟩).2

/-- A classwise-glued permutation preserves the `r`-class of every point. -/
theorem permOfClassPerms_self_rel_apply (r : Setoid α)
    (F : ∀ c : r.classes, Perm (c : Set α)) (x : α) :
    r x ((permOfClassPerms r F) x) :=
  r.symm' (permOfClassPerms_apply_rel_self r F x)

/-- Gluing the restrictions of a permutation that preserves the classes of `r` recovers the original
permutation. -/
theorem permOfClassPerms_subtypePermClassOfSameCycleSetoidLE
    {σ : Perm α} {r : Setoid α} (hle : SameCycle.setoid σ ≤ r) :
    permOfClassPerms r (fun c => subtypePermClassOfSameCycleSetoidLE hle c) = σ := by
  ext x
  change (permOfClassPerms r (fun c => subtypePermClassOfSameCycleSetoidLE hle c) x) =
    σ x
  unfold permOfClassPerms
  rw [Equiv.permCongr_apply]
  rw [Setoid.sigmaClassesEquiv_symm_apply]
  rfl

section Finite

variable [Finite α]

/-- The `SameCycle` setoid of a classwise-glued permutation refines the ambient block relation. -/
theorem sameCycle_setoid_permOfClassPerms_le (r : Setoid α)
    (F : ∀ c : r.classes, Perm (c : Set α)) :
    SameCycle.setoid (permOfClassPerms r F) ≤ r := by
  rw [sameCycle_setoid_le_iff_forall_rel_apply]
  exact permOfClassPerms_self_rel_apply r F

/-- Restricting a classwise-glued permutation to one of the classes recovers the corresponding
class permutation. -/
theorem subtypePermClassOfSameCycleSetoidLE_permOfClassPerms
    (r : Setoid α) (F : ∀ c : r.classes, Perm (c : Set α)) (c : r.classes) :
    subtypePermClassOfSameCycleSetoidLE (σ := permOfClassPerms r F)
      (sameCycle_setoid_permOfClassPerms_le r F) c = F c := by
  ext x
  change (permOfClassPerms r F x.1) = (F c x).1
  unfold permOfClassPerms
  rw [Equiv.permCongr_apply]
  rw [Setoid.sigmaClassesEquiv_symm_apply_coe r c x]
  rfl

/-- Permutations whose `SameCycle` setoid refines `r` are equivalent to independent permutations on
the classes of `r`. -/
noncomputable def sameCycleSetoidLEEquivClassPerms (r : Setoid α) :
    {σ : Perm α // SameCycle.setoid σ ≤ r} ≃ (∀ c : r.classes, Perm (c : Set α)) where
  toFun σ c := subtypePermClassOfSameCycleSetoidLE σ.2 c
  invFun F := ⟨permOfClassPerms r F, sameCycle_setoid_permOfClassPerms_le r F⟩
  left_inv σ := by
    apply Subtype.ext
    exact permOfClassPerms_subtypePermClassOfSameCycleSetoidLE σ.2
  right_inv F := by
    funext c
    exact subtypePermClassOfSameCycleSetoidLE_permOfClassPerms r F c

/-- The exact fiber `SameCycle.setoid σ = r` is the product of the top `SameCycle` fibers on the
classes of `r`. -/
noncomputable def sameCycleSetoidEqEquivTopClassPerms (r : Setoid α) :
    {σ : Perm α // SameCycle.setoid σ = r} ≃
      (∀ c : r.classes, {τ : Perm (c : Set α) // SameCycle.setoid τ = ⊤}) where
  toFun σ c :=
    ⟨subtypePermClassOfSameCycleSetoidLE (by rw [σ.2]) c,
      (sameCycle_setoid_eq_iff_forall_class_sameCycle_setoid_eq_top (by rw [σ.2])).mp
        σ.2 c⟩
  invFun F := by
    let G : ∀ c : r.classes, Perm (c : Set α) := fun c => (F c).1
    refine ⟨permOfClassPerms r G, ?_⟩
    refine (sameCycle_setoid_eq_iff_forall_class_sameCycle_setoid_eq_top
      (sameCycle_setoid_permOfClassPerms_le r G)).mpr ?_
    intro c
    rw [subtypePermClassOfSameCycleSetoidLE_permOfClassPerms r G c]
    exact (F c).2
  left_inv σ := by
    apply Subtype.ext
    exact permOfClassPerms_subtypePermClassOfSameCycleSetoidLE (by rw [σ.2])
  right_inv F := by
    funext c
    apply Subtype.ext
    exact subtypePermClassOfSameCycleSetoidLE_permOfClassPerms r (fun c => (F c).1) c

end Finite

variable [Fintype α] [DecidableEq α]

/-- Every exact `SameCycle.setoid` fiber is finite on a finite type. -/
noncomputable instance instFintypeSameCycleSetoidEq (r : Setoid α) :
    Fintype {σ : Perm α // SameCycle.setoid σ = r} :=
  Fintype.ofFinite _

/-- On a finite type with at least two elements, having top `SameCycle` setoid is equivalent to
being a full-support cycle. -/
theorem sameCycle_setoid_eq_top_iff_isCycle_support_eq_univ
    (hα : 2 ≤ Fintype.card α) (σ : Perm α) :
    SameCycle.setoid σ = ⊤ ↔ σ.IsCycle ∧ σ.support = Finset.univ := by
  rw [sameCycle_setoid_eq_top_iff_forall_sameCycle]
  constructor
  · intro hall
    have hsupp : σ.support = Finset.univ := by
      ext x
      simp only [Finset.mem_univ, iff_true]
      by_contra hxmem
      rw [notMem_support] at hxmem
      have hsub : Subsingleton α := by
        constructor
        intro a b
        have hxa : x = a := (hall x a).eq_of_left hxmem
        have hxb : x = b := (hall x b).eq_of_left hxmem
        exact hxa.symm.trans hxb
      have hle : Fintype.card α ≤ 1 := Fintype.card_le_one_iff_subsingleton.mpr hsub
      omega
    have : Nonempty α := Fintype.card_pos_iff.mp (lt_of_lt_of_le zero_lt_two hα)
    let x : α := Classical.choice (inferInstance : Nonempty α)
    have hxmem : x ∈ σ.support := by rw [hsupp]; simp
    have hx : σ x ≠ x := mem_support.mp hxmem
    have hcycle : σ.IsCycle := by
      rw [isCycle_iff_sameCycle hx]
      intro y
      constructor
      · intro _hy
        have hymem : y ∈ σ.support := by rw [hsupp]; simp
        exact mem_support.mp hymem
      · intro _hy
        exact hall x y
    exact ⟨hcycle, hsupp⟩
  · rintro ⟨hcycle, hsupp⟩ x y
    have hxmem : x ∈ σ.support := by rw [hsupp]; simp
    have hymem : y ∈ σ.support := by rw [hsupp]; simp
    exact ((isCycle_iff_sameCycle (mem_support.mp hxmem)).mp hcycle).mpr
      (mem_support.mp hymem)

/-- The top `SameCycle` fiber, transported to full-support cyclic permutations. -/
def sameCycleSetoidTopEquivIsCycleSupportUniv (hα : 2 ≤ Fintype.card α) :
    {σ : Perm α // SameCycle.setoid σ = ⊤} ≃
      {σ : Perm α // σ.IsCycle ∧ σ.support = Finset.univ} :=
  Equiv.subtypeEquiv (Equiv.refl (Perm α)) fun σ =>
    sameCycle_setoid_eq_top_iff_isCycle_support_eq_univ (α := α) hα σ

omit [DecidableEq α] in
/-- The top `SameCycle` fiber has `(Fintype.card α - 1)!` elements. -/
theorem card_sameCycle_setoid_eq_top_eq_factorial_pred (hα : 2 ≤ Fintype.card α) :
    Fintype.card {σ : Perm α // SameCycle.setoid σ = ⊤} =
      Nat.factorial (Fintype.card α - 1) := by
  classical
  rw [Fintype.card_congr (sameCycleSetoidTopEquivIsCycleSupportUniv (α := α) hα)]
  exact card_isCycle_support_univ_eq_factorial_pred (α := α) hα

/-- The signed sum over the top `SameCycle` fiber is the closed one-block Möbius factor. -/
theorem sum_intCast_sign_sameCycle_setoid_eq_top_eq_factorial_mul
    {R : Type*} [CommRing R] (hα : 2 ≤ Fintype.card α) :
    (∑ σ : {σ : Perm α // SameCycle.setoid σ = ⊤}, (((sign σ.1 : ℤ) : R))) =
      (Nat.factorial (Fintype.card α - 1) : R) *
        (-1 : R) ^ (Fintype.card α - 1) := by
  rw [Fintype.sum_equiv (sameCycleSetoidTopEquivIsCycleSupportUniv (α := α) hα)
    (fun σ => (((sign σ.1 : ℤ) : R))) (fun σ => (((sign σ.1 : ℤ) : R)))
    (by intro σ; rfl)]
  exact sum_intCast_sign_isCycle_support_eq_factorial_mul (α := α) (R := R) hα

/-- The signed sum over the top `SameCycle` fiber for any nonempty finite type.  This extends
`Equiv.Perm.sum_intCast_sign_sameCycle_setoid_eq_top_eq_factorial_mul` to the singleton case, which
is needed when multiplying over blocks of a partition. -/
theorem sum_intCast_sign_sameCycle_setoid_eq_top_eq_factorial_mul_of_nonempty
    {R : Type*} [CommRing R] [Nonempty α] :
    (∑ σ : {σ : Perm α // SameCycle.setoid σ = ⊤}, (((sign σ.1 : ℤ) : R))) =
      (Nat.factorial (Fintype.card α - 1) : R) *
        (-1 : R) ^ (Fintype.card α - 1) := by
  by_cases hα : 2 ≤ Fintype.card α
  · exact sum_intCast_sign_sameCycle_setoid_eq_top_eq_factorial_mul (α := α) (R := R) hα
  · have hle : Fintype.card α ≤ 1 := by omega
    have hcard : Fintype.card α = 1 := le_antisymm hle Fintype.card_pos
    have : Subsingleton α := Fintype.card_le_one_iff_subsingleton.mp hle
    have hone : SameCycle.setoid (1 : Perm α) = ⊤ := by
      rw [sameCycle_setoid_eq_top_iff_forall_sameCycle]
      intro x y
      have hxy : x = y := Subsingleton.elim x y
      subst hxy
      exact SameCycle.refl _ _
    have hcardTop : Fintype.card {σ : Perm α // SameCycle.setoid σ = ⊤} = 1 :=
      Fintype.card_eq_one_iff.mpr
        ⟨⟨1, hone⟩, fun σ => Subtype.ext (Subsingleton.elim σ.1 1)⟩
    rw [hcard]
    calc
      (∑ σ : {σ : Perm α // SameCycle.setoid σ = ⊤}, (((sign σ.1 : ℤ) : R))) =
          ∑ _σ : {σ : Perm α // SameCycle.setoid σ = ⊤}, (1 : R) := by
        refine Finset.sum_congr rfl ?_
        intro σ _hσ
        have hσ : σ.1 = 1 := Subsingleton.elim σ.1 1
        rw [hσ]
        simp
      _ = 1 := by
        simp [hcardTop]
      _ = (Nat.factorial (1 - 1) : R) * (-1 : R) ^ (1 - 1) := by
        norm_num

variable {ι R : Type*} {β : ι → Type*}

/-- The signed sum over a dependent product of top `SameCycle` fibers factors as the product of the
one-block factors.  The right-hand side is ordered to match `Setoid.partitionMobiusFactor`. -/
theorem sum_prod_intCast_sign_sameCycle_setoid_eq_top_eq_prod_neg_one_pow_mul_factorial
    [Fintype ι] [DecidableEq ι] [∀ i, Fintype (β i)] [∀ i, DecidableEq (β i)]
    [∀ i, Nonempty (β i)] [CommRing R] :
    (∑ F : ∀ i, {τ : Perm (β i) // SameCycle.setoid τ = ⊤},
        ∏ i, (((sign (F i).1 : ℤ) : R))) =
      ∏ i, (-1 : R) ^ (Fintype.card (β i) - 1) *
        (Nat.factorial (Fintype.card (β i) - 1) : R) := by
  rw [Fintype.sum_pi_prod
    (f := fun i (τ : {τ : Perm (β i) // SameCycle.setoid τ = ⊤}) =>
      (((sign τ.1 : ℤ) : R)))]
  refine Finset.prod_congr rfl ?_
  intro i _hi
  rw [sum_intCast_sign_sameCycle_setoid_eq_top_eq_factorial_mul_of_nonempty
    (α := β i) (R := R)]
  rw [mul_comm]

end Equiv.Perm
