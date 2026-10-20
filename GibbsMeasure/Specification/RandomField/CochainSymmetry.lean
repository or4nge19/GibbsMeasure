/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.AlgebraicTopology.CubicalCochain.Pullback
public import GibbsMeasure.Prereqs.Transformation
public import Mathlib.MeasureTheory.Group.MeasurableEquiv
public import Mathlib.Topology.Algebra.Ring.Real

/-!
# Lattice symmetries acting on cochain fields

A cubical map `φ` of lattices (along a bijection of directions `σ` and signs `s`) acts on
`k`-cochains by the oriented pullback `φ*` of `CubicalCochain.Pullback`. This file makes that
action a field transformation in the sense of Georgii's `Transformation`: a relabelling of the
cells with a sign on each cell.

## Main results

* `CubicalCochain.orientation_trans`: the orientation sign of a composite is the product of the
  orientation signs (inversions add modulo two).
* `CubicalCochain.pullback_pullback`: **functoriality**, `φ₁* (φ₂* u) = (φ₂ ∘ φ₁)* u`.
* `CubicalCochain.eq_of_isCubical`: on `ℤⁱ` with its unit steps the directions and signs of a
  cubical map are determined by the map, so the pullback is a function of the map
  (`pullback_congr`).
* `CubicalCochain.cubicalCellEquiv`: the bijection of cells induced by a cubical bijection.
* `MeasureTheory.GibbsMeasure.Transformation.signed`: the transformation `F ↦ (c ↦ ε c F (T c))`
  of a signed relabelling of coordinates, continuous for the product topology.
* `CubicalCochain.fieldTransformation`: the pullback of a cubical bijection as such a
  transformation (`toFun_fieldTransformation`).
-/

@[expose] public section

open Finset

namespace CubicalCochain

open CubicalCell

/-! ### Orientation of a composite -/

section Orientation

variable {ι ι' ι'' R : Type*} [LinearOrder ι] [LinearOrder ι'] [LinearOrder ι''] [CommRing R]

/-- **The orientation sign of a composite** of cubical maps is the product of the orientation
signs: the signs multiply, and the inversions of `σ₂ ∘ σ₁` on `I` are those of `σ₁` on `I` and of
`σ₂` on `σ₁ I`, modulo two. -/
theorem orientation_trans (σ₁ : ι ≃ ι') (s₁ : ι → ℤˣ) (σ₂ : ι' ≃ ι'') (s₂ : ι' → ℤˣ)
    (I : Finset ι) :
    orientation (R := R) (σ₁.trans σ₂) (fun i ↦ s₁ i * s₂ (σ₁ i)) I =
      orientation σ₁ s₁ I * orientation σ₂ s₂ (I.map σ₁.toEmbedding) := by
  classical
  induction I using Finset.induction_on with
  | empty => simp [orientation]
  | @insert j I hj ih =>
    have hmem : j ∈ insert j I := mem_insert_self j I
    have hmem' : σ₁ j ∈ (insert j I).map σ₁.toEmbedding := by simp
    have herase : ((insert j I).map σ₁.toEmbedding).erase (σ₁ j) = I.map σ₁.toEmbedding := by
      rw [map_insert, Equiv.coe_toEmbedding, erase_insert]
      simpa using hj
    rw [orientation_eq_mul_erase _ _ hmem, orientation_eq_mul_erase σ₁ s₁ hmem,
      orientation_eq_mul_erase σ₂ s₂ hmem', erase_insert hj, ih, herase, prod_map]
    have key : ∀ a, ((if j < a ∧ (σ₁.trans σ₂) a < (σ₁.trans σ₂) j then (-1 : R) else 1) *
        (if a < j ∧ (σ₁.trans σ₂) j < (σ₁.trans σ₂) a then -1 else 1)) =
      ((if j < a ∧ σ₁ a < σ₁ j then -1 else 1) * (if a < j ∧ σ₁ j < σ₁ a then -1 else 1)) *
      ((if σ₁ j < σ₁.toEmbedding a ∧ σ₂ (σ₁.toEmbedding a) < σ₂ (σ₁ j) then -1 else 1) *
        (if σ₁.toEmbedding a < σ₁ j ∧ σ₂ (σ₁ j) < σ₂ (σ₁.toEmbedding a) then -1 else 1)) := by
      intro a
      simp only [Equiv.trans_apply, Equiv.coe_toEmbedding]
      rcases lt_trichotomy j a with h | rfl | h
      · rcases lt_or_gt_of_ne (σ₁.injective.ne h.ne) with h1 | h1 <;>
          rcases lt_or_gt_of_ne (σ₂.injective.ne (σ₁.injective.ne h.ne)) with h2 | h2 <;>
          simp [h, h.not_gt, h1, h1.not_gt, h2, h2.not_gt]
      · simp
      · rcases lt_or_gt_of_ne (σ₁.injective.ne h.ne) with h1 | h1 <;>
          rcases lt_or_gt_of_ne (σ₂.injective.ne (σ₁.injective.ne h.ne)) with h2 | h2 <;>
          simp [h, h.not_gt, h1, h1.not_gt, h2, h2.not_gt]
    rw [prod_congr rfl fun a _ ↦ key a, prod_mul_distrib]
    simp only [Units.val_mul, Int.cast_mul]
    ring

end Orientation

/-! ### Functoriality of the pullback -/

section Functoriality

variable {X Y Z κ ι ι' ι'' R : Type*} [AddCommGroup Y] [AddCommGroup Z] [CommRing R]

/-- A cubical map sends a sum of steps to the sum of the signed image steps. -/
theorem map_sub_sum_steps {φ : Y → Z} {e' : ι' → Y} {e'' : ι'' → Z} {σ : ι' ≃ ι''}
    {s : ι' → ℤˣ} (hφ : ∀ y i, φ (y + e' i) = φ y + (s i : ℤ) • e'' (σ i)) (y : Y)
    (A : Finset κ) (f : κ → ι') :
    φ (y - ∑ a ∈ A, e' (f a)) = φ y - ∑ a ∈ A, (s (f a) : ℤ) • e'' (σ (f a)) := by
  classical
  induction A using Finset.induction_on generalizing y with
  | empty => simp
  | @insert a A ha ih =>
    rw [sum_insert ha, sum_insert ha]
    have h := hφ (y - ∑ b ∈ A, e' (f b) - e' (f a)) (f a)
    rw [sub_add_cancel, ih] at h
    rw [show y - (e' (f a) + ∑ b ∈ A, e' (f b)) = y - ∑ b ∈ A, e' (f b) - e' (f a) by abel]
    rw [eq_sub_of_add_eq h.symm]
    abel

variable [LinearOrder ι] [LinearOrder ι'] [LinearOrder ι'']

/-- **Functoriality of the oriented pullback**: `φ₁* (φ₂* u) = (φ₂ ∘ φ₁)* u`, along the composite
directions `σ₂ ∘ σ₁` and signs `s₁ · s₂ ∘ σ₁`. -/
theorem pullback_pullback {e' : ι' → Y} {e'' : ι'' → Z} {φ₁ : X → Y} {σ₁ : ι ≃ ι'}
    {s₁ : ι → ℤˣ} {φ₂ : Y → Z} {σ₂ : ι' ≃ ι''} {s₂ : ι' → ℤˣ}
    (hφ₂ : ∀ y i, φ₂ (y + e' i) = φ₂ y + (s₂ i : ℤ) • e'' (σ₂ i)) {k : ℕ}
    (u : CubicalCell Z ι'' k → R) :
    pullback φ₁ σ₁ s₁ e' k (pullback φ₂ σ₂ s₂ e'' k u) =
      pullback (φ₂ ∘ φ₁) (σ₁.trans σ₂) (fun i ↦ s₁ i * s₂ (σ₁ i)) e'' k u := by
  classical
  ext c
  rw [pullback_apply, pullback_apply, pullback_apply, Set.powersetCard.val_map,
    orientation_trans, mul_assoc]
  congr 2
  refine congrArg u (CubicalCell.ext ?_ (Subtype.ext ?_))
  · simp only [Function.comp_apply, filter_map, sum_map, Equiv.coe_toEmbedding,
      Equiv.trans_apply]
    rw [map_sub_sum_steps hφ₂, sub_sub, sum_filter, sum_filter, sum_filter]
    congr 1
    rw [← sum_add_distrib]
    refine sum_congr rfl fun i _ ↦ ?_
    have hone : (1 : ℤˣ) ≠ -1 := by decide
    rcases Int.units_eq_one_or (s₁ i) with h1 | h1 <;>
      rcases Int.units_eq_one_or (s₂ (σ₁ i)) with h2 | h2 <;>
      simp [h1, h2, hone]
  · simp [Set.powersetCard.val_map, Finset.map_map]

end Functoriality

/-! ### Uniqueness of the directions and signs on `ℤⁱ` -/

section Uniqueness

variable {ι ι' : Type*} [DecidableEq ι] [DecidableEq ι']

/-- On `ℤⁱ` with its unit steps the directions and signs along which a map is cubical are
determined by the map: `s i • e (σ i)` is the step `φ (x + e i) - φ x`. -/
theorem eq_of_isCubical {φ : (ι → ℤ) → ι' → ℤ} {σ σ' : ι ≃ ι'} {s s' : ι → ℤˣ}
    (h : ∀ x i, φ (x + Pi.single i 1) = φ x + (s i : ℤ) • Pi.single (σ i) 1)
    (h' : ∀ x i, φ (x + Pi.single i 1) = φ x + (s' i : ℤ) • Pi.single (σ' i) 1) :
    σ = σ' ∧ s = s' := by
  have hstep : ∀ i, (s i : ℤ) • (Pi.single (σ i) 1 : ι' → ℤ) =
      (s' i : ℤ) • Pi.single (σ' i) 1 := fun i ↦ by
    have := (h 0 i).symm.trans (h' 0 i)
    exact add_left_cancel this
  have hσ : ∀ i, σ i = σ' i := fun i ↦ by
    by_contra hne
    have := congrFun (hstep i) (σ i)
    simp [hne] at this
  refine ⟨Equiv.ext hσ, funext fun i ↦ ?_⟩
  have := congrFun (hstep i) (σ i)
  simp only [Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one, hσ i] at this
  exact Units.ext this

variable [LinearOrder ι] [LinearOrder ι']

/-- **The pullback is a function of the map** on `ℤⁱ` with its unit steps. -/
theorem pullback_congr {R : Type*} [CommRing R] {φ : (ι → ℤ) → ι' → ℤ} {σ σ' : ι ≃ ι'}
    {s s' : ι → ℤˣ}
    (h : ∀ x i, φ (x + Pi.single i 1) = φ x + (s i : ℤ) • Pi.single (σ i) 1)
    (h' : ∀ x i, φ (x + Pi.single i 1) = φ x + (s' i : ℤ) • Pi.single (σ' i) 1) (k : ℕ)
    (u : CubicalCell (ι' → ℤ) ι' k → R) :
    pullback φ σ s (fun i ↦ Pi.single i 1) k u = pullback φ σ' s' (fun i ↦ Pi.single i 1) k u := by
  obtain ⟨rfl, rfl⟩ := eq_of_isCubical h h'
  rfl

end Uniqueness

/-! ### The cell bijection of a cubical bijection -/

section CellEquiv

variable {X ι : Type*} [AddCommGroup X] {e : ι → X} (φ : X ≃ X) (σ : ι ≃ ι) (s : ι → ℤˣ)

/-- **The cells of the image**: a cubical bijection `φ` carries `x + [0,1]^I` onto
`φ x - ∑_{i ∈ I, s i = -1} e (σ i) + [0,1]^{σ I}`, a bijection of `k`-cells. -/
def cubicalCellEquiv (e : ι → X) (k : ℕ) : CubicalCell X ι k ≃ CubicalCell X ι k where
  toFun c := ⟨φ c.site - ∑ i ∈ (c.dirs : Finset ι) with s i = -1, e (σ i),
    Set.powersetCard.map k σ.toEmbedding c.dirs⟩
  invFun c := ⟨φ.symm (c.site + ∑ i ∈ (Set.powersetCard.map k σ.symm.toEmbedding c.dirs :
      Finset ι) with s i = -1, e (σ i)), Set.powersetCard.map k σ.symm.toEmbedding c.dirs⟩
  left_inv c := by
    have hd : Set.powersetCard.map k σ.symm.toEmbedding
        (Set.powersetCard.map k σ.toEmbedding c.dirs) = c.dirs := by
      apply Subtype.ext
      simp [Set.powersetCard.val_map, Finset.map_map]
    refine CubicalCell.ext ?_ hd
    simp only [hd, sub_add_cancel, Equiv.symm_apply_apply]
  right_inv c := by
    have hd : Set.powersetCard.map k σ.toEmbedding
        (Set.powersetCard.map k σ.symm.toEmbedding c.dirs) = c.dirs := by
      apply Subtype.ext
      simp [Set.powersetCard.val_map, Finset.map_map]
    refine CubicalCell.ext ?_ hd
    simp only [Equiv.apply_symm_apply, add_sub_cancel_right]

theorem cubicalCellEquiv_apply (k : ℕ) (c : CubicalCell X ι k) :
    cubicalCellEquiv φ σ s e k c = ⟨φ c.site - ∑ i ∈ (c.dirs : Finset ι) with s i = -1, e (σ i),
      Set.powersetCard.map k σ.toEmbedding c.dirs⟩ :=
  rfl

end CellEquiv

/-! ### Orientation signs are units -/

theorem orientation_eq_one_or_neg_one {ι ι' : Type*} [LinearOrder ι] [LinearOrder ι']
    (σ : ι ≃ ι') (s : ι → ℤˣ) (I : Finset ι) :
    orientation (R := ℝ) σ s I = 1 ∨ orientation (R := ℝ) σ s I = -1 := by
  have hcast : orientation (R := ℝ) σ s I = ((orientation (R := ℤ) σ s I : ℤ) : ℝ) := by
    simp only [orientation]
    push_cast
    rfl
  rw [hcast]
  rcases Int.eq_one_or_neg_one_of_mul_eq_one (orientation_mul_orientation (R := ℤ) σ s I)
    with h | h <;> simp [h]

end CubicalCochain

/-! ### Signed relabellings of coordinates as transformations -/

namespace MeasureTheory.GibbsMeasure.Transformation

variable {S : Type*}

/-- **A signed relabelling of the coordinates**: `F ↦ (i ↦ ε i * F (T i))` when `ε i = ±1`
(`signed_toFun_apply`), as a Georgii transformation of `S → ℝ` with sites `T⁻¹` and spins `id`
(where `ε i = 1`) or `-id`. -/
noncomputable def signed (T : S ≃ S) (ε : S → ℝ) : Transformation S ℝ where
  sites := T.symm
  spin i := if ε i = 1 then MeasurableEquiv.refl ℝ else MeasurableEquiv.neg ℝ

theorem signed_toFun_apply (T : S ≃ S) (ε : S → ℝ) (hε : ∀ i, ε i = 1 ∨ ε i = -1)
    (F : S → ℝ) (i : S) : (signed T ε).toFun F i = ε i * F (T i) := by
  simp only [toFun, signed, Equiv.symm_symm]
  rcases hε i with h | h
  · simp [h]
  · simp [h, show (-1 : ℝ) ≠ 1 by norm_num]

theorem signed_toFun (T : S ≃ S) (ε : S → ℝ) (hε : ∀ i, ε i = 1 ∨ ε i = -1) :
    (signed T ε).toFun = fun F i ↦ ε i * F (T i) :=
  funext fun F ↦ funext fun i ↦ signed_toFun_apply T ε hε F i

theorem continuous_signed_toFun (T : S ≃ S) (ε : S → ℝ) (hε : ∀ i, ε i = 1 ∨ ε i = -1) :
    Continuous (signed T ε).toFun := by
  rw [signed_toFun T ε hε]
  exact continuous_pi fun i ↦ continuous_const.mul (continuous_apply (T i))

end MeasureTheory.GibbsMeasure.Transformation

namespace CubicalCochain

variable {X ι : Type*} [AddCommGroup X] [LinearOrder ι] {e : ι → X}

/-- **The field transformation of a cubical bijection** `φ` of the lattice on `k`-cochains: the
oriented pullback `φ*`, as a signed relabelling of the cells. -/
noncomputable def fieldTransformation (φ : X ≃ X) (σ : ι ≃ ι) (s : ι → ℤˣ) (e : ι → X)
    (k : ℕ) : MeasureTheory.GibbsMeasure.Transformation (CubicalCell X ι k) ℝ :=
  .signed (cubicalCellEquiv φ σ s e k) (fun c ↦ orientation σ s (c.dirs : Finset ι))

theorem toFun_fieldTransformation (φ : X ≃ X) (σ : ι ≃ ι) (s : ι → ℤˣ) (k : ℕ) :
    (fieldTransformation φ σ s e k).toFun = pullback φ σ s e k := by
  funext u c
  rw [fieldTransformation, MeasureTheory.GibbsMeasure.Transformation.signed_toFun_apply _ _
    (fun c ↦ orientation_eq_one_or_neg_one σ s _), pullback_apply]
  rfl

theorem continuous_fieldTransformation (φ : X ≃ X) (σ : ι ≃ ι) (s : ι → ℤˣ) (k : ℕ) :
    Continuous (fieldTransformation φ σ s e k).toFun :=
  MeasureTheory.GibbsMeasure.Transformation.continuous_signed_toFun _ _
    fun _ ↦ orientation_eq_one_or_neg_one σ s _

theorem continuous_pullback (φ : X ≃ X) (σ : ι ≃ ι) (s : ι → ℤˣ) (k : ℕ) :
    Continuous (pullback φ σ s e k : (CubicalCell X ι k → ℝ) → _) := by
  rw [← toFun_fieldTransformation]
  exact continuous_fieldTransformation φ σ s k

end CubicalCochain
