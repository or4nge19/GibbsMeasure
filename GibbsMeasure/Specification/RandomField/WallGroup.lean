/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Specification.RandomField.CellStructure
public import GibbsMeasure.Mathlib.GroupTheory.SignedPerm.Affine

/-!
# The wall group as a subgroup of the affine signed permutations

The cochain layer describes a lattice isometry `x ↦ r x + v` of `ℤⁱ` by its directions `σ`, signs
`s` and translation `v` (`CubicalCochain.isometry σ s v`, with `r = CubicalCochain.signedPerm σ s`
sending `e i` to `s i • e (σ i)`). GibbsMeasure's group `AffineSignedPerm ι = ℤ^ι ⋊ SignedPerm ι`
describes the same maps. This file identifies the two and transports the cell and field actions
and the wall groups to the group.

## Main results

* `SignedPerm.ofCubical`, `SignedPerm.dirs`, `SignedPerm.signs`: the bijection between signed
  permutations and pairs `(σ, s)` (`ofCubical_dirs_signs`, `dirs_ofCubical`, `signs_ofCubical`);
  `SignedPerm.smul_eq_signedPerm`: **the actions on `ℤⁱ` agree**; `dirs_mul`, `signs_mul`.
* `AffineSignedPerm.smul_eq_isometry`: `g • x = isometry (dirs g) (signs g) (translationPart g) x`;
  `AffineSignedPerm.ofIsometry`, `ofIsometry_smul`, `ofIsometry_dirs_signs`.
* `AffineSignedPerm.cellEquiv`, `cellEquiv_mul`: the action on the cubical cells of `ℤⁱ`, a left
  action; `AffineSignedPerm.fieldPull`, `fieldPull_mul`, `fieldPull_one`: the oriented pullback of
  cochain fields with values in any commutative ring, a right action.
* `IsWallElement.inv`: the inverse of a wall element is a wall element.
* `AffineSignedPerm.wallGroup n A W`: **the wall group of a cell structure as a subgroup**,
  `mem_wallGroup_iff`; `exists_mapsTo_cellEquiv_frameCell`: its elements carry open cells to open
  cells; `eq_of_mem_wallGroup`: it acts simply transitively on them; `ofIsometry_mem_wallGroup`
  places every wall element (the wall reflections, the translations by even numbers of layers)
  in it.
* `AffineSignedPerm.coordSubgroup`: the elements with trivial permutation (the group `W_c` of [M]),
  `wallGroup_coordFrame_le_coordSubgroup`.

## References

* [M] the lattice field-strength Osterwalder–Schrader manuscript of the paper host: Definition 2.2,
  Lemma 2.3, §6.2.
-/

@[expose] public section

open Finset Function SemidirectProduct CubicalCochain

namespace SignedPerm

variable {ι : Type*}

/-- **The signed permutation with directions `σ` and signs `s`**: `⟨s ∘ σ⁻¹, σ⟩`, which sends `e i`
to `s i • e (σ i)`, like the cochain-level `CubicalCochain.signedPerm σ s`. -/
def ofCubical (σ : ι ≃ ι) (s : ι → ℤˣ) : SignedPerm ι := ⟨fun i ↦ s (σ.symm i), σ⟩

/-- The directions `σ` of a signed permutation `⟨t, σ⟩`. -/
def dirs (r : SignedPerm ι) : ι ≃ ι := r.right

/-- The signs `i ↦ t (σ i)` of `⟨t, σ⟩`: it sends `e i` to `signs r i • e (σ i)`. -/
def signs (r : SignedPerm ι) : ι → ℤˣ := fun i ↦ r.left (r.right i)

@[simp]
theorem dirs_ofCubical (σ : ι ≃ ι) (s : ι → ℤˣ) : dirs (ofCubical σ s) = σ :=
  rfl

@[simp]
theorem signs_ofCubical (σ : ι ≃ ι) (s : ι → ℤˣ) : signs (ofCubical σ s) = s := by
  funext i
  simp [signs, ofCubical]

@[simp]
theorem ofCubical_dirs_signs (r : SignedPerm ι) : ofCubical (dirs r) (signs r) = r :=
  SemidirectProduct.ext (funext fun i ↦ by simp [ofCubical, dirs, signs]) rfl

theorem dirs_mul (r r' : SignedPerm ι) : dirs (r * r') = (dirs r').trans (dirs r) :=
  rfl

theorem signs_mul (r r' : SignedPerm ι) :
    signs (r * r') = fun i ↦ signs r' i * signs r (dirs r' i) := by
  funext i
  simp only [signs, dirs, mul_left_apply, SemidirectProduct.mul_right, Equiv.Perm.mul_apply]
  rw [show r.right⁻¹ (r.right (r'.right i)) = r'.right i from Equiv.symm_apply_apply _ _,
    mul_comm]

@[simp]
theorem dirs_one : dirs (1 : SignedPerm ι) = Equiv.refl ι :=
  rfl

@[simp]
theorem signs_one : signs (1 : SignedPerm ι) = 1 :=
  rfl

/-- **The two actions on `ℤⁱ` agree**: `r • x = CubicalCochain.signedPerm (dirs r) (signs r) x`. -/
theorem smul_eq_signedPerm (r : SignedPerm ι) (x : ι → ℤ) :
    r • x = CubicalCochain.signedPerm (dirs r) (signs r) x := by
  funext i
  simp [smul_apply, signedPerm_apply, dirs, signs, Units.smul_def, Equiv.Perm.inv_def]

end SignedPerm

namespace AffineSignedPerm

variable {ι : Type*}

/-- The directions of the linear part of `g`. -/
def dirs (g : AffineSignedPerm ι) : ι ≃ ι := SignedPerm.dirs g.right

/-- The signs of the linear part of `g`. -/
def signs (g : AffineSignedPerm ι) : ι → ℤˣ := SignedPerm.signs g.right

/-- The affine signed permutation `x ↦ r x + v` with directions `σ` and signs `s`. -/
def ofIsometry (σ : ι ≃ ι) (s : ι → ℤˣ) (v : ι → ℤ) : AffineSignedPerm ι :=
  ⟨Multiplicative.ofAdd v, SignedPerm.ofCubical σ s⟩

@[simp]
theorem dirs_ofIsometry (σ : ι ≃ ι) (s : ι → ℤˣ) (v : ι → ℤ) : dirs (ofIsometry σ s v) = σ :=
  rfl

@[simp]
theorem signs_ofIsometry (σ : ι ≃ ι) (s : ι → ℤˣ) (v : ι → ℤ) : signs (ofIsometry σ s v) = s :=
  SignedPerm.signs_ofCubical σ s

@[simp]
theorem translationPart_ofIsometry (σ : ι ≃ ι) (s : ι → ℤˣ) (v : ι → ℤ) :
    translationPart (ofIsometry σ s v) = v :=
  rfl

@[simp]
theorem ofIsometry_dirs_signs (g : AffineSignedPerm ι) :
    ofIsometry (dirs g) (signs g) (translationPart g) = g :=
  SemidirectProduct.ext rfl (SignedPerm.ofCubical_dirs_signs g.right)

/-- **The group acts on `ℤⁱ` by the lattice isometries of the cochain layer.** -/
theorem right_smul_eq_signedPerm (g : AffineSignedPerm ι) (x : ι → ℤ) :
    g.right • x = signedPerm (dirs g) (signs g) x :=
  SignedPerm.smul_eq_signedPerm g.right x

theorem smul_eq_isometry (g : AffineSignedPerm ι) (x : ι → ℤ) :
    g • x = isometry (dirs g) (signs g) (translationPart g) x := by
  rw [smul_def, isometry_apply, ← right_smul_eq_signedPerm, add_comm]
  congr 1

theorem ofIsometry_smul (σ : ι ≃ ι) (s : ι → ℤˣ) (v x : ι → ℤ) :
    ofIsometry σ s v • x = isometry σ s v x := by
  rw [smul_eq_isometry, dirs_ofIsometry, signs_ofIsometry, translationPart_ofIsometry]

theorem dirs_mul (g h : AffineSignedPerm ι) : dirs (g * h) = (dirs h).trans (dirs g) :=
  rfl

theorem signs_mul (g h : AffineSignedPerm ι) :
    signs (g * h) = fun i ↦ signs h i * signs g (dirs h i) :=
  SignedPerm.signs_mul g.right h.right

theorem translationPart_mul' (g h : AffineSignedPerm ι) :
    translationPart (g * h) =
      signedPerm (dirs g) (signs g) (translationPart h) + translationPart g := by
  rw [translationPart_mul, add_comm, right_smul_eq_signedPerm]

@[simp]
theorem dirs_one : dirs (1 : AffineSignedPerm ι) = Equiv.refl ι :=
  rfl

@[simp]
theorem signs_one : signs (1 : AffineSignedPerm ι) = 1 :=
  rfl

theorem dirs_inv (g : AffineSignedPerm ι) : dirs g⁻¹ = (dirs g).symm :=
  rfl

variable [LinearOrder ι]

theorem isCubical_smul (g : AffineSignedPerm ι) : IsCubical (g • ·) (dirs g) (signs g) := by
  intro x i
  simp only [smul_eq_isometry]
  exact isCubical_isometry _ _ _ x i

/-! ### Cells and fields -/

/-- **The action on cells**: the cell bijection of the lattice isometry `g`. -/
def cellEquiv (g : AffineSignedPerm ι) (k : ℕ) :
    CubicalCell (ι → ℤ) ι k ≃ CubicalCell (ι → ℤ) ι k :=
  cubicalCellEquiv (isometry (dirs g) (signs g) (translationPart g)) (dirs g) (signs g)
    (unitStep ι) k

/-- **The cell action is a left action**: `(g h) c = g (h c)`. -/
theorem cellEquiv_mul (g h : AffineSignedPerm ι) (k : ℕ) (c : CubicalCell (ι → ℤ) ι k) :
    cellEquiv (g * h) k c = cellEquiv g k (cellEquiv h k c) := by
  classical
  have hcomp : ∀ x, isometry (dirs (g * h)) (signs (g * h)) (translationPart (g * h)) x =
      isometry (dirs g) (signs g) (translationPart g)
        (isometry (dirs h) (signs h) (translationPart h) x) := fun x ↦ by
    rw [← smul_eq_isometry, ← smul_eq_isometry, ← smul_eq_isometry, mul_smul]
  simp only [cellEquiv, cubicalCellEquiv_apply]
  refine CubicalCell.ext ?_ (Subtype.ext ?_)
  · simp only [Set.powersetCard.val_map, filter_map, sum_map, Equiv.coe_toEmbedding]
    rw [map_sub_sum_steps (e' := unitStep ι) (e'' := unitStep ι)
      (isCubical_isometry (dirs g) (signs g) (translationPart g)), hcomp,
      sub_sub, sum_filter, sum_filter, sum_filter]
    congr 1
    rw [← sum_add_distrib]
    refine sum_congr rfl fun i _ ↦ ?_
    rw [dirs_mul, signs_mul]
    simp only [Equiv.trans_apply]
    have hone : (1 : ℤˣ) ≠ -1 := by decide
    rcases Int.units_eq_one_or (signs h i) with h1 | h1 <;>
      rcases Int.units_eq_one_or (signs g (dirs h i)) with h2 | h2 <;>
      simp [h1, h2, hone]
  · simp [Set.powersetCard.val_map, Finset.map_map, dirs_mul]

@[simp]
theorem cellEquiv_one (k : ℕ) (c : CubicalCell (ι → ℤ) ι k) : cellEquiv 1 k c = c := by
  refine CubicalCell.ext ?_ (Subtype.ext ?_)
  · have h1 : ∀ x : ι → ℤ, signedPerm (Equiv.refl ι) (1 : ι → ℤˣ) x = x := fun x ↦
      funext fun i ↦ by simp [signedPerm_apply]
    simp [cellEquiv, cubicalCellEquiv_apply, isometry_apply, h1, show (1 : ℤˣ) ≠ -1 by decide]
  · simp [cellEquiv, cubicalCellEquiv_apply, Set.powersetCard.val_map]

/-- **The oriented pullback of a cochain field** by `g`: `(g* F)(c) = ± F (g c)`. -/
noncomputable def fieldPull {R : Type*} [CommRing R] (g : AffineSignedPerm ι) (k : ℕ)
    (F : CubicalCell (ι → ℤ) ι k → R) : CubicalCell (ι → ℤ) ι k → R :=
  pullback (R := R) (isometry (dirs g) (signs g) (translationPart g)) (dirs g) (signs g)
    (unitStep ι) k F

theorem fieldPull_apply {R : Type*} [CommRing R] (g : AffineSignedPerm ι) (k : ℕ)
    (F : CubicalCell (ι → ℤ) ι k → R)
    (c : CubicalCell (ι → ℤ) ι k) :
    fieldPull g k F c =
      orientation (dirs g) (signs g) (c.dirs : Finset ι) * F (cellEquiv g k c) := by
  rw [fieldPull, pullback_apply]
  rfl

/-- **The field action is a right action**: `(g h)* = h* ∘ g*`. -/
theorem fieldPull_mul {R : Type*} [CommRing R] (g h : AffineSignedPerm ι) (k : ℕ)
    (F : CubicalCell (ι → ℤ) ι k → R) :
    fieldPull (g * h) k F = fieldPull h k (fieldPull g k F) := by
  have hcomp : (⇑(isometry (dirs g) (signs g) (translationPart g)) ∘
      ⇑(isometry (dirs h) (signs h) (translationPart h))) =
        ⇑(isometry (dirs (g * h)) (signs (g * h)) (translationPart (g * h))) := by
    funext x
    simp only [Function.comp_apply, ← smul_eq_isometry, mul_smul]
  simp only [fieldPull]
  rw [pullback_pullback (isCubical_isometry (dirs g) (signs g) (translationPart g)), hcomp,
    dirs_mul, signs_mul]

@[simp]
theorem fieldPull_one {R : Type*} [CommRing R] (k : ℕ) (F : CubicalCell (ι → ℤ) ι k → R) :
    fieldPull 1 k F = F := by
  funext c
  rw [fieldPull_apply, cellEquiv_one, dirs_one, signs_one]
  rw [show (1 : ι → ℤˣ) = fun _ ↦ 1 from rfl, orientation_refl_one, one_mul]

theorem continuous_fieldPull (g : AffineSignedPerm ι) (k : ℕ) :
    Continuous (fieldPull (R := ℝ) g k) :=
  continuous_pullback _ _ _ k

end AffineSignedPerm

/-! ### The wall group -/

namespace CubicalCochain

variable {ι α : Type*} [LinearOrder ι] [Fintype ι] {n : α → ι → ℤ} {A : α → ℤ} {W : ℤ}

/-- A signed permutation acts on the frame by signs iff it multiplies every frame height by the
sign. -/
theorem isFrameIsometry_iff_dotInt {ε : α → ℤˣ} {σ : ι ≃ ι} {s : ι → ℤˣ} :
    IsFrameIsometry n ε σ s ↔ ∀ a x, dotInt (n a) (signedPerm σ s x) = ε a * dotInt (n a) x := by
  constructor
  · intro h a x
    have := h.dotInt_isometry a 0 x
    simpa [isometry_apply, dotInt] using this
  · intro h a i
    have h1 := h a (Pi.single i 1)
    rw [dotInt_signedPerm] at h1
    simpa [dotInt, Pi.single_apply] using h1

/-- **The inverse of a wall element is a wall element**, with the same signs and the translation
indices `-ε_a λ_a`. -/
theorem IsWallElement.inv {g : AffineSignedPerm ι} {ε : α → ℤˣ} {lam : α → ℤ}
    (h : IsWallElement n A W (AffineSignedPerm.dirs g) (AffineSignedPerm.signs g)
      (AffineSignedPerm.translationPart g) ε lam) :
    IsWallElement n A W (AffineSignedPerm.dirs g⁻¹) (AffineSignedPerm.signs g⁻¹)
      (AffineSignedPerm.translationPart g⁻¹) ε fun a ↦ -(ε a * lam a) := by
  have hsq : ∀ a, (ε a : ℤ) * ε a = 1 := fun a ↦ by
    rw [← Units.val_mul, Int.units_mul_self, Units.val_one]
  have hfr := isFrameIsometry_iff_dotInt.1 h.isFrameIsometry
  have hlin : ∀ a x, dotInt (n a) (g.right⁻¹ • x) = ε a * dotInt (n a) x := fun a x ↦ by
    have := hfr a (g.right⁻¹ • x)
    rw [← AffineSignedPerm.right_smul_eq_signedPerm, ← mul_smul, mul_inv_cancel,
      one_smul] at this
    linear_combination (-(ε a : ℤ)) * this - dotInt (n a) (g.right⁻¹ • x) * hsq a
  refine ⟨isFrameIsometry_iff_dotInt.2 fun a x ↦ ?_, fun a ↦ ?_, fun a ↦ ?_⟩
  · rw [← AffineSignedPerm.right_smul_eq_signedPerm, SemidirectProduct.inv_right]
    exact hlin a x
  · rw [AffineSignedPerm.translationPart_inv]
    have hneg : dotInt (n a) (-(g.right⁻¹ • AffineSignedPerm.translationPart g)) =
        -(ε a * dotInt (n a) (AffineSignedPerm.translationPart g)) := by
      have := hlin a (AffineSignedPerm.translationPart g)
      simp only [dotInt, Pi.neg_apply, mul_neg, sum_neg_distrib] at this ⊢
      rw [this]
    rw [hneg]
    have e := h.height a
    linear_combination (-(ε a : ℤ)) * e + A a * hsq a
  · obtain ⟨r, hr⟩ := h.even a
    exact ⟨-(ε a * r), by rw [hr]; ring⟩

end CubicalCochain

namespace AffineSignedPerm

variable {ι α : Type*} [LinearOrder ι] [Fintype ι]

/-- **The wall group of the cell structure** with frame `n`, doubled origins `A` and doubled width
`W`, as a subgroup of the affine signed permutations: the elements whose directions, signs and
translation form a wall element. -/
def wallGroup (n : α → ι → ℤ) (A : α → ℤ) (W : ℤ) : Subgroup (AffineSignedPerm ι) where
  carrier := {g | ∃ ε lam, IsWallElement n A W (dirs g) (signs g) (translationPart g) ε lam}
  one_mem' := ⟨1, 0, isWallElement_refl n A W⟩
  mul_mem' := by
    rintro g h ⟨ε, lam, hg⟩ ⟨ε', lam', hh⟩
    have := hg.comp hh
    rw [← dirs_mul, show (fun i ↦ signs h i * signs g (dirs h i)) = signs (g * h) from
      (signs_mul g h).symm, ← translationPart_mul'] at this
    exact ⟨_, _, this⟩
  inv_mem' := by
    rintro g ⟨ε, lam, hg⟩
    exact ⟨_, _, hg.inv⟩

theorem mem_wallGroup_iff {n : α → ι → ℤ} {A : α → ℤ} {W : ℤ} {g : AffineSignedPerm ι} :
    g ∈ wallGroup n A W ↔
      ∃ ε lam, IsWallElement n A W (dirs g) (signs g) (translationPart g) ε lam :=
  Iff.rfl

theorem ofIsometry_mem_wallGroup {n : α → ι → ℤ} {A : α → ℤ} {W : ℤ} {σ : ι ≃ ι}
    {s : ι → ℤˣ} {v : ι → ℤ} {ε : α → ℤˣ} {lam : α → ℤ}
    (h : IsWallElement n A W σ s v ε lam) : ofIsometry σ s v ∈ wallGroup n A W :=
  ⟨ε, lam, by simpa using h⟩

/-- **Elements of the wall group carry open cells to open cells.** -/
theorem exists_mapsTo_cellEquiv_frameCell {n : α → ι → ℤ} {A : α → ℤ} {W : ℤ}
    {g : AffineSignedPerm ι} (hg : g ∈ wallGroup n A W) (κ : α → ℤ) (k : ℕ) :
    ∃ κ', Set.MapsTo (cellEquiv g k) (frameCell n A W κ k) (frameCell n A W κ' k) := by
  obtain ⟨ε, lam, h⟩ := hg
  exact ⟨_, h.mapsTo_frameCell κ k⟩

/-- **The wall group acts simply transitively on the open cells**, for a frame separating points:
two of its elements carrying a cell into the same open cell are equal. -/
theorem eq_of_mem_wallGroup {n : α → ι → ℤ} {A : α → ℤ} {W : ℤ}
    (hsep : ∀ x y : ι → ℤ, (∀ a, dotInt (n a) x = dotInt (n a) y) → x = y) (hW : 0 < W)
    {g g' : AffineSignedPerm ι} (hg : g ∈ wallGroup n A W) (hg' : g' ∈ wallGroup n A W)
    {κ₀ κ : α → ℤ} {k : ℕ} {c : CubicalCell (ι → ℤ) ι k} (hc : c ∈ frameCell n A W κ₀ k)
    (h₁ : cellEquiv g k c ∈ frameCell n A W κ k) (h₂ : cellEquiv g' k c ∈ frameCell n A W κ k) :
    g = g' := by
  obtain ⟨ε, lam, hg⟩ := hg
  obtain ⟨ε', lam', hg'⟩ := hg'
  obtain ⟨hσ, hs, hv⟩ := hg.eq_of_mem_frameCell hsep hW hg' hc h₁ h₂
  rw [← ofIsometry_dirs_signs g, ← ofIsometry_dirs_signs g', hσ, hs, hv]

/-- **The coordinate subgroup** `W_c`: the affine signed permutations with trivial permutation,
generated by the reflections in the coordinate planes. -/
def coordSubgroup (ι : Type*) : Subgroup (AffineSignedPerm ι) where
  carrier := {g | dirs g = Equiv.refl ι}
  one_mem' := rfl
  mul_mem' := by
    intro g h hg hh
    simp only [Set.mem_ofPred_eq] at hg hh ⊢
    rw [dirs_mul, hg, hh]
    rfl
  inv_mem' := by
    intro g hg
    simp only [Set.mem_ofPred_eq] at hg ⊢
    rw [dirs_inv, hg]
    rfl

omit [LinearOrder ι] [Fintype ι] in
theorem mem_coordSubgroup {g : AffineSignedPerm ι} : g ∈ coordSubgroup ι ↔ dirs g = Equiv.refl ι :=
  Iff.rfl

/-- **The coordinate wall groups lie in `W_c`**: a frame isometry of the coordinate frame does not
permute the coordinates. -/
theorem wallGroup_coordFrame_le_coordSubgroup (A : ι → ℤ) (W : ℤ) :
    wallGroup coordFrame A W ≤ coordSubgroup ι := by
  rintro g ⟨ε, lam, h⟩
  refine Equiv.ext fun i ↦ ?_
  by_contra hne
  have := h.isFrameIsometry (dirs g i) i
  have hne' : i ≠ dirs g i := fun h' ↦ hne h'.symm
  simp [coordFrame, hne'] at this

end AffineSignedPerm
