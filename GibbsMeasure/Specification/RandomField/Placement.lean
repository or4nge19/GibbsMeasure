/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Specification.RandomField.FrameTorus

/-!
# Real cells, boxes, embeddings and placements

The real geometry behind the bounded elements of [M] Definition 6.16: the open cells of a cell
structure as subsets of `ℝⁱ` (`realCell`), closed cubes (`cube`), the closed cubes of the lattice
cells (`cellSet`), embedding of a set in a period lattice ([M] Definition 2.13: the translates of
its unit enlargement are pairwise disjoint, `Embeds`), and **placements** of a box in a torus
([M] Definition 6.16, `IsPlacement`): finitely many elements of the coordinate group `W_c` whose
images of the box embed disjointly and leave a free column in every direction.

## Main results

* `realDot_smul`, `IsWallElement.mapsTo_realCell`: wall elements carry real open cells to real open
  cells; `add_mem_realCell` (cutting), `disjoint_realCell`.
* `smul_cube_subset`: the image of a cube under an affine signed permutation is the cube about the
  image of its centre; `cube_subset_realCell_coordFrame`.
* `embeds_cube`: a cube embeds when every nonzero period has a coordinate longer than its enlarged
  diameter.
* `exists_freeColumn`: **[M] Lemma 6.17 (b)**: sets lying in open cells of a coordinate cell
  structure with half-integer walls that cuts the torus leave a free column in every direction.
* `isPlacement_of_torusWallGroup`: **the coordinate fold of a box is a placement**: if a cube lies
  in an open cell of a coordinate cell structure carried by a coordinate torus whose nonzero
  periods are longer than the enlarged cube, the images of the cube under representatives of the
  wall group modulo the periods form a placement.

## References

* [M] the lattice field-strength Osterwalder–Schrader manuscript of the paper host: Definitions
  2.13 and 6.16, Lemma 6.17, Lemma 10.3.
-/

@[expose] public section

open Finset Function Set CubicalCochain AffineSignedPerm
open scoped Pointwise

namespace CubicalCochain

section Real

variable {ι α : Type*} [Fintype ι]

/-- The real height `w · x` of a point of `ℝⁱ`. -/
def realDot (w : ι → ℤ) (x : ι → ℝ) : ℝ := ∑ i, (w i : ℝ) * x i

/-- The lattice point `v` as a point of `ℝⁱ`. -/
def intVec (v : ι → ℤ) : ι → ℝ := fun i ↦ (v i : ℝ)

theorem realDot_add (w : ι → ℤ) (x y : ι → ℝ) :
    realDot w (x + y) = realDot w x + realDot w y := by
  simp only [realDot, Pi.add_apply, mul_add, sum_add_distrib]

theorem realDot_intVec (w v : ι → ℤ) : realDot w (intVec v) = dotInt w v := by
  simp [realDot, intVec, dotInt]

/-- **The real open cell `κ`** of the cell structure with frame `n`, doubled origins `A` and
doubled width `W`. -/
def realCell (n : α → ι → ℤ) (A : α → ℤ) (W : ℤ) (κ : α → ℤ) : Set (ι → ℝ) :=
  {x | ∀ a, ((A a + W * κ a : ℤ) : ℝ) < 2 * realDot (n a) x ∧
    2 * realDot (n a) x < ((A a + W * (κ a + 1) : ℤ) : ℝ)}

variable {n : α → ι → ℤ} {A : α → ℤ} {W : ℤ}

/-- Distinct real open cells are disjoint. -/
theorem disjoint_realCell (hW : 0 < W) {κ κ' : α → ℤ} (h : κ ≠ κ') :
    Disjoint (realCell n A W κ) (realCell n A W κ') := by
  obtain ⟨a, ha⟩ := Function.ne_iff.1 h
  refine Set.disjoint_left.2 fun x hx hx' ↦ ?_
  have h1 := hx a
  have h2 := hx' a
  push_cast at h1 h2
  have hW' : (0 : ℝ) < W := by exact_mod_cast hW
  rcases lt_or_gt_of_ne ha with hlt | hlt
  · have : (κ a : ℝ) + 1 ≤ κ' a := by exact_mod_cast hlt
    nlinarith
  · have : (κ' a : ℝ) + 1 ≤ κ a := by exact_mod_cast hlt
    nlinarith

/-- **Cutting**: translating by a lattice vector whose doubled heights are `W j` moves the open
cell `κ` to the open cell `κ + j`. -/
theorem add_mem_realCell {κ : α → ℤ} {x : ι → ℝ} (hx : x ∈ realCell n A W κ) {γ : ι → ℤ}
    {j : α → ℤ} (hγ : ∀ a, 2 * dotInt (n a) γ = W * j a) :
    x + intVec γ ∈ realCell n A W (κ + j) := by
  intro a
  have h1 := hx a
  have h2 : (2 * dotInt (n a) γ : ℝ) = W * j a := by exact_mod_cast hγ a
  rw [realDot_add, realDot_intVec]
  simp only [Pi.add_apply]
  push_cast at h1 ⊢
  constructor <;> linarith [h1.1, h1.2]

/-- The real height of the image of a point under an affine signed permutation. -/
theorem realDot_smul (g : AffineSignedPerm ι) (w : ι → ℤ) (x : ι → ℝ) :
    realDot w (g • x) = realDot (fun i ↦ w (dirs g i) * signs g i) x +
      dotInt w (translationPart g) := by
  have h2 : ∑ i, (w i : ℝ) * (g.right • x) i = realDot (fun i ↦ w (dirs g i) * signs g i) x := by
    simp only [SignedPerm.smul_apply, Units.smul_def, zsmul_eq_mul, realDot]
    refine Fintype.sum_equiv (dirs g).symm _ _ fun i ↦ ?_
    simp only [dirs, signs, SignedPerm.dirs, SignedPerm.signs, Equiv.Perm.inv_def,
      Equiv.apply_symm_apply]
    push_cast
    ring
  rw [← h2]
  simp only [realDot, AffineSignedPerm.smul_apply, mul_add, sum_add_distrib, dotInt]
  push_cast
  ring

variable [LinearOrder ι]

omit [LinearOrder ι] in
/-- **Wall elements carry real open cells to real open cells.** -/
theorem IsWallElement.mapsTo_realCell {g : AffineSignedPerm ι} {ε : α → ℤˣ} {lam : α → ℤ}
    (h : IsWallElement n A W (dirs g) (signs g) (translationPart g) ε lam) (κ : α → ℤ) :
    MapsTo (g • ·) (realCell n A W κ) (realCell n A W fun a ↦ layerImage (ε a) (lam a) (κ a)) := by
  intro x hx a
  have hfr : (fun i ↦ n a (dirs g i) * signs g i) = fun i ↦ ε a * n a i :=
    funext (h.isFrameIsometry a)
  have hd : realDot (n a) (g • x) = ε a * realDot (n a) x + dotInt (n a) (translationPart g) := by
    rw [realDot_smul, hfr]
    simp only [realDot, mul_sum]
    push_cast
    congr 1
    exact sum_congr rfl fun i _ ↦ by ring
  have hv : (2 * dotInt (n a) (translationPart g) : ℝ) = W * lam a + (1 - ε a) * A a := by
    exact_mod_cast h.height a
  have h1 := hx a
  push_cast at h1
  dsimp only
  rw [hd]
  rcases Int.units_eq_one_or (ε a) with he | he
  · rw [he] at hv
    rw [he, layerImage_one]
    simp only [Units.val_one, Int.cast_one, sub_self, zero_mul, add_zero, one_mul] at hv ⊢
    push_cast
    constructor <;> linarith [h1.1, h1.2]
  · rw [he] at hv
    rw [he, layerImage_neg_one]
    simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one] at hv ⊢
    push_cast
    constructor <;> linarith [h1.1, h1.2]

end Real

/-! ### Cubes -/

section Cube

variable {ι : Type*} [Fintype ι]

/-- The closed cube of radius `ρ` about `z`. -/
def cube (z : ι → ℝ) (ρ : ℝ) : Set (ι → ℝ) := {x | ∀ i, |x i - z i| ≤ ρ}

omit [Fintype ι] in
/-- **The image of a cube is the cube about the image of the centre**, an affine signed permutation
being an isometry of the supremum norm. -/
theorem smul_cube_subset (g : AffineSignedPerm ι) (z : ι → ℝ) (ρ : ℝ) :
    g • cube z ρ ⊆ cube (g • z) ρ := by
  rintro _ ⟨x, hx, rfl⟩ i
  simp only [AffineSignedPerm.smul_apply, SignedPerm.smul_apply, Units.smul_def, zsmul_eq_mul]
  rw [add_sub_add_left_eq_sub, ← mul_sub, abs_mul]
  rcases Int.units_eq_one_or (g.right.left i) with h | h <;>
    simp only [h, Units.val_one, Units.val_neg, Int.cast_one, Int.cast_neg, abs_one, abs_neg,
      one_mul] <;>
    exact hx _

theorem cube_subset_realCell_coordFrame [LinearOrder ι] {z : ι → ℝ} {ρ : ℝ} {o κ : ι → ℤ}
    {P : ℤ} (h : ∀ μ, ((o μ + P * κ μ : ℤ) : ℝ) < 2 * (z μ - ρ) ∧
      2 * (z μ + ρ) < ((o μ + P * (κ μ + 1) : ℤ) : ℝ)) :
    cube z ρ ⊆ realCell coordFrame o P κ := by
  intro x hx μ
  have hd : realDot (coordFrame μ) x = x μ := by
    simp [realDot, coordFrame, Pi.single_apply]
  rw [hd]
  have := abs_le.1 (hx μ)
  constructor <;> linarith [(h μ).1, (h μ).2, this.1, this.2]

end Cube

/-! ### Embeddings -/

section Embeds

variable {ι : Type*} [Fintype ι]

/-- **A set embeds in a period lattice** ([M] Definition 2.13): the translates of its unit
enlargement `S + [-1, 1]ⁱ` by the nonzero periods are disjoint from it. -/
def Embeds (Γ : AddSubgroup (ι → ℤ)) (S : Set (ι → ℝ)) : Prop :=
  ∀ γ ∈ Γ, γ ≠ 0 → Disjoint (S + cube 0 1) ((· + intVec γ) '' (S + cube 0 1))

omit [Fintype ι] in
theorem Embeds.mono {Γ : AddSubgroup (ι → ℤ)} {S S' : Set (ι → ℝ)} (h : Embeds Γ S')
    (hS : S ⊆ S') : Embeds Γ S := fun γ hγ h0 ↦
  (h γ hγ h0).mono (Set.add_subset_add_right hS) (Set.image_mono (Set.add_subset_add_right hS))

omit [Fintype ι] in
/-- **A cube embeds** when every nonzero period has a coordinate longer than the diameter of the
enlarged cube. -/
theorem embeds_cube {Γ : AddSubgroup (ι → ℤ)} {z : ι → ℝ} {ρ : ℝ}
    (h : ∀ γ ∈ Γ, γ ≠ 0 → ∃ i, 2 * ρ + 2 < |(γ i : ℝ)|) : Embeds Γ (cube z ρ) := by
  intro γ hγ h0
  obtain ⟨i, hi⟩ := h γ hγ h0
  have hmem : ∀ x ∈ cube z ρ + cube 0 1, |x i - z i| ≤ ρ + 1 := by
    rintro _ ⟨a, ha, b, hb, rfl⟩
    have h1 := ha i
    have h2 := hb i
    simp only [Pi.zero_apply, sub_zero] at h2
    calc |(a + b) i - z i| = |(a i - z i) + b i| := by simp only [Pi.add_apply]; ring_nf
      _ ≤ |a i - z i| + |b i| := abs_add_le _ _
      _ ≤ ρ + 1 := add_le_add h1 h2
  refine Set.disjoint_left.2 fun x hx hx' ↦ ?_
  obtain ⟨x', hx'm, rfl⟩ := hx'
  have e1 := hmem _ hx
  have e2 := hmem _ hx'm
  simp only [Pi.add_apply, intVec] at e1
  have : |(γ i : ℝ)| ≤ 2 * ρ + 2 := by
    calc |(γ i : ℝ)| = |(x' i + γ i - z i) - (x' i - z i)| := by ring_nf
      _ ≤ |x' i + γ i - z i| + |x' i - z i| := abs_sub _ _
      _ ≤ 2 * ρ + 2 := by linarith
  linarith

end Embeds

/-! ### Placements -/

section Placement

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The closed cube of a lattice cell. -/
def cellSet {k : ℕ} (c : CubicalCell (ι → ℤ) ι k) : Set (ι → ℝ) :=
  {x | ∀ i, (i ∈ (c.dirs : Finset ι) → (c.site i : ℝ) ≤ x i ∧ x i ≤ c.site i + 1) ∧
    (i ∉ (c.dirs : Finset ι) → x i = c.site i)}

/-- **A placement of a box `B` in a torus with periods `Γ`** ([M] Definition 6.16): a nonempty
finite family of elements of the coordinate group `W_c` whose images of `B` embed disjointly in
`Γ` (each embeds, and all their period translates are pairwise disjoint), with a **free column** in
every direction: a plaquette orthogonal to `e_μ` none of whose translates along `e_μ` lies in a
period translate of an image. -/
structure IsPlacement (Γ : AddSubgroup (ι → ℤ)) (B : Set (ι → ℝ)) {κ : Type*}
    (g : κ → AffineSignedPerm ι) : Prop where
  nonempty : Nonempty κ
  finite : Finite κ
  mem_coordSubgroup : ∀ j, g j ∈ coordSubgroup ι
  embeds : ∀ j, Embeds Γ (g j • B)
  disjoint : ∀ j j', ∀ γ ∈ Γ, (j ≠ j' ∨ γ ≠ 0) →
    Disjoint ((· + intVec γ) '' (g j • B)) (g j' • B)
  freeColumn : ∀ μ, ∃ σ : CubicalCell (ι → ℤ) ι 2, μ ∉ (σ.dirs : Finset ι) ∧
    ∀ j, ∀ γ ∈ Γ, ∀ t : ℤ,
      ¬ cellSet ⟨σ.site + t • Pi.single μ 1, σ.dirs⟩ ⊆ (· + intVec γ) '' (g j • B)

end Placement

section FreeColumn

/-- **[M] Lemma 6.17 (b), free columns.** Let a coordinate cell structure of `ℝ³` have half-integer
walls (odd doubled origins `o`) and doubled width `2 L`, and let it cut the torus (`L` divides the
coordinates of every period). Sets lying in its open cells leave a free column in every direction:
for each `μ` there is a plaquette orthogonal to `e_μ` none of whose translates along `e_μ` lies in a
period translate of one of the sets. -/
theorem exists_freeColumn {Γ : AddSubgroup (Fin 3 → ℤ)} {o : Fin 3 → ℤ} (ho : ∀ μ, Odd (o μ))
    {L : ℤ} (hL : 0 < L) (hcut : ∀ γ ∈ Γ, ∀ μ, L ∣ γ μ) {κ : Type*} {S : κ → Set (Fin 3 → ℝ)}
    (hS : ∀ j, ∃ K, S j ⊆ realCell coordFrame o (2 * L) K) (μ : Fin 3) :
    ∃ σ : CubicalCell (Fin 3 → ℤ) (Fin 3) 2, μ ∉ (σ.dirs : Finset (Fin 3)) ∧
      ∀ j, ∀ γ ∈ Γ, ∀ t : ℤ,
        ¬ cellSet ⟨σ.site + t • Pi.single μ 1, σ.dirs⟩ ⊆ (· + intVec γ) '' S j := by
  set ν : Fin 3 := μ + 1
  set ρ : Fin 3 := μ + 2
  have hνμ : ν ≠ μ := by fin_cases μ <;> decide
  have hρμ : ρ ≠ μ := by fin_cases μ <;> decide
  have hνρ : ν ≠ ρ := by fin_cases μ <;> decide
  obtain ⟨w, hw⟩ := ho ν
  refine ⟨⟨Pi.single ν w, Set.powersetCard.ofCard (s := {ν, ρ}) (card_pair hνρ)⟩, ?_,
    fun j γ hγ t hsub ↦ ?_⟩
  · simp [Set.powersetCard.val_ofCard, hνμ.symm, hρμ.symm]
  -- the point of the column on the wall `x_ν = o_ν / 2`
  set x : Fin 3 → ℝ := fun i ↦ if i = ν then (o ν : ℝ) / 2 else
    ((Pi.single ν w + t • Pi.single μ 1 : Fin 3 → ℤ) i : ℝ)
  have hx : x ∈ cellSet (⟨Pi.single ν w + t • Pi.single μ 1,
      Set.powersetCard.ofCard (s := {ν, ρ}) (card_pair hνρ)⟩ : CubicalCell _ _ 2) := by
    intro i
    simp only [Set.powersetCard.val_ofCard, Finset.mem_insert, Finset.mem_singleton]
    refine ⟨fun hi ↦ ?_, fun hi ↦ ?_⟩
    · rcases hi with rfl | rfl
      · simp only [x, ite_eq_left rfl, Pi.add_apply, Pi.smul_apply, Pi.single_eq_same,
          Pi.single_eq_of_ne hνμ, smul_zero, add_zero]
        rw [hw]
        push_cast
        constructor <;> linarith
      · simp only [x, ite_eq_right hνρ.symm]
        constructor <;> simp
    · push Not at hi
      simp only [x, ite_eq_right hi.1]
  obtain ⟨x', hx', hxx⟩ := hsub hx
  obtain ⟨K, hK⟩ := hS j
  have hcell := hK hx' ν
  have hd : realDot (coordFrame ν) x' = x' ν := by
    simp [realDot, coordFrame, Pi.single_apply]
  rw [hd] at hcell
  have hxν : x' ν + γ ν = (o ν : ℝ) / 2 := by
    have := congrFun hxx ν
    simp only [Pi.add_apply, intVec, x, ite_eq_left rfl] at this
    exact this
  obtain ⟨z, hz⟩ := hcut γ hγ ν
  have h1 := hcell.1
  have h2 := hcell.2
  push_cast at h1 h2
  have hγν : (γ ν : ℝ) = L * z := by exact_mod_cast hz
  have hL' : (0 : ℝ) < L := by exact_mod_cast hL
  have e1 : (2 * L * K ν : ℝ) < 2 * L * (-z) := by nlinarith
  have e2 : (2 * L * (-z) : ℝ) < 2 * L * (K ν + 1) := by nlinarith
  have i1 : K ν < -z := by
    have : (K ν : ℝ) < -z := lt_of_mul_lt_mul_left e1 (by positivity)
    exact_mod_cast this
  have i2 : -z < K ν + 1 := by
    have : (-z : ℝ) < K ν + 1 := lt_of_mul_lt_mul_left e2 (by positivity)
    exact_mod_cast this
  omega

end FreeColumn

/-- The coordinate torus with height periods `p` is rectangular: it contains `p a • e_a`. -/
theorem exists_gen_coordFrame {ι : Type*} [LinearOrder ι] [Fintype ι] (p : ι → ℤ) (a : ι) :
    ∃ γ ∈ frameLattice coordFrame p, ∀ b, dotInt (coordFrame b) γ = if b = a then p a else 0 := by
  refine ⟨Pi.single a (p a), fun b ↦ ?_, fun b ↦ ?_⟩
  · rw [dotInt_coordFrame]
    by_cases h : b = a
    · subst h
      simp
    · simp [h]
  · rw [dotInt_coordFrame, Pi.single_apply]

/-! ### The coordinate fold of a box is a placement -/

section CoordinateFold

variable {o : Fin 3 → ℤ} {L : ℤ} {p : Fin 3 → ℤ} {c : Fin 3 → ℕ}

/-- **The coordinate fold of a cube is a placement** ([M] Lemma 10.3): let the coordinate cell
structure with odd doubled origins `o` and doubled width `2 L` be carried by the coordinate torus
with height periods `p a = 2 L c a`, let the nonzero periods have a coordinate longer than the
enlarged cube, and let the cube lie in an open cell. Then the images of the cube under any
representatives of the wall group modulo the periods form a placement. -/
theorem isPlacement_of_torusWallGroup (ho : ∀ μ, Odd (o μ)) (hL : 0 < L)
    (hp : ∀ a, p a = 2 * L * c a) (hc : ∀ a, 0 < c a) {z : Fin 3 → ℝ} {ρ : ℝ}
    (hsys : ∀ γ ∈ frameLattice coordFrame p, γ ≠ 0 → ∃ i, 2 * ρ + 2 < |(γ i : ℝ)|)
    {κ₀ : Fin 3 → ℤ} (hbox : cube z ρ ⊆ realCell coordFrame o (2 * L) κ₀)
    (rep : torusWallGroup coordFrame o (2 * L) p → wallGroup coordFrame o (2 * L))
    (hrep : ∀ q, (QuotientGroup.mk (rep q) : torusWallGroup coordFrame o (2 * L) p) = q) :
    IsPlacement (frameLattice coordFrame p) (cube z ρ) fun q ↦ (rep q).1 := by
  have hW : (0 : ℤ) < 2 * L := by positivity
  have hp' : ∀ a, p a = 2 * L * (c a : ℤ) := hp
  have : ∀ a, NeZero (2 * c a) := fun a ↦ ⟨by have := hc a; omega⟩
  have hfin : Finite (torusWallGroup coordFrame o (2 * L) p) :=
    Finite.of_equiv _ (torusCellEquiv coordFrame_separates
      (fun a ↦ ⟨a, by simp [coordFrame]⟩) hW hc hp' (exists_gen_coordFrame p)
      fun ε lam hlam ↦ by
        obtain ⟨v, hv⟩ := exists_isWallElement_coordFrame o (2 * L) ε hlam
        exact ⟨ofIsometry _ _ v, by simpa using hv⟩).symm
  -- every image of the cube lies in an open coordinate cell
  have himg : ∀ q, ∃ K, (rep q).1 • cube z ρ ⊆ realCell coordFrame o (2 * L) K := fun q ↦ by
    obtain ⟨ε, lam, h⟩ := (rep q).2
    exact ⟨_, fun _ ⟨x, hx, hxe⟩ ↦ hxe ▸ h.mapsTo_realCell κ₀ (hbox hx)⟩
  have hcut : ∀ γ ∈ frameLattice coordFrame p, ∀ μ, L ∣ γ μ := fun γ hγ μ ↦ by
    have := hγ μ
    rw [dotInt_coordFrame, hp μ] at this
    exact dvd_trans ⟨2 * c μ, by ring⟩ this
  refine ⟨⟨1⟩, hfin, fun q ↦ wallGroup_coordFrame_le_coordSubgroup o (2 * L) (rep q).2,
    fun q ↦ (embeds_cube hsys).mono (smul_cube_subset _ _ _), fun j j' γ hγ hne ↦ ?_,
    fun μ ↦ exists_freeColumn ho hL hcut himg μ⟩
  -- distinct images and period translates lie in distinct open cells
  obtain ⟨ε, lam, h⟩ := (rep j).2
  obtain ⟨ε', lam', h'⟩ := (rep j').2
  choose s₀ hs₀ using fun a ↦ hγ a
  have hs : ∀ a, dotInt (coordFrame a) γ = 2 * L * (c a * s₀ a) := fun a ↦ by
    rw [hs₀ a, hp a]; ring
  have htr := (isWallElement_translate (A := o) (W := 2 * L) hs).comp h
  set K := fun a ↦ layerImage (ε a) (lam a) (κ₀ a)
  set K' := fun a ↦ layerImage (ε' a) (lam' a) (κ₀ a)
  have hsub : (· + intVec γ) '' ((rep j).1 • cube z ρ) ⊆
      realCell coordFrame o (2 * L) (K + fun a ↦ 2 * (c a * s₀ a)) := by
    rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    exact add_mem_realCell (h.mapsTo_realCell κ₀ (hbox hx)) fun a ↦ by rw [hs a]; ring
  have hsub' : (rep j').1 • cube z ρ ⊆ realCell coordFrame o (2 * L) K' :=
    fun _ ⟨x, hx, hxe⟩ ↦ hxe ▸ h'.mapsTo_realCell κ₀ (hbox hx)
  refine (disjoint_realCell hW ?_).mono hsub hsub'
  intro hKK
  -- the translated element and the other representative agree on the cell `κ₀`
  have e1 : (dirs (rep j).1).trans (Equiv.refl (Fin 3)) = dirs (translation γ * (rep j).1) := by
    rw [dirs_mul]
    rfl
  have e2 : (fun i ↦ signs (rep j).1 i * (1 : Fin 3 → ℤˣ) (dirs (rep j).1 i)) =
      signs (translation γ * (rep j).1) := by
    rw [signs_mul, signs_translation]
  have e3 : signedPerm (Equiv.refl (Fin 3)) 1 (translationPart (rep j).1) + γ =
      translationPart (translation γ * (rep j).1) := by
    rw [translationPart_mul', dirs_translation, signs_translation, translationPart_translation]
  rw [e1, e2, e3] at htr
  obtain ⟨hσ, hsg, hv⟩ := htr.eq_of_layerImage_eq coordFrame_separates h' κ₀ fun a ↦ by
    have := congrFun hKK a
    simp only [Pi.add_apply, K, K'] at this
    simp only [Pi.mul_apply, one_mul, Pi.one_apply, Units.val_one]
    rw [layerImage_add_two_mul, this]
  have heq : translation γ * (rep j).1 = (rep j').1 := by
    rw [← ofIsometry_dirs_signs (translation γ * (rep j).1), ← ofIsometry_dirs_signs (rep j').1,
      hσ, hsg, hv]
  -- hence the two representatives have the same class, and the translation is trivial
  have hjj : j = j' := by
    rw [← hrep j, ← hrep j']
    refine QuotientGroup.eq.2 ?_
    rw [Subgroup.mem_subgroupOf, Subgroup.coe_mul, Subgroup.coe_inv, ← heq, ← mul_assoc,
      mul_translation, mul_assoc, inv_mul_cancel, mul_one]
    exact translation_mem_periodSubgroup (smul_mem_frameLattice (rep j)⁻¹.2 hγ)
  subst hjj
  have hγ0 : γ = 0 := by
    have := congrArg translationPart heq
    rw [translationPart_mul, translationPart_translation, translation_right, one_smul] at this
    simpa using this
  rcases hne with hne | hne
  · exact hne rfl
  · exact hne hγ0

end CoordinateFold

end CubicalCochain
