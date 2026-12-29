/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.CoordinateChessboard
public import GibbsMeasure.Model.AbelianGauge.DiagonalTorusChessboard

/-!
# The slab mirrors of the diagonal frame conjugate the functional of slab-local products

On a torus `ℤⁿ⁺¹ ⧸ Γ` with the diagonal seam background `τ₀ · diagCoordSeam` (`τ₀` invariant under
the reflection `Θ` in the wall `ℓ = x_τ - x_σ = 0` and under the translation `T` by one slab of
width `2g`), the mirrors of the open slabs conjugate the chamber functional of a product of even
insertions local in the open slabs: `Z[M ∏ᵢ yᵢ] = conj Z[∏ᵢ yᵢ]` for `M = T^{-k₁} Θ T^{-k₂}` (the
walls `ℓ ∈ 2gℤ` and the mid-planes `ℓ ∈ g + 2gℤ`) — [QED3] `eq:reg-reflected-functional`
(QED3.tex 31a47c5 L1164–1167, `ChamberSplit.chamberFunctional_reflectFun`) with the moved seam.
This is the diagonal analogue of `chamberFunctional_cubicBackground_reflectFun_prod` (coordinate
mirrors of `∏ᵢ ℤ/mᵢ`): the reflected background is the background times the gauge of a constant
sign on each open slab (`MirrorHeight.reflectLinkField_seam`,
`MirrorHeight.diagCoordSeam_eq_seam_mul_diagLevelGauge`), and a constant sign fixes the even
insertions of a slab (`IsLocalIns.gaugeAut_eq_self`).

The same holds at the coordinate link mirrors `x_μ ∈ gℤ - 1/2` (`axisLinkOf`, the seam
`MirrorHeight.axisCoordSeam_eq_linkSeam_mul_axisLevelGauge`, a trivial level gauge), and on the
diagonal torus `D(a, b, c)` with the antiperiodic background in the three directions of its frame:
`ℓ₋`, `ℓ₊` (the direction `ℓ₋` of `D(b, a, c)` read through the quarter turn) and `x₂` at link
planes. The mid-plane mirror `T^{-(j+1)} Θ T^j` of the slab `j` is, by the definition of
`MeasureTheory.GibbsMeasure.slabMove`, the slab move `slabMove N T Θ j j` of an odd base layer
`j`; on the frame of `D(a, b, 2m)` it conjugates `Z` of cell-local products
(`chamberFunctional_diagTorus_slabMove_self_prod`). The source's copies `G ↦ G^{[κ']}` between the
slabs of one direction (QED3.tex 31a47c5 L2025–2030) are `MeasureTheory.GibbsMeasure.slabCopy`
(translation between slabs of one parity, wall reflection otherwise; the coordinate copies
`chamberCellCopy` are an instance, `chamberCellCopy_eq_slabCopy`), and a slab move is the copy after
the mid-plane mirror of its base layer (`slabMove_eq_slabCopy_mul`). Reindexing a layer by the
mid-plane reflection `i ↦ 2j - i` (`slabMove_eq_slabMove_self_mul_slabCopy`), the layer product of
the slab moves is the mirror of the layer product of the copies
(`prod_layerMove_slabMove_eq_slabMove_self`), so on `D(a, b, 2m)` the one-direction estimates hold
with the copies, and the chessboard estimate of `D(a, b, 2m)` holds with the source's fold
(`norm_chamberFunctional_diagTorus_pow_le_prod_slabCopy`). The fold has a nonnegative partition
function (`chamberFunctional_diagTorus_prod_cellMove_slabCopy_nonneg`): it is one layer in the
direction `x₂` of a folded array, whose product is the slab fold `Θ X · X`
(`MeasureTheory.GibbsMeasure.slabFold_eq_reflect_mul`), nonnegative by reflection positivity at the
link mirror (`ChamberMirror.chamberFunctional_reflectAut_mul_nonneg`); so the estimate holds with
the source's seminorms `Z_D[Fold G]^{1/N}` (`norm_chamberFunctional_diagTorus_le_prod_slabCopy`).
The frame moves of the directions `ℓ₋` and `x₂` commute on the even insertions (reflections with
commuting maps and linear parts, `LatticeReflection.reflectAut_mul_reflectAut_comm` through
`reflect_comm`; a reflection and a translation it fixes), so their copies
commute (`commute_slabCopy_diagTorusFrame_zero_two`). The translation `T₊` of the direction `ℓ₊`
is the translation by `-g e₊` of `D(a, b, c)` (`antidiagShiftAut`, native; its quarter-turn reading
is `antidiagShiftAut_eq_mulAutConj`), so it commutes with the translations and the reflections of
`ℓ₋` and `x₂` (`commute_diagTorusFrameShift_one`, `commute_diagTorusFrameShift_one_reflect`). Once
the moves of different directions commute, `cellMove` composes them in every order of the directions
(`MeasureTheory.GibbsMeasure.foldl_perm_eq_cellMove_of_commute`); the copies do not depend on the
representatives of the slabs (`slabCopy_add_two_mul_left`, `slabCopy_add_two_mul_right`, QED3.tex
31a47c5 L2045–2046). The reflection `Θ₊` of `ℓ₊` is the reflection of the insertions of the
antidiagonal mirror (`antidiagReflectAut`, native; its quarter-turn reading is
`antidiagReflectAut_eq_mulAutConj`); its linear part fixes `e₋` and `e₂`, its map and linear part
commute with those of the mirrors of `ℓ₋` and `x₂`, and its normal `e₊` is orthogonal to theirs, so
it commutes with the moves of `ℓ₋` and `x₂` (`commute_diagTorusFrameReflect_one_shift`,
`commute_diagTorusFrameReflect_one_reflect`). Hence the copies of different directions commute
(`commute_slabCopy_diagTorusFrame`) and the fold does not depend on the order of the directions
(`foldl_perm_slabCopy_diagTorusFrame_eq_cellMove`, L2025–2030).

## Main results

* `MeasureTheory.GibbsMeasure.slabCopy`, `MeasureTheory.GibbsMeasure.slabMove_eq_slabCopy_mul`: the
  source's copies in one direction, and the slab moves through them.
* `AffineSignedPerm.chamberFunctional_diagReflectAut_prod`: the wall `ℓ = 0`.
* `AffineSignedPerm.chamberFunctional_diagShiftAut_inv_pow_prod`: the translations by whole slabs
  keep the functional of slab-local products.
* `AffineSignedPerm.chamberFunctional_diagSlabMirror_prod`: every mirror `T^{-k₁} Θ T^{-k₂}`;
  `AffineSignedPerm.chamberFunctional_diagMidReflect_prod`: the mid-plane mirror of the slab `j`.
* `AffineSignedPerm.chamberFunctional_axisLinkSlabMirror_prod`: the link slab mirrors.
* `AbelianGauge.chamberFunctional_diagTorus_diagSlabMirror_prod`, `…_antidiagSlabMirror_prod`,
  `…_axisLinkSlabMirror_prod`: the three directions of the frame of `D(a, b, c)`;
  `AbelianGauge.chamberFunctional_diagTorus_slabMove_self_prod`: the mid-plane mirrors of the frame.
* `AbelianGauge.chamberCellCopy_eq_slabCopy`: the coordinate copies are `slabCopy`.
* `MeasureTheory.GibbsMeasure.slabMove_eq_slabMove_self_mul_slabCopy`,
  `MeasureTheory.GibbsMeasure.prod_layerMove_slabMove_eq_slabMove_self`: the mid-plane reindexing.
* `AbelianGauge.norm_chamberFunctional_diagTorus_pow_le_prod_slabCopy`: the chessboard estimate of
  `D(a, b, 2m)` with the source's copies.
* `AffineSignedPerm.ChamberMirror.chamberFunctional_reflectAut_mul_nonneg`,
  `AffineSignedPerm.chamberFunctional_axisLinkReflectAut_mul_nonneg`: `0 ≤ Z(Θ x · x)` for local
  insertions at a chamber mirror and at a coordinate link mirror.
* `AbelianGauge.chamberFunctional_diagTorus_prod_cellMove_slabCopy_nonneg`: `0 ≤ Z_D[Fold G]`;
  `AbelianGauge.norm_chamberFunctional_diagTorus_le_prod_slabCopy`: the estimate with the source's
  seminorms.
* `AffineSignedPerm.commute_diagReflectAut_axisLinkReflectAut` and the reflection-translation pairs;
  `AbelianGauge.commute_slabCopy_diagTorusFrame_zero_two`: the copies of `ℓ₋` and `x₂` commute.
* `MeasureTheory.GibbsMeasure.slabCopy_add_two_mul_left`, `…_right`: the copies do not depend on
  the representatives of the slabs; `MeasureTheory.GibbsMeasure.foldl_perm_eq_cellMove`,
  `…_of_commute`: commuting moves compose in every order of the directions.
* `AbelianGauge.chamberFunctional_diagTorus_quarterTurn_diagSlabMirror_prod`: the mirrors of `ℓ₊`
  in their quarter-turn reading.
* `AbelianGauge.commute_diagTorusFrameShift_one`,
  `AbelianGauge.commute_diagTorusFrameShift_one_reflect`: the translation of `ℓ₊` commutes with the
  moves of `ℓ₋`, `x₂`.
* `AbelianGauge.norm_chamberFunctional_diagTorus_translate_le_prod_slabCopy`,
  `AbelianGauge.chamberFunctional_diagTorus_translate_prod_cellMove_slabCopy_nonneg`: the estimate
  and the nonnegative folds at the translated offsets `o₋ ≡ o₊ (mod 2)`, `o₃ ∈ 1/2 + ℤ`
  (`chamberFunctional_translate_prod_cellMove_slabCopy`: translation covariance of the folds).
-/

@[expose] public section

noncomputable section

open MeasureTheory CubicalCochain CubicalCell Matrix ExteriorAlgebra AffineSignedPerm

/-! ### The source's copies between the slabs of one direction -/

namespace MeasureTheory.GibbsMeasure

section SlabCopy

variable {G : Type*} [Group G] {T Θ : G}

/-- **The source's copy between two slabs of one direction** ([QED3] QED3.tex 31a47c5
L2025–2030): for the translation `T` down by one slab and the reflection `Θ` in the wall between
the slabs `-1` and `0` (`Θ² = 1`, `Θ T Θ = T⁻¹`), the element of the infinite dihedral group they
generate carrying the slab `j` to the slab `i` — the translation `T^{-i} T^j` if `j + i` is even,
the reflection `T^{-w} Θ T^w` in the wall between the slabs `w - 1` and `w`,
`w = (j + i + 1) / 2`, if it is odd. -/
def slabCopy (T Θ : G) (j i : ℕ) : G :=
  if Even (j + i) then T⁻¹ ^ i * T ^ j else T⁻¹ ^ ((j + i + 1) / 2) * Θ * T ^ ((j + i + 1) / 2)

/-- The reflection moves a power of the translation to the opposite power: `Θ T^b = T^{-b} Θ`. -/
theorem mul_zpow_eq_zpow_neg_mul (hΘ : Θ * Θ = 1) (hΘT : Θ * T * Θ = T⁻¹) (b : ℤ) :
    Θ * T ^ b = T ^ (-b) * Θ := by
  have h1 : SemiconjBy Θ T T⁻¹ := by
    change Θ * T = T⁻¹ * Θ
    calc Θ * T = Θ * T * (Θ * Θ) := by rw [hΘ, mul_one]
      _ = T⁻¹ * Θ := by rw [← mul_assoc, hΘT]
  exact (h1.zpow_right b).eq.trans (by rw [_root_.inv_zpow'])

/-- The normal form of a reflection of the dihedral group: `T^a Θ T^b = T^{a - b} Θ`. -/
theorem zpow_mul_mul_zpow_of_dihedral (hΘ : Θ * Θ = 1) (hΘT : Θ * T * Θ = T⁻¹) (a b : ℤ) :
    T ^ a * Θ * T ^ b = T ^ (a - b) * Θ := by
  rw [mul_assoc, mul_zpow_eq_zpow_neg_mul hΘ hΘT, ← mul_assoc, ← _root_.zpow_add, sub_eq_add_neg]

/-- The product of two reflections of the dihedral group: `(T^a Θ)(T^b Θ) = T^{a - b}`. -/
theorem zpow_mul_mul_zpow_mul_of_dihedral (hΘ : Θ * Θ = 1) (hΘT : Θ * T * Θ = T⁻¹) (a b : ℤ) :
    T ^ a * Θ * (T ^ b * Θ) = T ^ (a - b) := by
  rw [← mul_assoc, zpow_mul_mul_zpow_of_dihedral hΘ hΘT, mul_assoc, hΘ, mul_one]

/-- **The normal form of the source's copies**: `T^{j - i}` between slabs of one parity,
`T^{-(j + i + 1)} Θ` otherwise. -/
theorem slabCopy_eq_zpow (hΘ : Θ * Θ = 1) (hΘT : Θ * T * Θ = T⁻¹) (j i : ℕ) :
    slabCopy T Θ j i =
      if Even (j + i) then T ^ ((j : ℤ) - i) else T ^ (-((j : ℤ) + i + 1)) * Θ := by
  have hn (k : ℕ) : T⁻¹ ^ k = T ^ (-(k : ℤ)) := by
    rw [_root_.zpow_neg, _root_.zpow_natCast, inv_pow]
  have hp (k : ℕ) : T ^ k = T ^ (k : ℤ) := (_root_.zpow_natCast T k).symm
  unfold slabCopy
  split_ifs with h
  · rw [hn, hp, ← _root_.zpow_add, neg_add_eq_sub]
  · have hw : 2 * ((j + i + 1) / 2) = j + i + 1 :=
      Nat.two_mul_div_two_of_even (Nat.even_add_one.2 h)
    rw [hn, hp, zpow_mul_mul_zpow_of_dihedral hΘ hΘT]
    congr 2
    omega

/-- **An element commuting with the translation and the reflection commutes with every copy.** -/
theorem commute_slabCopy {a : G} (hT : Commute a T) (hΘ : Commute a Θ) (j i : ℕ) :
    Commute a (slabCopy T Θ j i) := by
  unfold slabCopy
  split_ifs
  · exact (hT.inv_right.pow_right i).mul_right (hT.pow_right j)
  · exact ((hT.inv_right.pow_right _).mul_right hΘ).mul_right (hT.pow_right _)

/-- **The copies of two dihedral groups whose generators commute commute.** -/
theorem commute_slabCopy_slabCopy {T' Θ' : G} (h₁ : Commute T T') (h₂ : Commute T Θ')
    (h₃ : Commute Θ T') (h₄ : Commute Θ Θ') (j i j' i' : ℕ) :
    Commute (slabCopy T Θ j i) (slabCopy T' Θ' j' i') :=
  (commute_slabCopy (commute_slabCopy h₁ h₂ j' i').symm
    (commute_slabCopy h₃ h₄ j' i').symm j i).symm

/-- **The copies do not depend on the representative of the source slab** ([QED3] QED3.tex
31a47c5 L2045–2046, the cells modulo the periods): for `T^{2L} = 1`, moving the source slab by the
period `2L` of the slabs does not change the copy. -/
theorem slabCopy_add_two_mul_left (hΘ : Θ * Θ = 1) (hΘT : Θ * T * Θ = T⁻¹) {L : ℕ}
    (hT : T ^ (2 * L) = 1) (j i : ℕ) : slabCopy T Θ (j + 2 * L) i = slabCopy T Θ j i := by
  have hL : T ^ (2 * (L : ℤ)) = 1 := by
    rw [show 2 * (L : ℤ) = ((2 * L : ℕ) : ℤ) by push_cast; ring, _root_.zpow_natCast, hT]
  have he : Even (j + 2 * L + i) ↔ Even (j + i) := by
    rw [Nat.even_iff, Nat.even_iff]
    omega
  rw [slabCopy_eq_zpow hΘ hΘT, slabCopy_eq_zpow hΘ hΘT]
  by_cases h : Even (j + i)
  · rw [ite_eq_left (he.2 h), ite_eq_left h,
      show ((j + 2 * L : ℕ) : ℤ) - i = ((j : ℤ) - i) + 2 * (L : ℤ) by push_cast; ring,
      _root_.zpow_add, hL, mul_one]
  · rw [ite_eq_right (mt he.1 h), ite_eq_right h,
      show -(((j + 2 * L : ℕ) : ℤ) + i + 1) = -((j : ℤ) + i + 1) + -(2 * (L : ℤ)) by
        push_cast; ring, _root_.zpow_add, _root_.zpow_neg T (2 * (L : ℤ)), hL, inv_one,
      mul_one]

/-- **The copies do not depend on the representative of the target slab** ([QED3] QED3.tex
31a47c5 L2045–2046): for `T^{2L} = 1`, moving the target slab by the period `2L` of the slabs does
not change the copy. -/
theorem slabCopy_add_two_mul_right (hΘ : Θ * Θ = 1) (hΘT : Θ * T * Θ = T⁻¹) {L : ℕ}
    (hT : T ^ (2 * L) = 1) (j i : ℕ) : slabCopy T Θ j (i + 2 * L) = slabCopy T Θ j i := by
  have hL : T ^ (2 * (L : ℤ)) = 1 := by
    rw [show 2 * (L : ℤ) = ((2 * L : ℕ) : ℤ) by push_cast; ring, _root_.zpow_natCast, hT]
  have he : Even (j + (i + 2 * L)) ↔ Even (j + i) := by
    rw [Nat.even_iff, Nat.even_iff]
    omega
  rw [slabCopy_eq_zpow hΘ hΘT, slabCopy_eq_zpow hΘ hΘT]
  by_cases h : Even (j + i)
  · rw [ite_eq_left (he.2 h), ite_eq_left h,
      show (j : ℤ) - ((i + 2 * L : ℕ) : ℤ) = ((j : ℤ) - i) + -(2 * (L : ℤ)) by
        push_cast; ring,
      _root_.zpow_add, _root_.zpow_neg T (2 * (L : ℤ)), hL, inv_one,
      mul_one]
  · rw [ite_eq_right (mt he.1 h), ite_eq_right h,
      show -((j : ℤ) + ((i + 2 * L : ℕ) : ℤ) + 1) = -((j : ℤ) + i + 1) + -(2 * (L : ℤ)) by
        push_cast; ring, _root_.zpow_add, _root_.zpow_neg T (2 * (L : ℤ)), hL, inv_one,
      mul_one]

/-- **The source's copies compose** ([QED3] QED3.tex 31a47c5 L2025–2030: exactly one element of
the dihedral group carries a slab to any other): the copy from the slab `k` to the slab `i` after
the copy from `j` to `k` is the copy from `j` to `i`. -/
theorem slabCopy_mul_slabCopy (hΘ : Θ * Θ = 1) (hΘT : Θ * T * Θ = T⁻¹) (j k i : ℕ) :
    slabCopy T Θ k i * slabCopy T Θ j k = slabCopy T Θ j i := by
  have he : Even (j + i) ↔ (Even (j + k) ↔ Even (k + i)) := by
    rw [Nat.even_iff, Nat.even_iff, Nat.even_iff]
    omega
  rw [slabCopy_eq_zpow hΘ hΘT, slabCopy_eq_zpow hΘ hΘT, slabCopy_eq_zpow hΘ hΘT]
  by_cases h₁ : Even (j + k) <;> by_cases h₂ : Even (k + i)
  · rw [ite_eq_left h₁, ite_eq_left h₂, ite_eq_left (he.2 (iff_of_true h₁ h₂)),
      ← _root_.zpow_add]
    congr 1
    ring
  · rw [ite_eq_left h₁, ite_eq_right h₂, ite_eq_right fun h ↦ h₂ ((he.1 h).1 h₁),
      zpow_mul_mul_zpow_of_dihedral hΘ hΘT]
    congr 2
    ring
  · rw [ite_eq_right h₁, ite_eq_left h₂, ite_eq_right fun h ↦ h₁ ((he.1 h).2 h₂),
      ← mul_assoc, ← _root_.zpow_add]
    congr 2
    ring
  · rw [ite_eq_right h₁, ite_eq_right h₂, ite_eq_left (he.2 (iff_of_false h₁ h₂)),
      zpow_mul_mul_zpow_mul_of_dihedral hΘ hΘT]
    congr 1
    ring

/-- **The translation by one slab normalizes the copies** ([QED3] QED3.tex 31a47c5 L2025–2030:
the translation by one slab carries walls to walls): the copy from the slab `j + 1` to the slab
`i + 1` is the copy from `j` to `i` conjugated by the translation `T` down by one slab. -/
theorem slabCopy_succ_succ (hΘ : Θ * Θ = 1) (hΘT : Θ * T * Θ = T⁻¹) (j i : ℕ) :
    slabCopy T Θ (j + 1) (i + 1) = T⁻¹ * slabCopy T Θ j i * T := by
  have he : Even (j + 1 + (i + 1)) ↔ Even (j + i) := by
    rw [Nat.even_iff, Nat.even_iff]
    omega
  rw [slabCopy_eq_zpow hΘ hΘT, slabCopy_eq_zpow hΘ hΘT]
  by_cases h : Even (j + i)
  · rw [ite_eq_left (he.2 h), ite_eq_left h, ← _root_.zpow_neg_one, ← _root_.zpow_add,
      ← _root_.zpow_add_one]
    congr 1
    push_cast
    ring
  · have h1 := zpow_mul_mul_zpow_of_dihedral hΘ hΘT (-1 + -((j : ℤ) + i + 1)) 1
    rw [_root_.zpow_one] at h1
    rw [ite_eq_right (mt he.1 h), ite_eq_right h, ← _root_.zpow_neg_one, ← mul_assoc,
      ← _root_.zpow_add, h1]
    congr 2
    push_cast
    ring

/-- **The copies depend on the source slab modulo the period** `2L` of the slabs (`T^{2L} = 1`;
`slabCopy_add_two_mul_left`). -/
theorem slabCopy_mod_left (hΘ : Θ * Θ = 1) (hΘT : Θ * T * Θ = T⁻¹) {L : ℕ}
    (hT : T ^ (2 * L) = 1) (j i : ℕ) : slabCopy T Θ (j % (2 * L)) i = slabCopy T Θ j i := by
  conv_rhs => rw [← Nat.mod_add_div j (2 * L)]
  generalize j / (2 * L) = q
  induction q with
  | zero => rw [Nat.mul_zero, Nat.add_zero]
  | succ q ih =>
    rw [Nat.mul_succ, ← Nat.add_assoc, slabCopy_add_two_mul_left hΘ hΘT hT]
    exact ih

/-- **The copies depend on the target slab modulo the period** `2L` of the slabs (`T^{2L} = 1`;
`slabCopy_add_two_mul_right`). -/
theorem slabCopy_mod_right (hΘ : Θ * Θ = 1) (hΘT : Θ * T * Θ = T⁻¹) {L : ℕ}
    (hT : T ^ (2 * L) = 1) (j i : ℕ) : slabCopy T Θ j (i % (2 * L)) = slabCopy T Θ j i := by
  conv_rhs => rw [← Nat.mod_add_div i (2 * L)]
  generalize i / (2 * L) = q
  induction q with
  | zero => rw [Nat.mul_zero, Nat.add_zero]
  | succ q ih =>
    rw [Nat.mul_succ, ← Nat.add_assoc, slabCopy_add_two_mul_right hΘ hΘT hT]
    exact ih

end SlabCopy

section SlabMoveCopy

variable {𝒜 : Type*} [CommMonoid 𝒜] {T Θ : MulAut 𝒜}

/-- **The slab moves are the source's copies after the mid-plane mirror of the base layer**:
`slabMove L T Θ j i = G^{[j → i]} · slabMove L T Θ j j`, where `slabMove L T Θ j j` is the identity
for `j` even and the reflection `T^{-(j+1)} Θ T^j` in the mid-plane of the slab `j` for `j` odd
(`slabCopy`, QED3.tex 31a47c5 L2025–2030). -/
theorem slabMove_eq_slabCopy_mul (hΘ : Θ * Θ = 1) (hΘT : Θ * T * Θ = T⁻¹) {L : ℕ}
    (j i : Fin (2 * L)) : slabMove L T Θ j i = slabCopy T Θ j i * slabMove L T Θ j j := by
  have hn (k : ℕ) : T⁻¹ ^ k = T ^ (-(k : ℤ)) := by
    rw [_root_.zpow_neg, _root_.zpow_natCast, inv_pow]
  have hp (k : ℕ) : T ^ k = T ^ (k : ℤ) := (_root_.zpow_natCast T k).symm
  have hw (hji : ¬Even ((j : ℕ) + i)) : 2 * (((j : ℕ) + i + 1) / 2) = (j : ℕ) + i + 1 :=
    Nat.two_mul_div_two_of_even (Nat.even_add_one.2 hji)
  unfold slabMove slabCopy
  rcases Nat.even_or_odd (i : ℕ) with hi | hi <;> rcases Nat.even_or_odd (j : ℕ) with hj | hj
  · rw [ite_eq_left hi, ite_eq_left hj, ite_eq_left (hj.add hi), inv_pow T (j : ℕ),
      inv_mul_cancel, mul_one]
  · have hji : ¬Even ((j : ℕ) + i) := Nat.not_even_iff_odd.2 (hj.add_even hi)
    have hw' := hw hji
    rw [ite_eq_left hi, ite_eq_right (Nat.not_even_iff_odd.2 hj), ite_eq_right hji, hn, hn, hn, hp,
      hp, zpow_mul_mul_zpow_of_dihedral hΘ hΘT, zpow_mul_mul_zpow_of_dihedral hΘ hΘT,
      zpow_mul_mul_zpow_mul_of_dihedral hΘ hΘT, ← _root_.zpow_add]
    congr 1
    omega
  · have hji : ¬Even ((j : ℕ) + i) := Nat.not_even_iff_odd.2 (hj.add_odd hi)
    have hw' := hw hji
    rw [ite_eq_right (Nat.not_even_iff_odd.2 hi), ite_eq_left hj, ite_eq_right hji,
      inv_pow T (j : ℕ), inv_mul_cancel, mul_one, hn, hn, hp, hp,
      zpow_mul_mul_zpow_of_dihedral hΘ hΘT, zpow_mul_mul_zpow_of_dihedral hΘ hΘT]
    congr 2
    omega
  · have hji : Even ((j : ℕ) + i) := hj.add_odd hi
    rw [ite_eq_right (Nat.not_even_iff_odd.2 hi), ite_eq_right (Nat.not_even_iff_odd.2 hj),
      ite_eq_left hji, hn, hn, hn, hp, zpow_mul_mul_zpow_of_dihedral hΘ hΘT,
      zpow_mul_mul_zpow_of_dihedral hΘ hΘT, ← _root_.zpow_add, ← mul_assoc, ← _root_.zpow_add]
    congr 2
    omega

/-- **The normal form of the slab moves**: `T^{j - i}` for `i` even, `T^{-(j + i + 1)} Θ` for `i`
odd. -/
theorem slabMove_eq_zpow (hΘ : Θ * Θ = 1) (hΘT : Θ * T * Θ = T⁻¹) {L : ℕ} (j i : Fin (2 * L)) :
    slabMove L T Θ j i =
      if Even (i : ℕ) then T ^ ((j : ℤ) - i) else T ^ (-((j : ℤ) + i + 1)) * Θ := by
  have hn (k : ℕ) : T⁻¹ ^ k = T ^ (-(k : ℤ)) := by
    rw [_root_.zpow_neg, _root_.zpow_natCast, inv_pow]
  have hp (k : ℕ) : T ^ k = T ^ (k : ℤ) := (_root_.zpow_natCast T k).symm
  unfold slabMove
  split_ifs with h
  · rw [hn, hp, ← _root_.zpow_add, neg_add_eq_sub]
  · rw [hn, hp, zpow_mul_mul_zpow_of_dihedral hΘ hΘT]
    congr 2
    push_cast
    ring

/-- **The mid-plane mirror of a slab is an involution**: `slabMove L T Θ j j` is the identity for
`j` even and the reflection `T^{-(2j + 1)} Θ` for `j` odd. -/
theorem slabMove_self_mul_self (hΘ : Θ * Θ = 1) (hΘT : Θ * T * Θ = T⁻¹) {L : ℕ}
    (j : Fin (2 * L)) : slabMove L T Θ j j * slabMove L T Θ j j = 1 := by
  rw [slabMove_eq_zpow hΘ hΘT]
  split_ifs
  · rw [sub_self, _root_.zpow_zero, mul_one]
  · rw [zpow_mul_mul_zpow_mul_of_dihedral hΘ hΘT, sub_self, _root_.zpow_zero]

/-- **The source's copies are the slab moves after the mid-plane mirror of the base layer**:
`slabCopy T Θ j i = slabMove L T Θ j i · slabMove L T Θ j j`. -/
theorem slabCopy_eq_slabMove_mul_slabMove_self (hΘ : Θ * Θ = 1) (hΘT : Θ * T * Θ = T⁻¹) {L : ℕ}
    (j i : Fin (2 * L)) : slabCopy T Θ j i = slabMove L T Θ j i * slabMove L T Θ j j := by
  rw [slabMove_eq_slabCopy_mul hΘ hΘT j i, mul_assoc, slabMove_self_mul_self hΘ hΘT, mul_one]

/-- **The mid-plane mirror of an odd layer reindexes the copies**: for `T^{2L} = 1`, `j` odd and
`i' + i = j + j` in `Fin (2L)` (the mid-plane reflection `i ↦ 2j - i` of the slabs),
`slabMove L T Θ j i = slabMove L T Θ j j · slabCopy T Θ j i'`. -/
theorem slabMove_eq_slabMove_self_mul_slabCopy {L : ℕ} (hT : T ^ (2 * L) = 1)
    (hΘ : Θ * Θ = 1) (hΘT : Θ * T * Θ = T⁻¹) {j i i' : Fin (2 * L)} (hj : ¬Even (j : ℕ))
    (hi' : i' + i = j + j) :
    slabMove L T Θ j i = slabMove L T Θ j j * slabCopy T Θ j i' := by
  have hmod : ((2 * L : ℕ) : ℤ) ∣ ((j : ℕ) : ℤ) + (j : ℕ) - (((i' : ℕ) : ℤ) + (i : ℕ)) := by
    have h := congrArg Fin.val hi'
    rw [Fin.val_add, Fin.val_add] at h
    have h' := (Nat.modEq_iff_dvd.1 h)
    rwa [Nat.cast_add, Nat.cast_add] at h'
  have h2 : (2 : ℤ) ∣ ((j : ℕ) : ℤ) + (j : ℕ) - (((i' : ℕ) : ℤ) + (i : ℕ)) :=
    dvd_trans ⟨(L : ℤ), by push_cast; ring⟩ hmod
  have hz (x y : ℤ) (h : y - x = -(((j : ℕ) : ℤ) + (j : ℕ) - (((i' : ℕ) : ℤ) + (i : ℕ)))) :
      T ^ x = T ^ y :=
    (zpow_eq_zpow_emod' x hT).trans ((congrArg (T ^ ·)
      (Int.modEq_iff_dvd.2 (by rw [h]; exact dvd_neg.2 hmod))).trans
        (zpow_eq_zpow_emod' y hT).symm)
  rw [slabMove_eq_zpow hΘ hΘT, slabMove_eq_zpow hΘ hΘT, ite_eq_right hj, slabCopy_eq_zpow hΘ hΘT]
  rw [Nat.even_iff] at hj
  by_cases hi : Even (i : ℕ)
  · have hji : ¬Even ((j : ℕ) + i') := by
      rw [Nat.even_iff] at hi ⊢
      omega
    rw [ite_eq_left hi, ite_eq_right hji, zpow_mul_mul_zpow_mul_of_dihedral hΘ hΘT]
    exact hz _ _ (by ring)
  · have hji : Even ((j : ℕ) + i') := by
      rw [Nat.even_iff] at hi ⊢
      omega
    rw [ite_eq_right hi, ite_eq_left hji, zpow_mul_mul_zpow_of_dihedral hΘ hΘT]
    exact congrArg (· * Θ) (hz _ _ (by ring))

open Finset in
/-- **The layer product of the slab moves is the mirror of the layer product of the copies**: in a
direction `a` with `T_a^{2L_a} = 1`, `Θ_a² = 1`, `Θ_a T_a Θ_a = T_a⁻¹`, for the layer `j`,
`∏_κ (layerMove slabMove a j G) κ = M_j ∏_κ (layerMove slabCopy a j G) κ`, `M_j = slabMove j j`
the identity for `j` even and the mid-plane mirror of the slab `j` for `j` odd
(`slabMove_eq_slabCopy_mul`; `slabMove_eq_slabMove_self_mul_slabCopy`, reindexing the layer by the
mid-plane reflection `i ↦ 2j - i` of `Fin (2L_a)`). -/
theorem prod_layerMove_slabMove_eq_slabMove_self {d : ℕ} {L : Fin d → ℕ} [∀ b, NeZero (L b)]
    (T Θ : Fin d → MulAut 𝒜) {a : Fin d} (hT : T a ^ (2 * L a) = 1) (hΘ : Θ a * Θ a = 1)
    (hΘT : Θ a * T a * Θ a = (T a)⁻¹) (j : Fin (2 * L a)) (G : (∀ b, Fin (2 * L b)) → 𝒜) :
    ∏ κ, layerMove (fun b j i x ↦ slabMove (L b) (T b) (Θ b) j i x) a j G κ =
      slabMove (L a) (T a) (Θ a) j j
        (∏ κ, layerMove (fun b j i x ↦ slabCopy (T b) (Θ b) j i x) a j G κ) := by
  simp only [layerMove]
  by_cases hj : Even (j : ℕ)
  · have h1 : slabMove (L a) (T a) (Θ a) j j = 1 := by
      rw [slabMove, ite_eq_left hj, inv_pow, inv_mul_cancel]
    rw [h1, MulAut.one_apply]
    refine prod_congr rfl fun κ _ ↦ ?_
    rw [slabMove_eq_slabCopy_mul hΘ hΘT, h1, mul_one]
  · have : NeZero (2 * L a) := ⟨by have := NeZero.ne (L a); omega⟩
    let φ : (∀ b, Fin (2 * L b)) → ∀ b, Fin (2 * L b) :=
      fun κ ↦ Function.update κ a (j + j - κ a)
    have hφ : Function.Involutive φ := fun κ ↦ by
      simp only [φ, Function.update_self, Function.update_idem, sub_sub_cancel,
        Function.update_eq_self]
    refine Eq.trans ?_ (map_prod _ _ _).symm
    refine Eq.trans ?_ (Equiv.prod_comp (hφ.toPerm φ) _)
    refine prod_congr rfl fun κ _ ↦ ?_
    simp only [Function.Involutive.coe_toPerm, φ, Function.update_self, Function.update_idem]
    rw [slabMove_eq_slabMove_self_mul_slabCopy hT hΘ hΘT hj (sub_add_cancel (j + j) (κ a)),
      MulAut.mul_apply]

end SlabMoveCopy

section CellMoveOrder

variable {d : ℕ} {N : Fin d → ℕ} {A : Type*}

/-- **Commuting moves compose in every order of the directions** ([QED3] QED3.tex 31a47c5
L2025–2030: the product of the dihedral groups of the directions acts on the integrands, so the
copy `G^{[κ']}` does not depend on the order in which the directions are moved): if the moves
`θ a j i` and `θ b j' i'` of different directions commute, composing the moves of `κ₀ → κ` in the
order `π 0, π 1, …` of the directions gives `cellMove θ κ₀ g κ`. -/
theorem foldl_perm_eq_cellMove {θ : (a : Fin d) → Fin (N a) → Fin (N a) → A → A}
    (hθ : ∀ a b, a ≠ b → ∀ j i j' i' x, θ a j i (θ b j' i' x) = θ b j' i' (θ a j i x))
    (π : Equiv.Perm (Fin d)) (κ₀ : ∀ a, Fin (N a)) (g : A) (κ : ∀ a, Fin (N a)) :
    Fin.foldl d (fun x a ↦ θ (π a) (κ₀ (π a)) (κ (π a)) x) g = cellMove θ κ₀ g κ := by
  rw [cellMove, Fin.foldl_eq_finRange_foldl, Fin.foldl_eq_finRange_foldl]
  refine (List.foldl_map (f := ⇑π) (g := fun x a ↦ θ a (κ₀ a) (κ a) x)).symm.trans
    (π.map_finRange_perm.foldl_eq' (fun a _ b _ x ↦ ?_) g)
  rcases eq_or_ne a b with rfl | hab
  · rfl
  · exact hθ b a hab.symm _ _ _ _ x

/-- **Commuting copies by automorphisms compose in every order of the directions**: the case of
`foldl_perm_eq_cellMove` for moves `f a j i : MulAut 𝒜` such that `f a j i` and `f b j' i'`
commute for `a ≠ b`. -/
theorem foldl_perm_eq_cellMove_of_commute {𝒜 : Type*} [Mul 𝒜]
    (f : (a : Fin d) → Fin (N a) → Fin (N a) → MulAut 𝒜)
    (hf : ∀ a b, a ≠ b → ∀ j i j' i', Commute (f a j i) (f b j' i'))
    (π : Equiv.Perm (Fin d)) (κ₀ : ∀ a, Fin (N a)) (g : 𝒜) (κ : ∀ a, Fin (N a)) :
    Fin.foldl d (fun x a ↦ f (π a) (κ₀ (π a)) (κ (π a)) x) g =
      cellMove (fun a j i x ↦ f a j i x) κ₀ g κ :=
  foldl_perm_eq_cellMove (fun a b hab j i j' i' x ↦ by
    simpa only [MulAut.mul_apply] using DFunLike.congr_fun (hf a b hab j i j' i').eq x) π κ₀ g κ

/-- **The fold of a copy is the fold of the original** ([QED3] QED3.tex 31a47c5 L2025–2030,
L2036–2041: exactly one element of the product of the dihedral groups carries a cell to any other,
so the copies of `G^{[κ]}` are the copies of `G`, `Fold_𝕋 G^{[κ]} = Fold_𝕋 G`): if the moves of
one direction compose, `θ a k i ∘ θ a j k = θ a j i`, and the moves of different directions
commute, the move of `κ → κ'` after the move of `κ₀ → κ` is the move of `κ₀ → κ'`. -/
theorem cellMove_cellMove {θ : (a : Fin d) → Fin (N a) → Fin (N a) → A → A}
    (hθ : ∀ a b, a ≠ b → ∀ j i j' i' x, θ a j i (θ b j' i' x) = θ b j' i' (θ a j i x))
    (hc : ∀ a j k i x, θ a k i (θ a j k x) = θ a j i x) (κ₀ κ κ' : ∀ a, Fin (N a)) (g : A) :
    cellMove θ κ (cellMove θ κ₀ g κ) κ' = cellMove θ κ₀ g κ' := by
  induction d with
  | zero => simp only [cellMove, Fin.foldl_zero]
  | succ d ih =>
    have e := ih (N := fun a ↦ N a.castSucc) (θ := fun a ↦ θ a.castSucc)
      (fun a b hab ↦ hθ _ _ fun h ↦ hab (Fin.castSucc_injective _ h)) (fun a ↦ hc a.castSucc)
      (fun a ↦ κ₀ a.castSucc) (fun a ↦ κ a.castSucc) (fun a ↦ κ' a.castSucc)
    have hcomm (x : A) : Fin.foldl d (fun y i ↦ θ i.castSucc (κ i.castSucc) (κ' i.castSucc) y)
        (θ (Fin.last d) (κ₀ (Fin.last d)) (κ (Fin.last d)) x) =
          θ (Fin.last d) (κ₀ (Fin.last d)) (κ (Fin.last d))
            (Fin.foldl d (fun y i ↦ θ i.castSucc (κ i.castSucc) (κ' i.castSucc) y) x) := by
      rw [Fin.foldl_eq_finRange_foldl, Fin.foldl_eq_finRange_foldl]
      exact List.foldl_hom _ fun y i ↦ hθ _ _ (Fin.castSucc_lt_last i).ne _ _ _ _ y
    simp only [cellMove, Fin.foldl_succ_last] at e ⊢
    rw [hcomm, hc, e]

end CellMoveOrder

section MulAutConjDihedral

variable {𝒜 ℬ : Type*} [CommMonoid 𝒜] [CommMonoid ℬ]

/-- **Conjugation by an equivalence keeps the dihedral relation** `Θ T Θ T = 1`. -/
theorem mulAutConj_mul_mul_mul_eq_one (e : 𝒜 ≃* ℬ) {T Θ : MulAut ℬ} (h : Θ * T * Θ * T = 1) :
    mulAutConj e Θ * mulAutConj e T * mulAutConj e Θ * mulAutConj e T = 1 := by
  rw [← map_mul, ← map_mul, ← map_mul, h, map_one]

/-- **A conjugate that intertwines with an automorphism is that automorphism**: if
`e (U x) = T (e x)` for all `x`, then `e⁻¹ T e = U`. -/
theorem mulAutConj_eq_of_apply (e : 𝒜 ≃* ℬ) {T : MulAut ℬ} {U : MulAut 𝒜}
    (h : ∀ x, e (U x) = T (e x)) : mulAutConj e T = U :=
  MulEquiv.ext fun x ↦ by rw [mulAutConj_apply, ← h, MulEquiv.symm_apply_apply]

end MulAutConjDihedral

section SlabFoldReflect

variable {𝒜 : Type*} [CommMonoid 𝒜] {T Θ : MulAut 𝒜}

open Finset in
/-- **The fold of a slab content is a reflected square**: for `T^{2N} = 1`, `Θ² = 1`,
`Θ T Θ = T⁻¹`, `slabFold N T Θ Y = Θ X · X`, `X = ∏_{z < N} (T^{-z} Y` for `z` even,
`T^{-z-1} Θ Y` for `z` odd`)` the placed copies of the upper half (`reflect_slabPlace`: the
reflection carries the placed copy of the slab `z` to that of the mirror slab `-1 - z`, of the
other parity). -/
theorem slabFold_eq_reflect_mul {N : ℕ} [NeZero N] (hT : T ^ (2 * N) = 1) (hΘ : Θ * Θ = 1)
    (hΘT : Θ * T * Θ = T⁻¹) (Y : 𝒜) :
    slabFold N T Θ Y =
      Θ (∏ z ∈ torusPosFinset N, slabPlace T Θ (fun _ ↦ Y) z (0, !decide (Even z.val))) *
        ∏ z ∈ torusPosFinset N, slabPlace T Θ (fun _ ↦ Y) z (0, !decide (Even z.val)) := by
  have hpar (z : ZMod (2 * N)) : Even (-1 - z).val ↔ ¬Even z.val := by
    have hz := ZMod.val_lt z
    rw [val_neg_one_sub, Nat.even_iff, Nat.even_iff]
    omega
  have hfac (w : ZMod (2 * N)) : (if Even w.val then (T⁻¹ ^ w.val) Y else
      (T⁻¹ ^ (w.val + 1)) (Θ Y)) = slabPlace T Θ (fun _ ↦ Y) w (0, !decide (Even w.val)) := by
    by_cases hw : Even w.val <;> simp [slabPlace, hw]
  have hrefl : Θ (∏ z ∈ torusPosFinset N, slabPlace T Θ (fun _ ↦ Y) z
      (0, !decide (Even z.val))) = ∏ w ∈ (torusPosFinset N)ᶜ, slabPlace T Θ (fun _ ↦ Y) w
        (0, !decide (Even w.val)) := by
    rw [map_prod, compl_torusPosFinset_eq_image, prod_image fun a _ b _ h ↦
      neg_one_sub_injective h]
    refine prod_congr rfl fun z _ ↦ ?_
    rw [reflect_slabPlace hT hΘ hΘT]
    by_cases hz : Even z.val
    · simp [hz, (hpar z).not.2 (not_not.2 hz)]
    · simp [hz, (hpar z).2 hz]
  rw [slabFold, prod_congr rfl fun w _ ↦ hfac w, hrefl]
  exact (prod_mul_prod_compl (torusPosFinset N) _).symm.trans (mul_comm _ _)

open Finset in
/-- **The layer product of the source's copies is the fold of the mirrored layer content**: in a
direction `a` with `Θ_a² = 1`, `Θ_a T_a Θ_a = T_a⁻¹`, for the layer `j`,
`∏_κ (layerMove slabCopy a j G) κ = Fold(T_a^j M_j ∏_{κ_a = j} G_κ)`, `M_j = slabMove j j` the
identity for `j` even and the mid-plane mirror of the slab `j` for `j` odd
(`slabCopy_eq_slabMove_mul_slabMove_self`, `prod_layerMove_slabMove`). -/
theorem prod_layerMove_slabCopy {d : ℕ} {L : Fin d → ℕ} {a : Fin d} [NeZero (L a)]
    (T Θ : Fin d → MulAut 𝒜) (hΘ : Θ a * Θ a = 1) (hΘT : Θ a * T a * Θ a = (T a)⁻¹)
    (j : Fin (2 * L a)) (G : (∀ b, Fin (2 * L b)) → 𝒜) :
    ∏ κ, layerMove (fun b j i x ↦ slabCopy (T b) (Θ b) j i x) a j G κ =
      slabFold (L a) (T a) (Θ a) ((T a ^ j.val) (slabMove (L a) (T a) (Θ a) j j
        (∏ κ ∈ univ.filter (fun κ : ∀ b, Fin (2 * L b) ↦ κ a = j), G κ))) := by
  have h (κ : ∀ b, Fin (2 * L b)) :
      layerMove (fun b j i x ↦ slabCopy (T b) (Θ b) j i x) a j G κ =
        layerMove (fun b j i x ↦ slabMove (L b) (T b) (Θ b) j i x) a j
          (fun κ ↦ slabMove (L a) (T a) (Θ a) j j (G κ)) κ := by
    simp only [layerMove]
    rw [slabCopy_eq_slabMove_mul_slabMove_self hΘ hΘT, MulAut.mul_apply]
  rw [prod_congr rfl fun κ _ ↦ h κ,
    prod_layerMove_slabMove (T a) (Θ a) _ (fun _ _ _ ↦ rfl),
    map_prod (slabMove (L a) (T a) (Θ a) j j)]

end SlabFoldReflect

end MeasureTheory.GibbsMeasure

namespace AffineSignedPerm

open LatticeGauge AbelianGauge

/-! ### Groups and gauges -/

/-- **A power of an element of finite order is a power of its inverse**: if `T ^ K = 1`,
`0 < K`, then `T ^ j = (T⁻¹) ^ ((K - 1) j)`. -/
theorem _root_.pow_eq_inv_pow_mul_of_pow_eq_one {G : Type*} [Group G] {T : G} {K : ℕ}
    (hK : 0 < K) (hT : T ^ K = 1) (j : ℕ) : T ^ j = T⁻¹ ^ ((K - 1) * j) := by
  have he : j + (K - 1) * j = K * j := by
    obtain ⟨K', rfl⟩ : ∃ K', K = K' + 1 := ⟨K - 1, by omega⟩
    rw [Nat.add_sub_cancel]
    ring
  have h1 : T ^ j * T ^ ((K - 1) * j) = 1 := by rw [← pow_add, he, pow_mul, hT, one_pow]
  exact (eq_inv_of_mul_eq_one_left h1).trans (inv_pow _ _).symm

section GaugeProd

variable {n : ℕ} {X : Type*} [AddCommGroup X] [Fintype X] {s : Type*}
  [Fintype s] [LinearOrder ((X × SignedPerm (Fin (n + 1))) × s)]
  {p : (Fin (n + 1) → ℤ) →+ X} {r : ℝ}

/-- **A gauge which is a constant sign on the sites of each local factor fixes the product**
(`IsLocalIns.gaugeAut_eq_self` on each factor): the factors `yᵢ` are local in members `j` of a
family of regions `(R₁ j, R₂ j, U j)` (open slabs, cells), and `f` is a sign on each `U j`. -/
theorem gaugeAut_prod_isLocalIns {ι κ : Type*} (t : Finset ι) (y : ι → ConfigEven s p r)
    {P : κ → Prop} {R₁ : κ → Set (CubicalCell X (Fin (n + 1)) 1)}
    {R₂ : κ → Set (CubicalCell X (Fin (n + 1)) (1 + 1))}
    {U : κ → Set (X × SignedPerm (Fin (n + 1)))}
    (hy : ∀ i ∈ t, ∃ j, P j ∧ IsLocalIns (R₁ j) (R₂ j) (U j) (y i)) {f : X → Circle}
    (hf : ∀ j, P j → ∃ ε : Circle, ε * ε = 1 ∧ ∀ x ∈ U j, f x.1 = ε) :
    gaugeAut s p r f (∏ i ∈ t, y i) = ∏ i ∈ t, y i := by
  rw [map_prod]
  refine Finset.prod_congr rfl fun i hi ↦ ?_
  obtain ⟨j, hj, hyi⟩ := hy i hi
  obtain ⟨ε, hε, hfε⟩ := hf j hj
  exact IsLocalIns.gaugeAut_eq_self hyi hε hfε

end GaugeProd

/-! ### Reflection positivity at a chamber mirror for local insertions -/

namespace ChamberMirror

variable {n : ℕ} {X : Type*} [AddCommGroup X] [DecidableEq X] [Fintype X]
  {p : (Fin (n + 1) → ℤ) →+ X} {s : Type*} [Fintype s] [DecidableEq s]
  [LinearOrder ((X × SignedPerm (Fin (n + 1))) × s)] {r : ℝ} (C : ChamberMirror p)
  {γ : Fin (n + 1) → Matrix s s ℂ}

open scoped ComplexOrder

variable (γ) in
/-- **The functional of a reflected product at a chamber mirror with a level gauge**: for even
insertions `Φ', Φ` of the closed-upper data supported on a set `U` of chamber sites on which (and
on whose reflection) `λ` and the gauge of the seam are signs,
`Z_{τ₀ seam dλ}[Θ(Φ'(θ c)) Φ(c)] = Z_{τ₀ seam}[Θ_C(Φ'(θ c)) Φ(c)]`, `Θ` the Grassmann reflection
of the split, `Θ_C` the reflection adapted to the seam
(`ChamberMirror.reflect_eq_split_reflect`). -/
theorem chamberFunctional_gaugeLinkField_split_reflect_mul (w : Fin (n + 2) → ℝ) (ρ M : ℝ)
    (τ₀ : CubicalCell X (Fin (n + 1)) 1 → Circle) (lam : X → Circle)
    {U : Set (X × SignedPerm (Fin (n + 1)))} {ε₁ ε₂ ε₃ ε₄ : Circle} (h₁ : ε₁ * ε₁ = 1)
    (hlU : ∀ x ∈ U, (lam x.1)⁻¹ = ε₁) (h₂ : ε₂ * ε₂ = 1)
    (hlV : ∀ x, chamberReflect C.split.refl x ∈ U → (lam x.1)⁻¹ = ε₂)
    (h₃ : ε₃ * ε₃ = 1) (hgU : ∀ x ∈ U, C.gauge x = ε₃) (h₄ : ε₄ * ε₄ = 1)
    (hgV : ∀ x, chamberReflect C.split.refl x ∈ U → C.gauge x = ε₄)
    {Φ' Φ : (AbelianGauge.ClosedUpper C.photon 1 → AddCircle r) ×
      (AbelianGauge.ClosedUpper C.photon (1 + 1) → ℝ) →
        ExteriorAlgebra ℂ (((X × SignedPerm (Fin (n + 1))) × s) ×ₗ Fin 2 → ℂ)}
    (hs' : ∀ q, Φ' q ∈ supportAlg ℂ (siteComps (s := s) U))
    (hs : ∀ q, Φ q ∈ supportAlg ℂ (siteComps (s := s) U))
    (he' : ∀ q, Φ' q ∈ CliffordAlgebra.even
      (0 : QuadraticForm ℂ (((X × SignedPerm (Fin (n + 1))) × s) ×ₗ Fin 2 → ℂ)))
    (he : ∀ q, Φ q ∈ CliffordAlgebra.even
      (0 : QuadraticForm ℂ (((X × SignedPerm (Fin (n + 1))) × s) ×ₗ Fin 2 → ℂ))) :
    AbelianGauge.chamberFunctional p γ w ρ M (τ₀ * C.seam * gaugeLinkField p lam) r
        (fun c ↦ C.split.refl.grassmannReflect C.split.normal γ (Φ' (AbelianGauge.upperData C.photon
          (AbelianGauge.reflect C.split.refl r 1 c))) * Φ (AbelianGauge.upperData C.photon c)) =
      AbelianGauge.chamberFunctional p γ w ρ M (τ₀ * C.seam) r
        (fun c ↦ C.reflect γ (Φ' (AbelianGauge.upperData C.photon
          (AbelianGauge.reflect C.photon.toLatticeReflection r 1 c))) *
            Φ (AbelianGauge.upperData C.photon c)) := by
  rw [AbelianGauge.chamberFunctional_mul_gaugeLinkField, C.photon_eq]
  congr 1
  funext c
  rw [map_mul, map_gaugeSubst_eq_self_of_mem_even h₁ (fun a ha ↦ hlU a.1 ha) (hs _) (he _),
    map_gaugeSubst_eq_self_of_mem_even h₂ (fun a ha ↦ hlV a.1 ha)
      (C.split.refl.grassmannReflect_mem_supportAlg C.split.normal γ (hs' _))
        (C.split.refl.grassmannReflect_mem_even C.split.normal γ (he' _)),
    C.reflect_eq_split_reflect h₃ hgU h₄ hgV (hs' _) (he' _)]

variable (γ) in
/-- **Reflection positivity at a chamber mirror for the geometric reflection** (the positivity
companion of `norm_chamberFunctional_split_reflect_mul_sq_le`): for a background `τ₀ · seam · dλ`
invariant under the reflection and trivial on the cut, and an even bounded measurable insertion
`Φ` of the closed-upper data supported on a set `U` of upper chamber sites on which (and on whose
reflection) `λ` and the gauge of the seam are signs, `0 ≤ Z[Θ(Φ(θ c)) Φ(c)]`
(`chamberFunctional_reflect_mul_nonneg_of_mem`). -/
theorem chamberFunctional_split_reflect_mul_nonneg
    (hγγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0)
    (hγ : ∀ μ, (γ μ).IsHermitian) {w : Fin (n + 2) → ℝ} {ρ : ℝ} (hρ : |ρ| ≤ 1)
    (hw : ∀ i, 0 ≤ w i) (M : ℝ) {τ₀ : CubicalCell X (Fin (n + 1)) 1 → Circle}
    (hτ₀ : reflectLinkField C.split.refl τ₀ = τ₀)
    (hτ₀cut : ∀ b ∈ C.photon.toLatticeReflection.cut 1, τ₀ b = 1) (hr : 0 < r) (lam : X → Circle)
    {U : Set (X × SignedPerm (Fin (n + 1)))} (hU : siteComps (s := s) U ⊆ C.upperComps)
    {ε₁ ε₂ ε₃ ε₄ : Circle} (h₁ : ε₁ * ε₁ = 1) (hlU : ∀ x ∈ U, (lam x.1)⁻¹ = ε₁)
    (h₂ : ε₂ * ε₂ = 1) (hlV : ∀ x, chamberReflect C.split.refl x ∈ U → (lam x.1)⁻¹ = ε₂)
    (h₃ : ε₃ * ε₃ = 1) (hgU : ∀ x ∈ U, C.gauge x = ε₃) (h₄ : ε₄ * ε₄ = 1)
    (hgV : ∀ x, chamberReflect C.split.refl x ∈ U → C.gauge x = ε₄)
    {Φ : (AbelianGauge.ClosedUpper C.photon 1 → AddCircle r) ×
      (AbelianGauge.ClosedUpper C.photon (1 + 1) → ℝ) →
        ExteriorAlgebra ℂ (((X × SignedPerm (Fin (n + 1))) × s) ×ₗ Fin 2 → ℂ)}
    (hs : ∀ q, Φ q ∈ supportAlg ℂ (siteComps (s := s) U))
    (he : ∀ q, Φ q ∈ CliffordAlgebra.even
      (0 : QuadraticForm ℂ (((X × SignedPerm (Fin (n + 1))) × s) ×ₗ Fin 2 → ℂ)))
    (hm : ∀ S, Measurable fun q ↦ (Pi.basisFun ℂ _).ExteriorAlgebra.repr (Φ q) S) {K : ℝ}
    (hb : ∀ q S, ‖(Pi.basisFun ℂ _).ExteriorAlgebra.repr (Φ q) S‖ ≤ K) :
    0 ≤ AbelianGauge.chamberFunctional p γ w ρ M (τ₀ * C.seam * gaugeLinkField p lam) r
        (fun c ↦ C.split.refl.grassmannReflect C.split.normal γ (Φ (AbelianGauge.upperData C.photon
          (AbelianGauge.reflect C.split.refl r 1 c))) * Φ (AbelianGauge.upperData C.photon c)) := by
  rw [C.chamberFunctional_gaugeLinkField_split_reflect_mul γ w ρ M τ₀ lam h₁ hlU h₂ hlV h₃ hgU h₄
    hgV hs hs he he]
  exact C.chamberFunctional_reflect_mul_nonneg_of_mem γ w ρ M hγγ hγ hρ hw hτ₀ hτ₀cut hr
    (fun q ↦ supportAlg_mono hU (hs q)) he hm hb

/-- **Reflection positivity at a chamber mirror for local insertions** (the positivity companion of
`norm_chamberFunctional_reflectAut_mul_sq_le`): for a background `τ₀ · seam · dλ` invariant under
the reflection and trivial on the cut, and an even insertion `x` local in cells of the closed upper
half and in a set `U` of upper chamber sites, on which (and on whose reflection) `λ` and the gauge
of the seam are signs, `0 ≤ Z(Θ x · x)`, `Θ` the Grassmann reflection of the split acting on the
insertions (`ChamberSplit.reflectAut`). -/
theorem chamberFunctional_reflectAut_mul_nonneg (hγ : ∀ μ, (γ μ).IsHermitian)
    (hγγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0) {w : Fin (n + 2) → ℝ}
    {ρ : ℝ} (hw : ∀ i, 0 ≤ w i) (hρ : |ρ| ≤ 1) (M : ℝ)
    {τ₀ : CubicalCell X (Fin (n + 1)) 1 → Circle} (hτ₀ : reflectLinkField C.split.refl τ₀ = τ₀)
    (hτ₀cut : ∀ b ∈ C.photon.toLatticeReflection.cut 1, τ₀ b = 1) (hr : 0 < r) (lam : X → Circle)
    {R₁ : Set (CubicalCell X (Fin (n + 1)) 1)} {R₂ : Set (CubicalCell X (Fin (n + 1)) (1 + 1))}
    {U : Set (X × SignedPerm (Fin (n + 1)))}
    (hR₁ : R₁ ⊆ C.photon.upper 1 ∪ C.photon.toLatticeReflection.boundary 1)
    (hR₂ : R₂ ⊆ C.photon.upper (1 + 1) ∪ C.photon.toLatticeReflection.boundary (1 + 1))
    (hU : U ⊆ C.split.upper) {ε₁ ε₂ ε₃ ε₄ : Circle} (h₁ : ε₁ * ε₁ = 1)
    (hlU : ∀ x ∈ U, (lam x.1)⁻¹ = ε₁) (h₂ : ε₂ * ε₂ = 1)
    (hlV : ∀ x, chamberReflect C.split.refl x ∈ U → (lam x.1)⁻¹ = ε₂)
    (h₃ : ε₃ * ε₃ = 1) (hgU : ∀ x ∈ U, C.gauge x = ε₃) (h₄ : ε₄ * ε₄ = 1)
    (hgV : ∀ x, chamberReflect C.split.refl x ∈ U → C.gauge x = ε₄)
    {x : ConfigEven s p r} (hx : IsLocalIns R₁ R₂ U x) :
    0 ≤ AbelianGauge.chamberFunctional p γ w ρ M (τ₀ * C.seam * gaugeLinkField p lam) r
        (fun c ↦ ((C.split.refl.reflectAut C.split.normal_dvd hγ hγγ x * x) c : _)) := by
  obtain ⟨Φ, hΦ, hs, he, hm, K, hb⟩ := C.exists_upperData_of_isLocalIns hR₁ hR₂ hx
  have hZ : (fun c ↦ ((C.split.refl.reflectAut C.split.normal_dvd hγ hγγ x * x) c :
      ExteriorAlgebra ℂ (((X × SignedPerm (Fin (n + 1))) × s) ×ₗ Fin 2 → ℂ))) =
        fun c ↦ C.split.refl.grassmannReflect C.split.normal γ (Φ (AbelianGauge.upperData C.photon
          (AbelianGauge.reflect C.split.refl r 1 c))) * Φ (AbelianGauge.upperData C.photon c) := by
    funext c
    change C.split.refl.grassmannReflect C.split.normal γ
      (x (AbelianGauge.reflect C.split.refl r 1 c) :
      ExteriorAlgebra ℂ _) * (x c : ExteriorAlgebra ℂ _) = _
    rw [hΦ, hΦ]
  rw [hZ]
  exact C.chamberFunctional_split_reflect_mul_nonneg γ hγγ hγ hρ hw M hτ₀ hτ₀cut hr lam
    (fun _ ha ↦ hU ha) h₁ hlU h₂ hlV h₃ hgU h₄ hgV hs he hm hb

end ChamberMirror

section DiagonalSlabReflection

variable {n : ℕ} {Γ : AddSubgroup (Fin (n + 1) → ℤ)} [Fintype ((Fin (n + 1) → ℤ) ⧸ Γ)]
  {τ σ : Fin (n + 1)} (hτσ : τ ≠ σ) {m : ℕ} [NeZero m]
  (hmem : (m : ℤ) • (Pi.single τ 1 - Pi.single σ 1 : Fin (n + 1) → ℤ) ∈ Γ)
  (hdvd : ∀ γ ∈ Γ, (2 * m : ℤ) ∣ γ τ - γ σ)
  {s : Type*} [Fintype s] [DecidableEq s]
  [LinearOrder ((((Fin (n + 1) → ℤ) ⧸ Γ) × SignedPerm (Fin (n + 1))) × s)] {r : ℝ}
  {γ : Fin (n + 1) → Matrix s s ℂ} (hγ : ∀ μ, (γ μ).IsHermitian)
  (hγγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0)

open Classical in
/-- **The reflection in `ℓ = 0` moves the slab `j` to the slab `2N - 1 - j`** (insertions; the
case `j = 0` is `SlabLocal.diagReflectAut`). -/
theorem SlabLocal.diagReflectAut_slab {h N : ℕ} (hm : m = N * h) {j : ℕ} (hj : j + 1 ≤ 2 * N)
    {G : ConfigEven s (QuotientAddGroup.mk' Γ) r} (hG : SlabLocal hdvd s r h j G) :
    SlabLocal hdvd s r h (2 * N - 1 - j) (AffineSignedPerm.diagReflectAut hτσ hmem hdvd hγ hγγ G) :=
  (IsLocalIns.reflectAut (MirrorHeight.diagonalOf hτσ m hmem hdvd 0).toChamberSplit.refl
    (MirrorHeight.diagonalOf hτσ m hmem hdvd 0).toChamberSplit.normal_dvd hγ hγγ
    hG).mono (fun _ hc ↦ mem_diagSlabCells_of_reflect hdvd hτσ hmem hm hj hc)
    (fun _ hc ↦ mem_diagSlabCells_of_reflect hdvd hτσ hmem hm hj hc)
    (fun _ hx ↦ mem_diagSlabSites_of_reflect hdvd hτσ hmem hm hj hx)

open Classical in
/-- **The wall `ℓ = 0` conjugates the functional of slab-local products** ([QED3]
`eq:reg-reflected-functional`, QED3.tex 31a47c5 L1164–1167, with the moved seam): for a
background `τ₀` invariant under the reflection and even insertions `yᵢ` local in open slabs of
width `h` (`m = N h`), `Z_{τ₀ · seam}[Θ ∏ᵢ yᵢ] = conj Z_{τ₀ · seam}[∏ᵢ yᵢ]`. The reflected
background is the background times `d ε`, `ε = g_lev · (Λ ∘ θ) · Λ⁻¹`
(`MirrorHeight.reflectLinkField_seam`, `Λ` the level gauge of
`MirrorHeight.diagCoordSeam_eq_seam_mul_diagLevelGauge`), and every factor of `ε` is a constant
sign on each open slab (`levelGauge_seam_of_lt`, `levelGauge_seam_of_ge`,
`mem_diagSlabSites_of_reflect`). -/
theorem chamberFunctional_diagReflectAut_prod {h N : ℕ} (hm : m = N * h) (w : Fin (n + 2) → ℝ)
    (ρ M : ℝ) {τ₀ : CubicalCell ((Fin (n + 1) → ℤ) ⧸ Γ) (Fin (n + 1)) 1 → Circle}
    (hτ₀ : reflectLinkField
      (MirrorHeight.diagonalOf hτσ m hmem hdvd 0).photon.toLatticeReflection τ₀ = τ₀)
    (hr : 0 < r) {ι : Type*} (t : Finset ι) (y : ι → ConfigEven s (QuotientAddGroup.mk' Γ) r)
    (hy : ∀ i ∈ t, ∃ j, j + 1 ≤ 2 * N ∧ SlabLocal hdvd s r h j (y i)) :
    chamberFunctional (QuotientAddGroup.mk' Γ) γ w ρ M (τ₀ * diagCoordSeam τ σ hdvd) r
        (fun c ↦ (diagReflectAut hτσ hmem hdvd hγ hγγ (∏ i ∈ t, y i) c : _)) =
      starRingEnd ℂ (chamberFunctional (QuotientAddGroup.mk' Γ) γ w ρ M
        (τ₀ * diagCoordSeam τ σ hdvd) r (fun c ↦ ((∏ i ∈ t, y i) c : _))) := by
  set H := MirrorHeight.diagonalOf hτσ m hmem hdvd 0 with hH
  set Λ := diagLevelGauge hdvd (fun z : ZMod (2 * m) ↦
    if z.val ≤ ((m + 0 : ℤ) : ZMod (2 * m)).val then (-1 : Circle) else 1) with hΛ
  have hseam : diagCoordSeam τ σ hdvd = H.seam * gaugeLinkField (QuotientAddGroup.mk' Γ) Λ :=
    MirrorHeight.diagCoordSeam_eq_seam_mul_diagLevelGauge hτσ m hmem hdvd 0
  have hθτ : reflectLinkField H.photon.toLatticeReflection (τ₀ * diagCoordSeam τ σ hdvd) =
      τ₀ * H.seam * gaugeLinkField (QuotientAddGroup.mk' Γ) H.levelGauge *
        gaugeLinkField (QuotientAddGroup.mk' Γ) (Λ ∘ H.photon.toLatticeReflection.toFun) := by
    rw [hseam, reflectLinkField_mul, reflectLinkField_mul, hτ₀, H.reflectLinkField_seam,
      reflectLinkField_gaugeLinkField]
    simp only [mul_assoc]
  have hlg : ∀ j, j + 1 ≤ 2 * N → ∃ ε : Circle, ε * ε = 1 ∧
      ∀ x ∈ diagSlabSites hdvd h j, H.levelGauge x.1 = ε := by
    intro j hj
    refine ⟨1, mul_one 1, fun x hx ↦ ?_⟩
    obtain ⟨i, hi1, hih, hx⟩ := hx
    rw [MirrorHeight.levelGauge]
    refine ite_eq_right fun hx' ↦ ?_
    have h1 : (diagCoord τ σ 0 hdvd x.1).val = m := hx'
    rw [hx, val_slabLevel hm hj (by omega)] at h1
    by_cases hjN : j + 1 ≤ N
    · exact (slab_lt_of_lt hm hjN (by omega)).ne h1
    · exact (slab_gt_of_ge hm (by omega) hi1).ne' h1
  have hΛs : ∀ j, j + 1 ≤ 2 * N → ∃ ε : Circle, ε * ε = 1 ∧
      ∀ x ∈ diagSlabSites hdvd h j, Λ x.1 = ε := by
    intro j hj
    by_cases hjN : j + 1 ≤ N
    · exact ⟨-1, by simp, fun x hx ↦ levelGauge_seam_of_lt hdvd hm hjN hx⟩
    · exact ⟨1, mul_one 1, fun x hx ↦ levelGauge_seam_of_ge hdvd hm (by omega) hj hx⟩
  have hΛθ : ∀ j, j + 1 ≤ 2 * N → ∃ ε : Circle, ε * ε = 1 ∧
      ∀ x ∈ diagSlabSites hdvd h j, (Λ ∘ H.photon.toLatticeReflection.toFun) x.1 = ε := by
    intro j hj
    obtain ⟨ε, hε, hΛε⟩ := hΛs (2 * N - 1 - j) (by omega)
    refine ⟨ε, hε, fun x hx ↦ ?_⟩
    exact hΛε (chamberReflect H.photon.toLatticeReflection x)
      (mem_diagSlabSites_of_reflect hdvd hτσ hmem hm hj (by rwa [chamberReflect_chamberReflect]))
  have key := H.toChamberSplit.chamberFunctional_reflectFun hγ hγγ w ρ M
    (reflectLinkField H.toChamberSplit.refl (τ₀ * diagCoordSeam τ σ hdvd)) hr (∏ i ∈ t, y i)
  rw [reflectLinkField_reflectLinkField, MirrorHeight.toChamberSplit_refl, hθτ,
    chamberFunctional_gaugeAut, chamberFunctional_gaugeAut,
    gaugeAut_prod_isLocalIns t y hy hΛθ, gaugeAut_prod_isLocalIns t y hy hlg] at key
  refine key.trans (congrArg (starRingEnd ℂ) ?_)
  rw [hseam, ← mul_assoc τ₀, chamberFunctional_gaugeAut, gaugeAut_prod_isLocalIns t y hy hΛs]

omit [NeZero m] [DecidableEq s] in
include hτσ in
open Classical in
/-- **The translation up by one slab keeps a slab-local insertion slab-local**
(`SlabLocal.shiftAut`, `SlabLocal.of_add` past the last slab). -/
theorem SlabLocal.exists_diagShiftAut_inv {g N : ℕ} (hm : m = N * (2 * g)) {j : ℕ}
    (hj : j + 1 ≤ 2 * N)
    {G : ConfigEven s (QuotientAddGroup.mk' Γ) r} (hG : SlabLocal hdvd s r (2 * g) j G) :
    ∃ j', j' + 1 ≤ 2 * N ∧ SlabLocal hdvd s r (2 * g) j'
      ((AffineSignedPerm.diagShiftAut (s := s) (r := r) (τ := τ) (σ := σ) g)⁻¹ G) := by
  have e : (AffineSignedPerm.diagShiftAut (s := s) (r := r) (Γ := Γ) (τ := τ) (σ := σ) g)⁻¹ =
      AffineSignedPerm.shiftAut (1 • QuotientAddGroup.mk' Γ (diagStep (τ := τ) (σ := σ) g)) := by
    rw [← diagShiftAut_inv_pow, pow_one]
  have h := hG.shiftAut hdvd hτσ 1
  rw [e]
  by_cases hjN : j + 1 = 2 * N
  · refine ⟨0, by omega, SlabLocal.of_add hdvd hm ?_⟩
    rwa [zero_add, ← hjN]
  · exact ⟨j + 1, by omega, h⟩

omit [NeZero m] in
include hτσ in
open Classical in
/-- **The translations by whole slabs keep the functional of slab-local products**
(`chamberFunctional_shiftAut_prod`, iterated): `Z[T^{-k} ∏ᵢ yᵢ] = Z[∏ᵢ yᵢ]`. -/
theorem chamberFunctional_diagShiftAut_inv_pow_prod {g N : ℕ} (hm : m = N * (2 * g))
    (hg : g < m) {τ₀ : CubicalCell ((Fin (n + 1) → ℤ) ⧸ Γ) (Fin (n + 1)) 1 → Circle}
    (hτ₀T : pullbackLinkField (p := QuotientAddGroup.mk' Γ) (p' := QuotientAddGroup.mk' Γ)
      (LatticeIsometry.translate _ (QuotientAddGroup.mk' Γ (diagStep (τ := τ) (σ := σ) g))) τ₀ =
        τ₀)
    (w : Fin (n + 2) → ℝ) (ρ M : ℝ) (hr : 0 < r) {ι : Type*} (t : Finset ι) (k : ℕ) :
    ∀ y : ι → ConfigEven s (QuotientAddGroup.mk' Γ) r,
      (∀ i ∈ t, ∃ j, j + 1 ≤ 2 * N ∧ SlabLocal hdvd s r (2 * g) j (y i)) →
      chamberFunctional (QuotientAddGroup.mk' Γ) γ w ρ M (τ₀ * diagCoordSeam τ σ hdvd) r
          (fun c ↦ (((AffineSignedPerm.diagShiftAut (s := s) (r := r) (τ := τ) (σ := σ) g)⁻¹ ^ k)
            (∏ i ∈ t, y i) c : _)) =
        chamberFunctional (QuotientAddGroup.mk' Γ) γ w ρ M (τ₀ * diagCoordSeam τ σ hdvd) r
          (fun c ↦ ((∏ i ∈ t, y i) c : _)) := by
  induction k with
  | zero =>
    intro y _
    simp only [pow_zero, MulAut.one_apply]
  | succ k ih =>
    intro y hy
    have hy' : ∀ i ∈ t, ∃ j, j + 1 ≤ 2 * N ∧ SlabLocal hdvd s r (2 * g) j
        ((AffineSignedPerm.diagShiftAut (s := s) (r := r) (τ := τ) (σ := σ) g)⁻¹ (y i)) :=
      fun i hi ↦ by
        obtain ⟨j, hj, hyi⟩ := hy i hi
        exact hyi.exists_diagShiftAut_inv hτσ hdvd hm hj
    rw [pow_succ, MulAut.mul_apply, map_prod, ih _ hy', ← map_prod, diagShiftAut, inv_inv]
    exact chamberFunctional_shiftAut_prod (hτσ := hτσ) (hdvd := hdvd) hm hg hτ₀T w ρ M hr t y
      fun i hi ↦ (hy i hi).imp fun j hj ↦ ⟨by omega, hj.2⟩

omit [NeZero m] [DecidableEq s] in
include hτσ in
open Classical in
/-- The translations up by whole slabs keep a slab-local insertion slab-local. -/
theorem SlabLocal.exists_diagShiftAut_inv_pow {g N : ℕ} (hm : m = N * (2 * g)) (k : ℕ) {j : ℕ}
    (hj : j + 1 ≤ 2 * N) {G : ConfigEven s (QuotientAddGroup.mk' Γ) r}
    (hG : SlabLocal hdvd s r (2 * g) j G) :
    ∃ j', j' + 1 ≤ 2 * N ∧ SlabLocal hdvd s r (2 * g) j'
      (((AffineSignedPerm.diagShiftAut (s := s) (r := r) (τ := τ) (σ := σ) g)⁻¹ ^ k) G) := by
  induction k with
  | zero => exact ⟨j, hj, by simpa only [pow_zero, MulAut.one_apply] using hG⟩
  | succ k ih =>
    obtain ⟨j', hj', h'⟩ := ih
    rw [pow_succ', MulAut.mul_apply]
    exact h'.exists_diagShiftAut_inv hτσ hdvd hm hj'

include hτσ hmem in
open Classical in
/-- **The mirrors of the open slabs conjugate the functional of slab-local products** ([QED3]
`eq:reg-reflected-functional`, QED3.tex 31a47c5 L1164–1167, with the moved seam): for a background
`τ₀` invariant under the reflection `Θ` in `ℓ = 0` and under the translation `T` by one slab of
width `2g` (`m = N · 2g`), and every mirror `T^{-k₁} Θ T^{-k₂}` (the walls `ℓ ∈ 2gℤ` and the
mid-planes `ℓ ∈ g + 2gℤ`), `Z[T^{-k₁} Θ T^{-k₂} ∏ᵢ yᵢ] = conj Z[∏ᵢ yᵢ]` for even insertions `yᵢ`
local in the open slabs (`chamberFunctional_diagReflectAut_prod`,
`chamberFunctional_diagShiftAut_inv_pow_prod`). The diagonal analogue of
`chamberFunctional_cubicBackground_reflectFun_prod`. -/
theorem chamberFunctional_diagSlabMirror_prod {g N : ℕ} (hm : m = N * (2 * g)) (hg : g < m)
    {τ₀ : CubicalCell ((Fin (n + 1) → ℤ) ⧸ Γ) (Fin (n + 1)) 1 → Circle}
    (hτ₀ : reflectLinkField
      (MirrorHeight.diagonalOf hτσ m hmem hdvd 0).photon.toLatticeReflection τ₀ = τ₀)
    (hτ₀T : pullbackLinkField (p := QuotientAddGroup.mk' Γ) (p' := QuotientAddGroup.mk' Γ)
      (LatticeIsometry.translate _ (QuotientAddGroup.mk' Γ (diagStep (τ := τ) (σ := σ) g))) τ₀ =
        τ₀)
    (w : Fin (n + 2) → ℝ) (ρ M : ℝ) (hr : 0 < r) {ι : Type*} (t : Finset ι)
    (y : ι → ConfigEven s (QuotientAddGroup.mk' Γ) r)
    (hy : ∀ i ∈ t, ∃ j, j + 1 ≤ 2 * N ∧ SlabLocal hdvd s r (2 * g) j (y i)) (k₁ k₂ : ℕ) :
    chamberFunctional (QuotientAddGroup.mk' Γ) γ w ρ M (τ₀ * diagCoordSeam τ σ hdvd) r
        (fun c ↦ (((AffineSignedPerm.diagShiftAut (s := s) (r := r) (τ := τ) (σ := σ) g)⁻¹ ^ k₁ *
          diagReflectAut hτσ hmem hdvd hγ hγγ *
            (AffineSignedPerm.diagShiftAut (s := s) (r := r) (τ := τ) (σ := σ) g)⁻¹ ^ k₂ :
              MulAut (ConfigEven s (QuotientAddGroup.mk' Γ) r)) (∏ i ∈ t, y i) c : _)) =
      starRingEnd ℂ (chamberFunctional (QuotientAddGroup.mk' Γ) γ w ρ M
        (τ₀ * diagCoordSeam τ σ hdvd) r (fun c ↦ ((∏ i ∈ t, y i) c : _))) := by
  set T := AffineSignedPerm.diagShiftAut (s := s) (r := r) (Γ := Γ) (τ := τ) (σ := σ) g with hT
  have hy₂ : ∀ i ∈ t, ∃ j, j + 1 ≤ 2 * N ∧ SlabLocal hdvd s r (2 * g) j ((T⁻¹ ^ k₂) (y i)) :=
    fun i hi ↦ by
      obtain ⟨j, hj, hyi⟩ := hy i hi
      exact hyi.exists_diagShiftAut_inv_pow hτσ hdvd hm k₂ hj
  have hyΘ : ∀ i ∈ t, ∃ j, j + 1 ≤ 2 * N ∧ SlabLocal hdvd s r (2 * g) j
      (diagReflectAut hτσ hmem hdvd hγ hγγ ((T⁻¹ ^ k₂) (y i))) := fun i hi ↦ by
    obtain ⟨j, hj, hyi⟩ := hy₂ i hi
    exact ⟨2 * N - 1 - j, by omega, hyi.diagReflectAut_slab hτσ hmem hdvd hγ hγγ hm hj⟩
  rw [MulAut.mul_apply, MulAut.mul_apply, map_prod, map_prod,
    chamberFunctional_diagShiftAut_inv_pow_prod hτσ hdvd hm hg hτ₀T w ρ M hr t k₁ _ hyΘ,
    ← map_prod, chamberFunctional_diagReflectAut_prod hτσ hmem hdvd hγ hγγ hm w ρ M hτ₀ hr t _ hy₂,
    ← map_prod, chamberFunctional_diagShiftAut_inv_pow_prod hτσ hdvd hm hg hτ₀T w ρ M hr t k₂ y hy]

include hτσ hmem in
open Classical in
/-- **The mid-plane mirror of a slab conjugates the functional of slab-local products**: the
mirror `T^{-(j+1)} Θ T^j` of the slab `j` (the slab move `slabMove N T Θ j j` of an odd base
layer `j`, `MeasureTheory.GibbsMeasure.slabMove`) is the mirror `T^{-(j+1)} Θ T^{-(2N-1) j}` of
`chamberFunctional_diagSlabMirror_prod` (`T^{2N} = 1`, `pow_eq_inv_pow_mul_of_pow_eq_one`). -/
theorem chamberFunctional_diagMidReflect_prod {g N : ℕ} (hm : m = N * (2 * g)) (hg : g < m)
    {τ₀ : CubicalCell ((Fin (n + 1) → ℤ) ⧸ Γ) (Fin (n + 1)) 1 → Circle}
    (hτ₀ : reflectLinkField
      (MirrorHeight.diagonalOf hτσ m hmem hdvd 0).photon.toLatticeReflection τ₀ = τ₀)
    (hτ₀T : pullbackLinkField (p := QuotientAddGroup.mk' Γ) (p' := QuotientAddGroup.mk' Γ)
      (LatticeIsometry.translate _ (QuotientAddGroup.mk' Γ (diagStep (τ := τ) (σ := σ) g))) τ₀ =
        τ₀)
    (w : Fin (n + 2) → ℝ) (ρ M : ℝ) (hr : 0 < r) {ι : Type*} (t : Finset ι)
    (y : ι → ConfigEven s (QuotientAddGroup.mk' Γ) r)
    (hy : ∀ i ∈ t, ∃ j, j + 1 ≤ 2 * N ∧ SlabLocal hdvd s r (2 * g) j (y i)) (j : ℕ) :
    chamberFunctional (QuotientAddGroup.mk' Γ) γ w ρ M (τ₀ * diagCoordSeam τ σ hdvd) r
        (fun c ↦ (((AffineSignedPerm.diagShiftAut (s := s) (r := r) (τ := τ) (σ := σ) g)⁻¹ ^
          (j + 1) * diagReflectAut hτσ hmem hdvd hγ hγγ *
            AffineSignedPerm.diagShiftAut (s := s) (r := r) (τ := τ) (σ := σ) g ^ j :
              MulAut (ConfigEven s (QuotientAddGroup.mk' Γ) r)) (∏ i ∈ t, y i) c : _)) =
      starRingEnd ℂ (chamberFunctional (QuotientAddGroup.mk' Γ) γ w ρ M
        (τ₀ * diagCoordSeam τ σ hdvd) r (fun c ↦ ((∏ i ∈ t, y i) c : _))) := by
  have hN : 0 < 2 * N := by
    rcases Nat.eq_zero_or_pos N with h | h
    · exact absurd (by rw [hm, h, zero_mul]) (NeZero.ne m)
    · omega
  rw [pow_eq_inv_pow_mul_of_pow_eq_one hN (diagShiftAut_pow hmem hm) j]
  exact chamberFunctional_diagSlabMirror_prod hτσ hmem hdvd hγ hγγ hm hg hτ₀ hτ₀T w ρ M hr t y hy
    (j + 1) ((2 * N - 1) * j)

end DiagonalSlabReflection

end AffineSignedPerm

/-! ### The coordinate link mirrors -/

namespace AffineSignedPerm.MirrorHeight

open LatticeGauge

variable {n : ℕ} {Γ : AddSubgroup (Fin (n + 1) → ℤ)} {μ : Fin (n + 1)} {m : ℕ} [NeZero m]
  (hneg : Γ.map (axisNeg μ).toAddMonoidHom = Γ) (hdvd : ∀ γ ∈ Γ, ((2 * m : ℕ) : ℤ) ∣ γ μ)
  (hmem : ((2 * m : ℕ) : ℤ) • (Pi.single μ 1 : Fin (n + 1) → ℤ) ∈ Γ)

open Classical in
/-- The level gauge of the link mirror is trivial: the heights `2 x_μ + 1` are odd, the far level
`2m` is even. -/
theorem axisLinkOf_levelGauge (x : (Fin (n + 1) → ℤ) ⧸ Γ) :
    (axisLinkOf μ hneg hdvd hmem).levelGauge x = 1 := by
  rw [MirrorHeight.levelGauge]
  refine ite_eq_right fun hx ↦ ?_
  rw [val_axisLinkOf_height, axisLinkOf_period] at hx
  omega

end AffineSignedPerm.MirrorHeight

namespace AffineSignedPerm

open LatticeGauge AbelianGauge MirrorHeight

section AxisLinkSlabReflection

variable {n : ℕ} {Γ : AddSubgroup (Fin (n + 1) → ℤ)} [Fintype ((Fin (n + 1) → ℤ) ⧸ Γ)]
  {μ : Fin (n + 1)} {m : ℕ} [NeZero m]
  (hneg : Γ.map (axisNeg μ).toAddMonoidHom = Γ) (hdvd : ∀ γ ∈ Γ, ((2 * m : ℕ) : ℤ) ∣ γ μ)
  (hmem : ((2 * m : ℕ) : ℤ) • (Pi.single μ 1 : Fin (n + 1) → ℤ) ∈ Γ)
  {s : Type*} [Fintype s] [DecidableEq s]
  [LinearOrder ((((Fin (n + 1) → ℤ) ⧸ Γ) × SignedPerm (Fin (n + 1))) × s)] {r : ℝ}
  {γ : Fin (n + 1) → Matrix s s ℂ} (hγ : ∀ ν, (γ ν).IsHermitian)
  (hγγ : ∀ ν ρ, γ ν * γ ρ + γ ρ * γ ν = if ν = ρ then 2 else 0)

open Classical in
/-- **The link reflection moves the link slab `j` to the link slab `2N - 1 - j`** (insertions;
the case `j = 0` is `AxisLinkSlabLocal.axisLinkReflectAut`). -/
theorem AxisLinkSlabLocal.axisLinkReflectAut_slab {h N : ℕ} (hm : m = N * h) {j : ℕ}
    (hj : j + 1 ≤ 2 * N) {G : ConfigEven s (QuotientAddGroup.mk' Γ) r}
    (hG : AxisLinkSlabLocal hdvd s r h j G) :
    AxisLinkSlabLocal hdvd s r h (2 * N - 1 - j)
      (AffineSignedPerm.axisLinkReflectAut hneg hdvd hmem hγ hγγ G) :=
  (IsLocalIns.reflectAut (axisLinkOf μ hneg hdvd hmem).toChamberSplit.refl
    (axisLinkOf μ hneg hdvd hmem).toChamberSplit.normal_dvd hγ hγγ hG).mono
    (fun _ hc ↦ mem_axisLinkSlabCells_of_reflect hneg hdvd hmem hm hj hc)
    (fun _ hc ↦ mem_axisLinkSlabCells_of_reflect hneg hdvd hmem hm hj hc)
    (fun _ hx ↦ mem_axisLinkSlabSites_of_reflect hneg hdvd hmem hm hj hx)

open Classical in
/-- **The link mirror `x_μ = -1/2` conjugates the functional of link-slab-local products**
([QED3] `eq:reg-reflected-functional`, QED3.tex 31a47c5 L1164–1167, with the moved seam): for a
background `τ₀` invariant under the reflection and even insertions `yᵢ` local in link slabs of
width `h` (`m = N h`), `Z_{τ₀ · seam}[Θ ∏ᵢ yᵢ] = conj Z_{τ₀ · seam}[∏ᵢ yᵢ]`. The reflected
background is the background times `d ε`, `ε = g_lev · (Λ ∘ θ) · Λ⁻¹` (`Λ` the level gauge of
`MirrorHeight.axisCoordSeam_eq_linkSeam_mul_axisLevelGauge`, `g_lev = 1`), a constant sign on
each link slab. -/
theorem chamberFunctional_axisLinkReflectAut_prod {h N : ℕ} (hm : m = N * h)
    (w : Fin (n + 2) → ℝ) (ρ M : ℝ)
    {τ₀ : CubicalCell ((Fin (n + 1) → ℤ) ⧸ Γ) (Fin (n + 1)) 1 → Circle}
    (hτ₀ : reflectLinkField (axisLinkOf μ hneg hdvd hmem).photon.toLatticeReflection τ₀ = τ₀)
    (hr : 0 < r) {ι : Type*} (t : Finset ι) (y : ι → ConfigEven s (QuotientAddGroup.mk' Γ) r)
    (hy : ∀ i ∈ t, ∃ j, j + 1 ≤ 2 * N ∧ AxisLinkSlabLocal hdvd s r h j (y i)) :
    chamberFunctional (QuotientAddGroup.mk' Γ) γ w ρ M (τ₀ * axisCoordSeam μ hdvd) r
        (fun c ↦ (axisLinkReflectAut hneg hdvd hmem hγ hγγ (∏ i ∈ t, y i) c : _)) =
      starRingEnd ℂ (chamberFunctional (QuotientAddGroup.mk' Γ) γ w ρ M
        (τ₀ * axisCoordSeam μ hdvd) r (fun c ↦ ((∏ i ∈ t, y i) c : _))) := by
  set H := axisLinkOf μ hneg hdvd hmem with hH
  set Λ := axisLevelGauge hdvd (fun z : ZMod (2 * m) ↦
    if z.val < m then (-1 : Circle) else 1) with hΛ
  have hseam : axisCoordSeam μ hdvd = H.seam * gaugeLinkField (QuotientAddGroup.mk' Γ) Λ :=
    MirrorHeight.axisCoordSeam_eq_linkSeam_mul_axisLevelGauge hneg hdvd hmem
  have hθτ : reflectLinkField H.photon.toLatticeReflection (τ₀ * axisCoordSeam μ hdvd) =
      τ₀ * H.seam * gaugeLinkField (QuotientAddGroup.mk' Γ) H.levelGauge *
        gaugeLinkField (QuotientAddGroup.mk' Γ) (Λ ∘ H.photon.toLatticeReflection.toFun) := by
    rw [hseam, reflectLinkField_mul, reflectLinkField_mul, hτ₀, H.reflectLinkField_seam,
      reflectLinkField_gaugeLinkField]
    simp only [mul_assoc]
  have hlg : ∀ j, j + 1 ≤ 2 * N → ∃ ε : Circle, ε * ε = 1 ∧
      ∀ x ∈ axisLinkSlabSites hdvd h j, H.levelGauge x.1 = ε :=
    fun _ _ ↦ ⟨1, mul_one 1, fun x _ ↦ MirrorHeight.axisLinkOf_levelGauge hneg hdvd hmem x.1⟩
  have hΛs : ∀ j, j + 1 ≤ 2 * N → ∃ ε : Circle, ε * ε = 1 ∧
      ∀ x ∈ axisLinkSlabSites hdvd h j, Λ x.1 = ε := by
    intro j hj
    by_cases hjN : j + 1 ≤ N
    · exact ⟨-1, by simp, fun x hx ↦ axisLevelGauge_linkSeam_of_lt hdvd hm hjN hx⟩
    · exact ⟨1, mul_one 1, fun x hx ↦ axisLevelGauge_linkSeam_of_ge hdvd hm (by omega) hj hx⟩
  have hΛθ : ∀ j, j + 1 ≤ 2 * N → ∃ ε : Circle, ε * ε = 1 ∧
      ∀ x ∈ axisLinkSlabSites hdvd h j, (Λ ∘ H.photon.toLatticeReflection.toFun) x.1 = ε := by
    intro j hj
    obtain ⟨ε, hε, hΛε⟩ := hΛs (2 * N - 1 - j) (by omega)
    refine ⟨ε, hε, fun x hx ↦ ?_⟩
    exact hΛε (chamberReflect H.photon.toLatticeReflection x)
      (mem_axisLinkSlabSites_of_reflect hneg hdvd hmem hm hj
        (by rwa [chamberReflect_chamberReflect]))
  have key := H.toChamberSplit.chamberFunctional_reflectFun hγ hγγ w ρ M
    (reflectLinkField H.toChamberSplit.refl (τ₀ * axisCoordSeam μ hdvd)) hr (∏ i ∈ t, y i)
  rw [reflectLinkField_reflectLinkField, MirrorHeight.toChamberSplit_refl, hθτ,
    chamberFunctional_gaugeAut, chamberFunctional_gaugeAut,
    gaugeAut_prod_isLocalIns t y hy hΛθ, gaugeAut_prod_isLocalIns t y hy hlg] at key
  refine key.trans (congrArg (starRingEnd ℂ) ?_)
  rw [hseam, ← mul_assoc τ₀, chamberFunctional_gaugeAut, gaugeAut_prod_isLocalIns t y hy hΛs]

omit [NeZero m] [DecidableEq s] in
open Classical in
/-- **The translation up by one link slab keeps a link-slab-local insertion link-slab-local**
(`AxisLinkSlabLocal.shiftAut`, `AxisLinkSlabLocal.of_add` past the last slab). -/
theorem AxisLinkSlabLocal.exists_axisShiftAut_inv {g N : ℕ} (hm : m = N * g) {j : ℕ}
    (hj : j + 1 ≤ 2 * N) {G : ConfigEven s (QuotientAddGroup.mk' Γ) r}
    (hG : AxisLinkSlabLocal hdvd s r g j G) :
    ∃ j', j' + 1 ≤ 2 * N ∧ AxisLinkSlabLocal hdvd s r g j'
      ((axisShiftAut (s := s) (r := r) (Γ := Γ) μ g)⁻¹ G) := by
  have e : (axisShiftAut (s := s) (r := r) (Γ := Γ) μ g)⁻¹ =
      AffineSignedPerm.shiftAut (1 • QuotientAddGroup.mk' Γ (axisStep μ g)) := by
    rw [← axisShiftAut_inv_pow, pow_one]
  have h := hG.shiftAut hdvd 1
  rw [e]
  by_cases hjN : j + 1 = 2 * N
  · refine ⟨0, by omega, AxisLinkSlabLocal.of_add hdvd hm ?_⟩
    rwa [zero_add, ← hjN]
  · exact ⟨j + 1, by omega, h⟩

omit [NeZero m] [DecidableEq s] in
open Classical in
/-- The translations up by whole link slabs keep a link-slab-local insertion link-slab-local. -/
theorem AxisLinkSlabLocal.exists_axisShiftAut_inv_pow {g N : ℕ} (hm : m = N * g) (k : ℕ)
    {j : ℕ} (hj : j + 1 ≤ 2 * N) {G : ConfigEven s (QuotientAddGroup.mk' Γ) r}
    (hG : AxisLinkSlabLocal hdvd s r g j G) :
    ∃ j', j' + 1 ≤ 2 * N ∧ AxisLinkSlabLocal hdvd s r g j'
      (((axisShiftAut (s := s) (r := r) (Γ := Γ) μ g)⁻¹ ^ k) G) := by
  induction k with
  | zero => exact ⟨j, hj, by simpa only [pow_zero, MulAut.one_apply] using hG⟩
  | succ k ih =>
    obtain ⟨j', hj', h'⟩ := ih
    rw [pow_succ', MulAut.mul_apply]
    exact h'.exists_axisShiftAut_inv hdvd hm hj'

omit [NeZero m] in
open Classical in
/-- **The translations by whole link slabs keep the functional of link-slab-local products**
(`chamberFunctional_axisShift_prod_link`, iterated): `Z[T^{-k} ∏ᵢ yᵢ] = Z[∏ᵢ yᵢ]`. -/
theorem chamberFunctional_axisShiftAut_inv_pow_prod_link {g N : ℕ} (hm : m = N * g)
    (hg : g < 2 * m) {τ₀ : CubicalCell ((Fin (n + 1) → ℤ) ⧸ Γ) (Fin (n + 1)) 1 → Circle}
    (hτ₀T : pullbackLinkField (p := QuotientAddGroup.mk' Γ) (p' := QuotientAddGroup.mk' Γ)
      (LatticeIsometry.translate _ (QuotientAddGroup.mk' Γ (axisStep μ g))) τ₀ = τ₀)
    (w : Fin (n + 2) → ℝ) (ρ M : ℝ) (hr : 0 < r) {ι : Type*} (t : Finset ι) (k : ℕ) :
    ∀ y : ι → ConfigEven s (QuotientAddGroup.mk' Γ) r,
      (∀ i ∈ t, ∃ j, j + 1 ≤ 2 * N ∧ AxisLinkSlabLocal hdvd s r g j (y i)) →
      chamberFunctional (QuotientAddGroup.mk' Γ) γ w ρ M (τ₀ * axisCoordSeam μ hdvd) r
          (fun c ↦ (((axisShiftAut (s := s) (r := r) μ g)⁻¹ ^ k) (∏ i ∈ t, y i) c : _)) =
        chamberFunctional (QuotientAddGroup.mk' Γ) γ w ρ M (τ₀ * axisCoordSeam μ hdvd) r
          (fun c ↦ ((∏ i ∈ t, y i) c : _)) := by
  induction k with
  | zero =>
    intro y _
    simp only [pow_zero, MulAut.one_apply]
  | succ k ih =>
    intro y hy
    have hy' : ∀ i ∈ t, ∃ j, j + 1 ≤ 2 * N ∧ AxisLinkSlabLocal hdvd s r g j
        ((axisShiftAut (s := s) (r := r) μ g)⁻¹ (y i)) := fun i hi ↦ by
      obtain ⟨j, hj, hyi⟩ := hy i hi
      exact hyi.exists_axisShiftAut_inv hdvd hm hj
    rw [pow_succ, MulAut.mul_apply, map_prod, ih _ hy', ← map_prod, axisShiftAut, inv_inv]
    exact chamberFunctional_axisShift_prod_link hdvd hm hg hτ₀T w ρ M hr t y hy

open Classical in
/-- **The mirrors of the link slabs conjugate the functional of link-slab-local products**
([QED3] `eq:reg-reflected-functional`, QED3.tex 31a47c5 L1164–1167, with the moved seam): for a
background `τ₀` invariant under the reflection `Θ` in `x_μ = -1/2` and under the translation `T`
by one link slab of width `g` (`m = N g`), and every mirror `T^{-k₁} Θ T^{-k₂}` (the link planes
`x_μ ∈ gℤ - 1/2` and the mid-planes of the link slabs),
`Z[T^{-k₁} Θ T^{-k₂} ∏ᵢ yᵢ] = conj Z[∏ᵢ yᵢ]` for even insertions `yᵢ` local in the link slabs. -/
theorem chamberFunctional_axisLinkSlabMirror_prod {g N : ℕ} (hm : m = N * g) (hg : g < 2 * m)
    {τ₀ : CubicalCell ((Fin (n + 1) → ℤ) ⧸ Γ) (Fin (n + 1)) 1 → Circle}
    (hτ₀ : reflectLinkField (axisLinkOf μ hneg hdvd hmem).photon.toLatticeReflection τ₀ = τ₀)
    (hτ₀T : pullbackLinkField (p := QuotientAddGroup.mk' Γ) (p' := QuotientAddGroup.mk' Γ)
      (LatticeIsometry.translate _ (QuotientAddGroup.mk' Γ (axisStep μ g))) τ₀ = τ₀)
    (w : Fin (n + 2) → ℝ) (ρ M : ℝ) (hr : 0 < r) {ι : Type*} (t : Finset ι)
    (y : ι → ConfigEven s (QuotientAddGroup.mk' Γ) r)
    (hy : ∀ i ∈ t, ∃ j, j + 1 ≤ 2 * N ∧ AxisLinkSlabLocal hdvd s r g j (y i)) (k₁ k₂ : ℕ) :
    chamberFunctional (QuotientAddGroup.mk' Γ) γ w ρ M (τ₀ * axisCoordSeam μ hdvd) r
        (fun c ↦ (((axisShiftAut (s := s) (r := r) μ g)⁻¹ ^ k₁ *
          axisLinkReflectAut hneg hdvd hmem hγ hγγ * (axisShiftAut (s := s) (r := r) μ g)⁻¹ ^ k₂ :
            MulAut (ConfigEven s (QuotientAddGroup.mk' Γ) r)) (∏ i ∈ t, y i) c : _)) =
      starRingEnd ℂ (chamberFunctional (QuotientAddGroup.mk' Γ) γ w ρ M
        (τ₀ * axisCoordSeam μ hdvd) r (fun c ↦ ((∏ i ∈ t, y i) c : _))) := by
  set T := axisShiftAut (s := s) (r := r) (Γ := Γ) μ g with hT
  have hy₂ : ∀ i ∈ t, ∃ j, j + 1 ≤ 2 * N ∧ AxisLinkSlabLocal hdvd s r g j ((T⁻¹ ^ k₂) (y i)) :=
    fun i hi ↦ by
      obtain ⟨j, hj, hyi⟩ := hy i hi
      exact hyi.exists_axisShiftAut_inv_pow hdvd hm k₂ hj
  have hyΘ : ∀ i ∈ t, ∃ j, j + 1 ≤ 2 * N ∧ AxisLinkSlabLocal hdvd s r g j
      (axisLinkReflectAut hneg hdvd hmem hγ hγγ ((T⁻¹ ^ k₂) (y i))) := fun i hi ↦ by
    obtain ⟨j, hj, hyi⟩ := hy₂ i hi
    exact ⟨2 * N - 1 - j, by omega, hyi.axisLinkReflectAut_slab hneg hdvd hmem hγ hγγ hm hj⟩
  rw [MulAut.mul_apply, MulAut.mul_apply, map_prod, map_prod,
    chamberFunctional_axisShiftAut_inv_pow_prod_link hdvd hm hg hτ₀T w ρ M hr t k₁ _ hyΘ,
    ← map_prod, chamberFunctional_axisLinkReflectAut_prod hneg hdvd hmem hγ hγγ hm w ρ M hτ₀ hr t _
      hy₂, ← map_prod,
    chamberFunctional_axisShiftAut_inv_pow_prod_link hdvd hm hg hτ₀T w ρ M hr t k₂ y hy]

open Classical in
open scoped ComplexOrder in
/-- **Reflection positivity at the coordinate link mirror `x_μ = -1/2` on the upper link slabs**
(the positivity companion of `norm_chamberFunctional_axisLinkReflectAut_mul_sq_le`), for a
background `τ₀` invariant under the reflection and trivial on the cut links: `0 ≤ Z(Θ x · x)` for
an even insertion `x` local in the upper link slabs, `Z` with background `τ₀ · axisCoordSeam`
(`ChamberMirror.chamberFunctional_reflectAut_mul_nonneg`). -/
theorem chamberFunctional_axisLinkReflectAut_mul_nonneg {h N : ℕ} (hm : m = N * h)
    {w : Fin (n + 2) → ℝ} {ρ : ℝ} (hw : ∀ i, 0 ≤ w i) (hρ : |ρ| ≤ 1) (M : ℝ)
    {τ₀ : CubicalCell ((Fin (n + 1) → ℤ) ⧸ Γ) (Fin (n + 1)) 1 → Circle}
    (hτ₀ : reflectLinkField (axisLinkOf μ hneg hdvd hmem).photon.toLatticeReflection τ₀ = τ₀)
    (hτ₀cut : ∀ b ∈ (axisLinkOf μ hneg hdvd hmem).photon.toLatticeReflection.cut 1, τ₀ b = 1)
    (hr : 0 < r) {x : ConfigEven s (QuotientAddGroup.mk' Γ) r}
    (hx : IsLocalIns {c | ∃ j, j + 1 ≤ N ∧ c ∈ axisLinkSlabCells hdvd h j}
      {c | ∃ j, j + 1 ≤ N ∧ c ∈ axisLinkSlabCells hdvd h j}
      {u | ∃ j, j + 1 ≤ N ∧ u ∈ axisLinkSlabSites hdvd h j} x) :
    0 ≤ chamberFunctional (QuotientAddGroup.mk' Γ) γ w ρ M (τ₀ * axisCoordSeam μ hdvd) r
        (fun c ↦ ((axisLinkReflectAut hneg hdvd hmem hγ hγγ x * x) c : _)) := by
  have hseam : τ₀ * axisCoordSeam μ hdvd =
      τ₀ * (axisLinkOf μ hneg hdvd hmem).toChamberMirror.seam *
        gaugeLinkField (QuotientAddGroup.mk' Γ) (axisLevelGauge hdvd fun z : ZMod (2 * m) ↦
          if z.val < m then (-1 : Circle) else 1) := by
    rw [axisCoordSeam_eq_linkSeam_mul_axisLevelGauge hneg hdvd hmem, ← mul_assoc]
    rfl
  rw [hseam]
  refine (axisLinkOf μ hneg hdvd hmem).toChamberMirror
    |>.chamberFunctional_reflectAut_mul_nonneg hγ hγγ hw hρ M hτ₀ hτ₀cut hr _
      (fun c hc ↦ ?_) (fun c hc ↦ ?_) (fun u hu ↦ ?_) (ε₁ := (-1)⁻¹) (by simp) (fun u hu ↦ ?_)
      (ε₂ := 1⁻¹) (by simp) (fun u hu ↦ ?_) (mul_one 1) (fun u _ ↦ ?_) (mul_one 1)
      (fun u _ ↦ ?_) hx
  · obtain ⟨j, hj, hc⟩ := hc
    exact mem_upper_of_mem_axisLinkSlabCells hneg hdvd hmem hm hj hc
  · obtain ⟨j, hj, hc⟩ := hc
    exact mem_upper_of_mem_axisLinkSlabCells hneg hdvd hmem hm hj hc
  · obtain ⟨j, hj, hu⟩ := hu
    exact mem_upper_of_mem_axisLinkSlabSites hneg hdvd hmem hm hj hu
  · obtain ⟨j, hj, hu⟩ := hu
    rw [axisLevelGauge_linkSeam_of_lt hdvd hm hj hu]
  · obtain ⟨j, hj, hu⟩ := hu
    rw [axisLevelGauge_linkSeam_of_ge hdvd hm (j := 2 * N - 1 - j) (by omega) (by omega)
      (mem_axisLinkSlabSites_of_reflect hneg hdvd hmem hm (by omega) hu)]
  · exact axisLinkOf_gauge hneg hdvd hmem u
  · exact axisLinkOf_gauge hneg hdvd hmem u

open Classical in
open scoped ComplexOrder in
/-- **Reflection positivity at the coordinate site mirror `x_μ = 0` on the open upper slabs**
(the positivity companion of `norm_chamberFunctional_axisReflectAut_mul_sq_le`), for a background
`τ₀` invariant under the reflection (the site mirror cuts no link): `0 ≤ Z(Θ x · x)` for an even
insertion `x` local in the open upper slabs, `Z` with background `τ₀ · axisCoordSeam`
(`ChamberMirror.chamberFunctional_reflectAut_mul_nonneg`). -/
theorem chamberFunctional_axisReflectAut_mul_nonneg {h N : ℕ} (hm : m = N * h)
    {w : Fin (n + 2) → ℝ} {ρ : ℝ} (hw : ∀ i, 0 ≤ w i) (hρ : |ρ| ≤ 1) (M : ℝ)
    {τ₀ : CubicalCell ((Fin (n + 1) → ℤ) ⧸ Γ) (Fin (n + 1)) 1 → Circle}
    (hτ₀ : reflectLinkField (axisOf μ hneg hdvd hmem).photon.toLatticeReflection τ₀ = τ₀)
    (hr : 0 < r) {x : ConfigEven s (QuotientAddGroup.mk' Γ) r}
    (hx : IsLocalIns {c | ∃ j, j + 1 ≤ N ∧ c ∈ axisSlabCells hdvd h j}
      {c | ∃ j, j + 1 ≤ N ∧ c ∈ axisSlabCells hdvd h j}
      {u | ∃ j, j + 1 ≤ N ∧ u ∈ axisSlabSites hdvd h j} x) :
    0 ≤ chamberFunctional (QuotientAddGroup.mk' Γ) γ w ρ M (τ₀ * axisCoordSeam μ hdvd) r
        (fun c ↦ ((axisReflectAut hneg hdvd hmem hγ hγγ x * x) c : _)) := by
  have hseam : τ₀ * axisCoordSeam μ hdvd =
      τ₀ * (axisOf μ hneg hdvd hmem).toChamberMirror.seam *
        gaugeLinkField (QuotientAddGroup.mk' Γ) (axisLevelGauge hdvd fun z : ZMod (2 * m) ↦
          if z.val ≤ m then (-1 : Circle) else 1) := by
    rw [axisCoordSeam_eq_seam_mul_axisLevelGauge hneg hdvd hmem, ← mul_assoc]
    rfl
  rw [hseam]
  refine (axisOf μ hneg hdvd hmem).toChamberMirror
    |>.chamberFunctional_reflectAut_mul_nonneg hγ hγγ hw hρ M hτ₀
      (fun b hb ↦ (not_mem_cut_axisOf hneg hdvd hmem b hb).elim) hr _
      (fun c hc ↦ ?_) (fun c hc ↦ ?_) (fun u hu ↦ ?_) (ε₁ := (-1)⁻¹) (by simp) (fun u hu ↦ ?_)
      (ε₂ := 1⁻¹) (by simp) (fun u hu ↦ ?_) (mul_one 1) (fun u hu ↦ ?_) (mul_one 1)
      (fun u hu ↦ ?_) hx
  · obtain ⟨j, hj, hc⟩ := hc
    exact mem_upper_of_mem_axisSlabCells hneg hdvd hmem hm hj hc
  · obtain ⟨j, hj, hc⟩ := hc
    exact mem_upper_of_mem_axisSlabCells hneg hdvd hmem hm hj hc
  · obtain ⟨j, hj, hu⟩ := hu
    exact mem_upper_of_mem_axisSlabSites hneg hdvd hmem hm hj hu
  · obtain ⟨j, hj, hu⟩ := hu
    rw [axisLevelGauge_seam_of_lt hdvd hm hj hu]
  · obtain ⟨j, hj, hu⟩ := hu
    rw [axisLevelGauge_seam_of_ge hdvd hm (j := 2 * N - 1 - j) (by omega) (by omega)
      (mem_axisSlabSites_of_reflect hneg hdvd hmem hm (by omega) hu)]
  · obtain ⟨j, hj, hu⟩ := hu
    exact gauge_axisOf_of_mem_axisSlabSites hneg hdvd hmem hm (by omega) hu
  · obtain ⟨j, hj, hu⟩ := hu
    exact gauge_axisOf_of_mem_axisSlabSites hneg hdvd hmem hm (j := 2 * N - 1 - j)
      (by omega) (mem_axisSlabSites_of_reflect hneg hdvd hmem hm (by omega) hu)

end AxisLinkSlabReflection

/-! ### Commuting reflections and translations of orthogonal directions -/

section DiagAxisLinkCommute

variable {n : ℕ} {Γ : AddSubgroup (Fin (n + 1) → ℤ)} [Fintype ((Fin (n + 1) → ℤ) ⧸ Γ)]
  {τ σ μ : Fin (n + 1)} (hτσ : τ ≠ σ) (hμτ : μ ≠ τ) (hμσ : μ ≠ σ) {m m' : ℕ} [NeZero m]
  [NeZero m'] (hmem : (m : ℤ) • (Pi.single τ 1 - Pi.single σ 1 : Fin (n + 1) → ℤ) ∈ Γ)
  (hdvd : ∀ γ ∈ Γ, (2 * m : ℤ) ∣ γ τ - γ σ)
  (hneg : Γ.map (axisNeg μ).toAddMonoidHom = Γ) (hdvd' : ∀ γ ∈ Γ, ((2 * m' : ℕ) : ℤ) ∣ γ μ)
  (hmem' : ((2 * m' : ℕ) : ℤ) • (Pi.single μ 1 : Fin (n + 1) → ℤ) ∈ Γ)
  {s : Type*} [Fintype s] [DecidableEq s] {r : ℝ}
  {γ : Fin (n + 1) → Matrix s s ℂ} (hγ : ∀ ν, (γ ν).IsHermitian)
  (hγγ : ∀ ν ρ, γ ν * γ ρ + γ ρ * γ ν = if ν = ρ then 2 else 0)

omit [NeZero m] [NeZero m'] [Fintype s] [DecidableEq s] in
/-- **Translations commute.** -/
theorem commute_diagShiftAut_axisShiftAut (g g' : ℕ) :
    Commute (diagShiftAut (s := s) (r := r) (Γ := Γ) (τ := τ) (σ := σ) g)
      (axisShiftAut (s := s) (r := r) (Γ := Γ) μ g') := by
  have h : Commute (shiftAut (s := s) (p := QuotientAddGroup.mk' Γ) (r := r)
      (QuotientAddGroup.mk' Γ (diagStep (τ := τ) (σ := σ) g)))
      (shiftAut (QuotientAddGroup.mk' Γ (axisStep μ g'))) := by
    change _ * _ = _ * _
    rw [shiftAut_mul, shiftAut_mul]
    exact congrArg shiftAut (add_comm _ _)
  exact h.inv_inv

open Classical in
include hμτ hμσ in
/-- **The diagonal reflection commutes with the translations along an orthogonal axis.** -/
theorem commute_diagReflectAut_axisShiftAut (g : ℕ) :
    Commute (diagReflectAut hτσ hmem hdvd hγ hγγ)
      (axisShiftAut (s := s) (r := r) (Γ := Γ) μ g) := by
  have hv : (MirrorHeight.diagonalOf hτσ m hmem hdvd 0).toChamberSplit.refl.signedPerm •
      LatticeGauge.axisStep μ g = LatticeGauge.axisStep μ g := by
    funext i
    rw [SignedPerm.smul_apply]
    change (1 : ℤˣ) • LatticeGauge.axisStep μ g ((Equiv.swap τ σ)⁻¹ i) =
      LatticeGauge.axisStep μ g i
    rw [one_smul, Equiv.Perm.inv_def, Equiv.symm_swap]
    simp only [LatticeGauge.axisStep, Pi.smul_apply, Pi.single_apply, smul_eq_mul]
    rcases eq_or_ne i μ with rfl | hi
    · rw [Equiv.swap_apply_of_ne_of_ne hμτ hμσ]
    · rw [ite_eq_right hi, ite_eq_right]
      intro h
      exact hi ((Equiv.swap_apply_eq_iff.1 h).trans (Equiv.swap_apply_of_ne_of_ne hμτ hμσ))
  exact Commute.inv_right (LatticeReflection.reflectAut_mul_shiftAut_comm _ _ hγ hγγ hv)

open Classical in
include hμτ hμσ in
/-- **The link reflection commutes with the diagonal translations of the orthogonal plane.** -/
theorem commute_axisLinkReflectAut_diagShiftAut (g : ℕ) :
    Commute (axisLinkReflectAut hneg hdvd' hmem' hγ hγγ)
      (diagShiftAut (s := s) (r := r) (Γ := Γ) (τ := τ) (σ := σ) g) := by
  have hv : (axisLinkOf μ hneg hdvd' hmem').toChamberSplit.refl.signedPerm •
      diagStep (τ := τ) (σ := σ) g = diagStep (τ := τ) (σ := σ) g := by
    funext i
    rw [SignedPerm.smul_apply]
    change ((axisLinkOf μ hneg hdvd' hmem').photon.toLatticeReflection.sign i) •
      diagStep (τ := τ) (σ := σ) g (Equiv.refl _ i) = diagStep (τ := τ) (σ := σ) g i
    rw [axisLinkOf_refl_sign, Equiv.refl_apply]
    rcases eq_or_ne i μ with rfl | hi
    · simp [diagStep, hμτ, hμσ]
    · rw [ite_eq_right hi, one_smul]
  exact Commute.inv_right (LatticeReflection.reflectAut_mul_shiftAut_comm _ _ hγ hγγ hv)

open Classical in
include hμτ hμσ in
/-- **The diagonal reflection in `x_τ - x_σ = k` and the link reflection of an orthogonal axis
commute** on the even insertions, for every `k` (`LatticeReflection.reflectAut_mul_reflectAut_comm`:
their maps and linear parts commute, `AbelianGauge.reflect_comm`, and their normals are
orthogonal). -/
theorem commute_diagReflectAut_axisLinkReflectAut {k : ℤ} :
    Commute (diagReflectAutAt hτσ hmem hdvd hγ hγγ k (r := r))
      (axisLinkReflectAut hneg hdvd' hmem' hγ hγγ) := by
  have hto : ∀ x, (MirrorHeight.diagonalOf hτσ m hmem hdvd k).toChamberSplit.refl.toFun
      ((axisLinkOf μ hneg hdvd' hmem').toChamberSplit.refl.toFun x) =
        (axisLinkOf μ hneg hdvd' hmem').toChamberSplit.refl.toFun
          ((MirrorHeight.diagonalOf hτσ m hmem hdvd k).toChamberSplit.refl.toFun x) := by
    intro x
    induction x using QuotientAddGroup.induction_on with
    | H y =>
      change diagRefl τ σ k _ (axisLinkRefl μ hneg (y : (Fin (n + 1) → ℤ) ⧸ Γ)) =
        axisLinkRefl μ hneg (diagRefl τ σ k _ (y : (Fin (n + 1) → ℤ) ⧸ Γ))
      rw [axisLinkRefl_mk, diagRefl_mk, diagRefl_mk, axisLinkRefl_mk]
      congr 1
      funext i
      simp only [Function.comp_apply, Pi.sub_apply, Pi.add_apply, axisNeg_apply, Pi.smul_apply,
        smul_eq_mul, Pi.single_apply]
      rcases eq_or_ne i μ with rfl | hi
      · rw [Equiv.swap_apply_of_ne_of_ne hμτ hμσ]
        simp [hμτ, hμσ]
      · have hi' : Equiv.swap τ σ i ≠ μ := fun h ↦
          hi ((Equiv.swap_apply_eq_iff.1 h).trans (Equiv.swap_apply_of_ne_of_ne hμτ hμσ))
        simp [hi, hi']
  have hsp : (MirrorHeight.diagonalOf hτσ m hmem hdvd k).toChamberSplit.refl.signedPerm *
      (axisLinkOf μ hneg hdvd' hmem').toChamberSplit.refl.signedPerm =
        (axisLinkOf μ hneg hdvd' hmem').toChamberSplit.refl.signedPerm *
          (MirrorHeight.diagonalOf hτσ m hmem hdvd k).toChamberSplit.refl.signedPerm := by
    refine SemidirectProduct.ext (funext fun i ↦ ?_) (Equiv.ext fun _ ↦ rfl)
    rw [SignedPerm.mul_left_apply, SignedPerm.mul_left_apply]
    change (1 : ℤˣ) * (axisLinkOf μ hneg hdvd' hmem').photon.toLatticeReflection.sign
        ((Equiv.swap τ σ)⁻¹ i) =
      (axisLinkOf μ hneg hdvd' hmem').photon.toLatticeReflection.sign i * 1
    rw [one_mul, mul_one, axisLinkOf_refl_sign, axisLinkOf_refl_sign, Equiv.Perm.inv_def,
      Equiv.symm_swap]
    rcases eq_or_ne i μ with rfl | hi
    · rw [Equiv.swap_apply_of_ne_of_ne hμτ hμσ]
    · rw [ite_eq_right hi, ite_eq_right fun h ↦
        hi ((Equiv.swap_apply_eq_iff.1 h).trans (Equiv.swap_apply_of_ne_of_ne hμτ hμσ))]
  have hn : (MirrorHeight.diagonalOf hτσ m hmem hdvd k).toChamberSplit.normal ⬝ᵥ
      (axisLinkOf μ hneg hdvd' hmem').toChamberSplit.normal = 0 := by
    change (Pi.single τ 1 + Pi.single σ (-1) : Fin (n + 1) → ℤ) ⬝ᵥ
      (axisLinkOf μ hneg hdvd' hmem').normal = 0
    rw [axisLinkOf_normal, dotProduct_single, mul_one, Pi.add_apply,
      Pi.single_eq_of_ne hμτ, Pi.single_eq_of_ne hμσ, add_zero]
  exact LatticeReflection.reflectAut_mul_reflectAut_comm _ _ _ _ hγ hγγ
    (AbelianGauge.chamberReflect_comm hto hsp) hn (AbelianGauge.reflect_comm hto hsp)

open Classical in
include hμτ hμσ in
/-- **The diagonal reflection in `x_τ - x_σ = k` and the site reflection of an orthogonal axis
commute** on the even insertions, for every `k` (`LatticeReflection.reflectAut_mul_reflectAut_comm`:
their maps and linear parts commute, `AbelianGauge.reflect_comm`, and their normals are
orthogonal). -/
theorem commute_diagReflectAut_axisReflectAut {k : ℤ} :
    Commute (diagReflectAutAt hτσ hmem hdvd hγ hγγ k (r := r))
      (axisReflectAut hneg hdvd' hmem' hγ hγγ) := by
  have hto : ∀ x, (MirrorHeight.diagonalOf hτσ m hmem hdvd k).toChamberSplit.refl.toFun
      ((axisOf μ hneg hdvd' hmem').toChamberSplit.refl.toFun x) =
        (axisOf μ hneg hdvd' hmem').toChamberSplit.refl.toFun
          ((MirrorHeight.diagonalOf hτσ m hmem hdvd k).toChamberSplit.refl.toFun x) := by
    intro x
    induction x using QuotientAddGroup.induction_on with
    | H y =>
      change diagRefl τ σ k _ (axisRefl μ hneg (y : (Fin (n + 1) → ℤ) ⧸ Γ)) =
        axisRefl μ hneg (diagRefl τ σ k _ (y : (Fin (n + 1) → ℤ) ⧸ Γ))
      rw [axisRefl_mk, diagRefl_mk, diagRefl_mk, axisRefl_mk]
      congr 1
      funext i
      simp only [Function.comp_apply, Pi.add_apply, axisNeg_apply, Pi.smul_apply, smul_eq_mul,
        Pi.sub_apply, Pi.single_apply]
      rcases eq_or_ne i μ with rfl | hi
      · rw [Equiv.swap_apply_of_ne_of_ne hμτ hμσ]
        simp [hμτ, hμσ]
      · have hi' : Equiv.swap τ σ i ≠ μ := fun h ↦
          hi ((Equiv.swap_apply_eq_iff.1 h).trans (Equiv.swap_apply_of_ne_of_ne hμτ hμσ))
        simp [hi, hi']
  have hsp : (MirrorHeight.diagonalOf hτσ m hmem hdvd k).toChamberSplit.refl.signedPerm *
      (axisOf μ hneg hdvd' hmem').toChamberSplit.refl.signedPerm =
        (axisOf μ hneg hdvd' hmem').toChamberSplit.refl.signedPerm *
          (MirrorHeight.diagonalOf hτσ m hmem hdvd k).toChamberSplit.refl.signedPerm := by
    refine SemidirectProduct.ext (funext fun i ↦ ?_) (Equiv.ext fun _ ↦ rfl)
    rw [SignedPerm.mul_left_apply, SignedPerm.mul_left_apply]
    change (1 : ℤˣ) * (axisOf μ hneg hdvd' hmem').photon.toLatticeReflection.sign
        ((Equiv.swap τ σ)⁻¹ i) =
      (axisOf μ hneg hdvd' hmem').photon.toLatticeReflection.sign i * 1
    rw [one_mul, mul_one, axisOf_refl_sign, axisOf_refl_sign, Equiv.Perm.inv_def,
      Equiv.symm_swap]
    rcases eq_or_ne i μ with rfl | hi
    · rw [Equiv.swap_apply_of_ne_of_ne hμτ hμσ]
    · rw [ite_eq_right hi, ite_eq_right fun h ↦
        hi ((Equiv.swap_apply_eq_iff.1 h).trans (Equiv.swap_apply_of_ne_of_ne hμτ hμσ))]
  have hn : (MirrorHeight.diagonalOf hτσ m hmem hdvd k).toChamberSplit.normal ⬝ᵥ
      (axisOf μ hneg hdvd' hmem').toChamberSplit.normal = 0 := by
    change (Pi.single τ 1 + Pi.single σ (-1) : Fin (n + 1) → ℤ) ⬝ᵥ
      (axisOf μ hneg hdvd' hmem').normal = 0
    rw [axisOf_normal, dotProduct_single, mul_one, Pi.add_apply,
      Pi.single_eq_of_ne hμτ, Pi.single_eq_of_ne hμσ, add_zero]
  exact LatticeReflection.reflectAut_mul_reflectAut_comm _ _ _ _ hγ hγγ
    (AbelianGauge.chamberReflect_comm hto hsp) hn (AbelianGauge.reflect_comm hto hsp)

open Classical in
include hτσ in
/-- **The diagonal reflection commutes with the translations along `e_τ + e_σ`**, which it fixes. -/
theorem commute_diagReflectAut_shiftAut_antidiag (g : ℤ) :
    Commute (diagReflectAut hτσ hmem hdvd hγ hγγ (r := r))
      (shiftAut (QuotientAddGroup.mk' Γ (g • (Pi.single τ 1 + Pi.single σ 1)))) := by
  have hv : (MirrorHeight.diagonalOf hτσ m hmem hdvd 0).toChamberSplit.refl.signedPerm •
      (g • (Pi.single τ 1 + Pi.single σ 1) : Fin (n + 1) → ℤ) =
        g • (Pi.single τ 1 + Pi.single σ 1) := by
    funext i
    rw [SignedPerm.smul_apply]
    change (1 : ℤˣ) • (g • (Pi.single τ 1 + Pi.single σ 1) : Fin (n + 1) → ℤ)
      ((Equiv.swap τ σ)⁻¹ i) = (g • (Pi.single τ 1 + Pi.single σ 1) : Fin (n + 1) → ℤ) i
    rw [one_smul, Equiv.Perm.inv_def, Equiv.symm_swap]
    rcases eq_or_ne i τ with rfl | hiτ
    · simp [Equiv.swap_apply_left, hτσ, hτσ.symm]
    rcases eq_or_ne i σ with rfl | hiσ
    · simp [Equiv.swap_apply_right, hτσ, hτσ.symm]
    · rw [Equiv.swap_apply_of_ne_of_ne hiτ hiσ]
  exact LatticeReflection.reflectAut_mul_shiftAut_comm _ _ hγ hγγ hv

open Classical in
include hμτ hμσ in
/-- **The link reflection commutes with the translations along `e_τ + e_σ` of the orthogonal
plane.** -/
theorem commute_axisLinkReflectAut_shiftAut_antidiag (g : ℤ) :
    Commute (axisLinkReflectAut hneg hdvd' hmem' hγ hγγ (r := r) (s := s))
      (shiftAut (QuotientAddGroup.mk' Γ (g • (Pi.single τ 1 + Pi.single σ 1)))) := by
  have hv : (axisLinkOf μ hneg hdvd' hmem').toChamberSplit.refl.signedPerm •
      (g • (Pi.single τ 1 + Pi.single σ 1) : Fin (n + 1) → ℤ) =
        g • (Pi.single τ 1 + Pi.single σ 1) := by
    funext i
    rw [SignedPerm.smul_apply]
    change ((axisLinkOf μ hneg hdvd' hmem').photon.toLatticeReflection.sign i) •
      (g • (Pi.single τ 1 + Pi.single σ 1) : Fin (n + 1) → ℤ) (Equiv.refl _ i) =
        (g • (Pi.single τ 1 + Pi.single σ 1) : Fin (n + 1) → ℤ) i
    rw [axisLinkOf_refl_sign, Equiv.refl_apply]
    rcases eq_or_ne i μ with rfl | hi
    · simp [hμτ, hμσ]
    · rw [ite_eq_right hi, one_smul]
  exact LatticeReflection.reflectAut_mul_shiftAut_comm _ _ hγ hγγ hv

end DiagAxisLinkCommute

end AffineSignedPerm

/-! ### The mirrors of the diagonal frame of `D(a, b, c)` -/

namespace AbelianGauge

open AffineSignedPerm AffineSignedPerm.MirrorHeight LatticeGauge

section DiagonalTorusMirror

variable {s : Type*} [Fintype s] [DecidableEq s] {r : ℝ} {γ : Fin 3 → Matrix s s ℂ}
  (hγ : ∀ μ, (γ μ).IsHermitian)
  (hγγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0)

open Classical in
/-- **The diagonal slab mirrors of `D(a, b, c)` conjugate the functional of slab-local
products** with the antiperiodic background: for `a = N · 2g`, the mirrors `T^{-k₁} Θ T^{-k₂}` of
the direction `ℓ₋` (`chamberFunctional_diagSlabMirror_prod` at `τ₀ = diagTorusBackground a b c 0
1 1`, `diagTorusBackground_eq_mul_diagCoordSeam`). -/
theorem chamberFunctional_diagTorus_diagSlabMirror_prod (a b c : ℕ) [NeZero a] {g N : ℕ}
    (ha : a = N * (2 * g)) [Fintype ((Fin 3 → ℤ) ⧸ diagTorus a b c)]
    [LinearOrder ((((Fin 3 → ℤ) ⧸ diagTorus a b c) × SignedPerm (Fin 3)) × s)]
    (w : Fin 4 → ℝ) (ρ M : ℝ) (hr : 0 < r) {ι : Type*} (t : Finset ι)
    (y : ι → ConfigEven s (QuotientAddGroup.mk' (diagTorus a b c)) r)
    (hy : ∀ i ∈ t, ∃ j, j + 1 ≤ 2 * N ∧
      SlabLocal (dvd_sub_of_mem_diagTorus a b c) s r (2 * g) j (y i)) (k₁ k₂ : ℕ) :
    chamberFunctional (QuotientAddGroup.mk' (diagTorus a b c)) γ w ρ M
        (diagTorusBackground a b c 1 1 1) r
        (fun q ↦ (((diagShiftAut (s := s) (r := r) (τ := 0) (σ := 1) g)⁻¹ ^ k₁ *
          diagReflectAut (by decide) (smul_diagonal_mem_diagTorus a b c)
            (dvd_sub_of_mem_diagTorus a b c) hγ hγγ *
          (diagShiftAut (s := s) (r := r) (τ := 0) (σ := 1) g)⁻¹ ^ k₂ :
            MulAut (ConfigEven s (QuotientAddGroup.mk' (diagTorus a b c)) r)) (∏ i ∈ t, y i) q :
              _)) =
      starRingEnd ℂ (chamberFunctional (QuotientAddGroup.mk' (diagTorus a b c)) γ w ρ M
        (diagTorusBackground a b c 1 1 1) r (fun q ↦ ((∏ i ∈ t, y i) q : _))) := by
  have hg : g < a := by
    rcases Nat.eq_zero_or_pos N with h1 | h1
    · exact absurd (by rw [ha, h1, zero_mul]) (NeZero.ne a)
    · rcases Nat.eq_zero_or_pos g with h0 | h0
      · exact absurd (by rw [ha, h0, mul_zero, mul_zero]) (NeZero.ne a)
      · rw [ha]
        nlinarith
  rw [diagTorusBackground_eq_mul_diagCoordSeam, sub_self]
  exact chamberFunctional_diagSlabMirror_prod (by decide) (smul_diagonal_mem_diagTorus a b c)
    (dvd_sub_of_mem_diagTorus a b c) hγ hγγ ha hg
    (reflectLinkField_diagTorusBackground a b c 0 0 1 1 ⟨0, (add_zero 0).symm⟩)
    (pullbackLinkField_translate_diagTorusBackground a b c 1 1 g) w ρ M hr t y hy k₁ k₂

open Classical in
/-- **The diagonal slab mirrors of `D(b, a, c)` read through the quarter turn** conjugate the
functional of `D(a, b, c)` of antidiagonal-slab-local products: the mirrors
`(qT⁻¹ T₋ qT)^{-k₁} (qT⁻¹ Θ₋ qT) (qT⁻¹ T₋ qT)^{-k₂}` (`chamberFunctional_quarterTurnIns`,
`slabLocal_quarterTurnIns`, `chamberFunctional_diagTorus_diagSlabMirror_prod`); with
`antidiagShiftAut_eq_mulAutConj` and `antidiagReflectAut_eq_mulAutConj` these are the mirrors of
`ℓ₊` (`chamberFunctional_diagTorus_antidiagSlabMirror_prod`). -/
theorem chamberFunctional_diagTorus_quarterTurn_diagSlabMirror_prod (a b c : ℕ) [NeZero b]
    {g N : ℕ} (hb : b = N * (2 * g)) [Fintype ((Fin 3 → ℤ) ⧸ diagTorus a b c)]
    [Fintype ((Fin 3 → ℤ) ⧸ diagTorus b a c)]
    [LinearOrder ((((Fin 3 → ℤ) ⧸ diagTorus a b c) × SignedPerm (Fin 3)) × s)]
    [LinearOrder ((((Fin 3 → ℤ) ⧸ diagTorus b a c) × SignedPerm (Fin 3)) × s)]
    (w : Fin 4 → ℝ) (ρ M : ℝ) (hr : 0 < r) {ι : Type*} (t : Finset ι)
    (y : ι → ConfigEven s (QuotientAddGroup.mk' (diagTorus a b c)) r)
    (hy : ∀ i ∈ t, ∃ j, j + 1 ≤ 2 * N ∧
      IsLocalIns (antidiagSlabCells (dvd_add_of_mem_diagTorus a b c) (2 * g) j)
        (antidiagSlabCells (dvd_add_of_mem_diagTorus a b c) (2 * g) j)
        (antidiagSlabSites (dvd_add_of_mem_diagTorus a b c) (2 * g) j) (y i)) (k₁ k₂ : ℕ) :
    chamberFunctional (QuotientAddGroup.mk' (diagTorus a b c)) γ w ρ M
        (diagTorusBackground a b c 1 1 1) r
        (fun q ↦ (((MeasureTheory.GibbsMeasure.mulAutConj (quarterTurnIns a b c s hγγ r)
            (diagShiftAut (s := s) (r := r) (Γ := diagTorus b a c) (τ := 0) (σ := 1) g))⁻¹ ^ k₁ *
          MeasureTheory.GibbsMeasure.mulAutConj (quarterTurnIns a b c s hγγ r)
            (diagReflectAut (r := r) (by decide) (smul_diagonal_mem_diagTorus b a c)
              (dvd_sub_of_mem_diagTorus b a c) hγ hγγ) *
          (MeasureTheory.GibbsMeasure.mulAutConj (quarterTurnIns a b c s hγγ r)
            (diagShiftAut (s := s) (r := r) (Γ := diagTorus b a c) (τ := 0) (σ := 1) g))⁻¹ ^ k₂ :
            MulAut (ConfigEven s (QuotientAddGroup.mk' (diagTorus a b c)) r)) (∏ i ∈ t, y i) q :
              _)) =
      starRingEnd ℂ (chamberFunctional (QuotientAddGroup.mk' (diagTorus a b c)) γ w ρ M
          (diagTorusBackground a b c 1 1 1) r (fun q ↦ ((∏ i ∈ t, y i) q : _))) := by
  have hA : ((MeasureTheory.GibbsMeasure.mulAutConj (quarterTurnIns a b c s hγγ r)
        (diagShiftAut (s := s) (r := r) (Γ := diagTorus b a c) (τ := 0) (σ := 1) g))⁻¹ ^ k₁ *
      MeasureTheory.GibbsMeasure.mulAutConj (quarterTurnIns a b c s hγγ r)
        (diagReflectAut (r := r) (by decide) (smul_diagonal_mem_diagTorus b a c)
          (dvd_sub_of_mem_diagTorus b a c) hγ hγγ) *
      (MeasureTheory.GibbsMeasure.mulAutConj (quarterTurnIns a b c s hγγ r)
        (diagShiftAut (s := s) (r := r) (Γ := diagTorus b a c) (τ := 0) (σ := 1) g))⁻¹ ^ k₂ :
        MulAut (ConfigEven s (QuotientAddGroup.mk' (diagTorus a b c)) r)) =
      MeasureTheory.GibbsMeasure.mulAutConj (quarterTurnIns a b c s hγγ r)
        ((diagShiftAut (s := s) (r := r) (Γ := diagTorus b a c) (τ := 0) (σ := 1) g)⁻¹ ^ k₁ *
          diagReflectAut (r := r) (by decide) (smul_diagonal_mem_diagTorus b a c)
            (dvd_sub_of_mem_diagTorus b a c) hγ hγγ *
          (diagShiftAut (s := s) (r := r) (Γ := diagTorus b a c) (τ := 0) (σ := 1) g)⁻¹ ^
            k₂) := by
    simp only [map_mul, map_pow, map_inv]
  rw [chamberFunctional_quarterTurnIns a b c hγγ r w ρ M hr,
    chamberFunctional_quarterTurnIns a b c hγγ r w ρ M hr, hA,
    MeasureTheory.GibbsMeasure.mulAutConj_apply, MulEquiv.apply_symm_apply, map_prod]
  exact chamberFunctional_diagTorus_diagSlabMirror_prod hγ hγγ b a c hb w ρ M hr t
    (fun i ↦ quarterTurnIns a b c s hγγ r (y i))
    (fun i hi ↦ (hy i hi).imp fun _ hj ↦ ⟨hj.1, slabLocal_quarterTurnIns a b c hγγ r hj.2⟩) k₁
      k₂

open Classical in
/-- **The antidiagonal slab mirrors of `D(a, b, c)` conjugate the functional of slab-local
products** with the antiperiodic background: for `b = N · 2g`, the mirrors `T₊^{-k₁} Θ₊ T₊^{-k₂}`
of the direction `ℓ₊` (`antidiagShiftAut`, `antidiagReflectAut`: through
`antidiagShiftAut_eq_mulAutConj` and `antidiagReflectAut_eq_mulAutConj`, the diagonal mirrors of
`D(b, a, c)` read through the quarter turn,
`chamberFunctional_diagTorus_quarterTurn_diagSlabMirror_prod`). -/
theorem chamberFunctional_diagTorus_antidiagSlabMirror_prod (a b c : ℕ) [NeZero b] {g N : ℕ}
    (hb : b = N * (2 * g)) [Fintype ((Fin 3 → ℤ) ⧸ diagTorus a b c)]
    [LinearOrder ((((Fin 3 → ℤ) ⧸ diagTorus a b c) × SignedPerm (Fin 3)) × s)]
    (w : Fin 4 → ℝ) (ρ M : ℝ) (hr : 0 < r) {ι : Type*} (t : Finset ι)
    (y : ι → ConfigEven s (QuotientAddGroup.mk' (diagTorus a b c)) r)
    (hy : ∀ i ∈ t, ∃ j, j + 1 ≤ 2 * N ∧
      IsLocalIns (antidiagSlabCells (dvd_add_of_mem_diagTorus a b c) (2 * g) j)
        (antidiagSlabCells (dvd_add_of_mem_diagTorus a b c) (2 * g) j)
        (antidiagSlabSites (dvd_add_of_mem_diagTorus a b c) (2 * g) j) (y i)) (k₁ k₂ : ℕ) :
    chamberFunctional (QuotientAddGroup.mk' (diagTorus a b c)) γ w ρ M
        (diagTorusBackground a b c 1 1 1) r
        (fun q ↦ (((antidiagShiftAut a b c s r g)⁻¹ ^ k₁ *
          antidiagReflectAut a b c s hγ hγγ r * (antidiagShiftAut a b c s r g)⁻¹ ^ k₂ :
            MulAut (ConfigEven s (QuotientAddGroup.mk' (diagTorus a b c)) r)) (∏ i ∈ t, y i) q :
              _)) =
      starRingEnd ℂ (chamberFunctional (QuotientAddGroup.mk' (diagTorus a b c)) γ w ρ M
        (diagTorusBackground a b c 1 1 1) r (fun q ↦ ((∏ i ∈ t, y i) q : _))) := by
  have _ : Fintype ((Fin 3 → ℤ) ⧸ diagTorus b a c) := Fintype.ofEquiv _ (quarterTurn a b c).toEquiv
  have _ : LinearOrder ((((Fin 3 → ℤ) ⧸ diagTorus b a c) × SignedPerm (Fin 3)) × s) :=
    LinearOrder.lift' (Fintype.equivFin _) (Fintype.equivFin _).injective
  rw [antidiagReflectAut_eq_mulAutConj, antidiagShiftAut_eq_mulAutConj a b c hγγ r]
  exact chamberFunctional_diagTorus_quarterTurn_diagSlabMirror_prod hγ hγγ a b c hb w ρ M hr t
    y hy k₁ k₂

open Classical in
/-- **The link slab mirrors of `D(a, b, 2m)` in the direction `x₂` conjugate the functional of
link-slab-local products** with the antiperiodic background: for `m = N · g`, the mirrors
`T₂^{-k₁} Θ₂ T₂^{-k₂}` at the link planes `x₂ ∈ gℤ - 1/2`
(`chamberFunctional_axisLinkSlabMirror_prod` at `τ₀ = diagCoordSeam · antidiagCoordSeam`). -/
theorem chamberFunctional_diagTorus_axisLinkSlabMirror_prod (a b m : ℕ) [NeZero m] {g N : ℕ}
    (hm : m = N * g) [Fintype ((Fin 3 → ℤ) ⧸ diagTorus a b ((2 * m : ℕ) : ℤ))]
    [LinearOrder ((((Fin 3 → ℤ) ⧸ diagTorus a b ((2 * m : ℕ) : ℤ)) × SignedPerm (Fin 3)) × s)]
    (w : Fin 4 → ℝ) (ρ M : ℝ) (hr : 0 < r) {ι : Type*} (t : Finset ι)
    (y : ι → ConfigEven s (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))) r)
    (hy : ∀ i ∈ t, ∃ j, j + 1 ≤ 2 * N ∧
      AxisLinkSlabLocal (dvd_two_of_mem_diagTorus a b (2 * m)) s r g j (y i)) (k₁ k₂ : ℕ) :
    chamberFunctional (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))) γ w ρ M
        (diagTorusBackground a b (2 * m) 1 1 1) r
        (fun q ↦ (((axisShiftAut (s := s) (r := r) (2 : Fin 3) g)⁻¹ ^ k₁ *
          axisLinkReflectAut (map_diagTorus_axisNeg a b (2 * m))
            (dvd_two_of_mem_diagTorus a b (2 * m)) (smul_axis_mem_diagTorus a b m) hγ hγγ *
          (axisShiftAut (s := s) (r := r) (2 : Fin 3) g)⁻¹ ^ k₂ :
            MulAut (ConfigEven s (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))) r))
              (∏ i ∈ t, y i) q : _)) =
      starRingEnd ℂ (chamberFunctional (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ)))
        γ w ρ M (diagTorusBackground a b (2 * m) 1 1 1) r (fun q ↦ ((∏ i ∈ t, y i) q : _))) := by
  have hg : g < 2 * m := by
    rcases Nat.eq_zero_or_pos N with h1 | h1
    · exact absurd (by rw [hm, h1, zero_mul]) (NeZero.ne m)
    · rcases Nat.eq_zero_or_pos g with h0 | h0
      · exact absurd (by rw [hm, h0, mul_zero]) (NeZero.ne m)
      · rw [hm]
        nlinarith
  have hsplit : diagTorusBackground a b (2 * m) 1 1 1 =
      (diagCoordSeam 0 1 (dvd_sub_of_mem_diagTorus a b (2 * m)) *
        antidiagCoordSeam 0 1 (dvd_add_of_mem_diagTorus a b (2 * m))) *
        axisCoordSeam 2 (dvd_two_of_mem_diagTorus a b (2 * m)) := by
    simp only [diagTorusBackground, zpow_one]
  rw [hsplit]
  refine chamberFunctional_axisLinkSlabMirror_prod (map_diagTorus_axisNeg a b (2 * m))
    (dvd_two_of_mem_diagTorus a b (2 * m)) (smul_axis_mem_diagTorus a b m) hγ hγγ hm hg ?_ ?_ w
    ρ M hr t y hy k₁ k₂
  · rw [reflectLinkField_mul, reflectLinkField_axisLinkOf_diagCoordSeam _ _ _ _ (by decide)
      (by decide), reflectLinkField_axisLinkOf_antidiagCoordSeam _ _ _ _ (by decide)
      (by decide)]
  · rw [pullbackLinkField_mul,
      pullbackLinkField_translate_axisStep_diagCoordSeam _ (by decide) (by decide),
      pullbackLinkField_translate_axisStep_antidiagCoordSeam _ (by decide) (by decide)]

end DiagonalTorusMirror

section DiagonalTorusFrameMirror

open MeasureTheory.GibbsMeasure (slabMove)

variable (a b m : ℕ) (g N : Fin 3 → ℕ) {s : Type*} [Fintype s] [DecidableEq s] (r : ℝ)
  {γ : Fin 3 → Matrix s s ℂ} (hγ : ∀ μ, (γ μ).IsHermitian)
  (hγγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0)
  [Fintype ((Fin 3 → ℤ) ⧸ diagTorus a b ((2 * m : ℕ) : ℤ))]
  [LinearOrder ((((Fin 3 → ℤ) ⧸ diagTorus a b ((2 * m : ℕ) : ℤ)) × SignedPerm (Fin 3)) × s)]
  [NeZero a] [NeZero b] [NeZero m] [∀ i, NeZero (N i)]

open Classical in
/-- **The mid-plane mirrors of the frame of `D(a, b, 2m)` conjugate the functional of
cell-local products**: for an odd layer `j` of the direction `i`, the slab move
`slabMove (N i) T_i Θ_i j j = T_i^{-(j+1)} Θ_i T_i^j` (the mirror in the mid-plane of the slab `j`,
by which the slab moves from an odd layer differ from the source's copies `G ↦ G^{[κ']}`,
QED3.tex 31a47c5 L2025–2030) satisfies `Z[M ∏ₗ yₗ] = conj Z[∏ₗ yₗ]` for even insertions `yₗ`
local in open cells of the frame (`chamberFunctional_diagTorus_diagSlabMirror_prod`,
`…_antidiagSlabMirror_prod`, `…_axisLinkSlabMirror_prod`; `T_i^{2Nᵢ} = 1`). -/
theorem chamberFunctional_diagTorus_slabMove_self_prod (ha : a = N 0 * (2 * g 0))
    (hb : b = N 1 * (2 * g 1)) (hm : m = N 2 * g 2) (w : Fin 4 → ℝ) (ρ M : ℝ) (hr : 0 < r)
    (i : Fin 3) (j : Fin (2 * N i)) (hj : ¬Even (j : ℕ)) {ι : Type*} (t : Finset ι)
    (y : ι → ConfigEven s (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))) r)
    (hy : ∀ l ∈ t, ∃ κ : ∀ i, Fin (2 * N i), DiagTorusCellLocal a b m g s r (κ 0) (κ 1) (κ 2)
      (y l)) :
    chamberFunctional (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))) γ w ρ M
        (diagTorusBackground a b (2 * m) 1 1 1) r (fun q ↦ (slabMove (N i)
          (diagTorusFrameShift a b m g s r i) (diagTorusFrameReflect a b m s r hγ hγγ i) j j
            (∏ l ∈ t, y l) q : _)) =
      starRingEnd ℂ (chamberFunctional (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ)))
        γ w ρ M (diagTorusBackground a b (2 * m) 1 1 1) r (fun q ↦ ((∏ l ∈ t, y l) q : _))) := by
  have hT : diagTorusFrameShift a b m g s r i ^ (2 * N i) = 1 := by
    fin_cases i
    · exact diagShiftAut_pow (smul_diagonal_mem_diagTorus a b (2 * m)) ha
    · exact antidiagShiftAut_pow a b (2 * m) r hb
    · exact axisShiftAut_pow (smul_axis_mem_diagTorus a b m) hm
  have hN : 0 < 2 * N i := by
    have := NeZero.pos (N i)
    omega
  have hs : slabMove (N i) (diagTorusFrameShift a b m g s r i)
      (diagTorusFrameReflect a b m s r hγ hγγ i) j j =
        (diagTorusFrameShift a b m g s r i)⁻¹ ^ ((j : ℕ) + 1) *
          diagTorusFrameReflect a b m s r hγ hγγ i *
            (diagTorusFrameShift a b m g s r i)⁻¹ ^ ((2 * N i - 1) * j) := by
    rw [slabMove, ite_eq_right hj, pow_eq_inv_pow_mul_of_pow_eq_one hN hT]
  rw [hs]
  fin_cases i
  · exact chamberFunctional_diagTorus_diagSlabMirror_prod hγ hγγ a b (2 * m) ha w ρ M hr t y
      (fun l hl ↦ (hy l hl).elim fun κ hκ ↦ ⟨κ 0, (κ 0).isLt,
        by
          refine hκ.mono ?_ ?_ ?_
          all_goals exact fun _ h ↦ h.1.1⟩) _ _
  · exact chamberFunctional_diagTorus_antidiagSlabMirror_prod hγ hγγ a b (2 * m) hb w ρ M hr t y
      (fun l hl ↦ (hy l hl).elim fun κ hκ ↦ ⟨κ 1, (κ 1).isLt,
        by
          refine hκ.mono ?_ ?_ ?_
          all_goals exact fun _ h ↦ h.1.2⟩) _ _
  · exact chamberFunctional_diagTorus_axisLinkSlabMirror_prod hγ hγγ a b m hm w ρ M hr t y
      (fun l hl ↦ (hy l hl).elim fun κ hκ ↦ ⟨κ 2, (κ 2).isLt,
        by
          refine hκ.mono ?_ ?_ ?_
          all_goals exact fun _ h ↦ h.2⟩) _ _

end DiagonalTorusFrameMirror

section DiagonalTorusCopy

open MeasureTheory.GibbsMeasure (slabMove slabCopy layerMove cellMove
  norm_pow_prod_le_prod_cellMove norm_pow_prod_le_prod_layerMove_of_slabFold
  prod_layerMove_slabMove_eq_slabMove_self slabCopy_eq_slabMove_mul_slabMove_self)

variable (a b m : ℕ) (g N : Fin 3 → ℕ) {s : Type*} [Fintype s] [DecidableEq s] (r : ℝ)
  {γ : Fin 3 → Matrix s s ℂ} (hγ : ∀ μ, (γ μ).IsHermitian)
  (hγγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0)
  [Fintype ((Fin 3 → ℤ) ⧸ diagTorus a b ((2 * m : ℕ) : ℤ))]
  [LinearOrder ((((Fin 3 → ℤ) ⧸ diagTorus a b ((2 * m : ℕ) : ℤ)) × SignedPerm (Fin 3)) × s)]
  [NeZero a] [NeZero b] [NeZero m] [∀ i, NeZero (N i)]

omit [LinearOrder ((((Fin 3 → ℤ) ⧸ diagTorus a b ((2 * m : ℕ) : ℤ)) × SignedPerm (Fin 3)) × s)] in
open Classical in
/-- **The reflections of the frame of `D(a, b, 2m)` are involutions**, the walls of `ℓ₋` at
`-1 + h ℤ` (`oddMinus`) or `h ℤ`, the walls of `x₂` the site planes (`site`) or the link planes. -/
theorem diagTorusFrameReflectOf_mul_self {site oddMinus : Bool} (i : Fin 3) :
    diagTorusFrameReflectOf a b m s r hγ hγγ site oddMinus i *
      diagTorusFrameReflectOf a b m s r hγ hγγ site oddMinus i = 1 := by
  fin_cases i
  · exact LatticeReflection.reflectAut_mul_self _ (ChamberSplit.normal_dvd _) hγ hγγ
  · exact LatticeReflection.reflectAut_mul_self _ antidiagNormal_dvd hγ hγγ
  · cases site <;> exact LatticeReflection.reflectAut_mul_self _ (ChamberSplit.normal_dvd _) hγ hγγ

omit [LinearOrder ((((Fin 3 → ℤ) ⧸ diagTorus a b ((2 * m : ℕ) : ℤ)) × SignedPerm (Fin 3)) × s)] in
/-- **The reflections of the frame of `D(a, b, 2m)` are involutions** (link planes of `x₂`, walls of
`ℓ₋` at `h ℤ`). -/
theorem diagTorusFrameReflect_mul_self (i : Fin 3) :
    diagTorusFrameReflect a b m s r hγ hγγ i * diagTorusFrameReflect a b m s r hγ hγγ i = 1 :=
  diagTorusFrameReflectOf_mul_self a b m r hγ hγγ (site := false) (oddMinus := false) i

open Classical in
/-- **The reflections of the frame of `D(a, b, 2m)` invert its translations**: `Θᵢ Tᵢ Θᵢ = Tᵢ⁻¹`
(`diagReflectAut_mul_diagShiftAut_mul_diagReflectAut`, through the quarter turn for `ℓ₊`,
`axisLinkReflectAut_mul_axisShiftAut_mul_axisLinkReflectAut`). -/
theorem diagTorusFrameReflect_mul_shift_mul_reflect (i : Fin 3) :
    diagTorusFrameReflect a b m s r hγ hγγ i * diagTorusFrameShift a b m g s r i *
      diagTorusFrameReflect a b m s r hγ hγγ i = (diagTorusFrameShift a b m g s r i)⁻¹ := by
  have key : diagTorusFrameReflect a b m s r hγ hγγ i * diagTorusFrameShift a b m g s r i *
      diagTorusFrameReflect a b m s r hγ hγγ i * diagTorusFrameShift a b m g s r i = 1 := by
    fin_cases i
    · change diagReflectAut (r := r) (m := a) (by decide) (smul_diagonal_mem_diagTorus a b (2 * m))
          (dvd_sub_of_mem_diagTorus a b (2 * m)) hγ hγγ * diagShiftAut (s := s) (r := r)
            (Γ := diagTorus a b ((2 * m : ℕ) : ℤ)) (τ := 0) (σ := 1) (g 0) *
          diagReflectAut (r := r) (m := a) (by decide) (smul_diagonal_mem_diagTorus a b (2 * m))
            (dvd_sub_of_mem_diagTorus a b (2 * m)) hγ hγγ * diagShiftAut (s := s) (r := r)
            (Γ := diagTorus a b ((2 * m : ℕ) : ℤ)) (τ := 0) (σ := 1) (g 0) = 1
      exact mul_eq_one_iff_eq_inv.2
        (diagReflectAut_mul_diagShiftAut_mul_diagReflectAut _ _ _ hγ hγγ (g 0))
    · change antidiagReflectAut a b (2 * m) s hγ hγγ r *
        antidiagShiftAut a b (2 * m) s r (g 1) * antidiagReflectAut a b (2 * m) s hγ hγγ r *
          antidiagShiftAut a b (2 * m) s r (g 1) = 1
      let _ : Fintype ((Fin 3 → ℤ) ⧸ diagTorus b a ((2 * m : ℕ) : ℤ)) :=
        Fintype.ofEquiv _ (quarterTurn a b (2 * m)).toEquiv
      let _ : LinearOrder
          ((((Fin 3 → ℤ) ⧸ diagTorus b a ((2 * m : ℕ) : ℤ)) × SignedPerm (Fin 3)) × s) :=
        LinearOrder.lift' (Fintype.equivFin _) (Fintype.equivFin _).injective
      rw [antidiagReflectAut_eq_mulAutConj, antidiagShiftAut_eq_mulAutConj a b (2 * m) hγγ r]
      exact MeasureTheory.GibbsMeasure.mulAutConj_mul_mul_mul_eq_one _
        (mul_eq_one_iff_eq_inv.2 (diagReflectAut_mul_diagShiftAut_mul_diagReflectAut (s := s)
          (r := r) (by decide) (smul_diagonal_mem_diagTorus b a (2 * m))
          (dvd_sub_of_mem_diagTorus b a (2 * m)) hγ hγγ (g 1)))
    · change axisLinkReflectAut (r := r) (m := m) (map_diagTorus_axisNeg a b (2 * m))
          (dvd_two_of_mem_diagTorus a b (2 * m)) (smul_axis_mem_diagTorus a b m) hγ hγγ *
            axisShiftAut (s := s) (r := r) (Γ := diagTorus a b ((2 * m : ℕ) : ℤ)) (2 : Fin 3)
              (g 2) *
          axisLinkReflectAut (r := r) (m := m) (map_diagTorus_axisNeg a b (2 * m))
            (dvd_two_of_mem_diagTorus a b (2 * m)) (smul_axis_mem_diagTorus a b m) hγ hγγ *
            axisShiftAut (s := s) (r := r) (Γ := diagTorus a b ((2 * m : ℕ) : ℤ)) (2 : Fin 3)
              (g 2) = 1
      exact mul_eq_one_iff_eq_inv.2
        (axisLinkReflectAut_mul_axisShiftAut_mul_axisLinkReflectAut _ _ _ hγ hγγ (g 2))
  exact eq_inv_of_mul_eq_one_left key

open Classical in
/-- **The source's copies of the frame of `D(a, b, 2m)` carry cell-local insertions**: the copy
`slabCopy Tᵢ Θᵢ j k` (QED3.tex 31a47c5 L2025–2030) moves an even insertion local in the cell of
the layer `j` to one local in the cell of the layer `k` (`slabCopy_eq_slabMove_mul_slabMove_self`,
`diagTorusCellLocal_slabMove`). -/
theorem diagTorusCellLocal_slabCopy (ha : a = N 0 * (2 * g 0)) (hb : b = N 1 * (2 * g 1))
    (hm : m = N 2 * g 2) (i : Fin 3) (κ : ∀ i, Fin (2 * N i)) (j k : Fin (2 * N i))
    (x : ConfigEven s (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))) r)
    (hx : DiagTorusCellLocal a b m g s r (Function.update κ i j 0) (Function.update κ i j 1)
      (Function.update κ i j 2) x) :
    DiagTorusCellLocal a b m g s r (Function.update κ i k 0) (Function.update κ i k 1)
      (Function.update κ i k 2) (slabCopy (diagTorusFrameShift a b m g s r i)
        (diagTorusFrameReflect a b m s r hγ hγγ i) j k x) := by
  rw [slabCopy_eq_slabMove_mul_slabMove_self (diagTorusFrameReflect_mul_self a b m r hγ hγγ i)
    (diagTorusFrameReflect_mul_shift_mul_reflect a b m g r hγ hγγ i), MulAut.mul_apply]
  exact diagTorusCellLocal_slabMove a b m g N r hγ hγγ ha hb hm i κ j k _
    (diagTorusCellLocal_slabMove a b m g N r hγ hγγ ha hb hm i κ j j x hx)

open Classical in
/-- **The layer moves by the source's copies keep cell-local arrays cell-local.** -/
theorem diagTorusCellLocal_layerMove_slabCopy (ha : a = N 0 * (2 * g 0))
    (hb : b = N 1 * (2 * g 1)) (hm : m = N 2 * g 2) (i : Fin 3) (j : Fin (2 * N i))
    {G : (∀ i, Fin (2 * N i)) →
      ConfigEven s (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))) r}
    (hG : ∀ κ, DiagTorusCellLocal a b m g s r (κ 0) (κ 1) (κ 2) (G κ)) (κ : ∀ i, Fin (2 * N i)) :
    DiagTorusCellLocal a b m g s r (κ 0) (κ 1) (κ 2) (layerMove (fun c u v x ↦ slabCopy
      (diagTorusFrameShift a b m g s r c) (diagTorusFrameReflect a b m s r hγ hγγ c) u v x)
        i j G κ) := by
  have h := diagTorusCellLocal_slabCopy a b m g N r hγ hγγ ha hb hm i κ j (κ i)
    (G (Function.update κ i j)) (hG _)
  rw [Function.update_eq_self] at h
  exact h

open Classical in
/-- **The layers of the slab moves and of the source's copies of `D(a, b, 2m)` have one partition
function up to conjugation**: for a cell-local array `G`, a direction `i` and a layer `j`,
`‖Z(∏_κ (layerMove slabMove i j G) κ)‖ = ‖Z(∏_κ (layerMove slabCopy i j G) κ)‖` — the first is the
mirror `slabMove j j` of the second (`prod_layerMove_slabMove_eq_slabMove_self`), the identity
for `j` even, and for `j` odd a mid-plane mirror, which conjugates `Z` of cell-local products
(`chamberFunctional_diagTorus_slabMove_self_prod`). -/
theorem norm_chamberFunctional_diagTorus_prod_layerMove_slabMove (ha : a = N 0 * (2 * g 0))
    (hb : b = N 1 * (2 * g 1)) (hm : m = N 2 * g 2) (w : Fin 4 → ℝ) (ρ M : ℝ) (hr : 0 < r)
    (i : Fin 3) (j : Fin (2 * N i))
    (G : (∀ i, Fin (2 * N i)) →
      ConfigEven s (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))) r)
    (hG : ∀ κ, DiagTorusCellLocal a b m g s r (κ 0) (κ 1) (κ 2) (G κ)) :
    ‖chamberFunctional (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))) γ w ρ M
          (diagTorusBackground a b (2 * m) 1 1 1) r (fun q ↦ ((∏ κ, layerMove
          (fun c u v x ↦ slabMove (N c) (diagTorusFrameShift a b m g s r c)
            (diagTorusFrameReflect a b m s r hγ hγγ c) u v x) i j G κ) q : _))‖ =
      ‖chamberFunctional (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))) γ w ρ M
          (diagTorusBackground a b (2 * m) 1 1 1) r (fun q ↦ ((∏ κ, layerMove
          (fun c u v x ↦ slabCopy (diagTorusFrameShift a b m g s r c)
            (diagTorusFrameReflect a b m s r hγ hγγ c) u v x) i j G κ) q : _))‖ := by
  have hT : diagTorusFrameShift a b m g s r i ^ (2 * N i) = 1 := by
    fin_cases i
    · exact diagShiftAut_pow (smul_diagonal_mem_diagTorus a b (2 * m)) ha
    · exact antidiagShiftAut_pow a b (2 * m) r hb
    · exact axisShiftAut_pow (smul_axis_mem_diagTorus a b m) hm
  rw [prod_layerMove_slabMove_eq_slabMove_self (diagTorusFrameShift a b m g s r)
    (diagTorusFrameReflect a b m s r hγ hγγ) hT (diagTorusFrameReflect_mul_self a b m r hγ hγγ i)
    (diagTorusFrameReflect_mul_shift_mul_reflect a b m g r hγ hγγ i) j G]
  by_cases hj : Even (j : ℕ)
  · have h1 : slabMove (N i) (diagTorusFrameShift a b m g s r i)
        (diagTorusFrameReflect a b m s r hγ hγγ i) j j = 1 := by
      rw [MeasureTheory.GibbsMeasure.slabMove, ite_eq_left hj, inv_pow, inv_mul_cancel]
    rw [h1, MulAut.one_apply]
  · exact (congrArg norm (chamberFunctional_diagTorus_slabMove_self_prod a b m g N r hγ hγγ ha hb
      hm w ρ M hr i j hj Finset.univ _ fun κ _ ↦ ⟨κ, diagTorusCellLocal_layerMove_slabCopy a b m g
        N r hγ hγγ ha hb hm i j hG κ⟩)).trans (Complex.norm_conj _)

open Classical in
/-- **The chessboard estimate of `D(a, b, 2m)` with the source's copies** ([QED3]
`eq:slab-chessboard-rectangular`, QED3.tex 31a47c5 L2047–2052, on `D(a, b, 2m)`, rectangular in
the diagonal frame, through the directions `ℓ₋`, `ℓ₊`, `x₂` as in the proof L2081–2094): for the
antiperiodic background, `a = N₀ · 2g₀`, `b = N₁ · 2g₁`, `m = N₂ g₂`, and an array `G_κ` of even
insertions local in the open cells `κ` of the frame (`DiagTorusCellLocal`),

  `‖Z(∏_κ G_κ)‖^{∏_i 2N_i} ≤ ∏_κ ‖Z(Fold_κ G_κ)‖`,

`Fold_κ G_κ = ∏_κ' G_κ^{[κ']}` the source's fold (`eq:slab-chessboard-norm`, L2036–2041) with the
source's copies `slabCopy` (translation between layers of one parity, wall reflection otherwise,
L2025–2030) composed in the order `ℓ₋`, `ℓ₊`, `x₂` (`cellMove`). Each one-direction step is the
estimate with the slab moves (`norm_chamberFunctional_diagTorus_layer_pow_le`) and
`norm_chamberFunctional_diagTorus_prod_layerMove_slabMove`. NOT the source statement: the form with
the source's seminorms `Z[Fold G]^{1/N}` is `norm_chamberFunctional_diagTorus_le_prod_slabCopy`
(with `0 ≤ Z_D[Fold_κ G_κ]`, L2042–2044,
`chamberFunctional_diagTorus_prod_cellMove_slabCopy_nonneg`); the order of the directions does not
matter (`foldl_perm_slabCopy_diagTorusFrame_eq_cellMove`, L2025–2029). -/
theorem norm_chamberFunctional_diagTorus_pow_le_prod_slabCopy (ha : a = N 0 * (2 * g 0))
    (hb : b = N 1 * (2 * g 1)) (hm : m = N 2 * g 2) {w : Fin 4 → ℝ} {ρ : ℝ} (hw : ∀ i, 0 ≤ w i)
    (hρ : |ρ| ≤ 1) (M : ℝ) (hr : 0 < r)
    (G : (∀ i, Fin (2 * N i)) →
      ConfigEven s (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))) r)
    (hG : ∀ κ, DiagTorusCellLocal a b m g s r (κ 0) (κ 1) (κ 2) (G κ)) :
    ‖chamberFunctional (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))) γ w ρ M
          (diagTorusBackground a b (2 * m) 1 1 1) r (fun q ↦ ((∏ κ, G κ) q : _))‖ ^ ∏ i, (2 * N i) ≤
      ∏ κ, ‖chamberFunctional (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))) γ w ρ M
          (diagTorusBackground a b (2 * m) 1 1 1) r (fun q ↦ ((∏ κ', cellMove
          (fun c u v x ↦ slabCopy (diagTorusFrameShift a b m g s r c)
            (diagTorusFrameReflect a b m s r hγ hγγ c) u v x) κ (G κ) κ') q : _))‖ :=
  norm_pow_prod_le_prod_cellMove (N := fun i ↦ 2 * N i)
    (fun c u v x ↦ slabCopy (diagTorusFrameShift a b m g s r c)
      (diagTorusFrameReflect a b m s r hγ hγγ c) u v x)
    (fun G ↦ ∀ κ, DiagTorusCellLocal a b m g s r (κ 0) (κ 1) (κ 2) (G κ))
    (fun _ G ↦ chamberFunctional (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))) γ w ρ M
          (diagTorusBackground a b (2 * m) 1 1 1) r (fun q ↦ ((∏ κ, G κ) q : _)))
    (fun i j _ hG ↦ diagTorusCellLocal_layerMove_slabCopy a b m g N r hγ hγγ ha hb hm i j hG)
    (fun i G hG ↦ (norm_pow_prod_le_prod_layerMove_of_slabFold (L := N) (a := i)
      (fun c u v x ↦ slabMove (N c) (diagTorusFrameShift a b m g s r c)
        (diagTorusFrameReflect a b m s r hγ hγγ c) u v x) (fun _ _ _ ↦ rfl)
      (fun X ↦ chamberFunctional (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))) γ w ρ M
          (diagTorusBackground a b (2 * m) 1 1 1) r (fun q ↦ (X q : _))) G
      (norm_chamberFunctional_diagTorus_layer_pow_le a b m g N r hγ hγγ ha hb hm hw hρ M hr i G
        hG)).trans (le_of_eq (Finset.prod_congr rfl fun j _ ↦
          norm_chamberFunctional_diagTorus_prod_layerMove_slabMove a b m g N r hγ hγγ ha hb hm w
            ρ M hr i j G hG)))
    G hG

end DiagonalTorusCopy

section DiagonalTorusAxisLinkNonneg

variable (a b m : ℕ) [NeZero m] [Fintype ((Fin 3 → ℤ) ⧸ diagTorus a b ((2 * m : ℕ) : ℤ))]
  {s : Type*} [Fintype s] [DecidableEq s]
  [LinearOrder ((((Fin 3 → ℤ) ⧸ diagTorus a b ((2 * m : ℕ) : ℤ)) × SignedPerm (Fin 3)) × s)]
  {r : ℝ} {γ : Fin 3 → Matrix s s ℂ} (hγ : ∀ μ, (γ μ).IsHermitian)
  (hγγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0)

open Classical in
open scoped ComplexOrder in
/-- **Reflection positivity at the link mirror `x₂ = -1/2` of `D(a, b, 2m)`** with the
antiperiodic background: `0 ≤ Z(Θ₂ x · x)` for an even insertion `x` local in the upper link slabs
`0 ≤ x₂ ≤ m - 1` of width `h`, `m = K h` (`chamberFunctional_axisLinkReflectAut_mul_nonneg`; the
background is `axisCoordSeam` times the diagonal seams, invariant under the link reflection and
trivial on its cut, as in `norm_chamberFunctional_diagTorus_prod_pow_le_prod_slabFold_axisLink`). -/
theorem chamberFunctional_diagTorus_axisLinkReflectAut_mul_nonneg {h K : ℕ} (hm : m = K * h)
    {w : Fin 4 → ℝ} {ρ : ℝ} (hw : ∀ i, 0 ≤ w i) (hρ : |ρ| ≤ 1) (M : ℝ) (hr : 0 < r)
    {x : ConfigEven s (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))) r}
    (hx : IsLocalIns
      {c | ∃ j, j + 1 ≤ K ∧ c ∈ axisLinkSlabCells (dvd_two_of_mem_diagTorus a b (2 * m)) h j}
      {c | ∃ j, j + 1 ≤ K ∧ c ∈ axisLinkSlabCells (dvd_two_of_mem_diagTorus a b (2 * m)) h j}
      {u | ∃ j, j + 1 ≤ K ∧ u ∈ axisLinkSlabSites (dvd_two_of_mem_diagTorus a b (2 * m)) h j}
      x) :
    0 ≤ chamberFunctional (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))) γ w ρ M
        (diagTorusBackground a b (2 * m) 1 1 1) r
        (fun q ↦ ((axisLinkReflectAut (map_diagTorus_axisNeg a b (2 * m))
          (dvd_two_of_mem_diagTorus a b (2 * m)) (smul_axis_mem_diagTorus a b m) hγ hγγ x * x) q :
            _)) := by
  have hsplit : diagTorusBackground a b (2 * m) 1 1 1 =
      (diagCoordSeam 0 1 (dvd_sub_of_mem_diagTorus a b (2 * m)) *
        antidiagCoordSeam 0 1 (dvd_add_of_mem_diagTorus a b (2 * m))) *
        axisCoordSeam 2 (dvd_two_of_mem_diagTorus a b (2 * m)) := by
    simp only [diagTorusBackground, zpow_one]
  rw [hsplit]
  refine chamberFunctional_axisLinkReflectAut_mul_nonneg (map_diagTorus_axisNeg a b (2 * m))
    (dvd_two_of_mem_diagTorus a b (2 * m)) (smul_axis_mem_diagTorus a b m) hγ hγγ hm hw hρ M ?_ ?_
    hr hx
  · rw [reflectLinkField_mul, reflectLinkField_axisLinkOf_diagCoordSeam _ _ _ _ (by decide)
      (by decide), reflectLinkField_axisLinkOf_antidiagCoordSeam _ _ _ _ (by decide)
      (by decide)]
  · intro l hl
    obtain ⟨⟨y, ν⟩, rfl⟩ := linkEquiv.surjective l
    have hν := dir_eq_of_mem_axisLinkOf_cut _ _ _ y ν hl
    subst hν
    rw [Pi.mul_apply, diagCoordSeam_linkEquiv, antidiagCoordSeam_linkEquiv]
    simp

open Classical in
open scoped ComplexOrder in
/-- **Reflection positivity at the site mirror `x₂ = 0` of `D(a, b, 2m)`** with the antiperiodic
background: `0 ≤ Z(Θ₂ x · x)` for an even insertion `x` local in the open upper slabs
`0 < x₂ < m` of width `h`, `m = K h` (`chamberFunctional_axisReflectAut_mul_nonneg`; the
background is `axisCoordSeam` times the diagonal seams, invariant under the site reflection). -/
theorem chamberFunctional_diagTorus_axisReflectAut_mul_nonneg {h K : ℕ} (hm : m = K * h)
    {w : Fin 4 → ℝ} {ρ : ℝ} (hw : ∀ i, 0 ≤ w i) (hρ : |ρ| ≤ 1) (M : ℝ) (hr : 0 < r)
    {x : ConfigEven s (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))) r}
    (hx : IsLocalIns
      {c | ∃ j, j + 1 ≤ K ∧ c ∈ axisSlabCells (dvd_two_of_mem_diagTorus a b (2 * m)) h j}
      {c | ∃ j, j + 1 ≤ K ∧ c ∈ axisSlabCells (dvd_two_of_mem_diagTorus a b (2 * m)) h j}
      {u | ∃ j, j + 1 ≤ K ∧ u ∈ axisSlabSites (dvd_two_of_mem_diagTorus a b (2 * m)) h j}
      x) :
    0 ≤ chamberFunctional (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))) γ w ρ M
        (diagTorusBackground a b (2 * m) 1 1 1) r
        (fun q ↦ ((axisReflectAut (map_diagTorus_axisNeg a b (2 * m))
          (dvd_two_of_mem_diagTorus a b (2 * m)) (smul_axis_mem_diagTorus a b m) hγ hγγ x * x) q :
            _)) := by
  have hsplit : diagTorusBackground a b (2 * m) 1 1 1 =
      (diagCoordSeam 0 1 (dvd_sub_of_mem_diagTorus a b (2 * m)) *
        antidiagCoordSeam 0 1 (dvd_add_of_mem_diagTorus a b (2 * m))) *
        axisCoordSeam 2 (dvd_two_of_mem_diagTorus a b (2 * m)) := by
    simp only [diagTorusBackground, zpow_one]
  rw [hsplit]
  refine chamberFunctional_axisReflectAut_mul_nonneg (map_diagTorus_axisNeg a b (2 * m))
    (dvd_two_of_mem_diagTorus a b (2 * m)) (smul_axis_mem_diagTorus a b m) hγ hγγ hm hw hρ M ?_
    hr hx
  rw [reflectLinkField_mul, reflectLinkField_axisOf_diagCoordSeam _ _ _ _ (by decide)
    (by decide), reflectLinkField_axisOf_antidiagCoordSeam _ _ _ _ (by decide) (by decide)]

end DiagonalTorusAxisLinkNonneg

section DiagonalTorusFold

open MeasureTheory.GibbsMeasure (slabMove slabCopy layerMove cellMove slabFold slabPlace
  torusPosFinset cellMove_eq_layerMove_three prod_layerMove_slabCopy slabFold_eq_reflect_mul)

variable (a b m : ℕ) (g N : Fin 3 → ℕ) {s : Type*} [Fintype s] [DecidableEq s] (r : ℝ)
  {γ : Fin 3 → Matrix s s ℂ} (hγ : ∀ μ, (γ μ).IsHermitian)
  (hγγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0)
  [Fintype ((Fin 3 → ℤ) ⧸ diagTorus a b ((2 * m : ℕ) : ℤ))]
  [LinearOrder ((((Fin 3 → ℤ) ⧸ diagTorus a b ((2 * m : ℕ) : ℤ)) × SignedPerm (Fin 3)) × s)]
  [NeZero a] [NeZero b] [NeZero m] [∀ i, NeZero (N i)]

open Classical in
open scoped ComplexOrder in
/-- **One layer of a folded array of `D(a, b, 2m)` has a nonnegative partition function**: for an
array `A` of even insertions local in the open cells of the frame and a layer `j` of the direction
`x₂`, `0 ≤ Z_D[∏_κ (layerMove slabCopy x₂ j A)_κ]`. The product is the slab fold `Θ₂ X · X` of the
layer content `T₂^j M_j ∏_{κ₂ = j} A_κ` moved to the link slab `0` (`prod_layerMove_slabCopy`,
`slabFold_eq_reflect_mul`), `X` local in the upper link slabs, nonnegative by reflection
positivity at the link mirror `x₂ = -1/2`
(`chamberFunctional_diagTorus_axisLinkReflectAut_mul_nonneg`). -/
theorem chamberFunctional_diagTorus_prod_layerMove_slabCopy_nonneg (ha : a = N 0 * (2 * g 0))
    (hb : b = N 1 * (2 * g 1)) (hm : m = N 2 * g 2) {w : Fin 4 → ℝ} {ρ : ℝ} (hw : ∀ i, 0 ≤ w i)
    (hρ : |ρ| ≤ 1) (M : ℝ) (hr : 0 < r)
    (A : (∀ i, Fin (2 * N i)) →
      ConfigEven s (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))) r)
    (hA : ∀ κ, DiagTorusCellLocal a b m g s r (κ 0) (κ 1) (κ 2) (A κ)) (j : Fin (2 * N 2)) :
    0 ≤ chamberFunctional (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))) γ w ρ M
          (diagTorusBackground a b (2 * m) 1 1 1) r (fun q ↦ ((∏ κ, layerMove
          (fun c u v x ↦ slabCopy (diagTorusFrameShift a b m g s r c)
            (diagTorusFrameReflect a b m s r hγ hγγ c) u v x) 2 j A κ) q : _)) := by
  have e1 : diagTorusFrameShift a b m g s r 2 = axisShiftAut (s := s) (r := r)
      (Γ := diagTorus a b ((2 * m : ℕ) : ℤ)) (2 : Fin 3) (g 2) := rfl
  have e2 : diagTorusFrameReflect a b m s r hγ hγγ 2 = axisLinkReflectAut (m := m)
      (map_diagTorus_axisNeg a b (2 * m)) (dvd_two_of_mem_diagTorus a b (2 * m))
        (smul_axis_mem_diagTorus a b m) hγ hγγ := rfl
  have hprod := prod_layerMove_slabCopy (L := N) (a := 2) (diagTorusFrameShift a b m g s r)
    (diagTorusFrameReflect a b m s r hγ hγγ) (diagTorusFrameReflect_mul_self a b m r hγ hγγ 2)
    (diagTorusFrameReflect_mul_shift_mul_reflect a b m g r hγ hγγ 2) j A
  -- the content of the layer `j`, moved to the link slab `0`
  have hY : AxisLinkSlabLocal (dvd_two_of_mem_diagTorus a b (2 * m)) s r (g 2) 0
      ((diagTorusFrameShift a b m g s r 2 ^ (j : ℕ)) (slabMove (N 2)
        (diagTorusFrameShift a b m g s r 2) (diagTorusFrameReflect a b m s r hγ hγγ 2) j j
          (∏ κ ∈ Finset.univ.filter (fun κ : ∀ i, Fin (2 * N i) ↦ κ 2 = j), A κ))) := by
    rw [map_prod, map_prod]
    refine isLocalIns_prod_of_forall _ fun κ hκ ↦ ?_
    have hκ2 : κ 2 = j := (Finset.mem_filter.1 hκ).2
    have hu : Function.update κ 2 j = κ := Function.update_eq_self_iff.2 hκ2.symm
    have h1 := diagTorusCellLocal_slabMove a b m g N r hγ hγγ ha hb hm 2 κ j j (A κ)
      (by rw [hu]; exact hA κ)
    rw [hu] at h1
    have h2 := diagTorusCellLocal_pow a b m g N r hγ hγγ ha hb hm 2 κ _ h1
    rw [hκ2] at h2
    refine h2.mono ?_ ?_ ?_
    all_goals exact fun _ h ↦ h.2
  rw [e1, e2] at hprod hY
  have hX := isLocalIns_prod_axisLinkSlabPlace (map_diagTorus_axisNeg a b (2 * m))
    (dvd_two_of_mem_diagTorus a b (2 * m)) (smul_axis_mem_diagTorus a b m) hγ hγγ hm
    (fun _ ↦ hY) fun z ↦ (0, !decide (Even z.val))
  have hfold := hprod.trans (slabFold_eq_reflect_mul (axisShiftAut_pow
    (smul_axis_mem_diagTorus a b m) hm) (LatticeReflection.reflectAut_mul_self _ _ hγ hγγ)
    (axisLinkReflectAut_mul_axisShiftAut_mul_axisLinkReflectAut _ _ _ hγ hγγ (g 2)) _)
  let Zf : ConfigEven s (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))) r → ℂ :=
    fun X ↦ chamberFunctional (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))) γ w ρ M
      (diagTorusBackground a b (2 * m) 1 1 1) r (fun q ↦ (X q : _))
  exact (chamberFunctional_diagTorus_axisLinkReflectAut_mul_nonneg a b m hγ hγγ hm hw hρ M hr
    hX).trans_eq (congrArg Zf hfold).symm

open Classical in
open scoped ComplexOrder in
/-- **The folded partition functions of the cells of `D(a, b, 2m)` are nonnegative** ([QED3]
`eq:slab-chessboard-norm`, QED3.tex 31a47c5 L2042–2044: "Its defining partition function is
nonnegative, by the first identity of eq:slab-fold-holder applied to one layer of the folded
array"; on `D(a, b, 2m)` in its diagonal frame, the fold `Fold_κ G_κ = ∏_κ' G_κ^{[κ']}` with the
source's copies `slabCopy` composed in the order `ℓ₋`, `ℓ₊`, `x₂`): for an array `G` of even
insertions local in the open cells, `0 ≤ Z_D[Fold_κ G_κ]`. The fold is one layer, in the direction
`x₂`, of the array folded through `ℓ₋`, `ℓ₊` (`cellMove_eq_layerMove_three`,
`diagTorusCellLocal_layerMove_slabCopy`), and
`chamberFunctional_diagTorus_prod_layerMove_slabCopy_nonneg` applies. The nonnegativity is proved
by reflection positivity at the link mirror, not through the transfer-operator identity of
`eq:slab-fold-holder` (L1952–1953). -/
theorem chamberFunctional_diagTorus_prod_cellMove_slabCopy_nonneg (ha : a = N 0 * (2 * g 0))
    (hb : b = N 1 * (2 * g 1)) (hm : m = N 2 * g 2) {w : Fin 4 → ℝ} {ρ : ℝ} (hw : ∀ i, 0 ≤ w i)
    (hρ : |ρ| ≤ 1) (M : ℝ) (hr : 0 < r)
    (G : (∀ i, Fin (2 * N i)) →
      ConfigEven s (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))) r)
    (hG : ∀ κ, DiagTorusCellLocal a b m g s r (κ 0) (κ 1) (κ 2) (G κ)) (κ : ∀ i, Fin (2 * N i)) :
    0 ≤ chamberFunctional (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))) γ w ρ M
          (diagTorusBackground a b (2 * m) 1 1 1) r (fun q ↦ ((∏ κ', cellMove
          (fun c u v x ↦ slabCopy (diagTorusFrameShift a b m g s r c)
            (diagTorusFrameReflect a b m s r hγ hγγ c) u v x) κ (G κ) κ') q : _)) := by
  rw [cellMove_eq_layerMove_three]
  exact chamberFunctional_diagTorus_prod_layerMove_slabCopy_nonneg a b m g N r hγ hγγ ha hb hm hw
    hρ M hr _ (diagTorusCellLocal_layerMove_slabCopy a b m g N r hγ hγγ ha hb hm 1 (κ 1)
      (diagTorusCellLocal_layerMove_slabCopy a b m g N r hγ hγγ ha hb hm 0 (κ 0) hG)) (κ 2)

open Classical in
open scoped ComplexOrder in
/-- **The chessboard estimate of `D(a, b, 2m)` with the source's seminorms** ([QED3]
`eq:slab-chessboard-rectangular`, QED3.tex 31a47c5 L2047–2052, with
`‖G‖_𝕋 = Z_𝕋[Fold_𝕋 G]^{1/N}` of `eq:slab-chessboard-norm` L2036–2041, on `D(a, b, 2m)`,
rectangular in the diagonal frame): for the antiperiodic background, `a = N₀ · 2g₀`,
`b = N₁ · 2g₁`, `m = N₂ g₂`, and an array `G_κ` of even insertions local in the open cells `κ` of
the frame (`DiagTorusCellLocal`),

  `|Z_D[∏_κ G_κ]| ≤ ∏_κ Z_D[Fold_κ G_κ]^{1/N}` in `ℂ`,  `N = ∏_i 2Nᵢ` the number of cells,

`Fold_κ G_κ = ∏_κ' G_κ^{[κ']}` with the source's copies `slabCopy` (L2025–2030) composed in the
order `ℓ₋`, `ℓ₊`, `x₂` (`cellMove`), `Z_D[Fold_κ G_κ] ≥ 0`
(`chamberFunctional_diagTorus_prod_cellMove_slabCopy_nonneg`, L2042–2044), from
`norm_chamberFunctional_diagTorus_pow_le_prod_slabCopy`. The source's copy `G^{[κ']}` is the
action of the one element of the product of the three dihedral groups carrying `Q_κ` to `Q_κ'`
(L2025–2030): `cellMove` composes the copies of the three directions, in any order
(`foldl_perm_slabCopy_diagTorusFrame_eq_cellMove`; the copies of different directions commute,
`commute_slabCopy_diagTorusFrame`). NOT the source statement in the class and in the cells. The
class: `DiagTorusCellLocal` asks bounded coefficients, while the source's `G_κ ∈ 𝒜(Q_κ)`
(`eq:slab-admissible-product`, L1552–1565) have box factors of growth `e^{(1/2 - ε) ∑ (dÂ)²}`
(`eq:slab-box-growth`, L1484–1487), so `𝒜(Q_κ)` is not inside the class (owed, Divergences
LP1-GRASSMANN-SLAB, W103 r87). The cells: the torus
`D(a, b, 2m)` of the diagonal frame with the offsets `(0, 0, -1/2)` and the widths `2g₀, 2g₁, g₂`
of `ℓ₋, ℓ₊, x₂`; `eq:slab-cells` (L2018–2023) takes any admissible offsets (`ℤ` for `ℓ±`, `½ℤ`
for `x₃`, L612–614) and one width `h`: covered are these offsets with `h` even,
`2g₀ = 2g₁ = g₂ = h`, and their integer translates (`o₋ ≡ o₊ (mod 2)`, `o₃ ∈ 1/2 + ℤ`,
`norm_chamberFunctional_diagTorus_translate_le_prod_slabCopy`); the offsets with
`o₋ ≢ o₊ (mod 2)` or `o₃ ∈ ℤ`, and odd `h`, are owed (Divergences LP1-GRASSMANN-SLAB (ii)). -/
theorem norm_chamberFunctional_diagTorus_le_prod_slabCopy (ha : a = N 0 * (2 * g 0))
    (hb : b = N 1 * (2 * g 1)) (hm : m = N 2 * g 2) {w : Fin 4 → ℝ} {ρ : ℝ} (hw : ∀ i, 0 ≤ w i)
    (hρ : |ρ| ≤ 1) (M : ℝ) (hr : 0 < r)
    (G : (∀ i, Fin (2 * N i)) →
      ConfigEven s (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))) r)
    (hG : ∀ κ, DiagTorusCellLocal a b m g s r (κ 0) (κ 1) (κ 2) (G κ)) :
    ((‖chamberFunctional (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))) γ w ρ M
          (diagTorusBackground a b (2 * m) 1 1 1) r (fun q ↦ ((∏ κ, G κ) q : _))‖ : ℝ) : ℂ) ≤
      ∏ κ, chamberFunctional (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))) γ w ρ M
          (diagTorusBackground a b (2 * m) 1 1 1) r (fun q ↦ ((∏ κ', cellMove
          (fun c u v x ↦ slabCopy (diagTorusFrameShift a b m g s r c)
            (diagTorusFrameReflect a b m s r hγ hγγ c) u v x) κ (G κ) κ') q : _)) ^
            (1 / ((∏ i, (2 * N i) : ℕ) : ℂ)) :=
  ofReal_norm_le_prod_cpow_of_pow_le_prod (by simp only [Fintype.card_pi, Fintype.card_fin])
    (Finset.prod_pos fun i _ ↦ by have := NeZero.pos (N i); omega)
    (fun κ ↦ chamberFunctional_diagTorus_prod_cellMove_slabCopy_nonneg a b m g N r hγ hγγ ha hb hm
      hw hρ M hr G hG κ)
    (norm_chamberFunctional_diagTorus_pow_le_prod_slabCopy a b m g N r hγ hγγ ha hb hm hw hρ M hr
      G hG)

end DiagonalTorusFold

section DiagonalTorusFrameCommute

open MeasureTheory.GibbsMeasure (slabCopy commute_slabCopy_slabCopy)

variable (a b m : ℕ) (g : Fin 3 → ℕ) {s : Type*} [Fintype s] [DecidableEq s] (r : ℝ)
  {γ : Fin 3 → Matrix s s ℂ} (hγ : ∀ μ, (γ μ).IsHermitian)
  (hγγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0)
  [Fintype ((Fin 3 → ℤ) ⧸ diagTorus a b ((2 * m : ℕ) : ℤ))]
  [LinearOrder ((((Fin 3 → ℤ) ⧸ diagTorus a b ((2 * m : ℕ) : ℤ)) × SignedPerm (Fin 3)) × s)]
  [NeZero a] [NeZero b] [NeZero m]

omit [LinearOrder ((((Fin 3 → ℤ) ⧸ diagTorus a b ((2 * m : ℕ) : ℤ)) × SignedPerm (Fin 3)) × s)] in
open Classical in
/-- **The source's copies of the directions `ℓ₋` and `x₂` of `D(a, b, 2m)` commute** on the even
insertions: the translations and the reflections of the two directions commute
(`commute_diagShiftAut_axisShiftAut`, `commute_diagReflectAut_axisShiftAut`,
`commute_axisLinkReflectAut_diagShiftAut`, `commute_diagReflectAut_axisLinkReflectAut`), so the
copies `slabCopy` of the two dihedral groups commute (QED3.tex 31a47c5 L2025–2030: the product of
the dihedral groups acts). With the direction `ℓ₊`: its translation commutes with the moves of
`ℓ₋` and `x₂` (`commute_diagTorusFrameShift_one`, `commute_diagTorusFrameShift_one_reflect`), and
so does its reflection (`commute_diagTorusFrameReflect_one_shift`,
`commute_diagTorusFrameReflect_one_reflect`); all pairs: `commute_slabCopy_diagTorusFrame`. -/
theorem commute_slabCopy_diagTorusFrame_zero_two (j k j' k' : ℕ) :
    Commute (slabCopy (diagTorusFrameShift a b m g s r 0)
        (diagTorusFrameReflect a b m s r hγ hγγ 0) j k)
      (slabCopy (diagTorusFrameShift a b m g s r 2)
        (diagTorusFrameReflect a b m s r hγ hγγ 2) j' k') := by
  have e0 : diagTorusFrameShift a b m g s r 0 = diagShiftAut (s := s) (r := r)
      (Γ := diagTorus a b ((2 * m : ℕ) : ℤ)) (τ := 0) (σ := 1) (g 0) := rfl
  have e1 : diagTorusFrameReflect a b m s r hγ hγγ 0 = diagReflectAut (m := a) (by decide)
      (smul_diagonal_mem_diagTorus a b (2 * m)) (dvd_sub_of_mem_diagTorus a b (2 * m)) hγ hγγ :=
    rfl
  have e2 : diagTorusFrameShift a b m g s r 2 = axisShiftAut (s := s) (r := r)
      (Γ := diagTorus a b ((2 * m : ℕ) : ℤ)) (2 : Fin 3) (g 2) := rfl
  have e3 : diagTorusFrameReflect a b m s r hγ hγγ 2 = axisLinkReflectAut (m := m)
      (map_diagTorus_axisNeg a b (2 * m)) (dvd_two_of_mem_diagTorus a b (2 * m))
        (smul_axis_mem_diagTorus a b m) hγ hγγ := rfl
  rw [e0, e1, e2, e3]
  exact commute_slabCopy_slabCopy (commute_diagShiftAut_axisShiftAut _ _)
    (commute_axisLinkReflectAut_diagShiftAut (hμτ := by decide) (hμσ := by decide)
      (hneg := map_diagTorus_axisNeg a b (2 * m)) (hdvd' := dvd_two_of_mem_diagTorus a b (2 * m))
      (hmem' := smul_axis_mem_diagTorus a b m) hγ hγγ _).symm
    (commute_diagReflectAut_axisShiftAut (hτσ := by decide) (hμτ := by decide)
      (hμσ := by decide) (hmem := smul_diagonal_mem_diagTorus a b (2 * m))
      (hdvd := dvd_sub_of_mem_diagTorus a b (2 * m)) hγ hγγ _)
    (commute_diagReflectAut_axisLinkReflectAut (hτσ := by decide) (hμτ := by decide)
      (hμσ := by decide) (hmem := smul_diagonal_mem_diagTorus a b (2 * m))
      (hdvd := dvd_sub_of_mem_diagTorus a b (2 * m))
      (hneg := map_diagTorus_axisNeg a b (2 * m)) (hdvd' := dvd_two_of_mem_diagTorus a b (2 * m))
      (hmem' := smul_axis_mem_diagTorus a b m) hγ hγγ) j k j' k'

omit [Fintype s] [DecidableEq s]
  [LinearOrder ((((Fin 3 → ℤ) ⧸ diagTorus a b ((2 * m : ℕ) : ℤ)) × SignedPerm (Fin 3)) × s)]
  [NeZero a] [NeZero b] [NeZero m] in
open Classical in
/-- **The translation of the frame of `D(a, b, 2m)` in the direction `ℓ₊` is the translation by
`-g₁ e₊`** (`antidiagShiftAut`, native). -/
theorem diagTorusFrameShift_one :
    diagTorusFrameShift a b m g s r 1 =
      (shiftAut (s := s) (p := QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))) (r := r)
        (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))
          ((g 1 : ℤ) • (Pi.single 0 1 + Pi.single 1 1))))⁻¹ :=
  rfl

omit [Fintype s] [DecidableEq s]
  [LinearOrder ((((Fin 3 → ℤ) ⧸ diagTorus a b ((2 * m : ℕ) : ℤ)) × SignedPerm (Fin 3)) × s)]
  [NeZero a] [NeZero b] [NeZero m] in
open Classical in
/-- **The translations of the frame of `D(a, b, 2m)` commute with that of the direction `ℓ₊`.** -/
theorem commute_diagTorusFrameShift_one [Finite s] (i : Fin 3) :
    Commute (diagTorusFrameShift a b m g s r 1) (diagTorusFrameShift a b m g s r i) := by
  have := Fintype.ofFinite s
  have hT : ∃ v, diagTorusFrameShift a b m g s r i = (shiftAut (s := s) (r := r)
      (p := QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))) v)⁻¹ := by
    fin_cases i
    · exact ⟨_, rfl⟩
    · exact ⟨_, diagTorusFrameShift_one a b m g r⟩
    · exact ⟨_, rfl⟩
  obtain ⟨v, hv⟩ := hT
  rw [hv, diagTorusFrameShift_one]
  refine Commute.inv_inv ?_
  change _ * _ = _ * _
  rw [shiftAut_mul, shiftAut_mul]
  exact congrArg shiftAut (add_comm _ _)

omit [LinearOrder ((((Fin 3 → ℤ) ⧸ diagTorus a b ((2 * m : ℕ) : ℤ)) × SignedPerm (Fin 3)) × s)] in
open Classical in
/-- **The translation of the direction `ℓ₊` commutes with the reflections of the directions `ℓ₋`
and `x₂`** of the frame of `D(a, b, 2m)`: both fix `e₊`
(`commute_diagReflectAut_shiftAut_antidiag`, `commute_axisLinkReflectAut_shiftAut_antidiag`). -/
theorem commute_diagTorusFrameShift_one_reflect {i : Fin 3} (hi : i ≠ 1) :
    Commute (diagTorusFrameShift a b m g s r 1) (diagTorusFrameReflect a b m s r hγ hγγ i) := by
  rw [diagTorusFrameShift_one]
  refine Commute.inv_left ?_
  fin_cases i
  · change Commute _ (diagReflectAut (m := a) (by decide) (smul_diagonal_mem_diagTorus a b (2 * m))
      (dvd_sub_of_mem_diagTorus a b (2 * m)) hγ hγγ)
    exact (commute_diagReflectAut_shiftAut_antidiag (hτσ := by decide)
      (hmem := smul_diagonal_mem_diagTorus a b (2 * m))
      (hdvd := dvd_sub_of_mem_diagTorus a b (2 * m)) hγ hγγ _).symm
  · exact absurd rfl hi
  · change Commute _ (axisLinkReflectAut (m := m) (map_diagTorus_axisNeg a b (2 * m))
      (dvd_two_of_mem_diagTorus a b (2 * m)) (smul_axis_mem_diagTorus a b m) hγ hγγ)
    exact (commute_axisLinkReflectAut_shiftAut_antidiag (hμτ := by decide) (hμσ := by decide)
      (hneg := map_diagTorus_axisNeg a b (2 * m)) (hdvd' := dvd_two_of_mem_diagTorus a b (2 * m))
      (hmem' := smul_axis_mem_diagTorus a b m) hγ hγγ _).symm

omit [LinearOrder ((((Fin 3 → ℤ) ⧸ diagTorus a b ((2 * m : ℕ) : ℤ)) × SignedPerm (Fin 3)) × s)] in
open Classical in
/-- **The reflection of the direction `ℓ₊` commutes with the translations of the directions `ℓ₋`
and `x₂`** of the frame of `D(a, b, 2m)`: its linear part `(x₀, x₁, x₂) ↦ (-x₁, -x₀, x₂)` fixes
`e₀ - e₁` and `e₂` (`LatticeReflection.reflectAut_mul_shiftAut_comm`). -/
theorem commute_diagTorusFrameReflect_one_shift {i : Fin 3} (hi : i ≠ 1) :
    Commute (diagTorusFrameReflect a b m s r hγ hγγ 1) (diagTorusFrameShift a b m g s r i) := by
  have key (v : Fin 3 → ℤ) (hv : v 1 = -v 0) :
      Commute ((antidiagRefl a b (2 * m)).reflectAut (r := r) (s := s) antidiagNormal_dvd hγ hγγ)
        (shiftAut (s := s) (r := r) (p := QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ)))
          (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ)) v))⁻¹ := by
    refine Commute.inv_right
      (LatticeReflection.reflectAut_mul_shiftAut_comm _ antidiagNormal_dvd hγ hγγ ?_)
    funext j
    rw [SignedPerm.smul_apply]
    change (![-1, -1, 1] : Fin 3 → ℤˣ) j • v ((Equiv.swap 0 1)⁻¹ j) = v j
    fin_cases j <;> simp [Equiv.swap_apply_def, Units.smul_def, hv]
  fin_cases i
  · exact key _ (by simp [diagStep])
  · exact absurd rfl hi
  · exact key _ (by simp [LatticeGauge.axisStep])

omit [LinearOrder ((((Fin 3 → ℤ) ⧸ diagTorus a b ((2 * m : ℕ) : ℤ)) × SignedPerm (Fin 3)) × s)] in
open Classical in
/-- **The reflection of the direction `ℓ₊` commutes with the reflections of the directions `ℓ₋`
and `x₂`** of the frame of `D(a, b, 2m)` (the mirror `ℓ₋ = -1`, `oddMinus`, or `ℓ₋ = 0`; link or
site walls of `x₂`) on the even insertions:
the site maps and the linear parts commute (`AbelianGauge.chamberReflect_comm`,
`AbelianGauge.reflect_comm`) and the normals `e₀ + e₁ ⊥ e₀ - e₁, e₂`
(`LatticeReflection.reflectAut_mul_reflectAut_comm`). -/
theorem commute_diagTorusFrameReflectOf_one_reflect {site oddMinus : Bool} {i : Fin 3}
    (hi : i ≠ 1) :
    Commute (diagTorusFrameReflectOf a b m s r hγ hγγ site oddMinus 1)
      (diagTorusFrameReflectOf a b m s r hγ hγγ site oddMinus i) := by
  have e1 : diagTorusFrameReflectOf a b m s r hγ hγγ site oddMinus 1 =
      (antidiagRefl a b (2 * m)).reflectAut (r := r) (s := s) antidiagNormal_dvd hγ hγγ := rfl
  rw [e1]
  fin_cases i
  · change Commute _ ((MirrorHeight.diagonalOf (by decide : (0 : Fin 3) ≠ 1) a
      (smul_diagonal_mem_diagTorus a b (2 * m)) (dvd_sub_of_mem_diagTorus a b (2 * m))
        (bif oddMinus then -1 else 0)).toChamberSplit.refl.reflectAut (MirrorHeight.diagonalOf
            (by decide : (0 : Fin 3) ≠ 1) a
      (smul_diagonal_mem_diagTorus a b (2 * m)) (dvd_sub_of_mem_diagTorus a b (2 * m))
        (bif oddMinus then -1 else 0)).toChamberSplit.normal_dvd hγ hγγ)
    have hto : ∀ x, (antidiagRefl a b (2 * m)).toFun
        ((MirrorHeight.diagonalOf (by decide : (0 : Fin 3) ≠ 1) a
          (smul_diagonal_mem_diagTorus a b (2 * m)) (dvd_sub_of_mem_diagTorus a b (2 * m))
            (bif oddMinus then -1 else 0)).toChamberSplit.refl.toFun x) =
        (MirrorHeight.diagonalOf (by decide : (0 : Fin 3) ≠ 1) a
          (smul_diagonal_mem_diagTorus a b (2 * m)) (dvd_sub_of_mem_diagTorus a b (2 * m))
            (bif oddMinus then -1 else 0)).toChamberSplit.refl.toFun ((antidiagRefl a b
                (2 * m)).toFun x) := by
      intro x
      induction x using QuotientAddGroup.induction_on with
      | H y =>
        change (antidiagRefl a b (2 * m)).toFun (diagRefl 0 1 (bif oddMinus then -1 else 0) _
            (y : _)) =
          diagRefl 0 1 (bif oddMinus then -1 else 0) _ ((antidiagRefl a b (2 * m)).toFun (y : _))
        rw [diagRefl_mk, antidiagRefl_mk, antidiagRefl_mk, diagRefl_mk]
        congr 1
        funext j
        fin_cases j <;> cases oddMinus <;> simp [Equiv.swap_apply_def] <;> ring
    have hsp : (antidiagRefl a b (2 * m)).signedPerm *
        (MirrorHeight.diagonalOf (by decide : (0 : Fin 3) ≠ 1) a
          (smul_diagonal_mem_diagTorus a b (2 * m)) (dvd_sub_of_mem_diagTorus a b (2 * m))
            (bif oddMinus then -1 else 0)).toChamberSplit.refl.signedPerm =
        (MirrorHeight.diagonalOf (by decide : (0 : Fin 3) ≠ 1) a
          (smul_diagonal_mem_diagTorus a b (2 * m)) (dvd_sub_of_mem_diagTorus a b (2 * m))
            (bif oddMinus then -1 else 0)).toChamberSplit.refl.signedPerm * (antidiagRefl a b
                (2 * m)).signedPerm := by
      refine SemidirectProduct.ext (funext fun j ↦ ?_) (Equiv.ext fun _ ↦ rfl)
      rw [SignedPerm.mul_left_apply, SignedPerm.mul_left_apply]
      change (![-1, -1, 1] : Fin 3 → ℤˣ) j * 1 =
        1 * (![-1, -1, 1] : Fin 3 → ℤˣ) ((Equiv.swap 0 1)⁻¹ j)
      fin_cases j <;> decide
    exact LatticeReflection.reflectAut_mul_reflectAut_comm _ _ _ _ hγ hγγ
      (AbelianGauge.chamberReflect_comm hto hsp)
      (by change (Pi.single 0 1 + Pi.single 1 1 : Fin 3 → ℤ) ⬝ᵥ
            (Pi.single 0 1 + Pi.single 1 (-1)) = 0
          simp [dotProduct, Fin.sum_univ_three])
      (AbelianGauge.reflect_comm hto hsp)
  · exact absurd rfl hi
  · cases site
    · change Commute _ ((axisLinkOf (m := m) 2 (map_diagTorus_axisNeg a b (2 * m))
        (dvd_two_of_mem_diagTorus a b (2 * m))
          (smul_axis_mem_diagTorus a b m)).toChamberSplit.refl.reflectAut
        (axisLinkOf (m := m) 2 (map_diagTorus_axisNeg a b (2 * m))
          (dvd_two_of_mem_diagTorus a b (2 * m))
            (smul_axis_mem_diagTorus a b m)).toChamberSplit.normal_dvd hγ hγγ)
      have hto : ∀ x, (antidiagRefl a b (2 * m)).toFun
          ((axisLinkOf (m := m) 2 (map_diagTorus_axisNeg a b (2 * m))
            (dvd_two_of_mem_diagTorus a b (2 * m))
              (smul_axis_mem_diagTorus a b m)).toChamberSplit.refl.toFun x) =
          (axisLinkOf (m := m) 2 (map_diagTorus_axisNeg a b (2 * m))
            (dvd_two_of_mem_diagTorus a b (2 * m))
              (smul_axis_mem_diagTorus a b m)).toChamberSplit.refl.toFun
            ((antidiagRefl a b (2 * m)).toFun x) := by
        intro x
        induction x using QuotientAddGroup.induction_on with
        | H y =>
          change (antidiagRefl a b (2 * m)).toFun (axisLinkRefl 2 _ (y : _)) =
            axisLinkRefl 2 _ ((antidiagRefl a b (2 * m)).toFun (y : _))
          rw [axisLinkRefl_mk, antidiagRefl_mk, antidiagRefl_mk, axisLinkRefl_mk]
          congr 1
          funext j
          fin_cases j <;> simp [axisNeg_apply]
      have hsp : (antidiagRefl a b (2 * m)).signedPerm *
          (axisLinkOf (m := m) 2 (map_diagTorus_axisNeg a b (2 * m))
            (dvd_two_of_mem_diagTorus a b (2 * m))
              (smul_axis_mem_diagTorus a b m)).toChamberSplit.refl.signedPerm =
          (axisLinkOf (m := m) 2 (map_diagTorus_axisNeg a b (2 * m))
            (dvd_two_of_mem_diagTorus a b (2 * m))
              (smul_axis_mem_diagTorus a b m)).toChamberSplit.refl.signedPerm *
            (antidiagRefl a b (2 * m)).signedPerm := by
        refine SemidirectProduct.ext (funext fun j ↦ ?_) (Equiv.ext fun _ ↦ rfl)
        rw [SignedPerm.mul_left_apply, SignedPerm.mul_left_apply]
        change (![-1, -1, 1] : Fin 3 → ℤˣ) j *
            (if (Equiv.swap (0 : Fin 3) 1)⁻¹ j = 2 then -1 else 1) =
          (if j = 2 then -1 else 1) * (![-1, -1, 1] : Fin 3 → ℤˣ) j
        fin_cases j <;> decide
      exact LatticeReflection.reflectAut_mul_reflectAut_comm _ _ _ _ hγ hγγ
        (AbelianGauge.chamberReflect_comm hto hsp)
        (by change (Pi.single 0 1 + Pi.single 1 1 : Fin 3 → ℤ) ⬝ᵥ Pi.single 2 1 = 0
            simp [dotProduct, Fin.sum_univ_three])
        (AbelianGauge.reflect_comm hto hsp)
    · change Commute _ ((axisOf (m := m) 2 (map_diagTorus_axisNeg a b (2 * m))
        (dvd_two_of_mem_diagTorus a b (2 * m))
          (smul_axis_mem_diagTorus a b m)).toChamberSplit.refl.reflectAut
        (axisOf (m := m) 2 (map_diagTorus_axisNeg a b (2 * m))
          (dvd_two_of_mem_diagTorus a b (2 * m))
            (smul_axis_mem_diagTorus a b m)).toChamberSplit.normal_dvd hγ hγγ)
      have hto : ∀ x, (antidiagRefl a b (2 * m)).toFun
          ((axisOf (m := m) 2 (map_diagTorus_axisNeg a b (2 * m))
            (dvd_two_of_mem_diagTorus a b (2 * m))
              (smul_axis_mem_diagTorus a b m)).toChamberSplit.refl.toFun x) =
          (axisOf (m := m) 2 (map_diagTorus_axisNeg a b (2 * m))
            (dvd_two_of_mem_diagTorus a b (2 * m))
              (smul_axis_mem_diagTorus a b m)).toChamberSplit.refl.toFun
            ((antidiagRefl a b (2 * m)).toFun x) := by
        intro x
        induction x using QuotientAddGroup.induction_on with
        | H y =>
          change (antidiagRefl a b (2 * m)).toFun (axisRefl 2 _ (y : _)) =
            axisRefl 2 _ ((antidiagRefl a b (2 * m)).toFun (y : _))
          rw [axisRefl_mk, antidiagRefl_mk, antidiagRefl_mk, axisRefl_mk]
          congr 1
          funext j
          fin_cases j <;> simp [axisNeg_apply]
      have hsp : (antidiagRefl a b (2 * m)).signedPerm *
          (axisOf (m := m) 2 (map_diagTorus_axisNeg a b (2 * m))
            (dvd_two_of_mem_diagTorus a b (2 * m))
              (smul_axis_mem_diagTorus a b m)).toChamberSplit.refl.signedPerm =
          (axisOf (m := m) 2 (map_diagTorus_axisNeg a b (2 * m))
            (dvd_two_of_mem_diagTorus a b (2 * m))
              (smul_axis_mem_diagTorus a b m)).toChamberSplit.refl.signedPerm *
            (antidiagRefl a b (2 * m)).signedPerm := by
        refine SemidirectProduct.ext (funext fun j ↦ ?_) (Equiv.ext fun _ ↦ rfl)
        rw [SignedPerm.mul_left_apply, SignedPerm.mul_left_apply]
        change (![-1, -1, 1] : Fin 3 → ℤˣ) j *
            (if (Equiv.swap (0 : Fin 3) 1)⁻¹ j = 2 then -1 else 1) =
          (if j = 2 then -1 else 1) * (![-1, -1, 1] : Fin 3 → ℤˣ) j
        fin_cases j <;> decide
      exact LatticeReflection.reflectAut_mul_reflectAut_comm _ _ _ _ hγ hγγ
        (AbelianGauge.chamberReflect_comm hto hsp)
        (by change (Pi.single 0 1 + Pi.single 1 1 : Fin 3 → ℤ) ⬝ᵥ Pi.single 2 1 = 0
            simp [dotProduct, Fin.sum_univ_three])
        (AbelianGauge.reflect_comm hto hsp)

omit [LinearOrder ((((Fin 3 → ℤ) ⧸ diagTorus a b ((2 * m : ℕ) : ℤ)) × SignedPerm (Fin 3)) × s)] in
/-- **The reflection of the direction `ℓ₊` commutes with the reflections of the directions `ℓ₋`
and `x₂`** of the frame of `D(a, b, 2m)` (link planes of `x₂`, the mirror `ℓ₋ = 0`). -/
theorem commute_diagTorusFrameReflect_one_reflect {i : Fin 3} (hi : i ≠ 1) :
    Commute (diagTorusFrameReflect a b m s r hγ hγγ 1)
      (diagTorusFrameReflect a b m s r hγ hγγ i) :=
  commute_diagTorusFrameReflectOf_one_reflect a b m r hγ hγγ (site := false) (oddMinus := false) hi

omit [LinearOrder ((((Fin 3 → ℤ) ⧸ diagTorus a b ((2 * m : ℕ) : ℤ)) × SignedPerm (Fin 3)) × s)] in
open Classical in
/-- **The source's copies of different directions of the frame of `D(a, b, 2m)` commute** on the
even insertions (QED3.tex 31a47c5 L2025–2030: the product of the three dihedral groups acts):
the translations and reflections of different directions commute
(`commute_slabCopy_diagTorusFrame_zero_two`, `commute_diagTorusFrameShift_one`,
`commute_diagTorusFrameShift_one_reflect`, `commute_diagTorusFrameReflect_one_shift`,
`commute_diagTorusFrameReflect_one_reflect`). -/
theorem commute_slabCopy_diagTorusFrame {i i' : Fin 3} (hii' : i ≠ i') (j k j' k' : ℕ) :
    Commute (slabCopy (diagTorusFrameShift a b m g s r i)
        (diagTorusFrameReflect a b m s r hγ hγγ i) j k)
      (slabCopy (diagTorusFrameShift a b m g s r i')
        (diagTorusFrameReflect a b m s r hγ hγγ i') j' k') := by
  have h1 (i' : Fin 3) (hi' : i' ≠ 1) (j k j' k' : ℕ) :
      Commute (slabCopy (diagTorusFrameShift a b m g s r 1)
          (diagTorusFrameReflect a b m s r hγ hγγ 1) j k)
        (slabCopy (diagTorusFrameShift a b m g s r i')
          (diagTorusFrameReflect a b m s r hγ hγγ i') j' k') :=
    commute_slabCopy_slabCopy (commute_diagTorusFrameShift_one a b m g r i')
      (commute_diagTorusFrameShift_one_reflect a b m g r hγ hγγ hi')
      (commute_diagTorusFrameReflect_one_shift a b m g r hγ hγγ hi')
      (commute_diagTorusFrameReflect_one_reflect a b m r hγ hγγ hi') j k j' k'
  fin_cases i <;> fin_cases i'
  · exact absurd rfl hii'
  · exact (h1 0 (by decide) j' k' j k).symm
  · exact commute_slabCopy_diagTorusFrame_zero_two a b m g r hγ hγγ j k j' k'
  · exact h1 0 (by decide) j k j' k'
  · exact absurd rfl hii'
  · exact h1 2 (by decide) j k j' k'
  · exact (commute_slabCopy_diagTorusFrame_zero_two a b m g r hγ hγγ j' k' j k).symm
  · exact (h1 2 (by decide) j' k' j k).symm
  · exact absurd rfl hii'

omit [LinearOrder ((((Fin 3 → ℤ) ⧸ diagTorus a b ((2 * m : ℕ) : ℤ)) × SignedPerm (Fin 3)) × s)] in
open Classical in
/-- **The source's copy `G^{[κ']}` on `D(a, b, 2m)` does not depend on the order of the
directions** (QED3.tex 31a47c5 L2025–2030, "exactly one element of this group carries a given
open cell to any specified open cell"): composing the copies of the directions in any order `π`
gives the `cellMove` of the order `ℓ₋, ℓ₊, x₂`. -/
theorem foldl_perm_slabCopy_diagTorusFrame_eq_cellMove {N : Fin 3 → ℕ} (π : Equiv.Perm (Fin 3))
    (κ₀ : ∀ i, Fin (2 * N i))
    (G : ConfigEven s (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))) r)
    (κ : ∀ i, Fin (2 * N i)) :
    Fin.foldl 3 (fun x c ↦ slabCopy (diagTorusFrameShift a b m g s r (π c))
        (diagTorusFrameReflect a b m s r hγ hγγ (π c)) (κ₀ (π c)) (κ (π c)) x) G =
      MeasureTheory.GibbsMeasure.cellMove (fun c u v x ↦ slabCopy
        (diagTorusFrameShift a b m g s r c) (diagTorusFrameReflect a b m s r hγ hγγ c) u v x)
        κ₀ G κ :=
  MeasureTheory.GibbsMeasure.foldl_perm_eq_cellMove_of_commute (fun c u v ↦ slabCopy
      (diagTorusFrameShift a b m g s r c) (diagTorusFrameReflect a b m s r hγ hγγ c) u v)
    (fun _ _ hcc' u v u' v' ↦ commute_slabCopy_diagTorusFrame a b m g r hγ hγγ hcc' u v u' v')
    π κ₀ G κ

open Classical in
/-- **The fold of a copy on `D(a, b, 2m)` is the fold of the original** (QED3.tex 31a47c5
L2025–2030, L2036–2041: `Fold_𝕋 G^{[κ]} = Fold_𝕋 G`, so the copies have the seminorm of the
original): the copies of one direction compose (`slabCopy_mul_slabCopy`,
`diagTorusFrameReflect_mul_self`, `diagTorusFrameReflect_mul_shift_mul_reflect`) and the copies
of different directions commute (`commute_slabCopy_diagTorusFrame`), so the move `κ → κ'` of the
copy of `G` in the cell `κ` is the move `κ₀ → κ'` of `G` (`cellMove_cellMove`). -/
theorem cellMove_cellMove_slabCopy_diagTorusFrame {N : Fin 3 → ℕ} (κ₀ κ κ' : ∀ i, Fin (2 * N i))
    (G : ConfigEven s (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))) r) :
    MeasureTheory.GibbsMeasure.cellMove (fun c u v x ↦ slabCopy
        (diagTorusFrameShift a b m g s r c) (diagTorusFrameReflect a b m s r hγ hγγ c) u v x) κ
        (MeasureTheory.GibbsMeasure.cellMove (fun c u v x ↦ slabCopy
          (diagTorusFrameShift a b m g s r c) (diagTorusFrameReflect a b m s r hγ hγγ c) u v x)
          κ₀ G κ) κ' =
      MeasureTheory.GibbsMeasure.cellMove (fun c u v x ↦ slabCopy
        (diagTorusFrameShift a b m g s r c) (diagTorusFrameReflect a b m s r hγ hγγ c) u v x)
        κ₀ G κ' :=
  MeasureTheory.GibbsMeasure.cellMove_cellMove
    (fun c c' hcc' u v u' v' x ↦ by
      simpa only [MulAut.mul_apply] using
        DFunLike.congr_fun (commute_slabCopy_diagTorusFrame a b m g r hγ hγγ hcc' u v u' v').eq x)
    (fun c u v w x ↦ by
      rw [← MulAut.mul_apply, MeasureTheory.GibbsMeasure.slabCopy_mul_slabCopy
        (diagTorusFrameReflect_mul_self a b m r hγ hγγ c)
        (diagTorusFrameReflect_mul_shift_mul_reflect a b m g r hγ hγγ c)])
    κ₀ κ κ' G

end DiagonalTorusFrameCommute

/-! ### The copies under the translation by one slab of `ℓ₊` -/

section DiagonalTorusShiftCopy

open MeasureTheory.GibbsMeasure (slabCopy cellMove commute_slabCopy slabCopy_succ_succ
  slabCopy_mod_left slabCopy_mod_right)

/-- **The translation gauge of `ℓ₊` is a constant sign on each open antidiagonal slab** (the
`ℓ₊` form of `LatticeGauge.levelGauge_shift_eq`): for `b = N · 2g`, on the open slab `j < 2N` of
width `2g` the gauge `-1` on the `2g` levels of `ℓ₊` below `0` is `-1` on the last slab and `1`
on the others. -/
theorem antidiagStepGauge_eq_of_mem_antidiagSlabSites {a b c g N : ℕ} [NeZero b]
    (hb : b = N * (2 * g)) {j : ℕ} (hj : j + 1 ≤ 2 * N)
    {x : ((Fin 3 → ℤ) ⧸ diagTorus (a : ℤ) (b : ℤ) (c : ℤ)) × SignedPerm (Fin 3)}
    (hx : x ∈ antidiagSlabSites (dvd_add_of_mem_diagTorus a b c) (2 * g) j) :
    (if 2 * b ≤ (antidiagCoord 0 1 0 (dvd_add_of_mem_diagTorus a b c) x.1).val + 2 * g
      then (-1 : Circle) else 1) = if j + 1 = 2 * N then -1 else 1 := by
  obtain ⟨i, hi1, hih, hx⟩ := hx
  rw [hx, LatticeGauge.val_slabLevel hb hj (by omega)]
  have h1 : (j + 1) * (2 * g) ≤ 2 * N * (2 * g) := Nat.mul_le_mul_right _ hj
  have h2 : 2 * b = 2 * N * (2 * g) := by rw [hb, mul_assoc]
  by_cases hjN : j + 1 = 2 * N
  · rw [ite_eq_left hjN, ite_eq_left]
    rw [h2, ← hjN, Nat.succ_mul]
    omega
  · rw [ite_eq_right hjN, ite_eq_right]
    have h3 : (j + 2) * (2 * g) ≤ 2 * N * (2 * g) := Nat.mul_le_mul_right _ (by omega)
    rw [show j + 2 = j + 1 + 1 from rfl, Nat.succ_mul, Nat.succ_mul] at h3
    omega

/-- A property of the cell and its content is preserved by a move through the frame
if it is preserved when a single coordinate and the corresponding content are moved. -/
theorem _root_.MeasureTheory.GibbsMeasure.cellMove_induction {d : ℕ} {N : Fin d → ℕ} {A : Type*}
    (θ : (i : Fin d) → Fin (N i) → Fin (N i) → A → A)
    (P : (∀ i, Fin (N i)) → A → Prop)
    (step : ∀ i K k x, P K x → P (Function.update K i k) (θ i (K i) k x))
    (κ₀ : ∀ i, Fin (N i)) (x : A) (hx : P κ₀ x) (κ : ∀ i, Fin (N i)) :
    P κ (cellMove θ κ₀ x κ) := by
  let cut (j : ℕ) (i : Fin d) : Fin (N i) := if i.val < j then κ i else κ₀ i
  have aux (j : ℕ) (hj : j ≤ d) :
      P (cut j) (Fin.foldl j (fun y i ↦ θ (i.castLE hj) (κ₀ (i.castLE hj))
        (κ (i.castLE hj)) y) x) := by
    induction j with
    | zero => simpa [cut] using hx
    | succ j ih =>
      rw [Fin.foldl_succ_last]
      let i : Fin d := ⟨j, hj⟩
      have hu : cut (j + 1) = Function.update (cut j) i (κ i) := by
        funext k
        by_cases h : k = i
        · subst k
          rw [Function.update_self]
          exact if_pos (Nat.lt_succ_self j)
        · rw [Function.update_of_ne h]
          have hne : k.val ≠ j := fun e ↦ h (Fin.ext e)
          simp only [cut, show k.val < j + 1 ↔ k.val < j by omega]
      have hi : cut j i = κ₀ i := if_neg (Nat.lt_irrefl j)
      have hs := step i (cut j) (κ i) _ (ih (Nat.le_of_succ_le hj))
      rw [hi, ← hu] at hs
      exact hs
  have h := aux d le_rfl
  rw [show cut d = κ from funext fun i ↦ if_pos i.isLt] at h
  exact h

/-- info: 'MeasureTheory.GibbsMeasure.cellMove_induction' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MeasureTheory.GibbsMeasure.cellMove_induction

variable (a b m : ℕ) (g N : Fin 3 → ℕ) {s : Type*} [Fintype s] [DecidableEq s] (r : ℝ)
  {γ : Fin 3 → Matrix s s ℂ} (hγ : ∀ μ, (γ μ).IsHermitian)
  (hγγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0)
  [Fintype ((Fin 3 → ℤ) ⧸ diagTorus a b ((2 * m : ℕ) : ℤ))]
  [LinearOrder ((((Fin 3 → ℤ) ⧸ diagTorus a b ((2 * m : ℕ) : ℤ)) × SignedPerm (Fin 3)) × s)]
  [NeZero a] [NeZero b] [NeZero m] [∀ i, NeZero (N i)]

open Classical in
/-- **The source's copies keep cell-local insertions cell-local**: if `G` is local in the open
cell `κ₀` of `D(a, b, 2m)`, its copy `G^{[κ]}` (`cellMove`) is local in the open cell `κ`
(`diagTorusCellLocal_slabCopy` in each direction). -/
theorem diagTorusCellLocal_cellMove_slabCopy (ha : a = N 0 * (2 * g 0))
    (hb : b = N 1 * (2 * g 1)) (hm : m = N 2 * g 2) {κ₀ : ∀ i, Fin (2 * N i)}
    {G : ConfigEven s (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))) r}
    (hG : DiagTorusCellLocal a b m g s r (κ₀ 0) (κ₀ 1) (κ₀ 2) G) (κ : ∀ i, Fin (2 * N i)) :
    DiagTorusCellLocal a b m g s r (κ 0) (κ 1) (κ 2) (cellMove (fun c u v x ↦ slabCopy
      (diagTorusFrameShift a b m g s r c) (diagTorusFrameReflect a b m s r hγ hγγ c) u v x)
        κ₀ G κ) := by
  have step (i : Fin 3) (K : ∀ i, Fin (2 * N i)) (k : Fin (2 * N i))
      (x : ConfigEven s (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))) r)
      (hx : DiagTorusCellLocal a b m g s r (K 0) (K 1) (K 2) x) :
      DiagTorusCellLocal a b m g s r (Function.update K i k 0) (Function.update K i k 1)
        (Function.update K i k 2) (slabCopy (diagTorusFrameShift a b m g s r i)
          (diagTorusFrameReflect a b m s r hγ hγγ i) (K i) k x) :=
    diagTorusCellLocal_slabCopy a b m g N r hγ hγγ ha hb hm i K (K i) k x
      (by simpa only [Function.update_eq_self] using hx)
  exact MeasureTheory.GibbsMeasure.cellMove_induction (N := fun i ↦ 2 * N i)
    (fun c u v x ↦ slabCopy (diagTorusFrameShift a b m g s r c)
      (diagTorusFrameReflect a b m s r hγ hγγ c) u v x)
    (fun K ↦ DiagTorusCellLocal a b m g s r (K 0) (K 1) (K 2)) step κ₀ G hG κ

omit [∀ i, NeZero (N i)] in
open Classical in
/-- **The copies of the frame of `D(a, b, 2m)` intertwine the translation by one slab of `ℓ₊`**
(QED3.tex 31a47c5 L2025–2030: the translation by one slab carries the walls of `ℓ₊` to walls and
commutes with the moves of `ℓ₋` and `x₂`): for `b = N₁ · 2g₁`, moving the translate `T₊⁻¹ G` of
`G` up by one slab of `ℓ₊` from the cell `κp` to the cell `κp'` (the cells `κ`, `κ'` moved up by
one slab of `ℓ₊` modulo `2N₁`) is `T₊⁻¹` of moving `G` from `κ` to `κ'` (`slabCopy_succ_succ`,
`slabCopy_mod_left`, `slabCopy_mod_right`, `commute_diagTorusFrameShift_one`,
`commute_diagTorusFrameShift_one_reflect`). -/
theorem cellMove_slabCopy_diagTorusFrame_shift_one_inv (hb : b = N 1 * (2 * g 1))
    {κ κp κ' κp' : ∀ i, Fin (2 * N i)} (hκ : ∀ i, i ≠ 1 → κp i = κ i)
    (h₁ : (κp 1 : ℕ) = (κ 1 + 1) % (2 * N 1)) (hκ' : ∀ i, i ≠ 1 → κp' i = κ' i)
    (h₁' : (κp' 1 : ℕ) = (κ' 1 + 1) % (2 * N 1))
    (G : ConfigEven s (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))) r) :
    cellMove (fun c u v x ↦ slabCopy (diagTorusFrameShift a b m g s r c)
        (diagTorusFrameReflect a b m s r hγ hγγ c) u v x) κp
        ((diagTorusFrameShift a b m g s r 1)⁻¹ G) κp' =
      (diagTorusFrameShift a b m g s r 1)⁻¹ (cellMove (fun c u v x ↦ slabCopy
        (diagTorusFrameShift a b m g s r c) (diagTorusFrameReflect a b m s r hγ hγγ c) u v x)
        κ G κ') := by
  have hT : diagTorusFrameShift a b m g s r 1 ^ (2 * N 1) = 1 :=
    antidiagShiftAut_pow a b (2 * m) r hb
  have hc (i : Fin 3) (hi : i ≠ 1) {j k j' k' : ℕ} (hj : j = j') (hk : k = k')
      (x : ConfigEven s (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))) r) :
      slabCopy (diagTorusFrameShift a b m g s r i) (diagTorusFrameReflect a b m s r hγ hγγ i) j k
          ((diagTorusFrameShift a b m g s r 1)⁻¹ x) =
        (diagTorusFrameShift a b m g s r 1)⁻¹ (slabCopy (diagTorusFrameShift a b m g s r i)
          (diagTorusFrameReflect a b m s r hγ hγγ i) j' k' x) := by
    subst hj hk
    have h := (commute_slabCopy (commute_diagTorusFrameShift_one a b m g r i)
      (commute_diagTorusFrameShift_one_reflect a b m g r hγ hγγ hi) j k).inv_left
    simpa only [MulAut.mul_apply] using (DFunLike.congr_fun h.eq x).symm
  have h1 (x : ConfigEven s (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))) r) :
      slabCopy (diagTorusFrameShift a b m g s r 1) (diagTorusFrameReflect a b m s r hγ hγγ 1)
          (κp 1) (κp' 1) ((diagTorusFrameShift a b m g s r 1)⁻¹ x) =
        (diagTorusFrameShift a b m g s r 1)⁻¹ (slabCopy (diagTorusFrameShift a b m g s r 1)
          (diagTorusFrameReflect a b m s r hγ hγγ 1) (κ 1) (κ' 1) x) := by
    have e0 : slabCopy (diagTorusFrameShift a b m g s r 1)
        (diagTorusFrameReflect a b m s r hγ hγγ 1) (κp 1) (κp' 1) =
          slabCopy (diagTorusFrameShift a b m g s r 1) (diagTorusFrameReflect a b m s r hγ hγγ 1)
            (κ 1 + 1) (κ' 1 + 1) := by
      rw [h₁, h₁', slabCopy_mod_left (diagTorusFrameReflect_mul_self a b m r hγ hγγ 1)
        (diagTorusFrameReflect_mul_shift_mul_reflect a b m g r hγ hγγ 1) hT,
        slabCopy_mod_right (diagTorusFrameReflect_mul_self a b m r hγ hγγ 1)
        (diagTorusFrameReflect_mul_shift_mul_reflect a b m g r hγ hγγ 1) hT]
    refine (DFunLike.congr_fun (e0.trans (slabCopy_succ_succ
      (diagTorusFrameReflect_mul_self a b m r hγ hγγ 1)
      (diagTorusFrameReflect_mul_shift_mul_reflect a b m g r hγ hγγ 1) (κ 1) (κ' 1)))
      ((diagTorusFrameShift a b m g s r 1)⁻¹ x)).trans ?_
    rw [MulAut.mul_apply, MulAut.mul_apply, MulAut.apply_inv_self]
  have hstep (x : ConfigEven s (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))) r)
      (c : Fin 3) :
      slabCopy (diagTorusFrameShift a b m g s r c) (diagTorusFrameReflect a b m s r hγ hγγ c)
          (κp c) (κp' c) ((diagTorusFrameShift a b m g s r 1)⁻¹ x) =
        (diagTorusFrameShift a b m g s r 1)⁻¹ (slabCopy (diagTorusFrameShift a b m g s r c)
          (diagTorusFrameReflect a b m s r hγ hγγ c) (κ c) (κ' c) x) := by
    by_cases hc1 : c = 1
    · subst hc1
      exact h1 x
    · exact hc c hc1 (congrArg Fin.val (hκ c hc1)) (congrArg Fin.val (hκ' c hc1)) x
  rw [cellMove, cellMove, Fin.foldl_eq_finRange_foldl, Fin.foldl_eq_finRange_foldl]
  exact List.foldl_hom (fun x ↦ (diagTorusFrameShift a b m g s r 1)⁻¹ x) fun x c ↦ hstep x c

end DiagonalTorusShiftCopy

/-! ### The cells of the translated offsets -/

section DiagonalTorusOffset

open MeasureTheory.GibbsMeasure (slabCopy cellMove)

variable (a b m : ℕ) (g N : Fin 3 → ℕ) {s : Type*} [Fintype s] [DecidableEq s] (r : ℝ)
  {γ : Fin 3 → Matrix s s ℂ} (hγ : ∀ μ, (γ μ).IsHermitian)
  (hγγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0)
  [Fintype ((Fin 3 → ℤ) ⧸ diagTorus a b ((2 * m : ℕ) : ℤ))]
  [LinearOrder ((((Fin 3 → ℤ) ⧸ diagTorus a b ((2 * m : ℕ) : ℤ)) × SignedPerm (Fin 3)) × s)]
  [NeZero a] [NeZero b] [NeZero m]

open Classical in
/-- **The folds of the cells of the translated offsets are the folds of the translates**: in the
background `τ_{-v}^* τ_D` translated by `v`, with the copies of the cells moved by `v`
(`S⁻¹ G^{[κ']} S`, `S = T_{-v}`: the elements of the dihedral groups of the walls moved by `v`),
`Z[Fold^v G] = Z_D[Fold (T_{-v} G)]` (`chamberFunctional_shiftAut`; `S` intertwines the moves,
so it carries the folds, `List.foldl_hom`). -/
theorem chamberFunctional_translate_prod_cellMove_slabCopy {w : Fin 4 → ℝ} {ρ : ℝ} (M : ℝ)
    (hr : 0 < r) (v : Fin 3 → ℤ)
    (G : ConfigEven s (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))) r)
    (κ : ∀ i, Fin (2 * N i)) :
    chamberFunctional (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))) γ w ρ M
        (pullbackLinkField (LatticeIsometry.translate
          (fun μ ↦ QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ)) (Pi.single μ 1))
          (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ)) (-v)))
          (diagTorusBackground a b (2 * m) 1 1 1)) r (fun q ↦ ((∏ κ', cellMove
        (fun c u u' x ↦
          (shiftAut (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ)) (-v))).symm
          (slabCopy (diagTorusFrameShift a b m g s r c) (diagTorusFrameReflect a b m s r hγ hγγ c)
            u u' (shiftAut (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ)) (-v)) x)))
        κ G κ') q : _)) =
      chamberFunctional (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))) γ w ρ M
        (diagTorusBackground a b (2 * m) 1 1 1) r (fun q ↦ ((∏ κ', cellMove
        (fun c u u' x ↦ slabCopy (diagTorusFrameShift a b m g s r c)
          (diagTorusFrameReflect a b m s r hγ hγγ c) u u' x) κ
          (shiftAut (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ)) (-v)) G) κ') q :
            _)) := by
  have hR := chamberFunctional_shiftAut γ w ρ M (diagTorusBackground a b (2 * m) 1 1 1) hr
    (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ)) (-v))
    (∏ κ', cellMove (fun c u u' x ↦
      (shiftAut (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ)) (-v))).symm
        (slabCopy (diagTorusFrameShift a b m g s r c) (diagTorusFrameReflect a b m s r hγ hγγ c)
          u u' (shiftAut (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ)) (-v)) x)))
      κ G κ')
  rw [map_prod] at hR
  refine hR.symm.trans (congrArg (fun X : ConfigEven s
      (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))) r ↦
    chamberFunctional (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))) γ w ρ M
      (diagTorusBackground a b (2 * m) 1 1 1) r (fun q ↦ (X q : _)))
    (Finset.prod_congr rfl fun κ' _ ↦ ?_))
  rw [cellMove, cellMove, Fin.foldl_eq_finRange_foldl, Fin.foldl_eq_finRange_foldl]
  exact (List.foldl_hom _ fun _ _ ↦ (MulEquiv.apply_symm_apply _ _).symm).symm

variable [∀ i, NeZero (N i)]

open Classical in
open scoped ComplexOrder in
/-- **The folded partition functions of the cells of the translated offsets are nonnegative**
([QED3] `eq:slab-chessboard-norm`, QED3.tex 31a47c5 L2042–2044, on `D(a, b, 2m)` at the offsets
`o = (v₀ - v₁, v₀ + v₁, v₂ - 1/2)` of `ℓ₋, ℓ₊, x₂`): for an array `G` of even insertions local
in the open cells moved by `v` (`T_{-v} G_κ` local in the cell `κ` of the offsets
`(0, 0, -1/2)`), `0 ≤ Z[Fold^v G_κ]` in the translated background `τ_{-v}^* τ_D`, the fold with
the copies of the cells moved by `v` (`S⁻¹ G^{[κ']} S`, `S = T_{-v}`). It is
`Z_D[Fold (T_{-v} G_κ)]` (`chamberFunctional_translate_prod_cellMove_slabCopy`), nonnegative by
`chamberFunctional_diagTorus_prod_cellMove_slabCopy_nonneg`. -/
theorem chamberFunctional_diagTorus_translate_prod_cellMove_slabCopy_nonneg
    (ha : a = N 0 * (2 * g 0)) (hb : b = N 1 * (2 * g 1)) (hm : m = N 2 * g 2) {w : Fin 4 → ℝ}
    {ρ : ℝ} (hw : ∀ i, 0 ≤ w i) (hρ : |ρ| ≤ 1) (M : ℝ) (hr : 0 < r) (v : Fin 3 → ℤ)
    (G : (∀ i, Fin (2 * N i)) →
      ConfigEven s (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))) r)
    (hG : ∀ κ, DiagTorusCellLocal a b m g s r (κ 0) (κ 1) (κ 2)
      (shiftAut (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ)) (-v)) (G κ)))
    (κ : ∀ i, Fin (2 * N i)) :
    0 ≤ chamberFunctional (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))) γ w ρ M
        (pullbackLinkField (LatticeIsometry.translate
          (fun μ ↦ QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ)) (Pi.single μ 1))
          (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ)) (-v)))
          (diagTorusBackground a b (2 * m) 1 1 1)) r (fun q ↦ ((∏ κ', cellMove
        (fun c u u' x ↦
          (shiftAut (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ)) (-v))).symm
          (slabCopy (diagTorusFrameShift a b m g s r c) (diagTorusFrameReflect a b m s r hγ hγγ c)
            u u' (shiftAut (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ)) (-v)) x)))
        κ (G κ) κ') q : _)) :=
  (chamberFunctional_diagTorus_prod_cellMove_slabCopy_nonneg a b m g N r hγ hγγ ha hb hm hw hρ M
    hr (fun κ ↦ shiftAut (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ)) (-v)) (G κ))
    hG κ).trans_eq
    (chamberFunctional_translate_prod_cellMove_slabCopy a b m g N r hγ hγγ M hr v (G κ) κ).symm

open Classical in
open scoped ComplexOrder in
/-- **The chessboard estimate of `D(a, b, 2m)` at the translated offsets** ([QED3]
`eq:slab-chessboard-rectangular`, QED3.tex 31a47c5 L2047–2052, with
`‖G‖_𝕋 = Z_𝕋[Fold_𝕋 G]^{1/N}` of `eq:slab-chessboard-norm` L2036–2041, on `D(a, b, 2m)` in the
diagonal frame, with the open cells of `eq:slab-cells` L2018–2023 at the offsets
`o = (v₀ - v₁, v₀ + v₁, v₂ - 1/2)` of `ℓ₋, ℓ₊, x₂`, `v ∈ ℤ³`): for the antiperiodic background
translated by `v`, `τ_{-v}^* τ_D`, `a = N₀ · 2g₀`, `b = N₁ · 2g₁`, `m = N₂ g₂`, and an array
`G_κ` of even insertions local in the open cells moved by `v` (`T_{-v} G_κ` local in the cell `κ`
of the offsets `(0, 0, -1/2)`, `DiagTorusCellLocal`; `ℓ^a(x + v) = ℓ^a(x) + ℓ^a(v)`),

  `|Z[∏_κ G_κ]| ≤ ∏_κ Z[Fold^v_κ G_κ]^{1/N}` in `ℂ`,  `N = ∏_i 2Nᵢ`,

`Fold^v_κ` the fold with the copies of the cells moved by `v`: `S⁻¹ G^{[κ']} S`, `S = T_{-v}`,
`G^{[κ']}` the copies `slabCopy` of the offsets `(0, 0, -1/2)` (the element of the dihedral
groups of the walls moved by `v` carrying `Q_κ + v` to `Q_κ' + v`), `Z[Fold^v_κ G_κ] ≥ 0`
(`chamberFunctional_diagTorus_translate_prod_cellMove_slabCopy_nonneg`). Translation covariance
(`chamberFunctional_shiftAut`, `chamberFunctional_translate_prod_cellMove_slabCopy`) carries both
sides to the offsets `(0, 0, -1/2)`, where this is
`norm_chamberFunctional_diagTorus_le_prod_slabCopy`. The offsets covered are exactly those with
`o₋ ≡ o₊ (mod 2)` and `o₃ ∈ 1/2 + ℤ` (`v₀ = (o₋ + o₊)/2`, `v₁ = (o₊ - o₋)/2`, `v₂ = o₃ + 1/2`).
NOT the source statement in the class and in the cells. The class: `DiagTorusCellLocal` asks
bounded coefficients, the source's `𝒜(Q_κ)` has box factors of growth `e^{(1/2 - ε) ∑ (dÂ)²}`
(QED3.tex 31a47c5 L1484–1487, L1552–1565; owed, Divergences LP1-GRASSMANN-SLAB, W103 r87). The
cells: `eq:slab-cells` takes any admissible offsets (`ℤ` for
`ℓ±`, `½ℤ` for `x₃`, L612–614) and one width `h`; covered are `h` even, `2g₀ = 2g₁ = g₂ = h`, at
the offsets above; the offsets with `o₋ ≢ o₊ (mod 2)` or `o₃ ∈ ℤ`, and odd `h`, are owed
(Divergences LP1-GRASSMANN-SLAB (ii)). -/
theorem norm_chamberFunctional_diagTorus_translate_le_prod_slabCopy (ha : a = N 0 * (2 * g 0))
    (hb : b = N 1 * (2 * g 1)) (hm : m = N 2 * g 2) {w : Fin 4 → ℝ} {ρ : ℝ} (hw : ∀ i, 0 ≤ w i)
    (hρ : |ρ| ≤ 1) (M : ℝ) (hr : 0 < r) (v : Fin 3 → ℤ)
    (G : (∀ i, Fin (2 * N i)) →
      ConfigEven s (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))) r)
    (hG : ∀ κ, DiagTorusCellLocal a b m g s r (κ 0) (κ 1) (κ 2)
      (shiftAut (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ)) (-v)) (G κ))) :
    ((‖chamberFunctional (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))) γ w ρ M
          (pullbackLinkField (LatticeIsometry.translate
            (fun μ ↦ QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ)) (Pi.single μ 1))
            (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ)) (-v)))
            (diagTorusBackground a b (2 * m) 1 1 1)) r
          (fun q ↦ ((∏ κ, G κ) q : _))‖ : ℝ) : ℂ) ≤
      ∏ κ, chamberFunctional (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))) γ w ρ M
          (pullbackLinkField (LatticeIsometry.translate
            (fun μ ↦ QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ)) (Pi.single μ 1))
            (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ)) (-v)))
            (diagTorusBackground a b (2 * m) 1 1 1)) r (fun q ↦ ((∏ κ', cellMove
          (fun c u u' x ↦
            (shiftAut (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ)) (-v))).symm
            (slabCopy (diagTorusFrameShift a b m g s r c)
              (diagTorusFrameReflect a b m s r hγ hγγ c) u u'
              (shiftAut (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ)) (-v)) x)))
          κ (G κ) κ') q : _)) ^ (1 / ((∏ i, (2 * N i) : ℕ) : ℂ)) := by
  have H := norm_chamberFunctional_diagTorus_le_prod_slabCopy a b m g N r hγ hγγ ha hb hm hw hρ M
    hr (fun κ ↦ shiftAut (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ)) (-v)) (G κ)) hG
  have hL := chamberFunctional_shiftAut γ w ρ M (diagTorusBackground a b (2 * m) 1 1 1) hr
    (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ)) (-v)) (∏ κ, G κ)
  rw [map_prod] at hL
  exact Eq.trans_le (congrArg (fun z ↦ ((‖z‖ : ℝ) : ℂ)) hL.symm) (H.trans_eq
    (Finset.prod_congr rfl fun κ _ ↦ congrArg (· ^ (1 / ((∏ i, (2 * N i) : ℕ) : ℂ)))
      (chamberFunctional_translate_prod_cellMove_slabCopy a b m g N r hγ hγγ M hr v (G κ)
        κ).symm))

end DiagonalTorusOffset

section CoordinateCopy

open Matrix

variable {n : ℕ} {m : Fin (n + 1) → ℕ} [∀ i, NeZero (m i)] {s : Type*} [Fintype s]
  [DecidableEq s] {r : ℝ} {γ : Fin (n + 1) → Matrix s s ℂ} (hγ : ∀ ν, (γ ν).IsHermitian)
  (hγγ : ∀ ν ρ, γ ν * γ ρ + γ ρ * γ ν = if ν = ρ then 2 else 0)

/-- **The coordinate copies are the source's copies of the coordinate frame**: `chamberCellCopy`
(the cells `O/2 + h κ < x_μ < O/2 + h (κ + 1)` of `∏ᵢ ℤ/mᵢ`) is `slabCopy T Θ` for the translation
`T` by `-h e_μ` and the reflection `Θ` in the wall `x_μ = O/2`: the translation between cells of
one parity and the reflection `T^{-w} Θ T^w = Θ_{O/2 + h w}` in the wall `x_μ = O/2 + h w`,
`w = (κ + κ' + 1)/2`, otherwise (`MirrorHeight.cubicCoord_reflectAut_add`,
`MirrorHeight.cubicCoord_reflectAut_mul_shiftAut_single`). -/
theorem chamberCellCopy_eq_slabCopy (μ : Fin (n + 1)) (hN : 2 ≤ m μ) (O h : ℤ) (κ κ' : ℕ) :
    chamberCellCopy (r := r) hγ hγγ μ hN O h κ κ' =
      MeasureTheory.GibbsMeasure.slabCopy
        (shiftAut (Pi.single (M := fun i ↦ ZMod (m i)) μ ((-h : ℤ) : ZMod (m μ))))
        ((MirrorHeight.cubicCoord m μ hN O).toChamberSplit.refl.reflectAut
          (MirrorHeight.cubicCoord m μ hN O).toChamberSplit.normal_dvd hγ hγγ) κ κ' := by
  have hpow (x : ZMod (m μ)) (k : ℕ) :
      shiftAut (p := cubicProjHom m) (r := r) (s := s) (Pi.single (M := fun i ↦ ZMod (m i)) μ x)
        ^ k = shiftAut (Pi.single (M := fun i ↦ ZMod (m i)) μ ((k : ZMod (m μ)) * x)) := by
    rw [shiftAut_pow]
    refine congrArg _ (funext fun i ↦ ?_)
    rcases eq_or_ne i μ with rfl | hi
    · simp [nsmul_eq_mul]
    · simp [Pi.single_eq_of_ne hi]
  have hinv (x : ZMod (m μ)) :
      (shiftAut (p := cubicProjHom m) (r := r) (s := s)
        (Pi.single (M := fun i ↦ ZMod (m i)) μ x))⁻¹ =
          shiftAut (Pi.single (M := fun i ↦ ZMod (m i)) μ (-x)) := by
    refine inv_eq_of_mul_eq_one_right ?_
    rw [shiftAut_mul, ← Pi.single_add, add_neg_cancel, Pi.single_zero, shiftAut_zero]
  have hmul (x y : ZMod (m μ)) :
      shiftAut (p := cubicProjHom m) (r := r) (s := s) (Pi.single (M := fun i ↦ ZMod (m i)) μ x) *
        shiftAut (Pi.single (M := fun i ↦ ZMod (m i)) μ y) =
          shiftAut (Pi.single (M := fun i ↦ ZMod (m i)) μ (x + y)) := by
    rw [shiftAut_mul, Pi.single_add]
  unfold chamberCellCopy MeasureTheory.GibbsMeasure.slabCopy
  by_cases he : Even (κ + κ')
  · rw [ite_eq_left he, ite_eq_left he, hinv, hpow, hpow, hmul]
    refine congrArg (fun x ↦ shiftAut (p := cubicProjHom m) (r := r) (s := s)
      (Pi.single (M := fun i ↦ ZMod (m i)) μ x)) ?_
    push_cast
    ring
  · have hB (t : ZMod (m μ)) :
        (MirrorHeight.cubicCoord m μ hN O).toChamberSplit.refl.reflectAut
          (MirrorHeight.cubicCoord m μ hN O).toChamberSplit.normal_dvd (r := r) (s := s)
          hγ hγγ * shiftAut (Pi.single (M := fun i ↦ ZMod (m i)) μ t) =
        shiftAut (Pi.single (M := fun i ↦ ZMod (m i)) μ (-t)) *
          (MirrorHeight.cubicCoord m μ hN O).toChamberSplit.refl.reflectAut
            (MirrorHeight.cubicCoord m μ hN O).toChamberSplit.normal_dvd hγ hγγ :=
      (eq_mul_inv_of_mul_eq (MirrorHeight.cubicCoord_reflectAut_mul_shiftAut_single hγ hγγ hN
        O t)).trans (congrArg _ (inv_eq_of_mul_eq_one_right
          (LatticeReflection.reflectAut_mul_self _ _ hγ hγγ)))
    have hw : 2 * ((κ + κ' + 1) / 2) = κ + κ' + 1 :=
      Nat.two_mul_div_two_of_even (Nat.even_add_one.2 he)
    have hw' : (2 : ZMod (m μ)) * (((κ + κ' + 1) / 2 : ℕ) : ZMod (m μ)) = κ + κ' + 1 := by
      exact_mod_cast congrArg (Nat.cast (R := ZMod (m μ))) hw
    rw [ite_eq_right he, ite_eq_right he, hinv, hpow, hpow,
      MirrorHeight.cubicCoord_reflectAut_add hγ hγγ hN O (h * ((κ : ℤ) + κ' + 1))]
    have hx : ((h * ((κ : ℤ) + κ' + 1) : ℤ) : ZMod (m μ)) =
        (((κ + κ' + 1) / 2 : ℕ) : ZMod (m μ)) * -((-h : ℤ) : ZMod (m μ)) +
          -((((κ + κ' + 1) / 2 : ℕ) : ZMod (m μ)) * ((-h : ℤ) : ZMod (m μ))) := by
      push_cast
      linear_combination (-(h : ZMod (m μ))) * hw'
    exact (congrArg (· * _) (congrArg (fun x ↦ shiftAut (p := cubicProjHom m) (r := r) (s := s)
      (Pi.single (M := fun i ↦ ZMod (m i)) μ x)) hx)).trans
      (((congrArg (· * _) (hmul _ _)).symm.trans (mul_assoc _ _ _)).trans
        ((congrArg (_ * ·) (hB _)).symm.trans (mul_assoc _ _ _).symm))

end CoordinateCopy

end AbelianGauge
