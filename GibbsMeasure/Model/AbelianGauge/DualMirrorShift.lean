/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.AlgebraicTopology.CubicalCochain.CollarShift
public import GibbsMeasure.Model.AbelianGauge.DiagonalMinusFold

/-!
# CLASS-SHIFT, the mirror side: the dual mirror spaces of two offsets of one level

[LP1] (`QED3/OLD/Submanuscripts/…(LP1)/LPM1.tex`, upstream e9825ce) `prop:unequal-slabs`, proof
L4297–4299: the boundary space of a level depends on the level, not on how a chain presents it.
The carrier presents a level RELATIVELY, by a base point and an offset (`ofs c`, the class `c`); the
level of offset `o` at the base point `x` is the level of offset `o' = o + h u` at `x - u`, for
every `u`. The dual mirror variables of the two presentations correspond through the translation
by `u` of the cells in the level and of the cells cut by it (`CubicalCochain.collarShift`,
`gramShift`), measure preserving; the Gram vector of a slab at its upper level is the same in the
two presentations. This is the mirror side of the class shift used by the first fold of
`prop:fold-any-side` (L4496–4503) at an odd side, where the exceptional slab of `C(n)` (one offset)
and the slab of `D'(k₁(h + s), n, n)` (offsets `0`, `1`) present the same upper level differently.

* `gramShift`, `measurePreserving_gramShift` (with `gramConst_shift`): the Gram variables.
* `lowerGram_shift`: the Gram vector of a slab at its upper level, re-based.
* `dualMirrorShift`, `measurePreserving_dualMirrorShift`: the dual mirror variables of a class `c`
  of one class system and a class `c'` of another, `ofs' c' = ofs c + h u`
  (`dualMirrorTranslate` is the case `h u = 0` in one system).
* Witness (`measurePreserving_dualMirrorShift_diagMinus`): along `ℓ₋`, the level of offset `0`
  (class `0`) is the level of offset `ε` (class `1` of `twoClassOfs ε`, the presentation of
  `D'(k₁(h + s), n, n)`) at the base point moved by `ε e₁`, of height `ε`.

## References

* [LP1] *Reflection positivity for chamber QED on the infinite lattice* (`LPM1.tex` of the paper
  host), §4.2 `eq:slab-dual-measure`, `eq:slab-operator-rules`; archived `QED3/OLD/` §10.
-/

@[expose] public section

open MeasureTheory CubicalCochain CubicalCell

namespace AbelianGauge

section GramShift

variable {X ι : Type*} [AddCommGroup X] [Fintype ι] {h : X →+ ℤ} {e : ι → X}
  {hfin : ∀ t : ℤ, (h ⁻¹' {t}).Finite} {w : X}

variable (e hfin) in
/-- **The Gram variables of the level `a` as those of `a' = a + h w`** (the cut cells translated
by `w`): `η ↦ η ∘ τ_{-w}`. -/
def gramShift {a a' : ℤ} (ha : a' = a + h w) (k : ℕ) :
    GramVar e hfin a k ≃ᵐ GramVar e hfin a' k :=
  (MeasurableEquiv.arrowCongr' (cutCellShift e hfin ha (k + 1))
    (MeasurableEquiv.refl ℝ)).prodCongr
    (MeasurableEquiv.arrowCongr' (cutCellShift e hfin ha (k + 2))
      (MeasurableEquiv.refl ℤ))

theorem gramShift_apply {a a' : ℤ} (ha : a' = a + h w) {k : ℕ} (η : GramVar e hfin a k) :
    gramShift e hfin ha k η =
      (η.1 ∘ (cutCellShift e hfin ha (k + 1)).symm, η.2 ∘ (cutCellShift e hfin ha (k + 2)).symm) :=
  rfl

/-- **The constant of the Gram pairing does not see the offset of the level** (the cut cells of
`a` and `a + h w` are in bijection). -/
theorem gramConst_shift (q : ℝ) {a a' : ℤ} (ha : a' = a + h w) (k : ℕ) :
    gramConst e hfin q a k = gramConst e hfin q a' k := by
  unfold gramConst
  rw [Fintype.card_congr (cutCellShift e hfin ha k),
    Fintype.card_congr (cutCellShift e hfin ha (k + 1))]

/-- **The shift of the Gram variables carries the Gram measure of `a` to that of `a'`.** -/
theorem measurePreserving_gramShift (q : ℝ) {a a' : ℤ} (ha : a' = a + h w) (k : ℕ) :
    MeasurePreserving (gramShift e hfin ha k) (gramMeasure e hfin q a k)
      (gramMeasure e hfin q a' k) := by
  unfold gramMeasure
  rw [gramConst_shift q ha k]
  refine MeasurePreserving.smul_measure ?_ _
  simp only [volume_pi, Measure.restrict_pi_pi]
  exact (measurePreserving_arrowCongr' _ _ _ _ fun _ ↦ MeasurePreserving.id _).prod
    (MeasurableEquiv.measurePreserving_count _)

variable [LinearOrder ι] [DecidableEq X]

/-- **The Gram vector of a slab at its upper level, re-based**: with the step `v` and the upper
level `a` it is the Gram vector with the step `v - u` and the upper level `a' = a + h u`, at the
charge and the Gram variables carried by the shift of the cut cells
(`CubicalCochain.cutLower_shift`, `cellIncidence_submatrix_cutCellShift`,
`chargedGram_submatrix`). -/
theorem lowerGram_shift (q : ℝ) (v u : X) {a a' : ℤ} (ha : a' = a + h u) {o H : ℤ} {k : ℕ}
    (c : cutCells e hfin a k → ℤ) (D : SlabCellVar e hfin 0 ℝ ℤ k o H) (η : GramVar e hfin a k) :
    lowerGram e hfin q v a c D η =
      lowerGram e hfin q (v - u) a' (c ∘ (cutCellShift e hfin ha k).symm) D
        (gramShift e hfin ha k η) := by
  unfold lowerGram
  rw [cutLower_shift v u ha, cutLower_shift v u ha, gramShift_apply]
  conv_rhs => rw [← chargedGram_submatrix (cutCellShift e hfin ha k)
    (cutCellShift e hfin ha (k + 1)) (cutCellShift e hfin ha (k + 2))]
  rw [cellIncidence_submatrix_cutCellShift ha, cellIncidence_submatrix_cutCellShift ha]
  simp only [Function.comp_assoc, Equiv.symm_comp_self, Function.comp_id]

end GramShift

/-! ### The dual mirror spaces of two presentations of a level -/

section MirrorShift

variable {n : ℕ} {X : Type*} [AddCommGroup X] {h : X →+ ℤ} (p : (Fin (n + 1) → ℤ) →+ X)
  (hfin : ∀ t : ℤ, (h ⁻¹' {t}).Finite) (r : ℝ) {O O' : Type*} (ofs : O → ℤ) (ofs' : O' → ℤ)
  {u : X}

/-- **The dual mirror variables of a level in two presentations**: for a class `c` of the class
system `ofs` and a class `c'` of `ofs'` with `ofs' c' = ofs c + h u`, the cells in the level and
the Gram variables of the cells cut by it read through the translation by `u`
(`CubicalCochain.collarShift`, `gramShift`). -/
noncomputable def dualMirrorShift {c : O} {c' : O'} (hu : ofs' c' = ofs c + h u) :
    DualMirrorVar p hfin ofs c ≃ᵐ DualMirrorVar p hfin ofs' c' :=
  (collarShift (fun i ↦ p (Pi.single i 1)) hfin 0 ℝ ℤ 1 hu).prodCongr
    (gramShift (fun i ↦ p (Pi.single i 1)) hfin hu 1)

theorem dualMirrorShift_apply {c : O} {c' : O'} (hu : ofs' c' = ofs c + h u)
    (ξ : DualMirrorVar p hfin ofs c) :
    dualMirrorShift p hfin ofs ofs' hu ξ =
      (collarShift (fun i ↦ p (Pi.single i 1)) hfin 0 ℝ ℤ 1 hu ξ.1,
        gramShift (fun i ↦ p (Pi.single i 1)) hfin hu 1 ξ.2) :=
  rfl

/-- **The shift of the dual mirror variables preserves the dual mirror measure**
(`CubicalCochain.measurePreserving_collarShift`, `measurePreserving_gramShift`). -/
theorem measurePreserving_dualMirrorShift {c : O} {c' : O'} (hu : ofs' c' = ofs c + h u) :
    MeasurePreserving (dualMirrorShift p hfin ofs ofs' hu) (dualMirrorMeasure p hfin r ofs c)
      (dualMirrorMeasure p hfin r ofs' c') :=
  (measurePreserving_collarShift (boxReal r 0) (Measure.count : Measure ℤ) hu).prod
    (measurePreserving_gramShift r hu 1)

end MirrorShift

/-! ### The witness along `ℓ₋`: the offsets `0` and `ε` -/

section Witness

variable {S : AddSubgroup (Fin 3 → ℤ)} (hS : ∀ v ∈ S, diagMinusNormal ⬝ᵥ v = 0)
  (hfin : ∀ t : ℤ, (planeHeight hS ⁻¹' {t}).Finite) (r : ℝ)

/-- The offset `ε` of the class `1` of `twoClassOfs ε` is the offset `0` of its class `0` plus the
height of `ε e₁` along `ℓ₋` (`planeHeight_single_diagMinus`). -/
theorem twoClassOfs_one_eq_add_planeHeight (ε : ℤ) :
    twoClassOfs ε 1 =
      twoClassOfs ε 0 + planeHeight hS (ε • planeCylinderHom S (Pi.single 0 1)) := by
  rw [map_zsmul, planeHeight_single_diagMinus hS]
  simp [diagMinusNormal]

/-- **CLASS-SHIFT, mirror side, at the exceptional slab of the first fold** ([LP1]
`prop:fold-any-side` L4496–4503, odd side: the exceptional slab of `C(n)` has an odd height
`h + s`; `C(n)`'s chain presents its upper level with the offset `0` of the class `0`, the slab of
`D'(k₁(h + s), n, n)` with the offset `ε = 1` of the class `1` of `twoClassOfs ε`): the dual mirror
variables of the two presentations correspond, measure preserving, through the translation by
`ε e₁` (`measurePreserving_dualMirrorShift`). -/
theorem measurePreserving_dualMirrorShift_diagMinus (ε : ℤ) :
    MeasurePreserving
      (dualMirrorShift (planeCylinderHom S) hfin (twoClassOfs ε) (twoClassOfs ε)
        (c := 0) (c' := 1) (twoClassOfs_one_eq_add_planeHeight hS ε))
      (dualMirrorMeasure (planeCylinderHom S) hfin r (twoClassOfs ε) 0)
      (dualMirrorMeasure (planeCylinderHom S) hfin r (twoClassOfs ε) 1) :=
  measurePreserving_dualMirrorShift _ hfin r _ _ _

end Witness

end AbelianGauge
