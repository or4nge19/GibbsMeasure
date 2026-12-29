/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.DiagonalAnySideComposition
public import GibbsMeasure.Model.AbelianGauge.TorusFoldTranslate

/-!
# The final factors of the chain of the three folds

[LP1] (`QED3/OLD/Submanuscripts/…(LP1)/LPM1.tex`, upstream e9825ce) `prop:fold-any-side`
(L4547–4564: the cells of the final arrays are the cells of `D_m`, and
`Z_{D_m}[Fold G_j] = Z_{D_m}[e^{t O^fold}]`): the copies of the three folds, composed and moved
back by the slab `j`, are wall elements of the frame `(diagFrame, (2, 2, 1), 2h)` with layer index
`(l₁, l₂, l₃)`; every final factor of the chain is `Z_{D_m}[e^{t O^fold}]`.

* `AbelianGauge.isWallElement_foldChainCopy_diagMinus_mul_translation`,
  `AbelianGauge.isWallElement_foldChainCopy_diagPlus_mul_translation`,
  `AbelianGauge.isWallElement_foldChainCopy_axis_mul_translation`: the copy of the slab `l` of
  each fold composed with the translation by its slab `j` is a wall element (a translation by `l`
  layers for even `l`, the reflection in the wall `l + 1` for odd `l`), independently of `j`;
* `AbelianGauge.layerImage_parity`: its layer index is `l`;
* `AbelianGauge.sum_fieldPull_anySide_final_eq_torusFold`: the observables of a final factor are
  the folded array `torusFold (2, 2, 1) (2h) (O ∘ τ_{e₀+e₂})` (each cell of `D_m` once);
* `AbelianGauge.integral_photonFermionWeight_diagTorus_exp_anySide_final_eq`: every final factor is
  `Z_{D_m}[e^{t O^fold}]`;
* `AbelianGauge.integral_photonFermionWeight_cubicProjHom_anySide_le_rpow_torusFold`: the chain of
  the three folds, closed at `X₃ = Z_{D_m}[e^{t O^fold}]`, at every size (witness at `C(73)`).

The ceilings of the exceptional tori and the exceptional volume (the cards of the diagonal tori)
turn the closed chain into `hchess`; they are the remaining steps (lane C10 chain, r116).
-/

@[expose] public section

open MeasureTheory CubicalCochain CubicalCell AffineSignedPerm RandomField LatticeGauge

namespace AbelianGauge

open Matrix (pauli)

/-! ### The copies moved back by their slab -/

/-- **An even copy of the first fold moved back by its slab** is the translation by `l` layers:
`c_{j,l} τ_{j q m₋} = τ_{l q m₋}`. -/
theorem foldChainCopy_diagMinus_mul_translation_of_even (q : ℕ) (k : ℤ) {j l : ℕ}
    (hl : Even l) :
    foldChainCopy diagMinusNormal diagMinusNormal_dvd_two (Pi.single 0 1) (q : ℤ) k j l *
      translation ((j : ℤ) • diagFrameStep q 0) =
      translation (((l : ℤ) * q) • diagMinusNormal) := by
  rw [foldChainCopy_of_even _ _ _ _ _ hl, ← translation_add]
  congr 1
  funext i
  fin_cases i <;> simp [diagFrameStep, diagMinusNormal] <;> ring

/-- **An odd copy of the first fold moved back by its slab** is the reflection in the height
`1 + k + l q` of `ℓ₋`, independently of `j`. -/
theorem foldChainCopy_diagMinus_mul_translation_of_not_even (q : ℕ) (k : ℤ) {j l : ℕ}
    (hl : ¬Even l) :
    foldChainCopy diagMinusNormal diagMinusNormal_dvd_two (Pi.single 0 1) (q : ℤ) k j l *
      translation ((j : ℤ) • diagFrameStep q 0) =
      ofIsometry (Equiv.swap 0 1) 1
        (Pi.single 0 (1 + k + (l : ℤ) * q) - Pi.single 1 (1 + k + (l : ℤ) * q)) := by
  rw [foldChainCopy_diagMinus_of_not_even _ _ hl]
  refine ext_smul (R := ℤ) fun x ↦ funext fun i ↦ ?_
  simp only [mul_smul, translation_smul_int, ofIsometry_smul, isometry_apply]
  fin_cases i <;>
    simp [signedPerm_apply, diagMinusNormal, diagFrameStep, Equiv.swap_apply_def,
      Matrix.vecHead, Matrix.vecTail] <;> ring

/-- **An even copy of the second fold moved back by its slab**:
`c_{j,l} τ_{j q m₊} = τ_{l q m₊}`. -/
theorem foldChainCopy_diagPlus_mul_translation_of_even (q : ℕ) (k : ℤ) {j l : ℕ}
    (hl : Even l) :
    foldChainCopy diagPlusNormal diagPlusNormal_dvd_two (Pi.single 0 1) (q : ℤ) k j l *
      translation ((j : ℤ) • diagFrameStep q 1) =
      translation (((l : ℤ) * q) • diagPlusNormal) := by
  rw [foldChainCopy_of_even _ _ _ _ _ hl, ← translation_add]
  congr 1
  funext i
  fin_cases i <;> simp [diagFrameStep, diagPlusNormal] <;> ring

/-- **An odd copy of the second fold moved back by its slab** is the reflection in the height
`1 + k + l q` of `ℓ₊`, independently of `j`. -/
theorem foldChainCopy_diagPlus_mul_translation_of_not_even (q : ℕ) (k : ℤ) {j l : ℕ}
    (hl : ¬Even l) :
    foldChainCopy diagPlusNormal diagPlusNormal_dvd_two (Pi.single 0 1) (q : ℤ) k j l *
      translation ((j : ℤ) • diagFrameStep q 1) =
      ofIsometry (Equiv.swap 0 1) (fun i ↦ if i = 0 ∨ i = 1 then -1 else 1)
        (Pi.single 0 (1 + k + (l : ℤ) * q) + Pi.single 1 (1 + k + (l : ℤ) * q)) := by
  rw [foldChainCopy_diagPlus_of_not_even _ _ hl]
  refine ext_smul (R := ℤ) fun x ↦ funext fun i ↦ ?_
  simp only [mul_smul, translation_smul_int, ofIsometry_smul, isometry_apply]
  fin_cases i <;>
    simp [signedPerm_apply, diagPlusNormal, diagFrameStep, Equiv.swap_apply_def,
      Matrix.vecHead, Matrix.vecTail] <;> ring

/-- **An even copy of the third fold moved back by its slab**: the copy of the rotated fold read in
`D`-coordinates, `ρ c_{j,l} ρ⁻¹ τ_{j t e₂} = τ_{l t e₂}` (`t = 2q`). -/
theorem foldChainCopy_axis_mul_translation_of_even {q t : ℕ} (ht : t = 2 * q) {j l : ℕ}
    (hl : Even l) :
    ofIsometry (finRotate 3).symm 1 0 *
      foldChainCopy axisNormal axisNormal_dvd_two 0 (t : ℤ) ((t : ℤ) + 1) j l *
        ofIsometry (finRotate 3) 1 0 * translation ((j : ℤ) • diagFrameStep q 2) =
      translation (((l : ℤ) * t) • Pi.single 2 1) := by
  subst ht
  rw [foldChainCopy_of_even _ _ _ _ _ hl]
  refine ext_smul (R := ℤ) fun x ↦ funext fun i ↦ ?_
  simp only [mul_smul, translation_smul_int, ofIsometry_smul, isometry_apply,
    signedPerm_finRotate_one, signedPerm_finRotate_symm_one]
  fin_cases i <;> simp [axisNormal, diagFrameStep]
  all_goals ring

/-- **An odd copy of the third fold moved back by its slab** is the reflection
`x₂ ↦ 1 + t + l t - x₂` (in `D`-coordinates; `t = 2q`), independently of `j`. -/
theorem foldChainCopy_axis_mul_translation_of_not_even {q t : ℕ} (ht : t = 2 * q) {j l : ℕ}
    (hl : ¬Even l) :
    ofIsometry (finRotate 3).symm 1 0 *
      foldChainCopy axisNormal axisNormal_dvd_two 0 (t : ℤ) ((t : ℤ) + 1) j l *
        ofIsometry (finRotate 3) 1 0 * translation ((j : ℤ) • diagFrameStep q 2) =
      ofIsometry (Equiv.refl _) (fun i ↦ if i = 2 then -1 else 1)
        (Pi.single 2 (1 + (t : ℤ) + (l : ℤ) * t)) := by
  subst ht
  rw [foldChainCopy, ite_eq_right hl]
  refine ext_smul (R := ℤ) fun x ↦ funext fun i ↦ ?_
  simp only [mul_smul, translation_smul_int, ofIsometry_smul, isometry_apply,
    signedPerm_finRotate_one, signedPerm_finRotate_symm_one, mirrorReflection_smul]
  fin_cases i <;>
    simp [signedPerm_apply, axisNormal, diagFrameStep, dotProduct, Fin.sum_univ_three,
      Matrix.vecHead, Matrix.vecTail]
  all_goals ring

/-! ### The moved copies are wall elements of `(2, 2, 1)` -/

/-- **The copies of the first fold moved back by their slab are wall elements** of
`(diagFrame, A, 4q)`, `A₀ = 2`: for even `l` the translation by `l` layers of `ℓ₋`, for odd `l`
the reflection in the wall `l + 1` of `ℓ₋` (`isWallElement_diagonalPlane`); the `ℓ₊` and `x₂`
layers are kept. -/
theorem isWallElement_foldChainCopy_diagMinus_mul_translation {A : Fin 3 → ℤ} (hA : A 0 = 2)
    {q : ℕ} {k W : ℤ} (hk : k = q) (hW : W = 4 * q) (j l : ℕ) {g : AffineSignedPerm (Fin 3)}
    (hg : foldChainCopy diagMinusNormal diagMinusNormal_dvd_two (Pi.single 0 1) (q : ℤ) k j l *
      translation ((j : ℤ) • diagFrameStep q 0) = g) :
    IsWallElement diagFrame A W (dirs g) (signs g) (translationPart g)
      ![if Even l then 1 else -1, 1, 1] ![if Even l then (l : ℤ) else l + 1, 0, 0] := by
  subst hk hW hg
  by_cases hl : Even l
  · rw [foldChainCopy_diagMinus_mul_translation_of_even _ _ hl, dirs_translation,
      signs_translation, translationPart_translation]
    simp only [hl, ↓reduceIte]
    refine ⟨fun a i ↦ ?_, fun a ↦ ?_, fun a ↦ ?_⟩
    · fin_cases a <;> simp
    · fin_cases a <;>
        simp [dotInt_diagFrame_zero, dotInt_diagFrame_one, dotInt_diagFrame_two, diagMinusNormal]
      ring
    · fin_cases a
      · exact (Int.even_coe_nat l).2 hl
      · exact Even.zero
      · exact Even.zero
  · rw [foldChainCopy_diagMinus_mul_translation_of_not_even _ _ hl, dirs_ofIsometry,
      signs_ofIsometry, translationPart_ofIsometry]
    simp only [hl, ↓reduceIte]
    obtain ⟨r, hr⟩ := Nat.not_even_iff_odd.1 hl
    have e : (![(l : ℤ) + 1, 0, 0] : Fin 3 → ℤ) = ![2 * ((r : ℤ) + 1), 0, 0] := by
      rw [hr]
      push_cast
      ring_nf
    rw [e]
    exact isWallElement_diagonalPlane (by rw [hA, hr]; push_cast; ring)

/-- **The copies of the second fold moved back by their slab are wall elements** of
`(diagFrame, A, 4q)`, `A₁ = 2`: for even `l` the translation by `l` layers of `ℓ₊`, for odd `l`
the reflection in the wall `l + 1` of `ℓ₊` (`isWallElement_antidiagonalPlane`); the `ℓ₋` and
`x₂` layers are kept. -/
theorem isWallElement_foldChainCopy_diagPlus_mul_translation {A : Fin 3 → ℤ} (hA : A 1 = 2)
    {q : ℕ} {k W : ℤ} (hk : k = q) (hW : W = 4 * q) (j l : ℕ) {g : AffineSignedPerm (Fin 3)}
    (hg : foldChainCopy diagPlusNormal diagPlusNormal_dvd_two (Pi.single 0 1) (q : ℤ) k j l *
      translation ((j : ℤ) • diagFrameStep q 1) = g) :
    IsWallElement diagFrame A W (dirs g) (signs g) (translationPart g)
      ![1, if Even l then 1 else -1, 1] ![0, if Even l then (l : ℤ) else l + 1, 0] := by
  subst hk hW hg
  by_cases hl : Even l
  · rw [foldChainCopy_diagPlus_mul_translation_of_even _ _ hl, dirs_translation,
      signs_translation, translationPart_translation]
    simp only [hl, ↓reduceIte]
    refine ⟨fun a i ↦ ?_, fun a ↦ ?_, fun a ↦ ?_⟩
    · fin_cases a <;> simp
    · fin_cases a <;>
        simp [dotInt_diagFrame_zero, dotInt_diagFrame_one, dotInt_diagFrame_two, diagPlusNormal]
      ring
    · fin_cases a
      · exact Even.zero
      · exact (Int.even_coe_nat l).2 hl
      · exact Even.zero
  · rw [foldChainCopy_diagPlus_mul_translation_of_not_even _ _ hl, dirs_ofIsometry,
      signs_ofIsometry, translationPart_ofIsometry]
    simp only [hl, ↓reduceIte]
    obtain ⟨r, hr⟩ := Nat.not_even_iff_odd.1 hl
    have e : (![0, (l : ℤ) + 1, 0] : Fin 3 → ℤ) = ![0, 2 * ((r : ℤ) + 1), 0] := by
      rw [hr]
      push_cast
      ring_nf
    rw [e]
    exact isWallElement_antidiagonalPlane (by rw [hA, hr]; push_cast; ring)

/-- **The copies of the third fold moved back by their slab are wall elements** of
`(diagFrame, A, 4q)`, `A₂ = 1`, `t = 2q`: for even `l` the translation by `l` layers of `x₂`, for
odd `l` the reflection in the wall `l + 1` of `x₂` (`isWallElement_coordinatePlane_diagFrame`);
the `ℓ₋` and `ℓ₊` layers are kept. -/
theorem isWallElement_foldChainCopy_axis_mul_translation {A : Fin 3 → ℤ} (hA : A 2 = 1)
    {q t : ℕ} {W : ℤ} (ht : t = 2 * q) (hW : W = 4 * q) (j l : ℕ) {g : AffineSignedPerm (Fin 3)}
    (hg : ofIsometry (finRotate 3).symm 1 0 *
      foldChainCopy axisNormal axisNormal_dvd_two 0 (t : ℤ) ((t : ℤ) + 1) j l *
        ofIsometry (finRotate 3) 1 0 * translation ((j : ℤ) • diagFrameStep q 2) = g) :
    IsWallElement diagFrame A W (dirs g) (signs g) (translationPart g)
      ![1, 1, if Even l then 1 else -1] ![0, 0, if Even l then (l : ℤ) else l + 1] := by
  subst hW hg
  by_cases hl : Even l
  · rw [foldChainCopy_axis_mul_translation_of_even ht hl, dirs_translation,
      signs_translation, translationPart_translation]
    simp only [hl, ↓reduceIte]
    subst ht
    refine ⟨fun a i ↦ ?_, fun a ↦ ?_, fun a ↦ ?_⟩
    · fin_cases a <;> simp
    · fin_cases a <;>
        simp [dotInt_diagFrame_zero, dotInt_diagFrame_one, dotInt_diagFrame_two]
      ring
    · fin_cases a
      · exact Even.zero
      · exact Even.zero
      · exact (Int.even_coe_nat l).2 hl
  · rw [foldChainCopy_axis_mul_translation_of_not_even ht hl, dirs_ofIsometry,
      signs_ofIsometry, translationPart_ofIsometry]
    simp only [hl, ↓reduceIte]
    obtain ⟨r, hr⟩ := Nat.not_even_iff_odd.1 hl
    have e : (![0, 0, (l : ℤ) + 1] : Fin 3 → ℤ) = ![0, 0, 2 * ((r : ℤ) + 1)] := by
      rw [hr]
      push_cast
      ring_nf
    rw [e]
    exact isWallElement_coordinatePlane_diagFrame (by rw [hA, hr, ht]; push_cast; ring)

/-- **The layer of a moved copy**: the layer image of the base layer under the data of the
copy of the slab `l` is `l` (`l` for a translation by `l` layers, `(l + 1) - 1` for the reflection
in the wall `l + 1`). -/
theorem layerImage_parity (l : ℕ) :
    layerImage (if Even l then 1 else -1) (if Even l then (l : ℤ) else l + 1) 0 = l := by
  by_cases hl : Even l <;> simp [hl, layerImage_one, layerImage_neg_one]

/-- **The layer index of a product of three moved copies**: if `g₁`, `g₂`, `g₃` act on the
layers of `ℓ₋`, `ℓ₊`, `x₂` only, `g₃ (g₂ g₁)` carries the base cell to the cell of layers
`(λ₁(0), λ₂(0), λ₃(0))` (`layerIndex_mul`, `layerIndex_eq`). -/
theorem layerIndex_mul_mul_eq {A : Fin 3 → ℤ} {W : ℤ} (hW : W ≠ 0)
    (g₁ g₂ g₃ : wallGroup diagFrame A W) {e₁ e₂ e₃ : ℤˣ} {m₁ m₂ m₃ : ℤ}
    (h₁ : IsWallElement diagFrame A W (dirs g₁.1) (signs g₁.1) (translationPart g₁.1)
      ![e₁, 1, 1] ![m₁, 0, 0])
    (h₂ : IsWallElement diagFrame A W (dirs g₂.1) (signs g₂.1) (translationPart g₂.1)
      ![1, e₂, 1] ![0, m₂, 0])
    (h₃ : IsWallElement diagFrame A W (dirs g₃.1) (signs g₃.1) (translationPart g₃.1)
      ![1, 1, e₃] ![0, 0, m₃]) :
    layerIndex (g₃ * (g₂ * g₁)) =
      ![layerImage e₁ m₁ 0, layerImage e₂ m₂ 0, layerImage e₃ m₃ 0] := by
  rw [layerIndex_mul diagFrame_ne_zero hW g₃ (g₂ * g₁) h₃,
    layerIndex_mul diagFrame_ne_zero hW g₂ g₁ h₂, layerIndex_eq diagFrame_ne_zero hW g₁ h₁]
  funext a
  fin_cases a <;> simp [layerImage_one]

/-! ### The copies commute with the translations along the other frame directions -/

/-- Translations of `ℤⁱ` commute. -/
theorem commute_translation_translation {ι : Type*} (v w : ι → ℤ) :
    Commute (translation v) (translation w) := by
  unfold Commute SemiconjBy
  rw [← translation_add, ← translation_add, add_comm]

/-- **A copy of the first fold commutes with the translations fixed by the swap of `x₀, x₁`**
(those along `ℓ₊` and `x₂`). -/
theorem commute_foldChainCopy_diagMinus_translation (b k : ℤ) (j l : ℕ) {v : Fin 3 → ℤ}
    (hv : v 0 = v 1) :
    Commute (foldChainCopy diagMinusNormal diagMinusNormal_dvd_two (Pi.single 0 1) b k j l)
      (translation v) := by
  by_cases hl : Even l
  · rw [foldChainCopy_of_even _ _ _ _ _ hl]
    exact commute_translation_translation _ _
  · rw [foldChainCopy_diagMinus_of_not_even _ _ hl]
    unfold Commute SemiconjBy
    refine ext_smul (R := ℤ) fun x ↦ funext fun i ↦ ?_
    simp only [mul_smul, translation_smul_int, ofIsometry_smul, isometry_apply]
    fin_cases i <;> simp [signedPerm_apply, Equiv.swap_apply_def, hv] <;> ring

/-- **A copy of the second fold commutes with the translations fixed by `x ↦ (-x₁, -x₀, x₂)`**
(those along `ℓ₋` and `x₂`). -/
theorem commute_foldChainCopy_diagPlus_translation (b k : ℤ) (j l : ℕ) {v : Fin 3 → ℤ}
    (hv : v 1 = -v 0) :
    Commute (foldChainCopy diagPlusNormal diagPlusNormal_dvd_two (Pi.single 0 1) b k j l)
      (translation v) := by
  by_cases hl : Even l
  · rw [foldChainCopy_of_even _ _ _ _ _ hl]
    exact commute_translation_translation _ _
  · rw [foldChainCopy_diagPlus_of_not_even _ _ hl]
    unfold Commute SemiconjBy
    refine ext_smul (R := ℤ) fun x ↦ funext fun i ↦ ?_
    simp only [mul_smul, translation_smul_int, ofIsometry_smul, isometry_apply]
    fin_cases i <;> simp [signedPerm_apply, Equiv.swap_apply_def, hv] <;> ring

/-- **Three copies and three commuting translations**: if `c₁` commutes with `t₂, t₃`, `c₂` with
`t₃` and `t₂` with `t₃`, then `c₃ c₂ c₁ t₂ t₃ t₁ s = (c₃ t₃)(c₂ t₂)(c₁ t₁) s`. -/
theorem mul_mul_mul_eq_of_commute {G : Type*} [Monoid G] {c₁ c₂ c₃ t₁ t₂ t₃ s : G}
    (h12 : Commute c₁ t₂) (h13 : Commute c₁ t₃) (h23 : Commute c₂ t₃) (ht : Commute t₂ t₃) :
    c₃ * (c₂ * (c₁ * (t₂ * (t₃ * (t₁ * s))))) = c₃ * t₃ * (c₂ * t₂ * (c₁ * t₁)) * s := by
  rw [h12.left_comm, h13.left_comm, ht.left_comm, h23.left_comm]
  simp only [mul_assoc]

/-! ### The re-indexing of a final factor -/

/-- **The observables of a final factor are indexed by `(l₂, l₁)`** (the index `κ` of the array of
`hchess` is the slab `(j₁, j₂, j₃)` itself): a sum over the indices `y = (l₂, (l₁, κ))` with
`κ₀ = j₁`, `κ₁ = j₂`, `κ₂ = j₃` is the sum over `(l₂, l₁)` at `κ = κ₀`. -/
theorem sum_filter_anySide_eq_sum_prod {M : Type*} [AddCommMonoid M] {k : ℕ}
    {j₁ : Fin (2 * k + 1)} {j₂ : Fin (2 * (2 * k + 1) + 1)} {j₃ : Fin (2 * k + 1)}
    {κ₀ : ∀ μ, Fin (2 * (![k, 2 * k + 1, k] : Fin 3 → ℕ) μ + 1)}
    (h0 : (⟨κ₀ 0, (κ₀ 0).isLt⟩ : Fin (2 * k + 1)) = j₁)
    (h1 : (⟨κ₀ 1, (κ₀ 1).isLt⟩ : Fin (2 * (2 * k + 1) + 1)) = j₂)
    (h2 : (⟨κ₀ 2, (κ₀ 2).isLt⟩ : Fin (2 * k + 1)) = j₃)
    (f : Fin (2 * (2 * k + 1) + 2) × {x : Fin (2 * k + 2) ×
      {κ : (∀ μ, Fin (2 * (![k, 2 * k + 1, k] : Fin 3 → ℕ) μ + 1)) //
        (⟨κ 0, (κ 0).isLt⟩ : Fin (2 * k + 1)) = j₁} //
      (⟨x.2.1 1, (x.2.1 1).isLt⟩ : Fin (2 * (2 * k + 1) + 1)) = j₂} → M) :
    ∑ y ∈ Finset.univ.filter (fun y : Fin (2 * (2 * k + 1) + 2) × {x : Fin (2 * k + 2) ×
        {κ : (∀ μ, Fin (2 * (![k, 2 * k + 1, k] : Fin 3 → ℕ) μ + 1)) //
          (⟨κ 0, (κ 0).isLt⟩ : Fin (2 * k + 1)) = j₁} //
        (⟨x.2.1 1, (x.2.1 1).isLt⟩ : Fin (2 * (2 * k + 1) + 1)) = j₂} ↦
        (⟨y.2.1.2.1 2, (y.2.1.2.1 2).isLt⟩ : Fin (2 * k + 1)) = j₃), f y =
      ∑ p : Fin (2 * (2 * k + 1) + 2) × Fin (2 * k + 2), f (p.1, ⟨(p.2, ⟨κ₀, h0⟩), h1⟩) := by
  have huniq : ∀ κ : (∀ μ, Fin (2 * (![k, 2 * k + 1, k] : Fin 3 → ℕ) μ + 1)),
      (⟨κ 0, (κ 0).isLt⟩ : Fin (2 * k + 1)) = j₁ →
      (⟨κ 1, (κ 1).isLt⟩ : Fin (2 * (2 * k + 1) + 1)) = j₂ →
      (⟨κ 2, (κ 2).isLt⟩ : Fin (2 * k + 1)) = j₃ → κ = κ₀ := by
    intro κ e0 e1 e2
    funext μ
    fin_cases μ
    · exact Fin.ext (congrArg Fin.val (e0.trans h0.symm))
    · exact Fin.ext (congrArg Fin.val (e1.trans h1.symm))
    · exact Fin.ext (congrArg Fin.val (e2.trans h2.symm))
  refine Finset.sum_nbij' (fun y ↦ (y.1, y.2.1.1)) (fun p ↦ (p.1, ⟨(p.2, ⟨κ₀, h0⟩), h1⟩))
    (fun _ _ ↦ Finset.mem_univ _) (fun _ _ ↦ Finset.mem_filter.2 ⟨Finset.mem_univ _, h2⟩)
    (fun y hy ↦ ?_) (fun _ _ ↦ rfl) (fun y hy ↦ ?_)
  all_goals
    obtain ⟨l₂, ⟨⟨l₁, ⟨κ, hκ0⟩⟩, hκ1⟩⟩ := y
    obtain rfl := huniq κ hκ0 hκ1 (Finset.mem_filter.1 hy).2
    rfl

/-! ### The final factors -/

/-- **The composed copies of a final factor are a wall element followed by `τ_{e₀+e₂}`** ([LP1]
`prop:fold-any-side` L4547–4552): for the slab `κ₀ = (j₁, j₂, j₃)` and the copies `(l₁, l₂, l₃)`,
`c³_{j₃,l₃} c²_{j₂,l₂} c¹_{j₁,l₁} τ_{v(κ₀)+u} = (c³ τ_{j₃ s₂})(c² τ_{j₂ s₁})(c¹ τ_{j₁ s₀}) τ_u`,
`s_μ = diagFrameStep q μ` (the copies commute with the translations along the other frame
directions: `commute_foldChainCopy_diagMinus_translation`,
`commute_foldChainCopy_diagPlus_translation`). -/
theorem foldChainCopy_three_mul_translation_eq {k q t : ℕ}
    (κ₀ : ∀ μ, Fin (2 * (![k, 2 * k + 1, k] : Fin 3 → ℕ) μ + 1)) {j₁ j₂ j₃ : ℕ}
    (v0 : ((κ₀ 0 : ℕ) : ℤ) = j₁) (v1 : ((κ₀ 1 : ℕ) : ℤ) = j₂) (v2 : ((κ₀ 2 : ℕ) : ℤ) = j₃)
    (l₁ l₂ l₃ : ℕ) (u : Fin 3 → ℤ) :
    ofIsometry (finRotate 3).symm 1 0 *
      foldChainCopy axisNormal axisNormal_dvd_two 0 (t : ℤ) ((t : ℤ) + 1) j₃ l₃ *
        ofIsometry (finRotate 3) 1 0 *
      (foldChainCopy diagPlusNormal diagPlusNormal_dvd_two (Pi.single 0 1) (q : ℤ) (q : ℤ) j₂ l₂ *
        (foldChainCopy diagMinusNormal diagMinusNormal_dvd_two (Pi.single 0 1) (q : ℤ)
            ((q : ℤ) + 0) j₁ l₁ *
          translation (∑ μ, ((κ₀ μ : ℕ) : ℤ) • diagFrameStep q μ + u))) =
      ofIsometry (finRotate 3).symm 1 0 *
          foldChainCopy axisNormal axisNormal_dvd_two 0 (t : ℤ) ((t : ℤ) + 1) j₃ l₃ *
            ofIsometry (finRotate 3) 1 0 * translation ((j₃ : ℤ) • diagFrameStep q 2) *
        (foldChainCopy diagPlusNormal diagPlusNormal_dvd_two (Pi.single 0 1) (q : ℤ) (q : ℤ) j₂ l₂ *
            translation ((j₂ : ℤ) • diagFrameStep q 1) *
          (foldChainCopy diagMinusNormal diagMinusNormal_dvd_two (Pi.single 0 1) (q : ℤ)
              ((q : ℤ) + 0) j₁ l₁ * translation ((j₁ : ℤ) • diagFrameStep q 0))) *
        translation u := by
  rw [Fin.sum_univ_three, v0, v1, v2,
    show (j₁ : ℤ) • diagFrameStep q 0 + (j₂ : ℤ) • diagFrameStep q 1 +
        (j₃ : ℤ) • diagFrameStep q 2 + u = (j₂ : ℤ) • diagFrameStep q 1 +
          ((j₃ : ℤ) • diagFrameStep q 2 + ((j₁ : ℤ) • diagFrameStep q 0 + u)) by abel,
    translation_add, translation_add, translation_add]
  exact mul_mul_mul_eq_of_commute
    (commute_foldChainCopy_diagMinus_translation _ _ _ _ (by simp [diagFrameStep]))
    (commute_foldChainCopy_diagMinus_translation _ _ _ _ (by simp [diagFrameStep]))
    (commute_foldChainCopy_diagPlus_translation _ _ _ _ (by simp [diagFrameStep]))
    (commute_translation_translation _ _)

/-- **The observables of a final factor, indexed by the brick of `D_m`** ([LP1]
`prop:fold-any-side` L4547–4552): for every slab `(j₁, j₂, j₃)` the observables
`O((c³_{j₃,l₃} c²_{j₂,l₂} c¹_{j₁,l₁} τ_{v(j)+e₀+e₂})^* ũ)` of the final factor are the observables
`O((P³_{l₃} P²_{l₂} P¹_{l₁} τ_{e₀+e₂})^* ũ)` of the moved copies over the brick
`(l₁, l₂, l₃) ∈ ∏ₐ [0, 2Nₐ)` (`sum_filter_anySide_eq_sum_prod`,
`foldChainCopy_three_mul_translation_eq`). -/
theorem sum_fieldPull_anySide_final_eq_sum_pi {h k a : ℕ}
    (O : (CubicalCell (Fin 3 → ℤ) (Fin 3) 2 → ℝ) → ℝ)
    (j₁ : Fin (2 * k + 1)) (j₂ : Fin (2 * (2 * k + 1) + 1)) (j₃ : Fin (2 * k + 1))
    (u : CubicalCell ((Fin 3 → ℤ) ⧸ diagTorus (a : ℤ) ((2 * a : ℕ) : ℤ) ((2 * a : ℕ) : ℤ))
      (Fin 3) 2 → ℝ) :
    ∑ l : Fin (2 * k + 2), ∑ y ∈ Finset.univ.filter (fun y : Fin (2 * (2 * k + 1) + 2) ×
        {x : Fin (2 * k + 2) ×
          {κ : (∀ μ, Fin (2 * (![k, 2 * k + 1, k] : Fin 3 → ℕ) μ + 1)) //
            (⟨κ 0, (κ 0).isLt⟩ : Fin (2 * k + 1)) = j₁} //
          (⟨x.2.1 1, (x.2.1 1).isLt⟩ : Fin (2 * (2 * k + 1) + 1)) = j₂} ↦
        (⟨y.2.1.2.1 2, (y.2.1.2.1 2).isLt⟩ : Fin (2 * k + 1)) = j₃),
      O (fieldPull (ofIsometry (finRotate 3).symm 1 0 *
        foldChainCopy axisNormal axisNormal_dvd_two 0 (h : ℤ) ((h : ℤ) + 1) j₃ l *
          ofIsometry (finRotate 3) 1 0 *
          (foldChainCopy diagPlusNormal diagPlusNormal_dvd_two (Pi.single 0 1)
            ((h / 2 : ℕ) : ℤ) ((h / 2 : ℕ) : ℤ) j₂ y.1 *
            (foldChainCopy diagMinusNormal diagMinusNormal_dvd_two (Pi.single 0 1)
              ((h / 2 : ℕ) : ℤ) (((h / 2 : ℕ) : ℤ) + 0) j₁ y.2.1.1 *
              translation (∑ μ, ((y.2.1.2.1 μ : ℕ) : ℤ) • diagFrameStep (h / 2) μ +
                (Pi.single 0 1 + Pi.single 2 1))))) 2 (periodicExtension
                  (QuotientAddGroup.mk' (diagTorus (a : ℤ) ((2 * a : ℕ) : ℤ)
                    ((2 * a : ℕ) : ℤ))) 2 u)) =
    ∑ κ : (∀ i : Fin 3, Fin (2 * (![k + 1, 2 * (k + 1), k + 1] : Fin 3 → ℕ) i)),
      O (fieldPull (ofIsometry (finRotate 3).symm 1 0 *
        foldChainCopy axisNormal axisNormal_dvd_two 0 (h : ℤ) ((h : ℤ) + 1) j₃ (κ 2) *
          ofIsometry (finRotate 3) 1 0 * translation ((j₃ : ℤ) • diagFrameStep (h / 2) 2) *
        (foldChainCopy diagPlusNormal diagPlusNormal_dvd_two (Pi.single 0 1)
            ((h / 2 : ℕ) : ℤ) ((h / 2 : ℕ) : ℤ) j₂ (κ 1) *
            translation ((j₂ : ℤ) • diagFrameStep (h / 2) 1) *
          (foldChainCopy diagMinusNormal diagMinusNormal_dvd_two (Pi.single 0 1)
              ((h / 2 : ℕ) : ℤ) (((h / 2 : ℕ) : ℤ) + 0) j₁ (κ 0) *
            translation ((j₁ : ℤ) • diagFrameStep (h / 2) 0))) *
        translation (Pi.single 0 1 + Pi.single 2 1)) 2
          (periodicExtension (QuotientAddGroup.mk' (diagTorus (a : ℤ) ((2 * a : ℕ) : ℤ)
            ((2 * a : ℕ) : ℤ))) 2 u)) := by
  obtain ⟨κ₀, e0, e1, e2⟩ : ∃ κ : (∀ μ, Fin (2 * (![k, 2 * k + 1, k] : Fin 3 → ℕ) μ + 1)),
      (⟨κ 0, (κ 0).isLt⟩ : Fin (2 * k + 1)) = j₁ ∧
      (⟨κ 1, (κ 1).isLt⟩ : Fin (2 * (2 * k + 1) + 1)) = j₂ ∧
      (⟨κ 2, (κ 2).isLt⟩ : Fin (2 * k + 1)) = j₃ :=
    ⟨fun μ ↦ ⟨(![(j₁ : ℕ), j₂, j₃] : Fin 3 → ℕ) μ, by
      fin_cases μ <;> simp [j₁.isLt, j₂.isLt, j₃.isLt]⟩, Fin.ext rfl, Fin.ext rfl, Fin.ext rfl⟩
  have v0 : ((κ₀ 0 : ℕ) : ℤ) = ((j₁ : ℕ) : ℤ) :=
    congrArg (fun i : Fin (2 * k + 1) ↦ ((i : ℕ) : ℤ)) e0
  have v1 : ((κ₀ 1 : ℕ) : ℤ) = ((j₂ : ℕ) : ℤ) :=
    congrArg (fun i : Fin (2 * (2 * k + 1) + 1) ↦ ((i : ℕ) : ℤ)) e1
  have v2 : ((κ₀ 2 : ℕ) : ℤ) = ((j₃ : ℕ) : ℤ) :=
    congrArg (fun i : Fin (2 * k + 1) ↦ ((i : ℕ) : ℤ)) e2
  simp only [sum_filter_anySide_eq_sum_prod e0 e1 e2]
  rw [← Fintype.sum_prod_type']
  refine Fintype.sum_equiv
    (ι := Fin (2 * k + 2) × (Fin (2 * (2 * k + 1) + 2) × Fin (2 * k + 2)))
    (κ := ∀ i : Fin 3, Fin (2 * (![k + 1, 2 * (k + 1), k + 1] : Fin 3 → ℕ) i))
    { toFun := fun x i ↦ ⟨(![(x.2.2 : ℕ), x.2.1, x.1] : Fin 3 → ℕ) i, by
        have := x.1.isLt
        have := x.2.1.isLt
        have := x.2.2.isLt
        fin_cases i <;> simp
        all_goals omega⟩
      invFun := fun κ' ↦ (⟨κ' 2, by have := (κ' 2).isLt; simp at this; omega⟩,
        ⟨κ' 1, by have := (κ' 1).isLt; simp at this; omega⟩,
        ⟨κ' 0, by have := (κ' 0).isLt; simp at this; omega⟩)
      left_inv := fun _ ↦ rfl
      right_inv := fun κ' ↦ funext fun i ↦ by fin_cases i <;> rfl } _ _ fun x ↦ ?_
  exact congrArg (fun g ↦ O (fieldPull g 2 (periodicExtension (QuotientAddGroup.mk'
    (diagTorus (a : ℤ) ((2 * a : ℕ) : ℤ) ((2 * a : ℕ) : ℤ))) 2 u)))
    (foldChainCopy_three_mul_translation_eq κ₀ v0 v1 v2 _ _ _ _)

/-- **The moved copies enumerate the cells of `D_m`** ([LP1] `prop:fold-any-side` L4547–4555):
for even `h > 0`, `a = (k + 1) h`, slabs `j₁, j₂, j₃` and every field `u` of `D_m = D(a, 2a, 2a)`,
the sum over the brick `κ ∈ ∏ₐ [0, 2Nₐ)`, `N = (k + 1, 2(k + 1), k + 1)`, of
`O((P³_{κ₂} P²_{κ₁} P¹_{κ₀} τ_{e₀+e₂})^* ũ)`, `Pᵃ_l = c^a_{jₐ,l} τ_{jₐ sₐ}` the copies moved back by
their slab, is `torusFold (2, 2, 1) (2h) (O ∘ τ_{e₀+e₂}) u`: `Pᵃ_l` are wall elements of
`(diagFrame, (2, 2, 1), 2h)` and `P³_{κ₂} P²_{κ₁} P¹_{κ₀}` has layer index `κ`
(`layerIndex_mul_mul_eq`, `layerImage_parity`, `sum_fieldPull_periodicExtension_eq_torusFold`). -/
theorem sum_fieldPull_wallGroup_anySide_eq_torusFold {h k a : ℕ}
    [Fintype (torusWallGroup diagFrame ![2, 2, 1] (2 * (h : ℤ))
      ![2 * (a : ℤ), 2 * ((2 * a : ℕ) : ℤ), ((2 * a : ℕ) : ℤ)])]
    (hh : Even h) (h0 : 0 < h) (ha : a = (k + 1) * h)
    (O : (CubicalCell (Fin 3 → ℤ) (Fin 3) 2 → ℝ) → ℝ) (j₁ j₂ j₃ : ℕ)
    (u : CubicalCell ((Fin 3 → ℤ) ⧸ diagTorus (a : ℤ) ((2 * a : ℕ) : ℤ) ((2 * a : ℕ) : ℤ))
      (Fin 3) 2 → ℝ) :
    ∑ κ : (∀ i : Fin 3, Fin (2 * (![k + 1, 2 * (k + 1), k + 1] : Fin 3 → ℕ) i)),
      O (fieldPull (ofIsometry (finRotate 3).symm 1 0 *
        foldChainCopy axisNormal axisNormal_dvd_two 0 (h : ℤ) ((h : ℤ) + 1) j₃ (κ 2) *
          ofIsometry (finRotate 3) 1 0 * translation ((j₃ : ℤ) • diagFrameStep (h / 2) 2) *
        (foldChainCopy diagPlusNormal diagPlusNormal_dvd_two (Pi.single 0 1)
            ((h / 2 : ℕ) : ℤ) ((h / 2 : ℕ) : ℤ) j₂ (κ 1) *
            translation ((j₂ : ℤ) • diagFrameStep (h / 2) 1) *
          (foldChainCopy diagMinusNormal diagMinusNormal_dvd_two (Pi.single 0 1)
              ((h / 2 : ℕ) : ℤ) (((h / 2 : ℕ) : ℤ) + 0) j₁ (κ 0) *
            translation ((j₁ : ℤ) • diagFrameStep (h / 2) 0))) *
        translation (Pi.single 0 1 + Pi.single 2 1)) 2
          (periodicExtension (QuotientAddGroup.mk' (diagTorus (a : ℤ) ((2 * a : ℕ) : ℤ)
            ((2 * a : ℕ) : ℤ))) 2 u)) =
      torusFold ![2, 2, 1] (2 * (h : ℤ)) 2
        (fun F ↦ O (translateField (Pi.single 0 1 + Pi.single 2 1) 2 F)) u := by
  obtain ⟨q, hq⟩ := hh
  have hq2 : h / 2 = q := by omega
  have hW : 2 * (h : ℤ) = 4 * ((h / 2 : ℕ) : ℤ) := by
    rw [hq2]
    omega
  have hW0 : 2 * (h : ℤ) ≠ 0 := by omega
  have hth : h = 2 * (h / 2) := by omega
  have hN : ∀ i, 0 < (![k + 1, 2 * (k + 1), k + 1] : Fin 3 → ℕ) i := by
    intro i
    fin_cases i <;> simp
  have hp : ∀ i, (![2 * (a : ℤ), 2 * ((2 * a : ℕ) : ℤ), ((2 * a : ℕ) : ℤ)] : Fin 3 → ℤ) i =
      2 * (h : ℤ) * (((![k + 1, 2 * (k + 1), k + 1] : Fin 3 → ℕ) i : ℕ) : ℤ) := by
    intro i
    fin_cases i <;> simp [ha]
    all_goals ring
  have m1 : ∀ l : ℕ, foldChainCopy diagMinusNormal diagMinusNormal_dvd_two (Pi.single 0 1)
      ((h / 2 : ℕ) : ℤ) (((h / 2 : ℕ) : ℤ) + 0) j₁ l *
        translation ((j₁ : ℤ) • diagFrameStep (h / 2) 0) ∈
      wallGroup diagFrame ![2, 2, 1] (2 * (h : ℤ)) := fun l ↦
    ⟨_, _, isWallElement_foldChainCopy_diagMinus_mul_translation (A := ![2, 2, 1]) rfl
      (add_zero _) hW j₁ l rfl⟩
  have m2 : ∀ l : ℕ, foldChainCopy diagPlusNormal diagPlusNormal_dvd_two (Pi.single 0 1)
      ((h / 2 : ℕ) : ℤ) ((h / 2 : ℕ) : ℤ) j₂ l *
        translation ((j₂ : ℤ) • diagFrameStep (h / 2) 1) ∈
      wallGroup diagFrame ![2, 2, 1] (2 * (h : ℤ)) := fun l ↦
    ⟨_, _, isWallElement_foldChainCopy_diagPlus_mul_translation (A := ![2, 2, 1]) rfl rfl hW
      j₂ l rfl⟩
  have m3 : ∀ l : ℕ, ofIsometry (finRotate 3).symm 1 0 *
      foldChainCopy axisNormal axisNormal_dvd_two 0 (h : ℤ) ((h : ℤ) + 1) j₃ l *
        ofIsometry (finRotate 3) 1 0 * translation ((j₃ : ℤ) • diagFrameStep (h / 2) 2) ∈
      wallGroup diagFrame ![2, 2, 1] (2 * (h : ℤ)) := fun l ↦
    ⟨_, _, isWallElement_foldChainCopy_axis_mul_translation (A := ![2, 2, 1]) rfl hth hW j₃ l
      rfl⟩
  refine Eq.trans ?_ (sum_fieldPull_periodicExtension_eq_torusFold (A := ![2, 2, 1]) (by simp)
    (by simp) (w := (h : ℤ)) (by omega) hN
    (K := fun i ↦ 2 * (![k + 1, 2 * (k + 1), k + 1] : Fin 3 → ℕ) i) (fun _ ↦ rfl) hp
    (fun κ' ↦ ⟨_, m3 (κ' 2)⟩ * (⟨_, m2 (κ' 1)⟩ * ⟨_, m1 (κ' 0)⟩))
    (fun κ' ↦ by
      have e := layerIndex_mul_mul_eq hW0 ⟨_, m1 (κ' 0)⟩ ⟨_, m2 (κ' 1)⟩ ⟨_, m3 (κ' 2)⟩
        (isWallElement_foldChainCopy_diagMinus_mul_translation (A := ![2, 2, 1]) rfl
          (add_zero _) hW j₁ (κ' 0) rfl)
        (isWallElement_foldChainCopy_diagPlus_mul_translation (A := ![2, 2, 1]) rfl rfl hW j₂
          (κ' 1) rfl)
        (isWallElement_foldChainCopy_axis_mul_translation (A := ![2, 2, 1]) rfl hth hW j₃
          (κ' 2) rfl)
      refine e.trans (funext fun i ↦ ?_)
      fin_cases i <;> exact layerImage_parity _)
    _ u)
  refine Finset.sum_congr rfl fun κ _ ↦ ?_
  rw [fieldPull_mul, fieldPull_translation_eq_translateField]
  simp only [Subgroup.coe_mul]
  rfl

/-- **The observables of a final factor are the folded array** ([LP1] `prop:fold-any-side`
L4547–4555, "the cells of the final arrays are the cells of `D_m`"): for even `h > 0`,
`a = (k + 1) h`, every slab `(j₁, j₂, j₃)` and every field `u` of `D_m = D(a, 2a, 2a)`, the sum of
the observables of the final factor of the chain is `torusFold (2, 2, 1) (2h) (O ∘ τ_{e₀+e₂}) u`:
the composed copies are the wall elements of `(diagFrame, (2, 2, 1), 2h)` of layer
`(l₁, l₂, l₃)`, each cell of `∏ₐ [0, 2Nₐ)` once (`N = (k + 1, 2(k + 1), k + 1)`), followed by
`τ_{e₀+e₂}` (`sum_filter_anySide_eq_sum_prod`, `foldChainCopy_three_mul_translation_eq`,
`layerIndex_mul_mul_eq`, `sum_fieldPull_periodicExtension_eq_torusFold`). -/
theorem sum_fieldPull_anySide_final_eq_torusFold {h k a : ℕ}
    [Fintype (torusWallGroup diagFrame ![2, 2, 1] (2 * (h : ℤ))
      ![2 * (a : ℤ), 2 * ((2 * a : ℕ) : ℤ), ((2 * a : ℕ) : ℤ)])]
    (hh : Even h) (h0 : 0 < h) (ha : a = (k + 1) * h)
    (O : (CubicalCell (Fin 3 → ℤ) (Fin 3) 2 → ℝ) → ℝ)
    (j₁ : Fin (2 * k + 1)) (j₂ : Fin (2 * (2 * k + 1) + 1)) (j₃ : Fin (2 * k + 1))
    (u : CubicalCell ((Fin 3 → ℤ) ⧸ diagTorus (a : ℤ) ((2 * a : ℕ) : ℤ) ((2 * a : ℕ) : ℤ))
      (Fin 3) 2 → ℝ) :
    ∑ l : Fin (2 * k + 2), ∑ y ∈ Finset.univ.filter (fun y : Fin (2 * (2 * k + 1) + 2) ×
        {x : Fin (2 * k + 2) ×
          {κ : (∀ μ, Fin (2 * (![k, 2 * k + 1, k] : Fin 3 → ℕ) μ + 1)) //
            (⟨κ 0, (κ 0).isLt⟩ : Fin (2 * k + 1)) = j₁} //
          (⟨x.2.1 1, (x.2.1 1).isLt⟩ : Fin (2 * (2 * k + 1) + 1)) = j₂} ↦
        (⟨y.2.1.2.1 2, (y.2.1.2.1 2).isLt⟩ : Fin (2 * k + 1)) = j₃),
      O (fieldPull (ofIsometry (finRotate 3).symm 1 0 *
        foldChainCopy axisNormal axisNormal_dvd_two 0 (h : ℤ) ((h : ℤ) + 1) j₃ l *
          ofIsometry (finRotate 3) 1 0 *
          (foldChainCopy diagPlusNormal diagPlusNormal_dvd_two (Pi.single 0 1)
            ((h / 2 : ℕ) : ℤ) ((h / 2 : ℕ) : ℤ) j₂ y.1 *
            (foldChainCopy diagMinusNormal diagMinusNormal_dvd_two (Pi.single 0 1)
              ((h / 2 : ℕ) : ℤ) (((h / 2 : ℕ) : ℤ) + 0) j₁ y.2.1.1 *
              translation (∑ μ, ((y.2.1.2.1 μ : ℕ) : ℤ) • diagFrameStep (h / 2) μ +
                (Pi.single 0 1 + Pi.single 2 1))))) 2 (periodicExtension
                  (QuotientAddGroup.mk' (diagTorus (a : ℤ) ((2 * a : ℕ) : ℤ)
                    ((2 * a : ℕ) : ℤ))) 2 u)) =
      torusFold ![2, 2, 1] (2 * (h : ℤ)) 2
        (fun F ↦ O (translateField (Pi.single 0 1 + Pi.single 2 1) 2 F)) u := by
  exact (sum_fieldPull_anySide_final_eq_sum_pi O j₁ j₂ j₃ u).trans
    (sum_fieldPull_wallGroup_anySide_eq_torusFold hh h0 ha O j₁ j₂ j₃ u)

/-- **Every final factor of the chain is the partition function of the folded array** ([LP1]
`prop:fold-any-side` L4547–4564, `Z_{D_m}[Fold G_j] = Z_{D_m}[e^{t O^fold}]`): for even `h > 0`,
`a = (k + 1) h`, every measurable `O` and every slab `(j₁, j₂, j₃)`, the final factor of the chain
on `D_m = D(a, 2a, 2a)` (the factor `j₃` of
`abs_integral_photonFermionWeight_diagTorus_exp_anySide_axis_pow_le_prod_fold` at `(j₁, j₂)`) is
`Z_{D_m}[e^{t O^fold}]`, `O^fold = torusFold (0, 0, -1) (2h) O`: the composed copies are the wall
elements of `(diagFrame, (2, 2, 1), 2h)` of layer `(l₁, l₂, l₃)`, each cell `l ∈ ∏ₐ [0, 2Nₐ)` once,
followed by `τ_{e₀+e₂}` (`sum_fieldPull_periodicExtension_eq_torusFold`), and the frame moves
back to `(0, 0, -1)` (`integral_photonFermionWeight_diagTorus_exp_torusFold_translateField`). -/
theorem integral_photonFermionWeight_diagTorus_exp_anySide_final_eq {h k a : ℕ}
    [Fintype ((Fin 3 → ℤ) ⧸ diagTorus (a : ℤ) ((2 * a : ℕ) : ℤ) ((2 * a : ℕ) : ℤ))]
    [DecidableEq ((Fin 3 → ℤ) ⧸ diagTorus (a : ℤ) ((2 * a : ℕ) : ℤ) ((2 * a : ℕ) : ℤ))]
    [Fintype (torusWallGroup diagFrame ![0, 0, -1] (2 * (h : ℤ))
      ![2 * (a : ℤ), 2 * ((2 * a : ℕ) : ℤ), ((2 * a : ℕ) : ℤ)])]
    (hh : Even h) (h0 : 0 < h) (ha : a = (k + 1) * h) {r : ℝ} (hr : 0 < r) (w : Fin 4 → ℝ)
    (ρ M : ℝ) {O : (CubicalCell (Fin 3 → ℤ) (Fin 3) 2 → ℝ) → ℝ} (hO : Measurable O) (t : ℝ)
    (j₁ : Fin (2 * k + 1)) (j₂ : Fin (2 * (2 * k + 1) + 1)) (j₃ : Fin (2 * k + 1)) :
    (∫ c : Configuration (fun μ ↦ (QuotientAddGroup.mk'
        (diagTorus (a : ℤ) ((2 * a : ℕ) : ℤ) ((2 * a : ℕ) : ℤ))) (Pi.single μ 1)) r 1,
        photonFermionWeight (QuotientAddGroup.mk' (diagTorus (a : ℤ) ((2 * a : ℕ) : ℤ)
          ((2 * a : ℕ) : ℤ))) pauli w ρ M (diagTorusBackground a (2 * a) (2 * a) 1 1 1) c *
          ∏ l : Fin (2 * k + 2), ∏ y ∈ Finset.univ.filter (fun y : Fin (2 * (2 * k + 1) + 2) ×
              {x : Fin (2 * k + 2) ×
                {κ : (∀ μ, Fin (2 * (![k, 2 * k + 1, k] : Fin 3 → ℕ) μ + 1)) //
                  (⟨κ 0, (κ 0).isLt⟩ : Fin (2 * k + 1)) = j₁} //
                (⟨x.2.1 1, (x.2.1 1).isLt⟩ : Fin (2 * (2 * k + 1) + 1)) = j₂} ↦
              (⟨y.2.1.2.1 2, (y.2.1.2.1 2).isLt⟩ : Fin (2 * k + 1)) = j₃),
            Real.exp (t * O (fieldPull (ofIsometry (finRotate 3).symm 1 0 *
              foldChainCopy axisNormal axisNormal_dvd_two 0 (h : ℤ) ((h : ℤ) + 1) j₃ l *
                ofIsometry (finRotate 3) 1 0 *
                (foldChainCopy diagPlusNormal diagPlusNormal_dvd_two (Pi.single 0 1)
                  ((h / 2 : ℕ) : ℤ) ((h / 2 : ℕ) : ℤ) j₂ y.1 *
                  (foldChainCopy diagMinusNormal diagMinusNormal_dvd_two (Pi.single 0 1)
                    ((h / 2 : ℕ) : ℤ) (((h / 2 : ℕ) : ℤ) + 0) j₁ y.2.1.1 *
                    translation (∑ μ, ((y.2.1.2.1 μ : ℕ) : ℤ) • diagFrameStep (h / 2) μ +
                      (Pi.single 0 1 + Pi.single 2 1))))) 2 (periodicExtension
                        (QuotientAddGroup.mk' (diagTorus (a : ℤ) ((2 * a : ℕ) : ℤ)
                          ((2 * a : ℕ) : ℤ))) 2 (fieldStrength _ r 1 c))))) =
      ∫ c : Configuration (fun μ ↦ (QuotientAddGroup.mk' (diagTorus (a : ℤ)
          ((2 * a : ℕ) : ℤ) ((2 * a : ℕ) : ℤ))) (Pi.single μ 1)) r 1,
        photonFermionWeight (QuotientAddGroup.mk' (diagTorus (a : ℤ) ((2 * a : ℕ) : ℤ)
          ((2 * a : ℕ) : ℤ))) pauli w ρ M (diagTorusBackground a (2 * a) (2 * a) 1 1 1) c *
        Real.exp (t * torusFold ![0, 0, -1] (2 * (h : ℤ)) 2 O (fieldStrength _ r 1 c)) := by
  have ha0 : 0 < a := by
    rw [ha]
    exact Nat.mul_pos k.succ_pos h0
  have : NeZero a := ⟨ha0.ne'⟩
  have : NeZero (2 * a) := ⟨by omega⟩
  have hN : ∀ i, 0 < (![k + 1, 2 * (k + 1), k + 1] : Fin 3 → ℕ) i := by
    intro i
    fin_cases i <;> simp
  have hp : ∀ i, (![2 * (a : ℤ), 2 * ((2 * a : ℕ) : ℤ), ((2 * a : ℕ) : ℤ)] : Fin 3 → ℤ) i =
      2 * (h : ℤ) * (((![k + 1, 2 * (k + 1), k + 1] : Fin 3 → ℕ) i : ℕ) : ℤ) := by
    intro i
    fin_cases i <;> simp [ha]
    all_goals ring
  have hcard := nat_card_torusWallGroup_diagTorus (A := ![2, 2, 1]) (by simp) (by simp)
    (w := (h : ℤ)) (by omega) hN hp
  have : Finite (torusWallGroup diagFrame ![2, 2, 1] (2 * (h : ℤ))
      ![2 * (a : ℤ), 2 * ((2 * a : ℕ) : ℤ), ((2 * a : ℕ) : ℤ)]) :=
    Nat.finite_of_card_ne_zero (by
      rw [hcard]
      exact Finset.prod_ne_zero_iff.2 fun i _ ↦ by have := hN i; omega)
  let _ : Fintype (torusWallGroup diagFrame ![2, 2, 1] (2 * (h : ℤ))
      ![2 * (a : ℤ), 2 * ((2 * a : ℕ) : ℤ), ((2 * a : ℕ) : ℤ)]) := Fintype.ofFinite _
  refine (integral_congr_ae (ae_of_all _ fun c ↦ ?_)).trans
    (integral_photonFermionWeight_diagTorus_exp_torusFold_translateField hr w ρ M
      (A := ![0, 0, -1]) (A' := ![2, 2, 1]) (W := 2 * (h : ℤ)) (Pi.single 0 1 + Pi.single 2 1)
      (fun i ↦ ⟨0, by
        fin_cases i <;> simp [dotInt_diagFrame_zero, dotInt_diagFrame_one, dotInt_diagFrame_two]⟩)
      hO t)
  refine congrArg (photonFermionWeight _ pauli w ρ M _ c * ·) ?_
  simp only [← Real.exp_sum, ← Finset.mul_sum]
  exact congrArg (fun x ↦ Real.exp (t * x))
    (sum_fieldPull_anySide_final_eq_torusFold hh h0 ha O j₁ j₂ j₃ (fieldStrength _ r 1 c))

/-! ### The chain of the three folds, closed -/

/-- **The chain of the three folds, closed** ([LP1] `prop:fold-any-side` L4566–4578 with
L4556–4564): for even `h ≥ 4`, `a = (k + 1) h`, `2a ≤ n`, `w > 0`, `|ρ| < 1` and every real
character expression `O` in the base cell,
`Z_{C(n)}[e^{t ∑_κ O(τ_{v(κ)} F̃)}] ≤ e₁^{1/(2k₁)} X₁^{(2k₁-1)/(2k₁)}`,
`X₁ = e₂^{1/(2k₂)} X₂^{(2k₂-1)/(2k₂)}`, `X₂ = e₃^{1/(2k₃)} X₃^{(2k₃-1)/(2k₃)}`,
`X₃ = Z_{D_m}[e^{t O^fold}]`, `O^fold = torusFold (0, 0, -1) (2h) O` on `D_m = D(a, 2a, 2a)`,
`k₁ = k₃ = k + 1`, `k₂ = 2k + 2`, `e₁ = Z_{D'((k+1)(n - (2k+1)h), n, n)}[1]`,
`e₂ = Z_{D(a, (4k+4)(n - (4k+3)h/2), n)}[1]`, `e₃ = Z_{D(a, 2a, (2k+2)(n - (2k+1)h))}[1]`:
`integral_photonFermionWeight_cubicProjHom_anySide_le_rpow_three_folds` at `X = X₃`, every final
factor being `X₃` (`integral_photonFermionWeight_diagTorus_exp_anySide_final_eq`). -/
theorem integral_photonFermionWeight_cubicProjHom_anySide_le_rpow_torusFold {h k a n : ℕ}
    [NeZero n]
    [Fintype ((Fin 3 → ℤ) ⧸ diagTorus (((k + 1) * (n - (2 * k + 1) * h) : ℕ) : ℤ) (n : ℤ)
      (n : ℤ))]
    [DecidableEq ((Fin 3 → ℤ) ⧸ diagTorus (((k + 1) * (n - (2 * k + 1) * h) : ℕ) : ℤ) (n : ℤ)
      (n : ℤ))]
    [Fintype ((Fin 3 → ℤ) ⧸ diagTorus (a : ℤ) (((2 * (2 * k + 1) + 2) *
      (n - (2 * (2 * k + 1) + 1) * (h / 2)) : ℕ) : ℤ) (n : ℤ))]
    [DecidableEq ((Fin 3 → ℤ) ⧸ diagTorus (a : ℤ) (((2 * (2 * k + 1) + 2) *
      (n - (2 * (2 * k + 1) + 1) * (h / 2)) : ℕ) : ℤ) (n : ℤ))]
    [Fintype ((Fin 3 → ℤ) ⧸ diagTorus (a : ℤ) ((2 * a : ℕ) : ℤ) ((2 * a : ℕ) : ℤ))]
    [DecidableEq ((Fin 3 → ℤ) ⧸ diagTorus (a : ℤ) ((2 * a : ℕ) : ℤ) ((2 * a : ℕ) : ℤ))]
    [Fintype ((Fin 3 → ℤ) ⧸ diagTorus (a : ℤ) ((2 * a : ℕ) : ℤ)
      (((2 * k + 2) * (n - (2 * k + 1) * h) : ℕ) : ℤ))]
    [DecidableEq ((Fin 3 → ℤ) ⧸ diagTorus (a : ℤ) ((2 * a : ℕ) : ℤ)
      (((2 * k + 2) * (n - (2 * k + 1) * h) : ℕ) : ℤ))]
    [Fintype (torusWallGroup diagFrame ![0, 0, -1] (2 * (h : ℤ))
      ![2 * (a : ℤ), 2 * ((2 * a : ℕ) : ℤ), ((2 * a : ℕ) : ℤ)])]
    (hh : Even h) (h4 : 4 ≤ h) (ha : a = (k + 1) * h) (hn : 2 * a ≤ n) {r : ℝ} (hr : 0 < r)
    {w : Fin 4 → ℝ} (hw : ∀ i, 0 < w i) {ρ : ℝ} (hρ : |ρ| < 1) (M : ℝ)
    {cO : AddMonoidAlgebra ℂ (CubicalCell (Fin 3 → ℤ) (Fin 3) 2 →₀ ℝ)}
    {O : (CubicalCell (Fin 3 → ℤ) (Fin 3) 2 → ℝ) → ℝ}
    (hO : ∀ F, AddMonoidAlgebra.lift ℂ _ _ charMonoidHom cO F = O F)
    (hsupp : ∀ β ∈ cO.coeff.support, ∀ c ∈ β.support,
      c ∈ frameCell diagFrame ![0, 0, -1] (2 * (h : ℤ)) 0 2) (t : ℝ) :
    ∫ c : Configuration (fun μ ↦ cubicProjHom (fun _ : Fin 3 ↦ n) (Pi.single μ 1)) r 1,
        photonFermionWeight (cubicProjHom fun _ : Fin 3 ↦ n) pauli w ρ M
          (cubicBackground (fun _ : Fin 3 ↦ n) 1) c *
        Real.exp (t * ∑ κ : (∀ μ, Fin (2 * (![k, 2 * k + 1, k] : Fin 3 → ℕ) μ + 1)),
          O (translateField (∑ μ, ((κ μ : ℕ) : ℤ) • diagFrameStep (h / 2) μ) 2
            (periodicExtension (cubicProjHom fun _ : Fin 3 ↦ n) 2
              (fieldStrength _ r 1 c)))) ≤
      (∫ c : Configuration (fun μ ↦ (QuotientAddGroup.mk' (diagTorus
          (((k + 1) * (n - (2 * k + 1) * h) : ℕ) : ℤ) (n : ℤ) (n : ℤ))) (Pi.single μ 1)) r 1,
          photonFermionWeight (QuotientAddGroup.mk' (diagTorus
            (((k + 1) * (n - (2 * k + 1) * h) : ℕ) : ℤ) (n : ℤ) (n : ℤ))) pauli w ρ M
            (diagTorusBackground ((k + 1) * (n - (2 * k + 1) * h)) n n 1 0 1) c) ^
          (1 / (2 * ((k + 1 : ℕ) : ℝ))) *
        ((∫ c : Configuration (fun μ ↦ (QuotientAddGroup.mk' (diagTorus (a : ℤ)
          (((2 * (2 * k + 1) + 2) * (n - (2 * (2 * k + 1) + 1) * (h / 2)) : ℕ) : ℤ) (n : ℤ)))
            (Pi.single μ 1)) r 1, photonFermionWeight (QuotientAddGroup.mk' (diagTorus (a : ℤ)
              (((2 * (2 * k + 1) + 2) * (n - (2 * (2 * k + 1) + 1) * (h / 2)) : ℕ) : ℤ)
                (n : ℤ))) pauli w ρ M (diagTorusBackground a
                  ((2 * (2 * k + 1) + 2) * (n - (2 * (2 * k + 1) + 1) * (h / 2))) n 1 1 1) c) ^
            (1 / (2 * ((2 * k + 1 + 1 : ℕ) : ℝ))) *
          ((∫ c : Configuration (fun μ ↦ (QuotientAddGroup.mk' (diagTorus (a : ℤ)
            ((2 * a : ℕ) : ℤ) (((2 * k + 2) * (n - (2 * k + 1) * h) : ℕ) : ℤ))) (Pi.single μ 1))
              r 1, photonFermionWeight (QuotientAddGroup.mk' (diagTorus (a : ℤ)
                ((2 * a : ℕ) : ℤ) (((2 * k + 2) * (n - (2 * k + 1) * h) : ℕ) : ℤ))) pauli w ρ M
                (diagTorusBackground a (2 * a) ((2 * k + 2) * (n - (2 * k + 1) * h)) 1 1 1) c) ^
              (1 / (2 * ((k + 1 : ℕ) : ℝ))) *
            (∫ c : Configuration (fun μ ↦ (QuotientAddGroup.mk' (diagTorus (a : ℤ)
              ((2 * a : ℕ) : ℤ) ((2 * a : ℕ) : ℤ))) (Pi.single μ 1)) r 1,
              photonFermionWeight (QuotientAddGroup.mk' (diagTorus (a : ℤ) ((2 * a : ℕ) : ℤ)
                ((2 * a : ℕ) : ℤ))) pauli w ρ M (diagTorusBackground a (2 * a) (2 * a) 1 1 1) c *
              Real.exp (t * torusFold ![0, 0, -1] (2 * (h : ℤ)) 2 O (fieldStrength _ r 1 c))) ^
              ((2 * ((k + 1 : ℕ) : ℝ) - 1) / (2 * ((k + 1 : ℕ) : ℝ)))) ^
            ((2 * ((2 * k + 1 + 1 : ℕ) : ℝ) - 1) / (2 * ((2 * k + 1 + 1 : ℕ) : ℝ)))) ^
          ((2 * ((k + 1 : ℕ) : ℝ) - 1) / (2 * ((k + 1 : ℕ) : ℝ))) := by
  have hOc : Continuous O := (Complex.continuous_re.comp
    (AddMonoidAlgebra.lift ℂ _ _ charMonoidHom cO).continuous).congr fun F ↦ by
      simp only [Function.comp_apply, hO, Complex.ofReal_re]
  exact integral_photonFermionWeight_cubicProjHom_anySide_le_rpow_three_folds hh h4 ha hn hr hw hρ
    M hO hsupp t fun j₁ j₂ j₃ ↦ (integral_photonFermionWeight_diagTorus_exp_anySide_final_eq hh
      (by omega) ha hr w ρ M hOc.measurable t j₁ j₂ j₃).le

/-- **The closed chain of the three folds at the printed scale** (`h = 18`, `k = 1`, `a = 36`,
`n = 73`: `C(73)` → `D'(36, 73, 73)`, `D'(38, 73, 73)`; `D(36, 72, 73)`, `D(36, 80, 73)`;
`D_m = D(36, 72, 72)`, `D(36, 72, 76)`), for every real character expression in the base cell. -/
theorem integral_photonFermionWeight_cubicProjHom_seventyThree_anySide_le_rpow_torusFold
    [Fintype ((Fin 3 → ℤ) ⧸ diagTorus (((1 + 1) * (73 - (2 * 1 + 1) * 18) : ℕ) : ℤ) ((73 : ℕ) : ℤ)
      ((73 : ℕ) : ℤ))]
    [DecidableEq ((Fin 3 → ℤ) ⧸ diagTorus (((1 + 1) * (73 - (2 * 1 + 1) * 18) : ℕ) : ℤ)
      ((73 : ℕ) : ℤ) ((73 : ℕ) : ℤ))]
    [Fintype ((Fin 3 → ℤ) ⧸ diagTorus ((36 : ℕ) : ℤ) (((2 * (2 * 1 + 1) + 2) *
      (73 - (2 * (2 * 1 + 1) + 1) * (18 / 2)) : ℕ) : ℤ) ((73 : ℕ) : ℤ))]
    [DecidableEq ((Fin 3 → ℤ) ⧸ diagTorus ((36 : ℕ) : ℤ) (((2 * (2 * 1 + 1) + 2) *
      (73 - (2 * (2 * 1 + 1) + 1) * (18 / 2)) : ℕ) : ℤ) ((73 : ℕ) : ℤ))]
    [Fintype ((Fin 3 → ℤ) ⧸ diagTorus ((36 : ℕ) : ℤ) ((2 * 36 : ℕ) : ℤ) ((2 * 36 : ℕ) : ℤ))]
    [DecidableEq ((Fin 3 → ℤ) ⧸ diagTorus ((36 : ℕ) : ℤ) ((2 * 36 : ℕ) : ℤ) ((2 * 36 : ℕ) : ℤ))]
    [Fintype ((Fin 3 → ℤ) ⧸ diagTorus ((36 : ℕ) : ℤ) ((2 * 36 : ℕ) : ℤ)
      (((2 * 1 + 2) * (73 - (2 * 1 + 1) * 18) : ℕ) : ℤ))]
    [DecidableEq ((Fin 3 → ℤ) ⧸ diagTorus ((36 : ℕ) : ℤ) ((2 * 36 : ℕ) : ℤ)
      (((2 * 1 + 2) * (73 - (2 * 1 + 1) * 18) : ℕ) : ℤ))]
    [Fintype (torusWallGroup diagFrame ![0, 0, -1] (2 * ((18 : ℕ) : ℤ))
      ![2 * ((36 : ℕ) : ℤ), 2 * ((2 * 36 : ℕ) : ℤ), ((2 * 36 : ℕ) : ℤ)])]
    {r : ℝ} (hr : 0 < r)
    {w : Fin 4 → ℝ} (hw : ∀ i, 0 < w i) {ρ : ℝ} (hρ : |ρ| < 1) (M : ℝ)
    {cO : AddMonoidAlgebra ℂ (CubicalCell (Fin 3 → ℤ) (Fin 3) 2 →₀ ℝ)}
    {O : (CubicalCell (Fin 3 → ℤ) (Fin 3) 2 → ℝ) → ℝ}
    (hO : ∀ F, AddMonoidAlgebra.lift ℂ _ _ charMonoidHom cO F = O F)
    (hsupp : ∀ β ∈ cO.coeff.support, ∀ c ∈ β.support,
      c ∈ frameCell diagFrame ![0, 0, -1] (2 * ((18 : ℕ) : ℤ)) 0 2) (t : ℝ) :
    ∫ c : Configuration (fun μ ↦ cubicProjHom (fun _ : Fin 3 ↦ 73) (Pi.single μ 1)) r 1,
        photonFermionWeight (cubicProjHom fun _ : Fin 3 ↦ 73) pauli w ρ M
          (cubicBackground (fun _ : Fin 3 ↦ 73) 1) c *
        Real.exp (t * ∑ κ : (∀ μ, Fin (2 * (![1, 2 * 1 + 1, 1] : Fin 3 → ℕ) μ + 1)),
          O (translateField (∑ μ, ((κ μ : ℕ) : ℤ) • diagFrameStep (18 / 2) μ) 2
            (periodicExtension (cubicProjHom fun _ : Fin 3 ↦ 73) 2
              (fieldStrength _ r 1 c)))) ≤
      (∫ c : Configuration (fun μ ↦ (QuotientAddGroup.mk' (diagTorus
          (((1 + 1) * (73 - (2 * 1 + 1) * 18) : ℕ) : ℤ) ((73 : ℕ) : ℤ) ((73 : ℕ) : ℤ))) (Pi.single
            μ 1)) r 1,
          photonFermionWeight (QuotientAddGroup.mk' (diagTorus
            (((1 + 1) * (73 - (2 * 1 + 1) * 18) : ℕ) : ℤ) ((73 : ℕ) : ℤ) ((73 : ℕ) : ℤ))) pauli w
              ρ M
            (diagTorusBackground ((1 + 1) * (73 - (2 * 1 + 1) * 18)) 73 73 1 0 1) c) ^
          (1 / (2 * ((1 + 1 : ℕ) : ℝ))) *
        ((∫ c : Configuration (fun μ ↦ (QuotientAddGroup.mk' (diagTorus ((36 : ℕ) : ℤ)
          (((2 * (2 * 1 + 1) + 2) * (73 - (2 * (2 * 1 + 1) + 1) * (18 / 2)) : ℕ) : ℤ)
            ((73 : ℕ) : ℤ))) (Pi.single μ 1)) r 1, photonFermionWeight (QuotientAddGroup.mk'
              (diagTorus ((36 : ℕ) : ℤ)
              (((2 * (2 * 1 + 1) + 2) * (73 - (2 * (2 * 1 + 1) + 1) * (18 / 2)) : ℕ) : ℤ)
                ((73 : ℕ) : ℤ))) pauli w ρ M (diagTorusBackground 36
                  ((2 * (2 * 1 + 1) + 2) * (73 - (2 * (2 * 1 + 1) + 1) * (18 / 2))) 73 1 1 1) c) ^
            (1 / (2 * ((2 * 1 + 1 + 1 : ℕ) : ℝ))) *
          ((∫ c : Configuration (fun μ ↦ (QuotientAddGroup.mk' (diagTorus ((36 : ℕ) : ℤ)
            ((2 * 36 : ℕ) : ℤ) (((2 * 1 + 2) * (73 - (2 * 1 + 1) * 18) : ℕ) : ℤ))) (Pi.single μ 1))
              r 1, photonFermionWeight (QuotientAddGroup.mk' (diagTorus ((36 : ℕ) : ℤ)
                ((2 * 36 : ℕ) : ℤ) (((2 * 1 + 2) * (73 - (2 * 1 + 1) * 18) : ℕ) : ℤ))) pauli w ρ M
                (diagTorusBackground 36 (2 * 36) ((2 * 1 + 2) * (73 - (2 * 1 + 1) * 18)) 1 1 1) c) ^
              (1 / (2 * ((1 + 1 : ℕ) : ℝ))) *
            (∫ c : Configuration (fun μ ↦ (QuotientAddGroup.mk' (diagTorus ((36 : ℕ) : ℤ)
              ((2 * 36 : ℕ) : ℤ) ((2 * 36 : ℕ) : ℤ))) (Pi.single μ 1)) r 1,
              photonFermionWeight (QuotientAddGroup.mk' (diagTorus ((36 : ℕ) : ℤ) ((2 * 36 : ℕ) : ℤ)
                ((2 * 36 : ℕ) : ℤ))) pauli w ρ M (diagTorusBackground 36 (2 * 36) (2 * 36) 1 1 1)
                  c *
              Real.exp (t * torusFold ![0, 0, -1] (2 * ((18 : ℕ) : ℤ)) 2 O (fieldStrength _ r 1
                c))) ^
              ((2 * ((1 + 1 : ℕ) : ℝ) - 1) / (2 * ((1 + 1 : ℕ) : ℝ)))) ^
            ((2 * ((2 * 1 + 1 + 1 : ℕ) : ℝ) - 1) / (2 * ((2 * 1 + 1 + 1 : ℕ) : ℝ)))) ^
          ((2 * ((1 + 1 : ℕ) : ℝ) - 1) / (2 * ((1 + 1 : ℕ) : ℝ))) :=
  integral_photonFermionWeight_cubicProjHom_anySide_le_rpow_torusFold (h := 18) (k := 1) (a := 36)
    (n := 73) ⟨9, rfl⟩ (by norm_num) (by norm_num) (by norm_num) hr hw hρ M hO hsupp t

end AbelianGauge
