/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.DiagonalArrayMinusFold
public import GibbsMeasure.Model.AbelianGauge.CoordinateBound

/-!
# The copies of a diagonal one-step fold carry open cells to open cells

[LP1] (`QED3/OLD/Submanuscripts/…(LP1)/LPM1.tex`, upstream e9825ce) `prop:fold-any-side`
(L4534–4555): after a fold along `ℓ₋` (or `ℓ₊`) the copies of the cell observables of the slab
`j` lie in the open cells of the slab `l`, with the same indices in the other two frame directions
— "the reflected copies are again cell observables" of the frame, so the next fold applies. The
copy of the slab `j` onto an odd slab `l` reflects in the height `1 + (l + j + 1) b`, a wall of the
frame only when `l + j` is odd: the copies are frame isometries carrying open cells to open cells,
but not always wall elements (the parity of the layer shift is not used here).

* `AbelianGauge.mapsTo_frameCell_of_height`: an affine signed permutation acting on the frame by
  the signs `ε` with `2 n_a·v = W λ_a + (1 - ε_a) A_a` carries the open cell `κ` into the open
  cell `layerImage ε λ κ` (the computation of `IsWallElement.mapsTo_frameCell` without the parity
  of `λ`);
* `AbelianGauge.foldChainCopy_of_even`, `AbelianGauge.foldChainCopy_diagMinus_of_not_even`,
  `AbelianGauge.foldChainCopy_diagPlus_of_not_even`: the copies in closed form (the odd ones are
  `x ↦ r_m x + (1 + k + (l + j) b) m`, `r_m` the swap of `x₀, x₁`, with the signs `-1` for `ℓ₊`);
* `AbelianGauge.cellEquiv_foldChainCopy_diagMinus_mem_frameCell`,
  `AbelianGauge.cellEquiv_foldChainCopy_diagPlus_mem_frameCell`: the copy carries the open cell
  `κ`, `κ_a = j`, into the open cell `κ` with `κ_a := l` (`A_a = 2`, width `4b`);
* `AbelianGauge.cellEquiv_foldChainCopy_mul_translation_anySide_mem_frameCell_eighteen`: the
  witness at the printed scale — the copies of the first fold of the array of `hchess` (`h = 18`)
  carry its cells into the open cells of `(2, 2, 1)` (the hypothesis `hsupp` of the second fold).
-/

@[expose] public section

open CubicalCochain CubicalCell AffineSignedPerm RandomField

namespace AbelianGauge

/-- **A frame isometry carries open cells to open cells**: if `σ, s` act on the frame `n` by the
signs `ε` and `2 n_a·v = W λ_a + (1 - ε_a) A_a`, the isometry `x ↦ r x + v` carries the open cell
`κ` into the open cell `layerImage ε λ κ` (the computation of `IsWallElement.mapsTo_frameCell`;
no parity of `λ` is needed). -/
theorem mapsTo_frameCell_of_height {α ι : Type*} [LinearOrder ι] [Fintype ι] {n : α → ι → ℤ}
    {A : α → ℤ} {W : ℤ} {σ : ι ≃ ι} {s : ι → ℤˣ} {v : ι → ℤ} {ε : α → ℤˣ} {lam : α → ℤ}
    (hfi : IsFrameIsometry n ε σ s)
    (hh : ∀ a, 2 * dotInt (n a) v = W * lam a + (1 - ε a) * A a) (κ : α → ℤ) (k : ℕ) :
    Set.MapsTo (cubicalCellEquiv (isometry σ s v) σ s (unitStep ι) k) (frameCell n A W κ k)
      (frameCell n A W (fun a ↦ layerImage (ε a) (lam a) (κ a)) k) := by
  intro c hc a
  refine mapsTo_slabCells (σ := σ) (s := s) (v := v) (w := n a)
    (w' := fun i ↦ n a (σ i) * s i) (fun i ↦ rfl) _ _ k ?_
  have hw' : (fun i ↦ n a (σ i) * s i) = (ε a : ℤ) • n a := funext fun i ↦ by
    simp [hfi a i]
  rw [hw']
  have hca := hc a
  have hva := hh a
  dsimp only
  rcases Int.units_eq_one_or (ε a) with he | he
  · rw [he, Units.val_one, one_smul, layerImage_one]
    rw [he, Units.val_one] at hva
    convert hca using 2 <;> linarith
  · rw [he, Units.val_neg, Units.val_one, neg_one_smul, slabCells_neg, layerImage_neg_one]
    rw [he, Units.val_neg, Units.val_one] at hva
    convert hca using 2 <;> linarith

/-- **The cell map of an affine signed permutation acting on the frame by signs**
(`mapsTo_frameCell_of_height` for `cellEquiv g`). -/
theorem cellEquiv_mem_frameCell_of_height {α ι : Type*} [LinearOrder ι] [Fintype ι]
    {n : α → ι → ℤ} {A : α → ℤ} {W : ℤ} (g : AffineSignedPerm ι) {ε : α → ℤˣ} {lam : α → ℤ}
    (hfi : IsFrameIsometry n ε (dirs g) (signs g))
    (hh : ∀ a, 2 * dotInt (n a) (translationPart g) = W * lam a + (1 - ε a) * A a)
    {κ : α → ℤ} {k : ℕ} {c : CubicalCell (ι → ℤ) ι k} (hc : c ∈ frameCell n A W κ k) :
    cellEquiv g k c ∈ frameCell n A W (fun a ↦ layerImage (ε a) (lam a) (κ a)) k :=
  mapsTo_frameCell_of_height hfi hh κ k hc

/-- **The copies onto the even slabs are translations** by `(l - j) b m`. -/
theorem foldChainCopy_of_even {d : ℕ} (m : Fin d → ℤ) (hm : m ⬝ᵥ m ∣ 2) (x₀ : Fin d → ℤ)
    (b k : ℤ) {j l : ℕ} (hl : Even l) :
    foldChainCopy m hm x₀ b k j l = translation ((((l : ℤ) - j) * b) • m) := by
  rw [foldChainCopy, ite_eq_left hl]

/-- **The copies onto the odd slabs of a fold along `ℓ₋`** in closed form: the swap of `x₀, x₁`
followed by the translation by `(1 + k + (l + j) b) m₋` (the reflection in the height
`(2 + 2k + 2(l + j) b)/2` of `ℓ₋`). -/
theorem foldChainCopy_diagMinus_of_not_even (b k : ℤ) {j l : ℕ} (hl : ¬Even l) :
    foldChainCopy diagMinusNormal diagMinusNormal_dvd_two (Pi.single 0 1) b k j l =
      ofIsometry (Equiv.swap 0 1) 1 ((1 + k + ((l : ℤ) + j) * b) • diagMinusNormal) := by
  rw [foldChainCopy, ite_eq_right hl]
  refine ext_smul (R := ℤ) fun x ↦ funext fun i ↦ ?_
  rw [mul_smul, mul_smul, translation_smul_int, translation_smul_int, mirrorReflection_smul,
    ofIsometry_smul, isometry_apply]
  fin_cases i <;>
    simp [signedPerm_apply, diagMinusNormal, dotProduct, Fin.sum_univ_three,
      Equiv.swap_apply_def, Matrix.vecHead, Matrix.vecTail] <;> ring

/-- **The copies onto the odd slabs of a fold along `ℓ₊`** in closed form: the swap of `x₀, x₁`
with the signs `-1`, followed by the translation by `(1 + k + (l + j) b) m₊`. -/
theorem foldChainCopy_diagPlus_of_not_even (b k : ℤ) {j l : ℕ} (hl : ¬Even l) :
    foldChainCopy diagPlusNormal diagPlusNormal_dvd_two (Pi.single 0 1) b k j l =
      ofIsometry (Equiv.swap 0 1) (fun i ↦ if i = 0 ∨ i = 1 then -1 else 1)
        ((1 + k + ((l : ℤ) + j) * b) • diagPlusNormal) := by
  rw [foldChainCopy, ite_eq_right hl]
  refine ext_smul (R := ℤ) fun x ↦ funext fun i ↦ ?_
  rw [mul_smul, mul_smul, translation_smul_int, translation_smul_int, mirrorReflection_smul,
    ofIsometry_smul, isometry_apply]
  fin_cases i <;>
    simp [signedPerm_apply, diagPlusNormal, dotProduct, Fin.sum_univ_three,
      Equiv.swap_apply_def, Matrix.vecHead, Matrix.vecTail] <;> ring

/-- **A copy of the first family carries open cells to open cells** ([LP1] `prop:fold-any-side`,
L4534–4555): in the frame `(diagFrame, A, 4b)` with `A₀ = 2`, the copy `foldChainCopy ℓ₋ e₀ b k j l`
(`k = b`) carries the open cell `κ`, `κ₀ = j`, into the open cell `κ` with `κ₀ := l` (translation
by `l - j` layers for even `l`; for odd `l` the reflection of the layers `κ₀ ↦ l + j - κ₀`, the
`ℓ₊` and `x₂` layers kept). -/
theorem cellEquiv_foldChainCopy_diagMinus_mem_frameCell {A : Fin 3 → ℤ} (hA : A 0 = 2)
    {b k : ℤ} (hk : k = b) (j l : ℕ) {κ : Fin 3 → ℤ} (hκ : κ 0 = j) {n : ℕ}
    {c : CubicalCell (Fin 3 → ℤ) (Fin 3) n} (hc : c ∈ frameCell diagFrame A (4 * b) κ n) :
    cellEquiv (foldChainCopy diagMinusNormal diagMinusNormal_dvd_two (Pi.single 0 1) b k j l) n
      c ∈ frameCell diagFrame A (4 * b) (Function.update κ 0 l) n := by
  subst hk
  by_cases hl : Even l
  · rw [foldChainCopy_of_even _ _ _ _ _ hl]
    have hfi : IsFrameIsometry diagFrame 1 (dirs (translation ((((l : ℤ) - j) * k) •
        diagMinusNormal))) (signs (translation ((((l : ℤ) - j) * k) • diagMinusNormal))) := by
      rw [dirs_translation, signs_translation]
      intro a i
      simp
    have h := cellEquiv_mem_frameCell_of_height _ hfi (A := A) (W := 4 * k)
      (lam := ![(l : ℤ) - j, 0, 0]) (fun a ↦ by
        rw [translationPart_translation]
        fin_cases a <;>
          simp [dotInt_diagFrame_zero, dotInt_diagFrame_one, dotInt_diagFrame_two,
            diagMinusNormal]
        ring) hc
    convert h using 2
    funext a
    fin_cases a <;> simp [Function.update, layerImage_one, hκ]
  · rw [foldChainCopy_diagMinus_of_not_even _ _ hl]
    have hfi : IsFrameIsometry diagFrame ![-1, 1, 1]
        (dirs (ofIsometry (Equiv.swap (0 : Fin 3) 1) 1
          ((1 + k + ((l : ℤ) + j) * k) • diagMinusNormal)))
        (signs (ofIsometry (Equiv.swap (0 : Fin 3) 1) 1
          ((1 + k + ((l : ℤ) + j) * k) • diagMinusNormal))) := by
      rw [dirs_ofIsometry, signs_ofIsometry]
      exact (isWallElement_diagonalPlane (A := A) (W := 4 * k) (a := 1) (j := 0)
        (by rw [hA]; ring)).isFrameIsometry
    have h := cellEquiv_mem_frameCell_of_height _ hfi (A := A) (W := 4 * k)
      (lam := ![(l : ℤ) + j + 1, 0, 0]) (fun a ↦ by
        rw [translationPart_ofIsometry]
        fin_cases a <;>
          simp [dotInt_diagFrame_zero, dotInt_diagFrame_one, dotInt_diagFrame_two,
            diagMinusNormal, hA]
        ring) hc
    convert h using 2
    funext a
    fin_cases a <;> simp [Function.update, layerImage_one, layerImage_neg_one, hκ]

/-- **A copy of the second family carries open cells to open cells** ([LP1]
`prop:fold-any-side`, L4534–4555): in the frame `(diagFrame, A, 4b)` with `A₁ = 2`, the copy
`foldChainCopy ℓ₊ e₀ b k j l` (`k = b`) carries the open cell `κ`, `κ₁ = j`, into the open cell
`κ` with `κ₁ := l`, the `ℓ₋` and `x₂` layers kept. -/
theorem cellEquiv_foldChainCopy_diagPlus_mem_frameCell {A : Fin 3 → ℤ} (hA : A 1 = 2)
    {b k : ℤ} (hk : k = b) (j l : ℕ) {κ : Fin 3 → ℤ} (hκ : κ 1 = j) {n : ℕ}
    {c : CubicalCell (Fin 3 → ℤ) (Fin 3) n} (hc : c ∈ frameCell diagFrame A (4 * b) κ n) :
    cellEquiv (foldChainCopy diagPlusNormal diagPlusNormal_dvd_two (Pi.single 0 1) b k j l) n
      c ∈ frameCell diagFrame A (4 * b) (Function.update κ 1 l) n := by
  subst hk
  by_cases hl : Even l
  · rw [foldChainCopy_of_even _ _ _ _ _ hl]
    have hfi : IsFrameIsometry diagFrame 1 (dirs (translation ((((l : ℤ) - j) * k) •
        diagPlusNormal))) (signs (translation ((((l : ℤ) - j) * k) • diagPlusNormal))) := by
      rw [dirs_translation, signs_translation]
      intro a i
      simp
    have h := cellEquiv_mem_frameCell_of_height _ hfi (A := A) (W := 4 * k)
      (lam := ![0, (l : ℤ) - j, 0]) (fun a ↦ by
        rw [translationPart_translation]
        fin_cases a <;>
          simp [dotInt_diagFrame_zero, dotInt_diagFrame_one, dotInt_diagFrame_two,
            diagPlusNormal]
        ring) hc
    convert h using 2
    funext a
    fin_cases a <;> simp [Function.update, layerImage_one, hκ]
  · rw [foldChainCopy_diagPlus_of_not_even _ _ hl]
    have hfi : IsFrameIsometry diagFrame ![1, -1, 1]
        (dirs (ofIsometry (Equiv.swap (0 : Fin 3) 1) (fun i ↦ if i = 0 ∨ i = 1 then -1 else 1)
          ((1 + k + ((l : ℤ) + j) * k) • diagPlusNormal)))
        (signs (ofIsometry (Equiv.swap (0 : Fin 3) 1) (fun i ↦ if i = 0 ∨ i = 1 then -1 else 1)
          ((1 + k + ((l : ℤ) + j) * k) • diagPlusNormal))) := by
      rw [dirs_ofIsometry, signs_ofIsometry]
      exact (isWallElement_antidiagonalPlane (A := A) (W := 4 * k) (a := 1) (j := 0)
        (by rw [hA]; ring)).isFrameIsometry
    have h := cellEquiv_mem_frameCell_of_height _ hfi (A := A) (W := 4 * k)
      (lam := ![0, (l : ℤ) + j + 1, 0]) (fun a ↦ by
        rw [translationPart_ofIsometry]
        fin_cases a <;>
          simp [dotInt_diagFrame_zero, dotInt_diagFrame_one, dotInt_diagFrame_two,
            diagPlusNormal, hA]
        ring) hc
    convert h using 2
    funext a
    fin_cases a <;> simp [Function.update, layerImage_one, layerImage_neg_one, hκ]

/-- **The copies of the first fold carry the cells of the array of `hchess` into open cells, at
the printed scale** (`h = 18`, `k = 1`, the frame `(2, 2, 1)` of width `36`): for `κ ∈ 𝒦^reg`,
every slab `l` and every cell `c` of the base cell, `(c_{κ₀,l} τ_{v(κ)+e₀+e₂}) c` lies in the open
cell `κ` with `κ₀ := l` — the hypothesis `hsupp` of the second fold for the fold observables of
the first (`cellEquiv_mul`, `cellEquiv_foldChainCopy_diagMinus_mem_frameCell`,
`cellEquiv_translation_anySide_mem_frameCell`). -/
theorem cellEquiv_foldChainCopy_mul_translation_anySide_mem_frameCell_eighteen
    (κ : ∀ μ, Fin (2 * (![1, 2 * 1 + 1, 1] : Fin 3 → ℕ) μ + 1)) (l : ℕ)
    {c : CubicalCell (Fin 3 → ℤ) (Fin 3) 2}
    (hc : c ∈ frameCell diagFrame ![0, 0, -1] (2 * ((18 : ℕ) : ℤ)) 0 2) :
    cellEquiv (foldChainCopy diagMinusNormal diagMinusNormal_dvd_two (Pi.single 0 1) 9 (9 + 0)
        (κ 0) l * translation (∑ μ, ((κ μ : ℕ) : ℤ) • diagFrameStep (18 / 2) μ +
          (Pi.single 0 1 + Pi.single 2 1))) 2 c ∈
      frameCell diagFrame ![2, 2, 1] (4 * 9) (Function.update (fun μ ↦ ((κ μ : ℕ) : ℤ)) 0 l)
        2 := by
  rw [cellEquiv_mul]
  exact cellEquiv_foldChainCopy_diagMinus_mem_frameCell rfl (add_zero 9) (κ 0) l rfl
    (cellEquiv_translation_anySide_mem_frameCell ⟨9, rfl⟩ κ hc)

end AbelianGauge
