/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.DomainSequence
public import GibbsMeasure.Model.LatticeGauge.TowerLevelBound
public import GibbsMeasure.Model.LatticeGauge.FaceExtension

/-!
# The linearised averages and the face fields at every level of the tower

The linearisation at the flat field of the averages `levelLogC` of a field at every level of the
tower `(ℤ/n_k)^ι → ⋯ → (ℤ/n_0)^ι`, and the face fields from a level `j` to the finest one, its
right inverse at that level.

* `levelLinearAverageC A L N k h j`: the linearised block averages `linearAverageC` composed from
  the finest level `k` down to the level `j` (`levelLinearAverageC_last`: the finest level is the
  field; `levelLinearAverageC_zero`: the coarsest is `Q^k = iterLinearAverageC`).
* `fderiv_levelLogC_zero_apply`: it is the derivative of `levelLogC` at the flat field; hence
  `fderiv_structureLogC_zero_apply`: the derivative of the constraint family `structureLogC` of a
  structure is `levelLinearAverageC` on its retained bonds. Linear: `levelLinearAverageC_sub`,
  `levelLinearAverageC_sum`, `levelLinearAverageC_zero_apply`. Nesting:
  `levelLinearAverageC_castSucc`, each level the one-step average `linearAverageC` of the next.
* `levelFaceFieldC A L N k j B`: the face fields `faceFieldC` composed from the level `j` up to
  the finest level (`levelFaceFieldC_zero`: from the coarsest level it is `iterFaceFieldC`).
  It is a right inverse at its level, `levelLinearAverageC_levelFaceFieldC`, and on a fine link
  `l` it is `0` or `B` on the link of level `j` of `l`, which `l` crosses: the block of level `j`
  of `l₊` is the next one along `l` (`levelFaceFieldC_apply_eq_zero_or`); hence
  `‖face^{k-j} B (l)‖ ≤ ‖B‖` (`norm_levelFaceFieldC_apply_le`). Linear: `levelFaceFieldC_add`,
  `levelFaceFieldC_smul`, `levelFaceFieldC_sub`.
-/

@[expose] public section

namespace LatticeGauge

section Levels

variable {ι A : Type*} [CStarAlgebra A] [Fintype ι] [LinearOrder ι] {L N : ℕ}

/-! ### The linearised averages at every level -/

variable (A L N) in
/-- **The linearised averages of a field at every level of the tower**: for `h` on `(ℤ/n_k)^ι`
and `j ≤ k`, the `(k - j)`-fold linearised block average `Q^{k-j} h` on `(ℤ/n_j)^ι`, the
linearisation at `0` of `levelLogC` (`fderiv_levelLogC_zero_apply`). -/
noncomputable def levelLinearAverageC :
    (k : ℕ) → (LatticeLink (ι → ZMod (towerSize L N k)) ι → A) →
      (j : Fin (k + 1)) → LatticeLink (ι → ZMod (towerSize L N j)) ι → A
  | 0, h, j => Fin.lastCases (motive := fun j : Fin 1 ↦
      LatticeLink (ι → ZMod (towerSize L N j)) ι → A) h (fun i ↦ i.elim0) j
  | k + 1, h, j => Fin.lastCases (motive := fun j : Fin (k + 2) ↦
      LatticeLink (ι → ZMod (towerSize L N j)) ι → A) h
      (fun i ↦ levelLinearAverageC k (linearAverageC L (towerSize L N k) h) i) j

@[simp]
theorem levelLinearAverageC_last (k : ℕ) (h : LatticeLink (ι → ZMod (towerSize L N k)) ι → A) :
    levelLinearAverageC A L N k h (Fin.last k) = h := by
  cases k <;> simp only [levelLinearAverageC, Fin.lastCases_last]

theorem levelLinearAverageC_succ_castSucc (k : ℕ)
    (h : LatticeLink (ι → ZMod (towerSize L N (k + 1))) ι → A) (i : Fin (k + 1)) :
    levelLinearAverageC A L N (k + 1) h i.castSucc =
      levelLinearAverageC A L N k (linearAverageC L (towerSize L N k) h) i := by
  simp only [levelLinearAverageC, Fin.lastCases_castSucc]

/-- **The coarsest level is `Q^k`.** -/
theorem levelLinearAverageC_zero (k : ℕ) (h : LatticeLink (ι → ZMod (towerSize L N k)) ι → A) :
    levelLinearAverageC A L N k h 0 = iterLinearAverageC A L N k h := by
  induction k with
  | zero => exact levelLinearAverageC_last 0 h
  | succ k ih => exact (levelLinearAverageC_succ_castSucc k h 0).trans (ih _)

/-- **The linearised averages are the derivative of the averages** `levelLogC` at the flat
field. -/
theorem fderiv_levelLogC_zero_apply [NeZero L] [NeZero N] (k : ℕ) (j : Fin (k + 1))
    (h : LatticeLink (ι → ZMod (towerSize L N k)) ι → A) :
    fderiv ℂ (fun Z : LatticeLink (ι → ZMod (towerSize L N k)) ι → A ↦ levelLogC A L N k Z j) 0
      h = levelLinearAverageC A L N k h j := by
  induction k with
  | zero =>
    induction j using Fin.lastCases with
    | last =>
      simp only [levelLogC_last, levelLinearAverageC_last, fderiv_fun_id,
        ContinuousLinearMap.id_apply]
    | cast i => exact i.elim0
  | succ k ih =>
    induction j using Fin.lastCases with
    | last =>
      simp only [levelLogC_last, levelLinearAverageC_last, fderiv_fun_id,
        ContinuousLinearMap.id_apply]
    | cast i =>
      simp only [levelLogC_succ_castSucc, levelLinearAverageC_succ_castSucc]
      exact (fderiv_comp_coarseLogC_zero_apply (L := L) (M := towerSize L N k)
        (g := fun W ↦ levelLogC A L N k W i)
        (analyticAt_levelLogC_zero k i).differentiableAt h).trans (ih i _)

/-- **The derivative of the constraint family of a structure** at the flat field: the linearised
averages on its retained bonds. -/
theorem fderiv_structureLogC_zero_apply [NeZero L] [NeZero N] (k : ℕ)
    (R : (j : Fin (k + 1)) → Finset (LatticeLink (ι → ZMod (towerSize L N j)) ι))
    (h : LatticeLink (ι → ZMod (towerSize L N k)) ι → A) :
    fderiv ℂ (structureLogC A L N k R) 0 h =
      fun j (b : R j) ↦ levelLinearAverageC A L N k h j b := by
  funext j b
  have hd := (analyticAt_structureLogC_zero (A := A) (L := L) (N := N) k R).differentiableAt
  have hS := hasFDerivAt_pi'.1 (hasFDerivAt_pi'.1 hd.hasFDerivAt j) b
  have hL := hasFDerivAt_pi'.1 (analyticAt_levelLogC_zero (A := A) (L := L) (N := N) k
    j).differentiableAt.hasFDerivAt (b : LatticeLink (ι → ZMod (towerSize L N j)) ι)
  rw [← fderiv_levelLogC_zero_apply]
  exact congrArg (fun T ↦ T h) (hS.unique hL)

theorem levelLinearAverageC_sub [NeZero L] [NeZero N] (k : ℕ)
    (h h' : LatticeLink (ι → ZMod (towerSize L N k)) ι → A) (j : Fin (k + 1)) :
    levelLinearAverageC A L N k (h - h') j =
      levelLinearAverageC A L N k h j - levelLinearAverageC A L N k h' j := by
  simp only [← fderiv_levelLogC_zero_apply, map_sub]

theorem levelLinearAverageC_sum [NeZero L] [NeZero N] (k : ℕ) {α : Type*} (s : Finset α)
    (h : α → LatticeLink (ι → ZMod (towerSize L N k)) ι → A) (j : Fin (k + 1)) :
    levelLinearAverageC A L N k (∑ a ∈ s, h a) j =
      ∑ a ∈ s, levelLinearAverageC A L N k (h a) j := by
  simp only [← fderiv_levelLogC_zero_apply, map_sum]

theorem levelLinearAverageC_zero_apply [NeZero L] [NeZero N] (k : ℕ) (j : Fin (k + 1)) :
    levelLinearAverageC A L N k (0 : LatticeLink (ι → ZMod (towerSize L N k)) ι → A) j = 0 := by
  simp only [← fderiv_levelLogC_zero_apply, map_zero]

/-- **Nesting of the linearised averages along the tower**: each level is the one-step linearised
average of the next finer one. -/
theorem levelLinearAverageC_castSucc (k : ℕ) (h : LatticeLink (ι → ZMod (towerSize L N k)) ι → A)
    (j : Fin k) :
    levelLinearAverageC A L N k h j.castSucc =
      linearAverageC L (towerSize L N j) (levelLinearAverageC A L N k h j.succ) := by
  induction k with
  | zero => exact j.elim0
  | succ k ih =>
    refine Fin.lastCases ?_ (fun i ↦ ?_) j
    · have e₁ : levelLinearAverageC A L N (k + 1) h (Fin.last k).castSucc =
          linearAverageC L (towerSize L N k) h :=
        (levelLinearAverageC_succ_castSucc k h (Fin.last k)).trans (levelLinearAverageC_last k _)
      have e₂ : levelLinearAverageC A L N (k + 1) h (Fin.last k).succ = h :=
        levelLinearAverageC_last (k + 1) h
      exact e₁.trans (congrArg (linearAverageC L (towerSize L N k)) e₂.symm)
    · have e₁ := levelLinearAverageC_succ_castSucc k h i.castSucc
      have e₂ := levelLinearAverageC_succ_castSucc k h i.succ
      exact e₁.trans ((ih _ i).trans (congrArg (linearAverageC L (towerSize L N i)) e₂.symm))

/-! ### The face fields from every level -/

variable (A L N) in
/-- **The face field from the level `j`** to the finest level `k` of the tower: the face fields
`faceFieldC` of the `k - j` blockings composed, a right inverse of `Q^{k-j}` at the level `j`
(`levelLinearAverageC_levelFaceFieldC`). -/
noncomputable def levelFaceFieldC :
    (k : ℕ) → (j : Fin (k + 1)) → (LatticeLink (ι → ZMod (towerSize L N j)) ι → A) →
      LatticeLink (ι → ZMod (towerSize L N k)) ι → A
  | 0, j => Fin.lastCases (motive := fun j : Fin 1 ↦
      (LatticeLink (ι → ZMod (towerSize L N j)) ι → A) →
        LatticeLink (ι → ZMod (towerSize L N 0)) ι → A) (fun B ↦ B) (fun i ↦ i.elim0) j
  | k + 1, j => Fin.lastCases (motive := fun j : Fin (k + 2) ↦
      (LatticeLink (ι → ZMod (towerSize L N j)) ι → A) →
        LatticeLink (ι → ZMod (towerSize L N (k + 1))) ι → A) (fun B ↦ B)
      (fun i B ↦ faceFieldC L (towerSize L N k) (levelFaceFieldC k i B)) j

omit [Fintype ι] [LinearOrder ι] in
@[simp]
theorem levelFaceFieldC_last (k : ℕ) (B : LatticeLink (ι → ZMod (towerSize L N k)) ι → A) :
    levelFaceFieldC A L N k (Fin.last k) B = B := by
  cases k with
  | zero => simp only [levelFaceFieldC, Fin.lastCases_last]
  | succ k =>
    exact congrFun (Fin.lastCases_last (motive := fun j : Fin (k + 2) ↦
      (LatticeLink (ι → ZMod (towerSize L N j)) ι → A) →
        LatticeLink (ι → ZMod (towerSize L N (k + 1))) ι → A) (last := fun B ↦ B)
      (cast := fun i B ↦ faceFieldC L (towerSize L N k) (levelFaceFieldC A L N k i B))) B

omit [Fintype ι] [LinearOrder ι] in
theorem levelFaceFieldC_succ_castSucc (k : ℕ) (i : Fin (k + 1))
    (B : LatticeLink (ι → ZMod (towerSize L N i)) ι → A) :
    levelFaceFieldC A L N (k + 1) i.castSucc B =
      faceFieldC L (towerSize L N k) (levelFaceFieldC A L N k i B) :=
  congrFun (Fin.lastCases_castSucc (motive := fun j : Fin (k + 2) ↦
      (LatticeLink (ι → ZMod (towerSize L N j)) ι → A) →
        LatticeLink (ι → ZMod (towerSize L N (k + 1))) ι → A) (last := fun B ↦ B)
      (cast := fun i B ↦ faceFieldC L (towerSize L N k) (levelFaceFieldC A L N k i B)) i) B

omit [Fintype ι] [LinearOrder ι] in
/-- **From the coarsest level the face field is `iterFaceFieldC`.** -/
theorem levelFaceFieldC_zero (k : ℕ) (B : LatticeLink (ι → ZMod N) ι → A) :
    levelFaceFieldC A L N k 0 B = iterFaceFieldC A L N k B := by
  induction k with
  | zero => exact levelFaceFieldC_last 0 B
  | succ k ih => exact (levelFaceFieldC_succ_castSucc k 0 B).trans (congrArg _ ih)

/-- **The face field from the level `j` is a right inverse at that level**,
`Q^{k-j} (face^{k-j} B) = B`. -/
theorem levelLinearAverageC_levelFaceFieldC [NeZero L] [NeZero N] (k : ℕ) (j : Fin (k + 1))
    (B : LatticeLink (ι → ZMod (towerSize L N j)) ι → A) :
    levelLinearAverageC A L N k (levelFaceFieldC A L N k j B) j = B := by
  induction k with
  | zero =>
    induction j using Fin.lastCases with
    | last => simp only [levelFaceFieldC_last, levelLinearAverageC_last]
    | cast i => exact i.elim0
  | succ k ih =>
    induction j using Fin.lastCases with
    | last => simp only [levelFaceFieldC_last, levelLinearAverageC_last]
    | cast i =>
      rw [levelLinearAverageC_succ_castSucc, levelFaceFieldC_succ_castSucc,
        linearAverageC_faceFieldC, ih]

omit [Fintype ι] [LinearOrder ι] in
theorem levelFaceFieldC_sub (k : ℕ) (j : Fin (k + 1))
    (B B' : LatticeLink (ι → ZMod (towerSize L N j)) ι → A) :
    levelFaceFieldC A L N k j (B - B') =
      levelFaceFieldC A L N k j B - levelFaceFieldC A L N k j B' := by
  induction k with
  | zero =>
    induction j using Fin.lastCases with
    | last => simp only [levelFaceFieldC_last]
    | cast i => exact i.elim0
  | succ k ih =>
    induction j using Fin.lastCases with
    | last => simp only [levelFaceFieldC_last]
    | cast i =>
      have key (C C' : LatticeLink (ι → ZMod (towerSize L N k)) ι → A) :
          faceFieldC L (towerSize L N k) (C - C') =
            faceFieldC L (towerSize L N k) C - faceFieldC L (towerSize L N k) C' := by
        funext l
        simp only [faceFieldC, Pi.sub_apply]
        split_ifs <;> simp
      rw [levelFaceFieldC_succ_castSucc, levelFaceFieldC_succ_castSucc,
        levelFaceFieldC_succ_castSucc, ih]
      exact key _ _

omit [Fintype ι] [LinearOrder ι] in
theorem levelFaceFieldC_add (k : ℕ) (j : Fin (k + 1))
    (B B' : LatticeLink (ι → ZMod (towerSize L N j)) ι → A) :
    levelFaceFieldC A L N k j (B + B') =
      levelFaceFieldC A L N k j B + levelFaceFieldC A L N k j B' := by
  induction k with
  | zero =>
    induction j using Fin.lastCases with
    | last => simp only [levelFaceFieldC_last]
    | cast i => exact i.elim0
  | succ k ih =>
    induction j using Fin.lastCases with
    | last => simp only [levelFaceFieldC_last]
    | cast i =>
      rw [levelFaceFieldC_succ_castSucc, levelFaceFieldC_succ_castSucc,
        levelFaceFieldC_succ_castSucc, ih]
      exact faceFieldC_add _ _

omit [Fintype ι] [LinearOrder ι] in
theorem levelFaceFieldC_smul (k : ℕ) (j : Fin (k + 1)) (a : ℂ)
    (B : LatticeLink (ι → ZMod (towerSize L N j)) ι → A) :
    levelFaceFieldC A L N k j (a • B) = a • levelFaceFieldC A L N k j B := by
  induction k with
  | zero =>
    induction j using Fin.lastCases with
    | last => simp only [levelFaceFieldC_last]
    | cast i => exact i.elim0
  | succ k ih =>
    induction j using Fin.lastCases with
    | last => simp only [levelFaceFieldC_last]
    | cast i =>
      rw [levelFaceFieldC_succ_castSucc, levelFaceFieldC_succ_castSucc, ih]
      exact faceFieldC_smul _ _

omit [Fintype ι] in
/-- **The support of the face field from the level `j`**: on a fine link `l` it is `0` or `B` on
the link of level `j` of `l`, and then `l` crosses from its block of level `j` to the next one
along its direction. -/
theorem levelFaceFieldC_apply_eq_zero_or [NeZero L] [NeZero N] (k : ℕ) (j : Fin (k + 1))
    (B : LatticeLink (ι → ZMod (towerSize L N j)) ι → A)
    (l : LatticeLink (ι → ZMod (towerSize L N k)) ι) :
    levelFaceFieldC A L N k j B l = 0 ∨
      levelFaceFieldC A L N k j B l = B ⟨towerIndex L N k j l.site, l.dir⟩ ∧
        towerIndex L N k j (l.site + Pi.single l.dir 1) =
          towerIndex L N k j l.site + Pi.single l.dir 1 := by
  induction k with
  | zero =>
    induction j using Fin.lastCases with
    | last =>
      exact Or.inr ⟨by simp only [levelFaceFieldC_last, Fin.val_last, towerIndex_self],
        by simp only [Fin.val_last, towerIndex_self]⟩
    | cast i => exact i.elim0
  | succ k ih =>
    induction j using Fin.lastCases with
    | last =>
      exact Or.inr ⟨by simp only [levelFaceFieldC_last, Fin.val_last, towerIndex_self],
        by simp only [Fin.val_last, towerIndex_self]⟩
    | cast i =>
      rw [levelFaceFieldC_succ_castSucc]
      simp only [faceFieldC]
      split_ifs with hface
      · have hface' {M : ℕ} (x : ι → ZMod (L * M)) (μ : ι)
            (h : torusBlockOffset L M x μ = (L : ℤ) - (L / 2 : ℕ) - 1) : (x μ).val % L = L - 1 := by
          have hL := NeZero.pos L
          simp only [torusBlockOffset] at h
          omega
        have hmod := hface' (M := towerSize L N k) l.site l.dir hface
        have hT (y : ι → ZMod (towerSize L N (k + 1))) :
            towerIndex L N (k + 1) i.castSucc y =
              towerIndex L N k i (torusBlockIndex L (towerSize L N k) y) :=
          towerIndex_succ_eq_towerIndex_torusBlockIndex (Nat.le_of_lt_succ i.2) y
        have hblk := torusBlockIndex_add_single (L := L) (M := towerSize L N k) l.site l.dir
        rw [ite_eq_left hmod] at hblk
        rcases ih i B ⟨torusBlockIndex L (towerSize L N k) l.site, l.dir⟩ with h | ⟨h₁, h₂⟩
        · exact Or.inl h
        · refine Or.inr ⟨?_, ?_⟩
          · rw [h₁, hT]
          · exact (hT _).trans ((congrArg (towerIndex L N k i) hblk).trans
              (h₂.trans (congrArg (· + Pi.single l.dir 1) (hT _).symm)))
      · exact Or.inl rfl

/-- **The face field does not increase the supremum norm** pointwise:
`‖face^{k-j} B (l)‖ ≤ ‖B‖`. -/
theorem norm_levelFaceFieldC_apply_le [NeZero L] [NeZero N] (k : ℕ) (j : Fin (k + 1))
    (B : LatticeLink (ι → ZMod (towerSize L N j)) ι → A)
    (l : LatticeLink (ι → ZMod (towerSize L N k)) ι) :
    ‖levelFaceFieldC A L N k j B l‖ ≤ ‖B‖ := by
  rcases levelFaceFieldC_apply_eq_zero_or k j B l with h | ⟨h, -⟩
  · rw [h, norm_zero]
    exact norm_nonneg _
  · rw [h]
    exact norm_le_pi_norm B _

end Levels

end LatticeGauge
