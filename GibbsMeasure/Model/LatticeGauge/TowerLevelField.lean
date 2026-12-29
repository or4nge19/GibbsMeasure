/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.DomainSequence
public import GibbsMeasure.Model.LatticeGauge.BlockAverage
public import GibbsMeasure.Model.LatticeGauge.Abelian.MeanScaleKernel

/-!
# The averaged fields at every level of the tower

For a unitary gauge field `U` on the finest torus `(ℤ/n_k)^ι` of the tower
(`towerSize L N k`), the **averaged field of level `j`** is the `(k - j)`-fold block average
(CMP 98 (1985), 17, (52)–(53): `Ū^{k-j}`), the double-contour average (0.4) of CMP 109
(`torusBlockAverageMap`) applied once per level (`levelField`): the finest level is the field
(`levelField_last`) and each level is the one-step average of the next (`levelField_castSucc`).
The **restricted gauge transformations** `levelGauge u j` are the restrictions of `u` to the block
centres, level by level; the averaged fields are covariant (`levelField_gaugeTransform`, from
`torusBlockAverageMap_gaugeTransform`).

**Sites of the levels** (`towerIndex`). The block of level `i` of the site of level `i + 1` of a
fine site is its site of level `i` (`torusBlockIndex_towerIndex_succ`), every site of a level is
the site of some fine site (`exists_towerIndex_eq`), and blocking expands fine distances by at
most the side of the blocks: `d(x, y) ≤ L^{k-i} d(x_i, y_i) + d (L^{k-i} - 1)`
(`torusDist_le_pow_mul_torusDist_towerIndex`).
-/

@[expose] public section

open Finset

namespace LatticeGauge

variable {ι A : Type*} [CStarAlgebra A] [Fintype ι] [DecidableEq ι] {L N : ℕ}

/-! ### Averaged fields and restricted gauge transformations -/

section Levels

variable (A L N) in
/-- **The averaged field of every level** of the tower: for `U` on `(ℤ/n_k)^ι` and `j ≤ k`, the
`(k - j)`-fold block average on `(ℤ/n_j)^ι` (`levelField A L N k U (Fin.last k) = U`, and each
level is the one-step average of the next: `levelField_castSucc`). -/
noncomputable def levelField :
    (k : ℕ) → (LatticeLink (ι → ZMod (towerSize L N k)) ι → unitary A) →
      (j : Fin (k + 1)) → LatticeLink (ι → ZMod (towerSize L N j)) ι → unitary A
  | 0, U, j => Fin.lastCases (motive := fun j : Fin 1 ↦
      LatticeLink (ι → ZMod (towerSize L N j)) ι → unitary A) U (fun i ↦ i.elim0) j
  | k + 1, U, j => Fin.lastCases (motive := fun j : Fin (k + 2) ↦
      LatticeLink (ι → ZMod (towerSize L N j)) ι → unitary A) U
      (fun i ↦ levelField k (torusBlockAverageMap L (towerSize L N k) U) i) j

@[simp]
theorem levelField_last (k : ℕ) (U : LatticeLink (ι → ZMod (towerSize L N k)) ι → unitary A) :
    levelField A L N k U (Fin.last k) = U := by
  cases k <;> simp only [levelField, Fin.lastCases_last]

theorem levelField_succ_castSucc (k : ℕ)
    (U : LatticeLink (ι → ZMod (towerSize L N (k + 1))) ι → unitary A) (i : Fin (k + 1)) :
    levelField A L N (k + 1) U i.castSucc =
      levelField A L N k (torusBlockAverageMap L (towerSize L N k) U) i := by
  simp only [levelField, Fin.lastCases_castSucc]

/-- **Nesting of the averaged fields**: each level is the one-step average of the next finer one. -/
theorem levelField_castSucc (k : ℕ) (U : LatticeLink (ι → ZMod (towerSize L N k)) ι → unitary A)
    (j : Fin k) :
    levelField A L N k U j.castSucc =
      torusBlockAverageMap L (towerSize L N j) (levelField A L N k U j.succ) := by
  induction k with
  | zero => exact j.elim0
  | succ k ih =>
    refine Fin.lastCases ?_ (fun i ↦ ?_) j
    · have e₁ : levelField A L N (k + 1) U (Fin.last k).castSucc =
          torusBlockAverageMap L (towerSize L N k) U :=
        (levelField_succ_castSucc k U (Fin.last k)).trans (levelField_last k _)
      have e₂ : levelField A L N (k + 1) U (Fin.last k).succ = U := levelField_last (k + 1) U
      exact e₁.trans (congrArg (torusBlockAverageMap L (towerSize L N k)) e₂.symm)
    · have e₁ := levelField_succ_castSucc k U i.castSucc
      have e₂ := levelField_succ_castSucc k U i.succ
      exact e₁.trans ((ih _ i).trans
        (congrArg (torusBlockAverageMap L (towerSize L N i)) e₂.symm))

variable (A L N) in
/-- **The restricted gauge transformations of every level**: the restriction of `u` to the block
centres, level by level (`levelGauge A L N k u (Fin.last k) = u`, `levelGauge_castSucc`). -/
noncomputable def levelGauge :
    (k : ℕ) → ((ι → ZMod (towerSize L N k)) → unitary A) →
      (j : Fin (k + 1)) → (ι → ZMod (towerSize L N j)) → unitary A
  | 0, u, j => Fin.lastCases (motive := fun j : Fin 1 ↦
      (ι → ZMod (towerSize L N j)) → unitary A) u (fun i ↦ i.elim0) j
  | k + 1, u, j => Fin.lastCases (motive := fun j : Fin (k + 2) ↦
      (ι → ZMod (towerSize L N j)) → unitary A) u
      (fun i ↦ levelGauge k (u ∘ torusBlockCenter L (towerSize L N k)) i) j

omit [Fintype ι] [DecidableEq ι] in
@[simp]
theorem levelGauge_last (k : ℕ) (u : (ι → ZMod (towerSize L N k)) → unitary A) :
    levelGauge A L N k u (Fin.last k) = u := by
  cases k <;> simp only [levelGauge, Fin.lastCases_last]

omit [Fintype ι] [DecidableEq ι] in
theorem levelGauge_succ_castSucc (k : ℕ) (u : (ι → ZMod (towerSize L N (k + 1))) → unitary A)
    (i : Fin (k + 1)) :
    levelGauge A L N (k + 1) u i.castSucc =
      levelGauge A L N k (u ∘ torusBlockCenter L (towerSize L N k)) i := by
  simp only [levelGauge, Fin.lastCases_castSucc]

omit [Fintype ι] [DecidableEq ι] in
/-- Each level of the restricted gauge transformations is the restriction of the next to the
block centres. -/
theorem levelGauge_castSucc (k : ℕ) (u : (ι → ZMod (towerSize L N k)) → unitary A) (j : Fin k) :
    levelGauge A L N k u j.castSucc =
      levelGauge A L N k u j.succ ∘ torusBlockCenter L (towerSize L N j) := by
  induction k with
  | zero => exact j.elim0
  | succ k ih =>
    refine Fin.lastCases ?_ (fun i ↦ ?_) j
    · have e₁ : levelGauge A L N (k + 1) u (Fin.last k).castSucc =
          u ∘ torusBlockCenter L (towerSize L N k) :=
        (levelGauge_succ_castSucc k u (Fin.last k)).trans (levelGauge_last k _)
      have e₂ : levelGauge A L N (k + 1) u (Fin.last k).succ = u := levelGauge_last (k + 1) u
      rw [e₁, e₂]
      rfl
    · have e₁ := levelGauge_succ_castSucc k u i.castSucc
      have e₂ := levelGauge_succ_castSucc k u i.succ
      rw [e₁, ih, ← e₂]
      rfl

variable [NeZero L] [NeZero N]

/-- **Gauge covariance of the averaged fields**: the averaged fields of the transformed field are
the averaged fields transformed by the restricted gauge transformations. -/
theorem levelField_gaugeTransform (k : ℕ) (u : (ι → ZMod (towerSize L N k)) → unitary A)
    (U : LatticeLink (ι → ZMod (towerSize L N k)) ι → unitary A) (j : Fin (k + 1)) :
    levelField A L N k
        (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u U) j =
      gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1))
        (levelGauge A L N k u j) (levelField A L N k U j) := by
  induction k with
  | zero =>
    refine Fin.lastCases ?_ (fun i ↦ i.elim0) j
    simp only [levelField_last, levelGauge_last]
    rfl
  | succ k ih =>
    refine Fin.lastCases ?_ (fun i ↦ ?_) j
    · simp only [levelField_last, levelGauge_last]
      rfl
    · rw [levelField_succ_castSucc, levelField_succ_castSucc, levelGauge_succ_castSucc]
      have h := torusBlockAverageMap_gaugeTransform (L := L) (N := towerSize L N k) u U
      exact (congrArg (fun V ↦ levelField A L N k V i) h).trans (ih _ _ i)

end Levels

/-! ### Sites of the levels -/

section Sites

variable [NeZero L] [NeZero N]

omit [Fintype ι] [DecidableEq ι] in
/-- **The block of the site of level `i + 1` is the site of level `i`.** -/
theorem torusBlockIndex_towerIndex_succ {k i : ℕ} (hik : i + 1 ≤ k)
    (x : ι → ZMod (towerSize L N k)) :
    torusBlockIndex L (towerSize L N i) (towerIndex L N k (i + 1) x) = towerIndex L N k i x := by
  funext μ
  refine (ZMod.val_injective _) ?_
  have h1 : (torusBlockIndex L (towerSize L N i) (towerIndex L N k (i + 1) x) μ).val =
      (towerIndex L N k (i + 1) x μ).val / L :=
    val_torusBlockIndex (L := L) (N := towerSize L N i) _ μ
  rw [h1, val_towerIndex hik, val_towerIndex (by omega), Nat.div_div_eq_div_mul]
  congr 1
  rw [← pow_succ]
  congr 1
  omega

omit [Fintype ι] [DecidableEq ι] in
/-- **Every site of a level is the site of a fine site**: `towerIndex` is onto. -/
theorem exists_towerIndex_eq {k i : ℕ} (hik : i ≤ k) (z : ι → ZMod (towerSize L N i)) :
    ∃ x : ι → ZMod (towerSize L N k), towerIndex L N k i x = z := by
  refine ⟨fun μ ↦ (((z μ).val * L ^ (k - i) : ℕ) : ZMod (towerSize L N k)), ?_⟩
  funext μ
  refine (ZMod.val_injective _) ?_
  have hpos : 0 < L ^ (k - i) := pow_pos (NeZero.pos L) _
  have hlt : (z μ).val * L ^ (k - i) < towerSize L N k := by
    have hz : (z μ).val < L ^ i * N := (z μ).val_lt.trans_eq (towerSize_eq (L := L) (N := N) i)
    calc (z μ).val * L ^ (k - i) < L ^ i * N * L ^ (k - i) :=
          Nat.mul_lt_mul_of_pos_right hz hpos
      _ = L ^ k * N := by
          rw [mul_comm (L ^ i) N, mul_assoc, ← pow_add, Nat.add_sub_cancel' hik, mul_comm]
      _ = towerSize L N k := (towerSize_eq (L := L) (N := N) k).symm
  rw [val_towerIndex hik, ZMod.val_natCast_of_lt hlt, Nat.mul_div_cancel _ hpos]

omit [DecidableEq ι] in
theorem torusDist_towerIndex_succ_le {k i : ℕ} (hik : i + 1 ≤ k)
    (x y : ι → ZMod (towerSize L N k)) :
    torusDist (towerIndex L N k (i + 1) x) (towerIndex L N k (i + 1) y) ≤
      L * torusDist (towerIndex L N k i x) (towerIndex L N k i y) +
        Fintype.card ι * ((L : ℝ) - 1) := by
  have h := Abelian.torusDist_le_mul_torusDist_torusBlockIndex (n := L) (N := towerSize L N i)
    (towerIndex L N k (i + 1) x) (towerIndex L N k (i + 1) y)
  rwa [torusBlockIndex_towerIndex_succ hik, torusBlockIndex_towerIndex_succ hik] at h

omit [DecidableEq ι] in
/-- **Blocking expands fine distances by at most the side of the blocks**:
`d(x, y) ≤ L^{k-i} d(x_i, y_i) + d (L^{k-i} - 1)`. -/
theorem torusDist_le_pow_mul_torusDist_towerIndex {k i : ℕ} (hik : i ≤ k)
    (x y : ι → ZMod (towerSize L N k)) :
    torusDist x y ≤ (L : ℝ) ^ (k - i) * torusDist (towerIndex L N k i x) (towerIndex L N k i y) +
      Fintype.card ι * ((L : ℝ) ^ (k - i) - 1) := by
  have key : ∀ m i, i + m = k → torusDist x y ≤
      (L : ℝ) ^ m * torusDist (towerIndex L N k i x) (towerIndex L N k i y) +
        Fintype.card ι * ((L : ℝ) ^ m - 1) := by
    intro m
    induction m with
    | zero =>
      intro i hi
      subst hi
      simp
    | succ m ih =>
      intro i hi
      have h1 := ih (i + 1) (by omega)
      have h2 := torusDist_towerIndex_succ_le (L := L) (N := N) (i := i) (by omega) x y
      have hL : (0 : ℝ) ≤ (L : ℝ) ^ m := by positivity
      calc torusDist x y
          ≤ (L : ℝ) ^ m * torusDist (towerIndex L N k (i + 1) x) (towerIndex L N k (i + 1) y) +
            Fintype.card ι * ((L : ℝ) ^ m - 1) := h1
        _ ≤ (L : ℝ) ^ m * (L * torusDist (towerIndex L N k i x) (towerIndex L N k i y) +
              Fintype.card ι * ((L : ℝ) - 1)) + Fintype.card ι * ((L : ℝ) ^ m - 1) := by gcongr
        _ = (L : ℝ) ^ (m + 1) * torusDist (towerIndex L N k i x) (towerIndex L N k i y) +
            Fintype.card ι * ((L : ℝ) ^ (m + 1) - 1) := by ring
  exact key (k - i) i (by omega)

end Sites

end LatticeGauge
