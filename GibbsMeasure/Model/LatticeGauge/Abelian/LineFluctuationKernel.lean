/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.Abelian.LineFluctuationSchur
public import GibbsMeasure.Model.LatticeGauge.Abelian.LineTowerFluctuationDecay
public import GibbsMeasure.Model.LatticeGauge.Abelian.LineSliceSymmetry

/-! # The physical Landau fluctuation kernel at the tower mesh

The kernel and the supremum `κ₁` retain the API of the staged QED construction port
(`lgt` commit `dfd7d168`). The physical mesh at level `k` is `L⁻ᵏ`. The row index is
transported to the iterated tower side, where the minimizer agrees with the k-step
Landau minimizer. -/

@[expose] public section

noncomputable section

open Finset Matrix
open scoped ENNReal

namespace LatticeGauge.Abelian

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {L N : ℕ} [NeZero L] [NeZero N]

variable (ι L N) in
/-- The photon fluctuation kernel at mesh `L⁻ᵏ`, on bonds of the iterated tower. -/
def lineFluctuationKernel (k : ℕ) {κ : Type*} [Fintype κ]
    (b : OrthonormalBasis κ ℝ (blockAxialKernel ι L)) :
    Matrix (LatticeLink (ι → ZMod (towerSize L (L * N) k)) ι)
      ((ι → ZMod N) × κ ⊕ NoncentralFace ι L N) ℝ :=
  fun l ↦ landauFluctuationKernel (L ^ k) L N k b (linkCast (towerSize_eq k) l)

/-- The mesh specialization is exactly the physical `L^k H_k C C_k^(1/2) E` matrix
written with the k-step minimizer. -/
theorem lineFluctuationKernel_eq_iterated (k : ℕ) {κ : Type*} [Fintype κ]
    (b : OrthonormalBasis κ ℝ (blockAxialKernel ι L)) :
    lineFluctuationKernel ι L N k b =
      ((L : ℝ) ^ k) • ((lineLandauMinimizer L (L * N) k).toMatrix' *
        (sliceCoordinate ι L N * sliceCovarianceRoot ι L N k * sliceBasis N b)) := by
  let G := sliceCoordinate ι L N * sliceCovarianceRoot ι L N k * sliceBasis N b
  let H := lineLandauMinimizer (ι := ι) (L ^ k) (L * N) 1
  let Hk := lineLandauMinimizer (ι := ι) L (L * N) k
  funext l u
  have h (y : LatticeLink (ι → ZMod (L * N)) ι → ℝ) :
      Hk y l = H y (linkCast (towerSize_eq k) l) := by
    exact lineLandauMinimizer_apply_eq k y l.site l.dir
  unfold lineFluctuationKernel landauFluctuationKernel
  rw [Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_assoc H.toMatrix', Nat.cast_pow]
  apply congrArg ((L : ℝ) ^ k * ·)
  change (H.toMatrix' *ᵥ G.col u) (linkCast (towerSize_eq k) l) = (Hk.toMatrix' *ᵥ G.col u) l
  rw [LinearMap.toMatrix'_mulVec, LinearMap.toMatrix'_mulVec, h]

variable (ι L) in
/-- The row-sum supremum `κ₁` on unit sides `L M (2t+13)`, over every level and fine bond. -/
def lineFluctuationRowSup (M : ℕ) [NeZero M] {κ : Type*} [Fintype κ]
    (b : OrthonormalBasis κ ℝ (blockAxialKernel ι L)) : ℝ≥0∞ :=
  ⨆ (k : ℕ) (t : ℕ),
    haveI : NeZero (M * (2 * t + 13)) := ⟨Nat.mul_ne_zero (NeZero.ne M) (by omega)⟩
    ⨆ l : LatticeLink (ι → ZMod (towerSize L (L * (M * (2 * t + 13))) k)) ι,
      ENNReal.ofReal (∑ u, |lineFluctuationKernel ι L (M * (2 * t + 13)) k b l u|)

/-- Absolute row sums on the tower torus are uniformly bounded. -/
theorem exists_sum_abs_lineFluctuationKernel_le (hL : Odd L) {κ : Type*} [Fintype κ]
    (b : OrthonormalBasis κ ℝ (blockAxialKernel ι L)) :
    ∃ B : ℝ, ∀ (k N : ℕ) [NeZero N] (l : LatticeLink (ι → ZMod (towerSize L (L * N) k)) ι),
      ∑ u, |lineFluctuationKernel ι L N k b l u| ≤ B := by
  obtain ⟨B, C, hB, hC, h⟩ := exists_sum_abs_landau_fluctuation_rows_cols_le (ι := ι) L hL
  exact ⟨B, fun k N _ l ↦ (h (L ^ k) N k b).1 _⟩

/-- The supremum in the extended nonnegative reals is finite. -/
theorem lineFluctuationRowSup_ne_top (hL : Odd L) (M : ℕ) [NeZero M] {κ : Type*} [Fintype κ]
    (b : OrthonormalBasis κ ℝ (blockAxialKernel ι L)) : lineFluctuationRowSup ι L M b ≠ ⊤ := by
  obtain ⟨B, hB⟩ := exists_sum_abs_lineFluctuationKernel_le hL b
  refine ne_top_of_le_ne_top (ENNReal.ofReal_ne_top (r := B)) ?_
  exact iSup_le fun k ↦ iSup_le fun t ↦ iSup_le fun l ↦ ENNReal.ofReal_le_ofReal (hB _ _ _)

/-- The established extended-real `κ₁` is exactly the real row supremum on the source
side class. This identifies its normalization in the exceptional exponent and threshold. -/
theorem lineFluctuationRowSup_toReal_eq_sSup (hL : Odd L) (h3 : 3 ≤ L) (M : ℕ) [NeZero M]
    {κ : Type*} [Fintype κ] (b : OrthonormalBasis κ ℝ (blockAxialKernel (Fin 3) L)) :
    let S := {m : ℕ+ | ∃ t : ℕ, Odd t ∧ 13 ≤ t ∧ (m : ℕ) = M * t}
    (lineFluctuationRowSup (Fin 3) L M b).toReal = sSup (landauRowSums L b S) := by
  intro S
  let N₀ : ℕ+ := ⟨M * 13, Nat.mul_pos (NeZero.pos _) (by decide)⟩
  have hN : N₀ ∈ S := ⟨13, by decide, le_rfl, rfl⟩
  have h2 : 2 ≤ (N₀ : ℕ) := (by decide : 2 ≤ 13).trans (Nat.le_mul_of_pos_left _ (NeZero.pos M))
  obtain ⟨hr, -, hR, -⟩ := isLUB_landauSchurSums_pos L hL h3 b hN h2
  have ht := lineFluctuationRowSup_ne_top hL M b
  apply le_antisymm
  · have hle : lineFluctuationRowSup (Fin 3) L M b ≤
        ENNReal.ofReal (sSup (landauRowSums L b S)) := by
      apply iSup_le; intro k
      apply iSup_le; intro t
      apply iSup_le; intro l
      let m : ℕ+ := ⟨M * (2 * t + 13), Nat.mul_pos (NeZero.pos _) (by omega)⟩
      have hm : m ∈ S := ⟨2 * t + 13, ⟨t + 6, by omega⟩, by omega, rfl⟩
      exact ENNReal.ofReal_le_ofReal (hr.1 ⟨k, m, hm, linkCast (towerSize_eq k) l, rfl⟩)
    simpa only [ENNReal.toReal_ofReal hR.le] using ENNReal.toReal_mono ENNReal.ofReal_ne_top hle
  · apply hr.2
    rintro _ ⟨k, m, ⟨K, ho, h13, hm⟩, l, rfl⟩
    obtain ⟨w, hw⟩ := ho
    let t := w - 6
    have hval : (m : ℕ) = M * (2 * t + 13) := by rw [hm]; congr 1; dsimp [t]; omega
    let m' : ℕ+ := ⟨M * (2 * t + 13), Nat.mul_pos (NeZero.pos _) (by omega)⟩
    revert l
    rw [show m = m' from Subtype.ext hval]
    intro l
    let l' := (linkCast (ι := Fin 3) (towerSize_eq (L := L) (N := L * (m' : ℕ)) k)).symm l
    have hl : ENNReal.ofReal (∑ u, |lineFluctuationKernel (Fin 3) L m' k b l' u|) ≤
        lineFluctuationRowSup (Fin 3) L M b :=
      le_iSup_of_le k (le_iSup_of_le t (le_iSup_of_le l' le_rfl))
    have H := ENNReal.toReal_mono ht hl
    simpa only [ENNReal.toReal_ofReal (sum_nonneg fun _ _ ↦ abs_nonneg _),
      lineFluctuationKernel, l', Equiv.apply_symm_apply] using H

end LatticeGauge.Abelian

/-- info: 'LatticeGauge.Abelian.lineFluctuationKernel'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Abelian.lineFluctuationKernel

/-- info: 'LatticeGauge.Abelian.lineFluctuationKernel_eq_iterated'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Abelian.lineFluctuationKernel_eq_iterated

/-- info: 'LatticeGauge.Abelian.lineFluctuationRowSup'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Abelian.lineFluctuationRowSup

/-- info: 'LatticeGauge.Abelian.exists_sum_abs_lineFluctuationKernel_le'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Abelian.exists_sum_abs_lineFluctuationKernel_le

/-- info: 'LatticeGauge.Abelian.lineFluctuationRowSup_ne_top'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Abelian.lineFluctuationRowSup_ne_top

/-- info: 'LatticeGauge.Abelian.lineFluctuationRowSup_toReal_eq_sSup'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Abelian.lineFluctuationRowSup_toReal_eq_sSup
