/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.BackgroundField.TowerLinearTelescope

/-!
# The root-to-line gauge transfer at the linearised `k`-step constraint, every C⋆-algebra

The linearised `k`-step constraint of the carrier (`iterLinearAverageC A L N k`, the derivative at
`0` of `-i log` of the `k`-fold root average (0.4) of T. Bałaban, CMP 109 (1987), 249,
`fderiv_iterCoarseLogC_zero_apply`) acts on fields with values in a C⋆-algebra `A` (for `SU(n)`,
the traceless Hermitian matrices in `A = Matrix n n ℂ`). In every real coordinate it is the abelian
`k`-fold root average (`map_iterLinearAverageC`, `towerAverage_eq_iterBlockAverage`), which the
gauge transfer `T = 1 + ∇ E P` of `Abelian.iterContourTransfer` turns into the straight-line
average of side `L^k` of CMP 95 (1984), (1.11), (1.18)
(`Abelian.iterBlockAveragePow_iterContourTransfer`, odd `L`, CMP 109 (0.1)–(0.3)). The real matrix
of `T`, acting coordinatewise (`matrixAct`), does the same for `A`-valued fields:

* `iterLinearAverageC_matrixAct_iterContourTransfer`: **`Q^k (T h) = Q_line h`** for every
  `A`-valued field `h` of the finest torus `(ℤ/towerSize L N k)^ι` (read on `(ℤ/L^k N)^ι` through
  `towerSize_eq`).
* `norm_matrixAct_iterContourTransfer_apply_le`: **`T` keeps a coarse decay** of fields with values
  in a normed space, uniformly in `k`, with the constant of the real fields
  (`Abelian.abs_iterContourTransfer_apply_le`).
-/

@[expose] public section

open Finset Matrix

namespace LatticeGauge

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {L N : ℕ} [NeZero L] [NeZero N]

/-- **The root-to-line transfer at the linearised `k`-step constraint, for every C⋆-algebra**: for
odd `L` and every field `h` on the links of the finest torus with values in a C⋆-algebra `A`, the
linearised `k`-step root average (`iterLinearAverageC`, CMP 109 (0.4) iterated) of the transferred
field `T h` is the straight-line average of side `L^k` of `h` (CMP 95 (1.11)), `T` the real
matrix of the gauge transfer `Abelian.iterContourTransfer` acting coordinatewise, both read on
`(ℤ/towerSize L N k)^ι` through `towerSize_eq`. -/
theorem iterLinearAverageC_matrixAct_iterContourTransfer {A : Type*} [CStarAlgebra A]
    (hLo : Odd L) (k : ℕ) (h : LatticeLink (ι → ZMod (towerSize L N k)) ι → A) :
    iterLinearAverageC A L N k (matrixAct (LinearMap.toMatrix'
        ((Abelian.linkTransport (ι := ι) (towerSize_eq (L := L) (N := N) k).symm).toLinearMap ∘ₗ
          Abelian.iterContourTransfer L N k ∘ₗ
            (Abelian.linkTransport (ι := ι) (towerSize_eq (L := L) (N := N) k)).toLinearMap)) h) =
      matrixAct (LinearMap.toMatrix' (Abelian.torusLineAverage (ι := ι) (L ^ k) N ∘ₗ
        (Abelian.linkTransport (ι := ι) (towerSize_eq (L := L) (N := N) k)).toLinearMap)) h := by
  funext c
  refine sub_eq_zero.1 (SeparatingDual.eq_zero_of_forall_dual_eq_zero (R := ℝ) fun φ ↦ ?_)
  rw [map_sub, sub_eq_zero, map_iterLinearAverageC φ k _ c, towerAverage_eq_iterBlockAverage]
  have h1 := map_matrixAct φ.toLinearMap (LinearMap.toMatrix'
    ((Abelian.linkTransport (ι := ι) (towerSize_eq (L := L) (N := N) k).symm).toLinearMap ∘ₗ
      Abelian.iterContourTransfer L N k ∘ₗ
        (Abelian.linkTransport (ι := ι) (towerSize_eq (L := L) (N := N) k)).toLinearMap)) h
  have h2 := congrFun (map_matrixAct φ.toLinearMap (LinearMap.toMatrix'
    (Abelian.torusLineAverage (ι := ι) (L ^ k) N ∘ₗ
      (Abelian.linkTransport (ι := ι) (towerSize_eq (L := L) (N := N) k)).toLinearMap)) h) c
  simp only [ContinuousLinearMap.coe_coe] at h1 h2
  rw [h1, h2, matrixAct_eq_mulVec, matrixAct_eq_mulVec, LinearMap.toMatrix'_mulVec,
    LinearMap.toMatrix'_mulVec]
  exact congrFun (Abelian.iterBlockAveragePow_iterContourTransfer hLo k _) c

/-- info:
'LatticeGauge.iterLinearAverageC_matrixAct_iterContourTransfer'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms iterLinearAverageC_matrixAct_iterContourTransfer

/-- **The transfer of `k` steps keeps a coarse decay, for fields with values in a normed space**
(for `SU(n)`: the Lie-algebra-valued fields), uniformly in `k`: if
`‖h(l)‖ ≤ C e^{-δ d(⌊l⌋, w)}`, then
`‖(T h)(l)‖ ≤ C (1 + 8 d e^{(3d+2) δ} (e^{(d+1) δ} + 1)) e^{-δ d(⌊l⌋, w)}`, `T` the real matrix of
`Abelian.iterContourTransfer` acting coordinatewise; the constant is that of the real fields
(`Abelian.abs_iterContourTransfer_apply_le`), read through every continuous functional. -/
theorem norm_matrixAct_iterContourTransfer_apply_le {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (hL : 2 ≤ L) (hLo : Odd L) (k : ℕ)
    {h : LatticeLink (ι → ZMod (L ^ k * N)) ι → E} {C δ : ℝ} (hC : 0 ≤ C) (hδ : 0 ≤ δ)
    (w : ι → ZMod N)
    (hh : ∀ l, ‖h l‖ ≤ C * Real.exp (-(δ * torusDist (Abelian.linkBlock (L ^ k) N l) w)))
    (l : LatticeLink (ι → ZMod (L ^ k * N)) ι) :
    ‖matrixAct (LinearMap.toMatrix' (Abelian.iterContourTransfer (ι := ι) L N k)) h l‖ ≤
      C * (1 + 8 * Fintype.card ι * Real.exp (δ * (3 * Fintype.card ι + 2)) *
        (Real.exp (δ * (Fintype.card ι + 1)) + 1)) *
        Real.exp (-(δ * torusDist (Abelian.linkBlock (L ^ k) N l) w)) := by
  refine NormedSpace.norm_le_dual_bound ℝ _ (by positivity) fun φ ↦ ?_
  have h1 := congrFun (map_matrixAct φ.toLinearMap
    (LinearMap.toMatrix' (Abelian.iterContourTransfer (ι := ι) L N k)) h) l
  simp only [ContinuousLinearMap.coe_coe] at h1
  rw [h1, matrixAct_eq_mulVec, LinearMap.toMatrix'_mulVec, Real.norm_eq_abs]
  have hφ : ∀ l', |φ (h l')| ≤
      ‖φ‖ * C * Real.exp (-(δ * torusDist (Abelian.linkBlock (L ^ k) N l') w)) := fun l' ↦ by
    have h2 := φ.le_opNorm (h l')
    rw [Real.norm_eq_abs] at h2
    refine h2.trans (le_of_le_of_eq (mul_le_mul_of_nonneg_left (hh l') (norm_nonneg φ)) ?_)
    ring
  have h3 := Abelian.abs_iterContourTransfer_apply_le hL hLo k (u := fun l' ↦ φ (h l'))
    (C := ‖φ‖ * C) (by positivity) hδ w hφ l
  refine h3.trans (le_of_eq ?_)
  ring

/-- info:
'LatticeGauge.norm_matrixAct_iterContourTransfer_apply_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms norm_matrixAct_iterContourTransfer_apply_le

end LatticeGauge
