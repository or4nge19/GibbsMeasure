/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.SlabChamberHeights
public import GibbsMeasure.Model.AbelianGauge.SliceGaussianDomination

/-!
# The thick slabs of the periods of half-integer cells

Along a coordinate direction of side `K_μ p`, `p = 2L + 3`, the time steps are grouped into
`3 K_μ` thick slabs, three per period of `p` steps: a slab of `L + 1` steps (the cell
`κ_μ = 2i + 1`), the link step of one step crossing the link plane, and a slab of `L + 1` steps
(the cell `κ_μ = 2i`), counted from the top (`halfPeriodHeight`). This file computes the first
step of every thick slab (`blockStart_thickLen_halfPeriodHeight`), the total number of steps
(`sum_halfPeriodHeight_add_one`), and the times of the slabs for the decreasing enumeration
`i ↦ -1 - i` of the times (`halfPeriodTimes`, `slabTimeSigma_halfPeriodTimes`): the slab `J` starts
at the time `-1 - (blockStart J + L_J)`.

## References

* [VT] *Volume transfer and component cumulants for lattice QED in three dimensions*
  (`VTM1.tex`), §3.1, `eq:transfer-fold-trace`.
-/

@[expose] public section

open Finset

namespace AbelianGauge

variable (L : ℕ)

/-- **The heights of the thick slabs of the periods**: `L` (`L + 1` steps) for the cells and `0`
(one step) for the link step, `J ↦ L, 0, L` periodically. -/
def halfPeriodHeight (J : ℕ) : ℕ := if J % 3 = 1 then 0 else L

/-- **The first step of a thick slab of the periods**: `(J / 3) p + 0, L + 1, L + 2` for
`J % 3 = 0, 1, 2`, `p = 2L + 3`. -/
theorem blockStart_thickLen_halfPeriodHeight {K : ℕ} {J : ℕ} (hJ : J ≤ K + 2) :
    blockStart (thickLen fun J' : Fin (K + 2) ↦ halfPeriodHeight L J') J =
      J / 3 * (2 * L + 3) + (if J % 3 = 0 then 0 else if J % 3 = 1 then L + 1 else L + 2) := by
  induction J with
  | zero => simp
  | succ j ih =>
    rw [blockStart_succ, ih (by omega), thickLen, dif_pos (show j < K + 2 by omega),
      halfPeriodHeight, Fin.val_mk]
    rcases (by omega : j % 3 = 0 ∨ j % 3 = 1 ∨ j % 3 = 2) with h | h | h
    · have h1 : (j + 1) / 3 = j / 3 := by omega
      have h2 : (j + 1) % 3 = 1 := by omega
      simp only [h, h1, h2]
      norm_num
    · have h1 : (j + 1) / 3 = j / 3 := by omega
      have h2 : (j + 1) % 3 = 2 := by omega
      simp only [h, h1, h2]
      norm_num
      ring
    · have h1 : (j + 1) / 3 = j / 3 + 1 := by omega
      have h2 : (j + 1) % 3 = 0 := by omega
      simp only [h, h1, h2]
      norm_num
      ring

/-- **The total number of steps of `K_μ` periods** is `K_μ p`. -/
theorem sum_halfPeriodHeight_add_one {K Kμ : ℕ} (hK : K + 2 = 3 * Kμ) :
    ∑ J : Fin (K + 2), (halfPeriodHeight L J + 1) = Kμ * (2 * L + 3) := by
  rw [sum_eq_blockStart_thickLen, blockStart_thickLen_halfPeriodHeight L le_rfl, hK]
  simp only [Nat.mul_mod_right, if_true, add_zero]
  rw [Nat.mul_div_cancel_left _ (by norm_num)]

variable {N : ℕ} [NeZero N]

/-- **The decreasing enumeration of the times starting at `-1`**: `i ↦ -1 - i`. -/
def halfPeriodTimes : Fin N ≃ ZMod N :=
  (decreasingEquiv N).trans (Equiv.addRight (-1))

theorem halfPeriodTimes_apply (i : Fin N) : halfPeriodTimes i = -((i : ℕ) : ZMod N) - 1 := by
  have h : ZMod.finEquiv N i = ((i : ℕ) : ZMod N) := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (NeZero.ne N)
    exact (ZMod.natCast_zmod_val (n := m + 1) i).symm
  simp only [halfPeriodTimes, decreasingEquiv, Equiv.trans_apply, RingEquiv.toEquiv_eq_coe,
    RingEquiv.coe_toEquiv, Equiv.neg_apply, Equiv.coe_addRight, h, sub_eq_add_neg]

theorem halfPeriodTimes_finRotate (i : Fin N) :
    halfPeriodTimes (finRotate N i) + 1 = halfPeriodTimes i := by
  have h := decreasingEquiv_finRotate N i
  simp only [halfPeriodTimes, Equiv.trans_apply, Equiv.coe_addRight]
  rw [← h]
  ring

/-- The decreasing enumeration of the times on `Fin (k + 2)`, `k + 2 = N`. -/
def halfPeriodTimesOf {k : ℕ} (hk : k + 2 = N) : Fin (k + 2) ≃ ZMod N :=
  (finCongr hk).trans halfPeriodTimes

theorem halfPeriodTimesOf_apply {k : ℕ} (hk : k + 2 = N) (i : Fin (k + 2)) :
    halfPeriodTimesOf hk i = -((i : ℕ) : ZMod N) - 1 := by
  rw [halfPeriodTimesOf, Equiv.trans_apply, halfPeriodTimes_apply, finCongr_apply,
    Fin.val_cast]

theorem halfPeriodTimesOf_finRotate {k : ℕ} (hk : k + 2 = N) (i : Fin (k + 2)) :
    halfPeriodTimesOf hk (finRotate (k + 2) i) + 1 = halfPeriodTimesOf hk i := by
  subst hk
  exact halfPeriodTimes_finRotate i

variable {L}

omit [NeZero N] in
/-- **The steps of a thick slab go up by one** from its first step. -/
theorem thickTimesSigma_eq_add {K k : ℕ} {Lh : Fin (K + 2) → ℕ} (hk : k + 2 = ∑ J, (Lh J + 1))
    {e : Fin (k + 2) ≃ ZMod N} (he : ∀ i, e (finRotate (k + 2) i) + 1 = e i) (J : Fin (K + 2))
    (l : Fin (Lh J + 1)) :
    thickTimesSigma hk e ⟨J, l⟩ = thickTimesSigma hk e ⟨J, 0⟩ + ((l : ℕ) : ZMod N) := by
  induction l using Fin.induction with
  | zero => simp
  | succ l ih =>
    rw [← thickTimesSigma_castSucc_add hk he, ih, Fin.val_castSucc, Fin.val_succ, Nat.cast_succ,
      add_assoc]

omit [NeZero N] in
/-- **The times of a thick slab**: the slice `l` of the thick slab `J` is at the time of its first
step plus `l`. -/
theorem slabTimeSigma_eq_add {K k : ℕ} {Lh : Fin (K + 2) → ℕ} (hk : k + 2 = ∑ J, (Lh J + 1))
    {e : Fin (k + 2) ≃ ZMod N} (he : ∀ i, e (finRotate (k + 2) i) + 1 = e i) (J : Fin (K + 2))
    (l : Fin (Lh J + 2)) :
    slabTimeSigma (1 : ZMod N) (thickTimesSigma hk e) J l =
      thickTimesSigma hk e ⟨J, 0⟩ + ((l : ℕ) : ZMod N) := by
  induction l using Fin.lastCases with
  | last =>
    rw [slabTimeSigma, Fin.snoc_last, thickTimesSigma_eq_add hk he, Fin.val_last, Fin.val_last,
      Nat.cast_succ, add_assoc]
  | cast l =>
    rw [slabTimeSigma_castSucc, thickTimesSigma_eq_add hk he, Fin.val_castSucc]

/-- **The first step of a thick slab** for the decreasing enumeration of the times:
`-1 - (blockStart J + L_J)`. -/
theorem thickTimesSigma_halfPeriodTimesOf_zero {K k : ℕ} {Lh : Fin (K + 2) → ℕ}
    (hk : k + 2 = ∑ J, (Lh J + 1)) (hkN : k + 2 = N) (J : Fin (K + 2)) :
    thickTimesSigma hk (halfPeriodTimesOf hkN) ⟨J, 0⟩ =
      -((blockStart (thickLen Lh) J + Lh J : ℕ) : ZMod N) - 1 := by
  rw [thickTimesSigma_apply, halfPeriodTimesOf_apply, val_thickSlabSigma, Fin.rev_zero,
    Fin.val_last]

end AbelianGauge
