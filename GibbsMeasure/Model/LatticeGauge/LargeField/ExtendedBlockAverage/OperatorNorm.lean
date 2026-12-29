/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.ExtendedBlockAverage
public import GibbsMeasure.Mathlib.Analysis.CStarAlgebra.Matrix.Frobenius

/-!
# The small-field set of a coarse bond at a matrix norm; YM3's `S_c(ω)` at the operator norm

The small-field set `S_c(ω)` of a coarse bond `c` reads the plaquette variables `U(∂p)` of the
plaquettes inside the double block of `c` through a matrix norm. [CA] (I:L815–817) uses the
normalised Hilbert–Schmidt norm (`doubleBlockSmallSet`); `YM3/YM3_main.tex` @5d883a6 (YM3) uses
the operator norm (L824 "We use the operator norm for matrices"; `S_c(ω)` L964–973, `ω_M`
(I-3-34)).

* `LatticeGauge.doubleBlockSmallSetOf n L N ν ω c`: the small-field set at the matrix function
  `ν`; [CA]'s set is the instance at the normalised Hilbert–Schmidt norm
  (`doubleBlockSmallSet_eq_doubleBlockSmallSetOf`, `rfl`), YM3's `S_c(ω)` the instance at the
  `L²` operator norm `‖·‖` (scope `Matrix.Norms.L2Operator`).
* Comparison both ways: YM3's set is inside [CA]'s at the same threshold
  (`doubleBlockSmallSetOf_norm_subset`, `|Y|_HS ≤ ‖Y‖`), and [CA]'s set at `ω` is inside YM3's at
  `(card n)^{1/2} ω` (`doubleBlockSmallSet_subset_norm`, `‖Y‖ ≤ (card n)^{1/2} |Y|_HS`).
* Witness: the flat field lies in the set at every `ω > ν 0` (`one_mem_doubleBlockSmallSetOf`).

NOT here (owed, lgt Divergences YM3-SC-NORM): YM3's three-branch real map `𝓜` at `ω_M` on these
sets ((I-3-49)–(I-3-50), with the group mean `Av`) and its agreement with the complex branch
`complexBlockAverage` on `S_c` (L1118–1120, YM3-MEAN-ID (v)).
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

namespace LatticeGauge

variable {ι n : Type*} [Fintype ι] [LinearOrder ι] [Fintype n] [DecidableEq n] {L N : ℕ}

variable (n L N) in
/-- **The small-field set of a coarse bond at a matrix function `ν`**: the fine fields with
`ν(U(∂p) - 1) < ω` for every plaquette `p` of the fine torus with all corners in the double
block of `c` (the union of the blocks of the end points of `c`). At the `L²` operator norm this is
YM3's `S_c(ω)` (YM3 L964–973, operator norm L824; `S_c = S_c(ω_M)`, `ω_M = 1/(200 L²)`,
(I-3-34)); at the normalised Hilbert–Schmidt norm it is [CA]'s `doubleBlockSmallSet`. -/
def doubleBlockSmallSetOf (ν : Matrix n n ℂ → ℝ) (ω : ℝ) (c : LatticeLink (ι → ZMod N) ι) :
    Set (LatticeLink (ι → ZMod (L * N)) ι → Matrix.specialUnitaryGroup n ℂ) :=
  {U | ∀ p : LatticePlaquette (ι → ZMod (L * N)) ι,
    p.corners (Pi.single · 1) ⊆
        {x | torusBlockIndex L N x = c.site ∨ torusBlockIndex L N x = c.target (Pi.single · 1)} →
      ν (((plaquetteHolonomy (Pi.single · 1) U p : Matrix.specialUnitaryGroup n ℂ) :
        Matrix n n ℂ) - 1) < ω}

/-- **[CA]'s small-field set is the set at the normalised Hilbert–Schmidt norm.** -/
theorem doubleBlockSmallSet_eq_doubleBlockSmallSetOf (ω : ℝ) (c : LatticeLink (ι → ZMod N) ι) :
    doubleBlockSmallSet n L N ω c = doubleBlockSmallSetOf n L N
      (fun Y ↦ Real.sqrt (((Fintype.card n : ℂ)⁻¹ * (star Y * Y).trace).re)) ω c :=
  rfl

/-- The small-field set grows with the threshold and shrinks as the matrix function grows. -/
theorem doubleBlockSmallSetOf_mono {ν ν' : Matrix n n ℂ → ℝ} (h : ∀ Y, ν Y ≤ ν' Y) {ω ω' : ℝ}
    (hω : ω' ≤ ω) (c : LatticeLink (ι → ZMod N) ι) :
    doubleBlockSmallSetOf n L N ν' ω' c ⊆ doubleBlockSmallSetOf n L N ν ω c :=
  fun _ hU p hp ↦ (h _).trans_lt ((hU p hp).trans_le hω)

/-- **YM3's `S_c(ω)` is inside [CA]'s at the same threshold**: the normalised Hilbert–Schmidt
norm is at most the operator norm (`Matrix.sqrt_normalized_trace_le_l2_opNorm`). -/
theorem doubleBlockSmallSetOf_norm_subset (ω : ℝ) (c : LatticeLink (ι → ZMod N) ι) :
    doubleBlockSmallSetOf n L N (‖·‖) ω c ⊆ doubleBlockSmallSet n L N ω c :=
  doubleBlockSmallSetOf_mono (fun Y ↦ Matrix.sqrt_normalized_trace_le_l2_opNorm Y) le_rfl c

/-- **[CA]'s `S_c(ω)` is inside YM3's at `(card n)^{1/2} ω`**: the operator norm is at most
`(card n)^{1/2}` times the normalised Hilbert–Schmidt norm
(`Matrix.l2_opNorm_le_sqrt_card_mul_sqrt_normalized_trace`). -/
theorem doubleBlockSmallSet_subset_norm [Nonempty n] (ω : ℝ) (c : LatticeLink (ι → ZMod N) ι) :
    doubleBlockSmallSet n L N ω c ⊆
      doubleBlockSmallSetOf n L N (‖·‖) (Real.sqrt (Fintype.card n) * ω) c :=
  fun _ hU p hp ↦ (Matrix.l2_opNorm_le_sqrt_card_mul_sqrt_normalized_trace _).trans_lt
    (mul_lt_mul_of_pos_left (hU p hp) (Real.sqrt_pos.2 (Nat.cast_pos.2 Fintype.card_pos)))

/-- **Witness: the flat field lies in the small-field set** at every threshold `ω > ν 0`. -/
theorem one_mem_doubleBlockSmallSetOf {ν : Matrix n n ℂ → ℝ} {ω : ℝ} (h0 : ν 0 < ω)
    (c : LatticeLink (ι → ZMod N) ι) :
    (1 : LatticeLink (ι → ZMod (L * N)) ι → Matrix.specialUnitaryGroup n ℂ) ∈
      doubleBlockSmallSetOf n L N ν ω c := by
  intro p _
  simp only [plaquetteHolonomy, squareHolonomy, Pi.one_apply, mul_one, inv_one,
    OneMemClass.coe_one, sub_self]
  exact h0

end LatticeGauge
