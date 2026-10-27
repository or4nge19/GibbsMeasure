/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.Fourier.AddCircleMulti.Aliasing
public import GibbsMeasure.Mathlib.Analysis.Fourier.AddCircleMulti.TwistSum

/-!
# Polynomial quadrature on a torus

This file bounds the error between the Haar integral of a continuous function on a torus and its
average on a shifted finite grid. It is the polynomial counterpart of exponential quadrature.
Decay `‖f̂(c)‖ ≤ M ‖c‖⁻ᵖ` gives an error of order `N⁻ᵖ`, uniformly in the shift.

## Main result

* `UnitAddTorus.norm_inv_card_mul_sum_add_sub_zero_le`: normalized shifted-grid quadrature under
  polynomial Fourier decay.
-/

@[expose] public section

open Complex Real Finset

namespace UnitAddTorus

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] {N : ℕ} [NeZero N]

/-- **Polynomial convergence of shifted-grid quadrature.** Suppose the nonzero Fourier
coefficients satisfy `‖f̂(c)‖ ≤ M ‖c‖⁻ᵖ`, with `p > |ι|`. Then each shifted grid
average
differs from the Haar integral `f̂(0)` by at most
`M N⁻ᵖ ∑_{l ≠ 0} ‖l‖⁻ᵖ`. -/
theorem norm_inv_card_mul_sum_add_sub_zero_le (G : C(UnitAddTorus ι, ℂ)) {M p : ℝ}
    (hp : (Fintype.card ι : ℝ) < p)
    (hG : ∀ c, c ≠ 0 → ‖mFourierCoeff G c‖ ≤ M * ‖c‖ ^ (-p))
    (s : UnitAddTorus ι) :
    ‖(Fintype.card (ι → ZMod N) : ℂ)⁻¹ *
          ∑ k : ι → ZMod N, G (ZMod.toUnitAddTorus k + s) - mFourierCoeff G 0‖ ≤
      M * (N : ℝ) ^ (-p) * ∑' l : ι → ℤ, if l = 0 then 0 else ‖l‖ ^ (-p) := by
  classical
  let i : ι := Classical.choice inferInstance
  have hsingle : (Pi.single i (1 : ℤ) : ι → ℤ) ≠ 0 := by
    intro h
    have := congrFun h i
    simp at this
  have hp0 : 0 < p := lt_of_le_of_lt (Nat.cast_nonneg _) hp
  have hM : 0 ≤ M := by
    have hpos : 0 < ‖(Pi.single i (1 : ℤ) : ι → ℤ)‖ ^ (-p) := by
      have : 0 < ‖(Pi.single i (1 : ℤ) : ι → ℤ)‖ := norm_pos_iff.2 hsingle
      positivity
    have := hG (Pi.single i 1) hsingle
    nlinarith [norm_nonneg (mFourierCoeff G (Pi.single i 1))]
  have hGs : Summable (mFourierCoeff G) :=
    summable_mFourierCoeff_of_le_rpow (M := M) hp hG
  have hcard : (Fintype.card (ι → ZMod N) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have hN : (0 : ℝ) < N := Nat.cast_pos.2 (NeZero.pos N)
  set F : (ι → ℤ) → ℂ := fun l ↦
    mFourierCoeff G ((N : ℤ) • l) * mFourier ((N : ℤ) • l) s
  have hFs : Summable F :=
    (hasSum_mFourierCoeff_mul_add (N := N) G hGs 0 s).summable.mul_left
      (Fintype.card (ι → ZMod N) : ℂ)⁻¹ |>.congr fun l ↦ by
        simp only [F, zero_add, inv_mul_cancel_left₀ hcard]
  rw [sum_add_eq_card_mul_tsum G hGs s, inv_mul_cancel_left₀ hcard,
    hFs.tsum_eq_add_tsum_ite 0]
  have hF0 : F 0 = mFourierCoeff G 0 := by simp [F, mFourier_zero]
  rw [hF0, add_sub_cancel_left]
  have hbase : Summable fun l : ι → ℤ ↦ if l = 0 then 0 else ‖l‖ ^ (-p) :=
    (summable_norm_rpow_int (ι := ι) (p := -p) (by linarith)).of_nonneg_of_le
      (fun l ↦ by positivity) fun l ↦ by
        by_cases hl : l = 0
        · rw [ite_eq_left hl]
          exact Real.rpow_nonneg (norm_nonneg l) _
        · rw [ite_eq_right hl]
  have hsum : Summable fun l : ι → ℤ ↦
      M * (N : ℝ) ^ (-p) * if l = 0 then 0 else ‖l‖ ^ (-p) :=
    hbase.mul_left (M * (N : ℝ) ^ (-p))
  refine (tsum_of_norm_bounded hsum.hasSum fun l ↦ ?_).trans_eq (by rw [tsum_mul_left])
  by_cases hl : l = 0
  · simp [hl, F]
  · have hNl : (N : ℤ) • l ≠ 0 :=
      smul_ne_zero (Int.natCast_ne_zero.2 (NeZero.ne N)) hl
    have hnorm : ‖(N : ℤ) • l‖ = N * ‖l‖ := by
      rw [norm_smul, Int.norm_natCast]
    simp only [ite_eq_right hl, norm_mul, norm_mFourier_apply, mul_one, F]
    refine (hG _ hNl).trans_eq ?_
    rw [hnorm, Real.mul_rpow hN.le (norm_nonneg _)]
    ring

end UnitAddTorus
