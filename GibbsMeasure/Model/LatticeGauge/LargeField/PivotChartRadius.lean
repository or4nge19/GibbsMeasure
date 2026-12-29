/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.PivotContinuity
public import GibbsMeasure.Mathlib.Analysis.Normed.Ring.Units

/-!
# The pivot chart at the source's radii

YM3_main.tex (upstream `5d883a6`), L38824–38843: "Let `r₁ = r_*/40` and choose `ς_{0,c} > 0`
within the one-step coefficient radius. Thus, if `V` on a double block `𝖣_c` has a unitary gauge
`V^h = e^{iã}` with `sup |ã| ≤ ς_{0,c}`, the functions `f_V(B)` […] are holomorphic and bounded
by `1` for `sup |B| < r₁`, and vanish at `B = 0`", and the coefficient bound `|H_V| ≤ 2L²` of
II-41-50 ("the coefficient bounds and the right inverse were proved with the fluctuation form"),
through the continuity of the pivot coefficient (L38546–38552). Here `r_*` is the radius of
I-10-93 (W118's `averageLogRadius`, `r_* = 1/(40000 (2(dL + L) + 1))`, `d` the number of
directions) and the gauge is trivial (`h = 1`, `V = e^{iã}`).

* `oneStepChart_bounds`: for `sup |ã|, sup |B| ≤ r_*`, `e^{iB} e^{iã}` and `e^{iã}` lie in the
  domain `𝒪'_c` of the complex branch, `|W_c(B) - 1| ≤ 1/100` and `|f_{e^{iã}}(B)(c)| ≤ 1/20`
  (W118's one-step bounds `norm_coe_complexBlockAverage_sub_one_le` at `r_*`).
* `oneStepChart_domain`, `norm_oneStepConstraint_expField_le`: the chart hypothesis of
  `norm_one_sub_pow_smul_pivotCoefficient_le` on the chart `sup |ã| < r_*`, `sup |B| < r_*`.
* `norm_one_sub_pow_smul_pivotCoefficient_le_averageLogRadius`: **the continuity bound**
  (L38549–38552) on the half chart `sup |ã| ≤ r_*/2`, `|1 - L^d m_c(e^{iã})| ≤ C_piv sup |ã|`,
  `C_piv = 2 L^{d-1}/r_*²` (`L³` at `d = 3`), depending only on `L` and `d`.
* `pivotChartRadius d L`: the chart radius `ς_{0,c} = r_*²/(4 L^d)` (`C_piv ς_{0,c} ≤ 1/2`,
  `ς_{0,c} ≤ r_*/2`).
* `isUnit_pivotCoefficient_and_norm_pivotInverse_le`: for `sup |ã| ≤ ς_{0,c}`, `L m_c(e^{iã})` is
  invertible and `|H_{e^{iã}}| ≤ 2 L^{d-1}` (the printed `2L²` at `d = 3`);
  `oneStepDerivative_comp_pivotRightInverse_expField`: `ℓ_V 𝗁_V = 1` there.
* `analyticOnNhd_oneStepConstraint_expField_ball`, `norm_oneStepConstraint_expField_le_one`:
  `f_{e^{iã}}` holomorphic and bounded by `1` on `sup |B| < r₁` for every `r₁ ≤ r_*`.
* `pivotValue_pivotJacobian_bounds_expField`: **(eq:potential-pivot-bounds) at the source's
  radius `r₁ = r_*/40` for every `V = e^{iã}` of the chart** (odd `L`, coarse side `≥ 3`, `d = 3`,
  `C_Q ≥ 1`): the hypotheses of II-41-50 of `pivotValue_pivotJacobian_bounds_averageLogRadius` are
  discharged. `pivotJacobian_expField_zero`: `𝖩𝖻_c(P, 0) = 0` there.

Here the unitary gauge `h` is trivial; the source's statement at every unitary gauge `h` on each
double block is `pivotValue_pivotJacobian_bounds_of_gaugeTransform` (PivotChartGauge, through the
covariance of the complex branch under unitary gauges). The source's `V` is the block field of
`P` (II-41-62, through the comb gauge, L38921–38939), owed (lgt Divergences YM3-STEP-PROGRAMME).
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator
open Filter Topology Metric NormedSpace

namespace LatticeGauge.LargeField

variable {ι n : Type*} [Fintype ι] [LinearOrder ι] [Fintype n] [DecidableEq n] [Nonempty n]
  {L N : ℕ} [NeZero L] [NeZero N]

/-- **The one-step chart near the flat field** (L38826–38836 at `r_*`): for `sup |ã| ≤ r_*` and
`sup |B| ≤ r_*`, the fields `e^{iB} e^{iã}` and `e^{iã}` lie in the domain `𝒪'_c` of the complex
branch, the relative average `W_c(B) = 𝓜(e^{iB} e^{iã})(c) 𝓜(e^{iã})(c)⁻¹` is within `1/100` of
`1` and `|f_{e^{iã}}(B)(c)| ≤ 1/20`. -/
theorem oneStepChart_bounds {ã B : Form ι n (ι → ZMod (L * N))}
    (hã : ‖ã‖ ≤ averageLogRadius (Fintype.card ι) L)
    (hB : ‖B‖ ≤ averageLogRadius (Fintype.card ι) L) (c : LatticeLink (ι → ZMod N) ι) :
    (fun l ↦ expUnit (Complex.I • (B l : Matrix n n ℂ)) *
        expField (fun l ↦ (ã l : Matrix n n ℂ)) l) ∈
          complexBlockAverageDomain (Matrix n n ℂ) L N c ∧
      expField (fun l ↦ (ã l : Matrix n n ℂ)) ∈
        complexBlockAverageDomain (Matrix n n ℂ) L N c ∧
      ‖(oneStepRatio L N (expField fun l ↦ (ã l : Matrix n n ℂ)) B c : Matrix n n ℂ) - 1‖ ≤
        1 / 100 ∧
      ‖oneStepConstraint L N (expField fun l ↦ (ã l : Matrix n n ℂ)) B c‖ ≤ 1 / 20 := by
  let +nondep : NormedAlgebra ℚ (Matrix n n ℂ) := .restrictScalars ℚ ℂ (Matrix n n ℂ)
  have hr0 : 0 < averageLogRadius (Fintype.card ι) L := averageLogRadius_pos _ L
  set W : LatticeLink (ι → ZMod (L * N)) ι → (Matrix n n ℂ)ˣ :=
    expField fun l ↦ (ã l : Matrix n n ℂ) with hWdef
  have hW := norm_coe_expField_sub_one_le
    (fun l ↦ (norm_le_pi_norm ã l : ‖(ã l : Matrix n n ℂ)‖ ≤ ‖ã‖))
  have hU := norm_coe_expField_mul_sub_one_le (W := W) (Z := fun l ↦ (B l : Matrix n n ℂ)) hW
    (fun l ↦ (norm_le_pi_norm B l : ‖(B l : Matrix n n ℂ)‖ ≤ ‖B‖))
  have hUeq : (fun l ↦ expUnit (Complex.I • (B l : Matrix n n ℂ)) * W l) =
      expField (fun l ↦ (B l : Matrix n n ℂ)) * W := rfl
  have hqU : (1 + (Real.exp ‖B‖ * (1 + (Real.exp ‖ã‖ - 1)) - 1)) ^
      (2 * (Fintype.card ι * L + L)) ≤ 1 + 1 / 10000 := by
    rw [add_sub_cancel]
    exact exp_pow_le_of_le_averageLogRadius hB hã
  have hqV : (1 + (Real.exp ‖ã‖ - 1)) ^ (2 * (Fintype.card ι * L + L)) ≤ 1 + 1 / 10000 := by
    have h := exp_pow_le_of_le_averageLogRadius (d := Fintype.card ι) (L := L) (ρ := 0)
      (ρ' := ‖ã‖) hr0.le hã
    rwa [Real.exp_zero, one_mul] at h
  have hδV : 0 ≤ Real.exp ‖ã‖ - 1 := sub_nonneg.2 (Real.one_le_exp (norm_nonneg _))
  have hδU : 0 ≤ Real.exp ‖B‖ * (1 + (Real.exp ‖ã‖ - 1)) - 1 := by
    rw [add_sub_cancel, ← Real.exp_add, sub_nonneg]
    exact Real.one_le_exp (by positivity)
  have hdomU := mem_complexBlockAverageDomain_of_norm_sub_one_le hU
    (hqU.trans_lt (by norm_num)) c
  have hdomV := mem_complexBlockAverageDomain_of_norm_sub_one_le hW
    (hqV.trans_lt (by norm_num)) c
  have hMU := norm_coe_complexBlockAverage_sub_one_le hU (hqU.trans (by norm_num))
    (loopBound_le_of_pow_le (ι := ι) L hδU hqU) (by norm_num) c
  have hMV := norm_coe_complexBlockAverage_sub_one_le hW (hqV.trans (by norm_num))
    (loopBound_le_of_pow_le (ι := ι) L hδV hqV) (by norm_num) c
  have hτ : (1 / 1000 : ℝ) / (1 - 1 / 1000) = 1 / 999 := by norm_num
  rw [hτ] at hMU hMV
  have hE : Real.exp (1 / 999) ≤ 999 / 998 :=
    (Real.exp_bound_div_one_sub_of_interval (by norm_num) (by norm_num)).trans (by norm_num)
  have hLle : L ≤ 2 * (Fintype.card ι * L + L) := by omega
  have hpU : (1 + (Real.exp ‖B‖ * (1 + (Real.exp ‖ã‖ - 1)) - 1)) ^ L ≤ 1 + 1 / 10000 :=
    (pow_le_pow_right₀ (by linarith) hLle).trans hqU
  have hpV : (1 + (Real.exp ‖ã‖ - 1)) ^ L ≤ 1 + 1 / 10000 :=
    (pow_le_pow_right₀ (by linarith) hLle).trans hqV
  have hε : Real.exp (1 / 999) * (1 + 1 / 10000) - 1 ≤ 1 / 500 := by nlinarith
  have hMU1 : ‖(complexBlockAverage L N (expField (fun l ↦ (B l : Matrix n n ℂ)) * W) c :
      Matrix n n ℂ) - 1‖ ≤ 1 / 500 := by
    refine hMU.1.trans (le_trans ?_ hε)
    gcongr
  have hMV1 : ‖(↑(complexBlockAverage L N W c)⁻¹ : Matrix n n ℂ) - 1‖ ≤ 1 / 500 := by
    refine hMV.2.trans (le_trans ?_ hε)
    gcongr
  have hR : ‖(oneStepRatio L N W B c : Matrix n n ℂ) - 1‖ ≤ 1 / 100 := by
    have h := norm_mul_sub_one_le_mul_one_add hMU1 hMV1
    rw [oneStepRatio, hUeq, Units.val_mul]
    exact h.trans (by norm_num)
  refine ⟨hdomU, hdomV, hR, ?_⟩
  rw [oneStepConstraint_apply]
  have hlog : ‖seriesLog ℂ (oneStepRatio L N W B c : Matrix n n ℂ)‖ ≤ 1 / 99 := by
    refine (norm_seriesLog_le (𝕂 := ℂ) (hR.trans_lt (by norm_num))).trans ?_
    rw [div_le_iff₀ (by linarith)]
    linarith
  calc ‖toTraceless n ((-Complex.I) • seriesLog ℂ (oneStepRatio L N W B c : Matrix n n ℂ))‖
      ≤ ‖toTraceless n‖ * ‖(-Complex.I) • seriesLog ℂ (oneStepRatio L N W B c : Matrix n n ℂ)‖ :=
        ContinuousLinearMap.le_opNorm _ _
    _ ≤ 2 * (1 / 99) := by
        rw [norm_smul, norm_neg, Complex.norm_I, one_mul]
        exact mul_le_mul norm_toTraceless_le hlog (norm_nonneg _) zero_le_two
    _ ≤ 1 / 20 := by norm_num

/-- **The chart hypothesis, domain part** (L38826–38829), on the chart `sup |ã| < r_*` and
`sup |B| < r_*`: `e^{iB} e^{iã} ∈ 𝒪'_c` and `|W_c(B) - 1| < 1` at every coarse bond. -/
theorem oneStepChart_domain :
    ∀ ã ∈ ball (0 : Form ι n (ι → ZMod (L * N))) (averageLogRadius (Fintype.card ι) L),
      ∀ B ∈ ball (0 : Form ι n (ι → ZMod (L * N))) (averageLogRadius (Fintype.card ι) L),
        ∀ c : LatticeLink (ι → ZMod N) ι,
          (fun l ↦ expUnit (Complex.I • (B l : Matrix n n ℂ)) *
            expField (fun l ↦ (ã l : Matrix n n ℂ)) l) ∈
              complexBlockAverageDomain (Matrix n n ℂ) L N c ∧
          ‖(oneStepRatio L N (expField fun l ↦ (ã l : Matrix n n ℂ)) B c : Matrix n n ℂ) -
            1‖ < 1 := fun _ hã _ hB c ↦
  have h := oneStepChart_bounds (mem_ball_zero_iff.1 hã).le (mem_ball_zero_iff.1 hB).le c
  ⟨h.1, h.2.2.1.trans_lt (by norm_num)⟩

/-- **The chart hypothesis, bound part** (L38826–38829): for `sup |ã|, sup |B| ≤ r_*`,
`sup |f_{e^{iã}}(B)| ≤ 1/20`. -/
theorem norm_oneStepConstraint_expField_le {ã B : Form ι n (ι → ZMod (L * N))}
    (hã : ‖ã‖ ≤ averageLogRadius (Fintype.card ι) L)
    (hB : ‖B‖ ≤ averageLogRadius (Fintype.card ι) L) :
    ‖oneStepConstraint L N (expField fun l ↦ (ã l : Matrix n n ℂ)) B‖ ≤ 1 / 20 :=
  (pi_norm_le_iff_of_nonneg (by norm_num)).2 fun c ↦ (oneStepChart_bounds hã hB c).2.2.2

/-- **The continuity of the pivot coefficient** (L38549–38552) on the half chart
`sup |ã| ≤ r_*/2`: `|1 - L^d m_c(e^{iã})| ≤ C_piv sup |ã|` with `C_piv = 2 L^{d-1}/r_*²`
(`d` the number of directions; `L³` at `d = 3`), depending only on `L` and `d` (odd `L`). -/
theorem norm_one_sub_pow_smul_pivotCoefficient_le_averageLogRadius (hL : Odd L)
    (c : LatticeLink (ι → ZMod N) ι) {ã : Form ι n (ι → ZMod (L * N))}
    (hã : ‖ã‖ ≤ averageLogRadius (Fintype.card ι) L / 2) :
    ‖1 - ((L : ℂ) ^ Fintype.card ι) •
        pivotCoefficient L N (expField fun l ↦ (ã l : Matrix n n ℂ)) c‖ ≤
      2 * ((L : ℝ) ^ Fintype.card ι / L / averageLogRadius (Fintype.card ι) L) /
        averageLogRadius (Fintype.card ι) L * ‖ã‖ := by
  have hr0 := averageLogRadius_pos (Fintype.card ι) L
  exact norm_one_sub_pow_smul_pivotCoefficient_le hL hr0 hr0 oneStepChart_domain
    (fun _ ha _ hB ↦ (norm_oneStepConstraint_expField_le (mem_ball_zero_iff.1 ha).le
      (mem_ball_zero_iff.1 hB).le).trans (by norm_num)) c hã

/-- **The pivot chart radius** `ς_{0,c}` (L38826: "choose `ς_{0,c} > 0` within the one-step
coefficient radius"): `r_*²/(4 L^d)`, `r_*` the radius of I-10-93 (`averageLogRadius`), so that
`ς_{0,c} ≤ r_*/2` (`pivotChartRadius_le`) and `C_piv ς_{0,c} ≤ 1/2`
(`mul_pivotChartRadius_le`). -/
noncomputable def pivotChartRadius (d L : ℕ) : ℝ :=
  averageLogRadius d L ^ 2 / (4 * (L : ℝ) ^ d)

omit [Nonempty n] [NeZero N] in
theorem pivotChartRadius_pos (d L : ℕ) [NeZero L] : 0 < pivotChartRadius d L := by
  have := averageLogRadius_pos d L
  have hL : (0 : ℝ) < L := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne L))
  unfold pivotChartRadius
  positivity

/-- `ς_{0,c} ≤ r_*/2`. -/
theorem pivotChartRadius_le (d L : ℕ) [NeZero L] :
    pivotChartRadius d L ≤ averageLogRadius d L / 2 := by
  have h0 := averageLogRadius_pos d L
  have h1 := averageLogRadius_le d L
  have hL : (1 : ℝ) ≤ (L : ℝ) ^ d :=
    one_le_pow₀ (by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne L))
  unfold pivotChartRadius
  rw [div_le_div_iff₀ (by positivity) (by norm_num)]
  nlinarith

/-- `C_piv ς_{0,c} ≤ 1/2`, `C_piv = 2 L^{d-1}/r_*²`. -/
theorem mul_pivotChartRadius_le (d L : ℕ) [NeZero L] :
    2 * ((L : ℝ) ^ d / L / averageLogRadius d L) / averageLogRadius d L *
      pivotChartRadius d L ≤ 1 / 2 := by
  have h0 := averageLogRadius_pos d L
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne L)
  have hLd : (0 : ℝ) < (L : ℝ) ^ d := by positivity
  have heq : 2 * ((L : ℝ) ^ d / L / averageLogRadius d L) / averageLogRadius d L *
      pivotChartRadius d L = 1 / (2 * L) := by
    unfold pivotChartRadius
    field_simp
    norm_num
  rw [heq, div_le_div_iff₀ (by positivity) (by norm_num)]
  linarith

omit [Fintype ι] [LinearOrder ι] [Fintype n] [DecidableEq n] [Nonempty n] [NeZero L]
  [NeZero N] in
/-- **The inverse of a scaled perturbation of `1`**: in a complete normed `ℂ`-algebra with
`‖1‖ ≤ 1`, if `‖1 - s m‖ ≤ 1/2` for a scalar `s ≠ 0`, then `m` is a unit and
`‖m⁻¹‖ ≤ 2 |s|` (`isUnit_and_norm_ringInverse_le` at `A = s⁻¹ 1`). -/
theorem isUnit_and_norm_ringInverse_le_of_norm_one_sub_smul_le {R : Type*} [NormedRing R]
    [NormedAlgebra ℂ R] [CompleteSpace R] (h1 : ‖(1 : R)‖ ≤ 1) {m : R} {s : ℂ} (hs : s ≠ 0)
    (h : ‖1 - s • m‖ ≤ 1 / 2) : IsUnit m ∧ ‖Ring.inverse m‖ ≤ 2 * ‖s‖ := by
  have hu : IsUnit (s⁻¹ • (1 : R)) := by
    rw [← Algebra.algebraMap_eq_smul_one]
    exact (isUnit_iff_ne_zero.2 (inv_ne_zero hs)).map (algebraMap ℂ R)
  have hinv : Ring.inverse (s⁻¹ • (1 : R)) = s • 1 := by
    rw [← hu.unit_spec, Ring.inverse_unit]
    exact Units.inv_eq_of_mul_eq_one_right (by
      rw [hu.unit_spec, smul_mul_smul_comm, inv_mul_cancel₀ hs, one_mul, one_smul])
  have hM : ‖Ring.inverse (s⁻¹ • (1 : R))‖ ≤ ‖s‖ := by
    rw [hinv, norm_smul]
    exact mul_le_of_le_one_right (norm_nonneg _) h1
  refine isUnit_and_norm_ringInverse_le hu hM ?_
  have he : ‖s‖ * ‖m - s⁻¹ • (1 : R)‖ = ‖1 - s • m‖ := by
    rw [← norm_smul, smul_sub, smul_smul, mul_inv_cancel₀ hs, one_smul, norm_sub_rev]
  rw [he]
  exact h

/-- **The coefficient bounds of II-41-50 on the pivot chart** (L38838–38843, L38549–38552): for
`sup |ã| ≤ ς_{0,c}` and odd `L`, `L m_c(e^{iã})` is invertible and
`|H_{e^{iã}}| = |(L m_c(e^{iã}))⁻¹| ≤ 2 L^{d-1}` (the printed `2L²` at `d = 3`). -/
theorem isUnit_pivotCoefficient_and_norm_pivotInverse_le (hL : Odd L)
    (c : LatticeLink (ι → ZMod N) ι) {ã : Form ι n (ι → ZMod (L * N))}
    (hã : ‖ã‖ ≤ pivotChartRadius (Fintype.card ι) L) :
    IsUnit ((L : ℂ) • pivotCoefficient L N (expField fun l ↦ (ã l : Matrix n n ℂ)) c) ∧
      ‖pivotInverse L N (expField fun l ↦ (ã l : Matrix n n ℂ)) c‖ ≤
        2 * ((L : ℝ) ^ Fintype.card ι / L) := by
  have hcont := norm_one_sub_pow_smul_pivotCoefficient_le_averageLogRadius hL c
    (hã.trans (pivotChartRadius_le _ L))
  have hr0 := averageLogRadius_pos (Fintype.card ι) L
  have hL0 : (0 : ℝ) < L := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne L))
  have hhalf := hcont.trans ((mul_le_mul_of_nonneg_left hã (by positivity)).trans
    (mul_pivotChartRadius_le _ L))
  have hCS : CompleteSpace (tracelessSubmodule n) := FiniteDimensional.complete ℂ _
  have hLc : (L : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne L)
  have hs : (L : ℂ) ^ Fintype.card ι / L ≠ 0 := div_ne_zero (pow_ne_zero _ hLc) hLc
  have hsm : ((L : ℂ) ^ Fintype.card ι / L) • ((L : ℂ) •
      pivotCoefficient L N (expField fun l ↦ (ã l : Matrix n n ℂ)) c) =
        ((L : ℂ) ^ Fintype.card ι) •
          pivotCoefficient L N (expField fun l ↦ (ã l : Matrix n n ℂ)) c := by
    rw [smul_smul, div_mul_cancel₀ _ hLc]
  have h1 : ‖(1 : tracelessSubmodule n →L[ℂ] tracelessSubmodule n)‖ ≤ 1 :=
    ContinuousLinearMap.norm_id_le
  obtain ⟨hu, hn⟩ := isUnit_and_norm_ringInverse_le_of_norm_one_sub_smul_le
    (R := tracelessSubmodule n →L[ℂ] tracelessSubmodule n)
    (m := (L : ℂ) • pivotCoefficient L N (expField fun l ↦ (ã l : Matrix n n ℂ)) c) h1 hs
    (by rw [hsm]; exact hhalf)
  have hns : ‖(L : ℂ) ^ Fintype.card ι / L‖ = (L : ℝ) ^ Fintype.card ι / L := by
    rw [norm_div, norm_pow, Complex.norm_natCast]
  rw [hns] at hn
  exact ⟨hu, hn⟩

/-- **`f_{e^{iã}}` is holomorphic on `sup |B| < r₁`** for `sup |ã| ≤ r_*` and every `r₁ ≤ r_*`
(L38826–38829; `analyticAt_oneStepConstraint_apply` at every coarse bond). -/
theorem analyticOnNhd_oneStepConstraint_expField_ball {ã : Form ι n (ι → ZMod (L * N))}
    (hã : ‖ã‖ ≤ averageLogRadius (Fintype.card ι) L) {r₁ : ℝ}
    (hr₁ : r₁ ≤ averageLogRadius (Fintype.card ι) L) :
    AnalyticOnNhd ℂ (oneStepConstraint L N (expField fun l ↦ (ã l : Matrix n n ℂ)))
      (ball 0 r₁) := by
  intro B hB
  refine analyticAt_pi_iff.2 fun c ↦ ?_
  have h := oneStepChart_bounds hã ((mem_ball_zero_iff.1 hB).le.trans hr₁) c
  exact analyticAt_oneStepConstraint_apply _ h.1 (h.2.2.1.trans_lt (by norm_num))

/-- **`f_{e^{iã}}` is bounded by `1` on `sup |B| < r₁`** for `sup |ã| ≤ r_*` and `r₁ ≤ r_*`
(L38826–38829). -/
theorem norm_oneStepConstraint_expField_le_one {ã : Form ι n (ι → ZMod (L * N))}
    (hã : ‖ã‖ ≤ averageLogRadius (Fintype.card ι) L) {r₁ : ℝ}
    (hr₁ : r₁ ≤ averageLogRadius (Fintype.card ι) L) :
    ∀ B ∈ ball (0 : Form ι n (ι → ZMod (L * N))) r₁,
      ‖oneStepConstraint L N (expField fun l ↦ (ã l : Matrix n n ℂ)) B‖ ≤ 1 := fun _ hB ↦
  (norm_oneStepConstraint_expField_le hã ((mem_ball_zero_iff.1 hB).le.trans hr₁)).trans
    (by norm_num)

/-- **`ℓ_V 𝗁_V = 1` on the pivot chart** (II-41-50, L38842): for `V = e^{iã}` with
`sup |ã| ≤ ς_{0,c}`, odd `L` and coarse side `≥ 3` (`oneStepDerivative_comp_pivotRightInverse`
with every `L m_c(V)` invertible). -/
theorem oneStepDerivative_comp_pivotRightInverse_expField (hL : Odd L) (hN : 3 ≤ N)
    {ã : Form ι n (ι → ZMod (L * N))} (hã : ‖ã‖ ≤ pivotChartRadius (Fintype.card ι) L) :
    (oneStepDerivative L N (expField fun l ↦ (ã l : Matrix n n ℂ))).comp
        (pivotRightInverse L N (expField fun l ↦ (ã l : Matrix n n ℂ))) =
      ContinuousLinearMap.id ℂ _ :=
  oneStepDerivative_comp_pivotRightInverse hL hN _
    fun c ↦ (isUnit_pivotCoefficient_and_norm_pivotInverse_le hL c hã).1

/-- **(eq:potential-pivot-bounds) at the source's radius on the pivot chart** (L38947–38956,
`r₁ = r_*/40`, L38824; `C_P = max{C_Q, 2L²/r₁}`, `r_P° = r₃/(2C_P)`, II-41-44): for every
`V = e^{iã}` with `sup |ã| ≤ ς_{0,c}`, odd `L`, coarse side `≥ 3`, `d = 3` and `C_Q ≥ 1`, if
`α = sup |𝒜| < r_P°` then `|β_c| ≤ 2C_Pα ≤ 1` and `|𝖩𝖻_c| ≤ α/(4r_P°) < 1/4`. The hypotheses of
II-41-50 are discharged (`analyticOnNhd_oneStepConstraint_expField_ball`,
`norm_oneStepConstraint_expField_le_one`, `isUnit_pivotCoefficient_and_norm_pivotInverse_le`).
The unitary gauge of `V` is trivial here; at every unitary gauge on each double block:
`pivotValue_pivotJacobian_bounds_of_gaugeTransform` (PivotChartGauge). -/
theorem pivotValue_pivotJacobian_bounds_expField (hL : Odd L) (hN : 3 ≤ N)
    (hd : Fintype.card ι = 3) {ã : Form ι n (ι → ZMod (L * N))}
    (hã : ‖ã‖ ≤ pivotChartRadius (Fintype.card ι) L) {r₁ s₃ ρ₃ CQ CP rP : ℝ}
    (hr₁ : r₁ = averageLogRadius (Fintype.card ι) L / 40)
    (hs₃ : s₃ = r₁ ^ 2 / (32 * (L : ℝ) ^ 2)) (hρ₃ : ρ₃ = s₃ / (4 * (L : ℝ) ^ 2))
    (hCP : CP = max CQ (2 * (L : ℝ) ^ 2 / r₁)) (hrP : rP = s₃ / 2 / (2 * CP)) (hCQ : 1 ≤ CQ)
    {𝒜 : NonpivotField ι n L N} (h𝒜 : ‖𝒜‖ < rP) (c : LatticeLink (ι → ZMod N) ι) :
    ‖pivotValue L N (expField fun l ↦ (ã l : Matrix n n ℂ)) 𝒜 c‖ ≤ 2 * CP * ‖𝒜‖ ∧
      2 * CP * ‖𝒜‖ ≤ 1 ∧
      ‖pivotJacobian L N (expField fun l ↦ (ã l : Matrix n n ℂ)) 𝒜 c‖ ≤ ‖𝒜‖ / (4 * rP) ∧
      ‖𝒜‖ / (4 * rP) < 1 / 4 := by
  have hr0 := averageLogRadius_pos (Fintype.card ι) L
  have hL0 : (0 : ℝ) < L := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne L))
  have hã' : ‖ã‖ ≤ averageLogRadius (Fintype.card ι) L :=
    hã.trans ((pivotChartRadius_le _ L).trans (by linarith))
  have hr₁le : r₁ ≤ averageLogRadius (Fintype.card ι) L := by rw [hr₁]; linarith
  have hL3 : 2 * ((L : ℝ) ^ Fintype.card ι / L) = 2 * (L : ℝ) ^ 2 := by
    rw [hd, pow_succ, mul_div_assoc, div_self hL0.ne', mul_one]
  exact pivotValue_pivotJacobian_bounds_averageLogRadius hL hN _ hr₁ hs₃ hρ₃ hCP hrP
    (analyticOnNhd_oneStepConstraint_expField_ball hã' hr₁le)
    (norm_oneStepConstraint_expField_le_one hã' hr₁le)
    (fun c ↦ (isUnit_pivotCoefficient_and_norm_pivotInverse_le hL c hã).1)
    (fun c ↦ (isUnit_pivotCoefficient_and_norm_pivotInverse_le hL c hã).2.trans hL3.le)
    hCQ h𝒜 c

/-- **`𝖩𝖻_c(P, 0) = 0` on the chart** (II-41-54, `𝖭_V(0) = 0`): for `sup |ã| ≤ r_*`, `e^{iã}`
lies in `𝒪'_c` (`oneStepChart_bounds`), so `pivotJacobian_zero_of_mem` applies (odd `L`, coarse
side `≥ 3`). -/
theorem pivotJacobian_expField_zero (hL : Odd L) (hN : 3 ≤ N) {ã : Form ι n (ι → ZMod (L * N))}
    (hã : ‖ã‖ ≤ averageLogRadius (Fintype.card ι) L) (c : LatticeLink (ι → ZMod N) ι) :
    pivotJacobian L N (expField fun l ↦ (ã l : Matrix n n ℂ)) 0 c = 0 :=
  pivotJacobian_zero_of_mem hL hN _ c (oneStepChart_bounds (B := 0) hã
    (by rw [norm_zero]; exact (averageLogRadius_pos _ L).le) c).2.1

end LatticeGauge.LargeField
