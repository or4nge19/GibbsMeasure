/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.StraighteningDomain
public import GibbsMeasure.Model.LatticeGauge.LargeField.StraighteningConstants

/-!
# The one-step straightening at its printed radius

YM3/YM3_main.tex @5d883a6, lem:one-step-straightening (L18870–18970), with `d` the number of
directions (the source's `d = 3`). The constants `κ₁^SO`, `κ₂^SO`, `r_*`, `r_st`, `κ_st`, `K_st`,
`H_st` and the threshold `ω_M` are the pure-arithmetic definitions of `StraighteningConstants`
(below the construction data, which read `r_st` at `d = #ι`). Proved here at the radius `r_*`
(`averageLog_bounds`, `analyticOnNhd_averageLog`, `averageLog_zero`): for the centred scheme,
`Φ_𝗆(a)(c) = i⁻¹ log 𝓜(e^{ia})(c)` is defined, holomorphic, `Φ_𝗆(0) = 0` and `|Φ_𝗆(a)(c)| ≤ 1`
on `sup |a| < r_*`.

The lemma at `r_st`, for `W = e^{ib}`, `‖b‖_∞, ‖a‖_∞ < r_st` (global suprema):

* `oneStepStraightening_bounds`: the maps of eq:straightening-maps are defined
  (`straighteningStepDefined` at every coarse link; `|𝗏(W, a)(y) - 1| < 1`, so `i⁻¹ log 𝗏` is
  defined) and `max {‖ζ(W, a)‖_∞, ‖𝒬¹(W, a)‖_∞, ‖i⁻¹ log 𝗏(W, a)‖_∞} ≤ min {1, κ_st ‖a‖_∞}`;
* `oneStepStraightening_zero`: `ζ(W, 0) = 0`, `𝗏(W, 0) = 1`, `𝒬¹(W, 0) = 0`;
* `analyticOnNhd_oneStepStraightening`: `ζ`, `i⁻¹ log 𝗏` and `𝒬¹` are jointly holomorphic in
  `(b, a)` on the polydisc;
* `complexContourMean_expField_eq_exp`: eq:straightening-contour-bound,
  `W(y, x) = e^{i ζ_b(y, x)}`, `ζ_b = ζ(1, b)`, `|ζ_b(y, x)| ≤ κ_st ‖b‖_∞`.

NOT proved here (owed, lgt Divergences YM3-STEP-PROGRAMME [FLAT-AVERAGING]): the `𝔤ᶜ`-values of
`ζ` and `i⁻¹ log 𝗏` (`𝒬¹` is read through `toTraceless`), the real-branch clause, the covariance
eq:straightening-covariance, the local (`P_c^+`) form of the suprema, and, in I-10-93, the corner
scheme, the relative maps `F_{⋆,c}` and the derivative formula (I-10-100).
-/

@[expose] public section

open NormedSpace Finset

namespace LatticeGauge.LargeField

open scoped Matrix.Norms.L2Operator

/-! ### I-10-93 for the centred scheme at `r_*` -/

section AverageLog

variable {ι n : Type*} [Fintype ι] [LinearOrder ι] [Fintype n] [DecidableEq n] [Nonempty n]
  (L : ℕ) [NeZero L] {N : ℕ} [NeZero N]

omit [Fintype ι] [LinearOrder ι] [Nonempty n] in
/-- The links of `e^{iZ}` and their inverses are within `e^ρ - 1` of `1` when `‖Z‖_∞ ≤ ρ`. -/
theorem norm_coe_expField_sub_one_le {X : Type*} {Z : LatticeLink X ι → Matrix n n ℂ} {ρ : ℝ}
    (hZ : ∀ l, ‖Z l‖ ≤ ρ) (l : LatticeLink X ι) :
    ‖(expField Z l : Matrix n n ℂ) - 1‖ ≤ Real.exp ρ - 1 ∧
      ‖(↑(expField Z l)⁻¹ : Matrix n n ℂ) - 1‖ ≤ Real.exp ρ - 1 := by
  have h := norm_coe_expField_mul_sub_one_le (W := 1) (δ := 0) (fun _ ↦ by simp) hZ l
  simpa using h

/-- **I-10-93 for the centred scheme, values** (YM3 L5871–5884): on `sup |a| < r_*`, `e^{ia}`
lies in `𝒪'_c`, `|𝓜(e^{ia})(c) - 1| < 1` (so the series logarithm is defined) and
`|Φ_𝗆(a)(c)| = |i⁻¹ log 𝓜(e^{ia})(c)| ≤ 1`. -/
theorem averageLog_bounds {a : LatticeLink (ι → ZMod (L * N)) ι → Matrix n n ℂ}
    (ha : ‖a‖ < averageLogRadius (Fintype.card ι) L) (c : LatticeLink (ι → ZMod N) ι) :
    expField a ∈ complexBlockAverageDomain (Matrix n n ℂ) L N c ∧
      ‖(complexBlockAverage L N (expField a) c : Matrix n n ℂ) - 1‖ < 1 ∧
      ‖(-Complex.I) • seriesLog ℂ (complexBlockAverage L N (expField a) c : Matrix n n ℂ)‖ ≤
        1 := by
  let +nondep : NormedAlgebra ℚ (Matrix n n ℂ) := .restrictScalars ℚ ℂ (Matrix n n ℂ)
  have hU := norm_coe_expField_sub_one_le (fun l ↦ norm_le_pi_norm a l)
  have hδ0 : 0 ≤ Real.exp ‖a‖ - 1 := by linarith [Real.one_le_exp (norm_nonneg a)]
  have hq : (1 + (Real.exp ‖a‖ - 1)) ^ (2 * (Fintype.card ι * L + L)) ≤ 1 + 1 / 10000 := by
    have h := exp_pow_le_of_le_averageLogRadius (d := Fintype.card ι) (L := L) (ρ := 0)
      (ρ' := ‖a‖) (averageLogRadius_pos _ L).le ha.le
    rwa [Real.exp_zero, one_mul] at h
  have hdom := mem_complexBlockAverageDomain_of_norm_sub_one_le hU
    (hq.trans_lt (by norm_num)) c
  have hM := (norm_coe_complexBlockAverage_sub_one_le hU (hq.trans (by norm_num))
    (loopBound_le_of_pow_le (ι := ι) L hδ0 hq) (by norm_num) c).1
  have hτ : (1 / 1000 : ℝ) / (1 - 1 / 1000) = 1 / 999 := by norm_num
  rw [hτ] at hM
  have hE : Real.exp (1 / 999) ≤ 999 / 998 :=
    (Real.exp_bound_div_one_sub_of_interval (by norm_num) (by norm_num)).trans (by norm_num)
  have hL : (1 + (Real.exp ‖a‖ - 1)) ^ L ≤ 1 + 1 / 10000 :=
    (pow_le_pow_right₀ (by linarith) (by omega)).trans hq
  have hL0 : 0 ≤ (1 + (Real.exp ‖a‖ - 1)) ^ L := by positivity
  have hM2 : ‖(complexBlockAverage L N (expField a) c : Matrix n n ℂ) - 1‖ ≤ 1 / 2 := by
    refine hM.trans ?_
    nlinarith [Real.exp_pos (1 / 999 : ℝ)]
  refine ⟨hdom, hM2.trans_lt (by norm_num), ?_⟩
  rw [norm_smul, norm_neg, Complex.norm_I, one_mul]
  refine (norm_seriesLog_le (𝕂 := ℂ) (hM2.trans_lt (by norm_num))).trans ?_
  rw [div_le_iff₀ (by linarith)]
  linarith

/-- **I-10-93 for the centred scheme, holomorphy** (YM3 L5876–5878): `a ↦ i⁻¹ log 𝓜(e^{ia})(c)`
is holomorphic on `sup |a| < r_*`. -/
theorem analyticOnNhd_averageLog (c : LatticeLink (ι → ZMod N) ι) :
    AnalyticOnNhd ℂ (fun a : LatticeLink (ι → ZMod (L * N)) ι → Matrix n n ℂ ↦
      (-Complex.I) • seriesLog ℂ (complexBlockAverage L N (expField a) c : Matrix n n ℂ))
      (Metric.ball 0 (averageLogRadius (Fintype.card ι) L)) := by
  let +nondep : NormedAlgebra ℚ (Matrix n n ℂ) := .restrictScalars ℚ ℂ (Matrix n n ℂ)
  intro a ha
  obtain ⟨hdom, h1, -⟩ := averageLog_bounds L (mem_ball_zero_iff.1 ha) c
  have hG (l : LatticeLink (ι → ZMod (L * N)) ι) : AnalyticAt ℂ
      (fun q : LatticeLink (ι → ZMod (L * N)) ι → Matrix n n ℂ ↦
        (expField q l : Matrix n n ℂ)) a := by
    have h := (exp_analytic (𝕂 := ℂ) _).comp ((ContinuousLinearMap.proj (R := ℂ)
      (φ := fun _ : LatticeLink (ι → ZMod (L * N)) ι ↦ Matrix n n ℂ) l).analyticAt a
        |>.fun_const_smul (c := Complex.I))
    exact h.congr (Filter.Eventually.of_forall fun q ↦ by simp [coe_expField])
  have hM := analyticAt_coe_complexBlockAverage (fun q ↦ expField q) hG hdom
  have hlog := (analyticOnNhd_seriesLog ℂ _ (by
    rw [Metric.mem_ball, dist_eq_norm]
    exact h1)).comp hM
  exact (hlog.fun_const_smul (c := -Complex.I)).congr (Filter.Eventually.of_forall fun q ↦ rfl)

omit [Nonempty n] [NeZero L] [NeZero N] in
/-- **I-10-93 for the centred scheme, `Φ_𝗆(0) = 0`** (YM3 L5879). -/
theorem averageLog_zero (c : LatticeLink (ι → ZMod N) ι) :
    (-Complex.I) • seriesLog ℂ (complexBlockAverage L N
      (expField (0 : LatticeLink (ι → ZMod (L * N)) ι → Matrix n n ℂ)) c : Matrix n n ℂ) = 0 := by
  rw [expField_zero, complexBlockAverage_one, Units.val_one, seriesLog_one, smul_zero]

end AverageLog

/-! ### The one-step straightening at `r_st` -/

section Straightening

variable {ι n : Type*} [Fintype ι] [LinearOrder ι] [Fintype n] [DecidableEq n] [Nonempty n]
  (L : ℕ) [NeZero L] {N : ℕ} [NeZero N]

omit [Nonempty n] in
/-- `‖toTraceless‖ ≤ 2` (`Matrix.norm_tracelessPartCLM_le`). -/
theorem norm_toTraceless_le : ‖toTraceless n‖ ≤ 2 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_two fun a ↦ by
    change ‖(toTraceless n a : Matrix n n ℂ)‖ ≤ 2 * ‖a‖
    rw [coe_toTraceless]
    exact ((Matrix.tracelessPartCLM n).le_opNorm a).trans
      (mul_le_mul_of_nonneg_right (Matrix.norm_tracelessPartCLM_le n) (norm_nonneg a))

/-- **lem:one-step-straightening, definedness and bounds** (YM3 L18883–18894): for `W = e^{ib}`,
`‖b‖_∞, ‖a‖_∞ < r_st`, the one-step straightened average is defined at every coarse link, every
vertex satisfies `|𝗏(W, a)(y) - 1| < 1` (so `i⁻¹ log 𝗏` is defined), and
`max {‖ζ(W, a)‖_∞, ‖𝒬¹(W, a)‖_∞, ‖i⁻¹ log 𝗏(W, a)‖_∞} ≤ min {1, κ_st ‖a‖_∞}`. -/
theorem oneStepStraightening_bounds {b a : Form ι n (ι → ZMod (L * N))}
    (hb : ‖b‖ < straighteningRadius (Fintype.card ι) L)
    (ha : ‖a‖ < straighteningRadius (Fintype.card ι) L) :
    (∀ c, straighteningStepDefined L N (expField fun l ↦ (b l : Matrix n n ℂ)) a c) ∧
    (∀ y, ∀ m ∈ (blockOffsets L : Finset (ι → ℤ)),
      ‖straighteningAngle L N (expField fun l ↦ (b l : Matrix n n ℂ)) a y m‖ ≤
        min 1 (straighteningKappa (Fintype.card ι) L * ‖a‖)) ∧
    (∀ y, ‖(straighteningVertex L N (expField fun l ↦ (b l : Matrix n n ℂ)) a y :
        Matrix n n ℂ) - 1‖ < 1 ∧
      ‖(-Complex.I) • seriesLog ℂ (straighteningVertex L N
        (expField fun l ↦ (b l : Matrix n n ℂ)) a y : Matrix n n ℂ)‖ ≤
          min 1 (straighteningKappa (Fintype.card ι) L * ‖a‖)) ∧
    (∀ c, ‖straighteningStep L N (expField fun l ↦ (b l : Matrix n n ℂ)) a c‖ ≤
      min 1 (straighteningKappa (Fintype.card ι) L * ‖a‖)) := by
  let +nondep : NormedAlgebra ℚ (Matrix n n ℂ) := .restrictScalars ℚ ℂ (Matrix n n ℂ)
  have hr0 := straighteningRadius_pos (Fintype.card ι) L
  have hrr := (straighteningRadius_le_min (Fintype.card ι) L).1
  have hWb := norm_coe_expField_sub_one_le (Z := fun l ↦ (b l : Matrix n n ℂ))
    (fun l ↦ (norm_le_pi_norm b l).trans hb.le)
  have hδ0 : 0 ≤ Real.exp (straighteningRadius (Fintype.card ι) L) - 1 := by
    linarith [Real.one_le_exp hr0.le]
  have hq := exp_pow_le_of_le_averageLogRadius hrr hrr
  have hqa := exp_pow_le_of_le_averageLogRadius (ha.le.trans hrr) hrr
  have hκ {B : ℝ} (hB : B ≤ 1) : B / straighteningRadius (Fintype.card ι) L * ‖a‖ ≤
      straighteningKappa (Fintype.card ι) L * ‖a‖ := by
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg a)
    rw [straighteningKappa, div_eq_mul_inv]
    exact mul_le_of_le_one_left (inv_nonneg.2 hr0.le) hB
  have hdom (y : ι → ZMod N) {m : ι → ℤ} (hm : m ∈ blockOffsets L) :=
    straighteningAngle_domain L (a := a) hWb (fun l ↦ norm_le_pi_norm a l) hδ0 (norm_nonneg _)
      hqa y hm
  have hangle : ∀ y, ∀ m ∈ (blockOffsets L : Finset (ι → ℤ)),
      ‖straighteningAngle L N (expField fun l ↦ (b l : Matrix n n ℂ)) a y m‖ ≤
        min 1 (straighteningKappa (Fintype.card ι) L * ‖a‖) := fun y m hm ↦
    le_min ((hdom y hm).2.2.2.trans (by norm_num))
      ((norm_straighteningAngle_le L hWb hδ0 hq y hm ha).trans (hκ (by norm_num)))
  refine ⟨fun c ↦ straighteningStepDefined_of_norm_le L hWb (fun l ↦ norm_le_pi_norm a l) hqa c,
    hangle, fun y ↦ ?_, fun c ↦ ?_⟩
  · have hZ := norm_inv_pow_smul_sum_blockOffsets_le
      (le_min zero_le_one (mul_nonneg (inv_nonneg.2 hr0.le) (norm_nonneg a))) (hangle y)
    have hZ' := norm_inv_pow_smul_sum_blockOffsets_le (by norm_num) fun m hm ↦ (hdom y hm).2.2.2
    have hlog2 := Real.log_two_gt_d9
    refine ⟨?_, ?_⟩
    · unfold straighteningVertex
      rw [coe_expUnit]
      refine (norm_exp_sub_one_le _).trans_lt ?_
      rw [norm_smul, Complex.norm_I, one_mul]
      have hE : Real.exp (1 / 999) ≤ 999 / 998 :=
        (Real.exp_bound_div_one_sub_of_interval (by norm_num) (by norm_num)).trans (by norm_num)
      linarith [Real.exp_le_exp.2 hZ']
    · rw [neg_I_smul_seriesLog_straighteningVertex L _ _ y (by linarith)]
      exact hZ
  · have hT := norm_toTraceless_le (n := n)
    refine le_min ?_ ?_
    · exact (analyticAt_and_norm_straighteningStep_le_of_mem_ball L hWb hq c
        (mem_ball_zero_iff.2 ha)).2.trans (by linarith)
    · exact (norm_straighteningStep_le L hWb hq c ha).trans (hκ (by linarith))

/-- **lem:one-step-straightening, the zero values** (YM3 L18890–18891): for `W = e^{ib}`,
`‖b‖_∞ < r_st`, `ζ(W, 0) = 0`, `𝗏(W, 0) = 1` and `𝒬¹(W, 0) = 0`. -/
theorem oneStepStraightening_zero {b : Form ι n (ι → ZMod (L * N))}
    (hb : ‖b‖ < straighteningRadius (Fintype.card ι) L) :
    (∀ y, ∀ m ∈ (blockOffsets L : Finset (ι → ℤ)),
      straighteningAngle L N (expField fun l ↦ (b l : Matrix n n ℂ)) 0 y m = 0) ∧
    (∀ y, straighteningVertex L N (expField fun l ↦ (b l : Matrix n n ℂ)) 0 y = 1) ∧
    straighteningStep L N (expField fun l ↦ (b l : Matrix n n ℂ)) 0 = 0 := by
  obtain ⟨-, hζ, -, hQ⟩ := oneStepStraightening_bounds L hb
    (by rw [norm_zero]; exact straighteningRadius_pos _ L)
  rw [norm_zero, mul_zero, min_eq_right zero_le_one] at hζ hQ
  have hζ0 : ∀ y, ∀ m ∈ (blockOffsets L : Finset (ι → ℤ)),
      straighteningAngle L N (expField fun l ↦ (b l : Matrix n n ℂ)) 0 y m = 0 :=
    fun y m hm ↦ norm_le_zero_iff.1 (hζ y m hm)
  refine ⟨hζ0, fun y ↦ ?_, funext fun c ↦ norm_le_zero_iff.1 (hQ c)⟩
  unfold straighteningVertex
  rw [Finset.sum_eq_zero (hζ0 y), smul_zero, smul_zero, expUnit_zero]

/-- **lem:one-step-straightening, joint holomorphy** (YM3 L18883–18885): `ζ(e^{ib}, a)(y, x)`,
`i⁻¹ log 𝗏(e^{ib}, a)(y)` and `𝒬¹(e^{ib}, a)(c)` are holomorphic in `(b, a)` on the polydisc
`‖b‖_∞, ‖a‖_∞ < r_st`. -/
theorem analyticOnNhd_oneStepStraightening :
    (∀ y, ∀ m ∈ (blockOffsets L : Finset (ι → ℤ)), AnalyticOnNhd ℂ
      (fun p : Form ι n (ι → ZMod (L * N)) × Form ι n (ι → ZMod (L * N)) ↦
        straighteningAngle L N (expField fun l ↦ (p.1 l : Matrix n n ℂ)) p.2 y m)
      (Metric.ball 0 (straighteningRadius (Fintype.card ι) L))) ∧
    (∀ y, AnalyticOnNhd ℂ
      (fun p : Form ι n (ι → ZMod (L * N)) × Form ι n (ι → ZMod (L * N)) ↦
        (-Complex.I) • seriesLog ℂ (straighteningVertex L N
          (expField fun l ↦ (p.1 l : Matrix n n ℂ)) p.2 y : Matrix n n ℂ))
      (Metric.ball 0 (straighteningRadius (Fintype.card ι) L))) ∧
    (∀ c, AnalyticOnNhd ℂ
      (fun p : Form ι n (ι → ZMod (L * N)) × Form ι n (ι → ZMod (L * N)) ↦
        straighteningStep L N (expField fun l ↦ (p.1 l : Matrix n n ℂ)) p.2 c)
      (Metric.ball 0 (straighteningRadius (Fintype.card ι) L))) := by
  let +nondep : NormedAlgebra ℚ (Matrix n n ℂ) := .restrictScalars ℚ ℂ (Matrix n n ℂ)
  have hlin (p : Form ι n (ι → ZMod (L * N)) × Form ι n (ι → ZMod (L * N)))
      (l : LatticeLink (ι → ZMod (L * N)) ι) :
      AnalyticAt ℂ (fun q : Form ι n (ι → ZMod (L * N)) × Form ι n (ι → ZMod (L * N)) ↦
        (q.1 l : Matrix n n ℂ)) p ∧
      AnalyticAt ℂ (fun q : Form ι n (ι → ZMod (L * N)) × Form ι n (ι → ZMod (L * N)) ↦
        (q.2 l : Matrix n n ℂ)) p :=
    ⟨(((tracelessSubmodule n).subtypeL.comp (ContinuousLinearMap.proj (R := ℂ)
      (φ := fun _ ↦ tracelessSubmodule n) l)).comp
        (ContinuousLinearMap.fst ℂ _ _)).analyticAt p,
      (((tracelessSubmodule n).subtypeL.comp (ContinuousLinearMap.proj (R := ℂ)
      (φ := fun _ ↦ tracelessSubmodule n) l)).comp
        (ContinuousLinearMap.snd ℂ _ _)).analyticAt p⟩
  have hW (p : Form ι n (ι → ZMod (L * N)) × Form ι n (ι → ZMod (L * N)))
      (l : LatticeLink (ι → ZMod (L * N)) ι) :
      AnalyticAt ℂ (fun q : Form ι n (ι → ZMod (L * N)) × Form ι n (ι → ZMod (L * N)) ↦
        (expField (fun l ↦ (q.1 l : Matrix n n ℂ)) l : Matrix n n ℂ)) p := by
    have h := (exp_analytic (𝕂 := ℂ) _).comp ((hlin p l).1.fun_const_smul (c := Complex.I))
    exact h.congr (Filter.Eventually.of_forall fun q ↦ by simp [coe_expField])
  have hmem {p : Form ι n (ι → ZMod (L * N)) × Form ι n (ι → ZMod (L * N))}
      (hp : p ∈ Metric.ball 0 (straighteningRadius (Fintype.card ι) L)) :
      ‖p.1‖ < straighteningRadius (Fintype.card ι) L ∧
        ‖p.2‖ < straighteningRadius (Fintype.card ι) L := by
    rw [mem_ball_zero_iff] at hp
    exact ⟨(norm_fst_le p).trans_lt hp, (norm_snd_le p).trans_lt hp⟩
  have hangle {p : Form ι n (ι → ZMod (L * N)) × Form ι n (ι → ZMod (L * N))}
      (hp : p ∈ Metric.ball 0 (straighteningRadius (Fintype.card ι) L)) (y : ι → ZMod N)
      (m : ι → ℤ) (hm : m ∈ (blockOffsets L : Finset (ι → ℤ))) :
      AnalyticAt ℂ (fun q : Form ι n (ι → ZMod (L * N)) × Form ι n (ι → ZMod (L * N)) ↦
        straighteningAngle L N (expField fun l ↦ (q.1 l : Matrix n n ℂ)) q.2 y m) p := by
    have hr0 := straighteningRadius_pos (Fintype.card ι) L
    have hrr := (straighteningRadius_le_min (Fintype.card ι) L).1
    obtain ⟨hp1, hp2⟩ := hmem hp
    have hδ0 : 0 ≤ Real.exp (straighteningRadius (Fintype.card ι) L) - 1 := by
      linarith [Real.one_le_exp hr0.le]
    obtain ⟨h1, h2, h3, -⟩ := straighteningAngle_domain L (a := p.2)
      (norm_coe_expField_sub_one_le (Z := fun l ↦ (p.1 l : Matrix n n ℂ))
        (fun l ↦ (norm_le_pi_norm p.1 l).trans hp1.le))
      (fun l ↦ norm_le_pi_norm p.2 l) hδ0 (norm_nonneg _)
      (exp_pow_le_of_le_averageLogRadius (hp2.le.trans hrr) hrr) y hm
    have key := analyticAt_straighteningAngle L
      (E := Form ι n (ι → ZMod (L * N)) × Form ι n (ι → ZMod (L * N)))
      (fun q ↦ expField fun l ↦ (q.1 l : Matrix n n ℂ)) Prod.snd (p := p) (hW p)
      (fun l ↦ (hlin p l).2) y m
    exact key h1 h2 (h3.trans_lt (by norm_num))
  refine ⟨fun y m hm p hp ↦ hangle hp y m hm, fun y p hp ↦ ?_, fun c p hp ↦ ?_⟩
  · obtain ⟨hp1, hp2⟩ := hmem hp
    have hv := (oneStepStraightening_bounds L hp1 hp2).2.2.1 y
    have hva := (analyticAt_straighteningVertex L
      (E := Form ι n (ι → ZMod (L * N)) × Form ι n (ι → ZMod (L * N)))
      (fun q ↦ expField fun l ↦ (q.1 l : Matrix n n ℂ)) Prod.snd (p := p) y
        fun m hm ↦ hangle hp y m hm).1
    have hlog := (analyticOnNhd_seriesLog ℂ _ (by
      rw [Metric.mem_ball, dist_eq_norm]
      exact hv.1)).comp hva
    exact (hlog.fun_const_smul (c := -Complex.I)).congr
      (Filter.Eventually.of_forall fun q ↦ rfl)
  · obtain ⟨hp1, hp2⟩ := hmem hp
    have key := analyticAt_straighteningStep L
      (E := Form ι n (ι → ZMod (L * N)) × Form ι n (ι → ZMod (L * N)))
      (fun q ↦ expField fun l ↦ (q.1 l : Matrix n n ℂ)) Prod.snd (p := p) (hW p)
      (fun l ↦ (hlin p l).2) (c := c)
    exact key ((oneStepStraightening_bounds L hp1 hp2).1 c)

/-- **eq:straightening-contour-bound** (YM3 L18899–18903): for `‖b‖_∞ < r_st`, the contour
variable of `W = e^{ib}` is `W(y, x) = e^{i ζ_b(y, x)}` with `ζ_b(y, x) = ζ(1, b)(y, x)`, and
`|ζ_b(y, x)| ≤ κ_st ‖b‖_∞`. -/
theorem complexContourMean_expField_eq_exp {b : Form ι n (ι → ZMod (L * N))}
    (hb : ‖b‖ < straighteningRadius (Fintype.card ι) L) (y : ι → ZMod N) {m : ι → ℤ}
    (hm : m ∈ (blockOffsets L : Finset (ι → ℤ))) :
    complexContourMean (Pi.single · 1) (expField fun l ↦ (b l : Matrix n n ℂ))
        (torusBlockCenter L N y) m =
      exp (Complex.I • straighteningAngle L N 1 b y m) ∧
    ‖straighteningAngle L N 1 b y m‖ ≤ straighteningKappa (Fintype.card ι) L * ‖b‖ := by
  have hζ := ((oneStepStraightening_bounds L (b := 0) (a := b)
    (by rw [norm_zero]; exact straighteningRadius_pos _ L) hb).2.1 y m hm).trans
      (min_le_right _ _)
  have h1 : (expField fun l ↦ ((0 : Form ι n (ι → ZMod (L * N))) l : Matrix n n ℂ)) = 1 := by
    simpa using expField_zero_form_mul L (n := n) (N := N) 1
  rw [h1] at hζ
  refine ⟨?_, hζ⟩
  have hd := (straighteningAngle_domain L (W := 1) (a := b) (δ := 0) (ρ := ‖b‖)
    (fun _ ↦ by simp) (fun l ↦ norm_le_pi_norm b l) le_rfl (norm_nonneg _) (by
      have h := exp_pow_le_of_le_averageLogRadius (d := Fintype.card ι) (L := L) (ρ := ‖b‖)
        (ρ' := 0) (hb.le.trans (straighteningRadius_le_min _ L).1)
        (averageLogRadius_pos _ L).le
      simpa using h) y hm).2.2.1
  simp only [mul_one, complexContourMean_one, Ring.inverse_one] at hd
  have hX := hd.trans_lt (by norm_num : (1 / 1000 : ℝ) < 1)
  simp only [straighteningAngle, mul_one, complexContourMean_one, Ring.inverse_one, smul_smul,
    mul_neg, Complex.I_mul_I, neg_neg, one_smul]
  exact (exp_seriesLog hX).symm

end Straightening

end LatticeGauge.LargeField
