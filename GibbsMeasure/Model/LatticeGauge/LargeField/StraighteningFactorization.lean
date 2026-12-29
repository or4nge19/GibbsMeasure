/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.StraighteningRadius
public import GibbsMeasure.Model.LatticeGauge.LargeField.PivotChartAnalytic

/-!
# The `𝔤ᶜ` clause and the factorization of the one-step straightening

YM3/YM3_main.tex @5d883a6, lem:one-step-straightening (L18883–18891) and
eq:straightening-factorization (L18750–18755), for `W = e^{ib}` and `‖b‖_∞, ‖a‖_∞ < r_st`, at
most three colours (`#n ≤ 3`; YM3's `G = SU(2)`, L457):

* `det_coe_expField_eq_one`: the links of `e^{iZ}` for a traceless field `Z` are special;
* `det_complexContourMean_straightening`: the contour means `W(y, x)` and `W̃(y, x)` at every
  block centre are special (the `Gᶜ` clause of the mean, `Matrix.det_lieExpMean_top_eq_one`);
* `trace_straighteningAngle_eq_zero`: `ζ(W, a)(y, x) ∈ 𝔤ᶜ`;
* `det_straighteningVertex_eq_one`: `𝗏(W, a)(y) ∈ Gᶜ` and `i⁻¹ log 𝗏(W, a)(y) ∈ 𝔤ᶜ`;
* `coe_straighteningStep_eq_seriesLog`: `𝒬¹(W, a)(c) = i⁻¹ log [𝗏(c₋)⁻¹ 𝓜(W̃)(c) 𝗏(c₊) 𝓜(W)(c)⁻¹]`
  exactly (the traceless projection in `straighteningStep` is the identity: the argument is
  special and within `1` of `1`);
* `straightening_factorization`: eq:straightening-factorization,
  `𝓜(e^{ia} W)(c) = 𝗏(W, a)(c₋) e^{i𝒬¹(W, a)(c)} 𝓜(W)(c) 𝗏(W, a)(c₊)⁻¹`.

The colour bound is that of `Matrix.trace_seriesLog_eq_zero_of_det_eq_one`: a special matrix
within `1` of `1` can have a logarithm of trace `2πi` at `#n ≥ 38` (`e^{2πi/n} 1`), so the
pointwise argument does not extend; the source's `n = 2` is covered.
-/

@[expose] public section

open NormedSpace

namespace LatticeGauge.LargeField

open scoped Matrix.Norms.L2Operator

variable {ι n : Type*} [Fintype ι] [LinearOrder ι] [Fintype n] [DecidableEq n]

omit [Fintype ι] [LinearOrder ι] in
/-- The links of `e^{iZ}` for a traceless field `Z` have determinant one. -/
theorem det_coe_expField_eq_one {X : Type*} {Z : LatticeLink X ι → Matrix n n ℂ}
    (hZ : ∀ l, (Z l).trace = 0) (l : LatticeLink X ι) :
    ((expField Z l : (Matrix n n ℂ)ˣ) : Matrix n n ℂ).det = 1 := by
  simp only [coe_expField, Matrix.det_exp_l2Op, Matrix.trace_smul, hZ l, smul_zero,
    Complex.exp_zero]

omit [Fintype ι] [LinearOrder ι] in
/-- The links of `e^{ia} e^{ib}` for traceless forms are special. -/
theorem det_coe_expField_form_mul_eq_one {X : Type*} (a b : Form ι n X) (l : LatticeLink X ι) :
    (((expField (fun l ↦ (a l : Matrix n n ℂ)) * expField fun l ↦ (b l : Matrix n n ℂ)) l :
      (Matrix n n ℂ)ˣ) : Matrix n n ℂ).det = 1 := by
  rw [Pi.mul_apply, Units.val_mul, Matrix.det_mul, det_coe_expField_eq_one (fun l ↦ (a l).2),
    det_coe_expField_eq_one (fun l ↦ (b l).2), one_mul]

variable [Nonempty n] (L : ℕ) [NeZero L] {N : ℕ} [NeZero N]

/-- **The contour means of the one-step straightening are special** (YM3 L18883–18891, the `Gᶜ`
clause of I-3-28 for the contours of I-3-48; `#n ≤ 3`): for `‖b‖_∞, ‖a‖_∞ < r_st`, the averaged
contour variables `W(y, x)` of `W = e^{ib}` and `W̃(y, x)` of `W̃ = e^{ia} W` at every block centre
have determinant one. -/
theorem det_complexContourMean_straightening (hn : Fintype.card n < 4)
    {b a : Form ι n (ι → ZMod (L * N))} (hb : ‖b‖ < straighteningRadius (Fintype.card ι) L)
    (ha : ‖a‖ < straighteningRadius (Fintype.card ι) L) (y : ι → ZMod N) {m : ι → ℤ}
    (hm : m ∈ (blockOffsets L : Finset (ι → ℤ))) :
    (complexContourMean (Pi.single · 1) (expField fun l ↦ (b l : Matrix n n ℂ))
        (torusBlockCenter L N y) m).det = 1 ∧
      (complexContourMean (Pi.single · 1) (expField (fun l ↦ (a l : Matrix n n ℂ)) *
        expField fun l ↦ (b l : Matrix n n ℂ)) (torusBlockCenter L N y) m).det = 1 := by
  have hr0 := straighteningRadius_pos (Fintype.card ι) L
  have hrr := (straighteningRadius_le_min (Fintype.card ι) L).1
  have hδ0 : 0 ≤ Real.exp (straighteningRadius (Fintype.card ι) L) - 1 := by
    linarith [Real.one_le_exp hr0.le]
  obtain ⟨h1, h2, -, -⟩ := straighteningAngle_domain L (a := a)
    (norm_coe_expField_sub_one_le (Z := fun l ↦ (b l : Matrix n n ℂ))
      (fun l ↦ (norm_le_pi_norm b l).trans hb.le))
    (fun l ↦ norm_le_pi_norm a l) hδ0 (norm_nonneg _)
    (exp_pow_le_of_le_averageLogRadius (ha.le.trans hrr) hrr) y hm
  exact ⟨det_complexContourMean_eq_one _ (det_coe_expField_eq_one fun l ↦ (b l).2) _ m
      (fun Γ hΓ Γ' hΓ' ↦ (h1 Γ hΓ Γ' hΓ').le) hn,
    det_complexContourMean_eq_one _ (det_coe_expField_form_mul_eq_one a b) _ m
      (fun Γ hΓ Γ' hΓ' ↦ (h2 Γ hΓ Γ' hΓ').le) hn⟩

/-- **lem:one-step-straightening, `ζ` is `𝔤ᶜ`-valued** (YM3 L18886–18888; `#n ≤ 3`): for
`W = e^{ib}`, `‖b‖_∞, ‖a‖_∞ < r_st`, `tr ζ(W, a)(y, x) = 0`. -/
theorem trace_straighteningAngle_eq_zero (hn : Fintype.card n < 4)
    {b a : Form ι n (ι → ZMod (L * N))} (hb : ‖b‖ < straighteningRadius (Fintype.card ι) L)
    (ha : ‖a‖ < straighteningRadius (Fintype.card ι) L) (y : ι → ZMod N) {m : ι → ℤ}
    (hm : m ∈ (blockOffsets L : Finset (ι → ℤ))) :
    (straighteningAngle L N (expField fun l ↦ (b l : Matrix n n ℂ)) a y m).trace = 0 := by
  have hr0 := straighteningRadius_pos (Fintype.card ι) L
  have hrr := (straighteningRadius_le_min (Fintype.card ι) L).1
  have hδ0 : 0 ≤ Real.exp (straighteningRadius (Fintype.card ι) L) - 1 := by
    linarith [Real.one_le_exp hr0.le]
  obtain ⟨-, -, harg, -⟩ := straighteningAngle_domain L (a := a)
    (norm_coe_expField_sub_one_le (Z := fun l ↦ (b l : Matrix n n ℂ))
      (fun l ↦ (norm_le_pi_norm b l).trans hb.le))
    (fun l ↦ norm_le_pi_norm a l) hδ0 (norm_nonneg _)
    (exp_pow_le_of_le_averageLogRadius (ha.le.trans hrr) hrr) y hm
  obtain ⟨hd, hd'⟩ := det_complexContourMean_straightening L hn hb ha y hm
  have hinv : (Ring.inverse (complexContourMean (Pi.single · 1)
      (expField fun l ↦ (b l : Matrix n n ℂ)) (torusBlockCenter L N y) m)).det = 1 := by
    rw [← Matrix.nonsing_inv_eq_ringInverse, Matrix.det_nonsing_inv, hd, Ring.inverse_one]
  unfold straighteningAngle
  rw [Matrix.trace_smul, Matrix.trace_seriesLog_eq_zero_of_det_eq_one
    (harg.trans_lt (by norm_num)) (by rw [Matrix.det_mul, hd', hinv, one_mul]) hn, smul_zero]

/-- **lem:one-step-straightening, `𝗏` is `Gᶜ`-valued and `i⁻¹ log 𝗏` is `𝔤ᶜ`-valued** (YM3
L18886–18888; `#n ≤ 3`): for `W = e^{ib}`, `‖b‖_∞, ‖a‖_∞ < r_st`, `det 𝗏(W, a)(y) = 1` and
`tr (i⁻¹ log 𝗏(W, a)(y)) = 0`. -/
theorem det_straighteningVertex_eq_one (hn : Fintype.card n < 4)
    {b a : Form ι n (ι → ZMod (L * N))} (hb : ‖b‖ < straighteningRadius (Fintype.card ι) L)
    (ha : ‖a‖ < straighteningRadius (Fintype.card ι) L) (y : ι → ZMod N) :
    (straighteningVertex L N (expField fun l ↦ (b l : Matrix n n ℂ)) a y :
        Matrix n n ℂ).det = 1 ∧
      ((-Complex.I) • seriesLog ℂ (straighteningVertex L N
        (expField fun l ↦ (b l : Matrix n n ℂ)) a y : Matrix n n ℂ)).trace = 0 := by
  have hdet : (straighteningVertex L N (expField fun l ↦ (b l : Matrix n n ℂ)) a y :
      Matrix n n ℂ).det = 1 := by
    unfold straighteningVertex
    rw [coe_expUnit, Matrix.det_exp_l2Op, Matrix.trace_smul, Matrix.trace_smul,
      Matrix.trace_sum, Finset.sum_eq_zero fun m hm ↦
        trace_straighteningAngle_eq_zero L hn hb ha y hm, smul_zero, smul_zero,
      Complex.exp_zero]
  refine ⟨hdet, ?_⟩
  rw [Matrix.trace_smul, Matrix.trace_seriesLog_eq_zero_of_det_eq_one
    ((oneStepStraightening_bounds L hb ha).2.2.1 y).1 hdet hn, smul_zero]

/-- **lem:one-step-straightening, `𝒬¹` without projection** (eq:straightening-maps, YM3
L18746–18749, and the `𝔤ᶜ` clause L18886–18888; `#n ≤ 3`): for `W = e^{ib}`,
`‖b‖_∞, ‖a‖_∞ < r_st`, the argument `𝗏(c₋)⁻¹ 𝓜(W̃)(c) 𝗏(c₊) 𝓜(W)(c)⁻¹` is special, so the traceless
projection in `straighteningStep` is the identity and
`𝒬¹(W, a)(c) = i⁻¹ log [𝗏(c₋)⁻¹ 𝓜(W̃)(c) 𝗏(c₊) 𝓜(W)(c)⁻¹]`. -/
theorem coe_straighteningStep_eq_seriesLog (hn : Fintype.card n < 4)
    {b a : Form ι n (ι → ZMod (L * N))} (hb : ‖b‖ < straighteningRadius (Fintype.card ι) L)
    (ha : ‖a‖ < straighteningRadius (Fintype.card ι) L) (c : LatticeLink (ι → ZMod N) ι) :
    (straighteningStep L N (expField fun l ↦ (b l : Matrix n n ℂ)) a c : Matrix n n ℂ) =
      (-Complex.I) • seriesLog ℂ
        (((straighteningVertex L N (expField fun l ↦ (b l : Matrix n n ℂ)) a c.site)⁻¹ *
          complexBlockAverage L N (expField (fun l ↦ (a l : Matrix n n ℂ)) *
            expField fun l ↦ (b l : Matrix n n ℂ)) c *
          straighteningVertex L N (expField fun l ↦ (b l : Matrix n n ℂ)) a
            (c.site + Pi.single c.dir 1) *
          (complexBlockAverage L N (expField fun l ↦ (b l : Matrix n n ℂ)) c)⁻¹ :
            (Matrix n n ℂ)ˣ) : Matrix n n ℂ) := by
  obtain ⟨hdW, hdW', -, hX⟩ := (oneStepStraightening_bounds L hb ha).1 c
  have hM := det_coe_complexBlockAverage_eq_one
    (det_coe_expField_eq_one (Z := fun l ↦ (b l : Matrix n n ℂ)) fun l ↦ (b l).2) hdW hn
  have hM' := det_coe_complexBlockAverage_eq_one (det_coe_expField_form_mul_eq_one a b) hdW' hn
  have hv := (det_straighteningVertex_eq_one L hn hb ha c.site).1
  have hv' := (det_straighteningVertex_eq_one L hn hb ha (c.site + Pi.single c.dir 1)).1
  have hdet : ((((straighteningVertex L N (expField fun l ↦ (b l : Matrix n n ℂ)) a c.site)⁻¹ *
      complexBlockAverage L N (expField (fun l ↦ (a l : Matrix n n ℂ)) *
        expField fun l ↦ (b l : Matrix n n ℂ)) c *
      straighteningVertex L N (expField fun l ↦ (b l : Matrix n n ℂ)) a
        (c.site + Pi.single c.dir 1) *
      (complexBlockAverage L N (expField fun l ↦ (b l : Matrix n n ℂ)) c)⁻¹ :
        (Matrix n n ℂ)ˣ) : Matrix n n ℂ)).det = 1 := by
    simp only [Units.val_mul, Matrix.det_mul, det_coe_inv_eq_one hv, hM', hv',
      det_coe_inv_eq_one hM, mul_one]
  simp only [straighteningStep]
  rw [coe_toTraceless, Matrix.tracelessPartCLM_of_trace_eq_zero]
  rw [Matrix.trace_smul, Matrix.trace_seriesLog_eq_zero_of_det_eq_one hX hdet hn, smul_zero]

/-- **eq:straightening-factorization** (YM3 L18750–18755; `#n ≤ 3`): for `W = e^{ib}`,
`‖b‖_∞, ‖a‖_∞ < r_st`, `𝓜(e^{ia} W)(c) = 𝗏(W, a)(c₋) e^{i𝒬¹(W, a)(c)} 𝓜(W)(c) 𝗏(W, a)(c₊)⁻¹`. -/
theorem straightening_factorization (hn : Fintype.card n < 4)
    {b a : Form ι n (ι → ZMod (L * N))} (hb : ‖b‖ < straighteningRadius (Fintype.card ι) L)
    (ha : ‖a‖ < straighteningRadius (Fintype.card ι) L) (c : LatticeLink (ι → ZMod N) ι) :
    complexBlockAverage L N (expField (fun l ↦ (a l : Matrix n n ℂ)) *
        expField fun l ↦ (b l : Matrix n n ℂ)) c =
      straighteningVertex L N (expField fun l ↦ (b l : Matrix n n ℂ)) a c.site *
        expUnit (Complex.I • (straighteningStep L N (expField fun l ↦ (b l : Matrix n n ℂ)) a c :
          Matrix n n ℂ)) *
        complexBlockAverage L N (expField fun l ↦ (b l : Matrix n n ℂ)) c *
        (straighteningVertex L N (expField fun l ↦ (b l : Matrix n n ℂ)) a
          (c.site + Pi.single c.dir 1))⁻¹ := by
  obtain ⟨-, -, -, hX⟩ := (oneStepStraightening_bounds L hb ha).1 c
  have he : expUnit (Complex.I • (straighteningStep L N (expField fun l ↦ (b l : Matrix n n ℂ))
      a c : Matrix n n ℂ)) =
      (straighteningVertex L N (expField fun l ↦ (b l : Matrix n n ℂ)) a c.site)⁻¹ *
        complexBlockAverage L N (expField (fun l ↦ (a l : Matrix n n ℂ)) *
          expField fun l ↦ (b l : Matrix n n ℂ)) c *
        straighteningVertex L N (expField fun l ↦ (b l : Matrix n n ℂ)) a
          (c.site + Pi.single c.dir 1) *
        (complexBlockAverage L N (expField fun l ↦ (b l : Matrix n n ℂ)) c)⁻¹ := by
    ext1
    rw [coe_expUnit, coe_straighteningStep_eq_seriesLog L hn hb ha c, smul_smul, mul_neg,
      Complex.I_mul_I, neg_neg, one_smul]
    exact exp_seriesLog hX
  rw [he]
  group

end LatticeGauge.LargeField
