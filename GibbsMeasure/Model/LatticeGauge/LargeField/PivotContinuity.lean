/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.PivotBounds
public import GibbsMeasure.Model.LatticeGauge.LargeField.PivotCoefficient

/-!
# The continuity of the pivot coefficient

YM3_main.tex (upstream `5d883a6`), L38546–38552: "The pivot coefficient of the one-step derivative
is holomorphic in `ã` and equals `L⁻³` at zero. The one-step derivative bound therefore gives
`|1 - L³ m_c(e^{iã})| ≤ C_piv ‖ã‖_∞` on a fixed smaller chart, with `C_piv` depending only on
`L`."

* `analyticAt_oneStepConstraint_expField_apply`: `(ã, B) ↦ f_{e^{iã}}(B)(c)` is jointly
  holomorphic where `e^{iB} e^{iã}` and `e^{iã}` lie in the domain `𝒪'_c` of the complex branch and
  `‖W_c(B) - 1‖ < 1` (W118's `analyticAt_coe_complexBlockAverage` for both means, the inverse of a
  unit, the logarithmic series).
* `analyticOnNhd_oneStepConstraint_expField`, `analyticAt_oneStepConstraint_expField_of_joint`,
  `oneStepDerivative_expField_eq` (`ℓ_{e^{iã}} = ∂_B F(ã, 0)`), `norm_pow_smul_pivotCoefficient_le`
  (`|L^d m_c(V)| ≤ L^{d-1}/r₁`), `pow_smul_pivotCoefficient_expField_zero` (`= 1` at `0`),
  `analyticOnNhd_pow_smul_pivotCoefficient_expField_apply`.
* `norm_one_sub_pow_smul_pivotCoefficient_le`: **reduction of the continuity bound** (L38549–38552)
  to the chart hypothesis of L38826–38829 on a chart `sup |ã| < ς`: if for every such `ã` the
  domain conditions hold on `sup |B| < r₁` and `|f_{e^{iã}}| ≤ 1` there, then for odd `L` and
  `sup |ã| ≤ ς/2`, `|1 - L^d m_c(e^{iã})| ≤ C_piv sup |ã|` with `C_piv = 2 L^{d-1}/(r₁ ς)` (`d` the
  number of directions; `L³` at `d = 3`): `ã ↦ L^d m_c(e^{iã})` is holomorphic on the chart
  (a continuous linear image of the derivative of the joint chart), bounded by `L^{d-1}/r₁` (the
  one-step derivative bound `‖ℓ_V‖ ≤ r₁⁻¹`), equal to `1` at `0` (`pivotCoefficient_one`), and
  Lipschitz with constant `2 L^{d-1}/(r₁ ς)` on the half chart (Cauchy).

The chart hypothesis at the source's radii is proved on the chart `V = e^{iã}`, `sup |ã| < r_*`,
`sup |B| < r_*` (`oneStepChart_domain`, `norm_oneStepConstraint_expField_le`, PivotChartRadius),
where the bound holds unconditionally
(`norm_one_sub_pow_smul_pivotCoefficient_le_averageLogRadius`); at a unitary gauge `h` of the
source's `V^h = e^{iã}` the coefficient is conjugated by two unitary adjoint actions
(`pivotCoefficient_of_gaugeTransform_eq_on`, PivotChartGauge).
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator
open Filter Topology Metric

namespace LatticeGauge.LargeField

variable {ι n : Type*} [Fintype ι] [LinearOrder ι] [Fintype n] [DecidableEq n] {L N : ℕ}
  [NeZero L] [NeZero N]

open NormedSpace in
/-- **The joint chart at one coarse bond is holomorphic** (L38826–38836, L38546–38548): where
`e^{iB} e^{iã}` and `e^{iã}` lie in `𝒪'_c` and `‖W_c(B) - 1‖ < 1`, the map
`(ã, B) ↦ f_{e^{iã}}(B)(c)` is holomorphic at `(ã, B)`. -/
theorem analyticAt_oneStepConstraint_expField_apply
    {p : Form ι n (ι → ZMod (L * N)) × Form ι n (ι → ZMod (L * N))}
    {c : LatticeLink (ι → ZMod N) ι}
    (hB : (fun l ↦ expUnit (Complex.I • (p.2 l : Matrix n n ℂ)) *
      expField (fun l ↦ (p.1 l : Matrix n n ℂ)) l) ∈
        complexBlockAverageDomain (Matrix n n ℂ) L N c)
    (hV : expField (fun l ↦ (p.1 l : Matrix n n ℂ)) ∈
      complexBlockAverageDomain (Matrix n n ℂ) L N c)
    (hW : ‖(oneStepRatio L N (expField fun l ↦ (p.1 l : Matrix n n ℂ)) p.2 c : Matrix n n ℂ) -
      1‖ < 1) :
    AnalyticAt ℂ (fun q : Form ι n (ι → ZMod (L * N)) × Form ι n (ι → ZMod (L * N)) ↦
      oneStepConstraint L N (expField fun l ↦ (q.1 l : Matrix n n ℂ)) q.2 c) p := by
  rcases isEmpty_or_nonempty n with hn | hn
  · have h : (fun q : Form ι n (ι → ZMod (L * N)) × Form ι n (ι → ZMod (L * N)) ↦
        oneStepConstraint L N (expField fun l ↦ (q.1 l : Matrix n n ℂ)) q.2 c) = fun _ ↦ 0 :=
      funext fun _ ↦ Subsingleton.elim _ _
    rw [h]
    exact analyticAt_const
  set G : Form ι n (ι → ZMod (L * N)) × Form ι n (ι → ZMod (L * N)) →
      LatticeLink (ι → ZMod (L * N)) ι → (Matrix n n ℂ)ˣ :=
    fun q l ↦ expUnit (Complex.I • (q.2 l : Matrix n n ℂ)) *
      expField (fun l ↦ (q.1 l : Matrix n n ℂ)) l with hGdef
  set G' : Form ι n (ι → ZMod (L * N)) × Form ι n (ι → ZMod (L * N)) →
      LatticeLink (ι → ZMod (L * N)) ι → (Matrix n n ℂ)ˣ :=
    fun q ↦ expField (fun l ↦ (q.1 l : Matrix n n ℂ)) with hG'def
  have hlin : ∀ (π : Form ι n (ι → ZMod (L * N)) × Form ι n (ι → ZMod (L * N)) →L[ℂ]
      Form ι n (ι → ZMod (L * N))) (l : LatticeLink (ι → ZMod (L * N)) ι),
      AnalyticAt ℂ (fun q ↦ exp (Complex.I • (π q l : Matrix n n ℂ))) p := by
    intro π l
    have h1 := ((Complex.I • (tracelessSubmodule n).subtypeL).comp
      ((ContinuousLinearMap.proj (R := ℂ)
        (φ := fun _ : LatticeLink (ι → ZMod (L * N)) ι ↦ tracelessSubmodule n) l).comp
          π)).analyticAt p
    exact (exp_analytic (𝕂 := ℂ) _).comp h1
  have hG' : ∀ l, AnalyticAt ℂ (fun q ↦ (G' q l : Matrix n n ℂ)) p := by
    intro l
    refine (hlin (ContinuousLinearMap.fst ℂ _ _) l).congr (Eventually.of_forall fun q ↦ ?_)
    simp [hG'def]
  have hG : ∀ l, AnalyticAt ℂ (fun q ↦ (G q l : Matrix n n ℂ)) p := by
    intro l
    refine ((hlin (ContinuousLinearMap.snd ℂ _ _) l).mul
      (hlin (ContinuousLinearMap.fst ℂ _ _) l)).congr (Eventually.of_forall fun q ↦ ?_)
    simp [hGdef, Units.val_mul, coe_expUnit]
  have hM := analyticAt_coe_complexBlockAverage (c := c) G hG hB
  have hM' := analyticAt_coe_complexBlockAverage (c := c) G' hG' hV
  have hI := AnalyticAt.comp (g := Ring.inverse)
    (f := fun q ↦ ((complexBlockAverage L N (G' q) c : (Matrix n n ℂ)ˣ) : Matrix n n ℂ))
    (analyticAt_inverse (𝕜 := ℂ) (complexBlockAverage L N (G' p) c)) hM'
  have hR := hM.mul hI
  have hp : ((complexBlockAverage L N (G p) c : (Matrix n n ℂ)ˣ) : Matrix n n ℂ) *
      Ring.inverse ((complexBlockAverage L N (G' p) c : (Matrix n n ℂ)ˣ) : Matrix n n ℂ) =
        (oneStepRatio L N (expField fun l ↦ (p.1 l : Matrix n n ℂ)) p.2 c : Matrix n n ℂ) := by
    rw [Ring.inverse_unit, ← Units.val_mul]
    rfl
  have hlog := (analyticOnNhd_seriesLog ℂ _ (by
    rw [Metric.mem_ball, dist_eq_norm]
    change ‖((complexBlockAverage L N (G p) c : (Matrix n n ℂ)ˣ) : Matrix n n ℂ) *
      Ring.inverse ((complexBlockAverage L N (G' p) c : (Matrix n n ℂ)ˣ) : Matrix n n ℂ) - 1‖ < 1
    rw [hp]
    exact hW)).comp hR
  have hT := ((toTraceless n).analyticAt _).comp (hlog.const_smul (c := -Complex.I))
  refine hT.congr (Eventually.of_forall fun q ↦ ?_)
  simp only [Pi.mul_apply, Function.comp_apply, Pi.smul_apply, oneStepConstraint, hGdef,
    hG'def, Ring.inverse_unit, Units.val_mul]

omit [NeZero N] in
/-- `L^d m_c(V) X = (L^d / L) (L m_c(V) X)`. -/
theorem pow_smul_pivotCoefficient_apply (V : LatticeLink (ι → ZMod (L * N)) ι → (Matrix n n ℂ)ˣ)
    (c : LatticeLink (ι → ZMod N) ι) (X : tracelessSubmodule n) :
    (((L : ℂ) ^ Fintype.card ι) • pivotCoefficient L N V c) X =
      ((L : ℂ) ^ Fintype.card ι / L) • (((L : ℂ) • pivotCoefficient L N V c) X) := by
  have hL : (L : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne L)
  rw [_root_.smul_apply, _root_.smul_apply, smul_smul, div_mul_cancel₀ _ hL]

/-- **The joint chart is holomorphic on the product chart** (L38546–38548, L38826–38836): under
the domain conditions of the complex branch for `sup |ã| < ς`, `sup |B| < r₁` and every coarse
bond, `(ã, B) ↦ f_{e^{iã}}(B)` is holomorphic there. -/
theorem analyticOnNhd_oneStepConstraint_expField {r₁ ς : ℝ} (hr₁ : 0 < r₁)
    (hdom : ∀ ã ∈ ball (0 : Form ι n (ι → ZMod (L * N))) ς,
      ∀ B ∈ ball (0 : Form ι n (ι → ZMod (L * N))) r₁, ∀ c : LatticeLink (ι → ZMod N) ι,
        (fun l ↦ expUnit (Complex.I • (B l : Matrix n n ℂ)) *
          expField (fun l ↦ (ã l : Matrix n n ℂ)) l) ∈
            complexBlockAverageDomain (Matrix n n ℂ) L N c ∧
        ‖(oneStepRatio L N (expField fun l ↦ (ã l : Matrix n n ℂ)) B c : Matrix n n ℂ) - 1‖ < 1) :
    AnalyticOnNhd ℂ (fun q : Form ι n (ι → ZMod (L * N)) × Form ι n (ι → ZMod (L * N)) ↦
      oneStepConstraint L N (expField fun l ↦ (q.1 l : Matrix n n ℂ)) q.2)
        (ball 0 ς ×ˢ ball 0 r₁) := by
  have hV0 : ∀ a : Form ι n (ι → ZMod (L * N)),
      (fun l ↦ expUnit (Complex.I • (((0 : Form ι n (ι → ZMod (L * N))) l :
        tracelessSubmodule n) : Matrix n n ℂ)) * expField (fun l ↦ (a l : Matrix n n ℂ)) l) =
          expField (fun l ↦ (a l : Matrix n n ℂ)) := fun a ↦ funext fun l ↦ by simp
  rintro ⟨a, B⟩ ⟨ha, hB⟩
  refine analyticAt_pi_iff.2 fun c' ↦ ?_
  obtain ⟨h1, h2⟩ := hdom a ha B hB c'
  have hVc := (hdom a ha 0 (mem_ball_self hr₁) c').1
  rw [hV0] at hVc
  exact analyticAt_oneStepConstraint_expField_apply (p := (a, B)) h1 hVc h2

/-- **The slices of a holomorphic joint chart**: if the joint chart is holomorphic at `(ã, B)`, so
is `f_{e^{iã}}` at `B`. -/
theorem analyticAt_oneStepConstraint_expField_of_joint
    {a B : Form ι n (ι → ZMod (L * N))}
    (h : AnalyticAt ℂ (fun q : Form ι n (ι → ZMod (L * N)) × Form ι n (ι → ZMod (L * N)) ↦
      oneStepConstraint L N (expField fun l ↦ (q.1 l : Matrix n n ℂ)) q.2) (a, B)) :
    AnalyticAt ℂ (oneStepConstraint L N (expField fun l ↦ (a l : Matrix n n ℂ))) B :=
  h.comp (analyticAt_const.prod analyticAt_id)

/-- **The one-step derivative is the partial derivative of the joint chart**: where the joint
chart is holomorphic at `(ã, 0)`, `ℓ_{e^{iã}} = ∂_B F(ã, 0)`. -/
theorem oneStepDerivative_expField_eq {a : Form ι n (ι → ZMod (L * N))}
    (h : AnalyticAt ℂ (fun q : Form ι n (ι → ZMod (L * N)) × Form ι n (ι → ZMod (L * N)) ↦
      oneStepConstraint L N (expField fun l ↦ (q.1 l : Matrix n n ℂ)) q.2) (a, 0)) :
    oneStepDerivative L N (expField fun l ↦ (a l : Matrix n n ℂ)) =
      (fderiv ℂ (fun q : Form ι n (ι → ZMod (L * N)) × Form ι n (ι → ZMod (L * N)) ↦
        oneStepConstraint L N (expField fun l ↦ (q.1 l : Matrix n n ℂ)) q.2) (a, 0)).comp
          (ContinuousLinearMap.inr ℂ (Form ι n (ι → ZMod (L * N)))
            (Form ι n (ι → ZMod (L * N)))) := by
  have hc := h.differentiableAt.hasFDerivAt.comp (0 : Form ι n (ι → ZMod (L * N)))
    (hasFDerivAt_prodMk_right a (0 : Form ι n (ι → ZMod (L * N))))
  rw [oneStepDerivative_eq_fderiv _
    (analyticAt_oneStepConstraint_expField_of_joint h).differentiableAt]
  exact hc.fderiv

/-- **The bound `|L^d m_c(e^{iã})| ≤ L^{d-1}/r₁`** from the one-step derivative bound
`‖ℓ_V‖ ≤ r₁⁻¹` (`f_{e^{iã}}` holomorphic and bounded by `1` on `sup |B| < r₁`). -/
theorem norm_pow_smul_pivotCoefficient_le (V : LatticeLink (ι → ZMod (L * N)) ι → (Matrix n n ℂ)ˣ)
    {r₁ : ℝ} (hr₁ : 0 < r₁) (hf : DifferentiableOn ℂ (oneStepConstraint L N V) (ball 0 r₁))
    (hM : ∀ B ∈ ball 0 r₁, ‖oneStepConstraint L N V B‖ ≤ 1) (c : LatticeLink (ι → ZMod N) ι) :
    ‖((L : ℂ) ^ Fintype.card ι) • pivotCoefficient L N V c‖ ≤
      (L : ℝ) ^ Fintype.card ι / L / r₁ := by
  have hL0 : (0 : ℝ) < L := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne L))
  have hℓb := norm_oneStepDerivative_le V hr₁ hf hM
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun X ↦ ?_
  rw [pow_smul_pivotCoefficient_apply, smul_pivotCoefficient_apply, norm_smul]
  have hn : ‖(L : ℂ) ^ Fintype.card ι / L‖ = (L : ℝ) ^ Fintype.card ι / L := by
    rw [norm_div, norm_pow, Complex.norm_natCast]
  rw [hn]
  calc (L : ℝ) ^ Fintype.card ι / L *
        ‖oneStepDerivative L N V (Pi.single (pivotLink L N c) X) c‖
      ≤ (L : ℝ) ^ Fintype.card ι / L * ‖oneStepDerivative L N V (Pi.single (pivotLink L N c) X)‖ :=
        mul_le_mul_of_nonneg_left (norm_le_pi_norm _ c) (by positivity)
    _ ≤ (L : ℝ) ^ Fintype.card ι / L * (1 / r₁ * ‖X‖) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        calc _ ≤ ‖oneStepDerivative L N V‖ *
              ‖(Pi.single (pivotLink L N c) X : Form ι n (ι → ZMod (L * N)))‖ :=
              ContinuousLinearMap.le_opNorm _ _
          _ ≤ 1 / r₁ * ‖X‖ := by
              rw [Pi.norm_single]
              exact mul_le_mul_of_nonneg_right hℓb (norm_nonneg _)
    _ = (L : ℝ) ^ Fintype.card ι / L / r₁ * ‖X‖ := by ring

/-- **`L^d m_c(e^{i·0}) = 1`** (L38548; `pivotCoefficient_one`, odd `L`). -/
theorem pow_smul_pivotCoefficient_expField_zero (hL : Odd L) (c : LatticeLink (ι → ZMod N) ι) :
    ((L : ℂ) ^ Fintype.card ι) •
      pivotCoefficient L N (expField fun l ↦ (((0 : Form ι n (ι → ZMod (L * N))) l :
        tracelessSubmodule n) : Matrix n n ℂ)) c = 1 := by
  have hLc : (L : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne L)
  have h1 : (expField fun l ↦ (((0 : Form ι n (ι → ZMod (L * N))) l : tracelessSubmodule n) :
      Matrix n n ℂ)) = (1 : LatticeLink (ι → ZMod (L * N)) ι → (Matrix n n ℂ)ˣ) := by
    funext l
    ext1
    simp
  rw [h1, pivotCoefficient_one hL c, smul_smul, mul_inv_cancel₀ (pow_ne_zero _ hLc), one_smul]

/-- **`ã ↦ L^d m_c(e^{iã}) X` is holomorphic on the chart** where the joint chart is holomorphic
on the product chart: it is `(L^d / L) (∂_B F(ã, 0) (δ_{b₀(c)} X))(c)`
(`smul_pivotCoefficient_apply`, `oneStepDerivative_expField_eq`), a continuous linear image of
the derivative of the joint chart at `(ã, 0)`. -/
theorem analyticOnNhd_pow_smul_pivotCoefficient_expField_apply {r₁ ς : ℝ} (hr₁ : 0 < r₁)
    (hF : AnalyticOnNhd ℂ (fun q : Form ι n (ι → ZMod (L * N)) × Form ι n (ι → ZMod (L * N)) ↦
      oneStepConstraint L N (expField fun l ↦ (q.1 l : Matrix n n ℂ)) q.2)
        (ball 0 ς ×ˢ ball 0 r₁)) (c : LatticeLink (ι → ZMod N) ι) (X : tracelessSubmodule n) :
    AnalyticOnNhd ℂ (fun a : Form ι n (ι → ZMod (L * N)) ↦ (((L : ℂ) ^ Fintype.card ι) •
      pivotCoefficient L N (expField fun l ↦ (a l : Matrix n n ℂ)) c) X) (ball 0 ς) := by
  intro a ha
  have hmem : ∀ a' ∈ ball (0 : Form ι n (ι → ZMod (L * N))) ς,
      (a', (0 : Form ι n (ι → ZMod (L * N)))) ∈ ball (0 : Form ι n (ι → ZMod (L * N))) ς ×ˢ
        ball (0 : Form ι n (ι → ZMod (L * N))) r₁ := fun a' ha' ↦ ⟨ha', mem_ball_self hr₁⟩
  have h1 : AnalyticAt ℂ (fun a' : Form ι n (ι → ZMod (L * N)) ↦
      (a', (0 : Form ι n (ι → ZMod (L * N))))) a := analyticAt_id.prod analyticAt_const
  have h3 := AnalyticAt.comp (g := fderiv ℂ (fun q : Form ι n (ι → ZMod (L * N)) ×
      Form ι n (ι → ZMod (L * N)) ↦
        oneStepConstraint L N (expField fun l ↦ (q.1 l : Matrix n n ℂ)) q.2))
    (f := fun a' : Form ι n (ι → ZMod (L * N)) ↦ (a', (0 : Form ι n (ι → ZMod (L * N)))))
    (hF.fderiv _ (hmem a ha)) h1
  have h4 := ((((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : LatticeLink (ι → ZMod N) ι ↦
    tracelessSubmodule n) c).comp (ContinuousLinearMap.apply ℂ (Form ι n (ι → ZMod N))
      ((0 : Form ι n (ι → ZMod (L * N))),
        (Pi.single (pivotLink L N c) X : Form ι n (ι → ZMod (L * N)))))).analyticAt _).comp
          h3).const_smul (c := (L : ℂ) ^ Fintype.card ι / L)
  refine h4.congr (Filter.eventually_of_mem (isOpen_ball.mem_nhds ha) fun a' ha' ↦ ?_)
  simp only [Pi.smul_apply, Function.comp_apply]
  rw [pow_smul_pivotCoefficient_apply, smul_pivotCoefficient_apply,
    oneStepDerivative_expField_eq (hF _ (hmem a' ha'))]
  rfl

/-- **Reduction of the continuity bound of the pivot coefficient** (L38549–38552) to the chart
hypothesis of L38826–38829 on the chart `sup |ã| < ς` (odd `L`): if for every `ã` of the chart
and every `B` with `sup |B| < r₁`, `e^{iB} e^{iã}` lies in `𝒪'_c` with `‖W_c(B) - 1‖ < 1` (every
coarse bond `c`) and `|f_{e^{iã}}(B)| ≤ 1`, then on the half chart `sup |ã| ≤ ς/2`,
`|1 - L^d m_c(e^{iã})| ≤ C_piv sup |ã|`, `C_piv = 2 L^{d-1}/(r₁ ς)`, `d` the number of directions
(`L³` at `d = 3`), a constant depending only on `L` once `r₁, ς` are. -/
theorem norm_one_sub_pow_smul_pivotCoefficient_le (hL : Odd L) {r₁ ς : ℝ} (hr₁ : 0 < r₁)
    (hς : 0 < ς)
    (hdom : ∀ ã ∈ ball (0 : Form ι n (ι → ZMod (L * N))) ς,
      ∀ B ∈ ball (0 : Form ι n (ι → ZMod (L * N))) r₁, ∀ c : LatticeLink (ι → ZMod N) ι,
        (fun l ↦ expUnit (Complex.I • (B l : Matrix n n ℂ)) *
          expField (fun l ↦ (ã l : Matrix n n ℂ)) l) ∈
            complexBlockAverageDomain (Matrix n n ℂ) L N c ∧
        ‖(oneStepRatio L N (expField fun l ↦ (ã l : Matrix n n ℂ)) B c : Matrix n n ℂ) - 1‖ < 1)
    (hM : ∀ ã ∈ ball (0 : Form ι n (ι → ZMod (L * N))) ς,
      ∀ B ∈ ball (0 : Form ι n (ι → ZMod (L * N))) r₁,
        ‖oneStepConstraint L N (expField fun l ↦ (ã l : Matrix n n ℂ)) B‖ ≤ 1)
    (c : LatticeLink (ι → ZMod N) ι) {ã : Form ι n (ι → ZMod (L * N))} (hã : ‖ã‖ ≤ ς / 2) :
    ‖1 - ((L : ℂ) ^ Fintype.card ι) •
        pivotCoefficient L N (expField fun l ↦ (ã l : Matrix n n ℂ)) c‖ ≤
      2 * ((L : ℝ) ^ Fintype.card ι / L / r₁) / ς * ‖ã‖ := by
  have hF := analyticOnNhd_oneStepConstraint_expField (ς := ς) hr₁ hdom
  have hgb : ∀ a ∈ ball (0 : Form ι n (ι → ZMod (L * N))) ς,
      ‖((L : ℂ) ^ Fintype.card ι) •
        pivotCoefficient L N (expField fun l ↦ (a l : Matrix n n ℂ)) c‖ ≤
          (L : ℝ) ^ Fintype.card ι / L / r₁ := fun a ha ↦
    norm_pow_smul_pivotCoefficient_le _ hr₁ (fun B hB ↦
      (analyticAt_oneStepConstraint_expField_of_joint (hF _ ⟨ha, hB⟩)).differentiableAt
        |>.differentiableWithinAt) (hM a ha) c
  have hg0 := pow_smul_pivotCoefficient_expField_zero (N := N) (n := n) hL c
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun X ↦ ?_
  have hXan := analyticOnNhd_pow_smul_pivotCoefficient_expField_apply hr₁ hF c X
  have hXb : ∀ a ∈ ball (0 : Form ι n (ι → ZMod (L * N))) ς,
      ‖(((L : ℂ) ^ Fintype.card ι) •
        pivotCoefficient L N (expField fun l ↦ (a l : Matrix n n ℂ)) c) X‖ ≤
          (L : ℝ) ^ Fintype.card ι / L / r₁ * ‖X‖ := fun a ha ↦
    (ContinuousLinearMap.le_opNorm _ X).trans (mul_le_mul_of_nonneg_right (hgb a ha)
      (norm_nonneg X))
  have h := norm_sub_le_of_ball_zero hς hXan hXb hã
    (y := (0 : Form ι n (ι → ZMod (L * N)))) (by rw [norm_zero]; positivity)
  have h0X : (((L : ℂ) ^ Fintype.card ι) • pivotCoefficient L N
      (expField fun l ↦ (((0 : Form ι n (ι → ZMod (L * N))) l : tracelessSubmodule n) :
        Matrix n n ℂ)) c) X = X := by
    rw [hg0, one_apply_eq_self]
  rw [h0X, sub_zero] at h
  rw [_root_.sub_apply, one_apply_eq_self, norm_sub_rev]
  calc _ ≤ 2 * ((L : ℝ) ^ Fintype.card ι / L / r₁ * ‖X‖) / ς * ‖ã‖ := h
    _ = 2 * ((L : ℝ) ^ Fintype.card ι / L / r₁) / ς * ‖ã‖ * ‖X‖ := by ring

end LatticeGauge.LargeField
