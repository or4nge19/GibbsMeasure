/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.FluctuationForm
public import GibbsMeasure.Model.LatticeGauge.LargeField.StepReality
public import GibbsMeasure.Model.LatticeGauge.LargeField.MeanDomain
public import GibbsMeasure.Mathlib.Analysis.Calculus.FDeriv.Semiconj
public import GibbsMeasure.Mathlib.Analysis.Normed.Algebra.ExpBarycenter.SeriesMean
public import Mathlib.Topology.Algebra.Module.Star

/-!
# The real structure of the one-step chart at the flat field

YM3_main.tex (upstream `5d883a6`), L59285–59286: "The real logarithm series and the real pivot
value give reality" — the reality of the normalizer forms `𝖠_Y(P₀)` ((II-45-65)). The carrier's
real structure is the involution `Θ` of `Reality.lean`, `u ↦ (u⋆)⁻¹` on the units
(`unitsConjHom`) and the adjoint on the Lie-algebra forms. This file carries `Θ` through the
one-step objects of `PivotChart` and `FluctuationForm` at the flat block field `V = 1`.

* `slStar`, `formStar`: the adjoint on `𝔰𝔩(n, ℂ)` and pointwise on the fields
  `α → 𝔰𝔩(n, ℂ)` (the forms), real continuous linear involutions, antilinear
  (`slStar_smul`, `formStar_smul`); `colourPairing_star`: `⟨X⋆, Y⋆⟩ = conj ⟨X, Y⟩`;
  `toTraceless_star`: the traceless part commutes with the adjoint.
* The hypotheses of `StepReality`'s `complexBlockAverage_unitsConjHom` (`𝓜(ΘU) = Θ 𝓜(U)`,
  I-3-53) and of `seriesLog_coe_unitsConjHom` near the flat field:
  `eventually_complexBlockLoop_expField`, `eventually_complexBlockAverage_expField`,
  `eventually_complexContourMean_expField` (the loops, averages and contour means of `e^{iB}` lie
  in the disc `‖· - 1‖ < 1` with `‖log ·‖ < log 2` for `B` near `0`, by W118's holomorphy).
* At `V = 1`: `contourRatio_one_formStar`, `eventually_contourLog_one_formStar`,
  `contourDerivative_one_formStar` (`b_1(B⋆) = b_1(B)⋆`), `contourGaugeForm_one_formStar`
  (`G_1^{(2)}(B₁⋆, B₂⋆) = conj G_1^{(2)}(B₁, B₂)`), `eventually_oneStepConstraint_one_formStar`
  (`f_1(B⋆) = f_1(B)⋆` near `0`), hence by the semiconjugation of derivatives
  (`fderiv_apply_semiconj`, `fderiv_fderiv_apply_semiconj`) `oneStepDerivative_one_formStar`
  (`ℓ_1`), `oneStepLinearAverage_one_formStar` (`Q_1`), `pivotCoefficient_one_slStar` (`m_c(1)`),
  `pivotInverse_one_slStar` (`H_1`, the native `Ring.inverse` through `ringInverse_apply_slStar`),
  `pivotRightInverse_one_formStar` (`𝗁_1`), `pivotElimination_one_formStar` (`𝖢_1`),
  `oneStepSecondDerivative_one_formStar` (`C_1^{(2)}`) and `pivotSecondCorrection_one_formStar`
  (`𝖣_1^{(2)}`): every one-step operator of the fluctuation form at the flat field intertwines
  the adjoints.

The statements are for the total definitions (native `fderiv` of each component of the chart,
`Ring.inverse`); no differentiability hypothesis is needed (`fderiv_apply_semiconj`). Consumer:
the background system and the regional forms at `P₀ = (𝟏, 0)` (`StepRealityBackground`,
`StepRealityNormalizer`).
-/

@[expose] public section

open NormedSpace Filter Topology Finset
open scoped ComplexConjugate

namespace LatticeGauge.LargeField

open scoped Matrix.Norms.L2Operator

/-! ### The adjoint on `𝔰𝔩(n, ℂ)` and on the forms -/

section Star

variable {n : Type*} [Fintype n] [DecidableEq n]

variable (n) in
/-- **The adjoint on `𝔰𝔩(n, ℂ)`**, a real continuous linear involution (antilinear over `ℂ`,
`slStar_smul`); the real structure of the Lie-algebra forms (`tripleConj`, `configPairConj`). -/
noncomputable def slStar : tracelessSubmodule n →L[ℝ] tracelessSubmodule n where
  toFun X := ⟨star (X : Matrix n n ℂ), star_mem_tracelessSubmodule X.2⟩
  map_add' X Y := Subtype.ext (star_add _ _)
  map_smul' r X := Subtype.ext (by
    simp only [RingHom.id_apply, Submodule.coe_smul_of_tower]
    rw [← Complex.coe_smul, ← Complex.coe_smul, star_smul, Complex.star_def,
      Complex.conj_ofReal])
  cont := continuous_induced_rng.2 (continuous_star.comp continuous_subtype_val)

@[simp]
theorem coe_slStar_apply (X : tracelessSubmodule n) :
    (slStar n X : Matrix n n ℂ) = star (X : Matrix n n ℂ) :=
  rfl

theorem slStar_smul (c : ℂ) (X : tracelessSubmodule n) :
    slStar n (c • X) = conj c • slStar n X :=
  Subtype.ext (star_smul c (X : Matrix n n ℂ))

@[simp]
theorem slStar_slStar (X : tracelessSubmodule n) : slStar n (slStar n X) = X :=
  Subtype.ext (star_star _)

variable (n) in
/-- **The pointwise adjoint on the fields** `α → 𝔰𝔩(n, ℂ)` (the forms of a torus, the nonpivot
fields, the site, bond, top and row fields of a background system), a real continuous linear
involution, antilinear over `ℂ`. -/
noncomputable def formStar (α : Type*) :
    (α → tracelessSubmodule n) →L[ℝ] (α → tracelessSubmodule n) :=
  ContinuousLinearMap.pi fun a ↦ (slStar n).comp
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : α ↦ tracelessSubmodule n) a)

@[simp]
theorem formStar_apply {α : Type*} (f : α → tracelessSubmodule n) (a : α) :
    formStar n α f a = slStar n (f a) :=
  rfl

theorem formStar_smul {α : Type*} (c : ℂ) (f : α → tracelessSubmodule n) :
    formStar n α (c • f) = conj c • formStar n α f :=
  funext fun a ↦ slStar_smul c (f a)

@[simp]
theorem formStar_formStar {α : Type*} (f : α → tracelessSubmodule n) :
    formStar n α (formStar n α f) = f :=
  funext fun a ↦ slStar_slStar (f a)

theorem formStar_involutive (α : Type*) : Function.Involutive (formStar n α) :=
  formStar_formStar

theorem formStar_single {α : Type*} [DecidableEq α] (a : α) (X : tracelessSubmodule n) :
    formStar n α (Pi.single a X) = Pi.single a (slStar n X) := by
  funext b
  rw [formStar_apply]
  by_cases h : b = a
  · subst h
    simp
  · simp [Pi.single_eq_of_ne h]

/-- The colour pairing `⟨X, Y⟩ = ½ tr (XY)` is conjugated by the adjoint. -/
theorem colourPairing_star (X Y : Matrix n n ℂ) :
    colourPairing n (star X) (star Y) = conj (colourPairing n X Y) := by
  rw [colourPairing_apply, colourPairing_apply, Matrix.star_eq_conjTranspose,
    Matrix.star_eq_conjTranspose, ← Matrix.conjTranspose_mul, Matrix.trace_conjTranspose,
    Matrix.trace_mul_comm, map_mul, map_div₀, map_one, map_ofNat]
  rfl

/-- The traceless part commutes with the adjoint (`tr a⋆ = conj (tr a)`). -/
theorem _root_.Matrix.tracelessPartCLM_star (a : Matrix n n ℂ) :
    Matrix.tracelessPartCLM n (star a) = star (Matrix.tracelessPartCLM n a) := by
  simp only [Matrix.tracelessPartCLM_apply, star_sub, star_smul, star_one,
    Matrix.star_eq_conjTranspose, Matrix.trace_conjTranspose, star_div₀, star_natCast]

theorem toTraceless_star (a : Matrix n n ℂ) :
    toTraceless n (star a) = slStar n (toTraceless n a) :=
  Subtype.ext (by
    rw [coe_toTraceless, coe_slStar_apply, coe_toTraceless, Matrix.tracelessPartCLM_star])

/-- **The native inverses of adjoint-conjugate endomorphisms of `𝔰𝔩(n, ℂ)` are
adjoint-conjugate** (`0` off the units): if `T′(X⋆) = (T X)⋆`, then `T′⁻¹(X⋆) = (T⁻¹ X)⋆`; a unit
`T` gives the unit `T′` with inverse `X ↦ (T⁻¹ X⋆)⋆` (`semiconjCLM`), and conversely. -/
theorem ringInverse_apply_slStar {T T' : tracelessSubmodule n →L[ℂ] tracelessSubmodule n}
    (hT : ∀ X, T' (slStar n X) = slStar n (T X)) (X : tracelessSubmodule n) :
    Ring.inverse T' (slStar n X) = slStar n (Ring.inverse T X) := by
  have hT₂ : ∀ X, T (slStar n X) = slStar n (T' X) := fun X ↦ by
    rw [← slStar_slStar (T (slStar n X)), ← hT, slStar_slStar]
  have key : ∀ {S S' : tracelessSubmodule n →L[ℂ] tracelessSubmodule n},
      (∀ X, S' (slStar n X) = slStar n (S X)) → IsUnit S →
        IsUnit S' ∧ ∀ X, Ring.inverse S' (slStar n X) = slStar n (Ring.inverse S X) := by
    intro S S' hS hu
    obtain ⟨u, rfl⟩ := hu
    have hmul (Y : tracelessSubmodule n) :
        (u : tracelessSubmodule n →L[ℂ] tracelessSubmodule n)
          ((↑u⁻¹ : tracelessSubmodule n →L[ℂ] tracelessSubmodule n) Y) = Y :=
      congrArg (fun T : tracelessSubmodule n →L[ℂ] tracelessSubmodule n ↦ T Y) (Units.mul_inv u)
    have hmul' (Y : tracelessSubmodule n) :
        (↑u⁻¹ : tracelessSubmodule n →L[ℂ] tracelessSubmodule n)
          ((u : tracelessSubmodule n →L[ℂ] tracelessSubmodule n) Y) = Y :=
      congrArg (fun T : tracelessSubmodule n →L[ℂ] tracelessSubmodule n ↦ T Y) (Units.inv_mul u)
    have hS' (v : tracelessSubmodule n) :
        slStar n (S' v) = (u : tracelessSubmodule n →L[ℂ] tracelessSubmodule n) (slStar n v) := by
      have h := hS (slStar n v)
      rw [slStar_slStar] at h
      rw [h, slStar_slStar]
    let R : tracelessSubmodule n →L[ℂ] tracelessSubmodule n :=
      semiconjCLM slStar_smul slStar_smul (↑u⁻¹ : tracelessSubmodule n →L[ℂ] tracelessSubmodule n)
    have h1 : S' * R = 1 := ContinuousLinearMap.ext fun v ↦ by
      change S' (slStar n ((↑u⁻¹ : tracelessSubmodule n →L[ℂ] tracelessSubmodule n)
        (slStar n v))) = v
      rw [hS, hmul, slStar_slStar]
    have h2 : R * S' = 1 := ContinuousLinearMap.ext fun v ↦ by
      change slStar n ((↑u⁻¹ : tracelessSubmodule n →L[ℂ] tracelessSubmodule n)
        (slStar n (S' v))) = v
      rw [hS', hmul', slStar_slStar]
    refine ⟨⟨⟨S', R, h1, h2⟩, rfl⟩, fun X ↦ ?_⟩
    have e : Ring.inverse S' = R := Ring.inverse_unit ⟨S', R, h1, h2⟩
    rw [e, Ring.inverse_unit]
    change slStar n ((↑u⁻¹ : tracelessSubmodule n →L[ℂ] tracelessSubmodule n)
      (slStar n (slStar n X))) = _
    rw [slStar_slStar]
  by_cases hu : IsUnit T
  · exact (key hT hu).2 X
  · have hu' : ¬IsUnit T' := fun h ↦ hu (key hT₂ h).1
    rw [Ring.inverse_non_unit _ hu, Ring.inverse_non_unit _ hu']
    simp

end Star

/-! ### The flat field: the loops, averages and contour means of `e^{iB}` near `B = 0` -/

section Near

variable {ι n : Type*} [Fintype ι] [LinearOrder ι] [Fintype n] [DecidableEq n] {L N : ℕ}
  [NeZero L] [NeZero N]

/-- The exponential field `e^{iB}` of a form is holomorphic in the form, linkwise. -/
theorem analyticAt_coe_expField_coe (l : LatticeLink (ι → ZMod (L * N)) ι)
    (B₀ : Form ι n (ι → ZMod (L * N))) :
    AnalyticAt ℂ (fun B : Form ι n (ι → ZMod (L * N)) ↦
      ((expField (fun l ↦ (B l : Matrix n n ℂ)) l : (Matrix n n ℂ)ˣ) : Matrix n n ℂ)) B₀ := by
  have h1 := ((Complex.I • (tracelessSubmodule n).subtypeL).comp
    (ContinuousLinearMap.proj (R := ℂ)
      (φ := fun _ : LatticeLink (ι → ZMod (L * N)) ι ↦ tracelessSubmodule n) l)).analyticAt B₀
  refine ((exp_analytic (𝕂 := ℂ) _).comp h1).congr (Eventually.of_forall fun B ↦ ?_)
  simp [coe_expField]

omit [Fintype ι] [LinearOrder ι] [NeZero L] [NeZero N] in
/-- The exponential field of the adjoint form is the `Θ`-image of the exponential field:
`e^{iB⋆} = Θ e^{iB}` linkwise. -/
theorem expField_coe_formStar (B : Form ι n (ι → ZMod (L * N))) :
    expField (fun l ↦ (formStar n _ B l : Matrix n n ℂ)) =
      fun l ↦ unitsConjHom (expField (fun l ↦ (B l : Matrix n n ℂ)) l) := by
  funext l
  rw [expField, expField, unitsConjHom_expUnit, formStar_apply, coe_slStar_apply, star_smul,
    Complex.star_def, Complex.conj_I, neg_smul, neg_neg]

omit [Fintype ι] [LinearOrder ι] [NeZero L] [NeZero N] in
theorem expField_coe_zero_form :
    expField (fun l ↦ (((0 : Form ι n (ι → ZMod (L * N))) l : tracelessSubmodule n) :
      Matrix n n ℂ)) = 1 := by
  funext l
  simp [expField]

variable [Nonempty n]

/-- **The loops of `e^{iB}` lie in the disc of the logarithm for `B` near `0`**, with
`‖log W_x‖ < log 2` (W118's holomorphy of the loops, `analyticAt_complexBlockLoop`, at
`W_x(1) = 1`). -/
theorem eventually_complexBlockLoop_expField (c : LatticeLink (ι → ZMod N) ι) :
    ∀ᶠ B : Form ι n (ι → ZMod (L * N)) in 𝓝 0, ∀ m ∈ (blockOffsets L : Finset (ι → ℤ)),
      ‖complexBlockLoop (Pi.single · 1) L (expField fun l ↦ (B l : Matrix n n ℂ))
          (torusBlockCenter L N c.site) c.dir m - 1‖ < 1 ∧
        ‖seriesLog ℂ (complexBlockLoop (Pi.single · 1) L (expField fun l ↦ (B l : Matrix n n ℂ))
          (torusBlockCenter L N c.site) c.dir m)‖ < Real.log 2 := by
  rw [eventually_all_finset]
  intro m _
  have hA := analyticAt_complexBlockLoop (Pi.single · 1) L
    (fun B : Form ι n (ι → ZMod (L * N)) ↦ expField fun l ↦ (B l : Matrix n n ℂ)) (p := 0)
    (fun l ↦ analyticAt_coe_expField_coe l 0) (torusBlockCenter L N c.site) c.dir m
    (fun z _ Γ _ Γ' _ ↦ by rw [expField_coe_zero_form]; simp)
  have hc : Tendsto (fun B : Form ι n (ι → ZMod (L * N)) ↦ complexBlockLoop (Pi.single · 1) L
      (expField fun l ↦ (B l : Matrix n n ℂ)) (torusBlockCenter L N c.site) c.dir m) (𝓝 0)
      (𝓝 1) := by
    have h := hA.continuousAt
    unfold ContinuousAt at h
    beta_reduce at h
    rwa [expField_coe_zero_form, complexBlockLoop_one] at h
  have hlog : Tendsto (seriesLog ℂ) (𝓝 (1 : Matrix n n ℂ)) (𝓝 0) := by
    have h := (analyticOnNhd_seriesLog ℂ (1 : Matrix n n ℂ) (Metric.mem_ball_self one_pos))
      |>.continuousAt
    rwa [ContinuousAt, seriesLog_one] at h
  filter_upwards [hc.eventually (Metric.ball_mem_nhds (1 : Matrix n n ℂ) one_pos),
    (hlog.comp hc).eventually (Metric.ball_mem_nhds (0 : Matrix n n ℂ)
      (Real.log_pos one_lt_two))] with B h1 h2
  exact ⟨by simpa [dist_eq_norm] using h1, by simpa [dist_eq_norm] using h2⟩

/-- **The block averages of `e^{iB}` lie in the disc of the logarithm for `B` near `0`**, with
`‖log 𝓜(e^{iB})(c)‖ < log 2` (`analyticAt_coe_complexBlockAverage` at `𝓜(1) = 1`). -/
theorem eventually_complexBlockAverage_expField (c : LatticeLink (ι → ZMod N) ι) :
    ∀ᶠ B : Form ι n (ι → ZMod (L * N)) in 𝓝 0,
      ‖((complexBlockAverage L N (expField fun l ↦ (B l : Matrix n n ℂ)) c : (Matrix n n ℂ)ˣ) :
          Matrix n n ℂ) - 1‖ < 1 ∧
        ‖seriesLog ℂ ((complexBlockAverage L N (expField fun l ↦ (B l : Matrix n n ℂ)) c :
          (Matrix n n ℂ)ˣ) : Matrix n n ℂ)‖ < Real.log 2 := by
  have hA := analyticAt_coe_complexBlockAverage (c := c)
    (fun B : Form ι n (ι → ZMod (L * N)) ↦ expField fun l ↦ (B l : Matrix n n ℂ)) (p := 0)
    (fun l ↦ analyticAt_coe_expField_coe l 0)
    (by rw [expField_coe_zero_form]; exact one_mem_complexBlockAverageDomain c)
  have hc : Tendsto (fun B : Form ι n (ι → ZMod (L * N)) ↦
      ((complexBlockAverage L N (expField fun l ↦ (B l : Matrix n n ℂ)) c : (Matrix n n ℂ)ˣ) :
        Matrix n n ℂ)) (𝓝 0) (𝓝 1) := by
    have h := hA.continuousAt
    unfold ContinuousAt at h
    beta_reduce at h
    rwa [expField_coe_zero_form, complexBlockAverage_one, Units.val_one] at h
  have hlog : Tendsto (seriesLog ℂ) (𝓝 (1 : Matrix n n ℂ)) (𝓝 0) := by
    have h := (analyticOnNhd_seriesLog ℂ (1 : Matrix n n ℂ) (Metric.mem_ball_self one_pos))
      |>.continuousAt
    rwa [ContinuousAt, seriesLog_one] at h
  filter_upwards [hc.eventually (Metric.ball_mem_nhds (1 : Matrix n n ℂ) one_pos),
    (hlog.comp hc).eventually (Metric.ball_mem_nhds (0 : Matrix n n ℂ)
      (Real.log_pos one_lt_two))] with B h1 h2
  exact ⟨by simpa [dist_eq_norm] using h1, by simpa [dist_eq_norm] using h2⟩

/-- **The averaged contour variables of `e^{iB}` lie in the disc of the logarithm for `B` near
`0`**, with `‖log‖ < log 2` (`analyticAt_complexContourMean` at the flat field). -/
theorem eventually_complexContourMean_expField (y : ι → ZMod N) (m : ι → ℤ) :
    ∀ᶠ B : Form ι n (ι → ZMod (L * N)) in 𝓝 0,
      ‖complexContourMean (Pi.single · 1) (expField fun l ↦ (B l : Matrix n n ℂ))
          (torusBlockCenter L N y) m - 1‖ < 1 ∧
        ‖seriesLog ℂ (complexContourMean (Pi.single · 1)
          (expField fun l ↦ (B l : Matrix n n ℂ)) (torusBlockCenter L N y) m)‖ < Real.log 2 := by
  have hA := analyticAt_complexContourMean (Pi.single · 1)
    (fun B : Form ι n (ι → ZMod (L * N)) ↦ expField fun l ↦ (B l : Matrix n n ℂ)) (p := 0)
    (fun l ↦ analyticAt_coe_expField_coe l 0) (torusBlockCenter L N y) m
    (fun Γ _ Γ' _ ↦ by rw [expField_coe_zero_form]; simp)
  have hc : Tendsto (fun B : Form ι n (ι → ZMod (L * N)) ↦ complexContourMean (Pi.single · 1)
      (expField fun l ↦ (B l : Matrix n n ℂ)) (torusBlockCenter L N y) m) (𝓝 0) (𝓝 1) := by
    have h := hA.continuousAt
    unfold ContinuousAt at h
    beta_reduce at h
    rwa [expField_coe_zero_form, complexContourMean_one] at h
  have hlog : Tendsto (seriesLog ℂ) (𝓝 (1 : Matrix n n ℂ)) (𝓝 0) := by
    have h := (analyticOnNhd_seriesLog ℂ (1 : Matrix n n ℂ) (Metric.mem_ball_self one_pos))
      |>.continuousAt
    rwa [ContinuousAt, seriesLog_one] at h
  filter_upwards [hc.eventually (Metric.ball_mem_nhds (1 : Matrix n n ℂ) one_pos),
    (hlog.comp hc).eventually (Metric.ball_mem_nhds (0 : Matrix n n ℂ)
      (Real.log_pos one_lt_two))] with B h1 h2
  exact ⟨by simpa [dist_eq_norm] using h1, by simpa [dist_eq_norm] using h2⟩

end Near

/-! ### The one-step chart at the flat field -/

section Chart

variable {ι n : Type*} [Fintype ι] [LinearOrder ι] [Fintype n] [DecidableEq n] {L N : ℕ}

omit [Fintype ι] [LinearOrder ι] in
/-- The twisted flat field `e^{iB} · 1` is the exponential field of `B`. -/
theorem expUnit_smul_coe_mul_one (B : Form ι n (ι → ZMod (L * N))) :
    (fun l ↦ expUnit (Complex.I • (B l : Matrix n n ℂ)) *
      (1 : LatticeLink (ι → ZMod (L * N)) ι → (Matrix n n ℂ)ˣ) l) =
        expField fun l ↦ (B l : Matrix n n ℂ) := by
  funext l
  rw [Pi.one_apply, mul_one]
  rfl

/-- **The relative contour variable at `V = 1` is `Θ`-equivariant**:
`(e^{iB⋆})(y, x) = Θ ((e^{iB})(y, x))` (I-3-48 at `ΘU`, `complexContourMean_unitsConjHom`). -/
theorem contourRatio_one_formStar (𝒜 : Form ι n (ι → ZMod (L * N))) (y : ι → ZMod N)
    (m : ι → ℤ) :
    contourRatio L N 1 (formStar n _ 𝒜) y m = star (Ring.inverse (contourRatio L N 1 𝒜 y m)) := by
  unfold contourRatio
  rw [expUnit_smul_coe_mul_one, expUnit_smul_coe_mul_one, expField_coe_formStar,
    complexContourMean_unitsConjHom, complexContourMean_one, Ring.inverse_one, mul_one, mul_one]

variable [NeZero L] [NeZero N]

/-- **The contour logarithm at `V = 1` intertwines the adjoints near `B = 0`**:
`x_1(B⋆)(y, x) = x_1(B)(y, x)⋆` (L38833; the real logarithm series). -/
theorem eventually_contourLog_one_formStar (y : ι → ZMod N) (m : ι → ℤ) :
    ∀ᶠ 𝒜 : Form ι n (ι → ZMod (L * N)) in 𝓝 0,
      contourLog L N 1 (formStar n _ 𝒜) y m = star (contourLog L N 1 𝒜 y m) := by
  rcases isEmpty_or_nonempty n with hn | hn
  · exact Eventually.of_forall fun 𝒜 ↦ Subsingleton.elim _ _
  filter_upwards [eventually_complexContourMean_expField (L := L) (N := N) y m] with 𝒜 h
  have hR : contourRatio L N 1 𝒜 y m = complexContourMean (Pi.single · 1)
      (expField fun l ↦ (𝒜 l : Matrix n n ℂ)) (torusBlockCenter L N y) m := by
    unfold contourRatio
    rw [expUnit_smul_coe_mul_one, complexContourMean_one, Ring.inverse_one, mul_one]
  obtain ⟨u, hu⟩ := isUnit_complexContourMean_of_units (Pi.single · 1)
    (expField fun l ↦ (𝒜 l : Matrix n n ℂ)) (torusBlockCenter L N y) m
  unfold contourLog
  rw [contourRatio_one_formStar, hR, ← hu, ← coe_unitsConjHom,
    seriesLog_coe_unitsConjHom (by rw [hu]; exact h.1) (by rw [hu]; exact h.2)]
  simp

/-- **The contour derivative at `V = 1` intertwines the adjoints**: `b_1(B⋆)(y, x) = b_1(B)(y, x)⋆`
(L31359–31363), for the total derivative. -/
theorem contourDerivative_one_formStar (y : ι → ZMod N) (m : ι → ℤ)
    (B : Form ι n (ι → ZMod (L * N))) :
    contourDerivative L N 1 y m (formStar n _ B) = star (contourDerivative L N 1 y m B) := by
  rcases isEmpty_or_nonempty n with hn | hn
  · exact Subsingleton.elim _ _
  have := fderiv_apply_semiconj (𝕜 := ℂ) (σ := formStar n (LatticeLink (ι → ZMod (L * N)) ι))
    (τ := (starL' ℝ : Matrix n n ℂ ≃L[ℝ] Matrix n n ℂ).toContinuousLinearMap) formStar_smul
    (fun c w ↦ by simp [star_smul]) (formStar_involutive _) (fun w ↦ star_star w)
    (f₁ := fun 𝒜 ↦ contourLog L N 1 𝒜 y m) (f₂ := fun 𝒜 ↦ contourLog L N 1 𝒜 y m) (x := 0)
    (by simpa using eventually_contourLog_one_formStar (L := L) (N := N) y m) B
  simpa [contourDerivative] using this

/-- **The gauge Hessian at `V = 1` is conjugation real**:
`G_1^{(2)}(B₁⋆, B₂⋆) = conj G_1^{(2)}(B₁, B₂)` (L31366–31371: the pairing `½ tr` of adjoints is the
conjugate pairing). -/
theorem contourGaugeForm_one_formStar (Θ : Finset (ι → ZMod N))
    (B₁ B₂ : Form ι n (ι → ZMod (L * N))) :
    contourGaugeForm L N 1 Θ (formStar n _ B₁) (formStar n _ B₂) =
      conj (contourGaugeForm L N 1 Θ B₁ B₂) := by
  simp only [contourGaugeForm_apply, map_sum, contourDerivative_one_formStar, colourPairing_star]

/-- **The one-step chart at `V = 1` intertwines the adjoints near `B = 0`**: `f_1(B⋆) = f_1(B)⋆`
(L31347–31349, L38829–38831): `e^{iB⋆} = Θ e^{iB}`, `𝓜(Θ U) = Θ 𝓜(U)` and the real logarithm
series. -/
theorem eventually_oneStepConstraint_one_formStar :
    ∀ᶠ B : Form ι n (ι → ZMod (L * N)) in 𝓝 0,
      oneStepConstraint L N 1 (formStar n _ B) = formStar n _ (oneStepConstraint L N 1 B) := by
  rcases isEmpty_or_nonempty n with hn | hn
  · exact Eventually.of_forall fun B ↦ Subsingleton.elim _ _
  filter_upwards [eventually_all.2 fun c ↦
      eventually_complexBlockLoop_expField (L := L) (N := N) c,
    eventually_all.2 fun c ↦ eventually_complexBlockAverage_expField (L := L) (N := N) c]
    with B hW hM
  funext c
  obtain ⟨u, hu⟩ : ∃ u, complexBlockAverage L N (expField fun l ↦ (B l : Matrix n n ℂ)) c = u :=
    ⟨_, rfl⟩
  rw [oneStepConstraint_apply, formStar_apply, oneStepConstraint_apply, oneStepRatio, oneStepRatio,
    expUnit_smul_coe_mul_one, expUnit_smul_coe_mul_one, expField_coe_formStar,
    complexBlockAverage_unitsConjHom _ c (hW c), complexBlockAverage_one, inv_one, mul_one,
    mul_one, hu, coe_unitsConjHom, Ring.inverse_unit, seriesLog_star,
    seriesLog_units_inv (by rw [← hu]; exact (hM c).1) (by rw [← hu]; exact (hM c).2),
    ← toTraceless_star]
  congr 1
  simp

/-- **`ℓ_1 = f_1'(0)` intertwines the adjoints**: `ℓ_1(B⋆) = (ℓ_1 B)⋆` (L38835), at every coarse
link for the derivative of that component of the chart (`fderiv_apply_semiconj`). -/
theorem oneStepDerivative_one_formStar (B : Form ι n (ι → ZMod (L * N))) :
    oneStepDerivative L N 1 (formStar n _ B) = formStar n _ (oneStepDerivative L N 1 B) := by
  funext c
  have := fderiv_apply_semiconj (𝕜 := ℂ) (σ := formStar n (LatticeLink (ι → ZMod (L * N)) ι))
    (τ := slStar n) formStar_smul slStar_smul (formStar_involutive _) (fun X ↦ slStar_slStar X)
    (f₁ := fun B ↦ oneStepConstraint L N 1 B c) (f₂ := fun B ↦ oneStepConstraint L N 1 B c)
    (x := 0) (eventually_oneStepConstraint_one_formStar.mono fun _ hB ↦ congrFun hB c) B
  rw [map_zero] at this
  exact this

/-- **`Q_1 = L⁻¹ ℓ_1` intertwines the adjoints** (L31343–31346). -/
theorem oneStepLinearAverage_one_formStar (B : Form ι n (ι → ZMod (L * N))) :
    oneStepLinearAverage L N 1 (formStar n _ B) =
      formStar n _ (oneStepLinearAverage L N 1 B) := by
  rw [oneStepLinearAverage, _root_.smul_apply, _root_.smul_apply, oneStepDerivative_one_formStar,
    formStar_smul, map_inv₀, map_natCast]

/-- **The pivot coefficient `m_c(1)` commutes with the adjoint** (L31350–31351). -/
theorem pivotCoefficient_one_slStar (c : LatticeLink (ι → ZMod N) ι) (X : tracelessSubmodule n) :
    pivotCoefficient L N 1 c (slStar n X) = slStar n (pivotCoefficient L N 1 c X) := by
  simp only [pivotCoefficient, ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
    ContinuousLinearMap.single_apply]
  rw [← formStar_single, oneStepLinearAverage_one_formStar, formStar_apply]

/-- **The pivot inverse `H_1 = (L m_c(1))⁻¹` commutes with the adjoint** (L38838; the native
inverse, `ringInverse_apply_slStar`). -/
theorem pivotInverse_one_slStar (c : LatticeLink (ι → ZMod N) ι) (X : tracelessSubmodule n) :
    pivotInverse L N 1 c (slStar n X) = slStar n (pivotInverse L N 1 c X) :=
  ringInverse_apply_slStar (fun Y ↦ by
    rw [_root_.smul_apply, _root_.smul_apply, pivotCoefficient_one_slStar, slStar_smul,
      map_natCast]) X

/-- **The right inverse `𝗁_1` intertwines the adjoints** (L31355–31357). -/
theorem pivotRightInverse_one_formStar (D : Form ι n (ι → ZMod N)) :
    pivotRightInverse L N 1 (formStar n _ D) = formStar n _ (pivotRightInverse L N 1 D) := by
  simp only [pivotRightInverse, FunLike.coe_sum, Finset.sum_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.single_apply,
    ContinuousLinearMap.proj_apply, formStar_apply, pivotInverse_one_slStar]
  rw [map_sum]
  exact sum_congr rfl fun c _ ↦ (formStar_single _ _).symm

omit [NeZero L] in
/-- The extension by zero of a nonpivot field intertwines the adjoints. -/
theorem extendNonpivot_formStar (B : NonpivotField ι n L N) :
    extendNonpivot ι n L N (formStar n _ B) = formStar n _ (extendNonpivot ι n L N B) := by
  funext b
  simp only [extendNonpivot, ContinuousLinearMap.pi_apply, formStar_apply]
  split_ifs
  · simp
  · rfl

/-- **The elimination map `𝖢_1` intertwines the adjoints** (L31350–31354). -/
theorem pivotElimination_one_formStar (B : NonpivotField ι n L N) :
    pivotElimination L N 1 (formStar n _ B) = formStar n _ (pivotElimination L N 1 B) := by
  simp only [pivotElimination, _root_.sub_apply, ContinuousLinearMap.comp_apply,
    extendNonpivot_formStar, oneStepDerivative_one_formStar, pivotRightInverse_one_formStar,
    map_sub]

/-- **The second derivative `C_1^{(2)}` intertwines the adjoints**:
`C_1^{(2)}(B₁⋆, B₂⋆) = C_1^{(2)}(B₁, B₂)⋆` (L31347–31348), at every coarse link for the second
derivative of that component of the chart (`fderiv_fderiv_apply_semiconj`). -/
theorem oneStepSecondDerivative_one_formStar (B₁ B₂ : Form ι n (ι → ZMod (L * N))) :
    oneStepSecondDerivative L N 1 (formStar n _ B₁) (formStar n _ B₂) =
      formStar n _ (oneStepSecondDerivative L N 1 B₁ B₂) := by
  funext c
  have := fderiv_fderiv_apply_semiconj (𝕜 := ℂ)
    (σ := formStar n (LatticeLink (ι → ZMod (L * N)) ι)) (τ := slStar n) formStar_smul
    slStar_smul (formStar_involutive _) (fun X ↦ slStar_slStar X)
    (f₁ := fun B ↦ oneStepConstraint L N 1 B c) (f₂ := fun B ↦ oneStepConstraint L N 1 B c)
    (x := 0) (eventually_oneStepConstraint_one_formStar.mono fun _ hB ↦ congrFun hB c) B₂ B₁
  rw [map_zero] at this
  rw [oneStepSecondDerivative_apply_apply, formStar_apply, oneStepSecondDerivative_apply_apply,
    this, slStar_smul]
  simp only [map_div₀, map_one, map_ofNat]

/-- **The second-order pivot correction `𝖣_1^{(2)} = 𝗁_1 C_1^{(2)}` intertwines the adjoints**
(L31372–31374). -/
theorem pivotSecondCorrection_one_formStar (B₁ B₂ : Form ι n (ι → ZMod (L * N))) :
    pivotSecondCorrection L N 1 (formStar n _ B₁) (formStar n _ B₂) =
      formStar n _ (pivotSecondCorrection L N 1 B₁ B₂) := by
  rw [pivotSecondCorrection_apply, pivotSecondCorrection_apply,
    oneStepSecondDerivative_one_formStar, pivotRightInverse_one_formStar]

end Chart

end LatticeGauge.LargeField
