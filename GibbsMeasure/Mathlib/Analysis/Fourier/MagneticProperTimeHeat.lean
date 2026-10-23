/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.Fourier.MagneticProperTimeRegulator
public import GibbsMeasure.Mathlib.Analysis.Fourier.MagneticJetRing

/-!
# The proper-time regulator as a heat integral

The regulated half-trace of the proper-time regulator `W̄ = w(H)_⋆` is a heat integral of the
truncated heat semigroup `e^{-sH}_⋆ = funCalc θ ε H₁ H₂ (Jet3.expNeg s)`:

* `traceCell_intervalIntegral`: Fubini for the trace per cell of a jointly continuous family;
* `funCalc_expNeg_pair`: the paired coefficient `U₀ O₂ + U₁ O₁ + U₂ O₀` of `e^{-sH}_⋆` and `O` is
  `e^{-sε} (O₂ - s H₁ O₁ + (-s H₂ + s²/2 H₁² + a₂(s)) O₀)`, `a₂(s) = s³/6 S - s²/4 R`
  (`heatCurvature`; [CA] (functional-calculus-1)–(functional-calculus-2) with `θ = (q/2) f`);
* `regulatedTrace_properTimeRegulator_eq_integral`: **[CA] Lemma proper-time (iii)**,
  `τ[W̄] = ∫₀¹ ds ½ Tr_□ (e^{-sH}_⋆, O)₂`;
* `star_smul_left`, `star_smul_right`, `starInv_smul`: the truncated product and inverse are
  homogeneous; `funCalc_expNeg_scale`: `e^{-s(H/t)}_⋆ = e^{-(s/t)H}_⋆`;
* `properTimeRegulatorAt`, `properTimePropagatorAt`: the regulator `W̄_t = t w(H/t)_⋆` and the
  propagator `G̃_t = t⁻¹ ψ(H/t)_⋆` at the scale `t` (for the lattice of spacing `η`, in units of
  the coarse lattice, `t = η²`); `starInv_ofScalar_add_properTimeRegulatorAt`:
  `(H + W̄_t)⁻¹_⋆ = G̃_t`;
* `regulatedTrace_properTimeRegulatorAt_eq_integral`: **[CA] Lemma proper-time (iv)**,
  `τ[W̄_t] = ∫₀^{1/t} dσ ½ Tr_□ (e^{-σH}_⋆, O)₂`; for `t = N⁻²` the upper limit is `N²`.

## References

* [CA] *Theorem 0: complete account*, §10.6, Lemma (the proper-time regulator and the heat
  integral) and Lemma (second-order magnetic functional calculus on the lattice).
-/

@[expose] public section

open Complex Finset MeasureTheory Filter Topology
open scoped ContDiff Matrix

namespace MagneticSymbol

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {n : Type*} [Fintype n] [DecidableEq n]

open scoped Matrix.Norms.L2Operator

omit [DecidableEq ι] in
/-- **Fubini for the trace per cell**: for a jointly continuous family of matrix symbols,
`Tr_□ (∫_a^b F(s) ds) = ∫_a^b Tr_□ F(s) ds`. -/
theorem traceCell_intervalIntegral {F : ℝ → (ι → ℝ) → Matrix n n ℂ}
    (hF : Continuous fun p : ℝ × (ι → ℝ) ↦ F p.1 p.2) (a b : ℝ) :
    traceCell (fun κ ↦ ∫ s in a..b, F s κ) = ∫ s in a..b, traceCell (F s) := by
  have htr (κ : ι → ℝ) : (∫ s in a..b, F s κ).trace = ∫ s in a..b, (F s κ).trace := by
    have hi : IntervalIntegrable (fun s ↦ F s κ) volume a b :=
      (hF.comp (Continuous.prodMk_left κ)).intervalIntegrable a b
    exact ((Matrix.traceLinearMap n ℂ ℂ).toContinuousLinearMap.intervalIntegral_comp_comm
      hi).symm
  have hcont : Continuous fun p : ℝ × (ι → ℝ) ↦ (F p.1 p.2).trace := hF.matrix_trace
  have hint : Integrable (Function.uncurry fun s κ ↦ (F s κ).trace)
      ((volume.restrict (Set.uIoc a b)).prod (volume.restrict (brillouinZone ι))) := by
    rw [Measure.prod_restrict]
    have hK : IsCompact (Set.uIcc a b ×ˢ brillouinZone ι) :=
      isCompact_uIcc.prod isCompact_brillouinZone
    exact ((hcont.continuousOn).integrableOn_compact hK).mono_set
      (Set.prod_mono Set.uIoc_subset_uIcc le_rfl)
  unfold traceCell
  simp only [htr]
  rw [← intervalIntegral_integral_swap hint, intervalIntegral.integral_const_mul]

end MagneticSymbol

namespace MagneticSymbol

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {n : Type*} [Fintype n] [DecidableEq n]

open scoped Matrix.Norms.L2Operator

/-- The scalar `a₂(s) = s³/6 S - s²/4 R` of the heat semigroup to second order ([CA]
(functional-calculus-2), in the normalisation `θ = (q/2) f`). -/
noncomputable def heatCurvature (θ : ι → ι → ℝ) (ε : (ι → ℝ) → ℝ) (s : ℝ) (κ : ι → ℝ) : ℝ :=
  s ^ 3 / 6 * curvS θ ε κ - s ^ 2 / 4 * curvR θ ε κ

/-- **The degree-two coefficient of `e^{-sH}_⋆ ⋆ O`** paired as in the trace per cell:
`U₀ O₂ + U₁ O₁ + U₂ O₀ = e^{-sε} (O₂ - s H₁ O₁ + (-s H₂ + s²/2 H₁² + a₂(s)) O₀)`. -/
theorem funCalc_expNeg_pair (θ : ι → ι → ℝ) (ε : (ι → ℝ) → ℝ) (H₁ H₂ : (ι → ℝ) → Matrix n n ℂ)
    (O : Jet ι (Matrix n n ℂ)) (s : ℝ) (κ : ι → ℝ) :
    (funCalc θ ε H₁ H₂ (Jet3.expNeg s)).c₀ κ * O.c₂ κ +
        (funCalc θ ε H₁ H₂ (Jet3.expNeg s)).c₁ κ * O.c₁ κ +
        (funCalc θ ε H₁ H₂ (Jet3.expNeg s)).c₂ κ * O.c₀ κ =
      ((Real.exp (-(s * ε κ)) : ℝ) : ℂ) • (O.c₂ κ - (s : ℂ) • (H₁ κ * O.c₁ κ) +
        (-(s : ℂ) • H₂ κ + ((s ^ 2 / 2 : ℝ) : ℂ) • (H₁ κ * H₁ κ) +
          (heatCurvature θ ε s κ : ℂ) • 1) * O.c₀ κ) := by
  simp only [funCalc, Jet3.expNeg, curvatureTerm, heatCurvature]
  simp only [smul_mul_assoc, one_mul, Matrix.add_mul, Matrix.sub_mul, smul_add, smul_sub,
    smul_smul]
  push_cast
  module

end MagneticSymbol

namespace MagneticSymbol

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {n : Type*} [Fintype n] [DecidableEq n]

open scoped Matrix.Norms.L2Operator

theorem continuous_funCalc_expNeg_pair {θ : ι → ι → ℝ} {ε : (ι → ℝ) → ℝ}
    (hε : ContDiff ℝ ∞ ε) {H₁ H₂ : (ι → ℝ) → Matrix n n ℂ} (hH₁ : Continuous H₁)
    (hH₂ : Continuous H₂) {O : Jet ι (Matrix n n ℂ)} (hO : O.Smooth) :
    Continuous fun p : ℝ × (ι → ℝ) ↦
      (funCalc θ ε H₁ H₂ (Jet3.expNeg p.1)).c₀ p.2 * O.c₂ p.2 +
        (funCalc θ ε H₁ H₂ (Jet3.expNeg p.1)).c₁ p.2 * O.c₁ p.2 +
        (funCalc θ ε H₁ H₂ (Jet3.expNeg p.1)).c₂ p.2 * O.c₀ p.2 := by
  simp only [funCalc_expNeg_pair]
  have he : Continuous ε := hε.continuous
  have hS : Continuous (curvS θ ε) := (contDiff_curvS hε).continuous
  have hR : Continuous (curvR θ ε) := (contDiff_curvR hε).continuous
  have hO₀ := hO.1.continuous
  have hO₁ := hO.2.1.continuous
  have hO₂ := hO.2.2.continuous
  simp only [heatCurvature]
  fun_prop

/-- **The regulated half-trace of the proper-time regulator as a heat integral** ([CA] Lemma
proper-time (iii)): `τ[W̄] = ∫₀¹ ds ½ Tr_□ e^{-sε} (O₂ - s H₁ O₁ + (-s H₂ + s²/2 H₁² + a₂(s)) O₀)`
(the integrand is `funCalc_expNeg_pair`): Fubini over the proper time and the Brillouin zone. -/
theorem regulatedTrace_properTimeRegulator_eq_integral {θ : ι → ι → ℝ}
    (hθ : ∀ a b, θ b a = -θ a b) {ε : (ι → ℝ) → ℝ} (hε : ContDiff ℝ ∞ ε) (hε0 : ∀ κ, 0 ≤ ε κ)
    (hεp : IsPeriodic ε) {H₁ H₂ : (ι → ℝ) → Matrix n n ℂ} (hH₁ : ContDiff ℝ ∞ H₁)
    (hH₂ : ContDiff ℝ ∞ H₂) (hH₁p : IsPeriodic H₁) (hH₂p : IsPeriodic H₂)
    {O : Jet ι (Matrix n n ℂ)} (hO : O.Smooth) (hOp : O.Periodic) :
    regulatedTrace θ (ofScalar ε H₁ H₂) O (properTimeRegulator θ ε H₁ H₂) =
      ∫ s in (0 : ℝ)..1, (1 / 2 : ℂ) * traceCell fun κ ↦
        (funCalc θ ε H₁ H₂ (Jet3.expNeg s)).c₀ κ * O.c₂ κ +
          (funCalc θ ε H₁ H₂ (Jet3.expNeg s)).c₁ κ * O.c₁ κ +
          (funCalc θ ε H₁ H₂ (Jet3.expNeg s)).c₂ κ * O.c₀ κ := by
  rw [regulatedTrace_properTimeRegulator hθ hε hε0 hH₁ hH₂ O]
  have hGs : (properTimePropagator θ ε H₁ H₂).Smooth := smooth_properTimePropagator hε hH₁ hH₂
  have hGp : (properTimePropagator θ ε H₁ H₂).Periodic := periodic_funCalc _ hεp hH₁p hH₂p
  rw [traceCell_star_c₂ hθ hGs hO hGp hOp]
  have hcont := continuous_funCalc_expNeg_pair (θ := θ) hε hH₁.continuous hH₂.continuous hO
  have e : (fun κ ↦ (properTimePropagator θ ε H₁ H₂).c₀ κ * O.c₂ κ +
      (properTimePropagator θ ε H₁ H₂).c₁ κ * O.c₁ κ +
      (properTimePropagator θ ε H₁ H₂).c₂ κ * O.c₀ κ) = fun κ ↦ ∫ s in (0 : ℝ)..1,
        ((funCalc θ ε H₁ H₂ (Jet3.expNeg s)).c₀ κ * O.c₂ κ +
          (funCalc θ ε H₁ H₂ (Jet3.expNeg s)).c₁ κ * O.c₁ κ +
          (funCalc θ ε H₁ H₂ (Jet3.expNeg s)).c₂ κ * O.c₀ κ) := by
    funext κ
    obtain ⟨e₀, e₁, e₂⟩ := properTimePropagator_eq_integral (θ := θ) (ε := ε) (H₁ := H₁)
      (H₂ := H₂) κ
    have he : Continuous ε := hε.continuous
    have hS : Continuous (curvS θ ε) := (contDiff_curvS hε).continuous
    have hR : Continuous (curvR θ ε) := (contDiff_curvR hε).continuous
    have hH₁c := hH₁.continuous
    have hH₂c := hH₂.continuous
    have hU₀ : Continuous fun s : ℝ ↦ (funCalc θ ε H₁ H₂ (Jet3.expNeg s)).c₀ κ := by
      simp only [funCalc, Jet3.expNeg]; fun_prop
    have hU₁ : Continuous fun s : ℝ ↦ (funCalc θ ε H₁ H₂ (Jet3.expNeg s)).c₁ κ := by
      simp only [funCalc, Jet3.expNeg]; fun_prop
    have hU₂ : Continuous fun s : ℝ ↦ (funCalc θ ε H₁ H₂ (Jet3.expNeg s)).c₂ κ := by
      simp only [funCalc, Jet3.expNeg, curvatureTerm]; fun_prop
    have mulR (A : Matrix n n ℂ) {f : ℝ → Matrix n n ℂ} (hf : Continuous f) :
        (∫ s in (0 : ℝ)..1, f s) * A = ∫ s in (0 : ℝ)..1, f s * A :=
      (((ContinuousLinearMap.mul ℂ (Matrix n n ℂ)).flip A).intervalIntegral_comp_comm
        (hf.intervalIntegrable 0 1)).symm
    rw [e₀, e₁, e₂, mulR _ hU₀, mulR _ hU₁, mulR _ hU₂,
      ← intervalIntegral.integral_add, ← intervalIntegral.integral_add]
    · exact ((hU₀.mul continuous_const).add (hU₁.mul continuous_const)).intervalIntegrable 0 1
    · exact (hU₂.mul continuous_const).intervalIntegrable 0 1
    · exact (hU₀.mul continuous_const).intervalIntegrable 0 1
    · exact (hU₁.mul continuous_const).intervalIntegrable 0 1
  rw [e, traceCell_intervalIntegral hcont, ← intervalIntegral.integral_const_mul]

end MagneticSymbol

namespace MagneticSymbol

/-! ### Scalar multiples -/

section Scale

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {A : Type*} [NormedRing A] [NormedAlgebra ℂ A]
  {θ : ι → ι → ℝ}

theorem pderiv_smul_fun {f : (ι → ℝ) → A} (hf : ContDiff ℝ ∞ f) (c : ℂ) (a : ι) :
    pderiv a (fun κ ↦ c • f κ) = fun κ ↦ c • pderiv a f κ :=
  funext fun κ ↦ pderiv_const_smul (differentiableAt_of_contDiff hf κ) c a

/-- `(c t) ⋆ s = c (t ⋆ s)`. -/
theorem star_smul_left {t : Jet ι A} (ht : t.Smooth) (s : Jet ι A) (c : ℂ) :
    star θ (c • t) s = c • star θ t s := by
  have h₀ : (c • t).c₀ = fun κ ↦ c • t.c₀ κ := rfl
  have h₁ : (c • t).c₁ = fun κ ↦ c • t.c₁ κ := rfl
  have d₀ (a : ι) := pderiv_smul_fun ht.1 c a
  have d₁ (a : ι) := pderiv_smul_fun ht.2.1 c a
  have d₀₀ (a b : ι) := pderiv_smul_fun (contDiff_pderiv ht.1 a) c b
  ext κ
  · simp only [star, Jet.smul_c₀, smul_mul_assoc]
  · simp only [star, h₀, h₁, Jet.smul_c₀, Jet.smul_c₁, d₀, smul_mul_assoc, smul_add, smul_sub,
      Finset.smul_sum, smul_comm c I, smul_comm c ((θ _ _ : ℝ) : ℂ)]
  · simp only [star, h₀, h₁, Jet.smul_c₀, Jet.smul_c₁, Jet.smul_c₂, d₀, d₁, d₀₀, smul_mul_assoc,
      smul_add, smul_sub, Finset.smul_sum, smul_comm c I, smul_comm c ((θ _ _ : ℝ) : ℂ),
      smul_comm c (((θ _ _ * θ _ _ : ℝ) : ℂ)), smul_comm c (1 / 2 : ℂ)]

/-- `t ⋆ (c s) = c (t ⋆ s)`. -/
theorem star_smul_right (t : Jet ι A) {s : Jet ι A} (hs : s.Smooth) (c : ℂ) :
    star θ t (c • s) = c • star θ t s := by
  have h₀ : (c • s).c₀ = fun κ ↦ c • s.c₀ κ := rfl
  have h₁ : (c • s).c₁ = fun κ ↦ c • s.c₁ κ := rfl
  have d₀ (a : ι) := pderiv_smul_fun hs.1 c a
  have d₁ (a : ι) := pderiv_smul_fun hs.2.1 c a
  have d₀₀ (a b : ι) := pderiv_smul_fun (contDiff_pderiv hs.1 a) c b
  ext κ
  · simp only [star, Jet.smul_c₀, mul_smul_comm]
  · simp only [star, h₀, h₁, Jet.smul_c₀, Jet.smul_c₁, d₀, mul_smul_comm, smul_add, smul_sub,
      Finset.smul_sum, smul_comm c I, smul_comm c ((θ _ _ : ℝ) : ℂ)]
  · simp only [star, h₀, h₁, Jet.smul_c₀, Jet.smul_c₁, Jet.smul_c₂, d₀, d₁, d₀₀, mul_smul_comm,
      smul_add, smul_sub, Finset.smul_sum, smul_comm c I, smul_comm c ((θ _ _ : ℝ) : ℂ),
      smul_comm c (((θ _ _ * θ _ _ : ℝ) : ℂ)), smul_comm c (1 / 2 : ℂ)]

/-- **`(c a)⁻¹_⋆ = c⁻¹ a⁻¹_⋆`**. -/
theorem starInv_smul [CompleteSpace A] {a : Jet ι A} (ha : a.Smooth)
    (hu : ∀ κ, IsUnit (a.c₀ κ)) {c : ℂ} (hc : c ≠ 0) :
    starInv θ (c • a) = c⁻¹ • starInv θ a := by
  have hca : (c • a).Smooth := ha.smul c
  have hcu (κ : ι → ℝ) : IsUnit ((c • a).c₀ κ) := by
    rw [Jet.smul_c₀, Algebra.smul_def]
    exact ((IsUnit.mk0 c hc).map (algebraMap ℂ A)).mul (hu κ)
  have hg : (starInv θ a).Smooth := ha.starInv hu
  have h1 : star θ (c • a) (c⁻¹ • starInv θ a) = Jet.one := by
    rw [star_smul_left ha, star_smul_right _ hg, star_starInv hu]
    ext κ <;> simp [Jet.one, smul_smul, mul_inv_cancel₀ hc]
  calc starInv θ (c • a) = star θ (starInv θ (c • a)) Jet.one := (star_one _).symm
    _ = star θ (starInv θ (c • a)) (star θ (c • a) (c⁻¹ • starInv θ a)) := by rw [h1]
    _ = star θ (star θ (starInv θ (c • a)) (c • a)) (c⁻¹ • starInv θ a) :=
        (star_assoc (hca.starInv hcu) hca (hg.smul _)).symm
    _ = c⁻¹ • starInv θ a := by rw [starInv_star hca hcu, one_star]

end Scale

end MagneticSymbol

namespace MagneticSymbol

/-! ### The proper-time regulator at the scale `t` -/

section ScaleFunCalc

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {A : Type*} [NormedRing A] [NormedAlgebra ℂ A]
  {θ : ι → ι → ℝ}

theorem pderiv_mul_left_fun {ε : (ι → ℝ) → ℝ} (hε : ContDiff ℝ ∞ ε) (t : ℝ) (a : ι) :
    pderiv a (fun κ ↦ t * ε κ) = fun κ ↦ t * pderiv a ε κ :=
  funext fun κ ↦ by
    simpa only [smul_eq_mul] using pderiv_const_smul (differentiableAt_of_contDiff hε κ) t a

theorem curvS_mul_left {ε : (ι → ℝ) → ℝ} (hε : ContDiff ℝ ∞ ε) (t : ℝ) :
    curvS θ (fun κ ↦ t * ε κ) = fun κ ↦ t ^ 3 * curvS θ ε κ := by
  funext κ
  have d₂ (a c : ι) : pderiv c (fun κ ↦ t * pderiv a ε κ) =
      fun κ ↦ t * pderiv c (pderiv a ε) κ := pderiv_mul_left_fun (contDiff_pderiv hε a) t c
  simp only [curvS, pderiv_mul_left_fun hε t, d₂, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl
    fun c _ ↦ Finset.sum_congr rfl fun d _ ↦ ?_
  ring

theorem curvR_mul_left {ε : (ι → ℝ) → ℝ} (hε : ContDiff ℝ ∞ ε) (t : ℝ) :
    curvR θ (fun κ ↦ t * ε κ) = fun κ ↦ t ^ 2 * curvR θ ε κ := by
  funext κ
  have d₂ (a c : ι) : pderiv c (fun κ ↦ t * pderiv a ε κ) =
      fun κ ↦ t * pderiv c (pderiv a ε) κ := pderiv_mul_left_fun (contDiff_pderiv hε a) t c
  simp only [curvR, pderiv_mul_left_fun hε t, d₂, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl
    fun c _ ↦ Finset.sum_congr rfl fun d _ ↦ ?_
  ring

/-- **The heat semigroup is covariant under the scaling of `H`**:
`e^{-s(H/t)}_⋆ = e^{-(s/t)H}_⋆`. -/
theorem funCalc_expNeg_scale {ε : (ι → ℝ) → ℝ} (hε : ContDiff ℝ ∞ ε) (H₁ H₂ : (ι → ℝ) → A)
    (t s : ℝ) :
    funCalc θ (fun κ ↦ t⁻¹ * ε κ) (fun κ ↦ ((t⁻¹ : ℝ) : ℂ) • H₁ κ)
        (fun κ ↦ ((t⁻¹ : ℝ) : ℂ) • H₂ κ) (Jet3.expNeg s) =
      funCalc θ ε H₁ H₂ (Jet3.expNeg (s / t)) := by
  have e₀ (κ : ι → ℝ) : s * (t⁻¹ * ε κ) = s / t * ε κ := by ring
  ext κ
  · simp only [funCalc, Jet3.expNeg, e₀]
  · simp only [funCalc, Jet3.expNeg, e₀, smul_smul]
    congr 1
    push_cast
    ring
  · simp only [funCalc, Jet3.expNeg, curvatureTerm, curvS_mul_left hε, curvR_mul_left hε, e₀,
      smul_smul, smul_mul_smul_comm]
    congr 1
    · congr 1
      · congr 1
        push_cast
        ring
      · congr 1
        push_cast
        field_simp
    · congr 1
      push_cast
      field_simp

end ScaleFunCalc

section ScaleT

open scoped Matrix.Norms.L2Operator

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {A : Type*} [NormedRing A] [NormedAlgebra ℂ A]
  {θ : ι → ι → ℝ}

/-- **The proper-time regulator at the scale `t`**, `W̄_t = t w(H/t)_⋆`: for the lattice of
spacing `η` in units of the coarse lattice, `t = η²` ([CA] (proper-time-2) in the unit-lattice
normalisation, where `H` is `η²` times the operator of [CA]). -/
noncomputable def properTimeRegulatorAt (t : ℝ) (θ : ι → ι → ℝ) (ε : (ι → ℝ) → ℝ)
    (H₁ H₂ : (ι → ℝ) → A) : Jet ι A :=
  ((t : ℝ) : ℂ) • properTimeRegulator θ (fun κ ↦ t⁻¹ * ε κ) (fun κ ↦ ((t⁻¹ : ℝ) : ℂ) • H₁ κ)
    (fun κ ↦ ((t⁻¹ : ℝ) : ℂ) • H₂ κ)

/-- **The proper-time propagator at the scale `t`**,
`G̃_t = t⁻¹ ψ(H/t)_⋆ = ∫₀^{1/t} e^{-σH}_⋆ dσ`. -/
noncomputable def properTimePropagatorAt (t : ℝ) (θ : ι → ι → ℝ) (ε : (ι → ℝ) → ℝ)
    (H₁ H₂ : (ι → ℝ) → A) : Jet ι A :=
  ((t⁻¹ : ℝ) : ℂ) • properTimePropagator θ (fun κ ↦ t⁻¹ * ε κ)
    (fun κ ↦ ((t⁻¹ : ℝ) : ℂ) • H₁ κ) (fun κ ↦ ((t⁻¹ : ℝ) : ℂ) • H₂ κ)

omit [Fintype ι] [DecidableEq ι] in
theorem ofScalar_eq_smul (ε : (ι → ℝ) → ℝ) (H₁ H₂ : (ι → ℝ) → A) {t : ℝ} (ht : t ≠ 0) :
    ofScalar ε H₁ H₂ = ((t : ℝ) : ℂ) • ofScalar (fun κ ↦ t⁻¹ * ε κ)
      (fun κ ↦ ((t⁻¹ : ℝ) : ℂ) • H₁ κ) (fun κ ↦ ((t⁻¹ : ℝ) : ℂ) • H₂ κ) := by
  have ht' : ((t : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 ht
  ext κ <;> simp only [ofScalar, Jet.smul_c₀, Jet.smul_c₁, Jet.smul_c₂, smul_smul]
  · congr 1
    push_cast
    field_simp
  · push_cast
    rw [mul_inv_cancel₀ ht', one_smul]
  · push_cast
    rw [mul_inv_cancel₀ ht', one_smul]

end ScaleT

end MagneticSymbol

namespace MagneticSymbol

section HeatScale

open scoped Matrix.Norms.L2Operator

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {n : Type*} [Fintype n] [DecidableEq n]
  {θ : ι → ι → ℝ}

omit [DecidableEq ι] [DecidableEq n] in
theorem traceCell_smul (c : ℂ) (X : (ι → ℝ) → Matrix n n ℂ) :
    traceCell (fun κ ↦ c • X κ) = c * traceCell X := by
  unfold traceCell
  simp only [Matrix.trace_smul, smul_eq_mul, integral_const_mul]
  ring

/-- **`(H + W̄_t)⁻¹_⋆ = G̃_t`** ([CA] Lemma proper-time (i) at the scale `t`). -/
theorem starInv_ofScalar_add_properTimeRegulatorAt (hθ : ∀ a b, θ b a = -θ a b)
    {ε : (ι → ℝ) → ℝ} (hε : ContDiff ℝ ∞ ε) (hε0 : ∀ κ, 0 ≤ ε κ)
    {H₁ H₂ : (ι → ℝ) → Matrix n n ℂ} (hH₁ : ContDiff ℝ ∞ H₁) (hH₂ : ContDiff ℝ ∞ H₂) {t : ℝ}
    (ht : 0 < t) :
    starInv θ (ofScalar ε H₁ H₂ + properTimeRegulatorAt t θ ε H₁ H₂) =
      properTimePropagatorAt t θ ε H₁ H₂ := by
  set ε' : (ι → ℝ) → ℝ := fun κ ↦ t⁻¹ * ε κ
  set H₁' : (ι → ℝ) → Matrix n n ℂ := fun κ ↦ ((t⁻¹ : ℝ) : ℂ) • H₁ κ
  set H₂' : (ι → ℝ) → Matrix n n ℂ := fun κ ↦ ((t⁻¹ : ℝ) : ℂ) • H₂ κ
  have hε' : ContDiff ℝ ∞ ε' := contDiff_const.mul hε
  have hε0' (κ : ι → ℝ) : 0 ≤ ε' κ := mul_nonneg (inv_nonneg.2 ht.le) (hε0 κ)
  have hH₁' : ContDiff ℝ ∞ H₁' := hH₁.const_smul _
  have hH₂' : ContDiff ℝ ∞ H₂' := hH₂.const_smul _
  have ht' : ((t : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 ht.ne'
  have e : ofScalar ε H₁ H₂ + properTimeRegulatorAt t θ ε H₁ H₂ =
      ((t : ℝ) : ℂ) • (ofScalar ε' H₁' H₂' + properTimeRegulator θ ε' H₁' H₂') := by
    rw [ofScalar_eq_smul ε H₁ H₂ ht.ne', properTimeRegulatorAt]
    ext κ <;> simp only [Jet.add_c₀, Jet.add_c₁, Jet.add_c₂, Jet.smul_c₀, Jet.smul_c₁,
      Jet.smul_c₂, smul_add] <;> rfl
  have hof {f : (ι → ℝ) → ℝ} (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ fun κ ↦ (f κ : ℂ) :=
    ofRealCLM.contDiff.comp hf
  have hs : (ofScalar ε' H₁' H₂' : Jet ι (Matrix n n ℂ)).Smooth :=
    ⟨(hof hε').smul contDiff_const, hH₁', hH₂'⟩
  have has := hs.add (smooth_properTimeRegulator (θ := θ) hε' hH₁' hH₂')
  rw [e, starInv_smul has (isUnit_ofScalar_add_properTimeRegulator hε0') ht',
    starInv_ofScalar_add_properTimeRegulator hθ hε' hε0' hH₁' hH₂', properTimePropagatorAt]
  simp only [ε', H₁', H₂', Complex.ofReal_inv]

/-- **The regulated half-trace of the proper-time regulator at the scale `t`** ([CA] Lemma
proper-time (iv)): `τ[W̄_t] = ∫₀^{1/t} dσ ½ Tr_□ (e^{-σH}_⋆ O)₂`, the trace per cell of the
heat semigroup paired with `O` (`funCalc_expNeg_pair`), integrated over the proper time up to
`1/t`; for `t = η² = N⁻²` the upper limit is `N²`. -/
theorem regulatedTrace_properTimeRegulatorAt_eq_integral (hθ : ∀ a b, θ b a = -θ a b)
    {ε : (ι → ℝ) → ℝ} (hε : ContDiff ℝ ∞ ε) (hε0 : ∀ κ, 0 ≤ ε κ) (hεp : IsPeriodic ε)
    {H₁ H₂ : (ι → ℝ) → Matrix n n ℂ} (hH₁ : ContDiff ℝ ∞ H₁) (hH₂ : ContDiff ℝ ∞ H₂)
    (hH₁p : IsPeriodic H₁) (hH₂p : IsPeriodic H₂) {O : Jet ι (Matrix n n ℂ)} (hO : O.Smooth)
    (hOp : O.Periodic) {t : ℝ} (ht : 0 < t) :
    regulatedTrace θ (ofScalar ε H₁ H₂) O (properTimeRegulatorAt t θ ε H₁ H₂) =
      ∫ σ in (0 : ℝ)..t⁻¹, (1 / 2 : ℂ) * traceCell fun κ ↦
        (funCalc θ ε H₁ H₂ (Jet3.expNeg σ)).c₀ κ * O.c₂ κ +
          (funCalc θ ε H₁ H₂ (Jet3.expNeg σ)).c₁ κ * O.c₁ κ +
          (funCalc θ ε H₁ H₂ (Jet3.expNeg σ)).c₂ κ * O.c₀ κ := by
  set ε' : (ι → ℝ) → ℝ := fun κ ↦ t⁻¹ * ε κ
  set H₁' : (ι → ℝ) → Matrix n n ℂ := fun κ ↦ ((t⁻¹ : ℝ) : ℂ) • H₁ κ
  set H₂' : (ι → ℝ) → Matrix n n ℂ := fun κ ↦ ((t⁻¹ : ℝ) : ℂ) • H₂ κ
  have hε' : ContDiff ℝ ∞ ε' := contDiff_const.mul hε
  have hε0' (κ : ι → ℝ) : 0 ≤ ε' κ := mul_nonneg (inv_nonneg.2 ht.le) (hε0 κ)
  have hεp' : IsPeriodic ε' := fun a κ ↦ by simp only [ε', hεp a κ]
  have hH₁' : ContDiff ℝ ∞ H₁' := hH₁.const_smul _
  have hH₂' : ContDiff ℝ ∞ H₂' := hH₂.const_smul _
  have hH₁p' : IsPeriodic H₁' := fun a κ ↦ by simp only [H₁', hH₁p a κ]
  have hH₂p' : IsPeriodic H₂' := fun a κ ↦ by simp only [H₂', hH₂p a κ]
  have key := regulatedTrace_properTimeRegulator_eq_integral hθ hε' hε0' hεp' hH₁' hH₂' hH₁p'
    hH₂p' hO hOp
  rw [regulatedTrace_properTimeRegulator hθ hε' hε0' hH₁' hH₂' O] at key
  simp only [ε', H₁', H₂', funCalc_expNeg_scale hε H₁ H₂ t] at key
  have hGs := smooth_properTimePropagator (θ := θ) hε' hH₁' hH₂'
  rw [regulatedTrace, starInv_ofScalar_add_properTimeRegulatorAt hθ hε hε0 hH₁ hH₂ ht,
    properTimePropagatorAt, star_smul_left hGs O]
  have e : (((t⁻¹ : ℝ) : ℂ) • star θ (properTimePropagator θ ε' H₁' H₂') O).c₂ =
      fun κ ↦ ((t⁻¹ : ℝ) : ℂ) • (star θ (properTimePropagator θ ε' H₁' H₂') O).c₂ κ := rfl
  rw [e, traceCell_smul, mul_left_comm, key,
    intervalIntegral.integral_comp_div (fun σ ↦ (1 / 2 : ℂ) * traceCell fun κ ↦
      (funCalc θ ε H₁ H₂ (Jet3.expNeg σ)).c₀ κ * O.c₂ κ +
        (funCalc θ ε H₁ H₂ (Jet3.expNeg σ)).c₁ κ * O.c₁ κ +
        (funCalc θ ε H₁ H₂ (Jet3.expNeg σ)).c₂ κ * O.c₀ κ) ht.ne', zero_div, one_div,
    Complex.real_smul, ← mul_assoc]
  push_cast
  rw [inv_mul_cancel₀ (Complex.ofReal_ne_zero.2 ht.ne'), one_mul, one_div]

end HeatScale

end MagneticSymbol
