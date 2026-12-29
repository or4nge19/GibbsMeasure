/-
Copyright (c) 2026 AxiomaticX. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.Normed.Algebra.ExpLipschitz
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Duhamel's formula and the derivative of the exponential in a Banach algebra

In a (noncommutative) real Banach algebra,

`exp X - exp Y = ∫₀¹ exp (s X) (X - Y) exp ((1 - s) Y) ds`   (Duhamel),

because `s ↦ exp (s X) exp ((1 - s) Y)` interpolates between `exp Y` and `exp X` with derivative
`exp (s X) (X - Y) exp ((1 - s) Y)`. Consequently **`exp` is Fréchet differentiable at every
`X`**, with derivative the Dyson map `V ↦ ∫₀¹ exp (s X) V exp ((1 - s) X) ds`
(`NormedSpace.expDeriv X`); when `V` commutes with `X` it is `exp X * V`
(`NormedSpace.expDeriv_apply_of_commute`), which recovers Mathlib's derivative in a commutative
algebra.

## Main declarations

* `NormedSpace.hasDerivAt_exp_smul_mul_exp_one_sub_smul`: the interpolation path.
* `NormedSpace.exp_sub_exp_eq_integral`: **Duhamel's formula**.
* `NormedSpace.expDeriv`: the Dyson map, a continuous linear map of norm at most `e^{‖X‖}`.
* `NormedSpace.hasFDerivAt_exp_expDeriv`: **Fréchet differentiability of `exp`**.
* `NormedSpace.hasDerivAt_exp_comp`: the chain rule along a differentiable path.
* `NormedSpace.expDeriv_apply_of_commute`: the commuting case; `expDeriv_zero_apply`.
* `NormedSpace.continuous_expDeriv_apply`: continuity in the base point.

Complex Banach algebras are real ones through `NormedAlgebra.complexToReal`.

## Provenance and searches

Ported from ManyBody `ManyBody/ToMathlib/Analysis/Normed/Algebra/DuhamelFormula.lean` at
`51771c7f` (Matteo Cipollina) to the module system, at the origin's names. The origin's bounds
`NormedSpace.norm_exp_le_exp_norm'` and `NormedSpace.norm_exp_sub_exp_le` are the carrier's
(`GibbsMeasure.Mathlib.Analysis.Normed.Algebra.ExpLipschitz`, the second without `‖1‖ = 1`) and
are not ported; the origin's `skewAdjoint.norm_exp_sub_exp_le` is not ported. The commuting case
is new. Mathlib `d13f23b7` differentiates `NormedSpace.exp` only at `0`
(`hasFDerivAt_exp_zero`), in commutative algebras (`hasFDerivAt_exp`, derivative `exp x • 1`), and
along one-parameter groups `t ↦ exp (t • x)` (`hasDerivAt_exp_smul_const`).

## References

* T. Kato, *Perturbation Theory for Linear Operators*, IX §2 (Duhamel/Dyson series).
* R. Bhatia, *Matrix Analysis*, §X.1 (derivative of the exponential).
-/

@[expose] public section

open scoped Topology
open intervalIntegral Set Filter Asymptotics
open scoped Interval

namespace NormedSpace

variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]

/-- The Duhamel integrand is continuous in the interpolation parameter. -/
theorem continuous_exp_smul_mul_mul_exp_one_sub_smul (X Y M : A) :
    Continuous fun s : ℝ ↦ exp (s • X) * M * exp ((1 - s) • Y) := by
  let : NormedAlgebra ℚ A := NormedAlgebra.restrictScalars ℚ ℝ A
  have h₁ : Continuous fun s : ℝ ↦ exp (s • X) :=
    exp_continuous.comp (continuous_id.smul continuous_const)
  have h₂ : Continuous fun s : ℝ ↦ exp ((1 - s) • Y) :=
    exp_continuous.comp ((continuous_const.sub continuous_id).smul continuous_const)
  exact (h₁.mul continuous_const).mul h₂

/-- The interpolation path `s ↦ exp (s X) exp ((1 - s) Y)` has derivative
`exp (s X) (X - Y) exp ((1 - s) Y)`. -/
theorem hasDerivAt_exp_smul_mul_exp_one_sub_smul (X Y : A) (s : ℝ) :
    HasDerivAt (fun u : ℝ ↦ exp (u • X) * exp ((1 - u) • Y))
      (exp (s • X) * (X - Y) * exp ((1 - s) • Y)) s := by
  have h₁ : HasDerivAt (fun u : ℝ ↦ exp (u • X)) (exp (s • X) * X) s :=
    hasDerivAt_exp_smul_const X s
  have h₂ : HasDerivAt (fun u : ℝ ↦ exp ((1 - u) • Y))
      ((-1 : ℝ) • (Y * exp ((1 - s) • Y))) s := by
    have hlin : HasDerivAt (fun u : ℝ ↦ 1 - u) (-1 : ℝ) s := by
      simpa using (hasDerivAt_id s).const_sub 1
    exact (hasDerivAt_exp_smul_const' Y (1 - s)).scomp s hlin
  refine (HasDerivAt.mul h₁ h₂).congr_deriv ?_
  rw [neg_one_smul]
  noncomm_ring

/-- **Duhamel's formula**: `exp X - exp Y = ∫₀¹ exp (s X) (X - Y) exp ((1 - s) Y) ds`. -/
theorem exp_sub_exp_eq_integral (X Y : A) :
    exp X - exp Y = ∫ s in (0 : ℝ)..1, exp (s • X) * (X - Y) * exp ((1 - s) • Y) := by
  have hderiv : ∀ s ∈ uIcc (0 : ℝ) 1,
      HasDerivAt (fun u : ℝ ↦ exp (u • X) * exp ((1 - u) • Y))
        (exp (s • X) * (X - Y) * exp ((1 - s) • Y)) s :=
    fun s _ ↦ hasDerivAt_exp_smul_mul_exp_one_sub_smul X Y s
  have hint : IntervalIntegrable (fun s : ℝ ↦ exp (s • X) * (X - Y) * exp ((1 - s) • Y))
      MeasureTheory.volume 0 1 :=
    (continuous_exp_smul_mul_mul_exp_one_sub_smul X Y _).intervalIntegrable _ _
  rw [integral_eq_sub_of_hasDerivAt hderiv hint]
  simp [one_smul, zero_smul, exp_zero]

/-- If the Duhamel integrands are contractions, `exp` is `1`-Lipschitz between `X` and `Y`. -/
theorem norm_exp_sub_exp_le_of_forall_norm_mul_mul_le (X Y : A)
    (hiso : ∀ s ∈ Icc (0 : ℝ) 1, ∀ M : A, ‖exp (s • X) * M * exp ((1 - s) • Y)‖ ≤ ‖M‖) :
    ‖exp X - exp Y‖ ≤ ‖X - Y‖ := by
  rw [exp_sub_exp_eq_integral]
  simpa using norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
    (f := fun s ↦ exp (s • X) * (X - Y) * exp ((1 - s) • Y)) (C := ‖X - Y‖)
    fun s hs ↦ hiso s (Ioc_subset_Icc_self (by simpa using hs)) _

variable [NormOneClass A]

/-- The Duhamel integrand is bounded by `‖M‖ e^{max (‖X‖, ‖Y‖)}` on `[0, 1]`. -/
theorem norm_exp_smul_mul_mul_exp_one_sub_smul_le (X Y M : A) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) :
    ‖exp (s • X) * M * exp ((1 - s) • Y)‖ ≤ ‖M‖ * Real.exp (max ‖X‖ ‖Y‖) := by
  let : NormedAlgebra ℚ A := NormedAlgebra.restrictScalars ℚ ℝ A
  have h1 : ‖exp (s • X)‖ ≤ Real.exp (s * ‖X‖) := by
    refine (norm_exp_le_exp_norm' _).trans ?_
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hs.1]
  have h2 : ‖exp ((1 - s) • Y)‖ ≤ Real.exp ((1 - s) * ‖Y‖) := by
    refine (norm_exp_le_exp_norm' _).trans ?_
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by linarith [hs.2])]
  have hmax : s * ‖X‖ + (1 - s) * ‖Y‖ ≤ max ‖X‖ ‖Y‖ := by
    have hX := le_max_left ‖X‖ ‖Y‖
    have hY := le_max_right ‖X‖ ‖Y‖
    nlinarith [hs.1, hs.2]
  calc ‖exp (s • X) * M * exp ((1 - s) • Y)‖
      ≤ ‖exp (s • X)‖ * ‖M‖ * ‖exp ((1 - s) • Y)‖ := by
        refine (norm_mul_le _ _).trans ?_
        gcongr
        exact norm_mul_le _ _
    _ ≤ Real.exp (s * ‖X‖) * ‖M‖ * Real.exp ((1 - s) * ‖Y‖) := by gcongr
    _ = ‖M‖ * Real.exp (s * ‖X‖ + (1 - s) * ‖Y‖) := by rw [Real.exp_add]; ring
    _ ≤ ‖M‖ * Real.exp (max ‖X‖ ‖Y‖) := by gcongr

/-- The **Dyson map** `V ↦ ∫₀¹ exp (s X) V exp ((1 - s) X) ds`, as a continuous linear map; it
is the Fréchet derivative of `exp` at `X` (`hasFDerivAt_exp_expDeriv`). -/
noncomputable def expDeriv (X : A) : A →L[ℝ] A :=
  LinearMap.mkContinuous
    { toFun := fun V ↦ ∫ s in (0 : ℝ)..1, exp (s • X) * V * exp ((1 - s) • X)
      map_add' := fun V W ↦ by
        simp only [mul_add, add_mul]
        exact integral_add
          ((continuous_exp_smul_mul_mul_exp_one_sub_smul X X V).intervalIntegrable _ _)
          ((continuous_exp_smul_mul_mul_exp_one_sub_smul X X W).intervalIntegrable _ _)
      map_smul' := fun c V ↦ by
        simp only [RingHom.id_apply, mul_smul_comm, smul_mul_assoc]
        exact integral_smul c _ }
    (Real.exp ‖X‖) fun V ↦ by
      simp only [LinearMap.coe_mk, AddHom.coe_mk]
      have h := norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
        (f := fun s ↦ exp (s • X) * V * exp ((1 - s) • X)) (C := ‖V‖ * Real.exp ‖X‖)
        fun s hs ↦ by
          have := norm_exp_smul_mul_mul_exp_one_sub_smul_le X X V
            (Ioc_subset_Icc_self (by simpa using hs))
          rwa [max_self] at this
      simpa [mul_comm] using h

theorem expDeriv_apply (X V : A) :
    expDeriv X V = ∫ s in (0 : ℝ)..1, exp (s • X) * V * exp ((1 - s) • X) := rfl

/-- **The commuting case**: if `V` commutes with `X`, the Dyson map at `X` is left
multiplication by `exp X`. -/
theorem expDeriv_apply_of_commute {X V : A} (h : Commute X V) : expDeriv X V = exp X * V := by
  let : NormedAlgebra ℚ A := NormedAlgebra.restrictScalars ℚ ℝ A
  rw [expDeriv_apply]
  have hc (s : ℝ) : exp (s • X) * V * exp ((1 - s) • X) = exp X * V := by
    rw [((h.smul_left s).exp_left).eq, mul_assoc,
      ← exp_add_of_commute ((Commute.refl X).smul_left s |>.smul_right (1 - s)),
      ← add_smul, add_sub_cancel, one_smul, ← (h.exp_left).eq]
  simp only [hc, intervalIntegral.integral_const, sub_zero, one_smul]

/-- The Dyson map applied to a fixed vector is continuous in the base point. -/
theorem continuous_expDeriv_apply (V : A) : Continuous fun X : A ↦ expDeriv X V := by
  let : NormedAlgebra ℚ A := NormedAlgebra.restrictScalars ℚ ℝ A
  simp only [expDeriv_apply]
  refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' ?_ 0 1
  have h₁ : Continuous fun q : A × ℝ ↦ exp (q.2 • q.1) :=
    exp_continuous.comp (continuous_snd.smul continuous_fst)
  have h₂ : Continuous fun q : A × ℝ ↦ exp ((1 - q.2) • q.1) :=
    exp_continuous.comp ((continuous_const.sub continuous_snd).smul continuous_fst)
  exact (h₁.mul continuous_const).mul h₂

/-- The Dyson map at `0` is the identity. -/
theorem expDeriv_zero_apply (V : A) : expDeriv 0 V = V := by
  let : NormedAlgebra ℚ A := NormedAlgebra.restrictScalars ℚ ℝ A
  rw [expDeriv_apply_of_commute (Commute.zero_left V), exp_zero, one_mul]

/-- The second-order remainder of `exp` at `X`: `exp (X + V) - exp X - expDeriv X V` is
`O(‖V‖²)`, uniformly for `‖V‖ ≤ 1`. -/
theorem norm_exp_add_sub_exp_sub_expDeriv_le (X V : A) (hV : ‖V‖ ≤ 1) :
    ‖exp (X + V) - exp X - expDeriv X V‖
      ≤ ‖V‖ ^ 2 * (Real.exp (‖X‖ + 1) * Real.exp ‖X‖) := by
  let : NormedAlgebra ℚ A := NormedAlgebra.restrictScalars ℚ ℝ A
  rw [expDeriv_apply, exp_sub_exp_eq_integral, add_sub_cancel_left, ← integral_sub]
  · have hint : ∀ s ∈ Ι (0 : ℝ) 1,
        ‖exp (s • (X + V)) * V * exp ((1 - s) • X) - exp (s • X) * V * exp ((1 - s) • X)‖
          ≤ ‖V‖ ^ 2 * (Real.exp (‖X‖ + 1) * Real.exp ‖X‖) := by
      intro s hs
      have hs' : s ∈ Icc (0 : ℝ) 1 := Ioc_subset_Icc_self (by simpa using hs)
      rw [← sub_mul, ← sub_mul]
      have hlip : ‖exp (s • (X + V)) - exp (s • X)‖ ≤ ‖V‖ * Real.exp (‖X‖ + 1) := by
        have hsV : ‖s • (X + V) - s • X‖ = s * ‖V‖ := by
          rw [← smul_sub, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg hs'.1]
        refine (norm_exp_sub_exp_le _ _).trans ?_
        rw [hsV]
        have hb : max ‖s • X‖ ‖s • (X + V)‖ ≤ ‖X‖ + 1 := by
          refine max_le ?_ ?_
          · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hs'.1]
            nlinarith [hs'.1, hs'.2, norm_nonneg X]
          · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hs'.1]
            calc s * ‖X + V‖ ≤ 1 * (‖X‖ + ‖V‖) := by
                  gcongr
                  · exact hs'.2
                  · exact norm_add_le _ _
              _ ≤ ‖X‖ + 1 := by linarith
        calc Real.exp (max ‖s • X‖ ‖s • (X + V)‖) * (s * ‖V‖)
            ≤ Real.exp (‖X‖ + 1) * (1 * ‖V‖) :=
              mul_le_mul (Real.exp_le_exp.2 hb)
                (mul_le_mul_of_nonneg_right hs'.2 (norm_nonneg _))
                (mul_nonneg hs'.1 (norm_nonneg _)) (Real.exp_pos _).le
          _ = ‖V‖ * Real.exp (‖X‖ + 1) := by ring
      have hexp : ‖exp ((1 - s) • X)‖ ≤ Real.exp ‖X‖ := by
        refine (norm_exp_le_exp_norm' _).trans ?_
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by linarith [hs'.2])]
        exact Real.exp_le_exp.mpr (by nlinarith [hs'.1, hs'.2, norm_nonneg X])
      calc ‖(exp (s • (X + V)) - exp (s • X)) * V * exp ((1 - s) • X)‖
          ≤ ‖exp (s • (X + V)) - exp (s • X)‖ * ‖V‖ * ‖exp ((1 - s) • X)‖ := by
            refine (norm_mul_le _ _).trans ?_
            gcongr
            exact norm_mul_le _ _
        _ ≤ (‖V‖ * Real.exp (‖X‖ + 1)) * ‖V‖ * Real.exp ‖X‖ := by gcongr
        _ = ‖V‖ ^ 2 * (Real.exp (‖X‖ + 1) * Real.exp ‖X‖) := by ring
    have h := norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1) hint
    simpa using h
  · exact (continuous_exp_smul_mul_mul_exp_one_sub_smul (X + V) X V).intervalIntegrable _ _
  · exact (continuous_exp_smul_mul_mul_exp_one_sub_smul X X V).intervalIntegrable _ _

/-- **Fréchet differentiability of `exp` in a Banach algebra**, with derivative the Dyson map. -/
theorem hasFDerivAt_exp_expDeriv (X : A) : HasFDerivAt exp (expDeriv X) X := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, isLittleO_iff]
  intro ε hε
  set C := Real.exp (‖X‖ + 1) * Real.exp ‖X‖ with hC
  have hC0 : 0 < C := by positivity
  have hev : ∀ᶠ V : A in 𝓝 0, ‖V‖ ≤ min 1 (ε / C) := by
    have : Metric.closedBall (0 : A) (min 1 (ε / C)) ∈ 𝓝 (0 : A) :=
      Metric.closedBall_mem_nhds _ (lt_min one_pos (by positivity))
    filter_upwards [this] with V hV
    simpa using hV
  filter_upwards [hev] with V hV
  have hV1 : ‖V‖ ≤ 1 := hV.trans (min_le_left _ _)
  have hVε : ‖V‖ ≤ ε / C := hV.trans (min_le_right _ _)
  calc ‖exp (X + V) - exp X - expDeriv X V‖ ≤ ‖V‖ ^ 2 * C :=
        norm_exp_add_sub_exp_sub_expDeriv_le X V hV1
    _ = ‖V‖ * (‖V‖ * C) := by ring
    _ ≤ ‖V‖ * ε := by
        gcongr
        rwa [le_div_iff₀ hC0] at hVε
    _ = ε * ‖V‖ := mul_comm _ _

/-- **Chain rule**: along a differentiable path `B`, `t ↦ exp (B t)` has derivative
`∫₀¹ exp (s B t) B' exp ((1 - s) B t) ds`. -/
theorem hasDerivAt_exp_comp {B : ℝ → A} {B' : A} {t : ℝ} (hB : HasDerivAt B B' t) :
    HasDerivAt (fun u ↦ exp (B u))
      (∫ s in (0 : ℝ)..1, exp (s • B t) * B' * exp ((1 - s) • B t)) t := by
  have := (hasFDerivAt_exp_expDeriv (B t)).comp_hasDerivAt t hB
  simpa only [expDeriv_apply, Function.comp_def] using this

end NormedSpace
