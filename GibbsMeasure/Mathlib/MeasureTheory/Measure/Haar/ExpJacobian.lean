/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.MeasureTheory.Measure.Haar.UnitarySubgroupDensity
public import GibbsMeasure.Mathlib.Analysis.InnerProductSpace.SkewAdjointExpIntegral

/-!
# The left-trivialised derivative of the exponential coordinates as an `Ad`-average

For the Lie algebra datum `j : E → 𝔲`, `p` of a subgroup of the unitary group, the density of
Haar measure in exponential coordinates is `|det (Unitary.expCoordDeriv j p x)|`
(`Unitary.eventually_map_restrict_subgroupExpChart_eq_smul_withDensity`). By Duhamel's formula
it is the average over the one-parameter group `u_t = exp (i t j x)` of the adjoint action read in
the coordinates (`Unitary.expCoordDeriv_apply_eq_integral`):

`expCoordDeriv j p x V = ∫₀¹ p (ℜ (u_t⋆ (j V) u_t)) dt`.

When `j E` is closed under the bracket `[i j x, j y]` (the Lie algebra hypothesis, satisfied by
`𝔰𝔲(n)`: `Matrix.specialUnitaryGroup.exists_tracelessToSelfAdjoint_eq_commutator`), the adjoint
action read in the coordinates, `Unitary.expCoordAd j p x : V ↦ p (ℜ [i j x, j V])` (`ad x`),
integrates the conjugation: `j (exp (-t ad x) V) = u_t⋆ (j V) u_t`
(`Unitary.coe_exp_neg_smul_expCoordAd_apply`: both sides are `j V` at `0`, and
`u_t (j (exp (-t ad x) V)) u_t⋆` has derivative `0`). Hence **rs18 (12.1)**,

`expCoordDeriv j p x = ∫₀¹ exp (-t ad x) dt` (`Unitary.expCoordDeriv_eq_integral_exp_neg_smul`),

and **rs18 (12.2)** (`Unitary.exp_neg_finrank_mul_sq_div_twelve_le_det_expCoordDeriv`): for a
Euclidean structure `⟪ψ ·, ψ ·⟫` on `E` for which `ad x` is skew (an `Ad`-invariant inner
product) and `‖ψ (ad x v)‖ ≤ r ‖ψ v‖`, `r ≤ 1`,
`exp (-m r² / 12) ≤ det (expCoordDeriv j p x) ≤ 1`, `m = dim E`.
-/

@[expose] public section

open Complex

namespace Unitary

variable {A : Type*} [CStarAlgebra A] [FiniteDimensional ℂ A] [Nontrivial A] {E : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] (j : E →ₗᵢ[ℝ] selfAdjoint A) (p : selfAdjoint A →L[ℝ] E)

/-- **The left-trivialised derivative of the exponential coordinates is the `Ad`-average**:
`expCoordDeriv j p x V = ∫₀¹ p (ℜ (exp (-t i j x) (j V) exp (t i j x))) dt`. -/
theorem expCoordDeriv_apply_eq_integral [CompleteSpace E] (x V : E) :
    expCoordDeriv j p x V = ∫ t in (0 : ℝ)..1, p (realPart
      (NormedSpace.exp (-(t • expCoordGen j x)) * (j V : A) *
        NormedSpace.exp (t • expCoordGen j x))) := by
  let : NormedAlgebra ℚ A := NormedAlgebra.restrictScalars ℚ ℝ A
  set Y := expCoordGen j x with hY
  have hcont (W : A) : Continuous fun s : ℝ ↦
      NormedSpace.exp (s • Y) * W * NormedSpace.exp ((1 - s) • Y) :=
    NormedSpace.continuous_exp_smul_mul_mul_exp_one_sub_smul Y Y W
  have hpt (s : ℝ) : expCoordProj p ((-I) • (NormedSpace.exp (-Y) * (NormedSpace.exp (s • Y) *
      (I • (j V : A)) * NormedSpace.exp ((1 - s) • Y)))) =
      p (realPart (NormedSpace.exp (-((1 - s) • Y)) * (j V : A) *
        NormedSpace.exp ((1 - s) • Y))) := by
    have he : NormedSpace.exp (-Y) * NormedSpace.exp (s • Y) =
        NormedSpace.exp (-((1 - s) • Y)) := by
      rw [← NormedSpace.exp_add_of_commute ((Commute.refl Y).neg_left.smul_right s)]
      congr 1
      rw [sub_smul, one_smul, neg_sub]
      abel
    rw [expCoordProj_apply, ← mul_assoc, ← mul_assoc, he, mul_smul_comm, smul_mul_assoc,
      smul_smul, neg_mul, I_mul_I, neg_neg, one_smul]
  have hsub := intervalIntegral.integral_comp_sub_left (a := 0) (b := 1)
    (fun t : ℝ ↦ p (realPart (NormedSpace.exp (-(t • Y)) * (j V : A) *
      NormedSpace.exp (t • Y)))) (1 : ℝ)
  simp only [sub_zero, sub_self] at hsub
  have hint : IntervalIntegrable (fun s : ℝ ↦ NormedSpace.exp (s • Y) * (I • (j V : A)) *
      NormedSpace.exp ((1 - s) • Y)) MeasureTheory.volume 0 1 :=
    (hcont _).intervalIntegrable _ _
  have hmul := (ContinuousLinearMap.mul ℝ A (NormedSpace.exp (-Y))).intervalIntegral_comp_comm hint
  simp only [ContinuousLinearMap.mul_apply'] at hmul
  have hint' : IntervalIntegrable (fun s : ℝ ↦ (-I) • (NormedSpace.exp (-Y) *
      (NormedSpace.exp (s • Y) * (I • (j V : A)) * NormedSpace.exp ((1 - s) • Y))))
      MeasureTheory.volume 0 1 :=
    ((continuous_const.mul (hcont _)).const_smul _).intervalIntegrable _ _
  rw [← hsub, intervalIntegral.integral_congr fun s _ ↦ (hpt s).symm,
    (expCoordProj p).intervalIntegral_comp_comm hint', intervalIntegral.integral_smul, hmul,
    expCoordDeriv_apply, NormedSpace.expDeriv_apply, expCoordGen_apply j V, expCoordProj_apply]

omit [Nontrivial A] in
/-- **The adjoint action read in the exponential coordinates**:
`ad x : V ↦ p (ℜ [i j x, j V])`. -/
noncomputable def expCoordAd (x : E) : E →L[ℝ] E :=
  (expCoordProj p).comp ((ContinuousLinearMap.mul ℝ A (expCoordGen j x) -
    (ContinuousLinearMap.mul ℝ A).flip (expCoordGen j x)).comp
      (((selfAdjoint.submodule ℝ A).subtypeL : selfAdjoint A →L[ℝ] A).comp
        j.toContinuousLinearMap))

omit [Nontrivial A] in
theorem expCoordAd_apply (x V : E) :
    expCoordAd j p x V = p (realPart (expCoordGen j x * j V - j V * expCoordGen j x)) :=
  rfl

omit [Nontrivial A] in
/-- When `j E` is closed under the bracket, `j (ad x V) = [i j x, j V]`. -/
theorem coe_expCoordAd_apply (hp : ∀ x, p (j x) = x)
    (hLie : ∀ x y : E, ∃ z : E, (j z : A) = expCoordGen j x * j y - j y * expCoordGen j x)
    (x V : E) :
    (j (expCoordAd j p x V) : A) = expCoordGen j x * j V - j V * expCoordGen j x := by
  obtain ⟨z, hz⟩ := hLie x V
  rw [expCoordAd_apply, ← hz, selfAdjoint.realPart_coe, hp]

omit [Nontrivial A] in
/-- **The adjoint action of the one-parameter group, read in the coordinates**: when `j E` is
closed under the bracket, `j (exp (-t ad x) V) = exp (-t i j x) (j V) exp (t i j x)`. -/
theorem coe_exp_neg_smul_expCoordAd_apply [CompleteSpace E] (hp : ∀ x, p (j x) = x)
    (hLie : ∀ x y : E, ∃ z : E, (j z : A) = expCoordGen j x * j y - j y * expCoordGen j x)
    (x V : E) (t : ℝ) :
    (j (NormedSpace.exp (-(t • expCoordAd j p x)) V) : A) =
      NormedSpace.exp (-(t • expCoordGen j x)) * j V * NormedSpace.exp (t • expCoordGen j x) := by
  let : NormedAlgebra ℚ A := NormedAlgebra.restrictScalars ℚ ℝ A
  let : NormedAlgebra ℚ (E →L[ℝ] E) := NormedAlgebra.restrictScalars ℚ ℝ (E →L[ℝ] E)
  set a := expCoordGen j x with ha
  set K := expCoordAd j p x with hK
  let L : (E →L[ℝ] E) →L[ℝ] A := ((selfAdjoint.submodule ℝ A).subtypeL.comp
    j.toContinuousLinearMap).comp (ContinuousLinearMap.apply ℝ E V)
  have hL (T : E →L[ℝ] E) : L T = (j (T V) : A) := rfl
  set Z : ℝ → A := fun s ↦ (j (NormedSpace.exp (s • -K) V) : A) with hZ
  have hZd (s : ℝ) : HasDerivAt Z (-(a * Z s - Z s * a)) s := by
    have h : HasDerivAt Z (L (-K * NormedSpace.exp (s • -K))) s :=
      L.hasFDerivAt.comp_hasDerivAt s (hasDerivAt_exp_smul_const' (-K) s)
    convert h using 1
    rw [hL, mul_apply_eq_comp, neg_apply, map_neg, NegMemClass.coe_neg,
      coe_expCoordAd_apply j p hp hLie]
  -- `u_t (j (exp (-t ad x) V)) u_t⋆` is constant
  set h : ℝ → A := fun s ↦ NormedSpace.exp (s • a) * Z s * NormedSpace.exp (s • -a) with hh
  have hhd (s : ℝ) : HasDerivAt h 0 s := by
    have := ((hasDerivAt_exp_smul_const a s).mul (hZd s)).mul (hasDerivAt_exp_smul_const' (-a) s)
    convert this using 1
    simp only [Pi.mul_apply]
    noncomm_ring
  have hconst := is_const_of_deriv_eq_zero (fun s ↦ (hhd s).differentiableAt)
    (fun s ↦ (hhd s).deriv) t 0
  have h0 : h 0 = (j V : A) := by
    simp [hh, hZ]
  have hexp (c : A) : NormedSpace.exp (-c) * NormedSpace.exp c = 1 := by
    rw [← NormedSpace.exp_add_of_commute (Commute.neg_left (Commute.refl c)), neg_add_cancel,
      NormedSpace.exp_zero]
  calc (j (NormedSpace.exp (-(t • K)) V) : A) = Z t := by simp only [hZ, smul_neg]
    _ = NormedSpace.exp (-(t • a)) * h t * NormedSpace.exp (t • a) := by
        simp only [hh, smul_neg]
        calc Z t = NormedSpace.exp (-(t • a)) * NormedSpace.exp (t • a) * Z t *
              (NormedSpace.exp (-(t • a)) * NormedSpace.exp (t • a)) := by
                rw [hexp, one_mul, mul_one]
          _ = _ := by noncomm_ring
    _ = _ := by rw [hconst, h0]

/-- **The left-trivialised derivative of the exponential coordinates is `∫₀¹ e^{-t ad x} dt`**
(rs18 (12.1)) when `j E` is closed under the bracket `[i j x, j y]`. -/
theorem expCoordDeriv_eq_integral_exp_neg_smul [CompleteSpace E] (hp : ∀ x, p (j x) = x)
    (hLie : ∀ x y : E, ∃ z : E, (j z : A) = expCoordGen j x * j y - j y * expCoordGen j x)
    (x : E) :
    expCoordDeriv j p x = ∫ t in (0 : ℝ)..1, NormedSpace.exp (-(t • expCoordAd j p x)) := by
  let : NormedAlgebra ℚ (E →L[ℝ] E) := NormedAlgebra.restrictScalars ℚ ℝ (E →L[ℝ] E)
  ext V
  rw [ContinuousLinearMap.intervalIntegral_apply ((NormedSpace.exp_continuous.comp
    (continuous_id.smul continuous_const).neg).intervalIntegrable _ _),
    expCoordDeriv_apply_eq_integral]
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  rw [← coe_exp_neg_smul_expCoordAd_apply j p hp hLie, selfAdjoint.realPart_coe, hp]

open scoped InnerProductSpace in
/-- **The Haar Jacobian bound** (rs18 (12.2)): when `j E` is closed under the bracket, for a
Euclidean structure `⟪ψ ·, ψ ·⟫` on `E` (`ψ` injective into a real inner product space) for which
`ad x` is skew and `‖ψ (ad x v)‖ ≤ r ‖ψ v‖` with `0 ≤ r ≤ 1`,
`exp (-m r² / 12) ≤ det (expCoordDeriv j p x) ≤ 1`, `m = dim E`. -/
theorem exp_neg_finrank_mul_sq_div_twelve_le_det_expCoordDeriv [FiniteDimensional ℝ E]
    (hp : ∀ x, p (j x) = x)
    (hLie : ∀ x y : E, ∃ z : E, (j z : A) = expCoordGen j x * j y - j y * expCoordGen j x)
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] {ψ : E →ₗ[ℝ] F}
    (hψ : Function.Injective ψ) {x : E}
    (hAd : ∀ v w, ⟪ψ (expCoordAd j p x v), ψ w⟫_ℝ = -⟪ψ v, ψ (expCoordAd j p x w)⟫_ℝ)
    {r : ℝ} (hr0 : 0 ≤ r) (hr : ∀ v, ‖ψ (expCoordAd j p x v)‖ ≤ r * ‖ψ v‖) (hr1 : r ≤ 1) :
    Real.exp (-(Module.finrank ℝ E * r ^ 2) / 12) ≤ (expCoordDeriv j p x).det ∧
      (expCoordDeriv j p x).det ≤ 1 := by
  rw [expCoordDeriv_eq_integral_exp_neg_smul j p hp hLie x]
  exact ContinuousLinearMap.exp_neg_finrank_mul_sq_div_twelve_le_det_integral_exp_neg_smul_of_inner
    hψ hAd hr0 hr hr1

end Unitary
