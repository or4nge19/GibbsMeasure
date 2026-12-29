/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.Normed.Algebra.ExpBarycenter.LocalLogTaylor
public import GibbsMeasure.Model.LatticeGauge.BackgroundField.Covariance
public import GibbsMeasure.Model.LatticeGauge.BackgroundField.CurrentInsertion

/-!
# The gauge chart to second order

* `exists_norm_linkChart_sub_le`: the link chart
  `linkChart a z a' = -i log (e^{i a} e^{i z} e^{-i a'})` is
  `a + z - a' + (i/2) ([a, z] + [a', z] - [a, a'])` up to `59 (‖a‖ + ‖z‖ + ‖a'‖)³`
  (Baker–Campbell–Hausdorff to second order, `NormedSpace.exists_norm_localLog_prod_exp_sub_le`);
* `exists_norm_linkChart_sub_gaugeChart_le` (T. Bałaban, CMP 99 (1985), 389, (3.116); [CA]
  I:13688–13702): the gauge transform `(iη)⁻¹ log [e^{i ω(b₋)} e^{i η A(b)} e^{-i R_b ω(b₊)}]` of a
  bond variable is `A - D_U ω + c⁽¹⁾(A, ω) + c⁽²⁾(ω, ω)` (`gaugeChartCross`, `gaugeChartQuad`) up
  to `59 η⁻¹ (‖ω(b₋)‖ + η ‖A(b)‖ + ‖ω(b₊)‖)³`, with a radius independent of the background, the
  spacing and the fields. This is the identification of the second-order terms of
  `BackgroundField/CurrentInsertion`.
-/

@[expose] public section

open Complex NormedSpace

namespace LatticeGauge

variable {A : Type*} [CStarAlgebra A]

/-- **The link chart to second order**: there is `ρ > 0` such that for
`‖a‖ + ‖z‖ + ‖a'‖ < ρ`, the link chart `-i log (e^{i a} e^{i z} e^{-i a'})` is
`a + z - a' + (i/2) ([a, z] + [a', z] - [a, a'])` up to `59 (‖a‖ + ‖z‖ + ‖a'‖)³`. -/
theorem exists_norm_linkChart_sub_le : ∃ ρ > 0, ∀ a z a' : A, ‖a‖ + ‖z‖ + ‖a'‖ < ρ →
    ‖linkChart a z a' - (a + z - a' + (I / 2) • (a * z - z * a + (a' * z - z * a') -
      (a * a' - a' * a)))‖ ≤ 59 * (‖a‖ + ‖z‖ + ‖a'‖) ^ 3 := by
  obtain ⟨ρ, hρ, h⟩ := exists_norm_localLog_prod_exp_sub_le (A := A)
  refine ⟨ρ, hρ, fun a z a' hs ↦ ?_⟩
  set l : List A := [I • a, I • z, -(I • a')]
  have hn : (l.map (‖·‖)).sum = ‖a‖ + ‖z‖ + ‖a'‖ := by
    simp [l, norm_smul, add_assoc]
  have hp : (l.map NormedSpace.exp).prod = conjExp a z a' := by
    simp [l, conjExp, mul_assoc]
  have key := h l (hn ▸ hs)
  rw [hp, hn] at key
  have ht : a + z - a' + (I / 2) • (a * z - z * a + (a' * z - z * a') - (a * a' - a' * a)) =
      -(I • (l.sum + (2 : ℝ)⁻¹ • (List.expProdDeriv₂ l - l.sum * l.sum))) := by
    have h2 : ∀ x : A, (2 : ℝ)⁻¹ • x = (2 : ℂ)⁻¹ • x := fun x ↦ by
      rw [← Complex.coe_smul]
      norm_num
    simp only [l, List.expProdDeriv₂, List.sum_cons, List.sum_nil, add_zero, h2, mul_add,
      add_mul, mul_neg, neg_mul, smul_mul_smul_comm, smul_add, smul_sub, smul_neg, smul_smul,
      I_mul_I, neg_smul, one_smul, mul_zero]
    module
  rw [ht, linkChart, sub_neg_eq_add, neg_add_eq_sub, ← smul_sub, norm_smul, norm_I, one_mul,
    norm_sub_rev]
  exact key

/-! ### The gauge transform of a bond variable -/

section Chart

variable {X ι : Type*} [AddCommGroup X] (e : ι → X) (U : LatticeLink X ι → unitary A)

/-- **The gauge chart to second order** (T. Bałaban, CMP 99 (1985), 389, (3.116); [CA]
I:13688–13702): at a background `U` with spacing `η`, the gauge transform
`(iη)⁻¹ log [e^{i ω(b₋)} e^{i η A(b)} e^{-i R_b ω(b₊)}]` of a bond variable `A` by a gauge
function `ω`, `R_b ω = U(b) ω U(b)⋆`, is `A - D_U ω + c⁽¹⁾(A, ω) + c⁽²⁾(ω, ω)` (`D_U ω =
η⁻¹ covariantDiffC`, `c⁽¹⁾ = gaugeChartCross`, `c⁽²⁾ = gaugeChartQuad`) up to
`59 η⁻¹ (‖ω(b₋)‖ + η ‖A(b)‖ + ‖ω(b₊)‖)³`, for that sum below a radius `ρ` independent of `U`,
`η`, `A`, `ω`. -/
theorem exists_norm_linkChart_sub_gaugeChart_le : ∃ ρ > 0, ∀ η : ℝ, 0 < η →
    ∀ (a : LatticeLink X ι → A) (ω : X → A) (l : LatticeLink X ι),
      ‖ω l.site‖ + η * ‖a l‖ + ‖ω (l.target e)‖ < ρ →
      ‖η⁻¹ • linkChart (ω l.site) (η • a l) ((U l : A) * ω (l.target e) * star (U l : A)) -
          (a l - η⁻¹ • covariantDiffC e U ω l + gaugeChartCross e U a ω l +
            gaugeChartQuad e U η ω ω l)‖ ≤
        η⁻¹ * (59 * (‖ω l.site‖ + η * ‖a l‖ + ‖ω (l.target e)‖) ^ 3) := by
  obtain ⟨ρ, hρ, h⟩ := exists_norm_linkChart_sub_le (A := A)
  refine ⟨ρ, hρ, fun η hη a ω l hs ↦ ?_⟩
  set a₀ := ω l.site with ha₀
  set a₁ := (U l : A) * ω (l.target e) * star (U l : A) with ha₁
  have hn₁ : ‖a₁‖ = ‖ω (l.target e)‖ := by
    simp only [a₁]
    rw [mul_assoc, CStarRing.norm_coe_unitary_mul, ← Unitary.coe_star,
      CStarRing.norm_mul_coe_unitary]
  have hnz : ‖η • a l‖ = η * ‖a l‖ := by rw [norm_smul, Real.norm_of_nonneg hη.le]
  have key := h a₀ (η • a l) a₁ (by rw [hnz, hn₁]; exact hs)
  rw [hnz, hn₁] at key
  set T := a₀ + η • a l - a₁ + (I / 2) • (a₀ * (η • a l) - (η • a l) * a₀ +
    (a₁ * (η • a l) - (η • a l) * a₁) - (a₀ * a₁ - a₁ * a₀))
  have hη0 : η ≠ 0 := hη.ne'
  have hT : T = η • (a l - η⁻¹ • covariantDiffC e U ω l + gaugeChartCross e U a ω l +
      gaugeChartQuad e U η ω ω l) := by
    rw [gaugeChartQuad_self_eq, covariantDiffC_apply, smul_add, smul_add, smul_sub,
      smul_inv_smul₀ hη0, show (2 * I * (η : ℂ))⁻¹ = (η : ℂ)⁻¹ * (2 * I)⁻¹ by rw [mul_inv]; ring,
      ← smul_smul, ← Complex.ofReal_inv, Complex.coe_smul, smul_inv_smul₀ hη0, mul_inv, inv_I]
    simp only [T, gaugeChartCross, Ring.lie_def, ← Complex.coe_smul, mul_add, add_mul,
      smul_add, smul_sub, smul_mul_assoc, mul_smul_comm, smul_smul]
    rw [← ha₀, ← ha₁]
    module
  have hG : η⁻¹ • T = a l - η⁻¹ • covariantDiffC e U ω l + gaugeChartCross e U a ω l +
      gaugeChartQuad e U η ω ω l := by
    rw [hT, inv_smul_smul₀ hη0]
  rw [← hG, ← smul_sub, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hη.le)]
  exact mul_le_mul_of_nonneg_left key (inv_nonneg.2 hη.le)

end Chart

end LatticeGauge
