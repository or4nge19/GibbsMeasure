/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.Analytic.RealBoxMultiplier
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.Normed.Module.Convex
public import Mathlib.Analysis.Convex.PathConnected

/-!
# The kernel comparison domain of a small polymer

The domain `Ω = {|Im z₁|, |Im z₂| < 2, |z₃|, |z₄| < 2}` (`kernelComparisonDomain`) and the leg
phases `e^{i σ e Λ_z}` of the linear gauges `Λ_z = -∑ⱼ zⱼ vⱼ` (`legPhase`) of RNM1
Proposition 5.2 (`prop:rg-small-polymer-kernel-comparison`), and the analytic step for a function
`F` on `Ω`:

* `norm_le_exp_mul_norm_of_gauge`: if `F` is holomorphic on `Ω`, the product of `F` with the leg
  phases equals `F 0` on the real box `(-2, 2)⁴`, and every leg reads the imaginary constants with
  `e |v₁|, e |v₃| ≤ 1`, then `|F(1, i, 1, i)| ≤ e^{2 #legs} |F 0|`. It is the instance at `Ω` of
  `AnalyticOnNhd.norm_le_prod_mul_norm_of_forall_real`.

The gauge identity on the real box and the leg bounds are hypotheses on `F` here. For the
kernels of an activity family, the identity is discharged from the real gauge covariance of the
family in `Renormalization/ActivityGauge` (`IsGaugeCovariant.norm_repr_le_of_gauge`).

## References

* RNM1: *Relevant extraction and contraction of local interactions*, Proposition 5.2 and its proof.
-/

@[expose] public section

noncomputable section

open Set Finset Metric

namespace AbelianGauge

/-- The domain `Ω = {|Im z₁|, |Im z₂| < 2, |z₃|, |z₄| < 2}` of RNM1 Proposition 5.2, as the
product of its coordinate sets. -/
def kernelComparisonDomain : Fin 4 → Set ℂ :=
  ![{z | |z.im| < 2}, {z | |z.im| < 2}, ball 0 2, ball 0 2]

theorem isPreconnected_kernelComparisonDomain (j : Fin 4) :
    IsPreconnected (kernelComparisonDomain j) := by
  have hstrip : IsPreconnected {z : ℂ | |z.im| < 2} := by
    have h : {z : ℂ | |z.im| < 2} = Complex.imLm ⁻¹' Ioo (-2) 2 := by
      ext z
      simp [abs_lt]
    rw [h]
    exact ((convex_Ioo (-2 : ℝ) 2).linear_preimage Complex.imLm).isPreconnected
  fin_cases j
  · exact hstrip
  · exact hstrip
  · exact (convex_ball (0 : ℂ) 2).isPreconnected
  · exact (convex_ball (0 : ℂ) 2).isPreconnected

theorem ofReal_mem_kernelComparisonDomain (j : Fin 4) (t : ℝ) (ht : |t| < 2) :
    (t : ℂ) ∈ kernelComparisonDomain j := by
  fin_cases j <;> simp [kernelComparisonDomain, ht]

/-- The leg phase `e^{i σ e Λ_z}` of a leg with sign `σ` (`+1` unbarred, `-1` barred), reading
the constants through `v` (`Λ_z = -∑ⱼ zⱼ vⱼ`). -/
def legPhase (e σ : ℝ) (v : Fin 4 → ℝ) (z : Fin 4 → ℂ) : ℂ :=
  Complex.exp (Complex.I * σ * e * -∑ j, z j * v j)

theorem analyticAt_legPhase (e σ : ℝ) (v : Fin 4 → ℝ) (z : Fin 4 → ℂ) :
    AnalyticAt ℂ (legPhase e σ v) z := by
  unfold legPhase
  refine (analyticAt_const.mul (Finset.analyticAt_fun_sum _ fun j _ ↦ ?_).neg).cexp
  exact ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 4 ↦ ℂ) j).analyticAt z).mul
    analyticAt_const

/-- **The analytic step of RNM1 Proposition 5.2, for a function on `Ω`**: let `F` be holomorphic on
`Ω = {|Im z₁|, |Im z₂| < 2, |z₃|, |z₄| < 2}`, and let the product of `F` with the leg phases equal
`F 0` on the real box `(-2, 2)⁴` (the real gauge covariance). If every leg, of sign `±1`, reads
the imaginary constants with `e |v₁|, e |v₃| ≤ 1`, then `|F(1, i, 1, i)| ≤ e^{2 #legs} |F 0|`. -/
theorem norm_le_exp_mul_norm_of_gauge {ι : Type*} [Fintype ι] {e : ℝ} (σ : ι → ℝ)
    (hσ : ∀ a, |σ a| = 1) (v : ι → Fin 4 → ℝ) (hv1 : ∀ a, e * |v a 1| ≤ 1)
    (hv3 : ∀ a, e * |v a 3| ≤ 1) (he : 0 ≤ e) {F : (Fin 4 → ℂ) → ℂ}
    (hF : AnalyticOnNhd ℂ F (univ.pi kernelComparisonDomain))
    (hgauge : ∀ x : Fin 4 → ℝ, (∀ j, |x j| < 2) →
      F (fun j ↦ (x j : ℂ)) * ∏ a, legPhase e (σ a) (v a) (fun j ↦ (x j : ℂ)) = F 0) :
    ‖F ![1, Complex.I, 1, Complex.I]‖ ≤ Real.exp (2 * Fintype.card ι) * ‖F 0‖ := by
  have hz₀ : ![1, Complex.I, 1, Complex.I] ∈ univ.pi kernelComparisonDomain := by
    intro j _
    fin_cases j <;> simp [kernelComparisonDomain]
  have hleg : ∀ a, ‖(legPhase e (σ a) (v a) ![1, Complex.I, 1, Complex.I])⁻¹‖ ≤ Real.exp 2 :=
    fun a ↦ by
    have hsum : ∑ j, ![1, Complex.I, 1, Complex.I] j * (v a j : ℂ) =
        ((v a 0 + v a 2 : ℝ) : ℂ) + ((v a 1 + v a 3 : ℝ) : ℂ) * Complex.I := by
      simp [Fin.sum_univ_four]
      ring
    have hre : (-(Complex.I * (σ a : ℂ) * (e : ℂ) * -(((v a 0 + v a 2 : ℝ) : ℂ) +
        ((v a 1 + v a 3 : ℝ) : ℂ) * Complex.I))).re = -(σ a * e * (v a 1 + v a 3)) := by
      simp [Complex.mul_re, Complex.mul_im]
      ring
    rw [legPhase, hsum, ← Complex.exp_neg, Complex.norm_exp, Real.exp_le_exp, hre]
    have hb : |σ a * e * (v a 1 + v a 3)| ≤ 2 := by
      rw [abs_mul, abs_mul, hσ a, one_mul, abs_of_nonneg he]
      calc e * |v a 1 + v a 3| ≤ e * (|v a 1| + |v a 3|) :=
            mul_le_mul_of_nonneg_left (abs_add_le _ _) he
        _ ≤ 2 := by linarith [hv1 a, hv3 a]
    linarith [(abs_le.1 hb).1]
  have h := AnalyticOnNhd.norm_le_prod_mul_norm_of_forall_real
    isPreconnected_kernelComparisonDomain (a := fun _ ↦ 2) (fun _ ↦ two_pos)
    (fun j t ht ↦ ofReal_mem_kernelComparisonDomain j t ht) hF (S := univ)
    (P := fun a ↦ legPhase e (σ a) (v a)) (fun a _ z _ ↦ analyticAt_legPhase _ _ _ z) hgauge hz₀
    (fun a _ ↦ Complex.exp_ne_zero _) (B := fun _ ↦ Real.exp 2) (fun a _ ↦ hleg a)
  rw [Finset.prod_const, Finset.card_univ, ← Real.exp_nat_mul] at h
  rwa [mul_comm (Fintype.card ι : ℝ)] at h

end AbelianGauge
