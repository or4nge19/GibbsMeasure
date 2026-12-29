/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.Fourier.PoissonSummation.EuclideanSpace
public import GibbsMeasure.Mathlib.Analysis.Fourier.BoxFourier
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Poisson summation over a scaled shifted lattice

For `R > 0` and a shift `θ`, the frequencies `ξ_n = (n + θ) / R` (`EuclideanSpace.shiftedFreq`)
form the lattice `R⁻¹ (ℤ^ι + θ)`. For a continuous `G` with `G` and `𝓕 G` both `O(‖x‖^{-b})`,
`b > |ι|`:

  `R^{-|ι|} ∑_n G(ξ_n) = ∑_m 𝓕 G (R m) 𝐞 ⟪θ, m⟫` (`EuclideanSpace.tsum_shiftedFreq_eq`),

the case `x = θ` of `EuclideanSpace.tsum_eq_tsum_fourier_of_rpow_decay` for `G (R⁻¹ ·)`, whose
transform is `R^{|ι|} 𝓕 G (R ·)` (`MeasureTheory.Measure.integral_comp_inv_smul_of_nonneg`).
For `θ = ½` the phases are `𝐞 ⟪θ, m⟫ = (-1)^{m₁ + ⋯}`: the image sum of an antiperiodic torus.
-/

@[expose] public section

open MeasureTheory Filter Asymptotics Real
open scoped FourierTransform InnerProductSpace Topology

noncomputable section

namespace EuclideanSpace

variable {ι : Type*} [Fintype ι]

/-- `O(‖x‖^{-b})` at infinity is preserved by a nonzero dilation. -/
theorem isBigO_comp_smul_rpow {E : Type*} [NormedAddCommGroup E] {G : EuclideanSpace ℝ ι → E}
    {b : ℝ} (hG : G =O[cocompact _] fun x ↦ ‖x‖ ^ (-b)) {c : ℝ} (hc : c ≠ 0) :
    (fun x ↦ G (c • x)) =O[cocompact _] fun x ↦ ‖x‖ ^ (-b) := by
  have ht : Tendsto (fun x : EuclideanSpace ℝ ι ↦ c • x) (cocompact _) (cocompact _) := by
    have h := (Homeomorph.smulOfNeZero (α := EuclideanSpace ℝ ι) c hc).map_cocompact
    exact tendsto_map.mono_right h.le
  refine (hG.comp_tendsto ht).trans (IsBigO.of_bound (|c| ^ (-b)) ?_)
  refine Eventually.of_forall fun x ↦ ?_
  simp only [Function.comp_apply, norm_smul, Real.norm_eq_abs]
  rw [abs_of_nonneg (Real.rpow_nonneg (mul_nonneg (abs_nonneg c) (norm_nonneg x)) _),
    abs_of_nonneg (Real.rpow_nonneg (norm_nonneg x) _),
    Real.mul_rpow (abs_nonneg c) (norm_nonneg x)]

/-- **Poisson summation over the scaled shifted lattice**: for continuous `G` with `G` and `𝓕 G`
both `O(‖x‖^{-b})`, `b > |ι|`, `R^{-|ι|} ∑_n G(ξ_n) = ∑_m 𝓕 G (R m) 𝐞 ⟪θ, m⟫`. -/
theorem tsum_shiftedFreq_eq {G : EuclideanSpace ℝ ι → ℂ} (hc : Continuous G) {b : ℝ}
    (hb : (Fintype.card ι : ℝ) < b) (hG : G =O[cocompact _] fun x ↦ ‖x‖ ^ (-b))
    (hFG : 𝓕 G =O[cocompact _] fun x ↦ ‖x‖ ^ (-b)) {R : ℝ} (hR : 0 < R) (θ : ι → ℝ) :
    ((R ^ Fintype.card ι)⁻¹ : ℝ) * ∑' n : ι → ℤ, G (shiftedFreq R θ n) =
      ∑' m : ι → ℤ, 𝓕 G (R • WithLp.toLp 2 (Int.cast ∘ m : ι → ℝ)) *
        𝐞 ⟪WithLp.toLp 2 θ, WithLp.toLp 2 (Int.cast ∘ m : ι → ℝ)⟫_ℝ := by
  set f : EuclideanSpace ℝ ι → ℂ := fun x ↦ G (R⁻¹ • x)
  have hfin : Module.finrank ℝ (EuclideanSpace ℝ ι) = Fintype.card ι := by simp
  -- the transform of the dilation
  have hFf : ∀ w, 𝓕 f w = ((R ^ Fintype.card ι : ℝ) : ℂ) * 𝓕 G (R • w) := fun w ↦ by
    rw [Real.fourier_eq, Real.fourier_eq]
    have h := Measure.integral_comp_inv_smul_of_nonneg (volume : Measure (EuclideanSpace ℝ ι))
      (fun y ↦ 𝐞 (-⟪y, R • w⟫_ℝ) • G y) hR.le
    rw [hfin] at h
    rw [← Complex.real_smul, ← h]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    simp only [f, inner_smul_left, inner_smul_right, RCLike.conj_to_real]
    rw [← mul_assoc, mul_inv_cancel₀ hR.ne', one_mul]
  have hfc : Continuous f := hc.comp (continuous_const_smul _)
  have hf : f =O[cocompact _] fun x ↦ ‖x‖ ^ (-b) := isBigO_comp_smul_rpow hG (inv_ne_zero hR.ne')
  have hFf' : 𝓕 f =O[cocompact _] fun x ↦ ‖x‖ ^ (-b) := by
    have h1 := isBigO_comp_smul_rpow hFG hR.ne'
    have h2 : 𝓕 f = fun w ↦ ((R ^ Fintype.card ι : ℝ) : ℂ) * 𝓕 G (R • w) := funext hFf
    rw [h2]
    exact h1.const_mul_left _
  have hP := tsum_eq_tsum_fourier_of_rpow_decay hfc hb hf hFf' (WithLp.toLp 2 θ)
  have hl : ∀ n : ι → ℤ, f (WithLp.toLp 2 θ + WithLp.toLp 2 (Int.cast ∘ n : ι → ℝ)) =
      G (shiftedFreq R θ n) := fun n ↦ by
    simp only [f, shiftedFreq]
    congr 1
    ext μ
    simp only [PiLp.smul_apply, PiLp.add_apply, Function.comp_apply, smul_eq_mul]
    ring
  simp only [hl, hFf] at hP
  rw [hP, ← tsum_mul_left]
  refine tsum_congr fun m ↦ ?_
  have hRn : ((R ^ Fintype.card ι : ℝ) : ℂ) ≠ 0 := by exact_mod_cast pow_ne_zero _ hR.ne'
  rw [Complex.ofReal_inv, ← mul_assoc, ← mul_assoc, inv_mul_cancel₀ hRn, one_mul]

end EuclideanSpace
