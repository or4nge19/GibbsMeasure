/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.ChamberSourceShift
public import GibbsMeasure.Model.AbelianGauge.ZeroFluxDeterminant
public import GibbsMeasure.Mathlib.Analysis.SpecialFunctions.Gaussian.ParametricIntegral

/-!
# The twist-averaged external chamber partition function

The external partition function integrates the complex chamber determinant over the original
real transverse potential and the normalized twist cube. Its Maxwell curvature is unshifted.
The strip bound gives analyticity, and real-source zero-flux unfolding extends to complex
sources by the identity theorem.
-/

@[expose] public section

noncomputable section

open MeasureTheory CubicalCochain CubicalCell AffineSignedPerm Matrix Set Filter Metric Topology

namespace AbelianGauge

variable {n : Fin 3 → ℕ} [∀ i, NeZero (n i)] {s : Type*} [Fintype s] [DecidableEq s]
  {r : ℝ} (γ : Fin 3 → Matrix s s ℂ) (w : Fin 4 → ℝ) (ρ M : ℝ)
  (τ : CubicalCell (∀ i, ZMod (n i)) (Fin 3) 1 → Circle)
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [MeasurableSpace F] [BorelSpace F]
  (f : F →ₗᵢ[ℝ] EuclideanSpace ℝ (CubicalCell (∀ i, ZMod (n i)) (Fin 3) 1))

/-- The external partition function with normalized twists and Euclidean transverse measure,
`Z_n^x(a)` of QED3 `eq:external-averaged-source` with observable one. -/
def chamberExternalPartition
    (a : CubicalCell (∀ i, ZMod (n i)) (Fin 3) 1 → ℂ) : ℂ :=
  ∫ θ in univ.pi fun _ : Fin 3 ↦ Icc (-Real.pi) Real.pi, ((2 * Real.pi) ^ 3)⁻¹ • ∫ y,
    (Real.exp (-(∑ p, coboundary (fun i : Fin 3 ↦
      (Pi.single i 1 : ∀ i, ZMod (n i))) 1 (f y).ofLp p ^ 2) / 2) : ℂ) *
      (chamberDiracC (cubicProjHom n) γ w ρ M (fun b ↦
        ((τ * fun b ↦ Circle.exp (2 * Real.pi / r *
          ((f y).ofLp + twistConnection n r θ) b)) b : ℂ) *
            expLinkC (2 * Real.pi / r) a b)).det

/-- Local determinant strip bounds make the actual twist-averaged external partition entire. -/
theorem analyticOnNhd_chamberExternalPartition
    (hf : ∀ x, x ∈ Set.range f ↔ ∀ u ∈ cocycles ℝ
      (fun i : Fin 3 ↦ (Pi.single i 1 : ∀ i, ZMod (n i))) 1,
        ∑ c, u c * x.ofLp c = 0) :
    AnalyticOnNhd ℂ (chamberExternalPartition (r := r) γ w ρ M τ f) univ := by
  let ν : Measure (Fin 3 → ℝ) := volume.restrict
    (univ.pi fun _ : Fin 3 ↦ Icc (-Real.pi) Real.pi)
  let : IsFiniteMeasure ν := ⟨by
    rw [Measure.restrict_apply_univ]
    exact (isCompact_univ_pi fun _ ↦ isCompact_Icc).measure_lt_top⟩
  let U := fun q : (Fin 3 → ℝ) × F ↦ τ * fun b ↦ Circle.exp
    (2 * Real.pi / r * ((f q.2).ofLp + twistConnection n r q.1) b)
  let D := fun (a : CubicalCell (∀ i, ZMod (n i)) (Fin 3) 1 → ℂ)
    (q : (Fin 3 → ℝ) × F) ↦
      (chamberDiracC (cubicProjHom n) γ w ρ M
        (fun b ↦ (U q b : ℂ) * expLinkC (2 * Real.pi / r) a b)).det
  let g := fun q : (Fin 3 → ℝ) × F ↦
    (Real.exp (-(∑ p, coboundary (fun i : Fin 3 ↦
      (Pi.single i 1 : ∀ i, ZMod (n i))) 1 (f q.2).ofLp p ^ 2) / 2) : ℂ)
  have hU : Continuous U := by
    refine continuous_const.mul (continuous_pi fun b ↦ ?_)
    apply Circle.exp.continuous.comp
    apply Continuous.const_mul
    exact ((continuous_apply b).comp ((PiLp.continuous_ofLp 2 (fun _ ↦ ℝ)).comp
      (f.continuous.comp continuous_snd))).add
      ((continuous_apply b).comp ((twistConnection n r).continuous_of_finiteDimensional.comp
        continuous_fst))
  have hm (a) : AEStronglyMeasurable (D a) (ν.prod volume) :=
    ((continuous_det_chamberDiracC_mul_expLinkC (cubicProjHom n) γ w ρ M
      (2 * Real.pi / r) a).comp hU).aestronglyMeasurable
  have hi : Integrable g (ν.prod volume) := by
    have hquarter := integrable_exp_neg_sum_coboundary_sq_div_four f hf
    have hc : Continuous fun y : F ↦ coboundary (R := ℝ)
        (fun i : Fin 3 ↦ (Pi.single i 1 : ∀ i, ZMod (n i))) 1 (f y).ofLp :=
      ((coboundaryₗ ℝ (R := ℝ) (fun i : Fin 3 ↦
        (Pi.single i 1 : ∀ i, ZMod (n i))) 1).continuous_of_finiteDimensional).comp
          ((PiLp.continuous_ofLp 2 (fun _ ↦ ℝ)).comp f.continuous)
    have hhalf : Integrable (fun y ↦ (Real.exp (-(∑ p, coboundary
        (fun i : Fin 3 ↦ (Pi.single i 1 : ∀ i, ZMod (n i))) 1 (f y).ofLp p ^ 2) / 2) : ℂ)) := by
      refine hquarter.mono' (Complex.continuous_ofReal.comp (Real.continuous_exp.comp
        ((continuous_finsetSum _ fun p _ ↦ ((continuous_apply p).comp hc).pow 2).neg.div_const
          2))).aestronglyMeasurable (ae_of_all _ fun y ↦ ?_)
      rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_exp]
      have hS : 0 ≤ ∑ p, coboundary (fun i : Fin 3 ↦
        (Pi.single i 1 : ∀ i, ZMod (n i))) 1 (f y).ofLp p ^ 2 :=
        Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      linarith
    exact hhalf.comp_snd ν
  have hd : ∀ᵐ q ∂ν.prod volume, Differentiable ℂ (fun a ↦ D a q) := ae_of_all _ fun q ↦
    differentiable_det_chamberDiracC_mul_expLinkC (cubicProjHom n) γ w ρ M
      (2 * Real.pi / r) (U q)
  have hb : ∀ R > 0, ∃ K : ℝ, ∀ᵐ q ∂ν.prod volume, ∀ a, ‖a‖ ≤ R → ‖D a q‖ ≤ K := by
    intro R hR
    exact ⟨_, ae_of_all _ fun q a ha ↦
      norm_det_chamberDiracC_mul_expLinkC_le (cubicProjHom n) γ w ρ M
        (2 * Real.pi / r) hR.le (U q)
        (fun b ↦ (Complex.abs_im_le_norm _).trans ((norm_le_pi_norm a b).trans ha))⟩
  have ha := analyticOnNhd_integral_mul_of_locally_bounded hi hm hd hb
  have heq : chamberExternalPartition (r := r) γ w ρ M τ f =
      fun a ↦ (((2 * Real.pi) ^ 3)⁻¹ : ℝ) • ∫ q, g q * D a q ∂ν.prod volume := by
    funext a
    rw [chamberExternalPartition, integral_smul]
    rw [integral_prod]
    obtain ⟨K, hK⟩ := hb (‖a‖ + 1) (by positivity)
    exact hi.mul_bdd (hm a) (hK.mono fun q hq ↦ hq a (by linarith))
  rw [heq]
  exact ha.const_smul (c := (((2 * Real.pi) ^ 3)⁻¹ : ℝ))

/-- The external determinant's zero-sector configuration integral is exactly the manuscript's
twist-averaged transverse integral, including its fixed Jacobian. Real-source unfolding and
entireness identify them for every complex source. -/
theorem integral_indicator_fluxSector_det_chamberDiracC_external_eq_harmonicAverage
    (hr : 0 < r)
    (hf : ∀ x, x ∈ Set.range f ↔ ∀ u ∈ cocycles ℝ
      (fun i : Fin 3 ↦ (Pi.single i 1 : ∀ i, ZMod (n i))) 1,
        ∑ c, u c * x.ofLp c = 0)
    (a : CubicalCell (∀ i, ZMod (n i)) (Fin 3) 1 → ℂ) :
    (∫ c : Configuration (fun i : Fin 3 ↦
        (Pi.single i 1 : ∀ i, ZMod (n i))) r 1,
      {c | fluxSector n r 1 c = 0}.indicator (fun c ↦
        (Real.exp (-((∑ p, fieldStrength _ r 1 c p ^ 2) / 2)) : ℂ) *
          (chamberDiracC (cubicProjHom n) γ w ρ M (fun b ↦
            ((τ * linkField c) b : ℂ) * expLinkC (2 * Real.pi / r) a b)).det) c) =
      (r ^ (Fintype.card (∀ i, ZMod (n i)) + 2) *
        √(scalarReducedDet (fun i : Fin 3 ↦ (Pi.single i 1 : ∀ i, ZMod (n i))))) •
          chamberExternalPartition (r := r) γ w ρ M τ f a := by
  let Z := fun a : CubicalCell (∀ i, ZMod (n i)) (Fin 3) 1 → ℂ ↦
    ∫ c : Configuration (fun i : Fin 3 ↦
        (Pi.single i 1 : ∀ i, ZMod (n i))) r 1,
      {c | fluxSector n r 1 c = 0}.indicator (fun c ↦
        (Real.exp (-((∑ p, fieldStrength _ r 1 c p ^ 2) / 2)) : ℂ) *
          (chamberDiracC (cubicProjHom n) γ w ρ M (fun b ↦
            ((τ * linkField c) b : ℂ) * expLinkC (2 * Real.pi / r) a b)).det) c
  let J := r ^ (Fintype.card (∀ i, ZMod (n i)) + 2) *
    √(scalarReducedDet (fun i : Fin 3 ↦ (Pi.single i 1 : ∀ i, ZMod (n i))))
  have hZ : Differentiable ℂ Z := fun a ↦
    (analyticOnNhd_integral_indicator_fluxSector_det_chamberDiracC_external
      γ w ρ M τ hr 0 a (mem_univ _)).differentiableAt
  have hH : Differentiable ℂ
      (fun a ↦ J • chamberExternalPartition (r := r) γ w ρ M τ f a) := fun a ↦
    ((analyticOnNhd_chamberExternalPartition (r := r) γ w ρ M τ f hf a
      (mem_univ _)).const_smul (c := J)).differentiableAt
  have hreal (b : CubicalCell (∀ i, ZMod (n i)) (Fin 3) 1 → ℝ) :
      Z (fun l ↦ (b l : ℂ)) = J •
        chamberExternalPartition (r := r) γ w ρ M τ f (fun l ↦ (b l : ℂ)) := by
    let τ' := τ * fun l ↦ Circle.exp (2 * Real.pi / r * b l)
    have hphase (u : CubicalCell (∀ i, ZMod (n i)) (Fin 3) 1 → Circle) :
        chamberDiracC (cubicProjHom n) γ w ρ M (fun l ↦
          ((τ * u) l : ℂ) * expLinkC (2 * Real.pi / r) (fun l ↦ (b l : ℂ)) l) =
        chamberDirac (cubicProjHom n) γ w ρ M (τ' * u) := by
      rw [chamberDiracC_mul_expLinkC_ofReal]
      congr 1
      funext l
      simp only [τ', Pi.mul_apply]
      ac_rfl
    have h := integral_indicator_fluxSector_det_eq_harmonicAverage n γ w ρ M τ' hr
      (Φ := fun _ ↦ (1 : ℂ)) measurable_const (C := 1)
      (fun u ↦ by simpa using Real.one_le_exp (Real.sqrt_nonneg (∑ p, u p ^ 2))) f hf
    have hlink (c : Configuration (fun i : Fin 3 ↦
        (Pi.single i 1 : ∀ i, ZMod (n i))) r 1) :
        (fun l ↦ (phase _ r 1 c l).toCircle) = linkField c := rfl
    dsimp only [Z, J]
    simp only [chamberExternalPartition, hphase]
    simpa only [chamberDetWeight, AddCircle.toCircle_apply_mk, one_mul, neg_div, hlink] using h
  have heq := Complex.eq_of_forall_re_apply_eq hZ hH (fun z hz ↦ by
    have he : z = fun l ↦ ((z l).re : ℂ) := by
      ext l
      exact (Complex.ext rfl (by simpa using hz l))
    rw [he]
    exact hreal _)
  exact congrFun heq a

/-- The normalized complex source identity, with the actual transverse external partition and
its zero-source value. The zero-sector Jacobian cancels without changing any source. -/
theorem integral_indicator_fluxSector_det_cexp_pairing_div_eq (hr : 0 < r)
    (hf : ∀ x, x ∈ Set.range f ↔ ∀ u ∈ cocycles ℝ
      (fun i : Fin 3 ↦ (Pi.single i 1 : ∀ i, ZMod (n i))) 1,
        ∑ c, u c * x.ofLp c = 0)
    (a : CubicalCell (∀ i, ZMod (n i)) (Fin 3) 1 → ℂ) :
    (∫ c : Configuration (fun i : Fin 3 ↦
        (Pi.single i 1 : ∀ i, ZMod (n i))) r 1,
      {c | fluxSector n r 1 c = 0}.indicator (fun c ↦
        (Real.exp (-((∑ p, fieldStrength _ r 1 c p ^ 2) / 2)) : ℂ) *
          (chamberDirac (cubicProjHom n) γ w ρ M (τ * linkField c)).det *
            Complex.exp (complexSourcePairing a c)) c) /
      (∫ c : Configuration (fun i : Fin 3 ↦
          (Pi.single i 1 : ∀ i, ZMod (n i))) r 1,
        {c | fluxSector n r 1 c = 0}.indicator (fun c ↦
          (Real.exp (-((∑ p, fieldStrength _ r 1 c p ^ 2) / 2)) : ℂ) *
            (chamberDirac (cubicProjHom n) γ w ρ M (τ * linkField c)).det) c) =
      Complex.exp (complexSourceEnergy a / 2) *
        chamberExternalPartition (r := r) γ w ρ M τ f a /
          chamberExternalPartition (r := r) γ w ρ M τ f 0 := by
  have h := integral_indicator_fluxSector_det_cexp_pairing_eq_shift γ w ρ M τ hr 0 a
  have hu := integral_indicator_fluxSector_det_chamberDiracC_external_eq_harmonicAverage
    γ w ρ M τ f hr hf a
  have hzero := integral_indicator_fluxSector_det_chamberDiracC_external_eq_harmonicAverage
    γ w ρ M τ f hr hf 0
  simp only [expLinkC, Pi.zero_apply, mul_zero, Complex.exp_zero, mul_one,
    chamberDiracC_coe] at hzero
  rw [h, hu, hzero, Complex.real_smul, Complex.real_smul]
  have hJ : (((r ^ (Fintype.card (∀ i, ZMod (n i)) + 2) *
      √(scalarReducedDet (fun i : Fin 3 ↦ (Pi.single i 1 : ∀ i, ZMod (n i))))) : ℝ) : ℂ) ≠ 0 := by
    apply Complex.ofReal_ne_zero.mpr
    exact (mul_pos (pow_pos hr _) (Real.sqrt_pos.mpr
      (scalarReducedDet_pos (closure_range_single_zmod n)))).ne'
  rw [← mul_assoc, mul_comm (Complex.exp _) _, mul_assoc, mul_div_mul_left _ _ hJ]

end AbelianGauge
