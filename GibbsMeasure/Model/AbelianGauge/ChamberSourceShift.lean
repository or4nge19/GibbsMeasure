/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.SourceShift
public import GibbsMeasure.Model.AbelianGauge.ChamberLaw
public import GibbsMeasure.Model.AbelianGauge.SliceDeterminant
public import GibbsMeasure.Model.AbelianGauge.ChamberMirrorTorus
public import GibbsMeasure.Model.ChamberDirac.DeterminantBound

/-!
# Complex source shifts for the chamber determinant

The actual chamber determinant has a locally dominated external-source integral on every flux
sector. The real translation identity therefore extends to every complex one-cochain, without
any boundedness assumption on the curvature or source-coordinate observables.

The carrier is the original quotient configuration space and its original measure. The external
connection changes only the determinant's link phases, leaving the Maxwell curvature real.
-/

@[expose] public section

noncomputable section

open MeasureTheory CubicalCochain CubicalCell AffineSignedPerm Matrix Set Filter Metric Topology

namespace AbelianGauge

variable {d : ℕ} {n : Fin (d + 1) → ℕ} [∀ i, NeZero (n i)]
  {s : Type*} [Fintype s] [DecidableEq s] {r : ℝ}
  (γ : Fin (d + 1) → Matrix s s ℂ) (w : Fin (d + 2) → ℝ) (ρ M : ℝ)
  (τ : CubicalCell (∀ i, ZMod (n i)) (Fin (d + 1)) 1 → Circle)

/-- The external chamber determinant is measurable on the original configurations. -/
theorem measurable_det_chamberDiracC_external
    (a : CubicalCell (∀ i, ZMod (n i)) (Fin (d + 1)) 1 → ℂ) :
    Measurable fun c : Configuration
        (fun i : Fin (d + 1) ↦ (Pi.single i 1 : ∀ i, ZMod (n i))) r 1 ↦
      (chamberDiracC (cubicProjHom n) γ w ρ M
        (fun b ↦ ((τ * linkField c) b : ℂ) * expLinkC (2 * Real.pi / r) a b)).det := by
  exact measurable_comp_linkField ((continuous_det_chamberDiracC_mul_expLinkC
    (cubicProjHom n) γ w ρ M (2 * Real.pi / r) a).comp (continuous_const.mul continuous_id))

/-- Every fixed complex external connection has a finite determinant bound on all real
configurations. This bound is derived, rather than assumed of the source coordinates. -/
theorem exists_norm_det_chamberDiracC_external_le
    (a : CubicalCell (∀ i, ZMod (n i)) (Fin (d + 1)) 1 → ℂ) :
    ∃ K : ℝ, ∀ c : Configuration (fun i : Fin (d + 1) ↦
        (Pi.single i 1 : ∀ i, ZMod (n i))) r 1,
      ‖(chamberDiracC (cubicProjHom n) γ w ρ M
        (fun b ↦ ((τ * linkField c) b : ℂ) * expLinkC (2 * Real.pi / r) a b)).det‖ ≤ K := by
  exact ⟨_, fun c ↦ norm_det_chamberDiracC_mul_expLinkC_le (cubicProjHom n) γ w ρ M
    (2 * Real.pi / r) (norm_nonneg a) (τ * linkField c)
    (fun b ↦ (Complex.abs_im_le_norm _).trans (norm_le_pi_norm a b))⟩

/-- Absolute convergence of the external chamber integral on each flux sector. -/
theorem integrable_indicator_fluxSector_det_chamberDiracC_external (hr : 0 < r)
    (v : Set.powersetCard (Fin (d + 1)) 2 → ℤ)
    (a : CubicalCell (∀ i, ZMod (n i)) (Fin (d + 1)) 1 → ℂ) :
    Integrable ({c : Configuration (fun i : Fin (d + 1) ↦
        (Pi.single i 1 : ∀ i, ZMod (n i))) r 1 | fluxSector n r 1 c = v}.indicator (fun c ↦
      (Real.exp (-((∑ p, fieldStrength _ r 1 c p ^ 2) / 2)) : ℂ) *
        (chamberDiracC (cubicProjHom n) γ w ρ M
          (fun b ↦ ((τ * linkField c) b : ℂ) * expLinkC (2 * Real.pi / r) a b)).det)) := by
  obtain ⟨K, hK⟩ := exists_norm_det_chamberDiracC_external_le γ w ρ M τ a
  apply Integrable.indicator _ ((measurableSet_singleton v).preimage measurable_fluxSector)
  have hg : Measurable fun c : Configuration (fun i : Fin (d + 1) ↦
      (Pi.single i 1 : ∀ i, ZMod (n i))) r 1 ↦
      (Real.exp (-((∑ p, fieldStrength _ r 1 c p ^ 2) / 2)) : ℂ) := by
    exact Complex.continuous_ofReal.measurable.comp (Real.measurable_exp.comp
      ((Finset.measurable_sum _ fun p _ ↦
        ((measurable_pi_apply p).comp measurable_fieldStrength).pow_const 2).div_const 2).neg)
  refine ((integrable_exp_neg_sum_sq_fieldStrength hr).mul_const K).mono'
    (hg.mul (measurable_det_chamberDiracC_external γ w ρ M τ a)).aestronglyMeasurable
    (ae_of_all _ fun c ↦ ?_)
  simp only [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, neg_div]
  exact mul_le_mul_of_nonneg_left (hK c) (Real.exp_pos _).le

omit [∀ i, NeZero (n i)] [Fintype s] in
/-- A real external source is exactly translation of the original chamber connection. -/
theorem chamberDiracC_external_ofReal
    (a : CubicalCell (∀ i, ZMod (n i)) (Fin (d + 1)) 1 → ℝ)
    (c : Configuration (fun i : Fin (d + 1) ↦
      (Pi.single i 1 : ∀ i, ZMod (n i))) r 1) :
    chamberDiracC (cubicProjHom n) γ w ρ M
        (fun b ↦ ((τ * linkField c) b : ℂ) *
          expLinkC (2 * Real.pi / r) (fun l ↦ (a l : ℂ)) b) =
      chamberDirac (cubicProjHom n) γ w ρ M (τ * linkField
        (c + ((a, (0 : cocycles ℤ (fun i : Fin (d + 1) ↦
          (Pi.single i 1 : ∀ i, ZMod (n i))) 2)) : Configuration _ r 1))) := by
  rw [← chamberDiracC_coe]
  congr 1
  funext b
  simp only [linkField_add, linkField_mk, Pi.mul_apply, Circle.coe_mul, Circle.coe_exp,
    expLinkC, Complex.ofReal_mul]
  rw [mul_assoc]
  congr 2
  ring

/-- The chamber's external-source integral is absolutely convergent and entire on every
flux sector, with the unshifted real curvature in its Gaussian. -/
theorem analyticOnNhd_integral_indicator_fluxSector_det_chamberDiracC_external (hr : 0 < r)
    (v : Set.powersetCard (Fin (d + 1)) 2 → ℤ) :
    AnalyticOnNhd ℂ (fun a : CubicalCell (∀ i, ZMod (n i)) (Fin (d + 1)) 1 → ℂ ↦
      ∫ c : Configuration (fun i : Fin (d + 1) ↦
          (Pi.single i 1 : ∀ i, ZMod (n i))) r 1,
        {c | fluxSector n r 1 c = v}.indicator (fun c ↦
          (Real.exp (-((∑ p, fieldStrength _ r 1 c p ^ 2) / 2)) : ℂ) *
            (chamberDiracC (cubicProjHom n) γ w ρ M
              (fun b ↦ ((τ * linkField c) b : ℂ) *
                expLinkC (2 * Real.pi / r) a b)).det) c) univ := by
  let S : Set (Configuration (fun i : Fin (d + 1) ↦
    (Pi.single i 1 : ∀ i, ZMod (n i))) r 1) := {c | fluxSector n r 1 c = v}
  have hS : MeasurableSet S :=
    (measurableSet_singleton v).preimage measurable_fluxSector
  let f := fun (a : CubicalCell (∀ i, ZMod (n i)) (Fin (d + 1)) 1 → ℂ) ↦ S.indicator
    (fun c ↦ (Real.exp (-((∑ p, fieldStrength _ r 1 c p ^ 2) / 2)) : ℂ) *
      (chamberDiracC (cubicProjHom n) γ w ρ M (fun b ↦
        ((τ * linkField c) b : ℂ) * expLinkC (2 * Real.pi / r) a b)).det)
  have hm (a) : Measurable (f a) := by
    apply Measurable.indicator _ hS
    have hg : Measurable fun c : Configuration (fun i : Fin (d + 1) ↦
        (Pi.single i 1 : ∀ i, ZMod (n i))) r 1 ↦
        (Real.exp (-((∑ p, fieldStrength _ r 1 c p ^ 2) / 2)) : ℂ) := by
      exact Complex.continuous_ofReal.measurable.comp (Real.measurable_exp.comp
        ((Finset.measurable_sum _ fun p _ ↦
          ((measurable_pi_apply p).comp measurable_fieldStrength).pow_const 2).div_const 2).neg)
    exact hg.mul (measurable_det_chamberDiracC_external γ w ρ M τ a)
  have hd (c) : Differentiable ℂ (fun a ↦ f a c) := by
    by_cases hc : c ∈ S
    · simp only [f, indicator_of_mem hc]
      exact (differentiable_det_chamberDiracC_mul_expLinkC (cubicProjHom n) γ w ρ M
        (2 * Real.pi / r) (τ * linkField c)).const_mul _
    · simp only [f, indicator_of_notMem hc]
      exact differentiable_const _
  refine analyticOnNhd_integral_of_locally_dominated isOpen_univ
    (fun a _ ↦ (hm a).aestronglyMeasurable) (ae_of_all _ fun c ↦ (hd c).differentiableOn) ?_
  intro a _
  let R := ‖a‖ + 1
  let K := (Fintype.card (((∀ i, ZMod (n i)) × SignedPerm (Fin (d + 1))) × s)).factorial *
    (|M| + Real.exp (|2 * Real.pi / r| * R) * hoppingMass γ w ρ) ^
      Fintype.card (((∀ i, ZMod (n i)) × SignedPerm (Fin (d + 1))) × s)
  refine ⟨1, one_pos, fun c ↦ |K| * Real.exp (-((∑ p, fieldStrength _ r 1 c p ^ 2) / 2)),
    (by simpa only [neg_div] using
      (integrable_exp_neg_sum_sq_fieldStrength hr).const_mul |K|),
    ae_of_all _ fun c b hb ↦ ?_⟩
  have hnorm : ‖b‖ ≤ R := by
    have hba : ‖b‖ ≤ ‖b - a‖ + ‖a‖ := by simpa using norm_add_le (b - a) a
    rw [mem_ball, dist_eq_norm] at hb
    dsimp only [R]
    linarith
  change ‖f b c‖ ≤ _
  by_cases hc : c ∈ S
  · simp only [f, indicator_of_mem hc, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (Real.exp_pos _).le]
    rw [mul_comm |K|]
    apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
    exact (norm_det_chamberDiracC_mul_expLinkC_le (cubicProjHom n) γ w ρ M
      (2 * Real.pi / r) (by dsimp [R]; positivity) (τ * linkField c)
      (fun l ↦ (Complex.abs_im_le_norm _).trans ((norm_le_pi_norm b l).trans hnorm))).trans
        (le_abs_self K)
  · simp only [f, indicator_of_notMem hc, norm_zero]
    positivity

/-- The complex source shift for the actual chamber determinant on every flux sector. All
local domination hypotheses are discharged from the determinant strip bound and Gaussian
integrability. The source is arbitrary complex and the energy is bilinear. -/
theorem integral_indicator_fluxSector_det_cexp_pairing_eq_shift (hr : 0 < r)
    (v : Set.powersetCard (Fin (d + 1)) 2 → ℤ)
    (a : CubicalCell (∀ i, ZMod (n i)) (Fin (d + 1)) 1 → ℂ) :
    (∫ c : Configuration (fun i : Fin (d + 1) ↦
        (Pi.single i 1 : ∀ i, ZMod (n i))) r 1,
      {c | fluxSector n r 1 c = v}.indicator (fun c ↦
        (Real.exp (-((∑ p, fieldStrength _ r 1 c p ^ 2) / 2)) : ℂ) *
          (chamberDirac (cubicProjHom n) γ w ρ M (τ * linkField c)).det *
            Complex.exp (complexSourcePairing a c)) c) =
      Complex.exp (complexSourceEnergy a / 2) *
        ∫ c : Configuration (fun i : Fin (d + 1) ↦
            (Pi.single i 1 : ∀ i, ZMod (n i))) r 1,
          {c | fluxSector n r 1 c = v}.indicator (fun c ↦
            (Real.exp (-((∑ p, fieldStrength _ r 1 c p ^ 2) / 2)) : ℂ) *
              (chamberDiracC (cubicProjHom n) γ w ρ M
                (fun b ↦ ((τ * linkField c) b : ℂ) *
                  expLinkC (2 * Real.pi / r) a b)).det) c := by
  let W := fun c : Configuration (fun i : Fin (d + 1) ↦
    (Pi.single i 1 : ∀ i, ZMod (n i))) r 1 ↦
      (chamberDirac (cubicProjHom n) γ w ρ M (τ * linkField c)).det
  let Z := fun a : CubicalCell (∀ i, ZMod (n i)) (Fin (d + 1)) 1 → ℂ ↦
    ∫ c : Configuration (fun i : Fin (d + 1) ↦
        (Pi.single i 1 : ∀ i, ZMod (n i))) r 1,
      {c | fluxSector n r 1 c = v}.indicator (fun c ↦
        (Real.exp (-((∑ p, fieldStrength _ r 1 c p ^ 2) / 2)) : ℂ) *
          (chamberDiracC (cubicProjHom n) γ w ρ M (fun b ↦
            ((τ * linkField c) b : ℂ) * expLinkC (2 * Real.pi / r) a b)).det) c
  have hzero (c : Configuration (fun i : Fin (d + 1) ↦
      (Pi.single i 1 : ∀ i, ZMod (n i))) r 1) :
      (chamberDiracC (cubicProjHom n) γ w ρ M (fun b ↦
        ((τ * linkField c) b : ℂ) * expLinkC (2 * Real.pi / r) 0 b)).det = W c := by
    simp only [expLinkC, Pi.zero_apply, mul_zero, Complex.exp_zero, mul_one]
    rw [chamberDiracC_coe]
  have hZ : Differentiable ℂ Z := fun a ↦
    (analyticOnNhd_integral_indicator_fluxSector_det_chamberDiracC_external
      γ w ρ M τ hr v a (mem_univ _)).differentiableAt
  have hreal (b : CubicalCell (∀ i, ZMod (n i)) (Fin (d + 1)) 1 → ℝ) :
      Z (fun l ↦ (b l : ℂ)) = ∫ c, {c | fluxSector n r 1 c = v}.indicator (fun c ↦
        (Real.exp (-((∑ p, fieldStrength _ r 1 c p ^ 2) / 2)) : ℂ) *
          W (c + ((b, (0 : cocycles ℤ (fun i : Fin (d + 1) ↦
            (Pi.single i 1 : ∀ i, ZMod (n i))) 2)) : Configuration _ r 1))) c := by
    exact integral_congr_ae (ae_of_all _ fun c ↦ by
      simp only [Z, W, chamberDiracC_external_ofReal])
  have hi : Integrable ({c | fluxSector n r 1 c = v}.indicator (fun c ↦
      (Real.exp (-((∑ p, fieldStrength _ r 1 c p ^ 2) / 2)) : ℂ) * W c)) := by
    simpa only [hzero] using
      integrable_indicator_fluxSector_det_chamberDiracC_external γ w ρ M τ hr v 0
  obtain ⟨K, hK⟩ := exists_norm_det_chamberDiracC_external_le (r := r) γ w ρ M τ 0
  have hW : ∀ c, ‖W c‖ ≤ K := fun c ↦ by simpa only [hzero] using hK c
  exact integral_indicator_fluxSector_cexp_pairing_eq_entire hr v W Z hZ hreal hi
    (exists_integrable_bound_indicator_fluxSector_cexp_pairing hr v hW) a

end AbelianGauge
