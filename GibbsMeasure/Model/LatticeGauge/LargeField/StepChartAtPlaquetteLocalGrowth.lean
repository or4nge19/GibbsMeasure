/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.StepChartAtPlaquetteLevel

/-!
# Growth on the actual two-block read stencil

Cutting the input field outside a row's read stencil leaves that row unchanged.
The background is kept intact. The scalar Cauchy estimate and the native line-sum
kernel bound then give growth and the exponential branch from local input bounds.
-/

@[expose] public section

open Complex Metric Finset NormedSpace

namespace LatticeGauge.IsStepChartAtPlaquette

variable {ι A : Type*} [Fintype ι] [LinearOrder ι] [CStarAlgebra A]
  {L M₀ : ℕ} [NeZero L]
  {S : (M : ℕ) → (LatticeLink (ι → ZMod (L * M)) ι → Aˣ) →
    (LatticeLink (ι → ZMod (L * M)) ι → Aˣ) → LatticeLink (ι → ZMod M) ι → Aˣ}
  {r B α₀ C₁' : ℝ}

/-- One row's growth and exponential branch require bounds only on its double block.
This is the local one-step estimate in Bałaban, CMP 98 (1985), pp. 36–38, (123),
(128)–(131), with Cauchy constant `8 B / r²`. The carrier's contour average
supplies an instance of the step hypotheses. No plaquette bound or input norm
bound is imposed outside the read stencil. -/
theorem norm_pairChart_apply_le_of_doubleBlock
    (hS : IsStepChartAtPlaquette L M₀ S r B α₀ C₁') (hC : 0 ≤ C₁')
    {M : ℕ} [NeZero M] (hM : M₀ ≤ M)
    (V₀ : LatticeLink (ι → ZMod (L * M)) ι → unitary A)
    (c : LatticeLink (ι → ZMod M) ι) {α : ℝ} (hα : 0 ≤ α) (hαα₀ : α ≤ α₀)
    (hp : ∀ p : LatticePlaquette (ι → ZMod (L * M)) ι,
      (∀ x ∈ p.corners (Pi.single · 1), torusBlockIndex L M x = c.site ∨
        torusBlockIndex L M x = c.site + Pi.single c.dir 1) →
      ‖((plaquetteHolonomy (Pi.single · 1) V₀ p : unitary A) : A) - 1‖ ≤ α)
    (z : LatticeLink (ι → ZMod (L * M)) ι → A) {s : ℝ}
    (hs0 : 0 ≤ s) (hs : s ≤ r / 4)
    (hz : ∀ l ∈ LargeField.doubleBlockLinks L M c, ‖z l‖ ≤ s) :
    ‖-(I • localLog ℂ A
        ((S M (Unitary.toUnits ∘ V₀) (expField z * (Unitary.toUnits ∘ V₀)) c *
          (S M (Unitary.toUnits ∘ V₀) (Unitary.toUnits ∘ V₀) c)⁻¹ : Aˣ) : A))‖ ≤
        (L + 2 * Fintype.card ι * (C₁' * α)) * s + 8 * B / r ^ 2 * s ^ 2 ∧
      exp (localLog ℂ A
        ((S M (Unitary.toUnits ∘ V₀) (expField z * (Unitary.toUnits ∘ V₀)) c *
          (S M (Unitary.toUnits ∘ V₀) (Unitary.toUnits ∘ V₀) c)⁻¹ : Aˣ) : A)) =
        ((S M (Unitary.toUnits ∘ V₀) (expField z * (Unitary.toUnits ∘ V₀)) c *
          (S M (Unitary.toUnits ∘ V₀) (Unitary.toUnits ∘ V₀) c)⁻¹ : Aˣ) : A) := by
  classical
  let w := fun l ↦ if l ∈ LargeField.doubleBlockLinks L M c then z l else 0
  have hw : ‖w‖ ≤ s := (pi_norm_le_iff_of_nonneg hs0).2 fun l ↦ by
    dsimp only [w]
    split_ifs with hl
    · exact hz l hl
    · simpa only [norm_zero] using hs0
  have he : S M (Unitary.toUnits ∘ V₀) (expField z * (Unitary.toUnits ∘ V₀)) c =
      S M (Unitary.toUnits ∘ V₀) (expField w * (Unitary.toUnits ∘ V₀)) c := by
    apply hS.congr M hM _ _ _ _ c
    intro l hl
    refine ⟨rfl, ?_⟩
    simp only [Pi.mul_apply]
    congr 1
    apply Units.ext
    simp only [coe_expField, w, ite_eq_left hl]
  rw [he]
  let g := fun a : LatticeLink (ι → ZMod (L * M)) ι → A ↦
    -(I • localLog ℂ A
      ((S M (Unitary.toUnits ∘ V₀) (expField a * (Unitary.toUnits ∘ V₀)) c *
        (S M (Unitary.toUnits ∘ V₀) (Unitary.toUnits ∘ V₀) c)⁻¹ : Aˣ) : A))
  have hr := hS.flat.pos
  have han : AnalyticOnNhd ℂ g (ball 0 r) :=
    hS.analyticOnNhd M hM V₀ c fun p hp' ↦ (hp p hp').trans hαα₀
  have hB : ∀ a ∈ ball 0 r, ‖g a‖ ≤ B :=
    hS.norm_le M hM V₀ c fun p hp' ↦ (hp p hp').trans hαα₀
  have hB0 : 0 ≤ B := nonneg_of_forall_mem_ball_zero hr hB
  have hg0 : g 0 = 0 := by
    simp [g, expField_zero, (localLog_spec ℂ A).2.1]
  have hrem := norm_sub_sub_fderiv_zero_le hr han hB hs hw
    (by simpa only [norm_zero] using hs0 : ‖(0 : LatticeLink _ ι → A)‖ ≤ s)
  simp only [hg0, sub_zero] at hrem
  let v := fun c' : LatticeLink (ι → ZMod M) ι ↦
    if c' = c then fderiv ℂ g 0 w else 0
  have hv := norm_le_of_lineSumKernelBound (w := w) (v := v) (mul_nonneg hC hα)
    (fun c' ↦ by
      by_cases hc : c' = c
      · subst c'
        simpa only [v, ite_eq_left rfl, g] using hS.norm_fderiv_le M hM V₀ c α hα hαα₀ hp w
      · simp only [v, hc, ite_false, norm_zero]
        positivity)
  have hd : ‖fderiv ℂ g 0 w‖ ≤
      (L + 2 * Fintype.card ι * (C₁' * α)) * ‖w‖ := by
    have hvc : ‖fderiv ℂ g 0 w‖ ≤ ‖v‖ := by
      simpa only [v, ite_eq_left rfl] using norm_le_pi_norm v c
    exact hvc.trans hv
  refine ⟨?_, hS.exp_localLog M hM V₀ c (fun p hp' ↦ (hp p hp').trans hαα₀) w ?_⟩
  · change ‖g w‖ ≤ _
    calc ‖g w‖ ≤ ‖g w - fderiv ℂ g 0 w‖ + ‖fderiv ℂ g 0 w‖ :=
          norm_le_norm_sub_add _ _
      _ ≤ 8 * B / r ^ 2 * s * ‖w‖ +
          (L + 2 * Fintype.card ι * (C₁' * α)) * ‖w‖ := add_le_add hrem hd
      _ ≤ 8 * B / r ^ 2 * s * s +
          (L + 2 * Fintype.card ι * (C₁' * α)) * s := by gcongr
      _ = _ := by ring
  · exact mem_ball_zero_iff.2 (hw.trans_lt (by linarith))

end LatticeGauge.IsStepChartAtPlaquette

/-- info:
'LatticeGauge.IsStepChartAtPlaquette.norm_pairChart_apply_le_of_doubleBlock' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.IsStepChartAtPlaquette.norm_pairChart_apply_le_of_doubleBlock
