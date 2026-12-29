/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.BackgroundField.BarycentricTwistDomain

/-!
# Holomorphy of the barycentric average in a uniform twist ball

The complex branch of the block average is holomorphic near every unitary field with small
plaquettes. The curvature window and twist radius are chosen before the torus size.
-/

@[expose] public section

open Complex Filter Topology NormedSpace

namespace LatticeGauge

section Twist

variable {X ι A : Type*} [AddCommGroup X] [Fintype X] [Fintype ι] [CStarAlgebra A]

omit [AddCommGroup X] in
/-- Each link of the complex twist is an entire function of the perturbation. -/
theorem analyticAt_coe_twistedField (ξ : ℝ) (U : LatticeLink X ι → unitary A)
    (l : LatticeLink X ι) (Z : LatticeLink X ι → A) :
    AnalyticAt ℂ (fun q : LatticeLink X ι → A ↦ (twistedField ξ q U l : A)) Z := by
  have h : AnalyticAt ℂ (fun q : LatticeLink X ι → A ↦
      exp ((ξ : ℂ) • I • q l) * ((Unitary.toUnits (U l) : Aˣ) : A)) Z :=
    ((exp_analytic (𝕂 := ℂ) _).comp
      (f := fun q : LatticeLink X ι → A ↦ (ξ : ℂ) • I • q l)
      (((analyticAt_apply_link l Z).fun_const_smul (c := I)).fun_const_smul
        (c := (ξ : ℂ)))).mul analyticAt_const
  simpa only [twistedField, Units.val_mul, coe_expUnit] using h

end Twist

section Torus

variable {ι A : Type*} [Fintype ι] [LinearOrder ι] [CStarAlgebra A] [Nontrivial A]
  {L N : ℕ}

/-- A curvature window and a twist bound put the field in the existing complex averaging
domain at every coarse link. -/
theorem twistedField_mem_complexBlockAverageDomain_of_smallPlaquettes
    (U : LatticeLink (ι → ZMod (L * N)) ι → unitary A)
    (Z : LatticeLink (ι → ZMod (L * N)) ι → A)
    {δ ρ d : ℝ} (hδ : 0 ≤ δ) (hρ : 0 ≤ ρ)
    (hU : ∀ p : LatticePlaquette (ι → ZMod (L * N)) ι,
      ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary A) : A) - 1‖ ≤ δ)
    (hZ : ∀ l, ‖Z l‖ ≤ ρ) (hd : d < 1 / 40)
    (hdiam : Real.exp (2 * (Fintype.card ι * L : ℕ) * ρ) - 1 +
      (Fintype.card ι * L : ℕ) ^ 2 * δ ≤ d)
    (hloop : Real.exp (4 * d + 2 * (Fintype.card ι * L + L : ℕ) * ρ) - 1 +
      ((Fintype.card ι + 1) * L : ℕ) ^ 2 * δ < 1)
    (c : LatticeLink (ι → ZMod N) ι) :
    twistedField 1 Z U ∈ complexBlockAverageDomain A L N c := by
  intro m hm
  have hfamily (y : ι → ZMod (L * N)) : ∀ Γ ∈ contourFamily m, ∀ Γ' ∈ contourFamily m,
      ‖((pathHolonomy (Pi.single · 1) (twistedField 1 Z U) y Γ *
        (pathHolonomy (Pi.single · 1) (twistedField 1 Z U) y Γ')⁻¹ : Aˣ) : A) - 1‖ <
          1 / 40 := by
    intro Γ hΓ Γ' hΓ'
    exact ((norm_pathHolonomy_twistedField_contour_mul_inv_sub_one_le (Pi.single · 1)
      U Z hδ hρ hU hZ hm y ⟨Γ, hΓ⟩ ⟨Γ', hΓ'⟩).trans hdiam).trans_lt hd
  exact ⟨hfamily _, hfamily _,
    (norm_complexBlockLoop_twistedField_sub_one_le (Pi.single · 1) U Z hδ hρ hU hZ hd.le
      hdiam hm (torusBlockCenter L N c.site) c.dir).trans_lt hloop⟩

/-- Holomorphy of the full complex average throughout a specified volume independent twist
ball. The premises are explicit scalar inequalities and a plaquette bound. -/
theorem analyticOnNhd_complexBlockAverage_twistedField_of_smallPlaquettes
    [NeZero L] [NeZero N] (U : LatticeLink (ι → ZMod (L * N)) ι → unitary A)
    {δ ρ d : ℝ} (hδ : 0 ≤ δ) (hρ : 0 ≤ ρ)
    (hU : ∀ p : LatticePlaquette (ι → ZMod (L * N)) ι,
      ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary A) : A) - 1‖ ≤ δ)
    (hd : d < 1 / 40)
    (hdiam : Real.exp (2 * (Fintype.card ι * L : ℕ) * ρ) - 1 +
      (Fintype.card ι * L : ℕ) ^ 2 * δ ≤ d)
    (hloop : Real.exp (4 * d + 2 * (Fintype.card ι * L + L : ℕ) * ρ) - 1 +
      ((Fintype.card ι + 1) * L : ℕ) ^ 2 * δ < 1) :
    AnalyticOnNhd ℂ (fun Z : LatticeLink (ι → ZMod (L * N)) ι → A ↦
      fun c ↦ (complexBlockAverage L N (twistedField 1 Z U) c : A)) (Metric.ball 0 ρ) := by
  intro Z hZ
  refine analyticAt_pi_iff.2 fun c ↦ analyticAt_coe_complexBlockAverage
    (fun q ↦ twistedField 1 q U) (fun l ↦ analyticAt_coe_twistedField 1 U l Z) ?_
  exact twistedField_mem_complexBlockAverageDomain_of_smallPlaquettes U Z hδ hρ hU
    (fun l ↦ (norm_le_pi_norm Z l).trans (mem_ball_zero_iff.1 hZ).le) hd hdiam hloop c

/-- There are positive curvature and twist windows, chosen before the volume, on which the
complex block average is holomorphic at every small curvature unitary background. -/
theorem exists_analyticOnNhd_complexBlockAverage_twistedField (L : ℕ) [NeZero L] :
    ∃ δ > 0, ∃ ρ > 0, ∀ (N : ℕ) [NeZero N],
      ∀ U : LatticeLink (ι → ZMod (L * N)) ι → unitary A,
        (∀ p : LatticePlaquette (ι → ZMod (L * N)) ι,
          ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary A) : A) - 1‖ ≤ δ) →
        AnalyticOnNhd ℂ (fun Z : LatticeLink (ι → ZMod (L * N)) ι → A ↦
          fun c ↦ (complexBlockAverage L N (twistedField 1 Z U) c : A))
            (Metric.ball 0 ρ) := by
  let d : ℝ → ℝ := fun t ↦ Real.exp (2 * (Fintype.card ι * L : ℕ) * t) - 1 +
    (Fintype.card ι * L : ℕ) ^ 2 * t
  have hd : Continuous d := by dsimp only [d]; fun_prop
  have hd0 : d 0 = 0 := by simp only [d, mul_zero, Real.exp_zero, sub_self, zero_add]
  have h₁ : ∀ᶠ t in 𝓝[>] (0 : ℝ), d t < 1 / 40 := by
    have h := (hd.tendsto 0).eventually
      (gt_mem_nhds (a := (1 / 40 : ℝ)) (by rw [hd0]; norm_num))
    exact h.filter_mono nhdsWithin_le_nhds
  have hc : Continuous (fun t : ℝ ↦
      Real.exp (4 * d t + 2 * (Fintype.card ι * L + L : ℕ) * t) - 1 +
        ((Fintype.card ι + 1) * L : ℕ) ^ 2 * t) := by fun_prop
  have h₂ : ∀ᶠ t in 𝓝[>] (0 : ℝ),
      Real.exp (4 * d t + 2 * (Fintype.card ι * L + L : ℕ) * t) - 1 +
        ((Fintype.card ι + 1) * L : ℕ) ^ 2 * t < 1 := by
    have h := (hc.tendsto 0).eventually
      (gt_mem_nhds (a := (1 : ℝ)) (by rw [hd0]; norm_num))
    exact h.filter_mono nhdsWithin_le_nhds
  obtain ⟨t, ⟨h₁t, h₂t⟩, ht0⟩ := ((h₁.and h₂).and self_mem_nhdsWithin).exists
  exact ⟨t, ht0, t, ht0, fun N _ U hU ↦
    analyticOnNhd_complexBlockAverage_twistedField_of_smallPlaquettes U ht0.le ht0.le
      hU h₁t le_rfl h₂t⟩

end Torus

end LatticeGauge
