/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.NewAverageComplexPairLocal
public import GibbsMeasure.Model.LatticeGauge.LargeField.DoubleBlockLinksCombGauge
public import GibbsMeasure.Model.LatticeGauge.LargeField.StepChartLevel
public import GibbsMeasure.Model.LatticeGauge.NewAverageComplexGauge
public import GibbsMeasure.Model.LatticeGauge.ComplexAveragePlaquette
public import GibbsMeasure.Model.LatticeGauge.BackgroundField.Minimum

/-!
# The kernel bound (139) of the linear part of one step at a link-small background

AT LINK-SMALL BACKGROUNDS ONLY: `V₀ = exp (i Y)`, `Y` Hermitian, `‖Y‖ ≤ r₀`; the print's
backgrounds are all `V₀` with the plaquette bound (109); the regular-background form is owed.
T. Bałaban, CMP 98 (1985) 17, §D, (124),
(139)–(140): the linear part of one step of the new averages at the background `V₀` is a main
term bounded by the line sums `Q|A|` plus a remainder bounded by `C₁′ L² α₀ Q″|A|`, where `α₀`
bounds the plaquettes of `V₀`. Here at the print's contours (`contourFamily`, CMP 109 (0.4)).

* `gaugeTransform_expField_mul`: a gauge transform of `e^{iz} V₀` is `e^{i z^u}` times the gauge
  transform of `V₀`, `z^u(l) = u(l₋) z(l) u(l₋)⁻¹`.
* `stepNewAverageUnits_pairChart_gaugeTransform`: the value of the pair chart at a gauge transform
  is the conjugate by `u(c₋′)` of its value (covariance of the step and of `log`).
* `stepNewAverageUnits_contourFamily_pairChart_gaugeTransform_eq`: with the locality of the step
  on the double block, the pair chart at `e^{iY}` is conjugate to the pair chart at any `e^{iY″}`
  that agrees with the gauge transform of `e^{iY}` on the double block, read at `z^u`.
* `norm_fderiv_stepNewAverageUnits_contourFamily_pairChart_zero_apply_le`: the flat linear part
  is bounded by the line sums of `‖w‖` (CMP 98 (139) at `V₀ = 1`).
* `exists_norm_fderiv_stepNewAverageUnits_contourFamily_pairChart_apply_le`: **(139)** with
  `C₁′ = (8 / r²) (π / 2) (d - 1) (2 L - 1) L^d`, by the comb gauge of the double block (part (c)),
  the covariance, the locality and the localised Cauchy estimate.
* `exists_norm_fderiv_stepNewAverageUnits_contourFamily_pairChart_apply_le_of_norm_le`: the
  witness: the plaquette premise holds with `α = 8 ‖Y‖` at every small Hermitian `Y`.
-/

@[expose] public section

open Complex NormedSpace
open scoped Real

namespace LatticeGauge

variable {ι A : Type*} [CStarAlgebra A] [Fintype ι] [LinearOrder ι] {L : ℕ} [NeZero L]

omit [Fintype ι] [LinearOrder ι] [NeZero L] in
/-- **A gauge transform of `e^{iz} V₀`**: `(e^{iz} V₀)^u = e^{i z^u} V₀^u` with
`z^u(l) = u(l₋) z(l) u(l₋)⁻¹` (`exp_units_conj`). -/
theorem gaugeTransform_expField_mul {X : Type*} [AddCommGroup X] (e : ι → X) (u : X → Aˣ)
    (z : LatticeLink X ι → A) (V₀ : LatticeLink X ι → Aˣ) :
    gaugeTransform LatticeLink.site (LatticeLink.target e) u (expField z * V₀) =
      expField (fun l ↦ (u l.site : A) * z l * (((u l.site)⁻¹ : Aˣ) : A)) *
        gaugeTransform LatticeLink.site (LatticeLink.target e) u V₀ := by
  funext l
  refine Units.ext ?_
  have hconj : exp (I • ((u l.site : A) * z l * (((u l.site)⁻¹ : Aˣ) : A))) =
      (u l.site : A) * exp (I • z l) * (((u l.site)⁻¹ : Aˣ) : A) := by
    let +nondep : NormedAlgebra ℚ A := .restrictScalars ℚ ℂ A
    rw [show I • ((u l.site : A) * z l * (((u l.site)⁻¹ : Aˣ) : A)) =
        (u l.site : A) * (I • z l) * (((u l.site)⁻¹ : Aˣ) : A) by
      rw [mul_smul_comm, smul_mul_assoc]]
    exact NormedSpace.exp_units_conj (u l.site) _
  simp only [gaugeTransform_apply, Pi.mul_apply, Units.val_mul, coe_expField, hconj]
  simp only [mul_assoc, Units.inv_mul_cancel_left]

/-- **The pair chart at a gauge transform** (CMP 98 (63), (89), (105) with the covariance of
`log`): if the loops of the block averages of `V` and `V₀` at `c`, every relative contour
variable and `X = S(V₀, V)_c S(V₀, V₀)_c⁻¹` lie in a ball of conjugation covariance of `log`, and
`‖u(x)‖ ‖u(x)⁻¹‖ ≤ 1` (unitary gauges), then
`-i log (S(V₀^u, V^u)_c S(V₀^u, V₀^u)_c⁻¹) = u(c₋′) (-i log X) u(c₋′)⁻¹`, `c₋′` the centre of the
block of `c₋`. -/
theorem stepNewAverageUnits_pairChart_gaugeTransform (F : (ι → ℤ) → Finset (List (ι × Bool)))
    {M : ℕ} [NeZero M] {ρ : ℝ}
    (hρ : ∀ a : A, ‖a - 1‖ < ρ → ∀ u : Aˣ, ‖(u : A)‖ * ‖((u⁻¹ : Aˣ) : A)‖ * ‖a - 1‖ < ρ →
      localLog ℂ A (u * a * ((u⁻¹ : Aˣ) : A)) = u * localLog ℂ A a * ((u⁻¹ : Aˣ) : A))
    (hρ0 : 0 < ρ) (u : (ι → ZMod (L * M)) → Aˣ)
    (hu : ∀ x, ‖(u x : A)‖ * ‖(((u x)⁻¹ : Aˣ) : A)‖ ≤ 1)
    (V₀ V : LatticeLink (ι → ZMod (L * M)) ι → Aˣ) (c : LatticeLink (ι → ZMod M) ι)
    (hloop : ∀ t ∈ loopIndex (ι := ι) L, ‖((pathHolonomy (Pi.single · 1) V
      (torusBlockCenter L M c.site) (blockLoopWord L c.dir t.2.1 t.2.2) : Aˣ) : A) - 1‖ < ρ)
    (hloop₀ : ∀ t ∈ loopIndex (ι := ι) L, ‖((pathHolonomy (Pi.single · 1) V₀
      (torusBlockCenter L M c.site) (blockLoopWord L c.dir t.2.1 t.2.2) : Aˣ) : A) - 1‖ < ρ)
    (hrel : ∀ (x : ι → ZMod M), ∀ n ∈ blockOffsets L, ∀ Γ ∈ F n,
      ‖((pathHolonomy (Pi.single · 1) V (torusBlockCenter L M x) Γ *
        (pathHolonomy (Pi.single · 1) V₀ (torusBlockCenter L M x) Γ)⁻¹ : Aˣ) : A) - 1‖ < ρ)
    (hX : ‖((stepNewAverageUnits F L M V₀ V c * (stepNewAverageUnits F L M V₀ V₀ c)⁻¹ : Aˣ) :
      A) - 1‖ < ρ) :
    -(I • localLog ℂ A ((stepNewAverageUnits F L M
        (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u V₀)
        (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u V) c *
      (stepNewAverageUnits F L M
        (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u V₀)
        (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u V₀) c)⁻¹ :
          Aˣ) : A)) =
      (u (torusBlockCenter L M c.site) : A) *
        -(I • localLog ℂ A ((stepNewAverageUnits F L M V₀ V c *
          (stepNewAverageUnits F L M V₀ V₀ c)⁻¹ : Aˣ) : A)) *
        (((u (torusBlockCenter L M c.site))⁻¹ : Aˣ) : A) := by
  have hlt : ∀ (x : ι → ZMod (L * M)) {a : A}, ‖a - 1‖ < ρ →
      ‖(u x : A)‖ * ‖(((u x)⁻¹ : Aˣ) : A)‖ * ‖a - 1‖ < ρ :=
    fun x a ha ↦ lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) (hu x)) ha
  have hS := stepNewAverageUnits_gaugeTransform F hρ V₀ V u c
    (fun t ht ↦ ⟨hloop t ht, hlt _ (hloop t ht)⟩)
    fun x _ n hn Γ hΓ ↦ ⟨hrel x n hn Γ hΓ, hlt _ (hrel x n hn Γ hΓ)⟩
  have hS₀ := stepNewAverageUnits_gaugeTransform F hρ V₀ V₀ u c
    (fun t ht ↦ ⟨hloop₀ t ht, hlt _ (hloop₀ t ht)⟩) fun x _ n hn Γ hΓ ↦ by
      rw [mul_inv_cancel, Units.val_one, sub_self, norm_zero, mul_zero]
      exact ⟨hρ0, hρ0⟩
  have hgrp : ∀ a x y b : Aˣ, a * x * b⁻¹ * (a * y * b⁻¹)⁻¹ = a * (x * y⁻¹) * a⁻¹ :=
    fun a x y b ↦ by group
  have hcoe : ∀ a x : Aˣ, ((a * x * a⁻¹ : Aˣ) : A) = (a : A) * (x : A) * ((a⁻¹ : Aˣ) : A) :=
    fun a x ↦ by rw [Units.val_mul, Units.val_mul]
  rw [hS, hS₀, hgrp, hcoe, hρ _ hX _ (hlt (torusBlockCenter L M c.site) hX), mul_neg, neg_mul,
    mul_smul_comm, smul_mul_assoc]

/-- **The pair chart at `e^{iY}` is conjugate to the pair chart at `e^{iY″}`** for every `Y″`
whose exponential agrees with the gauge transform of the background on the double block (CMP 98
§D: the covariance of the step, and its locality, first paragraph), read at `z^u`, on the print's
contours: under the hypotheses of `stepNewAverageUnits_pairChart_gaugeTransform`,
`u(c₋′) Q_{V₀}(z) u(c₋′)⁻¹ = Q_{Y″}(z^u)`. -/
theorem stepNewAverageUnits_contourFamily_pairChart_gaugeTransform_eq {M : ℕ} [NeZero M] {ρ : ℝ}
    (hρ : ∀ a : A, ‖a - 1‖ < ρ → ∀ u : Aˣ, ‖(u : A)‖ * ‖((u⁻¹ : Aˣ) : A)‖ * ‖a - 1‖ < ρ →
      localLog ℂ A (u * a * ((u⁻¹ : Aˣ) : A)) = u * localLog ℂ A a * ((u⁻¹ : Aˣ) : A))
    (hρ0 : 0 < ρ) (u : (ι → ZMod (L * M)) → Aˣ)
    (hu : ∀ x, ‖(u x : A)‖ * ‖(((u x)⁻¹ : Aˣ) : A)‖ ≤ 1)
    (V₀ : LatticeLink (ι → ZMod (L * M)) ι → Aˣ) (z Y'' : LatticeLink (ι → ZMod (L * M)) ι → A)
    (c : LatticeLink (ι → ZMod M) ι)
    (hdb : ∀ l ∈ LargeField.doubleBlockLinks L M c,
      gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u V₀ l = expField Y'' l)
    (hloop : ∀ t ∈ loopIndex (ι := ι) L, ‖((pathHolonomy (Pi.single · 1) (expField z * V₀)
      (torusBlockCenter L M c.site) (blockLoopWord L c.dir t.2.1 t.2.2) : Aˣ) : A) - 1‖ < ρ)
    (hloop₀ : ∀ t ∈ loopIndex (ι := ι) L, ‖((pathHolonomy (Pi.single · 1) V₀
      (torusBlockCenter L M c.site) (blockLoopWord L c.dir t.2.1 t.2.2) : Aˣ) : A) - 1‖ < ρ)
    (hrel : ∀ (x : ι → ZMod M), ∀ n ∈ blockOffsets L, ∀ Γ ∈ contourFamily n,
      ‖((pathHolonomy (Pi.single · 1) (expField z * V₀) (torusBlockCenter L M x) Γ *
        (pathHolonomy (Pi.single · 1) V₀ (torusBlockCenter L M x) Γ)⁻¹ : Aˣ) : A) - 1‖ < ρ)
    (hX : ‖((stepNewAverageUnits contourFamily L M V₀ (expField z * V₀) c *
      (stepNewAverageUnits contourFamily L M V₀ V₀ c)⁻¹ : Aˣ) : A) - 1‖ < ρ) :
    (u (torusBlockCenter L M c.site) : A) *
        -(I • localLog ℂ A ((stepNewAverageUnits contourFamily L M V₀ (expField z * V₀) c *
          (stepNewAverageUnits contourFamily L M V₀ V₀ c)⁻¹ : Aˣ) : A)) *
        (((u (torusBlockCenter L M c.site))⁻¹ : Aˣ) : A) =
      -(I • localLog ℂ A ((stepNewAverageUnits contourFamily L M (expField Y'')
          (expField (fun l ↦ (u l.site : A) * z l * (((u l.site)⁻¹ : Aˣ) : A)) *
            expField Y'') c *
        (stepNewAverageUnits contourFamily L M (expField Y'') (expField Y'') c)⁻¹ : Aˣ) : A)) := by
  rw [← stepNewAverageUnits_pairChart_gaugeTransform contourFamily hρ hρ0 u hu V₀
    (expField z * V₀) c hloop hloop₀ hrel hX, gaugeTransform_expField_mul (Pi.single · 1) u z V₀,
    stepNewAverageUnits_contourFamily_congr_doubleBlockLinks
      (V₀ := gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u V₀)
      (V := expField (fun l ↦ (u l.site : A) * z l * (((u l.site)⁻¹ : Aˣ) : A)) *
        gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u V₀)
      (V₀' := expField Y'')
      (V' := expField (fun l ↦ (u l.site : A) * z l * (((u l.site)⁻¹ : Aˣ) : A)) * expField Y'')
      fun l hl ↦ ⟨hdb l hl, by rw [Pi.mul_apply, Pi.mul_apply, hdb l hl]⟩,
    stepNewAverageUnits_contourFamily_congr_doubleBlockLinks
      (V₀ := gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u V₀)
      (V := gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u V₀)
      (V₀' := expField Y'') (V' := expField Y'') fun l hl ↦ ⟨hdb l hl, hdb l hl⟩]

/-- **The flat linear part of the pair chart is bounded by the line sums** (CMP 98 (139) at
`V₀ = 1`, (s2) of the flat bundle): for the step of the print's contours with the flat bundle
`IsStepChart` (the instance `isStepChart_stepNewAverageUnits`), the derivative at `z = 0` of the
pair chart at `Y = 0` is bounded by `L^{-d} ∑_{x ∈ B(c₋)} ∑_{t < L} ‖w⟨x + t e_μ, μ⟩‖`. -/
theorem norm_fderiv_stepNewAverageUnits_contourFamily_pairChart_zero_apply_le {M₀ : ℕ}
    {r B : ℝ}
    (hS : IsStepChart L M₀ (fun M ↦ stepNewAverageUnits (A := A) (ι := ι) contourFamily L M 1)
      r B) {M : ℕ} [NeZero M] (hM : M₀ ≤ M) (c : LatticeLink (ι → ZMod M) ι)
    (w : LatticeLink (ι → ZMod (L * M)) ι → A) :
    ‖fderiv ℂ (fun z : LatticeLink (ι → ZMod (L * M)) ι → A ↦
          -(I • localLog ℂ A ((stepNewAverageUnits contourFamily L M (expField 0)
            (expField z * expField 0) c *
            (stepNewAverageUnits contourFamily L M (expField 0) (expField 0) c)⁻¹ : Aˣ) : A)))
          0 w‖ ≤
      ((L : ℝ) ^ Fintype.card ι)⁻¹ *
        ∑ x ∈ Finset.univ.filter (fun x ↦ torusBlockIndex L M x = c.site),
          ∑ t ∈ Finset.range L, ‖w ⟨x + t • Pi.single c.dir 1, c.dir⟩‖ := by
  have h0 : expField (0 : LatticeLink (ι → ZMod (L * M)) ι → A) = 1 :=
    funext fun l ↦ Units.ext (by simp)
  have hfun : (fun z : LatticeLink (ι → ZMod (L * M)) ι → A ↦
      -(I • localLog ℂ A ((stepNewAverageUnits contourFamily L M (expField 0)
        (expField z * expField 0) c *
        (stepNewAverageUnits contourFamily L M (expField 0) (expField 0) c)⁻¹ : Aˣ) : A))) =
      fun z ↦
        stepChart (fun M ↦ stepNewAverageUnits (A := A) (ι := ι) contourFamily L M 1) M z c := by
    funext z
    rw [h0, mul_one, stepNewAverageUnits_one_one, inv_one, mul_one]
    rfl
  have hd : DifferentiableAt ℂ
      (stepChart (fun M ↦ stepNewAverageUnits (A := A) (ι := ι) contourFamily L M 1) M) 0 :=
    (hS.analyticOnNhd M hM 0 (Metric.mem_ball_self hS.pos)).differentiableAt
  rw [hfun, (hasFDerivAt_pi'.1 hd.hasFDerivAt c).fderiv]
  exact (hS.norm_fderiv_zero_apply_le hM w c).trans (le_of_eq (by rw [zero_mul, add_zero]))

variable (A L) in
/-- **The kernel bound (139)–(140) of the linear part of one step, at a link-small background**
(CMP 98 §D, (124), (139)–(140), on the print's contours `contourFamily`, CMP 109 (0.4)). AT
LINK-SMALL BACKGROUNDS ONLY: `V₀ = exp (i Y)`, `Y` Hermitian, `‖Y‖ ≤ r₀`; the print's backgrounds
are all `V₀` with the plaquette bound (109); the regular-background form is owed — the backgrounds
here are `e^{iY}` with `Y` Hermitian and `‖Y‖ ≤ r₀` (LINK-SMALL backgrounds only), not every
background `V₀` with the plaquette bound (109) of the print. WEAKER THAN THE PRINT also in the
constants (`r`, `r₀` and `C₁′ = (8 / r²) (π / 2) (d - 1) (2 L - 1) L^d` depend on the algebra `A`
through the balls of the local logarithm: a READING of "depend on d and L only", review RV117 B2),
in the coarse side (`M ≥ 4`, and `M ≥ M₀` of the flat bundle) and in the smallness of `α`
(`(π / 2) (d - 1) (2 L - 1) α ≤ r / 4`); the factor `L` of (122) and `L²` of (139) are absorbed in
`C₁′` (the Lean `C₁′` stands for the print's `C₁′ L³`; the entry bound has no `L^{-d}` gain, so
`C₁′ ∝ L^d`). The main term is the line sums `Q|w|` of the norms (the print's `|Q_{V₀} A| ≤ Q|A|`;
the transport `R_{0,c₋}` is unitary). For `2 ≤ L` and finite-dimensional `A` there are `r, r₀ > 0`
such that for every threshold `M₀` of the flat bundle, every torus side `M ≥ max M₀ 4`, every coarse
link `c`, every Hermitian `Y` with `‖Y‖ ≤ r₀` and every `α ≥ 0` with that smallness, if every
plaquette of `e^{iY}` with all corners in `B(c₋) ∪ B(c₊)` is within `α` of `1`, then for every `w`
the derivative at `z = 0` of `z ↦ -i log (S(e^{iY}, e^{iz} e^{iY})_c S(e^{iY}, e^{iY})_c⁻¹)`
satisfies `‖D w‖ ≤ L^{-d} ∑_{x ∈ B(c₋)} ∑_{t < L} ‖w⟨x + t e_μ, μ⟩‖ + C₁′ α L^{-d} ∑_{b ∈ B(c₋) ∪
B(c₊)} ‖w_b‖`. Proof: the comb gauge of the double block (part (c),
`exp_argSelfAdjoint_gaugeTransform_combGauge_of_mem_doubleBlockLinks`) makes the background
`e^{iY″}` on the double block with `‖Y″‖ ≤ (π / 2) (d - 1) (2 L - 1) α`; the covariance and the
locality move the chart there (`stepNewAverageUnits_contourFamily_pairChart_gaugeTransform_eq`); the
flat line sums and the localised Cauchy estimate
(`exists_norm_fderiv_stepNewAverageUnits_contourFamily_pairChart_sub_apply_le`) bound the two parts.
-/
theorem exists_norm_fderiv_stepNewAverageUnits_contourFamily_pairChart_apply_le
    [FiniteDimensional ℂ A] (hL : 2 ≤ L) :
    ∃ r > 0, ∃ r₀ > 0, ∀ M₀ : ℕ, 2 * (coarsePlaquetteRadius ι L + 1) ≤ L * M₀ →
      ∀ (M : ℕ) [NeZero M], M₀ ≤ M → 4 ≤ M → ∀ (c : LatticeLink (ι → ZMod M) ι)
        (Y : LatticeLink (ι → ZMod (L * M)) ι → A), fieldStar Y = Y → ‖Y‖ ≤ r₀ →
        ∀ α : ℝ, 0 ≤ α → π / 2 * (((Fintype.card ι - 1) * (2 * L - 1) : ℕ) * α) ≤ r / 4 →
        (∀ p : LatticePlaquette (ι → ZMod (L * M)) ι,
          (∀ x ∈ p.corners (Pi.single · 1), torusBlockIndex L M x = c.site ∨
            torusBlockIndex L M x = c.site + Pi.single c.dir 1) →
          ‖((plaquetteHolonomy (Pi.single · 1) (expField Y) p : Aˣ) : A) - 1‖ ≤ α) →
        ∀ w : LatticeLink (ι → ZMod (L * M)) ι → A,
          ‖fderiv ℂ (fun z : LatticeLink (ι → ZMod (L * M)) ι → A ↦
            -(I • localLog ℂ A ((stepNewAverageUnits contourFamily L M (expField Y)
              (expField z * expField Y) c *
              (stepNewAverageUnits contourFamily L M (expField Y) (expField Y) c)⁻¹ : Aˣ) :
                A))) 0 w‖ ≤
            ((L : ℝ) ^ Fintype.card ι)⁻¹ *
                ∑ x ∈ Finset.univ.filter (fun x ↦ torusBlockIndex L M x = c.site),
                  ∑ t ∈ Finset.range L, ‖w ⟨x + t • Pi.single c.dir 1, c.dir⟩‖ +
              8 / r ^ 2 * (π / 2 * ((Fintype.card ι - 1) * (2 * L - 1) : ℕ)) *
                  (L : ℝ) ^ Fintype.card ι * α *
                (((L : ℝ) ^ Fintype.card ι)⁻¹ *
                  ∑ l ∈ LargeField.doubleBlockLinks L M c, ‖w l‖) := by
  obtain ⟨r₁, hr₁, H1⟩ :=
    exists_norm_fderiv_stepNewAverageUnits_contourFamily_pairChart_sub_apply_le (ι := ι) A L
  obtain ⟨ra, hra, Ha⟩ :=
    exists_analyticOnNhd_norm_le_stepNewAverageUnits_contourFamily_pairChart (ι := ι) A L
  obtain ⟨rf, -, B, -, Hf⟩ := isStepChart_stepNewAverageUnits (ι := ι) A L hL
  obtain ⟨ρc, hρc, _C, -, hconj⟩ := exists_localLog_conj A
  obtain ⟨ρL, hρL, -, hlogL⟩ := exists_ball_localLog A
  obtain ⟨ρ, hρ⟩ : ∃ ρ : ℝ, ρ = min ρc ρL := ⟨_, rfl⟩
  have hρ0 : 0 < ρ := hρ ▸ lt_min hρc hρL
  have hρc' : ρ ≤ ρc := hρ ▸ min_le_left _ _
  have hρL' : ρ ≤ ρL := hρ ▸ min_le_right _ _
  have hlog : ∀ a : A, ‖a - 1‖ < ρ → ‖localLog ℂ A a‖ ≤ 2 / ρ * ‖a - 1‖ := fun a ha ↦
    ((hlogL a (ha.trans_le hρL')).2).trans (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_left (by norm_num) hρ0 hρL') (norm_nonneg _))
  have hcov : ∀ a : A, ‖a - 1‖ < ρ → ∀ u : Aˣ, ‖(u : A)‖ * ‖((u⁻¹ : Aˣ) : A)‖ * ‖a - 1‖ < ρ →
      localLog ℂ A (u * a * ((u⁻¹ : Aˣ) : A)) = u * localLog ℂ A a * ((u⁻¹ : Aˣ) : A) :=
    fun a ha u hu ↦ (hconj a (ha.trans_le hρc')).2.2 u (hu.trans_le hρc')
  obtain ⟨D, hD⟩ : ∃ D : ℕ, D = 2 * (Fintype.card ι + 1) * L + 2 * (Fintype.card ι * L) + L :=
    ⟨_, rfl⟩
  obtain ⟨r₀, hr₀, hfr₀⟩ := exists_pos_lt_of_continuous
    (f := fun s : ℝ ↦ Real.exp (2 / ρ * ((1 + (Real.exp s * Real.exp s - 1)) ^ D - 1)) ^ 4 *
      (1 + ((1 + (Real.exp s * Real.exp s - 1)) ^ D - 1)) ^ 2 - 1)
    (by fun_prop) (by simp) (half_pos hρ0)
  obtain ⟨r, hr⟩ : ∃ r : ℝ, r = min (min r₁ 1) ra := ⟨_, rfl⟩
  have hrpos : 0 < r := hr ▸ lt_min (lt_min hr₁ one_pos) hra
  have hrr₁ : r ≤ r₁ := hr ▸ (min_le_left _ _).trans (min_le_left _ _)
  have hr1 : r ≤ 1 := hr ▸ (min_le_left _ _).trans (min_le_right _ _)
  have hrra : r ≤ ra := hr ▸ min_le_right _ _
  refine ⟨r, hrpos, r₀, hr₀, fun M₀ hM₀ M _ hM hM4 c Y hY hYr α hα hsmall hplaq w ↦ ?_⟩
  classical
  obtain ⟨ρα, hρα⟩ : ∃ ρα : ℝ, ρα = π / 2 * (((Fintype.card ι - 1) * (2 * L - 1) : ℕ) * α) :=
    ⟨_, rfl⟩
  have hKα : 0 ≤ (((Fintype.card ι - 1) * (2 * L - 1) : ℕ) : ℝ) * α :=
    mul_nonneg (Nat.cast_nonneg _) hα
  have hρα0 : 0 ≤ ρα := by
    rw [hρα]
    exact mul_nonneg (by positivity) hKα
  have hρα₁ : ρα ≤ r₁ / 4 := by
    rw [hρα]
    linarith
  have hρα_a : ρα < ra := by
    rw [hρα]
    linarith
  have h2 : (((Fintype.card ι - 1) * (2 * L - 1) : ℕ) : ℝ) * α < 2 := by
    nlinarith [Real.pi_gt_three, mul_nonneg (sub_nonneg.2 Real.pi_gt_three.le) hKα]
  have ho : (Finset.univ : Finset ι).toList.Nodup := Finset.nodup_toList _
  have ho' : ∀ μ, μ ∈ (Finset.univ : Finset ι).toList :=
    fun μ ↦ Finset.mem_toList.2 (Finset.mem_univ μ)
  have hU' : ∀ p : LatticePlaquette (ι → ZMod (L * M)) ι,
      (∀ x ∈ p.corners (Pi.single · 1), torusBlockIndex L M x = c.site ∨
        torusBlockIndex L M x = c.site + Pi.single c.dir 1) →
      ‖((plaquetteHolonomy (Pi.single · 1) (unitaryField Y hY) p : unitary A) : A) - 1‖ ≤ α :=
    fun p hp ↦ by
      rw [coe_plaquetteHolonomy_unitaryField]
      exact hplaq p hp
  have hc := fun (b : LatticeLink (ι → ZMod (L * M)) ι)
      (hb : b ∈ LargeField.doubleBlockLinks L M c) ↦
    exp_argSelfAdjoint_gaugeTransform_combGauge_of_mem_doubleBlockLinks hM4 ho ho'
      (unitaryField Y hY) c hα hU' h2 hb
  have hUe := toUnits_comp_unitaryField Y hY
  generalize combGauge (Finset.univ : Finset ι).toList
    (ZMod.torusCast (L * M) fun κ ↦ (L : ℤ) * (c.site κ).val) (unitaryField Y hY) = h at hc
  generalize unitaryField Y hY = U at hc hUe
  obtain ⟨Y'', hY''⟩ : ∃ Y'' : LatticeLink (ι → ZMod (L * M)) ι → A, ∀ l, Y'' l =
      if l ∈ LargeField.doubleBlockLinks L M c then
        (Unitary.argSelfAdjoint (gaugeTransform LatticeLink.site
          (LatticeLink.target (Pi.single · 1)) h U l) : A) else 0 :=
    ⟨fun l ↦ if l ∈ LargeField.doubleBlockLinks L M c then
      (Unitary.argSelfAdjoint (gaugeTransform LatticeLink.site
        (LatticeLink.target (Pi.single · 1)) h U l) : A) else 0, fun l ↦ rfl⟩
  have hY''db : ∀ l ∈ LargeField.doubleBlockLinks L M c, ‖Y'' l‖ ≤ ρα := fun l hl ↦ by
    rw [hY'' l, ite_eq_left hl, hρα]
    exact (hc l hl).2
  have hY''n : ‖Y''‖ ≤ ρα := (pi_norm_le_iff_of_nonneg hρα0).2 fun l ↦ by
    by_cases hl : l ∈ LargeField.doubleBlockLinks L M c
    · exact hY''db l hl
    · rw [hY'' l, ite_eq_right hl, norm_zero]
      exact hρα0
  have hdb : ∀ l ∈ LargeField.doubleBlockLinks L M c,
      gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1))
        (Unitary.toUnits ∘ h) (expField Y) l = expField Y'' l := fun l hl ↦ by
    rw [← hUe, ← map_gaugeTransform]
    refine Units.ext ?_
    rw [Function.comp_apply, Unitary.val_toUnits_apply, coe_expField, hY'' l, ite_eq_left hl,
      (hc l hl).1]
  obtain ⟨T, hT⟩ : ∃ T : (LatticeLink (ι → ZMod (L * M)) ι → A) →L[ℂ]
      (LatticeLink (ι → ZMod (L * M)) ι → A), ∀ v l, T v l =
        (((Unitary.toUnits ∘ h) l.site : Aˣ) : A) * v l *
          ((((Unitary.toUnits ∘ h) l.site)⁻¹ : Aˣ) : A) :=
    ⟨ContinuousLinearMap.pi fun l ↦ ((ContinuousLinearMap.mul ℂ A
        (((Unitary.toUnits ∘ h) l.site : Aˣ) : A)).comp ((ContinuousLinearMap.mul ℂ A).flip
          ((((Unitary.toUnits ∘ h) l.site)⁻¹ : Aˣ) : A))).comp (ContinuousLinearMap.proj l),
      fun v l ↦ by simp [mul_assoc]⟩
  obtain ⟨Ad, hAd⟩ : ∃ Ad : A →L[ℂ] A, ∀ a, Ad a =
      ((((Unitary.toUnits ∘ h) (torusBlockCenter L M c.site))⁻¹ : Aˣ) : A) * a *
        (((Unitary.toUnits ∘ h) (torusBlockCenter L M c.site) : Aˣ) : A) :=
    ⟨(ContinuousLinearMap.mul ℂ A ((((Unitary.toUnits ∘ h) (torusBlockCenter L M c.site))⁻¹ :
        Aˣ) : A)).comp ((ContinuousLinearMap.mul ℂ A).flip
          (((Unitary.toUnits ∘ h) (torusBlockCenter L M c.site) : Aˣ) : A)),
      fun a ↦ by simp [mul_assoc]⟩
  have hu1 : ∀ V : unitary A, ‖(V : A)‖ ≤ 1 := fun V ↦ by
    by_cases hA : Nontrivial A
    · exact (CStarRing.norm_coe_unitary V).le
    · have hs : Subsingleton A := not_nontrivial_iff_subsingleton.1 hA
      rw [Subsingleton.elim (V : A) 0, norm_zero]
      exact zero_le_one
  have hu : ∀ x, ‖(((Unitary.toUnits ∘ h) x : Aˣ) : A)‖ *
      ‖((((Unitary.toUnits ∘ h) x)⁻¹ : Aˣ) : A)‖ ≤ 1 := fun x ↦ by
    simp only [Function.comp_apply, Unitary.val_toUnits_apply, Unitary.val_inv_toUnits_apply]
    exact (mul_le_mul (hu1 _) (hu1 _) (norm_nonneg _) zero_le_one).trans_eq (mul_one 1)
  have hnormT : ∀ v l, ‖T v l‖ = ‖v l‖ := fun v l ↦ by
    simp only [hT, Function.comp_apply, Unitary.val_toUnits_apply, Unitary.val_inv_toUnits_apply,
      CStarRing.norm_mul_coe_unitary, CStarRing.norm_coe_unitary_mul]
  have hnormAd : ∀ a, ‖Ad a‖ = ‖a‖ := fun a ↦ by
    simp only [hAd, Function.comp_apply, Unitary.val_toUnits_apply, Unitary.val_inv_toUnits_apply,
      CStarRing.norm_mul_coe_unitary, CStarRing.norm_coe_unitary_mul]
  have hev : ∀ z ∈ Metric.ball (0 : LatticeLink (ι → ZMod (L * M)) ι → A) r₀,
      -(I • localLog ℂ A ((stepNewAverageUnits contourFamily L M (expField Y)
          (expField z * expField Y) c *
          (stepNewAverageUnits contourFamily L M (expField Y) (expField Y) c)⁻¹ : Aˣ) : A)) =
      Ad (-(I • localLog ℂ A ((stepNewAverageUnits contourFamily L M (expField Y'')
          (expField (T z) * expField Y'') c *
          (stepNewAverageUnits contourFamily L M (expField Y'') (expField Y'') c)⁻¹ : Aˣ) :
            A))) := fun z hz ↦ by
    have hY' : ∀ l, ‖Y l‖ ≤ r₀ := fun l ↦ (norm_le_pi_norm Y l).trans hYr
    have hz' : ∀ l, ‖z l‖ ≤ r₀ := fun l ↦
      (norm_le_pi_norm z l).trans (mem_ball_zero_iff.1 hz).le
    have hδ : 0 ≤ Real.exp r₀ * Real.exp r₀ - 1 := by
      have h1 : 1 ≤ Real.exp r₀ := Real.one_le_exp hr₀.le
      nlinarith
    have hlinks := norm_coe_expField_pair_sub_one_le hY' hz'
    obtain ⟨hl1, hl0, hrel, hX⟩ := stepNewAverageUnits_estimates_of_links contourFamily L M
      isContourChoice_contourFamily
      (fun _ hn _ hΓ ↦ length_le_of_mem_contourFamily_blockOffsets hn hΓ) hρ0 hlog hδ
      (fun l ↦ (hlinks l).1) (fun l ↦ (hlinks l).2) (by rw [← hD]; exact hfr₀) c
    have hP := stepNewAverageUnits_contourFamily_pairChart_gaugeTransform_eq hcov hρ0
      (Unitary.toUnits ∘ h) hu (expField Y) z Y'' c hdb hl1 hl0 hrel
      (hX.trans (half_lt_self hρ0))
    have hTz : T z = fun l ↦ (((Unitary.toUnits ∘ h) l.site : Aˣ) : A) * z l *
        ((((Unitary.toUnits ∘ h) l.site)⁻¹ : Aˣ) : A) := funext (hT z)
    rw [hAd, hTz, ← hP]
    simp only [mul_assoc, Units.inv_mul_cancel_left, Units.inv_mul, mul_one]
  have hmem : (Y'', (0 : LatticeLink (ι → ZMod (L * M)) ι → A)) ∈
      Metric.ball (0 : (LatticeLink (ι → ZMod (L * M)) ι → A) ×
        (LatticeLink (ι → ZMod (L * M)) ι → A)) ra := by
    rw [mem_ball_zero_iff, Prod.norm_mk, norm_zero, max_eq_left (norm_nonneg _)]
    exact hY''n.trans_lt hρα_a
  have hdiff : DifferentiableAt ℂ (fun z : LatticeLink (ι → ZMod (L * M)) ι → A ↦
      -(I • localLog ℂ A ((stepNewAverageUnits contourFamily L M (expField Y'')
        (expField z * expField Y'') c *
        (stepNewAverageUnits contourFamily L M (expField Y'') (expField Y'') c)⁻¹ : Aˣ) :
          A))) 0 :=
    (((Ha M c).1 _ hmem).differentiableAt.hasFDerivAt.comp _
      (hasFDerivAt_prodMk_right Y'' 0)).differentiableAt
  have hfd := fderiv_zero_apply_eq_of_eventuallyEq_comp
    (f := fun z : LatticeLink (ι → ZMod (L * M)) ι → A ↦
      -(I • localLog ℂ A ((stepNewAverageUnits contourFamily L M (expField Y)
        (expField z * expField Y) c *
        (stepNewAverageUnits contourFamily L M (expField Y) (expField Y) c)⁻¹ : Aˣ) : A)))
    (g := fun z : LatticeLink (ι → ZMod (L * M)) ι → A ↦
      -(I • localLog ℂ A ((stepNewAverageUnits contourFamily L M (expField Y'')
        (expField z * expField Y'') c *
        (stepNewAverageUnits contourFamily L M (expField Y'') (expField Y'') c)⁻¹ : Aˣ) : A)))
    T Ad (Filter.eventually_of_mem (Metric.ball_mem_nhds 0 hr₀) hev) hdiff w
  have hflat := norm_fderiv_stepNewAverageUnits_contourFamily_pairChart_zero_apply_le
    (Hf M₀ hM₀) hM c (T w)
  have hcauchy := H1 M c Y'' ρα hρα0 hρα₁ hY''db (T w)
  have hsumT : ∑ l ∈ LargeField.doubleBlockLinks L M c, ‖T w l‖ =
      ∑ l ∈ LargeField.doubleBlockLinks L M c, ‖w l‖ :=
    Finset.sum_congr rfl fun l _ ↦ hnormT w l
  rw [hsumT] at hcauchy
  refine (congrArg norm hfd).le.trans ?_
  rw [hnormAd]
  refine (norm_le_insert' _ _).trans
    (add_le_add (hflat.trans (le_of_eq ?_)) (hcauchy.trans ?_))
  · simp only [hnormT]
  · have h8 : 8 / r₁ ^ 2 ≤ 8 / r ^ 2 :=
      div_le_div_of_nonneg_left (by norm_num) (pow_pos hrpos 2)
        (pow_le_pow_left₀ hrpos.le hrr₁ 2)
    have hLd : ((L : ℝ) ^ Fintype.card ι) * ((L : ℝ) ^ Fintype.card ι)⁻¹ = 1 :=
      mul_inv_cancel₀ (pow_ne_zero _ (Nat.cast_ne_zero.2 (NeZero.ne L)))
    have hS0 : 0 ≤ ∑ l ∈ LargeField.doubleBlockLinks L M c, ‖w l‖ :=
      Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
    generalize ∑ l ∈ LargeField.doubleBlockLinks L M c, ‖w l‖ = S at hS0 ⊢
    generalize (L : ℝ) ^ Fintype.card ι = Ld at hLd ⊢
    rw [hρα] at hρα0 ⊢
    generalize (((Fintype.card ι - 1) * (2 * L - 1) : ℕ) : ℝ) = Kr at hρα0 ⊢
    calc 8 / r₁ ^ 2 * (π / 2 * (Kr * α)) * S ≤ 8 / r ^ 2 * (π / 2 * (Kr * α)) * S :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h8 hρα0) hS0
      _ = 8 / r ^ 2 * (π / 2 * Kr) * Ld * α * (Ld⁻¹ * S) := by
        linear_combination (-(8 / r ^ 2 * (π / 2 * Kr) * α * S)) * hLd

variable (A L) in
/-- **Witness: the plaquette premise of (139) holds at every link-small Hermitian background**
(with `α = 8 ‖Y‖`, `norm_plaquetteHolonomy_expField_sub_one_le`), so
`exists_norm_fderiv_stepNewAverageUnits_contourFamily_pairChart_apply_le` is not vacuous on its
premises; at `α = 8‖Y‖` no stronger than the localised Cauchy estimate; the gauge step is not
exercised. AT LINK-SMALL BACKGROUNDS ONLY: `V₀ = exp (i Y)`, `Y` Hermitian, `‖Y‖ ≤ r₀`; the print's
backgrounds are all `V₀` with the plaquette bound (109); the regular-background form is owed. For
`2 ≤ L` and finite-dimensional `A` there are `r, s > 0` such that on every torus of side
`M ≥ max M₀ 4` (`M₀` a threshold of the flat bundle), at every coarse link `c`, for every Hermitian
`Y` with `‖Y‖ ≤ s` and every `w`, the derivative at `z = 0` of the pair chart at `Y` is bounded by
`L^{-d} ∑_{x ∈ B(c₋)} ∑_{t < L} ‖w⟨x + t e_μ, μ⟩‖ + C₁′ (8 ‖Y‖) L^{-d} ∑_{db(c)} ‖w_b‖`,
`C₁′ = (8 / r²) (π / 2) (d - 1) (2 L - 1) L^d`. -/
theorem exists_norm_fderiv_stepNewAverageUnits_contourFamily_pairChart_apply_le_of_norm_le
    [FiniteDimensional ℂ A] (hL : 2 ≤ L) :
    ∃ r > 0, ∃ s > 0, ∀ M₀ : ℕ, 2 * (coarsePlaquetteRadius ι L + 1) ≤ L * M₀ →
      ∀ (M : ℕ) [NeZero M], M₀ ≤ M → 4 ≤ M → ∀ (c : LatticeLink (ι → ZMod M) ι)
        (Y : LatticeLink (ι → ZMod (L * M)) ι → A), fieldStar Y = Y → ‖Y‖ ≤ s →
        ∀ w : LatticeLink (ι → ZMod (L * M)) ι → A,
          ‖fderiv ℂ (fun z : LatticeLink (ι → ZMod (L * M)) ι → A ↦
            -(I • localLog ℂ A ((stepNewAverageUnits contourFamily L M (expField Y)
              (expField z * expField Y) c *
              (stepNewAverageUnits contourFamily L M (expField Y) (expField Y) c)⁻¹ : Aˣ) :
                A))) 0 w‖ ≤
            ((L : ℝ) ^ Fintype.card ι)⁻¹ *
                ∑ x ∈ Finset.univ.filter (fun x ↦ torusBlockIndex L M x = c.site),
                  ∑ t ∈ Finset.range L, ‖w ⟨x + t • Pi.single c.dir 1, c.dir⟩‖ +
              8 / r ^ 2 * (π / 2 * ((Fintype.card ι - 1) * (2 * L - 1) : ℕ)) *
                  (L : ℝ) ^ Fintype.card ι * (8 * ‖Y‖) *
                (((L : ℝ) ^ Fintype.card ι)⁻¹ *
                  ∑ l ∈ LargeField.doubleBlockLinks L M c, ‖w l‖) := by
  obtain ⟨r, hr, r₀, hr₀, H⟩ :=
    exists_norm_fderiv_stepNewAverageUnits_contourFamily_pairChart_apply_le (ι := ι) A L hL
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = (((Fintype.card ι - 1) * (2 * L - 1) : ℕ) : ℝ) := ⟨_, rfl⟩
  have hK0 : 0 ≤ K := hK ▸ Nat.cast_nonneg _
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s = min r₀ (min (1 / 4) (r / (16 * π * (K + 1)))) := ⟨_, rfl⟩
  have hπ := Real.pi_pos
  have hs0 : 0 < s := hs ▸ lt_min hr₀ (lt_min (by norm_num) (by positivity))
  refine ⟨r, hr, s, hs0, fun M₀ hM₀ M _ hM hM4 c Y hY hYs w ↦ ?_⟩
  have hsr₀ : s ≤ r₀ := hs ▸ min_le_left _ _
  have hs₄ : s ≤ 1 / 4 := hs ▸ (min_le_right _ _).trans (min_le_left _ _)
  have hsr : s ≤ r / (16 * π * (K + 1)) := hs ▸ (min_le_right _ _).trans (min_le_right _ _)
  have hY0 : 0 ≤ ‖Y‖ := norm_nonneg _
  have hsmall : π / 2 * (K * (8 * ‖Y‖)) ≤ r / 4 := by
    have h1 : ‖Y‖ * (16 * π * (K + 1)) ≤ r := by
      have := (hYs.trans hsr)
      rwa [le_div_iff₀ (by positivity)] at this
    nlinarith [mul_nonneg hK0 hY0, mul_nonneg hπ.le hY0]
  refine H M₀ hM₀ M hM hM4 c Y hY (hYs.trans hsr₀) (8 * ‖Y‖) (by positivity) (hK ▸ hsmall)
    (fun p _ ↦ norm_plaquetteHolonomy_expField_sub_one_le (Pi.single · 1)
      (fun l ↦ norm_le_pi_norm Y l) hY0 (hYs.trans hs₄) p) w

end LatticeGauge
