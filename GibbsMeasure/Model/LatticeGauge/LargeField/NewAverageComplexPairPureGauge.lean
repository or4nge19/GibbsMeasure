/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.NewAverageComplexPairKernelAll

/-!
# The gauge step of (139) witnessed: a flat background with non-zero links

AT LINK-SMALL BACKGROUNDS ONLY: `V₀ = exp (i Y)`, `Y` Hermitian, `‖Y‖ ≤ r₀`; the print's
backgrounds are all `V₀` with the plaquette bound (109); the regular-background form is owed.
T. Bałaban, CMP 98 (1985) 17, §D, (124), (139)–(140): the remainder of the linear part of one step
is bounded by the PLAQUETTES `α₀` of the background, not by its links. Review RV122 §6 and
coordinator ruling 45 item 6: the witness of the compiled (139) at `α = 8 ‖Y‖` does not exercise
this (the gauge step); an owed witness is a background whose plaquettes are smaller than its links
(brief r43 ruling (4)). Here: the PURE-GAUGE backgrounds along one Hermitian direction `H`,
`Y_l = (θ(l₋) − θ(l₊)) H` with `θ` real on the sites. Every plaquette of `e^{iY}` is `1` (`α = 0`)
while the links `Y_l` are as large as `r₀` allows (and nonzero wherever `θ` jumps and `H ≠ 0`); at
`α = 0` the compiled (139) leaves NO remainder: the linear part is bounded by the line sums of the
norms, which the localised Cauchy estimate plus the flat line sums (remainder `(8 / r₁²) ‖Y‖`) do
not give.

* `plaquetteHolonomy_expField_eq_one_of_pureGauge` — `e^{iY} = u 1 u⁻¹` with
  `u(x) = e^{i θ(x) H}` (commuting exponentials), so every plaquette is `1`.
* `pureGauge_apply_ne_zero` — the link `Y_l` is nonzero when `H ≠ 0` and `θ` jumps on `l`.
* `exists_norm_fderiv_stepNewAverageUnits_contourFamily_pairChart_apply_le_of_pureGauge` — **the
  witness**: at every such background with `‖Y‖ ≤ r₀` the linear part of the pair chart of the step
  of (0.4) is bounded by the line sums of the norms, with no remainder.

NOT WITNESSED here: that `C₁′ > 0` is needed (for a central `H` the pair chart does not depend on
the background); for a non-central `H` the background moves the chart (by hand), and the bound with
no remainder is the content of the gauge step.
-/

@[expose] public section

open Complex NormedSpace

namespace LatticeGauge

variable {ι A : Type*} [CStarAlgebra A] [Fintype ι] [LinearOrder ι] {L : ℕ} [NeZero L]

omit [Fintype ι] [NeZero L] in
/-- **A pure-gauge background along one Hermitian direction is flat**: if
`Y_l = (θ(l₋) − θ(l₊)) H` for a real function `θ` on the sites, then `e^{iY}` is the gauge
transform of `1` by `u(x) = e^{i θ(x) H}` (the exponentials of multiples of `H` commute), so every
plaquette holonomy of `e^{iY}` is `1`. -/
theorem plaquetteHolonomy_expField_eq_one_of_pureGauge {X : Type*} [AddCommGroup X] (e : ι → X)
    (H : A) (θ : X → ℝ) {Y : LatticeLink X ι → A}
    (hY : ∀ l, Y l = (((θ l.site - θ (l.target e) : ℝ)) : ℂ) • H) (p : LatticePlaquette X ι) :
    plaquetteHolonomy e (expField Y) p = 1 := by
  have hg : expField Y = gaugeTransform LatticeLink.site (LatticeLink.target e)
      (fun x ↦ expUnit (I • ((θ x : ℂ) • H))) 1 := by
    funext l
    refine Units.ext ?_
    have hc : Commute (I • ((θ l.site : ℂ) • H)) (-(I • ((θ (l.target e) : ℂ) • H))) :=
      (((((Commute.refl H).smul_left (θ l.site : ℂ)).smul_left I).smul_right
        (θ (l.target e) : ℂ)).smul_right I).neg_right
    rw [coe_expField, hY l]
    change exp (I • ((((θ l.site - θ (l.target e) : ℝ)) : ℂ) • H)) =
      ((expUnit (I • ((θ l.site : ℂ) • H)) * 1 *
        (expUnit (I • ((θ (l.target e) : ℂ) • H)))⁻¹ : Aˣ) : A)
    let +nondep : NormedAlgebra ℚ A := .restrictScalars ℚ ℂ A
    rw [mul_one, Units.val_mul, coe_expUnit, coe_expUnit_inv, ← exp_add_of_commute hc,
      Complex.ofReal_sub, sub_smul, smul_sub, sub_eq_add_neg]
  rw [hg, plaquetteHolonomy_gaugeTransform]
  simp [plaquetteHolonomy, squareHolonomy]

omit [Fintype ι] [LinearOrder ι] [NeZero L] in
/-- **The links of a pure-gauge background need not be small**: `Y_l = (θ(l₋) − θ(l₊)) H` is
nonzero when `H ≠ 0` and `θ(l₋) ≠ θ(l₊)`. -/
theorem pureGauge_apply_ne_zero {X : Type*} [AddCommGroup X] (e : ι → X) {H : A} (hH : H ≠ 0)
    (θ : X → ℝ) {Y : LatticeLink X ι → A}
    (hY : ∀ l, Y l = (((θ l.site - θ (l.target e) : ℝ)) : ℂ) • H) {l : LatticeLink X ι}
    (hl : θ l.site ≠ θ (l.target e)) : Y l ≠ 0 := by
  rw [hY l]
  exact smul_ne_zero (Complex.ofReal_ne_zero.2 (sub_ne_zero.2 hl)) hH

variable (A L) in
/-- **Witness of the gauge step of (139): at a pure-gauge link-small background the linear part
of one step has no remainder** (CMP 98 §D, (124), (139)–(140), on the print's contours
`contourFamily`, CMP 109 (0.4); AT LINK-SMALL BACKGROUNDS ONLY: `V₀ = exp (i Y)`, `Y` Hermitian,
`‖Y‖ ≤ r₀`; the print's backgrounds are all `V₀` with the plaquette bound (109); the
regular-background form is owed). WEAKER THAN THE PRINT: at `α = 0` only, one Hermitian direction;
in the constants as
`exists_norm_fderiv_stepNewAverageUnits_contourFamily_pairChart_apply_le_of_nonneg` (`r₀` depends on
the algebra; `M ≥ max M₀ 4`). For `2 ≤ L` and finite-dimensional `A` there is `r₀ > 0` such that on
every torus `M ≥ max M₀ 4`, at every coarse link `c`, for every Hermitian `H` and real `θ` on the
sites with `Y_l = (θ(l₋) − θ(l₊)) H` and `‖Y‖ ≤ r₀`, the derivative at `z = 0` of
`z ↦ -i log (S(e^{iY}, e^{iz} e^{iY})_c S(e^{iY}, e^{iY})_c⁻¹)` satisfies
`‖D w‖ ≤ L^{-d} ∑_{x ∈ B(c₋)} ∑_{t < L} ‖w⟨x + t e_μ, μ⟩‖` (the compiled (139) at `α = 0`, every
plaquette being `1`). The links `Y_l` may be as large as `r₀` (`pureGauge_apply_ne_zero`): the
plaquettes are smaller than the links, so the bound is not the localised Cauchy estimate. -/
theorem exists_norm_fderiv_stepNewAverageUnits_contourFamily_pairChart_apply_le_of_pureGauge
    [FiniteDimensional ℂ A] (hL : 2 ≤ L) :
    ∃ r₀ > 0, ∀ M₀ : ℕ, 2 * (coarsePlaquetteRadius ι L + 1) ≤ L * M₀ →
      ∀ (M : ℕ) [NeZero M], M₀ ≤ M → 4 ≤ M → ∀ (c : LatticeLink (ι → ZMod M) ι) (H : A),
        star H = H → ∀ (θ : (ι → ZMod (L * M)) → ℝ) (Y : LatticeLink (ι → ZMod (L * M)) ι → A),
        (∀ l, Y l = (((θ l.site - θ (l.target (Pi.single · 1)) : ℝ)) : ℂ) • H) → ‖Y‖ ≤ r₀ →
        ∀ w : LatticeLink (ι → ZMod (L * M)) ι → A,
          ‖fderiv ℂ (fun z : LatticeLink (ι → ZMod (L * M)) ι → A ↦
            -(I • localLog ℂ A ((stepNewAverageUnits contourFamily L M (expField Y)
              (expField z * expField Y) c *
              (stepNewAverageUnits contourFamily L M (expField Y) (expField Y) c)⁻¹ : Aˣ) :
                A))) 0 w‖ ≤
            ((L : ℝ) ^ Fintype.card ι)⁻¹ *
              ∑ x ∈ Finset.univ.filter (fun x ↦ torusBlockIndex L M x = c.site),
                ∑ t ∈ Finset.range L, ‖w ⟨x + t • Pi.single c.dir 1, c.dir⟩‖ := by
  obtain ⟨r₀, hr₀, C₁', -, H0⟩ :=
    exists_norm_fderiv_stepNewAverageUnits_contourFamily_pairChart_apply_le_of_nonneg (ι := ι) A L
      hL
  refine ⟨r₀, hr₀, fun M₀ hM₀ M _ hM hM4 c H hH θ Y hYθ hYr w ↦ ?_⟩
  have hY : fieldStar Y = Y := by
    funext l
    rw [fieldStar_apply, hYθ l, star_smul, hH, Complex.star_def, Complex.conj_ofReal]
  have h := H0 M₀ hM₀ M hM hM4 c Y hY hYr 0 le_rfl (fun p _ ↦ by
    rw [plaquetteHolonomy_expField_eq_one_of_pureGauge (Pi.single · 1) H θ hYθ p, Units.val_one,
      sub_self, norm_zero]) w
  rwa [mul_zero, zero_mul, add_zero] at h

end LatticeGauge
