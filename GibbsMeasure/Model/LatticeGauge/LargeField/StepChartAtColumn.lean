/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.StepChartAtDerivative
public import GibbsMeasure.Model.LatticeGauge.LargeField.StepChartDerivative

/-!
# One level of the column bound (T2-5) and of the growth (T2-1) at a link-small background

AT LINK-SMALL BACKGROUNDS ONLY: `V₀ = exp (i Y)`, `Y` Hermitian, `‖Y‖ ≤ r₀`; the print's
backgrounds are all `V₀` with the plaquette bound (109); the regular-background form is owed.
T. Bałaban, CMP 98 (1985) 17, §D, (128), (132), (153)–(154) (extract D l.167, l.203, l.355–361):
the per-level estimates of the inductions for Propositions 4 and 5 at a level background
`V₀ = exp (i Y)`, for a step with the one-step hypotheses at link-small backgrounds
(`IsStepChartAt`, D3), in the kernel-bound form of `StepChartLevel` and
`StepChartDerivative` with `ε = C₁′ α` and `κ = (8 B / r²) s` ((139) and (148), extract D l.263,
l.323). The remainder half of T2′ (CMP 102b (72) at a background) is built from these.

* `stepChartAt_zero_right` — the chart vanishes at `z = 0`.
* `IsStepChartAt.norm_stepChartAt_sub_fderiv_le` — **T2-1 for one level at the background**
  ((128), (132) at `V₀`): `‖T a − T′(0) b‖ ≤ (L + 2 d C₁′ α) ‖a − b‖ + (8 B / r²) x²`.
* `IsStepChartAt.sum_norm_fderiv_stepChartAt_comp_sub_comp_apply_le` — **T2-5 for one level at the
  background** ((153)–(154) at `V₀`, column sums).
* `exists_sum_norm_fderiv_stepChartAt_stepNewAverageUnits_comp_sub_comp_apply_le` and its witness
  `…_of_norm_le` — the instance at the step of (0.4), constants before the threshold.
-/

@[expose] public section

open Complex Metric Finset NormedSpace

namespace LatticeGauge

universe u

variable {ι A : Type*} [CStarAlgebra A] [Fintype ι] [LinearOrder ι]

omit [Fintype ι] [LinearOrder ι] in
/-- **The chart at a background vanishes at the flat field** (`S(V₀, V₀) S(V₀, V₀)⁻¹ = 1` and
`log 1 = 0`): `stepChartAt S M Y 0 = 0` for every two-argument step. -/
theorem stepChartAt_zero_right {L : ℕ}
    (S : (M : ℕ) → (LatticeLink (ι → ZMod (L * M)) ι → Aˣ) →
      (LatticeLink (ι → ZMod (L * M)) ι → Aˣ) → LatticeLink (ι → ZMod M) ι → Aˣ)
    (M : ℕ) (Y : LatticeLink (ι → ZMod (L * M)) ι → A) : stepChartAt S M Y 0 = 0 := by
  funext c
  simp only [stepChartAt, expField_zero, one_mul, mul_inv_cancel, Units.val_one,
    (localLog_spec ℂ A).2.1, smul_zero, neg_zero, Pi.zero_apply]

namespace IsStepChartAt

variable {L M₀ : ℕ} [NeZero L]
  {S : (M : ℕ) → (LatticeLink (ι → ZMod (L * M)) ι → Aˣ) →
    (LatticeLink (ι → ZMod (L * M)) ι → Aˣ) → LatticeLink (ι → ZMod M) ι → Aˣ}
  {r B r₀ C₁' : ℝ}

/-- **T2-1 for one level at a link-small background** (CMP 98 (128), (132) at `V₀ = exp (i Y)`;
AT LINK-SMALL BACKGROUNDS ONLY: `V₀ = exp (i Y)`, `Y` Hermitian, `‖Y‖ ≤ r₀`; the print's
backgrounds are all `V₀` with the plaquette bound (109); the regular-background form is owed).
WEAKER THAN THE PRINT: the print's `C₁ (L|A|)²` of (123)/(128) is `(8 B / r²) x²` (Cauchy on the
ball of (s1)); the plaquette premise is on the whole level torus (what a level of T2′ supplies).
For a step with the bundle and `0 ≤ C₁′`, a torus `M ≥ M₀`, a Hermitian `Y` with `‖Y‖ ≤ r₀` whose
plaquettes are within `α ≥ 0` of `1`, and `‖a‖ ≤ x ≤ r / 4`,
`‖T a − T′(0) b‖ ≤ (L + 2 d C₁′ α) ‖a − b‖ + (8 B / r²) x²`, `T = stepChartAt S M Y` (BAL-P4's
`norm_sub_le_of_lineSumKernelBound` at `ε = C₁′ α`, the kernel bound from `norm_fderiv_le`). -/
theorem norm_stepChartAt_sub_fderiv_le (hS : IsStepChartAt L M₀ S r B r₀ C₁') (hC : 0 ≤ C₁')
    {M : ℕ} [NeZero M] (hM : M₀ ≤ M) {Y : LatticeLink (ι → ZMod (L * M)) ι → A}
    (hY : fieldStar Y = Y) (hYr : ‖Y‖ ≤ r₀) {α : ℝ} (hα : 0 ≤ α)
    (hp : ∀ p : LatticePlaquette (ι → ZMod (L * M)) ι,
      ‖((plaquetteHolonomy (Pi.single · 1) (expField Y) p : Aˣ) : A) - 1‖ ≤ α)
    {a b : LatticeLink (ι → ZMod (L * M)) ι → A} {x : ℝ} (ha : ‖a‖ ≤ x) (hx : x ≤ r / 4) :
    ‖stepChartAt S M Y a - fderiv ℂ (stepChartAt S M Y) 0 b‖ ≤
      (L + 2 * Fintype.card ι * (C₁' * α)) * ‖a - b‖ + 8 * B / r ^ 2 * x ^ 2 :=
  norm_sub_le_of_lineSumKernelBound hS.flat.pos (hS.analyticOnNhd M hM Y hY hYr)
    (hS.norm_le M hM Y hY hYr) (stepChartAt_zero_right S M Y) (mul_nonneg hC hα)
    (fun w c ↦ hS.norm_fderiv_le M hM Y hY hYr c α hα (fun p _ ↦ hp p) w) ha hx

/-- **T2-5 for one level at a link-small background, column sums** (CMP 98 (153)–(154) at
`V₀ = exp (i Y)`; AT LINK-SMALL BACKGROUNDS ONLY: `V₀ = exp (i Y)`, `Y` Hermitian, `‖Y‖ ≤ r₀`; the
print's backgrounds are all `V₀` with the plaquette bound (109); the regular-background form is
owed). WEAKER THAN THE PRINT: in the column-sum form, not the pointwise domination by `Q″_{j+1}|δA|`
of (154); the (148) constant `C₁″ |A|` is `κ = (8 B / r²) s`, `s` a bound of the field (unit scale);
the plaquette premise is on the whole level torus. For a step with the bundle and `0 ≤ C₁′`, a torus
`M ≥ M₀`, a Hermitian `Y` with `‖Y‖ ≤ r₀` whose plaquettes are within `α ≥ 0` of `1`, a field
`‖z‖ ≤ s ≤ r / 4` and linear maps `Dz`, `D0` into the fine fields,
`∑_c ‖(T′(z) Dz − T′(0) D0) δ (c)‖ ≤ 2 d κ (∑ ‖D0 δ‖ + ∑ ‖(Dz − D0) δ‖)
  + L^{-d} (L + 2 d C₁′ α) ∑ ‖(Dz − D0) δ‖`, `T = stepChartAt S M Y` (BAL-P4's
`sum_norm_comp_sub_comp_apply_le`, with (148) from
`IsStepChartAt.norm_fderiv_stepChartAt_sub_apply_le` and (139) from `norm_fderiv_le`). -/
theorem sum_norm_fderiv_stepChartAt_comp_sub_comp_apply_le
    (hS : IsStepChartAt L M₀ S r B r₀ C₁') (hC : 0 ≤ C₁') {M : ℕ} [NeZero M] (hM : M₀ ≤ M)
    {Y : LatticeLink (ι → ZMod (L * M)) ι → A} (hY : fieldStar Y = Y) (hYr : ‖Y‖ ≤ r₀)
    {α : ℝ} (hα : 0 ≤ α)
    (hp : ∀ p : LatticePlaquette (ι → ZMod (L * M)) ι,
      ‖((plaquetteHolonomy (Pi.single · 1) (expField Y) p : Aˣ) : A) - 1‖ ≤ α)
    {z : LatticeLink (ι → ZMod (L * M)) ι → A} {s : ℝ} (hs0 : 0 ≤ s) (hs : s ≤ r / 4)
    (hz : ‖z‖ ≤ s) {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    (Dz D0 : V →L[ℂ] (LatticeLink (ι → ZMod (L * M)) ι → A)) (δ : V) :
    ∑ c, ‖(((fderiv ℂ (stepChartAt S M Y) z).comp Dz -
        (fderiv ℂ (stepChartAt S M Y) 0).comp D0) δ) c‖ ≤
      2 * Fintype.card ι * (8 * B / r ^ 2 * s) * (∑ l, ‖D0 δ l‖ + ∑ l, ‖(Dz - D0) δ l‖) +
        ((L : ℝ) ^ Fintype.card ι)⁻¹ * (L + 2 * Fintype.card ι * (C₁' * α)) *
          ∑ l, ‖(Dz - D0) δ l‖ := by
  have hr := hS.flat.pos
  have hB : 0 ≤ B := nonneg_of_forall_mem_ball_zero hr (hS.norm_le M hM Y hY hYr)
  exact sum_norm_comp_sub_comp_apply_le
    (mul_nonneg (div_nonneg (by linarith) (by positivity)) hs0) (mul_nonneg hC hα)
    (fun w c ↦ hS.norm_fderiv_stepChartAt_sub_apply_le hM hY hYr hs0 hs hz w c)
    (fun w c ↦ hS.norm_fderiv_le M hM Y hY hYr c α hα (fun p _ ↦ hp p) w) δ

end IsStepChartAt

variable (A) in
/-- **T2-5 for one level at a link-small background, for the step of (0.4), constants before the
threshold** (CMP 98 (153)–(154) at `V₀ = exp (i Y)`; the new average is the carrier's reading: the
root average CMP 109 (0.4) with the mean over its contour family, where CMP 98 has (15) and one
contour per block point; AT LINK-SMALL BACKGROUNDS ONLY: `V₀ = exp (i Y)`, `Y` Hermitian,
`‖Y‖ ≤ r₀`; the print's backgrounds are all `V₀` with the plaquette bound (109); the
regular-background form is owed). WEAKER THAN THE PRINT: the constants `r`, `B`, `r₀`, `C₁′` depend
on `d`, `L` and the algebra `A` (a READING of "depend on d and L only", extract D l.325); the coarse
side is `M ≥ M₀ ≥ 4` with `2 (R + 1) ≤ L M₀`; `C₁′` stands for the print's `C₁′ L³`; the (148)
constant is `(8 B / r²) s`. For `2 ≤ L` and finite-dimensional `A` there are `r > 0`, `B ≥ 0`,
`r₀ > 0`, `C₁′ ≥ 0` such that for every threshold `M₀ ≥ 4` with `2 (R + 1) ≤ L M₀`, every torus
`M ≥ M₀`, every Hermitian `Y` with `‖Y‖ ≤ r₀` whose plaquettes are within `α ≥ 0` of `1`, every
`‖z‖ ≤ s ≤ r / 4`, every space `V` and linear maps `Dz`, `D0` into the fine fields, the column bound
of `IsStepChartAt.sum_norm_fderiv_stepChartAt_comp_sub_comp_apply_le` holds for the pair chart of
`Y` (from `isStepChartAt_stepNewAverageUnits`). -/
theorem exists_sum_norm_fderiv_stepChartAt_stepNewAverageUnits_comp_sub_comp_apply_le
    [FiniteDimensional ℂ A] {L : ℕ} [NeZero L] (hL : 2 ≤ L) :
    ∃ r > 0, ∃ B ≥ 0, ∃ r₀ > 0, ∃ C₁' ≥ 0, ∀ M₀ : ℕ,
      2 * (coarsePlaquetteRadius ι L + 1) ≤ L * M₀ → 4 ≤ M₀ → ∀ (M : ℕ) [NeZero M], M₀ ≤ M →
      ∀ Y : LatticeLink (ι → ZMod (L * M)) ι → A, fieldStar Y = Y → ‖Y‖ ≤ r₀ →
      ∀ α : ℝ, 0 ≤ α →
      (∀ p : LatticePlaquette (ι → ZMod (L * M)) ι,
        ‖((plaquetteHolonomy (Pi.single · 1) (expField Y) p : Aˣ) : A) - 1‖ ≤ α) →
      ∀ (z : LatticeLink (ι → ZMod (L * M)) ι → A) (s : ℝ), 0 ≤ s → s ≤ r / 4 → ‖z‖ ≤ s →
      ∀ (V : Type u) [NormedAddCommGroup V] [NormedSpace ℂ V]
        (Dz D0 : V →L[ℂ] (LatticeLink (ι → ZMod (L * M)) ι → A)) (δ : V),
        ∑ c, ‖(((fderiv ℂ (stepChartAt (stepNewAverageUnits contourFamily L) M Y) z).comp Dz -
            (fderiv ℂ (stepChartAt (stepNewAverageUnits contourFamily L) M Y) 0).comp D0) δ)
              c‖ ≤
          2 * Fintype.card ι * (8 * B / r ^ 2 * s) * (∑ l, ‖D0 δ l‖ + ∑ l, ‖(Dz - D0) δ l‖) +
            ((L : ℝ) ^ Fintype.card ι)⁻¹ * (L + 2 * Fintype.card ι * (C₁' * α)) *
              ∑ l, ‖(Dz - D0) δ l‖ := by
  obtain ⟨r, hr, B, hB, r₀, hr₀, C₁', hC, H⟩ := isStepChartAt_stepNewAverageUnits (ι := ι) A L hL
  exact ⟨r, hr, B, hB, r₀, hr₀, C₁', hC, fun M₀ hM₀ hM₀4 M _ hM Y hY hYr α hα hp z s hs0 hs hz
    V _ _ Dz D0 δ ↦ (H M₀ hM₀ hM₀4).sum_norm_fderiv_stepChartAt_comp_sub_comp_apply_le hC hM hY
      hYr hα hp hs0 hs hz Dz D0 δ⟩

variable (A) in
/-- **Witness: the premises of the (0.4) column bound hold at every small Hermitian background**
(with `α = 8 ‖Y‖`, `norm_plaquetteHolonomy_expField_sub_one_le`; AT LINK-SMALL BACKGROUNDS ONLY:
`V₀ = exp (i Y)`, `Y` Hermitian, `‖Y‖ ≤ r₀`; the print's backgrounds are all `V₀` with the
plaquette bound (109); the regular-background form is owed). With the constants of
`exists_sum_norm_fderiv_stepChartAt_stepNewAverageUnits_comp_sub_comp_apply_le`, for every
Hermitian `Y` with `‖Y‖ ≤ r₀` and `‖Y‖ ≤ 1 / 4` the column bound holds with `α = 8 ‖Y‖`; `Y = 0`
is the flat case. At `α = 8 ‖Y‖` the gauge step is not exercised. -/
theorem exists_sum_norm_fderiv_stepChartAt_stepNewAverageUnits_comp_sub_comp_apply_le_of_norm_le
    [FiniteDimensional ℂ A] {L : ℕ} [NeZero L] (hL : 2 ≤ L) :
    ∃ r > 0, ∃ B ≥ 0, ∃ r₀ > 0, ∃ C₁' ≥ 0, ∀ M₀ : ℕ,
      2 * (coarsePlaquetteRadius ι L + 1) ≤ L * M₀ → 4 ≤ M₀ → ∀ (M : ℕ) [NeZero M], M₀ ≤ M →
      ∀ Y : LatticeLink (ι → ZMod (L * M)) ι → A, fieldStar Y = Y → ‖Y‖ ≤ r₀ → ‖Y‖ ≤ 1 / 4 →
      ∀ (z : LatticeLink (ι → ZMod (L * M)) ι → A) (s : ℝ), 0 ≤ s → s ≤ r / 4 → ‖z‖ ≤ s →
      ∀ (V : Type u) [NormedAddCommGroup V] [NormedSpace ℂ V]
        (Dz D0 : V →L[ℂ] (LatticeLink (ι → ZMod (L * M)) ι → A)) (δ : V),
        ∑ c, ‖(((fderiv ℂ (stepChartAt (stepNewAverageUnits contourFamily L) M Y) z).comp Dz -
            (fderiv ℂ (stepChartAt (stepNewAverageUnits contourFamily L) M Y) 0).comp D0) δ)
              c‖ ≤
          2 * Fintype.card ι * (8 * B / r ^ 2 * s) * (∑ l, ‖D0 δ l‖ + ∑ l, ‖(Dz - D0) δ l‖) +
            ((L : ℝ) ^ Fintype.card ι)⁻¹ * (L + 2 * Fintype.card ι * (C₁' * (8 * ‖Y‖))) *
              ∑ l, ‖(Dz - D0) δ l‖ := by
  obtain ⟨r, hr, B, hB, r₀, hr₀, C₁', hC, H⟩ :=
    exists_sum_norm_fderiv_stepChartAt_stepNewAverageUnits_comp_sub_comp_apply_le.{u} (ι := ι) A
      hL
  exact ⟨r, hr, B, hB, r₀, hr₀, C₁', hC, fun M₀ hM₀ hM₀4 M _ hM Y hY hYr hY4 z s hs0 hs hz
    V _ _ Dz D0 δ ↦ H M₀ hM₀ hM₀4 M hM Y hY hYr (8 * ‖Y‖) (by positivity)
      (fun p ↦ norm_plaquetteHolonomy_expField_sub_one_le (Pi.single · 1)
        (fun l ↦ norm_le_pi_norm Y l) (norm_nonneg Y) hY4 p) z s hs0 hs hz V Dz D0 δ⟩

end LatticeGauge
