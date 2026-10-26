/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.ChamberDirac.CellAnalytic
public import GibbsMeasure.Mathlib.Analysis.Fourier.AddCircle.LogNorm

/-!
# Fourier decay of the unit-cell determinant

The coordinate logarithmic derivative of the actual unit-cell determinant has Fourier
coefficients bounded by `K |m|⁻³ exp (-g |m|)`, with constants independent of the fine-cell size.
Three integrations by parts use the fourth-logarithmic-derivative bound from `CellTrace`;
periodic conjugacy and strip analyticity supply the boundary cancellation and contour shift.
The real logarithm of the determinant norm gains a fourth inverse power from the identity
`(log ‖f‖)' = Re (f'/f)`. Both statements are independent of any choice of logarithm branch.
-/

@[expose] public section

open Function Matrix Real

namespace AffineSignedPerm

variable {n : ℕ} {s : Type*} [Fintype s] [DecidableEq s]

/-- Uniform cubic times exponential Fourier decay of the coordinate logarithmic derivative. -/
theorem exists_norm_fourierCoeffOn_logDeriv_det_cellOperator_le
    {γ : Fin (n + 1) → Matrix s s ℂ} {w : Fin (n + 2) → ℝ} {ρ : ℝ}
    (hγ : ∀ μ, (γ μ).IsHermitian)
    (hγγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0)
    (hw : ∀ r, ∑ i, w i • bondDirection r i = 0) (hρ : 0 < ρ)
    (hw0 : ∀ i, 0 < w i) (hn : n ≤ 2) {bl bu : ℝ} (hbl : 0 < bl) (muMax : ℝ) :
    ∃ K > 0, ∃ g > 0, g ≤ 1 ∧ ∀ (N : ℕ) [NeZero N]
      (pN : (Fin (n + 1) → ℤ) →+ (Fin (n + 1) → ZMod N)),
      (∀ ν, pN (Pi.single ν 1) = Pi.single ν 1) → ∀ (p : Fin (n + 1) → ℝ) (μ b : ℝ),
      0 ≤ μ → μ ≤ muMax → bl ≤ b → b ≤ bu → ∀ (ν : Fin (n + 1)) (m : ℤ), m ≠ 0 →
      let F := logDeriv fun z ↦
        (cellOperator pN γ w ρ μ b (update (fun j ↦ (p j : ℂ)) ν z)).det
      ‖fourierCoeffOn (by positivity : 0 < 2 * π) (fun x : ℝ ↦ F x) m‖ ≤
        K / |(m : ℝ)| ^ 3 * exp (-(g * |(m : ℝ)|)) := by
  obtain ⟨K, hK, g, hg, hg1, hstrip⟩ :=
    exists_analyticOnNhd_norm_iteratedDeriv_logDeriv_det_cellOperator_le (bu := bu)
      hγ hγγ hw hρ hw0 hn hbl muMax
  refine ⟨K, hK, g, hg, hg1, ?_⟩
  intro N _ pN hp p μ b hμ hμ' hb hb' ν m hm
  obtain ⟨hper, ha, hbound⟩ := hstrip N pN hp p μ b hμ hμ' hb hb' ν
  have h := Complex.norm_fourierCoeffOn_le_of_iteratedDeriv_strip
    (T := 2 * π) (by positivity) hg.le (by simpa using hper) ha 3 hbound hm
  convert h using 1
  have hm' : |(m : ℝ)| ≠ 0 := abs_ne_zero.mpr (Int.cast_ne_zero.mpr hm)
  congr 1
  · field_simp [hm', pi_ne_zero]
  · congr 1
    field_simp

/-- Uniform fourth-power times exponential Fourier decay of the coordinate log-norm determinant. -/
theorem exists_norm_fourierCoeffOn_log_norm_det_cellOperator_le
    {γ : Fin (n + 1) → Matrix s s ℂ} {w : Fin (n + 2) → ℝ} {ρ : ℝ}
    (hγ : ∀ μ, (γ μ).IsHermitian)
    (hγγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0)
    (hw : ∀ r, ∑ i, w i • bondDirection r i = 0) (hρ : 0 < ρ)
    (hw0 : ∀ i, 0 < w i) (hn : n ≤ 2) {bl bu : ℝ} (hbl : 0 < bl) (muMax : ℝ) :
    ∃ K > 0, ∃ g > 0, g ≤ 1 ∧ ∀ (N : ℕ) [NeZero N]
      (pN : (Fin (n + 1) → ℤ) →+ (Fin (n + 1) → ZMod N)),
      (∀ ν, pN (Pi.single ν 1) = Pi.single ν 1) → ∀ (p : Fin (n + 1) → ℝ) (μ b : ℝ),
      0 ≤ μ → μ ≤ muMax → bl ≤ b → b ≤ bu → ∀ (ν : Fin (n + 1)) (m : ℤ), m ≠ 0 →
      ‖fourierCoeffOn (by positivity : 0 < 2 * π)
        (fun x : ℝ ↦ (Real.log ‖(cellOperator pN γ w ρ μ b
          (update (fun j ↦ (p j : ℂ)) ν x)).det‖ : ℂ)) m‖ ≤
        K / |(m : ℝ)| ^ 4 * exp (-(g * |(m : ℝ)|)) := by
  obtain ⟨K, hK, g, hg, hg1, hbound⟩ :=
    exists_norm_iteratedDeriv_logDeriv_det_cellOperator_le (bu := bu)
      hγ hγγ hw hρ hw0 hn hbl muMax
  refine ⟨K, hK, g, hg, hg1, ?_⟩
  intro N _ pN hp p μ b hμ hμ' hb hb' ν m hm
  have hpoint (z : ℂ) (hz : |z.im| ≤ g) :=
    hbound N pN hp (update p ν z.re) μ b hμ hμ' hb hb' ν z.im hz
  have hupdate (z ζ : ℂ) :
      update (fun j ↦ ((update p ν z.re) j : ℂ)) ν ζ = update (fun j ↦ (p j : ℂ)) ν ζ := by
    funext j
    by_cases hj : j = ν <;> simp [hj]
  simp only [hupdate, update_self, Complex.re_add_im] at hpoint
  have h := Complex.norm_fourierCoeffOn_log_norm_le_of_iteratedDeriv_logDeriv_strip
    (T := 2 * π) (by positivity) hg.le
    (by simpa using periodic_det_cellOperator_update pN hp γ w ρ μ b _ ν)
    (fun z _ ↦ (differentiable_det_cellOperator_update pN γ w ρ μ b _ ν).analyticAt z)
    (fun z hz ↦ ((isUnit_iff_isUnit_det _).mp (hpoint z hz).1).ne_zero)
    3 (fun z hz ↦ (hpoint z hz).2) hm
  convert h using 1
  have hm' : |(m : ℝ)| ≠ 0 := abs_ne_zero.mpr (Int.cast_ne_zero.mpr hm)
  congr 1
  · norm_num
    field_simp [hm', pi_ne_zero]
  · congr 1
    field_simp

end AffineSignedPerm
