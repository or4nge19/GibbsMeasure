/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.ChamberDirac.CellPeriodicity
public import GibbsMeasure.Model.ChamberDirac.CellTrace

/-!
# Analytic logarithmic derivatives of the unit-cell determinant

The coordinate determinant is entire. Its logarithmic derivative and all subsequent derivatives
are analytic at every invertible point. For Hermitian Clifford matrices and positive balanced
weights in dimension at most three, the fourth logarithmic derivative is periodic, holomorphic
on a neighborhood of a fixed closed strip, and uniformly bounded there independently of the
fine-cell size. The strip and bound are those already obtained from the normalized Schatten
estimates in `CellTrace`.
-/

@[expose] public section

open Function Matrix
open scoped Matrix.Norms.L2Operator

namespace AffineSignedPerm

variable {n N : ℕ} [NeZero N] {s : Type*} [Fintype s] [DecidableEq s]
  (pN : (Fin (n + 1) → ℤ) →+ (Fin (n + 1) → ZMod N))
  (γ : Fin (n + 1) → Matrix s s ℂ) (w : Fin (n + 2) → ℝ) (ρ μ b : ℝ)

omit [Fintype s] in
/-- The cell operator depends continuously on all complex momentum coordinates jointly. -/
theorem continuous_cellOperator [Finite s] : Continuous (cellOperator pN γ w ρ μ b) := by
  let := Fintype.ofFinite s
  apply continuous_pi
  intro a
  apply continuous_pi
  intro c
  simp only [cellOperator, chamberDiracC_constantLinkC, Matrix.add_apply, Matrix.smul_apply,
    Matrix.sub_apply, diagonal_mul, blockMeanUnits_apply, Units.val_inv_eq_inv_val, coe_cellPhase,
    ← Complex.exp_neg,
    smul_eq_mul, momentumPhase]
  split_ifs <;> fun_prop

/-- The determinant of the unit-cell operator is entire in each complex momentum coordinate. -/
theorem differentiable_det_cellOperator_update (p : Fin (n + 1) → ℂ) (ν : Fin (n + 1)) :
    Differentiable ℂ (fun z ↦ (cellOperator pN γ w ρ μ b (update p ν z)).det) := by
  intro z
  have h := (hasDerivAt_cellOperator_update pN γ w ρ μ b (update p ν z) ν).matrix_det
  simpa only [update_idem, update_self] using h.differentiableAt

/-- All logarithmic derivatives are analytic wherever the unit-cell operator is invertible. -/
theorem analyticAt_iteratedDeriv_logDeriv_det_cellOperator (p : Fin (n + 1) → ℂ)
    (ν : Fin (n + 1)) (j : ℕ) {z : ℂ}
    (hz : IsUnit (cellOperator pN γ w ρ μ b (update p ν z))) :
    AnalyticAt ℂ (iteratedDeriv j
      (logDeriv fun ζ ↦ (cellOperator pN γ w ρ μ b (update p ν ζ)).det)) z := by
  rw [iteratedDeriv_eq_iterate]
  exact (((differentiable_det_cellOperator_update pN γ w ρ μ b p ν).analyticAt z).logDeriv
    ((isUnit_iff_isUnit_det _).mp hz).ne_zero).iterated_deriv j

omit [NeZero N] in
/-- A common strip of analyticity and a common fourth-derivative bound for all fine-cell sizes.
Periodicity and analyticity are proved for the actual determinant, without choosing a logarithm. -/
theorem exists_analyticOnNhd_norm_iteratedDeriv_logDeriv_det_cellOperator_le
    {γ : Fin (n + 1) → Matrix s s ℂ} {w : Fin (n + 2) → ℝ} {ρ : ℝ}
    (hγ : ∀ μ, (γ μ).IsHermitian)
    (hγγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0)
    (hw : ∀ r, ∑ i, w i • bondDirection r i = 0) (hρ : 0 < ρ)
    (hw0 : ∀ i, 0 < w i) (hn : n ≤ 2) {bl bu : ℝ} (hbl : 0 < bl) (muMax : ℝ) :
    ∃ K > 0, ∃ g > 0, g ≤ 1 ∧ ∀ (N : ℕ) [NeZero N]
      (pN : (Fin (n + 1) → ℤ) →+ (Fin (n + 1) → ZMod N)),
      (∀ ν, pN (Pi.single ν 1) = Pi.single ν 1) → ∀ (p : Fin (n + 1) → ℝ) (μ b : ℝ),
      0 ≤ μ → μ ≤ muMax → bl ≤ b → b ≤ bu → ∀ (ν : Fin (n + 1)),
      let F := logDeriv fun z ↦
        (cellOperator pN γ w ρ μ b (update (fun j ↦ (p j : ℂ)) ν z)).det
      Periodic F (2 * Real.pi) ∧ AnalyticOnNhd ℂ F {z | |z.im| ≤ g} ∧
        ∀ z, |z.im| ≤ g → ‖iteratedDeriv 3 F z‖ ≤ K := by
  obtain ⟨K, hK, g, hg, hg1, hbound⟩ :=
    exists_norm_iteratedDeriv_logDeriv_det_cellOperator_le (bu := bu)
      hγ hγγ hw hρ hw0 hn hbl muMax
  refine ⟨K, hK, g, hg, hg1, ?_⟩
  intro N _ pN hp p μ b hμ hμ' hb hb' ν
  dsimp only
  have hpoint (z : ℂ) (hz : |z.im| ≤ g) :=
    hbound N pN hp (update p ν z.re) μ b hμ hμ' hb hb' ν z.im hz
  have hupdate (z ζ : ℂ) :
      update (fun j ↦ ((update p ν z.re) j : ℂ)) ν ζ = update (fun j ↦ (p j : ℂ)) ν ζ := by
    funext j
    by_cases hj : j = ν <;> simp [hj]
  simp only [hupdate, update_self, Complex.re_add_im] at hpoint
  refine ⟨(periodic_det_cellOperator_update pN hp γ w ρ μ b _ ν).logDeriv, ?_,
    fun z hz ↦ (hpoint z hz).2⟩
  intro z hz
  simpa only [iteratedDeriv_zero] using
    analyticAt_iteratedDeriv_logDeriv_det_cellOperator pN γ w ρ μ b _ ν 0 (hpoint z hz).1

end AffineSignedPerm
