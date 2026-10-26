/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.ChamberDirac.CellFourier
public import GibbsMeasure.Mathlib.Analysis.Fourier.AddCircleMulti.Slice
public import GibbsMeasure.Mathlib.Analysis.Fourier.AddCircleMulti.TwistSum

/-!
# Twisted samples of the unit-cell determinant

The real logarithm of the cell determinant norm descends to the momentum torus. Its coordinate
Fourier estimates imply decay in the sup norm of the full frequency. Aliasing then bounds the
difference of its sums over any two shifted grids, uniformly in the fine-cell size.
-/

@[expose] public section

noncomputable section

open Function Matrix Real UnitAddTorus

namespace AffineSignedPerm

variable {n N : ℕ} [NeZero N] {s : Type*} [Fintype s] [DecidableEq s]
  (pN : (Fin (n + 1) → ℤ) →+ (Fin (n + 1) → ZMod N))
  (γ : Fin (n + 1) → Matrix s s ℂ) (w : Fin (n + 2) → ℝ) (ρ μ b : ℝ)

/-- The log-norm determinant on the momentum torus, with real lift `p ↦ log ‖det T(2πp)‖`. -/
def cellLogNormDet : UnitAddTorus (Fin (n + 1)) → ℝ :=
  descend fun p ↦ Real.log ‖(cellOperator pN γ w ρ μ b (fun j ↦ (2 * π * p j : ℝ))).det‖

/-- Integer shifts of the normalized momentum preserve the log-norm determinant. -/
theorem log_norm_det_cellOperator_add_int
    (hp : ∀ ν, pN (Pi.single ν 1) = Pi.single ν 1)
    (p : Fin (n + 1) → ℝ) (k : Fin (n + 1) → ℤ) :
    Real.log ‖(cellOperator pN γ w ρ μ b
      (fun j ↦ (2 * π * (p j + k j) : ℝ))).det‖ =
      Real.log ‖(cellOperator pN γ w ρ μ b (fun j ↦ (2 * π * p j : ℝ))).det‖ := by
  have heq : (fun j ↦ ((2 * π * (p j + k j) : ℝ) : ℂ)) =
      (fun j ↦ ((2 * π * p j : ℝ) : ℂ)) + fun j ↦ 2 * π * (k j : ℂ) := by
    funext j
    simp only [Pi.add_apply]
    push_cast
    ring
  rw [heq, det_cellOperator_add_two_pi_mul pN hp]

theorem cellLogNormDet_coe (hp : ∀ ν, pN (Pi.single ν 1) = Pi.single ν 1)
    (p : Fin (n + 1) → ℝ) :
    cellLogNormDet pN γ w ρ μ b (fun j ↦ (p j : UnitAddCircle)) =
      Real.log ‖(cellOperator pN γ w ρ μ b (fun j ↦ (2 * π * p j : ℝ))).det‖ :=
  descend_coe (log_norm_det_cellOperator_add_int pN γ w ρ μ b hp) p

/-- Continuity of the torus log-norm determinant follows from real-momentum invertibility. -/
theorem continuous_cellLogNormDet
    (hp : ∀ ν, pN (Pi.single ν 1) = Pi.single ν 1)
    (hγ : ∀ ν, (γ ν).IsHermitian)
    (hγγ : ∀ ν ξ, γ ν * γ ξ + γ ξ * γ ν = if ν = ξ then 2 else 0)
    (hw : ∀ r, ∑ i, w i • bondDirection r i = 0) (hρ : 0 < ρ)
    (hw0 : ∀ i, 0 < w i) (hμ : 0 ≤ μ) (hb : 0 < b) :
    Continuous (cellLogNormDet pN γ w ρ μ b) := by
  obtain ⟨_, _, hu⟩ := exists_isUnit_cellOperator_and_l2_opNorm_inv_le
    (bl := b) (bu := b) hγ hγγ hw hρ hw0 hb
  apply continuous_descend (log_norm_det_cellOperator_add_int pN γ w ρ μ b hp)
  have hc := (continuous_cellOperator pN γ w ρ μ b).comp
    (show Continuous (fun p : Fin (n + 1) → ℝ ↦ fun j ↦ ((2 * π * p j : ℝ) : ℂ)) by fun_prop)
  exact hc.matrix_det.norm.log fun p ↦ norm_ne_zero_iff.mpr <|
    ((isUnit_iff_isUnit_det _).mp (hu N pN hp (fun j ↦ 2 * π * p j) μ b hμ le_rfl le_rfl).1).ne_zero

omit [NeZero N] in
/-- Full torus Fourier decay of the log-norm determinant, uniform in the fine-cell size. -/
theorem exists_norm_mFourierCoeff_cellLogNormDet_le
    {γ : Fin (n + 1) → Matrix s s ℂ} {w : Fin (n + 2) → ℝ} {ρ : ℝ}
    (hγ : ∀ ν, (γ ν).IsHermitian)
    (hγγ : ∀ ν ξ, γ ν * γ ξ + γ ξ * γ ν = if ν = ξ then 2 else 0)
    (hw : ∀ r, ∑ i, w i • bondDirection r i = 0) (hρ : 0 < ρ)
    (hw0 : ∀ i, 0 < w i) (hn : n ≤ 2) {bl bu : ℝ} (hbl : 0 < bl) (muMax : ℝ) :
    ∃ K > 0, ∃ g > 0, g ≤ 1 ∧ ∀ (N : ℕ) [NeZero N]
      (pN : (Fin (n + 1) → ℤ) →+ (Fin (n + 1) → ZMod N)),
      (∀ ν, pN (Pi.single ν 1) = Pi.single ν 1) → ∀ (μ b : ℝ),
      0 ≤ μ → μ ≤ muMax → bl ≤ b → b ≤ bu → ∀ (m : Fin (n + 1) → ℤ), m ≠ 0 →
      ‖mFourierCoeff (fun x ↦ (cellLogNormDet pN γ w ρ μ b x : ℂ)) m‖ ≤
        K / ‖m‖ ^ 4 * exp (-(g * ‖m‖)) := by
  obtain ⟨K, hK, g, hg, hg1, hbound⟩ :=
    exists_norm_fourierCoeffOn_log_norm_det_cellOperator_le (bu := bu)
      hγ hγγ hw hρ hw0 hn hbl muMax
  refine ⟨K, hK, g, hg, hg1, ?_⟩
  intro N _ pN hp μ b hμ hμ' hb hb' m hm
  have hc := Complex.continuous_ofReal.comp
    (continuous_cellLogNormDet pN γ w ρ μ b hp hγ hγγ hw hρ hw0 hμ (hbl.trans_le hb))
  obtain ⟨ν, hν⟩ : ∃ ν, ‖m‖ = |(m ν : ℝ)| := by
    obtain ⟨ν, -, hν⟩ := Finset.exists_max_image Finset.univ (fun i ↦ |(m i : ℝ)|)
      Finset.univ_nonempty
    refine ⟨ν, le_antisymm ((pi_norm_le_iff_of_nonneg (abs_nonneg _)).2 fun i ↦ ?_) ?_⟩
    · rw [Int.norm_eq_abs]
      exact hν i (Finset.mem_univ i)
    · simpa only [Int.norm_eq_abs] using norm_le_pi_norm m ν
  have hmν : m ν ≠ 0 := fun h ↦ by
    have := norm_pos_iff.mpr hm
    rw [hν, h, Int.cast_zero, abs_zero] at this
    exact lt_irrefl _ this
  rw [hν]
  apply norm_mFourierCoeff_le_of_fourierCoeffOn hc ν m
  intro y
  simp only [Function.comp_apply]
  obtain ⟨y, rfl⟩ : ∃ y' : Fin n → ℝ, (fun j ↦ (y' j : UnitAddCircle)) = y :=
    ⟨fun j ↦ (y j).out, funext fun j ↦ QuotientAddGroup.out_eq' (y j)⟩
  have heq (x : ℝ) : (Fin.insertNth ν (x : UnitAddCircle) fun j ↦ (y j : UnitAddCircle)) =
      fun j ↦ ((Fin.insertNth (α := fun _ ↦ ℝ) ν x y j : ℝ) : UnitAddCircle) := by
    ext j
    induction j using ν.succAboveCases <;> simp
  have hupdate (x : ℝ) : (fun j ↦ ((2 * π * Fin.insertNth (α := fun _ ↦ ℝ) ν x y j : ℝ) : ℂ)) =
      update (fun j ↦ ((2 * π * Fin.insertNth (α := fun _ ↦ ℝ) ν 0 y j : ℝ) : ℂ))
        ν (2 * π * x) := by
    funext j
    induction j using ν.succAboveCases <;> simp [Fin.succAbove_ne]
  conv_lhs =>
    arg 1
    arg 2
    ext x
    rw [heq, cellLogNormDet_coe pN γ w ρ μ b hp, hupdate]
  have hscale := fourierCoeffOn_comp_mul_left (by norm_num : (0 : ℝ) < 1)
    (by positivity : 0 < 2 * π)
    (fun x : ℝ ↦ (Real.log ‖(cellOperator pN γ w ρ μ b
      (update (fun j ↦ ((2 * π * Fin.insertNth (α := fun _ ↦ ℝ) ν 0 y j : ℝ) : ℂ))
        ν x)).det‖ : ℂ)) (m ν)
  simp only [mul_zero, mul_one] at hscale
  simp only [Complex.ofReal_mul, Complex.ofReal_ofNat] at hscale ⊢
  rw [hscale]
  simpa only [Complex.ofReal_mul, Complex.ofReal_ofNat] using
    hbound N pN hp (fun j ↦ 2 * π * Fin.insertNth (α := fun _ ↦ ℝ) ν 0 y j)
      μ b hμ hμ' hb hb' ν (m ν) hmν

omit [NeZero N] in
/-- The shifted-grid difference decays as `J^(d-4) exp (-g J)` in dimension `d ≤ 3`.
The constants are independent of both grid sizes and both shifts. -/
theorem exists_abs_sum_cellLogNormDet_sub_sum_le
    {γ : Fin (n + 1) → Matrix s s ℂ} {w : Fin (n + 2) → ℝ} {ρ : ℝ}
    (hγ : ∀ ν, (γ ν).IsHermitian)
    (hγγ : ∀ ν ξ, γ ν * γ ξ + γ ξ * γ ν = if ν = ξ then 2 else 0)
    (hw : ∀ r, ∑ i, w i • bondDirection r i = 0) (hρ : 0 < ρ)
    (hw0 : ∀ i, 0 < w i) (hn : n ≤ 2) {bl bu : ℝ} (hbl : 0 < bl) (muMax : ℝ) :
    ∃ K > 0, ∃ g > 0, g ≤ 1 ∧ ∀ (N J : ℕ) [NeZero N] [NeZero J]
      (pN : (Fin (n + 1) → ℤ) →+ (Fin (n + 1) → ZMod N)),
      (∀ ν, pN (Pi.single ν 1) = Pi.single ν 1) → ∀ (μ b : ℝ),
      0 ≤ μ → μ ≤ muMax → bl ≤ b → b ≤ bu → ∀ (θ θ' : UnitAddTorus (Fin (n + 1))),
      |∑ k : Fin (n + 1) → ZMod J, cellLogNormDet pN γ w ρ μ b (ZMod.toUnitAddTorus k + θ) -
        ∑ k : Fin (n + 1) → ZMod J, cellLogNormDet pN γ w ρ μ b (ZMod.toUnitAddTorus k + θ')| ≤
        2 * (∑' l : Fin (n + 1) → ℤ, ‖l‖ ^ (-4 : ℝ)) * K *
          (J : ℝ) ^ ((n + 1 : ℕ) - (4 : ℝ)) * exp (-(g * J)) := by
  obtain ⟨K, hK, g, hg, hg1, hbound⟩ := exists_norm_mFourierCoeff_cellLogNormDet_le
    (bu := bu) hγ hγγ hw hρ hw0 hn hbl muMax
  refine ⟨K, hK, g, hg, hg1, ?_⟩
  intro N J _ _ pN hp μ b hμ hμ' hb hb' θ θ'
  let G : C(UnitAddTorus (Fin (n + 1)), ℂ) := ⟨fun x ↦ (cellLogNormDet pN γ w ρ μ b x : ℂ),
    Complex.continuous_ofReal.comp
      (continuous_cellLogNormDet pN γ w ρ μ b hp hγ hγγ hw hρ hw0 hμ (hbl.trans_le hb))⟩
  have hp4 : (Fintype.card (Fin (n + 1)) : ℝ) < 4 := by
    simp only [Fintype.card_fin]
    exact_mod_cast (show n + 1 < 4 by omega)
  have hdec (m : Fin (n + 1) → ℤ) (hm : m ≠ 0) :
      ‖mFourierCoeff G m‖ ≤ K * ‖m‖ ^ (-4 : ℝ) * exp (-(g * ‖m‖)) := by
    simpa only [G, ContinuousMap.coe_mk, Real.rpow_neg (norm_nonneg m), Real.rpow_ofNat,
      div_eq_mul_inv] using
      hbound N pN hp μ b hμ hμ' hb hb' m hm
  have h := norm_sum_add_sub_sum_add_le (N := J) G hg.le hp4 hdec θ θ'
  simpa only [G, ContinuousMap.coe_mk, ← Complex.ofReal_sum, ← Complex.ofReal_sub,
    Complex.norm_real, Real.norm_eq_abs, Fintype.card_fin] using h

end AffineSignedPerm
