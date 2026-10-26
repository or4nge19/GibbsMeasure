/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.Reconstruction
public import GibbsMeasure.Model.ChamberDirac.BlockScaling
public import GibbsMeasure.Model.ChamberDirac.BlockFieldNorm

/-!
# Scaling of the complex reconstruction field

The physical fine operator is the unscaled chamber operator divided by the mesh. Scaling the
penalty and mass by the mesh leaves the reconstruction field unchanged and scales the coarse
operator by the mesh. Consequently a fine inverse bound proportional to the inverse mesh gives
uniform component row bounds for the actual reconstruction maps.

Common scaling of the hopping weights, mass, and penalty multiplies the physical fine operator
by that scalar and leaves the mean field unchanged. These identities need no balance or inverse
hypothesis; field invariance requires only that the scalar be nonzero.
-/

@[expose] public section

noncomputable section

open Matrix Finset ChamberDirac
open scoped NNReal

namespace AffineSignedPerm

variable {n : ℕ} {X : Type*} [AddCommGroup X] [Fintype X] [DecidableEq X]
  {s B : Type*} [Fintype s] [DecidableEq s] [Fintype B] [DecidableEq B]
  (p : (Fin (n + 1) → ℤ) →+ X) (γ : Fin (n + 1) → Matrix s s ℂ)
  (w : Fin (n + 2) → ℝ) (ρ : ℝ) (β : X → B) (η b μ : ℝ)
  (z : CubicalCell X (Fin (n + 1)) 1 → ℂ) (ψ : X → ℂˣ)
  (hw : ∀ r, ∑ i, w i • bondDirection r i = 0)

omit [Fintype X] [Fintype s] in
/-- A common weight scaling multiplies every covariant difference by the same scalar. -/
theorem bondDifferenceC_smul_weights (c : ℝ) (i : Fin (n + 2)) :
    bondDifferenceC p γ (c • w) ρ z i = (c : ℂ) • bondDifferenceC p γ w ρ z i := by
  simp only [bondDifferenceC, bondHopping_smul_weights, smul_sub, smul_hoppingMatrix]
  congr 1
  congr 1
  funext x
  exact smul_comm _ _ _

/-- Common scaling of the weights, mass, and penalty scales the physical fine operator. -/
theorem blockedOperatorC_smul_weights_mass_penalty (c : ℝ) :
    blockedOperatorC p γ (c • w) ρ β η (c * b) (c * μ) z ψ =
      (c : ℂ) • blockedOperatorC p γ w ρ β η b μ z ψ := by
  simp only [blockedOperatorC, bondDifferenceC_smul_weights, ← Finset.smul_sum,
    Complex.ofReal_mul, mul_smul, smul_comm (η : ℂ)⁻¹ (c : ℂ), ← smul_add,
    terminalFineMaps_smul]

/-- The reconstruction field is invariant under nonzero common scaling of weights, mass,
and penalty, without any inverse or balance hypothesis. -/
theorem meanFieldC_smul_weights_mass_penalty (c : ℝ) (hc : c ≠ 0) :
    meanFieldC p γ (c • w) ρ β η (c * b) (c * μ) z ψ =
      meanFieldC p γ w ρ β η b μ z ψ := by
  simp only [meanFieldC, bondDifferenceC_smul_weights, ← Finset.smul_sum,
    Complex.ofReal_mul, mul_smul, smul_comm (η : ℂ)⁻¹ (c : ℂ), ← smul_add,
    terminalFieldMaps_smul _ _ _ _ _ hc]

include hw in
omit [Fintype X] [Fintype s] in
/-- Adding a mass to the balanced complex chamber operator adds that mass to its diagonal. -/
theorem chamberDiracC_eq_sum_bondDifferenceC_add_mass :
    chamberDiracC p γ w ρ (ρ / 2 * ∑ i, w i + μ) z =
      ∑ i, bondDifferenceC p γ w ρ z i + (μ : ℂ) • 1 := by
  rw [← chamberDiracC_eq_sum_bondDifferenceC p γ w ρ hw]
  simp only [chamberDiracC, Complex.ofReal_add, add_smul]
  abel

include hw in
/-- Multiplying the physical fine operator by the mesh scales its mass and penalty together. -/
theorem blockedOperatorC_eq_smul_terminalFineMaps (hη : η ≠ 0) :
    blockedOperatorC p γ w ρ β η b μ z ψ = (η : ℂ)⁻¹ •
      terminalFineMaps (chamberDiracC p γ w ρ (ρ / 2 * ∑ i, w i + η * μ) z)
        (blockAverageUnits (s := s) (fun v : X × SignedPerm (Fin (n + 1)) ↦ β v.1)
          (fun v ↦ ψ v.1))
        (blockLiftUnits (s := s) (fun v : X × SignedPerm (Fin (n + 1)) ↦ β v.1)
          (fun v ↦ ψ v.1)) (η * b) := by
  rw [blockedOperatorC, chamberDiracC_eq_sum_bondDifferenceC_add_mass p γ w ρ (η * μ) z hw]
  simp only [terminalFineMaps, smul_add, smul_smul, Complex.ofReal_mul,
    inv_mul_cancel_left₀ (Complex.ofReal_ne_zero.mpr hη)]

include hw in
/-- Multiplication by the mesh exactly normalizes the terminal inverse bound to the physical
inverse bound, for any block weight and complex connection. -/
theorem blockMajorantNorm_inv_blockedOperatorC (hη : 0 < η) (ω : B → B → ℝ≥0) :
    (blockMajorantNorm ω
      (fun a : (X × SignedPerm (Fin (n + 1))) × s ↦ β a.1.1)
      (fun a ↦ β a.1.1) (blockedOperatorC p γ w ρ β η b μ z ψ)⁻¹ : ℝ) =
    η * blockMajorantNorm ω
      (fun a : (X × SignedPerm (Fin (n + 1))) × s ↦ β a.1.1)
      (fun a ↦ β a.1.1)
      (terminalPropagatorMaps (chamberDiracC p γ w ρ (ρ / 2 * ∑ i, w i + η * μ) z)
        (blockAverageUnits (s := s) (fun v : X × SignedPerm (Fin (n + 1)) ↦ β v.1)
          (fun v ↦ ψ v.1))
        (blockLiftUnits (s := s) (fun v : X × SignedPerm (Fin (n + 1)) ↦ β v.1)
          (fun v ↦ ψ v.1)) (η * b)) := by
  rw [blockedOperatorC_eq_smul_terminalFineMaps p γ w ρ β η b μ z ψ hw hη.ne',
    Matrix.nonsing_inv_smul, inv_inv, blockMajorantNorm_smul, NNReal.coe_mul, coe_nnnorm,
    Complex.norm_real, Real.norm_of_nonneg hη.le]
  rfl

include hw in
/-- The actual mean field is the unscaled field with both mass and penalty multiplied by mesh. -/
theorem meanFieldC_eq_terminalFieldMaps (hη : η ≠ 0) :
    meanFieldC p γ w ρ β η b μ z ψ =
      terminalFieldMaps (chamberDiracC p γ w ρ (ρ / 2 * ∑ i, w i + η * μ) z)
        (blockAverageUnits (s := s) (fun v : X × SignedPerm (Fin (n + 1)) ↦ β v.1)
          (fun v ↦ ψ v.1))
        (blockLiftUnits (s := s) (fun v : X × SignedPerm (Fin (n + 1)) ↦ β v.1)
          (fun v ↦ ψ v.1)) (η * b) := by
  have h := terminalFieldMaps_smul
    (chamberDiracC p γ w ρ (ρ / 2 * ∑ i, w i + η * μ) z)
    (blockAverageUnits (s := s) (fun v : X × SignedPerm (Fin (n + 1)) ↦ β v.1)
      (fun v ↦ ψ v.1))
    (blockLiftUnits (s := s) (fun v : X × SignedPerm (Fin (n + 1)) ↦ β v.1)
      (fun v ↦ ψ v.1)) (η * b) η⁻¹ (inv_ne_zero hη)
  rw [chamberDiracC_eq_sum_bondDifferenceC_add_mass p γ w ρ (η * μ) z hw] at h ⊢
  simpa only [meanFieldC, smul_add, smul_smul, Complex.ofReal_inv, Complex.ofReal_mul,
    inv_mul_cancel_left₀ (Complex.ofReal_ne_zero.mpr hη), inv_mul_cancel_left₀ hη] using h

include hw in
/-- The actual coarse matrix is the unscaled coarse matrix divided by the mesh. -/
theorem smul_one_sub_smul_blockAverageUnits_mul_meanFieldC (hη : η ≠ 0) :
    (b : ℂ) • 1 - (b : ℂ) •
      (blockAverageUnits (s := s) (fun v : X × SignedPerm (Fin (n + 1)) ↦ β v.1)
        (fun v ↦ ψ v.1) * meanFieldC p γ w ρ β η b μ z ψ) =
      (η : ℂ)⁻¹ • terminalCoarseMaps
        (chamberDiracC p γ w ρ (ρ / 2 * ∑ i, w i + η * μ) z)
        (blockAverageUnits (s := s) (fun v : X × SignedPerm (Fin (n + 1)) ↦ β v.1)
          (fun v ↦ ψ v.1))
        (blockLiftUnits (s := s) (fun v : X × SignedPerm (Fin (n + 1)) ↦ β v.1)
          (fun v ↦ ψ v.1)) (η * b) := by
  rw [meanFieldC_eq_terminalFieldMaps p γ w ρ β η b μ z ψ hw hη, terminalCoarseMaps]
  simp only [smul_sub, smul_smul, Complex.ofReal_mul,
    inv_mul_cancel_left₀ (Complex.ofReal_ne_zero.mpr hη)]

variable {η b} (hη : 0 < η) (hb : 0 ≤ b) {c : ℝ} (hc : 0 ≤ c)
  {ω : B → B → ℝ≥0} (hw1 : ∀ y y', 1 ≤ ω y y') (hwd : ∀ y, ω y y ≤ 1)
  {S : ℝ≥0}
  (hS : blockMajorantNorm ω (fun a : (X × SignedPerm (Fin (n + 1))) × s ↦ β a.1.1)
    (fun a ↦ β a.1.1)
    (terminalPropagatorMaps (chamberDiracC p γ w ρ (ρ / 2 * ∑ i, w i + η * μ) z)
      (blockAverageUnits (s := s) (fun v : X × SignedPerm (Fin (n + 1)) ↦ β v.1)
        (fun v ↦ ψ v.1))
      (blockLiftUnits (s := s) (fun v : X × SignedPerm (Fin (n + 1)) ↦ β v.1)
        (fun v ↦ ψ v.1)) (η * b)) ≤ S)

include hw hη hb hc hw1 hwd hS

/-- The unscaled inverse estimate gives a row bound for the actual mean field. -/
theorem sum_norm_meanFieldC_le
    (hψ : ∀ x, ‖(((ψ x)⁻¹ : ℂˣ) : ℂ)‖ ≤ c)
    (a : (X × SignedPerm (Fin (n + 1))) × s) :
    ∑ j, ‖meanFieldC p γ w ρ β η b μ z ψ a j‖ ≤ b * (η * S) * c := by
  rw [meanFieldC_eq_terminalFieldMaps p γ w ρ β η b μ z ψ hw hη.ne']
  have h := sum_norm_terminalFieldMaps_blockAverageUnits_le
    (fun v : X × SignedPerm (Fin (n + 1)) ↦ β v.1) (fun v ↦ ψ v.1) _
    (mul_nonneg hη.le hb) hc hw1 hwd hS (fun v ↦ hψ v.1) a
  convert h using 1
  ring

/-- The physical coarse row bound depends on the mesh times the unscaled inverse bound. -/
theorem sum_norm_coarse_meanFieldC_le
    (hψ : ∀ x, ‖(ψ x : ℂ)‖ ≤ c) (hψ' : ∀ x, ‖(((ψ x)⁻¹ : ℂˣ) : ℂ)‖ ≤ c)
    (a : B × s) :
    ∑ j, ‖((b : ℂ) • (1 : Matrix (B × s) (B × s) ℂ) - (b : ℂ) •
      (blockAverageUnits (s := s) (fun v : X × SignedPerm (Fin (n + 1)) ↦ β v.1)
        (fun v ↦ ψ v.1) * meanFieldC p γ w ρ β η b μ z ψ)) a j‖ ≤
      b + b ^ 2 * (η * S) * c ^ 2 := by
  rw [smul_one_sub_smul_blockAverageUnits_mul_meanFieldC p γ w ρ β η b μ z ψ hw hη.ne']
  simp only [Matrix.smul_apply, norm_smul, norm_inv, Complex.norm_real,
    Real.norm_of_nonneg hη.le, ← mul_sum]
  have h := sum_norm_terminalCoarseMaps_blockAverageUnits_le
    (fun v : X × SignedPerm (Fin (n + 1)) ↦ β v.1) (fun v ↦ ψ v.1) _
    (mul_nonneg hη.le hb) hc hw1 hwd hS (fun v ↦ hψ v.1) (fun v ↦ hψ' v.1) a
  calc
    _ ≤ η⁻¹ * (η * b + (η * b) ^ 2 * S * c ^ 2) :=
      mul_le_mul_of_nonneg_left h (inv_nonneg.mpr hη.le)
    _ = _ := by field_simp

end AffineSignedPerm
