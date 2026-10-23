/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.PartitionDefect

/-!
# The finite-torus matter partition factor

This file instantiates the matter factor in VTM1 with the chamber determinant. The zero-flux
partition function is the Maxwell integral weighted by the twist-sensitive chamber determinant;
dividing it by the explicit photon partition function gives the matter factor. The file proves
that the zero-sector probability is exactly the ratio of the zero-sector and all-sector partition
functions, hence supplies the actual two-volume factorization consumed by `PartitionDefect`.

The definitions and identities correspond to VTM1 `eq:external-matter-factor` and
`eq:external-zero-factorization`, lines 423--435, and Proposition 4.1, lines 839--869.
-/

@[expose] public section

noncomputable section

open MeasureTheory CubicalCochain Real
open scoped ProbabilityTheory

namespace AbelianGauge

variable {s : Type*} [Fintype s] [DecidableEq s]

/-- The all-flux partition function of the cubic chamber law. -/
def chamberPartition (n : ℕ) [NeZero n] (q : ℝ) (σ : Fin 3 → Matrix s s ℂ)
    (weight : Fin 4 → ℝ) (rho M : ℝ) : ℝ :=
  (RandomField.shiftedPartition volume
    (fieldStrength
      (fun nu ↦ cubicProjHom (fun _ : Fin 3 ↦ n) (Pi.single nu 1))
        (2 * Real.pi / q) 1)
    (chamberWeight (cubicProjHom fun _ : Fin 3 ↦ n) σ weight rho M
      (cubicBackground (fun _ : Fin 3 ↦ n) 1)) 0).toReal

/-- The zero-flux partition function of the cubic chamber law. -/
def zeroFluxChamberPartition (n : ℕ) [NeZero n] (q : ℝ)
    (σ : Fin 3 → Matrix s s ℂ) (weight : Fin 4 → ℝ) (rho M : ℝ) : ℝ :=
  (RandomField.shiftedPartition volume
    (fieldStrength
      (fun nu ↦ cubicProjHom (fun _ : Fin 3 ↦ n) (Pi.single nu 1))
        (2 * Real.pi / q) 1)
    (fun x ↦ chamberWeight (cubicProjHom fun _ : Fin 3 ↦ n) σ weight rho M
      (cubicBackground (fun _ : Fin 3 ↦ n) 1) x *
        zeroFluxIndicator (fun _ : Fin 3 ↦ n) (2 * Real.pi / q) x) 0).toReal

/-- The chamber matter factor `z_{r,n}=Z_n^(0)/Z_n^ph`. -/
def matterPartition (n : ℕ) [NeZero n] (q : ℝ) (σ : Fin 3 → Matrix s s ℂ)
    (weight : Fin 4 → ℝ) (rho M : ℝ) : ℝ :=
  zeroFluxChamberPartition n q σ weight rho M / photonPartition n q

/-- The all-flux shifted partition is the integral used to normalize `chamberLaw`. -/
theorem chamberPartition_eq_integral (n : ℕ) [NeZero n] (q : ℝ)
    (σ : Fin 3 → Matrix s s ℂ) (weight : Fin 4 → ℝ) (rho M : ℝ) :
    chamberPartition n q σ weight rho M =
      ∫ c : Configuration
          (fun nu ↦ cubicProjHom (fun _ : Fin 3 ↦ n) (Pi.single nu 1))
            (2 * Real.pi / q) 1,
        photonFermionWeight (cubicProjHom fun _ : Fin 3 ↦ n) σ weight rho M
          (cubicBackground (fun _ : Fin 3 ↦ n) 1) c := by
  exact toReal_shiftedPartition_photonFermion_zero
    (cubicProjHom fun _ : Fin 3 ↦ n) σ weight rho M
      (cubicBackground (fun _ : Fin 3 ↦ n) 1)

/-- The zero-flux partition is positive and finite for the nondegenerate chamber operator. -/
theorem zeroFluxChamberPartition_pos (n : ℕ) [NeZero n] {q : ℝ} (hq : 0 < q)
    {σ : Fin 3 → Matrix s s ℂ}
    (hσσ : ∀ mu nu, σ mu * σ nu + σ nu * σ mu = if mu = nu then 2 else 0)
    {weight : Fin 4 → ℝ} (hw : ∀ i, weight i ≠ 0) {rho : ℝ}
    (hrho : rho ^ 2 ≠ 1) (M : ℝ) :
    0 < zeroFluxChamberPartition n q σ weight rho M := by
  let Z0 := RandomField.shiftedPartition volume
    (fieldStrength
      (fun nu ↦ cubicProjHom (fun _ : Fin 3 ↦ n) (Pi.single nu 1))
        (2 * Real.pi / q) 1)
    (fun x ↦ chamberWeight (cubicProjHom fun _ : Fin 3 ↦ n) σ weight rho M
      (cubicBackground (fun _ : Fin 3 ↦ n) 1) x *
        zeroFluxIndicator (fun _ : Fin 3 ↦ n) (2 * Real.pi / q) x) 0
  have hr : 0 < 2 * Real.pi / q := div_pos (mul_pos two_pos Real.pi_pos) hq
  have h0 : Z0 ≠ 0 := shiftedPartition_zeroFlux_zero_ne_zero hσσ hw hrho M hr
  have htop : Z0 ≠ ⊤ := (shiftedPartition_zeroFlux_lt_top σ weight rho M hr 0).ne
  exact ENNReal.toReal_pos h0 htop

/-- The matter partition factor is positive. -/
theorem matterPartition_pos (n : ℕ) [NeZero n] {q : ℝ} (hq : 0 < q)
    {σ : Fin 3 → Matrix s s ℂ}
    (hσσ : ∀ mu nu, σ mu * σ nu + σ nu * σ mu = if mu = nu then 2 else 0)
    {weight : Fin 4 → ℝ} (hw : ∀ i, weight i ≠ 0) {rho : ℝ}
    (hrho : rho ^ 2 ≠ 1) (M : ℝ) :
    0 < matterPartition n q σ weight rho M := by
  exact div_pos (zeroFluxChamberPartition_pos n hq hσσ hw hrho M)
    (photonPartition_pos n hq)

/-- The zero-sector probability of the chamber law is the ratio of its zero-flux and full
partition functions. -/
theorem zeroFluxProbability_chamberLaw_eq_div (n : ℕ) [NeZero n]
    (q : ℝ) (σ : Fin 3 → Matrix s s ℂ) (weight : Fin 4 → ℝ)
    (rho M : ℝ) :
    zeroFluxProbability
        (chamberLaw (cubicProjHom fun _ : Fin 3 ↦ n) σ weight rho M
          (cubicBackground (fun _ : Fin 3 ↦ n) 1) (2 * Real.pi / q)) =
      zeroFluxChamberPartition n q σ weight rho M /
        chamberPartition n q σ weight rho M := by
  let F := fieldStrength
    (fun nu ↦ cubicProjHom (fun _ : Fin 3 ↦ n) (Pi.single nu 1))
      (2 * Real.pi / q) 1
  let W := chamberWeight (r := 2 * Real.pi / q)
    (cubicProjHom fun _ : Fin 3 ↦ n) σ weight rho M
      (cubicBackground (fun _ : Fin 3 ↦ n) 1)
  let Z := RandomField.shiftedPartition volume F W 0
  let Z0 := RandomField.shiftedPartition volume F
    (fun x ↦ W x * zeroFluxIndicator (fun _ : Fin 3 ↦ n) (2 * Real.pi / q) x) 0
  have hs := measurableSet_zeroFluxSet
    (m := fun _ : Fin 3 ↦ n) (r := 2 * Real.pi / q)
  set f := fun x ↦ ENNReal.ofReal
    (Real.exp (-(∑ b, F x b ^ 2) / 2) * W x / Z.toReal)
  have hlaw : chamberLaw (cubicProjHom fun _ : Fin 3 ↦ n) σ weight rho M
      (cubicBackground (fun _ : Fin 3 ↦ n) 1) (2 * Real.pi / q) =
      volume.withDensity f := chamberLaw_eq_withDensity _ _ _ _ _ _
  have hind : ∀ x, (zeroFluxSet (fun _ : Fin 3 ↦ n)
      (2 * Real.pi / q)).indicator f x =
      ENNReal.ofReal Z.toReal⁻¹ * ENNReal.ofReal
        (Real.exp (-(∑ b, F x b ^ 2) / 2) *
          (W x * zeroFluxIndicator (fun _ : Fin 3 ↦ n) (2 * Real.pi / q) x)) := by
    intro x
    by_cases hx : x ∈ zeroFluxSet (fun _ : Fin 3 ↦ n) (2 * Real.pi / q)
    · rw [Set.indicator_of_mem hx, zeroFluxIndicator_eq_indicator,
        Set.indicator_of_mem hx, Pi.one_apply, mul_one,
        ← ENNReal.ofReal_mul (inv_nonneg.2 ENNReal.toReal_nonneg)]
      change ENNReal.ofReal
        (Real.exp (-(∑ b, F x b ^ 2) / 2) * W x / Z.toReal) = _
      rw [div_eq_mul_inv, mul_comm Z.toReal⁻¹]
    · rw [Set.indicator_of_notMem hx, zeroFluxIndicator_eq_indicator,
        Set.indicator_of_notMem hx]
      simp
  have happly : chamberLaw (cubicProjHom fun _ : Fin 3 ↦ n) σ weight rho M
      (cubicBackground (fun _ : Fin 3 ↦ n) 1) (2 * Real.pi / q)
        (zeroFluxSet (fun _ : Fin 3 ↦ n) (2 * Real.pi / q)) =
      ENNReal.ofReal Z.toReal⁻¹ * Z0 := by
    rw [hlaw, withDensity_apply _ hs, ← lintegral_indicator hs]
    simp only [hind]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    congr 1
    refine lintegral_congr fun x ↦ ?_
    simp only [F, W, Pi.zero_apply, add_zero]
  rw [zeroFluxProbability, happly, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (inv_nonneg.2 ENNReal.toReal_nonneg)]
  change Z.toReal⁻¹ * Z0.toReal = Z0.toReal / Z.toReal
  rw [div_eq_mul_inv, mul_comm]

/-- The chamber partition has the actual photon--matter--zero-sector factorization. -/
theorem chamberPartition_eq_photon_mul_matter_div_zeroFluxProbability
    (n : ℕ) [NeZero n] {q : ℝ} (hq : 0 < q)
    {σ : Fin 3 → Matrix s s ℂ}
    (hσσ : ∀ mu nu, σ mu * σ nu + σ nu * σ mu = if mu = nu then 2 else 0)
    {weight : Fin 4 → ℝ} (hw : ∀ i, weight i ≠ 0) {rho : ℝ}
    (hrho : rho ^ 2 ≠ 1) (M : ℝ) :
    chamberPartition n q σ weight rho M =
      photonPartition n q * matterPartition n q σ weight rho M /
        zeroFluxProbability
          (chamberLaw (cubicProjHom fun _ : Fin 3 ↦ n) σ weight rho M
            (cubicBackground (fun _ : Fin 3 ↦ n) 1) (2 * Real.pi / q)) := by
  have hph := (photonPartition_pos n hq).ne'
  have hZ0 := (zeroFluxChamberPartition_pos n hq hσσ hw hrho M).ne'
  have hZ : 0 < chamberPartition n q σ weight rho M := by
    rw [chamberPartition_eq_integral]
    exact integral_photonFermionWeight_pos _ _ _ _ _ _
      (div_pos (mul_pos two_pos Real.pi_pos) hq) hσσ hw hrho
  rw [zeroFluxProbability_chamberLaw_eq_div n q, matterPartition]
  field_simp

end AbelianGauge
