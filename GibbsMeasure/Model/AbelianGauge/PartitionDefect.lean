/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.ZeroFluxGaussianDomination
public import GibbsMeasure.Model.AbelianGauge.ZeroFluxDeterminant
public import GibbsMeasure.Model.AbelianGauge.FluxSectorGaussian
public import GibbsMeasure.Model.AbelianGauge.Renormalization.Pressure

/-!
# Photon, matter, and flux contributions to a two-volume defect

This file owns the model bridge in VTM1 Proposition 4.1
(`prop:transfer-flux-defect`, lines 839--869). It names the photon normalization supplied by the
zero-flux unfolding, the probability of the zero-flux sector, and the three terms in the defect.
It proves the exact split, the photon estimate obtained from the reduced-Laplacian comparison,
and the flux estimate obtained from a tail bound for the nonzero sectors.
-/

@[expose] public section

noncomputable section

open MeasureTheory CubicalCochain Real

namespace AbelianGauge

/-- The logarithm `ℒ(n)` of the reduced scalar-Laplacian determinant on the cubic torus. -/
def cubicScalarLaplacianLog (n : ℕ) [NeZero n] : ℝ :=
  Real.log (scalarReducedDet
    (fun μ : Fin 3 ↦ (Pi.single μ 1 : Fin 3 → ZMod n)))

/-- The zero-flux photon normalization
`r_q^(n³+2) (2π)^(n³-1) exp(-ℒ(n)/2)` of VTM1
`eq:external-photon-factor`, lines 429--435. -/
def photonPartition (n : ℕ) [NeZero n] (q : ℝ) : ℝ :=
  (2 * Real.pi / q) ^ (n ^ 3 + 2) * (2 * Real.pi) ^ (n ^ 3 - 1) *
    Real.exp (-cubicScalarLaplacianLog n / 2)

/-- The probability of the zero-flux sector of a measure on chamber configurations. The set is
the pullback of `fluxSector = 0` along `configurationCongr`. -/
def zeroFluxProbability {m : Fin 3 → ℕ} [∀ i, NeZero (m i)] {r : ℝ}
    (μ : Measure (Configuration (fun ν ↦ cubicProjHom m (Pi.single ν 1)) r 1)) : ℝ :=
  (μ (zeroFluxSet m r)).toReal

/-- The zero-flux set is the sector set at the zero integer flux. -/
theorem fluxSectorSet_zero (n : ℕ) [NeZero n] (r : ℝ) :
    fluxSectorSet n r 0 = zeroFluxSet (fun _ : Fin 3 ↦ n) r :=
  rfl

/-- The sector probability at zero is the zero-flux probability used in the defect. -/
theorem fluxSectorProbability_zero (n : ℕ) [NeZero n] (r : ℝ)
    (μ : Measure (Configuration
      (fun ν ↦ cubicProjHom (fun _ : Fin 3 ↦ n) (Pi.single ν 1)) r 1)) :
    fluxSectorProbability n r μ 0 = zeroFluxProbability μ := by
  rw [fluxSectorProbability, zeroFluxProbability, fluxSectorSet_zero]

/-- The two-volume logarithmic defect `j³ log Z_n - log Z_{jn}`. -/
def partitionDefect (j : ℕ) (Zn Zjn : ℝ) : ℝ :=
  (j : ℝ) ^ 3 * Real.log Zn - Real.log Zjn

/-- The photon contribution to a two-volume defect. -/
def photonDefect (j : ℕ) (Zphn Zphjn : ℝ) : ℝ :=
  (j : ℝ) ^ 3 * Real.log Zphn - Real.log Zphjn

/-- The matter contribution to a two-volume defect. -/
def matterDefect (j : ℕ) (zn zjn : ℝ) : ℝ :=
  (j : ℝ) ^ 3 * Real.log zn - Real.log zjn

/-- The flux contribution to a two-volume defect. -/
def fluxDefect (j : ℕ) (Pn Pjn : ℝ) : ℝ :=
  -(j : ℝ) ^ 3 * Real.log Pn + Real.log Pjn

/-- **Exact photon--matter--flux split** (VTM1 `eq:transfer-defect-split`, lines 852--862).
The two factorizations are the zero-flux identities
`Z = Zᵖʰ z_r / P(0)`. -/
theorem partitionDefect_eq_add_of_zeroFlux_factorization {j : ℕ}
    {Zn Zjn Zphn Zphjn zn zjn Pn Pjn : ℝ}
    (hZphn : Zphn ≠ 0) (hZphjn : Zphjn ≠ 0) (hzn : zn ≠ 0)
    (hzjn : zjn ≠ 0) (hPn : Pn ≠ 0) (hPjn : Pjn ≠ 0)
    (hZn : Zn = Zphn * zn / Pn) (hZjn : Zjn = Zphjn * zjn / Pjn) :
    partitionDefect j Zn Zjn =
      photonDefect j Zphn Zphjn + matterDefect j zn zjn + fluxDefect j Pn Pjn := by
  rw [partitionDefect, photonDefect, matterDefect, fluxDefect, hZn, hZjn,
    Real.log_div (mul_ne_zero hZphn hzn) hPn,
    Real.log_div (mul_ne_zero hZphjn hzjn) hPjn,
    Real.log_mul hZphn hzn, Real.log_mul hZphjn hzjn]
  ring

/-- The photon normalization is positive for positive charge. -/
theorem photonPartition_pos (n : ℕ) [NeZero n] {q : ℝ} (hq : 0 < q) :
    0 < photonPartition n q := by
  unfold photonPartition
  positivity

/-- Logarithm of the zero-flux photon normalization (VTM1
`eq:external-photon-factor`, lines 429--435). -/
theorem log_photonPartition (n : ℕ) [NeZero n] {q : ℝ} (hq : 0 < q) :
    Real.log (photonPartition n q) =
      (n ^ 3 + 2 : ℕ) * Real.log (2 * Real.pi / q) +
        (n ^ 3 - 1 : ℕ) * Real.log (2 * Real.pi) -
          cubicScalarLaplacianLog n / 2 := by
  have hr : 2 * Real.pi / q ≠ 0 := by positivity
  have hpi : 2 * Real.pi ≠ 0 := by positivity
  rw [photonPartition, Real.log_mul (mul_ne_zero (pow_ne_zero _ hr)
      (pow_ne_zero _ hpi)) (Real.exp_ne_zero _),
    Real.log_mul (pow_ne_zero _ hr) (pow_ne_zero _ hpi),
    Real.log_pow, Real.log_pow, Real.log_exp]
  ring

/-- The exact photon contribution in VTM1 `eq:transfer-defect-split`, lines 858--862. -/
theorem photonDefect_eq (n j : ℕ) [NeZero n] [NeZero j] {q : ℝ} (hq : 0 < q) :
    photonDefect j (photonPartition n q) (photonPartition (j * n) q) =
      ((j : ℝ) ^ 3 - 1) * Real.log (2 * Real.pi / q ^ 2) +
        (cubicScalarLaplacianLog (j * n) -
          (j : ℝ) ^ 3 * cubicScalarLaplacianLog n) / 2 := by
  rw [photonDefect, log_photonPartition n hq, log_photonPartition (j * n) hq]
  have hq0 : q ≠ 0 := hq.ne'
  have hpi : 2 * Real.pi ≠ 0 := by positivity
  rw [Real.log_div (mul_ne_zero two_ne_zero Real.pi_ne_zero) (pow_ne_zero 2 hq0),
    Real.log_pow, Real.log_div (mul_ne_zero two_ne_zero Real.pi_ne_zero) hq0]
  have hn : 1 ≤ n ^ 3 := Nat.one_le_iff_ne_zero.mpr (pow_ne_zero 3 (NeZero.ne n))
  have hjn : 1 ≤ (j * n) ^ 3 :=
    Nat.one_le_iff_ne_zero.mpr (pow_ne_zero 3 (mul_ne_zero (NeZero.ne j) (NeZero.ne n)))
  have hnAdd : ((n ^ 3 + 2 : ℕ) : ℝ) = (n : ℝ) ^ 3 + 2 := by norm_num
  have hnSub : ((n ^ 3 - 1 : ℕ) : ℝ) = (n : ℝ) ^ 3 - 1 := by
    rw [Nat.cast_sub hn]
    norm_num
  have hjnAdd : ((((j * n) ^ 3 + 2 : ℕ) : ℝ)) = ((j : ℝ) * n) ^ 3 + 2 := by
    norm_num
  have hjnSub : ((((j * n) ^ 3 - 1 : ℕ) : ℝ)) = ((j : ℝ) * n) ^ 3 - 1 := by
    rw [Nat.cast_sub hjn]
    norm_num
  rw [hnAdd, hnSub, hjnAdd, hjnSub]
  ring

/-- **Photon defect estimate.** The reduced-determinant comparison is converted without loss
into VTM1 `eq:transfer-photon-defect`, lines 858--864. -/
theorem photonDefect_le {n j : ℕ} [NeZero n] [NeZero j] {q K : ℝ}
    (hq : 0 < q) (hlogdet :
      (cubicScalarLaplacianLog (j * n) -
        (j : ℝ) ^ 3 * cubicScalarLaplacianLog n) / 2 ≤
          -((j : ℝ) ^ 3 - 1) * Real.log n + K) :
    photonDefect j (photonPartition n q) (photonPartition (j * n) q) ≤
      ((j : ℝ) ^ 3 - 1) * Real.log (2 * Real.pi / (q ^ 2 * n)) + K := by
  rw [photonDefect_eq n j hq]
  have hn : (0 : ℝ) < n := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne n))
  have hq0 : q ^ 2 ≠ 0 := pow_ne_zero 2 hq.ne'
  have hn0 : (n : ℝ) ≠ 0 := hn.ne'
  rw [Real.log_div (mul_ne_zero two_ne_zero Real.pi_ne_zero) (mul_ne_zero hq0 hn0),
    Real.log_mul hq0 hn0,
    Real.log_div (mul_ne_zero two_ne_zero Real.pi_ne_zero) hq0]
  nlinarith

/-- **Flux defect estimate** (VTM1 `eq:transfer-flux-defect`, lines 865--868). If the
zero-sector probability is at least `1 - tail` and the larger-volume zero-sector probability is
at most one, its contribution is at most `-j³ log (1-tail)`. -/
theorem fluxDefect_le {j : ℕ} {Pn Pjn tail : ℝ} (htail : tail < 1)
    (hPn : 1 - tail ≤ Pn) (hPjn : Pjn ≤ 1) (hPjn0 : 0 < Pjn) :
    fluxDefect j Pn Pjn ≤ -(j : ℝ) ^ 3 * Real.log (1 - tail) := by
  have hone : 0 < 1 - tail := sub_pos.mpr htail
  have hPn0 : 0 < Pn := hone.trans_le hPn
  have hlogn : Real.log (1 - tail) ≤ Real.log Pn := Real.strictMonoOn_log.monotoneOn
    (Set.mem_Ioi.2 hone) (Set.mem_Ioi.2 hPn0) hPn
  have hlogjn : Real.log Pjn ≤ 0 := by
    simpa using Real.log_nonpos hPjn0.le hPjn
  rw [fluxDefect]
  have hj : 0 ≤ (j : ℝ) ^ 3 := by positivity
  nlinarith

/-- Combining the exact split with the photon, matter, and flux estimates. -/
theorem partitionDefect_le {j : ℕ} {Zn Zjn Zphn Zphjn zn zjn Pn Pjn : ℝ}
    {photonBound matterBound tail : ℝ}
    (hZphn : Zphn ≠ 0) (hZphjn : Zphjn ≠ 0) (hzn : zn ≠ 0)
    (hzjn : zjn ≠ 0) (hPn0 : Pn ≠ 0) (hPjn0 : 0 < Pjn)
    (hZn : Zn = Zphn * zn / Pn) (hZjn : Zjn = Zphjn * zjn / Pjn)
    (hphoton : photonDefect j Zphn Zphjn ≤ photonBound)
    (hmatter : matterDefect j zn zjn ≤ matterBound) (htail : tail < 1)
    (hPn : 1 - tail ≤ Pn) (hPjn : Pjn ≤ 1) :
    partitionDefect j Zn Zjn ≤
      photonBound + matterBound - (j : ℝ) ^ 3 * Real.log (1 - tail) := by
  rw [partitionDefect_eq_add_of_zeroFlux_factorization hZphn hZphjn hzn hzjn hPn0
    hPjn0.ne' hZn hZjn]
  have hflux := fluxDefect_le (j := j) htail hPn hPjn hPjn0
  linarith

end AbelianGauge
