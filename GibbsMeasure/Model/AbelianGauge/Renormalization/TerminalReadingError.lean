/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberInputDensityConstantMode
public import GibbsMeasure.Model.AbelianGauge.Renormalization.TerminalReadingCalibrationStop

/-!
# The constant-mode reading error from the terminal interaction norm

The weighted norm estimate of Step 9 of QED3_supplement.tex l.4596–4600 gives
`|z - d| ≤ δ`, with exactly `δ = 4 C₀² K_pol M⁻³ e^(3/4-8ε)` (l.4603–4609).
The interaction norm is an explicit premise of this pointwise implication; the actual
tuned norm is supplied by `ChamberTunedInteractionConstant`.
-/

@[expose] public section

noncomputable section

open Matrix Finset ExteriorAlgebra LatticeGauge LatticeGauge.Abelian AffineSignedPerm ZMod

namespace AbelianGauge

open Extraction Polymer

/-- Cancellation of the unit-volume factor, two generator weights and the cube count
in the quadratic error. The scalar `K` is the polymer-count constant. -/
theorem terminalReadingError_eq {q C₀ M n ℓ K ε : ℝ} (hq : 0 < q) (hC : 0 < C₀)
    (hM : 0 < M) (hn : 0 < n) (hℓ : ℓ = M * n) :
    (ℓ ^ 3)⁻¹ * ((C₀⁻¹ * q ^ (-1 / 4 + ε)) ^ 2)⁻¹ *
        (4 * q ^ (1 / 4 - 6 * ε) * (K * n ^ 3)) =
      4 * C₀ ^ 2 * K * M⁻¹ ^ 3 * q ^ (3 / 4 - 8 * ε) := by
  have hp2 : (q ^ (-1 / 4 + ε)) ^ 2 = q ^ (-1 / 2 + 2 * ε) := by
    rw [← Real.rpow_natCast (q ^ (-1 / 4 + ε)) 2, ← Real.rpow_mul hq.le]
    congr 1
    ring
  have hp : (q ^ (-1 / 4 + ε))⁻¹ ^ 2 * q ^ (1 / 4 - 6 * ε) =
      q ^ (3 / 4 - 8 * ε) := by
    rw [inv_pow, hp2, ← Real.rpow_neg hq.le, ← Real.rpow_add hq]
    congr 1
    ring
  calc (ℓ ^ 3)⁻¹ * ((C₀⁻¹ * q ^ (-1 / 4 + ε)) ^ 2)⁻¹ *
        (4 * q ^ (1 / 4 - 6 * ε) * (K * n ^ 3))
      = (4 * C₀ ^ 2 * K * M⁻¹ ^ 3) *
          ((q ^ (-1 / 4 + ε))⁻¹ ^ 2 * q ^ (1 / 4 - 6 * ε)) := by
            rw [hℓ]
            field_simp [hC.ne', hM.ne', hn.ne',
              (Real.rpow_pos_of_pos hq (-1 / 4 + ε)).ne']
    _ = _ := by rw [hp]

/-- Pointwise Step 9 at the input density. The weighted interaction estimate is the
premise `hI`; the constant mode, reference invertibility, eigenvalue and normalization
are discharged. This implication alone does not assert the tuned mass bound. -/
theorem norm_quadraticReading_chamberInputDensity_pi_sub_le_terminalError (L : ℕ) [NeZero L]
    {ρ : ℝ} (hρ : 0 ≤ ρ) (hL : 1 < L) {k : ℕ} (hk : 1 ≤ k) (N M K' : ℕ)
    [NeZero N] [NeZero M] [NeZero K'] (hN : M * K' = N) {T : ℕ} [NeZero T]
    (hT : T = L ^ k * N) (sc : ℕ)
    [LinearOrder ((Fin 3 → ZMod N) × (Fin 2 ⊕ Fin 2))]
    [LinearOrder (ActivityLeg T sc (Fin 2 ⊕ Fin 2))] {Cb : Type*} [Fintype Cb] [DecidableEq Cb]
    (cube : ChamberSite T → Cb) {q C₀ : ℝ} (hq : 0 < q) (hC : 0 < C₀) (α ε : ℝ) (εv m' : ℂ)
    (Pol : Finset (Finset Cb))
    (𝔓 : Finset Cb → (LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℂ) → ℂ)
    (𝓔 : Finset Cb → (LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℂ) →
        ExteriorAlgebra ℂ (ActivityLeg T sc (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 → ℂ))
    (h𝓔 : ∀ X ζ, 𝓔 X ζ ∈ CliffordAlgebra.even (0 : QuadraticForm ℂ _)) {m : ℝ} (hm : 0 < m)
    (u : Fin 2 ⊕ Fin 2 → ℂ) (hu : ∑ σ, ‖u σ‖ ^ 2 = 1)
    (hI : weightedCoeffNorm
      (Pi.basisFun ℂ (((Fin 3 → ZMod N) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2))
      (fun _ ↦ C₀⁻¹ * q ^ (-1 / 4 + ε))
      (chamberStepInteraction ρ ((L : ℝ) ^ k * m) L k N sc hT cube q α (fun _ ↦ Real.pi / q)
        m' Pol 𝓔 (chamberPhotonField L k N hT (fun _ ↦ Real.pi / (q * N))) 0) ≤
      4 * q ^ (1 / 4 - 6 * ε) * (count₀ * (K' : ℝ) ^ 3)) :
    ‖quadraticReading ((N : ℝ) ^ (-(3 / 2 : ℝ)) • towerConstantMode N (fun _ ↦ Real.pi) u)
        (WeightedEven.val _ 1 (chamberInputDensity ρ ((L : ℝ) ^ k * m) L k N sc hT cube q α
          (fun _ ↦ Real.pi / q) εv m' Pol 𝔓 𝓔 h𝓔 (fun _ ↦ Real.pi / (q * N)) 0)) -
        (((blockPenaltyCoeff L k)⁻¹ + ((L : ℝ) ^ k * m)⁻¹)⁻¹ : ℝ)‖ ≤
      4 * C₀ ^ 2 * count₀ * ((M : ℝ)⁻¹) ^ 3 * q ^ (3 / 4 - 8 * ε) := by
  have ha : 0 < C₀⁻¹ * q ^ (-1 / 4 + ε) := mul_pos (inv_pos.2 hC)
    (Real.rpow_pos_of_pos hq _)
  have H := norm_quadraticReading_chamberInputDensity_pi_sub_le L hρ hL hk N hT sc cube hq.ne'
    α εv m' Pol 𝔓 𝓔 h𝓔 hm u hu ha
  have H' := H.trans (mul_le_mul_of_nonneg_left hI (by positivity))
  exact H'.trans_eq (terminalReadingError_eq hq hC (Nat.cast_pos.2 (NeZero.pos M))
    (Nat.cast_pos.2 (NeZero.pos K')) (by exact_mod_cast hN.symm))

end AbelianGauge

/-! ### Axiom guards -/

/-- info:
'AbelianGauge.terminalReadingError_eq'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.terminalReadingError_eq

/-- info:
'AbelianGauge.norm_quadraticReading_chamberInputDensity_pi_sub_le_terminalError'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.norm_quadraticReading_chamberInputDensity_pi_sub_le_terminalError
