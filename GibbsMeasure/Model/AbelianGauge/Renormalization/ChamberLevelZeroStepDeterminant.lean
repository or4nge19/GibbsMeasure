/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberLevelZeroStepIntegration

/-!
# The determinant normalization of the step at level zero

Route step A6 of `thm:rgnl-current-step` at `k = 0` (QED3.tex 31a47c5
prop:rg-step-determinant-normalization l.10514–10548 at `k = 0`, used at l.10872–10875), a NEW
statement and not the `k ≥ 1` one with its restriction dropped: at level zero the fine operator
is `D_0(B) = D_B + μ` on the `192 n_0` chamber modes and `δZ_0 = det K_0 = det F_0` (l.10265–10271);
"the incoming determinant at `k = 0` has size `192 n_0`; the exponent of `b_L` is the outgoing
dimension `4 n_1`, as in every other step" (l.10538–10540).

* `AbelianGauge.det_coarseOperatorC_levelZero_eq_div`: where `F_0(B)` is invertible,
  `det D_1(B) = det D_0(B) / det F_0(B)` (eq:rg-step-determinant-normalization at `b = 1`;
  Sylvester `ChamberDirac.det_terminalCoarseMaps` with `D_1^0 = L⁻¹ D_1`).
* `AbelianGauge.det_coarseOperatorC_levelZero_step_eq_div`: the same with `D_1` the operator of
  the OUTPUT density at the composite connection of the step (charge `L^{1/2} q`, character
  `L^{-1/2} α_χ`, every `A'` and `𝒞'`).
* `AbelianGauge.inv_det_levelZero_seam_eq` (eq:rg-step-zero-normalization at `k = 0`, `c_0 = 1`):
  `(det D_0(A_χ))⁻¹ = (det D_1(A'_χ) det F_0(A_χ))⁻¹`, `D_0(A_χ)` the normalising operator of the
  level-zero density (`berezin_val_chamberLevelZeroDensity`) and `D_1(A'_χ)` that of the output
  density, where `F_0(A_χ)` is invertible.
* `AbelianGauge.inv_det_levelZero_chamberSeamField_eq`: the same CLOSED at the printed data,
  `ρ > 0`, `μ > 0` ("At the zero connection all denominators are nonzero by
  prop:rg-step-real-inverses", l.10545–10547, l.10297–10302), every charge and real character,
  no charge ceiling.

## References

* QED3.tex 31a47c5: prop:rg-step-determinant-normalization l.10514–10548;
  prop:rg-step-real-inverses l.10297–10302; l.10872–10875; l.12862–12865.
-/

@[expose] public section

noncomputable section

open Finset Matrix

namespace AbelianGauge

open LatticeGauge LatticeGauge.Abelian AffineSignedPerm Extraction

section LevelZero

variable (L : ℕ) [NeZero L] (N : ℕ) [NeZero N] {s : Type*} [DecidableEq s] [Fintype s]

/-- **A6 at level zero: the determinant normalization at a connection** (QED3.tex 31a47c5
eq:rg-step-determinant-normalization l.10516–10520 at `k = 0` and `b = 1`, its proof
l.10528–10548): on the level-zero torus `T = L^0 (L N)`, at every connection `B` where
`F_0(B) = D_0(B) + b_L 𝒜_0♯ 𝒜_0` is invertible (the domain l.10341–10345),
`det D_1(B) = det D_0(B) / det F_0(B)`, `D_0(B) = D_B + μ` on the chamber modes and `D_1` the
level-one coarse operator of the same connection: Sylvester
(`ChamberDirac.det_terminalCoarseMaps`, the exponent of `b_L` is the outgoing dimension) with
`D_1^0 = L⁻¹ D_1` (`terminalCoarseMaps_levelZero_eq_smul_coarseOperatorC`) and `L b_L = 1`. The
`k ≥ 1` twin `det_coarseOperatorC_succ_eq_div` has `det K_k` and needs `F_∞` invertible. -/
theorem det_coarseOperatorC_levelZero_eq_div {T : ℕ} [NeZero T] (hL : 1 < L) (h₀ : T = L * N)
    (hT : T = L ^ 0 * (L * N)) (h : T = L ^ (0 + 1) * N) (γ : Fin 3 → Matrix s s ℂ)
    (w : Fin 4 → ℝ) (ρ μ q : ℝ) (B : LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℂ)
    (hF : IsUnit (ChamberDirac.terminalFineMaps
      (∑ i, bondDifferenceC (n := 2) (ZMod.torusCast T) γ w ρ (linkPhaseC q B) i + (μ : ℂ) • 1)
      (blockAverageUnits (s := s) (fun v : ChamberSite T ↦ torusBlockIndex L N (siteCast h₀ v.1))
        fun v ↦ chamberBlockPhase L 0 N q B (siteCast h₀ v.1))
      (blockLiftUnits (s := s) (fun v : ChamberSite T ↦ torusBlockIndex L N (siteCast h₀ v.1))
        fun v ↦ chamberBlockPhase L 0 N q B (siteCast h₀ v.1))
      (1 / (L : ℝ))).det) :
    (coarseOperatorC (n := 2) (ZMod.torusCast T) γ w ρ
        (fun x ↦ torusBlockIndex (L ^ (0 + 1)) N (siteCast h x)) ((L ^ (0 + 1) : ℕ) : ℝ)⁻¹
        (blockPenaltyCoeff L (0 + 1)) (L * μ) (linkPhaseC q B)
        (chamberSitePhase L (0 + 1) q B)).det =
      (∑ i, bondDifferenceC (n := 2) (ZMod.torusCast T) γ w ρ (linkPhaseC q B) i +
          (μ : ℂ) • 1).det /
        (ChamberDirac.terminalFineMaps
          (∑ i, bondDifferenceC (n := 2) (ZMod.torusCast T) γ w ρ (linkPhaseC q B) i +
            (μ : ℂ) • 1)
          (blockAverageUnits (s := s)
            (fun v : ChamberSite T ↦ torusBlockIndex L N (siteCast h₀ v.1))
            fun v ↦ chamberBlockPhase L 0 N q B (siteCast h₀ v.1))
          (blockLiftUnits (s := s)
            (fun v : ChamberSite T ↦ torusBlockIndex L N (siteCast h₀ v.1))
            fun v ↦ chamberBlockPhase L 0 N q B (siteCast h₀ v.1))
          (1 / (L : ℝ))).det := by
  have hd := ChamberDirac.det_terminalCoarseMaps hF
  rw [terminalCoarseMaps_levelZero_eq_smul_coarseOperatorC L N hL h₀ hT h γ w ρ μ q B,
    Matrix.det_smul, mul_div_assoc,
    show (((1 / (L : ℝ) : ℝ)) : ℂ) = ((L : ℝ) : ℂ)⁻¹ by rw [one_div, Complex.ofReal_inv]] at hd
  exact mul_left_cancel₀ (pow_ne_zero _ (inv_ne_zero
    (Complex.ofReal_ne_zero.2 (Nat.cast_ne_zero.2 (NeZero.ne L))))) hd

/-- **A6 at level zero at the composite connection of the step** (QED3.tex 31a47c5
eq:rg-step-determinant-normalization l.10516–10520 at `k = 0`, `B' = H_1^ph A' + 𝒞' + A_{χ'}`,
`B = L^{1/2} H_1^ph A' + 𝒞'_L + A_χ`): the level-one coarse operator of the OUTPUT density on
`(ℤ/L L^0 N)³` (charge `L^{1/2} q`, character `L^{-1/2} α_χ`, mass `L μ`) has
`det D_1(B') = det D_0(B) / det F_0(B)` wherever `F_0(B)` is invertible (`coarseOperatorC_step`
at `k = 0`). The `k ≥ 1` twin `det_coarseOperatorC_step_eq_div` is at `A' = 0`. -/
theorem det_coarseOperatorC_levelZero_step_eq_div (hL : 1 < L)
    (hT' : L * L ^ 0 * N = L ^ (0 + 1) * N) (h₀ : L ^ 0 * (L * N) = L * N)
    (h : L ^ 0 * (L * N) = L ^ (0 + 1) * N) (e : L * L ^ 0 * N = L ^ 0 * (L * N))
    (γ : Fin 3 → Matrix s s ℂ) (w : Fin 4 → ℝ) (ρ μ q : ℝ)
    (αχ : Set.powersetCard (Fin 3) 1 → ℝ) (A' : LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ)
    (C' : LatticeLink (Fin 3 → ZMod (L * L ^ 0 * N)) (Fin 3) → ℂ)
    (hF : IsUnit (ChamberDirac.terminalFineMaps
      (∑ i, bondDifferenceC (n := 2) (ZMod.torusCast (L ^ 0 * (L * N))) γ w ρ
        (linkPhaseC q ((((L : ℝ) ^ (1 / 2 : ℝ) : ℝ) : ℂ) • chamberPhotonField L (0 + 1) N h A' +
          (connectionScale L (L ^ 0) N (C', 0)).1 + chamberSeamField (L ^ 0 * (L * N)) αχ)) i +
        (μ : ℂ) • 1)
      (blockAverageUnits (s := s)
        (fun v : ChamberSite (L ^ 0 * (L * N)) ↦ torusBlockIndex L N (siteCast h₀ v.1))
        fun v ↦ chamberBlockPhase L 0 N q ((((L : ℝ) ^ (1 / 2 : ℝ) : ℝ) : ℂ) •
          chamberPhotonField L (0 + 1) N h A' + (connectionScale L (L ^ 0) N (C', 0)).1 +
            chamberSeamField (L ^ 0 * (L * N)) αχ) (siteCast h₀ v.1))
      (blockLiftUnits (s := s)
        (fun v : ChamberSite (L ^ 0 * (L * N)) ↦ torusBlockIndex L N (siteCast h₀ v.1))
        fun v ↦ chamberBlockPhase L 0 N q ((((L : ℝ) ^ (1 / 2 : ℝ) : ℝ) : ℂ) •
          chamberPhotonField L (0 + 1) N h A' + (connectionScale L (L ^ 0) N (C', 0)).1 +
            chamberSeamField (L ^ 0 * (L * N)) αχ) (siteCast h₀ v.1))
      (1 / (L : ℝ))).det) :
    (coarseOperatorC (n := 2) (ZMod.torusCast (L * L ^ 0 * N)) γ w ρ
        (fun x ↦ torusBlockIndex (L ^ (0 + 1)) N (siteCast hT' x)) ((L ^ (0 + 1) : ℕ) : ℝ)⁻¹
        (blockPenaltyCoeff L (0 + 1)) (L * μ)
        (linkPhaseC ((L : ℝ) ^ (1 / 2 : ℝ) * q) (chamberPhotonField L (0 + 1) N hT' A' + C' +
          chamberSeamField (L * L ^ 0 * N) ((L : ℝ) ^ (-(1 / 2) : ℝ) • αχ)))
        (chamberSitePhase L (0 + 1) ((L : ℝ) ^ (1 / 2 : ℝ) * q)
          (chamberPhotonField L (0 + 1) N hT' A' + C' +
            chamberSeamField (L * L ^ 0 * N) ((L : ℝ) ^ (-(1 / 2) : ℝ) • αχ)))).det =
      (∑ i, bondDifferenceC (n := 2) (ZMod.torusCast (L ^ 0 * (L * N))) γ w ρ
          (linkPhaseC q ((((L : ℝ) ^ (1 / 2 : ℝ) : ℝ) : ℂ) • chamberPhotonField L (0 + 1) N h A' +
            (connectionScale L (L ^ 0) N (C', 0)).1 + chamberSeamField (L ^ 0 * (L * N)) αχ)) i +
          (μ : ℂ) • 1).det /
        (ChamberDirac.terminalFineMaps
          (∑ i, bondDifferenceC (n := 2) (ZMod.torusCast (L ^ 0 * (L * N))) γ w ρ
            (linkPhaseC q ((((L : ℝ) ^ (1 / 2 : ℝ) : ℝ) : ℂ) •
              chamberPhotonField L (0 + 1) N h A' + (connectionScale L (L ^ 0) N (C', 0)).1 +
                chamberSeamField (L ^ 0 * (L * N)) αχ)) i + (μ : ℂ) • 1)
          (blockAverageUnits (s := s)
            (fun v : ChamberSite (L ^ 0 * (L * N)) ↦ torusBlockIndex L N (siteCast h₀ v.1))
            fun v ↦ chamberBlockPhase L 0 N q ((((L : ℝ) ^ (1 / 2 : ℝ) : ℝ) : ℂ) •
              chamberPhotonField L (0 + 1) N h A' + (connectionScale L (L ^ 0) N (C', 0)).1 +
                chamberSeamField (L ^ 0 * (L * N)) αχ) (siteCast h₀ v.1))
          (blockLiftUnits (s := s)
            (fun v : ChamberSite (L ^ 0 * (L * N)) ↦ torusBlockIndex L N (siteCast h₀ v.1))
            fun v ↦ chamberBlockPhase L 0 N q ((((L : ℝ) ^ (1 / 2 : ℝ) : ℝ) : ℂ) •
              chamberPhotonField L (0 + 1) N h A' + (connectionScale L (L ^ 0) N (C', 0)).1 +
                chamberSeamField (L ^ 0 * (L * N)) αχ) (siteCast h₀ v.1))
          (1 / (L : ℝ))).det := by
  rw [coarseOperatorC_step L 0 N (0 + 1) hT' h e γ w ρ _ _ _ q αχ A' C']
  exact det_coarseOperatorC_levelZero_eq_div L N hL h₀ rfl h γ w ρ μ q _ hF

/-- **eq:rg-step-zero-normalization at level zero** (QED3.tex 31a47c5 l.10522–10525 at `k = 0`,
`c_0 = 1` since `b = 1`; used at l.10872–10875): where `F_0(A_χ)` is invertible,
`(det D_0(A_χ))⁻¹ = (det D_1(A'_χ) δZ_0(A_χ))⁻¹`, `D_0(A_χ)` the normalising operator of the
level-zero density (`berezin_val_chamberLevelZeroDensity`), `D_1(A'_χ)` that of the OUTPUT density
(torus `L L^0 N`, charge `L^{1/2} q`, character `L^{-1/2} α_χ`, mass `L μ`;
`coarseOperatorC_step_seam` at `k = 0`) and `δZ_0 = det F_0` (`K_0 = F_0`, l.10265–10271).
Closed at the printed data by `inv_det_levelZero_chamberSeamField_eq`. -/
theorem inv_det_levelZero_seam_eq (hL : 1 < L) (hT' : L * L ^ 0 * N = L ^ (0 + 1) * N)
    (h₀ : L ^ 0 * (L * N) = L * N) (h : L ^ 0 * (L * N) = L ^ (0 + 1) * N)
    (e : L * L ^ 0 * N = L ^ 0 * (L * N)) (γ : Fin 3 → Matrix s s ℂ) (w : Fin 4 → ℝ)
    (ρ μ q : ℝ) (αχ : Set.powersetCard (Fin 3) 1 → ℝ)
    (hF : IsUnit (ChamberDirac.terminalFineMaps
      (∑ i, bondDifferenceC (n := 2) (ZMod.torusCast (L ^ 0 * (L * N))) γ w ρ
        (linkPhaseC q (chamberSeamField (L ^ 0 * (L * N)) αχ)) i + (μ : ℂ) • 1)
      (blockAverageUnits (s := s)
        (fun v : ChamberSite (L ^ 0 * (L * N)) ↦ torusBlockIndex L N (siteCast h₀ v.1))
        fun v ↦ chamberBlockPhase L 0 N q (chamberSeamField (L ^ 0 * (L * N)) αχ)
          (siteCast h₀ v.1))
      (blockLiftUnits (s := s)
        (fun v : ChamberSite (L ^ 0 * (L * N)) ↦ torusBlockIndex L N (siteCast h₀ v.1))
        fun v ↦ chamberBlockPhase L 0 N q (chamberSeamField (L ^ 0 * (L * N)) αχ)
          (siteCast h₀ v.1))
      (1 / (L : ℝ))).det) :
    ((∑ i, bondDifferenceC (n := 2) (ZMod.torusCast (L ^ 0 * (L * N))) γ w ρ
        (linkPhaseC q (chamberSeamField (L ^ 0 * (L * N)) αχ)) i + (μ : ℂ) • 1).det)⁻¹ =
      ((coarseOperatorC (n := 2) (ZMod.torusCast (L * L ^ 0 * N)) γ w ρ
          (fun x ↦ torusBlockIndex (L ^ (0 + 1)) N (siteCast hT' x)) ((L ^ (0 + 1) : ℕ) : ℝ)⁻¹
          (blockPenaltyCoeff L (0 + 1)) (L * μ)
          (linkPhaseC ((L : ℝ) ^ (1 / 2 : ℝ) * q)
            (chamberSeamField (L * L ^ 0 * N) ((L : ℝ) ^ (-(1 / 2) : ℝ) • αχ)))
          (chamberSitePhase L (0 + 1) ((L : ℝ) ^ (1 / 2 : ℝ) * q)
            (chamberSeamField (L * L ^ 0 * N) ((L : ℝ) ^ (-(1 / 2) : ℝ) • αχ)))).det *
        (ChamberDirac.terminalFineMaps
          (∑ i, bondDifferenceC (n := 2) (ZMod.torusCast (L ^ 0 * (L * N))) γ w ρ
            (linkPhaseC q (chamberSeamField (L ^ 0 * (L * N)) αχ)) i + (μ : ℂ) • 1)
          (blockAverageUnits (s := s)
            (fun v : ChamberSite (L ^ 0 * (L * N)) ↦ torusBlockIndex L N (siteCast h₀ v.1))
            fun v ↦ chamberBlockPhase L 0 N q (chamberSeamField (L ^ 0 * (L * N)) αχ)
              (siteCast h₀ v.1))
          (blockLiftUnits (s := s)
            (fun v : ChamberSite (L ^ 0 * (L * N)) ↦ torusBlockIndex L N (siteCast h₀ v.1))
            fun v ↦ chamberBlockPhase L 0 N q (chamberSeamField (L ^ 0 * (L * N)) αχ)
              (siteCast h₀ v.1))
          (1 / (L : ℝ))).det)⁻¹ := by
  rw [coarseOperatorC_step_seam L 0 N (0 + 1) h e γ w ρ _ _ _ q αχ,
    det_coarseOperatorC_levelZero_eq_div L N hL h₀ rfl h γ w ρ μ q _ hF,
    div_mul_cancel₀ _ hF.ne_zero]

/-- **eq:rg-step-zero-normalization at level zero, CLOSED** (QED3.tex 31a47c5 l.10522–10525,
l.10872–10875; "At the zero connection all denominators are nonzero by
prop:rg-step-real-inverses", l.10545–10547, l.10297–10302): at the printed data
(`γ_μ = diag(σ_μ, -σ_μ)`, weights `(6, 6√2, 6√2, 6)`), for `ρ > 0`, `μ > 0`, every charge and
every real character, `(det D_0(A_χ))⁻¹ = (det D_1(A'_χ) δZ_0(A_χ))⁻¹` on the tori of the
level-zero step. No charge ceiling: the boundary character is a real connection.
GENERALISATION: every `μ > 0`, where the step assumes `0 < μ ≤ 1/L` (l.10553). -/
theorem inv_det_levelZero_chamberSeamField_eq (hL : 1 < L)
    (hT' : L * L ^ 0 * N = L ^ (0 + 1) * N) (h₀ : L ^ 0 * (L * N) = L * N)
    (h : L ^ 0 * (L * N) = L ^ (0 + 1) * N) (e : L * L ^ 0 * N = L ^ 0 * (L * N)) {ρ : ℝ}
    (hρ : 0 < ρ) {μ : ℝ} (hμ : 0 < μ) (q : ℝ) (αχ : Set.powersetCard (Fin 3) 1 → ℝ) :
    ((∑ i, bondDifferenceC (n := 2) (ZMod.torusCast (L ^ 0 * (L * N))) chamberGamma
        ![6, 6 * √2, 6 * √2, 6] ρ (linkPhaseC q (chamberSeamField (L ^ 0 * (L * N)) αχ)) i +
          (μ : ℂ) • 1).det)⁻¹ =
      ((coarseOperatorC (n := 2) (ZMod.torusCast (L * L ^ 0 * N)) chamberGamma
          ![6, 6 * √2, 6 * √2, 6] ρ
          (fun x ↦ torusBlockIndex (L ^ (0 + 1)) N (siteCast hT' x)) ((L ^ (0 + 1) : ℕ) : ℝ)⁻¹
          (blockPenaltyCoeff L (0 + 1)) (L * μ)
          (linkPhaseC ((L : ℝ) ^ (1 / 2 : ℝ) * q)
            (chamberSeamField (L * L ^ 0 * N) ((L : ℝ) ^ (-(1 / 2) : ℝ) • αχ)))
          (chamberSitePhase L (0 + 1) ((L : ℝ) ^ (1 / 2 : ℝ) * q)
            (chamberSeamField (L * L ^ 0 * N) ((L : ℝ) ^ (-(1 / 2) : ℝ) • αχ)))).det *
        (ChamberDirac.terminalFineMaps
          (∑ i, bondDifferenceC (n := 2) (ZMod.torusCast (L ^ 0 * (L * N))) chamberGamma
            ![6, 6 * √2, 6 * √2, 6] ρ (linkPhaseC q (chamberSeamField (L ^ 0 * (L * N)) αχ)) i +
              (μ : ℂ) • 1)
          (blockAverageUnits (s := Fin 2 ⊕ Fin 2)
            (fun v : ChamberSite (L ^ 0 * (L * N)) ↦ torusBlockIndex L N (siteCast h₀ v.1))
            fun v ↦ chamberBlockPhase L 0 N q (chamberSeamField (L ^ 0 * (L * N)) αχ)
              (siteCast h₀ v.1))
          (blockLiftUnits (s := Fin 2 ⊕ Fin 2)
            (fun v : ChamberSite (L ^ 0 * (L * N)) ↦ torusBlockIndex L N (siteCast h₀ v.1))
            fun v ↦ chamberBlockPhase L 0 N q (chamberSeamField (L ^ 0 * (L * N)) αχ)
              (siteCast h₀ v.1))
          (1 / (L : ℝ))).det)⁻¹ :=
  inv_det_levelZero_seam_eq L N hL hT' h₀ h e chamberGamma _ ρ μ q αχ
    (isUnit_det_terminalFineMaps_levelZero_chamberSeamField L N h₀ hρ hμ q αχ)

end LevelZero

end AbelianGauge
