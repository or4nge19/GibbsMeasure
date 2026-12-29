/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.SeamWalkGauge
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ReconstructionScaling
public import GibbsMeasure.Model.AbelianGauge.Renormalization.CoarseTraceLogSeam

/-!
# The terminal input at the seam

WEAKER than the print, first: `ϑ` and `𝒮` are existential constants of the carrier's walk
expansion (chosen before the volume, uniform in the volume, the level, the cube side `M ≥ M₀`, the
mass in `(0, 1]`, the charge and the character), where the print has the calibrated `γ^F ≤ 1`,
`C^F ≥ 608 e a'` and `𝒮 = C^F (24/γ^F)³` with "constants independent of the level, the side, the
running mass in [0,1], and the connection" (l.7395–7396; for the review); the statement is at the
seam connection only (not on the domain `𝒲` of l.17402–17405), for the entry `S_*` only (not
`δS_*`, `H_*`, `δH_*`); it adds the hypothesis `K'_k ≥ 2` on the stop-level side (at least four walk
cubes per direction), which the flow data discharge at the scale witness
(`chamberFlowSide_data_witness`: `13 ≤ K'_j` for every `j ≤ k_*`).

QED3.tex 31a47c5 eq:interacting-terminal-input (l.17383–17413): the terminal propagator
`S_* = F_*(A)⁻¹` of the physical blocked operator decays from block to block, uniformly in the
volume, the level and the running mass in `[0, 1]`; it is eq:global-propagator-bounds
(l.7391–7396, the walk expansion of FBM1 Proposition 3.3) at `y = ∞`. This file proves it at
the seam `A = A_χ` of the level-`k` torus `(ℤ/L^k L M K')³`, in the block Schur norm of weight
one, which is the premise `‖F_k(A_χ)⁻¹‖ ≤ 𝒮` of
`AbelianGauge.insertionBounds_chamberProbe_of_terminalInput` (CoarseProbeInsertion) and of
`AbelianGauge.exists_chargeCeiling_abs_referenceFreeCoeff_le_of_levelZero_of_terminalInput`
(CoarseTraceLogSeam).

The calibration of the carrier's walk expansion
(`ChamberDirac.exists_smul_blockMajorantNorm_terminalPropagatorMaps_torus_le`, lattice units)
to the physical operator `F_k = η⁻¹ ∑ Δ_i + μ + b_k Q♯Q` at mesh `η = L^{-k}`: the mesh scaling
`AffineSignedPerm.blockMajorantNorm_inv_blockedOperatorC` (`‖F⁻¹‖ = η ‖S_lat‖`, lattice mass
`η μ ∈ [0, 1/L^k]`, lattice penalty `η b_k ∈ [1/(2 L^k), 1/L^k]`), the seam as a pure gauge on
every walk window and its block phases one (SeamWalkGauge), the coarse blocks of side `L^{k+1}`
nested over the fine blocks of side `L^k`, walk cubes of side `sc = L^k M` (`L ∣ M`, `M/L` odd,
`4 L < M`, `M ≥ M₀`) and `K = L K' ≥ 6` cubes per direction (`K' ≥ 2`).

* `Matrix.blockMajorantNorm_one_le_of_one_le`: a weight at least one dominates the block Schur
  norm.
* `AbelianGauge.exists_blockMajorantNorm_inv_blockedOperatorC_chamberSeamField_le`: the terminal
  input at the seam; `AbelianGauge.exists_cubeSide_of_one_lt`: its cube-side hypotheses hold.
* `AbelianGauge.exists_seamConst_chargeCeiling_abs_referenceFreeCoeff_le_of_levelZero`: the
  composed statement on the free coefficients with the terminal input discharged, a REDUCTION on
  the level-zero factor and the probe gain only.

## References

* QED3.tex 31a47c5: l.7330–7396, l.17383–17413, l.17439–17441.
* FBM1: *Chamber fermion locality and local integration*, Proposition 3.3.
-/

@[expose] public section

noncomputable section

open Finset Matrix LatticeGauge LatticeGauge.Abelian CubicalCochain ChamberDirac
open scoped NNReal

namespace Matrix

/-- **A weight at least one dominates the block Schur norm**: `‖A‖_1 ≤ ‖A‖_w` for `w ≥ 1`. -/
theorem blockMajorantNorm_one_le_of_one_le {Y m n R : Type*} [Fintype Y] [DecidableEq Y]
    [Fintype m] [Fintype n] [SeminormedAddCommGroup R] {w : Y → Y → ℝ≥0}
    (hw : ∀ y y', 1 ≤ w y y') (p : m → Y) (q : n → Y) (A : Matrix m n R) :
    blockMajorantNorm (fun _ _ ↦ (1 : ℝ≥0)) p q A ≤ blockMajorantNorm w p q A :=
  max_le_max (weightedRowNorm_mono hw fun _ _ ↦ le_rfl)
    (weightedColNorm_mono hw fun _ _ ↦ le_rfl)

end Matrix

namespace AbelianGauge

open AffineSignedPerm Extraction

/-- **The cube-side hypotheses are satisfiable** (witness of the terminal input at the seam): for
odd `L > 1` and every threshold `M₀`, `M = L (2 r + 1)` with `r = ⌈M₀⌉₊ + 2` has `M > 0`, `L ∣ M`,
`M/L` odd, `4 L < M` and `M₀ ≤ M`. -/
theorem exists_cubeSide_of_one_lt {L : ℕ} (hL1 : 1 < L) (M₀ : ℝ) :
    ∃ M : ℕ, 0 < M ∧ L ∣ M ∧ Odd (M / L) ∧ 4 * L < M ∧ M₀ ≤ M := by
  have hc : M₀ ≤ (⌈M₀⌉₊ : ℝ) := Nat.le_ceil M₀
  have hle : ⌈M₀⌉₊ ≤ L * (2 * (⌈M₀⌉₊ + 2) + 1) :=
    calc ⌈M₀⌉₊ ≤ 1 * (2 * (⌈M₀⌉₊ + 2) + 1) := by omega
      _ ≤ L * (2 * (⌈M₀⌉₊ + 2) + 1) := Nat.mul_le_mul_right _ (by omega)
  have h4 : 4 * L < L * (2 * (⌈M₀⌉₊ + 2) + 1) :=
    calc 4 * L < L * 5 := by omega
      _ ≤ L * (2 * (⌈M₀⌉₊ + 2) + 1) := Nat.mul_le_mul_left L (by omega)
  refine ⟨L * (2 * (⌈M₀⌉₊ + 2) + 1), Nat.mul_pos (by omega) (by omega), dvd_mul_right _ _, ?_,
    h4, hc.trans (by exact_mod_cast hle)⟩
  rw [Nat.mul_div_cancel_left _ (by omega)]
  exact odd_two_mul_add_one _

/-- **The terminal input at the seam** (QED3.tex 31a47c5 eq:interacting-terminal-input
l.17383–17413 at `A = A_χ` with its reference bound l.17439–17441, from
eq:global-propagator-bounds l.7391–7396 at `y = ∞`). WEAKER than the print, first: `ϑ` and `𝒮` are
existential constants of the carrier's walk expansion, where the print has the calibrated
`γ^F ≤ 1` and `𝒮 = C^F (24/γ^F)³` with constants independent of the level, the side, the mass and
the connection (l.7395–7396; for the review); at the seam only; the entry `S_*` only; the added
hypothesis `K' ≥ 2`, discharged at the flow witness (`chamberFlowSide_data_witness`,
`13 ≤ K'_j`). At the chamber data
(doubled Pauli spins, weights `(6, 6√2, 6√2, 6)`, `ρ > 0`, odd `L > 1`) there are `ϑ > 0`,
`𝒮 ≥ 1` and a cube threshold `M₀` such that at every level `k ≥ 1`, cube side `M` (`L ∣ M`, `M/L`
odd, `4 L < M`, `M ≥ M₀`), coarse side `K' ≥ 2`, mass `0 < μ ≤ 1`, charge `q` and real character
`α_χ`, the physical blocked operator `F_k(A_χ)` of the torus `(ℤ/L^k L M K')³` (mesh `L^{-k}`,
penalty `b_k`, the blocks of side `L^k`) is invertible, `‖F_k(A_χ)⁻¹‖_{ϑ/2} ≤ 𝒮` with the weight
`e^{(ϑ/2) d}` of the `ℓ¹` distance `d` of the block torus (it dominates the print's weight of the
sup distance), and `‖F_k(A_χ)⁻¹‖ ≤ 𝒮` in the block Schur norm of weight one. -/
theorem exists_blockMajorantNorm_inv_blockedOperatorC_chamberSeamField_le {ρ : ℝ} (hρ : 0 < ρ)
    (L : ℕ) [NeZero L] (hL : Odd L) (hL1 : 1 < L) :
    ∃ ϑ : ℝ, 0 < ϑ ∧ ∃ 𝒮 : ℝ, 1 ≤ 𝒮 ∧ ∃ M₀ : ℝ,
      ∀ k : ℕ, 1 ≤ k → ∀ (M K' : ℕ) [NeZero M] [NeZero K'],
      L ∣ M → Odd (M / L) → 4 * L < M → M₀ ≤ M → 2 ≤ K' → ∀ μ : ℝ, 0 < μ → μ ≤ 1 →
      ∀ (q : ℝ) (αχ : Set.powersetCard (Fin 3) 1 → ℝ),
      IsUnit (blockedOperatorC (n := 2) (ZMod.torusCast (L ^ k * (L * (M * K')))) chamberGamma
          ![6, 6 * √2, 6 * √2, 6] ρ
          (fun x ↦ torusBlockIndex (L ^ k) (L * (M * K')) (siteCast rfl x))
          ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μ
          (linkPhaseC q (chamberSeamField (L ^ k * (L * (M * K'))) αχ))
          (chamberSitePhase L k q (chamberSeamField (L ^ k * (L * (M * K'))) αχ))).det ∧
      (blockMajorantNorm (expWeight (ϑ / 2) torusDist)
        (fun y : ((Fin 3 → ZMod (L ^ k * (L * (M * K')))) × SignedPerm (Fin 3)) ×
            (Fin 2 ⊕ Fin 2) ↦ torusBlockIndex (L ^ k) (L * (M * K')) (siteCast rfl y.1.1))
        (fun y : ((Fin 3 → ZMod (L ^ k * (L * (M * K')))) × SignedPerm (Fin 3)) ×
            (Fin 2 ⊕ Fin 2) ↦ torusBlockIndex (L ^ k) (L * (M * K')) (siteCast rfl y.1.1))
        (blockedOperatorC (n := 2) (ZMod.torusCast (L ^ k * (L * (M * K')))) chamberGamma
          ![6, 6 * √2, 6 * √2, 6] ρ
          (fun x ↦ torusBlockIndex (L ^ k) (L * (M * K')) (siteCast rfl x))
          ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μ
          (linkPhaseC q (chamberSeamField (L ^ k * (L * (M * K'))) αχ))
          (chamberSitePhase L k q (chamberSeamField (L ^ k * (L * (M * K'))) αχ)))⁻¹ : ℝ) ≤ 𝒮 ∧
      (blockMajorantNorm (fun _ _ ↦ (1 : ℝ≥0))
        (fun y : ((Fin 3 → ZMod (L ^ k * (L * (M * K')))) × SignedPerm (Fin 3)) ×
            (Fin 2 ⊕ Fin 2) ↦ torusBlockIndex (L ^ k) (L * (M * K')) (siteCast rfl y.1.1))
        (fun y : ((Fin 3 → ZMod (L ^ k * (L * (M * K')))) × SignedPerm (Fin 3)) ×
            (Fin 2 ⊕ Fin 2) ↦ torusBlockIndex (L ^ k) (L * (M * K')) (siteCast rfl y.1.1))
        (blockedOperatorC (n := 2) (ZMod.torusCast (L ^ k * (L * (M * K')))) chamberGamma
          ![6, 6 * √2, 6 * √2, 6] ρ
          (fun x ↦ torusBlockIndex (L ^ k) (L * (M * K')) (siteCast rfl x))
          ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μ
          (linkPhaseC q (chamberSeamField (L ^ k * (L * (M * K'))) αχ))
          (chamberSitePhase L k q (chamberSeamField (L ^ k * (L * (M * K'))) αχ)))⁻¹ : ℝ) ≤ 𝒮 := by
  obtain ⟨ϑ, hϑ, C, hC, CV, hCV, CC, hCC, H⟩ :=
    exists_smul_blockMajorantNorm_terminalPropagatorMaps_torus_le (s := Fin 2 ⊕ Fin 2)
      chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ (by norm_num) isHermitian_chamberGamma
      (fromBlocks_neg_anticomm pauli_mul_add_pauli_mul) sum_smul_bondDirection_standard hρ
      standardWeights_pos L (b := 1) (κ := 1 / 2) zero_le_one (by norm_num)
  refine ⟨ϑ, hϑ, max 1 (2 ^ 5 * C * Real.exp (ϑ * 3) * (2 / (1 - Real.exp (-(ϑ / 2)))) ^ 3),
    le_max_left _ _, 2 ^ 5 * CC * C,
    fun k hk M K' _ _ hLM hodd h4 hM₀ hK2 μ hμ0 hμ1 q αχ ↦ ⟨?_, ?_⟩⟩
  · exact (isUnit_det_chamberOperators_of_im_eq_zero isHermitian_chamberGamma
      (fun i ↦ (standardWeights_pos i).le) sum_smul_bondDirection_standard hρ.le L hL1 k hk
      (N' := L * (M * K')) rfl hμ0 q _
      (fun l ↦ by simp only [chamberSeamField, Complex.ofReal_im])).1
  have hL1' : (1 : ℝ) < L := by exact_mod_cast hL1
  have hL3 : 3 ≤ L := by
    obtain ⟨r, hr⟩ := hL
    omega
  have hLkpos : 0 < L ^ k := pow_pos (Nat.pos_of_ne_zero (NeZero.ne L)) k
  have hLk0 : (0 : ℝ) ≤ ((L ^ k : ℕ) : ℝ) := Nat.cast_nonneg _
  have hη : (0 : ℝ) < ((L ^ k : ℕ) : ℝ)⁻¹ := inv_pos.2 (Nat.cast_pos.2 hLkpos)
  have hb1 : blockPenaltyCoeff (L : ℝ) k ≤ 1 := blockPenaltyCoeff_le_one hL1' hk
  have hbm : 1 - (L : ℝ)⁻¹ ≤ blockPenaltyCoeff (L : ℝ) k := sub_le_blockPenaltyCoeff hL1' hk
  have hb2 : (1 : ℝ) / 2 ≤ blockPenaltyCoeff (L : ℝ) k := by
    have h3 : (3 : ℝ) ≤ L := by exact_mod_cast hL3
    have h3' : (L : ℝ)⁻¹ ≤ 1 / 3 := by
      rw [inv_eq_one_div]
      exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) h3
    linarith
  have hsc : L ^ k * M * (L * K') = L ^ k * (L * (M * K')) := by ring
  have hK4 : 4 ≤ L * K' := by nlinarith
  have hdvd : L * L ^ k ∣ L ^ k * M := by
    rw [mul_comm L]
    exact Nat.mul_dvd_mul_left _ hLM
  have hodd' : Odd (L ^ k * M / (L * L ^ k)) := by
    rw [mul_comm L, Nat.mul_div_mul_left M L hLkpos]
    exact hodd
  have hN3 : 3 * (L ^ k * M) + L * L ^ k ≤ L ^ k * (L * (M * K')) := by
    have h6 : 3 * M + L ≤ L * (M * K') := by
      have : 3 * (M * 2) ≤ L * (M * K') := Nat.mul_le_mul hL3 (Nat.mul_le_mul_left M hK2)
      omega
    calc 3 * (L ^ k * M) + L * L ^ k = L ^ k * (3 * M + L) := by ring
      _ ≤ L ^ k * (L * (M * K')) := Nat.mul_le_mul_left _ h6
  have h4' : 4 * (L * L ^ k) < L ^ k * M := by
    calc 4 * (L * L ^ k) = L ^ k * (4 * L) := by ring
      _ < L ^ k * M := mul_lt_mul_of_pos_left h4 hLkpos
  have hMsc : (2 : ℝ) ^ (2 + 3) * CC * (C * ((L ^ k : ℕ) : ℝ)) ≤ ((L ^ k * M : ℕ) : ℝ) := by
    calc (2 : ℝ) ^ (2 + 3) * CC * (C * ((L ^ k : ℕ) : ℝ)) =
          ((L ^ k : ℕ) : ℝ) * (2 ^ 5 * CC * C) := by ring
      _ ≤ ((L ^ k : ℕ) : ℝ) * M := mul_le_mul_of_nonneg_left hM₀ hLk0
      _ = ((L ^ k * M : ℕ) : ℝ) := by push_cast; ring
  have hb'κ : 1 / 2 / ((L ^ k : ℕ) : ℝ) ≤ ((L ^ k : ℕ) : ℝ)⁻¹ * blockPenaltyCoeff L k := by
    calc 1 / 2 / ((L ^ k : ℕ) : ℝ) = ((L ^ k : ℕ) : ℝ)⁻¹ * (1 / 2) := by ring
      _ ≤ ((L ^ k : ℕ) : ℝ)⁻¹ * blockPenaltyCoeff L k := mul_le_mul_of_nonneg_left hb2 hη.le
  have hb'b : ((L ^ k : ℕ) : ℝ)⁻¹ * blockPenaltyCoeff L k ≤ 1 / ((L ^ k : ℕ) : ℝ) := by
    calc ((L ^ k : ℕ) : ℝ)⁻¹ * blockPenaltyCoeff L k ≤ ((L ^ k : ℕ) : ℝ)⁻¹ * 1 :=
          mul_le_mul_of_nonneg_left hb1 hη.le
      _ = 1 / ((L ^ k : ℕ) : ℝ) := by ring
  have hm0 : 0 ≤ ((L ^ k : ℕ) : ℝ)⁻¹ * μ := mul_nonneg hη.le hμ0.le
  have hm1 : ((L ^ k : ℕ) : ℝ)⁻¹ * μ ≤ 1 / ((L ^ k : ℕ) : ℝ) := by
    calc ((L ^ k : ℕ) : ℝ)⁻¹ * μ ≤ ((L ^ k : ℕ) : ℝ)⁻¹ * 1 := mul_le_mul_of_nonneg_left hμ1 hη.le
      _ = 1 / ((L ^ k : ℕ) : ℝ) := by ring
  obtain ⟨-, hS⟩ := H (J := L * (M * K')) (B := Fin 3 → ZMod (M * K')) (L ^ k)
    (ZMod.torusCast (L ^ k * (L * (M * K')))) (fun ν ↦ ZMod.torusCast_single _ ν)
    (fun x ↦ torusBlockIndex L (M * K') (torusBlockIndex (L ^ k) (L * (M * K')) x))
    (isTorusBlocks_torusBlockIndex_torusBlockIndex L (L ^ k) (M * K')) 1
    (blockMean_one_comp_mul_blockMean_one (s := Fin 2 ⊕ Fin 2)
      (fun v : (Fin 3 → ZMod (L ^ k * (L * (M * K')))) × SignedPerm (Fin 3) ↦
        torusBlockIndex (L ^ k) (L * (M * K')) v.1) (torusBlockIndex L (M * K')))
    1 isHermitian_one (one_mul 1) (((L ^ k : ℕ) : ℝ)⁻¹ * blockPenaltyCoeff L k) hb'κ hb'b
    (((L ^ k : ℕ) : ℝ)⁻¹ * μ) hm0 hm1 (L ^ k * M) (L * K') hsc hdvd hodd' hN3 h4' hMsc
    (fun b ↦ Circle.exp (q * CubicalCochain.seam (n := fun _ : Fin 3 ↦ L ^ k * (L * (M * K')))
      αχ b)) 1 1
    (fun kk y ↦ Circle.exp (∑ ν, q * αχ (Set.powersetCard.ofSingleton ν) *
      if (y ν).val < L ^ k * M * (kk ν - 1).val then 1 else 0)) 0 le_rfl
    (fun kk x ν hx ↦ by
      simp only [circleExp_seam_eq_gaugeLinkField_of_mem_cubeSites hsc hK4 q αχ kk hx ν,
        sub_self, norm_zero, le_refl])
    (fun kk ↦ by
      obtain ⟨c, hc⟩ := exists_circleExp_seamGauge_mul_eq_one (sc := L ^ k * M) (a := L ^ k)
        (dvd_mul_right _ _) q αχ kk
        (isTorusBlocks_torusBlockIndex (ι := Fin 3) (L ^ k) (L * (M * K')))
      exact ⟨c, fun v _ ↦ by
        simp only [Pi.one_apply, one_mul, hc v.1, Circle.coe_one, sub_self, norm_zero, mul_zero,
          le_refl]⟩)
    (fun kk ↦ by
      obtain ⟨c, hc⟩ := exists_circleExp_seamGauge_mul_eq_one (sc := L ^ k * M) (a := L * L ^ k)
        hdvd q αχ kk (isTorusBlocks_torusBlockIndex_torusBlockIndex L (L ^ k) (M * K'))
      exact ⟨c, fun v _ ↦ by
        simp only [Pi.one_apply, hc v.1, Circle.coe_one, sub_self, norm_zero, mul_zero,
          le_refl]⟩)
    (by norm_num)
  have e := blockMajorantNorm_inv_blockedOperatorC (n := 2)
    (ZMod.torusCast (L ^ k * (L * (M * K')))) chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
    (fun x ↦ torusBlockIndex (L ^ k) (L * (M * K')) (siteCast rfl x)) ((L ^ k : ℕ) : ℝ)⁻¹
    (blockPenaltyCoeff L k) μ (linkPhaseC q (chamberSeamField (L ^ k * (L * (M * K'))) αχ))
    (chamberSitePhase L k q (chamberSeamField (L ^ k * (L * (M * K'))) αχ))
    sum_smul_bondDirection_standard hη (expWeight (ϑ / 2) torusDist)
  have hW : (blockMajorantNorm (expWeight (ϑ / 2) torusDist)
      (fun y : ((Fin 3 → ZMod (L ^ k * (L * (M * K')))) × SignedPerm (Fin 3)) ×
          (Fin 2 ⊕ Fin 2) ↦ torusBlockIndex (L ^ k) (L * (M * K')) (siteCast rfl y.1.1))
      (fun y : ((Fin 3 → ZMod (L ^ k * (L * (M * K')))) × SignedPerm (Fin 3)) ×
          (Fin 2 ⊕ Fin 2) ↦ torusBlockIndex (L ^ k) (L * (M * K')) (siteCast rfl y.1.1))
      (blockedOperatorC (n := 2) (ZMod.torusCast (L ^ k * (L * (M * K')))) chamberGamma
          ![6, 6 * √2, 6 * √2, 6] ρ
          (fun x ↦ torusBlockIndex (L ^ k) (L * (M * K')) (siteCast rfl x))
          ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μ
          (linkPhaseC q (chamberSeamField (L ^ k * (L * (M * K'))) αχ))
          (chamberSitePhase L k q (chamberSeamField (L ^ k * (L * (M * K'))) αχ)))⁻¹ : ℝ) ≤
        2 ^ 5 * C * Real.exp (ϑ * 3) * (2 / (1 - Real.exp (-(ϑ / 2)))) ^ 3 := by
    refine e.trans_le ?_
    rw [linkPhaseC_chamberSeamField,
      chamberSitePhase_chamberSeamField L k (dvd_mul_right (L ^ k) (L * (M * K'))) q αχ,
      chamberDiracC_coe]
    simp only [siteCast_rfl, Pi.one_apply]
    simp only [AffineSignedPerm.blockAverage, AffineSignedPerm.blockLift, Pi.one_apply,
      map_one] at hS
    rw [add_comm (((L ^ k : ℕ) : ℝ)⁻¹ * μ)] at hS
    refine hS.trans_eq ?_
    norm_num
  have hϑ2 : 0 ≤ ϑ / 2 := div_nonneg hϑ.le (by norm_num)
  refine ⟨hW.trans (le_max_right _ _), ?_⟩
  exact (NNReal.coe_le_coe.2 (Matrix.blockMajorantNorm_one_le_of_one_le
    (w := expWeight (ϑ / 2) torusDist)
    (fun y y' ↦ one_le_expWeight hϑ2 (by unfold torusDist; positivity)) _ _ _)).trans
    (hW.trans (le_max_right _ _))

/-- **Reduction of the first two displays of eq:transfer-free-input at the reference coefficients
to the level-zero factor and eq:interacting-P-probe-gain** (QED3.tex 31a47c5 l.18195–18235 with
l.17991–18027, l.17383–17413 and l.19835–19846): the terminal input at the seam is proved
(`exists_blockMajorantNorm_inv_blockedOperatorC_chamberSeamField_le`). REDUCTION on (P1), (P2);
NOT the source statement. WEAKER than the print, first: two PREMISES, named first, on the circle
`|t| = t_x = e_*^{3ε}/C_b`: (P1) and (P2) of
`exists_chargeCeiling_abs_referenceFreeCoeff_le_of_levelZero` (label RV118-h there: the level-zero
factor with the identification of the placed probe and the level-zero frame; the probe gain on
the range form); `𝒮` is the existential constant of the carrier's walk expansion at the seam,
not the printed `C^F (24/γ^F)³`, and the data hypotheses are stated with it: the stop-level
probe `a_k(t) = t ĉ` (`ĉ` real, `|ĉ| ≤ M_c`, the supporting bonds with both end blocks in `P`,
`|P| ≤ p_β`), the smallness `𝔦 = L^k |q_k| t_x M_c ≤ 1/4`, `𝔦 ≤ e_*^{2ε}`, `146 𝔦 𝒮 ≤ 1/2`,
`0 < μ₋ ≤ L^k m₀ ≤ 1`, `K'_k ≥ 2` (added; discharged at the flow witness,
`chamberFlowSide_data_witness`), `g_1 = b₋⁻¹ + 4/μ₋` and `1328 𝒮² ≤ C_K'` (the proof writes
`C_K = 226 𝒮²`); the charge ceiling and the cube threshold of the telescope and of the walk
expansion. Conclusion: `|c_2| ≤ C_b² e_*^{-6ε}`, `|c_4| ≤ 16 C_b⁴ e_*^{-12ε}`, and the same with
`e_* ≥ e/L`, `J = C_b² L^{6ε}`. NOT the source statement. -/
theorem exists_seamConst_chargeCeiling_abs_referenceFreeCoeff_le_of_levelZero
    {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (L : ℕ) [NeZero L] (hL : Odd L) (hL1 : 1 < L)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ 𝒮 : ℝ, 1 ≤ 𝒮 ∧ ∃ ē₀ : ℝ, 0 < ē₀ ∧ ∃ M₀ : ℝ,
      ∀ (M : ℕ) [NeZero M], L ∣ M → Odd (M / L) → 4 * L < M → M₀ ≤ M →
      ∀ (K' : ℕ → ℕ) [∀ j, NeZero (K' j)] (q : ℕ → ℝ) (m₀ : ℝ)
        (αχ : ℕ → Set.powersetCard (Fin 3) 1 → ℝ) (k : ℕ)
        (a : ℂ → ∀ j, LatticeLink (Fin 3 → ZMod (L ^ j * (L * (M * K' j)))) (Fin 3) → ℂ)
        (n p : ℕ) [NeZero n] (mbar η : ℝ) (v : ProbeSpace)
        (β : Fin 3 → Fin 3 → ProbeSpace → ℝ) (Cb eStar e Cfr Bwr CK' pβ μm Mc : ℝ)
        (ĉ : LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K' k)))) (Fin 3) → ℝ)
        (P : Finset (Fin 3 → ZMod (L * (M * K' k)))),
        (∀ t : ℂ, ‖t‖ = eStar ^ (3 * ε) / Cb →
          AffineSignedPerm.chamberFreeRatio (cubicProjHom fun _ : Fin 3 ↦ n)
            (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ)) (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) ρ
            (mbar * η + ρ / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) i)
            (cubicBackground (fun _ : Fin 3 ↦ n) 1)
            (fun b ↦ √η * periodizedSource (fun _ ↦ n) η (referenceCellForm p η v β 0) b) t =
          Complex.exp (∑ X ∈ connectedPolymers (L * K' 0),
              externalDeterminant (chamberDeterminantTerm ρ L M (K' 0) 0 m₀ (q 0) (αχ 0)) X
                (a t 0)) *
            ((coarseOperatorC (n := 2) (ZMod.torusCast (L ^ 1 * (L * (M * K' 1)))) chamberGamma
              ![6, 6 * √2, 6 * √2, 6] ρ
              (fun x ↦ torusBlockIndex (L ^ 1) (L * (M * K' 1)) (siteCast rfl x))
              ((L ^ 1 : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L 1) ((L : ℝ) ^ 1 * m₀)
              (linkPhaseC (q 1)
                (a t 1 + chamberSeamField (L ^ 1 * (L * (M * K' 1))) (αχ 1)))
              (chamberSitePhase L 1 (q 1)
                (a t 1 + chamberSeamField (L ^ 1 * (L * (M * K' 1))) (αχ 1)))).det /
            (coarseOperatorC (n := 2) (ZMod.torusCast (L ^ 1 * (L * (M * K' 1)))) chamberGamma
              ![6, 6 * √2, 6 * √2, 6] ρ
              (fun x ↦ torusBlockIndex (L ^ 1) (L * (M * K' 1)) (siteCast rfl x))
              ((L ^ 1 : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L 1) ((L : ℝ) ^ 1 * m₀)
              (linkPhaseC (q 1)
                (chamberSeamField (L ^ 1 * (L * (M * K' 1))) (αχ 1)))
              (chamberSitePhase L 1 (q 1)
                (chamberSeamField (L ^ 1 * (L * (M * K' 1))) (αχ 1)))).det)) →
        (∀ t : ℂ, ‖t‖ = eStar ^ (3 * ε) / Cb →
          ‖∑ j ∈ range k, ∑ X ∈ connectedPolymers (L * K' j),
              externalDeterminant (chamberDeterminantTerm ρ L M (K' j) j m₀ (q j) (αχ j)) X
                (a t j)‖ ≤ Cfr * eStar ^ (-2 * ε) * ‖t‖ ^ 2 + Bwr) →
        (∀ t : ℂ, ‖t‖ = eStar ^ (3 * ε) / Cb → a t k = t • (fun l ↦ (ĉ l : ℂ))) →
        (∀ (y : Fin 3 → ZMod (L ^ k * (L * (M * K' k)))) (ν : Fin 3), ĉ ⟨y, ν⟩ ≠ 0 →
          torusBlockIndex (L ^ k) (L * (M * K' k)) y ∈ P ∧
            torusBlockIndex (L ^ k) (L * (M * K' k)) (y + Pi.single ν 1) ∈ P) →
        (∀ l, |ĉ l| ≤ Mc) →
        (L : ℝ) ^ k * |q k| * (eStar ^ (3 * ε) / Cb) * Mc ≤ 1 / 4 →
        (L : ℝ) ^ k * |q k| * (eStar ^ (3 * ε) / Cb) * Mc ≤ eStar ^ (2 * ε) →
        146 * ((L : ℝ) ^ k * |q k| * (eStar ^ (3 * ε) / Cb) * Mc) * 𝒮 ≤ 1 / 2 →
        0 < μm → μm ≤ (L : ℝ) ^ k * m₀ → (#P : ℝ) ≤ pβ → 2 ≤ K' k → (L : ℝ) ^ k * m₀ ≤ 1 →
        1 ≤ k → ∀ hK : ∀ j, 1 ≤ j → j < k → K' j = L * K' (j + 1),
        (∀ j, 1 ≤ j → j < k → 13 ≤ K' j) →
        (∀ j, 1 ≤ j → j < k → 0 < q j ∧ q j ≤ ē₀) →
        (∀ j, 1 ≤ j → j < k → q (j + 1) = (L : ℝ) ^ (1 / 2 : ℝ) * q j) →
        (∀ j, 1 ≤ j → j < k → αχ (j + 1) = (L : ℝ) ^ (-(1 / 2) : ℝ) • αχ j) →
        (∀ j, 1 ≤ j → j < k → ∀ I, Complex.exp (Complex.I * q j * αχ j I) ^ 2 = 1) →
        0 < m₀ → (∀ j, 1 ≤ j → j < k → (L : ℝ) ^ j * m₀ ≤ 1) →
        (∀ t : ℂ, ‖t‖ = eStar ^ (3 * ε) / Cb → ∀ j (h1 : 1 ≤ j) (hj : j < k),
          a t j = (connectionScale L (L ^ j) (M * K' j)
            ((fun l : LatticeLink (Fin 3 → ZMod (L * L ^ j * (M * K' j))) (Fin 3) ↦
              a t (j + 1) (LatticeLink.congr
                (siteCast (outputSide_eq_of_eq_mul L j M (hK j h1 hj))) (Equiv.refl (Fin 3)) l)),
              0)).1) →
        (∀ t : ℂ, ‖t‖ = eStar ^ (3 * ε) / Cb → ∀ j, 1 ≤ j → j < k →
          IsLocallyGaugeBounded (L ^ j) (L * (M * K' j)) M ((5 * M : ℕ) : ℝ) (q j ^ (-1 + ε))
            (a t j + chamberSeamField (L ^ j * (L * (M * K' j))) (αχ j))) →
        0 < mbar * η → 1 ≤ Cb → 0 < e → e / L ≤ eStar → 0 ≤ Cfr → 1328 * 𝒮 ^ 2 ≤ CK' →
        2 * ((1 - (L : ℝ)⁻¹)⁻¹ + 4 / μm) * CK' * eStar ^ (2 * ε) ≤ 1 / 2 →
        Cfr * eStar ^ (4 * ε) + Bwr +
          16 * ((1 - (L : ℝ)⁻¹)⁻¹ + 4 / μm) * CK' * pβ * eStar ^ (2 * ε) ≤ 1 / 4 →
        |referenceFreeCoeff n p (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) ρ mbar η v β 2| ≤
            Cb ^ 2 * eStar ^ (-6 * ε) ∧
          |referenceFreeCoeff n p (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) ρ mbar η v β 4| ≤
            16 * Cb ^ 4 * eStar ^ (-12 * ε) ∧
          |referenceFreeCoeff n p (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) ρ mbar η v β 2| ≤
            Cb ^ 2 * (L : ℝ) ^ (6 * ε) * e ^ (-6 * ε) ∧
          |referenceFreeCoeff n p (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) ρ mbar η v β 4| ≤
            16 * (Cb ^ 2 * (L : ℝ) ^ (6 * ε)) ^ 2 * e ^ (-12 * ε) := by
  obtain ⟨ϑ, -, 𝒮, h𝒮, M₁, HT⟩ :=
    exists_blockMajorantNorm_inv_blockedOperatorC_chamberSeamField_le hρ L hL hL1
  obtain ⟨ē₀, hē₀, M₀, H⟩ :=
    exists_chargeCeiling_abs_referenceFreeCoeff_le_of_levelZero_of_terminalInput hρ hρ1 L hL hL1 hε
  refine ⟨𝒮, h𝒮, ē₀, hē₀, max M₀ M₁, fun M _ hLM hodd h4 hM K' _ q m₀ αχ k a n p _ mbar η v β Cb
    eStar e Cfr Bwr CK' pβ μm Mc ĉ P hP1 hP2 hak hĉP hMc h𝔦 h𝔦e hsmall hμm0 hμm hP hK2 hmk hk
    hK h13 hq0 hq hα hχ hm₀ hm1 ha hB hm hCb he heL hCfr hCK hcond hB₀ ↦ ?_⟩
  exact H M hLM hodd h4 (le_of_max_le_left hM) K' q m₀ αχ k a n p mbar η v β Cb eStar e Cfr Bwr
    CK' pβ μm 𝒮 Mc ĉ P hP1 hP2 h𝒮
    (HT k hk M (K' k) hLM hodd h4 (le_of_max_le_right hM) hK2 _ (hμm0.trans_le hμm) hmk (q k)
      (αχ k)).2.2
    hak hĉP hMc h𝔦 h𝔦e hsmall hμm0 hμm hP hk hK h13 hq0 hq hα hχ hm₀ hm1 ha hB hm hCb he heL
    hCfr hCK hcond hB₀

end AbelianGauge
