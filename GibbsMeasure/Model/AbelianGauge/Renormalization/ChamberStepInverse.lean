/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberStepAssembly
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberStepInverseBridge

/-!
# The inverse estimates of the step on `G̃_k`

The fine and coarse inverse estimates of the step (QED3.tex 31a47c5 prop:walk-propagator-bounds
l.7375–7393: `S_y(A)` exists on `G̃_k`, with constants "independent of the level, the side, the
running mass in `[0, 1]`, and the connection in the stated domain"; prop:fine-coarse-resolvents
l.7684–7697: for `k ≥ 1` and `A ∈ G̃_k`, `D_k + b_L P_L` is invertible and `δZ_k(A) ≠ 0`; the
invertibility domain of the step l.10340–10345) for the operators of the density, and with them
the invertibility premises of the block integration of the step.

* `exists_chargeCeiling_isUnit_det_chamberTwoLevel` (**INV-k**): for every Hermitian Clifford
  family `γ` and balanced positive weights `w`, `ρ > 0`, odd `L > 1` and `ε > 0` there are a
  charge ceiling `ē₀ > 0` and a cube threshold `M₀`, fixed by these data only, such that for
  every charge `0 < q ≤ ē₀`, level `k ≥ 1`, cube side `M` (`L ∣ M`, `M/L` odd, `4L < M`,
  `M ≥ M₀`), `K' ≥ 13`, printed-mesh mass `μ ∈ [0, 1]` and connection `B ∈ G̃_k`, the blocked
  operator `F_∞(B)` and `K_k(B) = D_k(B) + b_L 𝒜♯𝒜` are invertible. Proof: FBM1's
  `exists_chargeCeiling_coarseDetC_eq_exp_sum_localDeterminantC` (`F_∞` invertible and
  `δZ_k = exp(…)` at FBM1's objects) through the bridge `ChamberStepInverseBridge`.
* `exists_chargeCeiling_isUnit_det_chamberTwoLevel_chamberGamma`: INV-k at the printed data
  (`γ_μ = diag(σ_μ, -σ_μ)`, weights `(6, 6√2, 6√2, 6)`).
* `eventually_chamberInverse_conditions`: the side conditions on `M` hold for all large
  `M = L^j` (the frozen typing's `∀ᶠ M ∈ map (L^·) atTop`).
* `exists_chargeCeiling_isUnit_det_chamberStep` (route step A3c, CLOSED): the premises `hF`, `hK`
  of the block integration at the background `𝒯 + A_χ`, from INV-k and the membership
  `𝒯 + A_χ ∈ G̃_k` (the reduction `exists_chargeCeiling_isUnit_det_chamberStep_of_inverseEstimates`
  is kept alongside).
* `exists_chargeCeiling_blockTransform_inputDensityAt_chamberStep_eq_smul_exp_mul_setIntegral`
  (route step A3, the ζ-assembly, CLOSED): the r11 assembly without the premises `hF`, `hK`.

## References

* QED3.tex 31a47c5: l.7206–7218 (`G̃_k`), l.7240–7247, prop:walk-propagator-bounds l.7375–7393,
  prop:fine-coarse-resolvents l.7684–7697, l.10340–10345, l.10593–10619, l.10800–10838.
-/

@[expose] public section

noncomputable section

open Finset Matrix MeasureTheory Filter Topology ExteriorAlgebra
open scoped Kronecker

namespace AbelianGauge

open LatticeGauge LatticeGauge.Abelian AffineSignedPerm Extraction

section Inverse

variable {s : Type*} [DecidableEq s] [Fintype s]

/-- **INV-k: the fine and coarse inverse estimates on `G̃_k` for the density's operators**
(QED3.tex 31a47c5 prop:walk-propagator-bounds l.7375–7393 with its premises l.7240–7247 and
`q(p) ≤ 1/2`, prop:fine-coarse-resolvents l.7684–7697; the domain `G̃_k` l.7206–7218). For a
Hermitian Clifford family `γ`, balanced positive weights `w`, `ρ > 0`, odd `L > 1` and `ε > 0`
there are a charge ceiling `ē₀ > 0` and a cube threshold `M₀`, both fixed by `(γ, w, ρ, L, ε)`
before the level, the side and the connection (the print's order: `ē₀` from `L, C_V, a', ε`,
`M ≥ 108 π C_V a'`), such that for every charge `0 < q ≤ ē₀`, level `k ≥ 1`, cube side `M` with
`L ∣ M`, `M/L` odd, `4 L < M`, `M ≥ M₀`, `K' ≥ 13` (`ℓ = L M K'`), printed-mesh mass `μ ∈ [0, 1]`
("the running mass in `[0, 1]`") and connection `B ∈ G̃_k` (`IsLocallyGaugeBounded` at the bound
`q^{-1+ε}`), the blocked operator `F_∞(B) = η_k⁻¹ ∑ Δᵢ + μ + b_k 𝒬♯𝒬` and
`K_k(B) = D_k(B) + b_L 𝒜♯𝒜` (`b_L = 1/L`) are invertible. The constants are existential (the
print's `C_V`, `a'` are proof-internal); the boundary is the carrier's periodic one with the seam
in `B` (Divergences DEF-W111-CHAR, DEF-W111-SCALE). Proof: FBM1's
`exists_chargeCeiling_coarseDetC_eq_exp_sum_localDeterminantC` at `b = b_k ∈ [1 - L⁻¹, 1]`, the
unit-mesh mass `L^{-k} μ`, `Γ = 1`, `b_L = 1/L`, and the bridge
`blockedChamberDiracC_const_eq_smul_blockedOperatorC`,
`coarseDetC_eq_det_terminalFineMaps_coarseOperatorC`; `det K_k = δZ_k = exp(…) ≠ 0`. -/
theorem exists_chargeCeiling_isUnit_det_chamberTwoLevel {γ : Fin 3 → Matrix s s ℂ}
    (hγ : ∀ μ, (γ μ).IsHermitian)
    (hγγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0) {w : Fin 4 → ℝ}
    (hw : ∀ r, ∑ i, w i • bondDirection r i = 0) (hw0 : ∀ i, 0 < w i) {ρ : ℝ} (hρ : 0 < ρ)
    (L : ℕ) [NeZero L] (hL : Odd L) (hL1 : 1 < L) {ε : ℝ} (hε : 0 < ε) :
    ∃ ē₀ : ℝ, 0 < ē₀ ∧ ∃ M₀ : ℝ, ∀ q : ℝ, 0 < q → q ≤ ē₀ →
      ∀ (k M K' : ℕ) [NeZero M] [NeZero K'], 1 ≤ k → L ∣ M → Odd (M / L) → 4 * L < M →
      M₀ ≤ M → 13 ≤ K' → ∀ μ : ℝ, 0 ≤ μ → μ ≤ 1 →
      ∀ B : LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ,
        IsLocallyGaugeBounded (L ^ k) (L * (M * K')) M ((5 * M : ℕ) : ℝ) (q ^ (-1 + ε)) B →
        IsUnit (blockedOperatorC (n := 2) (ZMod.torusCast (L ^ k * (L * (M * K')))) γ w ρ
          (fun x ↦ torusBlockIndex (L ^ k) (L * (M * K')) (siteCast rfl x)) ((L ^ k : ℕ) : ℝ)⁻¹
          (blockPenaltyCoeff L k) μ (linkPhaseC q B) (chamberSitePhase L k q B)).det ∧
        IsUnit (ChamberDirac.terminalFineMaps (coarseOperatorC (n := 2)
          (ZMod.torusCast (L ^ k * (L * (M * K')))) γ w ρ
          (fun x ↦ torusBlockIndex (L ^ k) (L * (M * K')) (siteCast rfl x)) ((L ^ k : ℕ) : ℝ)⁻¹
          (blockPenaltyCoeff L k) μ (linkPhaseC q B) (chamberSitePhase L k q B))
          (blockAverageUnits (s := s) (torusBlockIndex L (M * K'))
            (chamberBlockPhase L k (M * K') q B))
          (blockLiftUnits (s := s) (torusBlockIndex L (M * K'))
            (chamberBlockPhase L k (M * K') q B))
          (1 / (L : ℝ))).det := by
  have hL1' : (1 : ℝ) < L := by exact_mod_cast hL1
  have hL0 : (0 : ℝ) < L := by linarith
  have hb₀ : (0 : ℝ) < 1 - (L : ℝ)⁻¹ := by linarith [inv_lt_one_of_one_lt₀ hL1']
  obtain ⟨ē₀, hē₀, M₀, H⟩ := exists_chargeCeiling_coarseDetC_eq_exp_sum_localDeterminantC
    (n := 2) γ w ρ (by norm_num) hγ hγγ hw hρ hw0 L hL hb₀ (sub_le_self _ (inv_nonneg.2 hL0.le))
    (one_div_pos.2 hL0) hε (s := s)
  refine ⟨ē₀, hē₀, M₀, fun q hq hqē k M K' _ _ hk hLM hodd h4 hM₀ hK' μ hμ0 hμ1 B hB ↦ ?_⟩
  have hLk : 0 < L ^ k := pow_pos (NeZero.pos L) k
  have hη : ((L ^ k : ℕ) : ℝ)⁻¹ ≠ 0 := inv_ne_zero (Nat.cast_ne_zero.2 hLk.ne')
  have hsc : L ^ k * M / L ^ k = M := Nat.mul_div_cancel_left M hLk
  have hNK : L ^ k * M * (L * K') = L ^ k * (L * (M * K')) := by ring
  have hdvd : L * L ^ k ∣ L ^ k * M := by
    rw [mul_comm L]
    exact Nat.mul_dvd_mul_left _ hLM
  have hodd' : Odd (L ^ k * M / (L * L ^ k)) := by
    rw [mul_comm L, Nat.mul_div_mul_left _ _ hLk]
    exact hodd
  have hM1 : 1 ≤ M := Nat.one_le_iff_ne_zero.2 (NeZero.ne M)
  have hK13 : L * (M * 13) ≤ L * (M * K') := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hK')
  have h3 : 3 * M + L ≤ L * (M * K') := by nlinarith
  have hN3 : 3 * (L ^ k * M) + L * L ^ k ≤ L ^ k * (L * (M * K')) := by
    calc 3 * (L ^ k * M) + L * L ^ k = L ^ k * (3 * M + L) := by ring
      _ ≤ L ^ k * (L * (M * K')) := Nat.mul_le_mul_left _ h3
  have hsc4 : 4 * (L * L ^ k) < L ^ k * M := by
    calc 4 * (L * L ^ k) = L ^ k * (4 * L) := by ring
      _ < L ^ k * M := mul_lt_mul_of_pos_left h4 hLk
  have hM : M₀ ≤ ((L ^ k * M / L ^ k : ℕ) : ℝ) := by
    rw [hsc]
    exact hM₀
  have hm0 : 0 ≤ ((L ^ k : ℕ) : ℝ)⁻¹ * μ := mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg _)) hμ0
  have hm1 : ((L ^ k : ℕ) : ℝ)⁻¹ * μ ≤ 1 / (L ^ k : ℕ) := by
    rw [one_div]
    exact mul_le_of_le_one_right (inv_nonneg.2 (Nat.cast_nonneg _)) hμ1
  have hA : IsLocallyGaugeBounded (L ^ k) (L * (M * K')) (L ^ k * M / L ^ k)
      ((5 * (L ^ k * M / L ^ k) : ℕ) : ℝ) (q ^ (-1 + ε))
      (fun l ↦ (fun c ↦ B (LatticeLink.equivCubicalCell.symm c))
        (LatticeLink.equivCubicalCell l)) := by
    rw [hsc]
    simpa only [Equiv.symm_apply_apply] using hB
  obtain ⟨hU, hδ, -⟩ := H (blockPenaltyCoeff L k) (sub_le_blockPenaltyCoeff hL1' hk)
    (blockPenaltyCoeff_le_one hL1' hk) (M * K') k 1 isHermitian_one (one_mul 1)
    (((L ^ k : ℕ) : ℝ)⁻¹ * μ) hm0 hm1 (L ^ k * M) (L * K') hNK hdvd hodd' hN3 hsc4 hM Unit
    (fun _ ↦ ∅) q hq hqē (fun c ↦ B (LatticeLink.equivCubicalCell.symm c)) hA
  have hψ := expPhaseC_nestedPhaseMap_eq_chamberSitePhase L k q B
  rw [blockedChamberDiracC_const_eq_smul_blockedOperatorC (n := 2) γ w ρ
    (ZMod.torusCast (L ^ k * (L * (M * K')))) (EuclideanSpace.torusCoarse (L ^ k) (L * (M * K')))
    1 (EuclideanSpace.torusCoarse L (M * K'))
    (expPhaseC q (coarseTransportMap (ZMod.torusCast (L ^ k * (L * (M * K')))) L k (L * (M * K')))
      (fun c ↦ B (LatticeLink.equivCubicalCell.symm c)))
    (blockPenaltyCoeff L k) μ q L k ZMod.torusLift
    (fun c ↦ B (LatticeLink.equivCubicalCell.symm c)) (chamberSitePhase L k q B) hw hη hψ,
    Matrix.det_smul] at hU
  rw [coarseDetC_eq_det_terminalFineMaps_coarseOperatorC (n := 2) γ w ρ
    (ZMod.torusCast (L ^ k * (L * (M * K')))) (EuclideanSpace.torusCoarse (L ^ k) (L * (M * K')))
    1 (EuclideanSpace.torusCoarse L (M * K'))
    (expPhaseC q (coarseTransportMap (ZMod.torusCast (L ^ k * (L * (M * K')))) L k (L * (M * K')))
      (fun c ↦ B (LatticeLink.equivCubicalCell.symm c)))
    (blockPenaltyCoeff L k) μ q L k ZMod.torusLift
    (fun c ↦ B (LatticeLink.equivCubicalCell.symm c)) (chamberSitePhase L k q B) hw hη
    (1 / (L : ℝ)) hψ] at hδ
  rw [torusBlockIndex_siteCast_rfl_eq_torusCoarse]
  exact ⟨isUnit_of_mul_isUnit_right hU,
    isUnit_iff_ne_zero.2 (hδ.trans_ne (Complex.exp_ne_zero _))⟩

/-- **INV-k at the printed data** (QED3.tex 31a47c5 l.742–745, l.6477–6479, l.10646: the chamber
Dirac matrices `γ_μ = diag(σ_μ, -σ_μ)`, the weights `(6, 6√2, 6√2, 6)`, `ρ > 0`):
`exists_chargeCeiling_isUnit_det_chamberTwoLevel` with its hypotheses on `γ`, `w` discharged. -/
theorem exists_chargeCeiling_isUnit_det_chamberTwoLevel_chamberGamma {ρ : ℝ} (hρ : 0 < ρ)
    (L : ℕ) [NeZero L] (hL : Odd L) (hL1 : 1 < L) {ε : ℝ} (hε : 0 < ε) :
    ∃ ē₀ : ℝ, 0 < ē₀ ∧ ∃ M₀ : ℝ, ∀ q : ℝ, 0 < q → q ≤ ē₀ →
      ∀ (k M K' : ℕ) [NeZero M] [NeZero K'], 1 ≤ k → L ∣ M → Odd (M / L) → 4 * L < M →
      M₀ ≤ M → 13 ≤ K' → ∀ μ : ℝ, 0 ≤ μ → μ ≤ 1 →
      ∀ B : LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ,
        IsLocallyGaugeBounded (L ^ k) (L * (M * K')) M ((5 * M : ℕ) : ℝ) (q ^ (-1 + ε)) B →
        IsUnit (blockedOperatorC (n := 2) (ZMod.torusCast (L ^ k * (L * (M * K'))))
          chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
          (fun x ↦ torusBlockIndex (L ^ k) (L * (M * K')) (siteCast rfl x)) ((L ^ k : ℕ) : ℝ)⁻¹
          (blockPenaltyCoeff L k) μ (linkPhaseC q B) (chamberSitePhase L k q B)).det ∧
        IsUnit (ChamberDirac.terminalFineMaps (coarseOperatorC (n := 2)
          (ZMod.torusCast (L ^ k * (L * (M * K')))) chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
          (fun x ↦ torusBlockIndex (L ^ k) (L * (M * K')) (siteCast rfl x)) ((L ^ k : ℕ) : ℝ)⁻¹
          (blockPenaltyCoeff L k) μ (linkPhaseC q B) (chamberSitePhase L k q B))
          (blockAverageUnits (s := Fin 2 ⊕ Fin 2) (torusBlockIndex L (M * K'))
            (chamberBlockPhase L k (M * K') q B))
          (blockLiftUnits (s := Fin 2 ⊕ Fin 2) (torusBlockIndex L (M * K'))
            (chamberBlockPhase L k (M * K') q B))
          (1 / (L : ℝ))).det := by
  have hγ : ∀ μ, (fromBlocks (pauli μ) 0 0 (-pauli μ) :
      Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ).IsHermitian := fun μ ↦
    (isHermitian_pauli μ).fromBlocks (by simp) (isHermitian_pauli μ).neg
  exact exists_chargeCeiling_isUnit_det_chamberTwoLevel hγ
    (fromBlocks_neg_anticomm pauli_mul_add_pauli_mul) sum_smul_bondDirection_standard
    standardWeights_pos hρ L hL hL1 hε

/-- **The side conditions on the cube side hold for all large `M = L^j`** (QED3.tex 31a47c5
l.7208–7210: `M` a power of `L` with `M ≥ L²`; the frozen typing's
`∀ᶠ M ∈ map (L^·) atTop`): for odd `L ≥ 5` and every threshold `M₀`, eventually `M ≥ 9`,
`L ∣ M`, `M/L` odd, `4 L < M` and `M ≥ M₀`. -/
theorem eventually_chamberInverse_conditions {L : ℕ} (hL : Odd L) (hL5 : 5 ≤ L) (M₀ : ℝ) :
    ∀ᶠ M in Filter.map (L ^ ·) Filter.atTop,
      9 ≤ M ∧ L ∣ M ∧ Odd (M / L) ∧ 4 * L < M ∧ M₀ ≤ (M : ℝ) := by
  have h1 : 1 < L := by omega
  rw [Filter.eventually_map]
  have hT : Tendsto (fun j : ℕ ↦ ((L ^ j : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_pow_atTop_atTop_of_one_lt h1)
  filter_upwards [Filter.eventually_ge_atTop 2, hT.eventually_ge_atTop M₀] with j hj hM
  obtain ⟨i, rfl⟩ : ∃ i, j = i + 2 := ⟨j - 2, by omega⟩
  have hL2 : L ^ (i + 2) = L * (L * L ^ i) := by ring
  have hpos : 0 < L ^ i := pow_pos (by omega) i
  have hLL : 5 * L ≤ L * L := Nat.mul_le_mul_right L hL5
  have hmono : L * L ≤ L * (L * L ^ i) := by
    rw [← mul_assoc]
    exact Nat.le_mul_of_pos_right _ hpos
  refine ⟨?_, ⟨L * L ^ i, hL2⟩, ?_, ?_, hM⟩
  · rw [hL2]
    linarith
  · rw [hL2, Nat.mul_div_cancel_left _ (by omega : 0 < L)]
    exact hL.mul (hL.pow)
  · rw [hL2]
    linarith

/-- **Route step A3c, CLOSED: the invertibility premises of the block integration at the step
background** (QED3.tex 31a47c5 l.10593–10619: "By eq:rg-total-domain-inclusion, `𝒯`, `𝒯 + 𝒵` and
`𝒯 + 𝒵 - dω_k` […] belong to `G̃_k`. The fine and coarse inverse estimates consequently apply to
them"): for a Hermitian Clifford family `γ`, balanced positive weights `w`, `ρ > 0`, odd `L` with
`L^{3/4} ≥ 8/3`, `0 < ε ≤ 1/200`, `0 ≤ α < 1` and the block basis `b` there are a charge ceiling
`ē₀ > 0` and a cube threshold `M₀` such that for every charge `0 < q ≤ ē₀`, level `k ≥ 1`, cube
side `M ≥ 9` (`L ∣ M`, `M/L` odd, `4 L < M`, `M ≥ M₀`), `K' ≥ 13`, `A' ∈ Dom_{k+1}`,
`𝒞' ∈ 𝔛_{k+1}` at the charge `L^{1/2} q`, character `α_χ` and mass `μ ∈ [0, 1]`, `F_∞` and
`K_k = D_k + b_L 𝒜♯𝒜` are invertible at `𝒯 + A_χ = L^{1/2} H_{k+1}^ph A' + 𝒞'_L + A_χ`. No
premise: the reduction `exists_chargeCeiling_isUnit_det_chamberStep_of_inverseEstimates` with its
`hINV` discharged by INV-k (`exists_chargeCeiling_isUnit_det_chamberTwoLevel`). -/
theorem exists_chargeCeiling_isUnit_det_chamberStep {γ : Fin 3 → Matrix s s ℂ}
    (hγ : ∀ μ, (γ μ).IsHermitian)
    (hγγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0) {w : Fin 4 → ℝ}
    (hw : ∀ r, ∑ i, w i • bondDirection r i = 0) (hw0 : ∀ i, 0 < w i) {ρ : ℝ} (hρ : 0 < ρ)
    (L : ℕ) [NeZero L] (hL : Odd L) (hL38 : (8 / 3 : ℝ) ≤ (L : ℝ) ^ (3 / 4 : ℝ)) {ε α : ℝ}
    (hε : 0 < ε) (hε' : ε ≤ 1 / 200) (hα0 : 0 ≤ α) (hα1 : α < 1) {κb : Type*} [Fintype κb]
    (bE : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L)) :
    ∃ ē₀ : ℝ, 0 < ē₀ ∧ ∃ M₀ : ℝ, ∀ q : ℝ, 0 < q → q ≤ ē₀ →
      ∀ (M k K' : ℕ) [NeZero M] [NeZero K'], 1 ≤ k → 9 ≤ M → 13 ≤ K' → L ∣ M →
      Odd (M / L) → 4 * L < M → M₀ ≤ M →
      ∀ A' : LatticeLink (Fin 3 → ZMod (M * K')) (Fin 3) → ℝ,
        A' ∈ chamberPhotonDomain L (k + 1) (M * K') (L * L ^ k) (by ring) M
          ((L : ℝ) ^ (1 / 2 : ℝ) * q) ε α →
      ∀ C' : LatticeLink (Fin 3 → ZMod (L * L ^ k * (M * K'))) (Fin 3) → ℂ,
        C' ∈ differenceDomain (ι := Fin 3) (L * L ^ k)
          (((L : ℝ) ^ (1 / 2 : ℝ) * q) ^ (-1 + 2 * ε))
          (((L : ℝ) ^ (1 / 2 : ℝ) * q) ^ (-1 + 3 * ε)) →
      ∀ (αχ : Set.powersetCard (Fin 3) 1 → ℝ) (μ : ℝ), 0 ≤ μ → μ ≤ 1 →
        IsUnit (blockedOperatorC (n := 2) (ZMod.torusCast (L ^ k * (L * (M * K')))) γ w ρ
          (fun x ↦ torusBlockIndex (L ^ k) (L * (M * K')) (siteCast rfl x)) ((L ^ k : ℕ) : ℝ)⁻¹
          (blockPenaltyCoeff L k) μ
          (linkPhaseC q ((((L : ℝ) ^ (1 / 2 : ℝ) : ℝ) : ℂ) • chamberPhotonField L (k + 1) (M * K')
              (show L ^ k * (L * (M * K')) = L ^ (k + 1) * (M * K') by ring) A' +
            (connectionScale L (L ^ k) (M * K') (C', 0)).1 +
              chamberSeamField (L ^ k * (L * (M * K'))) αχ))
          (chamberSitePhase L k q ((((L : ℝ) ^ (1 / 2 : ℝ) : ℝ) : ℂ) •
              chamberPhotonField L (k + 1) (M * K')
                (show L ^ k * (L * (M * K')) = L ^ (k + 1) * (M * K') by ring) A' +
            (connectionScale L (L ^ k) (M * K') (C', 0)).1 +
              chamberSeamField (L ^ k * (L * (M * K'))) αχ))).det ∧
        IsUnit (ChamberDirac.terminalFineMaps (coarseOperatorC (n := 2)
          (ZMod.torusCast (L ^ k * (L * (M * K')))) γ w ρ
          (fun x ↦ torusBlockIndex (L ^ k) (L * (M * K')) (siteCast rfl x)) ((L ^ k : ℕ) : ℝ)⁻¹
          (blockPenaltyCoeff L k) μ
          (linkPhaseC q ((((L : ℝ) ^ (1 / 2 : ℝ) : ℝ) : ℂ) • chamberPhotonField L (k + 1) (M * K')
              (show L ^ k * (L * (M * K')) = L ^ (k + 1) * (M * K') by ring) A' +
            (connectionScale L (L ^ k) (M * K') (C', 0)).1 +
              chamberSeamField (L ^ k * (L * (M * K'))) αχ))
          (chamberSitePhase L k q ((((L : ℝ) ^ (1 / 2 : ℝ) : ℝ) : ℂ) •
              chamberPhotonField L (k + 1) (M * K')
                (show L ^ k * (L * (M * K')) = L ^ (k + 1) * (M * K') by ring) A' +
            (connectionScale L (L ^ k) (M * K') (C', 0)).1 +
              chamberSeamField (L ^ k * (L * (M * K'))) αχ)))
          (blockAverageUnits (s := s) (torusBlockIndex L (M * K')) (chamberBlockPhase L k (M * K') q
            ((((L : ℝ) ^ (1 / 2 : ℝ) : ℝ) : ℂ) • chamberPhotonField L (k + 1) (M * K')
                (show L ^ k * (L * (M * K')) = L ^ (k + 1) * (M * K') by ring) A' +
              (connectionScale L (L ^ k) (M * K') (C', 0)).1 +
                chamberSeamField (L ^ k * (L * (M * K'))) αχ)))
          (blockLiftUnits (s := s) (torusBlockIndex L (M * K')) (chamberBlockPhase L k (M * K') q
            ((((L : ℝ) ^ (1 / 2 : ℝ) : ℝ) : ℂ) • chamberPhotonField L (k + 1) (M * K')
                (show L ^ k * (L * (M * K')) = L ^ (k + 1) * (M * K') by ring) A' +
              (connectionScale L (L ^ k) (M * K') (C', 0)).1 +
                chamberSeamField (L ^ k * (L * (M * K'))) αχ)))
          (1 / (L : ℝ))).det := by
  have h1L : 1 < L := by
    have := three_le_of_odd_of_le_rpow hL hL38
    omega
  obtain ⟨ē₁, hē₁, H₁⟩ := exists_chargeCeiling_isUnit_det_chamberStep_of_inverseEstimates
    (s := s) L hL hL38 hε hε' hα0 hα1 bE
  obtain ⟨ē₂, hē₂, M₀, H₂⟩ :=
    exists_chargeCeiling_isUnit_det_chamberTwoLevel hγ hγγ hw hw0 hρ L hL h1L hε
  exact ⟨min ē₁ ē₂, lt_min hē₁ hē₂, M₀, fun q hq hqē M k K' _ _ hk hM hK' hLM hodd h4 hM₀ A' hA'
    C' hC' αχ μ hμ0 hμ1 ↦ H₁ q hq (hqē.trans (min_le_left _ _)) M k K' hM hK' A' hA' C' hC' αχ
      γ w ρ μ (H₂ q hq (hqē.trans (min_le_right _ _)) k M K' hk hLM hodd h4 hM₀ hK' μ hμ0 hμ1)⟩

/-- **Route step A3 (the ζ-assembly), CLOSED** (QED3.tex 31a47c5 eq:rg-step-block-transformation
l.10675–10685 with the proof of prop:rg-step-density-identity l.10800–10838 and the invertibility
argument l.10613–10619): for a Hermitian Clifford family `γ`, balanced positive weights `w`,
`ρ > 0`, odd `L` with `L^{3/4} ≥ 8/3`, `0 < ε ≤ 1/200`, `0 ≤ α < 1` and the block basis `b` there
are a charge ceiling `ē₀ > 0` and a cube threshold `M₀` such that for every charge `0 < q ≤ ē₀`,
level `k ≥ 1`, cube side `M ≥ 9` (`L ∣ M`, `M/L` odd, `4 L < M`, `M ≥ M₀`), `K' ≥ 13`,
`N = M K'`, mass `μ ∈ [0, 1]`, character `α_χ`, `A' ∈ Dom_{k+1}`, `𝒞' ∈ 𝔛_{k+1}` at the charge
`L^{1/2} q`, measurable `S`, photon connections `X(ζ)` and even interactions `V(ζ)`, the block
transformation of the densities `𝓕(X(ζ) + 𝒞 + A_χ; V(ζ))` is
`(det D_k(A_χ))⁻¹ e^{c} det K_k(𝒯) • (exp(-⟨Ψ̄', D_{k+1}(𝒯') Ψ'⟩) * ∫_S Φ)` with `Φ(ζ)` the
fluctuation integral `∫ e^{-W̄W} e^{𝓡(Ψ^f; ζ)}`. No premise and no integrability:
`exists_blockTransform_inputDensityAt_chamberStep_eq_smul_exp_mul_setIntegral` (kept alongside)
with `hF`, `hK` from `exists_chargeCeiling_isUnit_det_chamberStep`. -/
theorem exists_chargeCeiling_blockTransform_inputDensityAt_chamberStep_eq_smul_exp_mul_setIntegral
    {γ : Fin 3 → Matrix s s ℂ} (hγ : ∀ μ, (γ μ).IsHermitian)
    (hγγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0) {w : Fin 4 → ℝ}
    (hw : ∀ r, ∑ i, w i • bondDirection r i = 0) (hw0 : ∀ i, 0 < w i) {ρ : ℝ} (hρ : 0 < ρ)
    (L : ℕ) [NeZero L] (hL : Odd L) (hL38 : (8 / 3 : ℝ) ≤ (L : ℝ) ^ (3 / 4 : ℝ)) {ε α : ℝ}
    (hε : 0 < ε) (hε' : ε ≤ 1 / 200) (hα0 : 0 ≤ α) (hα1 : α < 1) {κb : Type*} [Fintype κb]
    (bE : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L)) :
    ∃ ē₀ : ℝ, 0 < ē₀ ∧ ∃ M₀ : ℝ, ∀ q : ℝ, 0 < q → q ≤ ē₀ →
      ∀ (M k K' N : ℕ) [NeZero M] [NeZero K'] [NeZero N], N = M * K' → 1 ≤ k → 9 ≤ M →
      13 ≤ K' → L ∣ M → Odd (M / L) → 4 * L < M → M₀ ≤ M →
      ∀ [LinearOrder ((Fin 3 → ZMod (L * N)) × s)] [LinearOrder ((Fin 3 → ZMod N) × s)]
        (hT' : L * L ^ k * N = L ^ (k + 1) * N) (h : L ^ k * (L * N) = L ^ (k + 1) * N)
        (e : L * L ^ k * N = L ^ k * (L * N)) (μ : ℝ), 0 ≤ μ → μ ≤ 1 →
      ∀ (αχ : Set.powersetCard (Fin 3) 1 → ℝ) (εv ext : ℂ)
        (A' : LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ),
        A' ∈ chamberPhotonDomain L (k + 1) N (L * L ^ k) (by ring) M
          ((L : ℝ) ^ (1 / 2 : ℝ) * q) ε α →
      ∀ C' : LatticeLink (Fin 3 → ZMod (L * L ^ k * N)) (Fin 3) → ℂ,
        C' ∈ differenceDomain (ι := Fin 3) (L * L ^ k)
          (((L : ℝ) ^ (1 / 2 : ℝ) * q) ^ (-1 + 2 * ε))
          (((L : ℝ) ^ (1 / 2 : ℝ) * q) ^ (-1 + 3 * ε)) →
      ∀ {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω) {S : Set Ω}, MeasurableSet S →
      ∀ (X : Ω → LatticeLink (Fin 3 → ZMod (L ^ k * (L * N))) (Fin 3) → ℂ)
        (V : Ω → WeightedEven (Pi.basisFun ℂ (((Fin 3 → ZMod (L * N)) × s) ×ₗ Fin 2)) 1),
      ∃ Φ : Ω → WeightedEven (Pi.basisFun ℂ (((Fin 3 → ZMod N) × s) ×ₗ Fin 2)) 1,
        (∀ ζ, WeightedEven.val _ 1 (Φ ζ) =
          berezinPartial (Pi.basisFun ℂ (((Fin 3 → ZMod (L * N)) × s) ×ₗ Fin 2))
            (ExteriorAlgebra.map (LinearMap.inl ℂ _ _) (IsNilpotent.exp (gaussianForm 1)) *
              ExteriorAlgebra.map (LinearMap.inl ℂ _
                  (((Fin 3 → ZMod N) × s) ×ₗ Fin 2 → ℂ) ∘ₗ
                  pairMap ((ChamberDirac.terminalFineMaps (coarseOperatorC (n := 2)
                    (ZMod.torusCast (L ^ k * (L * N))) γ w ρ
                    (fun x ↦ torusBlockIndex (L ^ k) (L * N) (siteCast rfl x))
                    ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μ
                    (linkPhaseC q ((((L : ℝ) ^ (1 / 2 : ℝ) : ℝ) : ℂ) •
                      chamberPhotonField L (k + 1) N h A' +
                        (connectionScale L (L ^ k) N (C', 0)).1 +
                          chamberSeamField (L ^ k * (L * N)) αχ))
                    (chamberSitePhase L k q ((((L : ℝ) ^ (1 / 2 : ℝ) : ℝ) : ℂ) •
                      chamberPhotonField L (k + 1) N h A' +
                        (connectionScale L (L ^ k) N (C', 0)).1 +
                          chamberSeamField (L ^ k * (L * N)) αχ)))
                    (blockAverageUnits (s := s) (torusBlockIndex L N)
                      (chamberBlockPhase L k N q
                      ((((L : ℝ) ^ (1 / 2 : ℝ) : ℝ) : ℂ) • chamberPhotonField L (k + 1) N h A' +
                        (connectionScale L (L ^ k) N (C', 0)).1 +
                          chamberSeamField (L ^ k * (L * N)) αχ)))
                    (blockLiftUnits (s := s) (torusBlockIndex L N)
                      (chamberBlockPhase L k N q
                      ((((L : ℝ) ^ (1 / 2 : ℝ) : ℝ) : ℂ) • chamberPhotonField L (k + 1) N h A' +
                        (connectionScale L (L ^ k) N (C', 0)).1 +
                          chamberSeamField (L ^ k * (L * N)) αχ)))
                    (1 / (L : ℝ)))⁻¹ᵀ * 1) 1 +
                LinearMap.inr ℂ ((((Fin 3 → ZMod (L * N)) × s) ×ₗ Fin 2 → ℂ)) _ ∘ₗ
                  ((L : ℂ)⁻¹ • pairMap ((1 : Matrix ((Fin 3 → ZMod (L * N)) × s)
                    ((Fin 3 → ZMod (L * N)) × s) ℂ)ᵀ *
                    ChamberDirac.terminalFieldMaps (coarseOperatorC
                    (n := 2) (ZMod.torusCast (L ^ k * (L * N))) γ
                    w ρ
                    (fun x ↦ torusBlockIndex (L ^ k) (L * N) (siteCast rfl x))
                    ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μ
                    (linkPhaseC q ((((L : ℝ) ^ (1 / 2 : ℝ) : ℝ) : ℂ) •
                      chamberPhotonField L (k + 1) N h A' +
                        (connectionScale L (L ^ k) N (C', 0)).1 +
                          chamberSeamField (L ^ k * (L * N)) αχ))
                    (chamberSitePhase L k q ((((L : ℝ) ^ (1 / 2 : ℝ) : ℝ) : ℂ) •
                      chamberPhotonField L (k + 1) N h A' +
                        (connectionScale L (L ^ k) N (C', 0)).1 +
                          chamberSeamField (L ^ k * (L * N)) αχ)))
                    (blockAverageUnits (s := s) (torusBlockIndex L N)
                      (chamberBlockPhase L k N q
                      ((((L : ℝ) ^ (1 / 2 : ℝ) : ℝ) : ℂ) • chamberPhotonField L (k + 1) N h A' +
                        (connectionScale L (L ^ k) N (C', 0)).1 +
                          chamberSeamField (L ^ k * (L * N)) αχ)))
                    (blockLiftUnits (s := s) (torusBlockIndex L N)
                      (chamberBlockPhase L k N q
                      ((((L : ℝ) ^ (1 / 2 : ℝ) : ℝ) : ℂ) • chamberPhotonField L (k + 1) N h A' +
                        (connectionScale L (L ^ k) N (C', 0)).1 +
                          chamberSeamField (L ^ k * (L * N)) αχ)))
                    (1 / (L : ℝ)))ᵀ
                    ((1 : Matrix ((Fin 3 → ZMod (L * N)) × s)
                    ((Fin 3 → ZMod (L * N)) × s) ℂ)ᵀ *
                    ChamberDirac.terminalFieldMaps (coarseOperatorC (n := 2)
                    (ZMod.torusCast (L ^ k * (L * N))) γ w ρ
                    (fun x ↦ torusBlockIndex (L ^ k) (L * N) (siteCast rfl x))
                    ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μ
                    (linkPhaseC q ((((L : ℝ) ^ (1 / 2 : ℝ) : ℝ) : ℂ) •
                      chamberPhotonField L (k + 1) N h A' +
                        (connectionScale L (L ^ k) N (C', 0)).1 +
                          chamberSeamField (L ^ k * (L * N)) αχ))
                    (chamberSitePhase L k q ((((L : ℝ) ^ (1 / 2 : ℝ) : ℝ) : ℂ) •
                      chamberPhotonField L (k + 1) N h A' +
                        (connectionScale L (L ^ k) N (C', 0)).1 +
                          chamberSeamField (L ^ k * (L * N)) αχ)))ᵀ
                    (blockAverageUnits (s := s) (torusBlockIndex L N) fun v ↦
                      (chamberBlockPhase L k N q ((((L : ℝ) ^ (1 / 2 : ℝ) : ℝ) : ℂ) •
                        chamberPhotonField L (k + 1) N h A' +
                          (connectionScale L (L ^ k) N (C', 0)).1 +
                            chamberSeamField (L ^ k * (L * N)) αχ) v)⁻¹)
                    (blockLiftUnits (s := s) (torusBlockIndex L N) fun v ↦
                      (chamberBlockPhase L k N q ((((L : ℝ) ^ (1 / 2 : ℝ) : ℝ) : ℂ) •
                        chamberPhotonField L (k + 1) N h A' +
                          (connectionScale L (L ^ k) N (C', 0)).1 +
                            chamberSeamField (L ^ k * (L * N)) αχ) v)⁻¹)
                    (1 / (L : ℝ)))ᵀ))
                (WeightedEven.val _ 1 (NormedSpace.exp (V ζ + WeightedEven.gaussianFormEven 1
                  (coarseOperatorC (n := 2) (ZMod.torusCast (L ^ k * (L * N))) γ
                    w ρ
                    (fun x ↦ torusBlockIndex (L ^ k) (L * N) (siteCast rfl x))
                    ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μ
                    (linkPhaseC q (X ζ + (connectionScale L (L ^ k) N (C', 0)).1 +
                      chamberSeamField (L ^ k * (L * N)) αχ))
                    (chamberSitePhase L k q (X ζ + (connectionScale L (L ^ k) N (C', 0)).1 +
                      chamberSeamField (L ^ k * (L * N)) αχ)) -
                  coarseOperatorC (n := 2) (ZMod.torusCast (L ^ k * (L * N))) γ
                    w ρ
                    (fun x ↦ torusBlockIndex (L ^ k) (L * N) (siteCast rfl x))
                    ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μ
                    (linkPhaseC q ((((L : ℝ) ^ (1 / 2 : ℝ) : ℝ) : ℂ) •
                      chamberPhotonField L (k + 1) N h A' +
                        (connectionScale L (L ^ k) N (C', 0)).1 +
                          chamberSeamField (L ^ k * (L * N)) αχ))
                    (chamberSitePhase L k q ((((L : ℝ) ^ (1 / 2 : ℝ) : ℝ) : ℂ) •
                      chamberPhotonField L (k + 1) N h A' +
                        (connectionScale L (L ^ k) N (C', 0)).1 +
                          chamberSeamField (L ^ k * (L * N)) αχ)))))))) ∧
      WeightedEven.blockTransform 1 1 1 ν S
          (blockAverageUnits (s := s) (torusBlockIndex L N)
            (chamberBlockPhase L k N q ((((L : ℝ) ^ (1 / 2 : ℝ) : ℝ) : ℂ) •
              chamberPhotonField L (k + 1) N h A' + (connectionScale L (L ^ k) N (C', 0)).1 +
                chamberSeamField (L ^ k * (L * N)) αχ)))
          (blockAverageUnits (s := s) (torusBlockIndex L N) fun v ↦
            (chamberBlockPhase L k N q ((((L : ℝ) ^ (1 / 2 : ℝ) : ℝ) : ℂ) •
              chamberPhotonField L (k + 1) N h A' + (connectionScale L (L ^ k) N (C', 0)).1 +
                chamberSeamField (L ^ k * (L * N)) αχ) v)⁻¹)
          ((((1 : ℝ) / L : ℝ) : ℂ) * (L : ℂ) ^ 3)
          (fun z ↦ (L : ℂ)⁻¹ • Pi.single (toLex (z, 0)) 1)
          (fun z ↦ (L : ℂ)⁻¹ • Pi.single (toLex (z, 1)) 1)
          (fun ζ ↦ inputDensityAt (n := 2) (ZMod.torusCast (L ^ k * (L * N))) γ
            w ρ (fun x ↦ torusBlockIndex (L ^ k) (L * N) (siteCast rfl x))
            ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μ εv (L * N) ext
            (linkPhaseC q (chamberSeamField (L ^ k * (L * N)) αχ))
            (chamberSitePhase L k q (chamberSeamField (L ^ k * (L * N)) αχ))
            (linkPhaseC q (X ζ + (connectionScale L (L ^ k) N (C', 0)).1 +
              chamberSeamField (L ^ k * (L * N)) αχ))
            (chamberSitePhase L k q (X ζ + (connectionScale L (L ^ k) N (C', 0)).1 +
              chamberSeamField (L ^ k * (L * N)) αχ)) (V ζ)) =
        (((coarseOperatorC (n := 2) (ZMod.torusCast (L ^ k * (L * N))) γ
              w ρ (fun x ↦ torusBlockIndex (L ^ k) (L * N) (siteCast rfl x))
              ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μ
              (linkPhaseC q (chamberSeamField (L ^ k * (L * N)) αχ))
              (chamberSitePhase L k q (chamberSeamField (L ^ k * (L * N)) αχ))).det)⁻¹ *
              Complex.exp (-(εv * ((L * N : ℕ) : ℂ) ^ 3) + ext) *
          (ChamberDirac.terminalFineMaps (coarseOperatorC (n := 2)
          (ZMod.torusCast (L ^ k * (L * N))) γ w ρ
          (fun x ↦ torusBlockIndex (L ^ k) (L * N) (siteCast rfl x)) ((L ^ k : ℕ) : ℝ)⁻¹
          (blockPenaltyCoeff L k) μ
          (linkPhaseC q ((((L : ℝ) ^ (1 / 2 : ℝ) : ℝ) : ℂ) • chamberPhotonField L (k + 1) N h A' +
            (connectionScale L (L ^ k) N (C', 0)).1 + chamberSeamField (L ^ k * (L * N)) αχ))
          (chamberSitePhase L k q ((((L : ℝ) ^ (1 / 2 : ℝ) : ℝ) : ℂ) •
              chamberPhotonField L (k + 1) N h A' +
            (connectionScale L (L ^ k) N (C', 0)).1 + chamberSeamField (L ^ k * (L * N)) αχ)))
          (blockAverageUnits (s := s) (torusBlockIndex L N) (chamberBlockPhase L k N q
            ((((L : ℝ) ^ (1 / 2 : ℝ) : ℝ) : ℂ) • chamberPhotonField L (k + 1) N h A' +
              (connectionScale L (L ^ k) N (C', 0)).1 + chamberSeamField (L ^ k * (L * N)) αχ)))
          (blockLiftUnits (s := s) (torusBlockIndex L N) (chamberBlockPhase L k N q
            ((((L : ℝ) ^ (1 / 2 : ℝ) : ℝ) : ℂ) • chamberPhotonField L (k + 1) N h A' +
              (connectionScale L (L ^ k) N (C', 0)).1 + chamberSeamField (L ^ k * (L * N)) αχ)))
          (1 / (L : ℝ))).det) •
          (NormedSpace.exp (WeightedEven.gaussianFormEven 1 (coarseOperatorC (n := 2)
              (ZMod.torusCast (L * L ^ k * N)) γ w ρ
              (fun x ↦ torusBlockIndex (L ^ (k + 1)) N (siteCast hT' x)) ((L ^ (k + 1) : ℕ) : ℝ)⁻¹
              (blockPenaltyCoeff L (k + 1)) (L * μ)
              (linkPhaseC ((L : ℝ) ^ (1 / 2 : ℝ) * q) (chamberPhotonField L (k + 1) N hT' A' + C' +
                chamberSeamField (L * L ^ k * N) ((L : ℝ) ^ (-(1 / 2) : ℝ) • αχ)))
              (chamberSitePhase L (k + 1) ((L : ℝ) ^ (1 / 2 : ℝ) * q)
                (chamberPhotonField L (k + 1) N hT' A' + C' +
                  chamberSeamField (L * L ^ k * N) ((L : ℝ) ^ (-(1 / 2) : ℝ) • αχ))))) *
            ∫ ζ in S, Φ ζ ∂ν) := by
  have h1L : 1 < L := by
    have := three_le_of_odd_of_le_rpow hL hL38
    omega
  obtain ⟨ē₀, hē₀, M₀, H⟩ :=
    exists_chargeCeiling_isUnit_det_chamberStep hγ hγγ hw hw0 hρ L hL hL38 hε hε' hα0 hα1 bE
  refine ⟨ē₀, hē₀, M₀, fun q hq hqē M k K' N _ _ _ hN hk hM hK' hLM hodd h4 hM₀ _ _ hT' h e μ
    hμ0 hμ1 αχ εv ext A' hA' C' hC' Ω _ ν S hS X V ↦ ?_⟩
  subst hN
  have hFK := H q hq hqē M k K' hk hM hK' hLM hodd h4 hM₀ A' hA' C' hC' αχ μ hμ0 hμ1
  exact exists_blockTransform_inputDensityAt_chamberStep_eq_smul_exp_mul_setIntegral L k (M * K')
    h1L hk hT' h e γ w ρ μ q αχ εv ext A' C' ν hS X V hFK.1 hFK.2

end Inverse

end AbelianGauge
