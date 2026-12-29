/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberLevelZeroStepDeterminant
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberStepDeterminantQuotient

/-!
# The determinant quotient of the step at level zero

Route step B4 of `thm:rgnl-current-step` at `k = 0` (QED3.tex 31a47c5 l.12819–12825:
"eq:local-determinant-quotient gives `δZ_k(B)/δZ_k(0) = exp {∑_X δE_k^det(X; 𝒜, 𝒞) +
∑_X E_k^det(X, 𝒞)}`", at `k = 0`; eq:local-determinant-quotient l.8289–8292; `δE_k^det`,
`E_k^det` l.12639–12645; `δZ_0 = det K_0 = det F_0`, l.10265–10271), a NEW statement: the `k ≥ 1`
statement `exists_chargeCeiling_det_div_det_eq_exp_sum_determinantShift` goes through the coarse
determinant of the photon sites and needs `1 ≤ k`; at level zero `δZ_0` is the determinant of
the fine operator `F_0 = D_0 + b_L 𝒜_0♯ 𝒜_0` of the chamber modes.

* `AbelianGauge.det_chamberDiracC_add_smul_blockMeanUnits_eq_det_terminalFineMaps`: FBM1's
  `δZ_0(A) = det F_0(A)` at the step data (`chamberDiracC` at `e^{iqA}`, the transported coarse
  mean of `torusCoarse` with the nested phases of depth one) is the determinant of the level-zero
  `F_0` of the step (the chamber blocks of `(EX₀)`, the one-step phases `χ_B`).
* `AbelianGauge.exists_chargeCeiling_levelZero_det_div_det_eq_exp_sum_determinantShift` (B4₀): at
  the printed data there are a charge ceiling `ē₀ > 0` and a cube threshold `M₀` such that for
  every charge `0 < q ≤ ē₀`, cube side `M` (`L ∣ M`, `M/L` odd, `4 L < M`, `M ≥ M₀`), `K' ≥ 13`,
  unit-mesh mass `μ ∈ [0, 1]`, real character `α_χ` and connections `𝒜, 𝒞` with
  `𝒜 + 𝒞 + A_χ ∈ G̃_0`, `det F_0(𝒜 + 𝒞 + A_χ) / det F_0(A_χ) = exp (∑_X δE_0^det(X; 𝒜, 𝒞) +
  ∑_X E_0^det(X, 𝒞))` with `E^d_0 = chamberDeterminantTerm … 0` (lane C9), in the frame of the
  `k ≥ 1` statement (one charge ceiling and one cube threshold; the carrier's FBM1 Proposition 6.1
  at level zero is not the source statement: periodic boundary, carrier threshold, Divergences
  DEF-W111-CHAR, DEF-W111-SCALE); the print's reference `δZ_0(0)` (antiperiodic) is the
  carrier's `det F_0(A_χ)`. Proof: FBM1 Proposition 6.1 at level zero
  (`exists_chargeCeiling_localDeterminantExpansion_levelZero`), the bridge above, the real
  character (`chamberDeterminantTerm_eq_add_seam`) and the telescope
  (`exp_sum_determinantShift_add_sum_externalDeterminant`).
* `AbelianGauge.isLocallyGaugeBounded_levelZero_chamberSeamField`: the domain hypothesis of B4₀
  holds at `𝒜 = 𝒞 = 0` (the boundary character lies in `G̃_0`).

## References

* QED3.tex 31a47c5: prop:local-determinant-expansion l.8280–8297; l.10265–10274;
  l.12639–12645; l.12819–12825.
-/

@[expose] public section

noncomputable section

open Finset Matrix LatticeGauge LatticeGauge.Abelian
open scoped Kronecker

namespace AbelianGauge

open AffineSignedPerm Extraction

section Bridge

variable (L : ℕ) [NeZero L] (N : ℕ) [NeZero N]

/-- **FBM1's `δZ_0` at the step data is the level-zero `det F_0` of the step** (QED3.tex 31a47c5
l.10265–10274, `δZ_0(B) = det K_0(B) = det F_0(B)`; eq:level-zero-covariance l.7730–7732): on the
level-zero torus `(ℤ/L^0 (L N))³`, the determinant of FBM1's
`F_0(A) = D_A + m + L⁻¹ P_L(A)` at `A = B ∘ equivCubicalCell⁻¹` (the chamber Dirac operator at
`e^{iqA}` with the mass `m + ρ/2 ∑ w`, the coarse mean of `torusCoarse L N ∘ torusCoarse 1 (L N)`
with the nested phases of depth one) is `det (D_0(B) + b_L 𝒜_0♯ 𝒜_0)` with the chamber blocks
`x ↦ ⌊x / L⌋` and the one-step phases `χ_B` of the step, `b_L = 1/L`. -/
theorem det_chamberDiracC_add_smul_blockMeanUnits_eq_det_terminalFineMaps
    (h₀ : L ^ 0 * (L * N) = L * N) (ρ m q : ℝ)
    (B : LatticeLink (Fin 3 → ZMod (L ^ 0 * (L * N))) (Fin 3) → ℂ) :
    (chamberDiracC (ZMod.torusCast (L ^ 0 * (L * N))) (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ))
        ![6, 6 * √2, 6 * √2, 6] ρ (m + ρ / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) i)
        (expLinkC q fun c ↦ B (LatticeLink.equivCubicalCell.symm c)) +
      (((L : ℝ)⁻¹ : ℝ) : ℂ) • blockMeanUnits (s := Fin 2 ⊕ Fin 2)
        (fun v : (Fin 3 → ZMod (L ^ 0 * (L * N))) × SignedPerm (Fin 3) ↦
          EuclideanSpace.torusCoarse L N (EuclideanSpace.torusCoarse (L ^ 0) (L * N) v.1))
        (expPhaseC q (nestedPhaseMap (ZMod.torusCast (L ^ 0 * (L * N))) L 1 ZMod.torusLift)
          fun c ↦ B (LatticeLink.equivCubicalCell.symm c))).det =
      (ChamberDirac.terminalFineMaps
        (∑ i, bondDifferenceC (n := 2) (ZMod.torusCast (L ^ 0 * (L * N))) chamberGamma
          ![6, 6 * √2, 6 * √2, 6] ρ (linkPhaseC q B) i + (m : ℂ) • 1)
        (blockAverageUnits (s := Fin 2 ⊕ Fin 2)
          (fun v : ChamberSite (L ^ 0 * (L * N)) ↦ torusBlockIndex L N (siteCast h₀ v.1))
          fun v ↦ chamberBlockPhase L 0 N q B (siteCast h₀ v.1))
        (blockLiftUnits (s := Fin 2 ⊕ Fin 2)
          (fun v : ChamberSite (L ^ 0 * (L * N)) ↦ torusBlockIndex L N (siteCast h₀ v.1))
          fun v ↦ chamberBlockPhase L 0 N q B (siteCast h₀ v.1))
        (1 / (L : ℝ))).det := by
  have h : L ^ 0 * (L * N) = L ^ (0 + 1) * N := by ring
  have hD : chamberDiracC (ZMod.torusCast (L ^ 0 * (L * N)))
      (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ)) ![6, 6 * √2, 6 * √2, 6] ρ
      (m + ρ / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) i)
      (expLinkC q fun c ↦ B (LatticeLink.equivCubicalCell.symm c)) =
      ∑ i, bondDifferenceC (n := 2) (ZMod.torusCast (L ^ 0 * (L * N))) chamberGamma
        ![6, 6 * √2, 6 * √2, 6] ρ (linkPhaseC q B) i + (m : ℂ) • 1 := by
    rw [add_comm m]
    exact chamberDiracC_eq_sum_bondDifferenceC_add_mass (n := 2)
      (ZMod.torusCast (L ^ 0 * (L * N))) chamberGamma _ ρ m _ sum_smul_bondDirection_standard
  have hβ : (fun v : (Fin 3 → ZMod (L ^ 0 * (L * N))) × SignedPerm (Fin 3) ↦
      EuclideanSpace.torusCoarse L N (EuclideanSpace.torusCoarse (L ^ 0) (L * N) v.1)) =
      fun v : ChamberSite (L ^ 0 * (L * N)) ↦ torusBlockIndex L N (siteCast h₀ v.1) := by
    funext v
    have H := torusBlockIndex_torusBlockIndex_siteCast L 0 N rfl h v.1
    rw [siteCast_rfl] at H
    exact H.trans (torusBlockIndex_pow_zero_add_one_siteCast L N h₀ h v.1)
  have hψ : expPhaseC q (nestedPhaseMap (ZMod.torusCast (L ^ 0 * (L * N))) L 1 ZMod.torusLift)
      (fun c ↦ B (LatticeLink.equivCubicalCell.symm c)) =
      fun v : ChamberSite (L ^ 0 * (L * N)) ↦ chamberBlockPhase L 0 N q B (siteCast h₀ v.1) := by
    rw [expPhaseC_nestedPhaseMap_eq_chamberSitePhase L 1 q B]
    funext v
    exact chamberSitePhase_zero_add_one_siteCast L N rfl h₀ q B v.1
  rw [ChamberDirac.terminalFineMaps, blockLiftUnits_mul_blockAverageUnits, hD, hβ, hψ, one_div]

end Bridge

section Quotient

variable {ρ : ℝ}

/-- **B4 at level zero: the determinant quotient of the step** (QED3.tex 31a47c5 l.12819–12825 at
`k = 0`: "eq:local-determinant-quotient gives `δZ_k(B)/δZ_k(0) = exp {∑_X δE_k^det(X; 𝒜, 𝒞) +
∑_X E_k^det(X, 𝒞)}`"; eq:local-determinant-quotient l.8289–8292; `δE_0^det`, `E_0^det`
l.12639–12645; `δZ_0 = det F_0`, l.10265–10274). At the printed data (`γ_μ = diag(σ_μ, -σ_μ)`,
weights `(6, 6√2, 6√2, 6)`, `0 < ρ ≤ 1`, odd `L > 1`, `ε > 0`) there are a charge ceiling
`ē₀ > 0` and a cube threshold `M₀`, fixed by `(ρ, L, ε)` before the side and the connection, such
that for every charge `0 < q ≤ ē₀`, cube side `M` (`L ∣ M`, `M/L` odd, `4 L < M`, `M ≥ M₀`),
`K' ≥ 13`, unit-mesh mass `μ ∈ [0, 1]`, real character `α_χ` (`e^{2 i q α_χ} = 1`; the step's
antiperiodic one is real) and connections `𝒜, 𝒞` of the level-zero torus with
`𝒜 + 𝒞 + A_χ ∈ G̃_0` (bound `q^{-1+ε}`, enlargement `5 M`):
`det F_0(𝒜 + 𝒞 + A_χ) / det F_0(A_χ) = exp (∑_{X ∈ 𝒫_0} δE_0^det(X; 𝒜, 𝒞) + ∑_{X ∈ 𝒫_0}
E_0^det(X, 𝒞))` with `E^d_0 = chamberDeterminantTerm … 0` (lane C9) and `F_0` the level-zero
operator of the step (the chamber blocks of `(EX₀)`, `b_L = 1/L`). The frame is that of the
`k ≥ 1` twin `exists_chargeCeiling_det_div_det_eq_exp_sum_determinantShift`: one charge ceiling and
one cube threshold fixed by `(ρ, L, ε)` before the side and the connection (the regime of
prop:local-determinant-expansion, whose constants the carrier's FBM1 Proposition 6.1 at level zero
fixes, `exists_chargeCeiling_localDeterminantExpansion_levelZero`, not the source statement: the
periodic boundary and the carrier's threshold, Divergences DEF-W111-CHAR, DEF-W111-SCALE); the
print's reference `δZ_0(0)` (antiperiodic) is the carrier's `det F_0(A_χ)`. -/
theorem exists_chargeCeiling_levelZero_det_div_det_eq_exp_sum_determinantShift (hρ : 0 < ρ)
    (hρ1 : ρ ≤ 1) (L : ℕ) [NeZero L] (hL : Odd L) (hL1 : 1 < L) {ε : ℝ} (hε : 0 < ε) :
    ∃ ē₀ : ℝ, 0 < ē₀ ∧ ∃ M₀ : ℝ, ∀ q : ℝ, 0 < q → q ≤ ē₀ →
      ∀ (M K' : ℕ) [NeZero M] [NeZero K'], L ∣ M → Odd (M / L) → 4 * L < M → M₀ ≤ M →
      13 ≤ K' → ∀ μ : ℝ, 0 ≤ μ → μ ≤ 1 → ∀ αχ : Set.powersetCard (Fin 3) 1 → ℝ,
      (∀ I, Complex.exp (Complex.I * q * αχ I) ^ 2 = 1) →
      ∀ 𝒜 𝒞 : LatticeLink (Fin 3 → ZMod (L ^ 0 * (L * (M * K')))) (Fin 3) → ℂ,
        IsLocallyGaugeBounded (L ^ 0) (L * (M * K')) M ((5 * M : ℕ) : ℝ) (q ^ (-1 + ε))
          (𝒜 + 𝒞 + chamberSeamField (L ^ 0 * (L * (M * K'))) αχ) →
        (ChamberDirac.terminalFineMaps
          (∑ i, bondDifferenceC (n := 2) (ZMod.torusCast (L ^ 0 * (L * (M * K')))) chamberGamma
            ![6, 6 * √2, 6 * √2, 6] ρ
            (linkPhaseC q (𝒜 + 𝒞 + chamberSeamField (L ^ 0 * (L * (M * K'))) αχ)) i +
              (μ : ℂ) • 1)
          (blockAverageUnits (s := Fin 2 ⊕ Fin 2)
            (fun v : ChamberSite (L ^ 0 * (L * (M * K'))) ↦ torusBlockIndex L (M * K')
              (siteCast (show L ^ 0 * (L * (M * K')) = L * (M * K') by ring) v.1))
            fun v ↦ chamberBlockPhase L 0 (M * K') q
              (𝒜 + 𝒞 + chamberSeamField (L ^ 0 * (L * (M * K'))) αχ)
              (siteCast (show L ^ 0 * (L * (M * K')) = L * (M * K') by ring) v.1))
          (blockLiftUnits (s := Fin 2 ⊕ Fin 2)
            (fun v : ChamberSite (L ^ 0 * (L * (M * K'))) ↦ torusBlockIndex L (M * K')
              (siteCast (show L ^ 0 * (L * (M * K')) = L * (M * K') by ring) v.1))
            fun v ↦ chamberBlockPhase L 0 (M * K') q
              (𝒜 + 𝒞 + chamberSeamField (L ^ 0 * (L * (M * K'))) αχ)
              (siteCast (show L ^ 0 * (L * (M * K')) = L * (M * K') by ring) v.1))
          (1 / (L : ℝ))).det /
        (ChamberDirac.terminalFineMaps
          (∑ i, bondDifferenceC (n := 2) (ZMod.torusCast (L ^ 0 * (L * (M * K')))) chamberGamma
            ![6, 6 * √2, 6 * √2, 6] ρ
            (linkPhaseC q (chamberSeamField (L ^ 0 * (L * (M * K'))) αχ)) i + (μ : ℂ) • 1)
          (blockAverageUnits (s := Fin 2 ⊕ Fin 2)
            (fun v : ChamberSite (L ^ 0 * (L * (M * K'))) ↦ torusBlockIndex L (M * K')
              (siteCast (show L ^ 0 * (L * (M * K')) = L * (M * K') by ring) v.1))
            fun v ↦ chamberBlockPhase L 0 (M * K') q
              (chamberSeamField (L ^ 0 * (L * (M * K'))) αχ)
              (siteCast (show L ^ 0 * (L * (M * K')) = L * (M * K') by ring) v.1))
          (blockLiftUnits (s := Fin 2 ⊕ Fin 2)
            (fun v : ChamberSite (L ^ 0 * (L * (M * K'))) ↦ torusBlockIndex L (M * K')
              (siteCast (show L ^ 0 * (L * (M * K')) = L * (M * K') by ring) v.1))
            fun v ↦ chamberBlockPhase L 0 (M * K') q
              (chamberSeamField (L ^ 0 * (L * (M * K'))) αχ)
              (siteCast (show L ^ 0 * (L * (M * K')) = L * (M * K') by ring) v.1))
          (1 / (L : ℝ))).det =
          Complex.exp (∑ X ∈ connectedPolymers (L * K'),
              determinantShift (chamberDeterminantTerm ρ L M K' 0 μ q αχ) X (𝒜, 𝒞) +
            ∑ X ∈ connectedPolymers (L * K'),
              externalDeterminant (chamberDeterminantTerm ρ L M K' 0 μ q αχ) X 𝒞) := by
  obtain ⟨_γd, -, a', -, M₁, H⟩ :=
    exists_chargeCeiling_localDeterminantExpansion_levelZero ρ hρ hρ1 L hL hL1 hε
  obtain ⟨ē₀, hē₀, H⟩ := H 0 le_rfl 2 (by norm_num)
  refine ⟨ē₀, hē₀, M₁ * Real.exp (27 * 2), fun q hq hqē M K' _ _ hLM hodd h4 hM₀ hK' μ hμ0 hμ1
    αχ hχ 𝒜 𝒞 hB ↦ ?_⟩
  have hNK : M * (L * K') = L ^ 0 * (L * (M * K')) := by ring
  have hK13 : L * (M * 13) ≤ L * (M * K') := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hK')
  have h3 : 3 * M + L ≤ L ^ 0 * (L * (M * K')) := by
    rw [pow_zero, one_mul]
    nlinarith
  have h13 : 13 ≤ L * (M * K') / (L * M) := by
    rw [show L * (M * K') = L * M * K' by ring,
      Nat.mul_div_cancel_left K' (Nat.mul_pos (NeZero.pos L) (NeZero.pos M))]
    exact hK'
  have hχ₀ : IsLocallyGaugeBounded (L ^ 0) (L * (M * K')) M ((5 * M : ℕ) : ℝ)
      (q ^ (-1 + ε)) (chamberSeamField (L ^ 0 * (L * (M * K'))) αχ) := by
    have h0 := (Extraction.isLocallyGaugeBounded_of_forall_norm_le (ι := Fin 3)
      (n := L ^ 0) (N := L * (M * K')) (M := M) (R := ((5 * M : ℕ) : ℝ))
      (C := (0 : LatticeLink (Fin 3 → ZMod (L ^ 0 * (L * (M * K')))) (Fin 3) → ℂ))
      (t := q ^ (-1 + ε)) fun _ ↦ by
        simpa using Real.rpow_nonneg hq.le (-1 + ε)).add_seam_of_thirteen_le
      (L := L) (by omega) ⟨K', by ring⟩ h13 αχ
    rw [zero_add] at h0
    exact h0
  have hA₁ : IsLocallyGaugeBounded (L ^ 0) (L * (M * K')) M ((5 * M : ℕ) : ℝ) (q ^ (-1 + ε))
      (fun l ↦ (fun c : CubicalCell (Fin 3 → ZMod (L ^ 0 * (L * (M * K')))) (Fin 3) 1 ↦
        (𝒜 + 𝒞 + chamberSeamField (L ^ 0 * (L * (M * K'))) αχ :
          LatticeLink (Fin 3 → ZMod (L ^ 0 * (L * (M * K')))) (Fin 3) → ℂ)
          (LatticeLink.equivCubicalCell.symm c)) (LatticeLink.equivCubicalCell l)) := by
    simpa only [Equiv.symm_apply_apply] using hB
  have hA₀ : IsLocallyGaugeBounded (L ^ 0) (L * (M * K')) M ((5 * M : ℕ) : ℝ) (q ^ (-1 + ε))
      (fun l ↦ (fun c : CubicalCell (Fin 3 → ZMod (L ^ 0 * (L * (M * K')))) (Fin 3) 1 ↦
        chamberSeamField (L ^ 0 * (L * (M * K'))) αχ
          (LatticeLink.equivCubicalCell.symm c)) (LatticeLink.equivCubicalCell l)) := by
    simpa only [Equiv.symm_apply_apply] using hχ₀
  have hM : M₁ * Real.exp (27 * 2) ≤ (M : ℝ) := hM₀
  obtain ⟨-, -, hD₁, -⟩ := H (32 * a' * Real.exp (27 * 2)) 0 0 le_rfl le_rfl (M * K') μ hμ0 hμ1
    M (L * K') hNK hLM hodd h3 h4 hM q hq hqē
    (fun c : CubicalCell (Fin 3 → ZMod (L ^ 0 * (L * (M * K')))) (Fin 3) 1 ↦
      (𝒜 + 𝒞 + chamberSeamField (L ^ 0 * (L * (M * K'))) αχ :
        LatticeLink (Fin 3 → ZMod (L ^ 0 * (L * (M * K')))) (Fin 3) → ℂ)
        (LatticeLink.equivCubicalCell.symm c)) hA₁
  obtain ⟨-, -, hD₀, -⟩ := H (32 * a' * Real.exp (27 * 2)) 0 0 le_rfl le_rfl (M * K') μ hμ0 hμ1
    M (L * K') hNK hLM hodd h3 h4 hM q hq hqē
    (fun c : CubicalCell (Fin 3 → ZMod (L ^ 0 * (L * (M * K')))) (Fin 3) 1 ↦
      chamberSeamField (L ^ 0 * (L * (M * K'))) αχ
        (LatticeLink.equivCubicalCell.symm c)) hA₀
  have hquot := div_eq_exp_sub_of_div_eq_exp hD₁ hD₀
  have e₁ := det_chamberDiracC_add_smul_blockMeanUnits_eq_det_terminalFineMaps L (M * K')
    (show L ^ 0 * (L * (M * K')) = L * (M * K') by ring) ρ μ q
    (𝒜 + 𝒞 + chamberSeamField (L ^ 0 * (L * (M * K'))) αχ)
  have e₀ := det_chamberDiracC_add_smul_blockMeanUnits_eq_det_terminalFineMaps L (M * K')
    (show L ^ 0 * (L * (M * K')) = L * (M * K') by ring) ρ μ q
    (chamberSeamField (L ^ 0 * (L * (M * K'))) αχ)
  beta_reduce at hquot
  rw [e₁, e₀] at hquot
  refine exp_sum_determinantShift_add_sum_externalDeterminant _ _ (𝒜, 𝒞) ?_
  rw [hquot]
  congr 1
  rw [← sum_sub_distrib]
  refine Finset.sum_congr ?_ fun X _ ↦ ?_
  · ext X
    simp only [mem_filter, mem_univ, true_and, mem_connectedPolymers]
  · rw [chamberDeterminantTerm_eq_add_seam hχ, chamberDeterminantTerm_eq_add_seam hχ,
      sub_sub_sub_cancel_right]
    congr 2
    · funext c
      simp only [Pi.add_apply, chamberSeamField, Equiv.apply_symm_apply]
    · funext c
      simp only [Pi.add_apply, Pi.zero_apply, chamberSeamField, Equiv.apply_symm_apply, zero_add]

/-- **Witness of the domain hypothesis of B4 at level zero**: the boundary character lies in
`G̃_0` at every charge, i.e. the hypothesis of
`exists_chargeCeiling_levelZero_det_div_det_eq_exp_sum_determinantShift` holds at `𝒜 = 𝒞 = 0`
for every side `M > 4 L`, `L > 1`, `K' ≥ 13`, charge `q > 0`, bound `q^{-1+ε}` and character
(QED3.tex 31a47c5 l.7208–7209; `IsLocallyGaugeBounded.add_seam_of_thirteen_le`). -/
theorem isLocallyGaugeBounded_levelZero_chamberSeamField (L M K' : ℕ) [NeZero L] [NeZero M]
    [NeZero K'] (hL1 : 1 < L) (h4 : 4 * L < M) (hK' : 13 ≤ K') {q ε : ℝ} (hq : 0 < q)
    (αχ : Set.powersetCard (Fin 3) 1 → ℝ) :
    IsLocallyGaugeBounded (L ^ 0) (L * (M * K')) M ((5 * M : ℕ) : ℝ) (q ^ (-1 + ε))
      ((0 : LatticeLink (Fin 3 → ZMod (L ^ 0 * (L * (M * K')))) (Fin 3) → ℂ) + 0 +
        chamberSeamField (L ^ 0 * (L * (M * K'))) αχ) := by
  have h13 : 13 ≤ L * (M * K') / (L * M) := by
    rw [show L * (M * K') = L * M * K' by ring,
      Nat.mul_div_cancel_left K' (Nat.mul_pos (NeZero.pos L) (NeZero.pos M))]
    exact hK'
  have h0 := (Extraction.isLocallyGaugeBounded_of_forall_norm_le (ι := Fin 3)
    (n := L ^ 0) (N := L * (M * K')) (M := M) (R := ((5 * M : ℕ) : ℝ))
    (C := (0 : LatticeLink (Fin 3 → ZMod (L ^ 0 * (L * (M * K')))) (Fin 3) → ℂ))
    (t := q ^ (-1 + ε)) fun _ ↦ by
      simpa using Real.rpow_nonneg hq.le (-1 + ε)).add_seam_of_thirteen_le
    (L := L) (by omega) ⟨K', by ring⟩ h13 αχ
  rw [add_zero]
  exact h0

end Quotient

end AbelianGauge
