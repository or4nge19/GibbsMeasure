/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberStepDeterminant
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberDeterminantTerm
public import GibbsMeasure.Model.ChamberDirac.LocalDeterminantExpansion
public import GibbsMeasure.Model.ChamberDirac.DeterminantSmallFieldGain

/-!
# The determinant quotient of the step

The determinant factor of the proof of `thm:rgnl-current-step` (QED3.tex 31a47c5 l.12819–12825):
"eq:local-determinant-quotient gives `δZ_k(B) / δZ_k(0) = exp {∑_X δE_k^det(X; A, 𝒞) +
∑_X E_k^det(X, 𝒞)}`", `B = A + 𝒞` (l.12746), with `δE_k^det`, `E_k^det` of l.12639–12645 and
FBM1's `E^d_k` (eq:local-determinant-definition l.8255–8272). In the carrier the print's
antiperiodic zero connection is the periodic torus with the seam `A_χ` (`chamberSeamField`), the
step's `δZ_k(B) = det K_k(B)` (l.10274) is `det (D_k + b_L 𝒜♯𝒜)` at `B + A_χ`, and `E^d_k` is
lane C9's `chamberDeterminantTerm`, the term of `stepActivity` and `chamberExternalStep`.

* `div_eq_exp_sub_of_div_eq_exp`: two quotients over one reference give the quotient of the
  numerators (the reference and the second numerator are nonzero because the quotients are).
* `coarseDetC_chamber_eq_det_chamberTwoLevel`: FBM1's `δZ_k` at the printed data (unit-mesh mass
  `L^{-k} μ`, `Γ = γ₅`, `b = b_k`, `b_L = L⁻¹`, transported mean `P_L(B)`) is `det K_k(B)` (the
  bridge `coarseDetC_eq_det_terminalFineMaps_coarseOperatorC`).
* **`exists_chargeCeiling_det_div_det_eq_exp_sum_determinantShift`** (route step B4): one charge
  ceiling and one cube threshold such that at every level `k ≥ 1`, for every real character and
  every `(𝒜, 𝒞)` with `𝒜 + 𝒞 + A_χ ∈ G̃_k`,
  `det K_k(𝒜 + 𝒞 + A_χ) / det K_k(A_χ) = exp (∑_X δE_k^det(X; 𝒜, 𝒞) + ∑_X E_k^det(X, 𝒞))`, the
  sums over the polymers `𝒫_k` (`connectedPolymers`). Proof: FBM1's second identity
  (`exists_chargeCeiling_localDeterminantExpansion_pos_level`, periodic reference `0`) at
  `𝒜 + 𝒞 + A_χ` and at `A_χ`, divided; C9's `chamberDeterminantTerm_eq_add_seam`; the telescoping
  `exp_sum_determinantShift_add_sum_externalDeterminant`.
* `exists_chargeCeiling_det_div_det_eq_exp_sum_determinantShift_chamberStep`: B4 at the step's
  background `𝒜 = L^{1/2} H_{k+1}^ph A'`, `𝒞 = 𝒞'_L` for every `A' ∈ Dom_{k+1}`, `𝒞' ∈ 𝔛_{k+1}`.
* `exists_chargeCeiling_inv_det_mul_det_eq_inv_det_mul_exp_chamberStep`: with route step A6, the
  ζ-free determinant factor of the block integration `(det D_k(A_χ))⁻¹ det K_k(𝒯)` is
  `(det D_{k+1}(A'_χ))⁻¹ exp (∑_X δE_k^det + ∑_X E_k^det)` (l.10872–10875 with l.12819–12825).
* `exists_chamberDeterminantQuotient_data`: the hypotheses of B4 are jointly satisfiable with an
  antiperiodic character and a nonzero connection.

The bounds on `δE_k^det` and `𝓛 δE_k^det` (eq:local-determinant-bound,
eq:rgnl-reblocked-determinant) are lane C9's (`ChamberDeterminantTerm`); they are not part of the
quotient. The boundary is the carrier's periodic one with the seam in the connection (Divergences
DEF-W111-CHAR) and the threshold is the carrier's (DEF-W111-SCALE).

## References

* QED3.tex 31a47c5: prop:local-determinant-expansion l.8278–8296 (eq:local-determinant-quotient
  l.8289–8292, proof l.8382–8398), l.10274, l.10515–10547, l.12639–12645, l.12819–12825.
-/

@[expose] public section

noncomputable section

open Finset Matrix LatticeGauge LatticeGauge.Abelian EuclideanSpace
open scoped Kronecker

namespace AbelianGauge

open AffineSignedPerm Extraction

/-- **Two quotients over one reference**: if `a / c = e^x` and `b / c = e^y` then
`a / b = e^{x - y}`; `c ≠ 0` and `b ≠ 0` follow from the quotients being exponentials. -/
theorem div_eq_exp_sub_of_div_eq_exp {a b c x y : ℂ} (ha : a / c = Complex.exp x)
    (hb : b / c = Complex.exp y) : a / b = Complex.exp (x - y) := by
  have hc : c ≠ 0 := by
    rintro rfl
    rw [div_zero] at ha
    exact Complex.exp_ne_zero x ha.symm
  have hb0 : b ≠ 0 := by
    rintro rfl
    rw [zero_div] at hb
    exact Complex.exp_ne_zero y hb.symm
  rw [Complex.exp_sub, ← ha, ← hb]
  field_simp

section Quotient

variable {ρ : ℝ} {L : ℕ} [NeZero L]

/-- **FBM1's `δZ_k` at the printed data is the step's `det K_k`** (QED3.tex 31a47c5 l.10274,
`δZ_k(B) = det K_k(B)`, with prop:fine-coarse-resolvents l.7695–7697): FBM1's coarse determinant
at the weakening `L^{-k}`, the unit-mesh mass `L^{-k} μ + ρ/2 ∑ w`, `Γ = γ₅`, the penalty `b_k`,
`b_L = L⁻¹` and the transported coarse mean `P_L(B)` of `B ∘ equivCubicalCell⁻¹` is
`det (D_k(B) + b_L 𝒜♯𝒜)` at the printed-mesh mass `μ` (bridge (7),
`coarseDetC_eq_det_terminalFineMaps_coarseOperatorC`). -/
theorem coarseDetC_chamber_eq_det_chamberTwoLevel (k M K' : ℕ) [NeZero M] [NeZero K']
    (μ q : ℝ) (B : LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ) :
    coarseDetC (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ)) ![6, 6 * √2, 6 * √2, 6] ρ
        (ZMod.torusCast (L ^ k * (L * (M * K'))))
        (((L ^ k : ℕ) : ℝ)⁻¹ * μ + ρ / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) i)
        (EuclideanSpace.torusCoarse (L ^ k) (L * (M * K'))) (fromBlocks 0 1 1 0)
        (blockMeanUnits (EuclideanSpace.torusCoarse L (M * K')) (expPhaseC q
          (coarseTransportMap (ZMod.torusCast (L ^ k * (L * (M * K')))) L k (L * (M * K')))
          (fun c ↦ B (LatticeLink.equivCubicalCell.symm c))))
        (blockPenaltyCoeff L k) (L : ℝ)⁻¹ ((L ^ k : ℕ) : ℝ)⁻¹ q L k ZMod.torusLift
        (fun c ↦ B (LatticeLink.equivCubicalCell.symm c)) =
      (ChamberDirac.terminalFineMaps (coarseOperatorC (n := 2)
          (ZMod.torusCast (L ^ k * (L * (M * K')))) chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
          (fun x ↦ torusBlockIndex (L ^ k) (L * (M * K')) (siteCast rfl x)) ((L ^ k : ℕ) : ℝ)⁻¹
          (blockPenaltyCoeff L k) μ (linkPhaseC q B) (chamberSitePhase L k q B))
          (blockAverageUnits (s := Fin 2 ⊕ Fin 2) (torusBlockIndex L (M * K'))
            (chamberBlockPhase L k (M * K') q B))
          (blockLiftUnits (s := Fin 2 ⊕ Fin 2) (torusBlockIndex L (M * K'))
            (chamberBlockPhase L k (M * K') q B))
          (1 / (L : ℝ))).det := by
  have hη : ((L ^ k : ℕ) : ℝ)⁻¹ ≠ 0 :=
    inv_ne_zero (Nat.cast_ne_zero.2 (pow_ne_zero _ (NeZero.ne L)))
  rw [coarseDetC_eq_det_terminalFineMaps_coarseOperatorC (n := 2)
    (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ)) ![6, 6 * √2, 6 * √2, 6] ρ
    (ZMod.torusCast (L ^ k * (L * (M * K')))) (EuclideanSpace.torusCoarse (L ^ k) (L * (M * K')))
    (fromBlocks 0 1 1 0) (EuclideanSpace.torusCoarse L (M * K'))
    (expPhaseC q (coarseTransportMap (ZMod.torusCast (L ^ k * (L * (M * K')))) L k (L * (M * K')))
      (fun c ↦ B (LatticeLink.equivCubicalCell.symm c)))
    (blockPenaltyCoeff L k) μ q L k ZMod.torusLift
    (fun c ↦ B (LatticeLink.equivCubicalCell.symm c)) (chamberSitePhase L k q B)
    sum_smul_bondDirection_standard hη (L : ℝ)⁻¹
    (expPhaseC_nestedPhaseMap_eq_chamberSitePhase L k q B),
    torusBlockIndex_siteCast_rfl_eq_torusCoarse, one_div]
  rfl

/-- **Route step B4: the determinant quotient of the step** (QED3.tex 31a47c5 l.12819–12825:
"eq:local-determinant-quotient gives `δZ_k(B)/δZ_k(0) = exp {∑_X δE_k^det(X; A, 𝒞) +
∑_X E_k^det(X, 𝒞)}`"; eq:local-determinant-quotient l.8289–8292; `δE_k^det`, `E_k^det`
l.12639–12645). At the printed data (`γ_μ = diag(σ_μ, -σ_μ)`, weights `(6, 6√2, 6√2, 6)`,
`0 < ρ ≤ 1`, odd `L > 1`, `ε > 0`) there are a charge ceiling `ē₀ > 0` and a cube threshold `M₀`,
fixed by `(ρ, L, ε)` before the level, the side and the connection (uniform in the level, as the
print needs, l.6250–6252; also uniform in the side `M ≥ M₀`, which is more than the print's order,
where `M` is fixed before `ē₀`), such that
for every charge `0 < q ≤ ē₀`, level `k ≥ 1`, cube side `M` (`L ∣ M`, `M/L` odd, `4 L < M`,
`M ≥ M₀`), `K' ≥ 13`, printed-mesh mass `μ = L^k m₀ ∈ [0, 1]` (`m₀` the unit-mesh mass of `E^d_k`),
real character `α_χ` (`e^{2 i q α_χ} = 1`; the step's antiperiodic one is real) and connections
`𝒜, 𝒞` with `𝒜 + 𝒞 + A_χ ∈ G̃_k` (bound `q^{-1+ε}`, enlargement `5 M`; the print's `B ∈ G̃_k` at
the antiperiodic boundary):
`det K_k(𝒜 + 𝒞 + A_χ) / det K_k(A_χ) = exp (∑_{X ∈ 𝒫_k} δE_k^det(X; 𝒜, 𝒞) + ∑_{X ∈ 𝒫_k}
E_k^det(X, 𝒞))` with `E^d_k = chamberDeterminantTerm` (lane C9). The print's reference `δZ_k(0)`
(antiperiodic) is the carrier's `det K_k(A_χ)`. -/
theorem exists_chargeCeiling_det_div_det_eq_exp_sum_determinantShift (hρ : 0 < ρ) (hρ1 : ρ ≤ 1)
    (L : ℕ) [NeZero L] (hL : Odd L) (hL1 : 1 < L) {ε : ℝ} (hε : 0 < ε) :
    ∃ ē₀ : ℝ, 0 < ē₀ ∧ ∃ M₀ : ℝ, ∀ q : ℝ, 0 < q → q ≤ ē₀ →
      ∀ (k M K' : ℕ) [NeZero M] [NeZero K'], 1 ≤ k → L ∣ M → Odd (M / L) → 4 * L < M →
      M₀ ≤ M → 13 ≤ K' → ∀ μ m₀ : ℝ, μ = (L : ℝ) ^ k * m₀ → 0 ≤ μ → μ ≤ 1 →
      ∀ αχ : Set.powersetCard (Fin 3) 1 → ℝ,
      (∀ I, Complex.exp (Complex.I * q * αχ I) ^ 2 = 1) →
      ∀ 𝒜 𝒞 : LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ,
        IsLocallyGaugeBounded (L ^ k) (L * (M * K')) M ((5 * M : ℕ) : ℝ) (q ^ (-1 + ε))
          (𝒜 + 𝒞 + chamberSeamField (L ^ k * (L * (M * K'))) αχ) →
        (ChamberDirac.terminalFineMaps (coarseOperatorC (n := 2)
          (ZMod.torusCast (L ^ k * (L * (M * K')))) chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
          (fun x ↦ torusBlockIndex (L ^ k) (L * (M * K')) (siteCast rfl x)) ((L ^ k : ℕ) : ℝ)⁻¹
          (blockPenaltyCoeff L k) μ
          (linkPhaseC q (𝒜 + 𝒞 + chamberSeamField (L ^ k * (L * (M * K'))) αχ))
          (chamberSitePhase L k q (𝒜 + 𝒞 + chamberSeamField (L ^ k * (L * (M * K'))) αχ)))
          (blockAverageUnits (s := Fin 2 ⊕ Fin 2) (torusBlockIndex L (M * K'))
            (chamberBlockPhase L k (M * K') q
              (𝒜 + 𝒞 + chamberSeamField (L ^ k * (L * (M * K'))) αχ)))
          (blockLiftUnits (s := Fin 2 ⊕ Fin 2) (torusBlockIndex L (M * K'))
            (chamberBlockPhase L k (M * K') q
              (𝒜 + 𝒞 + chamberSeamField (L ^ k * (L * (M * K'))) αχ)))
          (1 / (L : ℝ))).det /
        (ChamberDirac.terminalFineMaps (coarseOperatorC (n := 2)
          (ZMod.torusCast (L ^ k * (L * (M * K')))) chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
          (fun x ↦ torusBlockIndex (L ^ k) (L * (M * K')) (siteCast rfl x)) ((L ^ k : ℕ) : ℝ)⁻¹
          (blockPenaltyCoeff L k) μ (linkPhaseC q (chamberSeamField (L ^ k * (L * (M * K'))) αχ))
          (chamberSitePhase L k q (chamberSeamField (L ^ k * (L * (M * K'))) αχ)))
          (blockAverageUnits (s := Fin 2 ⊕ Fin 2) (torusBlockIndex L (M * K'))
            (chamberBlockPhase L k (M * K') q (chamberSeamField (L ^ k * (L * (M * K'))) αχ)))
          (blockLiftUnits (s := Fin 2 ⊕ Fin 2) (torusBlockIndex L (M * K'))
            (chamberBlockPhase L k (M * K') q (chamberSeamField (L ^ k * (L * (M * K'))) αχ)))
          (1 / (L : ℝ))).det =
          Complex.exp (∑ X ∈ connectedPolymers (L * K'),
              determinantShift (chamberDeterminantTerm ρ L M K' k m₀ q αχ) X (𝒜, 𝒞) +
            ∑ X ∈ connectedPolymers (L * K'),
              externalDeterminant (chamberDeterminantTerm ρ L M K' k m₀ q αχ) X 𝒞) := by
  obtain ⟨_γd, -, a', -, M₁, H⟩ :=
    exists_chargeCeiling_localDeterminantExpansion_pos_level ρ hρ hρ1 L hL hL1 hε
  obtain ⟨ē₀, hē₀, H⟩ := H 0 le_rfl 2 (by norm_num)
  refine ⟨ē₀, hē₀, M₁ * Real.exp (27 * 2), fun q hq hqē k M K' _ _ hk hLM hodd h4 hM₀ hK' μ m₀
    hμ hμ0 hμ1 αχ hχ 𝒜 𝒞 hB ↦ ?_⟩
  obtain ⟨k₀, rfl⟩ : ∃ k₀, k = k₀ + 1 := ⟨k - 1, by omega⟩
  have hLk : 0 < L ^ (k₀ + 1) := pow_pos (NeZero.pos L) _
  have hsc : L ^ (k₀ + 1) * M / L ^ (k₀ + 1) = M := Nat.mul_div_cancel_left M hLk
  have hNK : L ^ (k₀ + 1) * M * (L * K') = L ^ (k₀ + 1) * (L * (M * K')) := by ring
  have hdvd : L * L ^ (k₀ + 1) ∣ L ^ (k₀ + 1) * M := by
    rw [mul_comm L]
    exact Nat.mul_dvd_mul_left _ hLM
  have hodd' : Odd (L ^ (k₀ + 1) * M / (L * L ^ (k₀ + 1))) := by
    rw [mul_comm L, Nat.mul_div_mul_left _ _ hLk]
    exact hodd
  have hK13 : L * (M * 13) ≤ L * (M * K') := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hK')
  have h3 : 3 * M + L ≤ L * (M * K') := by nlinarith
  have hN3 : 3 * (L ^ (k₀ + 1) * M) + L * L ^ (k₀ + 1) ≤ L ^ (k₀ + 1) * (L * (M * K')) := by
    calc 3 * (L ^ (k₀ + 1) * M) + L * L ^ (k₀ + 1) = L ^ (k₀ + 1) * (3 * M + L) := by ring
      _ ≤ L ^ (k₀ + 1) * (L * (M * K')) := Nat.mul_le_mul_left _ h3
  have hsc4 : 4 * (L * L ^ (k₀ + 1)) < L ^ (k₀ + 1) * M := by
    calc 4 * (L * L ^ (k₀ + 1)) = L ^ (k₀ + 1) * (4 * L) := by ring
      _ < L ^ (k₀ + 1) * M := mul_lt_mul_of_pos_left h4 hLk
  have hM : M₁ * Real.exp (27 * 2) ≤ ((L ^ (k₀ + 1) * M / L ^ (k₀ + 1) : ℕ) : ℝ) := by
    rw [hsc]
    exact hM₀
  have hLkR : (0 : ℝ) < ((L ^ (k₀ + 1) : ℕ) : ℝ) := by exact_mod_cast hLk
  have hm : m₀ = ((L ^ (k₀ + 1) : ℕ) : ℝ)⁻¹ * μ := by
    rw [hμ, ← mul_assoc, Nat.cast_pow,
      inv_mul_cancel₀ (pow_ne_zero _ (Nat.cast_ne_zero.2 (NeZero.ne L))), one_mul]
  have hm0 : 0 ≤ m₀ := by
    rw [hm]
    exact mul_nonneg (inv_nonneg.2 hLkR.le) hμ0
  have hm1 : m₀ ≤ 1 / (L ^ (k₀ + 1) : ℕ) := by
    rw [hm, one_div]
    exact mul_le_of_le_one_right (inv_nonneg.2 hLkR.le) hμ1
  have h13 : 13 ≤ L * (M * K') / (L * M) := by
    rw [show L * (M * K') = L * M * K' by ring,
      Nat.mul_div_cancel_left K' (Nat.mul_pos (NeZero.pos L) (NeZero.pos M))]
    exact hK'
  have hχ₀ : IsLocallyGaugeBounded (L ^ (k₀ + 1)) (L * (M * K')) M ((5 * M : ℕ) : ℝ)
      (q ^ (-1 + ε)) (chamberSeamField (L ^ (k₀ + 1) * (L * (M * K'))) αχ) := by
    have h0 := (Extraction.isLocallyGaugeBounded_of_forall_norm_le (ι := Fin 3)
      (n := L ^ (k₀ + 1)) (N := L * (M * K')) (M := M) (R := ((5 * M : ℕ) : ℝ))
      (C := (0 : LatticeLink (Fin 3 → ZMod (L ^ (k₀ + 1) * (L * (M * K')))) (Fin 3) → ℂ))
      (t := q ^ (-1 + ε)) fun _ ↦ by
        simpa using Real.rpow_nonneg hq.le (-1 + ε)).add_seam_of_thirteen_le
      (L := L) (by omega) ⟨K', by ring⟩ h13 αχ
    rw [zero_add] at h0
    exact h0
  have hA₁ : IsLocallyGaugeBounded (L ^ (k₀ + 1)) (L * (M * K'))
      (L ^ (k₀ + 1) * M / L ^ (k₀ + 1)) ((5 * (L ^ (k₀ + 1) * M / L ^ (k₀ + 1)) : ℕ) : ℝ)
      (q ^ (-1 + ε)) (fun l ↦ (fun c ↦ (𝒜 + 𝒞 + chamberSeamField (L ^ (k₀ + 1) *
        (L * (M * K'))) αχ) (LatticeLink.equivCubicalCell.symm c))
          (LatticeLink.equivCubicalCell l)) := by
    rw [hsc]
    simpa only [Equiv.symm_apply_apply] using hB
  have hA₀ : IsLocallyGaugeBounded (L ^ (k₀ + 1)) (L * (M * K'))
      (L ^ (k₀ + 1) * M / L ^ (k₀ + 1)) ((5 * (L ^ (k₀ + 1) * M / L ^ (k₀ + 1)) : ℕ) : ℝ)
      (q ^ (-1 + ε)) (fun l ↦ (fun c ↦ chamberSeamField (L ^ (k₀ + 1) * (L * (M * K'))) αχ
        (LatticeLink.equivCubicalCell.symm c)) (LatticeLink.equivCubicalCell l)) := by
    rw [hsc]
    simpa only [Equiv.symm_apply_apply] using hχ₀
  obtain ⟨-, -, -, hD₁, -⟩ := H (32 * a' * Real.exp (27 * 2)) 0 0 le_rfl le_rfl (M * K')
    (k₀ + 1) (by omega) m₀ hm0 hm1 (L ^ (k₀ + 1) * M) (L * K') hNK hdvd hodd' hN3 hsc4 hM q hq
    hqē (fun c ↦ (𝒜 + 𝒞 + chamberSeamField (L ^ (k₀ + 1) * (L * (M * K'))) αχ)
      (LatticeLink.equivCubicalCell.symm c)) hA₁
  obtain ⟨-, -, -, hD₀, -⟩ := H (32 * a' * Real.exp (27 * 2)) 0 0 le_rfl le_rfl (M * K')
    (k₀ + 1) (by omega) m₀ hm0 hm1 (L ^ (k₀ + 1) * M) (L * K') hNK hdvd hodd' hN3 hsc4 hM q hq
    hqē (fun c ↦ chamberSeamField (L ^ (k₀ + 1) * (L * (M * K'))) αχ
      (LatticeLink.equivCubicalCell.symm c)) hA₀
  have hquot := div_eq_exp_sub_of_div_eq_exp hD₁ hD₀
  have e₁ := coarseDetC_chamber_eq_det_chamberTwoLevel (ρ := ρ) (L := L) (k₀ + 1) M K' μ q
    (𝒜 + 𝒞 + chamberSeamField (L ^ (k₀ + 1) * (L * (M * K'))) αχ)
  have e₀ := coarseDetC_chamber_eq_det_chamberTwoLevel (ρ := ρ) (L := L) (k₀ + 1) M K' μ q
    (chamberSeamField (L ^ (k₀ + 1) * (L * (M * K'))) αχ)
  rw [← hm] at e₁ e₀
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
      simp [chamberSeamField]
    · funext c
      simp [chamberSeamField]

/-- **B4 at the step's background** (QED3.tex 31a47c5 l.12819–12825 at `A = 𝒜'_L`, `B = A + 𝒞`,
l.12746; the domain argument l.10593–10619): for `0 < ρ ≤ 1`, odd `L` with `L^{3/4} ≥ 8/3`,
`0 < ε ≤ 1/200`, `0 ≤ α < 1` and the block basis `b` there are a charge ceiling `ē₀ > 0` and a cube
threshold `M₀` such that for every charge `0 < q ≤ ē₀`, level `k ≥ 1`, cube side `M ≥ 9` (`L ∣ M`,
`M/L` odd, `4 L < M`, `M ≥ M₀`), `K' ≥ 13`, `A' ∈ Dom_{k+1}` and `𝒞' ∈ 𝔛_{k+1}` at the charge
`L^{1/2} q`, mass `μ = L^k m₀ ∈ [0, 1]` and real character `α_χ`, the quotient
`det K_k(𝒯 + A_χ) / det K_k(A_χ)` is `exp (∑_X δE_k^det(X; 𝒜, 𝒞) + ∑_X E_k^det(X, 𝒞))` at
`𝒜 = L^{1/2} H_{k+1}^ph A'`, `𝒞 = 𝒞'_L`, `𝒯 = 𝒜 + 𝒞`. The background lies in `G̃_k` by
`exists_chargeCeiling_isLocallyGaugeBounded_chamberStepConnection` at `ζ = 0`. -/
theorem exists_chargeCeiling_det_div_det_eq_exp_sum_determinantShift_chamberStep (hρ : 0 < ρ)
    (hρ1 : ρ ≤ 1) (L : ℕ) [NeZero L] (hL : Odd L) (hL38 : (8 / 3 : ℝ) ≤ (L : ℝ) ^ (3 / 4 : ℝ))
    {ε α : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1 / 200) (hα0 : 0 ≤ α) (hα1 : α < 1) {κb : Type*}
    [Fintype κb] (bE : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L)) :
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
      ∀ μ m₀ : ℝ, μ = (L : ℝ) ^ k * m₀ → 0 ≤ μ → μ ≤ 1 →
      ∀ αχ : Set.powersetCard (Fin 3) 1 → ℝ,
      (∀ I, Complex.exp (Complex.I * q * αχ I) ^ 2 = 1) →
        (ChamberDirac.terminalFineMaps (coarseOperatorC (n := 2)
          (ZMod.torusCast (L ^ k * (L * (M * K')))) chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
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
          (blockAverageUnits (s := Fin 2 ⊕ Fin 2) (torusBlockIndex L (M * K'))
            (chamberBlockPhase L k (M * K') q
            ((((L : ℝ) ^ (1 / 2 : ℝ) : ℝ) : ℂ) • chamberPhotonField L (k + 1) (M * K')
                (show L ^ k * (L * (M * K')) = L ^ (k + 1) * (M * K') by ring) A' +
              (connectionScale L (L ^ k) (M * K') (C', 0)).1 +
                chamberSeamField (L ^ k * (L * (M * K'))) αχ)))
          (blockLiftUnits (s := Fin 2 ⊕ Fin 2) (torusBlockIndex L (M * K'))
            (chamberBlockPhase L k (M * K') q
            ((((L : ℝ) ^ (1 / 2 : ℝ) : ℝ) : ℂ) • chamberPhotonField L (k + 1) (M * K')
                (show L ^ k * (L * (M * K')) = L ^ (k + 1) * (M * K') by ring) A' +
              (connectionScale L (L ^ k) (M * K') (C', 0)).1 +
                chamberSeamField (L ^ k * (L * (M * K'))) αχ)))
          (1 / (L : ℝ))).det /
        (ChamberDirac.terminalFineMaps (coarseOperatorC (n := 2)
          (ZMod.torusCast (L ^ k * (L * (M * K')))) chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
          (fun x ↦ torusBlockIndex (L ^ k) (L * (M * K')) (siteCast rfl x)) ((L ^ k : ℕ) : ℝ)⁻¹
          (blockPenaltyCoeff L k) μ (linkPhaseC q (chamberSeamField (L ^ k * (L * (M * K'))) αχ))
          (chamberSitePhase L k q (chamberSeamField (L ^ k * (L * (M * K'))) αχ)))
          (blockAverageUnits (s := Fin 2 ⊕ Fin 2) (torusBlockIndex L (M * K'))
            (chamberBlockPhase L k (M * K') q (chamberSeamField (L ^ k * (L * (M * K'))) αχ)))
          (blockLiftUnits (s := Fin 2 ⊕ Fin 2) (torusBlockIndex L (M * K'))
            (chamberBlockPhase L k (M * K') q (chamberSeamField (L ^ k * (L * (M * K'))) αχ)))
          (1 / (L : ℝ))).det =
          Complex.exp (∑ X ∈ connectedPolymers (L * K'),
              determinantShift (chamberDeterminantTerm ρ L M K' k m₀ q αχ) X
                ((((L : ℝ) ^ (1 / 2 : ℝ) : ℝ) : ℂ) • chamberPhotonField L (k + 1) (M * K')
                  (show L ^ k * (L * (M * K')) = L ^ (k + 1) * (M * K') by ring) A',
                (connectionScale L (L ^ k) (M * K') (C', 0)).1) +
            ∑ X ∈ connectedPolymers (L * K'),
              externalDeterminant (chamberDeterminantTerm ρ L M K' k m₀ q αχ) X
                (connectionScale L (L ^ k) (M * K') (C', 0)).1) := by
  have h1L : 1 < L := by
    have := three_le_of_odd_of_le_rpow hL hL38
    omega
  obtain ⟨ē₁, hē₁, hG⟩ :=
    exists_chargeCeiling_isLocallyGaugeBounded_chamberStepConnection L hL hL38 hε hε' hα0 hα1 bE
  obtain ⟨ē₂, hē₂, M₀, H⟩ :=
    exists_chargeCeiling_det_div_det_eq_exp_sum_determinantShift hρ hρ1 L hL h1L hε
  refine ⟨min ē₁ ē₂, lt_min hē₁ hē₂, M₀, fun q hq hqē M k K' _ _ hk hM hK' hLM hodd h4 hM₀ A'
    hA' C' hC' μ m₀ hμ hμ0 hμ1 αχ hχ ↦ ?_⟩
  have h0 : (0 : (Fin 3 → ZMod (M * K')) × κb ⊕ NoncentralFace (Fin 3) L (M * K') → ℝ) ∈
      Set.univ.pi fun _ ↦ Set.Icc (-0) 0 := fun _ _ ↦ ⟨by norm_num, le_rfl⟩
  have hB := hG q hq (hqē.trans (min_le_left _ _)) M k K' hM hK' 0 (Real.rpow_nonneg hq.le _) A'
    hA' C' hC' αχ 0 h0
  simp only [chamberPhotonField_chamberBlockFluctuation_zero, add_zero] at hB
  exact H q hq (hqē.trans (min_le_right _ _)) k M K' hk hLM hodd h4 hM₀ hK' μ m₀ hμ hμ0 hμ1 αχ hχ
    _ _ hB

/-- **The ζ-free determinant factor of the step** (QED3.tex 31a47c5 l.10872–10875 with
eq:rg-step-zero-normalization l.10522–10526 and l.12819–12825): with the data of
`exists_chargeCeiling_det_div_det_eq_exp_sum_determinantShift_chamberStep`, the factor
`(det D_k(A_χ))⁻¹ det K_k(𝒯 + A_χ)` of the block integration
(`exists_chargeCeiling_blockTransform_inputDensityAt_chamberStep_eq_smul_exp_mul_setIntegral`) is
`(det D_{k+1}(A'_χ))⁻¹ exp (∑_X δE_k^det(X; 𝒜, 𝒞) + ∑_X E_k^det(X, 𝒞))`, `D_{k+1}` the coarse
operator of the output density at the mass `L μ`, the charge `L^{1/2} q` and the character
`L^{-1/2} α_χ`. Proof: route step A6 (`exists_chargeCeiling_inv_det_coarseOperatorC_seam`) and
B4 at the step's background. -/
theorem exists_chargeCeiling_inv_det_mul_det_eq_inv_det_mul_exp_chamberStep (hρ : 0 < ρ)
    (hρ1 : ρ ≤ 1) (L : ℕ) [NeZero L] (hL : Odd L) (hL38 : (8 / 3 : ℝ) ≤ (L : ℝ) ^ (3 / 4 : ℝ))
    {ε α : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1 / 200) (hα0 : 0 ≤ α) (hα1 : α < 1) {κb : Type*}
    [Fintype κb] (bE : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L)) :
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
      ∀ μ m₀ : ℝ, μ = (L : ℝ) ^ k * m₀ → 0 ≤ μ → μ ≤ 1 →
      ∀ αχ : Set.powersetCard (Fin 3) 1 → ℝ,
      (∀ I, Complex.exp (Complex.I * q * αχ I) ^ 2 = 1) →
        ((coarseOperatorC (n := 2) (ZMod.torusCast (L ^ k * (L * (M * K')))) chamberGamma
            ![6, 6 * √2, 6 * √2, 6] ρ
            (fun x ↦ torusBlockIndex (L ^ k) (L * (M * K')) (siteCast rfl x))
            ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μ
            (linkPhaseC q (chamberSeamField (L ^ k * (L * (M * K'))) αχ))
            (chamberSitePhase L k q (chamberSeamField (L ^ k * (L * (M * K'))) αχ))).det)⁻¹ *
        (ChamberDirac.terminalFineMaps (coarseOperatorC (n := 2)
          (ZMod.torusCast (L ^ k * (L * (M * K')))) chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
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
          (blockAverageUnits (s := Fin 2 ⊕ Fin 2) (torusBlockIndex L (M * K'))
            (chamberBlockPhase L k (M * K') q
            ((((L : ℝ) ^ (1 / 2 : ℝ) : ℝ) : ℂ) • chamberPhotonField L (k + 1) (M * K')
                (show L ^ k * (L * (M * K')) = L ^ (k + 1) * (M * K') by ring) A' +
              (connectionScale L (L ^ k) (M * K') (C', 0)).1 +
                chamberSeamField (L ^ k * (L * (M * K'))) αχ)))
          (blockLiftUnits (s := Fin 2 ⊕ Fin 2) (torusBlockIndex L (M * K'))
            (chamberBlockPhase L k (M * K') q
            ((((L : ℝ) ^ (1 / 2 : ℝ) : ℝ) : ℂ) • chamberPhotonField L (k + 1) (M * K')
                (show L ^ k * (L * (M * K')) = L ^ (k + 1) * (M * K') by ring) A' +
              (connectionScale L (L ^ k) (M * K') (C', 0)).1 +
                chamberSeamField (L ^ k * (L * (M * K'))) αχ)))
          (1 / (L : ℝ))).det =
        ((coarseOperatorC (n := 2) (ZMod.torusCast (L * L ^ k * (M * K'))) chamberGamma
            ![6, 6 * √2, 6 * √2, 6] ρ
            (fun x ↦ torusBlockIndex (L ^ (k + 1)) (M * K')
              (siteCast (show L * L ^ k * (M * K') = L ^ (k + 1) * (M * K') by ring) x))
            ((L ^ (k + 1) : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L (k + 1)) (L * μ)
            (linkPhaseC ((L : ℝ) ^ (1 / 2 : ℝ) * q)
              (chamberSeamField (L * L ^ k * (M * K')) ((L : ℝ) ^ (-(1 / 2) : ℝ) • αχ)))
            (chamberSitePhase L (k + 1) ((L : ℝ) ^ (1 / 2 : ℝ) * q)
              (chamberSeamField (L * L ^ k * (M * K')) ((L : ℝ) ^ (-(1 / 2) : ℝ) • αχ)))).det)⁻¹ *
          Complex.exp (∑ X ∈ connectedPolymers (L * K'),
              determinantShift (chamberDeterminantTerm ρ L M K' k m₀ q αχ) X
                ((((L : ℝ) ^ (1 / 2 : ℝ) : ℝ) : ℂ) • chamberPhotonField L (k + 1) (M * K')
                  (show L ^ k * (L * (M * K')) = L ^ (k + 1) * (M * K') by ring) A',
                (connectionScale L (L ^ k) (M * K') (C', 0)).1) +
            ∑ X ∈ connectedPolymers (L * K'),
              externalDeterminant (chamberDeterminantTerm ρ L M K' k m₀ q αχ) X
                (connectionScale L (L ^ k) (M * K') (C', 0)).1) := by
  have hγ : ∀ μ, (chamberGamma μ).IsHermitian := fun μ ↦
    (isHermitian_pauli μ).fromBlocks (by simp) (isHermitian_pauli μ).neg
  obtain ⟨ē₁, hē₁, M₁, H₁⟩ :=
    exists_chargeCeiling_det_div_det_eq_exp_sum_determinantShift_chamberStep hρ hρ1 L hL hL38 hε
      hε' hα0 hα1 bE
  obtain ⟨ē₂, hē₂, M₂, H₂⟩ := exists_chargeCeiling_inv_det_coarseOperatorC_seam
    (γ := chamberGamma) (w := ![6, 6 * √2, 6 * √2, 6]) hγ
    (fromBlocks_neg_anticomm pauli_mul_add_pauli_mul) sum_smul_bondDirection_standard
    standardWeights_pos hρ L hL hL38 hε hε' hα0 hα1 bE
  refine ⟨min ē₁ ē₂, lt_min hē₁ hē₂, max M₁ M₂, fun q hq hqē M k K' _ _ hk hM hK' hLM hodd h4
    hM₀ A' hA' C' hC' μ m₀ hμ hμ0 hμ1 αχ hχ ↦ ?_⟩
  have hq1 := H₁ q hq (hqē.trans (min_le_left _ _)) M k K' hk hM hK' hLM hodd h4
    ((le_max_left _ _).trans hM₀) A' hA' C' hC' μ m₀ hμ hμ0 hμ1 αχ hχ
  have hq2 := H₂ q hq (hqē.trans (min_le_right _ _)) M k K' hk hM hK' hLM hodd h4
    ((le_max_right _ _).trans hM₀) αχ μ hμ0 hμ1
  rw [hq2, ← hq1]
  ring

/-- **The hypotheses of B4 are jointly satisfiable in the printed regime** (witness of
`exists_chargeCeiling_det_div_det_eq_exp_sum_determinantShift`): for odd `L ≥ 5`, every `ε`, every
threshold `M₀` and every charge ceiling `ē₀ > 0` there are a charge `0 < q ≤ ē₀`, a cube side
`M = L^j` (`L ∣ M`, `M/L` odd, `4 L < M`, `M ≥ M₀`), the ANTIPERIODIC character
`α_χ = π / q` (`e^{i q α_χ} = -1`, l.948–949; hence real) and a NONZERO connection `𝒜` with
`𝒜 + 0 + A_χ ∈ G̃_1` on the torus of side `L (L M 13)` (`k = 1`, `K' = 13`). -/
theorem exists_chamberDeterminantQuotient_data (L : ℕ) [NeZero L] (hL : Odd L) (hL5 : 5 ≤ L)
    (ε M₀ ē₀ : ℝ) (hē₀ : 0 < ē₀) :
    ∃ q : ℝ, 0 < q ∧ q ≤ ē₀ ∧ ∃ (M : ℕ) (_ : NeZero M), L ∣ M ∧ Odd (M / L) ∧ 4 * L < M ∧
      M₀ ≤ M ∧ ∃ αχ : Set.powersetCard (Fin 3) 1 → ℝ,
        (∀ I, Complex.exp (Complex.I * q * αχ I) = -1) ∧
        (∀ I, Complex.exp (Complex.I * q * αχ I) ^ 2 = 1) ∧
        ∃ 𝒜 : LatticeLink (Fin 3 → ZMod (L ^ 1 * (L * (M * 13)))) (Fin 3) → ℂ, 𝒜 ≠ 0 ∧
          IsLocallyGaugeBounded (L ^ 1) (L * (M * 13)) M ((5 * M : ℕ) : ℝ) (q ^ (-1 + ε))
            (𝒜 + 0 + chamberSeamField (L ^ 1 * (L * (M * 13))) αχ) := by
  obtain ⟨M, hM9, hLM, hodd, h4, hM₀⟩ := (eventually_chamberInverse_conditions hL hL5 M₀).exists
  have : NeZero M := ⟨by omega⟩
  have hne : (ē₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hē₀.ne'
  have he : (ē₀ : ℂ) * ((Real.pi : ℂ) / ē₀) = Real.pi := by field_simp
  have hexp : Complex.exp (Complex.I * ē₀ * ((Real.pi / ē₀ : ℝ) : ℂ)) = -1 := by
    rw [Complex.ofReal_div, mul_assoc, he, mul_comm]
    exact Complex.exp_pi_mul_I
  have ht : 0 < ē₀ ^ (-1 + ε) := Real.rpow_pos_of_pos hē₀ (-1 + ε)
  have hn : (0 : ℝ) < ((L ^ 1 : ℕ) : ℝ) := by exact_mod_cast pow_pos (NeZero.pos L) 1
  set 𝒜 : LatticeLink (Fin 3 → ZMod (L ^ 1 * (L * (M * 13)))) (Fin 3) → ℂ :=
    fun _ ↦ ((ē₀ ^ (-1 + ε) / ((L ^ 1 : ℕ) : ℝ) : ℝ) : ℂ) with h𝒜def
  have h𝒜 : IsLocallyGaugeBounded (L ^ 1) (L * (M * 13)) M ((5 * M : ℕ) : ℝ) (ē₀ ^ (-1 + ε))
      𝒜 := Extraction.isLocallyGaugeBounded_of_forall_norm_le fun _ ↦ le_of_eq (by
    rw [h𝒜def, Complex.norm_real, Real.norm_of_nonneg (by positivity), mul_div_cancel₀ _ hn.ne'])
  have hne𝒜 : 𝒜 ≠ 0 := fun h ↦ by
    have h0 := congrFun h ⟨0, 0⟩
    simp only [h𝒜def, Pi.zero_apply, Complex.ofReal_eq_zero] at h0
    exact (div_pos ht hn).ne' h0
  have h13 : 13 ≤ L * (M * 13) / (L * M) := by
    rw [show L * (M * 13) = L * M * 13 by ring,
      Nat.mul_div_cancel_left 13 (Nat.mul_pos (NeZero.pos L) (NeZero.pos M))]
  have hB := h𝒜.add_seam_of_thirteen_le (L := L) (by omega) ⟨13, by ring⟩ h13
    (fun _ ↦ Real.pi / ē₀)
  refine ⟨ē₀, hē₀, le_rfl, M, inferInstance, hLM, hodd, h4, hM₀, fun _ ↦ Real.pi / ē₀,
    fun _ ↦ hexp, fun _ ↦ ?_, 𝒜, hne𝒜, ?_⟩
  · change Complex.exp (Complex.I * ē₀ * ((Real.pi / ē₀ : ℝ) : ℂ)) ^ 2 = 1
    rw [hexp]
    norm_num
  · rw [add_zero]
    exact hB

end Quotient

end AbelianGauge
