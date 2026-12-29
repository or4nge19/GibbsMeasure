/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberEvaluationMaps
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberStepFullStrengthDomain
public import GibbsMeasure.Model.AbelianGauge.Renormalization.WeakenedSecondActivity
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberStepIntegrableOn

/-!
# The shift identity of the second localization at the data of the step

Route step B2 of thm:rgnl-current-step (QED3.tex 31a47c5 l.12754–12755: "`ψ^{0,#} = H_k^#(B) Ψ^c`,
`H_k^#(B) Ψ^f = ψ^{0,#} + W_k^#(1, B)`"; l.12795–12797: "Adding `W_k^#(1, B)` to `ψ^#` in a
polynomial and then applying `ev` gives `ev_1` applied to that polynomial"), on the evaluation
maps `secondEvaluation` (an unreviewed definition, `ChamberEvaluationMaps`). The first consumer of
route step B1 (`exists_chargeCeiling_chamberWeakenedFamilies_one_eq_chamberStep`).

* `AbelianGauge.secondEvaluation_comp_fluctuationShift_weakenedFluctuationField_one`: if the
  weakened families of lane C9's second localization take the exact values `H₀`, `H̄₀`, `X` at
  `t = 1`, then `W^#(1, B) = (Xᵀ 1) R` and `W̄^#(1, B) = 1 R̄` with the evaluated old legs
  `R = fromCols 0 (evalMatrix H₀ δ_B)`, `R̄ = fromCols 0 (evalMatrix H̄₀ δ_{-B})`, hence
  `secondEvaluation Φ₀ Φ U Ub R R̄ ∘ₗ shift 1 = secondEvaluation Φ₀ (inl ∘ pairMap (Xᵀ 1) 1 + Φ)`;
  a REDUCTION on the three exact values.
* `AbelianGauge.exists_chargeCeiling_secondEvaluation_comp_fluctuationShift_chamberStep`: the
  shift identity at the connections of the step (`B(ζ)` for `ζ` in the box, and `𝒯 + A_χ`), with
  the three values from B1 (conjuncts 1, 2, 4): `X = K_k(B)⁻¹`, so the insertion is
  `inl ∘ pairMap (K_k(B)⁻ᵀ 1) 1 + Φ`, at `Φ = Ψ^c` the fluctuation substitution σ (ζ-free) of
  the ζ-assembly
  (`exists_chargeCeiling_blockTransform_inputDensityAt_chamberStep_eq_smul_exp_mul_setIntegral`
  at `B = 𝒯 + A_χ`), written in the same `terminalFineMaps` terms. A theorem.

## References

* QED3.tex 31a47c5: l.12744–12770 (the evaluation maps), l.12748–12751 (full strength),
  l.10593–10619 (the step connections), l.10800–10838 (the fluctuation substitution).
-/

@[expose] public section

noncomputable section

open Finset Matrix ExteriorAlgebra
open scoped Kronecker

namespace AbelianGauge

open Function CubicalCell ChamberDirac AffineSignedPerm Extraction LatticeGauge
  LatticeGauge.Abelian

section Generic

variable {n Nc K sc : ℕ} [NeZero n] [NeZero Nc] [NeZero K] {s : Type*} [DecidableEq s]
  [Fintype s] (γ : Fin 3 → Matrix s s ℂ) (w : Fin 4 → ℝ) (ρ : ℝ) {B₁ Bc : Type*}
  [DecidableEq B₁] [Fintype B₁] [DecidableEq Bc]
  (p : (Fin 3 → ℤ) →+ (Fin 3 → ZMod (n * Nc))) (L : ℕ) [NeZero L]
  (β₁ : (Fin 3 → ZMod (n * Nc)) → B₁) (m : ℝ) (Γ : Matrix s s ℂ)
  (τ : (CubicalCell (Fin 3 → ZMod (n * Nc)) (Fin 3) 1 → ℂ) →ₗ[ℂ]
    ((Fin 3 → ZMod (n * Nc)) × SignedPerm (Fin 3) → ℂ))
  (π : B₁ → Bc) (ψc : (CubicalCell (Fin 3 → ZMod (n * Nc)) (Fin 3) 1 → ℂ) → B₁ → ℂˣ)
  (q a b' α : ℝ) (ℓ₁ : ℕ) [NeZero ℓ₁]

/-- **The shift identity at full strength from the exact values** (QED3.tex 31a47c5 l.12755 and
l.12795–12797; a REDUCTION on the three exact values): if the weakened families of lane C9's
second localization at `t = 1` are `H₀`, `H̄₀` and `X` (`H_k(1, B) = H_k(B)`,
`H̄_k(1, B) = H̄_k(B)`, `Γ_k(1, B) = Γ_k(B)`), the fluctuation field is
`W^#(1, B) = (Xᵀ 1) R`, `W̄^#(1, B) = 1 R̄` for the evaluated old legs
`R = fromCols 0 (evalMatrix H₀ δ_B)`, `R̄ = fromCols 0 (evalMatrix H̄₀ δ_{-B})`, and for all
insertions `Φ₀`, `Φ` and unit readings `U`, `Ub` the evaluation after the shift is the evaluation
with the insertion `inl ∘ pairMap (Xᵀ 1) 1 + Φ`. -/
theorem secondEvaluation_comp_fluctuationShift_weakenedFluctuationField_one (c' : ℝ)
    (V V' : Matrix s s ℂ) (Bl : LatticeLink (Fin 3 → ZMod (n * Nc)) (Fin 3) → ℂ)
    {H₀ Hb₀ : Matrix (((Fin 3 → ZMod (n * Nc)) × SignedPerm (Fin 3)) × s) (B₁ × s) ℂ}
    {X : Matrix (B₁ × s) (B₁ × s) ℂ}
    (hH : weakenedMeanField γ w ρ p L ℓ₁ β₁ (m + ρ / 2 * ∑ i, w i) sc Γ cubeNeighbours π
        (ψc fun c ↦ Bl (LatticeLink.equivCubicalCell.symm c)) a b'
        (expLinkC q fun c ↦ Bl (LatticeLink.equivCubicalCell.symm c))
        (expPhaseC q τ fun c ↦ Bl (LatticeLink.equivCubicalCell.symm c))
        (1 : (Fin 3 → ZMod K) → ℂ) = H₀)
    (hHb : barWeakenedMeanField γ w ρ p L ℓ₁ β₁ (m + ρ / 2 * ∑ i, w i) sc Γ cubeNeighbours π
        (ψc fun c ↦ Bl (LatticeLink.equivCubicalCell.symm c)) a b'
        (expLinkC q fun c ↦ Bl (LatticeLink.equivCubicalCell.symm c))
        (expPhaseC q τ fun c ↦ Bl (LatticeLink.equivCubicalCell.symm c)) V V'
        (1 : (Fin 3 → ZMod K) → ℂ) = Hb₀)
    (hG : weakenedCovariance γ w ρ p L ℓ₁ β₁ (m + ρ / 2 * ∑ i, w i) sc Γ cubeNeighbours π
        (ψc fun c ↦ Bl (LatticeLink.equivCubicalCell.symm c)) a b' c'
        (expLinkC q fun c ↦ Bl (LatticeLink.equivCubicalCell.symm c))
        (expPhaseC q τ fun c ↦ Bl (LatticeLink.equivCubicalCell.symm c))
        (1 : (Fin 3 → ZMod K) → ℂ) = X)
    (E : Type*) [AddCommGroup E] [Module ℂ E]
    (Φ₀ Φ : ((B₁ × s) ×ₗ Fin 2 → ℂ) →ₗ[ℂ] ((B₁ × s) ×ₗ Fin 2 → ℂ) × E)
    (U Ub : Matrix (B₁ × s) (FirstLeg (n * Nc) sc s B₁) ℂ) :
    (secondEvaluation Φ₀ Φ U Ub
        (fromCols 0 (evalMatrix H₀ (Matrix.holderQuotient (s := s)
          (fun x : HolderPair (n * Nc) sc ↦ x.1.1) (fun x ↦ x.1.2)
          (fun x ↦ (max (ZMod.torusSupDist x.1.1.1 x.1.2.1 : ℝ) 1 / ℓ₁) ^ α)
          (fun x ↦ pairTransport q Bl x.1.1.1 x.1.2.1))))
        (fromCols 0 (evalMatrix Hb₀ (Matrix.holderQuotient (s := s)
          (fun x : HolderPair (n * Nc) sc ↦ x.1.1) (fun x ↦ x.1.2)
          (fun x ↦ (max (ZMod.torusSupDist x.1.1.1 x.1.2.1 : ℝ) 1 / ℓ₁) ^ α)
          (fun x ↦ pairTransport q (-Bl) x.1.1.1 x.1.2.1))))).toLinearMap ∘ₗ
      (fluctuationShift (pairMap
        (weakenedFluctuationField (K := K) (sc := sc) γ w ρ p L β₁ m Γ τ π ψc q a b' α ℓ₁ c'
          Bl 1)
        (barWeakenedFluctuationField (K := K) (sc := sc) γ w ρ p L β₁ m Γ τ π ψc q a b' α ℓ₁
          V V' Bl 1))).toLinearMap =
    (secondEvaluation Φ₀ (LinearMap.inl ℂ _ E ∘ₗ pairMap (Xᵀ * 1) 1 + Φ) U Ub
        (fromCols 0 (evalMatrix H₀ (Matrix.holderQuotient (s := s)
          (fun x : HolderPair (n * Nc) sc ↦ x.1.1) (fun x ↦ x.1.2)
          (fun x ↦ (max (ZMod.torusSupDist x.1.1.1 x.1.2.1 : ℝ) 1 / ℓ₁) ^ α)
          (fun x ↦ pairTransport q Bl x.1.1.1 x.1.2.1))))
        (fromCols 0 (evalMatrix Hb₀ (Matrix.holderQuotient (s := s)
          (fun x : HolderPair (n * Nc) sc ↦ x.1.1) (fun x ↦ x.1.2)
          (fun x ↦ (max (ZMod.torusSupDist x.1.1.1 x.1.2.1 : ℝ) 1 / ℓ₁) ^ α)
          (fun x ↦ pairTransport q (-Bl) x.1.1.1 x.1.2.1))))).toLinearMap := by
  have ht := congrArg Matrix.transpose (transpose_evalMatrix_mul H₀ (Matrix.holderQuotient (s := s)
    (fun x : HolderPair (n * Nc) sc ↦ x.1.1) (fun x ↦ x.1.2)
    (fun x ↦ (max (ZMod.torusSupDist x.1.1.1 x.1.2.1 : ℝ) 1 / ℓ₁) ^ α)
    (fun x ↦ pairTransport q Bl x.1.1.1 x.1.2.1)) X)
  rw [transpose_mul, transpose_transpose, transpose_transpose] at ht
  have hW : weakenedFluctuationField (K := K) (sc := sc) γ w ρ p L β₁ m Γ τ π ψc q a b' α ℓ₁ c'
      Bl 1 = (Xᵀ * 1) * fromCols 0 (evalMatrix H₀ (Matrix.holderQuotient (s := s)
        (fun x : HolderPair (n * Nc) sc ↦ x.1.1) (fun x ↦ x.1.2)
        (fun x ↦ (max (ZMod.torusSupDist x.1.1.1 x.1.2.1 : ℝ) 1 / ℓ₁) ^ α)
        (fun x ↦ pairTransport q Bl x.1.1.1 x.1.2.1))) := by
    rw [weakenedFluctuationField, hH, hG, ← ht, Matrix.mul_one, Matrix.mul_fromCols,
      Matrix.mul_zero]
  have hWb : barWeakenedFluctuationField (K := K) (sc := sc) γ w ρ p L β₁ m Γ τ π ψc q a b' α ℓ₁
      V V' Bl 1 = (1 : Matrix (B₁ × s) (B₁ × s) ℂ) *
        fromCols (0 : Matrix (B₁ × s) (B₁ × s) ℂ) (evalMatrix Hb₀ (Matrix.holderQuotient (s := s)
        (fun x : HolderPair (n * Nc) sc ↦ x.1.1) (fun x ↦ x.1.2)
        (fun x ↦ (max (ZMod.torusSupDist x.1.1.1 x.1.2.1 : ℝ) 1 / ℓ₁) ^ α)
        (fun x ↦ pairTransport q (-Bl) x.1.1.1 x.1.2.1))) := by
    rw [barWeakenedFluctuationField, hHb, Matrix.one_mul]
  rw [hW, hWb]
  exact secondEvaluation_toLinearMap_comp_fluctuationShift Φ₀ Φ U Ub _ _ _ _

end Generic

section Step

/-- **The shift identity at the step data** (route step B2 of thm:rgnl-current-step, QED3.tex
31a47c5 l.12754–12755 "`H_k^#(B) Ψ^f = ψ^{0,#} + W_k^#(1, B)`" and l.12795–12797; B1 consumed as
`exists_chargeCeiling_chamberWeakenedFamilies_one_eq_chamberStep`, conjuncts 1, 2, 4): for `ρ > 0`,
odd `L` with `L^{3/4} ≥ 8/3`, `0 < ε ≤ 1/200`, `0 ≤ α < 1` and the block basis `b` there are a
charge ceiling `ē₀ > 0` and a cube threshold `M₀` such that for every charge `0 < q ≤ ē₀`, side
`M ≥ 9`, level `k ≥ 1`, `K' ≥ 13` (`L ∣ M`, `M/L` odd, `4 L < M`, `M ≥ M₀`), `A' ∈ Dom_{k+1}`,
`𝒞' ∈ 𝔛_{k+1}` at the charge `L^{1/2} q`, printed mass `μ = L^k m₀ ∈ [0, 1]`, character `α_χ`
and connection `B = B(ζ)` (`ζ` in the box of radius `p₀ ≤ q^{-ε/4}`) or `B = 𝒯 + A_χ`: at the
fluctuation field `W_k^#(1, B)`, `W̄_k^#(1, B)` of lane C9's second localization (chamber spinors,
the source frame `τ_k`, `τ_c`, cubes `L^k M`, Hölder weights `(max(d, 1)/L^k)^α`, `c' = L⁻¹`,
`V = iγ₁`, `V' = -V`), for all insertions `Φ₀`, `Φ` and unit readings `U`, `Ub`,
`secondEvaluation Φ₀ Φ U Ub R R̄ ∘ₗ shift 1 = secondEvaluation Φ₀ (inl ∘ pairMap (K_B⁻ᵀ 1) 1 + Φ)`
with `R = fromCols 0 (evalMatrix H_k(B) δ_B)`, `R̄ = fromCols 0 (evalMatrix H̄_k(B) δ_{-B})`. At
`B = 𝒯 + A_χ` and `Φ₀ = Φ = Ψ^c` (the `inr` summand of the fluctuation substitution σ (ζ-free) of
`exists_chargeCeiling_blockTransform_inputDensityAt_chamberStep_eq_smul_exp_mul_setIntegral`) the
right side is `secondEvaluation Ψ^c σ` with σ ζ-free: `ev ∘ₗ shift 1 = ev₁`, the premise `hshift`
of `map_sum_finiteActivity_eq`. The disjunct `B = B(ζ)` is not used by the route: the maps of the
print are at the background `𝒯 + A_χ` only (label L5 of `secondEvaluation`). -/
theorem exists_chargeCeiling_secondEvaluation_comp_fluctuationShift_chamberStep {ρ : ℝ}
    (hρ : 0 < ρ)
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
      ∀ μ m₀ : ℝ, μ = (L : ℝ) ^ k * m₀ → 0 ≤ μ → μ ≤ 1 →
      ∀ (αχ : Set.powersetCard (Fin 3) 1 → ℝ)
        (B : LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ),
      ((∃ p₀ : ℝ, p₀ ≤ q ^ (-ε / 4) ∧ ∃ ζ ∈ Set.univ.pi fun _ : (Fin 3 → ZMod (M * K')) × κb ⊕
          NoncentralFace (Fin 3) L (M * K') ↦ Set.Icc (-p₀) p₀,
        B = (((L : ℝ) ^ (1 / 2 : ℝ) : ℝ) : ℂ) • chamberPhotonField L (k + 1) (M * K')
              (show L ^ k * (L * (M * K')) = L ^ (k + 1) * (M * K') by ring) A' +
            chamberPhotonField L k (L * (M * K')) rfl
              (chamberBlockFluctuation L (M * K') k bE ζ) +
            (connectionScale L (L ^ k) (M * K') (C', 0)).1 +
            chamberSeamField (L ^ k * (L * (M * K'))) αχ) ∨
        B = (((L : ℝ) ^ (1 / 2 : ℝ) : ℝ) : ℂ) • chamberPhotonField L (k + 1) (M * K')
              (show L ^ k * (L * (M * K')) = L ^ (k + 1) * (M * K') by ring) A' +
            (connectionScale L (L ^ k) (M * K') (C', 0)).1 +
            chamberSeamField (L ^ k * (L * (M * K'))) αχ) →
      ∀ (E : Type*) [AddCommGroup E] [Module ℂ E]
        (Φ₀ Φ : (((Fin 3 → ZMod (L * (M * K'))) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2 → ℂ) →ₗ[ℂ]
          (((Fin 3 → ZMod (L * (M * K'))) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2 → ℂ) × E)
        (U Ub : Matrix ((Fin 3 → ZMod (L * (M * K'))) × (Fin 2 ⊕ Fin 2))
          (FirstLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2)
            (Fin 3 → ZMod (L * (M * K')))) ℂ),
      (secondEvaluation Φ₀ Φ U Ub
          (fromCols 0 (evalMatrix
            (meanFieldC (ZMod.torusCast (L ^ k * (L * (M * K')))) chamberGamma
              ![6, 6 * √2, 6 * √2, 6] ρ
              (fun x ↦ torusBlockIndex (L ^ k) (L * (M * K')) (siteCast rfl x))
              ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μ (linkPhaseC q B)
              (chamberSitePhase L k q B))
            (Matrix.holderQuotient (s := Fin 2 ⊕ Fin 2)
              (fun x : HolderPair (L ^ k * (L * (M * K'))) (L ^ k * M) ↦ x.1.1) (fun x ↦ x.1.2)
              (fun x ↦ (max (ZMod.torusSupDist x.1.1.1 x.1.2.1 : ℝ) 1 / ((L ^ k : ℕ) : ℝ)) ^ α)
              (fun x ↦ pairTransport q B x.1.1.1 x.1.2.1))))
          (fromCols 0 (evalMatrix
            (barMeanFieldC (ZMod.torusCast (L ^ k * (L * (M * K')))) chamberGamma
              ![6, 6 * √2, 6 * √2, 6] ρ
              (fun x ↦ torusBlockIndex (L ^ k) (L * (M * K')) (siteCast rfl x))
              ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μ (linkPhaseC q B)
              (chamberSitePhase L k q B))
            (Matrix.holderQuotient (s := Fin 2 ⊕ Fin 2)
              (fun x : HolderPair (L ^ k * (L * (M * K'))) (L ^ k * M) ↦ x.1.1) (fun x ↦ x.1.2)
              (fun x ↦ (max (ZMod.torusSupDist x.1.1.1 x.1.2.1 : ℝ) 1 / ((L ^ k : ℕ) : ℝ)) ^ α)
              (fun x ↦ pairTransport q (-B) x.1.1.1 x.1.2.1))))).toLinearMap ∘ₗ
        (fluctuationShift (pairMap
            (weakenedFluctuationField (K := L * K') (sc := L ^ k * M) chamberGamma
              ![6, 6 * √2, 6 * √2, 6] ρ (ZMod.torusCast (L ^ k * (L * (M * K')))) L
              (torusBlockIndex (L ^ k) (L * (M * K'))) m₀ chamberGammaFive
              (nestedPhaseMap (ZMod.torusCast (L ^ k * (L * (M * K')))) L k ZMod.torusLift)
              (torusBlockIndex L (M * K'))
              (expPhaseC q (coarseTransportMap (ZMod.torusCast (L ^ k * (L * (M * K')))) L k
                (L * (M * K')))) q (1 / ((L ^ k : ℕ) : ℝ)) (blockPenaltyCoeff L k) α
              (L ^ k) (L : ℝ)⁻¹ B 1)
            (barWeakenedFluctuationField (K := L * K') (sc := L ^ k * M) chamberGamma
              ![6, 6 * √2, 6 * √2, 6] ρ (ZMod.torusCast (L ^ k * (L * (M * K')))) L
              (torusBlockIndex (L ^ k) (L * (M * K'))) m₀ chamberGammaFive
              (nestedPhaseMap (ZMod.torusCast (L ^ k * (L * (M * K')))) L k ZMod.torusLift)
              (torusBlockIndex L (M * K'))
              (expPhaseC q (coarseTransportMap (ZMod.torusCast (L ^ k * (L * (M * K')))) L k
                (L * (M * K')))) q (1 / ((L ^ k : ℕ) : ℝ)) (blockPenaltyCoeff L k) α
              (L ^ k) (Complex.I • chamberGamma 1)
              (-(Complex.I • chamberGamma 1)) B 1))).toLinearMap =
      (secondEvaluation Φ₀
          (LinearMap.inl ℂ _ E ∘ₗ pairMap
            ((terminalFineMaps
              (coarseOperatorC (ZMod.torusCast (L ^ k * (L * (M * K')))) chamberGamma
                ![6, 6 * √2, 6 * √2, 6] ρ
                (fun x ↦ torusBlockIndex (L ^ k) (L * (M * K')) (siteCast rfl x))
                ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μ (linkPhaseC q B)
                (chamberSitePhase L k q B))
              (blockAverageUnits (s := Fin 2 ⊕ Fin 2) (torusBlockIndex L (M * K'))
                (chamberBlockPhase L k (M * K') q B))
              (blockLiftUnits (s := Fin 2 ⊕ Fin 2) (torusBlockIndex L (M * K'))
                (chamberBlockPhase L k (M * K') q B)) (1 / (L : ℝ)))⁻¹ᵀ * 1) 1 + Φ) U Ub
          (fromCols 0 (evalMatrix
            (meanFieldC (ZMod.torusCast (L ^ k * (L * (M * K')))) chamberGamma
              ![6, 6 * √2, 6 * √2, 6] ρ
              (fun x ↦ torusBlockIndex (L ^ k) (L * (M * K')) (siteCast rfl x))
              ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μ (linkPhaseC q B)
              (chamberSitePhase L k q B))
            (Matrix.holderQuotient (s := Fin 2 ⊕ Fin 2)
              (fun x : HolderPair (L ^ k * (L * (M * K'))) (L ^ k * M) ↦ x.1.1) (fun x ↦ x.1.2)
              (fun x ↦ (max (ZMod.torusSupDist x.1.1.1 x.1.2.1 : ℝ) 1 / ((L ^ k : ℕ) : ℝ)) ^ α)
              (fun x ↦ pairTransport q B x.1.1.1 x.1.2.1))))
          (fromCols 0 (evalMatrix
            (barMeanFieldC (ZMod.torusCast (L ^ k * (L * (M * K')))) chamberGamma
              ![6, 6 * √2, 6 * √2, 6] ρ
              (fun x ↦ torusBlockIndex (L ^ k) (L * (M * K')) (siteCast rfl x))
              ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μ (linkPhaseC q B)
              (chamberSitePhase L k q B))
            (Matrix.holderQuotient (s := Fin 2 ⊕ Fin 2)
              (fun x : HolderPair (L ^ k * (L * (M * K'))) (L ^ k * M) ↦ x.1.1) (fun x ↦ x.1.2)
              (fun x ↦ (max (ZMod.torusSupDist x.1.1.1 x.1.2.1 : ℝ) 1 / ((L ^ k : ℕ) : ℝ)) ^ α)
              (fun x ↦ pairTransport q (-B) x.1.1.1 x.1.2.1))))).toLinearMap := by
  obtain ⟨ē₀, hē₀, M₀, H⟩ :=
    exists_chargeCeiling_chamberWeakenedFamilies_one_eq_chamberStep hρ L hL hL38 hε hε' hα0 hα1 bE
  refine ⟨ē₀, hē₀, M₀, fun q hq hqē M k K' _ _ hk hM hK' hLM hodd h4L hM₀ A' hA' C' hC' μ m₀ hμ
    hμ0 hμ1 αχ B hB E _ _ Φ₀ Φ U Ub ↦ ?_⟩
  obtain ⟨h1, h2, -, h4⟩ := H q hq hqē M k K' hk hM hK' hLM hodd h4L hM₀ A' hA' C' hC' μ m₀ hμ hμ0
    hμ1 αχ (Fin 3 → ZMod (L * K')) (cubeNeighbours (N := L * K')) B hB
  exact secondEvaluation_comp_fluctuationShift_weakenedFluctuationField_one chamberGamma
    ![6, 6 * √2, 6 * √2, 6] ρ (ZMod.torusCast _) L (torusBlockIndex (L ^ k) (L * (M * K'))) m₀
    chamberGammaFive (nestedPhaseMap (ZMod.torusCast (L ^ k * (L * (M * K')))) L k ZMod.torusLift)
    (torusBlockIndex L (M * K'))
    (expPhaseC q (coarseTransportMap (ZMod.torusCast (L ^ k * (L * (M * K')))) L k (L * (M * K'))))
    q (1 / ((L ^ k : ℕ) : ℝ)) (blockPenaltyCoeff L k) α (L ^ k) (L : ℝ)⁻¹
    (Complex.I • chamberGamma 1) (-(Complex.I • chamberGamma 1)) B h1 h2 h4 E Φ₀ Φ U Ub

/-- **The premises of the shift identity at the step data are jointly satisfiable in the printed
regime** (witness of `exists_chargeCeiling_secondEvaluation_comp_fluctuationShift_chamberStep`):
for odd `L ≥ 5`, all `ε`, `α`, every threshold `M₀` and every charge ceiling `ē₀ > 0` there are a
charge `0 < q ≤ ē₀`, a cube side `M = L^j` (`9 ≤ M`, `L ∣ M`, `M/L` odd, `4 L < M`, `M ≥ M₀`), the
fields `A' = 0 ∈ Dom_2` and `𝒞' = 0 ∈ 𝔛_2` at the charge `L^{1/2} q` (`k = 1`, `K' = 13`) and an
ANTIPERIODIC character `α_χ = π / q` (`e^{i q α_χ} = -1`); with `μ = m₀ = 0` and `B = 𝒯 + A_χ`
(the right disjunct) these are the premises of the theorem. -/
theorem secondEvaluation_comp_fluctuationShift_chamberStep_data (L : ℕ) [NeZero L] (hL : Odd L)
    (hL5 : 5 ≤ L) (ε α M₀ ē₀ : ℝ) (hē₀ : 0 < ē₀) :
    ∃ q : ℝ, 0 < q ∧ q ≤ ē₀ ∧ ∃ (M : ℕ) (_ : NeZero M), 9 ≤ M ∧ L ∣ M ∧ Odd (M / L) ∧
      4 * L < M ∧ M₀ ≤ M ∧
      (0 : LatticeLink (Fin 3 → ZMod (M * 13)) (Fin 3) → ℝ) ∈
        chamberPhotonDomain L (1 + 1) (M * 13) (L * L ^ 1) (by ring) M
          ((L : ℝ) ^ (1 / 2 : ℝ) * q) ε α ∧
      (0 : LatticeLink (Fin 3 → ZMod (L * L ^ 1 * (M * 13))) (Fin 3) → ℂ) ∈
        differenceDomain (ι := Fin 3) (L * L ^ 1)
          (((L : ℝ) ^ (1 / 2 : ℝ) * q) ^ (-1 + 2 * ε))
          (((L : ℝ) ^ (1 / 2 : ℝ) * q) ^ (-1 + 3 * ε)) ∧
      ∃ αχ : Set.powersetCard (Fin 3) 1 → ℝ, ∀ I, Complex.exp (Complex.I * q * αχ I) = -1 := by
  obtain ⟨M, hM9, hLM, hodd, h4, hM₀⟩ := (eventually_chamberInverse_conditions hL hL5 M₀).exists
  have : NeZero M := ⟨by omega⟩
  have he : 0 < (L : ℝ) ^ (1 / 2 : ℝ) * ē₀ :=
    mul_pos (Real.rpow_pos_of_pos (Nat.cast_pos.2 (NeZero.pos L)) _) hē₀
  have hne : (ē₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hē₀.ne'
  have hpi : (ē₀ : ℂ) * ((Real.pi : ℂ) / ē₀) = Real.pi := by field_simp
  have hexp : Complex.exp (Complex.I * ē₀ * ((Real.pi / ē₀ : ℝ) : ℂ)) = -1 := by
    rw [Complex.ofReal_div, mul_assoc, hpi, mul_comm]
    exact Complex.exp_pi_mul_I
  exact ⟨ē₀, hē₀, le_rfl, M, inferInstance, hM9, hLM, hodd, h4, hM₀,
    zero_mem_chamberPhotonDomain L (1 + 1) (M * 13) (L * L ^ 1) (by ring) M he ε α,
    Extraction.zero_mem_differenceDomain_chamber he, fun _ ↦ Real.pi / ē₀, fun _ ↦ hexp⟩

/-- **The premises of the shift identity at the step data hold off the trivial background**
(witness of `exists_chargeCeiling_secondEvaluation_comp_fluctuationShift_chamberStep` with
`A' ≠ 0`; review RV106 F9): for odd `L` with `L^{3/4} ≥ 8/3`, `0 < ε ≤ 1/200`, `0 ≤ α < 1`, the
block basis `b`, every threshold `M₀` and every charge ceiling `ē₀ > 0` there are a charge
`0 < q ≤ ē₀` and a cube side `M = L^j` (`9 ≤ M`, `L ∣ M`, `M/L` odd, `4 L < M`, `M ≥ M₀`) such
that at every level `k`, with `K' = 13`, there are a NONZERO background `A' ∈ Dom_{k+1}` at the
charge `L^{1/2} q` (`exists_chamberStepIntegrableOn_data`), `𝒞' = 0 ∈ 𝔛_{k+1}`, the printed mass
`μ = 1/2 = L^k m₀` and an ANTIPERIODIC character `α_χ = π / q`; with `B = 𝒯 + A_χ` (the right
disjunct) these are the premises of the theorem. -/
theorem secondEvaluation_comp_fluctuationShift_chamberStep_data_ne (L : ℕ) [NeZero L]
    (hL : Odd L) (hL38 : (8 / 3 : ℝ) ≤ (L : ℝ) ^ (3 / 4 : ℝ)) {ε α : ℝ} (hε : 0 < ε)
    (hε' : ε ≤ 1 / 200) (hα0 : 0 ≤ α) (hα1 : α < 1) {κb : Type*} [Fintype κb]
    (bE : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L)) (M₀ ē₀ : ℝ) (hē₀ : 0 < ē₀) :
    ∃ q : ℝ, 0 < q ∧ q ≤ ē₀ ∧ ∃ (M : ℕ) (_ : NeZero M), 9 ≤ M ∧ L ∣ M ∧ Odd (M / L) ∧
      4 * L < M ∧ M₀ ≤ M ∧ ∀ k : ℕ,
      (∃ A' : LatticeLink (Fin 3 → ZMod (M * 13)) (Fin 3) → ℝ, A' ≠ 0 ∧
        A' ∈ chamberPhotonDomain L (k + 1) (M * 13) (L * L ^ k) (by ring) M
          ((L : ℝ) ^ (1 / 2 : ℝ) * q) ε α) ∧
      (0 : LatticeLink (Fin 3 → ZMod (L * L ^ k * (M * 13))) (Fin 3) → ℂ) ∈
        differenceDomain (ι := Fin 3) (L * L ^ k)
          (((L : ℝ) ^ (1 / 2 : ℝ) * q) ^ (-1 + 2 * ε))
          (((L : ℝ) ^ (1 / 2 : ℝ) * q) ^ (-1 + 3 * ε)) ∧
      (∃ μ m₀ : ℝ, μ = (L : ℝ) ^ k * m₀ ∧ 0 < μ ∧ μ ≤ 1) ∧
      ∃ αχ : Set.powersetCard (Fin 3) 1 → ℝ, ∀ I, Complex.exp (Complex.I * q * αχ I) = -1 := by
  obtain ⟨q, hq, hqē, M, _, hM9, hLM, hodd, h4, hM₀, hk⟩ :=
    exists_chamberStepIntegrableOn_data L hL hL38 hε hε' hα0 hα1 bE ē₀ M₀ 0 hē₀
  refine ⟨q, hq, hqē, M, inferInstance, hM9, hLM, hodd, h4, hM₀, fun k ↦ ?_⟩
  let _ : LinearOrder (ActivityLeg (L ^ k * (L * (M * 13))) (L ^ k * M) (Fin 2 ⊕ Fin 2)) :=
    LinearOrder.lift' _ (Fintype.equivFin _).injective
  obtain ⟨A', hA'0, hA', -, hC'⟩ := hk k
  have hL0 : (L : ℝ) ^ k ≠ 0 := (pow_pos (Nat.cast_pos.2 (NeZero.pos L)) k).ne'
  have hne : (q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hq.ne'
  have hpi : (q : ℂ) * ((Real.pi : ℂ) / q) = Real.pi := by field_simp
  have hexp : Complex.exp (Complex.I * q * ((Real.pi / q : ℝ) : ℂ)) = -1 := by
    rw [Complex.ofReal_div, mul_assoc, hpi, mul_comm]
    exact Complex.exp_pi_mul_I
  refine ⟨⟨A', hA'0, hA'⟩, hC', ⟨1 / 2, 1 / (2 * (L : ℝ) ^ k), ?_, by norm_num, by norm_num⟩,
    fun _ ↦ Real.pi / q, fun _ ↦ hexp⟩
  field_simp

end Step

end AbelianGauge
