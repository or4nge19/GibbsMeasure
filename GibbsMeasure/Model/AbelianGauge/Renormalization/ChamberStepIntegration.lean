/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberStepChangeOfVariables

/-!
# The block Gaussian integration of the step at the chamber data

The second step of the proof of the exact block density identity (QED3.tex 31a47c5
prop:rg-step-density-identity, proof l.10800–10838, used by thm:rgnl-current-step l.12744–12747):
after the change of variables, "separate the background quadratic term"; "translation by the
means eq:rg-step-mean-fields and the block formula eq:Gaussian-block-integration give
`δZ_k(𝒯) e^{-⟨Ψ̄', D_{k+1}(𝒯') Ψ'⟩_1} ∫ dμ_I(W) e^{𝓡(Ψ^f)}`".

* `ExteriorAlgebra.WeightedEven.val_blockIntegral_gaussianDensity`: the block integral of a
  Gaussian density `(det D₀)⁻¹ e^c exp(-⟨Ψ̄, D Ψ⟩ + V)` is
  `(det D₀)⁻¹ e^c ∫ DΨ e^{blockAction D} e^V`: the Gaussian form of the density joins the block
  action (`blockAction D = -⟨Ψ̄, D Ψ⟩ + blockAction 0`, central and nilpotent).
* `AbelianGauge.berezinPartial_exp_blockAction_chamberStep`: at the step data (the gauge-free
  composite connection `𝒯 + A_χ`, the averages `𝒜_k(±(𝒯 + A_χ))` into the `L`-blocks of the
  level-`k` unit lattice, `b_L = 1/L`, the scaled outgoing fields `L⁻¹ Ψ'`, `L⁻¹ Ψ̄'`), the block
  integral of an interaction in substituted generators `pairMap P₀ P₁ y` is
  `det K_k · exp(-⟨Ψ̄', D_{k+1}(𝒯') Ψ'⟩) ∫ e^{-W̄ W} (Ψ ↦ K_k^{-T} P₀ W + L⁻¹ (P₀ᵀ H^c)ᵀ Ψ') y`,
  with `D_{k+1}` EXACTLY the coarse operator of the output density (`chamberInputDensity` at
  level `k + 1`: charge `L^{1/2} q`, character `L^{-1/2} α_χ`, mass `L μ`): the coarse-operator
  identity `terminalCoarseMaps_coarseOperatorC_step` and the scalar `(L⁻¹)² L³ L⁻¹ = 1` (the
  pairing of the `L`-blocks has measure `L³`, the outgoing fields are `L⁻¹ Ψ'`). Domain
  hypotheses (`F_∞`, `K_k` invertible: "whenever `S_k(B)` and `Γ_k(B)` exist", l.10341–10345),
  witnessed at every step connection by `isUnit_det_chamberStep_witness`.

Not here (route steps A3/A4): the identification of the substituted fields with
`Ψ^f = Ψ^c + Γ_k W` and of the mean field `(P₀ᵀ H^c)ᵀ` with the outgoing induced fields
`ψ^{0,#} = H_{k+1}(𝒯') Ψ'` (`meanFieldC_mul_terminalFieldMaps_chamber`; its barred form at the
chamber data is owed), and `det K_k = δZ_k(𝒯)` with the zero normalisation.

## References

* QED3.tex 31a47c5: prop:rg-step-density-identity l.10707–10770, its proof l.10800–10838;
  eq:Gaussian-block-integration l.8127; eq:rg-step-coarse-scaling l.10467–10472.
-/

@[expose] public section

noncomputable section

open Finset Matrix MeasureTheory ExteriorAlgebra

namespace ExteriorAlgebra.WeightedEven

section Gaussian

variable {κ μ : Type*} [Fintype κ] [LinearOrder κ] [DecidableEq κ] [Fintype μ] [LinearOrder μ]
  (w : κ ×ₗ Fin 2 → ℝ) [Fact (∀ q, 0 < w q)] (w₂ : μ ×ₗ Fin 2 → ℝ)

omit [LinearOrder μ] in
/-- **The Gaussian form of a density joins the block action** (QED3.tex 31a47c5 l.10800–10812):
`∫ DΨ e^{blockAction 0} (det D₀)⁻¹ e^c e^{-⟨Ψ̄, D Ψ⟩ + V} =
(det D₀)⁻¹ e^c ∫ DΨ e^{blockAction D} e^V`. -/
theorem val_blockIntegral_gaussianDensity (D₀ D : Matrix κ κ ℂ) (c : ℂ)
    (V : WeightedEven (Pi.basisFun ℂ (κ ×ₗ Fin 2)) w) (Q Qb : Matrix μ κ ℂ) (b : ℂ)
    (φ φ' : μ → μ ×ₗ Fin 2 → ℂ) :
    val _ w₂ (blockIntegral w w₂ Q Qb b φ φ' (gaussianDensity w D₀ D c V)) =
      ((D₀.det)⁻¹ * Complex.exp c) • berezinPartial (Pi.basisFun ℂ (κ ×ₗ Fin 2))
        (IsNilpotent.exp (blockAction D Q Qb b φ φ') *
          map (LinearMap.inl ℂ _ (μ ×ₗ Fin 2 → ℂ)) (val _ w (NormedSpace.exp V))) := by
  have hc : map (LinearMap.inl ℂ (κ ×ₗ Fin 2 → ℂ) (μ ×ₗ Fin 2 → ℂ)) (gaussianForm D) ∈
      Subalgebra.center ℂ (ExteriorAlgebra ℂ ((κ ×ₗ Fin 2 → ℂ) × (μ ×ₗ Fin 2 → ℂ))) := by
    rw [map_gaussianForm]
    exact Subalgebra.neg_mem _ (sum_ι_mul_ι_mem_center _ _ _)
  have hn : IsNilpotent (map (LinearMap.inl ℂ (κ ×ₗ Fin 2 → ℂ) (μ ×ₗ Fin 2 → ℂ))
      (gaussianForm D)) := (isNilpotent_gaussianForm D).map _
  have hsplit : blockAction D Q Qb b φ φ' = blockAction 0 Q Qb b φ φ' +
      map (LinearMap.inl ℂ (κ ×ₗ Fin 2 → ℂ) (μ ×ₗ Fin 2 → ℂ)) (gaussianForm D) := by
    rw [blockAction, blockAction, gaussianForm_zero, map_zero, zero_sub, neg_add_eq_sub]
  rw [val_blockIntegral, gaussianDensity, map_smul, val_exp_gaussianFormEven_add, map_smul,
    mul_smul_comm, map_smul, map_mul (map (LinearMap.inl ℂ (κ ×ₗ Fin 2 → ℂ) (μ ×ₗ Fin 2 → ℂ))),
    ← mul_assoc, hsplit,
    IsNilpotent.exp_add_of_commute (Subalgebra.mem_center_iff.1 hc _)
      (isNilpotent_blockAction _ _ _ _ _ _) hn,
    IsNilpotent.map_exp (isNilpotent_gaussianForm D)]

end Gaussian

end ExteriorAlgebra.WeightedEven

namespace AffineSignedPerm

section Fermion

variable {V B s G : Type*} [Fintype V] [DecidableEq V] [Fintype B] [DecidableEq B] [Fintype s]
  [DecidableEq s] [LinearOrder (V × s)] [LinearOrder (B × s)] [Fintype G] [LinearOrder G]
  (β : V → B) (ψ : V → ℂˣ) {N : ℕ}

/-- `berezinPartial_exp_blockAction_mul_map_pairMap` read at the product decidable equality of
`V × s` (sites with decidable equality), the form in which the chamber operators are stated. -/
theorem berezinPartial_exp_blockAction_mul_map_pairMap_of_decidableEq
    [Module ℚ (ExteriorAlgebra ℂ ((B × s) ×ₗ Fin 2 → ℂ))]
    [Module ℚ (ExteriorAlgebra ℂ (((V × s) ×ₗ Fin 2 → ℂ) × ((B × s) ×ₗ Fin 2 → ℂ)))]
    (hN0 : N ≠ 0) (hN : ∀ e, #{v | β v = e} = N) (𝒟 : Matrix (V × s) (V × s) ℂ) (bL : ℝ)
    (c : ℂ) (P₀ P₁ : Matrix (V × s) G ℂ) (y : ExteriorAlgebra ℂ (G ×ₗ Fin 2 → ℂ))
    (hK : IsUnit (ChamberDirac.terminalFineMaps 𝒟 (blockAverageUnits (s := s) β ψ)
      (blockLiftUnits (s := s) β ψ) bL).det) :
    berezinPartial (Pi.basisFun ℂ ((V × s) ×ₗ Fin 2))
        (IsNilpotent.exp (blockAction 𝒟 (blockAverageUnits (s := s) β ψ)
          (blockAverageUnits (s := s) β fun v ↦ (ψ v)⁻¹) ((bL : ℂ) * N)
          (fun z ↦ c • (Pi.single (toLex (z, 0)) 1 : (B × s) ×ₗ Fin 2 → ℂ))
          (fun z ↦ c • (Pi.single (toLex (z, 1)) 1 : (B × s) ×ₗ Fin 2 → ℂ))) *
          ExteriorAlgebra.map (LinearMap.inl ℂ _ _) (ExteriorAlgebra.map (pairMap P₀ P₁) y)) =
      (ChamberDirac.terminalFineMaps 𝒟 (blockAverageUnits (s := s) β ψ)
          (blockLiftUnits (s := s) β ψ) bL).det •
        (IsNilpotent.exp (gaussianForm ((c ^ 2 * N) • ChamberDirac.terminalCoarseMaps 𝒟
            (blockAverageUnits (s := s) β ψ) (blockLiftUnits (s := s) β ψ) bL)) *
          berezinPartial (Pi.basisFun ℂ ((V × s) ×ₗ Fin 2))
            (ExteriorAlgebra.map (LinearMap.inl ℂ _ _) (IsNilpotent.exp (gaussianForm 1)) *
              ExteriorAlgebra.map (LinearMap.inl ℂ _ ((B × s) ×ₗ Fin 2 → ℂ) ∘ₗ
                  pairMap ((ChamberDirac.terminalFineMaps 𝒟 (blockAverageUnits (s := s) β ψ)
                    (blockLiftUnits (s := s) β ψ) bL)⁻¹ᵀ * P₀) P₁ +
                LinearMap.inr ℂ ((V × s) ×ₗ Fin 2 → ℂ) _ ∘ₗ
                  (c • pairMap (P₀ᵀ * ChamberDirac.terminalFieldMaps 𝒟
                    (blockAverageUnits (s := s) β ψ) (blockLiftUnits (s := s) β ψ) bL)ᵀ
                    (P₁ᵀ * ChamberDirac.terminalFieldMaps 𝒟ᵀ
                      (blockAverageUnits (s := s) β fun v ↦ (ψ v)⁻¹)
                      (blockLiftUnits (s := s) β fun v ↦ (ψ v)⁻¹) bL)ᵀ)) y)) := by
  have key := berezinPartial_exp_blockAction_mul_map_pairMap β ψ hN0 hN 𝒟 bL c P₀ P₁ y
    (by convert hK using 2)
  convert key

end Fermion

end AffineSignedPerm

namespace AbelianGauge

open LatticeGauge LatticeGauge.Abelian AffineSignedPerm Extraction

section Step

/-- **The block Gaussian integration at the step data** (QED3.tex 31a47c5
prop:rg-step-density-identity, proof l.10812–10838: "Translation by the means
eq:rg-step-mean-fields and the block formula eq:Gaussian-block-integration give
`δZ_k(𝒯) e^{-⟨Ψ̄', D_{k+1}(𝒯') Ψ'⟩_1} ∫ dμ_I(W) e^{𝓡(Ψ^f)}`"): at the gauge-free composite
connection `𝒯 + A_χ` of the level-`k` torus `(ℤ/L^k (L N))³` (`𝒯 = L^{1/2} H_{k+1}^ph A' + 𝒞'_L`),
with the averages `𝒜_k(±(𝒯 + A_χ))` into the `L`-blocks, `b_L = 1/L` on the pairing of measure
`L³`, the outgoing fields `L⁻¹ Ψ'`, `L⁻¹ Ψ̄'`, and an interaction in substituted generators
`pairMap P₀ P₁ y`, the block integral is `det K_k` times `exp(-⟨Ψ̄', D_{k+1}(𝒯') Ψ'⟩)`, with
`D_{k+1}` the coarse operator of the OUTPUT density (level `k + 1`, charge `L^{1/2} q`, character
`L^{-1/2} α_χ`, mass `L μ`, on `(ℤ/L L^k N)³`), times the Gaussian integral of `y` at the
substituted fields `K_k^{-T} P₀ W + L⁻¹ (P₀ᵀ H^c)ᵀ Ψ'`, `P₁ W̄ + L⁻¹ (P₁ᵀ H̄^c)ᵀ Ψ̄'`. The
invertibility of `F_∞` and `K_k` is the print's domain (l.10341–10345); witness at every step
connection `isUnit_det_chamberStep_witness`. -/
theorem berezinPartial_exp_blockAction_chamberStep (L : ℕ) [NeZero L] (k N : ℕ) [NeZero N]
    {s : Type*} [DecidableEq s] [Fintype s] [LinearOrder ((Fin 3 → ZMod (L * N)) × s)]
    [LinearOrder ((Fin 3 → ZMod N) × s)] (hL : 1 < L) (hk : 1 ≤ k)
    (hT' : L * L ^ k * N = L ^ (k + 1) * N) (h : L ^ k * (L * N) = L ^ (k + 1) * N)
    (e : L * L ^ k * N = L ^ k * (L * N)) (γ : Fin 3 → Matrix s s ℂ) (w : Fin 4 → ℝ)
    (ρ μ q : ℝ) (αχ : Set.powersetCard (Fin 3) 1 → ℝ)
    (A' : LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ)
    (C' : LatticeLink (Fin 3 → ZMod (L * L ^ k * N)) (Fin 3) → ℂ)
    (hF : IsUnit (blockedOperatorC (n := 2) (ZMod.torusCast (L ^ k * (L * N))) γ w ρ
      (fun x ↦ torusBlockIndex (L ^ k) (L * N) (siteCast rfl x)) ((L ^ k : ℕ) : ℝ)⁻¹
      (blockPenaltyCoeff L k) μ
      (linkPhaseC q ((((L : ℝ) ^ (1 / 2 : ℝ) : ℝ) : ℂ) • chamberPhotonField L (k + 1) N h A' +
        (connectionScale L (L ^ k) N (C', 0)).1 + chamberSeamField (L ^ k * (L * N)) αχ))
      (chamberSitePhase L k q ((((L : ℝ) ^ (1 / 2 : ℝ) : ℝ) : ℂ) •
          chamberPhotonField L (k + 1) N h A' +
        (connectionScale L (L ^ k) N (C', 0)).1 + chamberSeamField (L ^ k * (L * N)) αχ))).det)
    (hK : IsUnit (ChamberDirac.terminalFineMaps (coarseOperatorC (n := 2)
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
      (1 / (L : ℝ))).det)
    {G : Type*} [Fintype G] [LinearOrder G] (P₀ P₁ : Matrix ((Fin 3 → ZMod (L * N)) × s) G ℂ)
    (y : ExteriorAlgebra ℂ (G ×ₗ Fin 2 → ℂ)) :
    berezinPartial (Pi.basisFun ℂ (((Fin 3 → ZMod (L * N)) × s) ×ₗ Fin 2))
        (IsNilpotent.exp (blockAction (coarseOperatorC (n := 2)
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
          (blockAverageUnits (s := s) (torusBlockIndex L N) fun v ↦ (chamberBlockPhase L k N q
            ((((L : ℝ) ^ (1 / 2 : ℝ) : ℝ) : ℂ) • chamberPhotonField L (k + 1) N h A' +
              (connectionScale L (L ^ k) N (C', 0)).1 +
                chamberSeamField (L ^ k * (L * N)) αχ) v)⁻¹)
          ((((1 : ℝ) / L : ℝ) : ℂ) * ((L ^ 3 : ℕ) : ℂ))
          (fun z ↦ (L : ℂ)⁻¹ •
            (Pi.single (toLex (z, 0)) 1 : ((Fin 3 → ZMod N) × s) ×ₗ Fin 2 → ℂ))
          (fun z ↦ (L : ℂ)⁻¹ •
            (Pi.single (toLex (z, 1)) 1 : ((Fin 3 → ZMod N) × s) ×ₗ Fin 2 → ℂ))) *
          ExteriorAlgebra.map (LinearMap.inl ℂ _ _) (ExteriorAlgebra.map (pairMap P₀ P₁) y)) =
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
        (1 / (L : ℝ))).det •
        (IsNilpotent.exp (gaussianForm (coarseOperatorC (n := 2)
          (ZMod.torusCast (L * L ^ k * N)) γ w ρ
          (fun x ↦ torusBlockIndex (L ^ (k + 1)) N (siteCast hT' x)) ((L ^ (k + 1) : ℕ) : ℝ)⁻¹
          (blockPenaltyCoeff L (k + 1)) (L * μ)
          (linkPhaseC ((L : ℝ) ^ (1 / 2 : ℝ) * q) (chamberPhotonField L (k + 1) N hT' A' + C' +
            chamberSeamField (L * L ^ k * N) ((L : ℝ) ^ (-(1 / 2) : ℝ) • αχ)))
          (chamberSitePhase L (k + 1) ((L : ℝ) ^ (1 / 2 : ℝ) * q)
            (chamberPhotonField L (k + 1) N hT' A' + C' +
              chamberSeamField (L * L ^ k * N) ((L : ℝ) ^ (-(1 / 2) : ℝ) • αχ))))) *
          berezinPartial (Pi.basisFun ℂ (((Fin 3 → ZMod (L * N)) × s) ×ₗ Fin 2))
            (ExteriorAlgebra.map (LinearMap.inl ℂ _ _) (IsNilpotent.exp (gaussianForm 1)) *
              ExteriorAlgebra.map (LinearMap.inl ℂ _ (((Fin 3 → ZMod N) × s) ×ₗ Fin 2 → ℂ) ∘ₗ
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
                    (blockAverageUnits (s := s) (torusBlockIndex L N) (chamberBlockPhase L k N q
                      ((((L : ℝ) ^ (1 / 2 : ℝ) : ℝ) : ℂ) • chamberPhotonField L (k + 1) N h A' +
                        (connectionScale L (L ^ k) N (C', 0)).1 +
                          chamberSeamField (L ^ k * (L * N)) αχ)))
                    (blockLiftUnits (s := s) (torusBlockIndex L N) (chamberBlockPhase L k N q
                      ((((L : ℝ) ^ (1 / 2 : ℝ) : ℝ) : ℂ) • chamberPhotonField L (k + 1) N h A' +
                        (connectionScale L (L ^ k) N (C', 0)).1 +
                          chamberSeamField (L ^ k * (L * N)) αχ)))
                    (1 / (L : ℝ)))⁻¹ᵀ * P₀) P₁ +
                LinearMap.inr ℂ ((((Fin 3 → ZMod (L * N)) × s) ×ₗ Fin 2 → ℂ)) _ ∘ₗ
                  ((L : ℂ)⁻¹ • pairMap (P₀ᵀ * ChamberDirac.terminalFieldMaps (coarseOperatorC
                    (n := 2) (ZMod.torusCast (L ^ k * (L * N))) γ w ρ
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
                    (blockAverageUnits (s := s) (torusBlockIndex L N) (chamberBlockPhase L k N q
                      ((((L : ℝ) ^ (1 / 2 : ℝ) : ℝ) : ℂ) • chamberPhotonField L (k + 1) N h A' +
                        (connectionScale L (L ^ k) N (C', 0)).1 +
                          chamberSeamField (L ^ k * (L * N)) αχ)))
                    (blockLiftUnits (s := s) (torusBlockIndex L N) (chamberBlockPhase L k N q
                      ((((L : ℝ) ^ (1 / 2 : ℝ) : ℝ) : ℂ) • chamberPhotonField L (k + 1) N h A' +
                        (connectionScale L (L ^ k) N (C', 0)).1 +
                          chamberSeamField (L ^ k * (L * N)) αχ)))
                    (1 / (L : ℝ)))ᵀ
                    (P₁ᵀ * ChamberDirac.terminalFieldMaps (coarseOperatorC (n := 2)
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
                    (1 / (L : ℝ)))ᵀ)) y)) := by
  have hN : ∀ z : Fin 3 → ZMod N,
      #{v : Fin 3 → ZMod (L * N) | torusBlockIndex L N v = z} = L ^ 3 := fun z ↦ by
    have := card_filter_torusBlockIndex_siteCast (T := L * N) L rfl z
    simpa only [siteCast_rfl] using this
  have key := berezinPartial_exp_blockAction_mul_map_pairMap_of_decidableEq (s := s)
    (torusBlockIndex L N) _ (N := L ^ 3) (pow_ne_zero 3 (NeZero.ne L)) hN _ (1 / (L : ℝ))
    ((L : ℂ)⁻¹) P₀ P₁ y hK
  rw [terminalCoarseMaps_coarseOperatorC_step L k N hL hk hT' h e γ w ρ μ q αχ A' C' hF hK,
    smul_smul] at key
  have hL0 : (L : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne L)
  have hsc : (L : ℂ)⁻¹ ^ 2 * ((L ^ 3 : ℕ) : ℂ) * (((L : ℝ) : ℂ))⁻¹ = 1 := by
    push_cast
    field_simp
  rw [hsc, one_smul] at key
  exact key

/-- **Witness of the invertibility domain at every step connection** (the premises `hF`, `hK` of
`berezinPartial_exp_blockAction_chamberStep`; every `A'`, `𝒞'`, charge and character, the
antiperiodic one included): at zero hopping weights and unit mass, `F_∞ = 1 + b_k 𝒬♯𝒬` and
`K_k = D_k + b_L 𝒜♯𝒜` are invertible at the composite connection `𝒯 + A_χ` of the step (the
proof of `isUnit_det_chamberTwoLevel_witness`, which does not use the connection). -/
theorem isUnit_det_chamberStep_witness (L : ℕ) [NeZero L] (k N : ℕ) [NeZero N] {s : Type*}
    [DecidableEq s] [Fintype s] (hL : 1 < L) (hk : 1 ≤ k) (h : L ^ k * (L * N) = L ^ (k + 1) * N)
    (γ : Fin 3 → Matrix s s ℂ) (q : ℝ) (αχ : Set.powersetCard (Fin 3) 1 → ℝ)
    (A' : LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ)
    (C' : LatticeLink (Fin 3 → ZMod (L * L ^ k * N)) (Fin 3) → ℂ) :
    IsUnit (blockedOperatorC (n := 2) (ZMod.torusCast (L ^ k * (L * N))) γ 0 0
      (fun x ↦ torusBlockIndex (L ^ k) (L * N) (siteCast rfl x)) ((L ^ k : ℕ) : ℝ)⁻¹
      (blockPenaltyCoeff L k) 1
      (linkPhaseC q ((((L : ℝ) ^ (1 / 2 : ℝ) : ℝ) : ℂ) • chamberPhotonField L (k + 1) N h A' +
        (connectionScale L (L ^ k) N (C', 0)).1 + chamberSeamField (L ^ k * (L * N)) αχ))
      (chamberSitePhase L k q ((((L : ℝ) ^ (1 / 2 : ℝ) : ℝ) : ℂ) •
          chamberPhotonField L (k + 1) N h A' +
        (connectionScale L (L ^ k) N (C', 0)).1 + chamberSeamField (L ^ k * (L * N)) αχ))).det ∧
    IsUnit (ChamberDirac.terminalFineMaps (coarseOperatorC (n := 2)
      (ZMod.torusCast (L ^ k * (L * N))) γ 0 0
      (fun x ↦ torusBlockIndex (L ^ k) (L * N) (siteCast rfl x)) ((L ^ k : ℕ) : ℝ)⁻¹
      (blockPenaltyCoeff L k) 1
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
      (1 / (L : ℝ))).det := by
  set B := (((L : ℝ) ^ (1 / 2 : ℝ) : ℝ) : ℂ) • chamberPhotonField L (k + 1) N h A' +
    (connectionScale L (L ^ k) N (C', 0)).1 + chamberSeamField (L ^ k * (L * N)) αχ with hB
  have hLr : (1 : ℝ) < L := by exact_mod_cast hL
  have hb : 0 < blockPenaltyCoeff (L : ℝ) k :=
    lt_of_lt_of_le (sub_pos.2 (inv_lt_one_of_one_lt₀ hLr)) (sub_le_blockPenaltyCoeff hLr hk)
  have h0 : ∀ (z : CubicalCell (Fin 3 → ZMod (L ^ k * (L * N))) (Fin 3) 1 → ℂ) (i : Fin 4),
      bondDifferenceC (n := 2) (ZMod.torusCast (L ^ k * (L * N))) γ 0 0 z i = 0 := fun z i ↦ by
    simpa using bondDifferenceC_smul_weights (n := 2) (ZMod.torusCast (L ^ k * (L * N))) γ
      (0 : Fin 4 → ℝ) 0 z 0 i
  have hβ : Function.Surjective fun v : (Fin 3 → ZMod (L ^ k * (L * N))) × SignedPerm (Fin 3) ↦
      torusBlockIndex (L ^ k) (L * N) (siteCast rfl v.1) := fun y ↦
    ⟨(torusBlockCenter (L ^ k) (L * N) y, 1), by
      simp only [siteCast_rfl]
      exact torusBlockIndex_torusBlockCenter y⟩
  have hQ := blockAverageUnits_mul_blockLiftUnits (s := s) _
    (fun v : (Fin 3 → ZMod (L ^ k * (L * N))) × SignedPerm (Fin 3) ↦ chamberSitePhase L k q B v.1)
    hβ
  have hπ : Function.Surjective (torusBlockIndex L N : (Fin 3 → ZMod (L * N)) → _) :=
    fun z ↦ ⟨torusBlockCenter L N z, torusBlockIndex_torusBlockCenter z⟩
  have hQ₂ := blockAverageUnits_mul_blockLiftUnits (s := s) _ (chamberBlockPhase L k N q B) hπ
  constructor
  · unfold blockedOperatorC
    simp only [h0, Finset.sum_const_zero, smul_zero, zero_add]
    exact ChamberDirac.isUnit_det_terminalFineMaps_smul_one hQ one_pos hb.le
  · unfold coarseOperatorC
    simp only [h0, Finset.sum_const_zero, smul_zero, zero_add]
    rw [ChamberDirac.terminalCoarseMaps_smul_one hQ one_pos hb.le]
    exact ChamberDirac.isUnit_det_terminalFineMaps_smul_one hQ₂
      (div_pos (mul_pos hb one_pos) (by linarith)) (one_div_nonneg.2 (Nat.cast_nonneg L))

end Step

end AbelianGauge
