/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberStepIntegration

/-!
# The background split and the block Gaussian integration at a photon connection

The second step of the proof of the exact block density identity (QED3.tex 31a47c5
prop:rg-step-density-identity, proof l.10800–10838), after the change of variables: the block
integral of the density at the photon connection `𝒜 + 𝒵(ζ)` with the gauge-free averages of
`𝒯 + A_χ`. "Separate the background quadratic term by writing `𝓡(Ψ) = I_k^x(𝒜, 𝒞; Ψ) +
Act_k^x(𝒜 + 𝒵, 𝒞; Ψ) - Act_k^x(𝒜, 𝒞; Ψ)`. The last exponent above is then the background
Gaussian exponent plus `𝓡(Ψ)`. Translation by the means and the block formula give
`δZ_k(𝒯) e^{-⟨Ψ̄', D_{k+1}(𝒯') Ψ'⟩_1} ∫ dμ_I(W) e^{𝓡(Ψ^f)}`."

* `ExteriorAlgebra.WeightedEven.gaussianDensity_eq_gaussianDensity_add`: the background split of
  a Gaussian density, `(det D₀)⁻¹ e^c e^{-⟨Ψ̄, A Ψ⟩ + V} = (det D₀)⁻¹ e^c e^{-⟨Ψ̄, B Ψ⟩ + V'}`,
  `V' = V - ⟨Ψ̄, (A - B) Ψ⟩` (`gaussianFormEven` is linear).
* `AbelianGauge.val_blockIntegral_inputDensityAt_chamberStep`: at the step data, for every photon
  connection `X` of the level-`k` torus and every even interaction `V`, the block integral (with
  the averages of `𝒯 + A_χ`, `b_L = 1/L`, the outgoing fields `L⁻¹ Ψ'`) of the density at the total
  connection `X + 𝒞 + A_χ` is `(det D_k(0))⁻¹ e^c det K_k(𝒯) e^{-⟨Ψ̄', D_{k+1}(𝒯') Ψ'⟩}` times the
  Gaussian integral `∫ e^{-W̄ W}` of `e^{𝓡}` at the substituted fields
  `Ψ = K_k^{-T} W + L⁻¹ H^{cᵀ} Ψ'`, `Ψ̄ = W̄ + L⁻¹ H̄^{cᵀ} Ψ̄'`, where
  `𝓡 = V - ⟨Ψ̄, (D_k(X + 𝒞 + A_χ) - D_k(𝒯 + A_χ)) Ψ⟩` (at `X = 𝒜 + 𝒵`, `V = I_k^x(𝒜 + 𝒵, 𝒞)`
  this is the print's `𝓡`: `Act_k^x(𝒜 + 𝒵) - Act_k^x(𝒜) + I_k^x(𝒜)`), and `D_{k+1}` is the coarse
  operator of the OUTPUT density. The identification of the substituted fields with the print's
  `Ψ^f = Ψ^c + Γ_k(𝒯) W` (`Γ_k = K_k⁻¹`, the means of eq:rg-step-mean-fields) and of `det K_k`
  with `δZ_k(𝒯)` is not done here (route steps A3/A6/B3).

## References

* QED3.tex 31a47c5: prop:rg-step-density-identity l.10707–10770, proof l.10800–10838;
  eq:Gaussian-block-integration l.8127; eq:rg-step-mean-fields l.10477–10481.
-/

@[expose] public section

noncomputable section

open Finset Matrix MeasureTheory

namespace ExteriorAlgebra.WeightedEven

variable {κ : Type*} [Fintype κ] [LinearOrder κ] [DecidableEq κ] (w : κ ×ₗ Fin 2 → ℝ)
  [Fact (∀ q, 0 < w q)]

/-- **Separating the background quadratic term** (QED3.tex 31a47c5 l.10800–10811): the Gaussian
density with quadratic action `A` and interaction `V` is the density with action `B` and
interaction `V - ⟨Ψ̄, (A - B) Ψ⟩` (`gaussianFormEven w (A - B)`, the form `-⟨Ψ̄, (A - B) Ψ⟩`). -/
theorem gaussianDensity_eq_gaussianDensity_add (D₀ A B : Matrix κ κ ℂ) (c : ℂ)
    (V : WeightedEven (Pi.basisFun ℂ (κ ×ₗ Fin 2)) w) :
    gaussianDensity w D₀ A c V = gaussianDensity w D₀ B c (V + gaussianFormEven w (A - B)) := by
  have h : gaussianFormEven w A + V = gaussianFormEven w B + (V + gaussianFormEven w (A - B)) := by
    apply val_injective
    have hA : gaussianForm A = gaussianForm B + gaussianForm (A - B) := by
      rw [← gaussianForm_add]
      congr 1
      abel
    simp only [map_add, val_gaussianFormEven, hA]
    abel
  rw [gaussianDensity, gaussianDensity, h]

end ExteriorAlgebra.WeightedEven

namespace AbelianGauge

open LatticeGauge LatticeGauge.Abelian AffineSignedPerm Extraction ExteriorAlgebra

section Step

/-- **The block Gaussian integration of the step at a photon connection** (QED3.tex 31a47c5
prop:rg-step-density-identity, proof l.10800–10838; route step A3 up to the identification of
the substituted fields with `Ψ^f`): at the step data (level-`k` torus `(ℤ/L^k (L N))³`, the
gauge-free averages `𝒜_k(±(𝒯 + A_χ))` into the `L`-blocks, `b_L = 1/L` on the pairing of measure
`L³`, the outgoing fields `L⁻¹ Ψ'`, `L⁻¹ Ψ̄'`), for every photon connection `X` and every even
interaction `V`, the block integral of the density `𝓕(X + 𝒞 + A_χ; V)` (`inputDensityAt`) is
`(det D_k(A_χ))⁻¹ e^c det K_k(𝒯) e^{-⟨Ψ̄', D_{k+1}(𝒯') Ψ'⟩}` times the Gaussian integral
`∫ e^{-W̄ W}` of `e^{𝓡}`, `𝓡 = V - ⟨Ψ̄, (D_k(X + 𝒞 + A_χ) - D_k(𝒯 + A_χ)) Ψ⟩`, at the substituted
fields `K_k^{-T} W + L⁻¹ H^{cᵀ} Ψ'`, `W̄ + L⁻¹ H̄^{cᵀ} Ψ̄'` (the background split
`gaussianDensity_eq_gaussianDensity_add`, the Gaussian form joining the block action
`val_blockIntegral_gaussianDensity`, and the block formula at the step data
`berezinPartial_exp_blockAction_chamberStep` at `P₀ = P₁ = 1`). `D_{k+1}` is the coarse operator
of the output density (charge `L^{1/2} q`, character `L^{-1/2} α_χ`, mass `L μ`). Domain
hypotheses `hF`, `hK` as in `berezinPartial_exp_blockAction_chamberStep` (witness
`isUnit_det_chamberStep_witness`). -/
theorem val_blockIntegral_inputDensityAt_chamberStep (L : ℕ) [NeZero L] (k N : ℕ) [NeZero N]
    {s : Type*} [DecidableEq s] [Fintype s] [LinearOrder ((Fin 3 → ZMod (L * N)) × s)]
    [LinearOrder ((Fin 3 → ZMod N) × s)] (hL : 1 < L) (hk : 1 ≤ k)
    (hT' : L * L ^ k * N = L ^ (k + 1) * N) (h : L ^ k * (L * N) = L ^ (k + 1) * N)
    (e : L * L ^ k * N = L ^ k * (L * N)) (γ : Fin 3 → Matrix s s ℂ) (w : Fin 4 → ℝ)
    (ρ μ q : ℝ) (αχ : Set.powersetCard (Fin 3) 1 → ℝ)
    (εv ext : ℂ) (A' : LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ)
    (C' : LatticeLink (Fin 3 → ZMod (L * L ^ k * N)) (Fin 3) → ℂ)
    (X : LatticeLink (Fin 3 → ZMod (L ^ k * (L * N))) (Fin 3) → ℂ)
    (V : WeightedEven (Pi.basisFun ℂ (((Fin 3 → ZMod (L * N)) × s) ×ₗ Fin 2)) 1)
    (hF : IsUnit (blockedOperatorC (n := 2) (ZMod.torusCast (L ^ k * (L * N))) γ
      w ρ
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
      (1 / (L : ℝ))).det) :
    WeightedEven.val _ 1 (WeightedEven.blockIntegral 1 1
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
        (inputDensityAt (n := 2) (ZMod.torusCast (L ^ k * (L * N))) γ
          w ρ (fun x ↦ torusBlockIndex (L ^ k) (L * N) (siteCast rfl x))
          ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μ εv (L * N) ext
          (linkPhaseC q (chamberSeamField (L ^ k * (L * N)) αχ))
          (chamberSitePhase L k q (chamberSeamField (L ^ k * (L * N)) αχ))
          (linkPhaseC q (X + (connectionScale L (L ^ k) N (C', 0)).1 +
            chamberSeamField (L ^ k * (L * N)) αχ))
          (chamberSitePhase L k q (X + (connectionScale L (L ^ k) N (C', 0)).1 +
            chamberSeamField (L ^ k * (L * N)) αχ)) V)) =
      (((coarseOperatorC (n := 2) (ZMod.torusCast (L ^ k * (L * N))) γ
          w ρ (fun x ↦ torusBlockIndex (L ^ k) (L * N) (siteCast rfl x))
          ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μ
          (linkPhaseC q (chamberSeamField (L ^ k * (L * N)) αχ))
          (chamberSitePhase L k q (chamberSeamField (L ^ k * (L * N)) αχ))).det)⁻¹ *
          Complex.exp (-(εv * ((L * N : ℕ) : ℂ) ^ 3) + ext)) •
      ((ChamberDirac.terminalFineMaps (coarseOperatorC (n := 2)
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
                (WeightedEven.val _ 1 (NormedSpace.exp (V + WeightedEven.gaussianFormEven 1
                  (coarseOperatorC (n := 2) (ZMod.torusCast (L ^ k * (L * N))) γ
                    w ρ
                    (fun x ↦ torusBlockIndex (L ^ k) (L * N) (siteCast rfl x))
                    ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μ
                    (linkPhaseC q (X + (connectionScale L (L ^ k) N (C', 0)).1 +
                      chamberSeamField (L ^ k * (L * N)) αχ))
                    (chamberSitePhase L k q (X + (connectionScale L (L ^ k) N (C', 0)).1 +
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
                          chamberSeamField (L ^ k * (L * N)) αχ))))))))) := by
  have hy : ∀ y : ExteriorAlgebra ℂ (((Fin 3 → ZMod (L * N)) × s) ×ₗ Fin 2 → ℂ),
      ExteriorAlgebra.map (pairMap (1 : Matrix ((Fin 3 → ZMod (L * N)) × s)
        ((Fin 3 → ZMod (L * N)) × s) ℂ) 1) y = y := fun y ↦ by
    rw [pairMap_one_one, ExteriorAlgebra.map_id, AlgHom.id_apply]
  have key := berezinPartial_exp_blockAction_chamberStep L k N hL hk hT' h e γ
    w ρ μ q αχ A' C' hF hK
    (G := (Fin 3 → ZMod (L * N)) × s) 1 1
  simp only [hy] at key
  have hb : ((((1 : ℝ) / L : ℝ) : ℂ) * (L : ℂ) ^ 3) =
      ((((1 : ℝ) / L : ℝ) : ℂ) * ((L ^ 3 : ℕ) : ℂ)) := by
    push_cast
    ring
  unfold inputDensityAt
  rw [WeightedEven.gaussianDensity_eq_gaussianDensity_add _ _ _
      (coarseOperatorC (n := 2) (ZMod.torusCast (L ^ k * (L * N))) γ
        w ρ (fun x ↦ torusBlockIndex (L ^ k) (L * N) (siteCast rfl x))
        ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μ
        (linkPhaseC q ((((L : ℝ) ^ (1 / 2 : ℝ) : ℝ) : ℂ) • chamberPhotonField L (k + 1) N h A' +
          (connectionScale L (L ^ k) N (C', 0)).1 + chamberSeamField (L ^ k * (L * N)) αχ))
        (chamberSitePhase L k q ((((L : ℝ) ^ (1 / 2 : ℝ) : ℝ) : ℂ) •
          chamberPhotonField L (k + 1) N h A' + (connectionScale L (L ^ k) N (C', 0)).1 +
            chamberSeamField (L ^ k * (L * N)) αχ))),
    WeightedEven.val_blockIntegral_gaussianDensity, hb, key]

end Step

end AbelianGauge
