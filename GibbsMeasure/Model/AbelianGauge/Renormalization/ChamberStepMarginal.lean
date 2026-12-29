/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberStepIntegrableOn
public import GibbsMeasure.Model.AbelianGauge.Renormalization.StepTransformMarginal

/-!
# The outgoing integration of the step

Route step B8 of the proof of `thm:rgnl-current-step` (QED3.tex 31a47c5 l.12843–12848):
"Integrating the outgoing generators and using eq:rg-step-block-marginal gives
eq:rgnl-integrated-step." followed by the integrability sentence of l.12845–12847 (proved as
the box theorem `exists_chargeCeiling_integrableOn_chamberInputDensity`).

* `exists_chargeCeiling_berezin_val_stepTransform_chamberInputDensity`: the part that does not use
  the exact step identity: the Berezin integral of the block transformation `T_k^x 𝓕_k^x` is
  `∫_{Box_k} dμ_I(ζ) y_k^x(A_k(ζ); 𝒞'_L)` (`berezin_val_stepTransform_one` with its premise `hF`
  from the box theorem).
* `exists_chargeCeiling_chamberTerminalDensity_succ_eq_setIntegral_of_stepTransform_eq`: REDUCTION
  of eq:rgnl-integrated-step to the exact step identity eq:rgnl-exact-step: for any outgoing data,
  if `T_k^x 𝓕_k^x = 𝓕_{k+1}^x` then `y_{k+1}^x(A'; 𝒞') = ∫_{Box_k} dμ_I(ζ) y_k^x(A_k(ζ); 𝒞'_L)`.
  The missing statement is eq:rgnl-exact-step at the outgoing data of the print (route step B7).
-/

@[expose] public section

noncomputable section

open Finset Matrix MeasureTheory ExteriorAlgebra LatticeGauge LatticeGauge.Abelian EuclideanSpace
  ZMod

namespace AbelianGauge

open AffineSignedPerm Extraction

section Marginal

variable (L : ℕ) [NeZero L]

/-- **The outgoing integration of the step without the exact step identity** (QED3.tex 31a47c5
l.12843–12847, eq:rg-step-block-marginal l.10688–10701 at `b = 1`, `b_L = 1/L`, `c_k = 1`): in
the frame of the box theorem (one charge ceiling `ē₀` and one cube threshold `M₀`, then every
charge `0 < q ≤ ē₀`, level `k ≥ 1`, cube side `M ≥ 9` with `L ∣ M`, `M/L` odd, `4 L < M`,
`M ≥ M₀`, `K' ≥ 13`, box radius `p_{0,k} ≤ q^{-ε/4}`, `A' ∈ Dom_{k+1}`, `𝒞' ∈ 𝔛_{k+1}`, character
`α_χ`, mass `μ ∈ [0, 1]`, generator orders, scalars, polymers, external scalars and activities
`𝓔 ∈ K_k^{x,ℂ}` at any rate `κ`), the Berezin integral over the outgoing generators of the block
transformation `T_k^x` of `ζ ↦ 𝓕_k^x(A_k(ζ), 𝒞'_L)` is `∫_{Box_k} dμ_I(ζ) y_k^x(A_k(ζ); 𝒞'_L)`
(`berezin_val_stepTransform_one`, its premise from
`exists_chargeCeiling_integrableOn_chamberInputDensity`). -/
theorem exists_chargeCeiling_berezin_val_stepTransform_chamberInputDensity {ρ : ℝ} (hρ : 0 < ρ)
    (hL : Odd L) (hL38 : (8 / 3 : ℝ) ≤ (L : ℝ) ^ (3 / 4 : ℝ)) {ε α : ℝ} (hε : 0 < ε)
    (hε' : ε ≤ 1 / 200) (hα0 : 0 ≤ α) (hα1 : α < 1) {κb : Type*} [Fintype κb]
    (bE : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L)) :
    ∃ ē₀ : ℝ, 0 < ē₀ ∧ ∃ M₀ : ℝ, ∀ q : ℝ, 0 < q → q ≤ ē₀ →
      ∀ (M k K' : ℕ) [NeZero M] [NeZero K'], 1 ≤ k → 9 ≤ M → 13 ≤ K' → L ∣ M →
      Odd (M / L) → 4 * L < M → M₀ ≤ M → ∀ p₀ : ℝ, p₀ ≤ q ^ (-ε / 4) →
      ∀ A' : LatticeLink (Fin 3 → ZMod (M * K')) (Fin 3) → ℝ,
        A' ∈ chamberPhotonDomain L (k + 1) (M * K') (L * L ^ k) (by ring) M
          ((L : ℝ) ^ (1 / 2 : ℝ) * q) ε α →
      ∀ C' : LatticeLink (Fin 3 → ZMod (L * L ^ k * (M * K'))) (Fin 3) → ℂ,
        C' ∈ differenceDomain (ι := Fin 3) (L * L ^ k)
          (((L : ℝ) ^ (1 / 2 : ℝ) * q) ^ (-1 + 2 * ε))
          (((L : ℝ) ^ (1 / 2 : ℝ) * q) ^ (-1 + 3 * ε)) →
      ∀ (αχ : Set.powersetCard (Fin 3) 1 → ℝ) (μ : ℝ), 0 ≤ μ → μ ≤ 1 →
      ∀ [LinearOrder ((Fin 3 → ZMod (L * (M * K'))) × (Fin 2 ⊕ Fin 2))]
        [LinearOrder ((Fin 3 → ZMod (M * K')) × (Fin 2 ⊕ Fin 2))]
        [LinearOrder (ActivityLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2))]
        (εv m : ℂ) (Pol : Finset (Finset (Fin 3 → ZMod (L * K'))))
        (𝔓 : Finset (Fin 3 → ZMod (L * K')) →
          (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ) → ℂ) (κ : ℝ)
        (𝓔 : Finset (Fin 3 → ZMod (L * K')) →
          connectionDomain (ι := Fin 3) (L ^ k) (L * (M * K')) M ((L : ℝ) * M) α
            (connectionThreshold q ε 1) (connectionThreshold q ε 2) (connectionThreshold q ε 3)
            (q ^ (-1 + 2 * ε)) (q ^ (-1 + 3 * ε)) →
          ExteriorAlgebra ℂ (ActivityLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2) ×ₗ
            Fin 2 → ℂ))
        (h𝓔K : 𝓔 ∈ chamberActivitySpace (L ^ k) (L * (M * K')) M (L * K') q ε α κ ((L : ℝ) * M)),
      berezin (Pi.basisFun ℂ (((Fin 3 → ZMod (M * K')) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2))
          (WeightedEven.val _ 1 (stepTransform (s := Fin 2 ⊕ Fin 2) 1 p₀
            (torusBlockIndex L (M * K')) (chamberStepBlockPhase L k (M * K') q αχ A' C') (1 / L) L
            (chamberStepOutgoingPhase L k (M * K') q A')
            (fun ζ ↦ chamberInputDensity ρ μ L k (L * (M * K')) (L ^ k * M) rfl
              (fun x ↦ cubeIndex (L ^ k * M) (L * K') x.1) q α αχ εv m Pol 𝔓 (extendFamily _ 𝓔)
              (extendFamily_mem_even_of_mem_chamberActivitySpace h𝓔K)
              (chamberBlockField L (M * K') k bE A' ζ)
              (connectionScale L (L ^ k) (M * K') (C', 0)).1))) =
        ∫ ζ in Set.univ.pi fun _ ↦ Set.Icc (-p₀) p₀,
          chamberTerminalDensity ρ μ L k (L * (M * K')) (L ^ k * M) rfl
            (fun x ↦ cubeIndex (L ^ k * M) (L * K') x.1) q α αχ εv m Pol 𝔓 (extendFamily _ 𝓔)
            (extendFamily_mem_even_of_mem_chamberActivitySpace h𝓔K)
            (chamberBlockField L (M * K') k bE A' ζ) (connectionScale L (L ^ k) (M * K') (C', 0)).1
          ∂(Measure.pi fun _ : (Fin 3 → ZMod (M * K')) × κb ⊕ NoncentralFace (Fin 3) L (M * K') ↦
            ProbabilityTheory.gaussianReal 0 1) := by
  obtain ⟨ē, hē, M₀, hI⟩ :=
    exists_chargeCeiling_integrableOn_chamberInputDensity L hρ hL hL38 hε hε' hα0 hα1 bE
  refine ⟨ē, hē, M₀, fun q hq hqē M k K' _ _ hk hM hK' hLM hodd h4 hM₀ p₀ hp₀ A' hA' C' hC' αχ μ
    hμ0 hμ1 _ _ _ εv m Pol 𝔓 κ 𝓔 h𝓔K ↦ ?_⟩
  exact berezin_val_stepTransform_one p₀ _ _ L _
    (hI q hq hqē M k K' hk hM hK' hLM hodd h4 hM₀ p₀ hp₀ A' hA' C' hC' αχ μ hμ0 hμ1 εv m Pol 𝔓 κ
      𝓔 h𝓔K)

/-- **The integrated step from the exact step: REDUCTION of eq:rgnl-integrated-step to
eq:rgnl-exact-step** (QED3.tex 31a47c5 l.12843–12847, eq:rgnl-integrated-step l.12710–12715): in
the frame of the box theorem, for every outgoing data (`ε^{v,+}`, `m⁺`, polymers, external scalars
`𝔓_{k+1}` and even activities `𝓔⁺` of the level-`k + 1` density at the charge `L^{1/2} q`, the
character `L^{-1/2} α_χ` and the mass `L μ`): IF the block transformation of
`ζ ↦ 𝓕_k^x(A_k(ζ), 𝒞'_L)` is the level-`k + 1` density `𝓕_{k+1}^x(A', 𝒞')` (eq:rgnl-exact-step,
the premise `hEX`, route step B7, not proved here), THEN
`y_{k+1}^x(A'; 𝒞') = ∫_{Box_k} dμ_I(ζ) y_k^x(A_k(ζ); 𝒞'_L)`
(`exists_chargeCeiling_berezin_val_stepTransform_chamberInputDensity`). -/
theorem exists_chargeCeiling_chamberTerminalDensity_succ_eq_setIntegral_of_stepTransform_eq
    {ρ : ℝ} (hρ : 0 < ρ) (hL : Odd L) (hL38 : (8 / 3 : ℝ) ≤ (L : ℝ) ^ (3 / 4 : ℝ)) {ε α : ℝ}
    (hε : 0 < ε) (hε' : ε ≤ 1 / 200) (hα0 : 0 ≤ α) (hα1 : α < 1) {κb : Type*} [Fintype κb]
    (bE : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L)) :
    ∃ ē₀ : ℝ, 0 < ē₀ ∧ ∃ M₀ : ℝ, ∀ q : ℝ, 0 < q → q ≤ ē₀ →
      ∀ (M k K' : ℕ) [NeZero M] [NeZero K'], 1 ≤ k → 9 ≤ M → 13 ≤ K' → L ∣ M →
      Odd (M / L) → 4 * L < M → M₀ ≤ M → ∀ p₀ : ℝ, p₀ ≤ q ^ (-ε / 4) →
      ∀ A' : LatticeLink (Fin 3 → ZMod (M * K')) (Fin 3) → ℝ,
        A' ∈ chamberPhotonDomain L (k + 1) (M * K') (L * L ^ k) (by ring) M
          ((L : ℝ) ^ (1 / 2 : ℝ) * q) ε α →
      ∀ C' : LatticeLink (Fin 3 → ZMod (L * L ^ k * (M * K'))) (Fin 3) → ℂ,
        C' ∈ differenceDomain (ι := Fin 3) (L * L ^ k)
          (((L : ℝ) ^ (1 / 2 : ℝ) * q) ^ (-1 + 2 * ε))
          (((L : ℝ) ^ (1 / 2 : ℝ) * q) ^ (-1 + 3 * ε)) →
      ∀ (αχ : Set.powersetCard (Fin 3) 1 → ℝ) (μ : ℝ), 0 ≤ μ → μ ≤ 1 →
      ∀ [LinearOrder ((Fin 3 → ZMod (L * (M * K'))) × (Fin 2 ⊕ Fin 2))]
        [LinearOrder ((Fin 3 → ZMod (M * K')) × (Fin 2 ⊕ Fin 2))]
        [LinearOrder (ActivityLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2))]
        [LinearOrder (ActivityLeg (L * L ^ k * (M * K')) (L * L ^ k * M) (Fin 2 ⊕ Fin 2))]
        (εv m : ℂ) (Pol : Finset (Finset (Fin 3 → ZMod (L * K'))))
        (𝔓 : Finset (Fin 3 → ZMod (L * K')) →
          (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ) → ℂ) (κ : ℝ)
        (𝓔 : Finset (Fin 3 → ZMod (L * K')) →
          connectionDomain (ι := Fin 3) (L ^ k) (L * (M * K')) M ((L : ℝ) * M) α
            (connectionThreshold q ε 1) (connectionThreshold q ε 2) (connectionThreshold q ε 3)
            (q ^ (-1 + 2 * ε)) (q ^ (-1 + 3 * ε)) →
          ExteriorAlgebra ℂ (ActivityLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2) ×ₗ
            Fin 2 → ℂ))
        (h𝓔K : 𝓔 ∈ chamberActivitySpace (L ^ k) (L * (M * K')) M (L * K') q ε α κ ((L : ℝ) * M))
        (εv' m' : ℂ) (Pol' : Finset (Finset (Fin 3 → ZMod K')))
        (𝔓' : Finset (Fin 3 → ZMod K') →
          (LatticeLink (Fin 3 → ZMod (L * L ^ k * (M * K'))) (Fin 3) → ℂ) → ℂ)
        (𝓔' : Finset (Fin 3 → ZMod K') →
          (LatticeLink (Fin 3 → ZMod (L * L ^ k * (M * K'))) (Fin 3) → ℂ) ×
            (LatticeLink (Fin 3 → ZMod (L * L ^ k * (M * K'))) (Fin 3) → ℂ) →
          ExteriorAlgebra ℂ (ActivityLeg (L * L ^ k * (M * K')) (L * L ^ k * M)
            (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 → ℂ))
        (h𝓔' : ∀ Y ζ, 𝓔' Y ζ ∈ CliffordAlgebra.even (0 : QuadraticForm ℂ _)),
      stepTransform (s := Fin 2 ⊕ Fin 2) 1 p₀ (torusBlockIndex L (M * K'))
          (chamberStepBlockPhase L k (M * K') q αχ A' C') (1 / L) L
          (chamberStepOutgoingPhase L k (M * K') q A')
          (fun ζ ↦ chamberInputDensity ρ μ L k (L * (M * K')) (L ^ k * M) rfl
            (fun x ↦ cubeIndex (L ^ k * M) (L * K') x.1) q α αχ εv m Pol 𝔓 (extendFamily _ 𝓔)
            (extendFamily_mem_even_of_mem_chamberActivitySpace h𝓔K)
            (chamberBlockField L (M * K') k bE A' ζ)
            (connectionScale L (L ^ k) (M * K') (C', 0)).1) =
        chamberInputDensity ρ (L * μ) L (k + 1) (M * K') (L * L ^ k * M)
          (show L * L ^ k * (M * K') = L ^ (k + 1) * (M * K') by ring)
          (fun x ↦ cubeIndex (L * L ^ k * M) K' x.1) ((L : ℝ) ^ (1 / 2 : ℝ) * q) α
          ((L : ℝ) ^ (-(1 / 2) : ℝ) • αχ) εv' m' Pol' 𝔓' 𝓔' h𝓔' A' C' →
      chamberTerminalDensity ρ (L * μ) L (k + 1) (M * K') (L * L ^ k * M)
          (show L * L ^ k * (M * K') = L ^ (k + 1) * (M * K') by ring)
          (fun x ↦ cubeIndex (L * L ^ k * M) K' x.1) ((L : ℝ) ^ (1 / 2 : ℝ) * q) α
          ((L : ℝ) ^ (-(1 / 2) : ℝ) • αχ) εv' m' Pol' 𝔓' 𝓔' h𝓔' A' C' =
        ∫ ζ in Set.univ.pi fun _ ↦ Set.Icc (-p₀) p₀,
          chamberTerminalDensity ρ μ L k (L * (M * K')) (L ^ k * M) rfl
            (fun x ↦ cubeIndex (L ^ k * M) (L * K') x.1) q α αχ εv m Pol 𝔓 (extendFamily _ 𝓔)
            (extendFamily_mem_even_of_mem_chamberActivitySpace h𝓔K)
            (chamberBlockField L (M * K') k bE A' ζ) (connectionScale L (L ^ k) (M * K') (C', 0)).1
          ∂(Measure.pi fun _ : (Fin 3 → ZMod (M * K')) × κb ⊕ NoncentralFace (Fin 3) L (M * K') ↦
            ProbabilityTheory.gaussianReal 0 1) := by
  obtain ⟨ē, hē, M₀, hB⟩ :=
    exists_chargeCeiling_berezin_val_stepTransform_chamberInputDensity L hρ hL hL38 hε hε' hα0
      hα1 bE
  refine ⟨ē, hē, M₀, fun q hq hqē M k K' _ _ hk hM hK' hLM hodd h4 hM₀ p₀ hp₀ A' hA' C' hC' αχ μ
    hμ0 hμ1 _ _ _ _ εv m Pol 𝔓 κ 𝓔 h𝓔K εv' m' Pol' 𝔓' 𝓔' h𝓔' hEX ↦ ?_⟩
  rw [chamberTerminalDensity, ← hEX]
  exact hB q hq hqē M k K' hk hM hK' hLM hodd h4 hM₀ p₀ hp₀ A' hA' C' hC' αχ μ hμ0 hμ1 εv m Pol
    𝔓 κ 𝓔 h𝓔K

end Marginal

end AbelianGauge
