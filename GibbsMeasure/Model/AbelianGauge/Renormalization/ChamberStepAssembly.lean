/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberStepInverseDomain

/-!
# The photon-box assembly of the block integration of the step

The ζ-integral of the step (QED3.tex 31a47c5 eq:rg-step-block-transformation l.10675–10685 and the
proof of prop:rg-step-density-identity, l.10812–10838): `T_k^x F = c_k ∫_{Box_k} dμ_I(ζ) ∫ dΨ
e^{𝒬_bl} F(A_k(ζ), 𝒞; Ψ)`. After the change of variables (`exists_chargeCeiling_stepTransform_
chamberInputDensity_eq_blockTransform`, route step A2) the integrand at `ζ` is the block integral
of the density at the photon connection `𝒜 + 𝒵(ζ)`, and the block Gaussian integration at the
ζ-free background `𝒯 + A_χ` (`val_blockIntegral_inputDensityAt_chamberStep`) gives
`(det D_k(0))⁻¹ e^{-ε^v n_k + 𝔓} δZ_k(𝒯) e^{-⟨Ψ̄', D_{k+1}(𝒯') Ψ'⟩} ∫ dμ_I(W) e^{𝓡(Ψ^f; ζ)}`.
The scalar and the outgoing Gaussian do not depend on `ζ`: they leave the box integral.

* `ExteriorAlgebra.WeightedEven.val_mk`, `ExteriorAlgebra.WeightedEven.val_exp_gaussianFormEven`,
  `ExteriorAlgebra.WeightedEven.val_smul_exp_gaussianFormEven_mul`: `val ⟨x, hx⟩ = x`,
  `val (exp ⟨Ψ̄, A Ψ⟩) = exp (gaussianForm A)` and its product with a scalar and an element.
* `ExteriorAlgebra.WeightedEven.berezinPartial_exp_gaussianForm_mul_map_mem_even`: the
  fluctuation integral `∫ dμ_I(W) (·)` of an even density under a substitution of the generators
  is even.
* `ExteriorAlgebra.WeightedEven.blockTransform_one_eq_smul_exp_mul_setIntegral`: if every block
  integral on the set `S` is `c • (exp g * Φ(ζ))`, the block transformation is
  `c • (exp g * ∫_S Φ)`. No integrability is needed: `exp g` is a unit, so its left
  multiplication is a continuous linear equivalence and commutes with the Bochner integral.
* `AbelianGauge.exists_blockTransform_inputDensityAt_chamberStep_eq_smul_exp_mul_setIntegral`
  (route step A3, the ζ-assembly): at the step data, for every family of photon connections
  `X(ζ)` and even interactions `V(ζ)` on a measurable set `S`, the block transformation of the
  densities at `X(ζ) + 𝒞 + A_χ` (the form of `T_k^x F` after A2, at `X(ζ) = 𝒜 + 𝒵(ζ)`,
  `S = Box_k`, `ν = μ_I`) is `(det D_k(A_χ))⁻¹ e^{c} det K_k(𝒯)` times
  `exp(-⟨Ψ̄', D_{k+1}(𝒯') Ψ'⟩) ∫_S Φ`, with `Φ(ζ)` the fluctuation integral
  `∫ e^{-W̄W} e^{𝓡(Ψ^f; ζ)}` at the substituted fields of
  `val_blockIntegral_inputDensityAt_chamberStep`.
  REDUCTION on the invertibility premises `hF`, `hK` at the background (route step A3c, reduced
  to the inverse estimates on `G̃_k` by
  `exists_chargeCeiling_isUnit_det_chamberStep_of_inverseEstimates`).

The integrability of `ζ ↦ F(ζ)` on the box (needed for (IN) through
`berezin_val_blockTransform`) is not proved here: it needs `F_∞` invertible at every box point
(the inverse estimates on `G̃_k` at `𝒜 + 𝒵(ζ) + 𝒞 + A_χ`, which lie in `G̃_k` by
`exists_chargeCeiling_isLocallyGaugeBounded_chamberStepConnection`) and the continuity of the
activity on its domain.

## References

* QED3.tex 31a47c5: eq:rg-step-block-transformation l.10675–10685, prop:rg-step-density-identity
  l.10707–10770, proof l.10800–10838; l.12845–12847.
-/

@[expose] public section

noncomputable section

open Finset Matrix MeasureTheory ExteriorAlgebra

namespace ExteriorAlgebra.WeightedEven

section Assembly

variable {κ μ : Type*} [Fintype κ] [LinearOrder κ] [DecidableEq κ] [Fintype μ] [LinearOrder μ]
  (w : κ ×ₗ Fin 2 → ℝ) (w₂ : μ ×ₗ Fin 2 → ℝ) [Fact (∀ q, 0 < w q)] [Fact (∀ q, 0 < w₂ q)]

/-- **The value of an even element given by its value**: `val ⟨x, hx⟩ = x`. -/
theorem val_mk {M I : Type*} [AddCommGroup M] [Module ℂ M] (b : Module.Basis I ℂ M) (v : I → ℝ)
    (x : ExteriorAlgebra ℂ M) (hx : x ∈ CliffordAlgebra.even (0 : QuadraticForm ℂ M)) :
    val b v ⟨x, hx⟩ = x :=
  rfl

omit [DecidableEq κ] [Fintype μ] [LinearOrder μ] [Fact (∀ q, 0 < w₂ q)] in
/-- **The exponential of an even Gaussian form**: `val (exp ⟨Ψ̄, A Ψ⟩_w) = exp (gaussianForm A)`. -/
theorem val_exp_gaussianFormEven (A : Matrix κ κ ℂ) :
    val _ w (NormedSpace.exp (gaussianFormEven w A)) = IsNilpotent.exp (gaussianForm A) := by
  simpa using val_exp_gaussianFormEven_add (w := w) A 0

omit [DecidableEq κ] [Fintype μ] [LinearOrder μ] [Fact (∀ q, 0 < w q)]
  [Fact (∀ q, 0 < w₂ q)] in
/-- **The fluctuation integral of an even density is even**: for a substitution `σ` of the
integrated generators into the integrated and outgoing ones and a Gaussian `e^{-⟨W̄, A W⟩}`,
`∫ dW e^{-⟨W̄, A W⟩} (σ x)` (the partial Berezin integral over `κ ×ₗ Fin 2`) of an even `x` is
even. -/
theorem berezinPartial_exp_gaussianForm_mul_map_mem_even (A : Matrix κ κ ℂ)
    (σ : (κ ×ₗ Fin 2 → ℂ) →ₗ[ℂ] (κ ×ₗ Fin 2 → ℂ) × (μ ×ₗ Fin 2 → ℂ))
    (x : WeightedEven (Pi.basisFun ℂ (κ ×ₗ Fin 2)) w) :
    berezinPartial (Pi.basisFun ℂ (κ ×ₗ Fin 2))
        (ExteriorAlgebra.map (LinearMap.inl ℂ _ (μ ×ₗ Fin 2 → ℂ))
            (IsNilpotent.exp (gaussianForm A)) *
          ExteriorAlgebra.map σ (val _ w x)) ∈
      CliffordAlgebra.even (0 : QuadraticForm ℂ (μ ×ₗ Fin 2 → ℂ)) :=
  berezinPartial_mem_even _ ⟨Fintype.card κ, by simp; ring⟩
    (Subalgebra.mul_mem _ (map_mem_even _ (exp_gaussianForm_mem_even A)) (map_mem_even _ x.2))

omit [Fintype κ] [LinearOrder κ] [DecidableEq κ] [Fact (∀ q, 0 < w q)] in
/-- **The value of `c • (exp ⟨Ψ̄', A Ψ'⟩ * y)`** is `c • (exp (gaussianForm A) * val y)`. -/
theorem val_smul_exp_gaussianFormEven_mul (c : ℂ) (A : Matrix μ μ ℂ)
    (y : WeightedEven (Pi.basisFun ℂ (μ ×ₗ Fin 2)) w₂) :
    val _ w₂ (c • (NormedSpace.exp (gaussianFormEven w₂ A) * y)) =
      c • (IsNilpotent.exp (gaussianForm A) * val _ w₂ y) := by
  rw [map_smul, map_mul, val_exp_gaussianFormEven]

variable {Ω : Type*} [MeasurableSpace Ω]

omit [DecidableEq κ] [Fact (∀ q, 0 < w q)] in
/-- **The ζ-free factors leave the block transformation**: if on the measurable set `S` every
block integral is `c • (exp g * Φ(ζ))`, then the block transformation (with `c_k = 1`) is
`c • (exp g * ∫_S Φ)`. No integrability of `F` or `Φ` is needed: `exp g` is a unit, so its left
multiplication is a continuous linear equivalence, which commutes with the Bochner integral. -/
theorem blockTransform_one_eq_smul_exp_mul_setIntegral (ν : Measure Ω) {S : Set Ω}
    (hS : MeasurableSet S) (𝒜 𝒜' : Matrix μ κ ℂ) (b : ℂ) (φ φ' : μ → μ ×ₗ Fin 2 → ℂ)
    (F : Ω → WeightedEven (Pi.basisFun ℂ (κ ×ₗ Fin 2)) w) (c : ℂ)
    (g : WeightedEven (Pi.basisFun ℂ (μ ×ₗ Fin 2)) w₂)
    (Φ : Ω → WeightedEven (Pi.basisFun ℂ (μ ×ₗ Fin 2)) w₂)
    (h : ∀ ζ ∈ S, blockIntegral w w₂ 𝒜 𝒜' b φ φ' (F ζ) = c • (NormedSpace.exp g * Φ ζ)) :
    blockTransform w w₂ 1 ν S 𝒜 𝒜' b φ φ' F = c • (NormedSpace.exp g * ∫ ζ in S, Φ ζ ∂ν) := by
  let _ : NormedAlgebra ℚ (WeightedEven (Pi.basisFun ℂ (μ ×ₗ Fin 2)) w₂) :=
    NormedAlgebra.restrictScalars ℚ ℂ _
  obtain ⟨u, hu⟩ := NormedSpace.isUnit_exp g
  let E : WeightedEven (Pi.basisFun ℂ (μ ×ₗ Fin 2)) w₂ ≃L[ℂ]
      WeightedEven (Pi.basisFun ℂ (μ ×ₗ Fin 2)) w₂ :=
    ContinuousLinearEquiv.equivOfInverse (ContinuousLinearMap.mul ℂ _ (u : WeightedEven _ w₂))
      (ContinuousLinearMap.mul ℂ _ ((u⁻¹ : (WeightedEven _ w₂)ˣ) : WeightedEven _ w₂))
      (fun x ↦ by simp) (fun x ↦ by simp)
  have key := E.integral_comp_comm (μ := ν.restrict S) Φ
  simp only [E, ContinuousLinearEquiv.equivOfInverse_apply, ContinuousLinearMap.mul_apply'] at key
  rw [blockTransform, one_smul, setIntegral_congr_fun hS h, integral_smul, ← hu, key]

end Assembly

end ExteriorAlgebra.WeightedEven

namespace AbelianGauge

open LatticeGauge LatticeGauge.Abelian AffineSignedPerm Extraction

section Step

/-- **The photon-box assembly of the step** (QED3.tex 31a47c5 eq:rg-step-block-transformation
l.10675–10685 with the proof of prop:rg-step-density-identity l.10800–10838; route step A3, the
ζ-assembly): at the step data (level-`k` torus `(ℤ/L^k (L N))³`, the gauge-free averages of the
background `𝒯 + A_χ`, `b_L = 1/L`, the outgoing fields `L⁻¹ Ψ'`), for a measurable set `S` of a
measure space, a family `X(ζ)` of photon connections and a family `V(ζ)` of even interactions, the
block transformation of the densities `𝓕(X(ζ) + 𝒞 + A_χ; V(ζ))` (the form of `T_k^x F` after the
change of variables `exists_chargeCeiling_stepTransform_chamberInputDensity_eq_blockTransform`,
at `X(ζ) = 𝒜 + 𝒵(ζ)`, `S = Box_k`, `ν = μ_I`) is the ζ-free factor
`(det D_k(A_χ))⁻¹ e^{-ε^v n_k + 𝔓} det K_k(𝒯)` times `exp(-⟨Ψ̄', D_{k+1}(𝒯') Ψ'⟩)` (`D_{k+1}` the
coarse operator of the OUTPUT density) times `∫_S Φ`, where `Φ(ζ)` is the fluctuation integral
`∫ e^{-W̄W} e^{𝓡(Ψ^f; ζ)}` of `val_blockIntegral_inputDensityAt_chamberStep` at `X(ζ)`, `V(ζ)`.
No integrability is assumed. REDUCTION on `hF`, `hK` at the background (route step A3c:
`exists_chargeCeiling_isUnit_det_chamberStep_of_inverseEstimates` reduces them to the inverse
estimates on `G̃_k`; witness at zero weights `isUnit_det_chamberStep_witness`). -/
theorem exists_blockTransform_inputDensityAt_chamberStep_eq_smul_exp_mul_setIntegral (L : ℕ)
    [NeZero L] (k N : ℕ) [NeZero N]
    {s : Type*} [DecidableEq s] [Fintype s] [LinearOrder ((Fin 3 → ZMod (L * N)) × s)]
    [LinearOrder ((Fin 3 → ZMod N) × s)] (hL : 1 < L) (hk : 1 ≤ k)
    (hT' : L * L ^ k * N = L ^ (k + 1) * N) (h : L ^ k * (L * N) = L ^ (k + 1) * N)
    (e : L * L ^ k * N = L ^ k * (L * N)) (γ : Fin 3 → Matrix s s ℂ) (w : Fin 4 → ℝ)
    (ρ μ q : ℝ) (αχ : Set.powersetCard (Fin 3) 1 → ℝ)
    (εv ext : ℂ) (A' : LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ)
    (C' : LatticeLink (Fin 3 → ZMod (L * L ^ k * N)) (Fin 3) → ℂ)
    {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω) {S : Set Ω} (hS : MeasurableSet S)
    (X : Ω → LatticeLink (Fin 3 → ZMod (L ^ k * (L * N))) (Fin 3) → ℂ)
    (V : Ω → WeightedEven (Pi.basisFun ℂ (((Fin 3 → ZMod (L * N)) × s) ×ₗ Fin 2)) 1)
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
  refine ⟨fun ζ ↦ @id (WeightedEven (Pi.basisFun ℂ (((Fin 3 → ZMod N) × s) ×ₗ Fin 2)) 1)
    ⟨_, WeightedEven.berezinPartial_exp_gaussianForm_mul_map_mem_even 1 1
    (LinearMap.inl ℂ _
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
    (NormedSpace.exp (V ζ + WeightedEven.gaussianFormEven 1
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
              chamberSeamField (L ^ k * (L * N)) αχ)))))⟩,
    fun ζ ↦ WeightedEven.val_mk _ _ _ _, ?_⟩
  refine WeightedEven.blockTransform_one_eq_smul_exp_mul_setIntegral 1 1 ν hS _ _ _ _ _ _ _ _ _
    fun ζ _ ↦ ?_
  apply WeightedEven.val_injective
  rw [val_blockIntegral_inputDensityAt_chamberStep L k N hL hk hT' h e γ w ρ μ q αχ εv ext A' C'
    (X ζ) (V ζ) hF hK, smul_smul, WeightedEven.val_smul_exp_gaussianFormEven_mul]
  congr 2

end Step

end AbelianGauge
