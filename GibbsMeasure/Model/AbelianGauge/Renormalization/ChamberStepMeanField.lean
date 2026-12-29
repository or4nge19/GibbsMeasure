/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberStepBackground

/-!
# The fluctuation and mean fields of the step at the chamber data

The identification of the substituted fields of the block Gaussian integration of the step
(`val_blockIntegral_inputDensityAt_chamberStep`) with the print's
`Ψ^f = Ψ^c + Γ_k(𝒯) W`, `Ψ̄^f = Ψ̄^c + W̄` (QED3.tex 31a47c5 prop:rg-step-density-identity,
l.10726–10731, proof l.10812–10846) on the evaluated interaction `I_k^x = ev_B(…)`
(`stepInteraction`). The substitution of `val_blockIntegral_inputDensityAt_chamberStep` is
`Ψ ↦ K_k⁻ᵀ W + L⁻¹ (H^c)ᵀ Ψ'`, `Ψ̄ ↦ W̄ + L⁻¹ (H̄^c)ᵀ Ψ̄'` in the generators (`pairMap` reads
the transposed field maps), with `Γ_k = K_k⁻¹`, `H^c = b_L Γ_k 𝒜♯`, `H̄^c = b_L Γ_kᵀ 𝒜ᵀ`
(eq:rg-step-mean-fields l.10477–10481: `smul_inv_mul_transpose_eq_terminalFieldMaps`,
`smul_inv_transpose_mul_transpose_eq_terminalFieldMaps`); the factor `L⁻¹` is the scaling of the
outgoing fields `Ψ'_L`.

* `ExteriorAlgebra.inl_comp_pairMap_add_inr_comp_smul_pairMap_comp_pairMap`: such a substitution
  after the substitution `pairMap P₀ P₁` of old generators is the substitution through `A P₀` in
  the integrated and `c X P₀` in the outgoing generators.
* `AffineSignedPerm.transpose_mul_evalMatrix`: `Mᵀ (evalMatrix H δ) = evalMatrix (H M) δ`.
* `AbelianGauge.barMeanFieldC_mul_terminalFieldMaps_chamber` (eq:rg-step-induced-fields, barred,
  l.10483–10491): `H̄_k(B) H̄^c = H̄_{k+1}(B)` at the chamber data, the barred companion of
  `meanFieldC_mul_terminalFieldMaps_chamber`, where `F_∞` and `K_k` are invertible.
* `AbelianGauge.map_meanFieldSubstitution_stepInteraction_chamber` (NL1 §9,
  `H_k^#(B) Ψ^f = W_k^# + ψ^{0,#}`): on the evaluated interaction at a connection `B`, the
  substitution of the step evaluates the old generators at the fluctuation fields
  `H_k(B) Γ_k W`, `H̄_k(B) W̄` and at `L⁻¹` times the level-`(k+1)` fields `H_{k+1}(B) Ψ'`,
  `H̄_{k+1}(B) Ψ̄'` of the same connection on the same torus, with the Hölder quotients `δ`, `δ̄`.
* `AbelianGauge.map_meanSubstitution_stepInteraction_chamber` (l.10839–10846): the means alone,
  `I_k^x(𝒜, 𝒞; Ψ^c)`, are the evaluation at `L⁻¹ H_{k+1}(B) Ψ'`, `L⁻¹ H̄_{k+1}(B) Ψ̄'`.
* `AbelianGauge.map_meanFieldSubstitution_stepInteraction_chamber_zero_weights`: the
  invertibility premises hold at zero hopping weights and unit mass (data outside the printed
  regime), so the identity is not vacuous.

The relabelling of the level-`(k+1)` fields of the level-`k` torus to the output torus
(`siteCast`, the charge `L^{1/2} q`) and the scaling of the Hölder legs are not done here (route
step A4).

## References

* QED3.tex 31a47c5: prop:rg-step-density-identity l.10707–10770, proof l.10812–10846;
  eq:rg-step-mean-fields l.10477–10481; eq:rg-step-induced-fields l.10483–10491.
-/

@[expose] public section

noncomputable section

open Finset Matrix

namespace ExteriorAlgebra

variable {R κ κ' G : Type*} [CommRing R] [Fintype κ] [LinearOrder κ] [Finite κ']
  [LinearOrder κ'] [Fintype G] [LinearOrder G]

/-- **A substitution of the integrated generators after a substitution of old generators**:
`(inl ∘ pairMap A A' + inr ∘ c • pairMap X Y) ∘ pairMap P₀ P₁ =
inl ∘ pairMap (A P₀) (A' P₁) + inr ∘ c • pairMap (X P₀) (Y P₁)`. -/
theorem inl_comp_pairMap_add_inr_comp_smul_pairMap_comp_pairMap (A A' : Matrix κ κ R)
    (X Y : Matrix κ' κ R) (c : R) (P₀ P₁ : Matrix κ G R) :
    (LinearMap.inl R (κ ×ₗ Fin 2 → R) (κ' ×ₗ Fin 2 → R) ∘ₗ pairMap A A' +
        LinearMap.inr R (κ ×ₗ Fin 2 → R) (κ' ×ₗ Fin 2 → R) ∘ₗ (c • pairMap X Y)) ∘ₗ
        pairMap P₀ P₁ =
      LinearMap.inl R (κ ×ₗ Fin 2 → R) (κ' ×ₗ Fin 2 → R) ∘ₗ pairMap (A * P₀) (A' * P₁) +
        LinearMap.inr R (κ ×ₗ Fin 2 → R) (κ' ×ₗ Fin 2 → R) ∘ₗ
          (c • pairMap (X * P₀) (Y * P₁)) := by
  rw [LinearMap.add_comp, LinearMap.comp_assoc, LinearMap.comp_assoc, LinearMap.smul_comp,
    pairMap_comp_pairMap, pairMap_comp_pairMap]

/-- **The outgoing part of a substitution after a substitution of old generators**:
`(inr ∘ c • pairMap X Y) ∘ pairMap P₀ P₁ = inr ∘ c • pairMap (X P₀) (Y P₁)`. -/
theorem inr_comp_smul_pairMap_comp_pairMap (X Y : Matrix κ' κ R) (c : R)
    (P₀ P₁ : Matrix κ G R) :
    (LinearMap.inr R (κ ×ₗ Fin 2 → R) (κ' ×ₗ Fin 2 → R) ∘ₗ (c • pairMap X Y)) ∘ₗ
        pairMap P₀ P₁ =
      LinearMap.inr R (κ ×ₗ Fin 2 → R) (κ' ×ₗ Fin 2 → R) ∘ₗ
        (c • pairMap (X * P₀) (Y * P₁)) := by
  rw [LinearMap.comp_assoc, LinearMap.smul_comp, pairMap_comp_pairMap]

end ExteriorAlgebra

namespace AffineSignedPerm

variable {V W C Q : Type*} [Fintype V]

/-- **The evaluation at a composite field map**: `Mᵀ (evalMatrix H δ) = evalMatrix (H M) δ` (the
transpose of `transpose_evalMatrix_mul`): the substitution `pairMap Mᵀ` after the evaluation at
`H` is the evaluation at `H M`. -/
theorem transpose_mul_evalMatrix [Fintype C] (H : Matrix C V ℂ) (δ : Matrix Q C ℂ)
    (M : Matrix V W ℂ) : Mᵀ * evalMatrix H δ = evalMatrix (H * M) δ := by
  rw [← transpose_transpose (evalMatrix (H * M) δ), ← transpose_evalMatrix_mul,
    transpose_mul, transpose_transpose]

end AffineSignedPerm

namespace AbelianGauge

open LatticeGauge LatticeGauge.Abelian AffineSignedPerm Extraction ExteriorAlgebra

section TwoLevel

variable (L : ℕ) [NeZero L] (k N : ℕ) [NeZero N] {s : Type*} [DecidableEq s] [Fintype s]
  {T : ℕ} [NeZero T]

/-- **The barred field maps of two levels at the chamber data** (QED3.tex 31a47c5
eq:rg-step-induced-fields l.10483–10491, barred: `H̄_k(B) Ψ̄^c = ψ̄'_L`; with eq:rg-step-mean-fields
l.10479, `Ψ̄^c = b_L Γ_kᵀ 𝒜_kᵀ Ψ̄'_L`): the level-`k` barred mean field at the barred mean field
`H̄^c = b_L (K_kᵀ)⁻¹ Q♯(χ_B⁻¹)` of the one-step block integration is the level-`(k+1)` barred mean
field of the same connection on the same torus, where `F_∞` and `K_k` are invertible (the
barred companion of `meanFieldC_mul_terminalFieldMaps_chamber`; witness
`isUnit_det_chamberTwoLevel_witness`). -/
theorem barMeanFieldC_mul_terminalFieldMaps_chamber (hL : 1 < L) (hk : 1 ≤ k)
    (hT : T = L ^ k * (L * N)) (h : T = L ^ (k + 1) * N) (γ : Fin 3 → Matrix s s ℂ)
    (w : Fin 4 → ℝ) (ρ μ q : ℝ) (B : LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℂ)
    (hF : IsUnit (blockedOperatorC (n := 2) (ZMod.torusCast T) γ w ρ
      (fun x ↦ torusBlockIndex (L ^ k) (L * N) (siteCast hT x)) ((L ^ k : ℕ) : ℝ)⁻¹
      (blockPenaltyCoeff L k) μ (linkPhaseC q B) (chamberSitePhase L k q B)).det)
    (hK : IsUnit (ChamberDirac.terminalFineMaps (coarseOperatorC (n := 2) (ZMod.torusCast T) γ
      w ρ (fun x ↦ torusBlockIndex (L ^ k) (L * N) (siteCast hT x)) ((L ^ k : ℕ) : ℝ)⁻¹
      (blockPenaltyCoeff L k) μ (linkPhaseC q B) (chamberSitePhase L k q B))
      (blockAverageUnits (s := s) (torusBlockIndex L N) (chamberBlockPhase L k N q B))
      (blockLiftUnits (s := s) (torusBlockIndex L N) (chamberBlockPhase L k N q B))
      (1 / (L : ℝ))).det) :
    barMeanFieldC (n := 2) (ZMod.torusCast T) γ w ρ
        (fun x ↦ torusBlockIndex (L ^ k) (L * N) (siteCast hT x)) ((L ^ k : ℕ) : ℝ)⁻¹
        (blockPenaltyCoeff L k) μ (linkPhaseC q B) (chamberSitePhase L k q B) *
      ChamberDirac.terminalFieldMaps (coarseOperatorC (n := 2) (ZMod.torusCast T) γ w ρ
        (fun x ↦ torusBlockIndex (L ^ k) (L * N) (siteCast hT x)) ((L ^ k : ℕ) : ℝ)⁻¹
        (blockPenaltyCoeff L k) μ (linkPhaseC q B) (chamberSitePhase L k q B))ᵀ
        (blockAverageUnits (s := s) (torusBlockIndex L N) fun e ↦
          (chamberBlockPhase L k N q B e)⁻¹)
        (blockLiftUnits (s := s) (torusBlockIndex L N) fun e ↦
          (chamberBlockPhase L k N q B e)⁻¹)
        (1 / (L : ℝ)) =
      barMeanFieldC (n := 2) (ZMod.torusCast T) γ w ρ
        (fun x ↦ torusBlockIndex (L ^ (k + 1)) N (siteCast h x)) ((L ^ (k + 1) : ℕ) : ℝ)⁻¹
        (blockPenaltyCoeff L (k + 1)) (L * μ) (linkPhaseC q B)
        (chamberSitePhase L (k + 1) q B) := by
  have hL0 : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne L)
  have hLr : (1 : ℝ) < L := by exact_mod_cast hL
  have hb : 0 < blockPenaltyCoeff (L : ℝ) k :=
    lt_of_lt_of_le (sub_pos.2 (inv_lt_one_of_one_lt₀ hLr)) (sub_le_blockPenaltyCoeff hLr hk)
  have hbL : blockPenaltyCoeff (L : ℝ) k + 1 / L ≠ 0 :=
    (add_pos hb (one_div_pos.2 (by linarith))).ne'
  have hπ : Function.Surjective (torusBlockIndex L N : (Fin 3 → ZMod (L * N)) → _) :=
    fun z ↦ ⟨torusBlockCenter L N z, torusBlockIndex_torusBlockCenter z⟩
  have hNπ : ∀ z : Fin 3 → ZMod N,
      #{v : Fin 3 → ZMod (L * N) | torusBlockIndex L N v = z} = L ^ 3 := fun z ↦ by
    have := card_filter_torusBlockIndex_siteCast (T := L * N) L rfl z
    simpa only [siteCast_rfl] using this
  have hβ : (torusBlockIndex L N ∘ fun x : Fin 3 → ZMod T ↦
      torusBlockIndex (L ^ k) (L * N) (siteCast hT x)) =
      fun x ↦ torusBlockIndex (L ^ (k + 1)) N (siteCast h x) :=
    funext fun x ↦ torusBlockIndex_torusBlockIndex_siteCast L k N hT h x
  have hη : ((L ^ k : ℕ) : ℝ)⁻¹ / (L : ℝ) = ((L ^ (k + 1) : ℕ) : ℝ)⁻¹ := by
    rw [Nat.cast_pow, Nat.cast_pow, pow_succ, mul_inv, div_eq_mul_inv]
  have hψ : (fun x ↦ chamberBlockPhase L k N q B
      (torusBlockIndex (L ^ k) (L * N) (siteCast hT x)) * chamberSitePhase L k q B x) =
      chamberSitePhase L (k + 1) q B :=
    funext fun x ↦ by rw [chamberSitePhase_succ L k N hT q B x, mul_comm]
  rw [barMeanFieldC_mul_terminalFieldMaps_transpose hL0 hb.ne' hbL
    (pow_ne_zero 3 (NeZero.ne (L ^ k))) (card_filter_torusBlockIndex_siteCast (L ^ k) hT)
    (pow_ne_zero 3 (NeZero.ne L)) hNπ hπ hF hK, hβ, hη, mul_blockPenaltyCoeff_div L k hL hk, hψ]

variable [LinearOrder ((Fin 3 → ZMod (L * N)) × s)] [LinearOrder ((Fin 3 → ZMod N) × s)]
  {Q Cb : Type*} [Fintype Q] [Fintype Cb] [DecidableEq Cb]
  [LinearOrder ((((Fin 3 → ZMod T) × SignedPerm (Fin 3)) × s) ⊕ (Q × s))]

/-- **The fluctuation and mean fields of the step on the evaluated interaction** (QED3.tex 31a47c5
prop:rg-step-density-identity, l.10726–10731 and proof l.10812–10846; NL1 §9,
`H_k^#(B) Ψ^f = W_k^# + ψ^{0,#}`): at a connection `B` of the level-`k` torus
`T = L^k (L N)`, where `F_∞` and `K_k = D_k + b_L 𝒜♯𝒜` are invertible, the substitution
`Ψ ↦ K_k⁻ᵀ W + L⁻¹ (H^c)ᵀ Ψ'`, `Ψ̄ ↦ W̄ + L⁻¹ (H̄^c)ᵀ Ψ̄'` of the block Gaussian integration
(`val_blockIntegral_inputDensityAt_chamberStep`, `H^c = b_L Γ_k 𝒜♯`, `H̄^c = b_L Γ_kᵀ 𝒜ᵀ`) turns
the evaluated interaction `I_k^x = ev_B(-m ⟨ψ̄, ψ⟩_ν + ∑_{X ∈ Pol} 𝓔(X))` (`stepInteraction`) into
the same activity evaluated at the fluctuation fields `H_k(B) Γ_k W`, `H̄_k(B) W̄` and at `L⁻¹`
times the level-`(k+1)` fields `H_{k+1}(B) Ψ'`, `H̄_{k+1}(B) Ψ̄'` of the same connection
(eq:rg-step-induced-fields: `meanFieldC_mul_terminalFieldMaps_chamber`,
`barMeanFieldC_mul_terminalFieldMaps_chamber`), with the Hölder quotients `δ`, `δ̄` at every leg.
Every spin representation, weights, mass, charge, Hölder quotients, polymers and activities. -/
theorem map_meanFieldSubstitution_stepInteraction_chamber (hL : 1 < L) (hk : 1 ≤ k)
    (hT : T = L ^ k * (L * N)) (h : T = L ^ (k + 1) * N) (γ : Fin 3 → Matrix s s ℂ)
    (w : Fin 4 → ℝ) (ρ μ q : ℝ) (B : LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℂ)
    (cube : (Fin 3 → ZMod T) × SignedPerm (Fin 3) → Cb) (ν : ℝ)
    (δ δb : Matrix (Q × s) (((Fin 3 → ZMod T) × SignedPerm (Fin 3)) × s) ℂ) (m : ℂ)
    (Pol : Finset (Finset Cb))
    (𝓔 : Finset Cb → ExteriorAlgebra ℂ
      (((((Fin 3 → ZMod T) × SignedPerm (Fin 3)) × s) ⊕ (Q × s)) ×ₗ Fin 2 → ℂ))
    (hF : IsUnit (blockedOperatorC (n := 2) (ZMod.torusCast T) γ w ρ
      (fun x ↦ torusBlockIndex (L ^ k) (L * N) (siteCast hT x)) ((L ^ k : ℕ) : ℝ)⁻¹
      (blockPenaltyCoeff L k) μ (linkPhaseC q B) (chamberSitePhase L k q B)).det)
    (hK : IsUnit (ChamberDirac.terminalFineMaps (coarseOperatorC (n := 2) (ZMod.torusCast T) γ
      w ρ (fun x ↦ torusBlockIndex (L ^ k) (L * N) (siteCast hT x)) ((L ^ k : ℕ) : ℝ)⁻¹
      (blockPenaltyCoeff L k) μ (linkPhaseC q B) (chamberSitePhase L k q B))
      (blockAverageUnits (s := s) (torusBlockIndex L N) (chamberBlockPhase L k N q B))
      (blockLiftUnits (s := s) (torusBlockIndex L N) (chamberBlockPhase L k N q B))
      (1 / (L : ℝ))).det) :
    ExteriorAlgebra.map
        (LinearMap.inl ℂ (((Fin 3 → ZMod (L * N)) × s) ×ₗ Fin 2 → ℂ)
            (((Fin 3 → ZMod N) × s) ×ₗ Fin 2 → ℂ) ∘ₗ
          pairMap (ChamberDirac.terminalFineMaps (coarseOperatorC (n := 2)
            (ZMod.torusCast T) γ w ρ (fun x ↦ torusBlockIndex (L ^ k) (L * N) (siteCast hT x))
            ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μ (linkPhaseC q B)
            (chamberSitePhase L k q B))
            (blockAverageUnits (s := s) (torusBlockIndex L N) (chamberBlockPhase L k N q B))
            (blockLiftUnits (s := s) (torusBlockIndex L N) (chamberBlockPhase L k N q B))
            (1 / (L : ℝ)))⁻¹ᵀ 1 +
        LinearMap.inr ℂ (((Fin 3 → ZMod (L * N)) × s) ×ₗ Fin 2 → ℂ)
            (((Fin 3 → ZMod N) × s) ×ₗ Fin 2 → ℂ) ∘ₗ
          ((L : ℂ)⁻¹ • pairMap (ChamberDirac.terminalFieldMaps (coarseOperatorC (n := 2)
            (ZMod.torusCast T) γ w ρ (fun x ↦ torusBlockIndex (L ^ k) (L * N) (siteCast hT x))
            ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μ (linkPhaseC q B)
            (chamberSitePhase L k q B))
            (blockAverageUnits (s := s) (torusBlockIndex L N) (chamberBlockPhase L k N q B))
            (blockLiftUnits (s := s) (torusBlockIndex L N) (chamberBlockPhase L k N q B))
            (1 / (L : ℝ)))ᵀ
            (ChamberDirac.terminalFieldMaps (coarseOperatorC (n := 2)
            (ZMod.torusCast T) γ w ρ (fun x ↦ torusBlockIndex (L ^ k) (L * N) (siteCast hT x))
            ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μ (linkPhaseC q B)
            (chamberSitePhase L k q B))ᵀ
            (blockAverageUnits (s := s) (torusBlockIndex L N) fun e ↦
              (chamberBlockPhase L k N q B e)⁻¹)
            (blockLiftUnits (s := s) (torusBlockIndex L N) fun e ↦
              (chamberBlockPhase L k N q B e)⁻¹)
            (1 / (L : ℝ)))ᵀ))
      (stepInteraction (n := 2) (ZMod.torusCast T) γ w ρ
        (fun x ↦ torusBlockIndex (L ^ k) (L * N) (siteCast hT x)) ((L ^ k : ℕ) : ℝ)⁻¹
        (blockPenaltyCoeff L k) μ cube ν δ δb (linkPhaseC q B) (chamberSitePhase L k q B) m Pol
        𝓔) =
    ExteriorAlgebra.map
        (LinearMap.inl ℂ (((Fin 3 → ZMod (L * N)) × s) ×ₗ Fin 2 → ℂ)
            (((Fin 3 → ZMod N) × s) ×ₗ Fin 2 → ℂ) ∘ₗ
          pairMap (evalMatrix (meanFieldC (n := 2) (ZMod.torusCast T) γ w ρ
            (fun x ↦ torusBlockIndex (L ^ k) (L * N) (siteCast hT x)) ((L ^ k : ℕ) : ℝ)⁻¹
            (blockPenaltyCoeff L k) μ (linkPhaseC q B) (chamberSitePhase L k q B) *
            (ChamberDirac.terminalFineMaps (coarseOperatorC (n := 2)
            (ZMod.torusCast T) γ w ρ (fun x ↦ torusBlockIndex (L ^ k) (L * N) (siteCast hT x))
            ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μ (linkPhaseC q B)
            (chamberSitePhase L k q B))
            (blockAverageUnits (s := s) (torusBlockIndex L N) (chamberBlockPhase L k N q B))
            (blockLiftUnits (s := s) (torusBlockIndex L N) (chamberBlockPhase L k N q B))
            (1 / (L : ℝ)))⁻¹) δ)
            (evalMatrix (barMeanFieldC (n := 2) (ZMod.torusCast T) γ w ρ
              (fun x ↦ torusBlockIndex (L ^ k) (L * N) (siteCast hT x)) ((L ^ k : ℕ) : ℝ)⁻¹
              (blockPenaltyCoeff L k) μ (linkPhaseC q B) (chamberSitePhase L k q B)) δb) +
        LinearMap.inr ℂ (((Fin 3 → ZMod (L * N)) × s) ×ₗ Fin 2 → ℂ)
            (((Fin 3 → ZMod N) × s) ×ₗ Fin 2 → ℂ) ∘ₗ
          ((L : ℂ)⁻¹ • pairMap (evalMatrix (meanFieldC (n := 2) (ZMod.torusCast T) γ w ρ
            (fun x ↦ torusBlockIndex (L ^ (k + 1)) N (siteCast h x)) ((L ^ (k + 1) : ℕ) : ℝ)⁻¹
            (blockPenaltyCoeff L (k + 1)) (L * μ) (linkPhaseC q B)
            (chamberSitePhase L (k + 1) q B)) δ)
            (evalMatrix (barMeanFieldC (n := 2) (ZMod.torusCast T) γ w ρ
              (fun x ↦ torusBlockIndex (L ^ (k + 1)) N (siteCast h x))
              ((L ^ (k + 1) : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L (k + 1)) (L * μ) (linkPhaseC q B)
              (chamberSitePhase L (k + 1) q B)) δb)))
      (-(m • Extraction.diagBilin cube (fun a ↦ toLex (Sum.inl a, 0))
          (fun a ↦ toLex (Sum.inl a, 1)) ν 1 univ) + ∑ X ∈ Pol, 𝓔 X) := by
  rw [stepInteraction, map_map_apply, inl_comp_pairMap_add_inr_comp_smul_pairMap_comp_pairMap,
    Matrix.one_mul, transpose_mul_evalMatrix, transpose_mul_evalMatrix, transpose_mul_evalMatrix,
    meanFieldC_mul_terminalFieldMaps_chamber L k N hL hk hT h γ w ρ μ q B hF hK,
    barMeanFieldC_mul_terminalFieldMaps_chamber L k N hL hk hT h γ w ρ μ q B hF hK]

/-- **The means alone** (QED3.tex 31a47c5 proof of prop:rg-step-density-identity, l.10839–10846:
`I_k^x[m', 𝓔^r](𝒜, 𝒞; Ψ^c)` is the activity at the induced fields `ψ'_L`, `ψ̄'_L`): the outgoing
part `Ψ ↦ L⁻¹ (H^c)ᵀ Ψ'`, `Ψ̄ ↦ L⁻¹ (H̄^c)ᵀ Ψ̄'` of the substitution of the step, on the evaluated
interaction at `B`, is the evaluation of the same activity at `L⁻¹ H_{k+1}(B) Ψ'`,
`L⁻¹ H̄_{k+1}(B) Ψ̄'` with the Hölder quotients `δ`, `δ̄`, where `F_∞` and `K_k` are invertible. -/
theorem map_meanSubstitution_stepInteraction_chamber (hL : 1 < L) (hk : 1 ≤ k)
    (hT : T = L ^ k * (L * N)) (h : T = L ^ (k + 1) * N) (γ : Fin 3 → Matrix s s ℂ)
    (w : Fin 4 → ℝ) (ρ μ q : ℝ) (B : LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℂ)
    (cube : (Fin 3 → ZMod T) × SignedPerm (Fin 3) → Cb) (ν : ℝ)
    (δ δb : Matrix (Q × s) (((Fin 3 → ZMod T) × SignedPerm (Fin 3)) × s) ℂ) (m : ℂ)
    (Pol : Finset (Finset Cb))
    (𝓔 : Finset Cb → ExteriorAlgebra ℂ
      (((((Fin 3 → ZMod T) × SignedPerm (Fin 3)) × s) ⊕ (Q × s)) ×ₗ Fin 2 → ℂ))
    (hF : IsUnit (blockedOperatorC (n := 2) (ZMod.torusCast T) γ w ρ
      (fun x ↦ torusBlockIndex (L ^ k) (L * N) (siteCast hT x)) ((L ^ k : ℕ) : ℝ)⁻¹
      (blockPenaltyCoeff L k) μ (linkPhaseC q B) (chamberSitePhase L k q B)).det)
    (hK : IsUnit (ChamberDirac.terminalFineMaps (coarseOperatorC (n := 2) (ZMod.torusCast T) γ
      w ρ (fun x ↦ torusBlockIndex (L ^ k) (L * N) (siteCast hT x)) ((L ^ k : ℕ) : ℝ)⁻¹
      (blockPenaltyCoeff L k) μ (linkPhaseC q B) (chamberSitePhase L k q B))
      (blockAverageUnits (s := s) (torusBlockIndex L N) (chamberBlockPhase L k N q B))
      (blockLiftUnits (s := s) (torusBlockIndex L N) (chamberBlockPhase L k N q B))
      (1 / (L : ℝ))).det) :
    ExteriorAlgebra.map
        (LinearMap.inr ℂ (((Fin 3 → ZMod (L * N)) × s) ×ₗ Fin 2 → ℂ)
            (((Fin 3 → ZMod N) × s) ×ₗ Fin 2 → ℂ) ∘ₗ
          ((L : ℂ)⁻¹ • pairMap (ChamberDirac.terminalFieldMaps (coarseOperatorC (n := 2)
            (ZMod.torusCast T) γ w ρ (fun x ↦ torusBlockIndex (L ^ k) (L * N) (siteCast hT x))
            ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μ (linkPhaseC q B)
            (chamberSitePhase L k q B))
            (blockAverageUnits (s := s) (torusBlockIndex L N) (chamberBlockPhase L k N q B))
            (blockLiftUnits (s := s) (torusBlockIndex L N) (chamberBlockPhase L k N q B))
            (1 / (L : ℝ)))ᵀ
            (ChamberDirac.terminalFieldMaps (coarseOperatorC (n := 2)
            (ZMod.torusCast T) γ w ρ (fun x ↦ torusBlockIndex (L ^ k) (L * N) (siteCast hT x))
            ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μ (linkPhaseC q B)
            (chamberSitePhase L k q B))ᵀ
            (blockAverageUnits (s := s) (torusBlockIndex L N) fun e ↦
              (chamberBlockPhase L k N q B e)⁻¹)
            (blockLiftUnits (s := s) (torusBlockIndex L N) fun e ↦
              (chamberBlockPhase L k N q B e)⁻¹)
            (1 / (L : ℝ)))ᵀ))
      (stepInteraction (n := 2) (ZMod.torusCast T) γ w ρ
        (fun x ↦ torusBlockIndex (L ^ k) (L * N) (siteCast hT x)) ((L ^ k : ℕ) : ℝ)⁻¹
        (blockPenaltyCoeff L k) μ cube ν δ δb (linkPhaseC q B) (chamberSitePhase L k q B) m Pol
        𝓔) =
    ExteriorAlgebra.map
        (LinearMap.inr ℂ (((Fin 3 → ZMod (L * N)) × s) ×ₗ Fin 2 → ℂ)
            (((Fin 3 → ZMod N) × s) ×ₗ Fin 2 → ℂ) ∘ₗ
          ((L : ℂ)⁻¹ • pairMap (evalMatrix (meanFieldC (n := 2) (ZMod.torusCast T) γ w ρ
            (fun x ↦ torusBlockIndex (L ^ (k + 1)) N (siteCast h x)) ((L ^ (k + 1) : ℕ) : ℝ)⁻¹
            (blockPenaltyCoeff L (k + 1)) (L * μ) (linkPhaseC q B)
            (chamberSitePhase L (k + 1) q B)) δ)
            (evalMatrix (barMeanFieldC (n := 2) (ZMod.torusCast T) γ w ρ
              (fun x ↦ torusBlockIndex (L ^ (k + 1)) N (siteCast h x))
              ((L ^ (k + 1) : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L (k + 1)) (L * μ) (linkPhaseC q B)
              (chamberSitePhase L (k + 1) q B)) δb)))
      (-(m • Extraction.diagBilin cube (fun a ↦ toLex (Sum.inl a, 0))
          (fun a ↦ toLex (Sum.inl a, 1)) ν 1 univ) + ∑ X ∈ Pol, 𝓔 X) := by
  rw [stepInteraction, map_map_apply, inr_comp_smul_pairMap_comp_pairMap,
    transpose_mul_evalMatrix, transpose_mul_evalMatrix,
    meanFieldC_mul_terminalFieldMaps_chamber L k N hL hk hT h γ w ρ μ q B hF hK,
    barMeanFieldC_mul_terminalFieldMaps_chamber L k N hL hk hT h γ w ρ μ q B hF hK]

/-- **Witness of `map_meanFieldSubstitution_stepInteraction_chamber`** (its premises hold; data
OUTSIDE the printed regime: zero hopping weights `w = 0`, `ρ = 0`, unit mass, the zero
connection): for every `L > 1`, `k ≥ 1`, spin representation, charge, cube map, Hölder
quotients, mass, polymers and activities, the substitution identity holds at these data. In the
printed regime (`w = (6, 6√2, 6√2, 6)`, `0 < μ ≤ 1/L`, `B = 𝒯 + A_χ` complex) the premises are the
inverse estimates on `G̃_k` (route step A3c). -/
theorem map_meanFieldSubstitution_stepInteraction_chamber_zero_weights (hL : 1 < L) (hk : 1 ≤ k)
    [LinearOrder ((((Fin 3 → ZMod (L ^ k * (L * N))) × SignedPerm (Fin 3)) × s) ⊕ (Q × s))]
    (γ : Fin 3 → Matrix s s ℂ) (q : ℝ)
    (cube : (Fin 3 → ZMod (L ^ k * (L * N))) × SignedPerm (Fin 3) → Cb) (ν : ℝ)
    (δ δb : Matrix (Q × s) (((Fin 3 → ZMod (L ^ k * (L * N))) × SignedPerm (Fin 3)) × s) ℂ)
    (m : ℂ) (Pol : Finset (Finset Cb))
    (𝓔 : Finset Cb → ExteriorAlgebra ℂ
      (((((Fin 3 → ZMod (L ^ k * (L * N))) × SignedPerm (Fin 3)) × s) ⊕ (Q × s)) ×ₗ Fin 2 →
        ℂ))
    (B₀ : LatticeLink (Fin 3 → ZMod (L ^ k * (L * N))) (Fin 3) → ℂ) (hB₀ : B₀ = 0) :
    ExteriorAlgebra.map
        (LinearMap.inl ℂ (((Fin 3 → ZMod (L * N)) × s) ×ₗ Fin 2 → ℂ)
            (((Fin 3 → ZMod N) × s) ×ₗ Fin 2 → ℂ) ∘ₗ
          pairMap (ChamberDirac.terminalFineMaps (coarseOperatorC (n := 2)
            (ZMod.torusCast (L ^ k * (L * N))) γ 0 0
            (fun x ↦ torusBlockIndex (L ^ k) (L * N) (siteCast rfl x))
            ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) 1 (linkPhaseC q B₀)
            (chamberSitePhase L k q B₀))
            (blockAverageUnits (s := s) (torusBlockIndex L N) (chamberBlockPhase L k N q B₀))
            (blockLiftUnits (s := s) (torusBlockIndex L N) (chamberBlockPhase L k N q B₀))
            (1 / (L : ℝ)))⁻¹ᵀ 1 +
        LinearMap.inr ℂ (((Fin 3 → ZMod (L * N)) × s) ×ₗ Fin 2 → ℂ)
            (((Fin 3 → ZMod N) × s) ×ₗ Fin 2 → ℂ) ∘ₗ
          ((L : ℂ)⁻¹ • pairMap (ChamberDirac.terminalFieldMaps (coarseOperatorC (n := 2)
            (ZMod.torusCast (L ^ k * (L * N))) γ 0 0
            (fun x ↦ torusBlockIndex (L ^ k) (L * N) (siteCast rfl x))
            ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) 1 (linkPhaseC q B₀)
            (chamberSitePhase L k q B₀))
            (blockAverageUnits (s := s) (torusBlockIndex L N) (chamberBlockPhase L k N q B₀))
            (blockLiftUnits (s := s) (torusBlockIndex L N) (chamberBlockPhase L k N q B₀))
            (1 / (L : ℝ)))ᵀ
            (ChamberDirac.terminalFieldMaps (coarseOperatorC (n := 2)
            (ZMod.torusCast (L ^ k * (L * N))) γ 0 0
            (fun x ↦ torusBlockIndex (L ^ k) (L * N) (siteCast rfl x))
            ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) 1 (linkPhaseC q B₀)
            (chamberSitePhase L k q B₀))ᵀ
            (blockAverageUnits (s := s) (torusBlockIndex L N) fun e ↦
              (chamberBlockPhase L k N q B₀ e)⁻¹)
            (blockLiftUnits (s := s) (torusBlockIndex L N) fun e ↦
              (chamberBlockPhase L k N q B₀ e)⁻¹)
            (1 / (L : ℝ)))ᵀ))
      (stepInteraction (n := 2) (ZMod.torusCast (L ^ k * (L * N))) γ 0 0
        (fun x ↦ torusBlockIndex (L ^ k) (L * N) (siteCast rfl x)) ((L ^ k : ℕ) : ℝ)⁻¹
        (blockPenaltyCoeff L k) 1 cube ν δ δb (linkPhaseC q B₀) (chamberSitePhase L k q B₀) m Pol
        𝓔) =
    ExteriorAlgebra.map
        (LinearMap.inl ℂ (((Fin 3 → ZMod (L * N)) × s) ×ₗ Fin 2 → ℂ)
            (((Fin 3 → ZMod N) × s) ×ₗ Fin 2 → ℂ) ∘ₗ
          pairMap (evalMatrix (meanFieldC (n := 2) (ZMod.torusCast (L ^ k * (L * N))) γ 0 0
            (fun x ↦ torusBlockIndex (L ^ k) (L * N) (siteCast rfl x)) ((L ^ k : ℕ) : ℝ)⁻¹
            (blockPenaltyCoeff L k) 1 (linkPhaseC q B₀) (chamberSitePhase L k q B₀) *
            (ChamberDirac.terminalFineMaps (coarseOperatorC (n := 2)
            (ZMod.torusCast (L ^ k * (L * N))) γ 0 0
            (fun x ↦ torusBlockIndex (L ^ k) (L * N) (siteCast rfl x))
            ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) 1 (linkPhaseC q B₀)
            (chamberSitePhase L k q B₀))
            (blockAverageUnits (s := s) (torusBlockIndex L N) (chamberBlockPhase L k N q B₀))
            (blockLiftUnits (s := s) (torusBlockIndex L N) (chamberBlockPhase L k N q B₀))
            (1 / (L : ℝ)))⁻¹) δ)
            (evalMatrix (barMeanFieldC (n := 2) (ZMod.torusCast (L ^ k * (L * N))) γ 0 0
              (fun x ↦ torusBlockIndex (L ^ k) (L * N) (siteCast rfl x)) ((L ^ k : ℕ) : ℝ)⁻¹
              (blockPenaltyCoeff L k) 1 (linkPhaseC q B₀) (chamberSitePhase L k q B₀)) δb) +
        LinearMap.inr ℂ (((Fin 3 → ZMod (L * N)) × s) ×ₗ Fin 2 → ℂ)
            (((Fin 3 → ZMod N) × s) ×ₗ Fin 2 → ℂ) ∘ₗ
          ((L : ℂ)⁻¹ • pairMap (evalMatrix (meanFieldC (n := 2)
            (ZMod.torusCast (L ^ k * (L * N))) γ 0 0
            (fun x ↦ torusBlockIndex (L ^ (k + 1)) N
              (siteCast (show L ^ k * (L * N) = L ^ (k + 1) * N by ring) x))
            ((L ^ (k + 1) : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L (k + 1)) (L * 1) (linkPhaseC q B₀)
            (chamberSitePhase L (k + 1) q B₀)) δ)
            (evalMatrix (barMeanFieldC (n := 2) (ZMod.torusCast (L ^ k * (L * N))) γ 0 0
              (fun x ↦ torusBlockIndex (L ^ (k + 1)) N
                (siteCast (show L ^ k * (L * N) = L ^ (k + 1) * N by ring) x))
              ((L ^ (k + 1) : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L (k + 1)) (L * 1) (linkPhaseC q B₀)
              (chamberSitePhase L (k + 1) q B₀)) δb)))
      (-(m • Extraction.diagBilin cube (fun a ↦ toLex (Sum.inl a, 0))
          (fun a ↦ toLex (Sum.inl a, 1)) ν 1 univ) + ∑ X ∈ Pol, 𝓔 X) := by
  subst hB₀
  obtain ⟨hF, hK⟩ := isUnit_det_chamberTwoLevel_witness L k N hL hk γ q (s := s)
  exact map_meanFieldSubstitution_stepInteraction_chamber L k N hL hk rfl
    (show L ^ k * (L * N) = L ^ (k + 1) * N by ring) γ 0 0 1 q 0 cube ν δ δb m Pol 𝓔 hF hK

end TwoLevel

end AbelianGauge
