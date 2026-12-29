/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberStepActivity
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberScaledCorrectionMap

/-!
# The one-connection step activity: its three parts and its differences

The flow moves the one-connection activities by
`E_{j+1} = 𝓛(R E_j)^nat + 𝓛 E_j^det + E_j^*(m_j, E_j) =: Φ_j(m_j, E_j)` (QED3.tex 31a47c5
eq:rgfl-activity-recursion l.13533–13535), the restriction to `𝒞 = 0` of the outgoing activity of
the step (eq:rgnl-full-step l.12651–12653). Its window estimates (eq:rgfl-window-estimates
l.13560–13573) come from the "Moreover" sentence of thm:rgnl-current-step and from
eq:rgnl-coupling-Lipschitz; "for differences the determinant term cancels" (l.13582–13584). This
file states those identities at the carrier's objects, for the outgoing activity `stepActivity` of
the first-connection lift `(𝒜, 𝒞) ↦ E(𝒜)` read at `(𝒜', 0)` (at the data of the frozen step
typing this is the body of lane QED-FLOW's `chamberSingleStepActivity`).

* `stepActivity_sub_eq_chamberContraction_sub`: two outgoing activities with one determinant
  family differ by the contraction of the difference plus the difference of the reblocked
  logarithms (the contraction is linear, the determinant term cancels);
* `reblockFamily_chamberActivityLogarithm_apply_zero_eq_chamberSingleScaledCorrection`: the
  reblocked logarithm of the lift at `𝒞 = 0` is `chamberSingleScaledCorrection`;
* `stepActivity_extendFamily_fst_apply_zero_eq`: `Φ_k(m, E)` in its three parts;
* `stepActivity_extendFamily_fst_apply_zero_sub`: `Φ_k(m, E) - Φ_k(m', E')` is the contraction of
  the lift of `E - E'` plus `E_k^*(m, E) - E_k^*(m', E')`;
* `activityNorm_stepActivity_extendFamily_fst_apply_zero_sub_le`: its norm is at most the sum of
  the two norms. The second is eq:rgnl-coupling-Lipschitz on `K_k`
  (`exists_chargeCeiling_activityNorm_chamberSingleScaledCorrection_le`); the first needs the
  contraction on `K_k` (prop:rg-activity-contraction, last sentence), owed.

## References

* NLM1 (*The nonlinear renormalization step*), now §RGNL of `QED3.tex` (31a47c5),
  thm:rgnl-current-step, prop:rgnl-scaled-correction; §RGFL, eq:rgfl-window-estimates.
-/

@[expose] public section

noncomputable section

open Finset ExteriorAlgebra

namespace AbelianGauge

open LatticeGauge LatticeGauge.Abelian AffineSignedPerm EuclideanSpace Extraction Polymer

section Step

variable (L : ℕ) [NeZero L] (k M K' : ℕ) [NeZero M] [NeZero K'] {s : Type*} [Fintype s]
  [LinearOrder (ActivityLeg (L ^ k * (L * (M * K'))) (L ^ k * M) s)]

/-- **The determinant term cancels in a difference of outgoing activities** (QED3.tex 31a47c5
l.13582–13584: "For differences the determinant term cancels"; eq:rgnl-full-step
l.12651–12653): at the chamber adjustment of `stepActivity_eq_chamberContraction`, two outgoing
activities with the same determinant family `E^d`, connected logarithms `E^♯`, `E^♯'` and incoming
families `𝓔`, `𝓔'` differ by the contraction `𝓛(R(𝓔 - 𝓔'))^nat` of the difference
(`isLinearMap_chamberContraction`) plus the difference of the reblocked logarithms. -/
theorem stepActivity_sub_eq_chamberContraction_sub (q α ν : ℝ)
    (σ : Finset (Fin 3 → ZMod (L * K')) → ChamberSite (L ^ k * (L * (M * K'))) → ℂ)
    (Ed : Finset (Fin 3 → ZMod (L * K')) →
      (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ) → ℂ)
    (Esharp Esharp' 𝓔 𝓔' : Finset (Fin 3 → ZMod (L * K')) →
      (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ) ×
        (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ) →
        ExteriorAlgebra ℂ (ActivityLeg (L ^ k * (L * (M * K'))) (L ^ k * M) s ×ₗ Fin 2 → ℂ))
    (Y : Finset (Fin 3 → ZMod K'))
    (ζ : (LatticeLink (Fin 3 → ZMod (L * L ^ k * (M * K'))) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod (L * L ^ k * (M * K'))) (Fin 3) → ℂ)) :
    haveI : DecidablePred fun S : Finset (ActivityLeg (L ^ k * (L * (M * K'))) (L ^ k * M) s ×ₗ
        Fin 2) ↦ S.card = 2 ∧ ∀ g ∈ S, (ofLex g).1.isRight = false :=
      fun _ ↦ @instDecidableAnd _ _ inferInstance Finset.decidableDforallFinset
    stepActivity (fun x : ChamberSite (L ^ k * (L * (M * K'))) ↦
          cubeIndex (L ^ k * M) (L * K') x.1)
        (fun a ↦ toLex (Sum.inl a, 0)) (fun a ↦ toLex (Sum.inl a, 1))
        (fun S : Finset (ActivityLeg (L ^ k * (L * (M * K'))) (L ^ k * M) s ×ₗ Fin 2) ↦
          S.card = 2 ∧ ∀ g ∈ S, (ofLex g).1.isRight = false)
        (connectedPolymers (L * K')) (fun X ↦ X.image (torusCoarse L K'))
        (chamberLegScaling (show L ^ k * (L * (M * K')) = L * L ^ k * (M * K') by ring)
          (show L ^ k * M ≤ L * L ^ k * M by
            rw [mul_assoc]; exact Nat.le_mul_of_pos_left _ (NeZero.pos L)) (L : ℝ) α)
        (connectionScale L (L ^ k) (M * K')) (smallPolymers (L * K') L) ν σ
        (fun X ζ ↦ chamberChainImg (show L ^ k * M * (L * K') = L ^ k * (L * (M * K')) by ring)
          (L ^ k) q α σ X ζ) Ed Esharp 𝓔 Y ζ -
      stepActivity (fun x : ChamberSite (L ^ k * (L * (M * K'))) ↦
          cubeIndex (L ^ k * M) (L * K') x.1)
        (fun a ↦ toLex (Sum.inl a, 0)) (fun a ↦ toLex (Sum.inl a, 1))
        (fun S : Finset (ActivityLeg (L ^ k * (L * (M * K'))) (L ^ k * M) s ×ₗ Fin 2) ↦
          S.card = 2 ∧ ∀ g ∈ S, (ofLex g).1.isRight = false)
        (connectedPolymers (L * K')) (fun X ↦ X.image (torusCoarse L K'))
        (chamberLegScaling (show L ^ k * (L * (M * K')) = L * L ^ k * (M * K') by ring)
          (show L ^ k * M ≤ L * L ^ k * M by
            rw [mul_assoc]; exact Nat.le_mul_of_pos_left _ (NeZero.pos L)) (L : ℝ) α)
        (connectionScale L (L ^ k) (M * K')) (smallPolymers (L * K') L) ν σ
        (fun X ζ ↦ chamberChainImg (show L ^ k * M * (L * K') = L ^ k * (L * (M * K')) by ring)
          (L ^ k) q α σ X ζ) Ed Esharp' 𝓔' Y ζ =
      chamberContraction (rfl : M * K' = M * K') q α ν σ (connectedPolymers (L * K')) (𝓔 - 𝓔') Y ζ +
        (reblockFamily (connectedPolymers (L * K')) (fun X ↦ X.image (torusCoarse L K'))
          (chamberLegScaling (show L ^ k * (L * (M * K')) = L * L ^ k * (M * K') by ring)
            (show L ^ k * M ≤ L * L ^ k * M by
              rw [mul_assoc]; exact Nat.le_mul_of_pos_left _ (NeZero.pos L)) (L : ℝ) α)
          (connectionScale L (L ^ k) (M * K')) Esharp Y ζ -
          reblockFamily (connectedPolymers (L * K')) (fun X ↦ X.image (torusCoarse L K'))
          (chamberLegScaling (show L ^ k * (L * (M * K')) = L * L ^ k * (M * K') by ring)
            (show L ^ k * M ≤ L * L ^ k * M by
              rw [mul_assoc]; exact Nat.le_mul_of_pos_left _ (NeZero.pos L)) (L : ℝ) α)
          (connectionScale L (L ^ k) (M * K')) Esharp' Y ζ) := by
  rw [stepActivity_eq_chamberContraction, stepActivity_eq_chamberContraction,
    (isLinearMap_chamberContraction (rfl : M * K' = M * K') q α ν σ _).map_sub]
  simp only [Pi.sub_apply]
  abel

end Step

section OneConnection

variable (L : ℕ) [NeZero L] (k M K' : ℕ) [NeZero M] [NeZero K']
  [LinearOrder (ActivityLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2))]

/-- **The reblocked logarithm of the first-connection lift at `𝒞 = 0` is the one-connection
correction** (QED3.tex 31a47c5 l.12542–12543: "Restriction to `𝒞 = 0` gives the one-connection
correction formed from `(m, 𝓔|₀)`"; l.13533–13535, `E_j^*(m_j, E_j)`): for a one-connection
family `E` on `dom₁`, the reblocking along `S_L` of `E_k^♯` (`chamberActivityLogarithm`) of the
pair family `(𝒜, 𝒞) ↦ E(𝒜)` (extended by zero), read at `(𝒜', 0)`, is
`chamberSingleScaledCorrection` of `E` at `𝒜'` (`chamberScaledCorrection_eq_reblockFamily`). -/
theorem reblockFamily_chamberActivityLogarithm_apply_zero_eq_chamberSingleScaledCorrection
    (w : Fin 4 → ℝ) (ρ α : ℝ) {κb : Type*} [Fintype κb]
    (bE : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L)) (m₀ q : ℝ)
    (αχ : Set.powersetCard (Fin 3) 1 → ℝ)
    [LinearOrder (FirstLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2)
      (Fin 3 → ZMod (L * (M * K'))))]
    [LinearOrder (ActivityLeg (L * L ^ k * (M * K')) (L * L ^ k * M) (Fin 2 ⊕ Fin 2))]
    [LinearOrder ((Fin 3 → ZMod (L * (M * K'))) × (Fin 2 ⊕ Fin 2))]
    (ν' : ℝ) (𝒳 : Finset (Finset (Fin 3 → ZMod (L * K')))) (p₀ : ℝ) [Fact (0 < p₀)] (wW : ℝ)
    (wl : FirstLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2)
      (Fin 3 → ZMod (L * (M * K'))) ×ₗ Fin 2 → ℝ)
    [Fact (∀ j, 0 < wl j)]
    [Fact (∀ g, 0 < Sum.elim (fun _ ↦ wW) wl
      (ofLex g : (((Fin 3 → ZMod (L * (M * K'))) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2) ⊕ _))]
    (τf : (CubicalCell (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) 1 → ℂ) →ₗ[ℂ]
      ((Fin 3 → ZMod (L ^ k * (L * (M * K')))) × SignedPerm (Fin 3) → ℂ))
    (τc : (CubicalCell (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) 1 → ℂ) →ₗ[ℂ]
      ((Fin 3 → ZMod (L * (M * K'))) → ℂ))
    (𝒴 Λp : Finset (Finset (Fin 3 → ZMod (L * K'))))
    {dom₁ : Set (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ)}
    (E : Finset (Fin 3 → ZMod (L * K')) → dom₁ →
      ExteriorAlgebra ℂ (ActivityLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2) ×ₗ
        Fin 2 → ℂ)) (mₖ : ℂ) (Y : Finset (Fin 3 → ZMod K'))
    (A : LatticeLink (Fin 3 → ZMod (L * L ^ k * (M * K'))) (Fin 3) → ℂ) :
    reblockFamily (connectedPolymers (L * K')) (fun X ↦ X.image (torusCoarse L K'))
        (chamberLegScaling (show L ^ k * (L * (M * K')) = L * L ^ k * (M * K') by ring)
          (show L ^ k * M ≤ L * L ^ k * M by
            rw [mul_assoc]; exact Nat.le_mul_of_pos_left _ (NeZero.pos L)) (L : ℝ) α)
        (connectionScale L (L ^ k) (M * K'))
        (fun X ζ ↦ chamberActivityLogarithm w ρ L α bE M k K' m₀ q αχ ν' 𝒳 p₀ wW wl τf τc 𝒴 Λp
          mₖ (restrictFamily Set.univ (fun X
              (ζ : (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ) ×
                (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ)) ↦
            extendFamily dom₁ E X ζ.1)) X ζ) Y (A, 0) =
      chamberSingleScaledCorrection w ρ L α bE M k K' m₀ q αχ ν' 𝒳 p₀ wW wl τf τc 𝒴 Λp
          (connectedPolymers (L * K')) mₖ E Y A :=
  (congrFun (congrFun (chamberScaledCorrection_eq_reblockFamily w ρ L α bE M k K' m₀ q αχ ν' 𝒳 p₀
    wW wl τf τc 𝒴 Λp (connectedPolymers (L * K')) mₖ
    (restrictFamily Set.univ (fun X
          (ζ : (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ) ×
            (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ)) ↦
        extendFamily dom₁ E X ζ.1))) Y) (A, 0)).symm

/-- **The one-connection step activity in three parts** (QED3.tex 31a47c5
eq:rgfl-activity-recursion l.13533–13535, `E_{j+1} = 𝓛(R E_j)^nat + 𝓛 E_j^det + E_j^*(m_j, E_j)`,
with eq:rgnl-full-step l.12651–12653 read at `𝒞 = 0`): for a one-connection family `E` on `dom₁`,
the outgoing activity `stepActivity` of the first-connection lift `(𝒜, 𝒞) ↦ E(𝒜)` at the chamber
adjustment, with determinant family `E^d` and `E_k^♯` (`chamberActivityLogarithm` at the incoming
mass `m_k`), read at `(𝒜', 0)`, is the contraction `chamberContraction` of the lift at `(𝒜', 0)`,
plus the reblocked determinant shift at `(𝒜', 0)_L`, plus `chamberSingleScaledCorrection` of `E`
at `𝒜'`. At the data of the frozen step typing the left side is the body of lane QED-FLOW's
`chamberSingleStepActivity`. -/
theorem stepActivity_extendFamily_fst_apply_zero_eq
    (w : Fin 4 → ℝ) (ρ α : ℝ) {κb : Type*} [Fintype κb]
    (bE : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L)) (m₀ q : ℝ)
    (αχ : Set.powersetCard (Fin 3) 1 → ℝ)
    [LinearOrder (FirstLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2)
      (Fin 3 → ZMod (L * (M * K'))))]
    [LinearOrder (ActivityLeg (L * L ^ k * (M * K')) (L * L ^ k * M) (Fin 2 ⊕ Fin 2))]
    [LinearOrder ((Fin 3 → ZMod (L * (M * K'))) × (Fin 2 ⊕ Fin 2))]
    (ν' : ℝ) (𝒳 : Finset (Finset (Fin 3 → ZMod (L * K')))) (p₀ : ℝ) [Fact (0 < p₀)] (wW : ℝ)
    (wl : FirstLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2)
      (Fin 3 → ZMod (L * (M * K'))) ×ₗ Fin 2 → ℝ)
    [Fact (∀ j, 0 < wl j)]
    [Fact (∀ g, 0 < Sum.elim (fun _ ↦ wW) wl
      (ofLex g : (((Fin 3 → ZMod (L * (M * K'))) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2) ⊕ _))]
    (τf : (CubicalCell (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) 1 → ℂ) →ₗ[ℂ]
      ((Fin 3 → ZMod (L ^ k * (L * (M * K')))) × SignedPerm (Fin 3) → ℂ))
    (τc : (CubicalCell (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) 1 → ℂ) →ₗ[ℂ]
      ((Fin 3 → ZMod (L * (M * K'))) → ℂ))
    (𝒴 Λp : Finset (Finset (Fin 3 → ZMod (L * K'))))
    {dom₁ : Set (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ)}
    (ν : ℝ) (σ : Finset (Fin 3 → ZMod (L * K')) → ChamberSite (L ^ k * (L * (M * K'))) → ℂ)
    (Ed : Finset (Fin 3 → ZMod (L * K')) →
      (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ) → ℂ)
    (E : Finset (Fin 3 → ZMod (L * K')) → dom₁ →
      ExteriorAlgebra ℂ (ActivityLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2) ×ₗ
        Fin 2 → ℂ)) (mₖ : ℂ) (Y : Finset (Fin 3 → ZMod K'))
    (A : LatticeLink (Fin 3 → ZMod (L * L ^ k * (M * K'))) (Fin 3) → ℂ) :
    haveI : DecidablePred fun S : Finset (ActivityLeg (L ^ k * (L * (M * K'))) (L ^ k * M)
        (Fin 2 ⊕ Fin 2) ×ₗ Fin 2) ↦ S.card = 2 ∧ ∀ g ∈ S, (ofLex g).1.isRight = false :=
      fun _ ↦ @instDecidableAnd _ _ inferInstance Finset.decidableDforallFinset
    stepActivity (fun x : ChamberSite (L ^ k * (L * (M * K'))) ↦
          cubeIndex (L ^ k * M) (L * K') x.1)
        (fun a ↦ toLex (Sum.inl a, 0)) (fun a ↦ toLex (Sum.inl a, 1))
        (fun S : Finset (ActivityLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2) ×ₗ
          Fin 2) ↦ S.card = 2 ∧ ∀ g ∈ S, (ofLex g).1.isRight = false)
        (connectedPolymers (L * K')) (fun X ↦ X.image (torusCoarse L K'))
        (chamberLegScaling (show L ^ k * (L * (M * K')) = L * L ^ k * (M * K') by ring)
          (show L ^ k * M ≤ L * L ^ k * M by
            rw [mul_assoc]; exact Nat.le_mul_of_pos_left _ (NeZero.pos L)) (L : ℝ) α)
        (connectionScale L (L ^ k) (M * K')) (smallPolymers (L * K') L) ν σ
        (fun X ζ ↦ chamberChainImg (show L ^ k * M * (L * K') = L ^ k * (L * (M * K')) by ring)
          (L ^ k) q α σ X ζ) Ed
        (fun X ζ ↦ chamberActivityLogarithm w ρ L α bE M k K' m₀ q αχ ν' 𝒳 p₀ wW wl τf τc 𝒴 Λp
          mₖ (restrictFamily Set.univ (fun X
              (ζ : (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ) ×
                (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ)) ↦
            extendFamily dom₁ E X ζ.1)) X ζ)
        (fun X
            (ζ : (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ) ×
              (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ)) ↦
          extendFamily dom₁ E X ζ.1) Y (A, 0) =
      chamberContraction (rfl : M * K' = M * K') q α ν σ (connectedPolymers (L * K'))
          (fun X
              (ζ : (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ) ×
                (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ)) ↦
            extendFamily dom₁ E X ζ.1) Y (A, 0) +
        algebraMap ℂ _ (∑ X ∈ connectedPolymers (L * K') with X.image (torusCoarse L K') = Y,
          determinantShift Ed X (connectionScale L (L ^ k) (M * K') (A, 0))) +
        chamberSingleScaledCorrection w ρ L α bE M k K' m₀ q αχ ν' 𝒳 p₀ wW wl τf τc 𝒴 Λp
            (connectedPolymers (L * K')) mₖ E Y A := by
  rw [stepActivity_eq_chamberContraction,
    reblockFamily_chamberActivityLogarithm_apply_zero_eq_chamberSingleScaledCorrection]

/-- **The difference of two one-connection step activities** (QED3.tex 31a47c5
eq:rgfl-window-estimates l.13560–13573 with l.13582–13584: "For differences the determinant term
cancels and eq:rgnl-coupling-Lipschitz has the latter ratio"): for one-connection families `E`,
`E'` on `dom₁` and incoming masses `m_k`, `m_k'`, the two outgoing activities of the
first-connection lifts at `(𝒜', 0)` (the same determinant family) differ by the contraction of
the lift of `E - E'` at `(𝒜', 0)` plus `E_k^*(m_k, E) - E_k^*(m_k', E')`
(`chamberSingleScaledCorrection`). -/
theorem stepActivity_extendFamily_fst_apply_zero_sub
    (w : Fin 4 → ℝ) (ρ α : ℝ) {κb : Type*} [Fintype κb]
    (bE : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L)) (m₀ q : ℝ)
    (αχ : Set.powersetCard (Fin 3) 1 → ℝ)
    [LinearOrder (FirstLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2)
      (Fin 3 → ZMod (L * (M * K'))))]
    [LinearOrder (ActivityLeg (L * L ^ k * (M * K')) (L * L ^ k * M) (Fin 2 ⊕ Fin 2))]
    [LinearOrder ((Fin 3 → ZMod (L * (M * K'))) × (Fin 2 ⊕ Fin 2))]
    (ν' : ℝ) (𝒳 : Finset (Finset (Fin 3 → ZMod (L * K')))) (p₀ : ℝ) [Fact (0 < p₀)] (wW : ℝ)
    (wl : FirstLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2)
      (Fin 3 → ZMod (L * (M * K'))) ×ₗ Fin 2 → ℝ)
    [Fact (∀ j, 0 < wl j)]
    [Fact (∀ g, 0 < Sum.elim (fun _ ↦ wW) wl
      (ofLex g : (((Fin 3 → ZMod (L * (M * K'))) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2) ⊕ _))]
    (τf : (CubicalCell (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) 1 → ℂ) →ₗ[ℂ]
      ((Fin 3 → ZMod (L ^ k * (L * (M * K')))) × SignedPerm (Fin 3) → ℂ))
    (τc : (CubicalCell (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) 1 → ℂ) →ₗ[ℂ]
      ((Fin 3 → ZMod (L * (M * K'))) → ℂ))
    (𝒴 Λp : Finset (Finset (Fin 3 → ZMod (L * K'))))
    {dom₁ : Set (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ)}
    (ν : ℝ) (σ : Finset (Fin 3 → ZMod (L * K')) → ChamberSite (L ^ k * (L * (M * K'))) → ℂ)
    (Ed : Finset (Fin 3 → ZMod (L * K')) →
      (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ) → ℂ)
    (E : Finset (Fin 3 → ZMod (L * K')) → dom₁ →
      ExteriorAlgebra ℂ (ActivityLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2) ×ₗ
        Fin 2 → ℂ))
    (E' : Finset (Fin 3 → ZMod (L * K')) → dom₁ →
      ExteriorAlgebra ℂ (ActivityLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2) ×ₗ
        Fin 2 → ℂ)) (mₖ mₖ' : ℂ) (Y : Finset (Fin 3 → ZMod K'))
    (A : LatticeLink (Fin 3 → ZMod (L * L ^ k * (M * K'))) (Fin 3) → ℂ) :
    haveI : DecidablePred fun S : Finset (ActivityLeg (L ^ k * (L * (M * K'))) (L ^ k * M)
        (Fin 2 ⊕ Fin 2) ×ₗ Fin 2) ↦ S.card = 2 ∧ ∀ g ∈ S, (ofLex g).1.isRight = false :=
      fun _ ↦ @instDecidableAnd _ _ inferInstance Finset.decidableDforallFinset
    stepActivity (fun x : ChamberSite (L ^ k * (L * (M * K'))) ↦
          cubeIndex (L ^ k * M) (L * K') x.1)
        (fun a ↦ toLex (Sum.inl a, 0)) (fun a ↦ toLex (Sum.inl a, 1))
        (fun S : Finset (ActivityLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2) ×ₗ
          Fin 2) ↦ S.card = 2 ∧ ∀ g ∈ S, (ofLex g).1.isRight = false)
        (connectedPolymers (L * K')) (fun X ↦ X.image (torusCoarse L K'))
        (chamberLegScaling (show L ^ k * (L * (M * K')) = L * L ^ k * (M * K') by ring)
          (show L ^ k * M ≤ L * L ^ k * M by
            rw [mul_assoc]; exact Nat.le_mul_of_pos_left _ (NeZero.pos L)) (L : ℝ) α)
        (connectionScale L (L ^ k) (M * K')) (smallPolymers (L * K') L) ν σ
        (fun X ζ ↦ chamberChainImg (show L ^ k * M * (L * K') = L ^ k * (L * (M * K')) by ring)
          (L ^ k) q α σ X ζ) Ed
        (fun X ζ ↦ chamberActivityLogarithm w ρ L α bE M k K' m₀ q αχ ν' 𝒳 p₀ wW wl τf τc 𝒴 Λp
          mₖ (restrictFamily Set.univ (fun X
              (ζ : (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ) ×
                (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ)) ↦
            extendFamily dom₁ E X ζ.1)) X ζ)
        (fun X
            (ζ : (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ) ×
              (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ)) ↦
          extendFamily dom₁ E X ζ.1) Y (A, 0) -
      stepActivity (fun x : ChamberSite (L ^ k * (L * (M * K'))) ↦
            cubeIndex (L ^ k * M) (L * K') x.1)
          (fun a ↦ toLex (Sum.inl a, 0)) (fun a ↦ toLex (Sum.inl a, 1))
          (fun S : Finset (ActivityLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2) ×ₗ
            Fin 2) ↦ S.card = 2 ∧ ∀ g ∈ S, (ofLex g).1.isRight = false)
          (connectedPolymers (L * K')) (fun X ↦ X.image (torusCoarse L K'))
          (chamberLegScaling (show L ^ k * (L * (M * K')) = L * L ^ k * (M * K') by ring)
            (show L ^ k * M ≤ L * L ^ k * M by
              rw [mul_assoc]; exact Nat.le_mul_of_pos_left _ (NeZero.pos L)) (L : ℝ) α)
          (connectionScale L (L ^ k) (M * K')) (smallPolymers (L * K') L) ν σ
          (fun X ζ ↦ chamberChainImg (show L ^ k * M * (L * K') = L ^ k * (L * (M * K')) by ring)
            (L ^ k) q α σ X ζ) Ed
          (fun X ζ ↦ chamberActivityLogarithm w ρ L α bE M k K' m₀ q αχ ν' 𝒳 p₀ wW wl τf τc 𝒴 Λp
            mₖ' (restrictFamily Set.univ (fun X
                (ζ : (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ) ×
                  (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ)) ↦
              extendFamily dom₁ E' X ζ.1)) X ζ)
          (fun X
              (ζ : (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ) ×
                (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ)) ↦
            extendFamily dom₁ E' X ζ.1) Y (A, 0) =
      chamberContraction (rfl : M * K' = M * K') q α ν σ (connectedPolymers (L * K'))
          (fun X
              (ζ : (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ) ×
                (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ)) ↦
            extendFamily dom₁ (E - E') X ζ.1) Y (A, 0) +
        (chamberSingleScaledCorrection w ρ L α bE M k K' m₀ q αχ ν' 𝒳 p₀ wW wl τf τc 𝒴 Λp
             (connectedPolymers (L * K')) mₖ E Y A -
          chamberSingleScaledCorrection w ρ L α bE M k K' m₀ q αχ ν' 𝒳 p₀ wW wl τf τc 𝒴 Λp
              (connectedPolymers (L * K')) mₖ' E' Y A) := by
  have hl : (fun X
                (ζ : (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ) ×
                  (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ)) ↦
              extendFamily dom₁ E X ζ.1) - (fun X
            (ζ : (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ) ×
              (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ)) ↦
          extendFamily dom₁ E' X ζ.1) =
      (fun X
          (ζ : (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ) ×
            (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ)) ↦
        extendFamily dom₁ (E - E') X ζ.1) := by
    funext X ζ
    simp only [Pi.sub_apply, map_sub]
  rw [stepActivity_sub_eq_chamberContraction_sub, hl,
    reblockFamily_chamberActivityLogarithm_apply_zero_eq_chamberSingleScaledCorrection,
    reblockFamily_chamberActivityLogarithm_apply_zero_eq_chamberSingleScaledCorrection]

/-- **The Lipschitz difference of the one-connection step splits into the contraction and the
coupling-Lipschitz term** (QED3.tex 31a47c5 l.13582–13584; the third line of
eq:rgfl-window-estimates, l.13569–13571, before its window arithmetic): for every weight `w ≥ 0`,
rate, size function and domain of outgoing connections, the activity norm of the difference of
the two one-connection step activities of `stepActivity_extendFamily_fst_apply_zero_sub` is at
most the norm of the contraction of the lift of `E - E'` at `𝒞 = 0` plus the norm of
`E_k^*(m_k, E) - E_k^*(m_k', E')`. The second norm is bounded by eq:rgnl-coupling-Lipschitz
(`exists_chargeCeiling_activityNorm_chamberSingleScaledCorrection_le`); the first needs the
contraction bound on `K_k` (prop:rg-activity-contraction, last sentence, l.10037–10038), which
the carrier has only on `K_k^{x,ℂ}` (`chamberContraction_mem_chamberActivitySpace`): owed. -/
theorem activityNorm_stepActivity_extendFamily_fst_apply_zero_sub_le
    (w : Fin 4 → ℝ) (ρ α : ℝ) {κb : Type*} [Fintype κb]
    (bE : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L)) (m₀ q : ℝ)
    (αχ : Set.powersetCard (Fin 3) 1 → ℝ)
    [LinearOrder (FirstLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2)
      (Fin 3 → ZMod (L * (M * K'))))]
    [LinearOrder (ActivityLeg (L * L ^ k * (M * K')) (L * L ^ k * M) (Fin 2 ⊕ Fin 2))]
    [LinearOrder ((Fin 3 → ZMod (L * (M * K'))) × (Fin 2 ⊕ Fin 2))]
    (ν' : ℝ) (𝒳 : Finset (Finset (Fin 3 → ZMod (L * K')))) (p₀ : ℝ) [Fact (0 < p₀)] (wW : ℝ)
    (wl : FirstLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2)
      (Fin 3 → ZMod (L * (M * K'))) ×ₗ Fin 2 → ℝ)
    [Fact (∀ j, 0 < wl j)]
    [Fact (∀ g, 0 < Sum.elim (fun _ ↦ wW) wl
      (ofLex g : (((Fin 3 → ZMod (L * (M * K'))) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2) ⊕ _))]
    (τf : (CubicalCell (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) 1 → ℂ) →ₗ[ℂ]
      ((Fin 3 → ZMod (L ^ k * (L * (M * K')))) × SignedPerm (Fin 3) → ℂ))
    (τc : (CubicalCell (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) 1 → ℂ) →ₗ[ℂ]
      ((Fin 3 → ZMod (L * (M * K'))) → ℂ))
    (𝒴 Λp : Finset (Finset (Fin 3 → ZMod (L * K'))))
    {dom₁ : Set (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ)}
    (ν : ℝ) (σ : Finset (Fin 3 → ZMod (L * K')) → ChamberSite (L ^ k * (L * (M * K'))) → ℂ)
    (Ed : Finset (Fin 3 → ZMod (L * K')) →
      (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ) → ℂ)
    (E : Finset (Fin 3 → ZMod (L * K')) → dom₁ →
      ExteriorAlgebra ℂ (ActivityLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2) ×ₗ
        Fin 2 → ℂ))
    (E' : Finset (Fin 3 → ZMod (L * K')) → dom₁ →
      ExteriorAlgebra ℂ (ActivityLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2) ×ₗ
        Fin 2 → ℂ)) (mₖ mₖ' : ℂ)
    {wt : ActivityLeg (L * L ^ k * (M * K')) (L * L ^ k * M) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 → ℝ}
    (hwt : 0 ≤ wt) (κ : ℝ) (d : Finset (Fin 3 → ZMod K') → ℝ)
    (dom' : Set (LatticeLink (Fin 3 → ZMod (L * L ^ k * (M * K'))) (Fin 3) → ℂ)) :
    haveI : DecidablePred fun S : Finset (ActivityLeg (L ^ k * (L * (M * K'))) (L ^ k * M)
        (Fin 2 ⊕ Fin 2) ×ₗ Fin 2) ↦ S.card = 2 ∧ ∀ g ∈ S, (ofLex g).1.isRight = false :=
      fun _ ↦ @instDecidableAnd _ _ inferInstance Finset.decidableDforallFinset
    activityNorm wt κ d dom' (fun Y A ↦
      stepActivity (fun x : ChamberSite (L ^ k * (L * (M * K'))) ↦
            cubeIndex (L ^ k * M) (L * K') x.1)
          (fun a ↦ toLex (Sum.inl a, 0)) (fun a ↦ toLex (Sum.inl a, 1))
          (fun S : Finset (ActivityLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2) ×ₗ
            Fin 2) ↦ S.card = 2 ∧ ∀ g ∈ S, (ofLex g).1.isRight = false)
          (connectedPolymers (L * K')) (fun X ↦ X.image (torusCoarse L K'))
          (chamberLegScaling (show L ^ k * (L * (M * K')) = L * L ^ k * (M * K') by ring)
            (show L ^ k * M ≤ L * L ^ k * M by
              rw [mul_assoc]; exact Nat.le_mul_of_pos_left _ (NeZero.pos L)) (L : ℝ) α)
          (connectionScale L (L ^ k) (M * K')) (smallPolymers (L * K') L) ν σ
          (fun X ζ ↦ chamberChainImg (show L ^ k * M * (L * K') = L ^ k * (L * (M * K')) by ring)
            (L ^ k) q α σ X ζ) Ed
          (fun X ζ ↦ chamberActivityLogarithm w ρ L α bE M k K' m₀ q αχ ν' 𝒳 p₀ wW wl τf τc 𝒴 Λp
            mₖ (restrictFamily Set.univ (fun X
                (ζ : (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ) ×
                  (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ)) ↦
              extendFamily dom₁ E X ζ.1)) X ζ)
          (fun X
              (ζ : (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ) ×
                (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ)) ↦
            extendFamily dom₁ E X ζ.1) Y (A, 0) -
      stepActivity (fun x : ChamberSite (L ^ k * (L * (M * K'))) ↦
            cubeIndex (L ^ k * M) (L * K') x.1)
          (fun a ↦ toLex (Sum.inl a, 0)) (fun a ↦ toLex (Sum.inl a, 1))
          (fun S : Finset (ActivityLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2) ×ₗ
            Fin 2) ↦ S.card = 2 ∧ ∀ g ∈ S, (ofLex g).1.isRight = false)
          (connectedPolymers (L * K')) (fun X ↦ X.image (torusCoarse L K'))
          (chamberLegScaling (show L ^ k * (L * (M * K')) = L * L ^ k * (M * K') by ring)
            (show L ^ k * M ≤ L * L ^ k * M by
              rw [mul_assoc]; exact Nat.le_mul_of_pos_left _ (NeZero.pos L)) (L : ℝ) α)
          (connectionScale L (L ^ k) (M * K')) (smallPolymers (L * K') L) ν σ
          (fun X ζ ↦ chamberChainImg (show L ^ k * M * (L * K') = L ^ k * (L * (M * K')) by ring)
            (L ^ k) q α σ X ζ) Ed
          (fun X ζ ↦ chamberActivityLogarithm w ρ L α bE M k K' m₀ q αχ ν' 𝒳 p₀ wW wl τf τc 𝒴 Λp
            mₖ' (restrictFamily Set.univ (fun X
                (ζ : (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ) ×
                  (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ)) ↦
              extendFamily dom₁ E' X ζ.1)) X ζ)
          (fun X
              (ζ : (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ) ×
                (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ)) ↦
            extendFamily dom₁ E' X ζ.1) Y (A, 0)) ≤
      activityNorm wt κ d dom' (fun Y A ↦
        chamberContraction (rfl : M * K' = M * K') q α ν σ (connectedPolymers (L * K'))
            (fun X
                (ζ : (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ) ×
                  (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ)) ↦
              extendFamily dom₁ (E - E') X ζ.1) Y (A, 0)) +
      activityNorm wt κ d dom' (fun Y A ↦
        chamberSingleScaledCorrection w ρ L α bE M k K' m₀ q αχ ν' 𝒳 p₀ wW wl τf τc 𝒴 Λp
            (connectedPolymers (L * K')) mₖ E Y A -
        chamberSingleScaledCorrection w ρ L α bE M k K' m₀ q αχ ν' 𝒳 p₀ wW wl τf τc 𝒴 Λp
            (connectedPolymers (L * K')) mₖ' E' Y A) := by
  refine le_trans (le_of_eq ?_) (activityNorm_add_le hwt _ _)
  congr 1
  funext Y A
  exact stepActivity_extendFamily_fst_apply_zero_sub L k M K' w ρ α bE m₀ q αχ ν' 𝒳 p₀ wW wl
    τf τc 𝒴 Λp ν σ Ed E E' mₖ mₖ' Y A

end OneConnection

end AbelianGauge
