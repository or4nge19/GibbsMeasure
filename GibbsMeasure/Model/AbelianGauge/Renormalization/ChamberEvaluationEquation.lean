/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberEvaluationSharp

/-!
# The evaluated finite activities of the step: the equation of route step B2

Route step B2 of thm:rgnl-current-step (QED3.tex 31a47c5 l.12744–12810: "Consequently
`ev ∑_Y F(Y) = V_k^x`", with `V_k^x` of eq:rg-step-fluctuation-exponent l.10734–10740), in the
form of record (review RV106, coordinator ruling 17 item 4): in the algebra of `W ⊕ Ψ'`, at every
box point `z`,
`Φ'(I_k^x[m', 𝓔^r](𝒜 + Sq_k z, 𝒞) - ⟨Ψ̄, (D_k(B(z)) - D_k(𝒯 + A_χ)) Ψ⟩) =
ev ∑_{Y ∈ 𝒫_k} F(Y) + Φ(I_k^x[m', 𝓔^r](𝒜, 𝒞))`.

**This is a REDUCTION on one premise, `h𝒴`**: the component restriction of the first
localization at the chain (the interpolated first families `Gᵢ(·, X)` vanish on every parameter
set `P` whose `Y'(X, P)` is not a polymer) — the first-localization clause of
prop:rgnl-finite-locality (l.11593, proof l.11602–11717). Every other premise is discharged: the
shift and reconstruction identities, the locality of the substitution, the second component
restriction (`exists_chargeCeiling_secondEvaluation_sum_chamberFiniteActivity_chamberStep`), the
leg conditions of the chain's activities from `𝓔 ∈ K_k`
(`remainderFamily_mem_supportAlg_isActivityLeg_of_mem_chamberActivitySpace`,
`localInteraction_zero_mem_supportAlg_isActivityLeg`), the first contour (`G₁`:
`exists_chargeCeiling_secondEvaluation_sum_weakenedFirstFamily_zero_chamberStep`; `G₂`, `G₃`:
`exists_chargeCeiling_secondEvaluation_sum_weakenedFirstFamily_sharp_eq_chamberStep`) and the
polynomial contours (`secondEvaluation_sum_map_inr_localInteraction_chamber`). Route step B2
is NOT named a theorem here.

* `AbelianGauge.map_add_eq_add_of_sum_fin_three`: the assembly (algebra).
* `AbelianGauge.exists_chargeCeiling_secondEvaluation_sum_chamberFiniteActivity_eq_chamberStep`:
  the equation, REDUCTION on `h𝒴` only. It holds for every insertion `Φ`
  (`Φ' = inl ∘ pairMap (K_B⁻ᵀ 1) 1 + Φ`); at `Φ = Ψ^c` (the `inr` summand of the substitution σ
  of the ζ-assembly) `Φ'` is σ and `Φ` is σ'. The value of the evaluation on the unit labels does
  not enter (label L5 of `secondEvaluation`).
* `AbelianGauge.weakenedFirstFamily_chamber_eq_zero_of_forall_eq_zero`,
  `AbelianGauge.weakenedBasisFluctuation_zero`,
  `AbelianGauge.interpolate_weakenedFirstFamily_chamber_center` (witness): at the centre `z = 0` of
  the box the photon field vanishes, every first family vanishes for every activity, and the owed
  premise `h𝒴` holds; the frame data are witnessed with `A' ≠ 0` by
  `secondEvaluation_comp_fluctuationShift_chamberStep_data_ne`, and `0 ∈ K_k`.
-/

@[expose] public section

noncomputable section

open Finset Matrix ExteriorAlgebra

namespace AbelianGauge

open LatticeGauge LatticeGauge.Abelian AffineSignedPerm Extraction Localization

/-- **The assembly of the evaluated localization sums** (algebra of QED3.tex 31a47c5
l.12798–12810): if `x = ev_f (∑_X ∑_{i < 3} g X i) + (u₁ - u₀)`, the first contour gives
`ev_f ∑_X g X 0 = φ a` and `ev_f ∑_X (g X 1 + g X 2) = φ b - φ c`, and `u₁ = φ c`, `u₀ = v₀`,
then `φ (b + a) = x + v₀`. -/
theorem map_add_eq_add_of_sum_fin_three {ι A B D F F' : Type*} [AddCommGroup A] [AddCommGroup B]
    [AddCommGroup D] [FunLike F A B] [AddMonoidHomClass F A B] [FunLike F' D B]
    [AddMonoidHomClass F' D B] (evf : F) (φ : F') (s : Finset ι) (g : ι → Fin 3 → A)
    {x u₁ u₀ v₀ : B} {a b c : D} (hS : x = evf (∑ X ∈ s, ∑ i, g X i) + (u₁ - u₀))
    (h₀ : evf (∑ X ∈ s, g X 0) = φ a) (h₁₂ : evf (∑ X ∈ s, (g X 1 + g X 2)) = φ b - φ c)
    (hu₁ : u₁ = φ c) (hu₀ : u₀ = v₀) : φ (b + a) = x + v₀ := by
  have e : ∑ X ∈ s, ∑ i, g X i = ∑ X ∈ s, g X 0 + ∑ X ∈ s, (g X 1 + g X 2) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun X _ ↦ by rw [Fin.sum_univ_three, add_assoc]
  rw [hS, e, map_add evf, h₀, h₁₂, hu₁, hu₀, map_add φ]
  abel

open Classical in
/-- **The equation of route step B2 at the step, a REDUCTION on `h𝒴`** (QED3.tex 31a47c5
l.12744–12810 with l.10734–10740; the form of record, review RV106, coordinator ruling 17
item 4). For `ρ > 0`, odd `L` with `L^{3/4} ≥ 8/3`, `0 < ε ≤ 1/200`, `0 ≤ α < 1` and the block
basis there are a charge ceiling `ē₀ > 0` and a cube threshold `M₀` such that for every charge
`0 < q ≤ ē₀`, level `k ≥ 1`, side `M ≥ 9` (`L ∣ M`, `M/L` odd, `4 L < M`, `M ≥ M₀`), `K' ≥ 13`,
`A' ∈ Dom_{k+1}`, `𝒞' ∈ 𝔛_{k+1}` at the charge `L^{1/2} q`, printed mass `μ = L^k m₀ ∈ [0, 1]`,
character `α_χ`, the background `B = 𝒯 + A_χ`, the pair `ζ = (𝒜, 𝒞)`, a box point `z` (radius
`p₀ ≤ q^{-ε/4}`) with the connection `B(z) = 𝒜 + Sq_k z + 𝒞 + A_χ`, every `𝓔 ∈ K_k^x` (any
decay `κ`), mass `m'` and insertion `Φ`: the finite activities `F(Y)` of the chain
(`chamberFiniteActivity` at the remainder `𝓔^r` of the extraction, the mass terms, the site weight
`η_k³/48`, the photon field `Z(·; z)` and the pair `(𝒜 + A_χ, 𝒞)`) satisfy, PROVIDED the
component restriction `h𝒴` of their first localization holds,
`Φ'(I_k^x[m', 𝓔^r](𝒜 + Sq_k z, 𝒞) + gaussianForm (D_k(B(z)) - D_k(B))) =
ev ∑_{Y ∈ 𝒫_k} F(Y) + Φ(I_k^x[m', 𝓔^r](𝒜, 𝒞))`, with `ev = secondEvaluation Φ Φ` at the readings
`fromCols 1 0` and `R = fromCols 0 (evalMatrix H_k(B) δ_k(B))`, `R̄` at `-B`
(`gaussianForm D = -⟨Ψ̄, D Ψ⟩`). The owed premise is the first-localization clause of
prop:rgnl-finite-locality (l.11593); it is not proved here. Label L6 (review RV112, coordinator
ruling 30): "REDUCTION on h𝒴; READING / GENERALISATION. QED3.tex 31a47c5 l.12807–12809 with
l.10733–10740: ev Σ_{Y ∈ 𝒫_k} F(Y) = V_k^x in the form of record (ruling 17 item 4), at every box
point z, k ≥ 1: Φ′(I_k^x[m′, 𝓔^r](𝒜 + 𝒵(z), 𝒞) − ⟨Ψ̄, (D_k(𝒯 + 𝒵(z) + A_χ) − D_k(𝒯 + A_χ))Ψ⟩) = ev
Σ_{Y ∈ connectedPolymers (L K′)} F(Y) + Φ(I_k^x[m′, 𝓔^r](𝒜, 𝒞)), ev = secondEvaluation Φ Φ at the
background (label L5), Φ′ = Ψ^f and Φ = Ψ^c at the insertion of the step. REDUCTION: the one owed
premise h𝒴 is the first-localization half of 'The disconnected terms in both localizations vanish'
(prop:rgnl-finite-locality l.11593, proof l.11602–11692) for the chain's G_1, G_2, G_3; it is not
proved; its only compiled instance is the box centre z = 0, where the first families vanish. Route
step B2 is not a theorem. GENERALISATION, not claims of the print: every mass m′ (print: m′ = m +
m(𝓔)), every 𝓔 ∈ K_k^{x,ℂ} of any rate without the ball, every insertion Φ, every real character, μ
= L^k m₀ ∈ [0,1], one ceiling uniform in the level and in M ≥ M₀." -/
theorem exists_chargeCeiling_secondEvaluation_sum_chamberFiniteActivity_eq_chamberStep {ρ : ℝ}
    (hρ : 0 < ρ) (L : ℕ) [NeZero L] (hL : Odd L) (hL38 : (8 / 3 : ℝ) ≤ (L : ℝ) ^ (3 / 4 : ℝ))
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
      ∀ (αχ : Set.powersetCard (Fin 3) 1 → ℝ)
        (B : LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ),
        B = (((L : ℝ) ^ (1 / 2 : ℝ) : ℝ) : ℂ) • chamberPhotonField L (k + 1) (M * K')
              (show L ^ k * (L * (M * K')) = L ^ (k + 1) * (M * K') by ring) A' +
            (connectionScale L (L ^ k) (M * K') (C', 0)).1 + chamberSeamField
              (L ^ k * (L * (M * K'))) αχ →
      ∀ ζ : (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ) ×
        (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ),
        ζ = connectionScale L (L ^ k) (M * K') (chamberPhotonField L (k + 1) (M * K')
          (show L * L ^ k * (M * K') = L ^ (k + 1) * (M * K') by ring) A', C') →
      ∀ p₀ : ℝ, p₀ ≤ q ^ (-ε / 4) →
      ∀ z ∈ Set.univ.pi fun _ : (Fin 3 → ZMod (M * K')) × κb ⊕
          NoncentralFace (Fin 3) L (M * K') ↦ Set.Icc (-p₀) p₀,
      ∀ Bz : LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ,
        Bz = (((L : ℝ) ^ (1 / 2 : ℝ) : ℝ) : ℂ) • chamberPhotonField L (k + 1) (M * K')
              (show L ^ k * (L * (M * K')) = L ^ (k + 1) * (M * K') by ring) A' +
            chamberPhotonField L k (L * (M * K')) rfl
              (chamberBlockFluctuation L (M * K') k bE z) +
            (connectionScale L (L ^ k) (M * K') (C', 0)).1 + chamberSeamField
              (L ^ k * (L * (M * K'))) αχ →
      ∀ [LinearOrder
        (FirstLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2)
        (Fin 3 → ZMod (L * (M * K'))))]
        [LinearOrder ((Fin 3 → ZMod (L * (M * K'))) × (Fin 2 ⊕ Fin 2))]
        [LinearOrder (ActivityLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2))] (κ : ℝ)
        (𝓔 : Finset (Fin 3 → ZMod (L * K')) → connectionDomain (ι := Fin 3) (L ^ k) (L * (M * K'))
          M ((L : ℝ) * M) α
          (connectionThreshold q ε 1) (connectionThreshold q ε 2) (connectionThreshold q ε 3)
          (q ^ (-1 + 2 * ε)) (q ^ (-1 + 3 * ε)) →
          ExteriorAlgebra ℂ
            (ActivityLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 → ℂ)),
        𝓔 ∈ chamberActivitySpace (L ^ k) (L * (M * K')) M (L * K') q ε α κ ((L : ℝ) * M) →
      ∀ (m' : ℂ)
        (E' : Type*) [AddCommGroup E'] [Module ℂ E']
          (Φ : (((Fin 3 → ZMod (L * (M * K'))) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2 → ℂ) →ₗ[ℂ]
          (((Fin 3 → ZMod (L * (M * K'))) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2 → ℂ) × E'),
        (∀ i, ∀ X ∈ connectedPolymers (L * K'),
          ∀ P ⊆ univ \ ({c | Polymer.weakeningCells L c ⊆ X} : Finset _),
          X ∪ P.biUnion (Polymer.weakeningCells L) ∉ connectedPolymers (L * K') →
          interpolate ({c | Polymer.weakeningCells L c ⊆ X} : Finset _) P
            (weakenedFirstFamily chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
              (ZMod.torusCast (L ^ k * (L * (M * K')))) L (torusBlockIndex (L ^ k) (L * (M * K')))
              m₀
              chamberGammaFive
                (nestedPhaseMap (ZMod.torusCast (L ^ k * (L * (M * K')))) L k ZMod.torusLift)
              (torusBlockIndex L (M * K'))
              (expPhaseC q
                (coarseTransportMap (ZMod.torusCast (L ^ k * (L * (M * K')))) L k (L * (M * K')))) q
              (1 / ((L ^ k : ℕ) : ℝ)) (blockPenaltyCoeff L k) α (L ^ k)
              (Complex.I • chamberGamma 1) (-(Complex.I • chamberGamma 1))
                (weakenedBasisFluctuation (L ^ k) L M (L * K') M K' k bE z)
              (ζ.1 + chamberSeamField (L ^ k * (L * (M * K'))) αχ) ζ.2
                (fun X
                (ζ' : (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ) ×
                (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ)) ↦
                remainderFamily
                (fun x : ChamberSite (L ^ k * (L * (M * K'))) ↦ cubeIndex (L ^ k * M) (L * K') x.1)
                (ordinaryGen (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2)
                (Fin 3 → ZMod (L * (M * K'))) 0)
                (ordinaryGen (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2)
                (Fin 3 → ZMod (L * (M * K'))) 1) (smallPolymers (L * K') L)
                (((L ^ k : ℕ) : ℝ)⁻¹ ^ 3 / 48) (polymerLiftSign (L ^ k * M) (L * K')) 0
                (fun X ζ ↦ ExteriorAlgebra.map
                (Function.ExtendByZero.linearMap ℂ ℂ
                (lexMap
                (Sum.inr : ActivityLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2) →
                FirstLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2)
                (Fin 3 → ZMod (L * (M * K')))))) (extendFamily _ 𝓔 X ζ)) X
                (ζ'.1 - chamberSeamField (L ^ k * (L * (M * K'))) αχ, ζ'.2))
                (localInteraction
                (fun x : ChamberSite (L ^ k * (L * (M * K'))) ↦ cubeIndex (L ^ k * M) (L * K') x.1)
                (ordinaryGen (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2)
                (Fin 3 → ZMod (L * (M * K'))) 0)
                (ordinaryGen (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2)
                (Fin 3 → ZMod (L * (M * K'))) 1) (((L ^ k : ℕ) : ℝ)⁻¹ ^ 3 / 48) m' 0) i X) = 0) →
      ExteriorAlgebra.map (LinearMap.inl ℂ _ E' ∘ₗ pairMap ((ChamberDirac.terminalFineMaps
            (coarseOperatorC (ZMod.torusCast (L ^ k * (L * (M * K')))) chamberGamma
              ![6, 6 * √2, 6 * √2, 6] ρ
              (fun x ↦ torusBlockIndex (L ^ k) (L * (M * K')) (siteCast rfl x))
              ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μ (linkPhaseC q B)
              (chamberSitePhase L k q B))
            (blockAverageUnits (s := Fin 2 ⊕ Fin 2) (torusBlockIndex L (M * K'))
              (chamberBlockPhase L k (M * K') q B))
            (blockLiftUnits (s := Fin 2 ⊕ Fin 2) (torusBlockIndex L (M * K'))
              (chamberBlockPhase L k (M * K') q B)) (1 / (L : ℝ)))⁻¹ᵀ * 1) 1 + Φ)
        ((chamberStepInteraction ρ μ L k (L * (M * K')) (L ^ k * M) rfl
          (fun x : ChamberSite (L ^ k * (L * (M * K'))) ↦ cubeIndex (L ^ k * M) (L * K') x.1) q α
          αχ m' (connectedPolymers (L * K'))
          (remainderFamily
          (fun x : ChamberSite (L ^ k * (L * (M * K'))) ↦ cubeIndex (L ^ k * M) (L * K') x.1)
          (fun a : ChamberSite (L ^ k * (L * (M * K'))) × (Fin 2 ⊕ Fin 2) ↦
          (toLex (Sum.inl a, 0) : ActivityLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2)
          ×ₗ Fin 2))
          (fun a : ChamberSite (L ^ k * (L * (M * K'))) × (Fin 2 ⊕ Fin 2) ↦
          (toLex (Sum.inl a, 1) : ActivityLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2)
          ×ₗ Fin 2)) (smallPolymers (L * K') L) (((L ^ k : ℕ) : ℝ)⁻¹ ^ 3 / 48)
          (polymerLiftSign (L ^ k * M) (L * K')) 0 (extendFamily _ 𝓔))
          (ζ.1 + chamberPhotonField L k (L * (M * K')) rfl
          (chamberBlockFluctuation L (M * K') k bE z)) ζ.2) +
        (gaussianForm
          (coarseOperatorC (ZMod.torusCast (L ^ k * (L * (M * K')))) chamberGamma
          ![6, 6 * √2, 6 * √2, 6] ρ
          (fun x ↦ torusBlockIndex (L ^ k) (L * (M * K')) (siteCast rfl x))
            ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μ (linkPhaseC q Bz)
            (chamberSitePhase L k q Bz) -
          coarseOperatorC (ZMod.torusCast (L ^ k * (L * (M * K')))) chamberGamma
            ![6, 6 * √2, 6 * √2, 6] ρ
            (fun x ↦ torusBlockIndex (L ^ k) (L * (M * K')) (siteCast rfl x))
            ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μ (linkPhaseC q B)
            (chamberSitePhase L k q B)))) =
      secondEvaluation Φ Φ (fromCols 1 0) (fromCols 1 0)
        (fromCols 0
        (evalMatrix
        (meanFieldC (ZMod.torusCast (L ^ k * (L * (M * K')))) chamberGamma ![6, 6 * √2, 6 * √2, 6]
        ρ (fun x ↦ torusBlockIndex (L ^ k) (L * (M * K')) (siteCast rfl x)) ((L ^ k : ℕ) : ℝ)⁻¹
        (blockPenaltyCoeff L k) μ (linkPhaseC q B) (chamberSitePhase L k q B))
        (chamberPairQuotient L k (L ^ k * M) q α B)))
        (fromCols 0
        (evalMatrix
        (barMeanFieldC (ZMod.torusCast (L ^ k * (L * (M * K')))) chamberGamma
        ![6, 6 * √2, 6 * √2, 6] ρ (fun x ↦ torusBlockIndex (L ^ k) (L * (M * K')) (siteCast rfl x))
        ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μ (linkPhaseC q B) (chamberSitePhase L k q B))
        (chamberPairQuotient L k (L ^ k * M) q α (-B))))
        (∑ Y ∈ connectedPolymers (L * K'), chamberFiniteActivity chamberGamma
          ![6, 6 * √2, 6 * √2, 6] ρ (ZMod.torusCast (L ^ k * (L * (M * K'))))
          (torusBlockIndex (L ^ k) (L * (M * K'))) m₀
          chamberGammaFive
            (nestedPhaseMap (ZMod.torusCast (L ^ k * (L * (M * K')))) L k ZMod.torusLift)
          (torusBlockIndex L (M * K'))
          (expPhaseC q
            (coarseTransportMap (ZMod.torusCast (L ^ k * (L * (M * K')))) L k (L * (M * K')))) q
          (1 / ((L ^ k : ℕ) : ℝ)) (blockPenaltyCoeff L k) α (L ^ k) (L : ℝ)⁻¹
          (Complex.I • chamberGamma 1) (-(Complex.I • chamberGamma 1)) (blockPenaltyCoeff L k)
          (((L ^ k : ℕ) : ℝ) * m₀) ((1 / ((L ^ k : ℕ) : ℝ)) ^ α) (((L ^ k : ℕ) : ℝ)⁻¹ ^ 3 / 48) m'
            (fun X
            (ζ' : (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ) ×
            (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ)) ↦ remainderFamily
            (fun x : ChamberSite (L ^ k * (L * (M * K'))) ↦ cubeIndex (L ^ k * M) (L * K') x.1)
            (ordinaryGen (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2)
            (Fin 3 → ZMod (L * (M * K'))) 0)
            (ordinaryGen (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2)
            (Fin 3 → ZMod (L * (M * K'))) 1) (smallPolymers (L * K') L)
            (((L ^ k : ℕ) : ℝ)⁻¹ ^ 3 / 48) (polymerLiftSign (L ^ k * M) (L * K')) 0
            (fun X ζ ↦ ExteriorAlgebra.map
            (Function.ExtendByZero.linearMap ℂ ℂ
            (lexMap
            (Sum.inr : ActivityLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2) → FirstLeg
            (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2) (Fin 3 → ZMod (L * (M * K'))))))
            (extendFamily _ 𝓔 X ζ)) X (ζ'.1 - chamberSeamField (L ^ k * (L * (M * K'))) αχ, ζ'.2))
            (localInteraction
            (fun x : ChamberSite (L ^ k * (L * (M * K'))) ↦ cubeIndex (L ^ k * M) (L * K') x.1)
            (ordinaryGen (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2)
            (Fin 3 → ZMod (L * (M * K'))) 0)
            (ordinaryGen (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2)
            (Fin 3 → ZMod (L * (M * K'))) 1) (((L ^ k : ℕ) : ℝ)⁻¹ ^ 3 / 48) m' 0)
          (connectedPolymers (L * K')) (weakenedBasisFluctuation (L ^ k) L M (L * K') M K' k bE z)
            (ζ.1 + chamberSeamField (L ^ k * (L * (M * K'))) αχ, ζ.2)
            Y) +
        ExteriorAlgebra.map Φ
          (chamberStepInteraction ρ μ L k (L * (M * K')) (L ^ k * M) rfl
          (fun x : ChamberSite (L ^ k * (L * (M * K'))) ↦ cubeIndex (L ^ k * M) (L * K') x.1) q α
          αχ m' (connectedPolymers (L * K'))
          (remainderFamily
          (fun x : ChamberSite (L ^ k * (L * (M * K'))) ↦ cubeIndex (L ^ k * M) (L * K') x.1)
          (fun a : ChamberSite (L ^ k * (L * (M * K'))) × (Fin 2 ⊕ Fin 2) ↦
          (toLex (Sum.inl a, 0) : ActivityLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2)
          ×ₗ Fin 2))
          (fun a : ChamberSite (L ^ k * (L * (M * K'))) × (Fin 2 ⊕ Fin 2) ↦
          (toLex (Sum.inl a, 1) : ActivityLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2)
          ×ₗ Fin 2)) (smallPolymers (L * K') L) (((L ^ k : ℕ) : ℝ)⁻¹ ^ 3 / 48)
          (polymerLiftSign (L ^ k * M) (L * K')) 0 (extendFamily _ 𝓔)) ζ.1 ζ.2) := by
  obtain ⟨ē₁, hē₁, M₁, H₁⟩ :=
    exists_chargeCeiling_secondEvaluation_sum_chamberFiniteActivity_chamberStep hρ L hL hL38 hε
      hε' hα0 hα1 bE
  obtain ⟨ē₂, hē₂, M₂, H₂⟩ :=
    exists_chargeCeiling_secondEvaluation_sum_weakenedFirstFamily_zero_chamberStep hρ L hL hL38 hε
      hε' hα0 hα1 bE
  obtain ⟨ē₃, hē₃, M₃, H₃⟩ :=
    exists_chargeCeiling_secondEvaluation_sum_weakenedFirstFamily_sharp_eq_chamberStep hρ L hL hL38
      hε hε' hα0 hα1 bE
  refine ⟨min ē₁ (min ē₂ ē₃), lt_min hē₁ (lt_min hē₂ hē₃), max M₁ (max M₂ M₃), fun q hq hqē M k K'
    _ _ hk hM hK' hLM hodd h4L hM₀ A' hA' C' hC' μ m₀ hμ hμ0 hμ1 αχ B hB ζ hζ p₀ hp₀ z hz Bz hBz _ _
    _ κ 𝓔 h𝓔K m' E' _ _ Φ h𝒴 ↦ ?_⟩
  have hq₁ : q ≤ ē₁ := hqē.trans (min_le_left _ _)
  have hq₂ : q ≤ ē₂ := hqē.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hq₃ : q ≤ ē₃ := hqē.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hM₁ : M₁ ≤ M := (le_max_left _ _).trans hM₀
  have hM₂ : M₂ ≤ M := ((le_max_left _ _).trans (le_max_right _ _)).trans hM₀
  have hM₃ : M₃ ≤ M := ((le_max_right _ _).trans (le_max_right _ _)).trans hM₀
  have hBg : ζ.1 + chamberSeamField (L ^ k * (L * (M * K'))) αχ + ζ.2 = B := by
    rw [hζ, hB]
    exact connectionScale_add_chamberSeamField_add_connectionScale L k (M * K') _ _ A' C' αχ
  have hB' : B = ζ.1 + ζ.2 + chamberSeamField (L ^ k * (L * (M * K'))) αχ := by
    rw [← hBg]
    abel
  have hS := H₁ q hq hq₁ M k K' hk hM hK' hLM hodd h4L hM₁ A' hA' C' hC' μ m₀ hμ hμ0 hμ1 αχ B hB ζ
    hζ (((L ^ k : ℕ) : ℝ)⁻¹ ^ 3 / 48) m'
      (fun X
      (ζ' : (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ)) ↦ remainderFamily
      (fun x : ChamberSite (L ^ k * (L * (M * K'))) ↦ cubeIndex (L ^ k * M) (L * K') x.1)
      (ordinaryGen (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2)
      (Fin 3 → ZMod (L * (M * K'))) 0)
      (ordinaryGen (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2)
      (Fin 3 → ZMod (L * (M * K'))) 1) (smallPolymers (L * K') L) (((L ^ k : ℕ) : ℝ)⁻¹ ^ 3 / 48)
      (polymerLiftSign (L ^ k * M) (L * K')) 0
      (fun X ζ ↦ ExteriorAlgebra.map
      (Function.ExtendByZero.linearMap ℂ ℂ
      (lexMap
      (Sum.inr : ActivityLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2) → FirstLeg
      (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2) (Fin 3 → ZMod (L * (M * K'))))))
      (extendFamily _ 𝓔 X ζ)) X (ζ'.1 - chamberSeamField (L ^ k * (L * (M * K'))) αχ, ζ'.2))
      (localInteraction
      (fun x : ChamberSite (L ^ k * (L * (M * K'))) ↦ cubeIndex (L ^ k * M) (L * K') x.1)
      (ordinaryGen (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2)
      (Fin 3 → ZMod (L * (M * K'))) 0)
      (ordinaryGen (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2)
      (Fin 3 → ZMod (L * (M * K'))) 1) (((L ^ k : ℕ) : ℝ)⁻¹ ^ 3 / 48) m' 0)
      (weakenedBasisFluctuation (L ^ k) L M (L * K') M K' k bE z)
    (fun X ζ' ↦ remainderFamily_mem_supportAlg_isActivityLeg_of_mem_chamberActivitySpace h𝓔K
      (smallPolymers (L * K') L) (((L ^ k : ℕ) : ℝ)⁻¹ ^ 3 / 48)
        (polymerLiftSign (L ^ k * M) (L * K')) X
      (ζ'.1 - chamberSeamField (L ^ k * (L * (M * K'))) αχ, ζ'.2))
    (fun X ↦ localInteraction_zero_mem_supportAlg_isActivityLeg (((L ^ k : ℕ) : ℝ)⁻¹ ^ 3 / 48) m'
      X) E' Φ h𝒴
  have hG₁ := H₂ q hq hq₂ M k K' hk hM hK' hLM hodd h4L hM₂ A' hA' C' hC' μ m₀ hμ hμ0 hμ1 αχ B hB ζ
    hζ p₀ hp₀ z hz Bz hBz
      (fun X
      (ζ' : (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ)) ↦ remainderFamily
      (fun x : ChamberSite (L ^ k * (L * (M * K'))) ↦ cubeIndex (L ^ k * M) (L * K') x.1)
      (ordinaryGen (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2)
      (Fin 3 → ZMod (L * (M * K'))) 0)
      (ordinaryGen (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2)
      (Fin 3 → ZMod (L * (M * K'))) 1) (smallPolymers (L * K') L) (((L ^ k : ℕ) : ℝ)⁻¹ ^ 3 / 48)
      (polymerLiftSign (L ^ k * M) (L * K')) 0
      (fun X ζ ↦ ExteriorAlgebra.map
      (Function.ExtendByZero.linearMap ℂ ℂ
      (lexMap
      (Sum.inr : ActivityLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2) → FirstLeg
      (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2) (Fin 3 → ZMod (L * (M * K'))))))
      (extendFamily _ 𝓔 X ζ)) X (ζ'.1 - chamberSeamField (L ^ k * (L * (M * K'))) αχ, ζ'.2))
      (localInteraction
      (fun x : ChamberSite (L ^ k * (L * (M * K'))) ↦ cubeIndex (L ^ k * M) (L * K') x.1)
      (ordinaryGen (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2)
      (Fin 3 → ZMod (L * (M * K'))) 0)
      (ordinaryGen (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2)
      (Fin 3 → ZMod (L * (M * K'))) 1) (((L ^ k : ℕ) : ℝ)⁻¹ ^ 3 / 48) m' 0) E' Φ
  have hG₂₃ := H₃ q hq hq₃ M k K' hk hM hK' hLM hodd h4L hM₃ A' hA' C' hC' μ m₀ hμ hμ0 hμ1 αχ B hB
    ζ hζ p₀ hp₀ z hz Bz hBz _ 𝓔 m' E'
    (LinearMap.inl ℂ _ E' ∘ₗ pairMap ((ChamberDirac.terminalFineMaps
            (coarseOperatorC (ZMod.torusCast (L ^ k * (L * (M * K')))) chamberGamma
              ![6, 6 * √2, 6 * √2, 6] ρ
              (fun x ↦ torusBlockIndex (L ^ k) (L * (M * K')) (siteCast rfl x))
              ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μ (linkPhaseC q B)
              (chamberSitePhase L k q B))
            (blockAverageUnits (s := Fin 2 ⊕ Fin 2) (torusBlockIndex L (M * K'))
              (chamberBlockPhase L k (M * K') q B))
            (blockLiftUnits (s := Fin 2 ⊕ Fin 2) (torusBlockIndex L (M * K'))
              (chamberBlockPhase L k (M * K') q B)) (1 / (L : ℝ)))⁻¹ᵀ * 1) 1 + Φ)
  exact map_add_eq_add_of_sum_fin_three _ _ _ _ hS hG₁ hG₂₃
    (secondEvaluation_sum_map_inr_localInteraction_chamber L k M K' ρ μ q α αχ m' 𝓔 ζ.1 ζ.2 B hB' Φ
      _)
    (secondEvaluation_sum_map_inr_localInteraction_chamber L k M K' ρ μ q α αχ m' 𝓔 ζ.1 ζ.2 B hB' Φ
      Φ)

section Witness

variable (L k M K' : ℕ) [NeZero L] [NeZero M] [NeZero K']

/-- **The first families vanish where the photon field vanishes**: if `Z(σ') = 0` for every
photon parameter `σ'`, then for every activity `E` and mass term `y` the contour differences
`G₁ = ⟨Ψ̄, M(X, B + Z) Ψ⟩ - ⟨Ψ̄, M(X, B) Ψ⟩`, `G₂ = 𝓔(… + J^# Ψ) - 𝓔`, `G₃ = y(… + J^# Ψ) - y`
are zero at every parameter (`J^# = H^#(B + 0) - H^#(B) = 0`, the shift is the identity). -/
theorem weakenedFirstFamily_chamber_eq_zero_of_forall_eq_zero
    [LinearOrder
      (FirstLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2)
      (Fin 3 → ZMod (L * (M * K'))))] (ρ m₀ q α : ℝ)
    {Zf : ((Fin 3 → ZMod (L * K')) ⊕ (Fin 3 → ZMod K') → ℂ) → LatticeLink
      (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ} (hZ : ∀ σ', Zf σ' = 0)
    (A Cc : LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ)
    (E : Finset (Fin 3 → ZMod (L * K')) →
      (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ) → ExteriorAlgebra ℂ
      (FirstLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2)
      (Fin 3 → ZMod (L * (M * K'))) ×ₗ Fin 2 → ℂ))
    (y : Finset (Fin 3 → ZMod (L * K')) → ExteriorAlgebra ℂ
      (FirstLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2)
      (Fin 3 → ZMod (L * (M * K'))) ×ₗ Fin 2 → ℂ)) (i : Fin 3)
    (X : Finset (Fin 3 → ZMod (L * K')))
    (σ : (((Fin 3 → ZMod (L * K')) ⊕ (Fin 3 → ZMod K')) ⊕ (Fin 3 → ZMod (L * K'))) → ℂ) :
    weakenedFirstFamily chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
      (ZMod.torusCast (L ^ k * (L * (M * K')))) L (torusBlockIndex (L ^ k) (L * (M * K'))) m₀
        chamberGammaFive
          (nestedPhaseMap (ZMod.torusCast (L ^ k * (L * (M * K')))) L k ZMod.torusLift)
        (torusBlockIndex L (M * K'))
        (expPhaseC q
          (coarseTransportMap (ZMod.torusCast (L ^ k * (L * (M * K')))) L k (L * (M * K')))) q
        (1 / ((L ^ k : ℕ) : ℝ)) (blockPenaltyCoeff L k) α (L ^ k)
        (Complex.I • chamberGamma 1) (-(Complex.I • chamberGamma 1)) Zf A Cc E y i X σ = 0 := by
  fin_cases i <;> simp [weakenedFirstFamily, hZ, weakenedSharpShift, barWeakenedSharpShift,
    shiftRows_zero, pairMap_one_one]

/-- **The photon fluctuation vanishes at the centre of the box**: `Z(σ'; 0) = 0`. -/
theorem weakenedBasisFluctuation_zero {κb : Type*} [Fintype κb]
    (bE : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L))
    (σ' : (Fin 3 → ZMod (L * K')) ⊕ (Fin 3 → ZMod K') → ℂ) :
    weakenedBasisFluctuation (L ^ k) L M (L * K') M K' k bE
      (0 : (Fin 3 → ZMod (M * K')) × κb ⊕ NoncentralFace (Fin 3) L (M * K') → ℝ) σ' = 0 := by
  funext l
  simp [weakenedBasisFluctuation, Matrix.mulVec, dotProduct]

/-- **The owed premise `h𝒴` of the equation of route step B2 holds at the centre of the box**
(witness: the premise set of
`exists_chargeCeiling_secondEvaluation_sum_chamberFiniteActivity_eq_chamberStep` is satisfiable at
every datum of the frame, the frame data being witnessed with `A' ≠ 0` by
`secondEvaluation_comp_fluctuationShift_chamberStep_data_ne` and `0 ∈ K_k`): at the box point
`z = 0` the photon field `Z(·; 0)` vanishes, so for every activity and mass term every interpolated
first family vanishes, in particular those reaching a disconnected set. -/
theorem interpolate_weakenedFirstFamily_chamber_center
    [LinearOrder
      (FirstLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2)
      (Fin 3 → ZMod (L * (M * K'))))] (ρ m₀ q α : ℝ) {κb : Type*} [Fintype κb]
    (bE : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L))
    (A Cc : LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ)
    (E : Finset (Fin 3 → ZMod (L * K')) →
      (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ) → ExteriorAlgebra ℂ
      (FirstLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2)
      (Fin 3 → ZMod (L * (M * K'))) ×ₗ Fin 2 → ℂ))
    (y : Finset (Fin 3 → ZMod (L * K')) → ExteriorAlgebra ℂ
      (FirstLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2)
      (Fin 3 → ZMod (L * (M * K'))) ×ₗ Fin 2 → ℂ)) (i : Fin 3)
    (X : Finset (Fin 3 → ZMod (L * K')))
    (P₀ P : Finset (((Fin 3 → ZMod (L * K')) ⊕ (Fin 3 → ZMod K')) ⊕ (Fin 3 → ZMod (L * K')))) :
    interpolate P₀ P
      (weakenedFirstFamily chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
      (ZMod.torusCast (L ^ k * (L * (M * K')))) L (torusBlockIndex (L ^ k) (L * (M * K'))) m₀
        chamberGammaFive
          (nestedPhaseMap (ZMod.torusCast (L ^ k * (L * (M * K')))) L k ZMod.torusLift)
        (torusBlockIndex L (M * K'))
        (expPhaseC q
          (coarseTransportMap (ZMod.torusCast (L ^ k * (L * (M * K')))) L k (L * (M * K')))) q
        (1 / ((L ^ k : ℕ) : ℝ)) (blockPenaltyCoeff L k) α (L ^ k)
        (Complex.I • chamberGamma 1) (-(Complex.I • chamberGamma 1))
        (weakenedBasisFluctuation (L ^ k) L M (L * K') M K' k bE
          (0 : (Fin 3 → ZMod (M * K')) × κb ⊕ NoncentralFace (Fin 3) L (M * K') → ℝ)) A Cc E y i X)
            = 0 := by
  have h : weakenedFirstFamily chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
      (ZMod.torusCast (L ^ k * (L * (M * K')))) L (torusBlockIndex (L ^ k) (L * (M * K'))) m₀
        chamberGammaFive
          (nestedPhaseMap (ZMod.torusCast (L ^ k * (L * (M * K')))) L k ZMod.torusLift)
        (torusBlockIndex L (M * K'))
        (expPhaseC q
          (coarseTransportMap (ZMod.torusCast (L ^ k * (L * (M * K')))) L k (L * (M * K')))) q
        (1 / ((L ^ k : ℕ) : ℝ)) (blockPenaltyCoeff L k) α (L ^ k)
        (Complex.I • chamberGamma 1) (-(Complex.I • chamberGamma 1))
        (weakenedBasisFluctuation (L ^ k) L M (L * K') M K' k bE
          (0 : (Fin 3 → ZMod (M * K')) × κb ⊕ NoncentralFace (Fin 3) L (M * K') → ℝ)) A Cc E y i X
            = fun _ ↦ 0 :=
    funext fun σ ↦ weakenedFirstFamily_chamber_eq_zero_of_forall_eq_zero L k M K' ρ m₀ q α
      (weakenedBasisFluctuation_zero L k M K' bE) A Cc E y i X σ
  rw [h]
  simp [interpolate, mixedFwdDiff]

end Witness

end AbelianGauge
