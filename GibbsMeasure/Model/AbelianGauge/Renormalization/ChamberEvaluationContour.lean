/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberEvaluationSums
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberStepPrimitivePolymers
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberStepPhotonDomain

/-!
# The Dirac part of the first contour evaluation at the step

Route step B2 of thm:rgnl-current-step, the first contour (QED3.tex 31a47c5 l.12773–12784: "On the
first contours `𝒞_r f = f(1) - f(0)`. For `G_1`, summing `M_k(X, ·)` over `X` gives the Dirac
difference `-⟨Ψ̄, (D_k(B + Z) - D_k(B)) Ψ⟩_1`", the first term of eq:rgnl-first-contour-evaluation,
with B1(3) `∑_X M_k(X, B) = b_k - D_k(B)` on the polymers `𝒫_k`, l.12748–12751).

* `AbelianGauge.pairMap_fromCols_comp_extendByZero_inl`,
  `AbelianGauge.secondEvaluation_map_inr_extendByZero_inl`: an element of the unit labels is
  evaluated by its unit insertion (the unit readings `fromCols 1 X`, the old-leg readings
  `fromCols 0 R`).
* `AbelianGauge.gaussianForm_fromBlocks_zero`: the Gaussian form of a matrix on the unit labels,
  read on the generators of the first localization, is the extension by zero of its Gaussian form.
* `AbelianGauge.secondEvaluation_sum_map_inr_gaussianForm_sub_eq`: if the local primitives sum to
  `C - D₀` and `C - D₁`, the evaluated contour differences of the Dirac family sum to the unit
  insertion of the Gaussian form of `D₁ - D₀`.
* `AbelianGauge.exists_chargeCeiling_secondEvaluation_sum_weakenedFirstFamily_zero_chamberStep`:
  the Dirac part at the step, in the frame of the step, at every box point:
  `ev_f ∑_{X ∈ 𝒫_k} G₁(1, X) = Φ'(-⟨Ψ̄, (D_k(B(ζ)) - D_k(𝒯 + A_χ)) Ψ⟩)`, a THEOREM (B1(3) at
  both connections, `exists_chargeCeiling_sum_connectedPolymers_weakenedDiracPrimitive_chamberStep`,
  and `𝒵(1, ζ) = Sq_k ζ`, `chamberPhotonField_chamberBlockFluctuation_eq_weakenedBasisFluctuation`).
  At `Φ = Ψ^c` the insertion `Φ'` is the substitution σ (ζ-free) of the ζ-assembly: the Dirac term
  of B2's left side `map σ (val (V ζ) + gaussianForm (D(B ζ) - D(𝒯 + A_χ)))`.
* `AbelianGauge.weakenedFirstFamily_chamber_zero`, `AbelianGauge.chamberStep_sumPremises_zero`:
  the premises `hE`, `hy`, `h𝒴` of
  `exists_chargeCeiling_secondEvaluation_sum_chamberFiniteActivity_chamberStep` hold at zero photon
  field and zero activities (witness; the frame data with `A' ≠ 0`:
  `secondEvaluation_comp_fluctuationShift_chamberStep_data_ne`).
-/

@[expose] public section

noncomputable section

open Finset Matrix ExteriorAlgebra

namespace AbelianGauge

open LatticeGauge LatticeGauge.Abelian AffineSignedPerm Extraction Localization

section Generic

variable {G A E : Type*} [Fintype G] [DecidableEq G] [Fintype A] [AddCommGroup E] [Module ℂ E]

omit [Fintype G] [DecidableEq G] in
/-- **The extension by zero from the first summand meets only the first column block**:
`pairMap (fromCols P X) (fromCols Pb Xb) ∘ₗ ext_{inl} = pairMap P Pb`. -/
theorem pairMap_fromCols_comp_extendByZero_inl {C : Type*} [Fintype C] (P Pb : Matrix G C ℂ)
    (X Xb : Matrix G A ℂ) :
    pairMap (fromCols P X) (fromCols Pb Xb) ∘ₗ
        Function.ExtendByZero.linearMap ℂ ℂ (lexMap (Sum.inl : C → C ⊕ A)) = pairMap P Pb := by
  have hl : ∀ (v : C ×ₗ Fin 2 → ℂ) (b : C) (c : Fin 2),
      Function.ExtendByZero.linearMap ℂ ℂ (lexMap (Sum.inl : C → C ⊕ A)) v
        (toLex (Sum.inl b, c)) = v (toLex (b, c)) := fun v b c ↦ by
    rw [Function.ExtendByZero.linearMap_apply]
    exact (lexMap_injective Sum.inl_injective).extend_apply v 0 (toLex (b, c))
  have hr : ∀ (v : C ×ₗ Fin 2 → ℂ) (a : A) (c : Fin 2),
      Function.ExtendByZero.linearMap ℂ ℂ (lexMap (Sum.inl : C → C ⊕ A)) v
        (toLex (Sum.inr a, c)) = 0 := fun v a c ↦ by
    have hne : ¬∃ q, lexMap (Sum.inl : C → C ⊕ A) q = toLex (Sum.inr a, c) := by
      rintro ⟨q, hq⟩
      have h' := congrArg (fun z ↦ (ofLex z).1) hq
      simp [lexMap] at h'
    rw [Function.ExtendByZero.linearMap_apply]
    exact (Function.extend_apply' _ _ _ hne).trans rfl
  refine LinearMap.ext fun v ↦ funext fun q ↦ ?_
  obtain ⟨⟨k, c⟩, rfl⟩ := toLex.surjective q
  have h2 : c = 0 ∨ c = 1 := by fin_cases c <;> simp
  rcases h2 with rfl | rfl
  · simp only [LinearMap.comp_apply, pairMap_apply_toLex_zero, Fintype.sum_sum_type,
      fromCols_apply_inl, fromCols_apply_inr, hl, hr, mul_zero, sum_const_zero, add_zero]
  · simp only [LinearMap.comp_apply, pairMap_apply_toLex_one, Fintype.sum_sum_type,
      fromCols_apply_inl, fromCols_apply_inr, hl, hr, mul_zero, sum_const_zero, add_zero]

/-- **The evaluation of an element of the unit labels** (QED3.tex 31a47c5 l.12764–12765: `ev_f`
"additionally send[s] `Ψ, Ψ̄` to `Ψ^f, Ψ̄^f`"): for the unit readings `fromCols 1 X` and the
old-leg readings `fromCols 0 R`, an element `y` of the unit labels, carried to the second
localization by the extension by zero along `Sum.inl` and by `inr`, is evaluated by its unit
insertion `Φ₀`. -/
theorem secondEvaluation_map_inr_extendByZero_inl
    (Φ₀ Φ : (G ×ₗ Fin 2 → ℂ) →ₗ[ℂ] (G ×ₗ Fin 2 → ℂ) × E) (X Xb R Rb : Matrix G A ℂ)
    (y : ExteriorAlgebra ℂ (G ×ₗ Fin 2 → ℂ)) :
    secondEvaluation Φ₀ Φ (fromCols 1 X) (fromCols 1 Xb) (fromCols 0 R) (fromCols 0 Rb)
        (ExteriorAlgebra.map (LinearMap.inr ℂ (G ×ₗ Fin 2 → ℂ) _)
          (ExteriorAlgebra.map
            (Function.ExtendByZero.linearMap ℂ ℂ (lexMap (Sum.inl : G → G ⊕ A))) y)) =
      ExteriorAlgebra.map Φ₀ y := by
  rw [secondEvaluation_map_inr, ← AlgHom.comp_apply, ExteriorAlgebra.map_comp_map,
    LinearMap.add_comp, LinearMap.comp_assoc, LinearMap.comp_assoc,
    pairMap_fromCols_comp_extendByZero_inl, pairMap_fromCols_comp_extendByZero_inl,
    pairMap_one_one, pairMap_zero_zero, LinearMap.comp_zero, add_zero, LinearMap.comp_id]

variable [LinearOrder G] [LinearOrder (G ⊕ A)]

omit [DecidableEq G] in
/-- **The Gaussian form of a matrix on the unit labels**, read on the generators `G ⊕ A` of the
first localization (`fromBlocks D 0 0 0`), is the extension by zero along `Sum.inl` of the
Gaussian form of `D`. -/
theorem gaussianForm_fromBlocks_zero (D : Matrix G G ℂ) :
    gaussianForm (fromBlocks D 0 0 0 : Matrix (G ⊕ A) (G ⊕ A) ℂ) =
      ExteriorAlgebra.map (Function.ExtendByZero.linearMap ℂ ℂ (lexMap (Sum.inl : G → G ⊕ A)))
        (gaussianForm D) := by
  refine (map_extendByZero_gaussianForm Sum.inl_injective D _ (fun a b ↦ rfl)
    fun a' b' h ↦ ?_).symm
  rcases a' with a | a <;> rcases b' with b | b <;> simp at h ⊢

/-- **The Dirac part of the evaluated first contour** (QED3.tex 31a47c5 l.12773–12784 with
`sum_gaussianForm_sub_gaussianForm_eq`): if the local primitives sum to `C - D₀` and `C - D₁`
(`∑_X M_k(X, B) = b_k - D_k(B)` at both connections), the contour differences
`G₁(1, X) = ⟨Ψ̄, M₀ X Ψ⟩ - ⟨Ψ̄, M₁ X Ψ⟩` on the unit labels, carried to the second localization
and evaluated with the unit insertion `Φ₀`, sum to `Φ₀ (gaussianForm (D₁ - D₀))`. -/
theorem secondEvaluation_sum_map_inr_gaussianForm_sub_eq {β : Type*} (𝒳 : Finset β)
    (Φ₀ Φ : (G ×ₗ Fin 2 → ℂ) →ₗ[ℂ] (G ×ₗ Fin 2 → ℂ) × E) (X Xb R Rb : Matrix G A ℂ)
    (M₀ M₁ : β → Matrix G G ℂ) {C D₀ D₁ : Matrix G G ℂ} (h₀ : ∑ x ∈ 𝒳, M₀ x = C - D₀)
    (h₁ : ∑ x ∈ 𝒳, M₁ x = C - D₁) :
    secondEvaluation Φ₀ Φ (fromCols 1 X) (fromCols 1 Xb) (fromCols 0 R) (fromCols 0 Rb)
        (∑ x ∈ 𝒳, ExteriorAlgebra.map (LinearMap.inr ℂ (G ×ₗ Fin 2 → ℂ) _)
          (gaussianForm (fromBlocks (M₀ x) 0 0 0 : Matrix (G ⊕ A) (G ⊕ A) ℂ) -
            gaussianForm (fromBlocks (M₁ x) 0 0 0 : Matrix (G ⊕ A) (G ⊕ A) ℂ))) =
      ExteriorAlgebra.map Φ₀ (gaussianForm (D₁ - D₀)) := by
  have hsub : gaussianForm D₁ - gaussianForm D₀ = gaussianForm (D₁ - D₀) := by
    rw [sub_eq_add_neg, sub_eq_add_neg, gaussianForm_add, ← neg_one_smul ℂ D₀,
      gaussianForm_smul, neg_one_smul]
  simp only [gaussianForm_fromBlocks_zero, ← map_sub]
  rw [← map_sum, ← map_sum, secondEvaluation_map_inr_extendByZero_inl,
    sum_gaussianForm_sub_gaussianForm_eq 𝒳 M₀ M₁ h₀ h₁, hsub]

end Generic

section Step

open Classical in
/-- **The Dirac part of the first contour at the step, a theorem** (route step B2 of
thm:rgnl-current-step, QED3.tex 31a47c5 l.12773–12784: "For `G_1`, summing `M_k(X, ·)` over `X`
gives the Dirac difference `-⟨Ψ̄, (D_k(B + Z) - D_k(B)) Ψ⟩_1`", with B1(3) on `𝒫_k`,
l.12748–12751, and `𝒵(1) = Sq_k ζ`, l.6258–6260). For `ρ > 0`, odd `L` with
`L^{3/4} ≥ 8/3`, `0 < ε ≤ 1/200`, `0 ≤ α < 1` and the block basis there are a charge ceiling
`ē₀ > 0` and a cube threshold `M₀` such that for every charge `0 < q ≤ ē₀`, level `k ≥ 1`, side
`M ≥ 9` (`L ∣ M`, `M/L` odd, `4 L < M`, `M ≥ M₀`), `K' ≥ 13`, `A' ∈ Dom_{k+1}`, `𝒞' ∈ 𝔛_{k+1}`
at the charge `L^{1/2} q`, printed mass `μ = L^k m₀ ∈ [0, 1]`, character `α_χ`, the background
`B = 𝒯 + A_χ`, the pair `ζ = (𝒜, 𝒞) = connectionScale L (L^k) (M K') (H_{k+1}^ph A', 𝒞')`, a box
point `z` (radius `p₀ ≤ q^{-ε/4}`) with the connection `B(z) = 𝒜 + Sq_k z + 𝒞 + A_χ` and every
insertion `Φ`: the Dirac families `G₁(1, X)` of the chain (the connection pair `(𝒜 + A_χ, 𝒞)`,
the photon field `𝒵(·; z)`), summed over the polymers `𝒫_k` and evaluated by
`ev_f = secondEvaluation Φ' Φ'` (`Φ' = inl ∘ pairMap (K_B⁻ᵀ 1) 1 + Φ`), are
`Φ'(-⟨Ψ̄, (D_k(B(z)) - D_k(B)) Ψ⟩)`. The activities `E`, `y` of the families do not enter `G₁`. At
`Φ = Ψ^c` the insertion `Φ'` is the substitution σ (ζ-free) of the ζ-assembly; `ev_f` sends the
unit labels to `Ψ^f` as printed (l.12764–12765), so no value outside the print enters. -/
theorem exists_chargeCeiling_secondEvaluation_sum_weakenedFirstFamily_zero_chamberStep {ρ : ℝ}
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
        (E : Finset (Fin 3 → ZMod (L * K')) →
          (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ) ×
          (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ) →
          ExteriorAlgebra ℂ
            (FirstLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2)
            (Fin 3 → ZMod (L * (M * K'))) ×ₗ Fin 2 → ℂ))
        (y : Finset (Fin 3 → ZMod (L * K')) → ExteriorAlgebra ℂ
          (FirstLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2)
          (Fin 3 → ZMod (L * (M * K'))) ×ₗ Fin 2 → ℂ))
        (E' : Type*) [AddCommGroup E'] [Module ℂ E']
          (Φ : (((Fin 3 → ZMod (L * (M * K'))) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2 → ℂ) →ₗ[ℂ]
          (((Fin 3 → ZMod (L * (M * K'))) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2 → ℂ) × E'),
      secondEvaluation (LinearMap.inl ℂ _ E' ∘ₗ pairMap ((ChamberDirac.terminalFineMaps
            (coarseOperatorC (ZMod.torusCast (L ^ k * (L * (M * K')))) chamberGamma
              ![6, 6 * √2, 6 * √2, 6] ρ
              (fun x ↦ torusBlockIndex (L ^ k) (L * (M * K')) (siteCast rfl x))
              ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μ (linkPhaseC q B)
              (chamberSitePhase L k q B))
            (blockAverageUnits (s := Fin 2 ⊕ Fin 2) (torusBlockIndex L (M * K'))
              (chamberBlockPhase L k (M * K') q B))
            (blockLiftUnits (s := Fin 2 ⊕ Fin 2) (torusBlockIndex L (M * K'))
              (chamberBlockPhase L k (M * K') q B)) (1 / (L : ℝ)))⁻¹ᵀ * 1) 1 + Φ)
                (LinearMap.inl ℂ _ E' ∘ₗ pairMap ((ChamberDirac.terminalFineMaps
            (coarseOperatorC (ZMod.torusCast (L ^ k * (L * (M * K')))) chamberGamma
              ![6, 6 * √2, 6 * √2, 6] ρ
              (fun x ↦ torusBlockIndex (L ^ k) (L * (M * K')) (siteCast rfl x))
              ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μ (linkPhaseC q B)
              (chamberSitePhase L k q B))
            (blockAverageUnits (s := Fin 2 ⊕ Fin 2) (torusBlockIndex L (M * K'))
              (chamberBlockPhase L k (M * K') q B))
            (blockLiftUnits (s := Fin 2 ⊕ Fin 2) (torusBlockIndex L (M * K'))
              (chamberBlockPhase L k (M * K') q B)) (1 / (L : ℝ)))⁻¹ᵀ * 1) 1 + Φ) (fromCols 1 0)
                (fromCols 1 0)
          (fromCols 0 (evalMatrix (meanFieldC (ZMod.torusCast (L ^ k * (L * (M * K')))) chamberGamma
            ![6, 6 * √2, 6 * √2, 6] ρ
              (fun x ↦ torusBlockIndex (L ^ k) (L * (M * K')) (siteCast rfl x))
            ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μ (linkPhaseC q B)
            (chamberSitePhase L k q B)) (chamberPairQuotient L k (L ^ k * M) q α B)))
          (fromCols 0
            (evalMatrix (barMeanFieldC (ZMod.torusCast (L ^ k * (L * (M * K')))) chamberGamma
            ![6, 6 * √2, 6 * √2, 6] ρ
              (fun x ↦ torusBlockIndex (L ^ k) (L * (M * K')) (siteCast rfl x))
            ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μ (linkPhaseC q B)
            (chamberSitePhase L k q B)) (chamberPairQuotient L k (L ^ k * M) q α (-B))))
        (∑ X ∈ connectedPolymers (L * K'), ExteriorAlgebra.map
          (LinearMap.inr ℂ (((Fin 3 → ZMod (L * (M * K'))) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2 → ℂ) _)
          (weakenedFirstFamily chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
            (ZMod.torusCast (L ^ k * (L * (M * K')))) L (torusBlockIndex (L ^ k) (L * (M * K'))) m₀
              chamberGammaFive
                (nestedPhaseMap (ZMod.torusCast (L ^ k * (L * (M * K')))) L k ZMod.torusLift)
              (torusBlockIndex L (M * K'))
              (expPhaseC q
                (coarseTransportMap (ZMod.torusCast (L ^ k * (L * (M * K')))) L k (L * (M * K')))) q
              (1 / ((L ^ k : ℕ) : ℝ)) (blockPenaltyCoeff L k) α (L ^ k)
            (Complex.I • chamberGamma 1) (-(Complex.I • chamberGamma 1))
              (weakenedBasisFluctuation (L ^ k) L M (L * K') M K' k bE z)
            (ζ.1 + chamberSeamField (L ^ k * (L * (M * K'))) αχ) ζ.2 E y 0 X 1)) =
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
            (chamberSitePhase L k q B))) := by
  obtain ⟨ē₀, hē₀, M₀, H⟩ :=
    exists_chargeCeiling_sum_connectedPolymers_weakenedDiracPrimitive_chamberStep hρ L hL hL38 hε
      hε' hα0 hα1 bE
  refine ⟨ē₀, hē₀, M₀, fun q hq hqē M k K' _ _ hk hM hK' hLM hodd h4L hM₀ A' hA' C' hC' μ m₀ hμ
    hμ0 hμ1 αχ B hB ζ hζ p₀ hp₀ z hz Bz hBz _ _ E y E' _ _ Φ ↦ ?_⟩
  have hBg : ζ.1 + chamberSeamField (L ^ k * (L * (M * K'))) αχ + ζ.2 = B := by
    rw [hζ, hB]
    exact connectionScale_add_chamberSeamField_add_connectionScale L k (M * K') _ _ A' C' αχ
  have h2 : 2 ≤ L ^ k * M := le_trans (by omega) (Nat.le_mul_of_pos_left M
    (pow_pos (Nat.pos_of_ne_zero (NeZero.ne L)) k))
  have hK : 2 ≤ L * K' := le_trans (by omega) (Nat.le_mul_of_pos_left K'
    (Nat.pos_of_ne_zero (NeZero.ne L)))
  have hZ : ζ.1 + chamberSeamField (L ^ k * (L * (M * K'))) αχ + ζ.2 +
      (weakenedBasisFluctuation (L ^ k) L M (L * K') M K' k bE z)
        (fun i ↦ (1 : ((Fin 3 → ZMod (L * K')) ⊕ (Fin 3 → ZMod K')) ⊕
        (Fin 3 → ZMod (L * K')) → ℂ) (Sum.inl i)) = Bz := by
    have e1 : (fun i ↦ (1 : ((Fin 3 → ZMod (L * K')) ⊕ (Fin 3 → ZMod K')) ⊕
        (Fin 3 → ZMod (L * K')) → ℂ) (Sum.inl i)) = 1 := rfl
    rw [e1, hBg, hBz, hB, chamberPhotonField_chamberBlockFluctuation_eq_weakenedBasisFluctuation L
      (M * K') k bE hL M K' (by ring) h2 hK z]
    abel
  have h₀ := H q hq hqē M k K' hk hM hK' hLM hodd h4L hM₀ A' hA' C' hC' μ m₀ hμ hμ0 hμ1 αχ B
    (Or.inr hB)
  have h₁ := H q hq hqē M k K' hk hM hK' hLM hodd h4L hM₀ A' hA' C' hC' μ m₀ hμ hμ0 hμ1 αχ Bz
    (Or.inl ⟨p₀, hp₀, z, hz, hBz⟩)
  rw [← hBg] at h₀
  rw [← hZ] at h₁
  simp only [weakenedFirstFamily, Matrix.cons_val_zero]
  rw [← hBg, ← hZ]
  exact secondEvaluation_sum_map_inr_gaussianForm_sub_eq _ _ _ _ _ _ _ _ _ h₀ h₁

end Step

section Witness

variable (L k M K' : ℕ) [NeZero L] [NeZero M] [NeZero K']

/-- **The first families vanish at zero photon field and zero activities**: at `Z = 0`, `𝓔 = 0`,
`y = 0` the contour differences `G₁ = ⟨Ψ̄, M(X, B) Ψ⟩ - ⟨Ψ̄, M(X, B + 0) Ψ⟩`,
`G₂ = 𝓔(… + J^# Ψ) - 𝓔`, `G₃ = y(… + J^# Ψ) - y` are zero at every parameter. -/
theorem weakenedFirstFamily_chamber_zero
    [LinearOrder
      (FirstLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2)
      (Fin 3 → ZMod (L * (M * K'))))] (ρ m₀ q α : ℝ)
      (A Cc : LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ) (i : Fin 3)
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
        (Complex.I • chamberGamma 1) (-(Complex.I • chamberGamma 1))
          (fun _ ↦ 0 : ((Fin 3 → ZMod (L * K')) ⊕ (Fin 3 → ZMod K') → ℂ) → LatticeLink
          (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ) A Cc
        (0 : Finset (Fin 3 → ZMod (L * K')) →
          (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ) ×
          (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ) → ExteriorAlgebra ℂ
          (FirstLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2)
          (Fin 3 → ZMod (L * (M * K'))) ×ₗ Fin 2 → ℂ))
          (0 : Finset (Fin 3 → ZMod (L * K')) → ExteriorAlgebra ℂ
          (FirstLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2)
          (Fin 3 → ZMod (L * (M * K'))) ×ₗ Fin 2 → ℂ)) i X σ = 0 := by
  fin_cases i <;> simp [weakenedFirstFamily]

/-- **The premises of the evaluated localization sums are satisfiable at every datum of the step**
(witness of the premises `hE`, `hy`, `h𝒴` of
`exists_chargeCeiling_secondEvaluation_sum_chamberFiniteActivity_chamberStep`, whose frame data are
witnessed with `A' ≠ 0` by `secondEvaluation_comp_fluctuationShift_chamberStep_data_ne`): at zero
photon field and zero activities the leg conditions hold and every interpolated first family
vanishes, in particular those reaching a disconnected set. -/
theorem chamberStep_sumPremises_zero
  [LinearOrder
  (FirstLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2) (Fin 3 → ZMod (L * (M * K'))))]
  (ρ m₀ q α : ℝ) (A Cc : LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ) :
    (∀ X ζ,
      (0 : Finset (Fin 3 → ZMod (L * K')) →
      (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ) → ExteriorAlgebra ℂ
      (FirstLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2) (Fin 3 → ZMod (L * (M * K')))
      ×ₗ Fin 2 → ℂ)) X ζ ∈ supportAlg ℂ
      (Sum.inr '' {ξ | IsActivityLeg (ZMod.torusCast (L ^ k * (L * (M * K'))))
      (L ^ k * M) (L * K') X ξ})) ∧
    (∀ X,
      (0 : Finset (Fin 3 → ZMod (L * K')) → ExteriorAlgebra ℂ
      (FirstLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2) (Fin 3 → ZMod (L * (M * K')))
      ×ₗ Fin 2 → ℂ)) X ∈ supportAlg ℂ
      (Sum.inr '' {ξ | IsActivityLeg (ZMod.torusCast (L ^ k * (L * (M * K'))))
      (L ^ k * M) (L * K') X ξ})) ∧
    ∀ (i : Fin 3) (X : Finset (Fin 3 → ZMod (L * K')))
      (P₀ P : Finset (((Fin 3 → ZMod (L * K')) ⊕ (Fin 3 → ZMod K')) ⊕ (Fin 3 → ZMod (L * K')))),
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
          (fun _ ↦ 0 : ((Fin 3 → ZMod (L * K')) ⊕ (Fin 3 → ZMod K') → ℂ) → LatticeLink
          (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ) A Cc
        (0 : Finset (Fin 3 → ZMod (L * K')) →
          (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ) ×
          (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ) → ExteriorAlgebra ℂ
          (FirstLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2)
          (Fin 3 → ZMod (L * (M * K'))) ×ₗ Fin 2 → ℂ))
          (0 : Finset (Fin 3 → ZMod (L * K')) → ExteriorAlgebra ℂ
          (FirstLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2)
          (Fin 3 → ZMod (L * (M * K'))) ×ₗ Fin 2 → ℂ)) i X) = 0 := by
  refine ⟨fun X ζ ↦ zero_mem _, fun X ↦ zero_mem _, fun i X P₀ P ↦ ?_⟩
  have h : weakenedFirstFamily chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
    (ZMod.torusCast (L ^ k * (L * (M * K')))) L (torusBlockIndex (L ^ k) (L * (M * K'))) m₀
        chamberGammaFive
          (nestedPhaseMap (ZMod.torusCast (L ^ k * (L * (M * K')))) L k ZMod.torusLift)
        (torusBlockIndex L (M * K'))
        (expPhaseC q
          (coarseTransportMap (ZMod.torusCast (L ^ k * (L * (M * K')))) L k (L * (M * K')))) q
        (1 / ((L ^ k : ℕ) : ℝ)) (blockPenaltyCoeff L k) α (L ^ k)
        (Complex.I • chamberGamma 1) (-(Complex.I • chamberGamma 1))
          (fun _ ↦ 0 : ((Fin 3 → ZMod (L * K')) ⊕ (Fin 3 → ZMod K') → ℂ) → LatticeLink
          (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ) A Cc
        (0 : Finset (Fin 3 → ZMod (L * K')) →
          (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ) ×
          (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ) → ExteriorAlgebra ℂ
          (FirstLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2)
          (Fin 3 → ZMod (L * (M * K'))) ×ₗ Fin 2 → ℂ))
          (0 : Finset (Fin 3 → ZMod (L * K')) → ExteriorAlgebra ℂ
          (FirstLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2)
          (Fin 3 → ZMod (L * (M * K'))) ×ₗ Fin 2 → ℂ)) i X = fun _ ↦ 0 :=
    funext fun σ ↦ weakenedFirstFamily_chamber_zero L k M K' ρ m₀ q α A Cc i X σ
  rw [h]
  simp [interpolate, mixedFwdDiff]

end Witness

end AbelianGauge
