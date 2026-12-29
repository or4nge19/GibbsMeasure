/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberEvaluationContour

/-!
# The evaluated local interaction terms at the step

Route step B2 of thm:rgnl-current-step, the polynomial contours (QED3.tex 31a47c5 l.12801–12805:
"The evaluated polynomial contours `G_4, G_5` give `I_k^x[m', 𝓔^r](A, 𝒞; Ψ^f) -
I_k^x[m', 𝓔^r](A, 𝒞; Ψ^c)`"): the two last terms of the evaluated localization sums
(`exists_chargeCeiling_secondEvaluation_sum_chamberFiniteActivity_chamberStep`) are the
interaction of the step `I_k^x[m', 𝓔^r](𝒜, 𝒞; ·)` (`chamberStepInteraction`,
eq:rg-step-interaction-action l.10636–10639) at the remainder `𝓔^r` of the extraction, inserted
at `Φ'` and at `Φ`.

* `AbelianGauge.map_extendByZero_remainderFamily_chamber`: the bridge between the two readings of
  the remainder of the extraction — on the activity legs (lane C9-B's A1, `ExIn`'s
  `stepActivity`) and on the generators of the first localization (the chain,
  `chamberActivityLogarithm`): the extension by zero along `Sum.inr` carries the first to the
  second (`map_remainder_of_single`).
* `AbelianGauge.map_extendByZero_localInteraction_chamber`: the same bridge for the local
  interaction terms `I(X) = 𝓔(X) - [X = □] m ⟨ψ̄, ψ⟩_□` (`map_diagBilin_of_single`).
* `AbelianGauge.secondEvaluation_sum_map_inr_localInteraction_chamber`: for every pair of
  insertions `(Φ₀, Φ)`, `secondEvaluation Φ₀ Φ` of `∑_{X ∈ 𝒫_k} I(X)` (the chain's local terms at
  the pair `(𝒜 + A_χ, 𝒞)`, mass `m'`, site weight `η_k³/48`) is `Φ (I_k^x[m', 𝓔^r](𝒜, 𝒞))`, the
  interaction of the step at `B = 𝒜 + 𝒞 + A_χ` inserted at `Φ`. No premise: the identity is
  algebraic, and the unit insertion `Φ₀` does not enter (the terms have no unit labels). At
  `(Φ₀, Φ) = (Ψ^c, Ψ^f)` and `(Ψ^c, Ψ^c)` these are the print's `I(A, 𝒞; Ψ^f)` and `I(A, 𝒞; Ψ^c)`
  (label L5 of `secondEvaluation`).
-/

@[expose] public section

noncomputable section

open Finset Matrix ExteriorAlgebra

namespace AbelianGauge

open LatticeGauge LatticeGauge.Abelian AffineSignedPerm Extraction Localization

section Interaction

variable (L k M K' : ℕ) [NeZero L] [NeZero M] [NeZero K']
  [LinearOrder
    (FirstLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2) (Fin 3 → ZMod (L * (M * K'))))]
    [LinearOrder (ActivityLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2))]

/-- **The two readings of the remainder of the extraction agree** (the FirstLeg/ActivityLeg bridge
of lane C9-B's A1, `map_remainder_of_single`): the remainder `𝓔^r` of the extraction of the
extension of `𝓔` on the activity legs, extended by zero along `Sum.inr` to the generators of the
first localization, is the remainder of the extraction of the extended `𝓔` there (same cubes,
small polymers, site weight and lift signs). -/
theorem map_extendByZero_remainderFamily_chamber (ν : ℝ) {D : Type*} [Zero D] {dom : Set D}
    (𝓔 : Finset (Fin 3 → ZMod (L * K')) → dom → ExteriorAlgebra ℂ
      (ActivityLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 → ℂ))
    (X : Finset (Fin 3 → ZMod (L * K'))) (ζ : D) :
    ExteriorAlgebra.map
      (Function.ExtendByZero.linearMap ℂ ℂ
      (lexMap
      (Sum.inr : ActivityLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2) → FirstLeg
      (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2) (Fin 3 → ZMod (L * (M * K'))))))
      ((remainderFamily
      (fun x : ChamberSite (L ^ k * (L * (M * K'))) ↦ cubeIndex (L ^ k * M) (L * K') x.1)
      (fun a : ChamberSite (L ^ k * (L * (M * K'))) × (Fin 2 ⊕ Fin 2) ↦
      (toLex (Sum.inl a, 0) : ActivityLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2) ×ₗ
      Fin 2))
      (fun a : ChamberSite (L ^ k * (L * (M * K'))) × (Fin 2 ⊕ Fin 2) ↦
      (toLex (Sum.inl a, 1) : ActivityLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2) ×ₗ
      Fin 2)) (smallPolymers (L * K') L) ν (polymerLiftSign (L ^ k * M) (L * K')) 0
      (extendFamily _ 𝓔)) X ζ) =
      remainderFamily
        (fun x : ChamberSite (L ^ k * (L * (M * K'))) ↦ cubeIndex (L ^ k * M) (L * K') x.1)
        (ordinaryGen (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2)
        (Fin 3 → ZMod (L * (M * K'))) 0)
        (ordinaryGen (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2)
        (Fin 3 → ZMod (L * (M * K'))) 1) (smallPolymers (L * K') L) ν
        (polymerLiftSign (L ^ k * M) (L * K')) 0
        (fun X ζ ↦ ExteriorAlgebra.map
          (Function.ExtendByZero.linearMap ℂ ℂ
          (lexMap
          (Sum.inr : ActivityLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2) → FirstLeg
          (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2) (Fin 3 → ZMod (L * (M * K'))))))
          (extendFamily _ 𝓔 X ζ)) X ζ := by
  have hdisj : ∀ a b,
    (fun a : ChamberSite (L ^ k * (L * (M * K'))) × (Fin 2 ⊕ Fin 2) ↦
    (toLex (Sum.inl a, 1) : ActivityLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2) ×ₗ Fin
    2)) a ≠
    (fun a : ChamberSite (L ^ k * (L * (M * K'))) × (Fin 2 ⊕ Fin 2) ↦
    (toLex (Sum.inl a, 0) : ActivityLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2) ×ₗ Fin
    2)) b := fun a b h ↦ by
    have h' := congrArg (fun z ↦ (ofLex z).2) h
    simp at h'
  simp only [remainderFamily]
  exact map_remainder_of_single (c := fun _ ↦ 1) (lexMap_injective Sum.inr_injective)
    (fun i ↦ by rw [extendByZero_single (lexMap_injective Sum.inr_injective), one_smul])
    (Set.bijOn_id _) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) hdisj (fun _ _ _ _ ↦ mul_one 1) Iff.rfl ν
    (fun _ _ _ _ _ _ ↦ by simp) rfl _

/-- **The two readings of the local interaction terms agree**: the extension by zero along
`Sum.inr` carries `I(X) = F(X) - [X = □] m ⟨ψ̄, ψ⟩_□` on the activity legs to the same term on the
generators of the first localization (`map_diagBilin_of_single`). -/
theorem map_extendByZero_localInteraction_chamber (ν : ℝ) (m : ℂ)
    (F : Finset (Fin 3 → ZMod (L * K')) → ExteriorAlgebra ℂ
      (ActivityLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 → ℂ))
    (X : Finset (Fin 3 → ZMod (L * K'))) :
    ExteriorAlgebra.map
      (Function.ExtendByZero.linearMap ℂ ℂ
      (lexMap
      (Sum.inr : ActivityLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2) → FirstLeg
      (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2) (Fin 3 → ZMod (L * (M * K'))))))
      (localInteraction
      (fun x : ChamberSite (L ^ k * (L * (M * K'))) ↦ cubeIndex (L ^ k * M) (L * K') x.1)
      (fun a : ChamberSite (L ^ k * (L * (M * K'))) × (Fin 2 ⊕ Fin 2) ↦
      (toLex (Sum.inl a, 0) : ActivityLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2) ×ₗ
      Fin 2))
      (fun a : ChamberSite (L ^ k * (L * (M * K'))) × (Fin 2 ⊕ Fin 2) ↦
      (toLex (Sum.inl a, 1) : ActivityLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2) ×ₗ
      Fin 2)) ν m F X) =
      localInteraction
        (fun x : ChamberSite (L ^ k * (L * (M * K'))) ↦ cubeIndex (L ^ k * M) (L * K') x.1)
        (ordinaryGen (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2)
        (Fin 3 → ZMod (L * (M * K'))) 0)
        (ordinaryGen (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2)
        (Fin 3 → ZMod (L * (M * K'))) 1) ν m
        (fun X ↦ ExteriorAlgebra.map
        (Function.ExtendByZero.linearMap ℂ ℂ
        (lexMap
        (Sum.inr : ActivityLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2) → FirstLeg
        (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2) (Fin 3 → ZMod (L * (M * K'))))))
        (F X)) X := by
  simp only
    [localInteraction, map_sub, apply_ite
    (ExteriorAlgebra.map
    (Function.ExtendByZero.linearMap ℂ ℂ
    (lexMap
    (Sum.inr : ActivityLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2) → FirstLeg
    (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2) (Fin 3 → ZMod (L * (M * K'))))))),
    map_smul,
    map_zero]
  rw [map_diagBilin_of_single (c := fun _ ↦ 1)
    (ψ' := ordinaryGen (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2)
      (Fin 3 → ZMod (L * (M * K'))) 0)
    (ψb' := ordinaryGen (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2)
      (Fin 3 → ZMod (L * (M * K'))) 1)
    (fun i ↦ by rw [extendByZero_single (lexMap_injective Sum.inr_injective), one_smul])
    (Set.bijOn_id _) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ _ _ ↦ mul_one 1)]

/-- **The evaluated local interaction terms are the interaction of the step** (QED3.tex 31a47c5
l.12801–12805 with eq:rg-step-interaction-action l.10636–10639; the last two terms of the
evaluated localization sums): at the connections `𝒜`, `𝒞` with `B = 𝒜 + 𝒞 + A_χ` (lane C9-B's
order), for the chain's local terms `I(X)` at the pair `(𝒜 + A_χ, 𝒞)` (the remainder `𝓔^r` of
the extension of `𝓔` read on the generators of the first localization, the mass `m'`, the site
weight `ν = η_k³/48`; `chamberActivityLogarithm`), the readings `fromCols 1 0` and
`R = fromCols 0 (evalMatrix H_k(B) δ_k(B))`, `R̄` at `-B`, and any insertions `Φ₀`, `Φ`:
`secondEvaluation Φ₀ Φ … ∑_{X ∈ 𝒫_k} I(X) = Φ (I_k^x[m', 𝓔^r](𝒜, 𝒞))`, the interaction of the
step (`chamberStepInteraction`, at the remainder of lane C9-B's A1 on the activity legs) inserted
at `Φ`. No premise; the unit insertion `Φ₀` does not enter. -/
theorem secondEvaluation_sum_map_inr_localInteraction_chamber
    (ρ μ q α : ℝ) (αχ : Set.powersetCard (Fin 3) 1 → ℝ) (m' : ℂ)
    {dom : Set
      ((LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ))}
    (𝓔 : Finset (Fin 3 → ZMod (L * K')) → dom → ExteriorAlgebra ℂ
      (ActivityLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 → ℂ))
    (𝒜 𝒞 B : LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ)
      (hB : B = 𝒜 + 𝒞 + chamberSeamField (L ^ k * (L * (M * K'))) αχ)
    {E' : Type*} [AddCommGroup E'] [Module ℂ E']
      (Φ₀ Φ : (((Fin 3 → ZMod (L * (M * K'))) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2 → ℂ) →ₗ[ℂ]
      (((Fin 3 → ZMod (L * (M * K'))) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2 → ℂ) × E') :
    secondEvaluation Φ₀ Φ (fromCols 1 0) (fromCols 1 0)
          (fromCols 0
            (evalMatrix (meanFieldC (n := 2) (ZMod.torusCast (L ^ k * (L * (M * K')))) chamberGamma
            ![6, 6 * √2, 6 * √2, 6] ρ
              (fun x ↦ torusBlockIndex (L ^ k) (L * (M * K')) (siteCast rfl x))
            ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μ (linkPhaseC q B)
            (chamberSitePhase L k q B)) (chamberPairQuotient L k (L ^ k * M) q α B)))
          (fromCols 0
            (evalMatrix
            (barMeanFieldC (n := 2) (ZMod.torusCast (L ^ k * (L * (M * K')))) chamberGamma
            ![6, 6 * √2, 6 * √2, 6] ρ
              (fun x ↦ torusBlockIndex (L ^ k) (L * (M * K')) (siteCast rfl x))
            ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μ (linkPhaseC q B)
            (chamberSitePhase L k q B)) (chamberPairQuotient L k (L ^ k * M) q α (-B))))
        (∑ X ∈ connectedPolymers (L * K'), ExteriorAlgebra.map
          (LinearMap.inr ℂ (((Fin 3 → ZMod (L * (M * K'))) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2 → ℂ) _)
          (localInteraction
            (fun x : ChamberSite (L ^ k * (L * (M * K'))) ↦ cubeIndex (L ^ k * M) (L * K') x.1)
            (ordinaryGen (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2)
            (Fin 3 → ZMod (L * (M * K'))) 0)
            (ordinaryGen (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2)
            (Fin 3 → ZMod (L * (M * K'))) 1) (((L ^ k : ℕ) : ℝ)⁻¹ ^ 3 / 48) m'
            (fun X ↦
              (fun X ζ ↦ remainderFamily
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
            (extendFamily _ 𝓔 X ζ)) X (ζ.1 - chamberSeamField (L ^ k * (L * (M * K'))) αχ, ζ.2)) X
            (𝒜 + chamberSeamField (L ^ k * (L * (M * K'))) αχ, 𝒞)) X)) =
      ExteriorAlgebra.map Φ
        (chamberStepInteraction ρ μ L k (L * (M * K')) (L ^ k * M) rfl
        (fun x : ChamberSite (L ^ k * (L * (M * K'))) ↦ cubeIndex (L ^ k * M) (L * K') x.1)
        q α αχ m' (connectedPolymers (L * K'))
          (remainderFamily
          (fun x : ChamberSite (L ^ k * (L * (M * K'))) ↦ cubeIndex (L ^ k * M) (L * K') x.1)
          (fun a : ChamberSite (L ^ k * (L * (M * K'))) × (Fin 2 ⊕ Fin 2) ↦
          (toLex (Sum.inl a, 0) : ActivityLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2)
          ×ₗ Fin 2))
          (fun a : ChamberSite (L ^ k * (L * (M * K'))) × (Fin 2 ⊕ Fin 2) ↦
          (toLex (Sum.inl a, 1) : ActivityLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2)
          ×ₗ Fin 2)) (smallPolymers (L * K') L) (((L ^ k : ℕ) : ℝ)⁻¹ ^ 3 / 48)
          (polymerLiftSign (L ^ k * M) (L * K')) 0 (extendFamily _ 𝓔)) 𝒜 𝒞) := by
  subst hB
  have hPol : ∀ c, ({c} : Finset (Fin 3 → ZMod (L * K'))) ∈ connectedPolymers (L * K') :=
    fun c ↦ singleton_mem_connectedPolymers c
  have hI : ∀ X, localInteraction
    (fun x : ChamberSite (L ^ k * (L * (M * K'))) ↦ cubeIndex (L ^ k * M) (L * K') x.1)
    (ordinaryGen (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2) (Fin 3 → ZMod (L * (M * K')))
    0) (ordinaryGen (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2)
    (Fin 3 → ZMod (L * (M * K'))) 1) (((L ^ k : ℕ) : ℝ)⁻¹ ^ 3 / 48) m'
      (fun X ↦
        (fun X ζ ↦ remainderFamily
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
            (extendFamily _ 𝓔 X ζ)) X (ζ.1 - chamberSeamField (L ^ k * (L * (M * K'))) αχ, ζ.2)) X
            (𝒜 + chamberSeamField (L ^ k * (L * (M * K'))) αχ, 𝒞)) X =
      ExteriorAlgebra.map
        (Function.ExtendByZero.linearMap ℂ ℂ
        (lexMap
        (Sum.inr : ActivityLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2) → FirstLeg
        (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2) (Fin 3 → ZMod (L * (M * K'))))))
        (localInteraction
          (fun x : ChamberSite (L ^ k * (L * (M * K'))) ↦ cubeIndex (L ^ k * M) (L * K') x.1)
          (fun a : ChamberSite (L ^ k * (L * (M * K'))) × (Fin 2 ⊕ Fin 2) ↦
          (toLex (Sum.inl a, 0) : ActivityLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2)
          ×ₗ Fin 2))
          (fun a : ChamberSite (L ^ k * (L * (M * K'))) × (Fin 2 ⊕ Fin 2) ↦
          (toLex (Sum.inl a, 1) : ActivityLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2)
          ×ₗ Fin 2)) (((L ^ k : ℕ) : ℝ)⁻¹ ^ 3 / 48) m'
          (fun X ↦
            (remainderFamily
            (fun x : ChamberSite (L ^ k * (L * (M * K'))) ↦ cubeIndex (L ^ k * M) (L * K') x.1)
            (fun a : ChamberSite (L ^ k * (L * (M * K'))) × (Fin 2 ⊕ Fin 2) ↦
            (toLex (Sum.inl a, 0) : ActivityLeg (L ^ k * (L * (M * K'))) (L ^ k * M)
            (Fin 2 ⊕ Fin 2) ×ₗ Fin 2))
            (fun a : ChamberSite (L ^ k * (L * (M * K'))) × (Fin 2 ⊕ Fin 2) ↦
            (toLex (Sum.inl a, 1) : ActivityLeg (L ^ k * (L * (M * K'))) (L ^ k * M)
            (Fin 2 ⊕ Fin 2) ×ₗ Fin 2)) (smallPolymers (L * K') L) (((L ^ k : ℕ) : ℝ)⁻¹ ^ 3 / 48)
            (polymerLiftSign (L ^ k * M) (L * K')) 0 (extendFamily _ 𝓔)) X (𝒜, 𝒞)) X) := fun X ↦ by
    simp only [map_extendByZero_localInteraction_chamber, map_extendByZero_remainderFamily_chamber,
      add_sub_cancel_right]
  simp only [hI]
  rw [← map_sum, ← map_sum, secondEvaluation_map_inr_extendByZero_inr,
    sum_localInteraction hPol, ← ExteriorAlgebra.map_comp_map, AlgHom.comp_apply]
  rfl

end Interaction

end AbelianGauge
