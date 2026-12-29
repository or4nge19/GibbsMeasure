/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberLevelZeroStepLegs
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberEvaluationLegs

/-!
# The two contour evaluations of the level-zero finite activity

QED3.tex 31a47c5, proof of thm:rgnl-current-step at `k = 0`: the evaluated contours of lane C9's
level-zero finite activity `levelZeroFiniteActivity` (l.11559–11579 at `k = 0`: `G₁ = 𝒱_0`,
`G₂ = G₃ = 0`, `G₄ = 0`, the local terms `I(X) = -[X = □] m' ⟨ψ̄, ψ⟩_□` at site measure `1/48`)
under the level-zero evaluations `ev = secondEvaluation Φ₀ Φ 0 0 (evalMatrix 1 δ_B)
(evalMatrix 1 δ_{-B})` (no unit labels at level zero, `H_0 = 1`): the first contour
(eq:rgnl-first-contour-evaluation l.12780–12787 at `k = 0`) and the polynomial contours
("The evaluated polynomial contours `G_4, G_5` give `I_k^x(Ψ^f) - I_k^x(Ψ^c)`", l.12802–12806).
NEW statements; the `k ≥ 1` twins are lane C9's
`exists_chargeCeiling_secondEvaluation_sum_weakenedFirstFamily_zero_chamberStep` and
`secondEvaluation_sum_map_inr_localInteraction_chamber`.

* `AbelianGauge.map_comp_pairMap_sum_localInteraction_levelZero`: the evaluated local terms sum
  to `Φ_* gaussianForm (48⁻¹ m' · 1)`, the mass form `-m' ⟨Φ Ψ̄, Φ Ψ⟩^ch`.
* `AbelianGauge.secondEvaluation_sum_map_inr_localInteraction_levelZero`: the same for the
  level-zero evaluation of the local terms carried to the second localization by `inr`; at
  `Φ = σ` minus `Φ = inr ∘ σ^c` it is the mass difference `-m' (⟨Ψ̄^f, Ψ^f⟩^ch - ⟨Ψ̄^c, Ψ^c⟩^ch)`
  of `V_0^x` (`map_gaussianForm_levelZeroFluctuation_eq_add_chamberStepInteraction`).
* `AbelianGauge.secondEvaluation_sum_map_inr_levelZeroFirstFamily`: the level-zero evaluation of
  the first families `G₁(1, X)` (single cubes) summed over polymers containing every single cube
  is `Φ_* gaussianForm (48⁻¹ (D_{B + Z(1)} - D_B))`.

NOT STATED here (weaker than the print, said first): `h𝒴₀` itself, `ev ∑_Y F_0(Y) = V_0^x`
(the two component restrictions of the localizations and the shift identity
`ev ∘ shift 1 = ev_1` for `levelZeroFluctuationField` against the substitution of the block
integration are not compiled), `hFb₀` at the step data and the level-zero log identity.

## References

* QED3.tex 31a47c5: l.11559–11579, l.12761–12812.
-/

@[expose] public section

noncomputable section

open Finset Matrix ExteriorAlgebra

namespace AbelianGauge

open LatticeGauge LatticeGauge.Abelian AffineSignedPerm Extraction

section LevelZeroContours

variable {T : ℕ} [NeZero T] {sc : ℕ}

/-- **The evaluated local terms of the level-zero finite activity** (QED3.tex 31a47c5
l.12802–12806 at `k = 0`, the polynomial contours, with the local terms
`I(X) = -[X = □] m' ⟨ψ̄, ψ⟩_□` of l.11563–11579 at `k = 0`, site measure `1/48`): on polymers
containing every single cube, the local terms (no activity) evaluated by
`Φ ∘ pairMap (evalMatrix 1 δ) (evalMatrix 1 δ̄)` sum to `Φ_* gaussianForm (48⁻¹ m' · 1)`, the mass
form `-m' ⟨Φ Ψ̄, Φ Ψ⟩^ch`, for every insertion `Φ` and all Hölder quotients `δ`, `δ̄`. -/
theorem map_comp_pairMap_sum_localInteraction_levelZero
    [LinearOrder (ChamberSite T × (Fin 2 ⊕ Fin 2))]
    [LinearOrder (ActivityLeg T sc (Fin 2 ⊕ Fin 2))] {E : Type*} [AddCommGroup E] [Module ℂ E]
    (Φ : ((ChamberSite T × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2 → ℂ) →ₗ[ℂ] E)
    (δ δb : Matrix (HolderPair T sc × (Fin 2 ⊕ Fin 2)) (ChamberSite T × (Fin 2 ⊕ Fin 2)) ℂ)
    {C : Type*} [Finite C] [DecidableEq C] (cube : ChamberSite T → C)
    {Pol : Finset (Finset C)} (hPol : ∀ c, {c} ∈ Pol) (m' : ℂ) :
    ExteriorAlgebra.map (Φ ∘ₗ pairMap
        (evalMatrix (1 : Matrix (ChamberSite T × (Fin 2 ⊕ Fin 2)) _ ℂ) δ) (evalMatrix 1 δb))
        (∑ X ∈ Pol, localInteraction cube
          (fun a ↦ (toLex (Sum.inl a, 0) : ActivityLeg T sc (Fin 2 ⊕ Fin 2) ×ₗ Fin 2))
          (fun a ↦ toLex (Sum.inl a, 1)) (1 / 48) m' 0 X) =
      ExteriorAlgebra.map Φ (gaussianForm (((48 : ℂ)⁻¹ * m') • 1)) := by
  have := Fintype.ofFinite C
  rw [sum_localInteraction hPol]
  simp only [Pi.zero_apply, Finset.sum_const_zero, add_zero]
  rw [← ExteriorAlgebra.map_comp_map, AlgHom.comp_apply,
    map_pairMap_evalMatrix_neg_smul_diagBilin, transpose_one, Matrix.one_mul]
  congr 3
  push_cast
  ring

/-- **The level-zero evaluation of the local terms** (QED3.tex 31a47c5 l.12761–12770 and
l.12802–12806 at `k = 0`): at the level-zero readings (no unit labels: `U = Ū = 0`; old legs
`evalMatrix 1 δ`, `evalMatrix 1 δ̄`), `secondEvaluation Φ₀ Φ` of the local terms of
`levelZeroFiniteActivity` carried to the second localization by `inr` is
`Φ_* gaussianForm (48⁻¹ m' · 1)`; the unit insertion `Φ₀` does not enter. With `Φ = σ` (`ev_1`)
and `Φ = inr ∘ σ^c` (`ev`), `ev_1 ∑ I - ev ∑ I` is the mass difference of `V_0^x`. -/
theorem secondEvaluation_sum_map_inr_localInteraction_levelZero
    [LinearOrder (ChamberSite T × (Fin 2 ⊕ Fin 2))]
    [LinearOrder (ActivityLeg T sc (Fin 2 ⊕ Fin 2))] {E : Type*} [AddCommGroup E] [Module ℂ E]
    (Φ₀ Φ : ((ChamberSite T × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2 → ℂ) →ₗ[ℂ]
      ((ChamberSite T × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2 → ℂ) × E)
    (δ δb : Matrix (HolderPair T sc × (Fin 2 ⊕ Fin 2)) (ChamberSite T × (Fin 2 ⊕ Fin 2)) ℂ)
    {C : Type*} [Finite C] [DecidableEq C] (cube : ChamberSite T → C)
    {Pol : Finset (Finset C)} (hPol : ∀ c, {c} ∈ Pol) (m' : ℂ) :
    secondEvaluation Φ₀ Φ 0 0
        (evalMatrix (1 : Matrix (ChamberSite T × (Fin 2 ⊕ Fin 2)) _ ℂ) δ) (evalMatrix 1 δb)
        (∑ X ∈ Pol, ExteriorAlgebra.map (LinearMap.inr ℂ
          ((ChamberSite T × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2 → ℂ) _)
          (localInteraction cube
            (fun a ↦ (toLex (Sum.inl a, 0) : ActivityLeg T sc (Fin 2 ⊕ Fin 2) ×ₗ Fin 2))
            (fun a ↦ toLex (Sum.inl a, 1)) (1 / 48) m' 0 X)) =
      ExteriorAlgebra.map Φ (gaussianForm (((48 : ℂ)⁻¹ * m') • 1)) := by
  rw [← map_sum, secondEvaluation_map_inr, pairMap_zero_zero, LinearMap.comp_zero, zero_add,
    map_comp_pairMap_sum_localInteraction_levelZero Φ δ δb cube hPol m']

/-- **The level-zero evaluation of the first families** (QED3.tex 31a47c5 l.12780–12787 at
`k = 0`, "At zero the explicit first vertex gives this same identity with the chamber pairing",
with `G₁(s, □) = 𝒱_0(Z(s'), □)` on single cubes, `G₂ = G₃ = 0`, l.11559–11561): for `T ≥ 3`,
`s_c ≥ 1`, polymers containing every single cube and every photon field `Z(s')`, the level-zero
evaluation (`U = Ū = 0`; old legs `evalMatrix 1 δ_{α,±B}`, the Hölder quotients of
`levelZeroFluctuationField`) of the first families of lane C9's `levelZeroFirstFamily` at the
parameters `1`, carried by `inr`, sums to `Φ_* gaussianForm (48⁻¹ (D_{B + Z(1)} - D_B))`. -/
theorem secondEvaluation_sum_map_inr_levelZeroFirstFamily (hT : 3 ≤ T) (hsc : 1 ≤ sc)
    (ρ q α : ℝ) {K K' : ℕ} [NeZero K] [NeZero K'] [LinearOrder (ChamberSite T × (Fin 2 ⊕ Fin 2))]
    [LinearOrder (ActivityLeg T sc (Fin 2 ⊕ Fin 2))] {E : Type*} [AddCommGroup E] [Module ℂ E]
    (Φ₀ Φ : ((ChamberSite T × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2 → ℂ) →ₗ[ℂ]
      ((ChamberSite T × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2 → ℂ) × E)
    (B : LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℂ)
    (Zf : ((Fin 3 → ZMod K) ⊕ (Fin 3 → ZMod K') → ℂ) → LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℂ)
    {Pol : Finset (Finset (Fin 3 → ZMod K))} (hPol : ∀ c, {c} ∈ Pol) :
    secondEvaluation Φ₀ Φ 0 0
        (evalMatrix (1 : Matrix (ChamberSite T × (Fin 2 ⊕ Fin 2)) _ ℂ)
          (Matrix.holderQuotient (s := Fin 2 ⊕ Fin 2) (fun y : HolderPair T sc ↦ y.1.1)
            (fun y ↦ y.1.2) (fun y ↦ (max (ZMod.torusSupDist y.1.1.1 y.1.2.1 : ℝ) 1) ^ α)
            (fun y ↦ pairTransport q B y.1.1.1 y.1.2.1)))
        (evalMatrix 1 (Matrix.holderQuotient (s := Fin 2 ⊕ Fin 2)
          (fun y : HolderPair T sc ↦ y.1.1) (fun y ↦ y.1.2)
          (fun y ↦ (max (ZMod.torusSupDist y.1.1.1 y.1.2.1 : ℝ) 1) ^ α)
          (fun y ↦ pairTransport q (-B) y.1.1.1 y.1.2.1)))
        (∑ X ∈ Pol, ExteriorAlgebra.map (LinearMap.inr ℂ
          ((ChamberSite T × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2 → ℂ) _)
          (levelZeroFirstFamily (sc := sc) chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
            (ZMod.torusCast T) q Zf 0 X 1)) =
      ExteriorAlgebra.map Φ (gaussianForm ((48 : ℂ)⁻¹ •
        (∑ i, bondDifferenceC (n := 2) (ZMod.torusCast T) chamberGamma
          ![6, 6 * √2, 6 * √2, 6] ρ (linkPhaseC q (B + Zf 1)) i -
        ∑ i, bondDifferenceC (n := 2) (ZMod.torusCast T) chamberGamma
          ![6, 6 * √2, 6 * √2, 6] ρ (linkPhaseC q B) i))) := by
  classical
  have hfil : Pol.filter (fun X ↦ X.card = 1) =
      univ.image fun c : Fin 3 → ZMod K ↦ ({c} : Finset (Fin 3 → ZMod K)) := by
    ext X
    simp only [mem_filter, mem_image, mem_univ, true_and, card_eq_one]
    constructor
    · rintro ⟨-, c, rfl⟩
      exact ⟨c, rfl⟩
    · rintro ⟨c, rfl⟩
      exact ⟨hPol c, c, rfl⟩
  rw [← map_sum, secondEvaluation_map_inr, pairMap_zero_zero, LinearMap.comp_zero, zero_add,
    ← sum_map_comp_pairMap_firstVertex_levelZero_eq_map_gaussianForm hT hsc ρ q α (Φ := Φ) B
      (Zf 1) (fun x : ChamberSite T ↦ cubeIndex sc K x.1), map_sum]
  simp only [levelZeroFirstFamily, Matrix.cons_val_zero, apply_ite, map_zero]
  rw [← Finset.sum_filter, hfil,
    Finset.sum_image fun c _ c' _ h ↦ Finset.singleton_injective h]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  simp only [Finset.mem_singleton, one_div]
  rfl

end LevelZeroContours

end AbelianGauge
