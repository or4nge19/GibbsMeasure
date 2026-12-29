/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberEvaluationRecovery
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberStepEvaluation

/-!
# The evaluation of the activity legs (the meeting lemma M5)

Route step B2 of thm:rgnl-current-step (QED3.tex 31a47c5 l.12761–12762: "Let `ev` send old
generators to `ψ^{0,#}` and fix `W`"), at the meeting with route step B6c (l.12831–12832:
"Finally `ev = ev' S_L`"). An element `y` of the activity legs (no unit labels: the localized
activities, the local interaction terms and the logarithm `E_k^#` of the print) enters the second
localization by the extension by zero along `Sum.inr` and the inclusion `inr` beside the
fluctuation generators; there the evaluation `secondEvaluation Φ₀ Φ U Ub R Rb` with unit readings
`U = fromCols P 0` and old-leg readings `R = fromCols 0 X` is the exterior map of
`Φ ∘ pairMap X Xb`: the unit insertion `Φ₀` and the unit readings do not enter.

* `AbelianGauge.pairMap_fromCols_comp_extendByZero_inr`: `pairMap (fromCols P X) (fromCols Pb Xb)`
  after the extension by zero along `Sum.inr` is `pairMap X Xb`.
* `AbelianGauge.secondEvaluation_map_inr_extendByZero_inr`: the evaluation of an element of the
  activity legs.
* `AbelianGauge.secondEvaluation_map_inr_extendByZero_inr_chamber` (**M5**, review RV106,
  coordinator ruling 17 item 6): at the chamber data of the step, with the insertion `Ψ^c` (the
  `inr` summand of the fluctuation substitution σ (ζ-free) of
  `exists_chargeCeiling_blockTransform_inputDensityAt_chamberStep_eq_smul_exp_mul_setIntegral`) and
  the readings `R = fromCols 0 (evalMatrix H_k(B) δ_k(B))`, `Rb` at `-B`, the evaluation `ev` of an
  element of the activity legs is the exterior map of
  `(inr ∘ₗ (L⁻¹ • pairMap (TFM_B)ᵀ (TFM̄_B)ᵀ)) ∘ₗ pairMap (evalMatrix H_k(B) δ_k(B)) (…)` — the left
  side of lane C9-B's B6c
  (`inr_comp_pairMap_terminalFieldMaps_comp_pairMap_evalMatrix_chamberStep`), so that M5 followed
  by B6c is one rewrite. The factor `1ᵀ *` of σ is removed by `Matrix.transpose_one`,
  `Matrix.one_mul` (M6). Label L5 of `secondEvaluation`: the value of `ev`
  on the unit labels does not enter (the element has none); the route uses the background
  `B = 𝒯 + A_χ` only, the statement holds at every link field `B`.
* `AbelianGauge.secondEvaluation_map_inr_extendByZero_inr_eq_chamberLegScaling`: M5 followed by
  B6c at the background of the step: `ev` on the activity legs is `inr ∘ ev' ∘ S_L`
  (l.12831–12832), where `F_∞(B)`, `K_k(B)` are invertible.
-/

@[expose] public section

noncomputable section

open Finset Matrix ExteriorAlgebra

namespace AbelianGauge

section Legs

variable {G C A E : Type*} [Fintype C] [Fintype A] [AddCommGroup E] [Module ℂ E]

/-- **The extension by zero from the second summand meets only the second column block**:
`pairMap (fromCols P X) (fromCols Pb Xb) ∘ₗ ext_{inr} = pairMap X Xb`. -/
theorem pairMap_fromCols_comp_extendByZero_inr (P Pb : Matrix G C ℂ) (X Xb : Matrix G A ℂ) :
    pairMap (fromCols P X) (fromCols Pb Xb) ∘ₗ
        Function.ExtendByZero.linearMap ℂ ℂ (lexMap (Sum.inr : A → C ⊕ A)) = pairMap X Xb := by
  have hr : ∀ (v : A ×ₗ Fin 2 → ℂ) (a : A) (c : Fin 2),
      Function.ExtendByZero.linearMap ℂ ℂ (lexMap (Sum.inr : A → C ⊕ A)) v
        (toLex (Sum.inr a, c)) = v (toLex (a, c)) := fun v a c ↦ by
    rw [Function.ExtendByZero.linearMap_apply]
    exact (lexMap_injective Sum.inr_injective).extend_apply v 0 (toLex (a, c))
  have hl : ∀ (v : A ×ₗ Fin 2 → ℂ) (b : C) (c : Fin 2),
      Function.ExtendByZero.linearMap ℂ ℂ (lexMap (Sum.inr : A → C ⊕ A)) v
        (toLex (Sum.inl b, c)) = 0 := fun v b c ↦ by
    have hne : ¬∃ q, lexMap (Sum.inr : A → C ⊕ A) q = toLex (Sum.inl b, c) := by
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
      fromCols_apply_inl, fromCols_apply_inr, hl, hr, mul_zero, sum_const_zero, zero_add]
  · simp only [LinearMap.comp_apply, pairMap_apply_toLex_one, Fintype.sum_sum_type,
      fromCols_apply_inl, fromCols_apply_inr, hl, hr, mul_zero, sum_const_zero, zero_add]

/-- **The substitution with zero matrices is zero.** -/
theorem pairMap_zero_zero : pairMap (0 : Matrix G A ℂ) 0 = 0 := by
  refine LinearMap.ext fun v ↦ funext fun q ↦ ?_
  obtain ⟨⟨k, c⟩, rfl⟩ := toLex.surjective q
  have h2 : c = 0 ∨ c = 1 := by fin_cases c <;> simp
  rcases h2 with rfl | rfl
  · simp [pairMap_apply_toLex_zero]
  · simp [pairMap_apply_toLex_one]

/-- **The evaluation of an element of the activity legs** (QED3.tex 31a47c5 l.12761–12762): for
unit readings `fromCols P 0` and old-leg readings `fromCols 0 X`, an element `y` without unit
labels, carried to the second localization by the extension by zero along `Sum.inr` and by `inr`,
is evaluated by the exterior map of `Φ ∘ pairMap X Xb`; the unit insertion `Φ₀` does not enter. -/
theorem secondEvaluation_map_inr_extendByZero_inr
    (Φ₀ Φ : (G ×ₗ Fin 2 → ℂ) →ₗ[ℂ] (G ×ₗ Fin 2 → ℂ) × E) (P Pb : Matrix G C ℂ)
    (X Xb : Matrix G A ℂ) (y : ExteriorAlgebra ℂ (A ×ₗ Fin 2 → ℂ)) :
    secondEvaluation Φ₀ Φ (fromCols P 0) (fromCols Pb 0) (fromCols 0 X) (fromCols 0 Xb)
        (ExteriorAlgebra.map (LinearMap.inr ℂ (G ×ₗ Fin 2 → ℂ) _)
          (ExteriorAlgebra.map
            (Function.ExtendByZero.linearMap ℂ ℂ (lexMap (Sum.inr : A → C ⊕ A))) y)) =
      ExteriorAlgebra.map (Φ ∘ₗ pairMap X Xb) y := by
  rw [secondEvaluation_map_inr, ← AlgHom.comp_apply, ExteriorAlgebra.map_comp_map,
    LinearMap.add_comp, LinearMap.comp_assoc, LinearMap.comp_assoc,
    pairMap_fromCols_comp_extendByZero_inr, pairMap_fromCols_comp_extendByZero_inr,
    pairMap_zero_zero, LinearMap.comp_zero, zero_add]

end Legs

section Chamber

open LatticeGauge LatticeGauge.Abelian AffineSignedPerm Extraction

variable (L k N sc : ℕ) [NeZero L] [NeZero N]

/-- **M5: the evaluation of the activity legs at the chamber data of the step** (QED3.tex 31a47c5
l.12761–12762 with l.12831–12832; the meeting lemma of review RV106, coordinator ruling 17 item 6):
at a link field `B` of `(ℤ/L^k (L N))³` (the route: the background `B = 𝒯 + A_χ`), with the
insertion `Ψ^c = inr ∘ₗ (L⁻¹ • pairMap (1ᵀ TFM_B)ᵀ (1ᵀ TFM̄_B)ᵀ)` (the `inr` summand of the
fluctuation substitution σ (ζ-free) of the ζ-assembly, R/ChamberStepInverse, verbatim), the unit
readings `fromCols 1 0` and the old-leg readings `fromCols 0 (evalMatrix H_k(B) δ_k(B))`,
`fromCols 0 (evalMatrix H̄_k(B) δ_k(-B))`, the evaluation `ev` of an element `y` of the activity
legs (extended by zero to the first-localization generators and carried by `inr`) is the exterior
map of `(inr ∘ₗ (L⁻¹ • pairMap TFM_Bᵀ TFM̄_Bᵀ)) ∘ₗ pairMap (evalMatrix H_k(B) δ_k(B)) (…)`: exactly
the left side of lane C9-B's B6c
`inr_comp_pairMap_terminalFieldMaps_comp_pairMap_evalMatrix_chamberStep`. The value of `ev` on
the unit labels does not enter (label L5 of `secondEvaluation`). -/
theorem secondEvaluation_map_inr_extendByZero_inr_chamber
    (γ : Fin 3 → Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ) (w : Fin 4 → ℝ) (ρ μ q α : ℝ)
    (B : LatticeLink (Fin 3 → ZMod (L ^ k * (L * N))) (Fin 3) → ℂ)
    (y : ExteriorAlgebra ℂ (ActivityLeg (L ^ k * (L * N)) sc (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 → ℂ)) :
    secondEvaluation
        (LinearMap.inr ℂ (((Fin 3 → ZMod (L * N)) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2 → ℂ)
            (((Fin 3 → ZMod N) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2 → ℂ) ∘ₗ
          ((L : ℂ)⁻¹ • pairMap ((1 : Matrix ((Fin 3 → ZMod (L * N)) × (Fin 2 ⊕ Fin 2))
            ((Fin 3 → ZMod (L * N)) × (Fin 2 ⊕ Fin 2)) ℂ)ᵀ *
            ChamberDirac.terminalFieldMaps (coarseOperatorC (n := 2)
            (ZMod.torusCast (L ^ k * (L * N))) γ w ρ
            (fun x ↦ torusBlockIndex (L ^ k) (L * N) (siteCast rfl x)) ((L ^ k : ℕ) : ℝ)⁻¹
            (blockPenaltyCoeff L k) μ (linkPhaseC q B) (chamberSitePhase L k q B))
            (blockAverageUnits (s := Fin 2 ⊕ Fin 2) (torusBlockIndex L N)
              (chamberBlockPhase L k N q B))
            (blockLiftUnits (s := Fin 2 ⊕ Fin 2) (torusBlockIndex L N)
              (chamberBlockPhase L k N q B))
            (1 / (L : ℝ)))ᵀ
            ((1 : Matrix ((Fin 3 → ZMod (L * N)) × (Fin 2 ⊕ Fin 2))
            ((Fin 3 → ZMod (L * N)) × (Fin 2 ⊕ Fin 2)) ℂ)ᵀ *
            ChamberDirac.terminalFieldMaps (coarseOperatorC (n := 2)
            (ZMod.torusCast (L ^ k * (L * N))) γ w ρ
            (fun x ↦ torusBlockIndex (L ^ k) (L * N) (siteCast rfl x)) ((L ^ k : ℕ) : ℝ)⁻¹
            (blockPenaltyCoeff L k) μ (linkPhaseC q B) (chamberSitePhase L k q B))ᵀ
            (blockAverageUnits (s := Fin 2 ⊕ Fin 2) (torusBlockIndex L N) fun e ↦
              (chamberBlockPhase L k N q B e)⁻¹)
            (blockLiftUnits (s := Fin 2 ⊕ Fin 2) (torusBlockIndex L N) fun e ↦
              (chamberBlockPhase L k N q B e)⁻¹)
            (1 / (L : ℝ)))ᵀ))
        (LinearMap.inr ℂ (((Fin 3 → ZMod (L * N)) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2 → ℂ)
            (((Fin 3 → ZMod N) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2 → ℂ) ∘ₗ
          ((L : ℂ)⁻¹ • pairMap ((1 : Matrix ((Fin 3 → ZMod (L * N)) × (Fin 2 ⊕ Fin 2))
            ((Fin 3 → ZMod (L * N)) × (Fin 2 ⊕ Fin 2)) ℂ)ᵀ *
            ChamberDirac.terminalFieldMaps (coarseOperatorC (n := 2)
            (ZMod.torusCast (L ^ k * (L * N))) γ w ρ
            (fun x ↦ torusBlockIndex (L ^ k) (L * N) (siteCast rfl x)) ((L ^ k : ℕ) : ℝ)⁻¹
            (blockPenaltyCoeff L k) μ (linkPhaseC q B) (chamberSitePhase L k q B))
            (blockAverageUnits (s := Fin 2 ⊕ Fin 2) (torusBlockIndex L N)
              (chamberBlockPhase L k N q B))
            (blockLiftUnits (s := Fin 2 ⊕ Fin 2) (torusBlockIndex L N)
              (chamberBlockPhase L k N q B))
            (1 / (L : ℝ)))ᵀ
            ((1 : Matrix ((Fin 3 → ZMod (L * N)) × (Fin 2 ⊕ Fin 2))
            ((Fin 3 → ZMod (L * N)) × (Fin 2 ⊕ Fin 2)) ℂ)ᵀ *
            ChamberDirac.terminalFieldMaps (coarseOperatorC (n := 2)
            (ZMod.torusCast (L ^ k * (L * N))) γ w ρ
            (fun x ↦ torusBlockIndex (L ^ k) (L * N) (siteCast rfl x)) ((L ^ k : ℕ) : ℝ)⁻¹
            (blockPenaltyCoeff L k) μ (linkPhaseC q B) (chamberSitePhase L k q B))ᵀ
            (blockAverageUnits (s := Fin 2 ⊕ Fin 2) (torusBlockIndex L N) fun e ↦
              (chamberBlockPhase L k N q B e)⁻¹)
            (blockLiftUnits (s := Fin 2 ⊕ Fin 2) (torusBlockIndex L N) fun e ↦
              (chamberBlockPhase L k N q B e)⁻¹)
            (1 / (L : ℝ)))ᵀ))
        (fromCols 1 0) (fromCols 1 0)
        (fromCols 0 (evalMatrix (meanFieldC (n := 2) (ZMod.torusCast (L ^ k * (L * N))) γ w ρ
          (fun x ↦ torusBlockIndex (L ^ k) (L * N) (siteCast rfl x)) ((L ^ k : ℕ) : ℝ)⁻¹
          (blockPenaltyCoeff L k) μ (linkPhaseC q B) (chamberSitePhase L k q B))
          (chamberPairQuotient L k sc q α B)))
        (fromCols 0 (evalMatrix (barMeanFieldC (n := 2) (ZMod.torusCast (L ^ k * (L * N))) γ w ρ
          (fun x ↦ torusBlockIndex (L ^ k) (L * N) (siteCast rfl x)) ((L ^ k : ℕ) : ℝ)⁻¹
          (blockPenaltyCoeff L k) μ (linkPhaseC q B) (chamberSitePhase L k q B))
          (chamberPairQuotient L k sc q α (-B))))
        (ExteriorAlgebra.map (LinearMap.inr ℂ
            (((Fin 3 → ZMod (L * N)) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2 → ℂ) _)
          (ExteriorAlgebra.map (Function.ExtendByZero.linearMap ℂ ℂ
            (lexMap (Sum.inr : ActivityLeg (L ^ k * (L * N)) sc (Fin 2 ⊕ Fin 2) →
              FirstLeg (L ^ k * (L * N)) sc (Fin 2 ⊕ Fin 2) (Fin 3 → ZMod (L * N))))) y)) =
      ExteriorAlgebra.map
        ((LinearMap.inr ℂ (((Fin 3 → ZMod (L * N)) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2 → ℂ)
            (((Fin 3 → ZMod N) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2 → ℂ) ∘ₗ
          ((L : ℂ)⁻¹ • pairMap (ChamberDirac.terminalFieldMaps (coarseOperatorC (n := 2)
            (ZMod.torusCast (L ^ k * (L * N))) γ w ρ
            (fun x ↦ torusBlockIndex (L ^ k) (L * N) (siteCast rfl x)) ((L ^ k : ℕ) : ℝ)⁻¹
            (blockPenaltyCoeff L k) μ (linkPhaseC q B) (chamberSitePhase L k q B))
            (blockAverageUnits (s := Fin 2 ⊕ Fin 2) (torusBlockIndex L N)
              (chamberBlockPhase L k N q B))
            (blockLiftUnits (s := Fin 2 ⊕ Fin 2) (torusBlockIndex L N)
              (chamberBlockPhase L k N q B))
            (1 / (L : ℝ)))ᵀ
            (ChamberDirac.terminalFieldMaps (coarseOperatorC (n := 2)
            (ZMod.torusCast (L ^ k * (L * N))) γ w ρ
            (fun x ↦ torusBlockIndex (L ^ k) (L * N) (siteCast rfl x)) ((L ^ k : ℕ) : ℝ)⁻¹
            (blockPenaltyCoeff L k) μ (linkPhaseC q B) (chamberSitePhase L k q B))ᵀ
            (blockAverageUnits (s := Fin 2 ⊕ Fin 2) (torusBlockIndex L N) fun e ↦
              (chamberBlockPhase L k N q B e)⁻¹)
            (blockLiftUnits (s := Fin 2 ⊕ Fin 2) (torusBlockIndex L N) fun e ↦
              (chamberBlockPhase L k N q B e)⁻¹)
            (1 / (L : ℝ)))ᵀ)) ∘ₗ
        pairMap (evalMatrix (meanFieldC (n := 2) (ZMod.torusCast (L ^ k * (L * N))) γ w ρ
            (fun x ↦ torusBlockIndex (L ^ k) (L * N) (siteCast rfl x)) ((L ^ k : ℕ) : ℝ)⁻¹
            (blockPenaltyCoeff L k) μ (linkPhaseC q B) (chamberSitePhase L k q B))
            (chamberPairQuotient L k sc q α B))
          (evalMatrix (barMeanFieldC (n := 2) (ZMod.torusCast (L ^ k * (L * N))) γ w ρ
            (fun x ↦ torusBlockIndex (L ^ k) (L * N) (siteCast rfl x)) ((L ^ k : ℕ) : ℝ)⁻¹
            (blockPenaltyCoeff L k) μ (linkPhaseC q B) (chamberSitePhase L k q B))
            (chamberPairQuotient L k sc q α (-B)))) y := by
  rw [secondEvaluation_map_inr_extendByZero_inr]
  simp only [Matrix.transpose_one, Matrix.one_mul]

/-- **M5 followed by B6c** (QED3.tex 31a47c5 l.12761–12762 with l.12831–12832, "Finally
`ev = ev' S_L`"): at the background `B = 𝒯 + A_χ` of the step, where `F_∞(B)` and `K_k(B)` are
invertible, the evaluation `ev` (insertion `Ψ^c`, readings at `±B`) of an element `y` of the
activity legs is the outgoing insertion `inr` after the level-`k + 1` evaluation `ev'` of the
output density after the block scaling `S_L`: `secondEvaluation_map_inr_extendByZero_inr_chamber`
(M5, lane C9) and lane C9-B's B6c
`inr_comp_pairMap_terminalFieldMaps_comp_pairMap_evalMatrix_chamberStep`, one rewrite each — the
two lanes' statements meet without a restatement. The premises `hF`, `hK` hold below one charge
ceiling in the box frame (`exists_chargeCeiling_isUnit_det_chamberStep`). -/
theorem secondEvaluation_map_inr_extendByZero_inr_eq_chamberLegScaling {sc' : ℕ}
    [LinearOrder (ActivityLeg (L ^ k * (L * N)) sc (Fin 2 ⊕ Fin 2))]
    [LinearOrder (ActivityLeg (L * L ^ k * N) sc' (Fin 2 ⊕ Fin 2))]
    [LinearOrder ((Fin 3 → ZMod (L * N)) × (Fin 2 ⊕ Fin 2))]
    [LinearOrder ((Fin 3 → ZMod N) × (Fin 2 ⊕ Fin 2))] (hL : 1 < L) (hk : 1 ≤ k)
    (hT : L ^ k * (L * N) = L * L ^ k * N) (hsc : sc ≤ sc')
    (hT' : L * L ^ k * N = L ^ (k + 1) * N) (h : L ^ k * (L * N) = L ^ (k + 1) * N)
    (γ : Fin 3 → Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ) (w : Fin 4 → ℝ) (ρ μ q α : ℝ)
    (αχ : Set.powersetCard (Fin 3) 1 → ℝ) (A' : LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ)
    (C' : LatticeLink (Fin 3 → ZMod (L * L ^ k * N)) (Fin 3) → ℂ)
    (B : LatticeLink (Fin 3 → ZMod (L ^ k * (L * N))) (Fin 3) → ℂ)
    (hB : B = (((L : ℝ) ^ (1 / 2 : ℝ) : ℝ) : ℂ) • chamberPhotonField L (k + 1) N h A' +
      (connectionScale L (L ^ k) N (C', 0)).1 + chamberSeamField (L ^ k * (L * N)) αχ)
    (B' : LatticeLink (Fin 3 → ZMod (L * L ^ k * N)) (Fin 3) → ℂ)
    (hB' : B' = chamberPhotonField L (k + 1) N hT' A' + C' +
      chamberSeamField (L * L ^ k * N) ((L : ℝ) ^ (-(1 / 2) : ℝ) • αχ))
    (hF : IsUnit (blockedOperatorC (n := 2) (ZMod.torusCast (L ^ k * (L * N))) γ w ρ
      (fun x ↦ torusBlockIndex (L ^ k) (L * N) (siteCast rfl x)) ((L ^ k : ℕ) : ℝ)⁻¹
      (blockPenaltyCoeff L k) μ (linkPhaseC q B) (chamberSitePhase L k q B)).det)
    (hK : IsUnit (ChamberDirac.terminalFineMaps (coarseOperatorC (n := 2)
      (ZMod.torusCast (L ^ k * (L * N))) γ w ρ
      (fun x ↦ torusBlockIndex (L ^ k) (L * N) (siteCast rfl x)) ((L ^ k : ℕ) : ℝ)⁻¹
      (blockPenaltyCoeff L k) μ (linkPhaseC q B) (chamberSitePhase L k q B))
      (blockAverageUnits (s := Fin 2 ⊕ Fin 2) (torusBlockIndex L N)
        (chamberBlockPhase L k N q B))
      (blockLiftUnits (s := Fin 2 ⊕ Fin 2) (torusBlockIndex L N) (chamberBlockPhase L k N q B))
      (1 / (L : ℝ))).det)
    (y : ExteriorAlgebra ℂ (ActivityLeg (L ^ k * (L * N)) sc (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 → ℂ)) :
    secondEvaluation
        (LinearMap.inr ℂ (((Fin 3 → ZMod (L * N)) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2 → ℂ)
            (((Fin 3 → ZMod N) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2 → ℂ) ∘ₗ
          ((L : ℂ)⁻¹ • pairMap ((1 : Matrix ((Fin 3 → ZMod (L * N)) × (Fin 2 ⊕ Fin 2))
            ((Fin 3 → ZMod (L * N)) × (Fin 2 ⊕ Fin 2)) ℂ)ᵀ *
            ChamberDirac.terminalFieldMaps (coarseOperatorC (n := 2)
            (ZMod.torusCast (L ^ k * (L * N))) γ w ρ
            (fun x ↦ torusBlockIndex (L ^ k) (L * N) (siteCast rfl x)) ((L ^ k : ℕ) : ℝ)⁻¹
            (blockPenaltyCoeff L k) μ (linkPhaseC q B) (chamberSitePhase L k q B))
            (blockAverageUnits (s := Fin 2 ⊕ Fin 2) (torusBlockIndex L N)
              (chamberBlockPhase L k N q B))
            (blockLiftUnits (s := Fin 2 ⊕ Fin 2) (torusBlockIndex L N)
              (chamberBlockPhase L k N q B))
            (1 / (L : ℝ)))ᵀ
            ((1 : Matrix ((Fin 3 → ZMod (L * N)) × (Fin 2 ⊕ Fin 2))
            ((Fin 3 → ZMod (L * N)) × (Fin 2 ⊕ Fin 2)) ℂ)ᵀ *
            ChamberDirac.terminalFieldMaps (coarseOperatorC (n := 2)
            (ZMod.torusCast (L ^ k * (L * N))) γ w ρ
            (fun x ↦ torusBlockIndex (L ^ k) (L * N) (siteCast rfl x)) ((L ^ k : ℕ) : ℝ)⁻¹
            (blockPenaltyCoeff L k) μ (linkPhaseC q B) (chamberSitePhase L k q B))ᵀ
            (blockAverageUnits (s := Fin 2 ⊕ Fin 2) (torusBlockIndex L N) fun e ↦
              (chamberBlockPhase L k N q B e)⁻¹)
            (blockLiftUnits (s := Fin 2 ⊕ Fin 2) (torusBlockIndex L N) fun e ↦
              (chamberBlockPhase L k N q B e)⁻¹)
            (1 / (L : ℝ)))ᵀ))
        (LinearMap.inr ℂ (((Fin 3 → ZMod (L * N)) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2 → ℂ)
            (((Fin 3 → ZMod N) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2 → ℂ) ∘ₗ
          ((L : ℂ)⁻¹ • pairMap ((1 : Matrix ((Fin 3 → ZMod (L * N)) × (Fin 2 ⊕ Fin 2))
            ((Fin 3 → ZMod (L * N)) × (Fin 2 ⊕ Fin 2)) ℂ)ᵀ *
            ChamberDirac.terminalFieldMaps (coarseOperatorC (n := 2)
            (ZMod.torusCast (L ^ k * (L * N))) γ w ρ
            (fun x ↦ torusBlockIndex (L ^ k) (L * N) (siteCast rfl x)) ((L ^ k : ℕ) : ℝ)⁻¹
            (blockPenaltyCoeff L k) μ (linkPhaseC q B) (chamberSitePhase L k q B))
            (blockAverageUnits (s := Fin 2 ⊕ Fin 2) (torusBlockIndex L N)
              (chamberBlockPhase L k N q B))
            (blockLiftUnits (s := Fin 2 ⊕ Fin 2) (torusBlockIndex L N)
              (chamberBlockPhase L k N q B))
            (1 / (L : ℝ)))ᵀ
            ((1 : Matrix ((Fin 3 → ZMod (L * N)) × (Fin 2 ⊕ Fin 2))
            ((Fin 3 → ZMod (L * N)) × (Fin 2 ⊕ Fin 2)) ℂ)ᵀ *
            ChamberDirac.terminalFieldMaps (coarseOperatorC (n := 2)
            (ZMod.torusCast (L ^ k * (L * N))) γ w ρ
            (fun x ↦ torusBlockIndex (L ^ k) (L * N) (siteCast rfl x)) ((L ^ k : ℕ) : ℝ)⁻¹
            (blockPenaltyCoeff L k) μ (linkPhaseC q B) (chamberSitePhase L k q B))ᵀ
            (blockAverageUnits (s := Fin 2 ⊕ Fin 2) (torusBlockIndex L N) fun e ↦
              (chamberBlockPhase L k N q B e)⁻¹)
            (blockLiftUnits (s := Fin 2 ⊕ Fin 2) (torusBlockIndex L N) fun e ↦
              (chamberBlockPhase L k N q B e)⁻¹)
            (1 / (L : ℝ)))ᵀ))
        (fromCols 1 0) (fromCols 1 0)
        (fromCols 0 (evalMatrix (meanFieldC (n := 2) (ZMod.torusCast (L ^ k * (L * N))) γ w ρ
          (fun x ↦ torusBlockIndex (L ^ k) (L * N) (siteCast rfl x)) ((L ^ k : ℕ) : ℝ)⁻¹
          (blockPenaltyCoeff L k) μ (linkPhaseC q B) (chamberSitePhase L k q B))
          (chamberPairQuotient L k sc q α B)))
        (fromCols 0 (evalMatrix (barMeanFieldC (n := 2) (ZMod.torusCast (L ^ k * (L * N))) γ w ρ
          (fun x ↦ torusBlockIndex (L ^ k) (L * N) (siteCast rfl x)) ((L ^ k : ℕ) : ℝ)⁻¹
          (blockPenaltyCoeff L k) μ (linkPhaseC q B) (chamberSitePhase L k q B))
          (chamberPairQuotient L k sc q α (-B))))
        (ExteriorAlgebra.map (LinearMap.inr ℂ
            (((Fin 3 → ZMod (L * N)) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2 → ℂ) _)
          (ExteriorAlgebra.map (Function.ExtendByZero.linearMap ℂ ℂ
            (lexMap (Sum.inr : ActivityLeg (L ^ k * (L * N)) sc (Fin 2 ⊕ Fin 2) →
              FirstLeg (L ^ k * (L * N)) sc (Fin 2 ⊕ Fin 2) (Fin 3 → ZMod (L * N))))) y)) =
      ExteriorAlgebra.map
        (LinearMap.inr ℂ (((Fin 3 → ZMod (L * N)) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2 → ℂ)
            (((Fin 3 → ZMod N) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2 → ℂ) ∘ₗ
          (pairMap (evalMatrix (meanFieldC (n := 2) (ZMod.torusCast (L * L ^ k * N)) γ w ρ
              (fun x ↦ torusBlockIndex (L ^ (k + 1)) N (siteCast hT' x))
              ((L ^ (k + 1) : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L (k + 1)) (L * μ)
              (linkPhaseC ((L : ℝ) ^ (1 / 2 : ℝ) * q) B')
              (chamberSitePhase L (k + 1) ((L : ℝ) ^ (1 / 2 : ℝ) * q) B'))
              (chamberPairQuotient L (k + 1) sc' ((L : ℝ) ^ (1 / 2 : ℝ) * q) α B'))
            (evalMatrix (barMeanFieldC (n := 2) (ZMod.torusCast (L * L ^ k * N)) γ w ρ
              (fun x ↦ torusBlockIndex (L ^ (k + 1)) N (siteCast hT' x))
              ((L ^ (k + 1) : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L (k + 1)) (L * μ)
              (linkPhaseC ((L : ℝ) ^ (1 / 2 : ℝ) * q) B')
              (chamberSitePhase L (k + 1) ((L : ℝ) ^ (1 / 2 : ℝ) * q) B'))
              (chamberPairQuotient L (k + 1) sc' ((L : ℝ) ^ (1 / 2 : ℝ) * q) α (-B'))) ∘ₗ
            chamberLegScaling hT hsc (L : ℝ) α)) y := by
  rw [secondEvaluation_map_inr_extendByZero_inr_chamber,
    inr_comp_pairMap_terminalFieldMaps_comp_pairMap_evalMatrix_chamberStep L k N hL hk hT hsc hT' h
      γ w ρ μ q α αχ A' C' B hB B' hB' hF hK]

end Chamber

end AbelianGauge
