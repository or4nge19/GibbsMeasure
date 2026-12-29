/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberEvaluationMaps
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberFiniteActivityLocality
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberScaledCorrection
public import GibbsMeasure.Model.AbelianGauge.SplitGram

/-!
# The local first expressions and the reconstruction identity of the evaluation maps

Route step B2 of thm:rgnl-current-step (QED3.tex 31a47c5 l.12789–12794: "The reconstruction left
inverse gives, on every local first expression, `ev_1 sub_{Y,B} = ev_f`. This follows on the `Ψ`
generators from `T_k(B) H_k(B) = 1` and on the old generators from their definition"), on the
evaluation maps `secondEvaluation` (an unreviewed definition, `ChamberEvaluationMaps`).

* `loc Y` of `map_sum_finiteActivity_eq` is the image under `map inr` of the subalgebra
  `supportAlg ℂ (inl '' {v | cube v.1 ∈ Y} ∪ range inr)` of the generators with unit labels over
  `Y` (no new object).
* `AbelianGauge.secondEvaluation_map_prodMap_map_inr_of_mem_supportAlg` (the premise `hrec`, a
  REDUCTION on the two column identities of the substitution `g` on the span of `A`): if `g` sends
  the span of `A` to vectors without unit labels (`U g = 0`) and `R g = U + R` there (the
  reconstruction identity `T_k H_k = 1` on the unit labels of `A`, the identity on the old legs),
  then `secondEvaluation Φ₀ Φ U Ub R Rb ∘ map (id × g) = secondEvaluation Φ Φ U Ub R Rb` on
  `map inr (supportAlg A)`; `secondEvaluation_map_prodMap_eq_of_mem_map` is the form with
  `x ∈ loc Y`.
* `AbelianGauge.localize_map_inr_weakenedFirstFamily_mem_map_supportAlg` (the premise `hloc` at
  the chamber objects): the localized first families `Loc Gᵢ (Y)` of lane C9's second
  localization lie in `loc Y` (`weakenedFirstFamily_mem_supportAlg`, as in
  `firstActivity_weakenedFirstFamily_mem_supportAlg`).

## References

* QED3.tex 31a47c5: l.10888–10916 (the local substitution), l.11555–11597 (the two
  localizations), l.12789–12799.
-/

@[expose] public section

noncomputable section

open Finset Matrix ExteriorAlgebra

namespace AbelianGauge

section Recovery

variable {G F E : Type*} [Fintype F] [AddCommGroup E] [Module ℂ E]
  (Φ₀ Φ : (G ×ₗ Fin 2 → ℂ) →ₗ[ℂ] (G ×ₗ Fin 2 → ℂ) × E) (U Ub R Rb : Matrix G F ℂ)
  (g : (F ×ₗ Fin 2 → ℂ) →ₗ[ℂ] (F ×ₗ Fin 2 → ℂ)) {A : Set F}

/-- **The reconstruction identity of the evaluation maps on the local first expressions**
(QED3.tex 31a47c5 l.12789–12794; a REDUCTION on the two column identities of `g` on the span of
`A`): if the substitution `g` sends the span of the generators at `A` to vectors without unit
labels (`U g v = 0`) and the evaluated rows satisfy `R g v = U v + R v` there, then on the
first-localization elements of `A` (carried by `map inr`) the evaluation with the unit insertion
`Φ₀` after the substitution `map (id × g)` is the evaluation with the insertion `Φ` on both. -/
theorem secondEvaluation_map_prodMap_map_inr_of_mem_supportAlg
    (hU : ∀ v ∈ supportSpan ℂ A, pairMap U Ub (g v) = 0)
    (hR : ∀ v ∈ supportSpan ℂ A, pairMap R Rb (g v) = pairMap U Ub v + pairMap R Rb v)
    {y : ExteriorAlgebra ℂ (F ×ₗ Fin 2 → ℂ)} (hy : y ∈ supportAlg ℂ A) :
    secondEvaluation Φ₀ Φ U Ub R Rb (ExteriorAlgebra.map (LinearMap.prodMap LinearMap.id g)
        (ExteriorAlgebra.map (LinearMap.inr ℂ (G ×ₗ Fin 2 → ℂ) _) y)) =
      secondEvaluation Φ Φ U Ub R Rb
        (ExteriorAlgebra.map (LinearMap.inr ℂ (G ×ₗ Fin 2 → ℂ) _) y) := by
  rw [map_prodMap_id_map_inr, secondEvaluation_map_inr, secondEvaluation_map_inr,
    ← AlgHom.comp_apply, ExteriorAlgebra.map_comp_map]
  refine map_congr_of_mem_supportAlg (fun v hv ↦ ?_) hy
  simp only [LinearMap.comp_apply, LinearMap.add_apply, hU v hv, hR v hv, map_zero, zero_add,
    map_add]

/-- **The reconstruction identity on `loc Y`** (the premise `hrec` of
`map_sum_finiteActivity_eq` at `ev₁ = secondEvaluation Φ₀ Φ`, `ev_f = secondEvaluation Φ Φ`,
`sub_Y = map (id × g)` and `loc Y = map inr (supportAlg A)`; a REDUCTION as
`secondEvaluation_map_prodMap_map_inr_of_mem_supportAlg`). -/
theorem secondEvaluation_map_prodMap_eq_of_mem_map
    (hU : ∀ v ∈ supportSpan ℂ A, pairMap U Ub (g v) = 0)
    (hR : ∀ v ∈ supportSpan ℂ A, pairMap R Rb (g v) = pairMap U Ub v + pairMap R Rb v)
    {x : ExteriorAlgebra ℂ ((G ×ₗ Fin 2 → ℂ) × (F ×ₗ Fin 2 → ℂ))}
    (hx : x ∈ Submodule.map
      (ExteriorAlgebra.map (LinearMap.inr ℂ (G ×ₗ Fin 2 → ℂ) (F ×ₗ Fin 2 → ℂ))).toLinearMap
      (supportAlg ℂ A).toSubmodule) :
    secondEvaluation Φ₀ Φ U Ub R Rb (ExteriorAlgebra.map (LinearMap.prodMap LinearMap.id g) x) =
      secondEvaluation Φ Φ U Ub R Rb x := by
  obtain ⟨y, hy, rfl⟩ := hx
  exact secondEvaluation_map_prodMap_map_inr_of_mem_supportAlg Φ₀ Φ U Ub R Rb g hU hR hy

omit [Fintype F] in
/-- **The unit readings vanish off the unit labels**: `fromCols 1 0` reads only the first summand,
so it kills every vector without first-summand labels. -/
theorem pairMap_fromCols_one_zero_eq_zero {κ₁ κ₂ : Type*} [Fintype κ₁] [Fintype κ₂]
    [DecidableEq κ₁] {v : (κ₁ ⊕ κ₂) ×ₗ Fin 2 → ℂ} (hv : v ∈ supportSpan ℂ (Set.range Sum.inr)) :
    pairMap (fromCols (1 : Matrix κ₁ κ₁ ℂ) (0 : Matrix κ₁ κ₂ ℂ)) (fromCols 1 0) v = 0 := by
  have h0 : ∀ (j : κ₁) (c : Fin 2), v (toLex (Sum.inl j, c)) = 0 :=
    fun j c ↦ mem_supportSpan.1 hv _ (by simp)
  ext q
  obtain ⟨⟨k, c⟩, rfl⟩ := toLex.surjective q
  fin_cases c
  · simp [pairMap_apply_toLex_zero, Fintype.sum_sum_type, h0]
  · simp [pairMap_apply_toLex_one, Fintype.sum_sum_type, h0]

end Recovery

section Local

open LatticeGauge Localization Extraction AffineSignedPerm Polymer

variable {L k N' K K' sc : ℕ} [NeZero L] [NeZero N'] [NeZero K] {s : Type*} [DecidableEq s]
  [Fintype s] (γ : Fin 3 → Matrix s s ℂ) (w : Fin 4 → ℝ) (ρ : ℝ) {Bc : Type*}
  [DecidableEq Bc] (p : (Fin 3 → ℤ) →+ (Fin 3 → ZMod (L ^ k * N')))
  (β₁ : (Fin 3 → ZMod (L ^ k * N')) → Fin 3 → ZMod N') (m : ℝ) (Γ : Matrix s s ℂ)
  (τ : (CubicalCell (Fin 3 → ZMod (L ^ k * N')) (Fin 3) 1 → ℂ) →ₗ[ℂ]
    ((Fin 3 → ZMod (L ^ k * N')) × SignedPerm (Fin 3) → ℂ))
  (π : (Fin 3 → ZMod N') → Bc)
  (ψc : (CubicalCell (Fin 3 → ZMod (L ^ k * N')) (Fin 3) 1 → ℂ) → (Fin 3 → ZMod N') → ℂˣ)
  (q a b' α : ℝ) (ℓ₁ : ℕ) [NeZero ℓ₁]

/-- **The localized first families lie in `loc Y`** (the premise `hloc` of
`map_sum_finiteActivity_eq` at lane C9's second localization; [NL1, prop:rgnl-finite-locality],
QED3.tex 31a47c5 l.11580–11586): for a cube assignment `cube` of the unit blocks
(`cube ∘ β₁ = cubeIndex`) whose `L`-blocks meet the cubes of `cube` (`hblk`) and activities `𝓔`,
`y` without unit legs, `Loc Gᵢ (Y)` of the families `map inr ∘ Gᵢ` (the first families carried to
the old and fluctuation generators, as in `chamberFiniteActivity`) is the image under `map inr` of
an element whose unit labels lie over `Y`. -/
theorem localize_map_inr_weakenedFirstFamily_mem_map_supportAlg
    [LinearOrder (FirstLeg (L ^ k * N') sc s (Fin 3 → ZMod N'))] [NeZero K']
    (hn : sc * K = L ^ k * N') (hsc : 0 < sc) (cube : (Fin 3 → ZMod N') → Fin 3 → ZMod K)
    (hcube : ∀ x, cube (β₁ x) = cubeIndex sc K x)
    (hblk : ∀ (v : (Fin 3 → ZMod N') × s) d, π (β₁ d) = π v.1 →
      ∃ d', cubeIndex sc K d' = cube v.1 ∧ ∀ μ, 4 * circleDist (d' μ - d μ) ≤ 3 * sc)
    (V V' : Matrix s s ℂ)
    (Zf : ((Fin 3 → ZMod K) ⊕ (Fin 3 → ZMod K') → ℂ) →
      LatticeLink (Fin 3 → ZMod (L ^ k * N')) (Fin 3) → ℂ)
    (A Cc : LatticeLink (Fin 3 → ZMod (L ^ k * N')) (Fin 3) → ℂ)
    {E : Finset (Fin 3 → ZMod K) → (LatticeLink (Fin 3 → ZMod (L ^ k * N')) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod (L ^ k * N')) (Fin 3) → ℂ) →
        ExteriorAlgebra ℂ (FirstLeg (L ^ k * N') sc s (Fin 3 → ZMod N') ×ₗ Fin 2 → ℂ)}
    {y : Finset (Fin 3 → ZMod K) →
      ExteriorAlgebra ℂ (FirstLeg (L ^ k * N') sc s (Fin 3 → ZMod N') ×ₗ Fin 2 → ℂ)}
    (hE : ∀ X ζ, E X ζ ∈ supportAlg ℂ (Set.range Sum.inr))
    (hy : ∀ X, y X ∈ supportAlg ℂ (Set.range Sum.inr)) (𝒳 : Finset (Finset (Fin 3 → ZMod K)))
    (i : Fin 3) (Y : Finset (Fin 3 → ZMod K)) :
    localize 𝒳 (fun X ↦ ({c | weakeningCells L c ⊆ X} : Finset _))
        (fun X P ↦ X ∪ P.biUnion (weakeningCells L))
        (fun X t ↦ ExteriorAlgebra.map
          (LinearMap.inr ℂ (((Fin 3 → ZMod N') × s) ×ₗ Fin 2 → ℂ) _)
          (weakenedFirstFamily γ w ρ p L β₁ m Γ τ π ψc q a b' α ℓ₁ V V' Zf A Cc E y i X t)) Y ∈
      Submodule.map (ExteriorAlgebra.map (LinearMap.inr ℂ (((Fin 3 → ZMod N') × s) ×ₗ Fin 2 → ℂ)
          (FirstLeg (L ^ k * N') sc s (Fin 3 → ZMod N') ×ₗ Fin 2 → ℂ))).toLinearMap
        (supportAlg ℂ (Sum.inl '' {v : (Fin 3 → ZMod N') × s | cube v.1 ∈ Y} ∪
          Set.range Sum.inr)).toSubmodule := by
  have hloc := localize_mem 𝒳 (fun X ↦ ({c | weakeningCells L c ⊆ X} : Finset _))
    (fun X P ↦ X ∪ P.biUnion (weakeningCells L))
    (weakenedFirstFamily γ w ρ p L β₁ m Γ τ π ψc q a b' α ℓ₁ V V' Zf A Cc E y i) Y
    (S := (supportAlg ℂ (Sum.inl '' {v : (Fin 3 → ZMod N') × s | cube v.1 ∈ Y} ∪
      Set.range Sum.inr)).toSubmodule.toAddSubgroup) fun X _ P _ hXP σ hσ ↦
      weakenedFirstFamily_mem_supportAlg γ w ρ p β₁ m Γ τ π ψc q a b' α ℓ₁ hn hsc cube hcube
        hblk V V' Zf A Cc hE hy (hXP ▸ subset_union_left)
        (fermionParam_eq_zero_of_weakeningCells hXP hσ) i
  have hloc' : _ ∈ (supportAlg ℂ (Sum.inl '' {v : (Fin 3 → ZMod N') × s | cube v.1 ∈ Y} ∪
      Set.range Sum.inr)).toSubmodule := hloc
  have h := Submodule.mem_map_of_mem (f := (ExteriorAlgebra.map (LinearMap.inr ℂ
    (((Fin 3 → ZMod N') × s) ×ₗ Fin 2 → ℂ)
      (FirstLeg (L ^ k * N') sc s (Fin 3 → ZMod N') ×ₗ Fin 2 → ℂ))).toLinearMap) hloc'
  rwa [AlgHom.toLinearMap_apply, map_localize] at h

omit [NeZero K] in
/-- **The reconstruction identity on `loc Y` at the substitution `sub_{Y,B}`** (QED3.tex 31a47c5
l.12789–12794, the premise `hrec` of `map_sum_finiteActivity_eq` at lane C9's second
localization; a REDUCTION on the row identity `hR`, "`T_k(B) H_k(B) = 1` on the `Ψ` generators"):
for the unit readings `U = Ub = fromCols 1 0` and evaluated rows `R`, `Rb`, if
`R (sub_{Y,B} v) = U v + R v` on the span of the generators with unit labels over `Y`
(`cube ∘ β₁ = cubeIndex`, `β₁ = torusCoarse`), then on `loc Y` the evaluation with the unit
insertion `Φ₀` after `sub_{Y,B}` is the evaluation with the insertion `Φ`. The unit readings of
the substituted vectors vanish (`localSubstitutionMap_mem_supportSpan`: `sub_{Y,B}` replaces every
unit label over `Y`). -/
theorem secondEvaluation_reconstructionSubstitution_eq_of_mem_map
    [LinearOrder (FirstLeg (L ^ k * N') sc s (Fin 3 → ZMod N'))]
    (cube : (Fin 3 → ZMod N') → Fin 3 → ZMod K) (hcube : ∀ x, cube (β₁ x) = cubeIndex sc K x)
    (hβ : ∀ x, β₁ x = EuclideanSpace.torusCoarse (L ^ k) N' x) {E : Type*} [AddCommGroup E]
    [Module ℂ E]
    (Φ₀ Φ : (((Fin 3 → ZMod N') × s) ×ₗ Fin 2 → ℂ) →ₗ[ℂ]
      (((Fin 3 → ZMod N') × s) ×ₗ Fin 2 → ℂ) × E)
    (R Rb : Matrix ((Fin 3 → ZMod N') × s) (FirstLeg (L ^ k * N') sc s (Fin 3 → ZMod N')) ℂ)
    (V V' : Matrix s s ℂ) (bT μT hT : ℝ)
    (Bs : CubicalCell (Fin 3 → ZMod (L ^ k * N')) (Fin 3) 1 → ℂ) (Y : Finset (Fin 3 → ZMod K))
    (hR : ∀ v ∈ supportSpan ℂ (Sum.inl '' {v : (Fin 3 → ZMod N') × s | cube v.1 ∈ Y} ∪
        Set.range Sum.inr),
      pairMap R Rb (reconstructionSubstitutionMap p γ w ρ V V' {x | cubeIndex sc K x ∈ Y} bT μT
        hT q Bs v) =
        pairMap (fromCols 1 0) (fromCols 1 0) v + pairMap R Rb v)
    {x : ExteriorAlgebra ℂ ((((Fin 3 → ZMod N') × s) ×ₗ Fin 2 → ℂ) ×
      (FirstLeg (L ^ k * N') sc s (Fin 3 → ZMod N') ×ₗ Fin 2 → ℂ))}
    (hx : x ∈ Submodule.map (ExteriorAlgebra.map (LinearMap.inr ℂ
        (((Fin 3 → ZMod N') × s) ×ₗ Fin 2 → ℂ)
        (FirstLeg (L ^ k * N') sc s (Fin 3 → ZMod N') ×ₗ Fin 2 → ℂ))).toLinearMap
      (supportAlg ℂ (Sum.inl '' {v : (Fin 3 → ZMod N') × s | cube v.1 ∈ Y} ∪
        Set.range Sum.inr)).toSubmodule) :
    secondEvaluation Φ₀ Φ (fromCols 1 0) (fromCols 1 0) R Rb
        (ExteriorAlgebra.map (LinearMap.prodMap LinearMap.id (reconstructionSubstitutionMap p γ w ρ
          V V' {x | cubeIndex sc K x ∈ Y} bT μT hT q Bs)) x) =
      secondEvaluation Φ Φ (fromCols 1 0) (fromCols 1 0) R Rb x := by
  refine secondEvaluation_map_prodMap_eq_of_mem_map Φ₀ Φ _ _ R Rb _ (fun v hv ↦ ?_) hR hx
  refine pairMap_fromCols_one_zero_eq_zero (localSubstitutionMap_mem_supportSpan _ _ _ _ _ _
    (supportSpan_mono ?_ hv))
  rintro j (⟨u, hu, rfl⟩ | h)
  · refine Or.inl ⟨u, ?_, rfl⟩
    simp only [unitLabelsOver, coe_filter, mem_univ, true_and, Set.mem_ofPred_eq]
    intro c hc
    rw [← hcube c, hβ c, hc]
    exact hu
  · exact Or.inr h

end Local

end AbelianGauge
