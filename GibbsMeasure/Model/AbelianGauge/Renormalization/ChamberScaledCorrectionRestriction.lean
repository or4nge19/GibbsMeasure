/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberScaledCorrectionMap

/-!
# `E_k^♯` and `E_k^*` of a restricted family

NLM1's `E_k^♯(m, 𝓔)` (`chamberActivityLogarithm`) and `E_k^*(m, 𝓔)` (`chamberScaledCorrection`,
[NL1, eq:rgnl-scaled-correction], QED3.tex 31a47c5 l.12509–12515) take the incoming activity `𝓔`
on a subtype domain `dom` of connection pairs (an element of `K_k^{x,ℂ}` on its own domain). Both
read `𝓔` only through its extension by zero `extendFamily dom 𝓔` (in the remainder of the extraction
and in the mass extraction `m(𝓔)`). This file records that dependence, so that a total family `F`
(as the density identities consume it) and its restriction `F|_dom` can be compared.

* `chamberActivityLogarithm_congr_extendFamily`, `chamberScaledCorrection_congr_extendFamily`:
  incoming families on two domains with the same extension by zero give the same `E_k^♯`, `E_k^*`.
* `chamberActivityLogarithm_restrictFamily_congr`, `chamberScaledCorrection_restrictFamily_congr`:
  `E_k^♯(F|_dom)`, `E_k^*(F|_dom)` depend only on `F` on `dom`.
* `Extraction.extendFamily_univ_restrictFamily`,
  `chamberActivityLogarithm_restrictFamily_eq_univ`,
  `chamberScaledCorrection_restrictFamily_eq_univ`: the total-family form: `E(F|_dom) = E(G|_univ)`
  for the total family `G = ext_dom(F|_dom)`, which is `F` on `dom` and `0` off `dom`.
* `chamberScaledCorrection_congr_of_snd`: pointwise, `E_k^*(𝓔)(Y; ζ)` depends only on the extension
  by zero on the slice `{(x, (ζ_L)₂)}` of the scaled second connection and at the zero pair
  (generalising `chamberScaledCorrection_congr_zero`);
  `chamberScaledCorrection_restrictFamily_eq_of_slice`: hence
  `E_k^*(F|_dom)(Y; ζ) = E_k^*(F|_univ)(Y; ζ)` when that slice and `0` lie in `dom`.

## References

* [NL1] *Nonlinear renormalization step* (QED3.tex at 31a47c5), prop:rgnl-scaled-correction.
-/

@[expose] public section

noncomputable section

namespace AbelianGauge

open Function Metric ExteriorAlgebra CubicalCell Parametrix ChamberDirac AffineSignedPerm
  Localization Extraction Polymer SimpleGraph MeasureTheory EuclideanSpace
  ExteriorAlgebra.WeightedEven Filter Matrix LatticeGauge LatticeGauge.Abelian

namespace Extraction

variable {T C G : Type*}

/-- **A total family is the extension by zero of its restriction to everything.** -/
theorem extendFamily_univ_restrictFamily (E : Finset C → T → ExteriorAlgebra ℂ (G → ℂ)) :
    extendFamily Set.univ (restrictFamily Set.univ E) = E := by
  funext X ζ
  rw [extendFamily_apply_of_mem _ (Set.mem_univ ζ)]
  rfl

end Extraction

section ActivityLogarithm

variable (w : Fin 4 → ℝ) (ρ : ℝ) (L : ℕ) [NeZero L] (α : ℝ) {κb : Type*} [Fintype κb]
  (bE : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L)) (M : ℕ) [NeZero M] (k K' : ℕ)
  [NeZero K'] (m q : ℝ) (αχ : Set.powersetCard (Fin 3) 1 → ℝ)
  [LinearOrder (FirstLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2)
    (Fin 3 → ZMod (L * (M * K'))))]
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
  (𝒴 Λp : Finset (Finset (Fin 3 → ZMod (L * K')))) (mₖ : ℂ)

/-- **`E_k^♯` reads the incoming activity only through its extension by zero**: incoming families
`𝓔` on `dom` and `𝓔'` on `dom'` with `ext_dom 𝓔 = ext_dom' 𝓔'` give the same `E_k^♯(m, ·)` (the
remainder of the extraction and `m(𝓔)` read `extendFamily dom 𝓔`). -/
theorem chamberActivityLogarithm_congr_extendFamily
    {dom dom' : Set ((LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ))}
    (𝓔 : Finset (Fin 3 → ZMod (L * K')) → dom →
      ExteriorAlgebra ℂ (ActivityLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2) ×ₗ
        Fin 2 → ℂ))
    (𝓔' : Finset (Fin 3 → ZMod (L * K')) → dom' →
      ExteriorAlgebra ℂ (ActivityLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2) ×ₗ
        Fin 2 → ℂ))
    (h : extendFamily dom 𝓔 = extendFamily dom' 𝓔') :
    chamberActivityLogarithm w ρ L α bE M k K' m q αχ ν' 𝒳 p₀ wW wl τf τc 𝒴 Λp mₖ 𝓔 =
      chamberActivityLogarithm w ρ L α bE M k K' m q αχ ν' 𝒳 p₀ wW wl τf τc 𝒴 Λp mₖ 𝓔' := by
  have hm : chamberMassExtraction L k M K' ν' 𝓔 = chamberMassExtraction L k M K' ν' 𝓔' := by
    simp only [chamberMassExtraction, h]
  funext X ζ
  simp only [chamberActivityLogarithm, hm, h]

/-- **`E_k^♯(F|_dom)` depends only on `F` on `dom`.** -/
theorem chamberActivityLogarithm_restrictFamily_congr
    {dom : Set ((LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ))}
    {F F' : Finset (Fin 3 → ZMod (L * K')) →
      (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ) ×
        (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ) →
      ExteriorAlgebra ℂ (ActivityLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2) ×ₗ
        Fin 2 → ℂ)}
    (hF : ∀ X, ∀ ζ ∈ dom, F X ζ = F' X ζ) :
    chamberActivityLogarithm w ρ L α bE M k K' m q αχ ν' 𝒳 p₀ wW wl τf τc 𝒴 Λp mₖ
        (restrictFamily dom F) =
      chamberActivityLogarithm w ρ L α bE M k K' m q αχ ν' 𝒳 p₀ wW wl τf τc 𝒴 Λp mₖ
        (restrictFamily dom F') := by
  have h : restrictFamily dom F = restrictFamily dom F' :=
    funext fun X ↦ funext fun ζ ↦ hF X ζ ζ.2
  rw [h]

/-- **The total-family form of `E_k^♯(F|_dom)`**: it is `E_k^♯` of the total family
`G = ext_dom(F|_dom)` (`F` on `dom`, `0` off `dom`) on the whole connection space. -/
theorem chamberActivityLogarithm_restrictFamily_eq_univ
    (dom : Set ((LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ)))
    (F : Finset (Fin 3 → ZMod (L * K')) →
      (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ) ×
        (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ) →
      ExteriorAlgebra ℂ (ActivityLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2) ×ₗ
        Fin 2 → ℂ)) :
    chamberActivityLogarithm w ρ L α bE M k K' m q αχ ν' 𝒳 p₀ wW wl τf τc 𝒴 Λp mₖ
        (restrictFamily dom F) =
      chamberActivityLogarithm w ρ L α bE M k K' m q αχ ν' 𝒳 p₀ wW wl τf τc 𝒴 Λp mₖ
        (restrictFamily Set.univ (extendFamily dom (restrictFamily dom F))) :=
  chamberActivityLogarithm_congr_extendFamily w ρ L α bE M k K' m q αχ ν' 𝒳 p₀ wW wl τf τc 𝒴 Λp
    mₖ _ _ (extendFamily_univ_restrictFamily _).symm

end ActivityLogarithm

section ScaledCorrection

variable (w : Fin 4 → ℝ) (ρ : ℝ) (L : ℕ) [NeZero L] (α : ℝ) {κb : Type*} [Fintype κb]
  (bE : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L)) (M : ℕ) [NeZero M] (k K' : ℕ)
  [NeZero K'] (m q : ℝ) (αχ : Set.powersetCard (Fin 3) 1 → ℝ)
  [LinearOrder (FirstLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2)
    (Fin 3 → ZMod (L * (M * K'))))]
  [LinearOrder (ActivityLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2))]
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
  (𝒴 Λp 𝒳' : Finset (Finset (Fin 3 → ZMod (L * K')))) (mₖ : ℂ)

/-- **`E_k^*` reads the incoming activity only through its extension by zero**: incoming families
`𝓔` on `dom` and `𝓔'` on `dom'` with `ext_dom 𝓔 = ext_dom' 𝓔'` give the same `E_k^*(m, ·)`. -/
theorem chamberScaledCorrection_congr_extendFamily
    {dom dom' : Set ((LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ))}
    (𝓔 : Finset (Fin 3 → ZMod (L * K')) → dom →
      ExteriorAlgebra ℂ (ActivityLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2) ×ₗ
        Fin 2 → ℂ))
    (𝓔' : Finset (Fin 3 → ZMod (L * K')) → dom' →
      ExteriorAlgebra ℂ (ActivityLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2) ×ₗ
        Fin 2 → ℂ))
    (h : extendFamily dom 𝓔 = extendFamily dom' 𝓔') :
    chamberScaledCorrection w ρ L α bE M k K' m q αχ ν' 𝒳 p₀ wW wl τf τc 𝒴 Λp 𝒳' mₖ 𝓔 =
      chamberScaledCorrection w ρ L α bE M k K' m q αχ ν' 𝒳 p₀ wW wl τf τc 𝒴 Λp 𝒳' mₖ 𝓔' := by
  have hm : chamberMassExtraction L k M K' ν' 𝓔 = chamberMassExtraction L k M K' ν' 𝓔' := by
    simp only [chamberMassExtraction, h]
  simp only [chamberScaledCorrection, hm, h]

/-- **`E_k^*(F|_dom)` depends only on `F` on `dom`.** -/
theorem chamberScaledCorrection_restrictFamily_congr
    {dom : Set ((LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ))}
    {F F' : Finset (Fin 3 → ZMod (L * K')) →
      (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ) ×
        (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ) →
      ExteriorAlgebra ℂ (ActivityLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2) ×ₗ
        Fin 2 → ℂ)}
    (hF : ∀ X, ∀ ζ ∈ dom, F X ζ = F' X ζ) :
    chamberScaledCorrection w ρ L α bE M k K' m q αχ ν' 𝒳 p₀ wW wl τf τc 𝒴 Λp 𝒳' mₖ
        (restrictFamily dom F) =
      chamberScaledCorrection w ρ L α bE M k K' m q αχ ν' 𝒳 p₀ wW wl τf τc 𝒴 Λp 𝒳' mₖ
        (restrictFamily dom F') := by
  have h : restrictFamily dom F = restrictFamily dom F' :=
    funext fun X ↦ funext fun ζ ↦ hF X ζ ζ.2
  rw [h]

/-- **The total-family form of `E_k^*(F|_dom)`**: it is `E_k^*` of the total family
`G = ext_dom(F|_dom)` (`F` on `dom`, `0` off `dom`) on the whole connection space. -/
theorem chamberScaledCorrection_restrictFamily_eq_univ
    (dom : Set ((LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ)))
    (F : Finset (Fin 3 → ZMod (L * K')) →
      (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ) ×
        (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ) →
      ExteriorAlgebra ℂ (ActivityLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2) ×ₗ
        Fin 2 → ℂ)) :
    chamberScaledCorrection w ρ L α bE M k K' m q αχ ν' 𝒳 p₀ wW wl τf τc 𝒴 Λp 𝒳' mₖ
        (restrictFamily dom F) =
      chamberScaledCorrection w ρ L α bE M k K' m q αχ ν' 𝒳 p₀ wW wl τf τc 𝒴 Λp 𝒳' mₖ
        (restrictFamily Set.univ (extendFamily dom (restrictFamily dom F))) :=
  chamberScaledCorrection_congr_extendFamily w ρ L α bE M k K' m q αχ ν' 𝒳 p₀ wW wl τf τc 𝒴 Λp 𝒳'
    mₖ _ _ (extendFamily_univ_restrictFamily _).symm

/-- **`E_k^*(𝓔)(Y; ζ)` reads `𝓔` only on the slice of the scaled second connection and at the zero
pair** (generalising `chamberScaledCorrection_congr_zero`, which is the case `ζ₂ = 0`): two incoming
families whose extensions by zero agree on every pair `(x, (ζ_L)₂)`, `ζ_L` the scaled connection
pair, and at `0` give the same `E_k^*(m, ·)(Y; ζ)` (`chamberFluctuationLogarithm_congr_snd`: the
remainder is read on the slice of its own second connection; the extraction at the zero pair). -/
theorem chamberScaledCorrection_congr_of_snd
    {dom dom' : Set ((LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ))}
    (𝓔 : Finset (Fin 3 → ZMod (L * K')) → dom →
      ExteriorAlgebra ℂ (ActivityLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2) ×ₗ
        Fin 2 → ℂ))
    (𝓔' : Finset (Fin 3 → ZMod (L * K')) → dom' →
      ExteriorAlgebra ℂ (ActivityLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2) ×ₗ
        Fin 2 → ℂ))
    (Y : Finset (Fin 3 → ZMod K'))
    (ζ : (LatticeLink (Fin 3 → ZMod (L * L ^ k * (M * K'))) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod (L * L ^ k * (M * K'))) (Fin 3) → ℂ))
    (h : ∀ X x, extendFamily dom 𝓔 X (x, (connectionScale L (L ^ k) (M * K') ζ).2) =
      extendFamily dom' 𝓔' X (x, (connectionScale L (L ^ k) (M * K') ζ).2))
    (h0 : ∀ X, extendFamily dom 𝓔 X 0 = extendFamily dom' 𝓔' X 0) :
    chamberScaledCorrection w ρ L α bE M k K' m q αχ ν' 𝒳 p₀ wW wl τf τc 𝒴 Λp 𝒳' mₖ 𝓔 Y ζ =
      chamberScaledCorrection w ρ L α bE M k K' m q αχ ν' 𝒳 p₀ wW wl τf τc 𝒴 Λp 𝒳' mₖ 𝓔' Y ζ := by
  have hm : chamberMassExtraction L k M K' ν' 𝓔 = chamberMassExtraction L k M K' ν' 𝓔' := by
    simp only [chamberMassExtraction, h0]
  simp only [chamberScaledCorrection, reblockFamily, hm]
  refine Finset.sum_congr rfl fun X _ ↦ congrArg _ ?_
  exact chamberFluctuationLogarithm_congr_snd fun X x ↦ by simp only [remainderFamily, h, h0]

/-- **`E_k^*(F|_dom)` is `E_k^*(F)` where the slice of the scaled second connection and the zero
pair lie in `dom`** (`chamberScaledCorrection_congr_of_snd`; a sufficient condition: `E_k^*` reads
the incoming family at photon-shifted first connections over the whole box). -/
theorem chamberScaledCorrection_restrictFamily_eq_of_slice
    {dom : Set ((LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ))}
    (F : Finset (Fin 3 → ZMod (L * K')) →
      (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ) ×
        (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ) →
      ExteriorAlgebra ℂ (ActivityLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2) ×ₗ
        Fin 2 → ℂ))
    (Y : Finset (Fin 3 → ZMod K'))
    (ζ : (LatticeLink (Fin 3 → ZMod (L * L ^ k * (M * K'))) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod (L * L ^ k * (M * K'))) (Fin 3) → ℂ))
    (hslice : ∀ x, (x, (connectionScale L (L ^ k) (M * K') ζ).2) ∈ dom) (h0 : 0 ∈ dom) :
    chamberScaledCorrection w ρ L α bE M k K' m q αχ ν' 𝒳 p₀ wW wl τf τc 𝒴 Λp 𝒳' mₖ
        (restrictFamily dom F) Y ζ =
      chamberScaledCorrection w ρ L α bE M k K' m q αχ ν' 𝒳 p₀ wW wl τf τc 𝒴 Λp 𝒳' mₖ
        (restrictFamily Set.univ F) Y ζ := by
  refine chamberScaledCorrection_congr_of_snd w ρ L α bE M k K' m q αχ ν' 𝒳 p₀ wW wl τf τc 𝒴 Λp 𝒳'
    mₖ _ _ Y ζ (fun X x ↦ ?_) fun X ↦ ?_
  · rw [extendFamily_apply_of_mem _ (hslice x), extendFamily_apply_of_mem _ (Set.mem_univ _)]
    rfl
  · rw [extendFamily_apply_of_mem _ h0, extendFamily_apply_of_mem _ (Set.mem_univ _)]
    rfl

end ScaledCorrection

end AbelianGauge
