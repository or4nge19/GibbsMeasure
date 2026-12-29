/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.FluctuationLogarithmOfFamily

/-!
# The level-zero connected logarithm at a photon fluctuation family: lift, locality, holomorphy
and norm

The statements of `LevelZeroFluctuationLogarithm` that read the torus's own photon family
`weakenedBasisFluctuation (L ^ 0) L M K M K' 0 b`, restated at a family `Z` of box coordinates and
photon parameters for the objects `levelZeroFluctuationLogarithmOf` and
`levelZeroScaledCorrectionOf` (QED3.tex 31a47c5 eq:rgnl-log-activity l.12012–12015 and
eq:rgnl-scaled-correction l.12511–12515 at `k = 0`, read at the field of eq:rgnl-weakened-photon
l.11271–11276). Each statement is its source with `Z` in the place of the torus's own family and,
where the source's proof reads a property of that family, the property as a premise on `Z`:

* `hZdep`: the coordinates read over the active `L M`-cubes (l.11586–11588; the clause `dependsOn`
  at the cube count `K = L K'`).

Nothing here is a step of the print's proof by itself: the family is a binder; the level-zero
membership at such a family is assembled from these statements.

## Main results

* `dependsOn_levelZeroFiniteActivity_of_dependsOn`,
  `dependsOn_levelZeroFiniteActivity_box_of_dependsOn`:
  the locality of the local terms at `Z` (their lift at a family continuous in the box coordinates
  is the existing `val_liftContinuous_levelZeroFiniteActivity_of_continuous`);
* `isAnalyticOn_levelZeroFluctuationLogarithmOf_of_differentiableOn`,
  `isAnalyticOn_levelZeroScaledCorrectionOf_of_isAnalyticOn`: holomorphy;
* `activityNorm_reblockFamily_levelZeroFluctuationLogarithmOf_le`,
  `activityNorm_levelZeroScaledCorrectionOf_le`: the norm `‖E_0^*‖_1^x ≤ e^{1/4-6ε}`.
-/

@[expose] public section

noncomputable section

open Finset Function Matrix ExteriorAlgebra ExteriorAlgebra.WeightedEven LatticeGauge
  LatticeGauge.Abelian CubicalCell Parametrix AffineSignedPerm

namespace AbelianGauge

open Extraction Polymer SimpleGraph EuclideanSpace MeasureTheory

section LevelZeroLogarithmOf

variable {L M K K' sc : ℕ} [NeZero L] [NeZero M] [NeZero K] [NeZero K'] {s : Type*}
  [DecidableEq s] [Fintype s] (γ : Fin 3 → Matrix s s ℂ) (w : Fin 4 → ℝ) (ρ : ℝ)
  (p : (Fin 3 → ℤ) →+ (Fin 3 → ZMod (L ^ 0 * (L * (M * K'))))) {B : Type*} [DecidableEq B]
  (β : (Fin 3 → ZMod (L ^ 0 * (L * (M * K')))) → B) (ℓ : ℕ) [NeZero ℓ] (m : ℝ)
  (Γ : Matrix s s ℂ) (bL : ℝ)
  (τ : (CubicalCell (Fin 3 → ZMod (L ^ 0 * (L * (M * K')))) (Fin 3) 1 → ℂ) →ₗ[ℂ]
    ((Fin 3 → ZMod (L ^ 0 * (L * (M * K')))) × SignedPerm (Fin 3) → ℂ))
  (q α : ℝ)

/-- **The level-zero `F(Y)` at a family reads the box coordinates only over its polymer**
(`dependsOn_levelZeroFiniteActivity_weakenedBasisFluctuation` with the family `Z`; QED3.tex
31a47c5 l.11581–11588): if `Z(·, σ')` reads only the coordinates over the cubes of `Y` whenever
the active root parameters of `σ'` have their cells in `Y` (`hZdep`), then `F(Y)` at `Z` depends
on `z` only through the `z(Υ)` whose sites lie in `M`-cubes of `Y`. -/
theorem dependsOn_levelZeroFiniteActivity_of_dependsOn
    [LinearOrder (ActivityLeg (L ^ 0 * (L * (M * K'))) sc s)] (m' : ℂ)
    (𝒳 : Finset (Finset (Fin 3 → ZMod K)))
    {κb : Type*}
    (Z : ((Fin 3 → ZMod (M * K')) × κb ⊕ NoncentralFace (Fin 3) L (M * K') → ℝ) →
      ((Fin 3 → ZMod K) ⊕ (Fin 3 → ZMod K') → ℂ) →
        LatticeLink (Fin 3 → ZMod (L ^ 0 * (L * (M * K')))) (Fin 3) → ℂ)
    (hZdep : ∀ {σ' : (Fin 3 → ZMod K) ⊕ (Fin 3 → ZMod K') → ℂ}
      {Y : Finset (Fin 3 → ZMod K)},
      (∀ c, σ' (.inr c) ≠ 0 → ∀ y, InParamCube L c y → y ∈ Y) →
      DependsOn (fun z ↦ Z z σ')
        {Υ' | ∀ x ∈ sliceBasisSites L (M * K') Υ', cubeIndex M K x ∈ Y})
    (ζ : (LatticeLink (Fin 3 → ZMod (L ^ 0 * (L * (M * K')))) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod (L ^ 0 * (L * (M * K')))) (Fin 3) → ℂ))
    (Y : Finset (Fin 3 → ZMod K)) :
    DependsOn (fun z : (Fin 3 → ZMod (M * K')) × κb ⊕ NoncentralFace (Fin 3) L (M * K') → ℝ ↦
      levelZeroFiniteActivity (sc := sc) γ w ρ p β ℓ m Γ bL τ q α L m'
        (Z z) 𝒳 ζ Y)
      {Υ | ∀ x ∈ sliceBasisSites L (M * K') Υ, cubeIndex M K x ∈ Y} := by
  intro z z' hzz
  unfold levelZeroFiniteActivity
  refine finiteActivity_congr fun X₂ _ P₂ _ hX₂ ↦ firstActivity_congr
    fun i X₁ _ P₁ _ hX₁ σ hσ ↦ ?_
  have hsub : ∀ ⦃r⦄, σ r ≠ 0 → Polymer.weakeningCells L r ⊆ Y := by
    intro r hr u hu
    rw [← hX₂, ← hX₁]
    refine mem_union_left _ ?_
    by_cases hr₀ : r ∈ ({r | Polymer.weakeningCells L r ⊆ X₁} : Finset _)
    · exact mem_union_left _ ((mem_filter.1 hr₀).2 hu)
    · have hrP : r ∈ P₁ := by
        by_contra hrP
        exact hr (hσ r fun h ↦ (mem_union.1 h).elim hr₀ hrP)
      exact mem_union_right _ (mem_biUnion.2 ⟨r, hrP, hu⟩)
  have hZ : Z z (fun j ↦ σ (.inl j)) =
      Z z' (fun j ↦ σ (.inl j)) :=
    hZdep (Y := Y)
      (fun c hc u hu ↦ hsub (r := .inl (.inr c)) hc (mem_filter.2 ⟨mem_univ _, hu⟩)) hzz
  exact congrArg _ (levelZeroFirstFamily_congr γ w ρ p q i X₁ hZ)

/-- **The locality in the box coordinates in the form of the assembly at `k = 0`, at a
family** (`dependsOn_levelZeroFiniteActivity_box` with the family `Z` and its premise `hZdep`): for
labels `lblk Υ` that are `M`-cubes of sites of `Υ`, `F(Y)` at `Z` as a function of the box point
depends only on the `z(Υ)` with `lblk Υ ∈ Y`. -/
theorem dependsOn_levelZeroFiniteActivity_box_of_dependsOn
    [LinearOrder (ActivityLeg (L ^ 0 * (L * (M * K'))) sc s)] (m' : ℂ)
    (𝒳 : Finset (Finset (Fin 3 → ZMod K)))
    {κb : Type*}
    (Z : ((Fin 3 → ZMod (M * K')) × κb ⊕ NoncentralFace (Fin 3) L (M * K') → ℝ) →
      ((Fin 3 → ZMod K) ⊕ (Fin 3 → ZMod K') → ℂ) →
        LatticeLink (Fin 3 → ZMod (L ^ 0 * (L * (M * K')))) (Fin 3) → ℂ)
    (hZdep : ∀ {σ' : (Fin 3 → ZMod K) ⊕ (Fin 3 → ZMod K') → ℂ}
      {Y : Finset (Fin 3 → ZMod K)},
      (∀ c, σ' (.inr c) ≠ 0 → ∀ y, InParamCube L c y → y ∈ Y) →
      DependsOn (fun z ↦ Z z σ')
        {Υ' | ∀ x ∈ sliceBasisSites L (M * K') Υ', cubeIndex M K x ∈ Y})
    (p₀ : ℝ)
    (lblk : (Fin 3 → ZMod (M * K')) × κb ⊕ NoncentralFace (Fin 3) L (M * K') → Fin 3 → ZMod K)
    (hlblk : ∀ Υ, ∃ x ∈ sliceBasisSites L (M * K') Υ, cubeIndex M K x = lblk Υ)
    (ζ : (LatticeLink (Fin 3 → ZMod (L ^ 0 * (L * (M * K')))) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod (L ^ 0 * (L * (M * K')))) (Fin 3) → ℂ))
    (Y : Finset (Fin 3 → ZMod K)) :
    DependsOn (fun z : (∀ _ : (Fin 3 → ZMod (M * K')) × κb ⊕ NoncentralFace (Fin 3) L (M * K'),
        Set.Icc (-p₀) p₀) ↦
      levelZeroFiniteActivity (sc := sc) γ w ρ p β ℓ m Γ bL τ q α L m'
        (Z fun c ↦ (z c : ℝ)) 𝒳 ζ Y)
      (lblk ⁻¹' (Y : Set (Fin 3 → ZMod K))) := fun z z' hzz ↦
  dependsOn_levelZeroFiniteActivity_of_dependsOn γ w ρ p β ℓ m Γ bL τ q α m' 𝒳 Z
    hZdep ζ Y fun Υ hΥ ↦ by
      obtain ⟨x, hx, hxl⟩ := hlblk Υ
      have := hzz Υ (by rw [Set.mem_preimage, ← hxl]; exact hΥ x hx)
      rw [this]

/-- **`E_0^#` at a family is holomorphic in the connection pair, given holomorphic local
terms** (`isAnalyticOn_levelZeroFluctuationLogarithm_of_differentiableOn` with the family `Z`;
reduction to the three premises `hFb`, `hFv`, `hFd` on the local terms at `Z`, as its source):
under `κ ≥ 7κ₀ + 7` and `c_S e^{1/4-5ε} ≤ 1`, every coefficient of `E_0^#(X; ζ)` at `Z` is
holomorphic on `U`. -/
theorem isAnalyticOn_levelZeroFluctuationLogarithmOf_of_differentiableOn
    [LinearOrder (ActivityLeg (L ^ 0 * (L * (M * K'))) sc s)]
    [LinearOrder (ChamberSite (L ^ 0 * (L * (M * K'))) × s)] (m' : ℂ)
    (𝒳 : Finset (Finset (Fin 3 → ZMod K))) {κb : Type*} [Fintype κb]
    (Z : ((Fin 3 → ZMod (M * K')) × κb ⊕ NoncentralFace (Fin 3) L (M * K') → ℝ) →
      ((Fin 3 → ZMod K) ⊕ (Fin 3 → ZMod K') → ℂ) →
        LatticeLink (Fin 3 → ZMod (L ^ 0 * (L * (M * K')))) (Fin 3) → ℂ)
    (p₀ : ℝ) [Fact (0 < p₀)]
    (wl : ActivityLeg (L ^ 0 * (L * (M * K'))) sc s ×ₗ Fin 2 → ℝ) [Fact (∀ j, 0 < wl j)]
    [Fact (∀ g, 0 < Sum.elim (fun _ ↦ Real.sqrt 48) wl
      (ofLex g : ((ChamberSite (L ^ 0 * (L * (M * K'))) × s) ×ₗ Fin 2) ⊕ _))]
    {𝒴 : Finset (Finset (Fin 3 → ZMod K))}
    (h𝒴 : ∀ Y ∈ 𝒴, ((cubeWallGraph (Fin 3) (ZMod K)).induce
      (Y : Set (Fin 3 → ZMod K))).Connected)
    {U : Set ((LatticeLink (Fin 3 → ZMod (L ^ 0 * (L * (M * K')))) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod (L ^ 0 * (L * (M * K')))) (Fin 3) → ℂ))} (hU : IsOpen U)
    {κ e ε : ℝ} (hκ : 7 * decay₀ + 7 ≤ κ) (he : 0 < e)
    (hcS : 10 ^ 5 * sizeConst ^ 5 * count₀ ^ 5 * Real.exp (6 * κ) * e ^ (1 / 4 - 5 * ε) ≤ 1)
    (hFb : ∀ ζ ∈ U, ∀ Y ∈ 𝒴,
      ∀ z : (∀ _ : (Fin 3 → ZMod (M * K')) × κb ⊕ NoncentralFace (Fin 3) L (M * K'),
        Set.Icc (-p₀) p₀),
      weightedCoeffNorm (((Pi.basisFun ℂ ((ChamberSite (L ^ 0 * (L * (M * K'))) × s) ×ₗ Fin 2)).prod
          (Pi.basisFun ℂ (ActivityLeg (L ^ 0 * (L * (M * K'))) sc s ×ₗ Fin 2))).reindex toLex)
        (fun g ↦ Sum.elim (fun _ ↦ Real.sqrt 48) wl (ofLex g))
        (levelZeroFiniteActivity γ w ρ p β ℓ m Γ bL τ q α L m'
          (Z fun c ↦ (z c : ℝ)) 𝒳 ζ Y) ≤
        36 * sizeConst ^ 2 * count₀ ^ 2 * e ^ (1 / 4 - 5 * ε) *
          Real.exp (-(κ - 2 * decay₀ - 2) * size K Y))
    (hFv : ∀ ζ ∈ U, ∀ Y ∈ 𝒴,
      ∀ z : (∀ _ : (Fin 3 → ZMod (M * K')) × κb ⊕ NoncentralFace (Fin 3) L (M * K'),
        Set.Icc (-p₀) p₀),
      val (((Pi.basisFun ℂ ((ChamberSite (L ^ 0 * (L * (M * K'))) × s) ×ₗ Fin 2)).prod
          (Pi.basisFun ℂ (ActivityLeg (L ^ 0 * (L * (M * K'))) sc s ×ₗ Fin 2))).reindex toLex)
        (fun g ↦ Sum.elim (fun _ ↦ Real.sqrt 48) wl (ofLex g))
        (liftContinuous _ _ (fun z : ∀ _ : (Fin 3 → ZMod (M * K')) × κb ⊕
            NoncentralFace (Fin 3) L (M * K'), Set.Icc (-p₀) p₀ ↦
          levelZeroFiniteActivity γ w ρ p β ℓ m Γ bL τ q α L m'
          (Z fun c ↦ (z c : ℝ)) 𝒳 ζ Y) z) =
        levelZeroFiniteActivity γ w ρ p β ℓ m Γ bL τ q α L m'
          (Z fun c ↦ (z c : ℝ)) 𝒳 ζ Y)
    (hFd : ∀ Y ∈ 𝒴,
      ∀ (z : ∀ _ : (Fin 3 → ZMod (M * K')) × κb ⊕ NoncentralFace (Fin 3) L (M * K'),
        Set.Icc (-p₀) p₀) S,
      DifferentiableOn ℂ (fun ζ ↦ (((Pi.basisFun ℂ ((ChamberSite (L ^ 0 * (L * (M * K'))) × s) ×ₗ
          Fin 2)).prod (Pi.basisFun ℂ (ActivityLeg (L ^ 0 * (L * (M * K'))) sc s ×ₗ
            Fin 2))).reindex toLex).ExteriorAlgebra.repr
        (levelZeroFiniteActivity γ w ρ p β ℓ m Γ bL τ q α L m'
          (Z fun c ↦ (z c : ℝ)) 𝒳 ζ Y) S) U)
    {Λ : Finset (Finset (Fin 3 → ZMod K))}
    (hΛ : ∀ Y, Y ∈ Λ ↔ ((cubeWallGraph (Fin 3) (ZMod K)).induce
      (Y : Set (Fin 3 → ZMod K))).Connected) :
    IsAnalyticOn U fun X ζ ↦ levelZeroFluctuationLogarithmOf γ w ρ p β ℓ m Γ bL τ q α m' 𝒳 Z p₀ wl
      𝒴 Λ X ζ := by
  have hν : ∀ t : ChamberSite (L ^ 0 * (L * (M * K'))) × s,
      ‖((((fun _ ↦ Units.mk0 (48⁻¹ : ℂ) inv_fortyEight_ne_zero :
        ChamberSite (L ^ 0 * (L * (M * K'))) × s → ℂˣ) t)⁻¹ : ℂˣ) : ℂ)‖ ≤
        Real.sqrt 48 ^ 2 := fun t ↦ by
    rw [Real.sq_sqrt (by norm_num)]
    simp
  have hc0 : 0 ≤ count₀ := by rw [count₀]; positivity
  have ht : 0 ≤ e ^ (1 / 4 - 5 * ε) := Real.rpow_nonneg he.le _
  have hH0 : 0 ≤ 36 * sizeConst ^ 2 * count₀ ^ 2 * e ^ (1 / 4 - 5 * ε) := by
    rw [sizeConst]
    positivity
  have hH : ∀ Y, 0 ≤ 36 * sizeConst ^ 2 * count₀ ^ 2 * e ^ (1 / 4 - 5 * ε) *
      Real.exp (-(κ - 2 * decay₀ - 2) * size K Y) := fun Y ↦ by positivity
  have hκ₀0 : 0 ≤ decay₀ := by
    rw [decay₀]
    exact mul_nonneg (by norm_num) (Real.log_nonneg (by norm_num))
  obtain ⟨h1, h2, h3⟩ := cluster_smallness_of_smallCharge (c_X := sizeConst) (κ₀ := decay₀)
    (K₀ := count₀) rfl rfl rfl hκ ht rfl hcS
  intro X S
  exact differentiableOn_repr_fluctuationActivity _ wl (Real.sqrt 48)
    (fun _ ↦ Units.mk0 (48⁻¹ : ℂ) inv_fortyEight_ne_zero)
    (fun _ : (Fin 3 → ZMod (M * K')) × κb ⊕ NoncentralFace (Fin 3) L (M * K') ↦
      ProbabilityTheory.boxGaussian p₀) (Real.sqrt_nonneg _) hν
    (sup := (Subtype.val : 𝒴 → Finset (Fin 3 → ZMod K)))
    (V := fun ζ Y ↦ liftContinuous _ _ fun z ↦
      levelZeroFiniteActivity γ w ρ p β ℓ m Γ bL τ q α L m'
        (Z fun c ↦ (z c : ℝ)) 𝒳 ζ Y)
    (fun t ↦ h𝒴 t.1 t.2) Subtype.val_injective hU
    (fun t ↦ differentiableOn_liftContinuous hU
      (fun ζ hζ ↦ ⟨_, Filter.eventually_of_mem (hU.mem_nhds hζ) fun ζ' hζ' z ↦
        hFb ζ' hζ' t.1 t.2 z⟩)
      (fun ζ hζ z ↦ hFv ζ hζ t.1 t.2 z) (fun z S ↦ hFd t.1 t.2 z S))
    (c_X := sizeConst) (κ₀ := decay₀) (K₀ := count₀) rfl rfl rfl hH0
    (fun ζ hζ t ↦ norm_liftContinuous_le (hH t.1) (hFb ζ hζ t.1 t.2))
    (by linarith only [hκ, hκ₀0]) h1 h2 h3 hΛ X S

end LevelZeroLogarithmOf

section LevelZeroScaledOf

variable {L M K' : ℕ} [NeZero L] [NeZero M] [NeZero K']

/-- **`E_0^*` at a family is holomorphic where `E_0^#` at the family is**
(`isAnalyticOn_levelZeroScaledCorrection_of_isAnalyticOn` with the family `Z`): if `E_0^#` at `Z`
is analytic on `U` and the connection scaling followed by `𝒜 ↦ 𝒜 + A_χ` maps `dom'` into `U`,
every coefficient of `E_0^*(Y; ·)` at `Z` is holomorphic on `dom'`. -/
theorem isAnalyticOn_levelZeroScaledCorrectionOf_of_isAnalyticOn
    (γ : Fin 3 → Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ)
    (w : Fin 4 → ℝ) (ρ : ℝ) (p : (Fin 3 → ℤ) →+ (Fin 3 → ZMod (L ^ 0 * (L * (M * K')))))
    {B : Type*} [DecidableEq B] (β : (Fin 3 → ZMod (L ^ 0 * (L * (M * K')))) → B) (ℓ : ℕ)
    [NeZero ℓ] (m : ℝ) (Γ : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ) (bL : ℝ)
    (τ : (CubicalCell (Fin 3 → ZMod (L ^ 0 * (L * (M * K')))) (Fin 3) 1 → ℂ) →ₗ[ℂ]
      ((Fin 3 → ZMod (L ^ 0 * (L * (M * K')))) × SignedPerm (Fin 3) → ℂ))
    (q α : ℝ) (αχ : Set.powersetCard (Fin 3) 1 → ℝ)
    [LinearOrder (ActivityLeg (L ^ 0 * (L * (M * K'))) (L ^ 0 * M) (Fin 2 ⊕ Fin 2))]
    [LinearOrder (ActivityLeg (L * L ^ 0 * (M * K')) (L * L ^ 0 * M) (Fin 2 ⊕ Fin 2))]
    [LinearOrder (ChamberSite (L ^ 0 * (L * (M * K'))) × (Fin 2 ⊕ Fin 2))] (m' : ℂ)
    (𝒳 : Finset (Finset (Fin 3 → ZMod (L * K')))) {κb : Type*} [Fintype κb]
    (Z : ((Fin 3 → ZMod (M * K')) × κb ⊕ NoncentralFace (Fin 3) L (M * K') → ℝ) →
      ((Fin 3 → ZMod (L * K')) ⊕ (Fin 3 → ZMod K') → ℂ) →
        LatticeLink (Fin 3 → ZMod (L ^ 0 * (L * (M * K')))) (Fin 3) → ℂ)
    (p₀ : ℝ) [Fact (0 < p₀)]
    (wl : ActivityLeg (L ^ 0 * (L * (M * K'))) (L ^ 0 * M) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 → ℝ)
    [Fact (∀ j, 0 < wl j)]
    [Fact (∀ g, 0 < Sum.elim (fun _ ↦ Real.sqrt 48) wl
      (ofLex g : ((ChamberSite (L ^ 0 * (L * (M * K'))) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2) ⊕ _))]
    (𝒴 Λ 𝒳' : Finset (Finset (Fin 3 → ZMod (L * K'))))
    {U : Set ((LatticeLink (Fin 3 → ZMod (L ^ 0 * (L * (M * K')))) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod (L ^ 0 * (L * (M * K')))) (Fin 3) → ℂ))}
    (hE : IsAnalyticOn U fun X ζ ↦ levelZeroFluctuationLogarithmOf γ w ρ p β ℓ m Γ bL τ q α m' 𝒳 Z
      p₀
      wl 𝒴 Λ X ζ)
    {dom' : Set ((LatticeLink (Fin 3 → ZMod (L * L ^ 0 * (M * K'))) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod (L * L ^ 0 * (M * K'))) (Fin 3) → ℂ))}
    (hscale : ∀ ζ ∈ dom', ((connectionScale L (L ^ 0) (M * K') ζ).1 +
      (fun l ↦ ((CubicalCochain.seam (n := fun _ ↦ L ^ 0 * (L * (M * K'))) αχ
          (LatticeLink.equivCubicalCell l) : ℝ) : ℂ)), (connectionScale L (L ^ 0) (M * K') ζ).2) ∈
        U) :
    IsAnalyticOn dom'
      (levelZeroScaledCorrectionOf γ w ρ p β ℓ m Γ bL τ q α αχ m' 𝒳 Z p₀ wl 𝒴 Λ 𝒳') := by
  have hE' := hE.comp_add_fst (fun l ↦ ((CubicalCochain.seam (n := fun _ ↦ L ^ 0 * (L * (M * K')))
    αχ (LatticeLink.equivCubicalCell l) : ℝ) : ℂ))
  have hs : Set.MapsTo (connectionScale L (L ^ 0) (M * K')) dom'
      {p : (LatticeLink (Fin 3 → ZMod (L ^ 0 * (L * (M * K')))) (Fin 3) → ℂ) ×
        (LatticeLink (Fin 3 → ZMod (L ^ 0 * (L * (M * K')))) (Fin 3) → ℂ) |
        (p.1 + (fun l ↦ ((CubicalCochain.seam (n := fun _ ↦ L ^ 0 * (L * (M * K'))) αχ
          (LatticeLink.equivCubicalCell l) : ℝ) : ℂ)), p.2) ∈ U} := hscale
  unfold levelZeroScaledCorrectionOf
  exact isAnalyticOn_reblockFamily _ _ _
    (differentiable_connectionScale L (L ^ 0) (M * K')).differentiableOn hs hE'

/-- **The norm of the reblocked `E_0^#` at a family** (`activityNorm_reblockFamily_
levelZeroFluctuationLogarithm_le` with the family `Z` and its locality premise `hZdep`): under the
bound `hFb` of the local terms at `Z` and the smallness conditions of the source, the reblocked
`E_0^#` at `Z` has norm at most `e^{1/4-6ε}`. -/
theorem activityNorm_reblockFamily_levelZeroFluctuationLogarithmOf_le {sc Kc : ℕ} [NeZero Kc]
    {s : Type*} [DecidableEq s] [Fintype s] (γ : Fin 3 → Matrix s s ℂ) (w : Fin 4 → ℝ) (ρ : ℝ)
    (p : (Fin 3 → ℤ) →+ (Fin 3 → ZMod (L ^ 0 * (L * (M * K'))))) {B : Type*} [DecidableEq B]
    (β : (Fin 3 → ZMod (L ^ 0 * (L * (M * K')))) → B) (ℓ : ℕ) [NeZero ℓ] (m : ℝ)
    (Γ : Matrix s s ℂ) (bL : ℝ)
    (τ : (CubicalCell (Fin 3 → ZMod (L ^ 0 * (L * (M * K')))) (Fin 3) 1 → ℂ) →ₗ[ℂ]
      ((Fin 3 → ZMod (L ^ 0 * (L * (M * K')))) × SignedPerm (Fin 3) → ℂ)) (q α : ℝ)
    [LinearOrder (ActivityLeg (L ^ 0 * (L * (M * K'))) sc s)]
    [LinearOrder (ChamberSite (L ^ 0 * (L * (M * K'))) × s)] (m' : ℂ)
    (𝒳 : Finset (Finset (Fin 3 → ZMod (L * Kc)))) {κb : Type*} [Fintype κb]
    (Z : ((Fin 3 → ZMod (M * K')) × κb ⊕ NoncentralFace (Fin 3) L (M * K') → ℝ) →
      ((Fin 3 → ZMod (L * Kc)) ⊕ (Fin 3 → ZMod K') → ℂ) →
        LatticeLink (Fin 3 → ZMod (L ^ 0 * (L * (M * K')))) (Fin 3) → ℂ)
    (hZdep : ∀ {σ' : (Fin 3 → ZMod (L * Kc)) ⊕ (Fin 3 → ZMod K') → ℂ}
      {Y : Finset (Fin 3 → ZMod (L * Kc))},
      (∀ c, σ' (.inr c) ≠ 0 → ∀ y, InParamCube L c y → y ∈ Y) →
      DependsOn (fun z ↦ Z z σ')
        {Υ' | ∀ x ∈ sliceBasisSites L (M * K') Υ', cubeIndex M (L * Kc) x ∈ Y})
    (p₀ : ℝ) [Fact (0 < p₀)]
    (wl : ActivityLeg (L ^ 0 * (L * (M * K'))) sc s ×ₗ Fin 2 → ℝ) [Fact (∀ j, 0 < wl j)]
    [Fact (∀ g, 0 < Sum.elim (fun _ ↦ Real.sqrt 48) wl
      (ofLex g : ((ChamberSite (L ^ 0 * (L * (M * K'))) × s) ×ₗ Fin 2) ⊕ _))]
    {𝒴 : Finset (Finset (Fin 3 → ZMod (L * Kc)))}
    (h𝒴 : ∀ Y ∈ 𝒴, ((cubeWallGraph (Fin 3) (ZMod (L * Kc))).induce
      (Y : Set (Fin 3 → ZMod (L * Kc)))).Connected)
    {Λ : Finset (Finset (Fin 3 → ZMod (L * Kc)))}
    (hΛ : ∀ Y, Y ∈ Λ ↔ ((cubeWallGraph (Fin 3) (ZMod (L * Kc))).induce
      (Y : Set (Fin 3 → ZMod (L * Kc)))).Connected)
    {𝒳' : Finset (Finset (Fin 3 → ZMod (L * Kc)))}
    (h𝒳' : ∀ X ∈ 𝒳', ((cubeWallGraph (Fin 3) (ZMod (L * Kc))).induce
      (X : Set (Fin 3 → ZMod (L * Kc)))).Connected)
    {D' : Type*} [NormedAddCommGroup D'] [NormedSpace ℂ D']
    (scale : D' → (LatticeLink (Fin 3 → ZMod (L ^ 0 * (L * (M * K')))) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod (L ^ 0 * (L * (M * K')))) (Fin 3) → ℂ)) {dom' : Set D'}
    (hsK : sc * (L * Kc) = L ^ 0 * (L * (M * K'))) (hsc : 0 < sc)
    (lblk : (Fin 3 → ZMod (M * K')) × κb ⊕ NoncentralFace (Fin 3) L (M * K') →
      Fin 3 → ZMod (L * Kc))
    (hlblk : ∀ Υ, ∃ x ∈ sliceBasisSites L (M * K') Υ, cubeIndex M (L * Kc) x = lblk Υ)
    {κ e ε : ℝ} (hκ : 7 * decay₀ + 7 ≤ κ) (he : 0 < e)
    (hcS : 10 ^ 5 * sizeConst ^ 5 * count₀ ^ 5 * Real.exp (6 * κ) * e ^ (1 / 4 - 5 * ε) ≤ 1)
    (hFb : ∀ ζ ∈ dom', ∀ Y ∈ 𝒴,
      ∀ z : (∀ _ : (Fin 3 → ZMod (M * K')) × κb ⊕ NoncentralFace (Fin 3) L (M * K'),
        Set.Icc (-p₀) p₀),
      weightedCoeffNorm (((Pi.basisFun ℂ ((ChamberSite (L ^ 0 * (L * (M * K'))) × s) ×ₗ
          Fin 2)).prod (Pi.basisFun ℂ (ActivityLeg (L ^ 0 * (L * (M * K'))) sc s ×ₗ
            Fin 2))).reindex toLex)
        (fun g ↦ Sum.elim (fun _ ↦ Real.sqrt 48) wl (ofLex g))
        (levelZeroFiniteActivity γ w ρ p β ℓ m Γ bL τ q α L m'
          (Z fun c ↦ (z c : ℝ)) 𝒳
          (scale ζ) Y) ≤
        36 * sizeConst ^ 2 * count₀ ^ 2 * e ^ (1 / 4 - 5 * ε) *
          Real.exp (-(κ - 2 * decay₀ - 2) * size (L * Kc) Y))
    {J : Type*} [Fintype J] [LinearOrder J]
    (f : (ActivityLeg (L ^ 0 * (L * (M * K'))) sc s ×ₗ Fin 2 → ℂ) →ₗ[ℂ] (J → ℂ))
    {w' : J → ℝ} (hw' : 0 ≤ w')
    (hf : ∀ g, weightedCoeffNorm (Pi.basisFun ℂ J) w' (ExteriorAlgebra.ι ℂ (f (Pi.basisFun ℂ
      (ActivityLeg (L ^ 0 * (L * (M * K'))) sc s ×ₗ Fin 2) g))) ≤ wl g)
    (hLκ : κ ≤ L * (κ - 6 * decay₀ - 4) - 1)
    (hcSL : 10 ^ 5 * sizeConst ^ 5 * count₀ ^ 5 * Real.exp (6 * κ) * L ^ 3 * e ^ ε ≤ 1) :
    activityNorm w' κ (size Kc) dom' (reblockFamily 𝒳' (fun X ↦ X.image (torusCoarse L Kc)) f
      scale (fun X ζ ↦ levelZeroFluctuationLogarithmOf γ w ρ p β ℓ m Γ bL τ q α m' 𝒳 Z p₀ wl 𝒴 Λ
        X ζ)) ≤
      ENNReal.ofReal (e ^ (1 / 4 - 6 * ε)) := by
  have hν : ∀ t : ChamberSite (L ^ 0 * (L * (M * K'))) × s,
      ‖((((fun _ ↦ Units.mk0 (48⁻¹ : ℂ) inv_fortyEight_ne_zero :
        ChamberSite (L ^ 0 * (L * (M * K'))) × s → ℂˣ) t)⁻¹ : ℂˣ) : ℂ)‖ ≤
        Real.sqrt 48 ^ 2 := fun t ↦ by
    rw [Real.sq_sqrt (by norm_num)]
    simp
  have hc0 : 0 ≤ count₀ := by rw [count₀]; positivity
  have hH : ∀ Y, 0 ≤ 36 * sizeConst ^ 2 * count₀ ^ 2 * e ^ (1 / 4 - 5 * ε) *
      Real.exp (-(κ - 2 * decay₀ - 2) * size (L * Kc) Y) := fun Y ↦ by
    have := Real.rpow_nonneg he.le (1 / 4 - 5 * ε)
    positivity
  exact activityNorm_reblockFamily_fluctuationActivity_le wl (Real.sqrt 48)
    (fun _ ↦ Units.mk0 (48⁻¹ : ℂ) inv_fortyEight_ne_zero)
    (fun _ : (Fin 3 → ZMod (M * K')) × κb ⊕ NoncentralFace (Fin 3) L (M * K') ↦
      ProbabilityTheory.boxGaussian p₀) scale (Real.sqrt_nonneg _) hν
    (fun v : ChamberSite (L ^ 0 * (L * (M * K'))) × s ↦ cubeIndex sc (L * Kc) v.1.1) lblk
    (sup := (Subtype.val : 𝒴 → Finset (Fin 3 → ZMod (L * Kc))))
    (V := fun ζ Y ↦ liftContinuous _ _ fun z ↦
      levelZeroFiniteActivity γ w ρ p β ℓ m Γ bL τ q α L m'
        (Z fun c ↦ (z c : ℝ)) 𝒳 ζ Y)
    (fun t ↦ h𝒴 t.1 t.2) Subtype.val_injective
    (fun ζ _ t ↦ liftContinuous_mem_fieldLocal _ wl (Real.sqrt 48) _ lblk t.1
      (fun _ ↦ levelZeroFiniteActivity_mem_localSubalgebra γ w ρ p β ℓ m Γ bL τ q α L hsK hsc m'
        _ 𝒳 _ t.1)
      (dependsOn_levelZeroFiniteActivity_box_of_dependsOn (sc := sc) γ w ρ p β ℓ m Γ bL τ q α m' 𝒳
        Z hZdep p₀
        lblk hlblk (scale ζ) t.1)) hκ he hcS
    (fun ζ hζ t ↦ norm_liftContinuous_le (hH t.1) (hFb ζ hζ t.1 t.2)) hΛ h𝒳' f hw' hf hLκ hcSL

/-- **`‖E_0^*‖_1^x ≤ e^{1/4-6ε}` at a family** (`activityNorm_levelZeroScaledCorrection_le`
with the family `Z` and its locality premise `hZdep`): under the bound `hFb` of the local terms at
`Z` at the scaled connections and the source's conditions, the level-zero scaled correction at `Z`
has norm at most `e^{1/4-6ε}` on `dom'`. -/
theorem activityNorm_levelZeroScaledCorrectionOf_le
    (γ : Fin 3 → Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ)
    (w : Fin 4 → ℝ) (ρ : ℝ) (p : (Fin 3 → ℤ) →+ (Fin 3 → ZMod (L ^ 0 * (L * (M * K')))))
    {B : Type*} [DecidableEq B] (β : (Fin 3 → ZMod (L ^ 0 * (L * (M * K')))) → B) (ℓ : ℕ)
    [NeZero ℓ] (m : ℝ) (Γ : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ) (bL : ℝ)
    (τ : (CubicalCell (Fin 3 → ZMod (L ^ 0 * (L * (M * K')))) (Fin 3) 1 → ℂ) →ₗ[ℂ]
      ((Fin 3 → ZMod (L ^ 0 * (L * (M * K')))) × SignedPerm (Fin 3) → ℂ))
    (q α : ℝ) (αχ : Set.powersetCard (Fin 3) 1 → ℝ)
    [LinearOrder (ActivityLeg (L ^ 0 * (L * (M * K'))) (L ^ 0 * M) (Fin 2 ⊕ Fin 2))]
    [LinearOrder (ActivityLeg (L * L ^ 0 * (M * K')) (L * L ^ 0 * M) (Fin 2 ⊕ Fin 2))]
    [LinearOrder (ChamberSite (L ^ 0 * (L * (M * K'))) × (Fin 2 ⊕ Fin 2))] (m' : ℂ)
    (𝒳 : Finset (Finset (Fin 3 → ZMod (L * K')))) {κb : Type*} [Fintype κb]
    (Z : ((Fin 3 → ZMod (M * K')) × κb ⊕ NoncentralFace (Fin 3) L (M * K') → ℝ) →
      ((Fin 3 → ZMod (L * K')) ⊕ (Fin 3 → ZMod K') → ℂ) →
        LatticeLink (Fin 3 → ZMod (L ^ 0 * (L * (M * K')))) (Fin 3) → ℂ)
    (hZdep : ∀ {σ' : (Fin 3 → ZMod (L * K')) ⊕ (Fin 3 → ZMod K') → ℂ}
      {Y : Finset (Fin 3 → ZMod (L * K'))},
      (∀ c, σ' (.inr c) ≠ 0 → ∀ y, InParamCube L c y → y ∈ Y) →
      DependsOn (fun z ↦ Z z σ')
        {Υ' | ∀ x ∈ sliceBasisSites L (M * K') Υ', cubeIndex M (L * K') x ∈ Y})
    (p₀ : ℝ) [Fact (0 < p₀)]
    (wl : ActivityLeg (L ^ 0 * (L * (M * K'))) (L ^ 0 * M) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 → ℝ)
    [Fact (∀ j, 0 < wl j)]
    [Fact (∀ g, 0 < Sum.elim (fun _ ↦ Real.sqrt 48) wl
      (ofLex g : ((ChamberSite (L ^ 0 * (L * (M * K'))) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2) ⊕ _))]
    {𝒴 : Finset (Finset (Fin 3 → ZMod (L * K')))}
    (h𝒴 : ∀ Y ∈ 𝒴, ((cubeWallGraph (Fin 3) (ZMod (L * K'))).induce
      (Y : Set (Fin 3 → ZMod (L * K')))).Connected)
    {Λ : Finset (Finset (Fin 3 → ZMod (L * K')))}
    (hΛ : ∀ Y, Y ∈ Λ ↔ ((cubeWallGraph (Fin 3) (ZMod (L * K'))).induce
      (Y : Set (Fin 3 → ZMod (L * K')))).Connected)
    {𝒳' : Finset (Finset (Fin 3 → ZMod (L * K')))}
    (h𝒳' : ∀ X ∈ 𝒳', ((cubeWallGraph (Fin 3) (ZMod (L * K'))).induce
      (X : Set (Fin 3 → ZMod (L * K')))).Connected)
    (hL4 : 4 ≤ L)
    (lblk : (Fin 3 → ZMod (M * K')) × κb ⊕ NoncentralFace (Fin 3) L (M * K') →
      Fin 3 → ZMod (L * K'))
    (hlblk : ∀ Υ, ∃ x ∈ sliceBasisSites L (M * K') Υ, cubeIndex M (L * K') x = lblk Υ)
    {κ e ε : ℝ} (hκ : 7 * decay₀ + 7 ≤ κ) (he : 0 < e) (hα : 0 ≤ α) (hε : ε ≤ 1 / 4)
    (hwl : ∀ g, wl g = activityLegWeight (e ^ (-1 / 4 : ℝ) / 4) (e ^ (-1 / 4 + ε) / 4) (ofLex g).1)
    (hcS : 10 ^ 5 * sizeConst ^ 5 * count₀ ^ 5 * Real.exp (6 * κ) * e ^ (1 / 4 - 5 * ε) ≤ 1)
    (hLκ : κ ≤ L * (κ - 6 * decay₀ - 4) - 1)
    (hcSL : 10 ^ 5 * sizeConst ^ 5 * count₀ ^ 5 * Real.exp (6 * κ) * L ^ 3 * e ^ ε ≤ 1)
    {dom' : Set ((LatticeLink (Fin 3 → ZMod (L * L ^ 0 * (M * K'))) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod (L * L ^ 0 * (M * K'))) (Fin 3) → ℂ))}
    (hFb : ∀ ζ ∈ dom', ∀ Y ∈ 𝒴,
      ∀ z : (∀ _ : (Fin 3 → ZMod (M * K')) × κb ⊕ NoncentralFace (Fin 3) L (M * K'),
        Set.Icc (-p₀) p₀),
      weightedCoeffNorm (((Pi.basisFun ℂ ((ChamberSite (L ^ 0 * (L * (M * K'))) ×
          (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2)).prod (Pi.basisFun ℂ (ActivityLeg (L ^ 0 * (L * (M * K')))
            (L ^ 0 * M) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2))).reindex toLex)
        (fun g ↦ Sum.elim (fun _ ↦ Real.sqrt 48) wl (ofLex g))
        (levelZeroFiniteActivity γ w ρ p β ℓ m Γ bL τ q α L m'
          (Z fun c ↦ (z c : ℝ)) 𝒳
          ((connectionScale L (L ^ 0) (M * K') ζ).1 +
            (fun l ↦ ((CubicalCochain.seam (n := fun _ ↦ L ^ 0 * (L * (M * K'))) αχ
              (LatticeLink.equivCubicalCell l) : ℝ) : ℂ)), (connectionScale L (L ^ 0) (M * K') ζ).2)
          Y) ≤
        36 * sizeConst ^ 2 * count₀ ^ 2 * e ^ (1 / 4 - 5 * ε) *
          Real.exp (-(κ - 2 * decay₀ - 2) * size (L * K') Y)) :
    activityNorm (fun j : ActivityLeg (L * L ^ 0 * (M * K')) (L * L ^ 0 * M) (Fin 2 ⊕ Fin 2) ×ₗ
        Fin 2 ↦ activityLegWeight (((L : ℝ) ^ (1 / 2 : ℝ) * e) ^ (-1 / 4 : ℝ))
          (((L : ℝ) ^ (1 / 2 : ℝ) * e) ^ (-1 / 4 + ε)) (ofLex j).1) κ (size K') dom'
      (levelZeroScaledCorrectionOf γ w ρ p β ℓ m Γ bL τ q α αχ m' 𝒳 Z p₀ wl 𝒴 Λ 𝒳') ≤
      ENNReal.ofReal (e ^ (1 / 4 - 6 * ε)) := by
  have hLe : 0 ≤ (L : ℝ) ^ (1 / 2 : ℝ) * e :=
    mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg L) _) he.le
  have hw' : 0 ≤ fun j : ActivityLeg (L * L ^ 0 * (M * K')) (L * L ^ 0 * M) (Fin 2 ⊕ Fin 2) ×ₗ
      Fin 2 ↦ activityLegWeight (((L : ℝ) ^ (1 / 2 : ℝ) * e) ^ (-1 / 4 : ℝ))
        (((L : ℝ) ^ (1 / 2 : ℝ) * e) ^ (-1 / 4 + ε)) (ofLex j).1 :=
    fun j ↦ activityLegWeight_nonneg (Real.rpow_nonneg hLe _) (Real.rpow_nonneg hLe _) _
  have hf := fun g ↦ (weightedCoeffNorm_ι_chamberLegScaling_le (s := Fin 2 ⊕ Fin 2)
    (L := (L : ℝ)) (e := e) (α := α) (ε := ε)
    (show L ^ 0 * (L * (M * K')) = L * L ^ 0 * (M * K') by ring)
    (show L ^ 0 * M ≤ L * L ^ 0 * M by
      rw [mul_assoc]; exact Nat.le_mul_of_pos_left _ (NeZero.pos L))
    (by exact_mod_cast hL4) he hα hε g).trans_eq (hwl g).symm
  have hsc : 0 < L ^ 0 * M := by rw [pow_zero, one_mul]; exact NeZero.pos M
  have hB := activityNorm_reblockFamily_levelZeroFluctuationLogarithmOf_le (sc := L ^ 0 * M)
    (Kc := K') γ w ρ p β ℓ m Γ bL τ q α m' 𝒳 Z hZdep p₀ wl h𝒴 hΛ h𝒳'
    (fun ζ ↦ ((connectionScale L (L ^ 0) (M * K') ζ).1 +
      (fun l ↦ ((CubicalCochain.seam (n := fun _ ↦ L ^ 0 * (L * (M * K'))) αχ
        (LatticeLink.equivCubicalCell l) : ℝ) : ℂ)), (connectionScale L (L ^ 0) (M * K') ζ).2))
    (by ring) hsc lblk hlblk hκ he hcS hFb _ hw' hf hLκ hcSL
  unfold levelZeroScaledCorrectionOf
  unfold reblockFamily at hB ⊢
  beta_reduce at hB ⊢
  exact hB

end LevelZeroScaledOf

end AbelianGauge
