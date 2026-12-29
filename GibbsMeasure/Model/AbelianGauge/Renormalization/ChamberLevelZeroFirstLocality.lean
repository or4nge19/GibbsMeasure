/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberLevelZeroFirstPhoton
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberLevelZeroFirstVertexBonds
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberLevelZeroStepFluctuationFrame

/-!
# The component restriction of the first localization at level zero

QED3.tex 31a47c5 prop:rgnl-finite-locality, the first-localization half of "The disconnected terms
in both localizations vanish" (l.11593, proof l.11602–11692), at `k = 0`: the level-zero first
families `G_i(X, ·)` of the photon field `Z(s') = weakenedBasisFluctuation (L^0) L M (L K') M K' 0
b z` (l.11559–11561) have vanishing interpolated terms on the disconnected block sets. This is the
premise `h𝒴` of the level-zero evaluation identity and of its two consumers; here it is a theorem,
and the two consumers are restated alongside without it.

**The data hypothesis `L ∣ M`** follows from the print's standing `M = L^m ≥ L²` (l.6072, l.7210,
l.10243; used at l.11628–11629: the `L`-blocks lie in the `M`-cubes). The links of the component
argument are those of
`Polymer.interpolate_weakeningCells_eq_zero_of_not_connected_adj` (a cell meets or is
wall-adjacent to a cell), coarser than the print's (l.11607–11609): its premise is weaker, its
conclusion the print's.

* `AbelianGauge.interpolate_levelZeroFirstFamily_weakenedBasisFluctuation_eq_zero`: `h𝒴` at
  level zero, a theorem, at every `z` and every spinor, `γ`, `w`, `ρ`, `q`.
* `AbelianGauge.inv_smul_setIntegral_berezinPartial_eq_exp_sum_mul_exp_levelZero_of_dvd`: route
  item B3 at `ev` and the fluctuation factor at level zero, a REDUCTION on `hΓ₀`, `hFb` and the
  constants (`h𝒴` is no longer a premise).
* `AbelianGauge.stepTransform_chamberLevelZeroDensity_eq_inv_det_smul_exp_sum_levelZero_of_dvd`:
  `FL3₀` without the reblocking, a REDUCTION on `hF`, `hD`, `hΓ₀`, `hFb` and the constants (`h𝒴`
  is no longer a premise).

The statements `inv_smul_setIntegral_berezinPartial_eq_exp_sum_mul_exp_levelZero` and
`stepTransform_chamberLevelZeroDensity_eq_inv_det_smul_exp_sum_levelZero` are not edited.

## References

* QED3.tex (31a47c5): prop:rgnl-finite-locality (l.11593–11692), the level-zero families
  (l.11559–11561), l.12730–12741, l.12807–12817.
-/

@[expose] public section

noncomputable section

namespace AbelianGauge

open Finset LatticeGauge LatticeGauge.Abelian Polymer Extraction

/-- **`h𝒴` at level zero: the disconnected interpolated terms of the level-zero first families
vanish** (QED3.tex 31a47c5 prop:rgnl-finite-locality l.11593, the first-localization half, proof
l.11602–11692 at `k = 0`). A THEOREM (no premise taken from
another statement). For `L` odd, every spinor `s`, `γ`, `w`, `ρ`, `q`, the wall-connected
polymers `𝒳` of `(ℤ/L K')³` and every `z`:
for every `i`, every `X ∈ 𝒳` and every `P` of parameters outside `P₀(X)` with
`Y'(X, P) = X ∪ ⋃_{c ∈ P} N_c ∉ 𝒳`, the interpolated term `T_P G_i(X, ·)` of the level-zero first
family at the pair range `M` and the photon field `Z(s') = weakenedBasisFluctuation (L^0) L M
(L K') M K' 0 b z` vanishes. Proof:
`Polymer.interpolate_weakeningCells_eq_zero_of_not_connected_adj` (l.11687–11692) with the family
read on the bonds meeting `X` (`levelZeroFirstFamily_congr_of_bonds`, l.11681–11683) and the
photon field on those bonds (`weakenedBasisFluctuation_levelZero_apply_congr_of_weakeningCells`,
l.11620–11633, l.11646–11653).

Label RV133-aa. THE FIRST-LOCALIZATION HALF OF 'THE DISCONNECTED TERMS … VANISH' AT k = 0.
QED3.tex 31a47c5 l.11593 with its proof l.11602–11692: for the level-zero first families at the
photon field weakenedBasisFluctuation and every z, the interpolated terms T_P G_i(X, ·) vanish
when Y′(X, P) is not a polymer. The hypothesis L ∣ M follows from the print's standing M = L^m ≥
L² (l.6072, l.7210, l.10243; used at l.11628–11629): a GENERALISATION to every M divisible by L,
not a hypothesis beyond the print. The links of the component argument are coarser than
l.11607–11609 (a cell meets or is wall-adjacent to a cell): a weaker premise of the supplier,
the print's conclusion. NOT STATED: the second localization; eq:rgnl-two-localization-sums
(l.11594–11597). -/
theorem interpolate_levelZeroFirstFamily_weakenedBasisFluctuation_eq_zero {L : ℕ} [NeZero L]
    (hL : Odd L) {M K' : ℕ} [NeZero M] [NeZero K'] (hLM : L ∣ M) {s : Type*} [DecidableEq s]
    [Fintype s] [LinearOrder (ActivityLeg (L ^ 0 * (L * (M * K'))) M s)]
    (γ : Fin 3 → Matrix s s ℂ) (w : Fin 4 → ℝ) (ρ q : ℝ) {κb : Type*} [Fintype κb]
    (bE : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L))
    {𝒳 : Finset (Finset (Fin 3 → ZMod (L * K')))}
    (h𝒳 : ∀ X, X ∈ 𝒳 ↔ ((SimpleGraph.cubeWallGraph (Fin 3) (ZMod (L * K'))).induce
      (X : Set (Fin 3 → ZMod (L * K')))).Connected)
    (z : (Fin 3 → ZMod (M * K')) × κb ⊕ NoncentralFace (Fin 3) L (M * K') → ℝ) :
    ∀ i, ∀ X ∈ 𝒳, ∀ P ⊆ univ \ ({c | weakeningCells L c ⊆ X} : Finset _),
      X ∪ P.biUnion (weakeningCells L) ∉ 𝒳 →
        Localization.interpolate ({c | weakeningCells L c ⊆ X} : Finset _) P
          (levelZeroFirstFamily (sc := M) γ w ρ (ZMod.torusCast (L ^ 0 * (L * (M * K')))) q
            (weakenedBasisFluctuation (L ^ 0) L M (L * K') M K' 0 bE z) i X) = 0 := by
  intro i X hX P _ hXP
  refine interpolate_weakeningCells_eq_zero_of_not_connected_adj ((h𝒳 X).1 hX)
    (fun h ↦ hXP ((h𝒳 _).2 h)) fun Y t t' hc ha hat ↦ ?_
  exact levelZeroFirstFamily_congr_of_bonds γ w ρ q _ X (fun l hl ↦
    weakenedBasisFluctuation_levelZero_apply_congr_of_weakeningCells hL hLM bE z hc ha hat
      (fun d hd ↦ Or.inl hd) l hl) i

end AbelianGauge

namespace AbelianGauge

open Finset MeasureTheory ExteriorAlgebra
open ExteriorAlgebra.WeightedEven LatticeGauge LatticeGauge.Abelian CubicalCell AffineSignedPerm
  Extraction Polymer SimpleGraph EuclideanSpace
open scoped Matrix

section LevelZeroFluctuationFactorOfDvd

variable {L M K K' sc : ℕ} [NeZero L] [NeZero M] [NeZero K] [NeZero K']

/-- **Route item B3 at `ev` itself and the fluctuation factor of the step at level zero, without
the premise `h𝒴`: a REDUCTION** (QED3.tex 31a47c5 l.12807–12817 at `k = 0`, with l.10733–10741 and
l.12765–12770). WEAKER THAN THE PRINT, said first: a REDUCTION; PREMISES, named first: `hΓ₀ :
Γ_0(1) = F⁻¹` at the pair `ζ` for the given matrix `F`; `hFb`, eq:rgnl-F-bound (l.11822–11824) at
`k = 0` at every box point; `κ ≥ 7κ₀ + 7` and `c_S e^{1/4-5ε} ≤ 1`. One data hypothesis beyond
those of `inv_smul_setIntegral_berezinPartial_eq_exp_sum_mul_exp_levelZero`: `L ∣ M`, which follows
from the print's standing `M = L^m` (l.6072, l.7210, l.10243; used at l.11628–11629). The
premise `h𝒴` of that statement (prop:rgnl-finite-locality l.11593) is
discharged by `interpolate_levelZeroFirstFamily_weakenedBasisFluctuation_eq_zero` (the data force
`K = L K'` and `sc = M`). Not stated: the bound and tail clauses of prop:rgnl-cluster-logarithm; no
norm statement (the rescaling `R_48` does not preserve the weighted coefficient norms off the
balanced sector). STATEMENT: that of
`inv_smul_setIntegral_berezinPartial_eq_exp_sum_mul_exp_levelZero` (the normalised box average of
the block integration's fluctuation integral is `exp(Σ_{X ∈ 𝒫} Ψ X) · exp u`). -/
theorem inv_smul_setIntegral_berezinPartial_eq_exp_sum_mul_exp_levelZero_of_dvd
    [LinearOrder (ActivityLeg (L ^ 0 * (L * (M * K'))) sc (Fin 2 ⊕ Fin 2))]
    [LinearOrder (ChamberSite (L ^ 0 * (L * (M * K'))) × (Fin 2 ⊕ Fin 2))]
    {Bt : Type*} [DecidableEq Bt] (β : (Fin 3 → ZMod (L ^ 0 * (L * (M * K')))) → Bt) (ℓ : ℕ)
    [NeZero ℓ] (ρ m : ℝ) (Γ : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ) (bL : ℝ)
    (τ : (CubicalCell (Fin 3 → ZMod (L ^ 0 * (L * (M * K')))) (Fin 3) 1 → ℂ) →ₗ[ℂ]
      ((Fin 3 → ZMod (L ^ 0 * (L * (M * K')))) × SignedPerm (Fin 3) → ℂ))
    (q α : ℝ) (m' : ℂ) {𝒳 : Finset (Finset (Fin 3 → ZMod K))} {κb : Type*} [Fintype κb]
    (b : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L)) (p₀ : ℝ) [Fact (0 < p₀)]
    (wl : ActivityLeg (L ^ 0 * (L * (M * K'))) sc (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 → ℝ)
    [Fact (∀ j, 0 < wl j)]
    [Fact (∀ g, 0 < Sum.elim (fun _ ↦ Real.sqrt 48) wl
      (ofLex g : ((ChamberSite (L ^ 0 * (L * (M * K'))) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2) ⊕ _))]
    (ζ : (LatticeLink (Fin 3 → ZMod (L ^ 0 * (L * (M * K')))) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod (L ^ 0 * (L * (M * K')))) (Fin 3) → ℂ))
    (Fm : Matrix (ChamberSite (L ^ 0 * (L * (M * K'))) × (Fin 2 ⊕ Fin 2))
      (ChamberSite (L ^ 0 * (L * (M * K'))) × (Fin 2 ⊕ Fin 2)) ℂ)
    (hΓ₀ : levelZeroCovariance chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
      (ZMod.torusCast (L ^ 0 * (L * (M * K')))) β ℓ
      (m + ρ / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) i) Γ bL sc
      (expLinkC q fun c ↦ (ζ.1 + ζ.2) (LatticeLink.equivCubicalCell.symm c))
      (expPhaseC q τ fun c ↦ (ζ.1 + ζ.2) (LatticeLink.equivCubicalCell.symm c)) cubeNeighbours
      (1 : (Fin 3 → ZMod K) → ℂ) = Fm⁻¹)
    {κ e ε : ℝ}
    (hFb : ∀ Y ∈ 𝒳,
      ∀ z : (∀ _ : (Fin 3 → ZMod (M * K')) × κb ⊕ NoncentralFace (Fin 3) L (M * K'),
        Set.Icc (-p₀) p₀),
      weightedCoeffNorm (((Pi.basisFun ℂ ((ChamberSite (L ^ 0 * (L * (M * K'))) ×
          (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2)).prod (Pi.basisFun ℂ (ActivityLeg (L ^ 0 * (L * (M * K')))
            sc (Fin 2 ⊕ Fin 2) ×ₗ Fin 2))).reindex toLex)
        (fun g ↦ Sum.elim (fun _ ↦ Real.sqrt 48) wl (ofLex g))
        (levelZeroFiniteActivity chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
          (ZMod.torusCast (L ^ 0 * (L * (M * K')))) β ℓ m Γ bL τ q α L m'
          (weakenedBasisFluctuation (L ^ 0) L M K M K' 0 b fun c ↦ (z c : ℝ)) 𝒳 ζ Y) ≤
        36 * sizeConst ^ 2 * count₀ ^ 2 * e ^ (1 / 4 - 5 * ε) *
          Real.exp (-(κ - 2 * decay₀ - 2) * size K Y))
    (hκ : 7 * decay₀ + 7 ≤ κ) (he : 0 ≤ e)
    (hcS : 10 ^ 5 * sizeConst ^ 5 * count₀ ^ 5 * Real.exp (6 * κ) * e ^ (1 / 4 - 5 * ε) ≤ 1)
    (hT : 3 ≤ L ^ 0 * (L * (M * K'))) (hsc : 1 ≤ sc) (hNK : sc * K = L ^ 0 * (L * (M * K')))
    (h2ℓ : 2 * ℓ ≤ sc) (hβ : IsTorusBlocks ℓ β)
    (h𝒳 : ∀ X, X ∈ 𝒳 ↔ ((cubeWallGraph (Fin 3) (ZMod K)).induce
      (X : Set (Fin 3 → ZMod K))).Connected)
    (hL : Odd L) (hMK : M * K = L * (M * K')) (hLM : L ∣ M)
    (lblk : (Fin 3 → ZMod (M * K')) × κb ⊕ NoncentralFace (Fin 3) L (M * K') → Fin 3 → ZMod K)
    (hlblk : ∀ Υ, ∃ x ∈ sliceBasisSites L (M * K') Υ, cubeIndex M K x = lblk Υ)
    {N' J' : Type*} [AddCommGroup N'] [Module ℂ N'] [Fintype J'] [LinearOrder J']
    (bo : Module.Basis J' ℂ N') (wo : J' → ℝ) [Fact (∀ j, 0 < wo j)]
    [Fact (∀ q, 0 < Sum.elim (fun _ ↦ Real.sqrt 48) wo
      (ofLex q : ((ChamberSite (L ^ 0 * (L * (M * K'))) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2) ⊕ J'))]
    (φ : ((ChamberSite (L ^ 0 * (L * (M * K'))) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2 → ℂ) →ₗ[ℂ] N')
    (Bz : ((Fin 3 → ZMod (M * K')) × κb ⊕ NoncentralFace (Fin 3) L (M * K') → ℝ) →
      LatticeLink (Fin 3 → ZMod (L ^ 0 * (L * (M * K')))) (Fin 3) → ℂ)
    (hBz : ∀ z, ζ.1 + ζ.2 + weakenedBasisFluctuation (L ^ 0) L M K M K' 0 b z 1 = Bz z)
    (Φ : ((Fin 3 → ZMod (M * K')) × κb ⊕ NoncentralFace (Fin 3) L (M * K') → ℝ) →
      WeightedEven bo wo)
    (hΦ : ∀ z ∈ Set.univ.pi (fun _ : (Fin 3 → ZMod (M * K')) × κb ⊕
        NoncentralFace (Fin 3) L (M * K') ↦ Set.Icc (-p₀) p₀),
      val bo wo (Φ z) = berezinPartial
        (Pi.basisFun ℂ ((ChamberSite (L ^ 0 * (L * (M * K'))) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2))
        (ExteriorAlgebra.map (LinearMap.inl ℂ
            ((ChamberSite (L ^ 0 * (L * (M * K'))) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2 → ℂ) N')
          (IsNilpotent.exp (gaussianForm
            (1 : Matrix (ChamberSite (L ^ 0 * (L * (M * K'))) × (Fin 2 ⊕ Fin 2))
              (ChamberSite (L ^ 0 * (L * (M * K'))) × (Fin 2 ⊕ Fin 2)) ℂ))) *
          ExteriorAlgebra.map (LinearMap.inl ℂ _ N' ∘ₗ pairMap ((48 : ℂ)⁻¹ • Fm)⁻¹ᵀ 1 +
              LinearMap.inr ℂ _ N' ∘ₗ φ)
            (val _ 1 (NormedSpace.exp (WeightedEven.gaussianFormEven 1
              ((48 : ℂ)⁻¹ • ((∑ i, bondDifferenceC (n := 2)
                  (ZMod.torusCast (L ^ 0 * (L * (M * K')))) chamberGamma
                  ![6, 6 * √2, 6 * √2, 6] ρ (linkPhaseC q (Bz z)) i) + (((m : ℝ) : ℂ) + m') • 1) -
                (48 : ℂ)⁻¹ • ((∑ i, bondDifferenceC (n := 2)
                  (ZMod.torusCast (L ^ 0 * (L * (M * K')))) chamberGamma
                  ![6, 6 * √2, 6 * √2, 6] ρ (linkPhaseC q (ζ.1 + ζ.2)) i) +
                    ((m : ℝ) : ℂ) • 1)))))))
    (u : WeightedEven bo wo)
    (hu : val bo wo u = ExteriorAlgebra.map φ (gaussianForm (((48 : ℂ)⁻¹ * m') •
      (1 : Matrix (ChamberSite (L ^ 0 * (L * (M * K'))) × (Fin 2 ⊕ Fin 2))
        (ChamberSite (L ^ 0 * (L * (M * K'))) × (Fin 2 ⊕ Fin 2)) ℂ))))
    (Ψ : Finset (Fin 3 → ZMod K) → WeightedEven bo wo)
    (hΨ : ∀ X ∈ connectedPolymers K, val bo wo (Ψ X) = ExteriorAlgebra.map (φ ∘ₗ pairMap
        (evalMatrix (1 : Matrix (ChamberSite (L ^ 0 * (L * (M * K'))) × (Fin 2 ⊕ Fin 2)) _ ℂ)
          (Matrix.holderQuotient (s := Fin 2 ⊕ Fin 2)
            (fun y : HolderPair (L ^ 0 * (L * (M * K'))) sc ↦ y.1.1)
            (fun y ↦ y.1.2) (fun y ↦ (max (ZMod.torusSupDist y.1.1.1 y.1.2.1 : ℝ) 1) ^ α)
            (fun y ↦ pairTransport q (ζ.1 + ζ.2) y.1.1.1 y.1.2.1)))
        (evalMatrix (1 : Matrix (ChamberSite (L ^ 0 * (L * (M * K'))) × (Fin 2 ⊕ Fin 2)) _ ℂ)
          (Matrix.holderQuotient (s := Fin 2 ⊕ Fin 2)
            (fun y : HolderPair (L ^ 0 * (L * (M * K'))) sc ↦ y.1.1)
            (fun y ↦ y.1.2) (fun y ↦ (max (ZMod.torusSupDist y.1.1.1 y.1.2.1 : ℝ) 1) ^ α)
            (fun y ↦ pairTransport q (-(ζ.1 + ζ.2)) y.1.1.1 y.1.2.1))))
      (levelZeroFluctuationLogarithm chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
        (ZMod.torusCast (L ^ 0 * (L * (M * K')))) β ℓ m Γ bL τ q α m' 𝒳 b p₀ wl 𝒳 𝒳 X ζ)) :
    ((Measure.pi fun _ : (Fin 3 → ZMod (M * K')) × κb ⊕ NoncentralFace (Fin 3) L (M * K') ↦
        ProbabilityTheory.gaussianReal 0 1) (Set.univ.pi fun _ ↦ Set.Icc (-p₀) p₀)).toReal⁻¹ •
      ∫ z in Set.univ.pi
          (fun _ : (Fin 3 → ZMod (M * K')) × κb ⊕
              NoncentralFace (Fin 3) L (M * K') ↦ Set.Icc (-p₀) p₀),
        Φ z ∂(Measure.pi fun _ ↦ ProbabilityTheory.gaussianReal 0 1) =
      NormedSpace.exp (∑ X ∈ connectedPolymers K, Ψ X) * NormedSpace.exp u := by
  obtain rfl : K = L * K' := Nat.eq_of_mul_eq_mul_left (NeZero.pos M) (hMK.trans (by ring))
  obtain rfl : sc = M :=
    Nat.eq_of_mul_eq_mul_right (NeZero.pos (L * K')) (hNK.trans (by ring))
  exact inv_smul_setIntegral_berezinPartial_eq_exp_sum_mul_exp_levelZero β ℓ ρ m Γ bL τ q α m' b
    p₀ wl (fun z _ ↦ interpolate_levelZeroFirstFamily_weakenedBasisFluctuation_eq_zero hL hLM
      chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ q b h𝒳 z) ζ Fm hΓ₀ hFb hκ he hcS hT hsc hNK h2ℓ hβ
    h𝒳 hL hMK lblk hlblk bo wo φ Bz hBz Φ hΦ u hu Ψ hΨ

end LevelZeroFluctuationFactorOfDvd

end AbelianGauge

namespace AbelianGauge

open Finset Matrix MeasureTheory ExteriorAlgebra
open LatticeGauge LatticeGauge.Abelian AffineSignedPerm Extraction Polymer SimpleGraph
  EuclideanSpace CubicalCell

section LevelZeroOfDvd

variable (L : ℕ) [NeZero L] {M K' : ℕ} [NeZero M] [NeZero K']

/-- **`FL3₀` without the reblocking and without the premise `h𝒴`: the step at level zero with its
fluctuation factor evaluated, a FRAME theorem in the determinant family and a REDUCTION** (not a
statement of the print; QED3.tex 31a47c5 l.12730–12741 with l.10863–10875 and l.12807–12817 at
`k = 0`). WEAKER THAN THE PRINT, said first: PREMISES, named first: `hΓ₀` (`Γ_0(1) = F⁻¹` at the
block integration's `F`, bound by `hFm`), `hFb` (eq:rgnl-F-bound l.11822–11824 at `k = 0`),
`κ ≥ 7κ₀ + 7`, `c_S e^{1/4-5ε} ≤ 1`, `hF` (`F_0` invertible at the given pair; the print asserts
`det F_0 ≠ 0` in eq:level-zero-covariance l.7730–7732 and states the step identities whenever
`Γ_0(B)` exists, l.10341–10343) and `hD` (the determinant quotient). One data hypothesis
beyond those of `stepTransform_chamberLevelZeroDensity_eq_inv_det_smul_exp_sum_levelZero`:
`L ∣ M`, which follows from the print's standing `M = L^m` (l.6072, l.7210, l.10243; used at
l.11628–11629). The premise `h𝒴` of that statement (prop:rgnl-finite-locality l.11593) is
discharged by `interpolate_levelZeroFirstFamily_weakenedBasisFluctuation_eq_zero` (the data force
`K = L K'` and `sc = M`). Not stated: `(EX₀)`, `(IN₀)`, the clause l.12739–12741, the reblocking of
`E_0^det + E_0^*(m, 0)` into `𝓔⁺`, the integrability of the fluctuation integral over the box
(l.10703–10705); no norm statement. STATEMENT: that of
`stepTransform_chamberLevelZeroDensity_eq_inv_det_smul_exp_sum_levelZero`. -/
theorem stepTransform_chamberLevelZeroDensity_eq_inv_det_smul_exp_sum_levelZero_of_dvd
    (hL : 1 < L)
    {ρ μ : ℝ} (hρ : 0 < ρ) (hμ : 0 < μ) (q : ℝ)
    (αχ : Set.powersetCard (Fin 3) 1 → ℝ) (εv m : ℂ) {Cb : Type*}
    (Pol : Finset (Finset Cb))
    (𝔓 : Finset Cb → (LatticeLink (Fin 3 → ZMod (L ^ 0 * (L * (M * K')))) (Fin 3) → ℂ) → ℂ)
    [LinearOrder (ChamberSite (L ^ 0 * (L * (M * K'))) × (Fin 2 ⊕ Fin 2))]
    [LinearOrder ((Fin 3 → ZMod (M * K')) × (Fin 2 ⊕ Fin 2))] {κb : Type*} [Fintype κb]
    (bE : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L)) {p₀ : ℝ} (hp₀ : 0 < p₀)
    (A' : LatticeLink (Fin 3 → ZMod (M * K')) (Fin 3) → ℝ)
    (C' : LatticeLink (Fin 3 → ZMod (L * L ^ 0 * (M * K'))) (Fin 3) → ℂ)
    (h₀ : L ^ 0 * (L * (M * K')) = L * (M * K')) (h₁ : L * (M * K') = L ^ 0 * (L * (M * K')))
    (h₂ : towerSize L (M * K') 1 = L ^ 0 * (L * (M * K'))) (h : L ^ 0 * (L * (M * K')) = L ^ (0 +
        1) * (M * K'))
    (hT' : L * L ^ 0 * (M * K') = L ^ (0 + 1) * (M * K')) (e : L * L ^ 0 * (M * K') = L ^ 0 * (L *
        (M * K')))
    (A : ((Fin 3 → ZMod (M * K')) × κb ⊕ NoncentralFace (Fin 3) L (M * K') → ℝ) →
      LatticeLink (Fin 3 → ZMod (L ^ 0 * (L * (M * K')))) (Fin 3) → ℝ)
    (hA : A = fun ζ l ↦ (L : ℝ) ^ (1 / 2 : ℝ) * linkTransport h₂ (lineLandauMinimizer L (M * K') 1
        A') l +
      linkTransport h₁ (chamberBlockFluctuation L (M * K') 0 bE ζ) l)
    (C : LatticeLink (Fin 3 → ZMod (L ^ 0 * (L * (M * K')))) (Fin 3) → ℂ)
    (hC : C = (connectionScale L (L ^ 0) (M * K') (C', 0)).1)
    (B : LatticeLink (Fin 3 → ZMod (L ^ 0 * (L * (M * K')))) (Fin 3) → ℂ)
    (hB : B = (((L : ℝ) ^ (1 / 2 : ℝ) : ℝ) : ℂ) • chamberPhotonField L (0 + 1) (M * K') h A' +
      (connectionScale L (L ^ 0) (M * K') (C', 0)).1 + chamberSeamField (L ^ 0 * (L * (M * K'))) αχ)
    (hF : IsUnit (ChamberDirac.terminalFineMaps
      (∑ i, bondDifferenceC (n := 2) (ZMod.torusCast (L ^ 0 * (L * (M * K')))) chamberGamma
        ![6, 6 * √2, 6 * √2, 6] ρ (linkPhaseC q B) i + (μ : ℂ) • 1)
      (blockAverageUnits (s := Fin 2 ⊕ Fin 2)
        (fun v : ChamberSite (L ^ 0 * (L * (M * K'))) ↦ torusBlockIndex L (M * K') (siteCast h₀
            v.1))
        fun v ↦ chamberBlockPhase L 0 (M * K') q B (siteCast h₀ v.1))
      (blockLiftUnits (s := Fin 2 ⊕ Fin 2)
        (fun v : ChamberSite (L ^ 0 * (L * (M * K'))) ↦ torusBlockIndex L (M * K') (siteCast h₀
            v.1))
        fun v ↦ chamberBlockPhase L 0 (M * K') q B (siteCast h₀ v.1))
      (1 / (L : ℝ))).det)
    (Ed dE : Finset Cb → ℂ)
    (hD : (ChamberDirac.terminalFineMaps
      (∑ i, bondDifferenceC (n := 2) (ZMod.torusCast (L ^ 0 * (L * (M * K')))) chamberGamma
        ![6, 6 * √2, 6 * √2, 6] ρ (linkPhaseC q B) i + (μ : ℂ) • 1)
      (blockAverageUnits (s := Fin 2 ⊕ Fin 2)
        (fun v : ChamberSite (L ^ 0 * (L * (M * K'))) ↦ torusBlockIndex L (M * K') (siteCast h₀
            v.1))
        fun v ↦ chamberBlockPhase L 0 (M * K') q B (siteCast h₀ v.1))
      (blockLiftUnits (s := Fin 2 ⊕ Fin 2)
        (fun v : ChamberSite (L ^ 0 * (L * (M * K'))) ↦ torusBlockIndex L (M * K') (siteCast h₀
            v.1))
        fun v ↦ chamberBlockPhase L 0 (M * K') q B (siteCast h₀ v.1))
      (1 / (L : ℝ))).det /
      (ChamberDirac.terminalFineMaps
        (∑ i, bondDifferenceC (n := 2) (ZMod.torusCast (L ^ 0 * (L * (M * K')))) chamberGamma
          ![6, 6 * √2, 6 * √2, 6] ρ (linkPhaseC q (chamberSeamField (L ^ 0 * (L * (M * K'))) αχ)) i
              +
            (μ : ℂ) • 1)
        (blockAverageUnits (s := Fin 2 ⊕ Fin 2)
          (fun v : ChamberSite (L ^ 0 * (L * (M * K'))) ↦ torusBlockIndex L (M * K') (siteCast h₀
              v.1))
          fun v ↦ chamberBlockPhase L 0 (M * K') q (chamberSeamField (L ^ 0 * (L * (M * K'))) αχ)
            (siteCast h₀ v.1))
        (blockLiftUnits (s := Fin 2 ⊕ Fin 2)
          (fun v : ChamberSite (L ^ 0 * (L * (M * K'))) ↦ torusBlockIndex L (M * K') (siteCast h₀
              v.1))
          fun v ↦ chamberBlockPhase L 0 (M * K') q (chamberSeamField (L ^ 0 * (L * (M * K'))) αχ)
            (siteCast h₀ v.1))
        (1 / (L : ℝ))).det =
      Complex.exp (∑ X ∈ Pol, dE X + ∑ X ∈ Pol, Ed X))
    {K sc : ℕ} [NeZero K]
    [LinearOrder (ActivityLeg (L ^ 0 * (L * (M * K'))) sc (Fin 2 ⊕ Fin 2))]
    {Bt : Type*} [DecidableEq Bt] (β : (Fin 3 → ZMod (L ^ 0 * (L * (M * K')))) → Bt) (ℓ : ℕ)
        [NeZero ℓ]
    (Γ : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ)
    (τ : (CubicalCell (Fin 3 → ZMod (L ^ 0 * (L * (M * K')))) (Fin 3) 1 → ℂ) →ₗ[ℂ]
      ((Fin 3 → ZMod (L ^ 0 * (L * (M * K')))) × SignedPerm (Fin 3) → ℂ))
    (α : ℝ) {𝒳 : Finset (Finset (Fin 3 → ZMod K))} [Fact (0 < p₀)]
    (wl : ActivityLeg (L ^ 0 * (L * (M * K'))) sc (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 → ℝ) [Fact (∀ j, 0 < wl
        j)]
    [Fact (∀ g, 0 < Sum.elim (fun _ ↦ Real.sqrt 48) wl
      (ofLex g : ((ChamberSite (L ^ 0 * (L * (M * K'))) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2) ⊕ _))]
    (ζ : (LatticeLink (Fin 3 → ZMod (L ^ 0 * (L * (M * K')))) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod (L ^ 0 * (L * (M * K')))) (Fin 3) → ℂ)) (hζ : ζ.1 + ζ.2 = B)
    (Fm : Matrix (ChamberSite (L ^ 0 * (L * (M * K'))) × (Fin 2 ⊕ Fin 2)) (ChamberSite (L ^ 0 * (L
        * (M * K'))) × (Fin 2 ⊕ Fin 2)) ℂ)
    (hFm : Fm =
      ChamberDirac.terminalFineMaps
        (∑ i, bondDifferenceC (n := 2) (ZMod.torusCast (L ^ 0 * (L * (M * K')))) chamberGamma
          ![6, 6 * √2, 6 * √2, 6] ρ (linkPhaseC q B) i + (μ : ℂ) • 1)
        (blockAverageUnits (s := Fin 2 ⊕ Fin 2)
          (fun v : ChamberSite (L ^ 0 * (L * (M * K'))) ↦ torusBlockIndex L (M * K') (siteCast h₀
              v.1))
          fun v ↦ chamberBlockPhase L 0 (M * K') q B (siteCast h₀ v.1))
        (blockLiftUnits (s := Fin 2 ⊕ Fin 2)
          (fun v : ChamberSite (L ^ 0 * (L * (M * K'))) ↦ torusBlockIndex L (M * K') (siteCast h₀
              v.1))
          fun v ↦ chamberBlockPhase L 0 (M * K') q B (siteCast h₀ v.1))
        (1 / (L : ℝ)))
    (hΓ₀ : levelZeroCovariance chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
      (ZMod.torusCast (L ^ 0 * (L * (M * K')))) β ℓ
      (μ + ρ / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) i) Γ (1 / (L : ℝ)) sc
      (expLinkC q fun c ↦ (ζ.1 + ζ.2) (LatticeLink.equivCubicalCell.symm c))
      (expPhaseC q τ fun c ↦ (ζ.1 + ζ.2) (LatticeLink.equivCubicalCell.symm c)) cubeNeighbours
      (1 : (Fin 3 → ZMod K) → ℂ) = Fm⁻¹)
    {κ eF ε : ℝ}
    (hFb : ∀ Y ∈ 𝒳,
      ∀ z : (∀ _ : (Fin 3 → ZMod (M * K')) × κb ⊕ NoncentralFace (Fin 3) L (M * K'),
        Set.Icc (-p₀) p₀),
      weightedCoeffNorm (((Pi.basisFun ℂ ((ChamberSite (L ^ 0 * (L * (M * K'))) ×
          (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2)).prod (Pi.basisFun ℂ (ActivityLeg (L ^ 0 * (L * (M * K')))
            sc (Fin 2 ⊕ Fin 2) ×ₗ Fin 2))).reindex toLex)
        (fun g ↦ Sum.elim (fun _ ↦ Real.sqrt 48) wl (ofLex g))
        (levelZeroFiniteActivity chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
          (ZMod.torusCast (L ^ 0 * (L * (M * K')))) β ℓ μ Γ (1 / (L : ℝ)) τ q α L m
          (weakenedBasisFluctuation (L ^ 0) L M K M K' 0 bE fun c ↦ (z c : ℝ)) 𝒳 ζ Y) ≤
        36 * sizeConst ^ 2 * count₀ ^ 2 * eF ^ (1 / 4 - 5 * ε) *
          Real.exp (-(κ - 2 * decay₀ - 2) * size K Y))
    (hκ : 7 * decay₀ + 7 ≤ κ) (he : 0 ≤ eF)
    (hcS : 10 ^ 5 * sizeConst ^ 5 * count₀ ^ 5 * Real.exp (6 * κ) * eF ^ (1 / 4 - 5 * ε) ≤ 1)
    (hT3 : 3 ≤ L ^ 0 * (L * (M * K'))) (hsc : 1 ≤ sc) (hNK : sc * K = L ^ 0 * (L * (M * K')))
    (h2ℓ : 2 * ℓ ≤ sc) (hβ : IsTorusBlocks ℓ β)
    (h𝒳 : ∀ X, X ∈ 𝒳 ↔ ((cubeWallGraph (Fin 3) (ZMod K)).induce
      (X : Set (Fin 3 → ZMod K))).Connected)
    (hLo : Odd L) (hMK : M * K = L * (M * K')) (h2M : 2 ≤ L ^ 0 * M) (h2K : 2 ≤ K)
    (hLM : L ∣ M)
    (lblk : (Fin 3 → ZMod (M * K')) × κb ⊕ NoncentralFace (Fin 3) L (M * K') → Fin 3 → ZMod K)
    (hlblk : ∀ Υ, ∃ x ∈ sliceBasisSites L (M * K') Υ, cubeIndex M K x = lblk Υ)
    (φ : ((ChamberSite (L ^ 0 * (L * (M * K'))) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2 → ℂ) →ₗ[ℂ]
      (((Fin 3 → ZMod (M * K')) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2 → ℂ))
    (hφ : φ =
      ((L : ℂ)⁻¹ • pairMap (ChamberDirac.terminalFieldMaps
        (∑ i, bondDifferenceC (n := 2) (ZMod.torusCast (L ^ 0 * (L * (M * K')))) chamberGamma
          ![6, 6 * √2, 6 * √2, 6] ρ (linkPhaseC q B) i + (μ : ℂ) • 1)
        (blockAverageUnits (s := Fin 2 ⊕ Fin 2)
          (fun v : ChamberSite (L ^ 0 * (L * (M * K'))) ↦ torusBlockIndex L (M * K') (siteCast h₀
              v.1))
          fun v ↦ chamberBlockPhase L 0 (M * K') q B (siteCast h₀ v.1))
        (blockLiftUnits (s := Fin 2 ⊕ Fin 2)
          (fun v : ChamberSite (L ^ 0 * (L * (M * K'))) ↦ torusBlockIndex L (M * K') (siteCast h₀
              v.1))
          fun v ↦ chamberBlockPhase L 0 (M * K') q B (siteCast h₀ v.1))
        (1 / (L : ℝ)))ᵀ
        (ChamberDirac.terminalFieldMaps
        (∑ i, bondDifferenceC (n := 2) (ZMod.torusCast (L ^ 0 * (L * (M * K')))) chamberGamma
          ![6, 6 * √2, 6 * √2, 6] ρ (linkPhaseC q B) i + (μ : ℂ) • 1)ᵀ
        (blockAverageUnits (s := Fin 2 ⊕ Fin 2)
          (fun v : ChamberSite (L ^ 0 * (L * (M * K'))) ↦ torusBlockIndex L (M * K') (siteCast h₀
              v.1))
          fun v ↦ (chamberBlockPhase L 0 (M * K') q B (siteCast h₀ v.1))⁻¹)
        (blockLiftUnits (s := Fin 2 ⊕ Fin 2)
          (fun v : ChamberSite (L ^ 0 * (L * (M * K'))) ↦ torusBlockIndex L (M * K') (siteCast h₀
              v.1))
          fun v ↦ (chamberBlockPhase L 0 (M * K') q B (siteCast h₀ v.1))⁻¹)
        (1 / (L : ℝ)))ᵀ))
    (u : WeightedEven (Pi.basisFun ℂ (((Fin 3 → ZMod (M * K')) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2)) 1)
    (hu : WeightedEven.val _ 1 u = ExteriorAlgebra.map φ (gaussianForm (((48 : ℂ)⁻¹ * m) •
      (1 : Matrix (ChamberSite (L ^ 0 * (L * (M * K'))) × (Fin 2 ⊕ Fin 2)) (ChamberSite (L ^ 0 * (L
          * (M * K'))) × (Fin 2 ⊕ Fin 2)) ℂ))))
    (Ψ : Finset (Fin 3 → ZMod K) →
      WeightedEven (Pi.basisFun ℂ (((Fin 3 → ZMod (M * K')) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2)) 1)
    (hΨ : ∀ X ∈ connectedPolymers K, WeightedEven.val _ 1 (Ψ X) = ExteriorAlgebra.map (φ ∘ₗ pairMap
        (evalMatrix (1 : Matrix (ChamberSite (L ^ 0 * (L * (M * K'))) × (Fin 2 ⊕ Fin 2)) _ ℂ)
          (Matrix.holderQuotient (s := (Fin 2 ⊕ Fin 2))
            (fun y : HolderPair (L ^ 0 * (L * (M * K'))) sc ↦ y.1.1)
            (fun y ↦ y.1.2) (fun y ↦ (max (ZMod.torusSupDist y.1.1.1 y.1.2.1 : ℝ) 1) ^ α)
            (fun y ↦ pairTransport q (ζ.1 + ζ.2) y.1.1.1 y.1.2.1)))
        (evalMatrix (1 : Matrix (ChamberSite (L ^ 0 * (L * (M * K'))) × (Fin 2 ⊕ Fin 2)) _ ℂ)
          (Matrix.holderQuotient (s := (Fin 2 ⊕ Fin 2))
            (fun y : HolderPair (L ^ 0 * (L * (M * K'))) sc ↦ y.1.1)
            (fun y ↦ y.1.2) (fun y ↦ (max (ZMod.torusSupDist y.1.1.1 y.1.2.1 : ℝ) 1) ^ α)
            (fun y ↦ pairTransport q (-(ζ.1 + ζ.2)) y.1.1.1 y.1.2.1))))
      (levelZeroFluctuationLogarithm chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
        (ZMod.torusCast (L ^ 0 * (L * (M * K')))) β ℓ μ Γ (1 / (L : ℝ)) τ q α m 𝒳 bE p₀ wl 𝒳 𝒳 X
            ζ)) :
      stepTransform (s := Fin 2 ⊕ Fin 2) 1 p₀
          (fun x : ChamberSite (L ^ 0 * (L * (M * K'))) ↦ torusBlockIndex L (M * K') (siteCast h₀
              x.1))
          (fun x ↦ chamberStepBlockPhase L 0 (M * K') q αχ A' C' (siteCast h₀ x.1)) (1 / L) L
          (chamberStepOutgoingPhase L 0 (M * K') q A')
          (fun ζ ↦ chamberLevelZeroDensity ρ μ (L ^ 0 * (L * (M * K'))) q αχ εv m Pol 𝔓
            (linkTransport h₁ (chamberBlockField L (M * K') 0 bE A' ζ))
            (connectionScale L (L ^ 0) (M * K') (C', 0)).1) =
      (((coarseOperatorC (n := 2) (ZMod.torusCast (L * L ^ 0 * (M * K'))) chamberGamma
            ![6, 6 * √2, 6 * √2, 6] ρ
            (fun x ↦ torusBlockIndex (L ^ (0 + 1)) (M * K') (siteCast hT' x)) ((L ^ (0 + 1) : ℕ) :
                ℝ)⁻¹
            (blockPenaltyCoeff L (0 + 1)) (L * μ)
            (linkPhaseC ((L : ℝ) ^ (1 / 2 : ℝ) * q)
              (chamberSeamField (L * L ^ 0 * (M * K')) ((L : ℝ) ^ (-(1 / 2) : ℝ) • αχ)))
            (chamberSitePhase L (0 + 1) ((L : ℝ) ^ (1 / 2 : ℝ) * q)
              (chamberSeamField (L * L ^ 0 * (M * K')) ((L : ℝ) ^ (-(1 / 2) : ℝ) • αχ)))).det)⁻¹ *
        Complex.exp (-((L : ℂ) ^ 3 * (εv + (sliceBoxEnergy (Fin 3) L κb (M * K') p₀ : ℂ)) *
            (Fintype.card (Fin 3 → ZMod (M * K')) : ℂ)) +
          ∑ X ∈ Pol, (𝔓 X C + Ed X) + ∑ X ∈ Pol, dE X)) •
        (NormedSpace.exp (WeightedEven.gaussianFormEven 1 (coarseOperatorC (n := 2)
          (ZMod.torusCast (L * L ^ 0 * (M * K'))) chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
          (fun x ↦ torusBlockIndex (L ^ (0 + 1)) (M * K') (siteCast hT' x)) ((L ^ (0 + 1) : ℕ) :
              ℝ)⁻¹
          (blockPenaltyCoeff L (0 + 1)) (L * μ)
          (linkPhaseC ((L : ℝ) ^ (1 / 2 : ℝ) * q) (chamberPhotonField L (0 + 1) (M * K') hT' A' +
              C' +
            chamberSeamField (L * L ^ 0 * (M * K')) ((L : ℝ) ^ (-(1 / 2) : ℝ) • αχ)))
          (chamberSitePhase L (0 + 1) ((L : ℝ) ^ (1 / 2 : ℝ) * q)
            (chamberPhotonField L (0 + 1) (M * K') hT' A' + C' +
              chamberSeamField (L * L ^ 0 * (M * K')) ((L : ℝ) ^ (-(1 / 2) : ℝ) • αχ))))) *
          (NormedSpace.exp (∑ X ∈ connectedPolymers K, Ψ X) * NormedSpace.exp u)) := by
  obtain rfl : K = L * K' := Nat.eq_of_mul_eq_mul_left (NeZero.pos M) (hMK.trans (by ring))
  obtain rfl : sc = M :=
    Nat.eq_of_mul_eq_mul_right (NeZero.pos (L * K')) (hNK.trans (by ring))
  exact stepTransform_chamberLevelZeroDensity_eq_inv_det_smul_exp_sum_levelZero L hL hρ hμ q αχ εv
    m Pol 𝔓 bE hp₀ A' C' h₀ h₁ h₂ h hT' e A hA C hC B hB hF Ed dE hD β ℓ Γ τ α wl
    (fun z _ ↦ interpolate_levelZeroFirstFamily_weakenedBasisFluctuation_eq_zero hLo hLM
      chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ q bE h𝒳 z) ζ hζ Fm hFm hΓ₀ hFb hκ he hcS hT3 hsc hNK
    h2ℓ hβ h𝒳 hLo hMK h2M h2K lblk hlblk φ hφ u hu Ψ hΨ

end LevelZeroOfDvd

end AbelianGauge
