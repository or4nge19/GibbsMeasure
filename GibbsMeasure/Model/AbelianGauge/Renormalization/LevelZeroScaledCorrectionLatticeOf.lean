/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.FluctuationLogarithmOfFamily
public import GibbsMeasure.Model.AbelianGauge.Renormalization.WeakenedFluctuationFamilyBox
public import GibbsMeasure.Model.AbelianGauge.Renormalization.LevelZeroScaledCorrectionLattice

/-!
# Lattice covariance of `E_0^*` at a photon fluctuation family

The lattice clause of `E_0^* ∈ K_1^{x,ℂ}` (QED3.tex 31a47c5 prop:rgnl-symmetries, eq:rgnl-lattice-
symmetry l.12258–12259, proof l.12302–12318, and prop:rgnl-scaled-correction l.12525–12544 at
`k = 0`) for the objects `levelZeroFluctuationLogarithmOf` and `levelZeroScaledCorrectionOf` at a
family `Z` of box coordinates and photon parameters. Each statement is its source with `Z` in the
place of the torus's own family and the premise `hZ`: `Z` is a family of
`IsWeakenedFluctuationFamily` at level `0` and cube count `K = L K'` (any radii); only its clause
`linkMap_blockSymm`, the covariance with transformed parameters at the reflection eigenbasis `b`
(l.6195–6200), is read, at the box map of the signed basis permutation
(`exists_apply_boxSignedPerm_hZ_of_linkMap_blockSymm`). The sources' hypothesis `Odd K` is dropped:
only the box lemma of the torus's own family read it.

## Main results

* `isLatticeCovariant_levelZeroScaledCorrectionOf_spinGroup`: lattice covariance.
-/

@[expose] public section

noncomputable section

open Finset Function Matrix ExteriorAlgebra LatticeGauge LatticeGauge.Abelian CubicalCell
  Parametrix ChamberDirac AffineSignedPerm EuclideanSpace
open scoped Kronecker

namespace AbelianGauge

open Extraction OddCover

section LevelZeroBoxActivityOf

variable {L M K K' : ℕ} [NeZero L] [NeZero M] [NeZero K] [NeZero K'] {s : Type*}
  [DecidableEq s] [Fintype s]

/-- **The level-zero `F(Y)` under the lattice symmetries with the photon box map, at a
family** (`exists_levelZeroFiniteActivity_boxSignedPerm` with the family `Z` covariant with
transformed parameters at the reflection eigenbasis `b` (`hZ`); QED3.tex 31a47c5
l.12312–12317 at `k = 0`; the box form `exists_apply_boxSignedPerm_hZ_of_linkMap_blockSymm`). -/
theorem exists_levelZeroFiniteActivity_boxSignedPerm_of_linkMap_blockSymm
    [LinearOrder (ActivityLeg (L ^ 0 * (L * (M * K'))) (L ^ 0 * M) s)]
    [LinearOrder (ChamberSite (L ^ 0 * (L * (M * K'))) × s)]
    (hL : Odd L) (hM : Odd M)
    (hK' : Odd K') (hdvd : L ∣ L ^ 0 * M) (hodd : Odd (L ^ 0 * M / L))
    (hN3 : 3 * (L ^ 0 * M) + L ≤ L ^ 0 * (L * (M * K')))
    {r : SignedPerm (Fin 3)} (hr : r.right = 1) (a : Fin 3 → ℤ) {κb : Type*} [Fintype κb]
    {b : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L)} (hb : IsReflectionEigenbasis b)
    {Z : ((Fin 3 → ZMod (M * K')) × κb ⊕ NoncentralFace (Fin 3) L (M * K') → ℝ) →
      ((Fin 3 → ZMod (L * K')) ⊕ (Fin 3 → ZMod K') → ℂ) →
        LatticeLink (Fin 3 → ZMod (L ^ 0 * (L * (M * K')))) (Fin 3) → ℂ}
    {rZ pZ eZ εZ θZ : ℝ}
    (hZ : IsWeakenedFluctuationFamily L 0 M K' b rZ pZ eZ εZ θZ Z)
    {γ : Fin 3 → Matrix s s ℂ} {w : Fin 4 → ℝ} {ρ : ℝ} (m q α : ℝ) {S S' : Matrix s s ℂ}
    (hS : S * S' = 1)
    (hB : ∀ r' i, bondHopping γ w ρ (r * r') i = S * bondHopping γ w ρ r' i * S')
    (Γ : Matrix s s ℂ) (bL : ℝ) {αχ : Set.powersetCard (Fin 3) 1 → ℝ}
    (hχ : ∀ ν, Complex.exp (Complex.I * q * αχ (Set.powersetCard.ofSingleton ν)) = -1)
    (m' : ℂ) {𝒳 : Finset (Finset (Fin 3 → ZMod (L * K')))}
    (h𝒳 : ∀ X, (MulAction.toPerm (α := AffineSignedPerm (Fin 3)) (blockSymm L r a)).finsetCongr X ∈
      𝒳 ↔ X ∈ 𝒳) :
    ∃ t : κb → ℤˣ, ∀ (p₀ : ℝ) (z : (Fin 3 → ZMod (M * K')) × κb ⊕
        NoncentralFace (Fin 3) L (M * K') → Set.Icc (-p₀) p₀)
      (Bl : LatticeLink (Fin 3 → ZMod (L ^ 0 * (L * (M * K')))) (Fin 3) → ℂ)
      (ζ ζ' : (LatticeLink (Fin 3 → ZMod (L ^ 0 * (L * (M * K')))) (Fin 3) → ℂ) ×
        (LatticeLink (Fin 3 → ZMod (L ^ 0 * (L * (M * K')))) (Fin 3) → ℂ)),
      ζ.1 + ζ.2 = (Bl + fun l ↦ ((CubicalCochain.seam (n := fun _ ↦ L ^ 0 * (L * (M * K'))) αχ
        (LatticeLink.equivCubicalCell l) : ℝ) : ℂ)) →
      ζ'.1 + ζ'.2 = (connectionAct (blockSymm (L * (L ^ 0 * M)) r a) Bl + fun l ↦
        ((CubicalCochain.seam (n := fun _ ↦ L ^ 0 * (L * (M * K'))) αχ
          (LatticeLink.equivCubicalCell l) : ℝ) : ℂ)) →
      ∀ Y : Finset (Fin 3 → ZMod (L * K')),
      levelZeroFiniteActivity (sc := L ^ 0 * M) γ w ρ (ZMod.torusCast _)
          (fun x ↦ torusCoarse L (M * K') (torusCoarse (L ^ 0) (L * (M * K')) x)) L m Γ bL
          (nestedPhaseMap (ZMod.torusCast _) L 1 ZMod.torusLift) q α L m'
          (Z (fun Υ ↦
            (ProbabilityTheory.boxSignedPerm
              (sliceBasisSignedPerm (M * K') hL hr ((M : ℤ) • a + (fun _ ↦ ((M / 2 : ℕ) : ℤ)) -
                r • fun _ ↦ ((M / 2 : ℕ) : ℤ)) t).right
              (fun Υ' ↦ (sliceBasisSignedPerm (M * K') hL hr ((M : ℤ) • a +
                (fun _ ↦ ((M / 2 : ℕ) : ℤ)) - r • fun _ ↦ ((M / 2 : ℕ) : ℤ)) t).left
                  ((sliceBasisSignedPerm (M * K') hL hr ((M : ℤ) • a +
                    (fun _ ↦ ((M / 2 : ℕ) : ℤ)) - r • fun _ ↦ ((M / 2 : ℕ) : ℤ)) t).right Υ'))
              p₀ z Υ : ℝ)))
          𝒳 ζ'
          ((MulAction.toPerm (α := AffineSignedPerm (Fin 3)) (blockSymm L r a)).finsetCongr Y) =
        ExteriorAlgebra.map ((pairMap
            (siteSpinMatrix (chamberSiteAct (blockSymm (L * (L ^ 0 * M)) r a))
            (fun x ↦ latticeSymmetrySign (L ^ 0 * (L * (M * K')))
              (blockSymm (L * (L ^ 0 * M)) r a) x.1) S')
            (siteSpinMatrix (chamberSiteAct (blockSymm (L * (L ^ 0 * M)) r a))
              (fun x ↦ latticeSymmetrySign (L ^ 0 * (L * (M * K')))
                (blockSymm (L * (L ^ 0 * M)) r a) x.1) Sᵀ)).prodMap
            (chamberLatticeSubst (blockSymm (L * (L ^ 0 * M)) r a)
              (latticeSymmetrySign (L ^ 0 * (L * (M * K'))) (blockSymm (L * (L ^ 0 * M)) r a))
              ![S', Sᵀ]))
          (levelZeroFiniteActivity (sc := L ^ 0 * M) γ w ρ (ZMod.torusCast _)
            (fun x ↦ torusCoarse L (M * K') (torusCoarse (L ^ 0) (L * (M * K')) x)) L m Γ bL
            (nestedPhaseMap (ZMod.torusCast _) L 1 ZMod.torusLift) q α L m'
            (Z fun Υ ↦ (z Υ : ℝ)) 𝒳 ζ Y) := by
  have hsco : Odd (L ^ 0 * M) := by simpa using hM
  have hg := blockSymm_mul_eq hsco hL r a
  have hG : blockSymm M r ((L : ℤ) • a + (fun _ ↦ ((L / 2 : ℕ) : ℤ)) -
      r • (fun _ ↦ ((L / 2 : ℕ) : ℤ))) = blockSymm (M * L) r a := by
    rw [mul_comm M L]
    exact (blockSymm_mul_eq hM hL r a).symm
  obtain ⟨t, ht⟩ := exists_apply_boxSignedPerm_hZ_of_linkMap_blockSymm 0 hb
    hZ.linkMap_blockSymm hL hM hK' hr _ a hG (Fin 3 → ZMod (L * K'))
  refine ⟨t, fun p₀ z Bl ζ ζ' hζ hζ' Y ↦ ?_⟩
  have hNK : L ^ 0 * M * (L * K') = L ^ 0 * (L * (M * K')) := by ring
  refine levelZeroFiniteActivity_finsetCongr_blockSymm_mul_add_seam hL hNK hdvd hodd hN3 rfl m q
    α r a hS hB Γ bL hχ m' (fun σ ↦ ?_) h𝒳 Bl hζ hζ' Y
  rw [hg]
  exact ht p₀ z _ (fun j ↦ by
    rcases j with c | c <;> simp only [Polymer.weakeningParamPerm, Equiv.sumCongr_apply,
      Sum.map_inl, Sum.map_inr, MulAction.toPerm_apply, blockSymm_one_fineTranslation]) σ

/-- **eq:rgnl-lattice-symmetry for `E_0^#` at a family**
(`isLatticeCovariant_levelZeroFluctuationLogarithm` with the family `Z` and the premise `hZ`;
QED3.tex 31a47c5 l.12258–12259 at `k = 0`). -/
theorem isLatticeCovariant_levelZeroFluctuationLogarithmOf
    [LinearOrder (ActivityLeg (L ^ 0 * (L * (M * K'))) (L ^ 0 * M) s)]
    [LinearOrder (ChamberSite (L ^ 0 * (L * (M * K'))) × s)]
    (hL : Odd L) (hM : Odd M)
    (hK' : Odd K') (hdvd : L ∣ L ^ 0 * M) (hodd : Odd (L ^ 0 * M / L))
    (hN3 : 3 * (L ^ 0 * M) + L ≤ L ^ 0 * (L * (M * K')))
    {r : SignedPerm (Fin 3)} (hr : r.right = 1) (a : Fin 3 → ℤ) {κb : Type*} [Fintype κb]
    {b : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L)} (hb : IsReflectionEigenbasis b)
    {Z : ((Fin 3 → ZMod (M * K')) × κb ⊕ NoncentralFace (Fin 3) L (M * K') → ℝ) →
      ((Fin 3 → ZMod (L * K')) ⊕ (Fin 3 → ZMod K') → ℂ) →
        LatticeLink (Fin 3 → ZMod (L ^ 0 * (L * (M * K')))) (Fin 3) → ℂ}
    {rZ pZ eZ εZ θZ : ℝ}
    (hZ : IsWeakenedFluctuationFamily L 0 M K' b rZ pZ eZ εZ θZ Z)
    {γ : Fin 3 → Matrix s s ℂ} {w : Fin 4 → ℝ} {ρ : ℝ} (m q α : ℝ) {S S' : Matrix s s ℂ}
    (hS : S * S' = 1)
    (hB : ∀ r' i, bondHopping γ w ρ (r * r') i = S * bondHopping γ w ρ r' i * S')
    (Γ : Matrix s s ℂ) (bL : ℝ) {αχ : Set.powersetCard (Fin 3) 1 → ℝ}
    (hχ : ∀ ν, Complex.exp (Complex.I * q * αχ (Set.powersetCard.ofSingleton ν)) = -1)
    (m' : ℂ) {𝒳 𝒴 Λ : Finset (Finset (Fin 3 → ZMod (L * K')))}
    (h𝒳 : ∀ X, (MulAction.toPerm (α := AffineSignedPerm (Fin 3)) (blockSymm L r a)).finsetCongr X ∈
      𝒳 ↔ X ∈ 𝒳)
    (h𝒴 : ∀ X, (MulAction.toPerm (α := AffineSignedPerm (Fin 3)) (blockSymm L r a)).finsetCongr X ∈
      𝒴 ↔ X ∈ 𝒴)
    (hΛ : ∀ X, (MulAction.toPerm (α := AffineSignedPerm (Fin 3)) (blockSymm L r a)).finsetCongr X ∈
      Λ ↔ X ∈ Λ) (p₀ : ℝ) [Fact (0 < p₀)]
    (wl : ActivityLeg (L ^ 0 * (L * (M * K'))) (L ^ 0 * M) s ×ₗ Fin 2 → ℝ) [Fact (∀ j, 0 < wl j)]
    [Fact (∀ g, 0 < Sum.elim (fun _ ↦ Real.sqrt 48) wl
      (ofLex g : ((ChamberSite (L ^ 0 * (L * (M * K'))) × s) ×ₗ Fin 2) ⊕ _))] :
    IsLatticeCovariant
      (MulAction.toPerm (α := AffineSignedPerm (Fin 3)) (blockSymm L r a)).finsetCongr
      (fun ζ : (LatticeLink (Fin 3 → ZMod (L ^ 0 * (L * (M * K')))) (Fin 3) → ℂ) ×
          (LatticeLink (Fin 3 → ZMod (L ^ 0 * (L * (M * K')))) (Fin 3) → ℂ) ↦
        (connectionAct (blockSymm (L * (L ^ 0 * M)) r a) (ζ.1 - fun l ↦
          ((CubicalCochain.seam (n := fun _ ↦ L ^ 0 * (L * (M * K'))) αχ
            (LatticeLink.equivCubicalCell l) : ℝ) : ℂ)) + fun l ↦
          ((CubicalCochain.seam (n := fun _ ↦ L ^ 0 * (L * (M * K'))) αχ
            (LatticeLink.equivCubicalCell l) : ℝ) : ℂ),
          connectionAct (blockSymm (L * (L ^ 0 * M)) r a) ζ.2))
      (chamberLatticeSubst (blockSymm (L * (L ^ 0 * M)) r a)
        (latticeSymmetrySign (L ^ 0 * (L * (M * K'))) (blockSymm (L * (L ^ 0 * M)) r a))
        ![S', Sᵀ]) Set.univ
      (levelZeroFluctuationLogarithmOf γ w ρ (ZMod.torusCast _)
        (fun x ↦ torusCoarse L (M * K') (torusCoarse (L ^ 0) (L * (M * K')) x)) L m Γ bL
        (nestedPhaseMap (ZMod.torusCast _) L 1 ZMod.torusLift) q α m' 𝒳 Z p₀ wl 𝒴 Λ) := by
  obtain ⟨t, ht⟩ := exists_levelZeroFiniteActivity_boxSignedPerm_of_linkMap_blockSymm hL hM hK'
    hdvd hodd
    hN3 hr a hb hZ m q α hS hB Γ bL hχ m' h𝒳
  let π := sliceBasisSignedPerm (M * K') hL hr ((M : ℤ) • a + (fun _ ↦ ((M / 2 : ℕ) : ℤ)) -
    r • fun _ ↦ ((M / 2 : ℕ) : ℤ)) t
  have hσb := ProbabilityTheory.measurePreserving_boxSignedPerm (Fact.out : 0 < p₀) π.right
    (fun Υ' ↦ π.left (π.right Υ'))
  have hεne : ∀ x, latticeSymmetrySign (L ^ 0 * (L * (M * K')))
      (blockSymm (L * (L ^ 0 * M)) r a) x ≠ 0 := fun x h ↦ by
    have h1 := latticeSymmetrySign_mul_self (L ^ 0 * (L * (M * K')))
      (blockSymm (L * (L ^ 0 * M)) r a) x
    rw [h, zero_mul] at h1
    exact zero_ne_one h1
  have hS'd : S'.det ≠ 0 := fun h ↦ by
    have h1 := congrArg Matrix.det hS
    rw [Matrix.det_mul, h, mul_zero, Matrix.det_one] at h1
    exact zero_ne_one h1
  have hSd : (Sᵀ).det ≠ 0 := fun h ↦ by
    have h1 := congrArg Matrix.det hS
    rw [Matrix.det_mul, ← Matrix.det_transpose S, h, zero_mul, Matrix.det_one] at h1
    exact zero_ne_one h1
  have hdetA := det_chamberLatticeSubst_ne_zero (sc := L ^ 0 * M)
    (blockSymm (L * (L ^ 0 * M)) r a) hεne (M := ![S', Sᵀ]) fun ω ↦ by
      fin_cases ω
      · exact hS'd
      · exact hSd
  have hPQ := siteSpinMatrix_mul_transpose (chamberSiteAct (blockSymm (L * (L ^ 0 * M)) r a))
    (ε₀ := fun x ↦ latticeSymmetrySign (L ^ 0 * (L * (M * K')))
      (blockSymm (L * (L ^ 0 * M)) r a) x.1)
    (ε₁ := fun x ↦ latticeSymmetrySign (L ^ 0 * (L * (M * K')))
      (blockSymm (L * (L ^ 0 * M)) r a) x.1)
    (fun v ↦ latticeSymmetrySign_mul_self _ _ v.1) (M₀ := S') (M₁ := Sᵀ)
    (by rw [Matrix.transpose_transpose, hS])
  let φg : SimpleGraph.cubeWallGraph (Fin 3) (ZMod (L * K')) ≃g
      SimpleGraph.cubeWallGraph (Fin 3) (ZMod (L * K')) :=
    ⟨MulAction.toPerm (blockSymm L r a), fun {x y} ↦ cubeWallGraph_adj_smul (blockSymm L r a) x y⟩
  let τ : 𝒴 ≃ 𝒴 := Equiv.subtypeEquiv
    (MulAction.toPerm (α := AffineSignedPerm (Fin 3)) (blockSymm L r a)).finsetCongr
    fun X ↦ (h𝒴 X).symm
  refine isLatticeCovariant_fluctuationActivity_liftContinuous_pairMap_const wl (Real.sqrt 48)
    (fun _ : (Fin 3 → ZMod (M * K')) × κb ⊕ NoncentralFace (Fin 3) L (M * K') ↦
      ProbabilityTheory.boxGaussian p₀) (Units.mk0 (48⁻¹ : ℂ) inv_fortyEight_ne_zero)
    (siteSpinMatrix (chamberSiteAct (blockSymm (L * (L ^ 0 * M)) r a))
      (fun x ↦ latticeSymmetrySign (L ^ 0 * (L * (M * K'))) (blockSymm (L * (L ^ 0 * M)) r a) x.1)
      S')
    (siteSpinMatrix (chamberSiteAct (blockSymm (L * (L ^ 0 * M)) r a))
      (fun x ↦ latticeSymmetrySign (L ^ 0 * (L * (M * K'))) (blockSymm (L * (L ^ 0 * M)) r a) x.1)
      Sᵀ) (by convert hPQ) _ hdetA _ hσb φg τ Subtype.val (fun _ ↦ rfl) _ Set.univ
    (fun ζ Y z ↦ levelZeroFiniteActivity (sc := L ^ 0 * M) γ w ρ (ZMod.torusCast _)
      (fun x ↦ torusCoarse L (M * K') (torusCoarse (L ^ 0) (L * (M * K')) x)) L m Γ bL
      (nestedPhaseMap (ZMod.torusCast _) L 1 ZMod.torusLift) q α L m'
      (Z fun c ↦ (z c : ℝ)) 𝒳 ζ Y)
    (fun ζ _ Y z ↦ ?_) Λ hΛ
  refine ht p₀ z (ζ.1 - (fun l ↦ ((CubicalCochain.seam (n := fun _ ↦ L ^ 0 * (L * (M * K'))) αχ
    (LatticeLink.equivCubicalCell l) : ℝ) : ℂ)) + ζ.2) ζ _ (by abel) ?_ Y
  simp only [map_add, map_sub]
  abel

/-- **eq:rgnl-lattice-symmetry for `E_0^#` at a family at the seam translation**
(`isLatticeCovariant_levelZeroFluctuationLogarithm_add_seam` with the family `Z` and the premise
`hZ`). -/
theorem isLatticeCovariant_levelZeroFluctuationLogarithmOf_add_seam
    [LinearOrder (ActivityLeg (L ^ 0 * (L * (M * K'))) (L ^ 0 * M) s)]
    [LinearOrder (ChamberSite (L ^ 0 * (L * (M * K'))) × s)]
    (hL : Odd L) (hM : Odd M)
    (hK' : Odd K') (hdvd : L ∣ L ^ 0 * M) (hodd : Odd (L ^ 0 * M / L))
    (hN3 : 3 * (L ^ 0 * M) + L ≤ L ^ 0 * (L * (M * K')))
    {r : SignedPerm (Fin 3)} (hr : r.right = 1) (a : Fin 3 → ℤ) {κb : Type*} [Fintype κb]
    {b : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L)} (hb : IsReflectionEigenbasis b)
    {Z : ((Fin 3 → ZMod (M * K')) × κb ⊕ NoncentralFace (Fin 3) L (M * K') → ℝ) →
      ((Fin 3 → ZMod (L * K')) ⊕ (Fin 3 → ZMod K') → ℂ) →
        LatticeLink (Fin 3 → ZMod (L ^ 0 * (L * (M * K')))) (Fin 3) → ℂ}
    {rZ pZ eZ εZ θZ : ℝ}
    (hZ : IsWeakenedFluctuationFamily L 0 M K' b rZ pZ eZ εZ θZ Z)
    {γ : Fin 3 → Matrix s s ℂ} {w : Fin 4 → ℝ} {ρ : ℝ} (m q α : ℝ) {S S' : Matrix s s ℂ}
    (hS : S * S' = 1)
    (hB : ∀ r' i, bondHopping γ w ρ (r * r') i = S * bondHopping γ w ρ r' i * S')
    (Γ : Matrix s s ℂ) (bL : ℝ) {αχ : Set.powersetCard (Fin 3) 1 → ℝ}
    (hχ : ∀ ν, Complex.exp (Complex.I * q * αχ (Set.powersetCard.ofSingleton ν)) = -1)
    (m' : ℂ) {𝒳 𝒴 Λ : Finset (Finset (Fin 3 → ZMod (L * K')))}
    (h𝒳 : ∀ X, (MulAction.toPerm (α := AffineSignedPerm (Fin 3)) (blockSymm L r a)).finsetCongr X ∈
      𝒳 ↔ X ∈ 𝒳)
    (h𝒴 : ∀ X, (MulAction.toPerm (α := AffineSignedPerm (Fin 3)) (blockSymm L r a)).finsetCongr X ∈
      𝒴 ↔ X ∈ 𝒴)
    (hΛ : ∀ X, (MulAction.toPerm (α := AffineSignedPerm (Fin 3)) (blockSymm L r a)).finsetCongr X ∈
      Λ ↔ X ∈ Λ) (p₀ : ℝ) [Fact (0 < p₀)]
    (wl : ActivityLeg (L ^ 0 * (L * (M * K'))) (L ^ 0 * M) s ×ₗ Fin 2 → ℝ) [Fact (∀ j, 0 < wl j)]
    [Fact (∀ g, 0 < Sum.elim (fun _ ↦ Real.sqrt 48) wl
      (ofLex g : ((ChamberSite (L ^ 0 * (L * (M * K'))) × s) ×ₗ Fin 2) ⊕ _))] :
    IsLatticeCovariant
      (MulAction.toPerm (α := AffineSignedPerm (Fin 3)) (blockSymm L r a)).finsetCongr
      (connectionPairAct (blockSymm (L * (L ^ 0 * M)) r a))
      (chamberLatticeSubst (blockSymm (L * (L ^ 0 * M)) r a)
        (latticeSymmetrySign (L ^ 0 * (L * (M * K'))) (blockSymm (L * (L ^ 0 * M)) r a))
        ![S', Sᵀ]) Set.univ
      (fun X ζ ↦ levelZeroFluctuationLogarithmOf γ w ρ (ZMod.torusCast _)
        (fun x ↦ torusCoarse L (M * K') (torusCoarse (L ^ 0) (L * (M * K')) x)) L m Γ bL
        (nestedPhaseMap (ZMod.torusCast _) L 1 ZMod.torusLift) q α m' 𝒳 Z p₀ wl 𝒴 Λ X
        (ζ.1 + fun l ↦ ((CubicalCochain.seam (n := fun _ ↦ L ^ 0 * (L * (M * K'))) αχ
          (LatticeLink.equivCubicalCell l) : ℝ) : ℂ), ζ.2)) := fun X ζ _ ↦ by
  have key := isLatticeCovariant_levelZeroFluctuationLogarithmOf hL hM hK' hdvd hodd hN3
    hr a hb hZ m q α hS hB Γ bL hχ m' h𝒳 h𝒴 hΛ p₀ wl X
    (ζ.1 + fun l ↦ ((CubicalCochain.seam (n := fun _ ↦ L ^ 0 * (L * (M * K'))) αχ
      (LatticeLink.equivCubicalCell l) : ℝ) : ℂ), ζ.2) (Set.mem_univ _)
  beta_reduce at key
  rw [add_sub_cancel_right] at key
  exact key

end LevelZeroBoxActivityOf

section ScaledLatticeOf

variable {L M K' : ℕ} [NeZero L] [NeZero M] [NeZero K']

/-- **The lattice clause of `E_0^*` at a family** (`isLatticeCovariant_levelZeroScaledCorrection`
with the family `Z` and the premise `hZ`). -/
theorem isLatticeCovariant_levelZeroScaledCorrectionOf
    [LinearOrder (ActivityLeg (L ^ 0 * (L * (M * K'))) (L ^ 0 * M) (Fin 2 ⊕ Fin 2))]
    [LinearOrder (ActivityLeg (L * L ^ 0 * (M * K')) (L * L ^ 0 * M) (Fin 2 ⊕ Fin 2))]
    [LinearOrder (ChamberSite (L ^ 0 * (L * (M * K'))) × (Fin 2 ⊕ Fin 2))]
    (hL : Odd L) (hM : Odd M) (hK' : Odd K') (hdvd : L ∣ L ^ 0 * M)
    (hodd : Odd (L ^ 0 * M / L)) (hN3 : 3 * (L ^ 0 * M) + L ≤ L ^ 0 * (L * (M * K')))
    {r : SignedPerm (Fin 3)} (hr : r.right = 1) (a : Fin 3 → ℤ) {κb : Type*} [Fintype κb]
    {b : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L)} (hb : IsReflectionEigenbasis b)
    {Z : ((Fin 3 → ZMod (M * K')) × κb ⊕ NoncentralFace (Fin 3) L (M * K') → ℝ) →
      ((Fin 3 → ZMod (L * K')) ⊕ (Fin 3 → ZMod K') → ℂ) →
        LatticeLink (Fin 3 → ZMod (L ^ 0 * (L * (M * K')))) (Fin 3) → ℂ}
    {rZ pZ eZ εZ θZ : ℝ}
    (hZ : IsWeakenedFluctuationFamily L 0 M K' b rZ pZ eZ εZ θZ Z)
    {γ : Fin 3 → Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ} {w : Fin 4 → ℝ} {ρ : ℝ} (m q α : ℝ)
    {S S' : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ} (hS : S * S' = 1)
    (hB : ∀ r' i, bondHopping γ w ρ (r * r') i = S * bondHopping γ w ρ r' i * S')
    (Γ : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ) (bL : ℝ)
    {αχ : Set.powersetCard (Fin 3) 1 → ℝ}
    (hχ : ∀ ν, Complex.exp (Complex.I * q * αχ (Set.powersetCard.ofSingleton ν)) = -1)
    (m' : ℂ) {𝒳 𝒴 Λ 𝒳' : Finset (Finset (Fin 3 → ZMod (L * K')))}
    (h𝒳 : ∀ X, (MulAction.toPerm (α := AffineSignedPerm (Fin 3)) (blockSymm L r a)).finsetCongr X ∈
      𝒳 ↔ X ∈ 𝒳)
    (h𝒴 : ∀ X, (MulAction.toPerm (α := AffineSignedPerm (Fin 3)) (blockSymm L r a)).finsetCongr X ∈
      𝒴 ↔ X ∈ 𝒴)
    (hΛ : ∀ X, (MulAction.toPerm (α := AffineSignedPerm (Fin 3)) (blockSymm L r a)).finsetCongr X ∈
      Λ ↔ X ∈ Λ)
    (h𝒳' : ∀ X, (MulAction.toPerm (α := AffineSignedPerm (Fin 3)) (blockSymm L r a)).finsetCongr
      X ∈ 𝒳' ↔ X ∈ 𝒳') (p₀ : ℝ) [Fact (0 < p₀)]
    (wl : ActivityLeg (L ^ 0 * (L * (M * K'))) (L ^ 0 * M) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 → ℝ)
    [Fact (∀ j, 0 < wl j)]
    [Fact (∀ g, 0 < Sum.elim (fun _ ↦ Real.sqrt 48) wl
      (ofLex g : ((ChamberSite (L ^ 0 * (L * (M * K'))) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2) ⊕ _))]
    (dom' : Set ((LatticeLink (Fin 3 → ZMod (L * L ^ 0 * (M * K'))) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod (L * L ^ 0 * (M * K'))) (Fin 3) → ℂ))) :
    IsLatticeCovariant (MulAction.toPerm (α := AffineSignedPerm (Fin 3))
        (blockSymm 1 r a)).finsetCongr
      (connectionPairAct (blockSymm (L * L ^ 0 * M) r a))
      (chamberLatticeSubst (blockSymm (L * L ^ 0 * M) r a)
        (latticeSymmetrySign (L * L ^ 0 * (M * K')) (blockSymm (L * L ^ 0 * M) r a)) ![S', Sᵀ])
      dom'
      (levelZeroScaledCorrectionOf γ w ρ (ZMod.torusCast _)
        (fun x ↦ torusCoarse L (M * K') (torusCoarse (L ^ 0) (L * (M * K')) x)) L m Γ bL
        (nestedPhaseMap (ZMod.torusCast (L ^ 0 * (L * (M * K')))) L 1 ZMod.torusLift) q α αχ m'
        𝒳 Z p₀ wl 𝒴 Λ 𝒳') := by
  have hE := isLatticeCovariant_levelZeroFluctuationLogarithmOf_add_seam
    hL hM hK' hdvd hodd hN3 hr a hb hZ m q α hS hB Γ bL hχ m' h𝒳 h𝒴 hΛ
    p₀ wl
  have hg : blockSymm (L * (L ^ 0 * M)) r a = blockSymm (L * L ^ 0 * M) r a := by
    rw [Nat.mul_assoc]
  have hε : latticeSymmetrySign (L * L ^ 0 * (M * K')) (blockSymm (L * L ^ 0 * M) r a) ∘
      siteCast (show L ^ 0 * (L * (M * K')) = L * L ^ 0 * (M * K') by ring) =
      latticeSymmetrySign (L ^ 0 * (L * (M * K'))) (blockSymm (L * L ^ 0 * M) r a) :=
    funext fun x ↦ latticeSymmetrySign_siteCast _ _ x
  rw [hg, ← hε] at hE
  intro Y ζ hζ
  unfold levelZeroScaledCorrectionOf
  exact reblockFamily_equiv 𝒳' (fun X ↦ X.image (torusCoarse L K')) _
    (connectionScale L (L ^ 0) (M * K')) _ _ (Equiv.injective _) h𝒳'
    (fun X ↦ image_torusCoarse_finsetCongr hL r a X) _ _
    (connectionScale_connectionPairAct L (L ^ 0) (M * K') _) _ _
    (chamberLegScaling_comp_chamberLatticeSubst _ _ L α _ _ _) (dom := Set.univ)
    (fun _ _ ↦ Set.mem_univ _) (fun X _ ζ hζ ↦ hE X ζ hζ) Y hζ

/-- **The lattice clause of `E_0^* ∈ K_1^{x,ℂ}` at a family, for the spin group**
(`isLatticeCovariant_levelZeroScaledCorrection_spinGroup` with the family `Z` and the premise
`hZ`). -/
theorem isLatticeCovariant_levelZeroScaledCorrectionOf_spinGroup (w : Fin 4 → ℝ) (ρ m : ℝ)
    (Γ : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ) (bL q α : ℝ)
    {αχ : Set.powersetCard (Fin 3) 1 → ℝ}
    (hχ : ∀ ν, Complex.exp (Complex.I * q * αχ (Set.powersetCard.ofSingleton ν)) = -1)
    (hL : Odd L) (hM : Odd M) (hK' : Odd K') (hdvd : L ∣ L ^ 0 * M)
    (hodd : Odd (L ^ 0 * M / L)) (hN3 : 3 * (L ^ 0 * M) + L ≤ L ^ 0 * (L * (M * K')))
    [LinearOrder (ActivityLeg (L ^ 0 * (L * (M * K'))) (L ^ 0 * M) (Fin 2 ⊕ Fin 2))]
    [LinearOrder (ActivityLeg (L * L ^ 0 * (M * K')) (L * L ^ 0 * M) (Fin 2 ⊕ Fin 2))]
    [LinearOrder (ChamberSite (L ^ 0 * (L * (M * K'))) × (Fin 2 ⊕ Fin 2))] (m' : ℂ)
    {𝒳 𝒴 Λ 𝒳' : Finset (Finset (Fin 3 → ZMod (L * K')))}
    (h𝒳c : ∀ X, X ∈ 𝒳 ↔ ((SimpleGraph.cubeWallGraph (Fin 3) (ZMod (L * K'))).induce
      (X : Set (Fin 3 → ZMod (L * K')))).Connected)
    (h𝒴c : ∀ X, X ∈ 𝒴 ↔ ((SimpleGraph.cubeWallGraph (Fin 3) (ZMod (L * K'))).induce
      (X : Set (Fin 3 → ZMod (L * K')))).Connected)
    (hΛc : ∀ X, X ∈ Λ ↔ ((SimpleGraph.cubeWallGraph (Fin 3) (ZMod (L * K'))).induce
      (X : Set (Fin 3 → ZMod (L * K')))).Connected)
    (h𝒳'c : ∀ X, X ∈ 𝒳' ↔ ((SimpleGraph.cubeWallGraph (Fin 3) (ZMod (L * K'))).induce
      (X : Set (Fin 3 → ZMod (L * K')))).Connected) {κb : Type*} [Fintype κb]
    {b : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L)} (hb : IsReflectionEigenbasis b)
    {Z : ((Fin 3 → ZMod (M * K')) × κb ⊕ NoncentralFace (Fin 3) L (M * K') → ℝ) →
      ((Fin 3 → ZMod (L * K')) ⊕ (Fin 3 → ZMod K') → ℂ) →
        LatticeLink (Fin 3 → ZMod (L ^ 0 * (L * (M * K')))) (Fin 3) → ℂ}
    {rZ pZ eZ εZ θZ : ℝ}
    (hZ : IsWeakenedFluctuationFamily L 0 M K' b rZ pZ eZ εZ θZ Z)
    (p₀ : ℝ) [Fact (0 < p₀)]
    (wl : ActivityLeg (L ^ 0 * (L * (M * K'))) (L ^ 0 * M) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 → ℝ)
    [Fact (∀ j, 0 < wl j)]
    [Fact (∀ g, 0 < Sum.elim (fun _ ↦ Real.sqrt 48) wl
      (ofLex g : ((ChamberSite (L ^ 0 * (L * (M * K'))) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2) ⊕ _))]
    (dom' : Set ((LatticeLink (Fin 3 → ZMod (L * L ^ 0 * (M * K'))) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod (L * L ^ 0 * (M * K'))) (Fin 3) → ℂ))) :
    ∀ S ∈ chamberSpinGroup, ∀ r : SignedPerm (Fin 3), r.right = 1 →
      (∀ μ, (S : Matrix _ _ ℂ) * chamberGamma μ * ((S⁻¹ : (Matrix _ _ ℂ)ˣ) : Matrix _ _ ℂ) =
        ((r.left μ : ℤ) : ℂ) • chamberGamma μ) → ∀ a : Fin 3 → ℤ,
      IsLatticeCovariant (MulAction.toPerm (α := AffineSignedPerm (Fin 3))
          (blockSymm 1 r a)).finsetCongr
        (connectionPairAct (blockSymm (L * L ^ 0 * M) r a))
        (chamberLatticeSubst (blockSymm (L * L ^ 0 * M) r a)
          (latticeSymmetrySign (L * L ^ 0 * (M * K')) (blockSymm (L * L ^ 0 * M) r a))
          ![((S⁻¹ : (Matrix _ _ ℂ)ˣ) : Matrix _ _ ℂ), (S : Matrix _ _ ℂ)ᵀ]) dom'
        (levelZeroScaledCorrectionOf chamberGamma w ρ (ZMod.torusCast _)
          (fun x ↦ torusCoarse L (M * K') (torusCoarse (L ^ 0) (L * (M * K')) x)) L m Γ bL
          (nestedPhaseMap (ZMod.torusCast (L ^ 0 * (L * (M * K')))) L 1 ZMod.torusLift) q α αχ
          m' 𝒳 Z p₀ wl 𝒴 Λ 𝒳') := fun S _ r hr hSr a ↦
  isLatticeCovariant_levelZeroScaledCorrectionOf hL hM hK' hdvd hodd hN3 hr a hb hZ m q α
    (Units.mul_inv S) (bondHopping_mul_eq_of_conj_eq hr hSr (Units.mul_inv S) w ρ) Γ bL hχ m'
    (fun X ↦ by rw [h𝒳c, h𝒳c]; exact connected_induce_finsetCongr_toPerm _ X)
    (fun X ↦ by rw [h𝒴c, h𝒴c]; exact connected_induce_finsetCongr_toPerm _ X)
    (fun X ↦ by rw [hΛc, hΛc]; exact connected_induce_finsetCongr_toPerm _ X)
    (fun X ↦ by rw [h𝒳'c, h𝒳'c]; exact connected_induce_finsetCongr_toPerm _ X) p₀ wl dom'

end ScaledLatticeOf

end AbelianGauge
