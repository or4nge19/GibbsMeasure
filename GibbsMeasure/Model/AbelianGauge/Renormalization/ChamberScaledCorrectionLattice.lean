/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberScaledCorrectionMap

/-!
# The lattice clause of the scaled correction `E_k^*`

The lattice clause of `E_k^*(m, 𝓔) ∈ K_{k+1}^{x,ℂ}` ([NL1, prop:rgnl-scaled-correction], QED3.tex
31a47c5 l.12528; the lattice requirement of `K_{k+1}^{x,ℂ}`, eq:rg-activity-symmetries) is derived
in the source (l.12580, "The map `(S, a) ↦ (S, a/L)` identifies the lattice actions") from the
lattice symmetry of `E_k^#` under the step group `𝔾_k^L` (eq:rgnl-lattice-symmetry, l.12249–12260):
the scaling and the reblocking commute with the actions. This file proves that transport.

* `isLatticeCovariant_chamberScaledCorrection`: if `E_k^#` at the activity legs
  (`chamberActivityLogarithm`) is covariant under the fine representative of a symmetry of level
  `k + 1` (the same affine signed permutation on the sites, `blockSymm L r a'` on the polymers),
  then `E_k^*` is covariant under that symmetry (`reblockFamily_equiv`).
* `Extraction.IsLatticeCovariant.comp_fst`, `…apply_mk_zero`: the first-connection lift of a
  covariant one-connection family is covariant, and the restriction to `𝒞 = 0` of a covariant
  pair family is covariant.
* `isLatticeCovariant_chamberSingleScaledCorrection`: the same transport for the one-connection
  correction (prop:rgnl-scaled-correction read on `K_k`, l.12542–12543).
* `ExteriorAlgebra.det_pairMap`, `det_pairMap_transpose_inv`,
  `map_pairMap_transpose_inv_gaussianForm_one`: the contragredient substitution `ψ ↦ P ψ`,
  `ψ̄ ↦ P⁻ᵀ ψ̄` of the fermion fluctuation pairs has determinant one and fixes the unit Gaussian
  form: the premises `hdet`, `hh` of `map_fluctuationActivity_eq` for the lattice symmetries
  (rs74 §5).

The lattice symmetry of `E_k^#` itself, at the antiperiodic character and the source's data, is
`isLatticeCovariant_chamberActivityLogarithm` (`ChamberFiniteActivityLatticeSymmetry`, which also
states the resulting lattice clause of `E_k^*`); for the first-connection lift of `E ∈ K_k^ℂ` it
is `isLatticeCovariant_chamberActivityLogarithm_extendFamily_fst` (same file, which also states
the lattice clause of `K_{k+1}` for the one-connection correction,
`isLatticeCovariant_chamberSingleScaledCorrection_of_mem_chamberSingleActivitySpace`).

## References

* [NL1] *Nonlinear renormalization step* (QED3.tex at 31a47c5), §§ RGNL symmetries and scaled
  correction.
-/

@[expose] public section

noncomputable section

open Finset ExteriorAlgebra

namespace ExteriorAlgebra

section Contragredient

open Matrix

variable {R κ : Type*} [CommRing R] [Fintype κ] [LinearOrder κ]

/-- **The determinant of a substitution of the generator pairs** (home: `BlockGauge`, after
`det_comp_basisFun_pairMap`): `det (pairMap P Q) = det P · det Q`. -/
theorem det_pairMap (P Q : Matrix κ κ R) : LinearMap.det (pairMap P Q) = P.det * Q.det := by
  have h := Module.Basis.det_comp (Pi.basisFun R (κ ×ₗ Fin 2)) (pairMap P Q)
    (Pi.basisFun R (κ ×ₗ Fin 2))
  rw [Module.Basis.det_self, mul_one, det_comp_basisFun_pairMap] at h
  exact h.symm

/-- **The contragredient substitution has determinant one** (home: `BlockGauge`): `ψ ↦ P ψ`,
`ψ̄ ↦ P⁻ᵀ ψ̄` for an invertible `P` (`det P · det P⁻ᵀ = 1`); the `hdet` of
`map_fluctuationActivity_eq` for the lattice substitution of the fluctuation pairs (rs74 (11)). -/
theorem det_pairMap_transpose_inv {P : Matrix κ κ R} (hP : IsUnit P.det) :
    LinearMap.det (pairMap P Pᵀ⁻¹) = 1 := by
  rw [det_pairMap, Matrix.det_nonsing_inv, Matrix.det_transpose]
  exact Ring.mul_inverse_cancel _ hP

/-- **The contragredient substitution fixes the unit Gaussian form** `-⟨ψ̄, ψ⟩` (home:
`BlockGauge`): `P⁻ᵀ 1 Pᵀ = 1`; the `hh` of `map_fluctuationActivity_eq` at the unit covariance of
the fermion fluctuations (rs74 (10)). -/
theorem map_pairMap_transpose_inv_gaussianForm_one {P : Matrix κ κ R} (hP : IsUnit P.det) :
    map (pairMap P Pᵀ⁻¹) (gaussianForm 1) = gaussianForm (1 : Matrix κ κ R) := by
  rw [map_pairMap_gaussianForm, Matrix.mul_one,
    Matrix.nonsing_inv_mul _ (by rwa [Matrix.det_transpose])]

end Contragredient

end ExteriorAlgebra

namespace AbelianGauge

section ScaledCorrectionLattice

open Function Matrix LatticeGauge LatticeGauge.Abelian Extraction AffineSignedPerm EuclideanSpace

/-- **The first-connection lift of a covariant family is covariant**: if `F` is covariant on
`dom₁` under `connectionAct g`, then `(𝒜, 𝒞) ↦ F(𝒜)` is covariant under `connectionPairAct g` on
`{ζ | ζ.1 ∈ dom₁}`. -/
theorem Extraction.IsLatticeCovariant.comp_fst {N : ℕ} {C G : Type*}
    {φ : Finset C → Finset C} {g : AffineSignedPerm (Fin 3)} {a : (G → ℂ) →ₗ[ℂ] (G → ℂ)}
    {dom₁ : Set (LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℂ)}
    {F : Finset C → (LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℂ) → ExteriorAlgebra ℂ (G → ℂ)}
    (hF : IsLatticeCovariant φ (connectionAct g) a dom₁ F) :
    IsLatticeCovariant φ (connectionPairAct g) a {ζ | ζ.1 ∈ dom₁} fun X ζ ↦ F X ζ.1 :=
  fun X ζ hζ ↦ hF X ζ.1 hζ

/-- **The restriction to `𝒞 = 0` of a covariant pair family is covariant**: if `E` is covariant
under `connectionPairAct g` on `dom`, then `𝒜 ↦ E(𝒜, 0)` is covariant under `connectionAct g` on
`{𝒜 | (𝒜, 0) ∈ dom}` (`g 0 = 0`). -/
theorem Extraction.IsLatticeCovariant.apply_mk_zero {N : ℕ} {C G : Type*}
    {φ : Finset C → Finset C} {g : AffineSignedPerm (Fin 3)} {a : (G → ℂ) →ₗ[ℂ] (G → ℂ)}
    {dom : Set ((LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℂ))}
    {E : Finset C → (LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℂ) → ExteriorAlgebra ℂ (G → ℂ)}
    (hE : IsLatticeCovariant φ (connectionPairAct g) a dom E) :
    IsLatticeCovariant φ (connectionAct g) a {A | (A, 0) ∈ dom} fun X A ↦ E X (A, 0) := by
  intro X A hA
  have h : connectionPairAct g (A, 0) = (connectionAct g A, 0) :=
    Prod.ext rfl (map_zero (connectionAct g))
  exact (congrArg (E (φ X)) h).symm.trans (hE X _ hA)

/-- **The lattice clause of `E_k^*` from that of `E_k^#`** (reduction of the lattice part of [NL1,
prop:rgnl-scaled-correction], QED3.tex 31a47c5 l.12528, l.12580 "The map `(S, a) ↦ (S, a/L)`
identifies the lattice actions", to eq:rgnl-lattice-symmetry, l.12249–12260, for `E_k^#`; that input
is `isLatticeCovariant_chamberActivityLogarithm` at the antiperiodic character, and the instance is
`isLatticeCovariant_chamberScaledCorrection_of_mem_chamberActivitySpace`): let
`g' = blockSymm (L L^k M) r a'` be a lattice symmetry of level `k + 1` (odd `L`; any signed
permutation `r`, translation `a'`, spin matrices `M` and signs `ε'`). Its fine representative is the
same affine signed permutation on the level-`k` sites, acting on the fine polymers by
`blockSymm L r a'` (RN1's `(S, L a')`, `AffineSignedPerm.blockSymm_mul_eq`). If `E_k^#` at the
activity legs (`chamberActivityLogarithm`) is covariant under the fine representative on `domF`, the
reblock family `𝒳'` is invariant and the connection scaling maps `dom'` into `domF` (the source's
eq:rg-scaled-domain-inclusion, l.12520–12522), then `E_k^*` is covariant under `g'` on `dom'`. At
`ε' = latticeSymmetrySign`, `M = ![S⁻¹, Sᵀ]` this is the lattice clause of `K_{k+1}^{x,ℂ}`
(`chamberActivitySpace`) for the restriction of `E_k^*`. -/
theorem isLatticeCovariant_chamberScaledCorrection (w : Fin 4 → ℝ) (ρ : ℝ) (L : ℕ) [NeZero L]
    (α : ℝ) {κb : Type*} [Fintype κb] (bE : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L))
    (M : ℕ) [NeZero M] (k K' : ℕ) [NeZero K'] (m q : ℝ)
    (αχ : Set.powersetCard (Fin 3) 1 → ℝ)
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
    {dom : Set ((LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ))}
    (𝓔 : Finset (Fin 3 → ZMod (L * K')) → dom →
      ExteriorAlgebra ℂ (ActivityLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2) ×ₗ
        Fin 2 → ℂ))
    (hL : Odd L) (r : SignedPerm (Fin 3)) (a' : Fin 3 → ℤ)
    (ε' : (Fin 3 → ZMod (L * L ^ k * (M * K'))) → ℂ)
    (Ms : Fin 2 → Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ)
    (h𝒳' : ∀ X, (MulAction.toPerm (α := AffineSignedPerm (Fin 3))
      (blockSymm L r a')).finsetCongr X ∈ 𝒳' ↔ X ∈ 𝒳')
    {domF : Set ((LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ))}
    {dom' : Set ((LatticeLink (Fin 3 → ZMod (L * L ^ k * (M * K'))) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod (L * L ^ k * (M * K'))) (Fin 3) → ℂ))}
    (hdom : ∀ ζ ∈ dom', connectionScale L (L ^ k) (M * K') ζ ∈ domF)
    (hE : IsLatticeCovariant (MulAction.toPerm (α := AffineSignedPerm (Fin 3))
        (blockSymm L r a')).finsetCongr
      (connectionPairAct (blockSymm (L * L ^ k * M) r a'))
      (chamberLatticeSubst (blockSymm (L * L ^ k * M) r a')
        (ε' ∘ siteCast (show L ^ k * (L * (M * K')) = L * L ^ k * (M * K') by ring)) Ms) domF
      (chamberActivityLogarithm w ρ L α bE M k K' m q αχ ν' 𝒳 p₀ wW wl τf τc 𝒴 Λp mₖ 𝓔)) :
    IsLatticeCovariant (MulAction.toPerm (α := AffineSignedPerm (Fin 3))
        (blockSymm 1 r a')).finsetCongr
      (connectionPairAct (blockSymm (L * L ^ k * M) r a'))
      (chamberLatticeSubst (blockSymm (L * L ^ k * M) r a') ε' Ms) dom'
      (chamberScaledCorrection w ρ L α bE M k K' m q αχ ν' 𝒳 p₀ wW wl τf τc 𝒴 Λp 𝒳' mₖ 𝓔) := by
  intro Y ζ hζ
  rw [chamberScaledCorrection_eq_reblockFamily]
  exact reblockFamily_equiv 𝒳' (fun X ↦ X.image (torusCoarse L K')) _
    (connectionScale L (L ^ k) (M * K')) _ _ (Equiv.injective _) h𝒳'
    (fun X ↦ image_torusCoarse_finsetCongr hL r a' X) _ _
    (connectionScale_connectionPairAct L (L ^ k) (M * K') _) _ _
    (chamberLegScaling_comp_chamberLatticeSubst _ _ L α _ ε' Ms) hdom
    (fun X _ ζ hζ ↦ hE X ζ hζ) Y hζ

/-- **The lattice clause of the one-connection correction from that of `E_k^#`** (reduction of
the lattice part of [NL1, prop:rgnl-scaled-correction] read on `K_k`, QED3.tex 31a47c5
l.12542–12543 with l.12580, to eq:rgnl-lattice-symmetry, l.12249–12260, for `E_k^#` at the
first-connection lift of `E`; that input is
`isLatticeCovariant_chamberActivityLogarithm_extendFamily_fst`, and the instance is
`isLatticeCovariant_chamberSingleScaledCorrection_of_mem_chamberSingleActivitySpace`): under the
hypotheses of
`isLatticeCovariant_chamberScaledCorrection` for the lift `(𝒜, 𝒞) ↦ E(𝒜)`, with the scaling
mapping `(𝒜, 0)`, `𝒜 ∈ dom₁'`, into `domF`, the one-connection correction is covariant under
`connectionAct g'` on `dom₁'` (the lattice clause of `K_{k+1}`, `chamberSingleActivitySpace`).
The input is the lattice symmetry of `E_k^#` at the lift, not that of `E` itself: the lift is not in
`K_k^{x,ℂ}`; its remainder is covariant on all pairs
(`isLatticeCovariant_univ_remainderFamily_fst_of_mem_chamberSingleActivitySpace`). -/
theorem isLatticeCovariant_chamberSingleScaledCorrection (w : Fin 4 → ℝ) (ρ : ℝ) (L : ℕ)
    [NeZero L] (α : ℝ) {κb : Type*} [Fintype κb]
    (bE : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L)) (M : ℕ) [NeZero M] (k K' : ℕ)
    [NeZero K'] (m q : ℝ)
    (αχ : Set.powersetCard (Fin 3) 1 → ℝ)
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
    {dom₁ : Set (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ)}
    (E : Finset (Fin 3 → ZMod (L * K')) → dom₁ →
      ExteriorAlgebra ℂ (ActivityLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2) ×ₗ
        Fin 2 → ℂ))
    (hL : Odd L) (r : SignedPerm (Fin 3)) (a' : Fin 3 → ℤ)
    (ε' : (Fin 3 → ZMod (L * L ^ k * (M * K'))) → ℂ)
    (Ms : Fin 2 → Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ)
    (h𝒳' : ∀ X, (MulAction.toPerm (α := AffineSignedPerm (Fin 3))
      (blockSymm L r a')).finsetCongr X ∈ 𝒳' ↔ X ∈ 𝒳')
    {domF : Set ((LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ))}
    {dom₁' : Set (LatticeLink (Fin 3 → ZMod (L * L ^ k * (M * K'))) (Fin 3) → ℂ)}
    (hdom : ∀ A ∈ dom₁', connectionScale L (L ^ k) (M * K') (A, 0) ∈ domF)
    (hE : IsLatticeCovariant (MulAction.toPerm (α := AffineSignedPerm (Fin 3))
        (blockSymm L r a')).finsetCongr
      (connectionPairAct (blockSymm (L * L ^ k * M) r a'))
      (chamberLatticeSubst (blockSymm (L * L ^ k * M) r a')
        (ε' ∘ siteCast (show L ^ k * (L * (M * K')) = L * L ^ k * (M * K') by ring)) Ms) domF
      (chamberActivityLogarithm w ρ L α bE M k K' m q αχ ν' 𝒳 p₀ wW wl τf τc 𝒴 Λp mₖ
        (restrictFamily Set.univ fun X
          (ζ : (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ) ×
            (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ)) ↦
            extendFamily dom₁ E X ζ.1))) :
    IsLatticeCovariant (MulAction.toPerm (α := AffineSignedPerm (Fin 3))
        (blockSymm 1 r a')).finsetCongr
      (connectionAct (blockSymm (L * L ^ k * M) r a'))
      (chamberLatticeSubst (blockSymm (L * L ^ k * M) r a') ε' Ms) dom₁'
      (chamberSingleScaledCorrection w ρ L α bE M k K' m q αχ ν' 𝒳 p₀ wW wl τf τc 𝒴 Λp 𝒳' mₖ E) :=
  fun X A hA ↦ (isLatticeCovariant_chamberScaledCorrection w ρ L α bE M k K' m q αχ ν' 𝒳 p₀ wW wl
    τf τc 𝒴 Λp 𝒳' mₖ _ hL r a' ε' Ms h𝒳' (dom' := {ζ | ζ.1 ∈ dom₁' ∧ ζ.2 = 0})
    (fun ζ hζ ↦ by rw [show ζ = (ζ.1, 0) from Prod.ext rfl hζ.2]; exact hdom _ hζ.1)
    hE).apply_mk_zero X A ⟨hA, rfl⟩

end ScaledCorrectionLattice

end AbelianGauge
