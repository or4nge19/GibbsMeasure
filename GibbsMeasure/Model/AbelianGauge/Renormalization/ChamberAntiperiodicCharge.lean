/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.ReconstructionSubstitutionLattice
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberScaledCorrectionCharge

/-!
# The charge and reality clauses of the scaled correction at the antiperiodic character

The source's fermions are antiperiodic (QED3.tex 31a47c5 l.948–949): the chain's `E_k^#` reads its
incoming activity `𝓔^r` at `(𝒜, 𝒞)` and the fermion objects at `𝒜 + A_χ + 𝒞`, `A_χ` the seam
connection of the character `e^{iqα_χ} = -1` (`chamberScaledCorrection` at `α_χ`). At `-ζ` the
fermions read `-(𝒜 + A_χ + 𝒞) + 2 A_χ`; `2 A_χ` is a period of every fermion reading at the
source frame, so the charge reduction decoupled from the fermion connection
(`isChargeConjugate_chamberFluctuationLogarithm_add_of_val_eq`, ChamberChargeConjugation) applies.

* `pairTransport_seam_mul_self`, `pairTransport_add_seam_add_seam`: on a torus of odd side the
  seam transport is a sign on every pair, so `U_{B + 2 A_χ} = U_B`.
* `isChargeConjugate_chamberScaledCorrection_seam_of_val_eq`,
  `isChargeConjugate_chamberSingleScaledCorrection_seam_of_val_eq`: the charge clauses of
  `E_k^*(m, 𝓔) ∈ K_{k+1}^{x,ℂ}` and of the one-connection correction of `E ∈ K_k^ℂ` at the
  antiperiodic character and the source frame (`τ_k = nestedPhaseMap`,
  `τ(z', z) = coarseTransportMap`), reduced to the lift values `hV` (discharged at the chain
  constants: `eventually_isChargeConjugate_chamberScaledCorrection_seam`,
  `eventually_isChargeConjugate_chamberSingleScaledCorrection_seam`, ChamberScaledCorrectionSeam).
* `isRealFamily_chamberScaledCorrection_seam`, `isRealFamily_chamberSingleScaledCorrection_seam`:
  the reality clauses of both at every character, reduced to the reality of the chain's `E_k^#`
  (eq:rgnl-reality-symmetry, l.12271–12275; proved as
  `isRealFamily_chamberFluctuationLogarithm_seam`; the instances for real data are
  `isRealFamily_chamberScaledCorrection_seam_of_mem_chamberRealActivitySpace` and
  `isRealFamily_chamberSingleScaledCorrection_seam_of_mem_chamberRealSingleActivitySpace`,
  ChamberFluctuationLogarithmReality).

## References

* [NL1] *Nonlinear renormalization step* (QED3.tex at 31a47c5), §§ RGNL symmetries and scaled
  correction.
-/

@[expose] public section

noncomputable section

open Finset ExteriorAlgebra Matrix LatticeGauge LatticeGauge.Abelian AffineSignedPerm

namespace AbelianGauge.Extraction

section SeamPeriod

open OddCover CubicalCochain ZMod

/-- **The seam transport is a sign** (antiperiodic character `e^{iqα{ν}} = -1`, torus of odd side
`K`): every pair has `2 |(c' - c)_μ| < K` in the periodic offset, so
`U_{A_χ}(c, c') = sgn(z') sgn(z)` (`pairTransport_seam_latticeProj`) and
`U_{A_χ}(c, c')² = 1`. -/
theorem pairTransport_seam_mul_self {n K : ℕ} [NeZero K] (hK : Odd K) {q : ℝ}
    {α : Set.powersetCard (Fin (n + 1)) 1 → ℝ}
    (hχ : ∀ ν, Complex.exp (Complex.I * q * α (Set.powersetCard.ofSingleton ν)) = -1)
    (c c' : Fin (n + 1) → ZMod K) :
    pairTransport q (fun l ↦ ((seam (n := fun _ ↦ K) α (LatticeLink.equivCubicalCell l) : ℝ) : ℂ))
        c c' *
      pairTransport q
        (fun l ↦ ((seam (n := fun _ ↦ K) α (LatticeLink.equivCubicalCell l) : ℝ) : ℂ)) c c' =
      1 := by
  have h : ∀ μ, 2 * (c' μ - c μ).valMinAbs.natAbs < K := fun μ ↦ by
    have h1 := ZMod.natAbs_valMinAbs_le (c' μ - c μ)
    obtain ⟨j, hj⟩ := hK
    omega
  obtain ⟨z, rfl⟩ : ∃ z, latticeProj K z = c := ⟨torusLift c, torusCast_torusLift K c⟩
  obtain ⟨d, hd, rfl⟩ : ∃ d : Fin (n + 1) → ℤ, (∀ μ, 2 * |d μ| < K) ∧
      latticeProj K (z + d) = c' := by
    refine ⟨torusOffset (latticeProj K z) c', fun μ ↦ ?_, ?_⟩
    · rw [Int.abs_eq_natAbs]
      exact_mod_cast h μ
    · funext μ
      simp [latticeProj, torusOffset, ZMod.coe_valMinAbs]
  have hd' : ∀ μ, 2 * |(z + d) μ - z μ| < K := fun μ ↦ by
    simpa only [Pi.add_apply, add_sub_cancel_left] using hd μ
  rw [pairTransport_seam_latticeProj hχ hd']
  linear_combination (latticeFermionSign K z * latticeFermionSign K z) *
      latticeFermionSign_mul_self (ι := Fin (n + 1)) K (z + d) +
    latticeFermionSign_mul_self (ι := Fin (n + 1)) K z

/-- **The transports do not see `2 A_χ`** (antiperiodic character, odd torus side):
`U_{B + 2 A_χ}(c, c') = U_B(c, c') U_{A_χ}(c, c')² = U_B(c, c')` (`pairTransport_add`,
`pairTransport_seam_mul_self`). -/
theorem pairTransport_add_seam_add_seam {n K : ℕ} [NeZero K] (hK : Odd K) {q : ℝ}
    {α : Set.powersetCard (Fin (n + 1)) 1 → ℝ}
    (hχ : ∀ ν, Complex.exp (Complex.I * q * α (Set.powersetCard.ofSingleton ν)) = -1)
    (B : LatticeLink (Fin (n + 1) → ZMod K) (Fin (n + 1)) → ℂ) (c c' : Fin (n + 1) → ZMod K) :
    pairTransport q (B + ((fun l ↦
        ((seam (n := fun _ ↦ K) α (LatticeLink.equivCubicalCell l) : ℝ) : ℂ)) +
        fun l ↦ ((seam (n := fun _ ↦ K) α (LatticeLink.equivCubicalCell l) : ℝ) : ℂ))) c c' =
      pairTransport q B c c' := by
  rw [pairTransport_add, pairTransport_add, pairTransport_seam_mul_self hK hχ, mul_one]

end SeamPeriod

end AbelianGauge.Extraction

namespace AbelianGauge

section SeamCharge

open Function Matrix LatticeGauge LatticeGauge.Abelian Extraction AffineSignedPerm EuclideanSpace
  Localization Polymer

/-- **The charge clause of `E_k^*` at the antiperiodic character** (the charge part of [NL1,
prop:rgnl-scaled-correction], QED3.tex 31a47c5 l.12528, l.12583–12584, the charge requirement of
eq:rg-activity-symmetries, l.8647–8654, at the source's antiperiodic fermions, l.948–949, and frame
`τ_k`, `τ(z', z)`; reduction to the lift values `hV` of the local terms, NOT the source statement;
`hV` is discharged at the chain constants by
`eventually_isChargeConjugate_chamberScaledCorrection_seam`, Divergences NLM1-8.1-M′ (ao)): for
`e^{iqα_χ{ν}} = -1`, odd `L`, `M`, `K'` (the source's `L`,
`M = L^{i+1}`, `ℓ/(LM)`, l.7208–7210, l.10242) with `M ≥ 2L`, the source's polymer families (all
connected polymers), let the extension by zero of `𝓔` be charge symmetric on all connection pairs
for `𝖢 = iγ₂`, have legs admissible for its polymer and be even (at `𝓔 ∈ K_k^{x,ℂ}`:
`isChargeConjugate_univ_remainderFamily_of_mem_chamberActivitySpace`). If the lifts of the local
terms of the chain's `E_k^#` (activity `𝓔^r(𝒜 - A_χ, 𝒞)`, argument `(𝒜 + A_χ, 𝒞)`) have the values
`F(z, Y)` on `domF ∪ -domF` (`hV`) and the connection scaling maps `dom'` into `domF`, then
`E_k^*(m, 𝓔)` at `α_χ` is charge symmetric on `dom'`. The fermion readings do not see `2 A_χ`
(`expLinkC_add_seam_add_seam`, `nestedPhaseMap_seam_eq_zero`, `coarseTransportMap_seam_eq_zero`,
`pairTransport_add_seam_add_seam`), so `isChargeConjugate_chamberFluctuationLogarithm_add_of_val_eq`
applies at `D₀ = A_χ`; the charge passes through `S_L` and the reblocking as at `α_χ = 0`
(`isChargeConjugate_chamberScaledCorrection_of_val_eq`). -/
theorem isChargeConjugate_chamberScaledCorrection_seam_of_val_eq (w : Fin 4 → ℝ) (ρ : ℝ) (L : ℕ)
    [NeZero L] (α : ℝ) {κb : Type*} [Fintype κb]
    (bE : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L)) (M : ℕ) [NeZero M] (k K' : ℕ)
    [NeZero K'] (m q : ℝ) {αχ : Set.powersetCard (Fin 3) 1 → ℝ}
    (hχ : ∀ ν, Complex.exp (Complex.I * q * αχ (Set.powersetCard.ofSingleton ν)) = -1)
    (hL : Odd L) (hMo : Odd M) (hK'o : Odd K')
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
    (𝒴 Λp 𝒳' : Finset (Finset (Fin 3 → ZMod (L * K')))) (mₖ : ℂ)
    {dom : Set ((LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ))}
    (𝓔 : Finset (Fin 3 → ZMod (L * K')) → dom →
      ExteriorAlgebra ℂ (ActivityLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2) ×ₗ
        Fin 2 → ℂ))
    (hM : 2 * L ≤ M)
    (hch : IsChargeConjugate (chamberChargeConj (Complex.I • chamberGamma 1)) Set.univ
      (extendFamily dom 𝓔))
    (hl : ∀ X ζ, extendFamily dom 𝓔 X ζ ∈ supportAlg ℂ
      {ξ | IsActivityLeg (ZMod.torusCast (L ^ k * (L * (M * K')))) (L ^ k * M) (L * K') X ξ})
    (hev : ∀ X ζ, extendFamily dom 𝓔 X ζ ∈ CliffordAlgebra.even (0 : QuadraticForm ℂ
      (ActivityLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 → ℂ)))
    (h𝒳c : ∀ X, X ∈ 𝒳 ↔ ((SimpleGraph.cubeWallGraph (Fin 3) (ZMod (L * K'))).induce
      (X : Set (Fin 3 → ZMod (L * K')))).Connected)
    (h𝒴c : ∀ X, X ∈ 𝒴 ↔ ((SimpleGraph.cubeWallGraph (Fin 3) (ZMod (L * K'))).induce
      (X : Set (Fin 3 → ZMod (L * K')))).Connected)
    (hΛc : ∀ X, X ∈ Λp ↔ ((SimpleGraph.cubeWallGraph (Fin 3) (ZMod (L * K'))).induce
      (X : Set (Fin 3 → ZMod (L * K')))).Connected)
    {domF : Set ((LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ))}
    {dom' : Set ((LatticeLink (Fin 3 → ZMod (L * L ^ k * (M * K'))) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod (L * L ^ k * (M * K'))) (Fin 3) → ℂ))}
    (hdom : ∀ ζ ∈ dom', connectionScale L (L ^ k) (M * K') ζ ∈ domF)
    (hV : ∀ ζ, ζ ∈ domF ∨ -ζ ∈ domF → ∀ (Y : 𝒴)
      (z : (Fin 3 → ZMod (M * K')) × κb ⊕ NoncentralFace (Fin 3) L (M * K') → Set.Icc (-p₀) p₀),
      ExteriorAlgebra.WeightedEven.val _ (fun g ↦ Sum.elim (fun _ ↦ wW) wl (ofLex g))
        (ExteriorAlgebra.WeightedEven.liftContinuous
          (((Pi.basisFun ℂ (((Fin 3 → ZMod (L * (M * K'))) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2)).prod
            (Pi.basisFun ℂ (FirstLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2)
              (Fin 3 → ZMod (L * (M * K'))) ×ₗ Fin 2))).reindex toLex)
          (fun g ↦ Sum.elim (fun _ ↦ wW) wl (ofLex g)) (fun z ↦
          chamberFiniteActivity chamberGamma w ρ (ZMod.torusCast _)
            (torusBlockIndex (L ^ k) (L * (M * K'))) m chamberGammaFive
            (nestedPhaseMap (ZMod.torusCast (L ^ k * (L * (M * K')))) L k ZMod.torusLift)
            (torusBlockIndex L (M * K'))
            (expPhaseC q (coarseTransportMap (ZMod.torusCast (L ^ k * (L * (M * K')))) L k
              (L * (M * K')))) q (1 / (L ^ k : ℕ))
            (blockPenaltyCoeff L k) α (L ^ k) (L : ℝ)⁻¹ (Complex.I • chamberGamma 1)
            (-(Complex.I • chamberGamma 1)) (blockPenaltyCoeff L k) ((L ^ k : ℕ) * m)
            ((1 / (L ^ k : ℕ) : ℝ) ^ α) ν' (mₖ + chamberMassExtraction L k M K' ν' 𝓔)
            (fun X ζ ↦ remainderFamily (fun x : ChamberSite (L ^ k * (L * (M * K'))) ↦
              cubeIndex (L ^ k * M) (L * K') x.1)
              (ordinaryGen (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2)
                (Fin 3 → ZMod (L * (M * K'))) 0)
              (ordinaryGen (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2)
                (Fin 3 → ZMod (L * (M * K'))) 1) (smallPolymers (L * K') L) ν'
              (polymerLiftSign (L ^ k * M) (L * K')) 0
              (fun X ζ ↦ map (Function.ExtendByZero.linearMap ℂ ℂ (lexMap (Sum.inr :
                ActivityLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2) →
                  FirstLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2)
                    (Fin 3 → ZMod (L * (M * K'))))))
                (extendFamily _ 𝓔 X ζ)) X
              (ζ.1 - fun l ↦ ((CubicalCochain.seam (n := fun _ ↦ L ^ k * (L * (M * K'))) αχ
                (LatticeLink.equivCubicalCell l) : ℝ) : ℂ), ζ.2))
            (localInteraction (fun x : ChamberSite (L ^ k * (L * (M * K'))) ↦
                cubeIndex (L ^ k * M) (L * K') x.1)
              (ordinaryGen (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2)
                (Fin 3 → ZMod (L * (M * K'))) 0)
              (ordinaryGen (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2)
                (Fin 3 → ZMod (L * (M * K'))) 1) ν'
              (mₖ + chamberMassExtraction L k M K' ν' 𝓔) 0) 𝒳
            (weakenedBasisFluctuation (L ^ k) L M (L * K') M K' k bE fun c ↦ (z c : ℝ))
            (ζ.1 + fun l ↦ ((CubicalCochain.seam (n := fun _ ↦ L ^ k * (L * (M * K'))) αχ
              (LatticeLink.equivCubicalCell l) : ℝ) : ℂ), ζ.2) Y) z) =
        chamberFiniteActivity chamberGamma w ρ (ZMod.torusCast _)
          (torusBlockIndex (L ^ k) (L * (M * K'))) m chamberGammaFive
          (nestedPhaseMap (ZMod.torusCast (L ^ k * (L * (M * K')))) L k ZMod.torusLift)
          (torusBlockIndex L (M * K'))
          (expPhaseC q (coarseTransportMap (ZMod.torusCast (L ^ k * (L * (M * K')))) L k
            (L * (M * K')))) q (1 / (L ^ k : ℕ))
          (blockPenaltyCoeff L k) α (L ^ k) (L : ℝ)⁻¹ (Complex.I • chamberGamma 1)
          (-(Complex.I • chamberGamma 1)) (blockPenaltyCoeff L k) ((L ^ k : ℕ) * m)
          ((1 / (L ^ k : ℕ) : ℝ) ^ α) ν' (mₖ + chamberMassExtraction L k M K' ν' 𝓔)
          (fun X ζ ↦ remainderFamily (fun x : ChamberSite (L ^ k * (L * (M * K'))) ↦
            cubeIndex (L ^ k * M) (L * K') x.1)
            (ordinaryGen (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2)
              (Fin 3 → ZMod (L * (M * K'))) 0)
            (ordinaryGen (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2)
              (Fin 3 → ZMod (L * (M * K'))) 1) (smallPolymers (L * K') L) ν'
            (polymerLiftSign (L ^ k * M) (L * K')) 0
            (fun X ζ ↦ map (Function.ExtendByZero.linearMap ℂ ℂ (lexMap (Sum.inr :
              ActivityLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2) →
                FirstLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2)
                  (Fin 3 → ZMod (L * (M * K'))))))
              (extendFamily _ 𝓔 X ζ)) X
            (ζ.1 - fun l ↦ ((CubicalCochain.seam (n := fun _ ↦ L ^ k * (L * (M * K'))) αχ
              (LatticeLink.equivCubicalCell l) : ℝ) : ℂ), ζ.2))
          (localInteraction (fun x : ChamberSite (L ^ k * (L * (M * K'))) ↦
              cubeIndex (L ^ k * M) (L * K') x.1)
            (ordinaryGen (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2)
              (Fin 3 → ZMod (L * (M * K'))) 0)
            (ordinaryGen (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2)
              (Fin 3 → ZMod (L * (M * K'))) 1) ν'
            (mₖ + chamberMassExtraction L k M K' ν' 𝓔) 0) 𝒳
          (weakenedBasisFluctuation (L ^ k) L M (L * K') M K' k bE fun c ↦ (z c : ℝ))
          (ζ.1 + fun l ↦ ((CubicalCochain.seam (n := fun _ ↦ L ^ k * (L * (M * K'))) αχ
            (LatticeLink.equivCubicalCell l) : ℝ) : ℂ), ζ.2) Y) :
    IsChargeConjugate (chamberChargeConj (Complex.I • chamberGamma 1)) dom'
      (chamberScaledCorrection w ρ L α bE M k K' m q αχ ν' 𝒳 p₀ wW wl
        (nestedPhaseMap (ZMod.torusCast (L ^ k * (L * (M * K')))) L k ZMod.torusLift)
        (coarseTransportMap (ZMod.torusCast (L ^ k * (L * (M * K')))) L k (L * (M * K'))) 𝒴 Λp
        𝒳' mₖ 𝓔) := by
  have hR : IsChargeConjugate (legSpinSubst firstLegChart (Equiv.swap 0 1)
      ![Complex.I • chamberGamma 1, -(Complex.I • chamberGamma 1)]) Set.univ
      (remainderFamily (fun x : ChamberSite (L ^ k * (L * (M * K'))) ↦
        cubeIndex (L ^ k * M) (L * K') x.1)
        (ordinaryGen (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2)
          (Fin 3 → ZMod (L * (M * K'))) 0)
        (ordinaryGen (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2)
          (Fin 3 → ZMod (L * (M * K'))) 1) (smallPolymers (L * K') L) ν'
        (polymerLiftSign (L ^ k * M) (L * K')) 0
        (fun X ζ ↦ map (Function.ExtendByZero.linearMap ℂ ℂ (lexMap (Sum.inr :
          ActivityLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2) →
            FirstLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2)
              (Fin 3 → ZMod (L * (M * K'))))))
          (extendFamily _ 𝓔 X ζ))) := by
    have hE' := hch.map_extendByZero_inr (B₁ := Fin 3 → ZMod (L * (M * K')))
    rw [legSpinSubst_swap_eq_monomialSubst firstLegChart _ smul_chamberGamma_one_apply_eq_zero]
      at hE' ⊢
    exact hE'.remainderFamily (Set.mem_univ 0) ordinaryGen_one_ne_zero _
      (fun β ↦ (Complex.I • chamberGamma 1) β (Equiv.sumCongr (Equiv.swap 0 1) (Equiv.swap 0 1) β))
      (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl) _ ν' _
  have hEl : ∀ X ζ, remainderFamily (fun x : ChamberSite (L ^ k * (L * (M * K'))) ↦
      cubeIndex (L ^ k * M) (L * K') x.1)
      (ordinaryGen (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2)
        (Fin 3 → ZMod (L * (M * K'))) 0)
      (ordinaryGen (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2)
        (Fin 3 → ZMod (L * (M * K'))) 1) (smallPolymers (L * K') L) ν'
      (polymerLiftSign (L ^ k * M) (L * K')) 0
      (fun X ζ ↦ map (Function.ExtendByZero.linearMap ℂ ℂ (lexMap (Sum.inr :
        ActivityLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2) →
          FirstLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2)
            (Fin 3 → ZMod (L * (M * K'))))))
        (extendFamily _ 𝓔 X ζ)) X ζ ∈ supportAlg ℂ (Sum.inr ''
          {ξ | IsActivityLeg (ZMod.torusCast (L ^ k * (L * (M * K')))) (L ^ k * M) (L * K') X ξ}) :=
    fun X ζ ↦ remainder_mem_supportAlg_of_mem
      (fun x : ChamberSite (L ^ k * (L * (M * K'))) ↦ cubeIndex (L ^ k * M) (L * K') x.1)
      (ψ := ordinaryGen (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2)
        (Fin 3 → ZMod (L * (M * K'))) 0)
      (ψb := ordinaryGen (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2)
        (Fin 3 → ZMod (L * (M * K'))) 1) (X := X)
      (A := Sum.inr ''
        {ξ | IsActivityLeg (ZMod.torusCast (L ^ k * (L * (M * K')))) (L ^ k * M) (L * K') X ξ})
      (fun a ha ↦ ⟨Sum.inl a, ha, rfl⟩) (fun a ha ↦ ⟨Sum.inl a, ha, rfl⟩) _ ν' _ _
      (map_extendByZero_lexMap_mem_supportAlg_image Sum.inr_injective (hl X ζ))
  have hSS : (fun c ↦ ((fun l ↦ ((CubicalCochain.seam (n := fun _ ↦ L ^ k * (L * (M * K'))) αχ
      (LatticeLink.equivCubicalCell l) : ℝ) : ℂ)) + fun l ↦ ((CubicalCochain.seam
        (n := fun _ ↦ L ^ k * (L * (M * K'))) αχ (LatticeLink.equivCubicalCell l) : ℝ) : ℂ))
        (LatticeLink.equivCubicalCell.symm c)) =
      (fun b ↦ ((CubicalCochain.seam (n := fun _ ↦ L ^ k * (L * (M * K'))) αχ b : ℝ) : ℂ)) +
        fun b ↦ ((CubicalCochain.seam (n := fun _ ↦ L ^ k * (L * (M * K'))) αχ b : ℝ) : ℂ) := by
    funext c
    simp only [Pi.add_apply, Equiv.apply_symm_apply]
  have hχ2 : ∀ I, Complex.exp (Complex.I * q * αχ I) ^ 2 = 1 := fun I ↦ by
    obtain ⟨μ, rfl⟩ := Set.powersetCard.ofSingleton.surjective I
    rw [hχ μ]
    norm_num
  have hτf : nestedPhaseMap (ZMod.torusCast (L ^ k * (L * (M * K')))) L k ZMod.torusLift
      (fun c ↦ ((fun l ↦ ((CubicalCochain.seam (n := fun _ ↦ L ^ k * (L * (M * K'))) αχ
        (LatticeLink.equivCubicalCell l) : ℝ) : ℂ)) + fun l ↦ ((CubicalCochain.seam
          (n := fun _ ↦ L ^ k * (L * (M * K'))) αχ (LatticeLink.equivCubicalCell l) : ℝ) : ℂ))
          (LatticeLink.equivCubicalCell.symm c)) = 0 := by
    rw [hSS, map_add, nestedPhaseMap_seam_eq_zero hL.pos (dvd_mul_right _ _) αχ, add_zero]
  have hτc : coarseTransportMap (ZMod.torusCast (L ^ k * (L * (M * K')))) L k (L * (M * K'))
      (fun c ↦ ((fun l ↦ ((CubicalCochain.seam (n := fun _ ↦ L ^ k * (L * (M * K'))) αχ
        (LatticeLink.equivCubicalCell l) : ℝ) : ℂ)) + fun l ↦ ((CubicalCochain.seam
          (n := fun _ ↦ L ^ k * (L * (M * K'))) αχ (LatticeLink.equivCubicalCell l) : ℝ) : ℂ))
          (LatticeLink.equivCubicalCell.symm c)) = 0 := by
    rw [hSS, map_add, coarseTransportMap_seam_eq_zero, add_zero]
  have hlink : ∀ C, expLinkC q (C + fun c ↦ ((fun l ↦ ((CubicalCochain.seam
      (n := fun _ ↦ L ^ k * (L * (M * K'))) αχ (LatticeLink.equivCubicalCell l) : ℝ) : ℂ)) +
        fun l ↦ ((CubicalCochain.seam (n := fun _ ↦ L ^ k * (L * (M * K'))) αχ
          (LatticeLink.equivCubicalCell l) : ℝ) : ℂ)) (LatticeLink.equivCubicalCell.symm c)) =
      expLinkC q C := fun C ↦ by
    rw [hSS, ← add_assoc]
    exact expLinkC_add_seam_add_seam q αχ hχ2 C
  have hK : Odd (L ^ k * (L * (M * K'))) := hL.pow.mul (hL.mul (hMo.mul hK'o))
  have hEk := isChargeConjugate_chamberFluctuationLogarithm_add_of_val_eq w ρ m
    (nestedPhaseMap (ZMod.torusCast (L ^ k * (L * (M * K')))) L k ZMod.torusLift)
    (coarseTransportMap (ZMod.torusCast (L ^ k * (L * (M * K')))) L k (L * (M * K'))) q
    (1 / (L ^ k : ℕ)) (blockPenaltyCoeff L k) α (L ^ k) hM (L : ℝ)⁻¹ (blockPenaltyCoeff L k)
    ((L ^ k : ℕ) * m) ((1 / (L ^ k : ℕ) : ℝ) ^ α) ν' (mₖ + chamberMassExtraction L k M K' ν' 𝓔)
    (fun l ↦ ((CubicalCochain.seam (n := fun _ ↦ L ^ k * (L * (M * K'))) αχ
      (LatticeLink.equivCubicalCell l) : ℝ) : ℂ)) hτc hlink hτf hτf
    (fun B c c' ↦ pairTransport_add_seam_add_seam hK hχ B c c')
    (fun X ζ ↦ remainderFamily (fun x : ChamberSite (L ^ k * (L * (M * K'))) ↦
        cubeIndex (L ^ k * M) (L * K') x.1)
      (ordinaryGen (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2)
        (Fin 3 → ZMod (L * (M * K'))) 0)
      (ordinaryGen (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2)
        (Fin 3 → ZMod (L * (M * K'))) 1) (smallPolymers (L * K') L) ν'
      (polymerLiftSign (L ^ k * M) (L * K')) 0
      (fun X ζ ↦ map (Function.ExtendByZero.linearMap ℂ ℂ (lexMap (Sum.inr :
        ActivityLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2) →
          FirstLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2)
            (Fin 3 → ZMod (L * (M * K'))))))
        (extendFamily _ 𝓔 X ζ)) X
      (ζ.1 - fun l ↦ ((CubicalCochain.seam (n := fun _ ↦ L ^ k * (L * (M * K'))) αχ
        (LatticeLink.equivCubicalCell l) : ℝ) : ℂ), ζ.2)) _
    (fun X ζ ↦ by
      simp only [add_sub_cancel_right]
      exact hR X ζ trivial)
    (fun X ↦ map_legSpinSubst_localInteraction_zero_chamber _ _ _ X) (fun X ζ ↦ hEl X _)
    (fun X ↦ localInteraction_zero_mem_supportAlg_isActivityLeg _ _ X)
    (fun X ζ ↦ (remainderFamily_mem_even _ _ _ _ _ _ _ fun X ζ ↦ map_mem_even _ (hev X ζ)) X _)
    (fun X ↦ localInteraction_mem_even (fun _ ↦ Subalgebra.zero_mem _) _ X) bE p₀ wW wl
    (dom := domF) h𝒳c h𝒴c hΛc hV
  unfold chamberScaledCorrection
  exact hEk.reblockFamily _ _ _ (connectionScale_neg L (L ^ k) (M * K')) hdom
    (chamberLegScaling_funLeft_comp_legSpinSubst_firstLegChart _ _ _ _ _ _)

/-- **The charge clause of the one-connection correction at the antiperiodic character** (the
charge part of [NL1, prop:rgnl-scaled-correction] read on `K_k`, QED3.tex 31a47c5 l.12542–12543
and l.12619–12625, the charge requirement of `K_{k+1}`, l.8673–8674 with l.8647–8654, at the
source's antiperiodic fermions, l.948–949, and frame; reduction to the lift values `hV` at the
first-connection lift `(𝒜, 𝒞) ↦ E(𝒜)`, NOT the source statement; discharged at the chain constants
by `eventually_isChargeConjugate_chamberSingleScaledCorrection_seam`, Divergences NLM1-8.1-M′ (ao)):
for
`E ∈ K_k^ℂ` (`chamberSingleActivitySpace`), `e^{iqα_χ{ν}} = -1`, odd `L`, `M`, `K'`, `M ≥ 2L` and
the source's polymer families, if the connection scaling maps `(𝒜, 0)`, `𝒜 ∈ dom₁'`, into `domF`,
the one-connection correction at `α_χ` is charge symmetric on `dom₁'`: the lift is charge
symmetric, local and even (`isChargeConjugate_extendFamily_fst_of_mem_chamberSingleActivitySpace`),
and `isChargeConjugate_chamberScaledCorrection_seam_of_val_eq` is read at `𝒞 = 0`
(`IsChargeConjugate.apply_mk_zero`). -/
theorem isChargeConjugate_chamberSingleScaledCorrection_seam_of_val_eq (w : Fin 4 → ℝ) (ρ : ℝ)
    (L : ℕ) [NeZero L] (α : ℝ) {κb : Type*} [Fintype κb]
    (bE : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L)) (M : ℕ) [NeZero M] (k K' : ℕ)
    [NeZero K'] (m q : ℝ) {αχ : Set.powersetCard (Fin 3) 1 → ℝ}
    (hχ : ∀ ν, Complex.exp (Complex.I * q * αχ (Set.powersetCard.ofSingleton ν)) = -1)
    (hL : Odd L) (hMo : Odd M) (hK'o : Odd K')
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
    (𝒴 Λp 𝒳' : Finset (Finset (Fin 3 → ZMod (L * K')))) (mₖ : ℂ) {e ε θ κ R₀ : ℝ}
    {E : Finset (Fin 3 → ZMod (L * K')) →
      gaugeDomain (ι := Fin 3) (L ^ k) (L * (M * K')) M R₀ θ (connectionThreshold e ε 1)
        (connectionThreshold e ε 2) (connectionThreshold e ε 3) →
      ExteriorAlgebra ℂ (ActivityLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2) ×ₗ
        Fin 2 → ℂ)}
    (hE : E ∈ chamberSingleActivitySpace (L ^ k) (L * (M * K')) M (L * K') e ε θ κ R₀)
    (hM : 2 * L ≤ M)
    (h𝒳c : ∀ X, X ∈ 𝒳 ↔ ((SimpleGraph.cubeWallGraph (Fin 3) (ZMod (L * K'))).induce
      (X : Set (Fin 3 → ZMod (L * K')))).Connected)
    (h𝒴c : ∀ X, X ∈ 𝒴 ↔ ((SimpleGraph.cubeWallGraph (Fin 3) (ZMod (L * K'))).induce
      (X : Set (Fin 3 → ZMod (L * K')))).Connected)
    (hΛc : ∀ X, X ∈ Λp ↔ ((SimpleGraph.cubeWallGraph (Fin 3) (ZMod (L * K'))).induce
      (X : Set (Fin 3 → ZMod (L * K')))).Connected)
    {domF : Set ((LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ))}
    {dom₁' : Set (LatticeLink (Fin 3 → ZMod (L * L ^ k * (M * K'))) (Fin 3) → ℂ)}
    (hdom : ∀ A ∈ dom₁', connectionScale L (L ^ k) (M * K') (A, 0) ∈ domF)
    (hV : ∀ ζ, ζ ∈ domF ∨ -ζ ∈ domF → ∀ (Y : 𝒴)
      (z : (Fin 3 → ZMod (M * K')) × κb ⊕ NoncentralFace (Fin 3) L (M * K') → Set.Icc (-p₀) p₀),
      ExteriorAlgebra.WeightedEven.val _ (fun g ↦ Sum.elim (fun _ ↦ wW) wl (ofLex g))
        (ExteriorAlgebra.WeightedEven.liftContinuous
          (((Pi.basisFun ℂ (((Fin 3 → ZMod (L * (M * K'))) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2)).prod
            (Pi.basisFun ℂ (FirstLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2)
              (Fin 3 → ZMod (L * (M * K'))) ×ₗ Fin 2))).reindex toLex)
          (fun g ↦ Sum.elim (fun _ ↦ wW) wl (ofLex g)) (fun z ↦
          chamberFiniteActivity chamberGamma w ρ (ZMod.torusCast _)
            (torusBlockIndex (L ^ k) (L * (M * K'))) m chamberGammaFive
            (nestedPhaseMap (ZMod.torusCast (L ^ k * (L * (M * K')))) L k ZMod.torusLift)
            (torusBlockIndex L (M * K'))
            (expPhaseC q (coarseTransportMap (ZMod.torusCast (L ^ k * (L * (M * K')))) L k
              (L * (M * K')))) q (1 / (L ^ k : ℕ))
            (blockPenaltyCoeff L k) α (L ^ k) (L : ℝ)⁻¹ (Complex.I • chamberGamma 1)
            (-(Complex.I • chamberGamma 1)) (blockPenaltyCoeff L k) ((L ^ k : ℕ) * m)
            ((1 / (L ^ k : ℕ) : ℝ) ^ α) ν' (mₖ + chamberMassExtraction L k M K' ν'
              (restrictFamily Set.univ fun X
                (ζ : (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ) ×
                  (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ)) ↦
                extendFamily _ E X ζ.1))
            (fun X ζ ↦ remainderFamily (fun x : ChamberSite (L ^ k * (L * (M * K'))) ↦
              cubeIndex (L ^ k * M) (L * K') x.1)
              (ordinaryGen (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2)
                (Fin 3 → ZMod (L * (M * K'))) 0)
              (ordinaryGen (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2)
                (Fin 3 → ZMod (L * (M * K'))) 1) (smallPolymers (L * K') L) ν'
              (polymerLiftSign (L ^ k * M) (L * K')) 0
              (fun X ζ ↦ map (Function.ExtendByZero.linearMap ℂ ℂ (lexMap (Sum.inr :
                ActivityLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2) →
                  FirstLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2)
                    (Fin 3 → ZMod (L * (M * K'))))))
                (extendFamily _ (restrictFamily Set.univ fun X
                (ζ : (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ) ×
                  (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ)) ↦
                extendFamily _ E X ζ.1) X ζ)) X
              (ζ.1 - fun l ↦ ((CubicalCochain.seam (n := fun _ ↦ L ^ k * (L * (M * K'))) αχ
                (LatticeLink.equivCubicalCell l) : ℝ) : ℂ), ζ.2))
            (localInteraction (fun x : ChamberSite (L ^ k * (L * (M * K'))) ↦
                cubeIndex (L ^ k * M) (L * K') x.1)
              (ordinaryGen (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2)
                (Fin 3 → ZMod (L * (M * K'))) 0)
              (ordinaryGen (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2)
                (Fin 3 → ZMod (L * (M * K'))) 1) ν'
              (mₖ + chamberMassExtraction L k M K' ν'
              (restrictFamily Set.univ fun X
                (ζ : (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ) ×
                  (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ)) ↦
                extendFamily _ E X ζ.1)) 0) 𝒳
            (weakenedBasisFluctuation (L ^ k) L M (L * K') M K' k bE fun c ↦ (z c : ℝ))
            (ζ.1 + fun l ↦ ((CubicalCochain.seam (n := fun _ ↦ L ^ k * (L * (M * K'))) αχ
              (LatticeLink.equivCubicalCell l) : ℝ) : ℂ), ζ.2) Y) z) =
        chamberFiniteActivity chamberGamma w ρ (ZMod.torusCast _)
          (torusBlockIndex (L ^ k) (L * (M * K'))) m chamberGammaFive
          (nestedPhaseMap (ZMod.torusCast (L ^ k * (L * (M * K')))) L k ZMod.torusLift)
          (torusBlockIndex L (M * K'))
          (expPhaseC q (coarseTransportMap (ZMod.torusCast (L ^ k * (L * (M * K')))) L k
            (L * (M * K')))) q (1 / (L ^ k : ℕ))
          (blockPenaltyCoeff L k) α (L ^ k) (L : ℝ)⁻¹ (Complex.I • chamberGamma 1)
          (-(Complex.I • chamberGamma 1)) (blockPenaltyCoeff L k) ((L ^ k : ℕ) * m)
          ((1 / (L ^ k : ℕ) : ℝ) ^ α) ν' (mₖ + chamberMassExtraction L k M K' ν'
              (restrictFamily Set.univ fun X
                (ζ : (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ) ×
                  (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ)) ↦
                extendFamily _ E X ζ.1))
          (fun X ζ ↦ remainderFamily (fun x : ChamberSite (L ^ k * (L * (M * K'))) ↦
            cubeIndex (L ^ k * M) (L * K') x.1)
            (ordinaryGen (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2)
              (Fin 3 → ZMod (L * (M * K'))) 0)
            (ordinaryGen (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2)
              (Fin 3 → ZMod (L * (M * K'))) 1) (smallPolymers (L * K') L) ν'
            (polymerLiftSign (L ^ k * M) (L * K')) 0
            (fun X ζ ↦ map (Function.ExtendByZero.linearMap ℂ ℂ (lexMap (Sum.inr :
              ActivityLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2) →
                FirstLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2)
                  (Fin 3 → ZMod (L * (M * K'))))))
              (extendFamily _ (restrictFamily Set.univ fun X
                (ζ : (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ) ×
                  (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ)) ↦
                extendFamily _ E X ζ.1) X ζ)) X
            (ζ.1 - fun l ↦ ((CubicalCochain.seam (n := fun _ ↦ L ^ k * (L * (M * K'))) αχ
              (LatticeLink.equivCubicalCell l) : ℝ) : ℂ), ζ.2))
          (localInteraction (fun x : ChamberSite (L ^ k * (L * (M * K'))) ↦
              cubeIndex (L ^ k * M) (L * K') x.1)
            (ordinaryGen (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2)
              (Fin 3 → ZMod (L * (M * K'))) 0)
            (ordinaryGen (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2)
              (Fin 3 → ZMod (L * (M * K'))) 1) ν'
            (mₖ + chamberMassExtraction L k M K' ν'
              (restrictFamily Set.univ fun X
                (ζ : (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ) ×
                  (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ)) ↦
                extendFamily _ E X ζ.1)) 0) 𝒳
          (weakenedBasisFluctuation (L ^ k) L M (L * K') M K' k bE fun c ↦ (z c : ℝ))
          (ζ.1 + fun l ↦ ((CubicalCochain.seam (n := fun _ ↦ L ^ k * (L * (M * K'))) αχ
            (LatticeLink.equivCubicalCell l) : ℝ) : ℂ), ζ.2) Y) :
    IsChargeConjugate (chamberChargeConj (Complex.I • chamberGamma 1)) dom₁'
      (chamberSingleScaledCorrection w ρ L α bE M k K' m q αχ ν' 𝒳 p₀ wW wl
        (nestedPhaseMap (ZMod.torusCast (L ^ k * (L * (M * K')))) L k ZMod.torusLift)
        (coarseTransportMap (ZMod.torusCast (L ^ k * (L * (M * K')))) L k (L * (M * K'))) 𝒴 Λp
        𝒳' mₖ E) := by
  obtain ⟨hch, hl, hev⟩ := isChargeConjugate_extendFamily_fst_of_mem_chamberSingleActivitySpace hE
  have hext : extendFamily Set.univ (restrictFamily Set.univ fun X
      (ζ : (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ) ×
        (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ)) ↦
        extendFamily _ E X ζ.1) = fun X ζ ↦ extendFamily _ E X ζ.1 :=
    funext fun X ↦ funext fun ζ ↦ extendFamily_apply_of_mem _ (Set.mem_univ ζ)
  have key := isChargeConjugate_chamberScaledCorrection_seam_of_val_eq w ρ L α bE M k K' m q hχ
    hL hMo hK'o ν' 𝒳 p₀ wW wl 𝒴 Λp 𝒳' mₖ _ hM (by rw [hext]; exact hch) (by rw [hext]; exact hl)
    (by rw [hext]; exact hev) h𝒳c h𝒴c hΛc (dom' := {ζ | ζ.1 ∈ dom₁' ∧ ζ.2 = 0})
    (fun ζ hζ ↦ by rw [show ζ = (ζ.1, 0) from Prod.ext rfl hζ.2]; exact hdom _ hζ.1) hV
  exact fun X A hA ↦ key.apply_mk_zero X A ⟨hA, rfl⟩

/-- **The reality clause of `E_k^*` from that of the chain's `E_k^#`, at every character** (the
reality part of [NL1, prop:rgnl-scaled-correction], QED3.tex 31a47c5 l.12528 and l.12583–12585,
reduced to eq:rgnl-reality-symmetry, l.12271–12275, for the chain's `E_k^#` at `α_χ`: activity
`𝓔^r(𝒜 - A_χ, 𝒞)` at the pair `(𝒜 + A_χ, 𝒞)`, fermions at `𝒜 + A_χ + 𝒞`; that input is
`isRealFamily_chamberFluctuationLogarithm_seam`; NOT the source statement, whose instance for real
data is `isRealFamily_chamberScaledCorrection_seam_of_mem_chamberRealActivitySpace`): for any
reality matrix `ϰ`, any frame and any character `α_χ` (in particular the source's antiperiodic
one, l.948–949), if the chain's `E_k^#` is real for
`𝐊 = conj ∘ map (legSpinSubst firstLegChart 1 ![ϰ̄, ϰ̄])` on `domF` and the connection
scaling maps `dom'` into `domF`, then `E_k^*` at `α_χ` is real for `conj ∘ map (chamberReality ϰ)`
on `dom'` (`IsRealFamily.reblockFamily`, as `isRealFamily_chamberScaledCorrection` at
`α_χ = 0`). -/
theorem isRealFamily_chamberScaledCorrection_seam (w : Fin 4 → ℝ) (ρ : ℝ) (L : ℕ)
    [NeZero L] (α : ℝ) {κb : Type*} [Fintype κb]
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
    {dom : Set ((LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ))}
    (𝓔 : Finset (Fin 3 → ZMod (L * K')) → dom →
      ExteriorAlgebra ℂ (ActivityLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2) ×ₗ
        Fin 2 → ℂ))
    (κr : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ)
    {domF : Set ((LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ))}
    {dom' : Set ((LatticeLink (Fin 3 → ZMod (L * L ^ k * (M * K'))) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod (L * L ^ k * (M * K'))) (Fin 3) → ℂ))}
    (hdom : ∀ ζ ∈ dom', connectionScale L (L ^ k) (M * K') ζ ∈ domF)
    (hE : IsRealFamily (legSpinSubst firstLegChart 1 ![κr.map star, κr.map star]) domF
      (fun X ζ ↦ chamberFluctuationLogarithm chamberGamma w ρ (ZMod.torusCast _)
        (torusBlockIndex (L ^ k) (L * (M * K'))) m chamberGammaFive τf
        (torusBlockIndex L (M * K')) (expPhaseC q τc) q (1 / (L ^ k : ℕ))
        (blockPenaltyCoeff L k) α (L ^ k) (L : ℝ)⁻¹ (Complex.I • chamberGamma 1)
        (-(Complex.I • chamberGamma 1)) (blockPenaltyCoeff L k) ((L ^ k : ℕ) * m)
        ((1 / (L ^ k : ℕ) : ℝ) ^ α) ν' (mₖ + chamberMassExtraction L k M K' ν' 𝓔)
        (fun X ζ ↦ remainderFamily (fun x : ChamberSite (L ^ k * (L * (M * K'))) ↦
          cubeIndex (L ^ k * M) (L * K') x.1)
          (ordinaryGen (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2)
            (Fin 3 → ZMod (L * (M * K'))) 0)
          (ordinaryGen (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2)
            (Fin 3 → ZMod (L * (M * K'))) 1) (smallPolymers (L * K') L) ν'
          (polymerLiftSign (L ^ k * M) (L * K')) 0
          (fun X ζ ↦ map (Function.ExtendByZero.linearMap ℂ ℂ (lexMap (Sum.inr :
            ActivityLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2) →
              FirstLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2)
                (Fin 3 → ZMod (L * (M * K'))))))
            (extendFamily _ 𝓔 X ζ)) X
          (ζ.1 - fun l ↦ ((CubicalCochain.seam (n := fun _ ↦ L ^ k * (L * (M * K'))) αχ
            (LatticeLink.equivCubicalCell l) : ℝ) : ℂ), ζ.2))
        (localInteraction (fun x : ChamberSite (L ^ k * (L * (M * K'))) ↦
            cubeIndex (L ^ k * M) (L * K') x.1)
          (ordinaryGen (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2)
            (Fin 3 → ZMod (L * (M * K'))) 0)
          (ordinaryGen (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2)
            (Fin 3 → ZMod (L * (M * K'))) 1) ν'
          (mₖ + chamberMassExtraction L k M K' ν' 𝓔) 0) 𝒳 bE p₀ wW wl 𝒴 Λp X
        (ζ.1 + fun l ↦ ((CubicalCochain.seam (n := fun _ ↦ L ^ k * (L * (M * K'))) αχ
          (LatticeLink.equivCubicalCell l) : ℝ) : ℂ), ζ.2))) :
    IsRealFamily (chamberReality κr) dom'
      (chamberScaledCorrection w ρ L α bE M k K' m q αχ ν' 𝒳 p₀ wW wl τf τc 𝒴 Λp 𝒳' mₖ 𝓔) := by
  unfold chamberScaledCorrection
  exact hE.reblockFamily 𝒳' _ _ (connectionScale_neg_star L (L ^ k) (M * K')) hdom
    (fun v ↦ by
      rw [LinearMap.comp_apply, LinearMap.comp_apply, star_chamberLegScaling]
      rfl)
    (chamberLegScaling_funLeft_comp_legSpinSubst_firstLegChart _ _ _ _ _ _)


/-- **The reality clause of the one-connection correction from that of the chain's `E_k^#`, at
every character** (the reality part of [NL1, prop:rgnl-scaled-correction] read on `K_k`, QED3.tex
31a47c5 l.12542–12543 with l.12583–12585, reduced to eq:rgnl-reality-symmetry, l.12271–12275, for
the chain's `E_k^#` at the first-connection lift `(𝒜, 𝒞) ↦ E(𝒜)` and `α_χ`, proved as
`isRealFamily_chamberFluctuationLogarithm_seam`; NOT the source statement, whose instance for real
data is `isRealFamily_chamberSingleScaledCorrection_seam_of_mem_chamberRealSingleActivitySpace`):
under the hypothesis of
`isRealFamily_chamberScaledCorrection_seam` for the lift, with the scaling mapping `(𝒜, 0)`,
`𝒜 ∈ dom₁'`, into `domF`, the one-connection correction at `α_χ` is real on `dom₁'`
(`IsRealFamily.apply_mk_zero`). -/
theorem isRealFamily_chamberSingleScaledCorrection_seam (w : Fin 4 → ℝ) (ρ : ℝ) (L : ℕ)
    [NeZero L] (α : ℝ) {κb : Type*} [Fintype κb]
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
    {dom₁ : Set (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ)}
    (E : Finset (Fin 3 → ZMod (L * K')) → dom₁ →
      ExteriorAlgebra ℂ (ActivityLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2) ×ₗ
        Fin 2 → ℂ))
    (κr : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ)
    {domF : Set ((LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ))}
    {dom₁' : Set (LatticeLink (Fin 3 → ZMod (L * L ^ k * (M * K'))) (Fin 3) → ℂ)}
    (hdom : ∀ A ∈ dom₁', connectionScale L (L ^ k) (M * K') (A, 0) ∈ domF)
    (hE : IsRealFamily (legSpinSubst firstLegChart 1 ![κr.map star, κr.map star]) domF
      (fun X ζ ↦ chamberFluctuationLogarithm chamberGamma w ρ (ZMod.torusCast _)
        (torusBlockIndex (L ^ k) (L * (M * K'))) m chamberGammaFive τf
        (torusBlockIndex L (M * K')) (expPhaseC q τc) q (1 / (L ^ k : ℕ))
        (blockPenaltyCoeff L k) α (L ^ k) (L : ℝ)⁻¹ (Complex.I • chamberGamma 1)
        (-(Complex.I • chamberGamma 1)) (blockPenaltyCoeff L k) ((L ^ k : ℕ) * m)
        ((1 / (L ^ k : ℕ) : ℝ) ^ α) ν' (mₖ + chamberMassExtraction L k M K' ν'
          (restrictFamily Set.univ fun X
                (ζ : (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ) ×
                  (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ)) ↦
                extendFamily _ E X ζ.1))
        (fun X ζ ↦ remainderFamily (fun x : ChamberSite (L ^ k * (L * (M * K'))) ↦
          cubeIndex (L ^ k * M) (L * K') x.1)
          (ordinaryGen (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2)
            (Fin 3 → ZMod (L * (M * K'))) 0)
          (ordinaryGen (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2)
            (Fin 3 → ZMod (L * (M * K'))) 1) (smallPolymers (L * K') L) ν'
          (polymerLiftSign (L ^ k * M) (L * K')) 0
          (fun X ζ ↦ map (Function.ExtendByZero.linearMap ℂ ℂ (lexMap (Sum.inr :
            ActivityLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2) →
              FirstLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2)
                (Fin 3 → ZMod (L * (M * K'))))))
            (extendFamily _ (restrictFamily Set.univ fun X
                (ζ : (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ) ×
                  (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ)) ↦
                extendFamily _ E X ζ.1) X ζ)) X
          (ζ.1 - fun l ↦ ((CubicalCochain.seam (n := fun _ ↦ L ^ k * (L * (M * K'))) αχ
            (LatticeLink.equivCubicalCell l) : ℝ) : ℂ), ζ.2))
        (localInteraction (fun x : ChamberSite (L ^ k * (L * (M * K'))) ↦
            cubeIndex (L ^ k * M) (L * K') x.1)
          (ordinaryGen (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2)
            (Fin 3 → ZMod (L * (M * K'))) 0)
          (ordinaryGen (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2)
            (Fin 3 → ZMod (L * (M * K'))) 1) ν'
          (mₖ + chamberMassExtraction L k M K' ν'
          (restrictFamily Set.univ fun X
                (ζ : (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ) ×
                  (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ)) ↦
                extendFamily _ E X ζ.1)) 0) 𝒳 bE p₀ wW wl 𝒴 Λp X
        (ζ.1 + fun l ↦ ((CubicalCochain.seam (n := fun _ ↦ L ^ k * (L * (M * K'))) αχ
          (LatticeLink.equivCubicalCell l) : ℝ) : ℂ), ζ.2))) :
    IsRealFamily (chamberReality κr) dom₁'
      (chamberSingleScaledCorrection w ρ L α bE M k K' m q αχ ν' 𝒳 p₀ wW wl τf τc 𝒴 Λp 𝒳' mₖ
        E) :=
  fun X A hA ↦ (isRealFamily_chamberScaledCorrection_seam w ρ L α bE M k K' m q αχ ν' 𝒳 p₀ wW wl
    τf τc
    𝒴 Λp 𝒳' mₖ _ κr (dom' := {ζ | ζ.1 ∈ dom₁' ∧ ζ.2 = 0})
    (fun ζ hζ ↦ by rw [show ζ = (ζ.1, 0) from Prod.ext rfl hζ.2]; exact hdom _ hζ.1)
    hE).apply_mk_zero X A ⟨hA, rfl⟩


end SeamCharge

end AbelianGauge
