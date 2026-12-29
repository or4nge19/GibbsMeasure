/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberScaledCorrectionMap
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberScaledCorrectionSymmetry

/-!
# The charge and reality clauses of the scaled correction

The charge requirement of `E_k^*(m, 𝓔) ∈ K_{k+1}^{x,ℂ}` ([NL1, prop:rgnl-scaled-correction],
QED3.tex 31a47c5 l.12528; the charge requirement of eq:rg-activity-symmetries, l.8647–8654; the
source's argument l.12583–12584 "Charge and reality commute with the real scaling") reads the
incoming family only through its charge symmetry, its leg locality and its evenness. The
chain-level form `…_le_connected` (ChamberScaledCorrectionSymmetry) assumes `𝓔 ∈ K_k^{x,ℂ}`; the
one-connection correction (prop:rgnl-scaled-correction read on `K_k`, l.12542–12543,
l.12619–12625) is formed from the first-connection lift `(𝒜, 𝒞) ↦ E(𝒜)`, which is not in
`K_k^{x,ℂ}`. This file proves the charge clause for both from those three properties, reduced (as
`isChargeConjugate_chamberFluctuationLogarithm_of_val_eq`) to the lift values `hV` of the local
terms, and transports the reality clause from `E_k^#` to `E_k^*`.

* `Extraction.IsChargeConjugate.apply_mk_zero`: the restriction to `𝒞 = 0` keeps the charge
  requirement.
* `isChargeConjugate_chamberScaledCorrection_of_val_eq`: `E_k^*(m, 𝓔)` is charge symmetric for
  every family `𝓔` whose extension by zero is charge symmetric on all connection pairs, has the
  admissible legs and is even.
* `isChargeConjugate_extendFamily_fst_of_mem_chamberSingleActivitySpace`,
  `isChargeConjugate_chamberSingleScaledCorrection_of_val_eq`: the first-connection lift of
  `E ∈ K_k^ℂ` is charge symmetric, local and even; the charge clause of `K_{k+1}` for the
  one-connection correction.
* `Extraction.IsRealFamily.apply_mk_zero`, `isRealFamily_chamberScaledCorrection`,
  `isRealFamily_chamberSingleScaledCorrection`: the reality clause of `E_k^*` and of the
  one-connection correction from the reality of `E_k^#` (eq:rgnl-reality-symmetry, l.12271–12275;
  at the chamber data `isRealFamily_chamberFluctuationLogarithm`, and the reality clause of `E_k^*`
  itself `isRealFamily_chamberScaledCorrection_of_isRealFamily`,
  ChamberFluctuationLogarithmReality): the scaling is real and commutes with `ζ ↦ -ζ̄`
  (l.12583–12585).

The lift values `hV` are the first clause of the chain (`…_le_analytic`, ChamberScaledCorrection) at
the incoming family; the chain-level fold is owed (Divergences NLM1-8.1-M′). The clauses here are
at the periodic character `α_χ = 0`; the source's antiperiodic instance is in
ChamberAntiperiodicCharge (`…_seam_of_val_eq`, `isRealFamily_…_seam`).

## References

* [NL1] *Nonlinear renormalization step* (QED3.tex at 31a47c5), §§ RGNL symmetries and scaled
  correction.
-/

@[expose] public section

noncomputable section

open Finset ExteriorAlgebra

namespace AbelianGauge

section ScaledCorrectionCharge

open Function Matrix LatticeGauge LatticeGauge.Abelian Extraction AffineSignedPerm EuclideanSpace
  Localization Polymer

/-- **The restriction to `𝒞 = 0` of a charge-conjugate pair family is charge conjugate**: if `E`
is charge conjugate on `dom`, then `𝒜 ↦ E(𝒜, 0)` is charge conjugate on `{𝒜 | (𝒜, 0) ∈ dom}`
(`-(𝒜, 0) = (-𝒜, 0)`). -/
theorem Extraction.IsChargeConjugate.apply_mk_zero {C G D₁ D₂ : Type*} [AddCommGroup D₁]
    [AddCommGroup D₂] {cg : (G → ℂ) →ₗ[ℂ] (G → ℂ)} {dom : Set (D₁ × D₂)}
    {E : Finset C → D₁ × D₂ → ExteriorAlgebra ℂ (G → ℂ)} (hE : IsChargeConjugate cg dom E) :
    IsChargeConjugate cg {A | (A, (0 : D₂)) ∈ dom} fun X A ↦ E X (A, 0) := by
  intro X A hA
  have h : ((-A, 0) : D₁ × D₂) = -(A, 0) := by rw [Prod.neg_mk, neg_zero]
  change map cg (E X (-A, 0)) = E X (A, 0)
  rw [h]
  exact hE X _ hA

/-- **The charge clause of `E_k^*` for every charge-symmetric family** (at the periodic character
`α_χ = 0`; the antiperiodic instance at the source frame is
`isChargeConjugate_chamberScaledCorrection_seam_of_val_eq`, ChamberAntiperiodicCharge; reduction of
the charge
part of [NL1, prop:rgnl-scaled-correction], QED3.tex 31a47c5 l.12528, l.12583–12584, to the lift
values `hV` of the local terms, as `isChargeConjugate_chamberFluctuationLogarithm_of_val_eq`; NOT
the source statement, Divergences NLM1-8.1-M′): at every frame `τ_f`, `τ_c` and charge `q`, cubes of
side `L^k M` with `M ≥ 2L`, the source's polymer families (all connected polymers, `h𝒳c`, `h𝒴c`,
`hΛc`), let the extension by zero of `𝓔` be charge symmetric on all connection pairs for `𝖢 = iγ₂`
(`chamberChargeConj`), have legs admissible for its polymer and be even. If the lifts of the local
terms have the values `F(z, Y)` on `domF ∪ -domF` (`hV`; the first clause of `…_le_analytic` at
`domF = R̃_k^- × 𝔛_k`) and the connection scaling maps `dom'` into `domF`, then `E_k^*(m, 𝓔)` is
charge symmetric on `dom'`: `E_k^#` is (`isChargeConjugate_chamberFluctuationLogarithm_of_val_eq`,
with the remainder charge symmetric by `IsChargeConjugate.remainderFamily`) and the charge passes
through `S_L` and the reblocking (`IsChargeConjugate.reblockFamily`, `connectionScale_neg`,
`chamberLegScaling_funLeft_comp_legSpinSubst_firstLegChart`). -/
theorem isChargeConjugate_chamberScaledCorrection_of_val_eq (w : Fin 4 → ℝ) (ρ : ℝ) (L : ℕ)
    [NeZero L] (α : ℝ) {κb : Type*} [Fintype κb]
    (bE : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L)) (M : ℕ) [NeZero M] (k K' : ℕ)
    [NeZero K'] (m q : ℝ)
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
            (torusBlockIndex (L ^ k) (L * (M * K'))) m chamberGammaFive τf
            (torusBlockIndex L (M * K')) (expPhaseC q τc) q (1 / (L ^ k : ℕ))
            (blockPenaltyCoeff L k) α (L ^ k) (L : ℝ)⁻¹ (Complex.I • chamberGamma 1)
            (-(Complex.I • chamberGamma 1)) (blockPenaltyCoeff L k) ((L ^ k : ℕ) * m)
            ((1 / (L ^ k : ℕ) : ℝ) ^ α) ν' (mₖ + chamberMassExtraction L k M K' ν' 𝓔)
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
                (extendFamily _ 𝓔 X ζ)))
            (localInteraction (fun x : ChamberSite (L ^ k * (L * (M * K'))) ↦
                cubeIndex (L ^ k * M) (L * K') x.1)
              (ordinaryGen (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2)
                (Fin 3 → ZMod (L * (M * K'))) 0)
              (ordinaryGen (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2)
                (Fin 3 → ZMod (L * (M * K'))) 1) ν'
              (mₖ + chamberMassExtraction L k M K' ν' 𝓔) 0) 𝒳
            (weakenedBasisFluctuation (L ^ k) L M (L * K') M K' k bE fun c ↦ (z c : ℝ)) ζ Y) z) =
        chamberFiniteActivity chamberGamma w ρ (ZMod.torusCast _)
          (torusBlockIndex (L ^ k) (L * (M * K'))) m chamberGammaFive τf
          (torusBlockIndex L (M * K')) (expPhaseC q τc) q (1 / (L ^ k : ℕ))
          (blockPenaltyCoeff L k) α (L ^ k) (L : ℝ)⁻¹ (Complex.I • chamberGamma 1)
          (-(Complex.I • chamberGamma 1)) (blockPenaltyCoeff L k) ((L ^ k : ℕ) * m)
          ((1 / (L ^ k : ℕ) : ℝ) ^ α) ν' (mₖ + chamberMassExtraction L k M K' ν' 𝓔)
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
              (extendFamily _ 𝓔 X ζ)))
          (localInteraction (fun x : ChamberSite (L ^ k * (L * (M * K'))) ↦
              cubeIndex (L ^ k * M) (L * K') x.1)
            (ordinaryGen (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2)
              (Fin 3 → ZMod (L * (M * K'))) 0)
            (ordinaryGen (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2)
              (Fin 3 → ZMod (L * (M * K'))) 1) ν'
            (mₖ + chamberMassExtraction L k M K' ν' 𝓔) 0) 𝒳
          (weakenedBasisFluctuation (L ^ k) L M (L * K') M K' k bE fun c ↦ (z c : ℝ)) ζ Y) :
    IsChargeConjugate (chamberChargeConj (Complex.I • chamberGamma 1)) dom'
      (chamberScaledCorrection w ρ L α bE M k K' m q 0 ν' 𝒳 p₀ wW wl τf τc 𝒴 Λp 𝒳' mₖ 𝓔) := by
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
  have hEk := isChargeConjugate_chamberFluctuationLogarithm_of_val_eq w ρ m τf τc q
    (1 / (L ^ k : ℕ)) (blockPenaltyCoeff L k) α (L ^ k) hM (L : ℝ)⁻¹ (blockPenaltyCoeff L k)
    ((L ^ k : ℕ) * m) ((1 / (L ^ k : ℕ) : ℝ) ^ α) ν' (mₖ + chamberMassExtraction L k M K' ν' 𝓔)
    _ _ (fun X ζ ↦ hR X ζ trivial) (fun X ↦ map_legSpinSubst_localInteraction_zero_chamber _ _ _ X)
    hEl (fun X ↦ localInteraction_zero_mem_supportAlg_isActivityLeg _ _ X)
    (remainderFamily_mem_even _ _ _ _ _ _ _ fun X ζ ↦ map_mem_even _ (hev X ζ))
    (fun X ↦ localInteraction_mem_even (fun _ ↦ Subalgebra.zero_mem _) _ X) bE p₀ wW wl
    (dom := domF) h𝒳c h𝒴c hΛc hV
  rw [chamberScaledCorrection_zero_char]
  exact hEk.reblockFamily _ _ _ (connectionScale_neg L (L ^ k) (M * K')) hdom
    (chamberLegScaling_funLeft_comp_legSpinSubst_firstLegChart _ _ _ _ _ _)


/-- **The first-connection lift of `E ∈ K_k^ℂ` is charge symmetric, local and even** (the
hypotheses of `isChargeConjugate_chamberScaledCorrection_of_val_eq` at the lift
`(𝒜, 𝒞) ↦ E(𝒜)` of the one-connection correction, [NL1, prop:rgnl-scaled-correction] read on
`K_k`, QED3.tex 31a47c5 l.12542–12543): for `E ∈ chamberSingleActivitySpace`, the extension by zero
of `E` read at the first connection is charge symmetric on all connection pairs (`R̃_k` is
symmetric, `neg_mem_gaugeDomain`), has legs admissible for its polymer and is even (`E` is
balanced). -/
theorem isChargeConjugate_extendFamily_fst_of_mem_chamberSingleActivitySpace {L k M K' : ℕ}
    [NeZero L] [NeZero M] [NeZero K']
    [LinearOrder (ActivityLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2))]
    {e ε θ κ R₀ : ℝ}
    {E : Finset (Fin 3 → ZMod (L * K')) →
      gaugeDomain (ι := Fin 3) (L ^ k) (L * (M * K')) M R₀ θ (connectionThreshold e ε 1)
        (connectionThreshold e ε 2) (connectionThreshold e ε 3) →
      ExteriorAlgebra ℂ (ActivityLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2) ×ₗ
        Fin 2 → ℂ)}
    (hE : E ∈ chamberSingleActivitySpace (L ^ k) (L * (M * K')) M (L * K') e ε θ κ R₀) :
    IsChargeConjugate (chamberChargeConj (Complex.I • chamberGamma 1)) Set.univ
        (fun X (ζ : (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ) ×
          (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ)) ↦
          extendFamily _ E X ζ.1) ∧
      (∀ X (ζ : (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ) ×
        (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ)),
        extendFamily _ E X ζ.1 ∈ supportAlg ℂ
          {ξ | IsActivityLeg (ZMod.torusCast (L ^ k * (L * (M * K')))) (L ^ k * M) (L * K') X ξ}) ∧
      ∀ X (ζ : (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ) ×
        (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ)),
        extendFamily _ E X ζ.1 ∈ CliffordAlgebra.even (0 : QuadraticForm ℂ
          (ActivityLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 → ℂ)) := by
  obtain ⟨⟨-, hloc, -, -, -⟩, -, hc, -, hB⟩ := mem_chamberSingleActivitySpace_iff.1 hE
  have h01 : ∀ a : Fin 2, ¬a = 0 ↔ a = 1 := by decide
  have hch : IsChargeConjugate (chamberChargeConj (Complex.I • chamberGamma 1)) Set.univ
      fun X (ζ : (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ) ×
        (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ)) ↦
        extendFamily _ E X ζ.1 := by
    intro X ζ _
    change ExteriorAlgebra.map _ (extendFamily _ E X (-ζ.1)) = extendFamily _ E X ζ.1
    by_cases h : ζ.1 ∈ gaugeDomain (ι := Fin 3) (L ^ k) (L * (M * K')) M R₀ θ
        (connectionThreshold e ε 1) (connectionThreshold e ε 2) (connectionThreshold e ε 3)
    · exact hc X ζ.1 h
    · have h' : -ζ.1 ∉ gaugeDomain (ι := Fin 3) (L ^ k) (L * (M * K')) M R₀ θ
          (connectionThreshold e ε 1) (connectionThreshold e ε 2) (connectionThreshold e ε 3) :=
        fun h' ↦ h (by simpa using neg_mem_gaugeDomain h')
      rw [extendFamily_apply_of_notMem _ h, extendFamily_apply_of_notMem _ h', map_zero]
  have hl : ∀ X (ζ : (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ)),
      extendFamily _ E X ζ.1 ∈ supportAlg ℂ
        {ξ | IsActivityLeg (ZMod.torusCast (L ^ k * (L * (M * K')))) (L ^ k * M) (L * K') X ξ} := by
    intro X ζ
    by_cases h : ζ.1 ∈ gaugeDomain (ι := Fin 3) (L ^ k) (L * (M * K')) M R₀ θ
        (connectionThreshold e ε 1) (connectionThreshold e ε 2) (connectionThreshold e ε 3)
    · rw [extendFamily_apply_of_mem _ h]
      exact mem_supportAlg_of_mem_adjoin_gen (hloc X ⟨ζ.1, h⟩)
    · rw [extendFamily_apply_of_notMem _ h]
      exact zero_mem _
  have hev : ∀ X (ζ : (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ)),
      extendFamily _ E X ζ.1 ∈ CliffordAlgebra.even (0 : QuadraticForm ℂ
        (ActivityLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 → ℂ)) := by
    intro X ζ
    refine mem_even_of_repr_eq_zero fun T hT ↦ ?_
    by_cases hA' : ζ.1 ∈ gaugeDomain (ι := Fin 3) (L ^ k) (L * (M * K')) M R₀ θ
        (connectionThreshold e ε 1) (connectionThreshold e ε 2) (connectionThreshold e ε 3)
    · rw [extendFamily_apply_of_mem _ hA']
      refine hB X ⟨ζ.1, hA'⟩ T fun h ↦ ?_
      have hcard := Finset.card_filter_add_card_filter_not (s := T)
        (fun g : ActivityLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 ↦
          (ofLex g).2 = 0)
      have hf : T.filter (fun g ↦ ¬(ofLex g).2 = 0) = T.filter (fun g ↦ (ofLex g).2 = 1) :=
        Finset.filter_congr fun g _ ↦ h01 _
      rw [hf, ← h] at hcard
      exact Nat.not_even_iff_odd.2 hT ⟨_, hcard.symm⟩
    · rw [extendFamily_apply_of_notMem _ hA', map_zero, Finsupp.zero_apply]
  exact ⟨hch, hl, hev⟩

/-- **The charge clause of the one-connection correction** (at the periodic character `α_χ = 0`; the
antiperiodic instance is `isChargeConjugate_chamberSingleScaledCorrection_seam_of_val_eq`,
ChamberAntiperiodicCharge; reduction of the charge part of [NL1,
prop:rgnl-scaled-correction] read on `K_k`, QED3.tex 31a47c5 l.12542–12543 and l.12619–12625, the
charge requirement of `K_{k+1}`, l.8673–8674 with l.8647–8654, to the lift values `hV` of the local
terms at the first-connection lift `(𝒜, 𝒞) ↦ E(𝒜)`; NOT the source statement, Divergences
NLM1-8.1-M′): for `E ∈ K_k^ℂ` (`chamberSingleActivitySpace`, positive `e`), at every frame and
charge, `M ≥ 2L` and the source's polymer families, if the connection scaling maps `(𝒜, 0)`, `𝒜 ∈
dom₁'`, into `domF`, the one-connection correction is charge symmetric on `dom₁'`. The lift is
charge symmetric on all pairs (`R̃_k` is symmetric, `neg_mem_gaugeDomain`), local in the activity
legs and even (`E` is balanced): `isChargeConjugate_chamberScaledCorrection_of_val_eq` read at `𝒞 =
0` (`IsChargeConjugate.apply_mk_zero`). The `hV` at the source frame and `domF = R̃_k^- × 𝔛_k` is
the first clause of `…_le_analytic` at the lift (chain fold owed). -/
theorem isChargeConjugate_chamberSingleScaledCorrection_of_val_eq (w : Fin 4 → ℝ) (ρ : ℝ)
    (L : ℕ) [NeZero L] (α : ℝ) {κb : Type*} [Fintype κb]
    (bE : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L)) (M : ℕ) [NeZero M] (k K' : ℕ)
    [NeZero K'] (m q : ℝ)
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
            (torusBlockIndex (L ^ k) (L * (M * K'))) m chamberGammaFive τf
            (torusBlockIndex L (M * K')) (expPhaseC q τc) q (1 / (L ^ k : ℕ))
            (blockPenaltyCoeff L k) α (L ^ k) (L : ℝ)⁻¹ (Complex.I • chamberGamma 1)
            (-(Complex.I • chamberGamma 1)) (blockPenaltyCoeff L k) ((L ^ k : ℕ) * m)
            ((1 / (L ^ k : ℕ) : ℝ) ^ α) ν' (mₖ + chamberMassExtraction L k M K' ν'
              (restrictFamily Set.univ fun X
                (ζ : (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ) ×
                  (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ)) ↦
                extendFamily _ E X ζ.1))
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
                (extendFamily _ (restrictFamily Set.univ fun X
                (ζ : (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ) ×
                  (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ)) ↦
                extendFamily _ E X ζ.1) X ζ)))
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
            (weakenedBasisFluctuation (L ^ k) L M (L * K') M K' k bE fun c ↦ (z c : ℝ)) ζ Y) z) =
        chamberFiniteActivity chamberGamma w ρ (ZMod.torusCast _)
          (torusBlockIndex (L ^ k) (L * (M * K'))) m chamberGammaFive τf
          (torusBlockIndex L (M * K')) (expPhaseC q τc) q (1 / (L ^ k : ℕ))
          (blockPenaltyCoeff L k) α (L ^ k) (L : ℝ)⁻¹ (Complex.I • chamberGamma 1)
          (-(Complex.I • chamberGamma 1)) (blockPenaltyCoeff L k) ((L ^ k : ℕ) * m)
          ((1 / (L ^ k : ℕ) : ℝ) ^ α) ν' (mₖ + chamberMassExtraction L k M K' ν'
              (restrictFamily Set.univ fun X
                (ζ : (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ) ×
                  (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ)) ↦
                extendFamily _ E X ζ.1))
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
              (extendFamily _ (restrictFamily Set.univ fun X
                (ζ : (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ) ×
                  (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ)) ↦
                extendFamily _ E X ζ.1) X ζ)))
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
          (weakenedBasisFluctuation (L ^ k) L M (L * K') M K' k bE fun c ↦ (z c : ℝ)) ζ Y) :
    IsChargeConjugate (chamberChargeConj (Complex.I • chamberGamma 1)) dom₁'
      (chamberSingleScaledCorrection w ρ L α bE M k K' m q 0 ν' 𝒳 p₀ wW wl τf τc 𝒴 Λp 𝒳' mₖ E) := by
  obtain ⟨hch, hl, hev⟩ := isChargeConjugate_extendFamily_fst_of_mem_chamberSingleActivitySpace hE
  have hext : extendFamily Set.univ (restrictFamily Set.univ fun X
      (ζ : (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ) ×
        (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ)) ↦
        extendFamily _ E X ζ.1) = fun X ζ ↦ extendFamily _ E X ζ.1 :=
    funext fun X ↦ funext fun ζ ↦ extendFamily_apply_of_mem _ (Set.mem_univ ζ)
  have key := isChargeConjugate_chamberScaledCorrection_of_val_eq w ρ L α bE M k K' m q ν' 𝒳 p₀ wW
    wl τf τc 𝒴 Λp 𝒳' mₖ _ hM (by rw [hext]; exact hch) (by rw [hext]; exact hl)
    (by rw [hext]; exact hev) h𝒳c h𝒴c hΛc (dom' := {ζ | ζ.1 ∈ dom₁' ∧ ζ.2 = 0})
    (fun ζ hζ ↦ by rw [show ζ = (ζ.1, 0) from Prod.ext rfl hζ.2]; exact hdom _ hζ.1) hV
  exact fun X A hA ↦ key.apply_mk_zero X A ⟨hA, rfl⟩


/-- **The restriction to `𝒞 = 0` of a real pair family is real**: if `E` is real for `kr` on `dom`,
then `𝒜 ↦ E(𝒜, 0)` is real on `{𝒜 | (𝒜, 0) ∈ dom}` (`-(𝒜, 0)̄ = (-𝒜̄, 0)`). -/
theorem Extraction.IsRealFamily.apply_mk_zero {C G D₁ D₂ : Type*} [AddCommGroup D₁]
    [StarAddMonoid D₁] [AddCommGroup D₂] [StarAddMonoid D₂] {kr : (G → ℂ) →ₗ[ℂ] (G → ℂ)}
    {dom : Set (D₁ × D₂)} {E : Finset C → D₁ × D₂ → ExteriorAlgebra ℂ (G → ℂ)}
    (hE : IsRealFamily kr dom E) :
    IsRealFamily kr {A | (A, (0 : D₂)) ∈ dom} fun X A ↦ E X (A, 0) := by
  intro X A hA
  have h : ((-star A, 0) : D₁ × D₂) = -star (A, 0) := Prod.ext (by simp) (by simp)
  change mapRingHom (starRingEnd ℂ) (ExteriorAlgebra.map kr (E X (-star A, 0))) = E X (A, 0)
  rw [h]
  exact hE X _ hA

/-- **The reality clause of `E_k^*` from that of `E_k^#`** (at the periodic character `α_χ = 0`;
every character, the antiperiodic one included: `isRealFamily_chamberScaledCorrection_seam`,
ChamberAntiperiodicCharge; reduction of the reality part of [NL1,
prop:rgnl-scaled-correction], QED3.tex 31a47c5 l.12528 and l.12583–12585 ("Charge and reality
commute with the real scaling. … its real subspace for real data"), to eq:rgnl-reality-symmetry,
l.12271–12275, for `E_k^#`; at the chamber data that input is
`isRealFamily_chamberFluctuationLogarithm` and the discharged statement is
`isRealFamily_chamberScaledCorrection_of_isRealFamily`, ChamberFluctuationLogarithmReality): for
any reality matrix `ϰ`, if `E_k^#` is real for
`𝐊 = conj ∘ map (legSpinSubst firstLegChart 1 ![ϰ̄, ϰ̄])` on `domF` and the connection scaling
maps `dom'` into `domF`, then `E_k^*` is real for `conj ∘ map (chamberReality ϰ)` on `dom'`
(`IsRealFamily.reblockFamily`: the scaling commutes with `ζ ↦ -ζ̄`,
`connectionScale_neg_star`, has real coefficients, `star_chamberLegScaling`, and intertwines the
reality maps, `chamberLegScaling_funLeft_comp_legSpinSubst_firstLegChart`). At `ϰ = γ₅ 𝖢` this is
the reality clause of `K_{k+1}^x` for the restriction of `E_k^*`. -/
theorem isRealFamily_chamberScaledCorrection (w : Fin 4 → ℝ) (ρ : ℝ) (L : ℕ)
    [NeZero L] (α : ℝ) {κb : Type*} [Fintype κb]
    (bE : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L)) (M : ℕ) [NeZero M] (k K' : ℕ)
    [NeZero K'] (m q : ℝ)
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
      (chamberFluctuationLogarithm chamberGamma w ρ (ZMod.torusCast _)
        (torusBlockIndex (L ^ k) (L * (M * K'))) m chamberGammaFive τf
        (torusBlockIndex L (M * K')) (expPhaseC q τc) q (1 / (L ^ k : ℕ))
        (blockPenaltyCoeff L k) α (L ^ k) (L : ℝ)⁻¹ (Complex.I • chamberGamma 1)
        (-(Complex.I • chamberGamma 1)) (blockPenaltyCoeff L k) ((L ^ k : ℕ) * m)
        ((1 / (L ^ k : ℕ) : ℝ) ^ α) ν' (mₖ + chamberMassExtraction L k M K' ν' 𝓔)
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
            (extendFamily _ 𝓔 X ζ)))
        (localInteraction (fun x : ChamberSite (L ^ k * (L * (M * K'))) ↦
            cubeIndex (L ^ k * M) (L * K') x.1)
          (ordinaryGen (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2)
            (Fin 3 → ZMod (L * (M * K'))) 0)
          (ordinaryGen (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2)
            (Fin 3 → ZMod (L * (M * K'))) 1) ν'
          (mₖ + chamberMassExtraction L k M K' ν' 𝓔) 0) 𝒳 bE p₀ wW wl 𝒴 Λp)) :
    IsRealFamily (chamberReality κr) dom'
      (chamberScaledCorrection w ρ L α bE M k K' m q 0 ν' 𝒳 p₀ wW wl τf τc 𝒴 Λp 𝒳' mₖ 𝓔) := by
  rw [chamberScaledCorrection_zero_char]
  exact hE.reblockFamily 𝒳' _ _ (connectionScale_neg_star L (L ^ k) (M * K')) hdom
    (fun v ↦ by
      rw [LinearMap.comp_apply, LinearMap.comp_apply, star_chamberLegScaling]
      rfl)
    (chamberLegScaling_funLeft_comp_legSpinSubst_firstLegChart _ _ _ _ _ _)

/-- **The reality clause of the one-connection correction from that of `E_k^#`** (at the periodic
character `α_χ = 0`; every character: `isRealFamily_chamberSingleScaledCorrection_seam`,
ChamberAntiperiodicCharge; reduction of
the reality part of [NL1, prop:rgnl-scaled-correction] read on `K_k`, QED3.tex 31a47c5 l.12542–12543
with l.12583–12585, to eq:rgnl-reality-symmetry, l.12271–12275, for `E_k^#` at the first-connection
lift `(𝒜, 𝒞) ↦ E(𝒜)`; owed, Divergences NLM1-8.1-M′): under the hypothesis of
`isRealFamily_chamberScaledCorrection` for the lift, with the scaling mapping `(𝒜, 0)`, `𝒜 ∈ dom₁'`,
into `domF`, the one-connection correction is real on `dom₁'` (the reality clause of `K_{k+1}`,
`chamberRealSingleActivitySpace`, at `ϰ = γ₅ 𝖢`); `IsRealFamily.apply_mk_zero`. -/
theorem isRealFamily_chamberSingleScaledCorrection (w : Fin 4 → ℝ) (ρ : ℝ) (L : ℕ)
    [NeZero L] (α : ℝ) {κb : Type*} [Fintype κb]
    (bE : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L)) (M : ℕ) [NeZero M] (k K' : ℕ)
    [NeZero K'] (m q : ℝ)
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
      (chamberFluctuationLogarithm chamberGamma w ρ (ZMod.torusCast _)
        (torusBlockIndex (L ^ k) (L * (M * K'))) m chamberGammaFive τf
        (torusBlockIndex L (M * K')) (expPhaseC q τc) q (1 / (L ^ k : ℕ))
        (blockPenaltyCoeff L k) α (L ^ k) (L : ℝ)⁻¹ (Complex.I • chamberGamma 1)
        (-(Complex.I • chamberGamma 1)) (blockPenaltyCoeff L k) ((L ^ k : ℕ) * m)
        ((1 / (L ^ k : ℕ) : ℝ) ^ α) ν' (mₖ + chamberMassExtraction L k M K' ν'
          (restrictFamily Set.univ fun X
                (ζ : (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ) ×
                  (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ)) ↦
                extendFamily _ E X ζ.1))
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
            (extendFamily _ (restrictFamily Set.univ fun X
                (ζ : (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ) ×
                  (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ)) ↦
                extendFamily _ E X ζ.1) X ζ)))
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
                extendFamily _ E X ζ.1)) 0) 𝒳 bE p₀ wW wl 𝒴 Λp)) :
    IsRealFamily (chamberReality κr) dom₁'
      (chamberSingleScaledCorrection w ρ L α bE M k K' m q 0 ν' 𝒳 p₀ wW wl τf τc 𝒴 Λp 𝒳' mₖ E) :=
  fun X A hA ↦ (isRealFamily_chamberScaledCorrection w ρ L α bE M k K' m q ν' 𝒳 p₀ wW wl τf τc
    𝒴 Λp 𝒳' mₖ _ κr (dom' := {ζ | ζ.1 ∈ dom₁' ∧ ζ.2 = 0})
    (fun ζ hζ ↦ by rw [show ζ = (ζ.1, 0) from Prod.ext rfl hζ.2]; exact hdom _ hζ.1)
    hE).apply_mk_zero X A ⟨hA, rfl⟩

end ScaledCorrectionCharge

end AbelianGauge
