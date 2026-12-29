/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberScaledCorrectionMap
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberFluctuationLogarithmHolomorphy

/-!
# The holomorphy clause of the scaled correction `E_k^*`

The first clause of `E_k^*(m, 𝓔) ∈ K_{k+1}^{x,ℂ}` ([NL1, prop:rgnl-scaled-correction], QED3.tex
31a47c5 l.12528, with the requirement of `K_{k+1}^{x,ℂ}` at l.8612–8613: the kernels are
"holomorphic on `R̃_{k+1} × 𝔛_{k+1}`"; the source's argument l.12579: "the scaled-domain inclusion
gives analytic kernels"). The holomorphy of the connected logarithm `E_k^#` in the connection pair
(`AbelianGauge.isAnalyticOn_chamberFluctuationLogarithm`, reduction to the premises `hFb`, `hFv`,
`hFd` on the local terms) and its generic layer are in `ChamberFluctuationLogarithmHolomorphy`,
upstream of `CouplingLipschitz`. This file reads `E_k^*` off it (reductions to the same premises;
Divergences NLM1-8.1-M′):

* `AbelianGauge.isAnalyticOn_chamberScaledCorrection_of_isAnalyticOn`: `E_k^*` is holomorphic on
  `dom'` when `E_k^#` is analytic on `U` and the scaling followed by the seam maps `dom'` into `U`.
* `AbelianGauge.isAnalyticOn_chamberScaledCorrection`: at every fermion boundary character `α_χ`
  (the source's antiperiodic `α_χ = π / e` included), `E_k^*(m, 𝓔)` is holomorphic on every set
  `dom'` of level-`k+1` pairs that the connection scaling followed by `𝒜 ↦ 𝒜 + A_χ` maps into
  `U`; `AbelianGauge.connectionScale_mem_splitGaugeDomain_prod`,
  `AbelianGauge.connectionScale_add_seam_mem_splitGaugeDomain_prod`: the scaling (followed by the
  seam translation) maps the level-`k+1` connection domain into `R̃_k^- × 𝔛_k` (the source's
  domains).
* `AbelianGauge.isAnalyticOn_chamberScaledCorrection_connectionDomain`: the holomorphy and
  continuity clauses of `holomorphicActivitySpace` for `E_k^*` on the level-`k+1` connection
  domain, `U = R̃_k^- × 𝔛_k`.
* `AbelianGauge.isAnalyticOn_chamberScaledCorrection_of_chain`,
  `AbelianGauge.isAnalyticOn_chamberScaledCorrection_connectionDomain_of_chain`: the same two
  clauses with `hFb`, `hFv`, `hFd` replaced by the holomorphy conjunct of the chain theorem
  `exists_constants_activityNorm_reblockFamily_chamberFluctuationLogarithm_le` (its second
  conjunct, proved there from `isAnalyticOn_chamberFluctuationLogarithm`) and its premises at the
  remainder, the mass term and the incoming mass;
  `AbelianGauge.isAnalyticOn_chamberScaledCorrection_of_chain_ball`: those premises from
  `𝓔 ∈ Ball_k^x(4)`.
* `AbelianGauge.exists_chargeCeiling_isAnalyticOn_chamberScaledCorrection_connectionDomain`: the
  holomorphy and continuity clauses of `E_k^* ∈ K_{k+1}^{x,ℂ}` on `Ball_k^x(4)` at the constants of
  `exists_chargeCeiling_activityNorm_reblockFamily_chamberFluctuationLogarithm_le_chamber`, at every
  `α_χ`, with no premise on the local terms (`k ≥ 1`; `k = 0` is `LevelZeroFluctuationLogarithm`).
* `AbelianGauge.isAnalyticOn_chamberSingleScaledCorrection`,
  `AbelianGauge.isAnalyticOn_chamberSingleScaledCorrection_gaugeDomain`: the one-connection
  correction is holomorphic where `E_k^*` of the first-connection family is holomorphic at `𝒞 = 0`
  (`Extraction.IsAnalyticOn.comp_prodMk_zero`), in particular on `R̃_{k+1}`;
  `AbelianGauge.exists_chargeCeiling_isAnalyticOn_chamberSingleScaledCorrection_gaugeDomain`: its
  clauses on `Ball_k(4)` at the chain constants.

The premise `hFd` on `R̃_k^- × 𝔛_k` is reduced to the FBM1 bounds in
`ChamberFiniteActivityDomain` (`differentiableOn_repr_chamberFiniteActivity_splitGaugeDomain`); at
the chain constants the premises `hFb`, `hFv`, `hFd` are discharged inside the chain, and the
source statement is `exists_chargeCeiling_isAnalyticOn_chamberScaledCorrection_connectionDomain`.

## References

* [NL1] *Nonlinear renormalization step*, now §RGNL of `QED3.tex` (31a47c5).
* [RN1] *Relevant extraction and contraction of local interactions*, now §RG of `QED3.tex`.
-/

@[expose] public section

noncomputable section

open Finset Filter Topology ExteriorAlgebra

namespace AbelianGauge

section ScaledCorrectionHolomorphy

open Matrix MeasureTheory SimpleGraph ExteriorAlgebra.WeightedEven EuclideanSpace LatticeGauge
  LatticeGauge.Abelian CubicalCell AffineSignedPerm Extraction Polymer

/-- **`E_k^*` is holomorphic where `E_k^#` is** (the step of the holomorphy clause of `E_k^*`,
QED3.tex 31a47c5 l.12579, from `E_k^#` to its reblocking): at every fermion boundary character
`α_χ`, if the connected logarithm `E_k^#` of the remainder `Er` read at `(𝒜' - A_χ, 𝒞')`, the mass
term `yl` and the incoming mass `m_k + m(𝓔)` is analytic on `U` (`hE`) and the connection scaling
followed by `𝒜 ↦ 𝒜 + A_χ` maps `dom'` into `U`, every coefficient of `E_k^*(m, 𝓔)(Y; ·)` is
holomorphic on `dom'` (`IsAnalyticOn.comp_add_fst`, `isAnalyticOn_reblockFamily`,
`differentiable_connectionScale`). `hE` is `isAnalyticOn_chamberFluctuationLogarithm` under
`hFb`, `hFv`, `hFd` (`isAnalyticOn_chamberScaledCorrection`), or the holomorphy conjunct of the
chain (`isAnalyticOn_chamberScaledCorrection_of_chain`). -/
theorem isAnalyticOn_chamberScaledCorrection_of_isAnalyticOn (w : Fin 4 → ℝ) (ρ : ℝ) (L : ℕ)
    [NeZero L] (α : ℝ)
    {κb : Type*} [Fintype κb] (bE : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L))
    (M : ℕ) [NeZero M] (k K' : ℕ) [NeZero K'] (m q : ℝ) (αχ : Set.powersetCard (Fin 3) 1 → ℝ)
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
    {Aχ : LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ}
    (hAχ : Aχ = fun l ↦ ((CubicalCochain.seam (n := fun _ ↦ L ^ k * (L * (M * K'))) αχ
      (LatticeLink.equivCubicalCell l) : ℝ) : ℂ))
    {Er : Finset (Fin 3 → ZMod (L * K')) →
      (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ) ×
        (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ) →
      ExteriorAlgebra ℂ (FirstLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2)
        (Fin 3 → ZMod (L * (M * K'))) ×ₗ Fin 2 → ℂ)}
    (hEr : Er = fun X ζ ↦ remainderFamily (fun x : ChamberSite (L ^ k * (L * (M * K'))) ↦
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
        (extendFamily _ 𝓔 X ζ)) X (ζ.1 - Aχ, ζ.2))
    {yl : Finset (Fin 3 → ZMod (L * K')) →
      ExteriorAlgebra ℂ (FirstLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2)
        (Fin 3 → ZMod (L * (M * K'))) ×ₗ Fin 2 → ℂ)}
    (hyl : yl = localInteraction (fun x : ChamberSite (L ^ k * (L * (M * K'))) ↦
        cubeIndex (L ^ k * M) (L * K') x.1)
      (ordinaryGen (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2)
        (Fin 3 → ZMod (L * (M * K'))) 0)
      (ordinaryGen (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2)
        (Fin 3 → ZMod (L * (M * K'))) 1) ν' (mₖ + chamberMassExtraction L k M K' ν' 𝓔) 0)
    {U : Set ((LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ))}
    (hE : IsAnalyticOn U fun X ζ ↦ chamberFluctuationLogarithm chamberGamma w ρ
        (ZMod.torusCast _) (torusBlockIndex (L ^ k) (L * (M * K'))) m chamberGammaFive τf
        (torusBlockIndex L (M * K')) (expPhaseC q τc) q (1 / (L ^ k : ℕ)) (blockPenaltyCoeff L k)
        α (L ^ k) (L : ℝ)⁻¹ (Complex.I • chamberGamma 1) (-(Complex.I • chamberGamma 1))
        (blockPenaltyCoeff L k) ((L ^ k : ℕ) * m) ((1 / (L ^ k : ℕ) : ℝ) ^ α) ν'
        (mₖ + chamberMassExtraction L k M K' ν' 𝓔) Er yl 𝒳 bE p₀ wW wl 𝒴 Λp X ζ)
    {dom' : Set ((LatticeLink (Fin 3 → ZMod (L * L ^ k * (M * K'))) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod (L * L ^ k * (M * K'))) (Fin 3) → ℂ))}
    (hscale : ∀ ζ ∈ dom', ((connectionScale L (L ^ k) (M * K') ζ).1 + Aχ,
      (connectionScale L (L ^ k) (M * K') ζ).2) ∈ U) :
    IsAnalyticOn dom'
      (chamberScaledCorrection w ρ L α bE M k K' m q αχ ν' 𝒳 p₀ wW wl τf τc 𝒴 Λp 𝒳' mₖ 𝓔) := by
  have hE' := hE.comp_add_fst Aχ
  have hs : Set.MapsTo (connectionScale L (L ^ k) (M * K')) dom'
      {p : (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ) ×
        (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ) |
        (p.1 + Aχ, p.2) ∈ U} := hscale
  subst hAχ hEr hyl
  unfold chamberScaledCorrection
  exact isAnalyticOn_reblockFamily _ _ _
    (differentiable_connectionScale L (L ^ k) (M * K')).differentiableOn hs hE'

/-- **The holomorphy clause of `E_k^*`** (QED3.tex 31a47c5 l.12528 with the requirement
l.8612–8613 of `K_{k+1}^{x,ℂ}`: the kernels are holomorphic; argument l.12579, "the scaled-domain
inclusion gives analytic kernels"), at every fermion boundary character `α_χ`, in particular the
source's antiperiodic `α_χ = π / e` (QED3.tex 31a47c5 l.948–949; Divergences NLM1-8.1-M′ (m));
reduction to the premises `hFb`, `hFv`, `hFd` of `isAnalyticOn_chamberFluctuationLogarithm` at the
local terms of `E_k^#(m, 𝓔)` on an open set `U` of level-`k` pairs (at the chain constants the
source statement is `exists_chargeCeiling_isAnalyticOn_chamberScaledCorrection_connectionDomain`):
if the connection scaling followed by the seam
translation `𝒜 ↦ 𝒜 + A_χ` maps `dom'` into `U`, every coefficient of `E_k^*(m, 𝓔)(Y; ·)` is
holomorphic on `dom'`. At the character, `E_k^#` is the generic connected logarithm at the pair
`(𝒜 + A_χ, 𝒞)` of the family `Er` reading the remainder of the first-localization image of `𝓔`
at `(𝒜' - A_χ, 𝒞')`, with the incoming mass `m_k + m(𝓔)` and the mass term `yl` (`hAχ`, `hEr`,
`hyl` name these arguments of `chamberScaledCorrection`); `E_k^#` is analytic on
`{ζ | (ζ.1 + A_χ, ζ.2) ∈ U}` (`IsAnalyticOn.comp_add_fst`), and `E_k^*` is its reblocking along
the scaling, which is complex linear (`isAnalyticOn_reblockFamily`,
`differentiable_connectionScale`). At the source domains the seam premise `hscale` is
`connectionScale_add_seam_mem_splitGaugeDomain_prod`. -/
theorem isAnalyticOn_chamberScaledCorrection (w : Fin 4 → ℝ) (ρ : ℝ) (L : ℕ) [NeZero L] (α : ℝ)
    {κb : Type*} [Fintype κb] (bE : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L))
    (M : ℕ) [NeZero M] (k K' : ℕ) [NeZero K'] (m q : ℝ) (αχ : Set.powersetCard (Fin 3) 1 → ℝ)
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
    {Aχ : LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ}
    (hAχ : Aχ = fun l ↦ ((CubicalCochain.seam (n := fun _ ↦ L ^ k * (L * (M * K'))) αχ
      (LatticeLink.equivCubicalCell l) : ℝ) : ℂ))
    {Er : Finset (Fin 3 → ZMod (L * K')) →
      (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ) ×
        (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ) →
      ExteriorAlgebra ℂ (FirstLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2)
        (Fin 3 → ZMod (L * (M * K'))) ×ₗ Fin 2 → ℂ)}
    (hEr : Er = fun X ζ ↦ remainderFamily (fun x : ChamberSite (L ^ k * (L * (M * K'))) ↦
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
        (extendFamily _ 𝓔 X ζ)) X (ζ.1 - Aχ, ζ.2))
    {yl : Finset (Fin 3 → ZMod (L * K')) →
      ExteriorAlgebra ℂ (FirstLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2)
        (Fin 3 → ZMod (L * (M * K'))) ×ₗ Fin 2 → ℂ)}
    (hyl : yl = localInteraction (fun x : ChamberSite (L ^ k * (L * (M * K'))) ↦
        cubeIndex (L ^ k * M) (L * K') x.1)
      (ordinaryGen (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2)
        (Fin 3 → ZMod (L * (M * K'))) 0)
      (ordinaryGen (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2)
        (Fin 3 → ZMod (L * (M * K'))) 1) ν' (mₖ + chamberMassExtraction L k M K' ν' 𝓔) 0)
    (hwW : 1 ≤ wW)
    (h𝒴 : ∀ Y ∈ 𝒴, ((cubeWallGraph (Fin 3) (ZMod (L * K'))).induce
      (Y : Set (Fin 3 → ZMod (L * K')))).Connected)
    (hΛp : ∀ Y, Y ∈ Λp ↔ ((cubeWallGraph (Fin 3) (ZMod (L * K'))).induce
      (Y : Set (Fin 3 → ZMod (L * K')))).Connected)
    {κ e ε : ℝ} (hκ : 7 * decay₀ + 7 ≤ κ) (he : 0 < e)
    (hcS : 10 ^ 5 * sizeConst ^ 5 * count₀ ^ 5 * Real.exp (6 * κ) * e ^ (1 / 4 - 5 * ε) ≤ 1)
    {U : Set ((LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ))} (hU : IsOpen U)
    (hFb : ∀ ζ ∈ U, ∀ Y ∈ 𝒴,
      ∀ z : (∀ _ : (Fin 3 → ZMod (M * K')) × κb ⊕ NoncentralFace (Fin 3) L (M * K'),
        Set.Icc (-p₀) p₀),
      weightedCoeffNorm (((Pi.basisFun ℂ (((Fin 3 → ZMod (L * (M * K'))) × (Fin 2 ⊕ Fin 2)) ×ₗ
          Fin 2)).prod (Pi.basisFun ℂ (FirstLeg (L ^ k * (L * (M * K'))) (L ^ k * M)
            (Fin 2 ⊕ Fin 2) (Fin 3 → ZMod (L * (M * K'))) ×ₗ Fin 2))).reindex toLex)
        (fun g ↦ Sum.elim (fun _ ↦ wW) wl (ofLex g))
        (chamberFiniteActivity chamberGamma w ρ (ZMod.torusCast _)
          (torusBlockIndex (L ^ k) (L * (M * K'))) m chamberGammaFive τf
          (torusBlockIndex L (M * K')) (expPhaseC q τc) q (1 / (L ^ k : ℕ))
          (blockPenaltyCoeff L k) α (L ^ k) (L : ℝ)⁻¹ (Complex.I • chamberGamma 1)
          (-(Complex.I • chamberGamma 1)) (blockPenaltyCoeff L k) ((L ^ k : ℕ) * m)
          ((1 / (L ^ k : ℕ) : ℝ) ^ α) ν' (mₖ + chamberMassExtraction L k M K' ν' 𝓔) Er yl 𝒳
          (weakenedBasisFluctuation (L ^ k) L M (L * K') M K' k bE fun c ↦ (z c : ℝ)) ζ Y) ≤
        36 * sizeConst ^ 2 * count₀ ^ 2 * e ^ (1 / 4 - 5 * ε) *
          Real.exp (-(κ - 2 * decay₀ - 2) * size (L * K') Y))
    (hFv : ∀ ζ ∈ U, ∀ Y ∈ 𝒴,
      ∀ z : (∀ _ : (Fin 3 → ZMod (M * K')) × κb ⊕ NoncentralFace (Fin 3) L (M * K'),
        Set.Icc (-p₀) p₀),
      val (((Pi.basisFun ℂ (((Fin 3 → ZMod (L * (M * K'))) × (Fin 2 ⊕ Fin 2)) ×ₗ
          Fin 2)).prod (Pi.basisFun ℂ (FirstLeg (L ^ k * (L * (M * K'))) (L ^ k * M)
            (Fin 2 ⊕ Fin 2) (Fin 3 → ZMod (L * (M * K'))) ×ₗ Fin 2))).reindex toLex)
        (fun g ↦ Sum.elim (fun _ ↦ wW) wl (ofLex g))
        (liftContinuous _ _ (fun z : ∀ _ : (Fin 3 → ZMod (M * K')) × κb ⊕
            NoncentralFace (Fin 3) L (M * K'), Set.Icc (-p₀) p₀ ↦
          chamberFiniteActivity chamberGamma w ρ (ZMod.torusCast _)
            (torusBlockIndex (L ^ k) (L * (M * K'))) m chamberGammaFive τf
            (torusBlockIndex L (M * K')) (expPhaseC q τc) q (1 / (L ^ k : ℕ))
            (blockPenaltyCoeff L k) α (L ^ k) (L : ℝ)⁻¹ (Complex.I • chamberGamma 1)
            (-(Complex.I • chamberGamma 1)) (blockPenaltyCoeff L k) ((L ^ k : ℕ) * m)
            ((1 / (L ^ k : ℕ) : ℝ) ^ α) ν' (mₖ + chamberMassExtraction L k M K' ν' 𝓔) Er yl 𝒳
            (weakenedBasisFluctuation (L ^ k) L M (L * K') M K' k bE fun c ↦ (z c : ℝ)) ζ Y) z) =
        chamberFiniteActivity chamberGamma w ρ (ZMod.torusCast _)
          (torusBlockIndex (L ^ k) (L * (M * K'))) m chamberGammaFive τf
          (torusBlockIndex L (M * K')) (expPhaseC q τc) q (1 / (L ^ k : ℕ))
          (blockPenaltyCoeff L k) α (L ^ k) (L : ℝ)⁻¹ (Complex.I • chamberGamma 1)
          (-(Complex.I • chamberGamma 1)) (blockPenaltyCoeff L k) ((L ^ k : ℕ) * m)
          ((1 / (L ^ k : ℕ) : ℝ) ^ α) ν' (mₖ + chamberMassExtraction L k M K' ν' 𝓔) Er yl 𝒳
          (weakenedBasisFluctuation (L ^ k) L M (L * K') M K' k bE fun c ↦ (z c : ℝ)) ζ Y)
    (hFd : ∀ Y ∈ 𝒴,
      ∀ (z : ∀ _ : (Fin 3 → ZMod (M * K')) × κb ⊕ NoncentralFace (Fin 3) L (M * K'),
        Set.Icc (-p₀) p₀) S,
      DifferentiableOn ℂ (fun ζ ↦ (((Pi.basisFun ℂ (((Fin 3 → ZMod (L * (M * K'))) ×
          (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2)).prod (Pi.basisFun ℂ (FirstLeg (L ^ k * (L * (M * K')))
            (L ^ k * M) (Fin 2 ⊕ Fin 2) (Fin 3 → ZMod (L * (M * K'))) ×ₗ
              Fin 2))).reindex toLex).ExteriorAlgebra.repr
        (chamberFiniteActivity chamberGamma w ρ (ZMod.torusCast _)
          (torusBlockIndex (L ^ k) (L * (M * K'))) m chamberGammaFive τf
          (torusBlockIndex L (M * K')) (expPhaseC q τc) q (1 / (L ^ k : ℕ))
          (blockPenaltyCoeff L k) α (L ^ k) (L : ℝ)⁻¹ (Complex.I • chamberGamma 1)
          (-(Complex.I • chamberGamma 1)) (blockPenaltyCoeff L k) ((L ^ k : ℕ) * m)
          ((1 / (L ^ k : ℕ) : ℝ) ^ α) ν' (mₖ + chamberMassExtraction L k M K' ν' 𝓔) Er yl 𝒳
          (weakenedBasisFluctuation (L ^ k) L M (L * K') M K' k bE fun c ↦ (z c : ℝ)) ζ Y) S) U)
    {dom' : Set ((LatticeLink (Fin 3 → ZMod (L * L ^ k * (M * K'))) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod (L * L ^ k * (M * K'))) (Fin 3) → ℂ))}
    (hscale : ∀ ζ ∈ dom', ((connectionScale L (L ^ k) (M * K') ζ).1 + Aχ,
      (connectionScale L (L ^ k) (M * K') ζ).2) ∈ U) :
    IsAnalyticOn dom'
      (chamberScaledCorrection w ρ L α bE M k K' m q αχ ν' 𝒳 p₀ wW wl τf τc 𝒴 Λp 𝒳' mₖ 𝓔) := by
  exact isAnalyticOn_chamberScaledCorrection_of_isAnalyticOn w ρ L α bE M k K' m q αχ ν' 𝒳 p₀ wW
    wl τf τc 𝒴 Λp 𝒳' mₖ 𝓔 hAχ hEr hyl
    (isAnalyticOn_chamberFluctuationLogarithm chamberGamma w ρ (ZMod.torusCast _)
      (torusBlockIndex (L ^ k) (L * (M * K'))) m chamberGammaFive τf (torusBlockIndex L (M * K'))
      (expPhaseC q τc) q (1 / (L ^ k : ℕ)) (blockPenaltyCoeff L k) α (L ^ k) (L : ℝ)⁻¹
      (Complex.I • chamberGamma 1) (-(Complex.I • chamberGamma 1)) (blockPenaltyCoeff L k)
      ((L ^ k : ℕ) * m) ((1 / (L ^ k : ℕ) : ℝ) ^ α) ν' (mₖ + chamberMassExtraction L k M K' ν' 𝓔)
      Er yl 𝒳 bE p₀ wW wl hwW h𝒴 hU hκ he hcS hFb hFv hFd hΛp) hscale

end ScaledCorrectionHolomorphy

end AbelianGauge

namespace AbelianGauge

section ScaledCorrectionHolomorphyDomain

open Matrix MeasureTheory SimpleGraph ExteriorAlgebra.WeightedEven EuclideanSpace LatticeGauge
  LatticeGauge.Abelian CubicalCell AffineSignedPerm Extraction Polymer

/-- **The scaled-domain inclusion at the chamber data** ([RN1, eq:rg-scaled-domain-inclusion],
the inclusion used in QED3.tex 31a47c5 l.12579 for the analytic kernels of `E_k^*`): for `L ≥ 3`,
`K' ≥ 13`, `0 < e`, `ε ≤ 1`, `0 ≤ θ` and `e^ε ≤ 1 - L^{-7/8+ε/2}`, the connection scaling maps the
level-`k+1` connection domain (charge `L^{1/2} e`, radius `L M`) into `R̃_k^- × 𝔛_k`
(`connectionScale_mem_splitGaugeDomain` at the side conditions `chamberScale_conditions`). This is
the premise `hscale` of `isAnalyticOn_chamberScaledCorrection` at the source domains, with
`U = R̃_k^- × 𝔛_k` open (`isOpen_splitGaugeDomain`, `isOpen_differenceDomain`). -/
theorem connectionScale_mem_splitGaugeDomain_prod {L M K' k : ℕ} [NeZero L] [NeZero M]
    [NeZero K'] (hL3 : 3 ≤ L) (hK' : 13 ≤ K') {e ε θ : ℝ} (he : 0 < e) (hε1 : ε ≤ 1)
    (hθ : 0 ≤ θ) (hc : e ^ ε ≤ 1 - (L : ℝ) ^ (-7 / 8 + ε / 2))
    {ζ : (LatticeLink (Fin 3 → ZMod (L * L ^ k * (M * K'))) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod (L * L ^ k * (M * K'))) (Fin 3) → ℂ)}
    (hζ : ζ ∈ connectionDomain (ι := Fin 3) (L * L ^ k) (M * K') M ((L : ℝ) * M) θ
      (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * e) ε 1)
      (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * e) ε 2)
      (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * e) ε 3)
      (((L : ℝ) ^ (1 / 2 : ℝ) * e) ^ (-1 + 2 * ε)) (((L : ℝ) ^ (1 / 2 : ℝ) * e) ^ (-1 + 3 * ε))) :
    connectionScale L (L ^ k) (M * K') ζ ∈
      splitGaugeDomain (L ^ k) (L * (M * K')) M ((L : ℝ) * M) θ
        ((1 - e ^ ε) * connectionThreshold e ε 1) ((1 - e ^ ε) * connectionThreshold e ε 2)
        ((1 - e ^ ε) * connectionThreshold e ε 3) (connectionThreshold e ε 1)
        (connectionThreshold e ε 2) (connectionThreshold e ε 3) ×ˢ
        differenceDomain (L ^ k) (e ^ (-1 + 2 * ε)) (e ^ (-1 + 3 * ε)) := by
  have hsc := chamberScale_conditions (L := L) (M := M) hL3 NeZero.one_le hK'
  exact connectionScale_mem_splitGaugeDomain (ι := Fin 3) (n := L ^ k) (N' := M * K') (M := M)
    (by omega) he hε1 hθ (NeZero.pos M) (by positivity) hsc.1 hsc.2 hc hζ

/-- **The scaled-domain inclusion at the fermion boundary character** (the premise `hscale` of
`isAnalyticOn_chamberScaledCorrection` at the source domains and every `α_χ`): under the
conditions of `connectionScale_mem_splitGaugeDomain_prod`, the connection scaling followed by the
seam translation `𝒜 ↦ 𝒜 + A_χ` maps the level-`k+1` connection domain into `R̃_k^- × 𝔛_k`: the
enlarged cubes of `R̃_k^-` do not wrap (`chamber_seam_noWrap`), so `A_χ` is a real gradient on each
of them and `R̃_k^-` is invariant under it (`add_seam_mem_splitGaugeDomain`). -/
theorem connectionScale_add_seam_mem_splitGaugeDomain_prod {L M K' k : ℕ} [NeZero L] [NeZero M]
    [NeZero K'] (hL3 : 3 ≤ L) (hK' : 13 ≤ K') {e ε θ : ℝ} (he : 0 < e) (hε1 : ε ≤ 1)
    (hθ : 0 ≤ θ) (hc : e ^ ε ≤ 1 - (L : ℝ) ^ (-7 / 8 + ε / 2))
    (αχ : Set.powersetCard (Fin 3) 1 → ℝ)
    {ζ : (LatticeLink (Fin 3 → ZMod (L * L ^ k * (M * K'))) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod (L * L ^ k * (M * K'))) (Fin 3) → ℂ)}
    (hζ : ζ ∈ connectionDomain (ι := Fin 3) (L * L ^ k) (M * K') M ((L : ℝ) * M) θ
      (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * e) ε 1)
      (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * e) ε 2)
      (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * e) ε 3)
      (((L : ℝ) ^ (1 / 2 : ℝ) * e) ^ (-1 + 2 * ε)) (((L : ℝ) ^ (1 / 2 : ℝ) * e) ^ (-1 + 3 * ε))) :
    ((connectionScale L (L ^ k) (M * K') ζ).1 + (fun l ↦
      ((CubicalCochain.seam (n := fun _ ↦ L ^ k * (L * (M * K'))) αχ
        (LatticeLink.equivCubicalCell l) : ℝ) : ℂ)), (connectionScale L (L ^ k) (M * K') ζ).2) ∈
      splitGaugeDomain (L ^ k) (L * (M * K')) M ((L : ℝ) * M) θ
        ((1 - e ^ ε) * connectionThreshold e ε 1) ((1 - e ^ ε) * connectionThreshold e ε 2)
        ((1 - e ^ ε) * connectionThreshold e ε 3) (connectionThreshold e ε 1)
        (connectionThreshold e ε 2) (connectionThreshold e ε 3) ×ˢ
        differenceDomain (L ^ k) (e ^ (-1 + 2 * ε)) (e ^ (-1 + 3 * ε)) := by
  have h := connectionScale_mem_splitGaugeDomain_prod hL3 hK' he hε1 hθ hc hζ
  exact ⟨add_seam_mem_splitGaugeDomain h.1 (chamber_seam_noWrap hL3 NeZero.one_le hK') αχ, h.2⟩

/-- **The holomorphy and continuity clauses of `E_k^* ∈ K_{k+1}^{x,ℂ}` at the source domains**
(QED3.tex 31a47c5 l.12528 with the requirement l.8612–8613 of `K_{k+1}^{x,ℂ}`, the first and
third conditions of `holomorphicActivitySpace`; at every fermion boundary character `α_χ`, in
particular the source's antiperiodic `α_χ = π / e`; reduction to the premises `hFb`, `hFv`, `hFd`
of `isAnalyticOn_chamberFluctuationLogarithm` on `U = R̃_k^- × 𝔛_k`; at the chain constants the
source statement is `exists_chargeCeiling_isAnalyticOn_chamberScaledCorrection_connectionDomain`):
for `L ≥ 3`, `K' ≥ 13`, `ε ≤ 1`, `0 ≤ θ` and
`e^ε ≤ 1 - L^{-7/8+ε/2}`, the restriction of `E_k^*(m, 𝓔)` to the level-`k+1` connection domain
(charge `L^{1/2} e`, radius `L M`) is analytic on its interior and has continuous coefficients
(`isAnalyticOn_chamberScaledCorrection` with the seam inclusion
`connectionScale_add_seam_mem_splitGaugeDomain_prod`; the domain is open,
`isOpen_connectionDomain`). -/
theorem isAnalyticOn_chamberScaledCorrection_connectionDomain (w : Fin 4 → ℝ) (ρ : ℝ) (L : ℕ)
    [NeZero L] (α : ℝ)
    {κb : Type*} [Fintype κb] (bE : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L))
    (M : ℕ) [NeZero M] (k K' : ℕ) [NeZero K'] (m q : ℝ) (αχ : Set.powersetCard (Fin 3) 1 → ℝ)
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
    {Aχ : LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ}
    (hAχ : Aχ = fun l ↦ ((CubicalCochain.seam (n := fun _ ↦ L ^ k * (L * (M * K'))) αχ
      (LatticeLink.equivCubicalCell l) : ℝ) : ℂ))
    {Er : Finset (Fin 3 → ZMod (L * K')) →
      (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ) ×
        (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ) →
      ExteriorAlgebra ℂ (FirstLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2)
        (Fin 3 → ZMod (L * (M * K'))) ×ₗ Fin 2 → ℂ)}
    (hEr : Er = fun X ζ ↦ remainderFamily (fun x : ChamberSite (L ^ k * (L * (M * K'))) ↦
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
        (extendFamily _ 𝓔 X ζ)) X (ζ.1 - Aχ, ζ.2))
    {yl : Finset (Fin 3 → ZMod (L * K')) →
      ExteriorAlgebra ℂ (FirstLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2)
        (Fin 3 → ZMod (L * (M * K'))) ×ₗ Fin 2 → ℂ)}
    (hyl : yl = localInteraction (fun x : ChamberSite (L ^ k * (L * (M * K'))) ↦
        cubeIndex (L ^ k * M) (L * K') x.1)
      (ordinaryGen (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2)
        (Fin 3 → ZMod (L * (M * K'))) 0)
      (ordinaryGen (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2)
        (Fin 3 → ZMod (L * (M * K'))) 1) ν' (mₖ + chamberMassExtraction L k M K' ν' 𝓔) 0)
    (hwW : 1 ≤ wW)
    (h𝒴 : ∀ Y ∈ 𝒴, ((cubeWallGraph (Fin 3) (ZMod (L * K'))).induce
      (Y : Set (Fin 3 → ZMod (L * K')))).Connected)
    (hΛp : ∀ Y, Y ∈ Λp ↔ ((cubeWallGraph (Fin 3) (ZMod (L * K'))).induce
      (Y : Set (Fin 3 → ZMod (L * K')))).Connected)
    {κ e ε : ℝ} (hκ : 7 * decay₀ + 7 ≤ κ) (he : 0 < e)
    (hcS : 10 ^ 5 * sizeConst ^ 5 * count₀ ^ 5 * Real.exp (6 * κ) * e ^ (1 / 4 - 5 * ε) ≤ 1)
    (hL3 : 3 ≤ L) (hK' : 13 ≤ K') (hε1 : ε ≤ 1) {θ : ℝ} (hθ : 0 ≤ θ)
    (hc : e ^ ε ≤ 1 - (L : ℝ) ^ (-7 / 8 + ε / 2))
    {U : Set ((LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ))}
    (hUd : U = splitGaugeDomain (L ^ k) (L * (M * K')) M ((L : ℝ) * M) θ
      ((1 - e ^ ε) * connectionThreshold e ε 1) ((1 - e ^ ε) * connectionThreshold e ε 2)
      ((1 - e ^ ε) * connectionThreshold e ε 3) (connectionThreshold e ε 1)
      (connectionThreshold e ε 2) (connectionThreshold e ε 3) ×ˢ
      differenceDomain (L ^ k) (e ^ (-1 + 2 * ε)) (e ^ (-1 + 3 * ε)))
    (hFb : ∀ ζ ∈ U, ∀ Y ∈ 𝒴,
      ∀ z : (∀ _ : (Fin 3 → ZMod (M * K')) × κb ⊕ NoncentralFace (Fin 3) L (M * K'),
        Set.Icc (-p₀) p₀),
      weightedCoeffNorm (((Pi.basisFun ℂ (((Fin 3 → ZMod (L * (M * K'))) × (Fin 2 ⊕ Fin 2)) ×ₗ
          Fin 2)).prod (Pi.basisFun ℂ (FirstLeg (L ^ k * (L * (M * K'))) (L ^ k * M)
            (Fin 2 ⊕ Fin 2) (Fin 3 → ZMod (L * (M * K'))) ×ₗ Fin 2))).reindex toLex)
        (fun g ↦ Sum.elim (fun _ ↦ wW) wl (ofLex g))
        (chamberFiniteActivity chamberGamma w ρ (ZMod.torusCast _)
          (torusBlockIndex (L ^ k) (L * (M * K'))) m chamberGammaFive τf
          (torusBlockIndex L (M * K')) (expPhaseC q τc) q (1 / (L ^ k : ℕ))
          (blockPenaltyCoeff L k) α (L ^ k) (L : ℝ)⁻¹ (Complex.I • chamberGamma 1)
          (-(Complex.I • chamberGamma 1)) (blockPenaltyCoeff L k) ((L ^ k : ℕ) * m)
          ((1 / (L ^ k : ℕ) : ℝ) ^ α) ν' (mₖ + chamberMassExtraction L k M K' ν' 𝓔) Er yl 𝒳
          (weakenedBasisFluctuation (L ^ k) L M (L * K') M K' k bE fun c ↦ (z c : ℝ)) ζ Y) ≤
        36 * sizeConst ^ 2 * count₀ ^ 2 * e ^ (1 / 4 - 5 * ε) *
          Real.exp (-(κ - 2 * decay₀ - 2) * size (L * K') Y))
    (hFv : ∀ ζ ∈ U, ∀ Y ∈ 𝒴,
      ∀ z : (∀ _ : (Fin 3 → ZMod (M * K')) × κb ⊕ NoncentralFace (Fin 3) L (M * K'),
        Set.Icc (-p₀) p₀),
      val (((Pi.basisFun ℂ (((Fin 3 → ZMod (L * (M * K'))) × (Fin 2 ⊕ Fin 2)) ×ₗ
          Fin 2)).prod (Pi.basisFun ℂ (FirstLeg (L ^ k * (L * (M * K'))) (L ^ k * M)
            (Fin 2 ⊕ Fin 2) (Fin 3 → ZMod (L * (M * K'))) ×ₗ Fin 2))).reindex toLex)
        (fun g ↦ Sum.elim (fun _ ↦ wW) wl (ofLex g))
        (liftContinuous _ _ (fun z : ∀ _ : (Fin 3 → ZMod (M * K')) × κb ⊕
            NoncentralFace (Fin 3) L (M * K'), Set.Icc (-p₀) p₀ ↦
          chamberFiniteActivity chamberGamma w ρ (ZMod.torusCast _)
            (torusBlockIndex (L ^ k) (L * (M * K'))) m chamberGammaFive τf
            (torusBlockIndex L (M * K')) (expPhaseC q τc) q (1 / (L ^ k : ℕ))
            (blockPenaltyCoeff L k) α (L ^ k) (L : ℝ)⁻¹ (Complex.I • chamberGamma 1)
            (-(Complex.I • chamberGamma 1)) (blockPenaltyCoeff L k) ((L ^ k : ℕ) * m)
            ((1 / (L ^ k : ℕ) : ℝ) ^ α) ν' (mₖ + chamberMassExtraction L k M K' ν' 𝓔) Er yl 𝒳
            (weakenedBasisFluctuation (L ^ k) L M (L * K') M K' k bE fun c ↦ (z c : ℝ)) ζ Y) z) =
        chamberFiniteActivity chamberGamma w ρ (ZMod.torusCast _)
          (torusBlockIndex (L ^ k) (L * (M * K'))) m chamberGammaFive τf
          (torusBlockIndex L (M * K')) (expPhaseC q τc) q (1 / (L ^ k : ℕ))
          (blockPenaltyCoeff L k) α (L ^ k) (L : ℝ)⁻¹ (Complex.I • chamberGamma 1)
          (-(Complex.I • chamberGamma 1)) (blockPenaltyCoeff L k) ((L ^ k : ℕ) * m)
          ((1 / (L ^ k : ℕ) : ℝ) ^ α) ν' (mₖ + chamberMassExtraction L k M K' ν' 𝓔) Er yl 𝒳
          (weakenedBasisFluctuation (L ^ k) L M (L * K') M K' k bE fun c ↦ (z c : ℝ)) ζ Y)
    (hFd : ∀ Y ∈ 𝒴,
      ∀ (z : ∀ _ : (Fin 3 → ZMod (M * K')) × κb ⊕ NoncentralFace (Fin 3) L (M * K'),
        Set.Icc (-p₀) p₀) S,
      DifferentiableOn ℂ (fun ζ ↦ (((Pi.basisFun ℂ (((Fin 3 → ZMod (L * (M * K'))) ×
          (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2)).prod (Pi.basisFun ℂ (FirstLeg (L ^ k * (L * (M * K')))
            (L ^ k * M) (Fin 2 ⊕ Fin 2) (Fin 3 → ZMod (L * (M * K'))) ×ₗ
              Fin 2))).reindex toLex).ExteriorAlgebra.repr
        (chamberFiniteActivity chamberGamma w ρ (ZMod.torusCast _)
          (torusBlockIndex (L ^ k) (L * (M * K'))) m chamberGammaFive τf
          (torusBlockIndex L (M * K')) (expPhaseC q τc) q (1 / (L ^ k : ℕ))
          (blockPenaltyCoeff L k) α (L ^ k) (L : ℝ)⁻¹ (Complex.I • chamberGamma 1)
          (-(Complex.I • chamberGamma 1)) (blockPenaltyCoeff L k) ((L ^ k : ℕ) * m)
          ((1 / (L ^ k : ℕ) : ℝ) ^ α) ν' (mₖ + chamberMassExtraction L k M K' ν' 𝓔) Er yl 𝒳
          (weakenedBasisFluctuation (L ^ k) L M (L * K') M K' k bE fun c ↦ (z c : ℝ)) ζ Y) S) U)
    {dom' : Set ((LatticeLink (Fin 3 → ZMod (L * L ^ k * (M * K'))) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod (L * L ^ k * (M * K'))) (Fin 3) → ℂ))}
    (hdom' : dom' = connectionDomain (ι := Fin 3) (L * L ^ k) (M * K') M ((L : ℝ) * M) θ
      (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * e) ε 1)
      (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * e) ε 2)
      (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * e) ε 3)
      (((L : ℝ) ^ (1 / 2 : ℝ) * e) ^ (-1 + 2 * ε)) (((L : ℝ) ^ (1 / 2 : ℝ) * e) ^ (-1 + 3 * ε))) :
    IsAnalyticOn (interior dom') (extendFamily dom' (restrictFamily dom'
      (chamberScaledCorrection w ρ L α bE M k K' m q αχ ν' 𝒳 p₀ wW wl τf τc 𝒴 Λp 𝒳' mₖ 𝓔))) ∧
    ∀ X S, Continuous fun ζ : dom' ↦ (Pi.basisFun ℂ (ActivityLeg (L * L ^ k * (M * K'))
      (L * L ^ k * M) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2)).ExteriorAlgebra.repr
        (restrictFamily dom' (chamberScaledCorrection w ρ L α bE M k K' m q αχ ν' 𝒳 p₀ wW wl τf
          τc 𝒴 Λp 𝒳' mₖ 𝓔) X ζ) S := by
  subst hUd hAχ
  have h := isAnalyticOn_chamberScaledCorrection w ρ L α bE M k K' m q αχ ν' 𝒳 p₀ wW wl τf τc
    𝒴 Λp 𝒳' mₖ 𝓔 rfl hEr hyl hwW h𝒴 hΛp hκ he hcS
    ((isOpen_splitGaugeDomain hθ).prod isOpen_differenceDomain) hFb hFv hFd (dom' := dom')
    fun ζ hζ ↦ connectionScale_add_seam_mem_splitGaugeDomain_prod hL3 hK' he hε1 hθ hc αχ
      (hdom' ▸ hζ)
  have ho : IsOpen dom' := by
    rw [hdom']
    exact isOpen_connectionDomain hθ
  exact ⟨h.isAnalyticOn_interior_extendFamily_restrictFamily ho, h.continuous_repr_restrictFamily⟩

/-- **The holomorphy clause of `E_k^*` from the chain conjunct** (the form of
`isAnalyticOn_chamberScaledCorrection` with the premises `hFb`, `hFv`, `hFd` replaced by `hchain`;
reduction, NOT the source statement, Divergences NLM1-8.1-M′): `hchain` is the holomorphy conjunct
of `exists_constants_activityNorm_reblockFamily_chamberFluctuationLogarithm_le` at the chamber
instance (for every even family `E` analytic on `U₀` with the ball bound `‖E‖ ≤ 12 e^{1/4-7ε}` on
the level-`k` connection domain, every even mass term `y` on single cubes with
`‖y(X)‖ ≤ 32 M³ e^{1/4-8ε}` and every `|m'| ≤ 8 e^{3/4-8ε}`, `E_k^#` is analytic on
`R̃_k^- × 𝔛_k`; its second conjunct, `…_le_chamber`'s `H.2.1`); `hEa`, `hEn`, `hyb`, `hy1`,
`hEe`, `hye`, `hm'` are its premises at the remainder `Er`, the mass term `yl` and the incoming
mass `m_k + m(𝓔)` (from `𝓔 ∈ Ball_k^x(4)`:
`isAnalyticOn_chamberScaledCorrection_of_chain_ball`). If the connection scaling
followed by `𝒜 ↦ 𝒜 + A_χ` maps `dom'` into `R̃_k^- × 𝔛_k`, `E_k^*(m, 𝓔)` is holomorphic on
`dom'`. -/
theorem isAnalyticOn_chamberScaledCorrection_of_chain (w : Fin 4 → ℝ) (ρ : ℝ) (L : ℕ)
    [NeZero L] (α : ℝ)
    {κb : Type*} [Fintype κb] (bE : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L))
    (M : ℕ) [NeZero M] (k K' : ℕ) [NeZero K'] (m q : ℝ) (αχ : Set.powersetCard (Fin 3) 1 → ℝ)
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
    {Aχ : LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ}
    (hAχ : Aχ = fun l ↦ ((CubicalCochain.seam (n := fun _ ↦ L ^ k * (L * (M * K'))) αχ
      (LatticeLink.equivCubicalCell l) : ℝ) : ℂ))
    {Er : Finset (Fin 3 → ZMod (L * K')) →
      (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ) ×
        (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ) →
      ExteriorAlgebra ℂ (FirstLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2)
        (Fin 3 → ZMod (L * (M * K'))) ×ₗ Fin 2 → ℂ)}
    (hEr : Er = fun X ζ ↦ remainderFamily (fun x : ChamberSite (L ^ k * (L * (M * K'))) ↦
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
        (extendFamily _ 𝓔 X ζ)) X (ζ.1 - Aχ, ζ.2))
    {yl : Finset (Fin 3 → ZMod (L * K')) →
      ExteriorAlgebra ℂ (FirstLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2)
        (Fin 3 → ZMod (L * (M * K'))) ×ₗ Fin 2 → ℂ)}
    (hyl : yl = localInteraction (fun x : ChamberSite (L ^ k * (L * (M * K'))) ↦
        cubeIndex (L ^ k * M) (L * K') x.1)
      (ordinaryGen (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2)
        (Fin 3 → ZMod (L * (M * K'))) 0)
      (ordinaryGen (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2)
        (Fin 3 → ZMod (L * (M * K'))) 1) ν' (mₖ + chamberMassExtraction L k M K' ν' 𝓔) 0)
    {e ε θ CT κd : ℝ} {U₀ : Set ((LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ))}
    (hchain : ∀ (m' : ℂ) (E : Finset (Fin 3 → ZMod (L * K')) →
          (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ) ×
          (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ) →
          ExteriorAlgebra ℂ (FirstLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2)
            (Fin 3 → ZMod (L * (M * K'))) ×ₗ Fin 2 → ℂ))
        (y : Finset (Fin 3 → ZMod (L * K')) →
          ExteriorAlgebra ℂ (FirstLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2)
            (Fin 3 → ZMod (L * (M * K'))) ×ₗ Fin 2 → ℂ)),
        IsAnalyticOn U₀ E →
        activityNorm (legWeight (CT * e ^ (-1 / 4 : ℝ)) (e ^ (-1 / 4 : ℝ)) (e ^ (-1 / 4 + ε))) κd
          (Polymer.size (L * K')) (connectionDomain (ι := Fin 3) (L ^ k) (L * (M * K')) M
            ((L : ℝ) * M) θ (connectionThreshold e ε 1) (connectionThreshold e ε 2)
            (connectionThreshold e ε 3) (e ^ (-1 + 2 * ε)) (e ^ (-1 + 3 * ε))) E ≤
          ENNReal.ofReal (12 * e ^ (1 / 4 - 7 * ε)) →
        (∀ X, weightedCoeffNorm (Pi.basisFun ℂ (FirstLeg (L ^ k * (L * (M * K'))) (L ^ k * M)
            (Fin 2 ⊕ Fin 2) (Fin 3 → ZMod (L * (M * K'))) ×ₗ Fin 2))
          (legWeight (CT * e ^ (-1 / 4 : ℝ)) (e ^ (-1 / 4 : ℝ)) (e ^ (-1 / 4 + ε))) (y X) ≤
            32 * M ^ 3 * e ^ (1 / 4 - 8 * ε)) →
        (∀ X, y X ≠ 0 → ∃ c, X = {c}) →
        (∀ X ζ, E X ζ ∈ CliffordAlgebra.even (0 : QuadraticForm ℂ
          (FirstLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2)
        (Fin 3 → ZMod (L * (M * K'))) ×ₗ Fin 2 → ℂ))) →
        (∀ X, y X ∈ CliffordAlgebra.even (0 : QuadraticForm ℂ
          (FirstLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2)
        (Fin 3 → ZMod (L * (M * K'))) ×ₗ Fin 2 → ℂ))) →
        ‖m'‖ ≤ 8 * e ^ (3 / 4 - 8 * ε) →
        IsAnalyticOn (splitGaugeDomain (L ^ k) (L * (M * K')) M ((L : ℝ) * M) θ
          ((1 - e ^ ε) * connectionThreshold e ε 1) ((1 - e ^ ε) * connectionThreshold e ε 2)
          ((1 - e ^ ε) * connectionThreshold e ε 3) (connectionThreshold e ε 1)
          (connectionThreshold e ε 2) (connectionThreshold e ε 3) ×ˢ
          differenceDomain (L ^ k) (e ^ (-1 + 2 * ε)) (e ^ (-1 + 3 * ε)))
          fun X ζ ↦ chamberFluctuationLogarithm chamberGamma w ρ
            (ZMod.torusCast _) (torusBlockIndex (L ^ k) (L * (M * K'))) m chamberGammaFive τf
            (torusBlockIndex L (M * K')) (expPhaseC q τc) q (1 / (L ^ k : ℕ))
            (blockPenaltyCoeff L k) α (L ^ k) (L : ℝ)⁻¹ (Complex.I • chamberGamma 1)
            (-(Complex.I • chamberGamma 1))
            (blockPenaltyCoeff L k) ((L ^ k : ℕ) * m) ((1 / (L ^ k : ℕ) : ℝ) ^ α) ν'
            m' E y 𝒳 bE p₀ wW wl 𝒴 Λp X ζ)
    (hEa : IsAnalyticOn U₀ Er)
    (hEn : activityNorm (legWeight (CT * e ^ (-1 / 4 : ℝ)) (e ^ (-1 / 4 : ℝ)) (e ^ (-1 / 4 + ε)))
      κd (Polymer.size (L * K')) (connectionDomain (ι := Fin 3) (L ^ k) (L * (M * K')) M
        ((L : ℝ) * M) θ (connectionThreshold e ε 1) (connectionThreshold e ε 2)
        (connectionThreshold e ε 3) (e ^ (-1 + 2 * ε)) (e ^ (-1 + 3 * ε))) Er ≤
      ENNReal.ofReal (12 * e ^ (1 / 4 - 7 * ε)))
    (hyb : ∀ X, weightedCoeffNorm (Pi.basisFun ℂ (FirstLeg (L ^ k * (L * (M * K'))) (L ^ k * M)
            (Fin 2 ⊕ Fin 2) (Fin 3 → ZMod (L * (M * K'))) ×ₗ Fin 2))
      (legWeight (CT * e ^ (-1 / 4 : ℝ)) (e ^ (-1 / 4 : ℝ)) (e ^ (-1 / 4 + ε))) (yl X) ≤
        32 * M ^ 3 * e ^ (1 / 4 - 8 * ε))
    (hy1 : ∀ X, yl X ≠ 0 → ∃ c, X = {c})
    (hEe : ∀ X ζ, Er X ζ ∈ CliffordAlgebra.even (0 : QuadraticForm ℂ
      (FirstLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2)
        (Fin 3 → ZMod (L * (M * K'))) ×ₗ Fin 2 → ℂ)))
    (hye : ∀ X, yl X ∈ CliffordAlgebra.even (0 : QuadraticForm ℂ
      (FirstLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2)
        (Fin 3 → ZMod (L * (M * K'))) ×ₗ Fin 2 → ℂ)))
    (hm' : ‖mₖ + chamberMassExtraction L k M K' ν' 𝓔‖ ≤ 8 * e ^ (3 / 4 - 8 * ε))
    {dom' : Set ((LatticeLink (Fin 3 → ZMod (L * L ^ k * (M * K'))) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod (L * L ^ k * (M * K'))) (Fin 3) → ℂ))}
    (hscale : ∀ ζ ∈ dom', ((connectionScale L (L ^ k) (M * K') ζ).1 + Aχ,
      (connectionScale L (L ^ k) (M * K') ζ).2) ∈
        splitGaugeDomain (L ^ k) (L * (M * K')) M ((L : ℝ) * M) θ
        ((1 - e ^ ε) * connectionThreshold e ε 1) ((1 - e ^ ε) * connectionThreshold e ε 2)
        ((1 - e ^ ε) * connectionThreshold e ε 3) (connectionThreshold e ε 1)
        (connectionThreshold e ε 2) (connectionThreshold e ε 3) ×ˢ
        differenceDomain (L ^ k) (e ^ (-1 + 2 * ε)) (e ^ (-1 + 3 * ε))) :
    IsAnalyticOn dom'
      (chamberScaledCorrection w ρ L α bE M k K' m q αχ ν' 𝒳 p₀ wW wl τf τc 𝒴 Λp 𝒳' mₖ 𝓔) :=
  isAnalyticOn_chamberScaledCorrection_of_isAnalyticOn w ρ L α bE M k K' m q αχ ν' 𝒳 p₀ wW wl τf τc
    𝒴 Λp 𝒳' mₖ 𝓔 hAχ hEr hyl (hchain _ Er yl hEa hEn hyb hy1 hEe hye hm') hscale

/-- **The holomorphy and continuity clauses of `E_k^* ∈ K_{k+1}^{x,ℂ}` from the chain conjunct**
(the form of `isAnalyticOn_chamberScaledCorrection_connectionDomain` with `hFb`, `hFv`, `hFd`
replaced by the holomorphy conjunct `hchain` of the chain and its premises at `Er`, `yl`,
`m_k + m(𝓔)`, as in `isAnalyticOn_chamberScaledCorrection_of_chain`; reduction, NOT the source
statement, Divergences NLM1-8.1-M′): for `L ≥ 3`, `K' ≥ 13`, `ε ≤ 1`, `0 ≤ θ` and
`e^ε ≤ 1 - L^{-7/8+ε/2}`, the restriction of `E_k^*(m, 𝓔)` to the level-`k+1` connection domain is
analytic on its interior and has continuous coefficients, at every `α_χ`
(`connectionScale_add_seam_mem_splitGaugeDomain_prod`, `isOpen_connectionDomain`). -/
theorem isAnalyticOn_chamberScaledCorrection_connectionDomain_of_chain (w : Fin 4 → ℝ) (ρ : ℝ)
    (L : ℕ) [NeZero L] (α : ℝ)
    {κb : Type*} [Fintype κb] (bE : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L))
    (M : ℕ) [NeZero M] (k K' : ℕ) [NeZero K'] (m q : ℝ) (αχ : Set.powersetCard (Fin 3) 1 → ℝ)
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
    {Aχ : LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ}
    (hAχ : Aχ = fun l ↦ ((CubicalCochain.seam (n := fun _ ↦ L ^ k * (L * (M * K'))) αχ
      (LatticeLink.equivCubicalCell l) : ℝ) : ℂ))
    {Er : Finset (Fin 3 → ZMod (L * K')) →
      (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ) ×
        (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ) →
      ExteriorAlgebra ℂ (FirstLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2)
        (Fin 3 → ZMod (L * (M * K'))) ×ₗ Fin 2 → ℂ)}
    (hEr : Er = fun X ζ ↦ remainderFamily (fun x : ChamberSite (L ^ k * (L * (M * K'))) ↦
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
        (extendFamily _ 𝓔 X ζ)) X (ζ.1 - Aχ, ζ.2))
    {yl : Finset (Fin 3 → ZMod (L * K')) →
      ExteriorAlgebra ℂ (FirstLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2)
        (Fin 3 → ZMod (L * (M * K'))) ×ₗ Fin 2 → ℂ)}
    (hyl : yl = localInteraction (fun x : ChamberSite (L ^ k * (L * (M * K'))) ↦
        cubeIndex (L ^ k * M) (L * K') x.1)
      (ordinaryGen (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2)
        (Fin 3 → ZMod (L * (M * K'))) 0)
      (ordinaryGen (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2)
        (Fin 3 → ZMod (L * (M * K'))) 1) ν' (mₖ + chamberMassExtraction L k M K' ν' 𝓔) 0)
    {e ε θ CT κd : ℝ} {U₀ : Set ((LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ))}
    (hchain : ∀ (m' : ℂ) (E : Finset (Fin 3 → ZMod (L * K')) →
          (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ) ×
          (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ) →
          ExteriorAlgebra ℂ (FirstLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2)
            (Fin 3 → ZMod (L * (M * K'))) ×ₗ Fin 2 → ℂ))
        (y : Finset (Fin 3 → ZMod (L * K')) →
          ExteriorAlgebra ℂ (FirstLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2)
            (Fin 3 → ZMod (L * (M * K'))) ×ₗ Fin 2 → ℂ)),
        IsAnalyticOn U₀ E →
        activityNorm (legWeight (CT * e ^ (-1 / 4 : ℝ)) (e ^ (-1 / 4 : ℝ)) (e ^ (-1 / 4 + ε))) κd
          (Polymer.size (L * K')) (connectionDomain (ι := Fin 3) (L ^ k) (L * (M * K')) M
            ((L : ℝ) * M) θ (connectionThreshold e ε 1) (connectionThreshold e ε 2)
            (connectionThreshold e ε 3) (e ^ (-1 + 2 * ε)) (e ^ (-1 + 3 * ε))) E ≤
          ENNReal.ofReal (12 * e ^ (1 / 4 - 7 * ε)) →
        (∀ X, weightedCoeffNorm (Pi.basisFun ℂ (FirstLeg (L ^ k * (L * (M * K'))) (L ^ k * M)
            (Fin 2 ⊕ Fin 2) (Fin 3 → ZMod (L * (M * K'))) ×ₗ Fin 2))
          (legWeight (CT * e ^ (-1 / 4 : ℝ)) (e ^ (-1 / 4 : ℝ)) (e ^ (-1 / 4 + ε))) (y X) ≤
            32 * M ^ 3 * e ^ (1 / 4 - 8 * ε)) →
        (∀ X, y X ≠ 0 → ∃ c, X = {c}) →
        (∀ X ζ, E X ζ ∈ CliffordAlgebra.even (0 : QuadraticForm ℂ
          (FirstLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2)
        (Fin 3 → ZMod (L * (M * K'))) ×ₗ Fin 2 → ℂ))) →
        (∀ X, y X ∈ CliffordAlgebra.even (0 : QuadraticForm ℂ
          (FirstLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2)
        (Fin 3 → ZMod (L * (M * K'))) ×ₗ Fin 2 → ℂ))) →
        ‖m'‖ ≤ 8 * e ^ (3 / 4 - 8 * ε) →
        IsAnalyticOn (splitGaugeDomain (L ^ k) (L * (M * K')) M ((L : ℝ) * M) θ
          ((1 - e ^ ε) * connectionThreshold e ε 1) ((1 - e ^ ε) * connectionThreshold e ε 2)
          ((1 - e ^ ε) * connectionThreshold e ε 3) (connectionThreshold e ε 1)
          (connectionThreshold e ε 2) (connectionThreshold e ε 3) ×ˢ
          differenceDomain (L ^ k) (e ^ (-1 + 2 * ε)) (e ^ (-1 + 3 * ε)))
          fun X ζ ↦ chamberFluctuationLogarithm chamberGamma w ρ
            (ZMod.torusCast _) (torusBlockIndex (L ^ k) (L * (M * K'))) m chamberGammaFive τf
            (torusBlockIndex L (M * K')) (expPhaseC q τc) q (1 / (L ^ k : ℕ))
            (blockPenaltyCoeff L k) α (L ^ k) (L : ℝ)⁻¹ (Complex.I • chamberGamma 1)
            (-(Complex.I • chamberGamma 1))
            (blockPenaltyCoeff L k) ((L ^ k : ℕ) * m) ((1 / (L ^ k : ℕ) : ℝ) ^ α) ν'
            m' E y 𝒳 bE p₀ wW wl 𝒴 Λp X ζ)
    (hEa : IsAnalyticOn U₀ Er)
    (hEn : activityNorm (legWeight (CT * e ^ (-1 / 4 : ℝ)) (e ^ (-1 / 4 : ℝ)) (e ^ (-1 / 4 + ε)))
      κd (Polymer.size (L * K')) (connectionDomain (ι := Fin 3) (L ^ k) (L * (M * K')) M
        ((L : ℝ) * M) θ (connectionThreshold e ε 1) (connectionThreshold e ε 2)
        (connectionThreshold e ε 3) (e ^ (-1 + 2 * ε)) (e ^ (-1 + 3 * ε))) Er ≤
      ENNReal.ofReal (12 * e ^ (1 / 4 - 7 * ε)))
    (hyb : ∀ X, weightedCoeffNorm (Pi.basisFun ℂ (FirstLeg (L ^ k * (L * (M * K'))) (L ^ k * M)
            (Fin 2 ⊕ Fin 2) (Fin 3 → ZMod (L * (M * K'))) ×ₗ Fin 2))
      (legWeight (CT * e ^ (-1 / 4 : ℝ)) (e ^ (-1 / 4 : ℝ)) (e ^ (-1 / 4 + ε))) (yl X) ≤
        32 * M ^ 3 * e ^ (1 / 4 - 8 * ε))
    (hy1 : ∀ X, yl X ≠ 0 → ∃ c, X = {c})
    (hEe : ∀ X ζ, Er X ζ ∈ CliffordAlgebra.even (0 : QuadraticForm ℂ
      (FirstLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2)
        (Fin 3 → ZMod (L * (M * K'))) ×ₗ Fin 2 → ℂ)))
    (hye : ∀ X, yl X ∈ CliffordAlgebra.even (0 : QuadraticForm ℂ
      (FirstLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2)
        (Fin 3 → ZMod (L * (M * K'))) ×ₗ Fin 2 → ℂ)))
    (hm' : ‖mₖ + chamberMassExtraction L k M K' ν' 𝓔‖ ≤ 8 * e ^ (3 / 4 - 8 * ε))
    (hL3 : 3 ≤ L) (hK' : 13 ≤ K') (he : 0 < e) (hε1 : ε ≤ 1) (hθ : 0 ≤ θ)
    (hc : e ^ ε ≤ 1 - (L : ℝ) ^ (-7 / 8 + ε / 2))
    {dom' : Set ((LatticeLink (Fin 3 → ZMod (L * L ^ k * (M * K'))) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod (L * L ^ k * (M * K'))) (Fin 3) → ℂ))}
    (hdom' : dom' = connectionDomain (ι := Fin 3) (L * L ^ k) (M * K') M ((L : ℝ) * M) θ
      (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * e) ε 1)
      (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * e) ε 2)
      (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * e) ε 3)
      (((L : ℝ) ^ (1 / 2 : ℝ) * e) ^ (-1 + 2 * ε)) (((L : ℝ) ^ (1 / 2 : ℝ) * e) ^ (-1 + 3 * ε))) :
    IsAnalyticOn (interior dom') (extendFamily dom' (restrictFamily dom'
      (chamberScaledCorrection w ρ L α bE M k K' m q αχ ν' 𝒳 p₀ wW wl τf τc 𝒴 Λp 𝒳' mₖ 𝓔))) ∧
    ∀ X S, Continuous fun ζ : dom' ↦ (Pi.basisFun ℂ (ActivityLeg (L * L ^ k * (M * K'))
      (L * L ^ k * M) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2)).ExteriorAlgebra.repr
        (restrictFamily dom' (chamberScaledCorrection w ρ L α bE M k K' m q αχ ν' 𝒳 p₀ wW wl τf
          τc 𝒴 Λp 𝒳' mₖ 𝓔) X ζ) S := by
  subst hAχ
  have h := isAnalyticOn_chamberScaledCorrection_of_chain w ρ L α bE M k K' m q αχ ν' 𝒳 p₀ wW wl
    τf τc 𝒴 Λp 𝒳' mₖ 𝓔 rfl hEr hyl hchain hEa hEn hyb hy1 hEe hye hm' (dom' := dom')
    fun ζ hζ ↦ connectionScale_add_seam_mem_splitGaugeDomain_prod hL3 hK' he hε1 hθ hc αχ
      (hdom' ▸ hζ)
  have ho : IsOpen dom' := by
    rw [hdom']
    exact isOpen_connectionDomain hθ
  exact ⟨h.isAnalyticOn_interior_extendFamily_restrictFamily ho, h.continuous_repr_restrictFamily⟩

/-- **The holomorphy clause of `K_{k+1}` for the one-connection correction** (QED3.tex 31a47c5
l.12542–12543, "Restriction to `𝒞 = 0` gives the one-connection correction", with the requirement
of `K_{k+1}` that the kernels be holomorphic on `R̃_{k+1}`, l.8673–8674; reduction, NOT the source
statement; Divergences NLM1-8.1-M′): the one-connection correction of `E` is `E_k^*` at `𝒞 = 0`
of the pair family reading `E` in the first connection (`chamberSingleScaledCorrection`), so it
is holomorphic on `D₁` when that `E_k^*` is holomorphic on the pairs `(A, 0)`, `A ∈ D₁`
(`isAnalyticOn_chamberScaledCorrection` at that family). -/
theorem isAnalyticOn_chamberSingleScaledCorrection (w : Fin 4 → ℝ) (ρ : ℝ) (L : ℕ) [NeZero L]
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
    {dom₁ : Set (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ)}
    (E : Finset (Fin 3 → ZMod (L * K')) → dom₁ →
      ExteriorAlgebra ℂ (ActivityLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2) ×ₗ
        Fin 2 → ℂ))
    {D₁ : Set (LatticeLink (Fin 3 → ZMod (L * L ^ k * (M * K'))) (Fin 3) → ℂ)}
    (h : IsAnalyticOn ((fun A ↦ (A, 0)) '' D₁)
      (chamberScaledCorrection w ρ L α bE M k K' m q αχ ν' 𝒳 p₀ wW wl τf τc 𝒴 Λp 𝒳' mₖ
        (restrictFamily Set.univ fun X
          (ζ : (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ) ×
            (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ)) ↦
            extendFamily dom₁ E X ζ.1))) :
    IsAnalyticOn D₁
      (chamberSingleScaledCorrection w ρ L α bE M k K' m q αχ ν' 𝒳 p₀ wW wl τf τc 𝒴 Λp 𝒳' mₖ E) :=
  h.comp_prodMk_zero

/-- **The holomorphy and continuity clauses of `K_{k+1}` for the one-connection correction at
the source domain** (QED3.tex 31a47c5 l.12542–12543 with the requirement l.8673–8674 of
`K_{k+1}`, the first and third conditions of `holomorphicActivitySpace` on `R̃_{k+1}`; at every
fermion boundary character `α_χ`; reduction to the holomorphy `h` of `E_k^*` of the
first-connection family on the level-`k+1` connection domain, the conclusion of
`isAnalyticOn_chamberScaledCorrection_connectionDomain` at that family): the restriction of the
one-connection correction to `R̃_{k+1}` (charge `L^{1/2} e`, radius `L M`) is analytic on its
interior and has continuous coefficients (`isAnalyticOn_chamberSingleScaledCorrection`; `(A, 0)`
lies in the connection domain, `zero_mem_differenceDomain_chamber`; `R̃_{k+1}` is open,
`isOpen_splitGaugeDomain`). -/
theorem isAnalyticOn_chamberSingleScaledCorrection_gaugeDomain (w : Fin 4 → ℝ) (ρ : ℝ) (L : ℕ)
    [NeZero L]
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
    {dom₁ : Set (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ)}
    (E : Finset (Fin 3 → ZMod (L * K')) → dom₁ →
      ExteriorAlgebra ℂ (ActivityLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2) ×ₗ
        Fin 2 → ℂ))
    {e ε θ : ℝ} (he : 0 < e) (hθ : 0 ≤ θ)
    {D₁ : Set (LatticeLink (Fin 3 → ZMod (L * L ^ k * (M * K'))) (Fin 3) → ℂ)}
    (hD₁ : D₁ = gaugeDomain (ι := Fin 3) (L * L ^ k) (M * K') M ((L : ℝ) * M) θ
      (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * e) ε 1)
      (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * e) ε 2)
      (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * e) ε 3))
    (h : IsAnalyticOn (connectionDomain (ι := Fin 3) (L * L ^ k) (M * K') M ((L : ℝ) * M) θ
      (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * e) ε 1)
      (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * e) ε 2)
      (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * e) ε 3)
      (((L : ℝ) ^ (1 / 2 : ℝ) * e) ^ (-1 + 2 * ε)) (((L : ℝ) ^ (1 / 2 : ℝ) * e) ^ (-1 + 3 * ε)))
      (chamberScaledCorrection w ρ L α bE M k K' m q αχ ν' 𝒳 p₀ wW wl τf τc 𝒴 Λp 𝒳' mₖ
        (restrictFamily Set.univ fun X
          (ζ : (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ) ×
            (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ)) ↦
            extendFamily dom₁ E X ζ.1))) :
    IsAnalyticOn (interior D₁) (extendFamily D₁ (restrictFamily D₁
      (chamberSingleScaledCorrection w ρ L α bE M k K' m q αχ ν' 𝒳 p₀ wW wl τf τc 𝒴 Λp 𝒳' mₖ E))) ∧
    ∀ X S, Continuous fun A : D₁ ↦ (Pi.basisFun ℂ (ActivityLeg (L * L ^ k * (M * K'))
      (L * L ^ k * M) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2)).ExteriorAlgebra.repr
        (restrictFamily D₁ (chamberSingleScaledCorrection w ρ L α bE M k K' m q αχ ν' 𝒳 p₀ wW wl
          τf τc 𝒴 Λp 𝒳' mₖ E) X A) S := by
  subst hD₁
  have he' : 0 < (L : ℝ) ^ (1 / 2 : ℝ) * e :=
    mul_pos (Real.rpow_pos_of_pos (Nat.cast_pos.2 (NeZero.pos L)) _) he
  have hs := isAnalyticOn_chamberSingleScaledCorrection w ρ L α bE M k K' m q αχ ν' 𝒳 p₀ wW wl
    τf τc 𝒴 Λp 𝒳' mₖ E fun X S ↦ (h X S).mono (by
      rintro _ ⟨A, hA, rfl⟩
      exact ⟨hA, zero_mem_differenceDomain_chamber he'⟩)
  have ho := isOpen_splitGaugeDomain (ι := Fin 3) (n := L * L ^ k) (N := M * K') (M := M)
    (R := (L : ℝ) * M) (t₁ := connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * e) ε 1)
    (t₂ := connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * e) ε 2)
    (t₃ := connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * e) ε 3)
    (u₁ := connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * e) ε 1)
    (u₂ := connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * e) ε 2)
    (u₃ := connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * e) ε 3) hθ
  exact ⟨hs.isAnalyticOn_interior_extendFamily_restrictFamily ho,
    hs.continuous_repr_restrictFamily⟩

/-- **The holomorphy clause of `E_k^*` on `Ball_k^x(4)` from the chain conjunct** (reduction, NOT
the source statement, to the holomorphy conjunct `hchain` of
`exists_chargeCeiling_activityNorm_reblockFamily_chamberFluctuationLogarithm_le_chamber`, at every
fermion boundary character `α_χ`; the source statement is
`exists_chargeCeiling_isAnalyticOn_chamberScaledCorrection_connectionDomain`): for an incoming
family `𝓔` on the level-`k` connection domain `R̃_k × 𝔛_k` that is analytic, even and lattice
covariant at the zero connection (the per-activity premises of the chain; for `𝓔 ∈ K_k^{x,ℂ}`
these are `isAnalyticOn_extendFamily_of_mem_chamberActivitySpace`,
`extendFamily_mem_even_of_mem_chamberActivitySpace`,
`isChamberZeroCovariant_of_mem_chamberActivitySpace`), with `‖𝓔‖_k ≤ 4 e^{1/4-7ε}` and
`|m_k| ≤ 4 e^{3/4-8ε}` (`Ball_k^x(4)`, eq:rg-windows), `E_k^*(m_k, 𝓔)` is holomorphic on the
level-`k+1` connection domain (charge `L^{1/2} e`, radius `L M`). The premises of `hchain` at the
remainder read at `(𝒜' - A_χ, 𝒞')`, the mass term and the incoming mass `m_k + m(𝓔)` are the
ball estimates of `activityNorm_reblockFamily_chamberFluctuationLogarithm_le_of_ball`: the seam
keeps `R̃_k` (`sub_seam_mem_splitGaugeDomain`, `chamber_seam_noWrap`), so the remainder read at
the character has at most the norm `‖R𝓔‖ ≤ 2 ‖𝓔‖ ≤ 12 e^{1/4-7ε}`
(`activityNorm_comp_le_of_mapsTo`, `activityNorm_remainderFamily_le`); `m(𝓔)` is the scalar of
`M(𝓔)` (`exists_massCounterterm_ordinaryGen_eq_smul_one_of_isChamberZeroCovariant`,
`chamberMassExtraction_eq_of_massCounterterm_eq`) with `|m(𝓔)| ≤ K_pol M^{-3} e^{1/2} ‖𝓔‖ ≤
4 e^{3/4-8ε}` when `K_pol e^ε ≤ M³` (`norm_le_of_massCounterterm_eq_smul_one`); the mass term
has `‖y‖ ≤ 32 M³ e^{1/4-8ε}` (`weightedCoeffNorm_localInteraction_zero_le`). The scaling followed
by the seam is `connectionScale_add_seam_mem_splitGaugeDomain_prod`. -/
theorem isAnalyticOn_chamberScaledCorrection_of_chain_ball (w : Fin 4 → ℝ) (ρ : ℝ) (L : ℕ)
    [NeZero L] (α : ℝ)
    {κb : Type*} [Fintype κb] (bE : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L))
    (M : ℕ) [NeZero M] (k K' : ℕ) [NeZero K'] (m q : ℝ) (αχ : Set.powersetCard (Fin 3) 1 → ℝ)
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
    {e ε θ CT κd : ℝ}
    (𝓔 : Finset (Fin 3 → ZMod (L * K')) → connectionDomain (ι := Fin 3) (L ^ k) (L * (M * K')) M
      ((L : ℝ) * M) θ (connectionThreshold e ε 1) (connectionThreshold e ε 2)
      (connectionThreshold e ε 3) (e ^ (-1 + 2 * ε)) (e ^ (-1 + 3 * ε)) →
      ExteriorAlgebra ℂ (ActivityLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2) ×ₗ
        Fin 2 → ℂ))
    (hchain : ∀ (m' : ℂ) (E : Finset (Fin 3 → ZMod (L * K')) →
          (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ) ×
          (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ) →
          ExteriorAlgebra ℂ (FirstLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2)
            (Fin 3 → ZMod (L * (M * K'))) ×ₗ Fin 2 → ℂ))
        (y : Finset (Fin 3 → ZMod (L * K')) →
          ExteriorAlgebra ℂ (FirstLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2)
            (Fin 3 → ZMod (L * (M * K'))) ×ₗ Fin 2 → ℂ)),
        IsAnalyticOn (connectionDomain (ι := Fin 3) (L ^ k) (L * (M * K')) M ((L : ℝ) * M) θ
          (connectionThreshold e ε 1) (connectionThreshold e ε 2) (connectionThreshold e ε 3)
          (e ^ (-1 + 2 * ε)) (e ^ (-1 + 3 * ε))) E →
        activityNorm (legWeight (CT * e ^ (-1 / 4 : ℝ)) (e ^ (-1 / 4 : ℝ)) (e ^ (-1 / 4 + ε))) κd
          (Polymer.size (L * K')) (connectionDomain (ι := Fin 3) (L ^ k) (L * (M * K')) M
            ((L : ℝ) * M) θ (connectionThreshold e ε 1) (connectionThreshold e ε 2)
            (connectionThreshold e ε 3) (e ^ (-1 + 2 * ε)) (e ^ (-1 + 3 * ε))) E ≤
          ENNReal.ofReal (12 * e ^ (1 / 4 - 7 * ε)) →
        (∀ X, weightedCoeffNorm (Pi.basisFun ℂ (FirstLeg (L ^ k * (L * (M * K'))) (L ^ k * M)
            (Fin 2 ⊕ Fin 2) (Fin 3 → ZMod (L * (M * K'))) ×ₗ Fin 2))
          (legWeight (CT * e ^ (-1 / 4 : ℝ)) (e ^ (-1 / 4 : ℝ)) (e ^ (-1 / 4 + ε))) (y X) ≤
            32 * M ^ 3 * e ^ (1 / 4 - 8 * ε)) →
        (∀ X, y X ≠ 0 → ∃ c, X = {c}) →
        (∀ X ζ, E X ζ ∈ CliffordAlgebra.even (0 : QuadraticForm ℂ
          (FirstLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2)
        (Fin 3 → ZMod (L * (M * K'))) ×ₗ Fin 2 → ℂ))) →
        (∀ X, y X ∈ CliffordAlgebra.even (0 : QuadraticForm ℂ
          (FirstLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2)
        (Fin 3 → ZMod (L * (M * K'))) ×ₗ Fin 2 → ℂ))) →
        ‖m'‖ ≤ 8 * e ^ (3 / 4 - 8 * ε) →
        IsAnalyticOn (splitGaugeDomain (L ^ k) (L * (M * K')) M ((L : ℝ) * M) θ
          ((1 - e ^ ε) * connectionThreshold e ε 1) ((1 - e ^ ε) * connectionThreshold e ε 2)
          ((1 - e ^ ε) * connectionThreshold e ε 3) (connectionThreshold e ε 1)
          (connectionThreshold e ε 2) (connectionThreshold e ε 3) ×ˢ
          differenceDomain (L ^ k) (e ^ (-1 + 2 * ε)) (e ^ (-1 + 3 * ε)))
          fun X ζ ↦ chamberFluctuationLogarithm chamberGamma w ρ
            (ZMod.torusCast _) (torusBlockIndex (L ^ k) (L * (M * K'))) m chamberGammaFive τf
            (torusBlockIndex L (M * K')) (expPhaseC q τc) q (1 / (L ^ k : ℕ))
            (blockPenaltyCoeff L k) α (L ^ k) (L : ℝ)⁻¹ (Complex.I • chamberGamma 1)
            (-(Complex.I • chamberGamma 1))
            (blockPenaltyCoeff L k) ((L ^ k : ℕ) * m) ((1 / (L ^ k : ℕ) : ℝ) ^ α) ν'
            m' E y 𝒳 bE p₀ wW wl 𝒴 Λp X ζ)
    (hAn : IsAnalyticOn (connectionDomain (ι := Fin 3) (L ^ k) (L * (M * K')) M ((L : ℝ) * M) θ
      (connectionThreshold e ε 1) (connectionThreshold e ε 2) (connectionThreshold e ε 3)
      (e ^ (-1 + 2 * ε)) (e ^ (-1 + 3 * ε))) (extendFamily _ 𝓔))
    (hEv : ∀ X ζ, extendFamily _ 𝓔 X ζ ∈ CliffordAlgebra.even (0 : QuadraticForm ℂ
      (ActivityLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 → ℂ)))
    (hZc : IsChamberZeroCovariant (L ^ k) (L * (M * K')) M (L * K')
      fun X ↦ extendFamily _ 𝓔 X 0)
    (hn : activityNorm (fun g ↦ activityLegWeight (e ^ (-1 / 4 : ℝ)) (e ^ (-1 / 4 + ε)) (ofLex g).1)
      κd (size (L * K')) Set.univ 𝓔 ≤ ENNReal.ofReal (4 * e ^ (1 / 4 - 7 * ε)))
    (hm : ‖mₖ‖ ≤ 4 * e ^ (3 / 4 - 8 * ε))
    (hL3 : 3 ≤ L) (hM : Odd (L ^ k * M)) (hK' : 13 ≤ K') (he : 0 < e) (hε1 : ε ≤ 1)
    (hθ : 0 ≤ θ) (hc : e ^ ε ≤ 1 - (L : ℝ) ^ (-7 / 8 + ε / 2)) (hκ : decay₀ ≤ κd)
    (hCT : 0 ≤ CT) (hν' : 0 ≤ ν') (hvol : ν' * (48 * (L ^ k * M : ℕ) ^ 3) = M ^ 3)
    (hK : count₀ * e ^ ε ≤ M ^ 3) :
    IsAnalyticOn (connectionDomain (ι := Fin 3) (L * L ^ k) (M * K') M ((L : ℝ) * M) θ
      (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * e) ε 1)
      (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * e) ε 2)
      (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * e) ε 3)
      (((L : ℝ) ^ (1 / 2 : ℝ) * e) ^ (-1 + 2 * ε)) (((L : ℝ) ^ (1 / 2 : ℝ) * e) ^ (-1 + 3 * ε)))
      (chamberScaledCorrection w ρ L α bE M k K' m q αχ ν' 𝒳 p₀ wW wl τf τc 𝒴 Λp 𝒳' mₖ 𝓔) := by
  have he' : ∀ x : ℝ, 0 < e ^ x := fun x ↦ Real.rpow_pos_of_pos he x
  have hM0 : (0 : ℝ) < M := Nat.cast_pos.2 (NeZero.pos M)
  have hCT0 : 0 ≤ CT * e ^ (-1 / 4 : ℝ) := mul_nonneg hCT (he' _).le
  have hNK : L ^ k * M * (L * K') = L ^ k * (L * (M * K')) := by ring
  have hs4 : Fintype.card (Fin 2 ⊕ Fin 2) ≤ 4 := by simp
  have h0 : (0 : (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ)) ∈
      connectionDomain (ι := Fin 3) (L ^ k) (L * (M * K')) M ((L : ℝ) * M) θ
        (connectionThreshold e ε 1) (connectionThreshold e ε 2) (connectionThreshold e ε 3)
        (e ^ (-1 + 2 * ε)) (e ^ (-1 + 3 * ε)) :=
    zero_mem_connectionDomain _ _ (connectionThreshold_pos he 1) (connectionThreshold_pos he 2)
      (connectionThreshold_pos he 3) (he' _) (he' _)
  have hmap : Set.MapsTo (fun ζ : (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) →
      ℂ) × (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ) ↦
      (ζ.1 - fun l ↦ ((CubicalCochain.seam (n := fun _ ↦ L ^ k * (L * (M * K'))) αχ
        (LatticeLink.equivCubicalCell l) : ℝ) : ℂ), ζ.2))
      (connectionDomain (ι := Fin 3) (L ^ k) (L * (M * K')) M ((L : ℝ) * M) θ
        (connectionThreshold e ε 1) (connectionThreshold e ε 2) (connectionThreshold e ε 3)
        (e ^ (-1 + 2 * ε)) (e ^ (-1 + 3 * ε)))
      (connectionDomain (ι := Fin 3) (L ^ k) (L * (M * K')) M ((L : ℝ) * M) θ
        (connectionThreshold e ε 1) (connectionThreshold e ε 2) (connectionThreshold e ε 3)
        (e ^ (-1 + 2 * ε)) (e ^ (-1 + 3 * ε))) := fun ζ hζ ↦
    ⟨sub_seam_mem_splitGaugeDomain hζ.1 (chamber_seam_noWrap hL3 NeZero.one_le hK') αχ, hζ.2⟩
  have hK2 : 2 * (L + 2) ≤ L * K' :=
    (show 2 * (L + 2) ≤ L * 13 by omega).trans (Nat.mul_le_mul_left L hK')
  refine (exists_massCounterterm_ordinaryGen_eq_smul_one_of_isChamberZeroCovariant hM
    (show M * (L * K') = L * (M * K') by ring) hK2 hZc ν').elim fun m₀ hm₀ ↦ ?_
  have hm₀e := chamberMassExtraction_eq_of_massCounterterm_eq ν' 𝓔 hm₀
  have hF := (activityNorm_legWeight_map_extendFamily_le (B₁ := Fin 3 → ZMod (L * (M * K'))) hCT0
    (Real.rpow_nonneg he.le (-1 / 4 : ℝ)) (Real.rpow_nonneg he.le (-1 / 4 + ε)) κd
    (size (L * K')) _ 𝓔).trans hn
  have hB : 0 ≤ 4 * e ^ (1 / 4 - 7 * ε) := mul_nonneg zero_le_four (he' _).le
  have hmx := (norm_le_of_massCounterterm_eq_smul_one hNK he hCT hν' hvol hM0 hκ hB
    (𝒮 := smallPolymers (L * K') L) (fun X hX ↦ (mem_smallPolymers.1 hX).1)
    (polymerLiftSign (L ^ k * M) (L * K')) (norm_polymerLiftSign _ _) h0 hF 0 (hm₀ 0)).trans
    (mul_div_le_mul_div_of_mul_rpow_le he hM0 hB hK)
  rw [mul_div_assoc, div_self (he' _).ne', mul_one] at hmx
  have hm' : ‖mₖ + m₀‖ ≤ 8 * e ^ (3 / 4 - 8 * ε) :=
    (norm_add_le _ _).trans (by linarith only [hm, hmx])
  subst hm₀e
  have hνpos : 0 < ν' := lt_of_le_of_ne hν' fun h ↦ by
    rw [← h, zero_mul] at hvol
    exact (pow_pos hM0 3).ne hvol
  have hne : ∀ X ∈ smallPolymers (L * K') L, (sitesOver
      (fun x : ChamberSite (L ^ k * (L * (M * K'))) ↦ cubeIndex (L ^ k * M) (L * K') x.1)
      X).Nonempty := fun X hX ↦
    Finset.card_pos.1 (Nat.pos_of_ne_zero fun hc ↦ by
      have hv := le_polymerVolume_cubeIndex hNK hν' hvol
        (let ⟨x⟩ := (mem_smallPolymers.1 hX).1.nonempty; ⟨x.1, x.2⟩)
      rw [polymerVolume, hc, Nat.cast_zero, mul_zero] at hv
      exact absurd hv (not_le.2 (pow_pos hM0 3)))
  have hlw : 0 ≤ legWeight (N := L ^ k * (L * (M * K'))) (sc := L ^ k * M) (s := Fin 2 ⊕ Fin 2)
      (B₁ := Fin 3 → ZMod (L * (M * K'))) (CT * e ^ (-1 / 4 : ℝ)) (e ^ (-1 / 4 : ℝ))
      (e ^ (-1 / 4 + ε)) :=
    legWeight_nonneg hCT0 (he' _).le (he' _).le
  have hR := activityNorm_remainderFamily_le (ordinaryGen_injective 0) (ordinaryGen_injective 1)
    ordinaryGen_one_ne_zero hlw (h := e ^ (-1 / 4 : ℝ)) (fun _ ↦ rfl) (fun _ ↦ rfl) hνpos
    (polymerLiftSign (L ^ k * M) (L * K')) (norm_polymerLiftSign _ _) hne (κ := κd)
    (size (L * K')) h0 (fun X ζ ↦ map (Function.ExtendByZero.linearMap ℂ ℂ (lexMap (Sum.inr :
      ActivityLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2) →
        FirstLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2)
          (Fin 3 → ZMod (L * (M * K')))))) (extendFamily _ 𝓔 X ζ))
  have h2 : (2 : ENNReal) * ENNReal.ofReal (4 * e ^ (1 / 4 - 7 * ε)) =
      ENNReal.ofReal (2 * (4 * e ^ (1 / 4 - 7 * ε))) := by
    rw [ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat]
  have h12 : 2 * (4 * e ^ (1 / 4 - 7 * ε)) ≤ 12 * e ^ (1 / 4 - 7 * ε) := by
    linarith only [he' (1 / 4 - 7 * ε)]
  exact isAnalyticOn_chamberScaledCorrection_of_chain w ρ L α bE M k K' m q αχ ν' 𝒳 p₀ wW wl τf τc
    𝒴 Λp 𝒳' mₖ 𝓔 rfl rfl rfl hchain
    (fun X S ↦ ((isAnalyticOn_remainderFamily (hAn.map _)).comp_sub_fst _ X S).mono
      fun ζ hζ ↦ hmap hζ)
    ((activityNorm_comp_le_of_mapsTo hmap _).trans (hR.trans ((mul_le_mul_right hF 2).trans
      (h2.trans_le (ENNReal.ofReal_le_ofReal h12)))))
    (fun X ↦ (weightedCoeffNorm_localInteraction_zero_le (B₁ := Fin 3 → ZMod (L * (M * K')))
      hNK he hCT hν' hvol hs4 zero_le_four
      (show ‖mₖ + chamberMassExtraction L k M K' ν' 𝓔‖ ≤ 4 * (2 * e ^ (3 / 4 - 8 * ε)) by
        linarith only [hm']) X).trans_eq (by ring))
    (fun X hX ↦ exists_eq_singleton_of_localInteraction_zero_ne_zero _ _ _ _ _ X hX)
    (fun X ζ ↦ remainderFamily_mem_even _ _ _ _ _ _ _ (fun X ζ ↦ map_mem_even _ (hEv X ζ)) X _)
    (fun X ↦ localInteraction_mem_even (fun _ ↦ Subalgebra.zero_mem _) _ X) hm'
    fun ζ hζ ↦ connectionScale_add_seam_mem_splitGaugeDomain_prod hL3 hK' he hε1 hθ hc αχ hζ

/-- **The holomorphy clause of [NL1, prop:rgnl-scaled-correction]** (QED3.tex 31a47c5
l.12524–12530: for `(m, 𝓔) ∈ Ball_k^x(4)`, `E_k^*(m, 𝓔) ∈ K_{k+1}^{x,ℂ}`, whose requirement
l.8612–8613 is that the kernels be holomorphic on `R̃_{k+1} × 𝔛_{k+1}`, here the holomorphy and
continuity conditions of `holomorphicActivitySpace`; argument l.12579, "the scaled-domain
inclusion gives analytic kernels"), at every fermion boundary character `α_χ`, in particular the
source's antiperiodic `α_χ = π / e` (QED3.tex 31a47c5 l.948–949), at the constants and on the
ranges of `exists_chargeCeiling_activityNorm_reblockFamily_chamberFluctuationLogarithm_le_chamber`
(`M = L^j` large, `e ≤ ē`, `k ≥ 1`; the case `k = 0` is owed, Divergences NLM1-8.1-M′): for
`𝓔 ∈ K_k^{x,ℂ}` with `‖𝓔‖_k^x ≤ 4 e^{1/4-7ε}` and `|m_k| ≤ 4 e^{3/4-8ε}`, the restriction of
`E_k^*(m_k, 𝓔)` to the level-`k+1` connection domain (charge `L^{1/2} e`, radius `L M`) is
analytic on its interior and has continuous coefficients. Proof: the holomorphy conjunct of that
chain (its second conjunct, `H.2.1`) at the premises of
`isAnalyticOn_chamberScaledCorrection_of_chain_ball`; the ceiling is lowered so that
`e^ε ≤ 1 - L^{-7/8+ε/2}` (the scaled-domain inclusion) and `K_pol e^ε ≤ 1 ≤ M³` (the mass bound).
No premise on the local terms remains. -/
theorem exists_chargeCeiling_isAnalyticOn_chamberScaledCorrection_connectionDomain
    (w : Fin 4 → ℝ) (ρ : ℝ)
    (hw : ∀ r, ∑ i, w i • bondDirection r i = 0) (hρ : 0 < ρ) (hw0 : ∀ i, 0 < w i)
    (hw3 : |w (Fin.last (2 + 1))| ≤ 6) (hρ1 : |ρ| ≤ 1) (L : ℕ) [NeZero L] (hL : Odd L)
    (hL8 : 4 ^ 8 ≤ L) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1)
    {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ < 1) {κb : Type*} [Fintype κb]
    (bE : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L)) :
    ∃ ϑ : ℝ, 0 < ϑ ∧ ∃ C : ℝ, 0 ≤ C ∧ ∃ CV : ℝ, 0 ≤ CV ∧ ∃ CC : ℝ, 0 ≤ CC ∧
      ∃ CP γP : ℝ, 4 * Real.exp 2 ≤ CP ∧ 0 < γP ∧ γP ≤ 1 ∧
      ∃ κd : ℝ, 7 * decay₀ + 7 ≤ κd ∧ κd ≤ L * (κd - 6 * decay₀ - 4) - 1 ∧
      ∀ᶠ M in Filter.map (L ^ ·) atTop, ∀ [NeZero M] (ε : ℝ), 0 < ε → ε ≤ 1 / 200 →
      ∃ ē : ℝ, 0 < ē ∧ ∀ e : ℝ, 0 < e → e ≤ ē →
      ∀ {k K' : ℕ} [NeZero K']
          (m : ℝ)
          (q : ℝ)
          [LinearOrder (FirstLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2) (Fin 3 → ZMod
            (L * (M * K'))))]
          [LinearOrder (ActivityLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2))]
          [LinearOrder (ActivityLeg (L * L ^ k * (M * K')) (L * L ^ k * M) (Fin 2 ⊕ Fin 2))]
          [LinearOrder ((Fin 3 → ZMod (L * (M * K'))) × (Fin 2 ⊕ Fin 2))]
          (ν' : ℝ) (𝒳 : Finset (Finset (Fin 3 → ZMod (L * K')))) (p₀ : ℝ) [Fact (0 < p₀)]
          (wW : ℝ)
          (wl : FirstLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2) (Fin 3 → ZMod (L * (M
            * K'))) ×ₗ Fin 2 → ℝ)
          [Fact (∀ j, 0 < wl j)]
          [Fact (∀ g, 0 < Sum.elim (fun _ ↦ wW) wl
            (ofLex g : (((Fin 3 → ZMod (L * (M * K'))) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2) ⊕ _))],
      1 ≤ wW →
      13 ≤ K' →
      1 ≤ k →
      ∀ (τf : (CubicalCell (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) 1 → ℂ) →ₗ[ℂ]
          ((Fin 3 → ZMod (L ^ k * (L * (M * K')))) × SignedPerm (Fin 3) → ℂ))
        (τc : (CubicalCell (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) 1 → ℂ) →ₗ[ℂ]
          ((Fin 3 → ZMod (L * (M * K'))) → ℂ)) (Λc : ℝ),
      (∀ A v, nestedPhaseMap (ZMod.torusCast _) L (k + 1) ZMod.torusLift A v =
        τf A v + τc A (torusBlockIndex (L ^ k) (L * (M * K')) v.1)) →
      (∀ (A : CubicalCell (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) 1 → ℝ) j,
        (τc (fun l ↦ (A l : ℂ)) j).im = 0) →
      (∀ (A : CubicalCell (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) 1 → ℂ) j (ε' : ℝ),
        (∀ c, ‖A c‖ ≤ ε') → ‖τc A j‖ ≤ Λc * ε') →
      2 * Λc ≤ 3 * (L * (L ^ k : ℕ)) →
      ∀ {𝒴 : Finset (Finset (Fin 3 → ZMod (L * K')))},
      (∀ Y ∈ 𝒴, ((cubeWallGraph (Fin 3) (ZMod (L * K'))).induce
        (Y : Set (Fin 3 → ZMod (L * K')))).Connected) →
      0 ≤ m →
      m ≤ 1 / (L ^ k : ℕ) →
      ∀ {θ₀ θ₁ : ℝ},
      ∀ {CT : ℝ},
      |q| = e →
      θ₀ * (L ^ k : ℕ) = e ^ (-3 / 4 + ε) →
      θ₁ * (L ^ k : ℕ) = e ^ (-3 / 4 + ε) + e ^ (-1 + 2 * ε) + e ^ (-3 / 4 + 4 * ε) / 4 →
      (∀ X ∈ 𝒳, X.Nonempty ∧
        ((SimpleGraph.cubeWallGraph (Fin 3) (ZMod (L * K'))).induce (X : Set (Fin 3 → ZMod (L *
        K')))).Connected) →
      wW ≤ 7 →
      wl = legWeight (CT * e ^ (-1 / 4 : ℝ) / 4) (e ^ (-1 / 4 : ℝ) / 4) (e ^ (-1 / 4 + ε) / 4) →
      0 ≤ ν' →
      ν' * (48 * (L ^ k * M : ℕ) ^ 3) = M ^ 3 →
      reconstructionRowConstant L (1 - (L : ℝ)⁻¹) = CT →
      ∀ {Λp : Finset (Finset (Fin 3 → ZMod (L * K')))},
      (∀ Y, Y ∈ Λp ↔ ((cubeWallGraph (Fin 3) (ZMod (L * K'))).induce
        (Y : Set (Fin 3 → ZMod (L * K')))).Connected) →
      ∀ {𝒳' : Finset (Finset (Fin 3 → ZMod (L * K')))},
      (∀ X ∈ 𝒳', ((cubeWallGraph (Fin 3) (ZMod (L * K'))).induce
        (X : Set (Fin 3 → ZMod (L * K')))).Connected) →
      p₀ ≤ e ^ (-ε / 4) →
      ∀ (αχ : Set.powersetCard (Fin 3) 1 → ℝ) (mₖ : ℂ)
        (𝓔 : Finset (Fin 3 → ZMod (L * K')) → connectionDomain (ι := Fin 3) (L ^ k)
          (L * (M * K')) M ((L : ℝ) * M) θ (connectionThreshold e ε 1)
          (connectionThreshold e ε 2) (connectionThreshold e ε 3) (e ^ (-1 + 2 * ε))
          (e ^ (-1 + 3 * ε)) → ExteriorAlgebra ℂ
          (ActivityLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 → ℂ)),
        𝓔 ∈ chamberActivitySpace (L ^ k) (L * (M * K')) M (L * K') e ε θ κd ((L : ℝ) * M) →
        activityNorm (fun g ↦ activityLegWeight (e ^ (-1 / 4 : ℝ)) (e ^ (-1 / 4 + ε)) (ofLex g).1)
          κd (size (L * K')) Set.univ 𝓔 ≤ ENNReal.ofReal (4 * e ^ (1 / 4 - 7 * ε)) →
        ‖mₖ‖ ≤ 4 * e ^ (3 / 4 - 8 * ε) →
        ∀ {dom' : Set ((LatticeLink (Fin 3 → ZMod (L * L ^ k * (M * K'))) (Fin 3) → ℂ) ×
          (LatticeLink (Fin 3 → ZMod (L * L ^ k * (M * K'))) (Fin 3) → ℂ))},
        dom' = connectionDomain (ι := Fin 3) (L * L ^ k) (M * K') M ((L : ℝ) * M) θ
          (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * e) ε 1)
          (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * e) ε 2)
          (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * e) ε 3)
          (((L : ℝ) ^ (1 / 2 : ℝ) * e) ^ (-1 + 2 * ε))
          (((L : ℝ) ^ (1 / 2 : ℝ) * e) ^ (-1 + 3 * ε)) →
        IsAnalyticOn (interior dom') (extendFamily dom' (restrictFamily dom'
          (chamberScaledCorrection w ρ L α bE M k K' m q αχ ν' 𝒳 p₀ wW wl τf τc 𝒴 Λp 𝒳' mₖ
            𝓔))) ∧
        ∀ X S, Continuous fun ζ : dom' ↦ (Pi.basisFun ℂ (ActivityLeg (L * L ^ k * (M * K'))
          (L * L ^ k * M) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2)).ExteriorAlgebra.repr
            (restrictFamily dom' (chamberScaledCorrection w ρ L α bE M k K' m q αχ ν' 𝒳 p₀ wW wl
              τf τc 𝒴 Λp 𝒳' mₖ 𝓔) X ζ) S := by
  have hL1 : 1 < L := lt_of_lt_of_le (by norm_num) hL8
  have hL1' : (1 : ℝ) < L := Nat.one_lt_cast.2 hL1
  have hL3 : 3 ≤ L := le_trans (by norm_num) hL8
  have hb₀ : 0 < 1 - (L : ℝ)⁻¹ := sub_pos.2 (inv_lt_one_of_one_lt₀ hL1')
  obtain ⟨ϑ, hϑ, C, hC, CV, hCV, CC, hCC, CP, γP, hCP, hγP, hγP1, κd, hκ, hLκ, hev⟩ :=
    exists_chargeCeiling_activityNorm_reblockFamily_chamberFluctuationLogarithm_le_chamber w ρ hw
      hρ hw0 hw3 hρ1 L hL hL8 hα0 hα1 hθ0 hθ1 bE
  have hpow : ∀ᶠ M in Filter.map (L ^ ·) atTop, ∃ i, M = L ^ (i + 1) :=
    Filter.eventually_map.2 ((Filter.eventually_ge_atTop 1).mono fun j hj ↦
      ⟨j - 1, by rw [Nat.sub_add_cancel hj]⟩)
  refine ⟨ϑ, hϑ, C, hC, CV, hCV, CC, hCC, CP, γP, hCP, hγP, hγP1, κd, hκ, hLκ,
    (hev.and hpow).mono fun M hM ↦ ?_⟩
  obtain ⟨hM, i, rfl⟩ := hM
  intro _ ε hε hε'
  refine (hM ε hε hε').elim fun ē hēē ↦ ?_
  have hc0 : 0 < 1 - (L : ℝ) ^ (-7 / 8 + ε / 2) :=
    sub_pos.2 (Real.rpow_lt_one_of_one_lt_of_neg hL1' (by linarith))
  refine (exists_pos_forall_le_of_eventually_nhdsGT ((eventually_mul_rpow_le 1 hc0 hε).and
    (eventually_mul_rpow_le count₀ one_pos hε))).elim fun ē₂ hē₂ ↦ ?_
  refine ⟨min ē ē₂, lt_min hēē.1 hē₂.1, fun e he heē₀ ↦ ?_⟩
  have hē₂e := hē₂.2 e he (heē₀.trans (min_le_right _ _))
  have hc : e ^ ε ≤ 1 - (L : ℝ) ^ (-7 / 8 + ε / 2) := (one_mul (e ^ ε)).symm.le.trans hē₂e.1
  have hK : count₀ * e ^ ε ≤ ((L ^ (i + 1) : ℕ) : ℝ) ^ 3 :=
    hē₂e.2.trans (one_le_pow₀ (Nat.one_le_cast.2 (Nat.one_le_pow _ _ (by omega))))
  intro k K' _ m q _ _ _ _ ν' 𝒳 p₀ _ wW wl _ _ hwW hK' hk τf τc Λc hfr hτcr hτcb hΛcL 𝒴 h𝒴
    hm0 hm1 θ₀ θ₁ CT hq hθ₀ hθ₁ h𝒳 hwW7 hwl hν' hν'M hCT Λp hΛp 𝒳' h𝒳' hp₀ αχ mₖ 𝓔 h𝓔 hn hm
    dom' hdom'
  have H := hēē.2 e he (heē₀.trans (min_le_left _ _)) m q ν' 𝒳 p₀ wW wl hwW hK' hk τf τc Λc hfr
    hτcr hτcb hΛcL h𝒴 hm0 hm1 hq hθ₀ hθ₁ h𝒳 hwW7 hwl hν' hν'M hCT hΛp h𝒳' hp₀
  have hs := isAnalyticOn_chamberScaledCorrection_of_chain_ball w ρ L α bE (L ^ (i + 1)) k K' m q
    αχ ν' 𝒳 p₀ wW wl τf τc 𝒴 Λp 𝒳' mₖ 𝓔 H.2.1
    (isAnalyticOn_extendFamily_of_mem_chamberActivitySpace hθ0 h𝓔)
    (extendFamily_mem_even_of_mem_chamberActivitySpace h𝓔)
    (isChamberZeroCovariant_of_mem_chamberActivitySpace he h𝓔) hn hm hL3 (hL.pow.mul hL.pow) hK'
    he (by linarith) hθ0 hc (by linarith only [hκ, decay₀_nonneg])
    (hCT ▸ (reconstructionRowConstant_pos L hb₀).le) hν' hν'M hK
  have ho : IsOpen dom' := by
    rw [hdom']
    exact isOpen_connectionDomain hθ0
  rw [← hdom'] at hs
  exact ⟨hs.isAnalyticOn_interior_extendFamily_restrictFamily ho, hs.continuous_repr_restrictFamily⟩

/-- **The holomorphy clause of the one-connection correction** ([NL1,
prop:rgnl-scaled-correction], QED3.tex 31a47c5 l.12542–12543, "Restriction to `𝒞 = 0` gives the
one-connection correction formed from `(m, 𝓔|₀)`", with the requirement of `K_{k+1}` that the
kernels be holomorphic on `R̃_{k+1}`, l.8673–8674, here the holomorphy and continuity conditions
of `holomorphicActivitySpace`), at every fermion boundary character `α_χ` (the source's
`α_χ = π / e` included), at the constants and ranges of
`exists_chargeCeiling_activityNorm_reblockFamily_chamberFluctuationLogarithm_le_chamber`
(`k ≥ 1`; `k = 0` is owed, Divergences NLM1-8.1-M′): for `E ∈ K_k^ℂ`
(`chamberSingleActivitySpace`) with `‖E‖_k ≤ 4 e^{1/4-7ε}` and `|m_k| ≤ 4 e^{3/4-8ε}`
(`Ball_k(4)`), the restriction of the one-connection correction to `R̃_{k+1}` (charge `L^{1/2} e`,
radius `L M`) is analytic on its interior and has continuous coefficients. Proof: the first-
connection lift `(𝒜, 𝒞) ↦ E(𝒜)` on `R̃_k × 𝔛_k` has the per-activity premises of
`isAnalyticOn_chamberScaledCorrection_of_chain_ball`
(`restrictFamily_extendFamily_fst_premises_of_mem_chamberSingleActivitySpace`) and at most the norm
of `E` (`activityNorm_restrictFamily_extendFamily_fst_le`); its `E_k^*` is holomorphic on the
level-`k+1` connection domain, which contains `(A, 0)` for `A ∈ R̃_{k+1}`
(`zero_mem_differenceDomain_chamber`), and agrees there with the one-connection correction
(`chamberScaledCorrection_congr_zero`; `IsAnalyticOn.comp_prodMk_zero`). -/
theorem exists_chargeCeiling_isAnalyticOn_chamberSingleScaledCorrection_gaugeDomain
    (w : Fin 4 → ℝ) (ρ : ℝ)
    (hw : ∀ r, ∑ i, w i • bondDirection r i = 0) (hρ : 0 < ρ) (hw0 : ∀ i, 0 < w i)
    (hw3 : |w (Fin.last (2 + 1))| ≤ 6) (hρ1 : |ρ| ≤ 1) (L : ℕ) [NeZero L] (hL : Odd L)
    (hL8 : 4 ^ 8 ≤ L) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1)
    {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ < 1) {κb : Type*} [Fintype κb]
    (bE : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L)) :
    ∃ ϑ : ℝ, 0 < ϑ ∧ ∃ C : ℝ, 0 ≤ C ∧ ∃ CV : ℝ, 0 ≤ CV ∧ ∃ CC : ℝ, 0 ≤ CC ∧
      ∃ CP γP : ℝ, 4 * Real.exp 2 ≤ CP ∧ 0 < γP ∧ γP ≤ 1 ∧
      ∃ κd : ℝ, 7 * decay₀ + 7 ≤ κd ∧ κd ≤ L * (κd - 6 * decay₀ - 4) - 1 ∧
      ∀ᶠ M in Filter.map (L ^ ·) atTop, ∀ [NeZero M] (ε : ℝ), 0 < ε → ε ≤ 1 / 200 →
      ∃ ē : ℝ, 0 < ē ∧ ∀ e : ℝ, 0 < e → e ≤ ē →
      ∀ {k K' : ℕ} [NeZero K']
          (m : ℝ)
          (q : ℝ)
          [LinearOrder (FirstLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2) (Fin 3 → ZMod
            (L * (M * K'))))]
          [LinearOrder (ActivityLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2))]
          [LinearOrder (ActivityLeg (L * L ^ k * (M * K')) (L * L ^ k * M) (Fin 2 ⊕ Fin 2))]
          [LinearOrder ((Fin 3 → ZMod (L * (M * K'))) × (Fin 2 ⊕ Fin 2))]
          (ν' : ℝ) (𝒳 : Finset (Finset (Fin 3 → ZMod (L * K')))) (p₀ : ℝ) [Fact (0 < p₀)]
          (wW : ℝ)
          (wl : FirstLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2) (Fin 3 → ZMod (L * (M
            * K'))) ×ₗ Fin 2 → ℝ)
          [Fact (∀ j, 0 < wl j)]
          [Fact (∀ g, 0 < Sum.elim (fun _ ↦ wW) wl
            (ofLex g : (((Fin 3 → ZMod (L * (M * K'))) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2) ⊕ _))],
      1 ≤ wW →
      13 ≤ K' →
      1 ≤ k →
      ∀ (τf : (CubicalCell (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) 1 → ℂ) →ₗ[ℂ]
          ((Fin 3 → ZMod (L ^ k * (L * (M * K')))) × SignedPerm (Fin 3) → ℂ))
        (τc : (CubicalCell (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) 1 → ℂ) →ₗ[ℂ]
          ((Fin 3 → ZMod (L * (M * K'))) → ℂ)) (Λc : ℝ),
      (∀ A v, nestedPhaseMap (ZMod.torusCast _) L (k + 1) ZMod.torusLift A v =
        τf A v + τc A (torusBlockIndex (L ^ k) (L * (M * K')) v.1)) →
      (∀ (A : CubicalCell (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) 1 → ℝ) j,
        (τc (fun l ↦ (A l : ℂ)) j).im = 0) →
      (∀ (A : CubicalCell (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) 1 → ℂ) j (ε' : ℝ),
        (∀ c, ‖A c‖ ≤ ε') → ‖τc A j‖ ≤ Λc * ε') →
      2 * Λc ≤ 3 * (L * (L ^ k : ℕ)) →
      ∀ {𝒴 : Finset (Finset (Fin 3 → ZMod (L * K')))},
      (∀ Y ∈ 𝒴, ((cubeWallGraph (Fin 3) (ZMod (L * K'))).induce
        (Y : Set (Fin 3 → ZMod (L * K')))).Connected) →
      0 ≤ m →
      m ≤ 1 / (L ^ k : ℕ) →
      ∀ {θ₀ θ₁ : ℝ},
      ∀ {CT : ℝ},
      |q| = e →
      θ₀ * (L ^ k : ℕ) = e ^ (-3 / 4 + ε) →
      θ₁ * (L ^ k : ℕ) = e ^ (-3 / 4 + ε) + e ^ (-1 + 2 * ε) + e ^ (-3 / 4 + 4 * ε) / 4 →
      (∀ X ∈ 𝒳, X.Nonempty ∧
        ((SimpleGraph.cubeWallGraph (Fin 3) (ZMod (L * K'))).induce (X : Set (Fin 3 → ZMod (L *
        K')))).Connected) →
      wW ≤ 7 →
      wl = legWeight (CT * e ^ (-1 / 4 : ℝ) / 4) (e ^ (-1 / 4 : ℝ) / 4) (e ^ (-1 / 4 + ε) / 4) →
      0 ≤ ν' →
      ν' * (48 * (L ^ k * M : ℕ) ^ 3) = M ^ 3 →
      reconstructionRowConstant L (1 - (L : ℝ)⁻¹) = CT →
      ∀ {Λp : Finset (Finset (Fin 3 → ZMod (L * K')))},
      (∀ Y, Y ∈ Λp ↔ ((cubeWallGraph (Fin 3) (ZMod (L * K'))).induce
        (Y : Set (Fin 3 → ZMod (L * K')))).Connected) →
      ∀ {𝒳' : Finset (Finset (Fin 3 → ZMod (L * K')))},
      (∀ X ∈ 𝒳', ((cubeWallGraph (Fin 3) (ZMod (L * K'))).induce
        (X : Set (Fin 3 → ZMod (L * K')))).Connected) →
      p₀ ≤ e ^ (-ε / 4) →
      ∀ (αχ : Set.powersetCard (Fin 3) 1 → ℝ) (mₖ : ℂ)
        (E : Finset (Fin 3 → ZMod (L * K')) → gaugeDomain (ι := Fin 3) (L ^ k)
          (L * (M * K')) M ((L : ℝ) * M) θ (connectionThreshold e ε 1) (connectionThreshold e ε 2)
          (connectionThreshold e ε 3) → ExteriorAlgebra ℂ
          (ActivityLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 → ℂ)),
        E ∈ chamberSingleActivitySpace (L ^ k) (L * (M * K')) M (L * K') e ε θ κd ((L : ℝ) * M) →
        activityNorm (fun g ↦ activityLegWeight (e ^ (-1 / 4 : ℝ)) (e ^ (-1 / 4 + ε)) (ofLex g).1)
          κd (size (L * K')) Set.univ E ≤ ENNReal.ofReal (4 * e ^ (1 / 4 - 7 * ε)) →
        ‖mₖ‖ ≤ 4 * e ^ (3 / 4 - 8 * ε) →
        ∀ {D₁ : Set (LatticeLink (Fin 3 → ZMod (L * L ^ k * (M * K'))) (Fin 3) → ℂ)},
        D₁ = gaugeDomain (ι := Fin 3) (L * L ^ k) (M * K') M ((L : ℝ) * M) θ
          (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * e) ε 1)
          (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * e) ε 2)
          (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * e) ε 3) →
        IsAnalyticOn (interior D₁) (extendFamily D₁ (restrictFamily D₁
          (chamberSingleScaledCorrection w ρ L α bE M k K' m q αχ ν' 𝒳 p₀ wW wl τf τc 𝒴 Λp 𝒳' mₖ
            E))) ∧
        ∀ X S, Continuous fun A : D₁ ↦ (Pi.basisFun ℂ (ActivityLeg (L * L ^ k * (M * K'))
          (L * L ^ k * M) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2)).ExteriorAlgebra.repr
            (restrictFamily D₁ (chamberSingleScaledCorrection w ρ L α bE M k K' m q αχ ν' 𝒳 p₀ wW
              wl τf τc 𝒴 Λp 𝒳' mₖ E) X A) S := by
  have hL1 : 1 < L := lt_of_lt_of_le (by norm_num) hL8
  have hL1' : (1 : ℝ) < L := Nat.one_lt_cast.2 hL1
  have hL3 : 3 ≤ L := le_trans (by norm_num) hL8
  have hb₀ : 0 < 1 - (L : ℝ)⁻¹ := sub_pos.2 (inv_lt_one_of_one_lt₀ hL1')
  obtain ⟨ϑ, hϑ, C, hC, CV, hCV, CC, hCC, CP, γP, hCP, hγP, hγP1, κd, hκ, hLκ, hev⟩ :=
    exists_chargeCeiling_activityNorm_reblockFamily_chamberFluctuationLogarithm_le_chamber w ρ hw
      hρ hw0 hw3 hρ1 L hL hL8 hα0 hα1 hθ0 hθ1 bE
  have hpow : ∀ᶠ M in Filter.map (L ^ ·) atTop, ∃ i, M = L ^ (i + 1) :=
    Filter.eventually_map.2 ((Filter.eventually_ge_atTop 1).mono fun j hj ↦
      ⟨j - 1, by rw [Nat.sub_add_cancel hj]⟩)
  refine ⟨ϑ, hϑ, C, hC, CV, hCV, CC, hCC, CP, γP, hCP, hγP, hγP1, κd, hκ, hLκ,
    (hev.and hpow).mono fun M hM ↦ ?_⟩
  obtain ⟨hM, i, rfl⟩ := hM
  intro _ ε hε hε'
  refine (hM ε hε hε').elim fun ē hēē ↦ ?_
  have hc0 : 0 < 1 - (L : ℝ) ^ (-7 / 8 + ε / 2) :=
    sub_pos.2 (Real.rpow_lt_one_of_one_lt_of_neg hL1' (by linarith))
  refine (exists_pos_forall_le_of_eventually_nhdsGT ((eventually_mul_rpow_le 1 hc0 hε).and
    (eventually_mul_rpow_le count₀ one_pos hε))).elim fun ē₂ hē₂ ↦ ?_
  refine ⟨min ē ē₂, lt_min hēē.1 hē₂.1, fun e he heē₀ ↦ ?_⟩
  have hē₂e := hē₂.2 e he (heē₀.trans (min_le_right _ _))
  have hc : e ^ ε ≤ 1 - (L : ℝ) ^ (-7 / 8 + ε / 2) := (one_mul (e ^ ε)).symm.le.trans hē₂e.1
  have hK : count₀ * e ^ ε ≤ ((L ^ (i + 1) : ℕ) : ℝ) ^ 3 :=
    hē₂e.2.trans (one_le_pow₀ (Nat.one_le_cast.2 (Nat.one_le_pow _ _ (by omega))))
  intro k K' _ m q _ _ _ _ ν' 𝒳 p₀ _ wW wl _ _ hwW hK' hk τf τc Λc hfr hτcr hτcb hΛcL 𝒴 h𝒴
    hm0 hm1 θ₀ θ₁ CT hq hθ₀ hθ₁ h𝒳 hwW7 hwl hν' hν'M hCT Λp hΛp 𝒳' h𝒳' hp₀ αχ mₖ E hE hn hm
    D₁ hD₁
  have H := hēē.2 e he (heē₀.trans (min_le_left _ _)) m q ν' 𝒳 p₀ wW wl hwW hK' hk τf τc Λc hfr
    hτcr hτcb hΛcL h𝒴 hm0 hm1 hq hθ₀ hθ₁ h𝒳 hwW7 hwl hν' hν'M hCT hΛp h𝒳' hp₀
  have hP := restrictFamily_extendFamily_fst_premises_of_mem_chamberSingleActivitySpace he hθ0 hE
  have hs := isAnalyticOn_chamberScaledCorrection_of_chain_ball w ρ L α bE (L ^ (i + 1)) k K' m q
    αχ ν' 𝒳 p₀ wW wl τf τc 𝒴 Λp 𝒳' mₖ _ H.2.1 hP.1 hP.2.1 hP.2.2
    ((activityNorm_restrictFamily_extendFamily_fst_le E).trans hn) hm hL3 (hL.pow.mul hL.pow) hK'
    he (by linarith) hθ0 hc (by linarith only [hκ, decay₀_nonneg])
    (hCT ▸ (reconstructionRowConstant_pos L hb₀).le) hν' hν'M hK
  have he' : 0 < (L : ℝ) ^ (1 / 2 : ℝ) * e :=
    mul_pos (Real.rpow_pos_of_pos (Nat.cast_pos.2 (NeZero.pos L)) _) he
  have hsingle : chamberSingleScaledCorrection w ρ L α bE (L ^ (i + 1)) k K' m q αχ ν' 𝒳 p₀ wW wl
      τf τc 𝒴 Λp 𝒳' mₖ E = fun Y A ↦ chamberScaledCorrection w ρ L α bE (L ^ (i + 1)) k K' m q αχ
        ν' 𝒳 p₀ wW wl τf τc 𝒴 Λp 𝒳' mₖ
        (restrictFamily (connectionDomain (ι := Fin 3) (L ^ k) (L * (L ^ (i + 1) * K'))
          (L ^ (i + 1)) ((L : ℝ) * (L ^ (i + 1) : ℕ)) θ (connectionThreshold e ε 1)
          (connectionThreshold e ε 2) (connectionThreshold e ε 3) (e ^ (-1 + 2 * ε))
          (e ^ (-1 + 3 * ε))) fun X
          (ζ : (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (L ^ (i + 1) * K')))) (Fin 3) → ℂ) ×
            (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (L ^ (i + 1) * K')))) (Fin 3) → ℂ)) ↦
          extendFamily _ E X ζ.1) Y (A, 0) := funext fun Y ↦ funext fun A ↦
    chamberScaledCorrection_congr_zero w ρ L α bE (L ^ (i + 1)) k K' m q αχ ν' 𝒳 p₀ wW wl τf τc
      𝒴 Λp 𝒳' mₖ _ _ (fun X A ↦ by
        rw [extendFamily_apply_of_mem _ (Set.mem_univ _)]
        by_cases hA : A ∈ gaugeDomain (ι := Fin 3) (L ^ k) (L * (L ^ (i + 1) * K')) (L ^ (i + 1))
            ((L : ℝ) * (L ^ (i + 1) : ℕ)) θ (connectionThreshold e ε 1) (connectionThreshold e ε 2)
            (connectionThreshold e ε 3)
        · rw [extendFamily_apply_of_mem _ (show (A, 0) ∈ connectionDomain (ι := Fin 3) (L ^ k)
            (L * (L ^ (i + 1) * K')) (L ^ (i + 1)) ((L : ℝ) * (L ^ (i + 1) : ℕ)) θ
            (connectionThreshold e ε 1) (connectionThreshold e ε 2) (connectionThreshold e ε 3)
            (e ^ (-1 + 2 * ε)) (e ^ (-1 + 3 * ε)) from ⟨hA, zero_mem_differenceDomain_chamber he⟩)]
          rfl
        · rw [extendFamily_apply_of_notMem _ (show (A, 0) ∉ connectionDomain (ι := Fin 3) (L ^ k)
            (L * (L ^ (i + 1) * K')) (L ^ (i + 1)) ((L : ℝ) * (L ^ (i + 1) : ℕ)) θ
            (connectionThreshold e ε 1) (connectionThreshold e ε 2) (connectionThreshold e ε 3)
            (e ^ (-1 + 2 * ε)) (e ^ (-1 + 3 * ε)) from fun h ↦ hA h.1)]
          exact extendFamily_apply_of_notMem _ hA) Y A
  have h1 : IsAnalyticOn D₁ (chamberSingleScaledCorrection w ρ L α bE (L ^ (i + 1)) k K' m q αχ ν'
      𝒳 p₀ wW wl τf τc 𝒴 Λp 𝒳' mₖ E) := by
    rw [hsingle]
    refine IsAnalyticOn.comp_prodMk_zero fun X S ↦ (hs X S).mono ?_
    rintro _ ⟨A, hA, rfl⟩
    exact ⟨hD₁ ▸ hA, zero_mem_differenceDomain_chamber he'⟩
  have ho : IsOpen D₁ := by
    rw [hD₁]
    exact isOpen_splitGaugeDomain hθ0
  exact ⟨h1.isAnalyticOn_interior_extendFamily_restrictFamily ho,
    h1.continuous_repr_restrictFamily⟩

end ScaledCorrectionHolomorphyDomain

end AbelianGauge
