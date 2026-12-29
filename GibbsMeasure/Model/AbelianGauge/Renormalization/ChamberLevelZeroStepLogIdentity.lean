/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberLevelZeroStepEvaluation
public import GibbsMeasure.Model.AbelianGauge.Renormalization.LevelZeroFluctuationLogarithm
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberStepLogIdentity

/-!
# The logarithm identity of the step at level zero

QED3.tex 31a47c5 eq:rgnl-log-identity (l.12018–12021) at `k = 0`, the second equality of
l.12810–12812 before its evaluation by `ev`: for the level-zero local terms `F_0(z, Y)` of lane
C9 (`levelZeroFiniteActivity` at the photon field `Z(s'; z)` of the box coordinates), the
level-zero fluctuation Gaussian (weight `ν_t = 1/48`, `w_W = √48`, l.10993–10995, l.11398–11399)
and the normalised box laws, `∫ dμ_I(W) dμ̂(z) exp Σ_{Y} F_0(z, Y) = exp Σ_{X ∈ 𝒫} E_0^#(X)`,
`E_0^#` lane C9's `levelZeroFluctuationLogarithm`.

**Weaker than the print, said first.** A REDUCTION, premises named first: `hFb`, eq:rgnl-F-bound
at `k = 0` (l.11822–11824) at the given connection pair and every box point (lane C9's
`exists_weightedCoeffNorm_levelZeroFiniteActivity_le_splitGaugeDomain` proves it on
`R̃_0^- × 𝔛_0`, itself a reduction on the photon box bound `hZbox`), and the conditions `hκ`,
`hcS` on the constants (prop:rgnl-cluster-logarithm, l.11994–12031). The locality premises of the
cluster logarithm are lane C9's theorems (`levelZeroFiniteActivity_mem_localSubalgebra`,
`dependsOn_levelZeroFiniteActivity_box`). Only the identity is restated (the bound and the tail of
prop:rgnl-cluster-logarithm are those of the generic
`fieldGaussianIntegral_exp_sum_eq_exp_sum_fluctuationLogarithm_liftContinuous`); the identity is
NOT yet evaluated by `ev` (the level-zero form of route item B3, `Ξ_0^x = exp Σ_X ev E_0^#(X)`,
needs the rescaling `R_48` of `ChamberLevelZeroStepShift` against the unit Gaussian of the block
integration; not compiled here).

* `AbelianGauge.fieldGaussianIntegral_exp_sum_eq_exp_sum_levelZeroFluctuationLogarithm`: the
  identity, over the polymers `𝒫 = connectedPolymers K`.
* `AbelianGauge.val_fluctuationLogarithm_eq_levelZeroFluctuationLogarithm`: the value of the
  connected logarithm of the identity is lane C9's `E_0^#(X; ζ)`.
* `AbelianGauge.inv_smul_setIntegral_eq_exp_sum_map_levelZeroFluctuationLogarithm`: route item B3
  at level zero, the identity evaluated by `g` against the unit Gaussian of the block integration
  (through `R_48`): `μ_I(Box)⁻¹ ∫_Box Φ dμ_I = exp Σ_{X ∈ 𝒫} g_* E_0^#(X)`.

## References

* QED3.tex 31a47c5: l.11994–12031, l.12807–12817.
-/

@[expose] public section

noncomputable section

open Finset ExteriorAlgebra ExteriorAlgebra.WeightedEven LatticeGauge LatticeGauge.Abelian
  CubicalCell AffineSignedPerm

namespace AbelianGauge

open Extraction Polymer SimpleGraph EuclideanSpace MeasureTheory

section LevelZeroLogIdentity

variable {L M K K' sc : ℕ} [NeZero L] [NeZero M] [NeZero K] [NeZero K'] {s : Type*}
  [DecidableEq s] [Fintype s] (γ : Fin 3 → Matrix s s ℂ) (w : Fin 4 → ℝ) (ρ : ℝ)
  (p : (Fin 3 → ℤ) →+ (Fin 3 → ZMod (L ^ 0 * (L * (M * K'))))) {B : Type*} [DecidableEq B]
  (β : (Fin 3 → ZMod (L ^ 0 * (L * (M * K')))) → B) (ℓ : ℕ) [NeZero ℓ] (m : ℝ)
  (Γ : Matrix s s ℂ) (bL : ℝ)
  (τ : (CubicalCell (Fin 3 → ZMod (L ^ 0 * (L * (M * K')))) (Fin 3) 1 → ℂ) →ₗ[ℂ]
    ((Fin 3 → ZMod (L ^ 0 * (L * (M * K')))) × SignedPerm (Fin 3) → ℂ))
  (q α : ℝ)

/-- **eq:rgnl-log-identity at level zero, a REDUCTION on `hFb`** (QED3.tex 31a47c5 l.12018–12021 at
`k = 0`, prop:rgnl-cluster-logarithm l.11994–12031; the second equality of l.12810–12812 before
`ev`). PREMISES, named first: `hFb` — eq:rgnl-F-bound (l.11822–11824) at `k = 0` for the local terms
`F_0(z, Y)`, `Y ∈ 𝒴`, at the connection pair `ζ` and every box point `z` (on `R̃_0^- × 𝔛_0` it is
lane C9's `exists_weightedCoeffNorm_levelZeroFiniteActivity_le_splitGaugeDomain`, a reduction on
`hZbox`) — and `κ ≥ 7κ₀ + 7`, `c_S e^{1/4-5ε} ≤ 1`. For wall-connected `𝒴`, `Λ` the connected
sets, `s_c K = N`, odd `L`, `M K = L M K'` and box labels `lblk` at the slice sites: the
Gaussian integral `∫ dμ_I(W) dμ̂(z)` (weight `1/48` on the chamber modes, `w_W = √48`, the
normalised box laws `boxGaussian p₀`) of `exp Σ_{Y ∈ 𝒴} V(Y)`, `V(Y)` the continuous lift of
`F_0(·, Y)` (bound by the equation `hV`), is `exp Σ_{X ∈ 𝒫} E_0^#(X)`, `𝒫` the connected
polymers, `E_0^#` the connected logarithm of lane C9's `levelZeroFluctuationLogarithm`
(`val_fluctuationLogarithm_eq_levelZeroFluctuationLogarithm`). The locality premises are lane C9's
theorems. (The `haveI` of the `NeZero` instance of the torus size only fixes the instance found
for the statement's elaboration; it is the instance of `inferInstance`.) -/
theorem fieldGaussianIntegral_exp_sum_eq_exp_sum_levelZeroFluctuationLogarithm
    [LinearOrder (ActivityLeg (L ^ 0 * (L * (M * K'))) sc s)]
    [LinearOrder (ChamberSite (L ^ 0 * (L * (M * K'))) × s)] (m' : ℂ)
    (𝒳 : Finset (Finset (Fin 3 → ZMod K))) {κb : Type*} [Fintype κb]
    (b : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L)) (p₀ : ℝ) [Fact (0 < p₀)]
    (wl : ActivityLeg (L ^ 0 * (L * (M * K'))) sc s ×ₗ Fin 2 → ℝ) [Fact (∀ j, 0 < wl j)]
    [Fact (∀ g, 0 < Sum.elim (fun _ ↦ Real.sqrt 48) wl
      (ofLex g : ((ChamberSite (L ^ 0 * (L * (M * K'))) × s) ×ₗ Fin 2) ⊕ _))]
    (ζ : (LatticeLink (Fin 3 → ZMod (L ^ 0 * (L * (M * K')))) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod (L ^ 0 * (L * (M * K')))) (Fin 3) → ℂ))
    {𝒴 : Finset (Finset (Fin 3 → ZMod K))} {κ e ε : ℝ}
    (hFb : ∀ Y ∈ 𝒴,
      ∀ z : (∀ _ : (Fin 3 → ZMod (M * K')) × κb ⊕ NoncentralFace (Fin 3) L (M * K'),
        Set.Icc (-p₀) p₀),
      weightedCoeffNorm (((Pi.basisFun ℂ ((ChamberSite (L ^ 0 * (L * (M * K'))) × s) ×ₗ
          Fin 2)).prod (Pi.basisFun ℂ (ActivityLeg (L ^ 0 * (L * (M * K'))) sc s ×ₗ
            Fin 2))).reindex toLex)
        (fun g ↦ Sum.elim (fun _ ↦ Real.sqrt 48) wl (ofLex g))
        (levelZeroFiniteActivity γ w ρ p β ℓ m Γ bL τ q α L m'
          (weakenedBasisFluctuation (L ^ 0) L M K M K' 0 b fun c ↦ (z c : ℝ)) 𝒳 ζ Y) ≤
        36 * sizeConst ^ 2 * count₀ ^ 2 * e ^ (1 / 4 - 5 * ε) *
          Real.exp (-(κ - 2 * decay₀ - 2) * size K Y))
    (hκ : 7 * decay₀ + 7 ≤ κ) (he : 0 ≤ e)
    (hcS : 10 ^ 5 * sizeConst ^ 5 * count₀ ^ 5 * Real.exp (6 * κ) * e ^ (1 / 4 - 5 * ε) ≤ 1)
    (h𝒴 : ∀ Y ∈ 𝒴, ((cubeWallGraph (Fin 3) (ZMod K)).induce
      (Y : Set (Fin 3 → ZMod K))).Connected)
    {Λ : Finset (Finset (Fin 3 → ZMod K))}
    (hΛ : ∀ Y, Y ∈ Λ ↔ ((cubeWallGraph (Fin 3) (ZMod K)).induce
      (Y : Set (Fin 3 → ZMod K))).Connected)
    (hsK : sc * K = L ^ 0 * (L * (M * K'))) (hsc : 0 < sc) (hL : Odd L)
    (hMK : M * K = L * (M * K'))
    (lblk : (Fin 3 → ZMod (M * K')) × κb ⊕ NoncentralFace (Fin 3) L (M * K') → Fin 3 → ZMod K)
    (hlblk : ∀ Υ, ∃ x ∈ sliceBasisSites L (M * K') Υ, cubeIndex M K x = lblk Υ)
    (V : 𝒴 → C((∀ _ : (Fin 3 → ZMod (M * K')) × κb ⊕
      NoncentralFace (Fin 3) L (M * K'), Set.Icc (-p₀) p₀),
      WeightedEven (((Pi.basisFun ℂ ((ChamberSite (L ^ 0 * (L * (M * K'))) × s) ×ₗ Fin 2)).prod
        (Pi.basisFun ℂ (ActivityLeg (L ^ 0 * (L * (M * K'))) sc s ×ₗ Fin 2))).reindex toLex)
        (fun g ↦ Sum.elim (fun _ ↦ Real.sqrt 48) wl (ofLex g))))
    (hV : ∀ t, V t =
      liftContinuous _ _ fun z : (∀ _ : (Fin 3 → ZMod (M * K')) × κb ⊕
            NoncentralFace (Fin 3) L (M * K'), Set.Icc (-p₀) p₀) ↦
          levelZeroFiniteActivity γ w ρ p β ℓ m Γ bL τ q α L m'
            (weakenedBasisFluctuation (L ^ 0) L M K M K' 0 b fun c ↦ (z c : ℝ)) 𝒳 ζ t) :
    haveI : NeZero (L ^ 0 * (L * (M * K'))) := inferInstance
    fieldGaussianIntegral (Pi.basisFun ℂ (ActivityLeg (L ^ 0 * (L * (M * K'))) sc s ×ₗ Fin 2)) wl
        (Real.sqrt 48) (fun _ : ChamberSite (L ^ 0 * (L * (M * K'))) × s ↦
          Units.mk0 (48⁻¹ : ℂ) inv_fortyEight_ne_zero)
        (fun _ : (Fin 3 → ZMod (M * K')) × κb ⊕ NoncentralFace (Fin 3) L (M * K') ↦
          ProbabilityTheory.boxGaussian p₀)
        (NormedSpace.exp (∑ t, V t)) =
      NormedSpace.exp (∑ X ∈ connectedPolymers K,
        fluctuationLogarithm (Pi.basisFun ℂ (ActivityLeg (L ^ 0 * (L * (M * K'))) sc s ×ₗ Fin 2))
          wl (Real.sqrt 48)
          (fun _ : ChamberSite (L ^ 0 * (L * (M * K'))) × s ↦
            Units.mk0 (48⁻¹ : ℂ) inv_fortyEight_ne_zero)
          (fun _ : (Fin 3 → ZMod (M * K')) × κb ⊕ NoncentralFace (Fin 3) L (M * K') ↦
            ProbabilityTheory.boxGaussian p₀) (Subtype.val : 𝒴 → Finset (Fin 3 → ZMod K))
          V Λ X) := by
  obtain rfl : V = fun t : 𝒴 ↦ liftContinuous _ _ fun z : (∀ _ : (Fin 3 → ZMod (M * K')) × κb ⊕
            NoncentralFace (Fin 3) L (M * K'), Set.Icc (-p₀) p₀) ↦
          levelZeroFiniteActivity γ w ρ p β ℓ m Γ bL τ q α L m'
            (weakenedBasisFluctuation (L ^ 0) L M K M K' 0 b fun c ↦ (z c : ℝ)) 𝒳 ζ t := funext hV
  have hν : ∀ t : ChamberSite (L ^ 0 * (L * (M * K'))) × s,
      ‖((((fun _ ↦ Units.mk0 (48⁻¹ : ℂ) inv_fortyEight_ne_zero :
        ChamberSite (L ^ 0 * (L * (M * K'))) × s → ℂˣ) t)⁻¹ : ℂˣ) : ℂ)‖ ≤
        Real.sqrt 48 ^ 2 := fun t ↦ by
    rw [Real.sq_sqrt (by norm_num)]
    simp
  have hlog := (fieldGaussianIntegral_exp_sum_eq_exp_sum_fluctuationLogarithm_liftContinuous
    (Pi.basisFun ℂ (ActivityLeg (L ^ 0 * (L * (M * K'))) sc s ×ₗ Fin 2)) wl (Real.sqrt 48)
    (fun _ : ChamberSite (L ^ 0 * (L * (M * K'))) × s ↦
          Units.mk0 (48⁻¹ : ℂ) inv_fortyEight_ne_zero)
    (fun _ : (Fin 3 → ZMod (M * K')) × κb ⊕ NoncentralFace (Fin 3) L (M * K') ↦
      ProbabilityTheory.boxGaussian p₀) (Real.sqrt_nonneg _) hν
    (fun v : ChamberSite (L ^ 0 * (L * (M * K'))) × s ↦ cubeIndex sc K v.1.1) lblk h𝒴
    (F := fun z Y ↦ levelZeroFiniteActivity γ w ρ p β ℓ m Γ bL τ q α L m'
      (weakenedBasisFluctuation (L ^ 0) L M K M K' 0 b fun c ↦ (z c : ℝ)) 𝒳 ζ Y)
    (fun Y _ _ ↦ levelZeroFiniteActivity_mem_localSubalgebra γ w ρ p β ℓ m Γ bL τ q α L hsK hsc
      m' _ 𝒳 ζ Y)
    (fun Y _ ↦ dependsOn_levelZeroFiniteActivity_box (sc := sc) γ w ρ p β ℓ m Γ bL τ q α m' 𝒳 hL
      hMK b p₀ lblk hlblk ζ Y)
    (κ₀ := decay₀) (K₀ := count₀) (c_X := sizeConst)
    (H_cl := 36 * sizeConst ^ 2 * count₀ ^ 2 * e ^ (1 / 4 - 5 * ε)) rfl rfl rfl hκ he rfl hcS
    hFb hΛ).1
  rw [sum_powerset_biUnion_eq_sum_connectedPolymers hΛ _ fun X hX ↦
    fluctuationLogarithm_eq_zero_of_not_connected _ _ _ _ _ _ _
      (fun Y hY ↦ (hΛ Y).1 hY) hX] at hlog
  exact hlog

/-- **The connected logarithm of the level-zero identity is lane C9's `E_0^#`** (definitional):
the value of `fluctuationLogarithm` at the level-zero data of
`fieldGaussianIntegral_exp_sum_eq_exp_sum_levelZeroFluctuationLogarithm`, at the continuous lifts
`V` of the local terms (bound by `hV`), is `levelZeroFluctuationLogarithm … X ζ`
(`fluctuationActivity` is the value of the connected logarithm). -/
theorem val_fluctuationLogarithm_eq_levelZeroFluctuationLogarithm
    [LinearOrder (ActivityLeg (L ^ 0 * (L * (M * K'))) sc s)]
    [LinearOrder (ChamberSite (L ^ 0 * (L * (M * K'))) × s)] (m' : ℂ)
    (𝒳 : Finset (Finset (Fin 3 → ZMod K))) {κb : Type*} [Fintype κb]
    (b : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L)) (p₀ : ℝ) [Fact (0 < p₀)]
    (wl : ActivityLeg (L ^ 0 * (L * (M * K'))) sc s ×ₗ Fin 2 → ℝ) [Fact (∀ j, 0 < wl j)]
    [Fact (∀ g, 0 < Sum.elim (fun _ ↦ Real.sqrt 48) wl
      (ofLex g : ((ChamberSite (L ^ 0 * (L * (M * K'))) × s) ×ₗ Fin 2) ⊕ _))]
    (𝒴 Λ : Finset (Finset (Fin 3 → ZMod K))) (X : Finset (Fin 3 → ZMod K))
    (ζ : (LatticeLink (Fin 3 → ZMod (L ^ 0 * (L * (M * K')))) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod (L ^ 0 * (L * (M * K')))) (Fin 3) → ℂ))
    (V : 𝒴 → C((∀ _ : (Fin 3 → ZMod (M * K')) × κb ⊕
      NoncentralFace (Fin 3) L (M * K'), Set.Icc (-p₀) p₀),
      WeightedEven (((Pi.basisFun ℂ ((ChamberSite (L ^ 0 * (L * (M * K'))) × s) ×ₗ Fin 2)).prod
        (Pi.basisFun ℂ (ActivityLeg (L ^ 0 * (L * (M * K'))) sc s ×ₗ Fin 2))).reindex toLex)
        (fun g ↦ Sum.elim (fun _ ↦ Real.sqrt 48) wl (ofLex g))))
    (hV : ∀ t, V t =
      liftContinuous _ _ fun z : (∀ _ : (Fin 3 → ZMod (M * K')) × κb ⊕
            NoncentralFace (Fin 3) L (M * K'), Set.Icc (-p₀) p₀) ↦
          levelZeroFiniteActivity γ w ρ p β ℓ m Γ bL τ q α L m'
            (weakenedBasisFluctuation (L ^ 0) L M K M K' 0 b fun c ↦ (z c : ℝ)) 𝒳 ζ t) :
    val (Pi.basisFun ℂ (ActivityLeg (L ^ 0 * (L * (M * K'))) sc s ×ₗ Fin 2)) wl
        (fluctuationLogarithm (Pi.basisFun ℂ (ActivityLeg (L ^ 0 * (L * (M * K'))) sc s ×ₗ Fin 2))
          wl (Real.sqrt 48)
          (fun _ : ChamberSite (L ^ 0 * (L * (M * K'))) × s ↦
            Units.mk0 (48⁻¹ : ℂ) inv_fortyEight_ne_zero)
          (fun _ : (Fin 3 → ZMod (M * K')) × κb ⊕ NoncentralFace (Fin 3) L (M * K') ↦
            ProbabilityTheory.boxGaussian p₀) (Subtype.val : 𝒴 → Finset (Fin 3 → ZMod K))
          V Λ X) =
      levelZeroFluctuationLogarithm γ w ρ p β ℓ m Γ bL τ q α m' 𝒳 b p₀ wl 𝒴 Λ X ζ := by
  obtain rfl : V = fun t : 𝒴 ↦ liftContinuous _ _ fun z : (∀ _ : (Fin 3 → ZMod (M * K')) × κb ⊕
            NoncentralFace (Fin 3) L (M * K'), Set.Icc (-p₀) p₀) ↦
          levelZeroFiniteActivity γ w ρ p β ℓ m Γ bL τ q α L m'
            (weakenedBasisFluctuation (L ^ 0) L M K M K' 0 b fun c ↦ (z c : ℝ)) 𝒳 ζ t := funext hV
  rfl

/-- **Route item B3 at level zero: `Ξ_0^x = exp Σ_X ev E_0^#(X)`, a REDUCTION on `hFb`** (QED3.tex
31a47c5 l.12810–12817 at `k = 0`: "`Ξ_k^x = exp{Σ_X ev E_k^#(X)}`. The second equality is
eq:rgnl-log-identity evaluated by `ev`; its evaluation commutes with the integrals", with
l.12768–12770 and eq:rgnl-log-identity l.12018–12021; the level-zero twin of
`inv_smul_setIntegral_eq_exp_sum_map_chamberFluctuationLogarithm`). PREMISES, named first: `hFb`
(eq:rgnl-F-bound at `k = 0`, as in
`fieldGaussianIntegral_exp_sum_eq_exp_sum_levelZeroFluctuationLogarithm`) and `κ ≥ 7κ₀ + 7`,
`c_S e^{1/4-5ε} ≤ 1`; the box continuity of the local terms is lane C9's
`val_liftContinuous_levelZeroFiniteActivity`, not a premise. Let `g` evaluate the old generators
into external generators `N'`, fixing `W`; let `x z` be the evaluated exponent
`(id × g)_* Σ_{Y ∈ 𝒴} F_0(z, Y)` (`hx`), `Φ z` the UNIT Gaussian integral over `W` of the
rescaled `R_48 exp (x z)` (`hΦ`; the block integration's `∫ e^{-W̄ W}` with `Γ = 48 F_0⁻¹`,
`R_48 : W ↦ 48 W`, `W̄ ↦ W̄`, `ChamberLevelZeroStepShift`), and `Ψ X = g_* E_0^#(X; ζ)` (`hΨ`). Then
the normalised box average `μ_I(Box)⁻¹ ∫_Box Φ dμ_I` is `exp Σ_{X ∈ 𝒫} Ψ X`. The weight-`1/48`
Gaussian of lane C9's `E_0^#` meets the unit Gaussian of the block integration through
`gaussianPartialIntegral_eq_one_map_pairMap_fortyEight`. -/
theorem inv_smul_setIntegral_eq_exp_sum_map_levelZeroFluctuationLogarithm
    [LinearOrder (ActivityLeg (L ^ 0 * (L * (M * K'))) sc s)]
    [LinearOrder (ChamberSite (L ^ 0 * (L * (M * K'))) × s)] (m' : ℂ)
    (𝒳 : Finset (Finset (Fin 3 → ZMod K))) {κb : Type*} [Fintype κb]
    (b : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L)) (p₀ : ℝ) [Fact (0 < p₀)]
    (wl : ActivityLeg (L ^ 0 * (L * (M * K'))) sc s ×ₗ Fin 2 → ℝ) [Fact (∀ j, 0 < wl j)]
    [Fact (∀ g, 0 < Sum.elim (fun _ ↦ Real.sqrt 48) wl
      (ofLex g : ((ChamberSite (L ^ 0 * (L * (M * K'))) × s) ×ₗ Fin 2) ⊕ _))]
    (ζ : (LatticeLink (Fin 3 → ZMod (L ^ 0 * (L * (M * K')))) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod (L ^ 0 * (L * (M * K')))) (Fin 3) → ℂ))
    {𝒴 : Finset (Finset (Fin 3 → ZMod K))} {κ e ε : ℝ}
    (hFb : ∀ Y ∈ 𝒴,
      ∀ z : (∀ _ : (Fin 3 → ZMod (M * K')) × κb ⊕ NoncentralFace (Fin 3) L (M * K'),
        Set.Icc (-p₀) p₀),
      weightedCoeffNorm (((Pi.basisFun ℂ ((ChamberSite (L ^ 0 * (L * (M * K'))) × s) ×ₗ
          Fin 2)).prod (Pi.basisFun ℂ (ActivityLeg (L ^ 0 * (L * (M * K'))) sc s ×ₗ
            Fin 2))).reindex toLex)
        (fun g ↦ Sum.elim (fun _ ↦ Real.sqrt 48) wl (ofLex g))
        (levelZeroFiniteActivity γ w ρ p β ℓ m Γ bL τ q α L m'
          (weakenedBasisFluctuation (L ^ 0) L M K M K' 0 b fun c ↦ (z c : ℝ)) 𝒳 ζ Y) ≤
        36 * sizeConst ^ 2 * count₀ ^ 2 * e ^ (1 / 4 - 5 * ε) *
          Real.exp (-(κ - 2 * decay₀ - 2) * size K Y))
    (hκ : 7 * decay₀ + 7 ≤ κ) (he : 0 ≤ e)
    (hcS : 10 ^ 5 * sizeConst ^ 5 * count₀ ^ 5 * Real.exp (6 * κ) * e ^ (1 / 4 - 5 * ε) ≤ 1)
    (h𝒴 : ∀ Y ∈ 𝒴, ((cubeWallGraph (Fin 3) (ZMod K)).induce
      (Y : Set (Fin 3 → ZMod K))).Connected)
    {Λ : Finset (Finset (Fin 3 → ZMod K))}
    (hΛ : ∀ Y, Y ∈ Λ ↔ ((cubeWallGraph (Fin 3) (ZMod K)).induce
      (Y : Set (Fin 3 → ZMod K))).Connected)
    (hsK : sc * K = L ^ 0 * (L * (M * K'))) (hsc : 0 < sc) (hL : Odd L)
    (hMK : M * K = L * (M * K'))
    (lblk : (Fin 3 → ZMod (M * K')) × κb ⊕ NoncentralFace (Fin 3) L (M * K') → Fin 3 → ZMod K)
    (hlblk : ∀ Υ, ∃ x ∈ sliceBasisSites L (M * K') Υ, cubeIndex M K x = lblk Υ)
    {N' J' : Type*} [AddCommGroup N'] [Module ℂ N'] [Fintype J'] [LinearOrder J']
    (bo : Module.Basis J' ℂ N') (wo : J' → ℝ) [Fact (∀ j, 0 < wo j)]
    [Fact (∀ q, 0 < Sum.elim (fun _ ↦ Real.sqrt 48) wo
      (ofLex q : ((ChamberSite (L ^ 0 * (L * (M * K'))) × s) ×ₗ Fin 2) ⊕ J'))]
    (g : (ActivityLeg (L ^ 0 * (L * (M * K'))) sc s ×ₗ Fin 2 → ℂ) →ₗ[ℂ] N')
    (x : ((Fin 3 → ZMod (M * K')) × κb ⊕ NoncentralFace (Fin 3) L (M * K') → ℝ) →
      WeightedEven (((Pi.basisFun ℂ ((ChamberSite (L ^ 0 * (L * (M * K'))) × s) ×ₗ Fin 2)).prod
          bo).reindex toLex)
        (fun q ↦ Sum.elim (fun _ ↦ Real.sqrt 48) wo (ofLex q)))
    (hx : ∀ z ∈ Set.univ.pi
        (fun _ : (Fin 3 → ZMod (M * K')) × κb ⊕
            NoncentralFace (Fin 3) L (M * K') ↦ Set.Icc (-p₀) p₀),
      val _ _ (x z) = ExteriorAlgebra.map ((LinearMap.id :
          ((ChamberSite (L ^ 0 * (L * (M * K'))) × s) ×ₗ Fin 2 → ℂ) →ₗ[ℂ] _).prodMap g)
        (∑ Y ∈ 𝒴, levelZeroFiniteActivity γ w ρ p β ℓ m Γ bL τ q α L m'
          (weakenedBasisFluctuation (L ^ 0) L M K M K' 0 b z) 𝒳 ζ Y))
    (Φ : ((Fin 3 → ZMod (M * K')) × κb ⊕ NoncentralFace (Fin 3) L (M * K') → ℝ) →
      WeightedEven bo wo)
    (hΦ : ∀ z ∈ Set.univ.pi
        (fun _ : (Fin 3 → ZMod (M * K')) × κb ⊕
            NoncentralFace (Fin 3) L (M * K') ↦ Set.Icc (-p₀) p₀),
      val bo wo (Φ z) =
        berezinPartial (Pi.basisFun ℂ ((ChamberSite (L ^ 0 * (L * (M * K'))) × s) ×ₗ Fin 2))
          (ExteriorAlgebra.map
            (LinearMap.inl ℂ ((ChamberSite (L ^ 0 * (L * (M * K'))) × s) ×ₗ Fin 2 → ℂ) N')
            (IsNilpotent.exp (gaussianForm
              (1 : Matrix (ChamberSite (L ^ 0 * (L * (M * K'))) × s)
                (ChamberSite (L ^ 0 * (L * (M * K'))) × s) ℂ))) *
            ExteriorAlgebra.map ((pairMap ((48 : ℂ) •
              (1 : Matrix (ChamberSite (L ^ 0 * (L * (M * K'))) × s)
                (ChamberSite (L ^ 0 * (L * (M * K'))) × s) ℂ)) 1).prodMap
              LinearMap.id) (val _ _ (NormedSpace.exp (x z)))))
    (Ψ : Finset (Fin 3 → ZMod K) → WeightedEven bo wo)
    (hΨ : ∀ X ∈ connectedPolymers K, val bo wo (Ψ X) = ExteriorAlgebra.map g
      (levelZeroFluctuationLogarithm γ w ρ p β ℓ m Γ bL τ q α m' 𝒳 b p₀ wl 𝒴 Λ X ζ)) :
    ((Measure.pi fun _ : (Fin 3 → ZMod (M * K')) × κb ⊕ NoncentralFace (Fin 3) L (M * K') ↦
        ProbabilityTheory.gaussianReal 0 1) (Set.univ.pi fun _ ↦ Set.Icc (-p₀) p₀)).toReal⁻¹ •
      ∫ z in Set.univ.pi
          (fun _ : (Fin 3 → ZMod (M * K')) × κb ⊕
              NoncentralFace (Fin 3) L (M * K') ↦ Set.Icc (-p₀) p₀),
        Φ z ∂(Measure.pi fun _ ↦ ProbabilityTheory.gaussianReal 0 1) =
      NormedSpace.exp (∑ X ∈ connectedPolymers K, Ψ X) := by
  have hp : (0 : ℝ) < p₀ := Fact.out
  have hlog := fieldGaussianIntegral_exp_sum_eq_exp_sum_levelZeroFluctuationLogarithm γ w ρ p β ℓ m
    Γ bL τ q α m' 𝒳 b p₀ wl ζ hFb hκ he hcS h𝒴 hΛ hsK hsc hL hMK lblk hlblk
    (fun t : 𝒴 ↦ liftContinuous _ _ fun z : (∀ _ : (Fin 3 → ZMod (M * K')) × κb ⊕
            NoncentralFace (Fin 3) L (M * K'), Set.Icc (-p₀) p₀) ↦
          levelZeroFiniteActivity γ w ρ p β ℓ m Γ bL τ q α L m'
            (weakenedBasisFluctuation (L ^ 0) L M K M K' 0 b fun c ↦ (z c : ℝ)) 𝒳 ζ t) fun _ ↦ rfl
  have hS : (Measure.pi (fun _ : (Fin 3 → ZMod (M * K')) × κb ⊕ NoncentralFace (Fin 3) L (M * K') ↦
      ProbabilityTheory.gaussianReal 0 1) (Set.univ.pi fun _ ↦ Set.Icc (-p₀) p₀)).toReal ≠ 0 := by
    rw [Measure.pi_pi]
    exact (ENNReal.toReal_pos (Finset.prod_ne_zero_iff.2 fun _ _ ↦
      (ProbabilityTheory.gaussianReal_Icc_pos hp).ne')
        (ENNReal.prod_ne_top fun _ _ ↦ measure_ne_top _ _)).ne'
  rw [ProbabilityTheory.setIntegral_pi_box_eq (q := fun _ ↦ p₀) (fun _ ↦ hp) Φ, inv_smul_smul₀ hS]
  refine integral_eq_exp_sum_of_fieldGaussianIntegral_eq _ wl bo wo (Real.sqrt 48)
    (fun _ : ChamberSite (L ^ 0 * (L * (M * K'))) × s ↦
          Units.mk0 (48⁻¹ : ℂ) inv_fortyEight_ne_zero)
    (fun _ ↦ ProbabilityTheory.boxGaussian p₀) g _ (connectedPolymers K) _ hlog
    (fun z ↦ x fun c ↦ (z c : ℝ)) (fun z ↦ ?_) (fun z ↦ Φ fun c ↦ (z c : ℝ)) (fun z ↦ ?_) Ψ
    fun X hX ↦ hΨ X hX
  · have hz : (fun c ↦ (z c : ℝ)) ∈ Set.univ.pi
        (fun _ : (Fin 3 → ZMod (M * K')) × κb ⊕
            NoncentralFace (Fin 3) L (M * K') ↦ Set.Icc (-p₀) p₀) :=
      fun c _ ↦ (z c).2
    rw [hx _ hz]
    congr 1
    rw [ContinuousMap.coe_sum, Finset.sum_apply, map_sum, ← Finset.sum_coe_sort 𝒴]
    exact Finset.sum_congr rfl fun t _ ↦ (val_liftContinuous_levelZeroFiniteActivity γ w ρ p β ℓ m
      Γ bL τ q α m' 𝒳 b p₀ wl ζ t z).symm
  · have hz : (fun c ↦ (z c : ℝ)) ∈ Set.univ.pi
        (fun _ : (Fin 3 → ZMod (M * K')) × κb ⊕
            NoncentralFace (Fin 3) L (M * K') ↦ Set.Icc (-p₀) p₀) :=
      fun c _ ↦ (z c).2
    rw [hΦ _ hz, ExteriorAlgebra.gaussianPartialIntegral_eq_one_map_pairMap_fortyEight
      (dκ := inferInstance) _ fun _ ↦ rfl, gaussianPartialIntegral_apply]
    simp only [Pi.one_apply, inv_one, Units.val_one, Finset.prod_const_one, one_smul,
      Matrix.diagonal_one]
    congr!

end LevelZeroLogIdentity

end AbelianGauge
