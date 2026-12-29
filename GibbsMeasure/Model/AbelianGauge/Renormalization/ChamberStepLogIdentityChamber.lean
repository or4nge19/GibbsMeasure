/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberFluctuationBoundChamber
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberStepLogIdentity
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberScaledCorrectionMap
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberEvaluationLegs

/-!
# Route item B3 at the chamber data: `Ξ_k^x = exp Σ_X ev E_k^#` in the frame of the step

QED3.tex 31a47c5 l.12807–12814 (in the proof of thm:rgnl-current-step): "`Ξ_k^x =
exp{Σ_X ev E_k^#(m, 𝓔)(X; A, 𝒞)}`. The second equality is eq:rgnl-log-identity evaluated by `ev`;
its evaluation commutes with the integrals as just noted" (l.12765–12767), with
`Ξ_k^x = ∫ dμ_I(W) dμ̂_k(ζ) e^{V_k^x}` (eq:rg-step-fluctuation-exponent, l.10733–10741).

* `AbelianGauge.add_comp_pairMap_fromCols_comp_extendByZero_inr`,
  `AbelianGauge.map_add_comp_pairMap_fromCols_of_mem_supportAlg`: on an element without unit
  legs, the evaluation of the first-localization generators (unit readings `fromCols P 0`, old-leg
  readings `fromCols 0 Q`) is the exterior map of `φ ∘ pairMap Q Q̄` on its restriction to the
  activity legs; the unit insertion `φ₀` does not enter (label L5 of `secondEvaluation`).
* `AbelianGauge.exists_chargeCeiling_inv_smul_setIntegral_eq_exp_sum_chamberActivityLogarithm`:
  B3 in the frame of the chamber chain, for every decay rate of the window, at the evaluation
  with its insertions in the external factor and at `E^♯ = chamberActivityLogarithm`; the bound
  on the local terms, their box continuity and the charge condition are discharged by
  `exists_chargeCeiling_weightedCoeffNorm_chamberFiniteActivity_le_chamber`.

## References

* QED3.tex 31a47c5: l.12752–12814, l.10733–10741, l.11995–12030, l.11816–11827.
-/

@[expose] public section

noncomputable section

open Finset Matrix ExteriorAlgebra

namespace AbelianGauge

section Legs

variable {G C A E : Type*} [Fintype C] [Fintype A] [AddCommGroup E] [Module ℂ E]

/-- **The evaluation of the first-localization generators on the activity legs**: for unit
readings `fromCols P 0` and old-leg readings `fromCols 0 Q`,
`(φ₀ ∘ pairMap (fromCols P 0) (fromCols P̄ 0) + φ ∘ pairMap (fromCols 0 Q) (fromCols 0 Q̄))
∘ ext_inr = φ ∘ pairMap Q Q̄` (QED3.tex 31a47c5 l.12761–12762). -/
theorem add_comp_pairMap_fromCols_comp_extendByZero_inr (φ₀ φ : (G ×ₗ Fin 2 → ℂ) →ₗ[ℂ] E)
    (P Pb : Matrix G C ℂ) (Q Qb : Matrix G A ℂ) :
    (φ₀ ∘ₗ pairMap (fromCols P 0) (fromCols Pb 0) + φ ∘ₗ pairMap (fromCols 0 Q) (fromCols 0 Qb)) ∘ₗ
        Function.ExtendByZero.linearMap ℂ ℂ (lexMap (Sum.inr : A → C ⊕ A)) = φ ∘ₗ pairMap Q Qb := by
  rw [LinearMap.add_comp, LinearMap.comp_assoc, LinearMap.comp_assoc,
    pairMap_fromCols_comp_extendByZero_inr, pairMap_fromCols_comp_extendByZero_inr,
    pairMap_zero_zero, LinearMap.comp_zero, zero_add]

/-- **The evaluation of an element without unit legs** (QED3.tex 31a47c5 l.12761–12762): if `y`
lies in the subalgebra of the activity legs, the exterior map of the evaluation of the
first-localization generators is the exterior map of `φ ∘ pairMap Q Q̄` on the restriction of `y`
to the activity legs (`ExteriorAlgebra.map_extendByZero_map_funLeft_of_mem_supportAlg`). -/
theorem map_add_comp_pairMap_fromCols_of_mem_supportAlg (φ₀ φ : (G ×ₗ Fin 2 → ℂ) →ₗ[ℂ] E)
    (P Pb : Matrix G C ℂ) (Q Qb : Matrix G A ℂ) {y : ExteriorAlgebra ℂ ((C ⊕ A) ×ₗ Fin 2 → ℂ)}
    (hy : y ∈ supportAlg ℂ (Set.range (Sum.inr : A → C ⊕ A))) :
    ExteriorAlgebra.map
        (φ₀ ∘ₗ pairMap (fromCols P 0) (fromCols Pb 0) + φ ∘ₗ pairMap (fromCols 0 Q) (fromCols 0 Qb))
        y =
      ExteriorAlgebra.map (φ ∘ₗ pairMap Q Qb)
        (ExteriorAlgebra.map (LinearMap.funLeft ℂ ℂ (lexMap (Sum.inr : A → C ⊕ A))) y) := by
  conv_lhs => rw [← ExteriorAlgebra.map_extendByZero_map_funLeft_of_mem_supportAlg
    Sum.inr_injective hy]
  rw [← AlgHom.comp_apply, ExteriorAlgebra.map_comp_map,
    add_comp_pairMap_fromCols_comp_extendByZero_inr]

end Legs

section Frame

open Function Metric ExteriorAlgebra CubicalCell Parametrix ChamberDirac AffineSignedPerm
  Localization Extraction Polymer SimpleGraph MeasureTheory EuclideanSpace
  ExteriorAlgebra.WeightedEven Filter Matrix LatticeGauge LatticeGauge.Abelian

/-- **Route item B3 at the chamber data, at every decay rate of the window.** Weaker than the
print, first: `k ≥ 1` only (level zero is owed separately); the frame is the chamber chain's
(`…_le_chamber`: odd `L ≥ 4^8`, a fixed parameter of §RGNL, l.11240; `K' ≥ 13`; every
sufficiently large power `M` of `L`; every charge `0 < e ≤ ē`, `|q| = e`); the phases are at a
general frame `τ_{k+1} = τ_f + τ_c ∘ β₁` (the source frame `τ_f = τ_k`, `τ_c = τ(z', z)` is a
corollary through `coarseTransportMap_chamber_frame_conditions`, compiled in the source instance
named below); the connection
pair is any `(𝒜, 𝒞)` with `𝒜 + A_χ ∈ R̃_k^-`, `𝒞 ∈ 𝔛_k` (the pairs `connectionScale (A′, 𝒞′)` of
`A′ ∈ Dom_{k+1}` are among them by `connectionScale_add_seam_mem_splitGaugeDomain_prod` under the
further charge condition `e^ε ≤ 1 - L^{-7/8+ε/2}`). The source instance, both at once, is
compiled: `exists_chargeCeiling_inv_smul_setIntegral_eq_exp_sum_chamberActivityLogarithm_source`
(`ChamberStepLogIdentitySource`, every frame hypothesis discharged at the data of the print).
THEOREM in that frame (no owed premise): QED3.tex 31a47c5 l.12810–12817 ("`Ξ_k^x =
exp{Σ_X ev E_k^#(m, 𝓔)(X; A, 𝒞)}`. The second equality is eq:rgnl-log-identity evaluated by `ev`;
its evaluation commutes with the integrals as just noted", l.12765–12770;
`Ξ_k^x = ∫ dμ_I(W) dμ̂_k(ζ) e^{V_k^x}`, l.10733–10741). For EVERY decay rate `κ_d` of the window
`7κ₀ + 7 ≤ κ_d ≤ L (κ_d - 6κ₀ - 4) - 1` (l.10016–10018), fixed before `M` and the ceiling, every
fermion boundary character `α_χ`, every incoming `𝓔 ∈ K_k^{x,ℂ}(κ_d)` with
`‖𝓔‖_{κ_d} ≤ 4 e^{1/4-7ε}` (`Ball_k^x(4)`, which covers `Ball_k^x(1)`) and `|m_k| ≤ 4 e^{3/4-8ε}`:
for the evaluation `ev` with its insertions in the external factor (`Φ₀ = inr ∘ φ₀`,
`Φ = inr ∘ φ`, unit readings `fromCols P 0`, old-leg readings `fromCols 0 Q`; label L5's
`ev = secondEvaluation Ψ^c Ψ^c (fromCols 1 0) (fromCols 1 0) R R̄` is the instance
`φ₀ = φ = ψ^c`, `P = 1`, `Q = evalMatrix H_k(B) δ_k(B)`), with `x z` the evaluated exponent
`ev Σ_{Y ∈ 𝒴} F(z, Y)` at the box point `z` (`F` at NLM1's data: the mass `m_k + m(𝓔)`, the
remainder at `(ζ′.1 - A_χ, ζ′.2)`, the local interaction, the pair `ζ′ = (𝒜 + A_χ, 𝒞)`), `Φ z`
the unit-Gaussian integral over `W` of `exp (x z)` and `Ψ X` the evaluated
`E^♯(X; 𝒜, 𝒞) = chamberActivityLogarithm` (on its activity legs `ev` is `φ ∘ pairMap Q Q̄`,
`map_add_comp_pairMap_fromCols_of_mem_supportAlg`; with `Φ = inr ∘ φ` this is lane C9's M5), the
normalised box average of `Φ` is `exp Σ_{X ∈ 𝒫} Ψ X`. The exponentials are those of the weighted
even Banach algebras (the integrand of record, coordinator ruling 1 on r18; the nilpotent
exponential appears only on the Gaussian form). The premises `hFb` (eq:rgnl-F-bound at
`κ := κ_d`), `hV` and `hcS` of the reduction `inv_smul_setIntegral_eq_exp_sum_map_…` (label L8)
are discharged by `exists_chargeCeiling_weightedCoeffNorm_chamberFiniteActivity_le_chamber`; the
mass is RN1's extraction (`chamberMassExtraction_eq_of_massCounterterm_eq`); `E_k^#` has no unit
legs (`ν'` is forced to `η_k³/48` by `ν' · 48 (L^k M)³ = M³`). GENERALISATION, not claims of the
print: every `w_W ∈ [1, 7]` (ExIn: `w_W = 1`), every pair of insertions and readings, every basis
and weights of the external generators. -/
theorem exists_chargeCeiling_inv_smul_setIntegral_eq_exp_sum_chamberActivityLogarithm
    (w : Fin 4 → ℝ) (ρ : ℝ)
    (hw : ∀ r, ∑ i, w i • bondDirection r i = 0) (hρ : 0 < ρ) (hw0 : ∀ i, 0 < w i)
    (hw3 : |w (Fin.last (2 + 1))| ≤ 6) (hρ1 : |ρ| ≤ 1) (L : ℕ) [NeZero L] (hL : Odd L)
    (hL8 : 4 ^ 8 ≤ L) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1)
    {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ < 1) {κb : Type*} [Fintype κb]
    (bE : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L)) :
      ∀ κd : ℝ, 7 * decay₀ + 7 ≤ κd → κd ≤ L * (κd - 6 * decay₀ - 4) - 1 →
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
      ∀ (αχ : Set.powersetCard (Fin 3) 1 → ℝ) (mₖ : ℂ) (𝓔 : Finset (Fin 3 → ZMod (L * K')) →
      connectionDomain (ι := Fin 3) (L ^ k) (L *
        (M * K')) M ((L : ℝ) * M) θ (connectionThreshold e ε 1) (connectionThreshold e ε 2)
        (connectionThreshold e ε 3) (e ^ (-1 + 2 * ε)) (e ^ (-1 + 3 * ε)) → ExteriorAlgebra ℂ
        (ActivityLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 → ℂ)),
        𝓔 ∈ chamberActivitySpace (L ^ k) (L * (M * K')) M (L * K') e ε θ κd ((L : ℝ) * M) →
        activityNorm (fun g ↦ activityLegWeight (e ^ (-1 / 4 : ℝ)) (e ^ (-1 / 4 + ε)) (ofLex g).1)
          κd (size (L * K')) Set.univ 𝓔 ≤ ENNReal.ofReal (4 * e ^ (1 / 4 - 7 * ε)) →
        ‖mₖ‖ ≤ 4 * e ^ (3 / 4 - 8 * ε) →
        ∀ ζ : (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ) ×
          (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ),
        (ζ.1 + fun l ↦ ((CubicalCochain.seam (n := fun _ ↦ L ^ k * (L * (M * K'))) αχ
          (LatticeLink.equivCubicalCell l) : ℝ) : ℂ)) ∈
          splitGaugeDomain (L ^ k) (L * (M * K')) M ((L : ℝ) * M) θ
          ((1 - e ^ ε) * connectionThreshold e ε 1) ((1 - e ^ ε) * connectionThreshold e ε 2)
          ((1 - e ^ ε) * connectionThreshold e ε 3) (connectionThreshold e ε 1)
          (connectionThreshold e ε 2) (connectionThreshold e ε 3) →
        ζ.2 ∈ differenceDomain (L ^ k) (e ^ (-1 + 2 * ε)) (e ^ (-1 + 3 * ε)) →
        ∀ {E' J' : Type*} [AddCommGroup E'] [Module ℂ E'] [Fintype J'] [LinearOrder J']
          (bo : Module.Basis J' ℂ E') (wo : J' → ℝ) [Fact (∀ j, 0 < wo j)]
          [Fact (∀ q, 0 < Sum.elim (fun _ ↦ wW) wo
            (ofLex q : (((Fin 3 → ZMod (L * (M * K'))) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2) ⊕ J'))]
          (φ₀ φ : (((Fin 3 → ZMod (L * (M * K'))) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2 → ℂ) →ₗ[ℂ] E')
          (P Pb : Matrix ((Fin 3 → ZMod (L * (M * K'))) × (Fin 2 ⊕ Fin 2))
            ((Fin 3 → ZMod (L * (M * K'))) × (Fin 2 ⊕ Fin 2)) ℂ)
          (Q Qb : Matrix ((Fin 3 → ZMod (L * (M * K'))) × (Fin 2 ⊕ Fin 2))
            (ActivityLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2)) ℂ)
          (x : ((Fin 3 → ZMod (M * K')) × κb ⊕ NoncentralFace (Fin 3) L (M * K') → ℝ) →
            WeightedEven (((Pi.basisFun ℂ (((Fin 3 → ZMod (L * (M * K'))) × (Fin 2 ⊕ Fin 2)) ×ₗ
              Fin 2)).prod bo).reindex toLex) (fun q ↦ Sum.elim (fun _ ↦ wW) wo (ofLex q))),
        (∀ z ∈ Set.univ.pi
            (fun _ : (Fin 3 → ZMod (M * K')) × κb ⊕ NoncentralFace (Fin 3) L (M * K') ↦
              Set.Icc (-p₀) p₀),
          val _ _ (x z) = secondEvaluation
            (LinearMap.inr ℂ (((Fin 3 → ZMod (L * (M * K'))) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2 → ℂ) E' ∘ₗ
              φ₀)
            (LinearMap.inr ℂ (((Fin 3 → ZMod (L * (M * K'))) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2 → ℂ) E' ∘ₗ
              φ) (fromCols P 0) (fromCols Pb 0) (fromCols 0 Q) (fromCols 0 Qb)
            (∑ Y ∈ 𝒴, chamberFiniteActivity chamberGamma w ρ (ZMod.torusCast _)
              (torusBlockIndex (L ^ k) (L * (M * K'))) m chamberGammaFive
              τf (torusBlockIndex L (M * K')) (expPhaseC q τc) q (1 / (L ^ k : ℕ))
              (blockPenaltyCoeff L k) α (L ^ k)
              (L : ℝ)⁻¹ (Complex.I • chamberGamma 1) (-(Complex.I • chamberGamma 1))
              (blockPenaltyCoeff L k) ((L ^ k : ℕ) * m) ((1 / (L ^ k : ℕ) : ℝ) ^ α) ν'
              (mₖ + chamberMassExtraction L k M K' ν' 𝓔)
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
                  (Fin 3 → ZMod (L * (M * K'))) 1) ν' (mₖ + chamberMassExtraction L k M K' ν' 𝓔)
                0)
              𝒳 (weakenedBasisFluctuation (L ^ k) L M (L * K') M K' k bE z)
              (ζ.1 + fun l ↦ ((CubicalCochain.seam (n := fun _ ↦ L ^ k * (L * (M * K'))) αχ
                (LatticeLink.equivCubicalCell l) : ℝ) : ℂ), ζ.2) Y)) →
        ∀ Φ : ((Fin 3 → ZMod (M * K')) × κb ⊕ NoncentralFace (Fin 3) L (M * K') → ℝ) →
          WeightedEven bo wo,
        (∀ z ∈ Set.univ.pi
            (fun _ : (Fin 3 → ZMod (M * K')) × κb ⊕ NoncentralFace (Fin 3) L (M * K') ↦
              Set.Icc (-p₀) p₀),
          val bo wo (Φ z) = berezinPartial
            (Pi.basisFun ℂ (((Fin 3 → ZMod (L * (M * K'))) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2))
            (ExteriorAlgebra.map
              (LinearMap.inl ℂ (((Fin 3 → ZMod (L * (M * K'))) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2 → ℂ) E')
              (IsNilpotent.exp (gaussianForm (1 : Matrix ((Fin 3 → ZMod (L * (M * K'))) ×
                (Fin 2 ⊕ Fin 2)) ((Fin 3 → ZMod (L * (M * K'))) × (Fin 2 ⊕ Fin 2)) ℂ))) *
              val _ _ (NormedSpace.exp (x z)))) →
        ∀ Ψ : Finset (Fin 3 → ZMod (L * K')) → WeightedEven bo wo,
        (∀ X ∈ connectedPolymers (L * K'), val bo wo (Ψ X) = ExteriorAlgebra.map (φ ∘ₗ pairMap Q Qb)
          (chamberActivityLogarithm w ρ L α bE M k K' m q αχ ν' 𝒳 p₀ wW wl τf τc 𝒴 Λp mₖ 𝓔 X
            ζ)) →
        ((Measure.pi fun _ : (Fin 3 → ZMod (M * K')) × κb ⊕ NoncentralFace (Fin 3) L (M * K') ↦
            ProbabilityTheory.gaussianReal 0 1) (Set.univ.pi fun _ ↦ Set.Icc (-p₀) p₀)).toReal⁻¹ •
          ∫ z in Set.univ.pi
              (fun _ : (Fin 3 → ZMod (M * K')) × κb ⊕ NoncentralFace (Fin 3) L (M * K') ↦
                Set.Icc (-p₀) p₀),
            Φ z ∂(Measure.pi fun _ ↦ ProbabilityTheory.gaussianReal 0 1) =
          NormedSpace.exp (∑ X ∈ connectedPolymers (L * K'), Ψ X) := by
  have hL3 : 3 ≤ L := le_trans (by norm_num) hL8
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hev⟩ :=
    exists_chargeCeiling_weightedCoeffNorm_chamberFiniteActivity_le_chamber w ρ hw hρ hw0 hw3 hρ1 L
      hL hL8 hα0 hα1 hθ0 hθ1 bE
  have hpow : ∀ᶠ M in Filter.map (L ^ ·) atTop, ∃ i, M = L ^ (i + 1) :=
    Filter.eventually_map.2 ((Filter.eventually_ge_atTop 1).mono fun j hj ↦
      ⟨j - 1, by rw [Nat.sub_add_cancel hj]⟩)
  refine fun κd hκ hLκ ↦ ((hev κd hκ hLκ).and hpow).mono fun M hM ↦ ?_
  intro _ ε hε hε'
  refine (hM.1 ε hε hε').elim fun ē hē ↦ ⟨ē, hē.1, fun e he heē ↦ ?_⟩
  intro k K' _ m q _ _ _ _ ν' 𝒳 p₀ _ wW wl _ _ hwW hK' hk τf τc Λc hfr hτcr hτcb hΛcL 𝒴 h𝒴
    hm0 hm1 θ₀ θ₁ CT hq hθ₀ hθ₁ h𝒳 hwW7 hwl hν' hν'M hCT Λp hΛp 𝒳' h𝒳' hp₀
  have H := hē.2 e he heē m q ν' 𝒳 p₀ wW wl hwW hK' hk τf τc Λc hfr hτcr hτcb hΛcL h𝒴 hm0 hm1
    hq hθ₀ hθ₁ h𝒳 hwW7 hwl hν' hν'M hCT hΛp h𝒳' hp₀
  intro αχ mₖ 𝓔 h𝓔 hn hm ζ hζ₁ hζ₂ E' J' _ _ _ _ bo wo _ _ φ₀ φ P Pb Q Qb x hx Φ hΦ Ψ hΨ
  obtain ⟨m₀, hm₀, hsupp, hF⟩ := H.2.2.2 αχ mₖ 𝓔 h𝓔 hn hm
  obtain rfl : chamberMassExtraction L k M K' ν' 𝓔 = m₀ :=
    chamberMassExtraction_eq_of_massCounterterm_eq ν' 𝓔 hm₀
  have hM1 : 1 ≤ M := NeZero.one_le
  have hnw := chamber_seam_noWrap (L := L) (M := M) (K' := K') hL3 hM1 hK'
  have hAn : Extraction.IsAnalyticOn (connectionDomain (ι := Fin 3) (L ^ k) (L * (M * K')) M
      ((L : ℝ) * M) θ (connectionThreshold e ε 1) (connectionThreshold e ε 2)
      (connectionThreshold e ε 3) (e ^ (-1 + 2 * ε)) (e ^ (-1 + 3 * ε)))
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
          (LatticeLink.equivCubicalCell l) : ℝ) : ℂ), ζ.2)) :=
    fun X S ↦ ((((isAnalyticOn_remainderFamily
      ((isAnalyticOn_extendFamily_of_mem_chamberActivitySpace hθ0 h𝓔).map
        (Function.ExtendByZero.linearMap ℂ ℂ (lexMap (Sum.inr :
          ActivityLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2) →
            FirstLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2)
              (Fin 3 → ZMod (L * (M * K')))))))).comp_sub_fst
      (fun l ↦ ((CubicalCochain.seam (n := fun _ ↦ L ^ k * (L * (M * K'))) αχ
        (LatticeLink.equivCubicalCell l) : ℝ) : ℂ))) X S).mono
      fun ζ' hζ' ↦ Set.mk_mem_prod (Extraction.sub_seam_mem_splitGaugeDomain (Set.mem_prod.1 hζ').1
        hnw αχ) (Set.mem_prod.1 hζ').2)
  have hV := fun (Y : Finset (Fin 3 → ZMod (L * K'))) (_ : Y ∈ 𝒴)
      (z : (∀ _ : (Fin 3 → ZMod (M * K')) × κb ⊕ NoncentralFace (Fin 3) L (M * K'),
        Set.Icc (-p₀) p₀)) ↦
    H.2.1 (mₖ + chamberMassExtraction L k M K' ν' 𝓔) _
      (localInteraction (fun x : ChamberSite (L ^ k * (L * (M * K'))) ↦
        cubeIndex (L ^ k * M) (L * K') x.1)
        (ordinaryGen (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2)
          (Fin 3 → ZMod (L * (M * K'))) 0)
        (ordinaryGen (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2)
          (Fin 3 → ZMod (L * (M * K'))) 1) ν' (mₖ + chamberMassExtraction L k M K' ν' 𝓔) 0) hAn
      (fun X ζ ↦ remainderFamily_mem_even _ _ _ (smallPolymers (L * K') L) ν'
        (polymerLiftSign (L ^ k * M) (L * K')) 0
        (fun X ζ ↦ map_mem_even _ (extendFamily_mem_even_of_mem_chamberActivitySpace h𝓔 X ζ)) X
        _)
      (fun X ↦ localInteraction_mem_even (fun _ ↦ Subalgebra.zero_mem _) _ X)
      ((ζ.1 + fun l ↦ ((CubicalCochain.seam (n := fun _ ↦ L ^ k * (L * (M * K'))) αχ
      (LatticeLink.equivCubicalCell l) : ℝ) : ℂ)), ζ.2) hζ₁ hζ₂ Y z
  have hFb := fun (Y : Finset (Fin 3 → ZMod (L * K'))) (hY : Y ∈ 𝒴)
      (z : (∀ _ : (Fin 3 → ZMod (M * K')) × κb ⊕ NoncentralFace (Fin 3) L (M * K'),
        Set.Icc (-p₀) p₀)) ↦
    hF ((ζ.1 + fun l ↦ ((CubicalCochain.seam (n := fun _ ↦ L ^ k * (L * (M * K'))) αχ
      (LatticeLink.equivCubicalCell l) : ℝ) : ℂ)), ζ.2) hζ₁ hζ₂ Y (h𝒴 Y hY) z
  have hx' := fun z (hz : z ∈ Set.univ.pi
      (fun _ : (Fin 3 → ZMod (M * K')) × κb ⊕ NoncentralFace (Fin 3) L (M * K') ↦
        Set.Icc (-p₀) p₀)) ↦
    (hx z hz).trans (DFunLike.congr_fun (secondEvaluation_inr_eq_map_prodMap φ₀ φ (fromCols P 0)
      (fromCols Pb 0) (fromCols 0 Q) (fromCols 0 Qb)) _)
  have hΨ' := fun X (hX : X ∈ connectedPolymers (L * K')) ↦ (hΨ X hX).trans
    (map_add_comp_pairMap_fromCols_of_mem_supportAlg φ₀ φ P Pb Q Qb
      (hsupp X ((ζ.1 + fun l ↦ ((CubicalCochain.seam (n := fun _ ↦ L ^ k * (L * (M * K'))) αχ
      (LatticeLink.equivCubicalCell l) : ℝ) : ℂ)), ζ.2))).symm
  obtain ⟨i, rfl⟩ := hM.2
  refine (exists_blk_chamber L k i K').elim fun blk hblk ↦ ?_
  refine (exists_lblk (L := L) (N := L ^ (i + 1) * K') (K := L * K') (M := L ^ (i + 1))
    (κb := κb)).elim fun lblk hlblk ↦ ?_
  exact inv_smul_setIntegral_eq_exp_sum_map_chamberFluctuationLogarithm _ _ _ _ _ _ _ _ _ _ _ _
    _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hwW blk lblk h𝒴 _ (by ring)
    (Nat.mul_pos (pow_pos (NeZero.pos L) _) (pow_pos (NeZero.pos L) _)) hblk hL (by ring) hlblk
    (c_X := sizeConst) (κ₀ := decay₀) (K₀ := count₀) rfl rfl rfl hκ he.le rfl H.1 hFb hΛp hV bo wo
    _ x hx' Φ hΦ Ψ hΨ'

end Frame

end AbelianGauge
