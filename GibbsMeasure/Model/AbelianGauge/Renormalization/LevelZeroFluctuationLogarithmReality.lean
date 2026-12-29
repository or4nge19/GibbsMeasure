/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.LevelZeroFiniteActivityReality
public import GibbsMeasure.Model.AbelianGauge.Renormalization.LevelZeroFluctuationLogarithm

/-!
# The reality of the level-zero connected logarithm `E_0^#`

NLM1, eq:rgnl-reality-symmetry (QED3.tex 31a47c5 l.12271–12275, proof l.12286–12299 and
l.12356–12386) at the first level `k = 0`: for the reality map `𝐊 = conj ∘ map (chamberReality ϰ)`
of RN1's `ϰ = γ₅ 𝖢` (l.8530–8537) and a real mass, `𝐊 E_0^#(X; -𝒜̄, -𝒞̄) = E_0^#(X; 𝒜, 𝒞)` at
every polymer and every connection pair. The proof is the source's: the local terms `F(Y)` satisfy
the vertex identity at the reflected box point
(`mapSemilinear_star_map_levelZeroFiniteActivity_neg_star`, with "invariance of the box under
sign reversal", l.12384, `measurePreserving_piCongrRight_iccNeg` and
`weakenedBasisFluctuation_piCongrRight_iccNeg_eq_neg_star`), and the fluctuation integral
commutes with the substitution `U = (1 ⊗ ϰ̄)ᵀ` of the fluctuation generators ("Wick pairings are
real and invariant under `W ↦ UW`, `W̄ ↦ (U⁻¹)ᵀ W̄`", l.12293–12294). At `k = 0` the fluctuation
Gaussian is the level-zero one, mode measure `1/48` (l.10990–10992), a real constant weight, which
the substitution `U` (`Uᵀ U = 1`) fixes.

## Main results

* `mapRingHom_map_fluctuationActivity_liftContinuous_pairMap_eq_const`: the two-point reality
  lemma of `E^#` at lifted local terms for the Gaussian of a constant real mode weight `c`
  (`c = 1` is `mapRingHom_map_fluctuationActivity_liftContinuous_pairMap_eq`; `c = 1/48` is the
  level-zero Gaussian).
* `chamberReality_comp_chamberReality`: `chamberReality κ` is an involution when `κ̄ κ̄ = 1`.
* `mapRingHom_map_chamberReality_levelZeroFluctuationLogarithm_neg_star`,
  `isRealFamily_levelZeroFluctuationLogarithm`: eq:rgnl-reality-symmetry for `E_0^#` at the chamber
  data, `Γ = γ₅`, the source's phase map `τ = nestedPhaseMap p' L' k lift` and a real mass `m'`,
  for every other datum and on every domain. No other hypothesis.
* `exists_levelZeroFiniteActivity_realityData`: witness of the hypothesis set `{hm', hZ}` of
  `mapSemilinear_star_map_levelZeroFiniteActivity_neg_star` with a nonzero mass and a nonzero
  photon field; `levelZeroFiniteActivity_realityData_box`: the same hypothesis set at the source's
  box points (the instance used for `E_0^#`).

## References

* [NL1] *Nonlinear renormalization step* (QED3.tex at 31a47c5), prop:rgnl-symmetries
  (l.12255–12276), proof (l.12279–12386); l.10990–10992 (the level-zero Gaussian).
* [RN1] *Renormalization step*, §2.1–2.2 (QED3.tex l.8526–8644).
-/

@[expose] public section

noncomputable section

open Finset Function Matrix ExteriorAlgebra LatticeGauge LatticeGauge.Abelian CubicalCell
  Parametrix ChamberDirac AffineSignedPerm
open scoped Kronecker

namespace AbelianGauge

section TwoPointConst

open ExteriorAlgebra ExteriorAlgebra.WeightedEven MeasureTheory

variable {κ G Lb T : Type*} [Fintype κ] [LinearOrder κ] [Fintype G] [LinearOrder G]
  (w : G → ℝ) (wW : ℝ) [Fact (∀ q, 0 < Sum.elim (fun _ ↦ wW) w (ofLex q : (κ ×ₗ Fin 2) ⊕ G))]
  {Ω : Lb → Type*} [∀ l, TopologicalSpace (Ω l)] [Fact (∀ j, 0 < w j)] [Fintype Lb]
  [∀ l, CompactSpace (Ω l)] [∀ l, MeasurableSpace (Ω l)] [∀ l, BorelSpace (Ω l)]
  [∀ l, SecondCountableTopology (Ω l)] (μ : ∀ l, Measure (Ω l))
  [∀ l, IsProbabilityMeasure (μ l)] {n : ℕ} [Fintype T]

/-- **The reality map between two points of `E^#` at a constant real Gaussian weight** (the
constant-weight form of `mapRingHom_map_fluctuationActivity_liftContinuous_pairMap_eq`, which is
the case `c = 1`; QED3.tex 31a47c5 l.12293–12294, "Wick pairings are real and invariant under
`W ↦ UW`, `W̄ ↦ (U⁻¹)ᵀ W̄`", at the level-zero Gaussian of mode measure `1/48`, l.10990–10992):
for the fluctuation Gaussian `∑ₜ c W̄ₜ Wₜ` of a real constant `c̄ = c`, a contragredient fermion
substitution `P`, `Q` (`Q Pᵀ = 1`, which fixes `c ⟨W̄, W⟩`: `Q (c 1) Pᵀ = c 1`), a
measure-preserving homeomorphism `σ` of the box variables and two points `ζ'`, `ζ`, if
`star_* (pairMap P Q × kr)_* F(ζ'; t, σ Φ) = F(ζ; t, Φ)` for every `t` and `Φ`, then
`𝐊 E^#(X; ζ') = E^#(X; ζ)` for `𝐊 = conj ∘ map kr` (`mapRingHom_map_fluctuationActivity_eq`,
`WeightedEven.val_liftContinuous_comp_homeomorph`). -/
theorem mapRingHom_map_fluctuationActivity_liftContinuous_pairMap_eq_const {D : Type*}
    (c : ℂˣ) (hc : star (c : ℂ) = c) (P Q : Matrix κ κ ℂ) (hPQ : Q * P.transpose = 1)
    (kr : (G → ℂ) ≃ₗ[ℂ] (G → ℂ)) (σ : (∀ l, Ω l) ≃ₜ (∀ l, Ω l))
    (hσ : MeasurePreserving σ (Measure.pi μ) (Measure.pi μ)) (sup : T → Finset (Fin 3 → ZMod n))
    (F : D → T → (∀ l, Ω l) → ExteriorAlgebra ℂ ((κ ×ₗ Fin 2 → ℂ) × (G → ℂ)))
    (Λ : Finset (Finset (Fin 3 → ZMod n))) (X : Finset (Fin 3 → ZMod n)) {ζ ζ' : D}
    (hF : ∀ t Φ, mapSemilinear (starLinearEquiv ℂ :
        ((κ ×ₗ Fin 2 → ℂ) × (G → ℂ)) ≃ₗ⋆[ℂ] ((κ ×ₗ Fin 2 → ℂ) × (G → ℂ))).toLinearMap
      (map ((pairMap P Q).prodMap (kr : (G → ℂ) →ₗ[ℂ] (G → ℂ))) (F ζ' t (σ Φ))) = F ζ t Φ) :
    mapRingHom (starRingEnd ℂ) (map (kr : (G → ℂ) →ₗ[ℂ] (G → ℂ))
        (fluctuationActivity (Pi.basisFun ℂ G) w wW (fun _ ↦ c) μ sup
          (fun ζ t ↦ liftContinuous _ _ (F ζ t)) Λ X ζ')) =
      fluctuationActivity (Pi.basisFun ℂ G) w wW (fun _ ↦ c) μ sup
        (fun ζ t ↦ liftContinuous _ _ (F ζ t)) Λ X ζ := by
  have hdet : LinearMap.det (pairMap P Q) = 1 := det_pairMap_of_mul_transpose hPQ
  have hh : map (pairMap P Q) (gaussianForm (Matrix.diagonal fun t : κ ↦
      (((fun _ ↦ c) : κ → ℂˣ) t : ℂ))) =
      gaussianForm (Matrix.diagonal fun t : κ ↦ (((fun _ ↦ c) : κ → ℂˣ) t : ℂ)) := by
    have h1 : (Matrix.diagonal fun t : κ ↦ (((fun _ ↦ c) : κ → ℂˣ) t : ℂ)) =
        (c : ℂ) • (1 : Matrix κ κ ℂ) := (Matrix.smul_one_eq_diagonal _).symm
    rw [h1, map_pairMap_gaussianForm, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, hPQ]
  let h := (pairMap P Q).equivOfDetNeZero (by rw [hdet]; exact one_ne_zero)
  let Pm := mapAlgEquiv (((Pi.basisFun ℂ (κ ×ₗ Fin 2)).prod (Pi.basisFun ℂ G)).reindex toLex)
    (fun q ↦ Sum.elim (fun _ ↦ wW) w (ofLex q)) (h.prodCongr kr)
  let K := starEquiv (((Pi.basisFun ℂ (κ ×ₗ Fin 2)).prod (Pi.basisFun ℂ G)).reindex toLex)
    (fun q ↦ Sum.elim (fun _ ↦ wW) w (ofLex q))
  let θ : ExteriorAlgebra ℂ ((κ ×ₗ Fin 2 → ℂ) × (G → ℂ)) →
      ExteriorAlgebra ℂ ((κ ×ₗ Fin 2 → ℂ) × (G → ℂ)) := fun x ↦
    mapSemilinear (starLinearEquiv ℂ :
        ((κ ×ₗ Fin 2 → ℂ) × (G → ℂ)) ≃ₗ⋆[ℂ] ((κ ×ₗ Fin 2 → ℂ) × (G → ℂ))).toLinearMap
      (map ((h : (κ ×ₗ Fin 2 → ℂ) →ₗ[ℂ] _).prodMap (kr : (G → ℂ) →ₗ[ℂ] (G → ℂ))) x)
  have hinj : Function.Injective θ := by
    intro x y hxy
    have h1 := congrArg (mapSemilinear (starLinearEquiv ℂ :
        ((κ ×ₗ Fin 2 → ℂ) × (G → ℂ)) ≃ₗ⋆[ℂ] ((κ ×ₗ Fin 2 → ℂ) × (G → ℂ))).toLinearMap) hxy
    simp only [θ, mapSemilinear_star_mapSemilinear_star] at h1
    have h2 := congrArg (ExteriorAlgebra.map
      ((h.symm : (κ ×ₗ Fin 2 → ℂ) →ₗ[ℂ] (κ ×ₗ Fin 2 → ℂ)).prodMap
        (kr.symm : (G → ℂ) →ₗ[ℂ] (G → ℂ)))) h1
    have hc' : ((h.symm : (κ ×ₗ Fin 2 → ℂ) →ₗ[ℂ] (κ ×ₗ Fin 2 → ℂ)).prodMap
        (kr.symm : (G → ℂ) →ₗ[ℂ] (G → ℂ))) ∘ₗ ((h : (κ ×ₗ Fin 2 → ℂ) →ₗ[ℂ] _).prodMap
          (kr : (G → ℂ) →ₗ[ℂ] (G → ℂ))) = LinearMap.id :=
      LinearMap.ext fun v ↦ by simp
    rwa [← AlgHom.comp_apply, ExteriorAlgebra.map_comp_map, ← AlgHom.comp_apply,
      ExteriorAlgebra.map_comp_map, hc', ExteriorAlgebra.map_id, AlgHom.id_apply,
      AlgHom.id_apply] at h2
  refine mapRingHom_map_fluctuationActivity_eq w wW (fun _ ↦ c) μ h hh hdet (fun _ ↦ hc) kr
    σ hσ sup _ Λ X fun t _ Φ ↦ ?_
  have key := val_liftContinuous_comp_homeomorph _ _
    (Pm.toContinuousLinearEquiv.trans K).toHomeomorph (θ := θ) (fun _ ↦ rfl) hinj
    (by simp only [θ, map_zero]) σ.symm
    (f := F ζ' t) (f' := F ζ t) (fun x ↦ by
      rw [← hF t (σ.symm x), Homeomorph.apply_symm_apply]
      rfl) (σ Φ)
  rw [Homeomorph.symm_apply_apply] at key
  exact key.symm

end TwoPointConst

open Extraction ExteriorAlgebra ExteriorAlgebra.WeightedEven MeasureTheory

section Involution

/-- **The reality map of the chamber legs is an involution** when `κ̄ κ̄ = 1` (for RN1's
`ϰ = γ₅ 𝖢`: `ϰ̄ = ϰ`, `ϰϰ = 1`, `chamberReality_spec`): `legSpinSubst_comp`,
`legSpinSubst_one_one`. -/
theorem chamberReality_comp_chamberReality {N sc : ℕ} {s : Type*} [Fintype s] [DecidableEq s]
    {κ : Matrix s s ℂ} (hκ : κ.map star * κ.map star = 1) :
    chamberReality (N := N) (sc := sc) κ ∘ₗ chamberReality κ = LinearMap.id := by
  rw [chamberReality, legSpinSubst_comp, mul_one]
  have h : (fun ω : Fin 2 ↦ ![κ.map star, κ.map star] ω *
      ![κ.map star, κ.map star] ((1 : Equiv.Perm (Fin 2)) ω)) = fun _ ↦ 1 := by
    funext ω
    fin_cases ω <;> exact hκ
  rw [h, legSpinSubst_one_one]

/-- **`ϰ̄ ϰ̄ = 1` for RN1's `ϰ = γ₅ (i γ₂)`** (`chamberReality_spec`: `ϰϰ = 1`). -/
theorem chamberReality_map_star_mul_map_star :
    (chamberGammaFive * (Complex.I • chamberGamma 1)).map star *
      (chamberGammaFive * (Complex.I • chamberGamma 1)).map star = 1 := by
  obtain ⟨h1, -, -, -, -⟩ := chamberReality_spec
  rw [map_star_eq_map_starRingEnd, ← Matrix.map_mul, h1,
    Matrix.map_one _ (map_zero _) (map_one _)]

/-- **`(1 ⊗ ϰ̄)ᵀ` is orthogonal** on the chamber modes of any site set (`Q Pᵀ = 1` for the
substitution `U = (1 ⊗ ϰ̄)ᵀ` of the fluctuation generators; `ϰᵀ = ϰ`, `ϰϰ = 1`). -/
theorem one_kronecker_chamberReality_transpose_mul_transpose (V : Type*) [Fintype V]
    [DecidableEq V] :
    ((1 : Matrix V V ℂ) ⊗ₖ
      (chamberGammaFive * (Complex.I • chamberGamma 1)).map (starRingEnd ℂ))ᵀ *
      (((1 : Matrix V V ℂ) ⊗ₖ
        (chamberGammaFive * (Complex.I • chamberGamma 1)).map (starRingEnd ℂ))ᵀ)ᵀ = 1 := by
  obtain ⟨h1, -, -, -, hϰt⟩ := chamberReality_spec
  rw [transpose_transpose, ← kroneckerMap_transpose, transpose_one, ← mul_kronecker_mul,
    Matrix.one_mul, ← transpose_map, ← Matrix.map_mul, hϰt, h1,
    Matrix.map_one _ (map_zero _) (map_one _), one_kronecker_one]

end Involution

section LevelZeroLogarithm

variable {L M K K' sc : ℕ} [NeZero L] [NeZero M] [NeZero K] [NeZero K']

/-- **[NL1, eq:rgnl-reality-symmetry] for `E_0^#`** (QED3.tex 31a47c5 l.12271–12275 at `k = 0`,
proof l.12286–12299 and l.12356–12386: the vertex identity of `F(Y)` at the reflected box point,
"invariance of the box under sign reversal, and weighted integration", l.12383–12385): at the
chamber spin matrices, `Γ = γ₅`, RN1's `ϰ = γ₅ (i γ₂)`, the source's phase map
`τ = nestedPhaseMap p' L' k lift` (the step's `τ` is the instance `p' = torusCast`, `L' = L`,
`k = 1`, `lift = torusLift`) and a real mass `m̄' = m'`, the reality map
`𝐊 = conj ∘ map (chamberReality ϰ)` carries the level-zero connected logarithm at `-ζ̄` to its
value at `ζ`: `𝐊 E_0^#(X; -𝒜̄, -𝒞̄) = E_0^#(X; 𝒜, 𝒞)`, for every lattice embedding `p`, block map
`β`, block side `ℓ`, mass `m`, `b_L`, `q`, `α`, polymer set `𝒳`, basis `b`, box half-width `p₀`,
leg weights, polymer families `𝒴`, `Λ`, polymer `X` and connection pair `ζ`. No other hypothesis.
The level-zero Gaussian (mode weight `1/48`, real) is fixed by `U = (1 ⊗ ϰ̄)ᵀ`
(`mapRingHom_map_fluctuationActivity_liftContinuous_pairMap_eq_const`), the box reflection
`Φ ↦ -Φ` preserves the box laws (`measurePreserving_piCongrRight_iccNeg`) and carries the photon
field to `-Z̄` at real parameters (`weakenedBasisFluctuation_piCongrRight_iccNeg_eq_neg_star`),
where the vertex identity of `F(Y)` holds
(`mapSemilinear_star_map_levelZeroFiniteActivity_neg_star`). -/
theorem mapRingHom_map_chamberReality_levelZeroFluctuationLogarithm_neg_star
    [LinearOrder (ActivityLeg (L ^ 0 * (L * (M * K'))) sc (Fin 2 ⊕ Fin 2))]
    [LinearOrder (ChamberSite (L ^ 0 * (L * (M * K'))) × (Fin 2 ⊕ Fin 2))] (w : Fin 4 → ℝ)
    (ρ : ℝ) (p : (Fin 3 → ℤ) →+ (Fin 3 → ZMod (L ^ 0 * (L * (M * K'))))) {B₀ : Type*}
    [DecidableEq B₀] (β : (Fin 3 → ZMod (L ^ 0 * (L * (M * K')))) → B₀) (ℓ : ℕ) [NeZero ℓ]
    (m bL : ℝ) (p' : (Fin 3 → ℤ) →+ (Fin 3 → ZMod (L ^ 0 * (L * (M * K'))))) (L' k : ℕ)
    (lift : (Fin 3 → ZMod (L ^ 0 * (L * (M * K')))) → Fin 3 → ℤ) (q α : ℝ) {m' : ℂ}
    (hm' : starRingEnd ℂ m' = m') (𝒳 : Finset (Finset (Fin 3 → ZMod K))) {κb : Type*}
    [Fintype κb] (b : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L)) (p₀ : ℝ)
    [Fact (0 < p₀)] (wl : ActivityLeg (L ^ 0 * (L * (M * K'))) sc (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 → ℝ)
    [Fact (∀ j, 0 < wl j)]
    [Fact (∀ g, 0 < Sum.elim (fun _ ↦ Real.sqrt 48) wl
      (ofLex g : ((ChamberSite (L ^ 0 * (L * (M * K'))) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2) ⊕ _))]
    (𝒴 Λ : Finset (Finset (Fin 3 → ZMod K))) (X : Finset (Fin 3 → ZMod K))
    (ζ : (LatticeLink (Fin 3 → ZMod (L ^ 0 * (L * (M * K')))) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod (L ^ 0 * (L * (M * K')))) (Fin 3) → ℂ)) :
    mapRingHom (starRingEnd ℂ) (map (chamberReality
        (chamberGammaFive * (Complex.I • chamberGamma 1)))
      (levelZeroFluctuationLogarithm chamberGamma w ρ p β ℓ m chamberGammaFive bL
        (nestedPhaseMap p' L' k lift) q α m' 𝒳 b p₀ wl 𝒴 Λ X (-star ζ))) =
      levelZeroFluctuationLogarithm chamberGamma w ρ p β ℓ m chamberGammaFive bL
        (nestedPhaseMap p' L' k lift) q α m' 𝒳 b p₀ wl 𝒴 Λ X ζ := by
  have hS := chamberReality_comp_chamberReality (N := L ^ 0 * (L * (M * K'))) (sc := sc)
    chamberReality_map_star_mul_map_star
  have hc : star ((Units.mk0 (48⁻¹ : ℂ) inv_fortyEight_ne_zero : ℂˣ) : ℂ) =
      (Units.mk0 (48⁻¹ : ℂ) inv_fortyEight_ne_zero : ℂˣ) := by
    rw [Units.val_mk0, Complex.star_def, map_inv₀, map_ofNat]
  unfold levelZeroFluctuationLogarithm
  exact mapRingHom_map_fluctuationActivity_liftContinuous_pairMap_eq_const wl (Real.sqrt 48)
    (fun _ ↦ ProbabilityTheory.boxGaussian p₀) (Units.mk0 (48⁻¹ : ℂ) inv_fortyEight_ne_zero) hc
    ((1 : Matrix (ChamberSite (L ^ 0 * (L * (M * K')))) (ChamberSite (L ^ 0 * (L * (M * K'))))
      ℂ) ⊗ₖ (chamberGammaFive * (Complex.I • chamberGamma 1)).map (starRingEnd ℂ))ᵀ
    ((1 : Matrix (ChamberSite (L ^ 0 * (L * (M * K')))) (ChamberSite (L ^ 0 * (L * (M * K'))))
      ℂ) ⊗ₖ (chamberGammaFive * (Complex.I • chamberGamma 1)).map (starRingEnd ℂ))ᵀ
    (by convert one_kronecker_chamberReality_transpose_mul_transpose
          (ChamberSite (L ^ 0 * (L * (M * K')))))
    (LinearEquiv.ofLinearMap _ _ hS hS)
    (Homeomorph.piCongrRight fun _ ↦ ProbabilityTheory.iccNeg p₀)
    (ProbabilityTheory.measurePreserving_piCongrRight_iccNeg Fact.out)
    (Subtype.val : 𝒴 → Finset (Fin 3 → ZMod K))
    (fun (b' : Bool) (Y : 𝒴)
      (z : (Fin 3 → ZMod (M * K')) × κb ⊕ NoncentralFace (Fin 3) L (M * K') →
        Set.Icc (-p₀) p₀) ↦ cond b'
      (levelZeroFiniteActivity chamberGamma w ρ p β ℓ m chamberGammaFive bL
        (nestedPhaseMap p' L' k lift) q α L m'
        (weakenedBasisFluctuation (L ^ 0) L M K M K' 0 b fun c ↦ (z c : ℝ)) 𝒳 (-star ζ) Y)
      (levelZeroFiniteActivity chamberGamma w ρ p β ℓ m chamberGammaFive bL
        (nestedPhaseMap p' L' k lift) q α L m'
        (weakenedBasisFluctuation (L ^ 0) L M K M K' 0 b fun c ↦ (z c : ℝ)) 𝒳 ζ Y))
    Λ X (ζ' := true) (ζ := false)
    (fun Y Φ ↦ mapSemilinear_star_map_levelZeroFiniteActivity_neg_star w ρ p β ℓ m bL p' L' k
      lift q α L hm' _ _
      (fun _ hσ' ↦ weakenedBasisFluctuation_piCongrRight_iccNeg_eq_neg_star (L ^ 0) L M K M K' 0
        b Φ hσ') 𝒳 ζ Y)

/-- **[NL1, eq:rgnl-reality-symmetry] for `E_0^#` as a real family** (QED3.tex 31a47c5
l.12271–12275 at `k = 0`): under the data of
`mapRingHom_map_chamberReality_levelZeroFluctuationLogarithm_neg_star` (chamber data, the source's
phase map, a real mass), `E_0^#` is real for `𝐊 = conj ∘ map (chamberReality ϰ)` on every
domain (`IsRealFamily`). -/
theorem isRealFamily_levelZeroFluctuationLogarithm
    [LinearOrder (ActivityLeg (L ^ 0 * (L * (M * K'))) sc (Fin 2 ⊕ Fin 2))]
    [LinearOrder (ChamberSite (L ^ 0 * (L * (M * K'))) × (Fin 2 ⊕ Fin 2))] (w : Fin 4 → ℝ)
    (ρ : ℝ) (p : (Fin 3 → ℤ) →+ (Fin 3 → ZMod (L ^ 0 * (L * (M * K'))))) {B₀ : Type*}
    [DecidableEq B₀] (β : (Fin 3 → ZMod (L ^ 0 * (L * (M * K')))) → B₀) (ℓ : ℕ) [NeZero ℓ]
    (m bL : ℝ) (p' : (Fin 3 → ℤ) →+ (Fin 3 → ZMod (L ^ 0 * (L * (M * K'))))) (L' k : ℕ)
    (lift : (Fin 3 → ZMod (L ^ 0 * (L * (M * K')))) → Fin 3 → ℤ) (q α : ℝ) {m' : ℂ}
    (hm' : starRingEnd ℂ m' = m') (𝒳 : Finset (Finset (Fin 3 → ZMod K))) {κb : Type*}
    [Fintype κb] (b : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L)) (p₀ : ℝ)
    [Fact (0 < p₀)] (wl : ActivityLeg (L ^ 0 * (L * (M * K'))) sc (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 → ℝ)
    [Fact (∀ j, 0 < wl j)]
    [Fact (∀ g, 0 < Sum.elim (fun _ ↦ Real.sqrt 48) wl
      (ofLex g : ((ChamberSite (L ^ 0 * (L * (M * K'))) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2) ⊕ _))]
    (𝒴 Λ : Finset (Finset (Fin 3 → ZMod K)))
    (dom : Set ((LatticeLink (Fin 3 → ZMod (L ^ 0 * (L * (M * K')))) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod (L ^ 0 * (L * (M * K')))) (Fin 3) → ℂ))) :
    IsRealFamily (chamberReality (chamberGammaFive * (Complex.I • chamberGamma 1))) dom
      (levelZeroFluctuationLogarithm chamberGamma w ρ p β ℓ m chamberGammaFive bL
        (nestedPhaseMap p' L' k lift) q α m' 𝒳 b p₀ wl 𝒴 Λ) := fun X ζ _ ↦
  mapRingHom_map_chamberReality_levelZeroFluctuationLogarithm_neg_star w ρ p β ℓ m bL p' L' k
    lift q α hm' 𝒳 b p₀ wl 𝒴 Λ X ζ

end LevelZeroLogarithm

section Witness

variable {N K K' : ℕ}

/-- **Witness of the hypothesis set `{hm', hZ}` of
`mapSemilinear_star_map_levelZeroFiniteActivity_neg_star`** (a real mass and photon fields with
`Z'(σ') = -Z̄(σ')` at real `σ'`), with a NONZERO mass and a nowhere-zero photon field: `m' = 1`
and the constant fields `Z = Z' = i` (`-conj i = i`). -/
theorem exists_levelZeroFiniteActivity_realityData :
    ∃ (m' : ℂ) (Zf Zf' : ((Fin 3 → ZMod K) ⊕ (Fin 3 → ZMod K') → ℂ) →
        LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℂ),
      m' ≠ 0 ∧ (∀ σ' l, Zf σ' l ≠ 0) ∧ starRingEnd ℂ m' = m' ∧
        ∀ σ', star σ' = σ' → Zf' σ' = -star (Zf σ') := by
  refine ⟨1, fun _ _ ↦ Complex.I, fun _ _ ↦ Complex.I, one_ne_zero,
    fun _ _ ↦ Complex.I_ne_zero, map_one _, fun _ _ ↦ ?_⟩
  funext l
  simp [Complex.conj_I]

/-- **The hypothesis `hZ` at the source's box points** (the instance used for `E_0^#`,
`mapRingHom_map_chamberReality_levelZeroFluctuationLogarithm_neg_star`): the photon fields
`Z' = Z(·; -Φ)`, `Z = Z(·; Φ)` of the reflected and the original box point satisfy
`Z'(σ') = -Z̄(σ')` at every real `σ'`, for every box point `Φ`
(`weakenedBasisFluctuation_piCongrRight_iccNeg_eq_neg_star` at `k = 0`). -/
theorem levelZeroFiniteActivity_realityData_box {L M : ℕ} [NeZero L] [NeZero M] [NeZero K]
    [NeZero K']
    {κb : Type*} [Fintype κb] (b : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L))
    {p₀ : ℝ} (Φ : (Fin 3 → ZMod (M * K')) × κb ⊕ NoncentralFace (Fin 3) L (M * K') →
      Set.Icc (-p₀) p₀) (σ' : (Fin 3 → ZMod K) ⊕ (Fin 3 → ZMod K') → ℂ) (hσ' : star σ' = σ') :
    weakenedBasisFluctuation (L ^ 0) L M K M K' 0 b
        (fun c ↦ ((Homeomorph.piCongrRight (fun _ ↦ ProbabilityTheory.iccNeg p₀) Φ c : ℝ))) σ' =
      -star (weakenedBasisFluctuation (L ^ 0) L M K M K' 0 b (fun c ↦ (Φ c : ℝ)) σ') :=
  weakenedBasisFluctuation_piCongrRight_iccNeg_eq_neg_star (L ^ 0) L M K M K' 0 b Φ hσ'

end Witness

end AbelianGauge
