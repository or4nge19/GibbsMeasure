/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberLevelZeroStepLogIdentity
public import GibbsMeasure.Mathlib.LinearAlgebra.ExteriorAlgebra.PartialBerezinExp

/-!
# Route item B3 at the evaluation itself at level zero: the fluctuation factor of the step

QED3.tex 31a47c5 l.12807–12817 at `k = 0`, in the proof of thm:rgnl-current-step: the exponent of
the fluctuation integral splits as `R(Ψ^f) = I(Ψ^c) + V_0^x`, so
`∫ dμ_I(W) dμ̂_0(ζ) e^{R(Ψ^f)} = e^{I(Ψ^c)} Ξ_0^x` with `Ξ_0^x = exp{Σ_X ev E_0^#(X)}`; the
level-zero twin of
`exists_chargeCeiling_inv_smul_setIntegral_berezinPartial_eq_exp_mul_exp_chamberStep` (`k ≥ 1`).
At level zero the block integration's generators are the counting ones (unit Gaussian, the
substitution `Ψ^f = Ψ^c + 48 F⁻¹ W`), lane C9's are the print's (mode measure `1/48`); they are
identified by the rescaling `R_48 : W ↦ 48 W`, `W̄ ↦ W̄` (`ChamberLevelZeroStepShift`), written
out in every statement here. No norm statement is made: `R_48` does not preserve the weighted
coefficient norms off the balanced sector (weight `√48` on `W` and `W̄` against `48` on `W` and `1`
on `W̄`).

* `ExteriorAlgebra.map_pairMap_smul_one_map_pairMap_smul_one`: the rescalings `R_c`, `R_{c'}` with
  `c c' = 1` are inverse to each other.
* `ExteriorAlgebra.WeightedEven.smul_setIntegral_eq_mul_exp_of_map_fortyEight`: the normalised set
  integral of a partial Berezin integral whose exponent is `R_48 v + (inr ∘ φ)_* y_T`, given the
  value of the normalised set integral of the Berezin integrals of `R_48 exp x` with `val x = v`
  (no premise; the element `x` is constructed by the inverse rescaling).
* `AbelianGauge.inv_smul_setIntegral_berezinPartial_eq_exp_sum_mul_exp_levelZero`: route item B3
  at `ev` itself and the fluctuation factor at level zero, a REDUCTION on `h𝒴`, `hΓ₀`, `hFb` and
  the constant conditions.

## References

* QED3.tex 31a47c5: l.12752–12817, l.10733–10741, l.10838–10849, l.10989–10995, l.11994–12031.
-/

@[expose] public section

noncomputable section

open Finset MeasureTheory ExteriorAlgebra

namespace ExteriorAlgebra

section Rescaling

variable {G N : Type*} [Fintype G] [LinearOrder G] [AddCommGroup N] [Module ℂ N]

/-- **The rescalings `R_c` and `R_{c'}` with `c c' = 1` are inverse**: for
`R_c = pairMap (c • 1) 1 × id` (`W ↦ c W`, `W̄ ↦ W̄`), `R_c (R_{c'} x) = x`. -/
theorem map_pairMap_smul_one_map_pairMap_smul_one {dG : DecidableEq G} {c c' : ℂ}
    (h : c * c' = 1) (x : ExteriorAlgebra ℂ ((G ×ₗ Fin 2 → ℂ) × N)) :
    ExteriorAlgebra.map ((pairMap (c • (1 : Matrix G G ℂ)) 1).prodMap (LinearMap.id : N →ₗ[ℂ] N))
        (ExteriorAlgebra.map ((pairMap (c' • (1 : Matrix G G ℂ)) 1).prodMap LinearMap.id) x) =
      x := by
  obtain rfl : dG = fun a b ↦ LinearOrder.toDecidableEq a b := Subsingleton.elim _ _
  rw [← AlgHom.comp_apply, ExteriorAlgebra.map_comp_map, LinearMap.prodMap_comp,
    pairMap_comp_pairMap, Matrix.smul_mul, Matrix.one_mul, smul_smul, h, one_smul,
    Matrix.one_mul, pairMap_one_one, LinearMap.id_comp, LinearMap.prodMap_id,
    ExteriorAlgebra.map_id, AlgHom.id_apply]

end Rescaling

namespace WeightedEven

variable {G M N I K : Type*} [Fintype G] [LinearOrder G] [AddCommGroup M] [Module ℂ M]
  [AddCommGroup N] [Module ℂ N] [Fintype I] [LinearOrder I] [Fintype K] [LinearOrder K]

/-- **The fluctuation factor through the rescaling `R_48`** (the algebra of QED3.tex 31a47c5
l.12807–12817 between the counting generators of a block integration and generators of mode
measure `1/48`): if on `S` the substituted exponent is `σ_* y = R_48 v + (inr ∘ φ)_* y_T`
(`R_48 = pairMap (48 • 1) 1 × id`), `u = φ_* y_T`, `Φ = ∫_W (a · σ_* exp y)`, and every `x` of
the weighted even algebra with weight `√48` on `W` and `val x = v` on `S` gives, for every `Φ'`
with `Φ' = ∫_W (a · R_48 exp x)` on `S`, `c ∫_S Φ' = E`, then `c ∫_S Φ = E · exp u`. No premise:
the element `x` is constructed (`R_{1/48}` of the element of
`smul_setIntegral_eq_mul_exp_of_forall`), and the exponential commutes with `R_48`
(`val_exp_eq_map_val_exp`). No norm statement. -/
theorem smul_setIntegral_eq_mul_exp_of_map_fortyEight {dG : DecidableEq G}
    (bM : Module.Basis I ℂ M) (wM : I → ℝ) [Fact (∀ i, 0 < wM i)]
    (bN : Module.Basis K ℂ N) (wN : K → ℝ) [Fact (∀ i, 0 < wN i)]
    [Fact (∀ q, 0 < Sum.elim (fun _ ↦ Real.sqrt 48) wN (ofLex q : (G ×ₗ Fin 2) ⊕ K))]
    (σ : M →ₗ[ℂ] (G ×ₗ Fin 2 → ℂ) × N) (φ : M →ₗ[ℂ] N) {Ω : Type*} [MeasurableSpace Ω]
    (ν : Measure Ω) {S : Set Ω} (hS : MeasurableSet S)
    (a : ExteriorAlgebra ℂ ((G ×ₗ Fin 2 → ℂ) × N)) (y : Ω → WeightedEven bM wM)
    (yT : WeightedEven bM wM) (u : WeightedEven bN wN) (hu : val bN wN u = map φ (val bM wM yT))
    (Φ : Ω → WeightedEven bN wN)
    (hΦ : ∀ z ∈ S, val bN wN (Φ z) = berezinPartial (Pi.basisFun ℂ (G ×ₗ Fin 2))
      (a * ExteriorAlgebra.map σ (val bM wM (NormedSpace.exp (y z)))))
    (v : Ω → ExteriorAlgebra ℂ ((G ×ₗ Fin 2 → ℂ) × N))
    (hv : ∀ z ∈ S, ExteriorAlgebra.map σ (val bM wM (y z)) =
      ExteriorAlgebra.map ((pairMap ((48 : ℂ) • (1 : Matrix G G ℂ)) 1).prodMap LinearMap.id)
          (v z) +
        ExteriorAlgebra.map (LinearMap.inr ℂ (G ×ₗ Fin 2 → ℂ) N ∘ₗ φ) (val bM wM yT))
    (c : ℝ) (E : WeightedEven bN wN)
    (H : ∀ x : Ω → WeightedEven (((Pi.basisFun ℂ (G ×ₗ Fin 2)).prod bN).reindex toLex)
        (fun q ↦ Sum.elim (fun _ ↦ Real.sqrt 48) wN (ofLex q)),
      (∀ z ∈ S, val _ _ (x z) = v z) →
      ∀ Φ' : Ω → WeightedEven bN wN, (∀ z ∈ S, val bN wN (Φ' z) =
        berezinPartial (Pi.basisFun ℂ (G ×ₗ Fin 2)) (a * ExteriorAlgebra.map
          ((pairMap ((48 : ℂ) • (1 : Matrix G G ℂ)) 1).prodMap LinearMap.id)
            (val _ _ (NormedSpace.exp (x z))))) →
      c • ∫ z in S, Φ' z ∂ν = E) :
    c • ∫ z in S, Φ z ∂ν = E * NormedSpace.exp u := by
  refine smul_setIntegral_eq_mul_exp_of_forall bM wM (Pi.basisFun ℂ (G ×ₗ Fin 2))
    (((Pi.basisFun ℂ (G ×ₗ Fin 2)).prod bN).reindex toLex)
    (fun q ↦ Sum.elim (fun _ ↦ Real.sqrt 48) wN (ofLex q)) bN wN σ φ ν hS a y yT u hu Φ hΦ c E
    fun x hx Φ' hΦ' ↦ ?_
  let ρ : WeightedEven (((Pi.basisFun ℂ (G ×ₗ Fin 2)).prod bN).reindex toLex)
      (fun q ↦ Sum.elim (fun _ ↦ Real.sqrt 48) wN (ofLex q)) →ₐ[ℂ]
      WeightedEven (((Pi.basisFun ℂ (G ×ₗ Fin 2)).prod bN).reindex toLex)
        (fun q ↦ Sum.elim (fun _ ↦ Real.sqrt 48) wN (ofLex q)) :=
    ((ExteriorAlgebra.map ((pairMap ((48 : ℂ)⁻¹ • (1 : Matrix G G ℂ)) 1).prodMap
      (LinearMap.id : N →ₗ[ℂ] N))).comp (val _ _)).codRestrict
      (CliffordAlgebra.even (0 : QuadraticForm ℂ ((G ×ₗ Fin 2 → ℂ) × N)))
      fun z ↦ map_mem_even _ z.2
  have hρ : ∀ z, val _ _ (ρ (x z)) = ExteriorAlgebra.map
      ((pairMap ((48 : ℂ)⁻¹ • (1 : Matrix G G ℂ)) 1).prodMap LinearMap.id) (val _ _ (x z)) :=
    fun z ↦ rfl
  have hxv : ∀ z ∈ S, val _ _ (x z) = ExteriorAlgebra.map
      ((pairMap ((48 : ℂ) • (1 : Matrix G G ℂ)) 1).prodMap LinearMap.id) (v z) :=
    fun z hz ↦ add_right_cancel ((hx z hz).trans (hv z hz))
  have h48 : (48 : ℂ) * 48⁻¹ = 1 := mul_inv_cancel₀ (by norm_num)
  have h48' : (48 : ℂ)⁻¹ * 48 = 1 := inv_mul_cancel₀ (by norm_num)
  refine H (fun z ↦ ρ (x z)) (fun z hz ↦ ?_) Φ' fun z hz ↦ ?_
  · rw [hρ, hxv z hz, map_pairMap_smul_one_map_pairMap_smul_one h48']
  · have hx' : val _ _ (x z) = ExteriorAlgebra.map
        ((pairMap ((48 : ℂ) • (1 : Matrix G G ℂ)) 1).prodMap LinearMap.id) (val _ _ (ρ (x z))) := by
      rw [hρ, map_pairMap_smul_one_map_pairMap_smul_one h48]
    rw [hΦ' z hz, val_exp_eq_map_val_exp _ _ _ _ _ hx']

end WeightedEven

end ExteriorAlgebra

namespace AbelianGauge

open ExteriorAlgebra.WeightedEven LatticeGauge LatticeGauge.Abelian CubicalCell AffineSignedPerm
  Extraction Polymer SimpleGraph EuclideanSpace
open scoped Matrix

section LevelZeroFluctuationFactor

variable {L M K K' sc : ℕ} [NeZero L] [NeZero M] [NeZero K] [NeZero K']

/-- **Route item B3 at `ev` itself and the fluctuation factor of the step at level zero, a
REDUCTION** (QED3.tex 31a47c5 l.12807–12817 at `k = 0`: "`R(Ψ^f) = I(Ψ^c) + V_k^x`", "`Ξ_k^x =
exp{Σ_X ev E_k^#(X)}`. The second equality is eq:rgnl-log-identity evaluated by `ev`; its
evaluation commutes with the integrals", with l.10733–10741 and l.12765–12770). WEAKER THAN THE
PRINT, said first: a REDUCTION; PREMISES, named first: `h𝒴`, the component restriction of the
first localization (prop:rgnl-finite-locality l.11593) at every box point `z` (open at level zero;
lane C9's theorem at `k ≥ 1`); `hΓ₀ : Γ_0(1) = F⁻¹` at the pair `ζ` for the given matrix `F` (the
identity of `F` with the block integration's `F_0` is a separate step); `hFb`, eq:rgnl-F-bound
(l.11822–11824) at `k = 0` at every box point; `κ ≥ 7κ₀ + 7` and `c_S e^{1/4-5ε} ≤ 1`. The other
hypotheses are data (as in `map_fortyEight_secondEvaluation_sum_levelZeroFiniteActivity_eq` and
`inv_smul_setIntegral_eq_exp_sum_map_levelZeroFluctuationLogarithm`). Not stated: the bound and
tail clauses of prop:rgnl-cluster-logarithm; no norm statement (the rescaling `R_48` does not
preserve the weighted coefficient norms off the balanced sector). STATEMENT: on the level-zero
torus, for every insertion `φ` of the external generators `N'` (the print's `Ψ^c` is an instance),
`σ = inl ∘ pairMap ((48⁻¹ F)⁻ᵀ) 1 + inr ∘ φ` the substitution of the block integration, the box
connections `B(z) = 𝒜 + 𝒞 + Z(z)(1)` (`hBz`, `Z(z) = weakenedBasisFluctuation … z`), `Φ z` the
block integration's fluctuation integral `∫ dW e^{-⟨W̄, W⟩} σ_* exp(G(48⁻¹ (D(B(z)) + μ + m') -
48⁻¹ (D(B) + μ)))` (`hΦ`, the counting generators against the unit Gaussian), `u = φ_* G_{48⁻¹ m'}`
the `W`-free mass form (`hu`, `I(Ψ^c)` at level zero) and `Ψ X = (φ ∘ pairMap R R̄)_* E_0^#(X)`
(`hΨ`, `R = evalMatrix 1 δ_B`, `R̄ = evalMatrix 1 δ_{-B}`; on the activity legs this is
`R_48 ∘ ev` with `ev = secondEvaluation (inr ∘ φ) (inr ∘ φ) 0 0 R R̄`,
`map_pairMap_prodMap_secondEvaluation_zero_map_inr`): the normalised box average of `Φ` is
`exp(Σ_{X ∈ 𝒫} Ψ X) · exp u`. Proof: the evaluated exponent `σ_* G(…) = R_48 (ev Σ_Y F_0(z, Y)) +
(inr ∘ φ)_* G_{48⁻¹ m'}` at every box point
(`map_gaussianForm_levelZeroFluctuation_eq_map_fortyEight_secondEvaluation_sum_add`, a REDUCTION on
`h𝒴`, `hΓ₀`), `ev = id × (φ ∘ pairMap R R̄)` (`secondEvaluation_inr_eq_map_prodMap`), and B3 at
zero (`inv_smul_setIntegral_eq_exp_sum_map_levelZeroFluctuationLogarithm`, a REDUCTION on `hFb`
and the constants) through `smul_setIntegral_eq_mul_exp_of_map_fortyEight`. -/
theorem inv_smul_setIntegral_berezinPartial_eq_exp_sum_mul_exp_levelZero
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
    (h𝒴 : ∀ z ∈ Set.univ.pi (fun _ : (Fin 3 → ZMod (M * K')) × κb ⊕
        NoncentralFace (Fin 3) L (M * K') ↦ Set.Icc (-p₀) p₀),
      ∀ i, ∀ X ∈ 𝒳, ∀ P ⊆ univ \ ({c | Polymer.weakeningCells L c ⊆ X} : Finset _),
        X ∪ P.biUnion (Polymer.weakeningCells L) ∉ 𝒳 →
          Localization.interpolate ({c | Polymer.weakeningCells L c ⊆ X} : Finset _) P
            (levelZeroFirstFamily (sc := sc) chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
              (ZMod.torusCast (L ^ 0 * (L * (M * K')))) q
              (weakenedBasisFluctuation (L ^ 0) L M K M K' 0 b z) i X) = 0)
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
    (hL : Odd L) (hMK : M * K = L * (M * K'))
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
  have hsc0 : 0 < sc := hsc
  refine smul_setIntegral_eq_mul_exp_of_map_fortyEight (dG := inferInstance)
    (Pi.basisFun ℂ ((ChamberSite (L ^ 0 * (L * (M * K'))) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2)) 1 bo wo
    (LinearMap.inl ℂ _ N' ∘ₗ pairMap ((48 : ℂ)⁻¹ • Fm)⁻¹ᵀ 1 + LinearMap.inr ℂ _ N' ∘ₗ φ) φ
    (Measure.pi fun _ : (Fin 3 → ZMod (M * K')) × κb ⊕ NoncentralFace (Fin 3) L (M * K') ↦
      ProbabilityTheory.gaussianReal 0 1)
    (MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc) _ _
    (WeightedEven.gaussianFormEven 1 (((48 : ℂ)⁻¹ * m') • 1)) u hu Φ hΦ
    (fun z ↦ ExteriorAlgebra.map ((LinearMap.id :
          ((ChamberSite (L ^ 0 * (L * (M * K'))) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2 → ℂ) →ₗ[ℂ] _).prodMap
        (φ ∘ₗ pairMap
        (evalMatrix (1 : Matrix (ChamberSite (L ^ 0 * (L * (M * K'))) × (Fin 2 ⊕ Fin 2)) _ ℂ)
          (Matrix.holderQuotient (s := Fin 2 ⊕ Fin 2)
            (fun y : HolderPair (L ^ 0 * (L * (M * K'))) sc ↦ y.1.1)
            (fun y ↦ y.1.2) (fun y ↦ (max (ZMod.torusSupDist y.1.1.1 y.1.2.1 : ℝ) 1) ^ α)
            (fun y ↦ pairTransport q (ζ.1 + ζ.2) y.1.1.1 y.1.2.1)))
        (evalMatrix (1 : Matrix (ChamberSite (L ^ 0 * (L * (M * K'))) × (Fin 2 ⊕ Fin 2)) _ ℂ)
          (Matrix.holderQuotient (s := Fin 2 ⊕ Fin 2)
            (fun y : HolderPair (L ^ 0 * (L * (M * K'))) sc ↦ y.1.1)
            (fun y ↦ y.1.2) (fun y ↦ (max (ZMod.torusSupDist y.1.1.1 y.1.2.1 : ℝ) 1) ^ α)
            (fun y ↦ pairTransport q (-(ζ.1 + ζ.2)) y.1.1.1 y.1.2.1)))))
        (∑ Y ∈ 𝒳, levelZeroFiniteActivity chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
          (ZMod.torusCast (L ^ 0 * (L * (M * K')))) β ℓ m Γ bL τ q α L m'
          (weakenedBasisFluctuation (L ^ 0) L M K M K' 0 b z) 𝒳 ζ Y))
    (fun z hz ↦ ?_) _ _ fun x hx Φ' hΦ' ↦ ?_
  · simp only [WeightedEven.val_gaussianFormEven]
    rw [map_gaussianForm_levelZeroFluctuation_eq_map_fortyEight_secondEvaluation_sum_add β ℓ ρ m
      Γ bL τ q α L m' (weakenedBasisFluctuation (L ^ 0) L M K M K' 0 b z) (h𝒴 z hz) ζ Fm hΓ₀ hT
      hsc hNK h2ℓ hL.pos hβ h𝒳 (LinearMap.inr ℂ _ N' ∘ₗ φ) φ (Bz z) (hBz z),
      secondEvaluation_inr_eq_map_prodMap, pairMap_zero_zero, LinearMap.comp_zero, zero_add]
  · exact inv_smul_setIntegral_eq_exp_sum_map_levelZeroFluctuationLogarithm chamberGamma
      ![6, 6 * √2, 6 * √2, 6] ρ (ZMod.torusCast (L ^ 0 * (L * (M * K')))) β ℓ m Γ bL τ q α m' 𝒳
      b p₀ wl ζ hFb hκ he hcS (fun Y hY ↦ (h𝒳 Y).1 hY) h𝒳 hNK hsc0 hL hMK lblk hlblk bo wo _ x
      hx Φ' hΦ' Ψ hΨ

end LevelZeroFluctuationFactor

end AbelianGauge
