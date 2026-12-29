/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.FluctuationField
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberEvaluationMaps
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberBlockPhase
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberActivitySpace
public import GibbsMeasure.Mathlib.LinearAlgebra.ExteriorAlgebra.GaussianFieldIntegralMap

/-!
# The evaluated logarithm identity of the step (route item B3)

QED3.tex 31a47c5 l.12807–12814 (in the proof of thm:rgnl-current-step): "Consequently
`ev Σ_Y F(Y) = V_k^x`, `Ξ_k^x = exp{Σ_X ev E_k^#(m, 𝓔)(X; A, 𝒞)}`. The second equality is
eq:rgnl-log-identity evaluated by `ev`; its evaluation commutes with the integrals as just noted"
(l.12765–12767: "They commute with the finite coefficient integrals; `ev` also commutes with
Berezin integration, since it fixes `W`"), with
`Ξ_k^x = ∫ dμ_I(W) dμ̂_k(ζ) e^{V_k^x}` (eq:rg-step-fluctuation-exponent, l.10733–10741) and
eq:rgnl-log-identity (l.12018–12021).

* `AbelianGauge.inv_smul_setIntegral_eq_exp_sum_map_chamberFluctuationLogarithm`: the normalised
  box average of the Gaussian integral over `W` of `exp` of the evaluated local terms equals
  `exp Σ_{X ∈ 𝒫} (evaluated E_k^#(X))`, for every linear evaluation `g` of the old generators that
  fixes `W`. A REDUCTION: its premises are those of
  `fieldGaussianIntegral_exp_sum_eq_exp_sum_chamberFluctuationLogarithm` (the bound `hFb` of the
  local terms on the box among them; exported at the chamber frame in r19,
  R/ChamberFluctuationBoundChamber) and the box
  continuity `hV` of the local terms.
* `AbelianGauge.secondEvaluation_inr_eq_map_prodMap`: an evaluation whose insertions land in the
  external factor fixes `W` and is the product map `id × g` (the form in which `ev` meets the
  integration over `W`).
* `AbelianGauge.fluctuationLogarithm_eq_zero_of_not_connected`,
  `AbelianGauge.sum_powerset_biUnion_eq_sum_connectedPolymers`: `E^#` vanishes off connected
  sets, so the sum of eq:rgnl-log-identity runs over the polymers `𝒫 = connectedPolymers`.
* `AbelianGauge.Extraction.activityNorm_le_activityNorm_of_le` and
  `AbelianGauge.chamberActivitySpace_le_of_le`: the activity norm increases with the decay rate
  `κ`, and the activity space `K_k^x(κ)` decreases with it (the rate enters it only through
  `‖𝓔‖_κ < ∞`), so the step at one rate `κ_d` serves every larger rate.

## References

* QED3.tex 31a47c5: l.12752–12814 (the evaluations and the two equalities), l.10733–10741,
  l.11995–12030 (prop:rgnl-cluster-logarithm), l.8681–8685 (the windows of `K_k^x`).
-/

@[expose] public section

noncomputable section

open Finset MeasureTheory SimpleGraph ExteriorAlgebra ExteriorAlgebra.WeightedEven

namespace AbelianGauge

section Evaluation

variable {G F E : Type*} [Fintype F] [AddCommGroup E] [Module ℂ E]

/-- **An evaluation with insertions in the external factor is a product map**: if both
insertions of `secondEvaluation` land in the external generators (`Φ₀ = inr ∘ φ₀`,
`Φ = inr ∘ φ`, as for the print's `ev` with `Ψ^c`), then it is the exterior map of
`id × (φ₀ ∘ U + φ ∘ R)`: it fixes `W` (QED3.tex 31a47c5 l.12769–12770). -/
theorem secondEvaluation_inr_eq_map_prodMap (φ₀ φ : (G ×ₗ Fin 2 → ℂ) →ₗ[ℂ] E)
    (U Ub R Rb : Matrix G F ℂ) :
    secondEvaluation (LinearMap.inr ℂ _ E ∘ₗ φ₀) (LinearMap.inr ℂ _ E ∘ₗ φ) U Ub R Rb =
      ExteriorAlgebra.map ((LinearMap.id : (G ×ₗ Fin 2 → ℂ) →ₗ[ℂ] _).prodMap
        (φ₀ ∘ₗ pairMap U Ub + φ ∘ₗ pairMap R Rb)) := by
  rw [secondEvaluation]
  congr 1
  refine LinearMap.prod_ext ?_ ?_ <;> refine LinearMap.ext fun v ↦ ?_ <;> simp

end Evaluation

section Logarithm

variable {κ N J L T : Type*} [Fintype κ] [LinearOrder κ] [AddCommGroup N] [Module ℂ N]
  [Fintype J] [LinearOrder J] (b₂ : Module.Basis J ℂ N) (w : J → ℝ) (wW : ℝ)
  [Fact (∀ q, 0 < Sum.elim (fun _ ↦ wW) w (ofLex q : (κ ×ₗ Fin 2) ⊕ J))]
  {Ω : L → Type*} [∀ l, TopologicalSpace (Ω l)] (ν : κ → ℂˣ) [Fact (∀ j, 0 < w j)] [Fintype L]
  [∀ l, CompactSpace (Ω l)] [∀ l, MeasurableSpace (Ω l)] [∀ l, BorelSpace (Ω l)]
  [∀ l, SecondCountableTopology (Ω l)] (μ : ∀ l, Measure (Ω l))
  [∀ l, IsProbabilityMeasure (μ l)] {n : ℕ} [Fintype T]

/-- **`E^#` vanishes off connected sets** ([NL1, eq:rgnl-log-activity]: `E^#(Y)` is defined for
connected `Y`): for a gas `Λ` of connected sets, the connected logarithm at a set `X` that is not
connected is `0` (a connected cluster has a connected union,
`SimpleGraph.localClusterSum_overlapGraph_eq_zero`). -/
theorem fluctuationLogarithm_eq_zero_of_not_connected (sup : T → Finset (Fin 3 → ZMod n))
    (V : T → C((∀ l, Ω l), WeightedEven (((Pi.basisFun ℂ (κ ×ₗ Fin 2)).prod b₂).reindex toLex)
      (fun q ↦ Sum.elim (fun _ ↦ wW) w (ofLex q))))
    {Λ : Finset (Finset (Fin 3 → ZMod n))}
    (hΛ : ∀ Y ∈ Λ, ((cubeWallGraph (Fin 3) (ZMod n)).induce (Y : Set (Fin 3 → ZMod n))).Connected)
    {X : Finset (Fin 3 → ZMod n)}
    (hX : ¬ ((cubeWallGraph (Fin 3) (ZMod n)).induce (X : Set (Fin 3 → ZMod n))).Connected) :
    fluctuationLogarithm b₂ w wW ν μ sup V Λ X = 0 :=
  localClusterSum_overlapGraph_eq_zero hΛ hX _

end Logarithm

/-- **The sum over the gas is the sum over the polymers**: if `Λ` is the set of connected sets
and `f` vanishes off connected sets, the sum over the subsets of `⋃ Λ` (the index set of
`fieldGaussianIntegral_exp_sum_eq_exp_sum_chamberFluctuationLogarithm`) is the sum over
`connectedPolymers K` (the print's `Σ_X` over connected polymers). -/
theorem sum_powerset_biUnion_eq_sum_connectedPolymers {K : ℕ} [NeZero K]
    {Λ : Finset (Finset (Fin 3 → ZMod K))}
    (hΛ : ∀ Y, Y ∈ Λ ↔ ((cubeWallGraph (Fin 3) (ZMod K)).induce
      (Y : Set (Fin 3 → ZMod K))).Connected)
    {𝔸 : Type*} [AddCommMonoid 𝔸] (f : Finset (Fin 3 → ZMod K) → 𝔸)
    (hf : ∀ X : Finset (Fin 3 → ZMod K), ¬ ((cubeWallGraph (Fin 3) (ZMod K)).induce
      (X : Set (Fin 3 → ZMod K))).Connected → f X = 0) :
    ∑ X ∈ (Λ.biUnion id).powerset, f X = ∑ X ∈ connectedPolymers K, f X := by
  refine Eq.symm (Finset.sum_subset ?_ ?_)
  · intro X hX
    exact Finset.mem_powerset.2
      (Finset.subset_biUnion_of_mem id ((hΛ X).2 (mem_connectedPolymers.1 hX)))
  · intro X _ hX
    exact hf X fun hc ↦ hX (mem_connectedPolymers.2 hc)

end AbelianGauge

/-! ### The evaluated logarithm identity at the chamber objects -/

namespace AbelianGauge

open Matrix EuclideanSpace LatticeGauge LatticeGauge.Abelian CubicalCell AffineSignedPerm Extraction

variable {L k M K K' sc : ℕ} [NeZero L] [NeZero M] [NeZero K] [NeZero K'] {s : Type*}
  [DecidableEq s] [Fintype s] (γ : Fin 3 → Matrix s s ℂ) (w : Fin 4 → ℝ) (ρ : ℝ) {Bc : Type*}
  [DecidableEq Bc] (p : (Fin 3 → ℤ) →+ (Fin 3 → ZMod (L ^ k * (L * (M * K')))))
  (β₁ : (Fin 3 → ZMod (L ^ k * (L * (M * K')))) → Fin 3 → ZMod (L * (M * K'))) (m : ℝ)
  (Γ : Matrix s s ℂ)
  (τ : (CubicalCell (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) 1 → ℂ) →ₗ[ℂ]
    ((Fin 3 → ZMod (L ^ k * (L * (M * K')))) × SignedPerm (Fin 3) → ℂ))
  (π : (Fin 3 → ZMod (L * (M * K'))) → Bc)
  (ψc : (CubicalCell (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) 1 → ℂ) →
    (Fin 3 → ZMod (L * (M * K'))) → ℂˣ)
  (q a b' α : ℝ) (ℓ₁ : ℕ) [NeZero ℓ₁]

/-- REDUCTION on hFb and hV; VARIANT in the objects. QED3.tex 31a47c5 l.12810–12817 with l.10741,
l.12765–12770 and eq:rgnl-log-identity l.12018–12021: the normalised box average of
∫dμ_I(W) exp(ev Σ_Y F(Y)) is exp Σ_{X ∈ 𝒫_k} ev E_k^#(X), k ≥ 1. REDUCTION: hFb is eq:rgnl-F-bound
(l.11822–11824, a_2 = κ − 2κ_0 − 2, H_cl = 36 c_X² K_pol² e^{1/4−5ε}) at every box point, not
exported at the chamber frame; hV is the box continuity. VARIANT: stated for a general linear
evaluation g fixing W and for E^# = chamberFluctuationLogarithm, not yet at ev = secondEvaluation
Ψ^c Ψ^c (label L5) and E^♯ = chamberActivityLogarithm. The exponentials are those of the weighted
even Banach algebras; the nilpotent exponential is 0 on an exponent with a scalar part. The
conclusion is κ-free; the premises are at one rate κ ≥ 7κ_0 + 7 with c_S(κ) e^{1/4−5ε} ≤ 1.
(Label L8, review RV112, coordinator ruling 30. Since round r19 of lane C9-B the export of hFb, hV
and hcS at the chamber frame is compiled, and the instance of this reduction there, at the
evaluation with its insertions in the external factor and at E^♯ = chamberActivityLogarithm, is
`exists_chargeCeiling_inv_smul_setIntegral_eq_exp_sum_chamberActivityLogarithm`,
R/ChamberStepLogIdentityChamber.)

**Route item B3: `Ξ_k^x = exp Σ_X ev E_k^#(X)`** (reduction of QED3.tex 31a47c5 l.12807–12814,
"`Ξ_k^x = exp{Σ_X ev E_k^#(m, 𝓔)(X; A, 𝒞)}`. The second equality is eq:rgnl-log-identity
evaluated by `ev`; its evaluation commutes with the integrals as just noted", to the premises of
`fieldGaussianIntegral_exp_sum_eq_exp_sum_chamberFluctuationLogarithm` (among them the bound
`hFb` of the local terms at every box point; exported at the chamber frame,
R/ChamberFluctuationBoundChamber) and the box
continuity `hV` of the local terms). Let `g` evaluate the old generators into external generators
`N'` (basis `bo`, weights `wo`), fixing `W`; let `x z` be the evaluated exponent
`(id × g)_* Σ_{Y ∈ 𝒴} F(z, Y)` at the box point `z` (`hx`), `Φ z` the Gaussian integral over `W`
of `exp (x z)`, `∫ dW e^{-⟨W̄, W⟩} …` (`hΦ`), and `Ψ X = g_* E_k^#(X; ζ)` (`hΨ`). Then the
normalised box average `μ_I(Box)⁻¹ ∫_Box Φ dμ_I` (`μ_I` the product of standard Gaussians, Box
`= ∏ [-p₀, p₀]`; the print's `∫ dμ̂_k`, eq:rg-step-box-normalization) is
`exp Σ_{X ∈ 𝒫} Ψ X` over the polymers `𝒫 = connectedPolymers K`. The decay rate `κ` enters only
the premises (`hκ`, `hcS`, `hFb`), not the conclusion. The exponentials are those of the weighted
even Banach algebras (the evaluated exponent may have a scalar part). Its instance at the chamber
frame is `exists_chargeCeiling_inv_smul_setIntegral_eq_exp_sum_chamberActivityLogarithm`. -/
theorem inv_smul_setIntegral_eq_exp_sum_map_chamberFluctuationLogarithm
    [LinearOrder (FirstLeg (L ^ k * (L * (M * K'))) sc s (Fin 3 → ZMod (L * (M * K'))))]
    [LinearOrder ((Fin 3 → ZMod (L * (M * K'))) × s)] (c' : ℝ)
    (V V' : Matrix s s ℂ) (bT μT hT ν' : ℝ) (m' : ℂ)
    (E : Finset (Fin 3 → ZMod K) →
      (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ) →
        ExteriorAlgebra ℂ (FirstLeg (L ^ k * (L * (M * K'))) sc s (Fin 3 → ZMod (L * (M * K'))) ×ₗ
          Fin 2 → ℂ))
    (y : Finset (Fin 3 → ZMod K) →
      ExteriorAlgebra ℂ (FirstLeg (L ^ k * (L * (M * K'))) sc s (Fin 3 → ZMod (L * (M * K'))) ×ₗ
        Fin 2 → ℂ))
    (𝒳 : Finset (Finset (Fin 3 → ZMod K))) {κb : Type*} [Fintype κb]
    (b : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L)) (p₀ : ℝ) [Fact (0 < p₀)] (wW : ℝ)
    (wl : FirstLeg (L ^ k * (L * (M * K'))) sc s (Fin 3 → ZMod (L * (M * K'))) ×ₗ Fin 2 → ℝ)
    [Fact (∀ j, 0 < wl j)]
    [Fact (∀ g, 0 < Sum.elim (fun _ ↦ wW) wl
      (ofLex g : (((Fin 3 → ZMod (L * (M * K'))) × s) ×ₗ Fin 2) ⊕ _))] (hwW : 1 ≤ wW)
    (blk : (Fin 3 → ZMod (L * (M * K'))) × s → Fin 3 → ZMod K)
    (lblk : (Fin 3 → ZMod (M * K')) × κb ⊕ NoncentralFace (Fin 3) L (M * K') → Fin 3 → ZMod K)
    {𝒴 : Finset (Finset (Fin 3 → ZMod K))}
    (h𝒴 : ∀ Y ∈ 𝒴, ((cubeWallGraph (Fin 3) (ZMod K)).induce
      (Y : Set (Fin 3 → ZMod K))).Connected)
    (ζ : (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ))
    (hsK : sc * K = L ^ k * (L * (M * K'))) (hsc : 0 < sc)
    (hblk : ∀ v d, π (β₁ d) = π v.1 → ∃ d', cubeIndex sc K d' = blk v ∧
      ∀ μ, 4 * circleDist (d' μ - d μ) ≤ 3 * sc)
    (hL : Odd L) (hMK : M * K = L * (M * K'))
    (hlblk : ∀ Υ, ∃ x ∈ sliceBasisSites L (M * K') Υ, cubeIndex M K x = lblk Υ)
    {κ κ₀ K₀ c_X H_cl e ε : ℝ} (hcX : c_X = 54) (hκ₀ : κ₀ = 54 * Real.log 72)
    (hK₀ : K₀ = Real.exp κ₀ / 36) (hκ : 7 * κ₀ + 7 ≤ κ) (he : 0 ≤ e)
    (hH : H_cl = 36 * c_X ^ 2 * K₀ ^ 2 * e ^ (1 / 4 - 5 * ε))
    (hcS : 10 ^ 5 * c_X ^ 5 * K₀ ^ 5 * Real.exp (6 * κ) * e ^ (1 / 4 - 5 * ε) ≤ 1)
    (hFb : ∀ Y ∈ 𝒴, ∀ z : (∀ _ : (Fin 3 → ZMod (M * K')) × κb ⊕ NoncentralFace (Fin 3) L (M * K'),
      Set.Icc (-p₀) p₀), weightedCoeffNorm (((Pi.basisFun ℂ (((Fin 3 → ZMod (L * (M * K'))) × s) ×ₗ
        Fin 2)).prod (Pi.basisFun ℂ
          (FirstLeg (L ^ k * (L * (M * K'))) sc s (Fin 3 → ZMod (L * (M * K'))) ×ₗ
          Fin 2))).reindex toLex)
        (fun g ↦ Sum.elim (fun _ ↦ wW) wl (ofLex g)) (chamberFiniteActivity γ w ρ p β₁ m Γ τ π
          ψc q a b' α ℓ₁ c' V V' bT μT hT ν' m' E y 𝒳
          (weakenedBasisFluctuation (L ^ k) L M K M K' k b fun c ↦ (z c : ℝ)) ζ Y) ≤
        H_cl * Real.exp (-(κ - 2 * κ₀ - 2) * (torusFreeTreeLength K Y).toReal))
    {Λ : Finset (Finset (Fin 3 → ZMod K))}
    (hΛ : ∀ Y, Y ∈ Λ ↔ ((cubeWallGraph (Fin 3) (ZMod K)).induce
      (Y : Set (Fin 3 → ZMod K))).Connected)
    (hV : ∀ Y ∈ 𝒴, ∀ z : (∀ _ : (Fin 3 → ZMod (M * K')) × κb ⊕ NoncentralFace (Fin 3) L (M * K'),
      Set.Icc (-p₀) p₀),
      val (((Pi.basisFun ℂ (((Fin 3 → ZMod (L * (M * K'))) × s) ×ₗ Fin 2)).prod (Pi.basisFun ℂ
          (FirstLeg (L ^ k * (L * (M * K'))) sc s (Fin 3 → ZMod (L * (M * K'))) ×ₗ
          Fin 2))).reindex toLex) (fun g ↦ Sum.elim (fun _ ↦ wW) wl (ofLex g))
        (liftContinuous (((Pi.basisFun ℂ (((Fin 3 → ZMod (L * (M * K'))) × s) ×ₗ Fin 2)).prod
            (Pi.basisFun ℂ (FirstLeg (L ^ k * (L * (M * K'))) sc s
              (Fin 3 → ZMod (L * (M * K'))) ×ₗ Fin 2))).reindex toLex)
          (fun g ↦ Sum.elim (fun _ ↦ wW) wl (ofLex g))
          (fun z : (∀ _ : (Fin 3 → ZMod (M * K')) × κb ⊕ NoncentralFace (Fin 3) L (M * K'),
              Set.Icc (-p₀) p₀) ↦
            chamberFiniteActivity γ w ρ p β₁ m Γ τ π ψc q a b' α ℓ₁ c' V V' bT μT hT ν' m' E y 𝒳
              (weakenedBasisFluctuation (L ^ k) L M K M K' k b fun c ↦ (z c : ℝ)) ζ Y) z) =
        chamberFiniteActivity γ w ρ p β₁ m Γ τ π ψc q a b' α ℓ₁ c' V V' bT μT hT ν' m' E y 𝒳
          (weakenedBasisFluctuation (L ^ k) L M K M K' k b fun c ↦ (z c : ℝ)) ζ Y)
    {N' J' : Type*} [AddCommGroup N'] [Module ℂ N'] [Fintype J'] [LinearOrder J']
    (bo : Module.Basis J' ℂ N') (wo : J' → ℝ) [Fact (∀ j, 0 < wo j)]
    [Fact (∀ q, 0 < Sum.elim (fun _ ↦ wW) wo
      (ofLex q : (((Fin 3 → ZMod (L * (M * K'))) × s) ×ₗ Fin 2) ⊕ J'))]
    (g : (FirstLeg (L ^ k * (L * (M * K'))) sc s (Fin 3 → ZMod (L * (M * K'))) ×ₗ Fin 2 → ℂ) →ₗ[ℂ]
      N')
    (x : ((Fin 3 → ZMod (M * K')) × κb ⊕ NoncentralFace (Fin 3) L (M * K') → ℝ) →
      WeightedEven (((Pi.basisFun ℂ (((Fin 3 → ZMod (L * (M * K'))) × s) ×ₗ Fin 2)).prod
        bo).reindex toLex) (fun q ↦ Sum.elim (fun _ ↦ wW) wo (ofLex q)))
    (hx : ∀ z ∈ Set.univ.pi
        (fun _ : (Fin 3 → ZMod (M * K')) × κb ⊕ NoncentralFace (Fin 3) L (M * K') ↦
          Set.Icc (-p₀) p₀),
      val _ _ (x z) = ExteriorAlgebra.map ((LinearMap.id :
          (((Fin 3 → ZMod (L * (M * K'))) × s) ×ₗ Fin 2 → ℂ) →ₗ[ℂ] _).prodMap g)
        (∑ Y ∈ 𝒴, chamberFiniteActivity γ w ρ p β₁ m Γ τ π ψc q a b' α ℓ₁ c' V V' bT μT hT ν' m'
          E y 𝒳 (weakenedBasisFluctuation (L ^ k) L M K M K' k b z) ζ Y))
    (Φ : ((Fin 3 → ZMod (M * K')) × κb ⊕ NoncentralFace (Fin 3) L (M * K') → ℝ) →
      WeightedEven bo wo)
    (hΦ : ∀ z ∈ Set.univ.pi
        (fun _ : (Fin 3 → ZMod (M * K')) × κb ⊕ NoncentralFace (Fin 3) L (M * K') ↦
          Set.Icc (-p₀) p₀),
      val bo wo (Φ z) =
        berezinPartial (Pi.basisFun ℂ (((Fin 3 → ZMod (L * (M * K'))) × s) ×ₗ Fin 2))
          (ExteriorAlgebra.map
            (LinearMap.inl ℂ (((Fin 3 → ZMod (L * (M * K'))) × s) ×ₗ Fin 2 → ℂ) N')
            (IsNilpotent.exp (gaussianForm (1 : Matrix ((Fin 3 → ZMod (L * (M * K'))) × s)
              ((Fin 3 → ZMod (L * (M * K'))) × s) ℂ))) *
            val _ _ (NormedSpace.exp (x z))))
    (Ψ : Finset (Fin 3 → ZMod K) → WeightedEven bo wo)
    (hΨ : ∀ X ∈ connectedPolymers K, val bo wo (Ψ X) = ExteriorAlgebra.map g
      (chamberFluctuationLogarithm γ w ρ p β₁ m Γ τ π ψc q a b' α ℓ₁ c' V V' bT μT hT ν' m' E y 𝒳
        b p₀ wW wl 𝒴 Λ X ζ)) :
    ((Measure.pi fun _ : (Fin 3 → ZMod (M * K')) × κb ⊕ NoncentralFace (Fin 3) L (M * K') ↦
        ProbabilityTheory.gaussianReal 0 1) (Set.univ.pi fun _ ↦ Set.Icc (-p₀) p₀)).toReal⁻¹ •
      ∫ z in Set.univ.pi
          (fun _ : (Fin 3 → ZMod (M * K')) × κb ⊕ NoncentralFace (Fin 3) L (M * K') ↦
            Set.Icc (-p₀) p₀),
        Φ z ∂(Measure.pi fun _ ↦ ProbabilityTheory.gaussianReal 0 1) =
      NormedSpace.exp (∑ X ∈ connectedPolymers K, Ψ X) := by
  have hp : (0 : ℝ) < p₀ := Fact.out
  have hlog := (fieldGaussianIntegral_exp_sum_eq_exp_sum_chamberFluctuationLogarithm γ w ρ p β₁ m Γ
    τ π ψc q a b' α ℓ₁ c' V V' bT μT hT ν' m' E y 𝒳 b p₀ wW wl hwW blk lblk h𝒴 ζ hsK hsc hblk hL
    hMK hlblk hcX hκ₀ hK₀ hκ he hH hcS hFb hΛ).1
  rw [sum_powerset_biUnion_eq_sum_connectedPolymers hΛ _ fun X hX ↦
    fluctuationLogarithm_eq_zero_of_not_connected _ _ _ _ _ _ _
      (fun Y hY ↦ (hΛ Y).1 hY) hX] at hlog
  have hS : (Measure.pi (fun _ : (Fin 3 → ZMod (M * K')) × κb ⊕ NoncentralFace (Fin 3) L (M * K') ↦
      ProbabilityTheory.gaussianReal 0 1) (Set.univ.pi fun _ ↦ Set.Icc (-p₀) p₀)).toReal ≠ 0 := by
    rw [Measure.pi_pi]
    exact (ENNReal.toReal_pos (Finset.prod_ne_zero_iff.2 fun _ _ ↦
      (ProbabilityTheory.gaussianReal_Icc_pos hp).ne')
        (ENNReal.prod_ne_top fun _ _ ↦ measure_ne_top _ _)).ne'
  rw [ProbabilityTheory.setIntegral_pi_box_eq (q := fun _ ↦ p₀) (fun _ ↦ hp) Φ, inv_smul_smul₀ hS]
  refine integral_eq_exp_sum_of_fieldGaussianIntegral_eq _ wl bo wo wW (fun _ ↦ 1)
    (fun _ ↦ ProbabilityTheory.boxGaussian p₀) g _ (connectedPolymers K) _ hlog
    (fun z ↦ x fun c ↦ (z c : ℝ)) (fun z ↦ ?_) (fun z ↦ Φ fun c ↦ (z c : ℝ)) (fun z ↦ ?_) Ψ hΨ
  · have hz : (fun c ↦ (z c : ℝ)) ∈ Set.univ.pi
        (fun _ : (Fin 3 → ZMod (M * K')) × κb ⊕ NoncentralFace (Fin 3) L (M * K') ↦
          Set.Icc (-p₀) p₀) := fun c _ ↦ (z c).2
    rw [hx _ hz]
    congr 1
    rw [ContinuousMap.coe_sum, Finset.sum_apply, map_sum, ← Finset.sum_coe_sort 𝒴]
    exact Finset.sum_congr rfl fun t _ ↦ (hV t t.2 z).symm
  · have hz : (fun c ↦ (z c : ℝ)) ∈ Set.univ.pi
        (fun _ : (Fin 3 → ZMod (M * K')) × κb ⊕ NoncentralFace (Fin 3) L (M * K') ↦
          Set.Icc (-p₀) p₀) := fun c _ ↦ (z c).2
    rw [hΦ _ hz, gaussianPartialIntegral_apply]
    simp only [inv_one, Units.val_one, Finset.prod_const_one, one_smul, Matrix.diagonal_one]
    congr!

end AbelianGauge

/-! ### The decay rate: one rate serves every larger rate -/

namespace AbelianGauge.Extraction

/-- **The activity norm increases with the decay rate** ([RN1, eq:rg-activity-norm]:
`‖E‖_κ = sup_X e^{κ d(X)} sup_ζ ‖E(X; ζ)‖_w`): for nonnegative weights and sizes,
`‖E‖_κ ≤ ‖E‖_{κ'}` when `κ ≤ κ'`. -/
theorem activityNorm_le_activityNorm_of_le {C D G : Type*} [Fintype G] [LinearOrder G]
    {w : G → ℝ} (hw : 0 ≤ w) {κ κ' : ℝ} (hκ : κ ≤ κ') {d : Finset C → ℝ} (hd : ∀ X, 0 ≤ d X)
    (dom : Set D) (E : Finset C → D → ExteriorAlgebra ℂ (G → ℂ)) :
    activityNorm w κ d dom E ≤ activityNorm w κ' d dom E :=
  iSup_mono fun X ↦ iSup₂_mono fun _ _ ↦ ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right hκ (hd X)))
      (weightedCoeffNorm_nonneg hw _))

/-- **The activity space `K_k^{x,ℂ}(κ)` decreases with the decay rate** (QED3.tex 31a47c5
l.8681–8685; [RN1, §2.2]): the rate enters `chamberActivitySpace` only through the finiteness of
the activity norm `‖𝓔‖_κ`, which increases with `κ` (`activityNorm_le_activityNorm_of_le`, the
sizes `d_M ≥ 0`); hence `K_k^{x,ℂ}(κ) ⊆ K_k^{x,ℂ}(κ')` for `κ' ≤ κ`. With the norm bound of
`Ball_k^x` at `κ` this gives the bound at every `κ' ≤ κ`: a step proved at one rate `κ_d` applies
to every incoming activity of a rate `κ ≥ κ_d`. -/
theorem chamberActivitySpace_le_of_le (n N M K : ℕ) [NeZero n] [NeZero N] [NeZero M] [NeZero K]
    [LinearOrder (ActivityLeg (n * N) (n * M) (Fin 2 ⊕ Fin 2))] {e ε α κ κ' R₀ : ℝ}
    (hκ : κ' ≤ κ) :
    chamberActivitySpace n N M K e ε α κ R₀ ≤ chamberActivitySpace n N M K e ε α κ' R₀ := by
  intro E hE
  rw [mem_chamberActivitySpace_iff] at hE ⊢
  obtain ⟨h1, h2⟩ := hE
  rw [mem_holomorphicActivitySpace] at h1 ⊢
  exact ⟨⟨h1.1, h1.2.1, h1.2.2.1, (activityNorm_le_activityNorm_of_le
    (fun _ ↦ NNReal.coe_nonneg _) hκ (fun X ↦ Polymer.size_nonneg X) _ _).trans_lt h1.2.2.2.1,
    h1.2.2.2.2⟩, h2⟩

end AbelianGauge.Extraction
