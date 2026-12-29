/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberStepLogIdentity
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberFluctuationLogarithmOf
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberStepPremises

/-!
# The identity of the connected logarithm of the step at a photon fluctuation family

eq:rgnl-log-identity (QED3.tex 31a47c5 l.12018–12021) and its evaluated form in the proof of
thm:rgnl-current-step (l.12807–12814) with the local terms read at a photon fluctuation family `Z`
(the composite field of eq:rgnl-weakened-photon, l.11271–11273) in the place of the torus's own:
the bottom of the exact identity of the step at a family, which the tower identity of the
trajectory at a sequence of families reads (the twin of
`exists_chargeCeiling_chamberTerminalDensity_producedStop_twist_eq_mul_tower`, owed).

* `fieldGaussianIntegral_exp_sum_eq_exp_sum_chamberFluctuationLogarithmOf` (source
  `fieldGaussianIntegral_exp_sum_eq_exp_sum_chamberFluctuationLogarithm`);
* `inv_smul_setIntegral_eq_exp_sum_map_chamberFluctuationLogarithmOf` (source
  `inv_smul_setIntegral_eq_exp_sum_map_chamberFluctuationLogarithm`);
* `chamberActivityLogarithmOf_mem_even` (source `chamberActivityLogarithm_mem_even`).

Each is a REDUCTION on the bound `hFb` of the local terms, as its source; the family enters through
the locality clause `hZdep` (the clause `dependsOn` of `IsWeakenedFluctuationFamily`, at a general
cube count `K`), and the hypotheses `Odd L` and `M K = L (M K')` of the sources, read only by the
locality of the torus's own family, are dropped. NARROWER THAN THE PRINT: the photon fluctuation
family only. Nothing here is a claim about a mass gap.

## References

* QED3.tex 31a47c5: l.11271–11273, l.11822–11824, l.12018–12021, l.12765–12770, l.12807–12814.
-/

@[expose] public section

noncomputable section

namespace AbelianGauge

open Finset Matrix MeasureTheory SimpleGraph ExteriorAlgebra ExteriorAlgebra.WeightedEven
  EuclideanSpace LatticeGauge LatticeGauge.Abelian CubicalCell AffineSignedPerm Extraction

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

/-- **The identity and the bound of `E_k^#` at a photon fluctuation family** (the twin of
`fieldGaussianIntegral_exp_sum_eq_exp_sum_chamberFluctuationLogarithm`, FluctuationField.lean, with
the family `Z` in the place of the torus's own `weakenedBasisFluctuation`; reduction of [NL1,
eq:rgnl-log-identity and eq:rgnl-log-bound], QED3.tex 31a47c5 l.12018–12021, to the premise `hFb`,
the bound eq:rgnl-F-bound of the local terms at `Z` at every box point, as its source): with the
constants of the source, `∫ dμ_I dμ̂ exp Σ_{Y ∈ 𝒴} V(Y) = exp Σ_X E^#(X)` for the local terms `V(Y)`
of the finite activity at `Z` and the connected logarithm `chamberFluctuationLogarithmOf` at `Z`,
and `‖E^#(X)‖ ≤ 14 c_X² K₀² e^{3κ} H_cl e^{-(κ - 5κ₀ - 4) d_M(X)}` on every connected `X`. PREMISE
`hZdep`: the locality of `Z` in the box coordinates (the clause `dependsOn` of
`IsWeakenedFluctuationFamily`). The hypotheses `Odd L` and `M K = L (M K')` of the source are not
read and are dropped. Proof: the source's, with the box locality at a family
(`dependsOn_chamberFiniteActivity_box_of_dependsOn`). -/
theorem fieldGaussianIntegral_exp_sum_eq_exp_sum_chamberFluctuationLogarithmOf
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
    (Z : ((Fin 3 → ZMod (M * K')) × κb ⊕ NoncentralFace (Fin 3) L (M * K') → ℝ) →
      ((Fin 3 → ZMod K) ⊕ (Fin 3 → ZMod K') → ℂ) →
        LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ)
    (hZdep : ∀ {σ' : (Fin 3 → ZMod K) ⊕ (Fin 3 → ZMod K') → ℂ}
      {Y : Finset (Fin 3 → ZMod K)},
      (∀ c, σ' (.inr c) ≠ 0 → ∀ y, InParamCube L c y → y ∈ Y) →
      DependsOn (fun z ↦ Z z σ')
        {Υ' | ∀ x ∈ sliceBasisSites L (M * K') Υ', cubeIndex M K x ∈ Y})
    (p₀ : ℝ) [Fact (0 < p₀)] (wW : ℝ)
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
          (Z fun c ↦ (z c : ℝ)) ζ Y) ≤
        H_cl * Real.exp (-(κ - 2 * κ₀ - 2) * (torusFreeTreeLength K Y).toReal))
    {Λ : Finset (Finset (Fin 3 → ZMod K))}
    (hΛ : ∀ Y, Y ∈ Λ ↔ ((cubeWallGraph (Fin 3) (ZMod K)).induce
      (Y : Set (Fin 3 → ZMod K))).Connected) :
    fieldGaussianIntegral
        (Pi.basisFun ℂ (FirstLeg (L ^ k * (L * (M * K'))) sc s (Fin 3 → ZMod (L * (M * K'))) ×ₗ
          Fin 2)) wl wW
        (fun _ ↦ 1)
        (fun _ : (Fin 3 → ZMod (M * K')) × κb ⊕ NoncentralFace (Fin 3) L (M * K') ↦
          ProbabilityTheory.boxGaussian p₀)
        (NormedSpace.exp (∑ t : 𝒴, liftContinuous _ _ fun z ↦
          chamberFiniteActivity γ w ρ p β₁ m Γ τ π ψc q a b' α ℓ₁ c' V V' bT μT hT ν' m' E
            y 𝒳 (Z fun c ↦ (z c : ℝ)) ζ t)) =
        NormedSpace.exp (∑ X ∈ (Λ.biUnion id).powerset,
          fluctuationLogarithm
            (Pi.basisFun ℂ (FirstLeg (L ^ k * (L * (M * K'))) sc s (Fin 3 → ZMod (L * (M * K'))) ×ₗ
              Fin 2)) wl
            wW (fun _ ↦ 1)
            (fun _ : (Fin 3 → ZMod (M * K')) × κb ⊕ NoncentralFace (Fin 3) L (M * K') ↦
              ProbabilityTheory.boxGaussian p₀) (Subtype.val : 𝒴 → Finset (Fin 3 → ZMod K))
            (fun t ↦ liftContinuous _ _ fun z ↦
              chamberFiniteActivity γ w ρ p β₁ m Γ τ π ψc q a b' α ℓ₁ c' V V' bT μT hT ν'
                m' E y 𝒳 (Z fun c ↦ (z c : ℝ)) ζ t)
            Λ X) ∧
      ∀ X : Finset (Fin 3 → ZMod K),
        ((cubeWallGraph (Fin 3) (ZMod K)).induce (X : Set (Fin 3 → ZMod K))).Connected →
        weightedCoeffNorm (Pi.basisFun ℂ
            (FirstLeg (L ^ k * (L * (M * K'))) sc s (Fin 3 → ZMod (L * (M * K'))) ×ₗ
            Fin 2)) wl
            (chamberFluctuationLogarithmOf γ w ρ p β₁ m Γ τ π ψc q a b' α ℓ₁ c' V V' bT
              μT hT ν' m' E y 𝒳 Z p₀ wW wl 𝒴 Λ X ζ) ≤
          14 * c_X ^ 2 * K₀ ^ 2 * Real.exp (3 * κ) * H_cl *
            Real.exp (-(κ - 5 * κ₀ - 4) * (torusFreeTreeLength K X).toReal) := by
  have hν : ∀ t : (Fin 3 → ZMod (L * (M * K'))) × s,
      ‖((((1 : (Fin 3 → ZMod (L * (M * K'))) × s → ℂˣ) t)⁻¹ :
      ℂˣ) : ℂ)‖ ≤ wW ^ 2 := fun t ↦ by
    simp only [Pi.one_apply, inv_one, Units.val_one, norm_one]
    nlinarith
  obtain ⟨h1, -, h3⟩ := fieldGaussianIntegral_exp_sum_eq_exp_sum_fluctuationLogarithm_liftContinuous
    (Pi.basisFun ℂ (FirstLeg (L ^ k * (L * (M * K'))) sc s (Fin 3 → ZMod (L * (M * K'))) ×ₗ
      Fin 2)) wl wW
    (fun _ ↦ 1)
    (fun _ : (Fin 3 → ZMod (M * K')) × κb ⊕ NoncentralFace (Fin 3) L (M * K') ↦
      ProbabilityTheory.boxGaussian p₀) (by linarith) hν blk lblk h𝒴
      (fun Y _ _ ↦ chamberFiniteActivity_mem_localSubalgebra γ w ρ p β₁ m Γ τ π ψc q a b' α ℓ₁ hsK
        hsc blk hblk c' V V' bT μT hT ν' m' E y 𝒳 _ ζ Y)
      (fun Y _ ↦ dependsOn_chamberFiniteActivity_box_of_dependsOn γ w ρ p β₁ m Γ τ π ψc q a b' α ℓ₁
        c' V V' bT μT hT ν' m' E y 𝒳 Z hZdep p₀ lblk hlblk ζ Y) hcX hκ₀ hK₀ hκ he
    hH hcS hFb hΛ
  exact ⟨h1, fun X hX ↦ (h3 X hX).1⟩

/-- **The evaluated logarithm identity of the step at a photon fluctuation family** (the twin of
`inv_smul_setIntegral_eq_exp_sum_map_chamberFluctuationLogarithm`, ChamberStepLogIdentity.lean,
with the family `Z` in the place of the torus's own; QED3.tex 31a47c5 l.12807–12814 with l.10741,
l.12765–12770 and eq:rgnl-log-identity l.12018–12021): the normalised box average of the Gaussian
integral over `W` of `exp` of the evaluated local terms at `Z` is `exp Σ_{X ∈ 𝒫} (evaluated
E^#(X))`, `E^# = chamberFluctuationLogarithmOf` at `Z`, for every linear evaluation `g` of the old
generators that fixes `W`. REDUCTION on `hFb` and the box continuity `hV`, as its source; PREMISE
`hZdep` as in `fieldGaussianIntegral_exp_sum_eq_exp_sum_chamberFluctuationLogarithmOf`; the
hypotheses `Odd L` and `M K = L (M K')` of the source are dropped. -/
theorem inv_smul_setIntegral_eq_exp_sum_map_chamberFluctuationLogarithmOf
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
    (Z : ((Fin 3 → ZMod (M * K')) × κb ⊕ NoncentralFace (Fin 3) L (M * K') → ℝ) →
      ((Fin 3 → ZMod K) ⊕ (Fin 3 → ZMod K') → ℂ) →
        LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ)
    (hZdep : ∀ {σ' : (Fin 3 → ZMod K) ⊕ (Fin 3 → ZMod K') → ℂ}
      {Y : Finset (Fin 3 → ZMod K)},
      (∀ c, σ' (.inr c) ≠ 0 → ∀ y, InParamCube L c y → y ∈ Y) →
      DependsOn (fun z ↦ Z z σ')
        {Υ' | ∀ x ∈ sliceBasisSites L (M * K') Υ', cubeIndex M K x ∈ Y})
    (p₀ : ℝ) [Fact (0 < p₀)] (wW : ℝ)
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
          (Z fun c ↦ (z c : ℝ)) ζ Y) ≤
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
              (Z fun c ↦ (z c : ℝ)) ζ Y) z) =
        chamberFiniteActivity γ w ρ p β₁ m Γ τ π ψc q a b' α ℓ₁ c' V V' bT μT hT ν' m' E y 𝒳
          (Z fun c ↦ (z c : ℝ)) ζ Y)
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
          E y 𝒳 (Z z) ζ Y))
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
      (chamberFluctuationLogarithmOf γ w ρ p β₁ m Γ τ π ψc q a b' α ℓ₁ c' V V' bT μT hT ν' m' E y 𝒳
        Z p₀ wW wl 𝒴 Λ X ζ)) :
    ((Measure.pi fun _ : (Fin 3 → ZMod (M * K')) × κb ⊕ NoncentralFace (Fin 3) L (M * K') ↦
        ProbabilityTheory.gaussianReal 0 1) (Set.univ.pi fun _ ↦ Set.Icc (-p₀) p₀)).toReal⁻¹ •
      ∫ z in Set.univ.pi
          (fun _ : (Fin 3 → ZMod (M * K')) × κb ⊕ NoncentralFace (Fin 3) L (M * K') ↦
            Set.Icc (-p₀) p₀),
        Φ z ∂(Measure.pi fun _ ↦ ProbabilityTheory.gaussianReal 0 1) =
      NormedSpace.exp (∑ X ∈ connectedPolymers K, Ψ X) := by
  have hp : (0 : ℝ) < p₀ := Fact.out
  have hlog := (fieldGaussianIntegral_exp_sum_eq_exp_sum_chamberFluctuationLogarithmOf γ w ρ p β₁ m
    Γ τ π ψc q a b' α ℓ₁ c' V V' bT μT hT ν' m' E y 𝒳 Z hZdep p₀ wW wl hwW blk lblk h𝒴 ζ hsK hsc
    hblk hlblk hcX hκ₀ hK₀ hκ he hH hcS hFb hΛ).1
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

namespace AbelianGauge

open LatticeGauge LatticeGauge.Abelian AffineSignedPerm Extraction ExteriorAlgebra

/-- **The connected logarithm `E_k^#` at the activity legs at a photon fluctuation family is even**
(the twin of `chamberActivityLogarithm_mem_even`, ChamberStepPremises.lean, at a family `Z`, with
no premise on it; QED3.tex 31a47c5 eq:rgnl-log-activity: the value of the connected logarithm of an
even fluctuation integral, `fluctuationActivity_mem_even`, under the substitution
`funLeft (lexMap Sum.inr)`). -/
theorem chamberActivityLogarithmOf_mem_even (w : Fin 4 → ℝ) (ρ : ℝ) (L : ℕ) [NeZero L] (α : ℝ)
    {κb : Type*} [Fintype κb] (M : ℕ) [NeZero M] (k K' : ℕ) [NeZero K']
    (Z : ((Fin 3 → ZMod (M * K')) × κb ⊕ NoncentralFace (Fin 3) L (M * K') → ℝ) →
      ((Fin 3 → ZMod (L * K')) ⊕ (Fin 3 → ZMod K') → ℂ) →
        LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ)
    (m q : ℝ) (αχ : Set.powersetCard (Fin 3) 1 → ℝ)
    [LinearOrder (FirstLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2)
      (Fin 3 → ZMod (L * (M * K'))))]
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
    (𝒴 Λp : Finset (Finset (Fin 3 → ZMod (L * K')))) (mₖ : ℂ)
    {dom : Set ((LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ))}
    (𝓔 : Finset (Fin 3 → ZMod (L * K')) → dom →
      ExteriorAlgebra ℂ (ActivityLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2) ×ₗ
        Fin 2 → ℂ))
    (X : Finset (Fin 3 → ZMod (L * K')))
    (ζ : (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ)) :
    chamberActivityLogarithmOf w ρ L α M k K' Z m q αχ ν' 𝒳 p₀ wW wl τf τc 𝒴 Λp mₖ 𝓔 X ζ ∈
      CliffordAlgebra.even (0 : QuadraticForm ℂ
        (ActivityLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 → ℂ)) := by
  unfold chamberActivityLogarithmOf
  refine map_mem_even _ ?_
  apply fluctuationActivity_mem_even

end AbelianGauge
