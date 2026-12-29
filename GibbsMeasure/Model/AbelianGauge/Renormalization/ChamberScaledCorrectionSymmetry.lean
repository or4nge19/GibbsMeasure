/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberChargeConjugation
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberChargeBalance

/-!
# The scaled correction at the source polymer families: charge symmetry and balance

[NL1, prop:rgnl-scaled-correction] (QED3.tex:12525–12544 at 31a47c5) asserts
`E_k^*(m, 𝓔) ∈ K_{k+1}^{x,ℂ}` and the norm and Lipschitz bounds. This file proves, at the chain
constants of `…_le_chamber` (ChamberScaledCorrection) and at the source polymer families (all
connected polymers, prescribed by membership), the charge symmetry of `E_k^#` on
`R̃_k^- × 𝔛_k` (eq:rgnl-charge-symmetry of prop:rgnl-symmetries, QED3.tex:12264), and the
charge symmetry and the balance of `E_k^*` (the charge requirement eq:rg-activity-symmetries and
the balance of `K_{k+1}^{x,ℂ}`, QED3.tex:8611–8612, 8647–8654),
together with the norm and Lipschitz clauses. The lift values `hV` of the charge theorem are the
first clause of the chain (the box-coordinate continuity of `F(z, Y)` at the chain constants).

## Main statements

* `AbelianGauge.Extraction.neg_mem_splitGaugeDomain`, `…neg_mem_differenceDomain`,
  `…mem_splitGaugeDomain_prod_of_or_neg`: `R̃_k^-` and `𝔛_k` are symmetric.
* `…_le_connected`: the chain at the source families with the charge clauses of `E_k^#` and
  `E_k^*` and the balance of `E_k^*` (a reduction: the remaining clauses of `K_{k+1}^{x,ℂ}`,
  real data, `k = 0` and `𝒞 = 0` are owed here, Divergences NLM1-8.1-M′; the charge clause at the
  antiperiodic character is ChamberScaledCorrectionSeam's, the reality clause for real data
  ChamberFluctuationLogarithmReality's).

## References

* [NL1] *Nonlinear renormalization step* (QED3.tex at 31a47c5), §§ RGNL symmetries and scaled
  correction.
-/

@[expose] public section

noncomputable section

open Finset ExteriorAlgebra

namespace AbelianGauge.Extraction

open LatticeGauge LatticeGauge.Abelian

section NegDomain

variable {ι : Type*} [Fintype ι] [LinearOrder ι]

/-- **The split gauge domain `R̃_k^-` is symmetric** (home: `Activity`, after `splitGaugeDomain`):
`-B` splits as `-B₀ + -B₁` with the same bounds (`IsSplitGaugeRegular.neg`). -/
theorem neg_mem_splitGaugeDomain {n N M : ℕ} {R θ t₁ t₂ t₃ u₁ u₂ u₃ : ℝ}
    {B : LatticeLink (ι → ZMod (n * N)) ι → ℂ}
    (h : B ∈ splitGaugeDomain n N M R θ t₁ t₂ t₃ u₁ u₂ u₃) :
    -B ∈ splitGaugeDomain n N M R θ t₁ t₂ t₃ u₁ u₂ u₃ := by
  obtain ⟨a₁, h₁, a₂, h₂, a₃, h₃, b₁, h₄, b₂, h₅, b₃, h₆, hB⟩ := h
  exact ⟨a₁, h₁, a₂, h₂, a₃, h₃, b₁, h₄, b₂, h₅, b₃, h₆, hB.neg⟩

omit [Fintype ι] in
/-- **The difference domain `𝔛_k` is symmetric** (home: `Activity`, after `differenceDomain`):
`IsDifferenceBounded.smul` at `-1`. -/
theorem neg_mem_differenceDomain {m n : ℕ} {t₁ t₂ : ℝ} {C : LatticeLink (ι → ZMod m) ι → ℂ}
    (h : C ∈ differenceDomain n t₁ t₂) : -C ∈ differenceDomain n t₁ t₂ := by
  obtain ⟨c₁, h₁, c₂, h₂, hC⟩ := h
  exact ⟨c₁, h₁, c₂, h₂, by simpa using hC.smul (-1)⟩

/-- **The domain `R̃_k^- × 𝔛_k` of `E_k^#` is symmetric**, in the form of the premise `hV` of
`isChargeConjugate_chamberFluctuationLogarithm_of_val_eq`: `ζ` or `-ζ` in it gives `ζ` in it. -/
theorem mem_splitGaugeDomain_prod_of_or_neg {n N M : ℕ} {R θ t₁ t₂ t₃ u₁ u₂ u₃ s₁ s₂ : ℝ}
    {ζ : (LatticeLink (ι → ZMod (n * N)) ι → ℂ) × (LatticeLink (ι → ZMod (n * N)) ι → ℂ)}
    (h : ζ ∈ splitGaugeDomain n N M R θ t₁ t₂ t₃ u₁ u₂ u₃ ×ˢ differenceDomain n s₁ s₂ ∨
      -ζ ∈ splitGaugeDomain n N M R θ t₁ t₂ t₃ u₁ u₂ u₃ ×ˢ differenceDomain n s₁ s₂) :
    ζ ∈ splitGaugeDomain n N M R θ t₁ t₂ t₃ u₁ u₂ u₃ ×ˢ differenceDomain n s₁ s₂ := by
  rcases h with h | h
  · exact h
  · have h₁ := neg_mem_splitGaugeDomain (Set.mem_prod.1 h).1
    have h₂ := neg_mem_differenceDomain (Set.mem_prod.1 h).2
    rw [Prod.fst_neg, neg_neg] at h₁
    rw [Prod.snd_neg, neg_neg] at h₂
    exact Set.mem_prod.2 ⟨h₁, h₂⟩

end NegDomain

end AbelianGauge.Extraction

namespace AbelianGauge

section ScaledCorrectionConnected

open Function Metric ExteriorAlgebra CubicalCell Parametrix ChamberDirac AffineSignedPerm
  Localization Extraction Polymer SimpleGraph MeasureTheory EuclideanSpace
  ExteriorAlgebra.WeightedEven Filter Matrix LatticeGauge LatticeGauge.Abelian

/-- **[NL1, prop:rgnl-scaled-correction] at the source polymer families, with the charge
clauses** (reduction, NOT the source statement: QED3.tex:12525–12544 at 31a47c5 also requires
the remaining clauses of `E_k^* ∈ K_{k+1}^{x,ℂ}`, the real-data membership, `k = 0` and the
restriction to `𝒞 = 0`; Divergences NLM1-8.1-M′). The chain `…_le_chamber` at the families of
the source, each prescribed by membership: all connected polymers in both localizations (`𝒳`,
`𝒴`) and in the Mayer expansion (`Λ`, QED3.tex:12012–12024) and in the reblock sum
`∑_{X̄^L = LY}` (`𝒳'`, eq:rgnl-scaled-correction, QED3.tex:12510–12514). For
`(m, 𝓔) ∈ Ball_k^x(4)`, with `m₀` RN1's scalar counterterm of `𝓔`: `E_k^#` has no unit legs;
`Cg E_k^#(X; -A, -𝒞) = E_k^#(X; A, 𝒞)` on `R̃_k^- × 𝔛_k` (eq:rgnl-charge-symmetry,
QED3.tex:12264, 12405–12496: `isChargeConjugate_chamberFluctuationLogarithm_of_val_eq`, whose lift
values `hV` are the first clause of `…_le_chamber`, at `M ≥ 2L` for every sufficiently large
power `M` of `L`); `E_k^*` is charge symmetric on the level-`k+1` connection domain (the charge
requirement of eq:rg-activity-symmetries, QED3.tex:8647–8654: `IsChargeConjugate.reblockFamily`
with `connectionScale_neg`, the domain inclusion `connectionScale_mem_splitGaugeDomain`,
QED3.tex:12520–12522, and `chamberLegScaling_funLeft_comp_legSpinSubst_firstLegChart`) and
balanced (QED3.tex:8611–8612,
`reblockFamily_chamberFluctuationLogarithm_repr_eq_zero_of_card_ne_chamber`); and
`‖E_k^*‖_{k+1}^x ≤ e^{1/4-6ε}`, all at the periodic character `α_χ = 0` (the charge clauses at the
source's antiperiodic `α_χ = π / e` are `eventually_isChargeConjugate_chamberScaledCorrection_seam`,
ChamberScaledCorrectionSeam; the norm clause there is `…_le_chamber`). On `Ball_k^x(1)`
eq:rgnl-coupling-Lipschitz holds as in `…_le_chamber`, at every fermion boundary character `α_χ`.
The families are the source's `H_k^#`: those of `…_le_chamber` at the source frame `τ_f = τ_k`,
`τ_c = τ(z', z)` (`coarseTransportMap`), `Λ_c = 3 L^k ⌊L/2⌋`
(`…_le_chamber_transport`; QED3.tex:7618–7657), whose coarse phases satisfy
`e^{iqτ_c(-B)} = (e^{iqτ_c B})⁻¹` (`expPhaseC_neg`, the gauge clause of the charge symmetry). -/
theorem exists_chargeCeiling_activityNorm_reblockFamily_chamberFluctuationLogarithm_le_connected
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
      ∀ {𝒴 : Finset (Finset (Fin 3 → ZMod (L * K')))},
      (∀ Y, Y ∈ 𝒴 ↔ ((cubeWallGraph (Fin 3) (ZMod (L * K'))).induce
        (Y : Set (Fin 3 → ZMod (L * K')))).Connected) →
      0 ≤ m →
      m ≤ 1 / (L ^ k : ℕ) →
      ∀ {θ₀ θ₁ : ℝ},
      ∀ {CT : ℝ},
      |q| = e →
      θ₀ * (L ^ k : ℕ) = e ^ (-3 / 4 + ε) →
      θ₁ * (L ^ k : ℕ) = e ^ (-3 / 4 + ε) + e ^ (-1 + 2 * ε) + e ^ (-3 / 4 + 4 * ε) / 4 →
      (∀ X, X ∈ 𝒳 ↔ ((cubeWallGraph (Fin 3) (ZMod (L * K'))).induce
        (X : Set (Fin 3 → ZMod (L * K')))).Connected) →
      wW ≤ 7 →
      wl = legWeight (CT * e ^ (-1 / 4 : ℝ) / 4) (e ^ (-1 / 4 : ℝ) / 4) (e ^ (-1 / 4 + ε) / 4) →
      0 ≤ ν' →
      ν' * (48 * (L ^ k * M : ℕ) ^ 3) = M ^ 3 →
      reconstructionRowConstant L (1 - (L : ℝ)⁻¹) = CT →
      ∀ {Λp : Finset (Finset (Fin 3 → ZMod (L * K')))},
      (∀ Y, Y ∈ Λp ↔ ((cubeWallGraph (Fin 3) (ZMod (L * K'))).induce
        (Y : Set (Fin 3 → ZMod (L * K')))).Connected) →
      ∀ {𝒳' : Finset (Finset (Fin 3 → ZMod (L * K')))},
      (∀ X, X ∈ 𝒳' ↔ ((cubeWallGraph (Fin 3) (ZMod (L * K'))).induce
        (X : Set (Fin 3 → ZMod (L * K')))).Connected) →
      p₀ ≤ e ^ (-ε / 4) →
      (∀ (mₖ : ℂ) (𝓔 : Finset (Fin 3 → ZMod (L * K')) → connectionDomain (ι := Fin 3) (L ^ k) (L *
        (M * K')) M ((L : ℝ) * M) θ (connectionThreshold e ε 1) (connectionThreshold e ε 2)
        (connectionThreshold e ε 3) (e ^ (-1 + 2 * ε)) (e ^ (-1 + 3 * ε)) → ExteriorAlgebra ℂ
        (ActivityLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 → ℂ)),
        𝓔 ∈ chamberActivitySpace (L ^ k) (L * (M * K')) M (L * K') e ε θ κd ((L : ℝ) * M) →
        activityNorm (fun g ↦ activityLegWeight (e ^ (-1 / 4 : ℝ)) (e ^ (-1 / 4 + ε)) (ofLex g).1)
          κd (size (L * K')) Set.univ 𝓔 ≤ ENNReal.ofReal (4 * e ^ (1 / 4 - 7 * ε)) →
        ‖mₖ‖ ≤ 4 * e ^ (3 / 4 - 8 * ε) →
        ∃ m₀ : ℂ, (∀ c, massCounterterm (fun x : ChamberSite (L ^ k * (L * (M * K'))) ↦ cubeIndex (L
          ^ k * M) (L * K') x.1) (ordinaryGen (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2)
          (Fin 3 → ZMod (L * (M * K'))) 0) (ordinaryGen (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2
          ⊕ Fin 2) (Fin 3 → ZMod (L * (M * K'))) 1) (smallPolymers (L * K') L) ν' (polymerLiftSign
          (L ^ k * M) (L * K')) (fun X ↦ map (Function.ExtendByZero.linearMap ℂ ℂ (lexMap (Sum.inr :
          ActivityLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2) → FirstLeg (L ^ k * (L *
          (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2) (Fin 3 → ZMod (L * (M * K')))))) (extendFamily _ 𝓔
          X 0)) c = m₀ • 1) ∧
          (∀ X ζ,
            chamberFluctuationLogarithm chamberGamma w ρ (ZMod.torusCast _)
            (torusBlockIndex (L ^ k) (L * (M * K'))) m chamberGammaFive
            (nestedPhaseMap (ZMod.torusCast _) L k ZMod.torusLift) (torusBlockIndex L (M * K'))
            (expPhaseC q (coarseTransportMap (ZMod.torusCast _) L k (L * (M * K')))) q
            (1 / (L ^ k : ℕ))
            (blockPenaltyCoeff L k) α (L ^ k) (L : ℝ)⁻¹ (Complex.I • chamberGamma 1)
            (-(Complex.I • chamberGamma 1)) (blockPenaltyCoeff L k) ((L ^ k : ℕ) * m)
            ((1 / (L ^ k : ℕ) : ℝ) ^ α) ν'
            (mₖ + m₀) (remainderFamily (fun x : ChamberSite (L ^ k * (L * (M * K'))) ↦ cubeIndex (L
            ^ k * M) (L * K') x.1) (ordinaryGen (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2)
            (Fin 3 → ZMod (L * (M * K'))) 0) (ordinaryGen (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin
            2 ⊕ Fin 2) (Fin 3 → ZMod (L * (M * K'))) 1) (smallPolymers (L * K') L) ν'
            (polymerLiftSign (L ^ k * M) (L * K')) 0 (fun X ζ ↦ map (Function.ExtendByZero.linearMap
            ℂ ℂ (lexMap (Sum.inr : ActivityLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2) →
            FirstLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2) (Fin 3 → ZMod (L * (M *
            K')))))) (extendFamily _ 𝓔 X ζ))) (localInteraction (fun x : ChamberSite (L ^ k * (L *
            (M * K'))) ↦ cubeIndex (L ^ k * M) (L * K') x.1) (ordinaryGen (L ^ k * (L * (M * K')))
            (L ^ k * M) (Fin 2 ⊕ Fin 2) (Fin 3 → ZMod (L * (M * K'))) 0) (ordinaryGen (L ^ k * (L *
            (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2) (Fin 3 → ZMod (L * (M * K'))) 1) ν' (mₖ + m₀) 0)
            𝒳 bE p₀ wW wl 𝒴 Λp X ζ ∈ supportAlg ℂ (Set.range (Sum.inr :
              ActivityLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2) →
                FirstLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2)
                  (Fin 3 → ZMod (L * (M * K')))))) ∧
          IsChargeConjugate (legSpinSubst firstLegChart (Equiv.swap 0 1)
              ![Complex.I • chamberGamma 1, -(Complex.I • chamberGamma 1)])
            (splitGaugeDomain (L ^ k) (L * (M * K')) M ((L : ℝ) * M) θ
              ((1 - e ^ ε) * connectionThreshold e ε 1) ((1 - e ^ ε) * connectionThreshold e ε 2)
              ((1 - e ^ ε) * connectionThreshold e ε 3) (connectionThreshold e ε 1)
              (connectionThreshold e ε 2) (connectionThreshold e ε 3) ×ˢ
              differenceDomain (L ^ k) (e ^ (-1 + 2 * ε)) (e ^ (-1 + 3 * ε)))
            (chamberFluctuationLogarithm chamberGamma w ρ (ZMod.torusCast _)
            (torusBlockIndex (L ^ k) (L * (M * K'))) m chamberGammaFive
            (nestedPhaseMap (ZMod.torusCast _) L k ZMod.torusLift) (torusBlockIndex L (M * K'))
            (expPhaseC q (coarseTransportMap (ZMod.torusCast _) L k (L * (M * K')))) q
            (1 / (L ^ k : ℕ))
            (blockPenaltyCoeff L k) α (L ^ k) (L : ℝ)⁻¹ (Complex.I • chamberGamma 1)
            (-(Complex.I • chamberGamma 1)) (blockPenaltyCoeff L k) ((L ^ k : ℕ) * m)
            ((1 / (L ^ k : ℕ) : ℝ) ^ α) ν'
            (mₖ + m₀) (remainderFamily (fun x : ChamberSite (L ^ k * (L * (M * K'))) ↦ cubeIndex (L
            ^ k * M) (L * K') x.1) (ordinaryGen (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2)
            (Fin 3 → ZMod (L * (M * K'))) 0) (ordinaryGen (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin
            2 ⊕ Fin 2) (Fin 3 → ZMod (L * (M * K'))) 1) (smallPolymers (L * K') L) ν'
            (polymerLiftSign (L ^ k * M) (L * K')) 0 (fun X ζ ↦ map (Function.ExtendByZero.linearMap
            ℂ ℂ (lexMap (Sum.inr : ActivityLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2) →
            FirstLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2) (Fin 3 → ZMod (L * (M *
            K')))))) (extendFamily _ 𝓔 X ζ))) (localInteraction (fun x : ChamberSite (L ^ k * (L *
            (M * K'))) ↦ cubeIndex (L ^ k * M) (L * K') x.1) (ordinaryGen (L ^ k * (L * (M * K')))
            (L ^ k * M) (Fin 2 ⊕ Fin 2) (Fin 3 → ZMod (L * (M * K'))) 0) (ordinaryGen (L ^ k * (L *
            (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2) (Fin 3 → ZMod (L * (M * K'))) 1) ν' (mₖ + m₀) 0)
            𝒳 bE p₀ wW wl 𝒴 Λp) ∧
          IsChargeConjugate (chamberChargeConj (Complex.I • chamberGamma 1))
            (connectionDomain (ι := Fin 3) (L * L ^ k) (M * K') M ((L : ℝ) * M) θ
            (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * e) ε 1)
            (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * e) ε 2)
            (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * e) ε 3)
            (((L : ℝ) ^ (1 / 2 : ℝ) * e) ^ (-1 + 2 * ε))
            (((L : ℝ) ^ (1 / 2 : ℝ) * e) ^ (-1 + 3 * ε)))
            (reblockFamily 𝒳' (fun X ↦ X.image (torusCoarse L K'))
            (chamberLegScaling
            (show L ^ k * (L * (M * K')) = L * L ^ k * (M * K') by ring)
            (show L ^ k * M ≤ L * L ^ k * M by
              rw [mul_assoc]; exact Nat.le_mul_of_pos_left _ (NeZero.pos L)) (L : ℝ) α ∘ₗ
            LinearMap.funLeft ℂ ℂ (lexMap (Sum.inr : ActivityLeg (L ^ k * (L * (M * K')))
              (L ^ k * M) (Fin 2 ⊕ Fin 2) → FirstLeg (L ^ k * (L * (M * K'))) (L ^ k * M)
              (Fin 2 ⊕ Fin 2) (Fin 3 → ZMod (L * (M * K'))))))
            (connectionScale L (L ^ k) (M * K')) (fun X ζ ↦
            chamberFluctuationLogarithm chamberGamma w ρ (ZMod.torusCast _)
            (torusBlockIndex (L ^ k) (L * (M * K'))) m chamberGammaFive
            (nestedPhaseMap (ZMod.torusCast _) L k ZMod.torusLift) (torusBlockIndex L (M * K'))
            (expPhaseC q (coarseTransportMap (ZMod.torusCast _) L k (L * (M * K')))) q
            (1 / (L ^ k : ℕ))
            (blockPenaltyCoeff L k) α (L ^ k) (L : ℝ)⁻¹ (Complex.I • chamberGamma 1)
            (-(Complex.I • chamberGamma 1)) (blockPenaltyCoeff L k) ((L ^ k : ℕ) * m)
            ((1 / (L ^ k : ℕ) : ℝ) ^ α) ν'
            (mₖ + m₀) (remainderFamily (fun x : ChamberSite (L ^ k * (L * (M * K'))) ↦ cubeIndex (L
            ^ k * M) (L * K') x.1) (ordinaryGen (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2)
            (Fin 3 → ZMod (L * (M * K'))) 0) (ordinaryGen (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin
            2 ⊕ Fin 2) (Fin 3 → ZMod (L * (M * K'))) 1) (smallPolymers (L * K') L) ν'
            (polymerLiftSign (L ^ k * M) (L * K')) 0 (fun X ζ ↦ map (Function.ExtendByZero.linearMap
            ℂ ℂ (lexMap (Sum.inr : ActivityLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2) →
            FirstLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2) (Fin 3 → ZMod (L * (M *
            K')))))) (extendFamily _ 𝓔 X ζ))) (localInteraction (fun x : ChamberSite (L ^ k * (L *
            (M * K'))) ↦ cubeIndex (L ^ k * M) (L * K') x.1) (ordinaryGen (L ^ k * (L * (M * K')))
            (L ^ k * M) (Fin 2 ⊕ Fin 2) (Fin 3 → ZMod (L * (M * K'))) 0) (ordinaryGen (L ^ k * (L *
            (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2) (Fin 3 → ZMod (L * (M * K'))) 1) ν' (mₖ + m₀) 0)
            𝒳 bE p₀ wW wl 𝒴 Λp X ζ)) ∧
          (∀ Y ζ (S : Finset (ActivityLeg (L * L ^ k * (M * K')) (L * L ^ k * M) (Fin 2 ⊕ Fin 2) ×ₗ
              Fin 2)), (S.filter fun g ↦ (ofLex g).2 = 0).card ≠
              (S.filter fun g ↦ (ofLex g).2 = 1).card →
            (Pi.basisFun ℂ _).ExteriorAlgebra.repr
            ((reblockFamily 𝒳' (fun X ↦ X.image (torusCoarse L K'))
            (chamberLegScaling
            (show L ^ k * (L * (M * K')) = L * L ^ k * (M * K') by ring)
            (show L ^ k * M ≤ L * L ^ k * M by
              rw [mul_assoc]; exact Nat.le_mul_of_pos_left _ (NeZero.pos L)) (L : ℝ) α ∘ₗ
            LinearMap.funLeft ℂ ℂ (lexMap (Sum.inr : ActivityLeg (L ^ k * (L * (M * K')))
              (L ^ k * M) (Fin 2 ⊕ Fin 2) → FirstLeg (L ^ k * (L * (M * K'))) (L ^ k * M)
              (Fin 2 ⊕ Fin 2) (Fin 3 → ZMod (L * (M * K'))))))
            (connectionScale L (L ^ k) (M * K')) (fun X ζ ↦
            chamberFluctuationLogarithm chamberGamma w ρ (ZMod.torusCast _)
            (torusBlockIndex (L ^ k) (L * (M * K'))) m chamberGammaFive
            (nestedPhaseMap (ZMod.torusCast _) L k ZMod.torusLift) (torusBlockIndex L (M * K'))
            (expPhaseC q (coarseTransportMap (ZMod.torusCast _) L k (L * (M * K')))) q
            (1 / (L ^ k : ℕ))
            (blockPenaltyCoeff L k) α (L ^ k) (L : ℝ)⁻¹ (Complex.I • chamberGamma 1)
            (-(Complex.I • chamberGamma 1)) (blockPenaltyCoeff L k) ((L ^ k : ℕ) * m)
            ((1 / (L ^ k : ℕ) : ℝ) ^ α) ν'
            (mₖ + m₀) (remainderFamily (fun x : ChamberSite (L ^ k * (L * (M * K'))) ↦ cubeIndex (L
            ^ k * M) (L * K') x.1) (ordinaryGen (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2)
            (Fin 3 → ZMod (L * (M * K'))) 0) (ordinaryGen (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin
            2 ⊕ Fin 2) (Fin 3 → ZMod (L * (M * K'))) 1) (smallPolymers (L * K') L) ν'
            (polymerLiftSign (L ^ k * M) (L * K')) 0 (fun X ζ ↦ map (Function.ExtendByZero.linearMap
            ℂ ℂ (lexMap (Sum.inr : ActivityLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2) →
            FirstLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2) (Fin 3 → ZMod (L * (M *
            K')))))) (extendFamily _ 𝓔 X ζ))) (localInteraction (fun x : ChamberSite (L ^ k * (L *
            (M * K'))) ↦ cubeIndex (L ^ k * M) (L * K') x.1) (ordinaryGen (L ^ k * (L * (M * K')))
            (L ^ k * M) (Fin 2 ⊕ Fin 2) (Fin 3 → ZMod (L * (M * K'))) 0) (ordinaryGen (L ^ k * (L *
            (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2) (Fin 3 → ZMod (L * (M * K'))) 1) ν' (mₖ + m₀) 0)
            𝒳 bE p₀ wW wl 𝒴 Λp X ζ)) Y ζ) S = 0) ∧
          activityNorm (fun g : ActivityLeg (L * L ^ k * (M * K')) (L * L ^ k * M) (Fin 2 ⊕ Fin 2)
            ×ₗ Fin 2 ↦
            activityLegWeight (((L : ℝ) ^ (1 / 2 : ℝ) * e) ^ (-1 / 4 : ℝ))
            (((L : ℝ) ^ (1 / 2 : ℝ) * e) ^ (-1 / 4 + ε)) (ofLex g).1) κd (size K')
            (connectionDomain (ι := Fin 3) (L * L ^ k) (M * K') M ((L : ℝ) * M) θ
            (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * e) ε 1)
            (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * e) ε 2)
            (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * e) ε 3)
            (((L : ℝ) ^ (1 / 2 : ℝ) * e) ^ (-1 + 2 * ε))
            (((L : ℝ) ^ (1 / 2 : ℝ) * e) ^ (-1 + 3 * ε)))
            (reblockFamily 𝒳' (fun X ↦ X.image (torusCoarse L K'))
            (chamberLegScaling
            (show L ^ k * (L * (M * K')) = L * L ^ k * (M * K') by ring)
            (show L ^ k * M ≤ L * L ^ k * M by
              rw [mul_assoc]; exact Nat.le_mul_of_pos_left _ (NeZero.pos L)) (L : ℝ) α ∘ₗ
            LinearMap.funLeft ℂ ℂ (lexMap (Sum.inr : ActivityLeg (L ^ k * (L * (M * K')))
              (L ^ k * M) (Fin 2 ⊕ Fin 2) → FirstLeg (L ^ k * (L * (M * K'))) (L ^ k * M)
              (Fin 2 ⊕ Fin 2) (Fin 3 → ZMod (L * (M * K'))))))
            (connectionScale L (L ^ k) (M * K')) (fun X ζ ↦
            chamberFluctuationLogarithm chamberGamma w ρ (ZMod.torusCast _)
            (torusBlockIndex (L ^ k) (L * (M * K'))) m chamberGammaFive
            (nestedPhaseMap (ZMod.torusCast _) L k ZMod.torusLift) (torusBlockIndex L (M * K'))
            (expPhaseC q (coarseTransportMap (ZMod.torusCast _) L k (L * (M * K')))) q
            (1 / (L ^ k : ℕ))
            (blockPenaltyCoeff L k) α (L ^ k) (L : ℝ)⁻¹ (Complex.I • chamberGamma 1)
            (-(Complex.I • chamberGamma 1)) (blockPenaltyCoeff L k) ((L ^ k : ℕ) * m)
            ((1 / (L ^ k : ℕ) : ℝ) ^ α) ν'
            (mₖ + m₀) (remainderFamily (fun x : ChamberSite (L ^ k * (L * (M * K'))) ↦ cubeIndex (L
            ^ k * M) (L * K') x.1) (ordinaryGen (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2)
            (Fin 3 → ZMod (L * (M * K'))) 0) (ordinaryGen (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin
            2 ⊕ Fin 2) (Fin 3 → ZMod (L * (M * K'))) 1) (smallPolymers (L * K') L) ν'
            (polymerLiftSign (L ^ k * M) (L * K')) 0 (fun X ζ ↦ map (Function.ExtendByZero.linearMap
            ℂ ℂ (lexMap (Sum.inr : ActivityLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2) →
            FirstLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2) (Fin 3 → ZMod (L * (M *
            K')))))) (extendFamily _ 𝓔 X ζ))) (localInteraction (fun x : ChamberSite (L ^ k * (L *
            (M * K'))) ↦ cubeIndex (L ^ k * M) (L * K') x.1) (ordinaryGen (L ^ k * (L * (M * K')))
            (L ^ k * M) (Fin 2 ⊕ Fin 2) (Fin 3 → ZMod (L * (M * K'))) 0) (ordinaryGen (L ^ k * (L *
            (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2) (Fin 3 → ZMod (L * (M * K'))) 1) ν' (mₖ + m₀) 0)
            𝒳 bE p₀ wW wl 𝒴 Λp X ζ)) ≤ ENNReal.ofReal (e ^ (1 / 4 - 6 * ε))) ∧
      ∀ (αχ : Set.powersetCard (Fin 3) 1 → ℝ) (m₁ m₂ : ℂ) (𝓔₁ 𝓔₂ : Finset (Fin 3 → ZMod (L * K')) →
      connectionDomain (ι := Fin 3) (L ^ k)
        (L * (M * K')) M ((L : ℝ) * M) θ (connectionThreshold e ε 1) (connectionThreshold e ε 2)
        (connectionThreshold e ε 3) (e ^ (-1 + 2 * ε)) (e ^ (-1 + 3 * ε)) → ExteriorAlgebra ℂ
        (ActivityLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 → ℂ)),
      𝓔₁ ∈ chamberActivitySpace (L ^ k) (L * (M * K')) M (L * K') e ε θ κd ((L : ℝ) * M) →
      𝓔₂ ∈ chamberActivitySpace (L ^ k) (L * (M * K')) M (L * K') e ε θ κd ((L : ℝ) * M) →
      activityNorm (fun g ↦ activityLegWeight (e ^ (-1 / 4 : ℝ)) (e ^ (-1 / 4 + ε)) (ofLex g).1) κd
        (size (L * K')) Set.univ 𝓔₁ ≤ ENNReal.ofReal (e ^ (1 / 4 - 7 * ε)) →
      activityNorm (fun g ↦ activityLegWeight (e ^ (-1 / 4 : ℝ)) (e ^ (-1 / 4 + ε)) (ofLex g).1) κd
        (size (L * K')) Set.univ 𝓔₂ ≤ ENNReal.ofReal (e ^ (1 / 4 - 7 * ε)) →
      ‖m₁‖ ≤ e ^ (3 / 4 - 8 * ε) →
      ‖m₂‖ ≤ e ^ (3 / 4 - 8 * ε) →
      ∃ m₀₁ m₀₂ : ℂ, (∀ c, massCounterterm (fun x : ChamberSite (L ^ k * (L * (M * K'))) ↦ cubeIndex
        (L ^ k * M) (L * K') x.1) (ordinaryGen (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2)
        (Fin 3 → ZMod (L * (M * K'))) 0) (ordinaryGen (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕
        Fin 2) (Fin 3 → ZMod (L * (M * K'))) 1) (smallPolymers (L * K') L) ν' (polymerLiftSign (L ^
        k * M) (L * K')) (fun X ↦ map (Function.ExtendByZero.linearMap ℂ ℂ (lexMap (Sum.inr :
        ActivityLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2) → FirstLeg (L ^ k * (L * (M
        * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2) (Fin 3 → ZMod (L * (M * K')))))) (extendFamily _ 𝓔₁ X
        0)) c = m₀₁ • 1) ∧
        (∀ c, massCounterterm (fun x : ChamberSite (L ^ k * (L * (M * K'))) ↦ cubeIndex (L ^ k * M)
          (L * K') x.1) (ordinaryGen (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2) (Fin 3 →
          ZMod (L * (M * K'))) 0) (ordinaryGen (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2)
          (Fin 3 → ZMod (L * (M * K'))) 1) (smallPolymers (L * K') L) ν' (polymerLiftSign (L ^ k *
          M) (L * K')) (fun X ↦ map (Function.ExtendByZero.linearMap ℂ ℂ (lexMap (Sum.inr :
          ActivityLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2) → FirstLeg (L ^ k * (L *
          (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2) (Fin 3 → ZMod (L * (M * K')))))) (extendFamily _ 𝓔₂
          X 0)) c = m₀₂ • 1) ∧
        activityNorm (fun g : ActivityLeg (L * L ^ k * (M * K')) (L * L ^ k * M) (Fin 2 ⊕ Fin 2)
            ×ₗ Fin 2 ↦
            activityLegWeight (((L : ℝ) ^ (1 / 2 : ℝ) * e) ^ (-1 / 4 : ℝ))
            (((L : ℝ) ^ (1 / 2 : ℝ) * e) ^ (-1 / 4 + ε)) (ofLex g).1) κd (size K')
          (connectionDomain (ι := Fin 3) (L * L ^ k) (M * K') M ((L : ℝ) * M) θ
          (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * e) ε 1)
          (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * e) ε 2)
          (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * e) ε 3)
          (((L : ℝ) ^ (1 / 2 : ℝ) * e) ^ (-1 + 2 * ε)) (((L : ℝ) ^ (1 / 2 : ℝ) * e) ^ (-1 + 3 * ε)))
          (reblockFamily 𝒳' (fun X ↦ X.image (torusCoarse L K'))
            (chamberLegScaling
            (show L ^ k * (L * (M * K')) = L * L ^ k * (M * K') by ring)
            (show L ^ k * M ≤ L * L ^ k * M by
              rw [mul_assoc]; exact Nat.le_mul_of_pos_left _ (NeZero.pos L)) (L : ℝ) α ∘ₗ
            LinearMap.funLeft ℂ ℂ (lexMap (Sum.inr : ActivityLeg (L ^ k * (L * (M * K')))
              (L ^ k * M) (Fin 2 ⊕ Fin 2) → FirstLeg (L ^ k * (L * (M * K'))) (L ^ k * M)
              (Fin 2 ⊕ Fin 2) (Fin 3 → ZMod (L * (M * K'))))))
          (connectionScale L (L ^ k) (M * K')) (fun X ζ ↦
          chamberFluctuationLogarithm chamberGamma w ρ (ZMod.torusCast _)
          (torusBlockIndex (L ^ k) (L * (M * K'))) m chamberGammaFive
          (nestedPhaseMap (ZMod.torusCast _) L k ZMod.torusLift) (torusBlockIndex L (M * K'))
          (expPhaseC q (coarseTransportMap (ZMod.torusCast _) L k (L * (M * K')))) q
          (1 / (L ^ k : ℕ))
          (blockPenaltyCoeff L k) α (L ^ k) (L : ℝ)⁻¹ (Complex.I • chamberGamma 1)
          (-(Complex.I • chamberGamma 1)) (blockPenaltyCoeff L k) ((L ^ k : ℕ) * m)
          ((1 / (L ^ k : ℕ) : ℝ) ^ α) ν'
          (m₁ + m₀₁) (fun X ζ ↦ remainderFamily (fun x : ChamberSite (L ^ k * (L * (M * K'))) ↦
          cubeIndex (L ^
          k * M) (L * K') x.1) (ordinaryGen (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2)
          (Fin 3 → ZMod (L * (M * K'))) 0) (ordinaryGen (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2
          ⊕ Fin 2) (Fin 3 → ZMod (L * (M * K'))) 1) (smallPolymers (L * K') L) ν' (polymerLiftSign
          (L ^ k * M) (L * K')) 0 (fun X ζ ↦ map (Function.ExtendByZero.linearMap ℂ ℂ (lexMap (Sum.inr
          : ActivityLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2) → FirstLeg (L ^ k * (L
          * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2) (Fin 3 → ZMod (L * (M * K')))))) (extendFamily _
          𝓔₁ X ζ)) X (ζ.1 - fun l ↦ ((CubicalCochain.seam (n := fun _ ↦ L ^ k * (L * (M * K'))) αχ
          (LatticeLink.equivCubicalCell l) : ℝ) : ℂ), ζ.2)) (localInteraction (fun x : ChamberSite
          (L ^ k * (L * (M * K'))) ↦ cubeIndex (L ^
          k * M) (L * K') x.1) (ordinaryGen (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2)
          (Fin 3 → ZMod (L * (M * K'))) 0) (ordinaryGen (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2
          ⊕ Fin 2) (Fin 3 → ZMod (L * (M * K'))) 1) ν' (m₁ + m₀₁) 0) 𝒳 bE p₀ wW wl 𝒴 Λp X (ζ.1 + fun
          l ↦ ((CubicalCochain.seam (n := fun _ ↦ L ^ k * (L * (M * K'))) αχ
          (LatticeLink.equivCubicalCell l) : ℝ) : ℂ), ζ.2)) -
          reblockFamily 𝒳' (fun X ↦ X.image (torusCoarse L K'))
            (chamberLegScaling
            (show L ^ k * (L * (M * K')) = L * L ^ k * (M * K') by ring)
            (show L ^ k * M ≤ L * L ^ k * M by
              rw [mul_assoc]; exact Nat.le_mul_of_pos_left _ (NeZero.pos L)) (L : ℝ) α ∘ₗ
            LinearMap.funLeft ℂ ℂ (lexMap (Sum.inr : ActivityLeg (L ^ k * (L * (M * K')))
              (L ^ k * M) (Fin 2 ⊕ Fin 2) → FirstLeg (L ^ k * (L * (M * K'))) (L ^ k * M)
              (Fin 2 ⊕ Fin 2) (Fin 3 → ZMod (L * (M * K'))))))
          (connectionScale L (L ^ k) (M * K')) (fun X ζ ↦
          chamberFluctuationLogarithm chamberGamma w ρ (ZMod.torusCast _)
          (torusBlockIndex (L ^ k) (L * (M * K'))) m chamberGammaFive
          (nestedPhaseMap (ZMod.torusCast _) L k ZMod.torusLift) (torusBlockIndex L (M * K'))
          (expPhaseC q (coarseTransportMap (ZMod.torusCast _) L k (L * (M * K')))) q
          (1 / (L ^ k : ℕ))
          (blockPenaltyCoeff L k) α (L ^ k) (L : ℝ)⁻¹ (Complex.I • chamberGamma 1)
          (-(Complex.I • chamberGamma 1)) (blockPenaltyCoeff L k) ((L ^ k : ℕ) * m)
          ((1 / (L ^ k : ℕ) : ℝ) ^ α) ν'
          (m₂ + m₀₂)
          (fun X ζ ↦ remainderFamily (fun x : ChamberSite (L ^ k * (L * (M * K'))) ↦ cubeIndex (L ^
          k * M) (L
          * K') x.1) (ordinaryGen (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2) (Fin 3 → ZMod
          (L * (M * K'))) 0) (ordinaryGen (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2) (Fin
          3 → ZMod (L * (M * K'))) 1) (smallPolymers (L * K') L) ν' (polymerLiftSign (L ^ k * M) (L
          * K')) 0 (fun X ζ ↦ map (Function.ExtendByZero.linearMap ℂ ℂ (lexMap (Sum.inr : ActivityLeg
          (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2) → FirstLeg (L ^ k * (L * (M * K')))
          (L ^ k * M) (Fin 2 ⊕ Fin 2) (Fin 3 → ZMod (L * (M * K')))))) (extendFamily _ 𝓔₂ X ζ)) X
          (ζ.1 - fun l ↦ ((CubicalCochain.seam (n := fun _ ↦ L ^ k * (L * (M * K'))) αχ
          (LatticeLink.equivCubicalCell l) : ℝ) : ℂ), ζ.2))
          (localInteraction (fun x : ChamberSite (L ^ k * (L * (M * K'))) ↦ cubeIndex (L ^ k * M) (L
          * K') x.1) (ordinaryGen (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2) (Fin 3 → ZMod
          (L * (M * K'))) 0) (ordinaryGen (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2) (Fin
          3 → ZMod (L * (M * K'))) 1) ν' (m₂ + m₀₂) 0) 𝒳 bE p₀ wW wl 𝒴 Λp X (ζ.1 + fun l ↦
          ((CubicalCochain.seam (n := fun _ ↦ L ^ k * (L * (M * K'))) αχ
          (LatticeLink.equivCubicalCell l) : ℝ) : ℂ), ζ.2))) ≤
          ENNReal.ofReal (e ^ (1 / 4 - 6 * ε) * (‖m₁ - m₂‖ / e ^ (3 / 4 - 8 * ε) + (activityNorm
            (fun g ↦ activityLegWeight (e ^ (-1 / 4 : ℝ)) (e ^ (-1 / 4 + ε)) (ofLex g).1) κd (size
            (L * K')) Set.univ (𝓔₁ - 𝓔₂)).toReal / e ^ (1 / 4 - 7 * ε))) := by
  have hL1 : 1 < L := lt_of_lt_of_le (by norm_num) hL8
  have hL1' : (1 : ℝ) < L := Nat.one_lt_cast.2 hL1
  have hL3 : 3 ≤ L := le_trans (by norm_num) hL8
  obtain ⟨ϑ, hϑ, C, hC, CV, hCV, CC, hCC, CP, γP, hCP, hγP, hγP1, κd, hκ, hLκ, hev⟩ :=
    exists_chargeCeiling_activityNorm_reblockFamily_chamberFluctuationLogarithm_le_chamber_transport
      w ρ hw hρ hw0 hw3 hρ1 L hL hL8 hα0 hα1 hθ0 hθ1 bE
  have hpow : ∀ᶠ M in Filter.map (L ^ ·) atTop, 2 * L ≤ M :=
    Filter.eventually_map.2 ((Filter.eventually_ge_atTop 2).mono fun j hj ↦
      (Nat.mul_le_mul_right L (by omega : 2 ≤ L)).trans
        ((sq L).symm.le.trans (Nat.pow_le_pow_right (by omega) hj)))
  refine ⟨ϑ, hϑ, C, hC, CV, hCV, CC, hCC, CP, γP, hCP, hγP, hγP1, κd, hκ, hLκ,
    (hev.and hpow).mono fun M hM ↦ ?_⟩
  intro _ ε hε hε'
  refine (hM.1 ε hε hε').elim fun ē hēē ↦ ?_
  have hc0 : 0 < 1 - (L : ℝ) ^ (-7 / 8 + ε / 2) :=
    sub_pos.2 (Real.rpow_lt_one_of_one_lt_of_neg hL1' (by linarith))
  refine (exists_pos_forall_le_of_eventually_nhdsGT (eventually_mul_rpow_le 1 hc0 hε)).elim
    fun ē₂ hē₂₂ ↦ ?_
  refine ⟨min ē ē₂, lt_min hēē.1 hē₂₂.1, fun e he heē₀ ↦ ?_⟩
  have hc : e ^ ε ≤ 1 - (L : ℝ) ^ (-7 / 8 + ε / 2) :=
    (one_mul (e ^ ε)).symm.le.trans (hē₂₂.2 e he (heē₀.trans (min_le_right _ _)))
  intro k K' _ m q _ _ _ _ ν' 𝒳 p₀ _ wW wl _ _ hwW hK' hk 𝒴 h𝒴
    hm0 hm1 θ₀ θ₁ CT hq hθ₀ hθ₁ h𝒳 hwW7 hwl hν' hν'M hCT Λp hΛp 𝒳' h𝒳' hp₀
  have hX : ∀ X : Finset (Fin 3 → ZMod (L * K')), ((cubeWallGraph (Fin 3) (ZMod (L * K'))).induce
      (X : Set (Fin 3 → ZMod (L * K')))).Connected → X.Nonempty := fun X h ↦
    Finset.coe_nonempty.1 (Set.nonempty_coe_sort.1 h.nonempty)
  have key := hēē.2 e he (heē₀.trans (min_le_left _ _)) (k := k) (K' := K') m q ν' 𝒳 p₀ wW wl
    hwW hK' hk (𝒴 := 𝒴) (fun Y hY ↦ (h𝒴 Y).1 hY) hm0 hm1 hq hθ₀ hθ₁
    (fun X hX' ↦ ⟨hX X ((h𝒳 X).1 hX'), (h𝒳 X).1 hX'⟩) hwW7 hwl hν' hν'M hCT hΛp (𝒳' := 𝒳')
    (fun X hX' ↦ (h𝒳' X).1 hX') hp₀
  have hsc := chamberScale_conditions (L := L) (M := M) hL3 NeZero.one_le hK'
  refine ⟨fun mₖ 𝓔 h𝓔 hn hm ↦ ?_, key.2.2.2⟩
  -- the charge clauses at the periodic character: `A_χ = 0` at `α_χ = 0`
  have hS0 : (fun l : LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) ↦
      ((CubicalCochain.seam (n := fun _ ↦ L ^ k * (L * (M * K')))
        (0 : Set.powersetCard (Fin 3) 1 → ℝ) (LatticeLink.equivCubicalCell l) : ℝ) : ℂ)) = 0 := by
    funext l
    simp
  refine (key.2.2.1 0 mₖ 𝓔 h𝓔 hn hm).elim fun m₀ hm₀ ↦ ?_
  simp only [hS0, sub_zero, add_zero, Prod.mk.eta] at hm₀
  have hEk := isChargeConjugate_chamberFluctuationLogarithm_of_val_eq w ρ m
    (nestedPhaseMap (ZMod.torusCast _) L k ZMod.torusLift)
    (coarseTransportMap (ZMod.torusCast _) L k (L * (M * K'))) q (1 / (L ^ k : ℕ))
    (blockPenaltyCoeff L k) α (L ^ k) hM.2 (L : ℝ)⁻¹ (blockPenaltyCoeff L k) ((L ^ k : ℕ) * m)
    ((1 / (L ^ k : ℕ) : ℝ) ^ α) ν' (mₖ + m₀)
    (remainderFamily (fun x : ChamberSite (L ^ k * (L * (M * K'))) ↦
      cubeIndex (L ^ k * M) (L * K') x.1)
      (ordinaryGen (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2)
        (Fin 3 → ZMod (L * (M * K'))) 0)
      (ordinaryGen (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2)
        (Fin 3 → ZMod (L * (M * K'))) 1) (smallPolymers (L * K') L) ν'
      (polymerLiftSign (L ^ k * M) (L * K')) 0 (fun X ζ ↦ map (Function.ExtendByZero.linearMap ℂ ℂ
        (lexMap (Sum.inr : ActivityLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2) →
          FirstLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2)
            (Fin 3 → ZMod (L * (M * K')))))) (extendFamily _ 𝓔 X ζ)))
    (localInteraction (fun x : ChamberSite (L ^ k * (L * (M * K'))) ↦
      cubeIndex (L ^ k * M) (L * K') x.1)
      (ordinaryGen (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2)
        (Fin 3 → ZMod (L * (M * K'))) 0)
      (ordinaryGen (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2)
        (Fin 3 → ZMod (L * (M * K'))) 1) ν' (mₖ + m₀) 0)
    (fun X ζ ↦ isChargeConjugate_univ_remainderFamily_of_mem_chamberActivitySpace he h𝓔 _ _ _ _
      X ζ trivial)
    (fun X ↦ map_legSpinSubst_localInteraction_zero_chamber _ _ _ X)
    (fun X ζ ↦ remainderFamily_mem_supportAlg_isActivityLeg_of_mem_chamberActivitySpace h𝓔 _ _ _
      X ζ)
    (fun X ↦ localInteraction_zero_mem_supportAlg_isActivityLeg _ _ X)
    (remainderFamily_mem_even _ _ _ _ _ _ _ fun X ζ ↦
      map_mem_even _ (extendFamily_mem_even_of_mem_chamberActivitySpace h𝓔 X ζ))
    (fun X ↦ localInteraction_mem_even (fun _ ↦ Subalgebra.zero_mem _) _ X) bE p₀ wW wl
    (dom := splitGaugeDomain (L ^ k) (L * (M * K')) M ((L : ℝ) * M) θ
      ((1 - e ^ ε) * connectionThreshold e ε 1) ((1 - e ^ ε) * connectionThreshold e ε 2)
      ((1 - e ^ ε) * connectionThreshold e ε 3) (connectionThreshold e ε 1)
      (connectionThreshold e ε 2) (connectionThreshold e ε 3) ×ˢ
      differenceDomain (L ^ k) (e ^ (-1 + 2 * ε)) (e ^ (-1 + 3 * ε))) h𝒳 h𝒴 hΛp
    fun ζ hζ Y z ↦ key.1 (mₖ + m₀) _ _
      (isAnalyticOn_remainderFamily
        (isAnalyticOn_map_extendFamily_of_mem_chamberActivitySpace hθ0 _ h𝓔))
      (remainderFamily_mem_even _ _ _ _ _ _ _ fun X ζ ↦
        map_mem_even _ (extendFamily_mem_even_of_mem_chamberActivitySpace h𝓔 X ζ))
      (fun X ↦ localInteraction_mem_even (fun _ ↦ Subalgebra.zero_mem _) _ X) ζ
      (Set.mem_prod.1 (mem_splitGaugeDomain_prod_of_or_neg hζ)).1
      (Set.mem_prod.1 (mem_splitGaugeDomain_prod_of_or_neg hζ)).2 Y z
  exact ⟨m₀, hm₀.1, hm₀.2.1, hEk, hEk.reblockFamily _ _ _ (connectionScale_neg L (L ^ k) (M * K'))
    (fun ζ hζ ↦ connectionScale_mem_splitGaugeDomain (ι := Fin 3) (n := L ^ k) (N' := M * K')
      (M := M) hL1 he (by linarith) hθ0 (NeZero.pos M) (by positivity) hsc.1 hsc.2 hc hζ)
    (chamberLegScaling_funLeft_comp_legSpinSubst_firstLegChart _ _ _ _ _ _),
    fun Y ζ S hS ↦ reblockFamily_chamberFluctuationLogarithm_repr_eq_zero_of_card_ne_chamber
      chamberGamma w ρ (ZMod.torusCast _) _ m chamberGammaFive _ _ _ q _ _ α _ h𝓔 _ _ _ _ _ _ ν' _
      _ _ _ bE p₀ wW wl _ _ _ _ _ _ _ Y ζ S hS, hm₀.2.2⟩

end ScaledCorrectionConnected

end AbelianGauge
