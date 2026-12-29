/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.FlowAccumulatedDeterminant
public import GibbsMeasure.Model.AbelianGauge.Renormalization.FlowLevelData

/-!
# The accumulated determinant of the flow at the scale witness

Lane QED-FLOW's flow data at the scale witness `L = 13`, `r = 2`, `v_K = 21`
(`chamberFlowSide_data_witness`, FlowLevelData) discharge the side hypotheses of
`AbelianGauge.exists_chargeCeiling_eq_exp_sum_accumulatedDeterminant_mul_of_levelZero`
(FlowAccumulatedDeterminant): `L ∣ M`, `M/L` odd and `4 L < M` for `M = 13^m`, `1 ≤ k_*`, the level
hypotheses `j + 1 ≤ K`, `m + 2 ≤ T + (K - (j+1))` below the stop (so that `K'_j = L K'_{j+1}`) and
`13 ≤ K'_j`, on the top side `T = m + i₀` (`i₀ = depthSizeExp 13 2 21 0`) at the stop level
`k = k_*` for every cutoff `K > s_*`.

WEAKER than the print, first: a REDUCTION on the level-zero factor (premise, lane C9-B), at the
scale witness only (not at every datum of prop:rgfl-scales); NOT discharged here: the cube
threshold `M₀ ≤ 13^m` (it holds for `m` large), the charges (`0 < q_j ≤ ē₀`,
`q_{j+1} = L^{1/2} q_j`), the characters (scaling, `χ² = 1`), the masses (`0 < m₀`,
`L^j m₀ ≤ 1`), the reblocking `a_j = (a_{j+1})_L` of the level family and its gauge-boundedness,
and the level-zero factor.

* `exists_chargeCeiling_eq_exp_sum_accumulatedDeterminant_mul_of_levelZero_scaleWitness`.

## References

* QED3.tex 31a47c5: l.17991–18027, eq:interacting-P-recursion l.17957–17962, prop:rgfl-scales
  l.13403–13431.
-/

@[expose] public section

noncomputable section

open Finset Matrix LatticeGauge LatticeGauge.Abelian

namespace AbelianGauge

open AffineSignedPerm Extraction SimpleGraph EuclideanSpace

/-- **Reduction of eq:interacting-determinant-telescope at the level family of the flow to the
level-zero factor, at the scale witness** (QED3.tex 31a47c5 l.17991–18027 with
eq:interacting-P-recursion l.17957–17962 and prop:rgfl-scales l.13403–13431 at `L = 13`, `r = 2`,
`v_K = 21`). PREMISE (named first): the level-zero factor
`r₀ = exp (∑_{X ∈ 𝒫_0} E_0^det(X, a_0)) · det D_1(a_1)/det D_1(0)` (owed, lane C9-B). WEAKER than
the print, first: at the scale witness only; the cube threshold `M₀ ≤ 13^m`, the charges, the
characters, the masses, the reblocking of the level family and its gauge-boundedness are
hypotheses. At every cube exponent `m ≥ 2` (`M = 13^m`), the top side `T = m + i₀`, every cutoff
`K > s_*` and the stop level `k = k_*`:
`r₀ = exp (∑_{X ∈ 𝒫_k} 𝔓_k(X, a_k)) · det D_k(a_k)/det D_k(0)`.
The side hypotheses of `exists_chargeCeiling_eq_exp_sum_accumulatedDeterminant_mul_of_levelZero`
are discharged by `chamberFlowSide_data_witness`; the reblocking is asked for every proof of
`K'_j = L K'_{j+1}` (one proof up to proof irrelevance). NOT the source statement. -/
theorem exists_chargeCeiling_eq_exp_sum_accumulatedDeterminant_mul_of_levelZero_scaleWitness
    {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ ē₀ : ℝ, 0 < ē₀ ∧ ∃ M₀ : ℝ,
      ∀ m T K : ℕ, 2 ≤ m → T = m + depthSizeExp 13 2 21 0 → stopDepth 13 m 2 T 21 < K →
      M₀ ≤ ((13 ^ m : ℕ) : ℝ) →
      ∀ (q : ℕ → ℝ) (m₀ : ℝ) (αχ : ℕ → Set.powersetCard (Fin 3) 1 → ℝ) (k : ℕ),
        k = stopLevel 13 m 2 T K 21 →
        ∀ a : ∀ j, LatticeLink
            (Fin 3 → ZMod (13 ^ j * (13 * (13 ^ m * chamberFlowSide 13 m T K j)))) (Fin 3) → ℂ,
        (∀ j, 1 ≤ j → j < k → 0 < q j ∧ q j ≤ ē₀) →
        (∀ j, 1 ≤ j → j < k → q (j + 1) = (13 : ℝ) ^ (1 / 2 : ℝ) * q j) →
        (∀ j, 1 ≤ j → j < k → αχ (j + 1) = (13 : ℝ) ^ (-(1 / 2) : ℝ) • αχ j) →
        (∀ j, 1 ≤ j → j < k → ∀ I, Complex.exp (Complex.I * q j * αχ j I) ^ 2 = 1) →
        0 < m₀ → (∀ j, 1 ≤ j → j < k → (13 : ℝ) ^ j * m₀ ≤ 1) →
        (∀ j, j < k → ∀ h : chamberFlowSide 13 m T K j = 13 * chamberFlowSide 13 m T K (j + 1),
          a j = (connectionScale 13 (13 ^ j) (13 ^ m * chamberFlowSide 13 m T K j)
          ((fun l : LatticeLink
              (Fin 3 → ZMod (13 * 13 ^ j * (13 ^ m * chamberFlowSide 13 m T K j))) (Fin 3) ↦
            a (j + 1) (LatticeLink.congr (siteCast (outputSide_eq_of_eq_mul 13 j (13 ^ m) h))
              (Equiv.refl (Fin 3)) l)),
            0)).1) →
        (∀ j, 1 ≤ j → j < k → IsLocallyGaugeBounded (13 ^ j)
          (13 * (13 ^ m * chamberFlowSide 13 m T K j)) (13 ^ m) ((5 * 13 ^ m : ℕ) : ℝ)
              (q j ^ (-1 + ε))
          (a j + chamberSeamField (13 ^ j * (13 * (13 ^ m * chamberFlowSide 13 m T K j))) (αχ j))) →
      ∀ r₀ : ℂ, r₀ = Complex.exp (∑ X ∈ connectedPolymers (13 * chamberFlowSide 13 m T K 0),
          externalDeterminant
            (chamberDeterminantTerm ρ 13 (13 ^ m) (chamberFlowSide 13 m T K 0) 0 m₀ (q 0) (αχ 0))
            X
            (a 0)) *
        ((coarseOperatorC (n := 2)
          (ZMod.torusCast (13 ^ 1 * (13 * (13 ^ m * chamberFlowSide 13 m T K 1))))
          chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
          (fun x ↦ torusBlockIndex (13 ^ 1) (13 * (13 ^ m * chamberFlowSide 13 m T K 1))
            (siteCast rfl x))
          ((13 ^ 1 : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff 13 1) ((13 : ℝ) ^ 1 * m₀)
          (linkPhaseC (q 1)
            (a 1 +
              chamberSeamField (13 ^ 1 * (13 * (13 ^ m * chamberFlowSide 13 m T K 1))) (αχ 1)))
          (chamberSitePhase 13 1 (q 1)
            (a 1 +
              chamberSeamField (13 ^ 1 * (13 * (13 ^ m * chamberFlowSide 13 m T K 1)))
                  (αχ 1)))).det /
        (coarseOperatorC (n := 2)
          (ZMod.torusCast (13 ^ 1 * (13 * (13 ^ m * chamberFlowSide 13 m T K 1))))
          chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
          (fun x ↦ torusBlockIndex (13 ^ 1) (13 * (13 ^ m * chamberFlowSide 13 m T K 1))
            (siteCast rfl x))
          ((13 ^ 1 : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff 13 1) ((13 : ℝ) ^ 1 * m₀)
          (linkPhaseC (q 1)
            (chamberSeamField
              (13 ^ 1 * (13 * (13 ^ m * chamberFlowSide 13 m T K 1))) (αχ 1)))
          (chamberSitePhase 13 1 (q 1)
            (chamberSeamField
              (13 ^ 1 * (13 * (13 ^ m * chamberFlowSide 13 m T K 1))) (αχ 1)))).det) →
        r₀ = Complex.exp (∑ X ∈ connectedPolymers (13 * chamberFlowSide 13 m T K k),
          accumulatedDeterminant
            (C := fun j ↦ Fin 3 → ZMod (13 * chamberFlowSide 13 m T K j))
            (A := fun j ↦ LatticeLink
              (Fin 3 → ZMod (13 ^ j * (13 * (13 ^ m * chamberFlowSide 13 m T K j)))) (Fin 3) → ℂ)
            (fun j ↦ connectedPolymers (13 * chamberFlowSide 13 m T K j))
            (fun j X ↦ if h : chamberFlowSide 13 m T K j = 13 * chamberFlowSide 13 m T K (j + 1)
                then
              (X.image (torusCoarse 13 (chamberFlowSide 13 m T K j))).map (siteCast h).toEmbedding
              else ∅)
            (fun j c ↦ if h : chamberFlowSide 13 m T K j = 13 * chamberFlowSide 13 m T K (j + 1)
                then
              (connectionScale 13 (13 ^ j) (13 ^ m * chamberFlowSide 13 m T K j)
                ((fun l : LatticeLink
                    (Fin 3 → ZMod (13 * 13 ^ j * (13 ^ m * chamberFlowSide 13 m T K j))) (Fin 3) ↦
                  c (LatticeLink.congr (siteCast (outputSide_eq_of_eq_mul 13 j (13 ^ m) h))
                    (Equiv.refl (Fin 3)) l)), 0)).1 else 0)
            (fun j ↦
              chamberDeterminantTerm ρ 13 (13 ^ m) (chamberFlowSide 13 m T K j) j m₀ (q j) (αχ j))
            k X (a k)) *
          ((coarseOperatorC (n := 2)
            (ZMod.torusCast (13 ^ k * (13 * (13 ^ m * chamberFlowSide 13 m T K k))))
            chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
            (fun x ↦ torusBlockIndex (13 ^ k) (13 * (13 ^ m * chamberFlowSide 13 m T K k))
              (siteCast rfl x))
            ((13 ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff 13 k) ((13 : ℝ) ^ k * m₀)
            (linkPhaseC (q k)
              (a k +
                chamberSeamField (13 ^ k * (13 * (13 ^ m * chamberFlowSide 13 m T K k))) (αχ k)))
            (chamberSitePhase 13 k (q k)
              (a k +
                chamberSeamField (13 ^ k * (13 * (13 ^ m * chamberFlowSide 13 m T K k)))
                    (αχ k)))).det /
          (coarseOperatorC (n := 2)
            (ZMod.torusCast (13 ^ k * (13 * (13 ^ m * chamberFlowSide 13 m T K k))))
            chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
            (fun x ↦ torusBlockIndex (13 ^ k) (13 * (13 ^ m * chamberFlowSide 13 m T K k))
              (siteCast rfl x))
            ((13 ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff 13 k) ((13 : ℝ) ^ k * m₀)
            (linkPhaseC (q k)
              (chamberSeamField
                (13 ^ k * (13 * (13 ^ m * chamberFlowSide 13 m T K k))) (αχ k)))
            (chamberSitePhase 13 k (q k)
              (chamberSeamField
                (13 ^ k * (13 * (13 ^ m * chamberFlowSide 13 m T K k))) (αχ k)))).det) := by
  obtain ⟨ē₀, hē₀, M₀, H⟩ :=
    exists_chargeCeiling_eq_exp_sum_accumulatedDeterminant_mul_of_levelZero hρ hρ1 13
      ⟨6, by norm_num⟩ (by norm_num) hε
  refine ⟨ē₀, hē₀, M₀, fun m T K hm hT hK hM₀ q m₀ αχ k hk a hq0 hq hα hχ hm₀ hm1 ha hB r₀ h0 ↦
    ?_⟩
  subst hT hk
  obtain ⟨h1, h2, h3, hk1, hlev, h13⟩ := chamberFlowSide_data_witness m K hm hK
  exact H m _ K h1 h2 h3 hM₀ q m₀ αχ _ a hk1 hlev (fun j _ hj ↦ h13 j hj.le) hq0 hq hα hχ hm₀
    hm1 (fun j hj ↦ ha j hj (chamberFlowSide_eq_mul_succ (hlev j hj).1 (hlev j hj).2)) hB r₀ h0

end AbelianGauge
