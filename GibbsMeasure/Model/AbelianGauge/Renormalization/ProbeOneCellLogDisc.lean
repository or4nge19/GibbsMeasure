/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.ProbeOneCellLog
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ProbeOneCellFineInverse

/-!
# The one-cell free logarithm is analytic on the printed disc, both premises discharged

prop:interacting-one-cell (QED3.tex 31a47c5 l.18195–18200): `ℓ₀(t) = ∑_X 𝔓_*(X, t ĉ_c) + g_D^0(t)`
is "analytic on `|t| < t_x^+`". `exists_chargeCeiling_analyticOnNhd_oneCellFreeLog` proves it as
a REDUCTION on two premises on the disc, the invertibility of the fine block operator and the
insertion bound below one. Here both are discharged at the chamber data of the stop level and the
seam base: the terminal input at the seam
(`exists_blockMajorantNorm_inv_blockedOperatorC_chamberSeamField_le`), the enlarged inverse
(`det_blockedOperatorC_chamberProbe_ne_zero_of_mem_ball`) and the integrated insertion bound
(`norm_insertion_chamberProbe_le_of_mem_ball`), under the printed condition l.18190.

WEAKER than l.18197–18199, said first: the frame of
`exists_chargeCeiling_analyticOnNhd_oneCellFreeLog`; the base is the seam `A_χ` of a real
character (`g_D^0`); `|q| ≤ e_*`; `𝒮`, `M₀` existential with `M₀ ≤ L^m`, `K'_k ≥ 2`,
`0 < μ₋ ≤ μ ≤ 1` and `k ≥ 1`. The radius is the printed `t_x^+`.

* `exists_chargeCeiling_analyticOnNhd_oneCellFreeLog_seam`: `ℓ₀` analytic on the printed disc.

## References

* QED3.tex 31a47c5: l.17440, l.17687–17699, l.17919–17934, l.18189–18200, l.18220–18229.
-/

@[expose] public section

noncomputable section

open Finset Set SimpleGraph EuclideanSpace CubicalCochain
open scoped ContDiff Matrix.Norms.L2Operator

namespace AbelianGauge

open LatticeGauge LatticeGauge.Abelian AffineSignedPerm Extraction Polymer

/-- **`ℓ₀` is analytic on the printed disc `|t| < t_x^+`, the fine inverse and the insertion bound
discharged** (QED3.tex 31a47c5 prop:interacting-one-cell l.18195–18200 at `θ = 0`, under
eq:interacting-one-cell-conditions l.18190). WEAKER than l.18197–18199, said first: the frame of
`exists_chargeCeiling_analyticOnNhd_oneCellFreeLog` (the charge ceiling `ē₀` and the threshold
`a'` existential, the level data and the admitted placement as there); the base is the seam `A_χ`
of a real character `αs` (`g_D^0`); the charge of the coarse operator satisfies `|q| ≤ e_*`; `𝒮`
and `M₀` are existential (the terminal input at the seam; not the calibrated `𝒮`, l.17440) with
`M₀ ≤ L^m`, `K'_k ≥ 2`, `0 < μ₋ ≤ μ ≤ 1` and `k ≥ 1`; the printed condition
`2 g_1 C_K' e_*^{2ε} ≤ 1/2` (l.18190, `g_1 = (1 - L⁻¹)⁻¹ + 4/μ₋`, `C_K' = 1328 𝒮²`) is a
hypothesis, as in the print. The radius is the printed `t_x^+` (l.17923). Not stated: evenness,
reality on the real axis, independence of the cell and of the placement (l.18200–18202), the
bounds l.18204–18208. BINDER ORDER: `a'`, `ē₀` (from the reduction) and `𝒮`, `M₀` (from the
terminal input) before `m T K k`; then the reduction's binders up to the probe; then the stop-level
data `k ≥ 1`, `M₀ ≤ L^m`, `K'_k ≥ 2`, the masses, the charge, the character and l.18190. -/
theorem exists_chargeCeiling_analyticOnNhd_oneCellFreeLog_seam {ρ : ℝ}
    (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (L : ℕ) [NeZero L] (hL : Odd L) (hL5 : 5 ≤ L) {ε : ℝ}
    (hε : 0 < ε) (hε1 : ε ≤ 1) {αh : ℝ} (hαh0 : 0 < αh) (hαh1 : αh < 1) :
    ∃ a' : ℝ, 0 ≤ a' ∧ ∃ ē₀ : ℝ, 0 < ē₀ ∧ ∃ 𝒮 : ℝ, 1 ≤ 𝒮 ∧ ∃ M₀ : ℝ,
      ∀ m T K k : ℕ, L ∣ L ^ m → Odd (L ^ m / L) → 4 * L < L ^ m →
      fermionThreshold L (2 * Real.exp 1 * (42 + 6 * 1)) a' 2 ≤ ((L ^ m : ℕ) : ℝ) →
      (∀ j, j < k → j + 1 ≤ K ∧ m + 2 ≤ T + (K - (j + 1))) →
      ∀ mbar : ℝ, 0 < mbar → ∀ (ej : ℕ → ℝ) (αχ : ℕ → Set.powersetCard (Fin 3) 1 → ℝ),
      (∀ j < k, 0 < ej j ∧ ej j ≤ ē₀ ∧ ∀ I, Complex.exp (Complex.I * ej j * αχ j I) ^ 2 = 1) →
      ∀ (β : Fin 3 → Fin 3 → ProbeSpace → ℝ) (z : ProbeSpace) (η r B : ℝ), 0 < η → η ≤ 1 →
      0 ≤ r → 0 < B → (∀ μ ν, ContDiff ℝ ∞ (β μ ν)) → (∀ μ ν y, β μ ν y ≠ 0 → ‖y - z‖ ≤ r) →
      (∀ i μ ν y, |partialDeriv i (β μ ν) y| ≤ B) →
      (∀ i i' μ ν y, |partialDeriv i (partialDeriv i' (β μ ν)) y| ≤ B) →
      ∀ (p : ℕ) (v : ProbeSpace) (c : Fin 3 → ℕ),
      L ^ k * (L * (L ^ m * chamberFlowSide L m T K k)) = L * p →
      (∀ y : ProbeSpace, ‖y - (z + v)‖ ≤ r + 2 →
        ∀ μ, (p : ℝ) * (η / 2) / 8 ≤ y μ ∧ y μ ≤ 7 * ((p : ℝ) * (η / 2)) / 8) →
      ∀ h e es : ℝ, 0 < e → 0 < es → es ≤ 1 → es ≤ e * √h → η * ((L ^ k : ℕ) : ℝ) ≤ h →
      (∀ j < k, ej j * (L : ℝ) ^ (((k - j : ℕ) : ℝ) / 2) = es) →
      ∀ ĉ : LatticeLink (Fin 3 → ZMod (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k))))
        (Fin 3) → ℝ,
      (∀ l, ĉ l = e⁻¹ * (√((L ^ k : ℕ) : ℝ))⁻¹ *
        periodizedSource (fun _ ↦ L ^ k * (L * (L ^ m * chamberFlowSide L m T K k))) η
          (referenceCellForm p η v β c) (LatticeLink.equivCubicalCell l)) →
      1 ≤ k → M₀ ≤ ((L ^ m : ℕ) : ℝ) → 2 ≤ chamberFlowSide L m T K k →
      ∀ μ μm : ℝ, 0 < μm → μm ≤ μ → μ ≤ 1 →
      ∀ (q : ℝ) (αs : Set.powersetCard (Fin 3) 1 → ℝ), |q| ≤ es →
      2 * ((1 - (L : ℝ)⁻¹)⁻¹ + 4 / μm) * (1328 * 𝒮 ^ 2) * es ^ (2 * ε) ≤ 1 / 2 →
      AnalyticOnNhd ℂ (fun t : ℂ ↦ (∑ X ∈ connectedPolymers (L * chamberFlowSide L m T K k),
        accumulatedDeterminant
          (C := fun j ↦ Fin 3 → ZMod (L * chamberFlowSide L m T K j))
          (A := fun j ↦ LatticeLink
            (Fin 3 → ZMod (L ^ j * (L * (L ^ m * chamberFlowSide L m T K j)))) (Fin 3) → ℂ)
          (fun j ↦ connectedPolymers (L * chamberFlowSide L m T K j))
          (fun j X ↦ if h : chamberFlowSide L m T K j = L * chamberFlowSide L m T K (j + 1) then
            (X.image (torusCoarse L (chamberFlowSide L m T K j))).map (siteCast h).toEmbedding
            else ∅)
          (fun j c ↦ if h : chamberFlowSide L m T K j = L * chamberFlowSide L m T K (j + 1) then
            (connectionScale L (L ^ j) (L ^ m * chamberFlowSide L m T K j)
              ((fun l : LatticeLink
                  (Fin 3 → ZMod (L * L ^ j * (L ^ m * chamberFlowSide L m T K j))) (Fin 3) ↦
                c (LatticeLink.congr (siteCast (outputSide_eq_of_eq_mul L j (L ^ m) h))
                  (Equiv.refl (Fin 3)) l)), 0)).1 else 0)
          (fun j ↦ chamberDeterminantTerm ρ L (L ^ m) (chamberFlowSide L m T K j) j
            (depthMass L mbar K) (ej j) (αχ j))
          k X (fun l ↦ t * (ĉ l : ℂ))) +
        ∑' i : ℕ, (-1) ^ (i + 1) *
          (((coarseOperatorC (n := 2)
            (ZMod.torusCast (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k)))) chamberGamma
            ![6, 6 * √2, 6 * √2, 6] ρ
            (fun x ↦ torusBlockIndex (L ^ k) (L * (L ^ m * chamberFlowSide L m T K k))
              (siteCast rfl x)) ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μ
            (linkPhaseC q
              (chamberSeamField (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k))) αs))
            (chamberSitePhase L k q
              (chamberSeamField (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k))) αs)))⁻¹ *
            ((coarseOperatorC (n := 2)
              (ZMod.torusCast (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k)))) chamberGamma
              ![6, 6 * √2, 6 * √2, 6] ρ
              (fun x ↦ torusBlockIndex (L ^ k) (L * (L ^ m * chamberFlowSide L m T K k))
                (siteCast rfl x)) ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μ
              (linkPhaseC q ((fun l ↦ t * (ĉ l : ℂ)) +
                chamberSeamField (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k))) αs))
              (chamberSitePhase L k q ((fun l ↦ t * (ĉ l : ℂ)) +
                chamberSeamField (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k))) αs))) -
              (coarseOperatorC (n := 2)
                (ZMod.torusCast (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k)))) chamberGamma
                ![6, 6 * √2, 6 * √2, 6] ρ
                (fun x ↦ torusBlockIndex (L ^ k) (L * (L ^ m * chamberFlowSide L m T K k))
                  (siteCast rfl x)) ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μ
                (linkPhaseC q
                  (chamberSeamField (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k))) αs))
                (chamberSitePhase L k q
                  (chamberSeamField (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k))) αs))))) ^
              i).trace / i)
        (Metric.ball (0 : ℂ) (es ^ (3 * ε) / (√h * (2 * √h * (1 + h + 3 * h ^ 2) * B)))) := by
  obtain ⟨a', ha', ē₀, hē₀, H⟩ :=
    exists_chargeCeiling_analyticOnNhd_oneCellFreeLog hρ hρ1 L hL hL5 hε hε1 hαh0 hαh1
  obtain ⟨_ϑ, -, 𝒮, h𝒮, M₀, HS⟩ :=
    exists_blockMajorantNorm_inv_blockedOperatorC_chamberSeamField_le hρ L hL (by omega)
  refine ⟨a', ha', ē₀, hē₀, 𝒮, h𝒮, M₀, fun m T K k hLM hoddM h4 hthr hlev mbar hm ej αχ hdata β z
    η r B hη hη1 hr hB hβ hβz hB₁ hB₂ p v c hp hadm h e es he hes0 hes1 hesh hah hej ĉ hĉ hk hM₀
    hK' μ μm hμm0 hμm hμ1 q αs hq hcond ↦ ?_⟩
  have hN : 0 < L ^ k := pow_pos (NeZero.pos L) k
  have hh : 0 < h := lt_of_lt_of_le (mul_pos hη (Nat.cast_pos.2 hN)) hah
  have hsep := (separations_of_admittedPlacement hp (NeZero.pos L) hη1 hr
    (add_le_and_le_sub_of_admittedPlacement hr hadm)).1
  have hcl := (stopClauses_mul_periodizedSource_referenceCellForm (N := L ^ k) hη he hN hB hβ
    hβz hB₁ hB₂ hsep hah p v c ĉ hĉ).2.2.2
  have hCβ : 0 < 2 * √h * (1 + h + 3 * h ^ 2) * B := by
    have := Real.sqrt_pos.2 hh
    positivity
  have hS := (HS k hk (L ^ m) (chamberFlowSide L m T K k) hLM hoddM h4 hM₀ hK' μ
    (hμm0.trans_le hμm) hμ1 q αs).2.2
  exact H m T K k hLM hoddM h4 hthr hlev mbar hm ej αχ hdata β z η r B hη hη1 hr hB hβ hβz hB₁
    hB₂ p v c hp hadm h e es he hes0 hes1 hesh hah hej ĉ hĉ (Fin 2 ⊕ Fin 2) chamberGamma
    ![6, 6 * √2, 6 * √2, 6] μ q
    (chamberSeamField (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k))) αs)
    (fun t ht ↦ det_blockedOperatorC_chamberProbe_ne_zero_of_mem_ball hρ.le hρ1 L hL (by omega)
      k hk (L * (L ^ m * chamberFlowSide L m T K k)) hμm0 hμm q αs ĉ hes0 hes1 hh hCβ hesh hε.le
      hq hcl h𝒮 hS hcond ht)
    (fun t ht ↦ (norm_insertion_chamberProbe_le_of_mem_ball hρ.le hρ1 L hL (by omega) k hk
      (L * (L ^ m * chamberFlowSide L m T K k)) hμm0 hμm q αs ĉ hes0 hes1 hh hCβ hesh hε.le hq
      hcl h𝒮 hS hcond ht).2.trans_lt (by norm_num))

end AbelianGauge
