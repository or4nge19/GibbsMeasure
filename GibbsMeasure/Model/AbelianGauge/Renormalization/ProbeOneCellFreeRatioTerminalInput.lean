/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.ProbeOneCellFreeRatioPlaced

/-!
# The one-cell free logarithm and the free ratio at a given terminal constant

prop:interacting-one-cell (QED3.tex 31a47c5 l.18195–18200) through the chain of the terminal input
at the seam, with the bound `‖F_k(A_χ)⁻¹‖ ≤ 𝒮` (weight one, eq:interacting-terminal-input
l.17409–17413) as a PREMISE at a given `𝒮 ≥ 1`, in place of the existential constant of
`exists_blockMajorantNorm_inv_blockedOperatorC_chamberSeamField_le`: the analyticity of `ℓ₀`, the
identity `N₀ = e^{ℓ₀}`, and the two at the placed probe with the free ratio. The constants that
stay existential (`a'`, `ē₀`, `M₀`) come from the level-family statements and do not depend on
`𝒮`; the insertion bound and the fine inverse enter through their premise forms
`norm_insertion_chamberProbe_le_of_mem_ball` and
`det_blockedOperatorC_chamberProbe_ne_zero_of_mem_ball`.

* `exists_chargeCeiling_analyticOnNhd_oneCellFreeLog_seam_of_terminalInput`
* `exists_chargeCeiling_fineRatio_eq_exp_oneCellFreeLog_of_mem_ball_of_terminalInput`
* `exists_chargeCeiling_analyticOnNhd_oneCellFreeLog_and_freeRatio_eq_exp_of_terminalInput`

## References

* QED3.tex 31a47c5: l.17409–17413, l.17440, l.17919–17934, l.18186–18200, l.18220–18238.
-/

@[expose] public section

noncomputable section

open Finset Matrix LatticeGauge LatticeGauge.Abelian
open scoped ContDiff Matrix.Norms.L2Operator NNReal

namespace AbelianGauge

open AffineSignedPerm Extraction SimpleGraph EuclideanSpace Polymer CubicalCochain

/-- **`ℓ₀` is analytic on the printed disc `|t| < t_x^+` at a given terminal constant: a
REDUCTION on the terminal input at the seam** (QED3.tex 31a47c5 prop:interacting-one-cell
l.18195–18200 at `θ = 0`, under eq:interacting-one-cell-conditions l.18190). PREMISE, named first:
`‖F_k(A_χ)⁻¹‖ ≤ 𝒮` in the block Schur norm of weight one at the stop level
(eq:interacting-terminal-input l.17409–17413), at the mass `μ`, the charge `q` and the character
`αs` of the base, for a given `𝒮 ≥ 1`. WEAKER than l.18197–18199, said first: the frame of
`exists_chargeCeiling_analyticOnNhd_oneCellFreeLog` (`a'` and `ē₀` existential, chosen before `𝒮`
and independent of it; the level data and the placement as there); the base is the seam `A_χ` of
a real character (`g_D^0`); `|q| ≤ e_*`; `k ≥ 1`, `0 < μ₋ ≤ μ`. The radius is the printed `t_x^+`
(l.17923); l.18190 is a hypothesis at the given `𝒮`. The premise is the weight-one clause of
`exists_blockMajorantNorm_inv_blockedOperatorC_chamberSeamField_le`, which asks `M₀ ≤ L^m`,
`K'_k ≥ 2` and `μ ≤ 1`; those three are not hypotheses here. BINDER ORDER: that of
`exists_chargeCeiling_analyticOnNhd_oneCellFreeLog_seam` without `𝒮`, `M₀` and those three; then
`∀ 𝒮, 1 ≤ 𝒮`, the premise and l.18190. -/
theorem exists_chargeCeiling_analyticOnNhd_oneCellFreeLog_seam_of_terminalInput {ρ : ℝ}
    (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (L : ℕ) [NeZero L] (hL : Odd L) (hL5 : 5 ≤ L) {ε : ℝ}
    (hε : 0 < ε) (hε1 : ε ≤ 1) {αh : ℝ} (hαh0 : 0 < αh) (hαh1 : αh < 1) :
    ∃ a' : ℝ, 0 ≤ a' ∧ ∃ ē₀ : ℝ, 0 < ē₀ ∧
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
      1 ≤ k →
      ∀ μ μm : ℝ, 0 < μm → μm ≤ μ →
      ∀ (q : ℝ) (αs : Set.powersetCard (Fin 3) 1 → ℝ), |q| ≤ es →
      ∀ 𝒮 : ℝ, 1 ≤ 𝒮 →
      (blockMajorantNorm (fun _ _ ↦ (1 : ℝ≥0))
        (fun a : ((Fin 3 → ZMod (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k)))) ×
            SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2) ↦
          torusBlockIndex (L ^ k) (L * (L ^ m * chamberFlowSide L m T K k)) (siteCast rfl a.1.1))
        (fun a : ((Fin 3 → ZMod (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k)))) ×
            SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2) ↦
          torusBlockIndex (L ^ k) (L * (L ^ m * chamberFlowSide L m T K k)) (siteCast rfl a.1.1))
        (blockedOperatorC (n := 2)
          (ZMod.torusCast (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k)))) chamberGamma
          ![6, 6 * √2, 6 * √2, 6] ρ
          (fun x ↦ torusBlockIndex (L ^ k) (L * (L ^ m * chamberFlowSide L m T K k))
            (siteCast rfl x))
          ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μ
          (linkPhaseC q
            (chamberSeamField (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k))) αs))
          (chamberSitePhase L k q
            (chamberSeamField (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k))) αs)))⁻¹ :
        ℝ) ≤ 𝒮 →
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
  refine ⟨a', ha', ē₀, hē₀, fun m T K k hLM hoddM h4 hthr hlev mbar hm ej αχ hdata β z
    η r B hη hη1 hr hB hβ hβz hB₁ hB₂ p v c hp hadm h e es he hes0 hes1 hesh hah hej ĉ hĉ hk
    μ μm hμm0 hμm q αs hq 𝒮 h𝒮 hS hcond ↦ ?_⟩
  have hN : 0 < L ^ k := pow_pos (NeZero.pos L) k
  have hh : 0 < h := lt_of_lt_of_le (mul_pos hη (Nat.cast_pos.2 hN)) hah
  have hsep := (separations_of_admittedPlacement hp (NeZero.pos L) hη1 hr
    (add_le_and_le_sub_of_admittedPlacement hr hadm)).1
  have hcl := (stopClauses_mul_periodizedSource_referenceCellForm (N := L ^ k) hη he hN hB hβ
    hβz hB₁ hB₂ hsep hah p v c ĉ hĉ).2.2.2
  have hCβ : 0 < 2 * √h * (1 + h + 3 * h ^ 2) * B := by
    have := Real.sqrt_pos.2 hh
    positivity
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

/-- **`N₀(t) = e^{ℓ₀(t)}` on the printed disc at a given terminal constant: a REDUCTION on the
terminal input at the seam** (QED3.tex 31a47c5 prop:interacting-one-cell,
eq:interacting-one-cell-free-log l.18195–18198, proof l.18220–18238, at `θ = 0`). PREMISE, named
first: `‖F_k(A_χ)⁻¹‖ ≤ 𝒮` in the block Schur norm of weight one (l.17409–17413) at the stop level,
the mass `L^k m₀`, the charge `q_k` and the character `α_k`, for a given `𝒮 ≥ 1`. WEAKER than the
print, said first: the hypotheses of
`exists_chargeCeiling_fineRatio_eq_exp_oneCellFreeLog_of_mem_ball`, with its ceiling `ē₀` and its
cube threshold `M₀` now those of the level family alone (chosen after `(ρ, L, ε)`, independent of
`𝒮`): real characters with `χ² = 1`, the base the seam `A_χ`, the stop clause
`L^k |ĉ| ≤ C_β / e` with `0 < C_β`; l.18190 at the given `𝒮`, not at the calibrated `𝒮` of
l.17440 unless the given one is it. The `let`s and the conclusion are that statement's. BINDER
ORDER: that statement's without `∃ 𝒮`; `∀ 𝒮, 1 ≤ 𝒮` and the premise before l.18190. -/
theorem exists_chargeCeiling_fineRatio_eq_exp_oneCellFreeLog_of_mem_ball_of_terminalInput
    {ρ : ℝ}
    (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (L : ℕ) [NeZero L] (hL : Odd L) (hL5 : 5 ≤ L) {ε : ℝ}
    (hε : 0 < ε) (hε2 : ε ≤ 1 / 2) :
    ∃ ē₀ : ℝ, 0 < ē₀ ∧ ∃ M₀ : ℝ,
      ∀ m T K : ℕ, L ∣ L ^ m → Odd (L ^ m / L) → 4 * L < L ^ m → M₀ ≤ ((L ^ m : ℕ) : ℝ) →
      ∀ (q : ℕ → ℝ) (m₀ : ℝ) (αχ : ℕ → Set.powersetCard (Fin 3) 1 → ℝ) (k : ℕ),
        1 ≤ k → (∀ j, j < k → j + 1 ≤ K ∧ m + 2 ≤ T + (K - (j + 1))) →
        (∀ j, j < k → 0 < q j ∧ q j ≤ ē₀) →
        (∀ j, j < k → q (j + 1) = (L : ℝ) ^ (1 / 2 : ℝ) * q j) →
        (∀ j, j < k → αχ (j + 1) = (L : ℝ) ^ (-(1 / 2) : ℝ) • αχ j) →
        (∀ j, j < k → ∀ I, Complex.exp (Complex.I * q j * αχ j I) ^ 2 = 1) →
        0 < m₀ → (∀ j, j ≤ k → (L : ℝ) ^ j * m₀ ≤ 1) →
      ∀ μm : ℝ, 0 < μm → μm ≤ (L : ℝ) ^ k * m₀ →
      ∀ e h Cβ : ℝ, 0 < h → 0 < Cβ → q k ≤ 1 → q k ≤ e * √h →
      ∀ ĉ : LatticeLink (Fin 3 → ZMod (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k))))
        (Fin 3) → ℝ, (∀ l, ((L ^ k : ℕ) : ℝ) * |ĉ l| ≤ Cβ / e) →
      ∀ 𝒮 : ℝ, 1 ≤ 𝒮 →
      (blockMajorantNorm (fun _ _ ↦ (1 : ℝ≥0))
        (fun a : ((Fin 3 → ZMod (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k)))) ×
            SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2) ↦
          torusBlockIndex (L ^ k) (L * (L ^ m * chamberFlowSide L m T K k)) (siteCast rfl a.1.1))
        (fun a : ((Fin 3 → ZMod (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k)))) ×
            SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2) ↦
          torusBlockIndex (L ^ k) (L * (L ^ m * chamberFlowSide L m T K k)) (siteCast rfl a.1.1))
        (blockedOperatorC (n := 2)
          (ZMod.torusCast (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k)))) chamberGamma
          ![6, 6 * √2, 6 * √2, 6] ρ
          (fun x ↦ torusBlockIndex (L ^ k) (L * (L ^ m * chamberFlowSide L m T K k))
            (siteCast rfl x))
          ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) ((L : ℝ) ^ k * m₀)
          (linkPhaseC (q k)
            (chamberSeamField (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k))) (αχ k)))
          (chamberSitePhase L k (q k)
            (chamberSeamField (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k))) (αχ k))))⁻¹ :
        ℝ) ≤ 𝒮 →
      2 * ((1 - (L : ℝ)⁻¹)⁻¹ + 4 / μm) * (1328 * 𝒮 ^ 2) * q k ^ (2 * ε) ≤ 1 / 2 →
    let a : ℂ → ∀ j, LatticeLink
        (Fin 3 → ZMod (L ^ j * (L * (L ^ m * chamberFlowSide L m T K j)))) (Fin 3) → ℂ :=
      fun t j l ↦ if hN : L ^ j * (L * (L ^ m * chamberFlowSide L m T K j)) =
          L ^ k * (L * (L ^ m * chamberFlowSide L m T K k)) then
        (((L : ℝ) ^ (((k : ℝ) - j) / 2) : ℝ) : ℂ) *
          (t * (ĉ (LatticeLink.congr (siteCast hN) (Equiv.refl (Fin 3)) l) : ℂ))
        else 0
    let N₀ : ℂ → ℂ := fun t ↦
        (∑ i, bondDifferenceC (n := 2)
            (ZMod.torusCast (L ^ 0 * (L * (L ^ m * chamberFlowSide L m T K 0)))) chamberGamma
            ![6, 6 * √2, 6 * √2, 6] ρ
            (linkPhaseC (q 0) (a t 0 +
              chamberSeamField (L ^ 0 * (L * (L ^ m * chamberFlowSide L m T K 0))) (αχ 0))) i +
            (m₀ : ℂ) • 1).det /
          (∑ i, bondDifferenceC (n := 2)
            (ZMod.torusCast (L ^ 0 * (L * (L ^ m * chamberFlowSide L m T K 0)))) chamberGamma
            ![6, 6 * √2, 6 * √2, 6] ρ
            (linkPhaseC (q 0)
              (chamberSeamField (L ^ 0 * (L * (L ^ m * chamberFlowSide L m T K 0))) (αχ 0))) i +
            (m₀ : ℂ) • 1).det
    let mj : ℕ → ℝ := fun _ ↦ m₀
    let ej : ℕ → ℝ := q
    let μ : ℝ := (L : ℝ) ^ k * m₀
    let qc : ℝ := q k
    let αc : Set.powersetCard (Fin 3) 1 → ℝ := αχ k
    let ℓ₀ : ℂ → ℂ := fun t ↦
      (∑ X ∈ connectedPolymers (L * chamberFlowSide L m T K k),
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
          (fun j ↦ chamberDeterminantTerm ρ L (L ^ m) (chamberFlowSide L m T K j) j (mj j)
            (ej j) (αχ j))
          k X (fun l ↦ t * (ĉ l : ℂ))) +
      ∑' i : ℕ, (-1) ^ (i + 1) *
        (((coarseOperatorC (n := 2)
            (ZMod.torusCast (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k))))
            chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
            (fun x ↦ torusBlockIndex (L ^ k) (L * (L ^ m * chamberFlowSide L m T K k))
              (siteCast rfl x))
            ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μ
            (linkPhaseC qc (chamberSeamField
                (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k))) αc))
            (chamberSitePhase L k qc (chamberSeamField
                (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k))) αc)))⁻¹ *
          ((coarseOperatorC (n := 2)
              (ZMod.torusCast (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k))))
              chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
              (fun x ↦ torusBlockIndex (L ^ k) (L * (L ^ m * chamberFlowSide L m T K k))
                (siteCast rfl x))
              ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μ
              (linkPhaseC qc ((fun l ↦ t * (ĉ l : ℂ)) +
                  chamberSeamField (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k))) αc))
              (chamberSitePhase L k qc ((fun l ↦ t * (ĉ l : ℂ)) +
                  chamberSeamField (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k))) αc))) -
            (coarseOperatorC (n := 2)
              (ZMod.torusCast (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k))))
              chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
              (fun x ↦ torusBlockIndex (L ^ k) (L * (L ^ m * chamberFlowSide L m T K k))
                (siteCast rfl x))
              ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μ
              (linkPhaseC qc (chamberSeamField
                  (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k))) αc))
              (chamberSitePhase L k qc (chamberSeamField
                  (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k))) αc))))) ^ i).trace / i
    ∀ t ∈ Metric.ball (0 : ℂ) (q k ^ (3 * ε) / (√h * Cβ)), N₀ t = Complex.exp (ℓ₀ t) := by
  obtain ⟨ē₀, hē₀, M₁, H₁⟩ :=
    exists_chargeCeiling_fineRatio_levelFamily_eq_exp_sum_mul_of_mem_ball hρ hρ1 L hL hL5 hε hε2
  refine ⟨ē₀, hē₀, M₁, fun m T K hLM hodd h4 hM₀ q m₀ αχ k hk hlev hq0 hq hα hχ
    hm₀ hm1 μm hμm0 hμm e h Cβ hh hCβ hes1 hesh ĉ hĉ 𝒮 h𝒮 hS hcond ↦ ?_⟩
  intro a N₀ mj ej μ qc αc ℓ₀ t ht
  have hL0 : (0 : ℝ) < L := Nat.cast_pos.2 (NeZero.pos L)
  have hes0 : 0 < q k := by
    have h1 := hq (k - 1) (by omega)
    rw [Nat.sub_add_cancel hk] at h1
    rw [h1]
    exact mul_pos (Real.rpow_pos_of_pos hL0 _) (hq0 (k - 1) (by omega)).1
  have h4a := (H₁ m T K hLM hodd h4 hM₀ q m₀ αχ k hk hlev hq0 hq hα hχ
    hm₀ (fun j hj ↦ hm1 j hj.le) e h Cβ hh hCβ hes1 hesh ĉ hĉ t ht).2.2.2
  have hX := (norm_insertion_chamberProbe_le_of_mem_ball hρ.le hρ1 L hL (by omega) k hk
    (L * (L ^ m * chamberFlowSide L m T K k)) hμm0 hμm (q k) (αχ k) ĉ hes0 hes1 hh hCβ hesh
    hε.le (abs_of_pos hes0).le hĉ h𝒮 hS hcond ht).2
  have hγ : ∀ ν, (chamberGamma ν).IsHermitian := fun ν ↦
    (isHermitian_pauli ν).fromBlocks (by simp) (isHermitian_pauli ν).neg
  have hw0 : ∀ i, 0 ≤ (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) i := fun i ↦
    (standardWeights_pos i).le
  have hD := isUnit_det_coarseOperatorC_chamberSeamField hγ hw0 sum_smul_bondDirection_standard
    hρ.le L (by omega) k hk
    (rfl : L ^ k * (L * (L ^ m * chamberFlowSide L m T K k)) =
      L ^ k * (L * (L ^ m * chamberFlowSide L m T K k)))
    (mul_pos (pow_pos hL0 k) hm₀) (q k) (αχ k)
  have hexp := Matrix.exp_tsum_trace_log_inv_mul hD
    (spectralRadius_lt_one_of_norm_lt_one (hX.trans_lt (by norm_num)))
  rw [add_sub_cancel] at hexp
  refine h4a.trans ((congrArg (Complex.exp _ * ·) hexp.symm).trans ?_)
  exact (Complex.exp_add _ _).symm

/-- **`ℓ₀` is analytic on the printed disc and `N₀(t) = e^{ℓ₀(t)}` there, at the placed probe
and with `N₀` the free ratio of eq:response-free-ratio, at a given terminal constant: a REDUCTION
on the terminal input at the seam** (QED3.tex 31a47c5 prop:interacting-one-cell,
eq:interacting-one-cell-free-log l.18195–18200, at `θ = 0`). PREMISE, named first:
`‖F_k(A_χ)⁻¹‖ ≤ 𝒮` in the block Schur norm of weight one (l.17409–17413) at the stop level, the
mass `L^k μ̂_K`, the charge `q_k` and the character `α_k`, for a given `𝒮 ≥ 1`. WEAKER than the
print, said first: the hypotheses of
`exists_chargeCeiling_analyticOnNhd_oneCellFreeLog_and_freeRatio_eq_exp`, with its exponent `a'`,
ceiling `ē₀` and threshold `M₀` (after `(ρ, L, ε, α_h)`) independent of `𝒮`: real characters
with `χ² = 1`, the placement condition without `v ∈ ηℤ³`, the base the seam `A_χ`; l.18190 at the
given `𝒮`, not at the calibrated `𝒮` of l.17440 unless the given one is it. The `let`s and the
conclusion are that statement's. BINDER ORDER: that statement's without `∃ 𝒮`; `∀ 𝒮, 1 ≤ 𝒮` and
the premise before l.18190. -/
theorem exists_chargeCeiling_analyticOnNhd_oneCellFreeLog_and_freeRatio_eq_exp_of_terminalInput
    {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (L : ℕ) [NeZero L] (hL : Odd L) (hL5 : 5 ≤ L) {ε : ℝ}
    (hε : 0 < ε) (hε2 : ε ≤ 1 / 2) {αh : ℝ} (hαh0 : 0 < αh) (hαh1 : αh < 1) :
    ∃ a' : ℝ, 0 ≤ a' ∧ ∃ ē₀ : ℝ, 0 < ē₀ ∧ ∃ M₀ : ℝ,
      ∀ m T K k : ℕ, L ∣ L ^ m → Odd (L ^ m / L) → 4 * L < L ^ m →
      fermionThreshold L (2 * Real.exp 1 * (42 + 6 * 1)) a' 2 ≤ ((L ^ m : ℕ) : ℝ) →
      M₀ ≤ ((L ^ m : ℕ) : ℝ) → 1 ≤ k →
      ∀ hlev : (∀ j, j < k → j + 1 ≤ K ∧ m + 2 ≤ T + (K - (j + 1))),
      ∀ mbar : ℝ, 0 < mbar →
      ∀ (q : ℕ → ℝ) (αχ : ℕ → Set.powersetCard (Fin 3) 1 → ℝ),
        (∀ j, j < k → 0 < q j ∧ q j ≤ ē₀) →
        (∀ j, j < k → q (j + 1) = (L : ℝ) ^ (1 / 2 : ℝ) * q j) →
        (∀ j, j < k → αχ (j + 1) = (L : ℝ) ^ (-(1 / 2) : ℝ) • αχ j) →
        (∀ j, j < k → ∀ I, Complex.exp (Complex.I * q j * αχ j I) ^ 2 = 1) →
      ∀ (β : Fin 3 → Fin 3 → ProbeSpace → ℝ) (z : ProbeSpace) (η r B : ℝ), 0 < η → η ≤ 1 →
      0 ≤ r → 0 < B → (∀ μ ν, ContDiff ℝ ∞ (β μ ν)) → (∀ μ ν y, β μ ν y ≠ 0 → ‖y - z‖ ≤ r) →
      (∀ i μ ν y, |partialDeriv i (β μ ν) y| ≤ B) →
      (∀ i i' μ ν y, |partialDeriv i (partialDeriv i' (β μ ν)) y| ≤ B) →
      ∀ (p : ℕ) (v : ProbeSpace) (c : Fin 3 → ℕ),
      L ^ k * (L * (L ^ m * chamberFlowSide L m T K k)) = L * p →
      (∀ y : ProbeSpace, ‖y - (z + v)‖ ≤ r + 2 →
        ∀ μ, (p : ℝ) * (η / 2) / 8 ≤ y μ ∧ y μ ≤ 7 * ((p : ℝ) * (η / 2)) / 8) →
      ∀ h e : ℝ, 0 < e → q k ≤ 1 → q k = e * √(η * ((L ^ k : ℕ) : ℝ)) →
      η * ((L ^ k : ℕ) : ℝ) ≤ h →
      ∀ ĉ : LatticeLink (Fin 3 → ZMod (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k))))
        (Fin 3) → ℝ,
      (∀ l, ĉ l = e⁻¹ * (√((L ^ k : ℕ) : ℝ))⁻¹ *
        periodizedSource (fun _ ↦ L ^ k * (L * (L ^ m * chamberFlowSide L m T K k))) η
          (referenceCellForm p η v β c) (LatticeLink.equivCubicalCell l)) →
      ∀ μm : ℝ, 0 < μm → μm ≤ (L : ℝ) ^ k * depthMass L mbar K →
      ∀ 𝒮 : ℝ, 1 ≤ 𝒮 →
      (blockMajorantNorm (fun _ _ ↦ (1 : ℝ≥0))
        (fun a : ((Fin 3 → ZMod (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k)))) ×
            SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2) ↦
          torusBlockIndex (L ^ k) (L * (L ^ m * chamberFlowSide L m T K k)) (siteCast rfl a.1.1))
        (fun a : ((Fin 3 → ZMod (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k)))) ×
            SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2) ↦
          torusBlockIndex (L ^ k) (L * (L ^ m * chamberFlowSide L m T K k)) (siteCast rfl a.1.1))
        (blockedOperatorC (n := 2)
          (ZMod.torusCast (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k)))) chamberGamma
          ![6, 6 * √2, 6 * √2, 6] ρ
          (fun x ↦ torusBlockIndex (L ^ k) (L * (L ^ m * chamberFlowSide L m T K k))
            (siteCast rfl x))
          ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) ((L : ℝ) ^ k * depthMass L mbar K)
          (linkPhaseC (q k)
            (chamberSeamField (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k))) (αχ k)))
          (chamberSitePhase L k (q k)
            (chamberSeamField (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k))) (αχ k))))⁻¹ :
        ℝ) ≤ 𝒮 →
      2 * ((1 - (L : ℝ)⁻¹)⁻¹ + 4 / μm) * (1328 * 𝒮 ^ 2) * q k ^ (2 * ε) ≤ 1 / 2 →
    let N₀ : ℂ → ℂ := fun t ↦
        (∑ i, bondDifferenceC (n := 2)
            (ZMod.torusCast (L ^ 0 * (L * (L ^ m * chamberFlowSide L m T K 0)))) chamberGamma
            ![6, 6 * √2, 6 * √2, 6] ρ
            (fun b ↦ Complex.exp (Complex.I * (t * ((√η * periodizedSource
                (fun _ ↦ L ^ k * (L * (L ^ m * chamberFlowSide L m T K k))) η
                (referenceCellForm p η v β c) (LatticeLink.equivCubicalCell
                  (LatticeLink.congr (siteCast (pow_mul_chamberFlowSide_eq L m T K hlev
                    (Nat.zero_le k))) (Equiv.refl (Fin 3))
                    (LatticeLink.equivCubicalCell.symm b))) : ℝ) : ℂ))) *
              linkPhaseC (q 0)
                (chamberSeamField (L ^ 0 * (L * (L ^ m * chamberFlowSide L m T K 0))) (αχ 0)) b)
            i + (depthMass L mbar K : ℂ) • 1).det /
          (∑ i, bondDifferenceC (n := 2)
            (ZMod.torusCast (L ^ 0 * (L * (L ^ m * chamberFlowSide L m T K 0)))) chamberGamma
            ![6, 6 * √2, 6 * √2, 6] ρ
            (linkPhaseC (q 0)
              (chamberSeamField (L ^ 0 * (L * (L ^ m * chamberFlowSide L m T K 0))) (αχ 0))) i +
            (depthMass L mbar K : ℂ) • 1).det
    let mj : ℕ → ℝ := fun _ ↦ depthMass L mbar K
    let ej : ℕ → ℝ := q
    let μ : ℝ := (L : ℝ) ^ k * depthMass L mbar K
    let qc : ℝ := q k
    let αc : Set.powersetCard (Fin 3) 1 → ℝ := αχ k
    let ℓ₀ : ℂ → ℂ := fun t ↦
      (∑ X ∈ connectedPolymers (L * chamberFlowSide L m T K k),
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
          (fun j ↦ chamberDeterminantTerm ρ L (L ^ m) (chamberFlowSide L m T K j) j (mj j)
            (ej j) (αχ j))
          k X (fun l ↦ t * (ĉ l : ℂ))) +
      ∑' i : ℕ, (-1) ^ (i + 1) *
        (((coarseOperatorC (n := 2)
            (ZMod.torusCast (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k))))
            chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
            (fun x ↦ torusBlockIndex (L ^ k) (L * (L ^ m * chamberFlowSide L m T K k))
              (siteCast rfl x))
            ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μ
            (linkPhaseC qc (chamberSeamField
                (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k))) αc))
            (chamberSitePhase L k qc (chamberSeamField
                (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k))) αc)))⁻¹ *
          ((coarseOperatorC (n := 2)
              (ZMod.torusCast (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k))))
              chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
              (fun x ↦ torusBlockIndex (L ^ k) (L * (L ^ m * chamberFlowSide L m T K k))
                (siteCast rfl x))
              ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μ
              (linkPhaseC qc ((fun l ↦ t * (ĉ l : ℂ)) +
                  chamberSeamField (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k))) αc))
              (chamberSitePhase L k qc ((fun l ↦ t * (ĉ l : ℂ)) +
                  chamberSeamField (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k))) αc))) -
            (coarseOperatorC (n := 2)
              (ZMod.torusCast (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k))))
              chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
              (fun x ↦ torusBlockIndex (L ^ k) (L * (L ^ m * chamberFlowSide L m T K k))
                (siteCast rfl x))
              ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μ
              (linkPhaseC qc (chamberSeamField
                  (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k))) αc))
              (chamberSitePhase L k qc (chamberSeamField
                  (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k))) αc))))) ^ i).trace / i
    AnalyticOnNhd ℂ ℓ₀
        (Metric.ball (0 : ℂ) (q k ^ (3 * ε) / (√h * (2 * √h * (1 + h + 3 * h ^ 2) * B)))) ∧
      ∀ t ∈ Metric.ball (0 : ℂ) (q k ^ (3 * ε) / (√h * (2 * √h * (1 + h + 3 * h ^ 2) * B))),
        N₀ t = Complex.exp (ℓ₀ t) := by
  obtain ⟨a', ha', ē₁, hē₁, HA⟩ :=
    exists_chargeCeiling_analyticOnNhd_oneCellFreeLog_seam_of_terminalInput hρ hρ1 L hL hL5 hε
      (hε2.trans (by norm_num)) hαh0 hαh1
  obtain ⟨ē₂, hē₂, M₂, HN⟩ :=
    exists_chargeCeiling_fineRatio_eq_exp_oneCellFreeLog_of_mem_ball_of_terminalInput hρ hρ1 L
      hL hL5 hε hε2
  refine ⟨a', ha', min ē₁ ē₂, lt_min hē₁ hē₂, M₂, fun m T K k hLM hodd h4 hthr hM₀ hk hlev mbar
    hm q αχ hq0 hq hα hχ β z η r B hη hη1 hr hB hβ hβz hB₁ hB₂ p v c hp hpl h e he hes1 hes hah ĉ
    hĉ μm hμm0 hμm 𝒮 h𝒮 hS hcond ↦ ?_⟩
  intro N₀ mj ej μ qc αc ℓ₀
  have hL1 : 1 < L := by omega
  have hL0 : (0 : ℝ) < L := Nat.cast_pos.2 (NeZero.pos L)
  have hN : 0 < L ^ k := pow_pos (NeZero.pos L) k
  have hLk : (0 : ℝ) < ((L ^ k : ℕ) : ℝ) := by exact_mod_cast hN
  have hh : 0 < h := lt_of_lt_of_le (mul_pos hη hLk) hah
  have hes0 : 0 < q k := by
    have h1 := hq (k - 1) (by omega)
    rw [Nat.sub_add_cancel hk] at h1
    rw [h1]
    exact mul_pos (Real.rpow_pos_of_pos hL0 _) (hq0 (k - 1) (by omega)).1
  have hesh : q k ≤ e * √h := by
    rw [hes]
    exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hah) he.le
  have hej : ∀ n, n ≤ k → q (k - n) * (L : ℝ) ^ ((n : ℝ) / 2) = q k := by
    intro n
    induction n with
    | zero => intro _; simp
    | succ n ih =>
      intro hn
      have h1 := hq (k - (n + 1)) (by omega)
      rw [show k - (n + 1) + 1 = k - n by omega] at h1
      rw [← ih (by omega), h1, Nat.cast_succ, add_div, Real.rpow_add hL0]
      ring
  have hej' : ∀ j < k, q j * (L : ℝ) ^ (((k - j : ℕ) : ℝ) / 2) = q k := fun j hj ↦ by
    have h1 := hej (k - j) (Nat.sub_le k j)
    rwa [Nat.sub_sub_self hj.le] at h1
  have he₀ : q 0 * (L : ℝ) ^ ((k : ℝ) / 2) = q k := by
    have h1 := hej k le_rfl
    rwa [Nat.sub_self] at h1
  have hkK : k ≤ K := by
    have := (hlev (k - 1) (by omega)).1
    omega
  have hm0 : 0 < depthMass L mbar K := depthMass_pos hL1 hm K
  have hL0' : (L : ℝ) ≠ 0 := hL0.ne'
  have hm1 : ∀ j, j ≤ k → (L : ℝ) ^ j * depthMass L mbar K ≤ 1 := by
    intro j hj
    have h1 := depthMass_le_one_div_pow_of_le hL1 hm (hj.trans hkK)
    rw [Nat.cast_pow] at h1
    calc (L : ℝ) ^ j * depthMass L mbar K ≤ (L : ℝ) ^ j * (1 / (L : ℝ) ^ j) :=
          mul_le_mul_of_nonneg_left h1 (pow_nonneg hL0.le j)
      _ = 1 := by field_simp
  have hCβ : 0 < 2 * √h * (1 + h + 3 * h ^ 2) * B := by
    have := Real.sqrt_pos.2 hh
    positivity
  have hsep := (separations_of_admittedPlacement hp (NeZero.pos L) hη1 hr
    (add_le_and_le_sub_of_admittedPlacement hr hpl)).1
  have hcl := (stopClauses_mul_periodizedSource_referenceCellForm (N := L ^ k) hη he hN hB hβ
    hβz hB₁ hB₂ hsep hah p v c ĉ hĉ).2.2.2
  refine ⟨HA m T K k hLM hodd h4 hthr hlev mbar hm q αχ
    (fun j hj ↦ ⟨(hq0 j hj).1, (hq0 j hj).2.trans (min_le_left _ _), hχ j hj⟩) β z η r B hη hη1
    hr hB hβ hβz hB₁ hB₂ p v c hp hpl h e (q k) he hes0 hes1 hesh hah hej' ĉ hĉ hk
    ((L : ℝ) ^ k * depthMass L mbar K) μm hμm0 hμm (q k) (αχ k) (abs_of_pos hes0).le 𝒮 h𝒮 hS
    hcond, fun t ht ↦ ?_⟩
  have h0k : L ^ 0 * (L * (L ^ m * chamberFlowSide L m T K 0)) =
      L ^ k * (L * (L ^ m * chamberFlowSide L m T K k)) :=
    pow_mul_chamberFlowSide_eq L m T K hlev (Nat.zero_le k)
  have hsN : √((L ^ k : ℕ) : ℝ) ≠ 0 := (Real.sqrt_pos.2 hLk).ne'
  have he0 : e ≠ 0 := he.ne'
  have hval : ∀ l : LatticeLink
      (Fin 3 → ZMod (L ^ 0 * (L * (L ^ m * chamberFlowSide L m T K 0)))) (Fin 3),
      ((q 0 : ℝ) : ℂ) * (if hN : L ^ 0 * (L * (L ^ m * chamberFlowSide L m T K 0)) =
          L ^ k * (L * (L ^ m * chamberFlowSide L m T K k)) then
        (((L : ℝ) ^ (((k : ℝ) - ((0 : ℕ) : ℝ)) / 2) : ℝ) : ℂ) *
          (t * (ĉ (LatticeLink.congr (siteCast hN) (Equiv.refl (Fin 3)) l) : ℂ))
        else 0) = t * ((√η * periodizedSource
          (fun _ ↦ L ^ k * (L * (L ^ m * chamberFlowSide L m T K k))) η
          (referenceCellForm p η v β c) (LatticeLink.equivCubicalCell
            (LatticeLink.congr (siteCast h0k) (Equiv.refl (Fin 3)) l)) : ℝ) : ℂ) := by
    intro l
    rw [dite_eq_left h0k]
    have key0 : q 0 * ((L : ℝ) ^ (((k : ℝ) - ((0 : ℕ) : ℝ)) / 2) *
        ĉ (LatticeLink.congr (siteCast h0k) (Equiv.refl (Fin 3)) l)) =
        √η * periodizedSource (fun _ ↦ L ^ k * (L * (L ^ m * chamberFlowSide L m T K k))) η
          (referenceCellForm p η v β c) (LatticeLink.equivCubicalCell
            (LatticeLink.congr (siteCast h0k) (Equiv.refl (Fin 3)) l)) := by
      rw [Nat.cast_zero, sub_zero, ← mul_assoc, he₀, hĉ, hes, Real.sqrt_mul hη.le]
      field_simp
    rw [← key0]
    push_cast
    ring
  have hph : linkPhaseC (q 0) ((fun l : LatticeLink
        (Fin 3 → ZMod (L ^ 0 * (L * (L ^ m * chamberFlowSide L m T K 0)))) (Fin 3) ↦
      if hN : L ^ 0 * (L * (L ^ m * chamberFlowSide L m T K 0)) =
          L ^ k * (L * (L ^ m * chamberFlowSide L m T K k)) then
        (((L : ℝ) ^ (((k : ℝ) - ((0 : ℕ) : ℝ)) / 2) : ℝ) : ℂ) *
          (t * (ĉ (LatticeLink.congr (siteCast hN) (Equiv.refl (Fin 3)) l) : ℂ))
        else 0) +
      chamberSeamField (L ^ 0 * (L * (L ^ m * chamberFlowSide L m T K 0))) (αχ 0)) =
      fun b ↦ Complex.exp (Complex.I * (t * ((√η * periodizedSource
          (fun _ ↦ L ^ k * (L * (L ^ m * chamberFlowSide L m T K k))) η
          (referenceCellForm p η v β c) (LatticeLink.equivCubicalCell
            (LatticeLink.congr (siteCast h0k) (Equiv.refl (Fin 3))
              (LatticeLink.equivCubicalCell.symm b))) : ℝ) : ℂ))) *
        linkPhaseC (q 0)
          (chamberSeamField (L ^ 0 * (L * (L ^ m * chamberFlowSide L m T K 0))) (αχ 0)) b := by
    funext b
    rw [linkPhaseC_add_chamberSeamField]
    congr 1
    simp only [linkPhaseC]
    rw [mul_assoc, hval]
  have key := HN m T K hLM hodd h4 hM₀ q (depthMass L mbar K) αχ k hk
    hlev (fun j hj ↦ ⟨(hq0 j hj).1, (hq0 j hj).2.trans (min_le_right _ _)⟩) hq hα hχ hm0 hm1 μm
    hμm0 hμm e h (2 * √h * (1 + h + 3 * h ^ 2) * B) hh hCβ hes1 hesh ĉ hcl
    𝒮 h𝒮 hS hcond t ht
  have e2 := congrArg (fun Φ : CubicalCell
      (Fin 3 → ZMod (L ^ 0 * (L * (L ^ m * chamberFlowSide L m T K 0)))) (Fin 3) 1 → ℂ ↦
      (∑ i, bondDifferenceC (n := 2)
          (ZMod.torusCast (L ^ 0 * (L * (L ^ m * chamberFlowSide L m T K 0)))) chamberGamma
          ![6, 6 * √2, 6 * √2, 6] ρ Φ i + (depthMass L mbar K : ℂ) • 1).det /
        (∑ i, bondDifferenceC (n := 2)
          (ZMod.torusCast (L ^ 0 * (L * (L ^ m * chamberFlowSide L m T K 0)))) chamberGamma
          ![6, 6 * √2, 6 * √2, 6] ρ
          (linkPhaseC (q 0)
            (chamberSeamField (L ^ 0 * (L * (L ^ m * chamberFlowSide L m T K 0))) (αχ 0))) i +
          (depthMass L mbar K : ℂ) • 1).det) hph
  exact e2.symm.trans key

end AbelianGauge
