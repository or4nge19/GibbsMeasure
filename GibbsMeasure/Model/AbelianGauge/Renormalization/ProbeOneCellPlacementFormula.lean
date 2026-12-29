/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.ProbeOneCellPlacementTerminalInput
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ProbeOneCellFreeRatioFormula

/-!
# The independence of the one-cell free logarithm at the printed formula of the terminal constant

prop:interacting-one-cell (QED3.tex 31a47c5 l.18195–18202) with the first clause of
eq:interacting-one-cell-conditions l.18190 at `𝒮 = C^F (24/γ^F)³` (l.17440): `N₀ = e^{ℓ₀}` at
every cell, `ℓ₀` the same at every cell and at every lattice placement of the probe, for the
antiperiodic fermions (l.948–949), with `C^F`, `γ^F` existential (not the calibrated ones of
l.17382–17384) and chosen after `ρ` only.

* `exists_responseScaleConst_freeRatio_eq_exp_oneCellFreeLog_cell_placement`

## References

* QED3.tex 31a47c5: l.948–949, l.17382–17384, l.17409–17413, l.17440, l.18186–18208.
-/

@[expose] public section

noncomputable section

open Finset Matrix LatticeGauge LatticeGauge.Abelian
open scoped ContDiff Matrix.Norms.L2Operator NNReal

namespace AbelianGauge

open AffineSignedPerm Extraction SimpleGraph EuclideanSpace Polymer CubicalCochain

/-- **`N₀(t) = e^{ℓ₀(t)}` at every cell, with `ℓ₀` independent of the cell and of the lattice
placement, with l.18190 at `𝒮 = C^F (24/γ^F)³`** (QED3.tex 31a47c5 prop:interacting-one-cell,
eq:interacting-one-cell-free-log l.18195–18200 and l.18200–18202, at `θ = 0`, under the first
clause of eq:interacting-one-cell-conditions l.18190 at the formula of l.17440). SAID FIRST: the
two constants `C^F ≥ 1`, `0 < γ^F ≤ 1` of the formula are EXISTENTIAL, not the calibrated ones of
l.17382–17384; the antiperiodic character only (`α_0 = π/q_0` in every direction, l.948–949, in
the place of `χ² = 1` and `e^{i q_0 α_0{ν}} = -1`, both of which it implies); the placement class
`v + η w`, `w ∈ ℤ³`, only `v` under the cube condition (no `v ∈ ηℤ³`). `C^F`, `γ^F` are chosen
after `ρ` only, before `L`, `ε`, `α_h`; then one exponent `a'`, one ceiling `ē₀` and one threshold
`M₀` after `(ρ, L, ε, α_h)`. The other hypotheses, the `let`s and the conclusion are those of
`exists_chargeCeiling_freeRatio_eq_exp_oneCellFreeLog_cell_placement`. Proof: the premise form
`exists_chargeCeiling_freeRatio_eq_exp_oneCellFreeLog_cell_placement_of_terminalInput` at the
weight-one terminal input at the formula
(`exists_blockMajorantNorm_one_inv_blockedOperatorC_chamberSeamField_le_responseScaleConst`), the
character carried to the stop level by the scaling (`seamCharacter_eq_pi_div_of_scaling`). NOT
stated: the bounds l.18204–18208, `w_c`. BINDER ORDER: `ρ`; `∃ C^F, γ^F`; `L`, `ε`, `α_h`;
`∃ a', ē₀, M₀`; then that statement's, with `α_0 = π/q_0` in the place of the two character
hypotheses. -/
theorem exists_responseScaleConst_freeRatio_eq_exp_oneCellFreeLog_cell_placement {ρ : ℝ}
    (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) :
    ∃ CF ≥ 1, ∃ γF > 0, γF ≤ 1 ∧ 1 ≤ responseScaleConst CF γF ∧
    ∀ (L : ℕ) [NeZero L], Odd L → 5 ≤ L → ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 2 →
    ∀ αh : ℝ, 0 < αh → αh < 1 →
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
        αχ 0 = (fun _ ↦ Real.pi / q 0) →
      ∀ (β : Fin 3 → Fin 3 → ProbeSpace → ℝ) (z : ProbeSpace) (η r B : ℝ), 0 < η → η ≤ 1 →
      0 ≤ r → 0 < B → (∀ μ ν, ContDiff ℝ ∞ (β μ ν)) → (∀ μ ν y, β μ ν y ≠ 0 → ‖y - z‖ ≤ r) →
      (∀ i μ ν y, |partialDeriv i (β μ ν) y| ≤ B) →
      (∀ i i' μ ν y, |partialDeriv i (partialDeriv i' (β μ ν)) y| ≤ B) →
      ∀ (p : ℕ) (v : ProbeSpace),
      L ^ k * (L * (L ^ m * chamberFlowSide L m T K k)) = L * p →
      (∀ y : ProbeSpace, ‖y - (z + v)‖ ≤ r + 2 →
        ∀ μ, (p : ℝ) * (η / 2) / 8 ≤ y μ ∧ y μ ≤ 7 * ((p : ℝ) * (η / 2)) / 8) →
      ∀ h e : ℝ, 0 < e → q k ≤ 1 → q k = e * √(η * ((L ^ k : ℕ) : ℝ)) →
      η * ((L ^ k : ℕ) : ℝ) ≤ h →
      ∀ ĉ : (Fin 3 → ℕ) → LatticeLink
        (Fin 3 → ZMod (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k)))) (Fin 3) → ℝ,
      (∀ c l, ĉ c l = e⁻¹ * (√((L ^ k : ℕ) : ℝ))⁻¹ *
        periodizedSource (fun _ ↦ L ^ k * (L * (L ^ m * chamberFlowSide L m T K k))) η
          (referenceCellForm p η v β c) (LatticeLink.equivCubicalCell l)) →
      ∀ μm : ℝ, 0 < μm → μm ≤ (L : ℝ) ^ k * depthMass L mbar K →
      2 * ((1 - (L : ℝ)⁻¹)⁻¹ + 4 / μm) * (1328 * responseScaleConst CF γF ^ 2) *
        q k ^ (2 * ε) ≤ 1 / 2 →
    let N₀ : (Fin 3 → ℕ) → ℂ → ℂ := fun c t ↦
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
    let ℓ₀ : (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k))))
        (Fin 3) → ℝ) → ℂ → ℂ := fun ĉ₀ t ↦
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
          k X (fun l ↦ t * (ĉ₀ l : ℂ))) +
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
              (linkPhaseC qc ((fun l ↦ t * (ĉ₀ l : ℂ)) +
                  chamberSeamField (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k))) αc))
              (chamberSitePhase L k qc ((fun l ↦ t * (ĉ₀ l : ℂ)) +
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
    (∀ c : Fin 3 → ℕ,
      AnalyticOnNhd ℂ (ℓ₀ (ĉ c))
        (Metric.ball (0 : ℂ) (q k ^ (3 * ε) / (√h * (2 * √h * (1 + h + 3 * h ^ 2) * B)))) ∧
      ∀ t ∈ Metric.ball (0 : ℂ) (q k ^ (3 * ε) / (√h * (2 * √h * (1 + h + 3 * h ^ 2) * B))),
        N₀ c t = Complex.exp (ℓ₀ (ĉ 0) t)) ∧
    (∀ c c' : Fin 3 → ℕ,
      ∀ t ∈ Metric.ball (0 : ℂ) (q k ^ (3 * ε) / (√h * (2 * √h * (1 + h + 3 * h ^ 2) * B))),
        ℓ₀ (ĉ c) t = ℓ₀ (ĉ c') t) ∧
    ∀ (w : Fin 3 → ℤ) (ĉ' : (Fin 3 → ℕ) → LatticeLink
        (Fin 3 → ZMod (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k)))) (Fin 3) → ℝ),
      (∀ c l, ĉ' c l = e⁻¹ * (√((L ^ k : ℕ) : ℝ))⁻¹ *
        periodizedSource (fun _ ↦ L ^ k * (L * (L ^ m * chamberFlowSide L m T K k))) η
          (referenceCellForm p η (v + latticePoint η w) β c) (LatticeLink.equivCubicalCell l)) →
      ∀ c c' : Fin 3 → ℕ,
        ∀ t ∈ Metric.ball (0 : ℂ) (q k ^ (3 * ε) / (√h * (2 * √h * (1 + h + 3 * h ^ 2) * B))),
          ℓ₀ (ĉ' c') t = ℓ₀ (ĉ c) t := by
  obtain ⟨CF, hCF, γF, hγF, hγF1, h𝒮, HS⟩ :=
    exists_blockMajorantNorm_one_inv_blockedOperatorC_chamberSeamField_le_responseScaleConst hρ
  refine ⟨CF, hCF, γF, hγF, hγF1, h𝒮, fun L _ hL hL5 ε hε hε2 αh hαh0 hαh1 ↦ ?_⟩
  obtain ⟨a', ha', ē₀, hē₀, M₀, H⟩ :=
    exists_chargeCeiling_freeRatio_eq_exp_oneCellFreeLog_cell_placement_of_terminalInput hρ hρ1 L
      hL hL5 hε hε2 hαh0 hαh1
  refine ⟨a', ha', ē₀, hē₀, M₀, fun m T K k hLM hodd h4 hthr hM₀ hk hlev mbar hm q αχ hq0 hq hα
    hα0 β z η r B hη hη1 hr hB hβ hβz hB₁ hB₂ p v hp hpl h e he hes1 hes hah ĉ hĉ μm hμm0 hμm
    hcond ↦ ?_⟩
  have hL1 : 1 < L := by omega
  have hL0 : (0 : ℝ) < L := Nat.cast_pos.2 (NeZero.pos L)
  have hαk := seamCharacter_eq_pi_div_of_scaling hL0 hq hα hα0
  have hχ : ∀ j, j < k → ∀ I, Complex.exp (Complex.I * q j * αχ j I) ^ 2 = 1 := by
    intro j hj I
    have hqj : q j ≠ 0 := (hq0 j hj).1.ne'
    have h1 : q j * (Real.pi / q j) = Real.pi := mul_div_cancel₀ Real.pi hqj
    simp only [hαk j hj.le]
    rw [mul_assoc, ← Complex.ofReal_mul, h1, mul_comm, Complex.exp_pi_mul_I]
    norm_num
  have hanti : ∀ ν,
      Complex.exp (Complex.I * q 0 * αχ 0 (Set.powersetCard.ofSingleton ν)) = -1 := by
    intro ν
    have hq0' : q 0 ≠ 0 := (hq0 0 (by omega)).1.ne'
    have h1 : q 0 * (Real.pi / q 0) = Real.pi := mul_div_cancel₀ Real.pi hq0'
    simp only [hα0]
    rw [mul_assoc, ← Complex.ofReal_mul, h1, mul_comm, Complex.exp_pi_mul_I]
  have hes0 : 0 < q k := by
    have h1 := hq (k - 1) (by omega)
    rw [Nat.sub_add_cancel hk] at h1
    rw [h1]
    exact mul_pos (Real.rpow_pos_of_pos hL0 _) (hq0 (k - 1) (by omega)).1
  have hkK : k ≤ K := by
    have := (hlev (k - 1) (by omega)).1
    omega
  have hm0 : 0 < depthMass L mbar K := depthMass_pos hL1 hm K
  have hμ1 : (L : ℝ) ^ k * depthMass L mbar K ≤ 1 := by
    have h1 := depthMass_le_one_div_pow_of_le hL1 hm hkK
    rw [Nat.cast_pow] at h1
    calc (L : ℝ) ^ k * depthMass L mbar K ≤ (L : ℝ) ^ k * (1 / (L : ℝ) ^ k) :=
          mul_le_mul_of_nonneg_left h1 (pow_nonneg hL0.le k)
      _ = 1 := by field_simp
  exact H m T K k hLM hodd h4 hthr hM₀ hk hlev mbar hm q αχ hq0 hq hα hχ hanti β z η r B hη hη1 hr
    hB hβ hβz hB₁ hB₂ p v hp hpl h e he hes1 hes hah ĉ hĉ μm hμm0 hμm (responseScaleConst CF γF)
    h𝒮 (HS L hL1 k hk (L * (L ^ m * chamberFlowSide L m T K k))
      ((L : ℝ) ^ k * depthMass L mbar K) (mul_pos (pow_pos hL0 k) hm0).le hμ1 (q k) hes0.ne' (αχ k)
      (hαk k le_rfl)) hcond

end AbelianGauge
