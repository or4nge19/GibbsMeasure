/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.ProbeOneCellFreeRatioTerminalInput
public import GibbsMeasure.Model.AbelianGauge.Renormalization.SeamTerminalInputFormula

/-!
# The free ratio of the one-cell probe at the printed formula of `𝒮`

prop:interacting-one-cell (QED3.tex 31a47c5 l.18195–18200) with the first clause of
eq:interacting-one-cell-conditions (l.18190) at `𝒮 = C^F (24/γ^F)³` (l.17440), for the
antiperiodic fermions (l.948–949). The terminal input at the antiperiodic seam at that formula
(`exists_isUnit_and_blockMajorantNorm_inv_blockedOperatorC_chamberSeamField_le`, weight
`e^{(γ^F/2) d}` of the sup distance) dominates the weight-one norm that the premise forms read, and
the level scaling carries the antiperiodic character from the fine level to the stop level. The
two constants of the formula are existential, not the calibrated ones of l.17382–17384.

* `exists_blockMajorantNorm_one_inv_blockedOperatorC_chamberSeamField_le_responseScaleConst`
* `seamCharacter_eq_pi_div_of_scaling`
* `exists_responseScaleConst_fineRatio_eq_exp_oneCellFreeLog_of_mem_ball`
* `exists_responseScaleConst_analyticOnNhd_oneCellFreeLog_and_freeRatio_eq_exp`

## References

* QED3.tex 31a47c5: l.948–949, l.17382–17384, l.17409–17413, l.17440, l.18186–18200.
-/

@[expose] public section

noncomputable section

open Finset Matrix LatticeGauge LatticeGauge.Abelian
open scoped ContDiff Matrix.Norms.L2Operator NNReal

namespace AbelianGauge

open AffineSignedPerm Extraction SimpleGraph EuclideanSpace Polymer CubicalCochain

/-- **The weight-one terminal input at the antiperiodic seam at the printed formula of `𝒮`**
(QED3.tex 31a47c5 eq:interacting-terminal-input l.17409–17413, `𝒮 = C^F (24/γ^F)³`, l.17440).
WEAKER THAN THE PRINT, said first: `C^F ≥ 1` and `0 < γ^F ≤ 1` are EXISTENTIAL (those of
`exists_isUnit_and_blockMajorantNorm_inv_blockedOperatorC_chamberSeamField_le`), not the
calibrated `C^F` of l.17382–17384; the antiperiodic character `αs = π/q` in every direction only
(l.948–949); the block Schur norm of weight one, which the weight `e^{(γ^F/2) d} ≥ 1` of the sup
distance dominates. `C^F`, `γ^F` are chosen after `ρ` only. For every `L ≥ 2`, level `k ≥ 1`,
side `N'`, mass `0 ≤ μ ≤ 1` and charge `q ≠ 0`: `‖F_k(A_χ)⁻¹‖ ≤ C^F (24/γ^F)³`, in the form of the
premise of `norm_insertion_chamberProbe_le_of_mem_ball`. -/
theorem exists_blockMajorantNorm_one_inv_blockedOperatorC_chamberSeamField_le_responseScaleConst
    {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ CF ≥ 1, ∃ γF > 0, γF ≤ 1 ∧ 1 ≤ responseScaleConst CF γF ∧
      ∀ (L : ℕ) [NeZero L], 1 < L → ∀ k : ℕ, 1 ≤ k → ∀ (N' : ℕ) [NeZero N'] (μ : ℝ),
      0 ≤ μ → μ ≤ 1 → ∀ q : ℝ, q ≠ 0 → ∀ αs : Set.powersetCard (Fin 3) 1 → ℝ,
      αs = (fun _ ↦ Real.pi / q) →
      (blockMajorantNorm (fun _ _ ↦ (1 : ℝ≥0))
        (fun a : ((Fin 3 → ZMod (L ^ k * N')) ×
            SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2) ↦
          torusBlockIndex (L ^ k) N' (siteCast rfl a.1.1))
        (fun a : ((Fin 3 → ZMod (L ^ k * N')) ×
            SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2) ↦
          torusBlockIndex (L ^ k) N' (siteCast rfl a.1.1))
        (blockedOperatorC (n := 2)
          (ZMod.torusCast (L ^ k * N')) chamberGamma
          ![6, 6 * √2, 6 * √2, 6] ρ
          (fun x ↦ torusBlockIndex (L ^ k) N'
            (siteCast rfl x))
          ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μ
          (linkPhaseC q
            (chamberSeamField (L ^ k * N') αs))
          (chamberSitePhase L k q
            (chamberSeamField (L ^ k * N') αs)))⁻¹ :
        ℝ) ≤ responseScaleConst CF γF := by
  obtain ⟨CF, hCF, γF, hγF, hγF1, h𝒮, H⟩ :=
    exists_isUnit_and_blockMajorantNorm_inv_blockedOperatorC_chamberSeamField_le hρ
  refine ⟨CF, hCF, γF, hγF, hγF1, h𝒮, fun L _ hL k hk N' _ μ hμ hμ1 q hq αs hαs ↦ ?_⟩
  subst hαs
  have hw : ∀ y y' : Fin 3 → ZMod N', 1 ≤ expWeight (γF / 2)
      (fun y y' : Fin 3 → ZMod N' ↦ (ZMod.torusSupDist y y' : ℝ)) y y' :=
    fun y y' ↦ Matrix.one_le_expWeight (half_pos hγF).le (Nat.cast_nonneg _)
  simp only [siteCast_rfl]
  exact (NNReal.coe_le_coe.2 (Matrix.blockMajorantNorm_one_le_of_one_le hw _ _ _)).trans
    (H L hL k hk N' μ hμ hμ1 q hq).2

/-- **The antiperiodic character at every level up to the stop level**: if `α_0 = π/q_0` in every
direction (the antiperiodic fermions at the fine level, QED3.tex 31a47c5 l.948–949) and the
charges and characters scale as `q_{j+1} = L^{1/2} q_j`, `α_{j+1} = L^{-1/2} α_j` below `k`, then
`α_j = π/q_j` in every direction for every `j ≤ k`. -/
theorem seamCharacter_eq_pi_div_of_scaling {L : ℕ} (hL0 : (0 : ℝ) < L) {k : ℕ} {q : ℕ → ℝ}
    {αχ : ℕ → Set.powersetCard (Fin 3) 1 → ℝ}
    (hq : ∀ j, j < k → q (j + 1) = (L : ℝ) ^ (1 / 2 : ℝ) * q j)
    (hα : ∀ j, j < k → αχ (j + 1) = (L : ℝ) ^ (-(1 / 2) : ℝ) • αχ j)
    (h0 : αχ 0 = (fun _ ↦ Real.pi / q 0)) :
    ∀ j, j ≤ k → αχ j = (fun _ ↦ Real.pi / q j) := by
  intro j
  induction j with
  | zero => intro _; exact h0
  | succ j ih =>
    intro hj
    rw [hα j (by omega), ih (by omega), hq j (by omega)]
    funext I
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [Real.rpow_neg hL0.le]
    ring

/-- **`N₀(t) = e^{ℓ₀(t)}` on the printed disc, with l.18190 at `𝒮 = C^F (24/γ^F)³`** (QED3.tex
31a47c5 prop:interacting-one-cell, eq:interacting-one-cell-free-log l.18195–18198, proof
l.18220–18238, at `θ = 0`, under the first clause of eq:interacting-one-cell-conditions l.18190
at the formula of l.17440). SAID FIRST: the two constants `C^F ≥ 1`, `0 < γ^F ≤ 1` of the formula
are EXISTENTIAL, not the calibrated ones of l.17382–17384; the antiperiodic character only
(`α_0 = π/q_0` in every direction, l.948–949, in place of `χ² = 1`). `C^F`, `γ^F` are chosen
after `ρ` only, before `L` and `ε`; then one ceiling `ē₀` and one cube threshold `M₀` after
`(ρ, L, ε)`. The other hypotheses (the base the seam `A_χ`; the stop clause `L^k |ĉ| ≤ C_β / e`
with `0 < C_β`; `e_* = q_k ≤ 1`, `e_* ≤ e √h`), the `let`s and the conclusion are those of
`exists_chargeCeiling_fineRatio_eq_exp_oneCellFreeLog_of_mem_ball`. Proof: the premise form
`exists_chargeCeiling_fineRatio_eq_exp_oneCellFreeLog_of_mem_ball_of_terminalInput` at the
weight-one terminal input at the formula, the character carried to the stop level by the scaling.
BINDER ORDER: `ρ`; `∃ C^F, γ^F`; `L`, `ε`; `∃ ē₀, M₀`; then that statement's, with the character
hypothesis in the place of `χ² = 1`. -/
theorem exists_responseScaleConst_fineRatio_eq_exp_oneCellFreeLog_of_mem_ball {ρ : ℝ}
    (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) :
    ∃ CF ≥ 1, ∃ γF > 0, γF ≤ 1 ∧ 1 ≤ responseScaleConst CF γF ∧
    ∀ (L : ℕ) [NeZero L], Odd L → 5 ≤ L → ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 2 →
    ∃ ē₀ : ℝ, 0 < ē₀ ∧ ∃ M₀ : ℝ,
      ∀ m T K : ℕ, L ∣ L ^ m → Odd (L ^ m / L) → 4 * L < L ^ m → M₀ ≤ ((L ^ m : ℕ) : ℝ) →
      ∀ (q : ℕ → ℝ) (m₀ : ℝ) (αχ : ℕ → Set.powersetCard (Fin 3) 1 → ℝ) (k : ℕ),
        1 ≤ k → (∀ j, j < k → j + 1 ≤ K ∧ m + 2 ≤ T + (K - (j + 1))) →
        (∀ j, j < k → 0 < q j ∧ q j ≤ ē₀) →
        (∀ j, j < k → q (j + 1) = (L : ℝ) ^ (1 / 2 : ℝ) * q j) →
        (∀ j, j < k → αχ (j + 1) = (L : ℝ) ^ (-(1 / 2) : ℝ) • αχ j) →
        αχ 0 = (fun _ ↦ Real.pi / q 0) →
        0 < m₀ → (∀ j, j ≤ k → (L : ℝ) ^ j * m₀ ≤ 1) →
      ∀ μm : ℝ, 0 < μm → μm ≤ (L : ℝ) ^ k * m₀ →
      ∀ e h Cβ : ℝ, 0 < h → 0 < Cβ → q k ≤ 1 → q k ≤ e * √h →
      ∀ ĉ : LatticeLink (Fin 3 → ZMod (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k))))
        (Fin 3) → ℝ, (∀ l, ((L ^ k : ℕ) : ℝ) * |ĉ l| ≤ Cβ / e) →
      2 * ((1 - (L : ℝ)⁻¹)⁻¹ + 4 / μm) * (1328 * responseScaleConst CF γF ^ 2) *
        q k ^ (2 * ε) ≤ 1 / 2 →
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
  obtain ⟨CF, hCF, γF, hγF, hγF1, h𝒮, HS⟩ :=
    exists_blockMajorantNorm_one_inv_blockedOperatorC_chamberSeamField_le_responseScaleConst hρ
  refine ⟨CF, hCF, γF, hγF, hγF1, h𝒮, fun L _ hL hL5 ε hε hε2 ↦ ?_⟩
  obtain ⟨ē₀, hē₀, M₀, H⟩ :=
    exists_chargeCeiling_fineRatio_eq_exp_oneCellFreeLog_of_mem_ball_of_terminalInput hρ hρ1 L hL
      hL5 hε hε2
  refine ⟨ē₀, hē₀, M₀, fun m T K hLM hodd h4 hM₀ q m₀ αχ k hk hlev hq0 hq hα hanti
    hm₀ hm1 μm hμm0 hμm e h Cβ hh hCβ hes1 hesh ĉ hĉ hcond ↦ ?_⟩
  have hL0 : (0 : ℝ) < L := Nat.cast_pos.2 (NeZero.pos L)
  have hαk := seamCharacter_eq_pi_div_of_scaling hL0 hq hα hanti
  have hχ : ∀ j, j < k → ∀ I, Complex.exp (Complex.I * q j * αχ j I) ^ 2 = 1 := by
    intro j hj I
    have hqj : q j ≠ 0 := (hq0 j hj).1.ne'
    have h1 : q j * (Real.pi / q j) = Real.pi := mul_div_cancel₀ Real.pi hqj
    simp only [hαk j hj.le]
    rw [mul_assoc, ← Complex.ofReal_mul, h1, mul_comm, Complex.exp_pi_mul_I]
    norm_num
  have hes0 : 0 < q k := by
    have h1 := hq (k - 1) (by omega)
    rw [Nat.sub_add_cancel hk] at h1
    rw [h1]
    exact mul_pos (Real.rpow_pos_of_pos hL0 _) (hq0 (k - 1) (by omega)).1
  exact H m T K hLM hodd h4 hM₀ q m₀ αχ k hk hlev hq0 hq hα hχ hm₀ hm1 μm hμm0 hμm e h Cβ hh hCβ
    hes1 hesh ĉ hĉ (responseScaleConst CF γF) h𝒮
    (HS L (by omega) k hk (L * (L ^ m * chamberFlowSide L m T K k)) ((L : ℝ) ^ k * m₀)
      (mul_pos (pow_pos hL0 k) hm₀).le (hm1 k le_rfl) (q k) hes0.ne' (αχ k) (hαk k le_rfl)) hcond

/-- **`ℓ₀` is analytic on the printed disc and `N₀(t) = e^{ℓ₀(t)}` there, at the placed probe and
with `N₀` the free ratio of eq:response-free-ratio, with l.18190 at `𝒮 = C^F (24/γ^F)³`**
(QED3.tex 31a47c5 prop:interacting-one-cell, eq:interacting-one-cell-free-log l.18195–18200, at
`θ = 0`, under the first clause of eq:interacting-one-cell-conditions l.18190 at the formula of
l.17440). SAID FIRST: the two constants `C^F ≥ 1`, `0 < γ^F ≤ 1` of the formula are EXISTENTIAL,
not the calibrated ones of l.17382–17384; the antiperiodic character only (`α_0 = π/q_0` in every
direction, l.948–949, in place of `χ² = 1`). `C^F`, `γ^F` are chosen after `ρ` only, before `L`,
`ε`, `α_h`; then one exponent `a'`, one ceiling `ē₀` and one threshold `M₀` after
`(ρ, L, ε, α_h)`. NOT USED among l.18186–18194: the clauses that
`exists_chargeCeiling_analyticOnNhd_oneCellFreeLog_and_freeRatio_eq_exp` does not use. The other
hypotheses (the placement condition without `v ∈ ηℤ³`; the mass `μ̂_K` at every level; the base
the seam `A_χ`), the `let`s and the conclusion are that statement's. Proof: the premise form
`exists_chargeCeiling_analyticOnNhd_oneCellFreeLog_and_freeRatio_eq_exp_of_terminalInput` at the
weight-one terminal input at the formula, the character carried to the stop level by the
scaling. BINDER ORDER: `ρ`; `∃ C^F, γ^F`; `L`, `ε`, `α_h`; `∃ a', ē₀, M₀`; then that
statement's, with the character hypothesis in the place of `χ² = 1`. -/
theorem exists_responseScaleConst_analyticOnNhd_oneCellFreeLog_and_freeRatio_eq_exp {ρ : ℝ}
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
      2 * ((1 - (L : ℝ)⁻¹)⁻¹ + 4 / μm) * (1328 * responseScaleConst CF γF ^ 2) *
        q k ^ (2 * ε) ≤ 1 / 2 →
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
  obtain ⟨CF, hCF, γF, hγF, hγF1, h𝒮, HS⟩ :=
    exists_blockMajorantNorm_one_inv_blockedOperatorC_chamberSeamField_le_responseScaleConst hρ
  refine ⟨CF, hCF, γF, hγF, hγF1, h𝒮, fun L _ hL hL5 ε hε hε2 αh hαh0 hαh1 ↦ ?_⟩
  obtain ⟨a', ha', ē₀, hē₀, M₀, H⟩ :=
    exists_chargeCeiling_analyticOnNhd_oneCellFreeLog_and_freeRatio_eq_exp_of_terminalInput hρ
      hρ1 L hL hL5 hε hε2 hαh0 hαh1
  refine ⟨a', ha', ē₀, hē₀, M₀, fun m T K k hLM hodd h4 hthr hM₀ hk hlev mbar hm q αχ hq0 hq hα
    hanti β z η r B hη hη1 hr hB hβ hβz hB₁ hB₂ p v c hp hpl h e he hes1 hes hah ĉ hĉ μm hμm0 hμm
    hcond ↦ ?_⟩
  have hL1 : 1 < L := by omega
  have hL0 : (0 : ℝ) < L := Nat.cast_pos.2 (NeZero.pos L)
  have hL0' : (L : ℝ) ≠ 0 := hL0.ne'
  have hαk := seamCharacter_eq_pi_div_of_scaling hL0 hq hα hanti
  have hχ : ∀ j, j < k → ∀ I, Complex.exp (Complex.I * q j * αχ j I) ^ 2 = 1 := by
    intro j hj I
    have hqj : q j ≠ 0 := (hq0 j hj).1.ne'
    have h1 : q j * (Real.pi / q j) = Real.pi := mul_div_cancel₀ Real.pi hqj
    simp only [hαk j hj.le]
    rw [mul_assoc, ← Complex.ofReal_mul, h1, mul_comm, Complex.exp_pi_mul_I]
    norm_num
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
  exact H m T K k hLM hodd h4 hthr hM₀ hk hlev mbar hm q αχ hq0 hq hα hχ β z η r B hη hη1 hr hB hβ
    hβz hB₁ hB₂ p v c hp hpl h e he hes1 hes hah ĉ hĉ μm hμm0 hμm (responseScaleConst CF γF) h𝒮
    (HS L hL1 k hk (L * (L ^ m * chamberFlowSide L m T K k)) ((L : ℝ) ^ k * depthMass L mbar K)
      (mul_pos (pow_pos hL0 k) hm0).le hμ1 (q k) hes0.ne' (αχ k) (hαk k le_rfl)) hcond

end AbelianGauge
