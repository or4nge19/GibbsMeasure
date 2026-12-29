/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.ProbeOneCellFreeLogBound
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ProbeMarkedWitness
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ProbeMarkedPlacement
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ProbeSupportNumber
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ProbeFlowMass
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberDeterminantTermFold
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberDeterminantInput
public import GibbsMeasure.Model.ChamberDirac.ZeroRowBounds

/-!
# The bound of the one-cell free logarithm applied at a small charge

QED3.tex 31a47c5 prop:interacting-one-cell, eq:interacting-free-log-bound (l.18207,
`|ℓ₀(t)| ≤ B₀` on `|t| ≤ t_x`) under the first clause of eq:interacting-one-cell-conditions
(l.18190, `2 g_1 C_K' e_*^{2ε} ≤ 1/2`), applied at one datum where that clause holds because the
stop charge `e_*` is small.

* `exists_norm_oneCellFreeLog_le_application`: `exists_norm_oneCellFreeLog_le` at its own constants
  (taken by `obtain`), at the bump source and the admitted placement of
  `exists_probeGain_stop_markedField_witness` with a ceiling lowered so that l.18190 holds, every
  hypothesis shown as a conjunct, the conclusion, and its right side `B₀` shown positive.

## References

* QED3.tex 31a47c5: l.17133–17158, l.17919–17923, l.18176–18190, l.18204–18208, l.18338–18341.
-/

@[expose] public section

noncomputable section

open Finset SimpleGraph EuclideanSpace CubicalCochain ChamberDirac
open scoped ContDiff NNReal

namespace AbelianGauge

open LatticeGauge LatticeGauge.Abelian AffineSignedPerm Extraction Polymer

/-- **The constant `B₀` of eq:interacting-free-log-bound is positive** (QED3.tex 31a47c5
l.18176–18181, `B₀ = C_fr e_*^{4ε} + B_wr + B_1`): in the carrier's form of the three summands,
with `C_d ≥ 0`, `count₀ ≥ 0`, the cube side `M ≥ 0`, `D ≥ 0`, `h > 0`, `e_* > 0`, `a_* > 0` and the
two factors `G = g_1`, `S = C_K'` of `B_1` positive. -/
theorem freeLogConst_pos {Cd c₀ Cβ M D L h es as N G S ε : ℝ} (hCd : 0 ≤ Cd) (hc₀ : 0 ≤ c₀)
    (hM : 0 ≤ M) (hD : 0 ≤ D) (hh : 0 < h) (hes : 0 < es) (has : 0 < as) (hG : 0 < G)
    (hS : 0 < S) :
    0 < 2592 * Cd * c₀ * Cβ ^ 2 * (M ^ 2 * D ^ 3 * (L ^ 4 / h ^ 2) + 8 * M ^ 5 * h) *
        es ^ (4 * ε) +
      16 * Real.exp 6 * Cd * M ^ 3 * c₀ * (D / as + 2 * M + 4) ^ 3 * Real.exp (-N) +
      16 * G * S * (D / as + 2 * M + 4) ^ 3 * es ^ (2 * ε) := by
  have hW : 0 < D / as + 2 * M + 4 := by
    have := div_nonneg hD has.le
    linarith
  have hP : 0 ≤ M ^ 2 * D ^ 3 * (L ^ 4 / h ^ 2) + 8 * M ^ 5 * h :=
    add_nonneg (mul_nonneg (mul_nonneg (pow_nonneg hM 2) (pow_nonneg hD 3))
      (div_nonneg (Even.pow_nonneg ⟨2, rfl⟩ L) (sq_nonneg h)))
      (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg hM 5)) hh.le)
  have hA : 0 ≤ 2592 * Cd * c₀ * Cβ ^ 2 * (M ^ 2 * D ^ 3 * (L ^ 4 / h ^ 2) + 8 * M ^ 5 * h) *
      es ^ (4 * ε) :=
    mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hCd) hc₀)
      (sq_nonneg _)) hP) (Real.rpow_nonneg hes.le _)
  have hB : 0 ≤ 16 * Real.exp 6 * Cd * M ^ 3 * c₀ * (D / as + 2 * M + 4) ^ 3 * Real.exp (-N) :=
    mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg
      (mul_nonneg (by norm_num) (Real.exp_pos _).le) hCd) (pow_nonneg hM 3)) hc₀)
      (pow_nonneg hW.le 3)) (Real.exp_pos _).le
  have hC : 0 < 16 * G * S * (D / as + 2 * M + 4) ^ 3 * es ^ (2 * ε) :=
    mul_pos (mul_pos (mul_pos (mul_pos (by norm_num) hG) hS) (pow_pos hW 3))
      (Real.rpow_pos_of_pos hes _)
  linarith

/-- **The first clause of l.18190 at a small charge** (QED3.tex 31a47c5
eq:interacting-one-cell-conditions l.18190, `2 g_1 C_K' e_*^{2ε} ≤ 1/2`): for `G, S > 0`, `ε > 0`
and `0 ≤ e_* ≤ (4 G S)^{-1/(2ε)}`, `2 G S e_*^{2ε} ≤ 1/2`. -/
theorem two_mul_mul_rpow_le_half {G S es ε : ℝ} (hG : 0 < G) (hS : 0 < S) (hε : 0 < ε)
    (hes : 0 ≤ es) (hesδ : es ≤ (1 / (4 * G * S)) ^ (2 * ε)⁻¹) :
    2 * G * S * es ^ (2 * ε) ≤ 1 / 2 := by
  have hX : 0 < 4 * G * S := mul_pos (mul_pos (by norm_num) hG) hS
  have hδε : ((1 / (4 * G * S)) ^ (2 * ε)⁻¹) ^ (2 * ε) = 1 / (4 * G * S) :=
    Real.rpow_inv_rpow (one_div_pos.2 hX).le (mul_pos two_pos hε).ne'
  have hes2 : es ^ (2 * ε) ≤ 1 / (4 * G * S) :=
    (Real.rpow_le_rpow hes hesδ (by linarith)).trans hδε.le
  calc 2 * G * S * es ^ (2 * ε) ≤ 2 * G * S * (1 / (4 * G * S)) :=
        mul_le_mul_of_nonneg_left hes2 (mul_pos (mul_pos (by norm_num) hG) hS).le
    _ = 1 / 2 := by
        rw [mul_one_div, div_eq_iff hX.ne']
        ring

/-- **APPLICATION, NOT A WITNESS IN THE SENSE OF THE RULE** (said first): the constants `𝒮`, `M₀`,
`a`, `ē₀` of `exists_norm_oneCellFreeLog_le` are bound again existentially in this statement (they
are the theorem's in the proof only, one `obtain`); the source `β` with its centre `z`, radius `r`,
derivative bound `B`, mesh `η`, the placement `(p, v)`, the cube exponent `m`, the volume `T`, the
level charges `e_j` and scales `a_j`, the scale `a_*`, the charge `e_*`, `h`, `C_β` and `e` are
those of `exists_probeGain_stop_markedField_witness` (a bump, an admitted placement), bound
existentially with the equations and bounds shown, not displayed by closed formulas. NOT shown: a
lower bound on the left side `|ℓ₀(t)|`; another source; a reflected cell; that the print's frame
gives the constants.

**The bound eq:interacting-free-log-bound at a datum where l.18190 holds** (QED3.tex 31a47c5
l.18190, l.18207): for odd `L ≥ 5`, `0 < ε ≤ 1/2` and every stop level `k ≥ 1`, at the rate
`κ = 2(decay₀ + 1)`, `C_P^ph = 0`, `K = k + 1`, the masses `m_j = depthMass L 1 K = L^{-K}` and
the antiperiodic characters `α_j = π / e_j` at every level, `C_d` the calibration constant, the
copy of the bump in the first cell (`c = 0`), `D = 2r + 4`, `μ = μ₋ = 1`, the coarse charge
`q = e_*` with the antiperiodic coarse character `π / e_*`, and the mark
`t = e_*^{3ε} / (1 + √h C_β)` (the printed `t_x`, l.17920–17922, NONZERO), every hypothesis of
`exists_norm_oneCellFreeLog_le` holds, the stop probe `ĉ` is NONZERO, the condition l.18190 holds
at the theorem's `𝒮` (the stop charge is small: the ceiling of the witness is lowered to
`min ē₀ (δ L^{-k/2})`, `δ^{2ε} = (4 g_1 · 1328 𝒮²)⁻¹`), the conclusion `|ℓ₀(t)| ≤ B₀` holds and
`B₀ > 0`. The threshold `M₀ ≤ L^m` is met by raising the threshold constant of the witness to
`max a (M₀ / (108 π C_V))` (`mul_exp_le_of_fermionThreshold_le`). -/
theorem exists_norm_oneCellFreeLog_le_application {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) {L : ℕ}
    [NeZero L] (hL : Odd L) (hL5 : 5 ≤ L) {ε : ℝ} (hε : 0 < ε) (hε2 : ε ≤ 1 / 2) {αh : ℝ}
    (hαh0 : 0 < αh) (hαh1 : αh < 1) (k : ℕ) (hk : 1 ≤ k) :
    ∃ 𝒮 : ℝ, 1 ≤ 𝒮 ∧ ∃ M₀ a : ℝ, 0 ≤ a ∧ ∃ κ : ℝ, κ = 2 * (decay₀ + 1) ∧
      κ ≤ L * (κ - decay₀ - 1) ∧ ∃ ē₀ : ℝ, 0 < ē₀ ∧
    ∃ CF CPph γw : ℝ, CPph = 0 ∧ 0 ≤ γw ∧ 32 * a * Real.exp (27 * (κ + 2)) ≤ CF ∧
    ∃ m T K : ℕ, K = k + 1 ∧ L ∣ L ^ m ∧ Odd (L ^ m / L) ∧ 4 * L < L ^ m ∧
      fermionThreshold L (2 * Real.exp 1 * (42 + 6 * 1)) a (κ + 2) ≤ ((L ^ m : ℕ) : ℝ) ∧
      k ≤ K ∧ m + 1 ≤ T + (K - k) ∧
      (∀ j, j < k → j + 1 ≤ K ∧ m + 2 ≤ T + (K - (j + 1))) ∧
    ∃ (mj ej : ℕ → ℝ) (αχ : ℕ → Set.powersetCard (Fin 3) 1 → ℝ),
      (∀ j, mj j = depthMass L 1 K) ∧ (∀ j I, αχ j I = Real.pi / ej j) ∧
      (∀ j < k, 0 ≤ mj j ∧ mj j ≤ 1 / (L ^ j : ℕ) ∧ 0 < ej j ∧ ej j ≤ ē₀ ∧
        ∀ I, Complex.exp (Complex.I * ej j * αχ j I) ^ 2 = 1) ∧
    ∃ Cd : ℝ, Cd = determinantCalibConst CF CPph γw ((L ^ m : ℕ) : ℝ) ∧
    ∃ (β : Fin 3 → Fin 3 → ProbeSpace → ℝ) (z : ProbeSpace) (η r B : ℝ), 0 < η ∧ η ≤ 1 ∧
      0 ≤ r ∧ 0 < B ∧ (∀ μ ν, ContDiff ℝ ∞ (β μ ν)) ∧ (∀ μ ν y, β μ ν y ≠ 0 → ‖y - z‖ ≤ r) ∧
      (∀ i μ ν y, |partialDeriv i (β μ ν) y| ≤ B) ∧
      (∀ i i' μ ν y, |partialDeriv i (partialDeriv i' (β μ ν)) y| ≤ B) ∧
      2 * (r + 3 * η / 2 + η) <
        ((L ^ k * (L * (L ^ m * chamberFlowSide L m T K k)) : ℕ) : ℝ) * η ∧
    ∃ (p : ℕ) (v : ProbeSpace) (c : Fin 3 → ℕ), c = 0 ∧
    ∃ (ĉ : LatticeLink (Fin 3 → ZMod (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k))))
        (Fin 3) → ℝ) (aj : ℕ → ℝ) (as es h Cβ D e : ℝ), 0 < h ∧ 0 < e ∧
      (∀ l, ĉ l = e⁻¹ * (√((L ^ k : ℕ) : ℝ))⁻¹ *
        periodizedSource (fun _ ↦ L ^ k * (L * (L ^ m * chamberFlowSide L m T K k))) η
          (referenceCellForm p η v β c) (LatticeLink.equivCubicalCell l)) ∧
      η * ((L ^ k : ℕ) : ℝ) = as ∧ (as = h / L ∨ as = h / L ^ 2) ∧ es = e * √as ∧ es ≤ 1 ∧
      Cβ = 2 * √h * (1 + h + 3 * h ^ 2) * B ∧ D = 2 * r + 4 ∧ 2 * r + 4 ≤ D ∧
      (∀ j < k, 0 < aj j ∧ aj j * (L : ℝ) ^ (k - j) = as ∧
        ej j * (L : ℝ) ^ (((k - j : ℕ) : ℝ) / 2) = es) ∧
      31 * (L : ℝ) + 16 < ((L * chamberFlowSide L m T K k : ℕ) : ℝ) ∧
      M₀ ≤ ((L ^ m : ℕ) : ℝ) ∧ 2 ≤ chamberFlowSide L m T K k ∧ ĉ ≠ 0 ∧
    ∃ μ μm : ℝ, μ = 1 ∧ μm = 1 ∧ 0 < μm ∧ μm ≤ μ ∧ μ ≤ 1 ∧
    ∃ (q : ℝ) (αc : Set.powersetCard (Fin 3) 1 → ℝ), q = es ∧ (∀ I, αc I = Real.pi / es) ∧
      |q| ≤ es ∧
      2 * ((1 - (L : ℝ)⁻¹)⁻¹ + 4 / μm) * (1328 * 𝒮 ^ 2) * es ^ (2 * ε) ≤ 1 / 2 ∧
    ∃ t : ℂ, t = ((es ^ (3 * ε) / (1 + √h * Cβ) : ℝ) : ℂ) ∧ t ≠ 0 ∧
      ‖t‖ ≤ es ^ (3 * ε) / (1 + √h * Cβ) ∧
        ‖(∑ X ∈ connectedPolymers (L * chamberFlowSide L m T K k),
            accumulatedDeterminant
              (C := fun j ↦ Fin 3 → ZMod (L * chamberFlowSide L m T K j))
              (A := fun j ↦ LatticeLink
                (Fin 3 → ZMod (L ^ j * (L * (L ^ m * chamberFlowSide L m T K j)))) (Fin 3) → ℂ)
              (fun j ↦ connectedPolymers (L * chamberFlowSide L m T K j))
              (fun j X ↦ if h : chamberFlowSide L m T K j = L * chamberFlowSide L m T K (j + 1)
                then (X.image (torusCoarse L (chamberFlowSide L m T K j))).map
                  (siteCast h).toEmbedding else ∅)
              (fun j c ↦ if h : chamberFlowSide L m T K j = L * chamberFlowSide L m T K (j + 1)
                then (connectionScale L (L ^ j) (L ^ m * chamberFlowSide L m T K j)
                  ((fun l : LatticeLink
                      (Fin 3 → ZMod (L * L ^ j * (L ^ m * chamberFlowSide L m T K j))) (Fin 3) ↦
                    c (LatticeLink.congr (siteCast (outputSide_eq_of_eq_mul L j (L ^ m) h))
                      (Equiv.refl (Fin 3)) l)), 0)).1 else 0)
              (fun j ↦ chamberDeterminantTerm ρ L (L ^ m) (chamberFlowSide L m T K j) j
                (mj j) (ej j) (αχ j))
              k X (fun l ↦ t * (ĉ l : ℂ))) +
          ∑' i : ℕ, (-1) ^ (i + 1) *
            (((coarseOperatorC (n := 2)
                (ZMod.torusCast (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k))))
                chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
                (fun x ↦ torusBlockIndex (L ^ k)
                  (L * (L ^ m * chamberFlowSide L m T K k)) (siteCast rfl x))
                ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μ
                (linkPhaseC q (chamberSeamField
                  (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k)))
                  αc))
                (chamberSitePhase L k q (chamberSeamField
                  (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k)))
                  αc)))⁻¹ *
              ((coarseOperatorC (n := 2)
                  (ZMod.torusCast (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k))))
                  chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
                  (fun x ↦ torusBlockIndex (L ^ k)
                    (L * (L ^ m * chamberFlowSide L m T K k)) (siteCast rfl x))
                  ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μ
                  (linkPhaseC q ((fun l ↦ t * (ĉ l : ℂ)) + chamberSeamField
                    (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k)))
                    αc))
                  (chamberSitePhase L k q ((fun l ↦ t * (ĉ l : ℂ)) +
                    chamberSeamField (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k)))
                    αc))) -
                (coarseOperatorC (n := 2)
                  (ZMod.torusCast (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k))))
                  chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
                  (fun x ↦ torusBlockIndex (L ^ k)
                    (L * (L ^ m * chamberFlowSide L m T K k)) (siteCast rfl x))
                  ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μ
                  (linkPhaseC q (chamberSeamField
                    (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k)))
                    αc))
                  (chamberSitePhase L k q (chamberSeamField
                    (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k)))
                    αc))))) ^ i).trace / i‖ ≤
          2592 * Cd * count₀ * Cβ ^ 2 * (((L ^ m : ℕ) : ℝ) ^ 2 * D ^ 3 * ((L : ℝ) ^ 4 / h ^ 2) +
            8 * ((L ^ m : ℕ) : ℝ) ^ 5 * h) * es ^ (4 * ε) +
          16 * Real.exp 6 * Cd * ((L ^ m : ℕ) : ℝ) ^ 3 * count₀ *
            (D / as + 2 * ((L ^ m : ℕ) : ℝ) + 4) ^ 3 *
            Real.exp (-((L * chamberFlowSide L m T K k : ℕ) : ℝ)) +
          16 * ((1 - (L : ℝ)⁻¹)⁻¹ + 4 / μm) * (1328 * 𝒮 ^ 2) *
            (D / as + 2 * ((L ^ m : ℕ) : ℝ) + 4) ^ 3 * es ^ (2 * ε) ∧
      0 < 2592 * Cd * count₀ * Cβ ^ 2 * (((L ^ m : ℕ) : ℝ) ^ 2 * D ^ 3 * ((L : ℝ) ^ 4 / h ^ 2) +
            8 * ((L ^ m : ℕ) : ℝ) ^ 5 * h) * es ^ (4 * ε) +
          16 * Real.exp 6 * Cd * ((L ^ m : ℕ) : ℝ) ^ 3 * count₀ *
            (D / as + 2 * ((L ^ m : ℕ) : ℝ) + 4) ^ 3 *
            Real.exp (-((L * chamberFlowSide L m T K k : ℕ) : ℝ)) +
          16 * ((1 - (L : ℝ)⁻¹)⁻¹ + 4 / μm) * (1328 * 𝒮 ^ 2) *
            (D / as + 2 * ((L ^ m : ℕ) : ℝ) + 4) ^ 3 * es ^ (2 * ε) := by
  obtain ⟨𝒮, h𝒮, M₀, a, ha, H⟩ :=
    exists_norm_oneCellFreeLog_le hρ hρ1 L hL hL5 hε hε2 hαh0 hαh1
  have hd0 : (0 : ℝ) ≤ decay₀ := by
    change (0 : ℝ) ≤ 54 * Real.log 72
    exact mul_nonneg (by norm_num) (Real.log_nonneg (by norm_num))
  have h5 : (5 : ℝ) ≤ L := by exact_mod_cast hL5
  have hL0 : (0 : ℝ) < L := by linarith
  have hκ : 2 * (decay₀ + 1) ≤ (L : ℝ) * (2 * (decay₀ + 1) - decay₀ - 1) := by
    have e1 : 2 * (decay₀ + 1) - decay₀ - 1 = decay₀ + 1 := by ring
    rw [e1]
    exact mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  obtain ⟨ē₀, hē₀, H⟩ := H _ hκ
  have hLinv : (L : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
  have hg₁ : 0 < (1 - (L : ℝ)⁻¹)⁻¹ + 4 / 1 :=
    add_pos (inv_pos.2 (sub_pos.2 hLinv)) (by norm_num)
  have h𝒮2 : 0 < 1328 * 𝒮 ^ 2 := mul_pos (by norm_num) (pow_pos (by linarith) 2)
  have hX : 0 < 4 * ((1 - (L : ℝ)⁻¹)⁻¹ + 4 / 1) * (1328 * 𝒮 ^ 2) :=
    mul_pos (mul_pos (by norm_num) hg₁) h𝒮2
  obtain ⟨δ, hδ⟩ : ∃ δ : ℝ,
      δ = (1 / (4 * ((1 - (L : ℝ)⁻¹)⁻¹ + 4 / 1) * (1328 * 𝒮 ^ 2))) ^ (2 * ε)⁻¹ := ⟨_, rfl⟩
  have hδ0 : 0 < δ := by rw [hδ]; exact Real.rpow_pos_of_pos (one_div_pos.2 hX) _
  have hLk2 : 0 < (L : ℝ) ^ ((k : ℝ) / 2) := Real.rpow_pos_of_pos hL0 _
  have hē₁ : 0 < min ē₀ (δ / (L : ℝ) ^ ((k : ℝ) / 2)) := lt_min hē₀ (div_pos hδ0 hLk2)
  have hCV : (0 : ℝ) < 2 * Real.exp 1 * (42 + 6 * 1) := by positivity
  have ha₁ : 0 ≤ max a (M₀ / (108 * Real.pi * (2 * Real.exp 1 * (42 + 6 * 1)))) :=
    le_max_of_le_left ha
  obtain ⟨CF, γw, hγw, hCF, m, T, K, hK, hLM, hoddM, h4, hthr, hkK, hmT, hlev, hside, g, z, η, r,
    B, _, hη, hr, hB, hg, hgz, hB₁, hB₂, hη1, p, v, hp, hadm, F, _, _, _, h0F, _, _, hcopy, _, as,
    es, h, Cβ, _, e, _, _, _, hh, he, _, has, hash, hes, hes1, hCβ, _, _, _, ej, _, aj, hdata,
    haj, _⟩ := exists_probeGain_stop_markedField_witness hL hL5 k
      (max a (M₀ / (108 * Real.pi * (2 * Real.exp 1 * (42 + 6 * 1))))) (2 * (decay₀ + 1))
      (min ē₀ (δ / (L : ℝ) ^ ((k : ℝ) / 2))) ε hē₁
  have hκ2 : (0 : ℝ) ≤ 2 * (decay₀ + 1) + 2 := by linarith
  have hCF' : 32 * a * Real.exp (27 * (2 * (decay₀ + 1) + 2)) ≤ CF :=
    le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (le_max_left _ _)
      (by norm_num)) (Real.exp_pos _).le) hCF
  have hthr' : fermionThreshold L (2 * Real.exp 1 * (42 + 6 * 1)) a (2 * (decay₀ + 1) + 2) ≤
      ((L ^ m : ℕ) : ℝ) :=
    (fermionThreshold_le_of_le hCV.le ha (le_max_left _ _) le_rfl).trans hthr
  have hM₀ : M₀ ≤ ((L ^ m : ℕ) : ℝ) := by
    have h1 := mul_exp_le_of_fermionThreshold_le hCV ha₁ (le_max_right _ _) hκ2 hthr
    rwa [mul_zero, Real.exp_zero, mul_one] at h1
  have hL1 : 1 < L := by omega
  have hsep := (separations_of_admittedPlacement hp (NeZero.pos L) hη1 hr
    (add_le_and_le_sub_of_admittedPlacement hr hadm)).1
  obtain ⟨ĉ, hĉ⟩ : ∃ ĉ : LatticeLink
      (Fin 3 → ZMod (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k)))) (Fin 3) → ℝ,
      ∀ l, ĉ l = e⁻¹ * (√((L ^ k : ℕ) : ℝ))⁻¹ *
        periodizedSource (fun _ ↦ L ^ k * (L * (L ^ m * chamberFlowSide L m T K k))) η
          (referenceCellForm p η v g 0) (LatticeLink.equivCubicalCell l) :=
    ⟨_, fun _ ↦ rfl⟩
  have hLk : (0 : ℝ) < ((L ^ k : ℕ) : ℝ) := by exact_mod_cast pow_pos (NeZero.pos L) k
  have hĉ0 : ĉ ≠ 0 := by
    obtain ⟨l0, hl0⟩ := hcopy 0 h0F
    intro h0
    have h1 := congrFun h0 l0
    rw [Pi.zero_apply, hĉ] at h1
    exact mul_ne_zero (mul_ne_zero (inv_ne_zero he.ne') (inv_ne_zero (Real.sqrt_pos.2 hLk).ne'))
      hl0 h1
  have hdata' : ∀ j < k, 0 ≤ depthMass L 1 K ∧ depthMass L 1 K ≤ 1 / ((L ^ j : ℕ) : ℝ) ∧
      0 < ej j ∧ ej j ≤ ē₀ ∧ ∀ _I : Set.powersetCard (Fin 3) 1,
        Complex.exp (Complex.I * ej j * ((Real.pi / ej j : ℝ) : ℂ)) ^ 2 = 1 := by
    intro j hj
    have hej := (hdata j hj).2.2.1
    have hej0 : (ej j : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hej.ne'
    refine ⟨(depthMass_pos hL1 one_pos K).le, depthMass_le_one_div_pow_of_le hL1 one_pos
      (by omega), hej, (hdata j hj).2.2.2.1.trans (min_le_left _ _), fun _ ↦ ?_⟩
    have e1 : Complex.I * (ej j : ℂ) * ((Real.pi / ej j : ℝ) : ℂ) = (Real.pi : ℂ) * Complex.I := by
      rw [mul_assoc, mul_comm (ej j : ℂ), Complex.ofReal_div, div_mul_cancel₀ _ hej0, mul_comm]
    rw [e1, Complex.exp_pi_mul_I]
    norm_num
  have hK2 : 2 ≤ chamberFlowSide L m T K k := by
    by_contra hlt
    have hle : chamberFlowSide L m T K k ≤ 1 := by omega
    have h1 : L * chamberFlowSide L m T K k ≤ L := by simpa using Nat.mul_le_mul_left L hle
    have h2 : ((L * chamberFlowSide L m T K k : ℕ) : ℝ) ≤ L := by exact_mod_cast h1
    linarith
  have hej0 := (hdata 0 (by omega)).2.2
  have hes_eq := (haj 0 (by omega)).2.2
  simp only [Nat.sub_zero] at hes_eq
  have hes0 : 0 < es := by
    rw [← hes_eq]
    exact mul_pos hej0.1 hLk2
  have hesδ : es ≤ δ := by
    rw [← hes_eq]
    calc ej 0 * (L : ℝ) ^ ((k : ℝ) / 2) ≤ δ / (L : ℝ) ^ ((k : ℝ) / 2) * (L : ℝ) ^ ((k : ℝ) / 2) :=
          mul_le_mul_of_nonneg_right (hej0.2.1.trans (min_le_right _ _)) hLk2.le
      _ = δ := div_mul_cancel₀ _ hLk2.ne'
  have hcond : 2 * ((1 - (L : ℝ)⁻¹)⁻¹ + 4 / 1) * (1328 * 𝒮 ^ 2) * es ^ (2 * ε) ≤ 1 / 2 :=
    two_mul_mul_rpow_le_half hg₁ h𝒮2 hε hes0.le (hesδ.trans_eq hδ)
  have hCβ0 : 0 < Cβ := by
    rw [hCβ]
    exact mul_pos (mul_pos (mul_pos (by norm_num) (Real.sqrt_pos.2 hh)) (by nlinarith)) hB
  have hden : 0 < 1 + √h * Cβ := by
    have := mul_nonneg (Real.sqrt_nonneg h) hCβ0.le
    linarith
  have hx0 : 0 < es ^ (3 * ε) / (1 + √h * Cβ) := div_pos (Real.rpow_pos_of_pos hes0 _) hden
  have ht' : ‖((es ^ (3 * ε) / (1 + √h * Cβ) : ℝ) : ℂ)‖ ≤ es ^ (3 * ε) / (1 + √h * Cβ) :=
    (Complex.norm_of_nonneg hx0.le).le
  have hbound := H CF 0 γw hγw hCF' m T K k hLM hoddM h4 hthr' hkK hmT hlev
    (fun _ ↦ depthMass L 1 K) ej (fun j _ ↦ Real.pi / ej j) hdata' _ rfl g z η r B hη hη1 hr hB
    hg hgz hB₁ hB₂ hsep p v 0 ĉ aj as es h Cβ (2 * r + 4) e hh he hĉ has hash hes hes1 hCβ
    le_rfl haj hside hk hM₀ hK2 1 1 one_pos le_rfl le_rfl es (fun _ ↦ Real.pi / es)
    (abs_of_pos hes0).le hcond _ ht'
  have has0 : 0 < as := by rw [← has]; exact mul_pos hη hLk
  have hCd : 0 ≤ determinantCalibConst CF 0 γw ((L ^ m : ℕ) : ℝ) :=
    determinantCalibConst_nonneg CF 0 (Nat.cast_nonneg _)
  have hc₀ : (0 : ℝ) ≤ count₀ := by unfold count₀; positivity
  have hpos := freeLogConst_pos (Cβ := Cβ) (L := (L : ℝ))
    (N := ((L * chamberFlowSide L m T K k : ℕ) : ℝ)) (ε := ε) hCd hc₀
    (Nat.cast_nonneg (L ^ m)) (by linarith : (0 : ℝ) ≤ 2 * r + 4) hh hes0 has0 hg₁ h𝒮2
  exact ⟨𝒮, h𝒮, M₀, a, ha, 2 * (decay₀ + 1), rfl, hκ, ē₀, hē₀, CF, 0, γw, rfl, hγw, hCF', m, T,
    K, hK, hLM, hoddM, h4, hthr', hkK, hmT, hlev, fun _ ↦ depthMass L 1 K, ej,
    fun j _ ↦ Real.pi / ej j, fun _ ↦ rfl, fun _ _ ↦ rfl, hdata', _, rfl, g, z, η, r, B, hη, hη1,
    hr, hB, hg, hgz, hB₁, hB₂, hsep, p, v, 0, rfl, ĉ, aj, as, es, h, Cβ, 2 * r + 4, e, hh, he, hĉ,
    has, hash, hes, hes1, hCβ, rfl, le_rfl, haj, hside, hM₀, hK2, hĉ0, 1, 1, rfl, rfl, one_pos,
    le_rfl, le_rfl, es, fun _ ↦ Real.pi / es, rfl, fun _ ↦ rfl, (abs_of_pos hes0).le, hcond, _, rfl,
    Complex.ofReal_ne_zero.2 hx0.ne', ht', hbound, hpos⟩

end AbelianGauge
