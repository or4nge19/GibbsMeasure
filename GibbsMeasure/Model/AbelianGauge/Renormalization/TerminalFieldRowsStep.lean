/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberInputDensity
public import GibbsMeasure.Model.AbelianGauge.Renormalization.LevelZeroFiniteBounds
public import GibbsMeasure.Model.AbelianGauge.Renormalization.PairTransportGauge
public import GibbsMeasure.Mathlib.Analysis.Matrix.HolderRowBounds

/-!
# The field rows at a connection of the step data

QED3.tex 31a47c5 eq:interacting-global-field-rows (l.17424–17427): the column sums of the
substitution matrices `fromCols Hᵀ (δ H)ᵀ` of the fine and pair substitutions `H_k^#(B)` and
`H̄_k^#(B)` at a connection `B` of the step data (the premises `hH`, `hHb` of the step-data
reduction of lem:terminal-common-perturbation), from the rows of `H_k`, `H̄_k` at `B` and the
Hölder rows on the short pairs (the entries `H_*` and `δ_{α,A} H_*` (short) of
eq:interacting-terminal-input l.17409–17413). The pairs with `d_X^α ≥ 1` (for `α > 0` the long
pairs `d_X ≥ 1`) are discharged as in the print (l.17401–17404): `d_X^{-α} ≤ 1` and a bounded
transport.

* `AbelianGauge.sum_norm_evalMatrix_chamberPairQuotient_le_of_short`: the statement (REDUCTION).

## References

* QED3.tex 31a47c5: l.17394–17414, l.17421–17434.
-/

@[expose] public section

noncomputable section

open Finset Matrix ChamberDirac AffineSignedPerm LatticeGauge LatticeGauge.Abelian CubicalCell
open AbelianGauge.Extraction
open scoped NNReal

namespace AbelianGauge

/-- **eq:interacting-global-field-rows at a connection of the step data, from the rows and the
short Hölder rows** (QED3.tex 31a47c5 l.17424–17431 from the entries of
eq:interacting-terminal-input l.17409–17413 and the long-pair entry l.17398–17404): REDUCTION, NOT
the source statement.
PREMISES, named first: the rows of `H_k` and of `H̄_k` at `B` (the entry `H_*`, l.17396, summed)
and, on the pairs with `d_X^α < 1` (for `α > 0` the short pairs `d_X < 1`, including the
intracluster pairs, l.17413–17414), the Hölder
rows `δ_{α,B} H_k` and `δ_{α,-B} H̄_k` (the entry `δ_{α,A} H_*` (short), l.17397), all at most
`C`. Weaker than the print, first: the premises; the constant `4 C` for `C^F`; the transport
bound `3` for the print's `e` (l.17403), under `|Im B| ≤ θ₁` and `3 |q| sc θ₁ ≤ 1` (every real `B`
with `θ₁ = 0`). Discharged: the pairs with `d_X^α ≥ 1` (`d_X^{-α} ≤ 1` and `|U_{±B}| ≤ 3`,
l.17401–17404), and the column form: the substitution matrix `fromCols Hᵀ (δ H)ᵀ` has the row
sums of `H` and `δ H` as its column sums (l.17428–17431). Conclusion: the premises `hH`, `hHb` of
`exists_chamberTerminalDensity_eq_mul_one_add_of_photon` at `B` with `C₀ = 4 C`. -/
theorem sum_norm_evalMatrix_chamberPairQuotient_le_of_short (ρ μk : ℝ) (L : ℕ) [NeZero L]
    (k N : ℕ) [NeZero N] {T : ℕ} [NeZero T] (hT : T = L ^ k * N) (sc : ℕ) (q α : ℝ)
    (B : LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℂ) {θ₁ C : ℝ} (hθ₁ : 0 ≤ θ₁)
    (hB : ∀ l, |(B l).im| ≤ θ₁) (hq : |q| * (3 * sc * θ₁) ≤ 1)
    (hH : ∀ a, ∑ j, ‖meanFieldC (n := 2) (ZMod.torusCast T) chamberGamma
      ![6, 6 * √2, 6 * √2, 6] ρ (fun x ↦ torusBlockIndex (L ^ k) N (siteCast hT x))
      ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μk (linkPhaseC q B) (chamberSitePhase L k q B)
      a j‖ ≤ C)
    (hHb : ∀ a, ∑ j, ‖barMeanFieldC (n := 2) (ZMod.torusCast T) chamberGamma
      ![6, 6 * √2, 6 * √2, 6] ρ (fun x ↦ torusBlockIndex (L ^ k) N (siteCast hT x))
      ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μk (linkPhaseC q B) (chamberSitePhase L k q B)
      a j‖ ≤ C)
    (hshort : ∀ x : HolderPair T sc × (Fin 2 ⊕ Fin 2),
      ¬ 1 ≤ (max (ZMod.torusSupDist x.1.1.1.1 x.1.1.2.1 : ℝ) 1 / (L ^ k : ℕ)) ^ α →
      ∑ j, ‖(chamberPairQuotient L k sc q α B * meanFieldC (n := 2) (ZMod.torusCast T)
        chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ (fun x ↦ torusBlockIndex (L ^ k) N (siteCast hT x))
        ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μk (linkPhaseC q B)
        (chamberSitePhase L k q B)) x j‖ ≤ C ∧
      ∑ j, ‖(chamberPairQuotient L k sc q α (-B) * barMeanFieldC (n := 2) (ZMod.torusCast T)
        chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ (fun x ↦ torusBlockIndex (L ^ k) N (siteCast hT x))
        ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μk (linkPhaseC q B)
        (chamberSitePhase L k q B)) x j‖ ≤ C) :
    (∀ j, ∑ i, ‖evalMatrix (meanFieldC (n := 2) (ZMod.torusCast T) chamberGamma
      ![6, 6 * √2, 6 * √2, 6] ρ (fun x ↦ torusBlockIndex (L ^ k) N (siteCast hT x))
      ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μk (linkPhaseC q B) (chamberSitePhase L k q B))
      (chamberPairQuotient L k sc q α B) i j‖ ≤ 4 * C) ∧
    (∀ j, ∑ i, ‖evalMatrix (barMeanFieldC (n := 2) (ZMod.torusCast T) chamberGamma
      ![6, 6 * √2, 6 * √2, 6] ρ (fun x ↦ torusBlockIndex (L ^ k) N (siteCast hT x))
      ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μk (linkPhaseC q B) (chamberSitePhase L k q B))
      (chamberPairQuotient L k sc q α (-B)) i j‖ ≤ 4 * C) := by
  have hq' : |q| * ((Fintype.card (Fin 3) : ℕ) * (sc : ℝ) * θ₁) ≤ 1 := by
    rw [Fintype.card_fin]
    exact_mod_cast hq
  have hBn : ∀ l, |((-B) l).im| ≤ θ₁ := fun l ↦ by
    rw [Pi.neg_apply, Complex.neg_im, abs_neg]
    exact hB l
  have key := Matrix.sum_norm_holderQuotient_mul_rows_le_four_mul (s := Fin 2 ⊕ Fin 2)
    (meanFieldC (n := 2) (ZMod.torusCast T) chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
      (fun x ↦ torusBlockIndex (L ^ k) N (siteCast hT x)) ((L ^ k : ℕ) : ℝ)⁻¹
      (blockPenaltyCoeff L k) μk (linkPhaseC q B) (chamberSitePhase L k q B))
    (barMeanFieldC (n := 2) (ZMod.torusCast T) chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
      (fun x ↦ torusBlockIndex (L ^ k) N (siteCast hT x)) ((L ^ k : ℕ) : ℝ)⁻¹
      (blockPenaltyCoeff L k) μk (linkPhaseC q B) (chamberSitePhase L k q B))
    (fun x : HolderPair T sc ↦ x.1.1) (fun x ↦ x.1.2)
    (fun x ↦ (max (ZMod.torusSupDist x.1.1.1 x.1.2.1 : ℝ) 1 / (L ^ k : ℕ)) ^ α)
    (fun x ↦ pairTransport q B x.1.1.1 x.1.2.1) (fun x ↦ pairTransport q (-B) x.1.1.1 x.1.2.1)
    (fun x ↦ ¬ 1 ≤ (max (ZMod.torusSupDist x.1.1.1 x.1.2.1 : ℝ) 1 / (L ^ k : ℕ)) ^ α) hH hHb
    hshort (fun x hx ↦ ⟨not_not.1 hx, norm_pairTransport_le_three hθ₁ hB x.2.2 hq',
      norm_pairTransport_le_three hθ₁ hBn x.2.2 hq'⟩)
  exact ⟨fun j ↦ AffineSignedPerm.sum_norm_evalMatrix_apply_le _
      (chamberPairQuotient L k sc q α B) key.1 key.2.1 j,
    fun j ↦ AffineSignedPerm.sum_norm_evalMatrix_apply_le _
      (chamberPairQuotient L k sc q α (-B)) key.2.2.1 key.2.2.2 j⟩

end AbelianGauge
