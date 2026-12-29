/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.AccumulatedDeterminant
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberDeterminantTerm
public import GibbsMeasure.Model.AbelianGauge.Renormalization.TerminalDensity
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberInputDensity
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberExternalTelescope
public import GibbsMeasure.Model.AbelianGauge.Renormalization.FlowLevels
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberBlockPhase
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ScaledDomain

/-!
# The free logarithm at the stop of the tuned flow

QED3.tex 31a47c5: the determinant activities accumulated along the tuned flow, `𝔓_*(X, ζ)`
(eq:interacting-P-telescope, l.17995–17999, built by the recursion eq:interacting-P-recursion,
l.17957–17962), and the free logarithm at the stop, `ℓ_0(t) = ∑_X 𝔓_*(X, t ĉ) + g_D^0(t)`
(eq:interacting-one-cell-free-log, l.18195–18198). Each is data with its explicit arguments, the
fine mass `μ` (the print's free mass `m = m̄ η`, l.15887) among them, and each has the lemma that
unfolds it.

* `AbelianGauge.chamberFlowAccumulatedDeterminant`, `chamberFlowAccumulatedDeterminant_def`
* `AbelianGauge.chamberStopFreeLog`, `chamberStopFreeLog_def`

## References

* QED3.tex 31a47c5: l.17957–17962, l.17995–17999, l.18195–18198.
-/

@[expose] public section

noncomputable section

open CubicalCochain CubicalCell AffineSignedPerm Matrix LatticeGauge LatticeGauge.Abelian
open Finset SimpleGraph EuclideanSpace

namespace AbelianGauge

open Extraction Polymer

/-- **The determinant activities accumulated along the tuned flow** `𝔓_*(X, ζ)` (QED3.tex
31a47c5 eq:interacting-P-telescope l.17995–17999, eq:interacting-P-recursion l.17957–17962):
`accumulatedDeterminant` at the levels of the chamber flow, read at level `k`. Level `j` has the
connected polymers of the torus `(ℤ/L N_j)³`, `N_j = chamberFlowSide L m T K j`, the class map
`X ↦ X.image (torusCoarse L N_j)`, the connection scale, and the chamber determinant term at the
fine mass `μ` at every level (the print's free mass `m = m̄ η`, l.15887, the mass of the fine
ratio of eq:interacting-determinant-telescope, l.17994), the charge `q j` and the seam `α_χ j`.
The statements on the flow read it at `μ = depthMass L m̄ K`.
JUNK BRANCHES, named: the two dependent conditionals give the empty polymer and the zero
connection when the side equation `N_j = L N_{j+1}` fails. Level `k` reads the class maps and
the scalings at the levels `j < k` only (`accumulatedDeterminant_succ`), and there
`j + 1 ≤ K` and `m + 2 ≤ T + (K - (j + 1))` give the side equation. That level condition is a
premise of `exists_norm_iteratedDeriv_cexp_chamberStopFreeLog_le_of_seam_flowStop` and of
`exists_chargeCeiling_ofReal_referenceFreeCoeff_eq_iteratedDeriv_chamberStopFreeLog`, so
neither statement reads a junk branch of the two conditionals. -/
def chamberFlowAccumulatedDeterminant (ρ : ℝ) (L : ℕ) [NeZero L] (m T K : ℕ) (μ : ℝ)
    (q : ℕ → ℝ) (αχ : ℕ → Set.powersetCard (Fin 3) 1 → ℝ) (k : ℕ) :
    Finset (Fin 3 → ZMod (L * chamberFlowSide L m T K k)) →
      (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k)))) (Fin 3) →
        ℂ) → ℂ :=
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
      μ (q j) (αχ j))
    k

theorem chamberFlowAccumulatedDeterminant_def (ρ : ℝ) (L : ℕ) [NeZero L] (m T K : ℕ)
    (μ : ℝ) (q : ℕ → ℝ) (αχ : ℕ → Set.powersetCard (Fin 3) 1 → ℝ) (k : ℕ) :
    chamberFlowAccumulatedDeterminant ρ L m T K μ q αχ k =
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
          μ (q j) (αχ j))
        k :=
  rfl

/-- **The free logarithm at the stop** `ℓ_0(t) = ∑_X 𝔓_*(X, t ĉ) + g_D^0(t)` (QED3.tex 31a47c5
eq:interacting-one-cell-free-log l.18195–18198) of a real link source `ĉ` on the fine torus of
level `k`: the accumulated determinant activities `chamberFlowAccumulatedDeterminant` at the
connection `t ĉ`, summed over the connected polymers of the stop torus, plus the logarithm
`g_D^0(t) = ∑_{i ≥ 1} (-1)^{i+1} tr((D_k(0)⁻¹ (D_k(t ĉ) - D_k(0)))^i)/i` of the ratio of the
coarse operators at the stop, at the coarse mass `L^k μ` of the fine mass `μ`, the charge `q k`
and the seam `α_χ k`.
JUNK BRANCHES, named: besides those of `chamberFlowAccumulatedDeterminant`, three devices of
the series. (i) The series `∑'` is `0` where it is not summable. (ii) The inverse `D_k(0)⁻¹` is
`0` where the coarse operator is not invertible; then every term of index `i ≥ 1` is `tr 0 = 0`
and the term `i = 0` is `0` by (iii), so the series is summable with sum `0`, and no summability
statement detects this branch. (iii) The code sums over ALL `i : ℕ`, the print from `i = 1`: the
term `i = 0` is `(-1)^1 tr(1)/0 = 0` by division by zero, so the value is the print's sum (the
convention of `Complex.hasSum_taylorSeries_log`; the trace series of
`Matrix.exp_tsum_trace_log_inv_mul` is indexed the same way).
THE STATED FACT on this object, at `μ = depthMass L m̄ K`:
`exists_chargeCeiling_analyticOnNhd_oneCellFreeLog_and_freeRatio_eq_exp`, stated at an inline
`ℓ₀` that is this body token for token once its five `let`s are substituted and
`chamberFlowAccumulatedDeterminant` is unfolded, and its restatement on this definition
`exists_chargeCeiling_analyticOnNhd_chamberStopFreeLog_and_freeRatio_eq_exp`: below its charge
ceiling the object is analytic on the disc `|t| < t_x^+` and the free ratio is `N_0 = e^{ℓ_0}`
there (eq:interacting-one-cell-free-log l.18195–18200). That disc is all the jets at `t = 0`
read; the identification
`exists_chargeCeiling_ofReal_referenceFreeCoeff_eq_iteratedDeriv_chamberStopFreeLog` and the free
jet `exists_norm_iteratedDeriv_cexp_chamberStopFreeLog_le_of_seam_flowStop` are statements about
those jets. Invertibility of `D_k(0)` and summability of the series are not stated as facts. -/
def chamberStopFreeLog (ρ : ℝ) (L : ℕ) [NeZero L] (m T K k : ℕ) (μ : ℝ) (q : ℕ → ℝ)
    (αχ : ℕ → Set.powersetCard (Fin 3) 1 → ℝ)
    (ĉ : LatticeLink (Fin 3 → ZMod (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k)))) (Fin 3) →
      ℝ) (t : ℂ) : ℂ :=
  (∑ X ∈ connectedPolymers (L * chamberFlowSide L m T K k),
    chamberFlowAccumulatedDeterminant ρ L m T K μ q αχ k X (fun l ↦ t * (ĉ l : ℂ))) +
    ∑' i : ℕ, (-1) ^ (i + 1) *
      (((coarseOperatorC (n := 2)
          (ZMod.torusCast (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k))))
          chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
          (fun x ↦ torusBlockIndex (L ^ k) (L * (L ^ m * chamberFlowSide L m T K k))
            (siteCast rfl x))
          ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) ((L : ℝ) ^ k * μ)
          (linkPhaseC (q k) (chamberSeamField
              (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k))) (αχ k)))
          (chamberSitePhase L k (q k) (chamberSeamField
              (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k))) (αχ k))))⁻¹ *
        ((coarseOperatorC (n := 2)
            (ZMod.torusCast (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k))))
            chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
            (fun x ↦ torusBlockIndex (L ^ k) (L * (L ^ m * chamberFlowSide L m T K k))
              (siteCast rfl x))
            ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) ((L : ℝ) ^ k * μ)
            (linkPhaseC (q k) ((fun l ↦ t * (ĉ l : ℂ)) +
                chamberSeamField (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k))) (αχ k)))
            (chamberSitePhase L k (q k) ((fun l ↦ t * (ĉ l : ℂ)) +
                chamberSeamField (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k))) (αχ k)))) -
          (coarseOperatorC (n := 2)
            (ZMod.torusCast (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k))))
            chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
            (fun x ↦ torusBlockIndex (L ^ k) (L * (L ^ m * chamberFlowSide L m T K k))
              (siteCast rfl x))
            ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) ((L : ℝ) ^ k * μ)
            (linkPhaseC (q k) (chamberSeamField
                (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k))) (αχ k)))
            (chamberSitePhase L k (q k) (chamberSeamField
                (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k))) (αχ k)))))) ^ i).trace / i

theorem chamberStopFreeLog_def (ρ : ℝ) (L : ℕ) [NeZero L] (m T K k : ℕ) (μ : ℝ)
    (q : ℕ → ℝ) (αχ : ℕ → Set.powersetCard (Fin 3) 1 → ℝ)
    (ĉ : LatticeLink (Fin 3 → ZMod (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k)))) (Fin 3) →
      ℝ) (t : ℂ) :
    chamberStopFreeLog ρ L m T K k μ q αχ ĉ t =
      (∑ X ∈ connectedPolymers (L * chamberFlowSide L m T K k),
        chamberFlowAccumulatedDeterminant ρ L m T K μ q αχ k X (fun l ↦ t * (ĉ l : ℂ))) +
        ∑' i : ℕ, (-1) ^ (i + 1) *
          (((coarseOperatorC (n := 2)
              (ZMod.torusCast (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k))))
              chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
              (fun x ↦ torusBlockIndex (L ^ k) (L * (L ^ m * chamberFlowSide L m T K k))
                (siteCast rfl x))
              ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) ((L : ℝ) ^ k * μ)
              (linkPhaseC (q k) (chamberSeamField
                  (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k))) (αχ k)))
              (chamberSitePhase L k (q k) (chamberSeamField
                  (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k))) (αχ k))))⁻¹ *
            ((coarseOperatorC (n := 2)
                (ZMod.torusCast (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k))))
                chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
                (fun x ↦ torusBlockIndex (L ^ k) (L * (L ^ m * chamberFlowSide L m T K k))
                  (siteCast rfl x))
                ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) ((L : ℝ) ^ k * μ)
                (linkPhaseC (q k) ((fun l ↦ t * (ĉ l : ℂ)) +
                    chamberSeamField (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k))) (αχ k)))
                (chamberSitePhase L k (q k) ((fun l ↦ t * (ĉ l : ℂ)) +
                    chamberSeamField (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k)))
                      (αχ k)))) -
              (coarseOperatorC (n := 2)
                (ZMod.torusCast (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k))))
                chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
                (fun x ↦ torusBlockIndex (L ^ k) (L * (L ^ m * chamberFlowSide L m T K k))
                  (siteCast rfl x))
                ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) ((L : ℝ) ^ k * μ)
                (linkPhaseC (q k) (chamberSeamField
                    (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k))) (αχ k)))
                (chamberSitePhase L k (q k) (chamberSeamField
                    (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k))) (αχ k)))))) ^ i).trace /
            i :=
  rfl

end AbelianGauge
