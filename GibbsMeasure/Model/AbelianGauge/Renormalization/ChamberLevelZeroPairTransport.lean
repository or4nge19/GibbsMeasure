/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberStepEvaluation
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberLevelZeroStepMass

/-!
# The pair transports and the Hölder quotients of the level-zero step

QED3.tex 31a47c5 thm:rgnl-current-step at `k = 0` (l.12730–12741), proof l.12831–12832: "Finally
`ev = ev' S_L`, where `ev'` inserts the outgoing fields", where `ev` sends the old generators to
`ψ^{0,#}` (l.12761–12762) and, at level zero, `H_0 = 1` (l.10435–10438, l.10501–10502). This
file holds the connection step and the level-`0` quotients of the reblocking of
`E_0^det + E_0^*(m, 0)` into `𝓔⁺` (l.12831–12836); the evaluation itself is
`ChamberLevelZeroLegScaling`.

* `AbelianGauge.chamberPairQuotient_level_zero`: the level-`0` Hölder quotients
  `chamberPairQuotient L 0` are those of the level-zero evaluation (the weight
  `(d / L^0)^α = d^α`).
* `AbelianGauge.pairTransport_levelZero_step`: at the data of the level-zero step the transports
  of `B' = H_1^ph A' + 𝒞' + A_{χ'}` at `L^{1/2} q` are those of the background `B` at `q` on every
  pair (`pairTransport_chamberStep` at `k = 0`).

## References

* QED3.tex 31a47c5: l.12831–12832; eq:rg-connection-scaling l.10444–10454; the Hölder quotients
  l.10622–10629.
-/

@[expose] public section

noncomputable section

open Finset Matrix ExteriorAlgebra LatticeGauge LatticeGauge.Abelian AffineSignedPerm

namespace AbelianGauge

open Extraction

section LevelZeroEvaluation

variable (L : ℕ) [NeZero L]

omit [NeZero L] in
/-- **The level-zero Hölder quotients** (QED3.tex 31a47c5 l.10622–10629 at `k = 0`:
`d_X = max(|c - c'|_∞, η_0)` with `η_0 = 1`): on every torus, at every cutoff `sc`, charge `q`,
exponent `α` and connection `B`, the level-`0` quotients `chamberPairQuotient L 0 sc q α B` are
the Hölder quotients with the weight `max(d, 1)^α` and the transports of `B` at `q`, the
quotients of the level-zero evaluation of the step (`(L^0 : ℕ) = 1`). -/
theorem chamberPairQuotient_level_zero {T : ℕ} [NeZero T] (sc : ℕ) (q α : ℝ)
    (B : LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℂ) :
    chamberPairQuotient L 0 sc q α B =
      Matrix.holderQuotient (s := Fin 2 ⊕ Fin 2) (fun y : HolderPair T sc ↦ y.1.1)
        (fun y ↦ y.1.2) (fun y ↦ (max (ZMod.torusSupDist y.1.1.1 y.1.2.1 : ℝ) 1) ^ α)
        (fun y ↦ pairTransport q B y.1.1.1 y.1.2.1) := by
  unfold chamberPairQuotient
  simp only [pow_zero, Nat.cast_one, div_one]

/-- **The transports of the level-zero step on every pair** (QED3.tex 31a47c5
eq:rg-connection-scaling l.10444–10454 at `k = 0`, the data of l.12831–12832): for the background
`B = L^{1/2} H_1^ph A' + 𝒞'_L + A_χ` of the level-zero torus `(ℤ/L^0 (L N))³` (bound by `hB`),
the transports of `B' = H_1^ph A' + 𝒞' + A_{χ'}` (`χ' = L^{-1/2} α_χ`) at the charge `L^{1/2} q`
on the output torus `(ℤ/L L^0 N)³`, at the relabelled sites, are those of `B` at `q`, for every
pair of sites. No hypothesis beyond the data: `pairTransport_chamberStep` at `k = 0`. -/
theorem pairTransport_levelZero_step (N : ℕ) [NeZero N] (hT : L ^ 0 * (L * N) = L * L ^ 0 * N)
    (hT' : L * L ^ 0 * N = L ^ (0 + 1) * N) (h : L ^ 0 * (L * N) = L ^ (0 + 1) * N) (q : ℝ)
    (αχ : Set.powersetCard (Fin 3) 1 → ℝ) (A' : LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ)
    (C' : LatticeLink (Fin 3 → ZMod (L * L ^ 0 * N)) (Fin 3) → ℂ)
    (B : LatticeLink (Fin 3 → ZMod (L ^ 0 * (L * N))) (Fin 3) → ℂ)
    (hB : B = (((L : ℝ) ^ (1 / 2 : ℝ) : ℝ) : ℂ) • chamberPhotonField L (0 + 1) N h A' +
      (connectionScale L (L ^ 0) N (C', 0)).1 + chamberSeamField (L ^ 0 * (L * N)) αχ)
    (a b : Fin 3 → ZMod (L ^ 0 * (L * N))) :
    pairTransport ((L : ℝ) ^ (1 / 2 : ℝ) * q)
        (chamberPhotonField L (0 + 1) N hT' A' + C' +
          chamberSeamField (L * L ^ 0 * N) ((L : ℝ) ^ (-(1 / 2) : ℝ) • αχ))
        (siteCast hT a) (siteCast hT b) =
      pairTransport q B a b := by
  subst hB
  exact pairTransport_chamberStep L 0 N hT hT' h q αχ A' C' a b

end LevelZeroEvaluation

end AbelianGauge
