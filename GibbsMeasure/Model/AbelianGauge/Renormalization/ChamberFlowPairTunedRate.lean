/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberFlowPairTuned
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberLevelZeroPrintedRate

/-!
# The tuned fixed point is the restriction of the full trajectory: the theorem at every rate

thm:rgfl-terminal-zero-pair (QED3.tex 31a47c5 l.13647–13733) identifies its fixed-point sequence
with the restriction of the full trajectory (l.13700–13705) by prop:rgfl-continuation
(l.13602–13634). The identification at the tuned masses is
`exists_chargeCeiling_restrictZero_tunedFlowActivity_of_rate` (ChamberFlowPairTuned), a reduction
on the level-zero statement of lane C9-B at every rate; that statement is
`exists_chargeCeiling_chamberFlowLevelZero_printed_of_rate` (ChamberLevelZeroPrintedRate), and the
premise of the reduction is its text token for token. This file states the identification with
no premise:

* `exists_chargeCeiling_tunedFlowActivity_eq_restrictZero_of_rate`: THEOREM. The tuned
  activities are the restrictions of the pair trajectory along the tuned masses, and
  eq:rgfl-activity-bound holds in full at the tuned masses, at every rate of the window.

No carrier statement is edited; the reduction stays.

## References

* QED3.tex (31a47c5): §RGFL thm:rgfl-terminal-zero-pair (l.13647–13733), prop:rgfl-continuation
  (l.13602–13634), eq:rgfl-window-estimates (l.13552–13588).
-/

@[expose] public section

noncomputable section

open Finset ExteriorAlgebra LatticeGauge LatticeGauge.Abelian AffineSignedPerm EuclideanSpace
  Filter Topology

namespace AbelianGauge

open Extraction Polymer

section EveryRate

/-- **thm:rgfl-terminal-zero-pair: the tuned fixed point is the restriction of the full trajectory,
at EVERY decay rate: THEOREM** (QED3.tex 31a47c5 l.13700–13705, "prop:rgfl-continuation identifies
this fixed-point sequence with the restriction of the full trajectory: inductively, the identified
mass admits the next full step, whose restriction is the prescribed activity"; with
prop:rgfl-continuation l.13605–13612). No premise is the conclusion of another statement: the
level-zero premise of the reduction `exists_chargeCeiling_restrictZero_tunedFlowActivity_of_rate` is
discharged by `exists_chargeCeiling_chamberFlowLevelZero_printed_of_rate`, whose statement is that
premise token for token.

WEAKER than the print, said first: the existential frame (for each rate `κ_d` and each `ε` an
existential threshold on the exponent `m` of the cube side `L^m` and, for each `p₀`, an existential
charge ceiling `ē` asked of `e_{k_*}`: that the print's `e √h ≤ ē₁ ≤ ē₀`, l.13380, l.13415, implies
it is not shown); the printed charge hypothesis at the stop `hcharge` (l.13369–13370), the
hypotheses of prop:rgfl-scales (l.13403–13431) with `v_K ≥ 15`, `c ≥ 61 c_X K_pol`, `p₀ ≥ 1`,
`m̄ > 0` (l.13335) and the numerical hypotheses of the window estimates (odd `L ≥ 4^8`,
`2400 ≤ L^{1/8-3/400}`, the parameter choice `c_fl L^{-3/8+6/200} ≤ 1/16`, l.13377) are
hypotheses; the level-zero family is the carrier's `𝓛δE_0^det(·; 𝒜, 0) + E_0^*(μ, 0)` and the
steps `k ≥ 1` use lane C9-B's determinant theorems inside the proofs, on the cornered convention of
`chamberDeterminantTerm`. The rate is NOT a weakening: every rate of the window.

ORDER OF THE BINDERS: the fixed parameters; the rate `κ_d` (exactly the window), then `ε`, then
the threshold on `m` (eventually), then `p₀`, then the ceiling `ē`, then the data
`r, T, K, v_K, m̄, c, e` and their hypotheses; the tuned masses `m_j` and activities `E_j` are the
fixed point of the data (`tunedFlowMass`, `tunedFlowActivity` at the stop `t = k_*`).

CONCLUSION: the pair trajectory `𝓔_j` along the tuned masses `m_j` satisfies
`E_{j+1} = 𝓔_{j+1}|_{𝒞=0}` for `j + 1 ≤ k_*` and
`‖E_j‖ ≤ ‖𝓔_j‖^x ≤ (32/15) e_j^ε w_j^E ≤ 4 e_j^{1/4-6ε} ≤ w_j^E` for `j ≤ k_*`
(eq:rgfl-activity-bound in full at the tuned masses). The statement text is the conclusion of the
reduction, copied verbatim.

HYPOTHESES ON `L`: `4 ^ 8 ≤ L` and `2400 ≤ L ^ (1/8 - 3/400)` follow from the third,
`61 c_X K_pol L^{-3/8+6/200} ≤ 1/16` (the print's l.13377 at `c_fl = 61 c_X K_pol`, l.20876, with
`c_X = 54`, `K_pol = 72^{54}/36`): it gives `L^{69/200} ≥ 1464 · 72^{54}`, hence
`L^{47/400} > 72^{18}`. This implication is arithmetic and is not proved in this file. `1 - ε < α`
at the levels `≥ 1`, beside `1 - ε̄ < α < 1` with `ε̄ = 1/200` (l.20874, l.20879) and
`0 < ε ≤ 1/200` (l.13374): not decided against the print. -/
theorem exists_chargeCeiling_tunedFlowActivity_eq_restrictZero_of_rate
    {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1)
    (L : ℕ) [NeZero L] (hL : Odd L) (hL8 : 4 ^ 8 ≤ L)
    (hL2400 : 2400 ≤ (L : ℝ) ^ ((1 : ℝ) / 8 - 3 / 400)) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1)
    {κb : Type*} [Fintype κb] (bE : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L))
    (hbE : IsReflectionEigenbasis bE)
    (hLfl : 61 * (sizeConst * count₀) * (L : ℝ) ^ (-(3 / 8 : ℝ) + 6 / 200) ≤ 1 / 16)
    [∀ a b : ℕ, LinearOrder (ActivityLeg a b (Fin 2 ⊕ Fin 2))]
    [∀ a b c : ℕ, LinearOrder (FirstLeg a b (Fin 2 ⊕ Fin 2) (Fin 3 → ZMod c))]
    [∀ c : ℕ, LinearOrder ((Fin 3 → ZMod c) × (Fin 2 ⊕ Fin 2))]
    [∀ c : ℕ, LinearOrder (ChamberSite c × (Fin 2 ⊕ Fin 2))] :
    ∀ κd : ℝ, 7 * decay₀ + 7 ≤ κd → κd ≤ L * (κd - 6 * decay₀ - 4) - 1 →
      ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 200 → 1 - ε < α →
      ∀ᶠ m in atTop, ∀ p0 : ℝ, ∃ ē : ℝ, 0 < ē ∧
      ∀ (r T K : ℕ) (vK mbar c : ℝ) (e : ℕ → ℝ),
      e = (fun j ↦ Real.exp (-depthLogCharge L vK (K - j))) →
      (c + 2) * e (stopLevel L m r T K vK) ^ ε ≤ (1 - (L : ℝ) ^ (-ε / 2)) / 16 →
      15 ≤ vK → 2 ≤ r → (∀ v ≥ vK, (1 + 3 * Real.log L / (2 * v)) ^ r < L) →
      (31 * L + 16 : ℝ) < vK ^ r → depthSizeIndex L m r T vK 0 ≤ 0 →
      stopDepth L m r T vK < K → 61 * (sizeConst * count₀) ≤ c → 1 ≤ p0 → 0 < mbar →
      e (stopLevel L m r T K vK) ≤ ē →
    let t := stopLevel L m r T K vK
    let mj := tunedFlowMass t L (fun j ↦ e j ^ (3 / 4 - 8 * ε)) (fun j ↦ e j ^ (1 / 4 - 7 * ε))
      (chamberFlowMass L m T K vK ε α κd) (chamberFlowStep ρ L m T K vK ε α κd bE mbar p0)
    let Ej := tunedFlowActivity t L (fun j ↦ e j ^ (3 / 4 - 8 * ε))
      (fun j ↦ e j ^ (1 / 4 - 7 * ε)) (chamberFlowMass L m T K vK ε α κd)
      (chamberFlowStep ρ L m T K vK ε α κd bE mbar p0)
    (∀ j, j + 1 ≤ t →
      (Ej (j + 1)).1.1 = restrictZeroFamily _ _
        (chamberFlowPairActivity ρ L m T K vK ε α κd bE mbar p0 mj (j + 1)).1.1) ∧
    ∀ j ≤ t,
      ‖Ej j‖ ≤ ‖chamberFlowPairActivity ρ L m T K vK ε α κd bE mbar p0 mj j‖ ∧
      ‖chamberFlowPairActivity ρ L m T K vK ε α κd bE mbar p0 mj j‖ ≤
          32 / 15 * Real.exp (-depthLogCharge L vK (K - j)) ^ ε *
            Real.exp (-depthLogCharge L vK (K - j)) ^ (1 / 4 - 7 * ε) ∧
        32 / 15 * Real.exp (-depthLogCharge L vK (K - j)) ^ ε *
            Real.exp (-depthLogCharge L vK (K - j)) ^ (1 / 4 - 7 * ε) ≤
          4 * Real.exp (-depthLogCharge L vK (K - j)) ^ (1 / 4 - 6 * ε) ∧
        4 * Real.exp (-depthLogCharge L vK (K - j)) ^ (1 / 4 - 6 * ε) ≤
          Real.exp (-depthLogCharge L vK (K - j)) ^ (1 / 4 - 7 * ε) :=
  exists_chargeCeiling_restrictZero_tunedFlowActivity_of_rate hρ hρ1 L hL hL8 hL2400 hα0 hα1
    bE hbE hLfl
    (exists_chargeCeiling_chamberFlowLevelZero_printed_of_rate hρ hρ1 L hL hL8 hα0 hα1 bE hbE)

end EveryRate

end AbelianGauge
