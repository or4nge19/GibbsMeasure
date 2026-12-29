/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberFlowPairContinuation

/-!
# The trajectory bounds at the stop in the form of the terminal remainder step

The terminal common perturbation (QED3.tex 31a47c5 lem:terminal-common-perturbation,
l.14899–14902) assumes `|m_k| ≤ e_*^{3/4-8ε}` and `‖𝓔_k‖_k^x ≤ e_*^{1/4-7ε}` at the stop; the
trajectory gives them by prop:rgfl-continuation (l.13602–13610) when it is controlled, "when it
exists to `k_*(R)` and `|m_j| ≤ w_j^m` throughout, including the stop" (l.13549–13550). This file
states them in the form in which the terminal step takes them: the activity norm of the pair
activity, extended by zero off its connection domain, over that domain, at the leg weights of the
level, below `e^{1/4-7ε}`, and the complex mass below `e^{3/4-8ε}`:

* `exists_chargeCeiling_activityNorm_chamberFlowPairActivity_le_of_rate`: at every level
  `1 ≤ j + 1 ≤ k_*` (the stop is `j + 1 = k_*`), every rate of the window.

No carrier statement is edited.

## References

* QED3.tex (31a47c5): §RGFL the controlled trajectory (l.13547–13550), prop:rgfl-continuation
  (l.13602–13634); §TERM lem:terminal-common-perturbation (l.14899–14902).
-/

@[expose] public section

noncomputable section

open Finset ExteriorAlgebra LatticeGauge LatticeGauge.Abelian AffineSignedPerm EuclideanSpace
  Filter Topology

namespace AbelianGauge

open Extraction Polymer

section EveryRate

/-- WEAKER than the print, said first: the existential frame (for each rate `κ_d` and each `ε`, an
existential threshold on the exponent `m` of the cube side `L^m`, and for each `p₀` one existential
charge ceiling `ē`, asked of the charge `e_{k_*}` at the stop: that the print's
`e √h ≤ ē₁ ≤ ē₀`, l.13380, l.13415, implies `e_{k_*} ≤ ē` is not shown); the hypotheses of
prop:rgfl-scales at `v_K`, `m̄ > 0` and the parameter choice `c_fl L^{-3/8+6/200} ≤ 1/16`
(l.13377) are hypotheses; the mass bound `|μ_i| ≤ w_i^m` up to and INCLUDING the stop is a
hypothesis on the mass sequence (it is the print's definition of a controlled trajectory,
l.13549–13550; the masses produced by `m_{j+1} = L(m_j + m(E_j))`, l.13528, are not defined here),
and the mass conclusion is that hypothesis read as a complex number; the domain clause of the
terminal step (the photon field at the zero external connection lies in the domain, l.14903) is
NOT given here: with the domain of this statement it says that the photon field lies in the
connection domain of the level. GENERALISATION: every mass sequence in the window.

ORDER OF THE BINDERS: the rate `κ_d` first (exactly the window), then `ε`, then the threshold on
`m` (eventually), then `p₀`, then the ceiling `ē`, then the data `r, T, K, v_K, m̄` with their
hypotheses, then the mass sequence `μ` (after the ceiling), then the level `j + 1 ≤ k_*`.

**The activity and mass bounds of the pair trajectory at the stop, in the terminal form, at EVERY
decay rate** (QED3.tex 31a47c5 l.13547–13550 and l.14899–14902 by prop:rgfl-continuation,
eq:rgfl-activity-bound l.13606–13610): for every rate `κ_d` of the window, every `0 < ε ≤ 1/200`
with `1 - ε < α`, every large `m` and every `p₀` there is a charge ceiling `ē > 0` such that, for
all `r, T, K, v_K, m̄` with the hypotheses of prop:rgfl-scales, `m̄ > 0` and `e_{k_*} ≤ ē`, every
mass sequence `μ` with `|μ_i| ≤ w_i^m` for `i ≤ k_*` and every level `1 ≤ j + 1 ≤ k_*` (the stop at
`j + 1 = k_*`), with `e = e_{j+1}`, the leg weights `h = (e^{-1/4}, e^{-1/4+ε})`, the size `d` of
the polymers of `L K'_{j+1}` cubes and the connection domain `dom = R̃_{j+1} × 𝔛_{j+1}` of the
level: `‖𝓔_{j+1}‖_{h, κ_d, d, dom} ≤ e^{1/4-7ε}` for the pair activity `𝓔_{j+1}` extended by zero
off `dom`, and `‖μ_{j+1}‖ ≤ e^{3/4-8ε}` as a complex number. Proof:
`exists_chargeCeiling_norm_chamberFlowPairActivity_le_of_rate`, the norm of `K_{j+1}^x` as the
activity norm over the domain (`chamberRealActivitySpace.activityNorm_le_ofReal_of_norm_le`,
`activityNorm_restrictFamily`, `restrictFamily_extendFamily`).

HYPOTHESES ON `L`, named: `4 ^ 8 ≤ L` and `2400 ≤ L ^ (1/8 - 3/400)`, beside the print's odd
`L ≥ 13` (l.13358) with `c_fl L^{-3/8+6/200} ≤ 1/16` and `L^{-5/8} ≤ 1/4` (l.13377–13378): they
follow from the print's condition `c_fl L^{−3/8+6/200} ≤ 1/16` (l.13377)
(`four_pow_le_and_le_rpow_of_flowParameter`). `1 - ε < α` at the levels `≥ 1`,
beside `1 - ε̄ < α < 1` with `ε̄ = 1/200` (l.20874, l.20879) and `0 < ε ≤ 1/200` (l.13374): not
decided against the print. -/
theorem exists_chargeCeiling_activityNorm_chamberFlowPairActivity_le_of_rate
    {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (L : ℕ) [NeZero L] (hL : Odd L) (hL8 : 4 ^ 8 ≤ L)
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
      ∀ (r T K : ℕ) (vK mbar : ℝ), 1 ≤ vK → 2 ≤ r →
      (∀ v ≥ vK, (1 + 3 * Real.log L / (2 * v)) ^ r < L) → (31 * L + 16 : ℝ) < vK ^ r →
      depthSizeIndex L m r T vK 0 ≤ 0 → stopDepth L m r T vK < K → 0 < mbar →
      Real.exp (-depthLogCharge L vK (K - stopLevel L m r T K vK)) ≤ ē →
      ∀ μ : ℕ → ℝ, (∀ i ≤ stopLevel L m r T K vK,
        |μ i| ≤ Real.exp (-depthLogCharge L vK (K - i)) ^ (3 / 4 - 8 * ε)) →
      ∀ j, j + 1 ≤ stopLevel L m r T K vK →
        activityNorm (fun g : ActivityLeg (L ^ (j + 1) * (L * (L ^ m *
            chamberFlowSide L m T K (j + 1)))) (L ^ (j + 1) * L ^ m) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 ↦
          activityLegWeight (Real.exp (-depthLogCharge L vK (K - (j + 1))) ^ (-1 / 4 : ℝ))
            (Real.exp (-depthLogCharge L vK (K - (j + 1))) ^ (-1 / 4 + ε)) (ofLex g).1) κd
          (size (L * chamberFlowSide L m T K (j + 1)))
          (connectionDomain (ι := Fin 3) (L ^ (j + 1))
            (L * (L ^ m * chamberFlowSide L m T K (j + 1))) (L ^ m) ((L : ℝ) * ((L ^ m : ℕ) : ℝ)) α
            (connectionThreshold (Real.exp (-depthLogCharge L vK (K - (j + 1)))) ε 1)
            (connectionThreshold (Real.exp (-depthLogCharge L vK (K - (j + 1)))) ε 2)
            (connectionThreshold (Real.exp (-depthLogCharge L vK (K - (j + 1)))) ε 3)
            (Real.exp (-depthLogCharge L vK (K - (j + 1))) ^ (-1 + 2 * ε))
            (Real.exp (-depthLogCharge L vK (K - (j + 1))) ^ (-1 + 3 * ε)))
          (extendFamily _ (chamberFlowPairActivity ρ L m T K vK ε α κd bE mbar p0 μ (j + 1)).1.1) ≤
          ENNReal.ofReal (Real.exp (-depthLogCharge L vK (K - (j + 1))) ^ (1 / 4 - 7 * ε)) ∧
        ‖((μ (j + 1) : ℝ) : ℂ)‖ ≤
          Real.exp (-depthLogCharge L vK (K - (j + 1))) ^ (3 / 4 - 8 * ε) := by
  intro κd hκd1 hκd2 ε hε hεbar hα
  filter_upwards [exists_chargeCeiling_norm_chamberFlowPairActivity_le_of_rate hρ hρ1 L hL hL8
      hL2400 hα0 hα1 bE hbE hLfl κd hκd1 hκd2 ε hε hεbar hα] with m H
  intro p0
  obtain ⟨ē, hē, H'⟩ := H p0
  refine ⟨ē, hē, fun r T K vK mbar hvK hr hscale h31 hT hK hmbar hstop μ hμ j hj ↦ ?_⟩
  have hB := H' r T K vK mbar hvK hr hscale h31 hT hK hmbar hstop μ (fun i hi ↦ hμ i hi.le)
    (j + 1) hj
  have he : 0 < Real.exp (-depthLogCharge L vK (K - (j + 1))) := Real.exp_pos _
  have hfi := chamberFlowSpace.fact_weight_pos L m T K vK ε j
  have hn := chamberRealActivitySpace.activityNorm_le_ofReal_of_norm_le he
    (chamberFlowPairActivity ρ L m T K vK ε α κd bE mbar p0 μ (j + 1))
    ((chamberFlowPairSpace.norm_succ_eq L m T K vK ε α κd j _).symm.trans_le
      (hB.1.trans (hB.2.1.trans hB.2.2)))
  refine ⟨?_, ?_⟩
  · rw [← activityNorm_restrictFamily, restrictFamily_extendFamily]
    exact hn
  · rw [Complex.norm_real, Real.norm_eq_abs]
    exact hμ (j + 1) hj

end EveryRate

end AbelianGauge
