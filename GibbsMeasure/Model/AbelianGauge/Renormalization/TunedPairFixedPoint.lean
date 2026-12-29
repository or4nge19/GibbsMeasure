/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.TunedPairControlledDatum
public import GibbsMeasure.Model.AbelianGauge.Renormalization.TunedPairUnique
public import GibbsMeasure.Model.AbelianGauge.Renormalization.TunedPairPrintedScale
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberSingleStepFlowStopRate
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberLevelZeroPrintedRate
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberFlowPairIdentification

/-!
# The tuned pair is the pair of the fixed point of the step maps on the unit ball

QED3.tex 31a47c5 defines `P_N(e)` (l.13738–13747) as the pair constructed in the proof of
thm:rgfl-terminal-zero-pair (l.13669–13708): on the closed unit subset `𝓑` with `E_0 = 0`
(l.13680) the map eq:rgfl-fixed-point-map (l.13682–13689), written "with the actual maps" `Φ_j`,
has a unique fixed point (l.13697–13698), and the pair is its initial mass with the vacuum of
eq:rgfl-backward-vacuum (l.13661–13666) at `j = 0` (l.13700–13701). The carrier's
`chamberTunedPair` (TunedPair) is that pair for the step maps `chamberFlowStep`, which are the
one-connection outputs moved to the next level where these are members of the next space, and
`0` elsewhere (label RV115-b). Label RV115-c names what the identification of the two needs:
(a) the window estimates for `chamberFlowStep`, (b) `Φ_j(m, E) ∈ K_{j+1}` on the unit ball for
`j < k_*`, (c) the scale hypotheses. This file proves (a) and (b) for `chamberFlowStep` and the
identification, in the existential frame of the one-connection estimates
(`exists_chargeCeiling_chamberFlowLevel_printed_of_lt_stopLevel_of_rate`,
`exists_chargeCeiling_chamberFlowLevelZero_printed_of_rate`, which hold the membership and the two
window lines of the one-connection outputs at every level below the stop):

* `tunedFlowVacuum_zero`, `chamberTunedFlowPair_eq_tunedFlowMass_neg_sum`: the flow pair is, by
  definition, the initial tuned mass with the backward sum of the vacuum sources at `j = 0`;
* `le_rpow_window_of_le_four_mul_rpow`: `x ≤ 4 e^{1/4-6ε}` with `(c + 2) e^ε ≤ 1/16`, `c ≥ 1`,
  gives `x ≤ e^{1/4-7ε}`;
* `exists_chargeCeiling_chamberFlowStep_window_of_rate`: (a), the size and Lipschitz lines of
  eq:rgfl-window-estimates for `chamberFlowStep` at every level below the stop;
* `exists_chargeCeiling_chamberFlowStep_eq_castSide_of_rate`: (b), at every level below the stop
  and every point of the unit ball the step map is the one-connection output, a member of the
  next space, moved to the next level: the truncation of label RV115-b is not entered there;
* `exists_chargeCeiling_chamberTunedFlowPair_fixedPoint_unique_of_rate`: the tuned trajectory
  lies in `𝓑`, has `m_{k_*} = 0`, `E_0 = 0`, solves the two recursions of eq:rgfl-fixed-point-map
  and is the only such trajectory in `𝓑`; the flow pair is its initial mass with the backward
  vacuum at `j = 0`;
* `eventually_exists_chargeCeiling_chamberTunedPair_fixedPoint`: the three together at the named
  pair `chamberTunedPair` on the top torus, for `N + log_L h ≥ 3` and `e √h` below a ceiling:
  the identification of label RV115-c;
* an example at the constants of the tuned construction (`ε = orderedEpsilon`, `α = 399/400`,
  `κ_d = 7 κ₀ + 7`, `p₀ = 9`, `r = 2`), for every odd `L` with the flow parameter condition;
* a JOINT WITNESS at those constants: `L = 3^800`, a reflection eigenbasis, the four order
  families, a block exponent, `m̄ = 1`, `N = 3` and a charge at which every hypothesis of the
  identification holds and its conclusion is read, with two levels below the stop.

WEAKER than the print, said once for the file: the threshold on the block exponent and the charge
ceiling are existential; `L` is odd with the print's `c_fl L^{-3/8+6/200} ≤ 1/16` (l.13377), which
forces `L ≥ 4^8`; `1 - ε < α`; the `‖·‖^x` size clause (l.13574) is not restated (its pair form
is in `exists_chargeCeiling_chamberFlowPairProduced_controlled_of_rate`). READING kept from the
labels RV115-b and RV133-u, not examined again here: the print's `Φ_j` is the carrier's
`chamberSingleStepActivity` at the levels `k ≥ 1` and the family
`𝓛δE_0^det(·; 𝒜, 0) + E_0^*(μ, 0)` at level zero, restricted to the next gauge domain. No carrier
statement is edited. Nothing here is a claim about a mass gap.

## References

* QED3.tex (31a47c5): the scales and eq:rgfl-scale-smallness (l.13335–13380), prop:rgfl-scales
  (l.13403–13431), eq:rgfl-window-estimates (l.13552–13588), thm:rgfl-terminal-zero-pair
  (l.13647–13733), `P_N(e)` (l.13738–13747); thm:rgnl-current-step (l.12695–12736).
-/

@[expose] public section

noncomputable section

open Finset ExteriorAlgebra LatticeGauge LatticeGauge.Abelian AffineSignedPerm EuclideanSpace
  Filter Topology

namespace AbelianGauge

open Extraction Polymer

/-- **The vacuum of eq:rgfl-backward-vacuum at level zero** (QED3.tex 31a47c5 l.13661–13666 at
`j = 0`): `ε_0^v = -∑_{i<t} L^{-3i} s_i` for the sources `s_i`. `tunedFlowVacuum` is the backward
sum by definition; this is its value at `0`, written over `Finset.range t`. -/
theorem tunedFlowVacuum_zero (t : ℕ) (L : ℝ) (source : ℕ → ℝ) :
    tunedFlowVacuum t L source 0 = -∑ i ∈ Finset.range t, ((L ^ 3)⁻¹) ^ i * source i := by
  simp only [tunedFlowVacuum, Nat.Ico_zero_eq_range, Nat.sub_zero]

/-- **From the tuned activity bound to the activity window** (QED3.tex 31a47c5
eq:rgfl-activity-bound l.13606–13608, its last inequality `4 e_j^{1/4-6ε} ≤ w_j^E`, with
`e_j^ε ≤ 1/48` from eq:rgfl-summable-charge l.13598–13600): for `e > 0`, `c ≥ 1` and
`(c + 2) e^ε ≤ 1/16`, a number `x ≤ 4 e^{1/4-6ε}` satisfies `x ≤ e^{1/4-7ε}`. -/
theorem le_rpow_window_of_le_four_mul_rpow {x e c ε : ℝ} (he : 0 < e) (hc : 1 ≤ c)
    (h16 : (c + 2) * e ^ ε ≤ 1 / 16) (h4 : x ≤ 4 * e ^ (1 / 4 - 6 * ε)) :
    x ≤ e ^ (1 / 4 - 7 * ε) := by
  have hx : 0 ≤ e ^ ε := Real.rpow_nonneg he.le ε
  have hy : 0 ≤ e ^ (1 / 4 - 7 * ε) := Real.rpow_nonneg he.le _
  have hsplit : e ^ (1 / 4 - 6 * ε) = e ^ ε * e ^ (1 / 4 - 7 * ε) := by
    rw [← Real.rpow_add he]
    congr 1
    ring
  have hx4 : 4 * e ^ ε ≤ 1 := by
    nlinarith only [h16, hx, mul_nonneg (sub_nonneg.2 hc) hx]
  calc x ≤ 4 * e ^ (1 / 4 - 6 * ε) := h4
    _ = 4 * e ^ ε * e ^ (1 / 4 - 7 * ε) := by rw [hsplit, mul_assoc]
    _ ≤ 1 * e ^ (1 / 4 - 7 * ε) := mul_le_mul_of_nonneg_right hx4 hy
    _ = e ^ (1 / 4 - 7 * ε) := one_mul _

section Pair

variable (L : ℕ) [NeZero L] (m T K : ℕ) (vK ε α κ : ℝ)
  [∀ a b : ℕ, LinearOrder (ActivityLeg a b (Fin 2 ⊕ Fin 2))]
  [∀ a b c : ℕ, LinearOrder (FirstLeg a b (Fin 2 ⊕ Fin 2) (Fin 3 → ZMod c))]
  (ρ : ℝ) {κb : Type*} [Fintype κb] (bE : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L))
  (mbar p0 : ℝ) [∀ c : ℕ, LinearOrder ((Fin 3 → ZMod c) × (Fin 2 ⊕ Fin 2))]
  [∀ c : ℕ, LinearOrder (ChamberSite c × (Fin 2 ⊕ Fin 2))] (r : ℕ)

/-- **The flow pair is the initial tuned mass with the backward vacuum at level zero** (QED3.tex
31a47c5 l.13700–13701: "Choose its initial mass and the initial vacuum given by
eq:rgfl-backward-vacuum at `j = 0`"; the definition `tunedBarePair`): for all data,
`chamberTunedFlowPair = (m_0, -∑_{i<k_*} L^{-3i} (ε_v(E_i) + δε_i⁰))` with `m_j`, `E_j` the tuned
masses and activities of the step maps `chamberFlowStep`. By definition; no hypothesis. -/
theorem chamberTunedFlowPair_eq_tunedFlowMass_neg_sum :
    chamberTunedFlowPair L m T K vK ε α κ ρ bE mbar p0 r =
      (tunedFlowMass (stopLevel L m r T K vK) L
          (fun j ↦ Real.exp (-depthLogCharge L vK (K - j)) ^ (3 / 4 - 8 * ε))
          (fun j ↦ Real.exp (-depthLogCharge L vK (K - j)) ^ (1 / 4 - 7 * ε))
          (chamberFlowMass L m T K vK ε α κ) (chamberFlowStep ρ L m T K vK ε α κ bE mbar p0) 0,
        -∑ i ∈ Finset.range (stopLevel L m r T K vK), (((L : ℝ) ^ 3)⁻¹) ^ i *
          (chamberFlowVacuum L m T K vK ε α κ i
              (tunedFlowActivity (stopLevel L m r T K vK) L
                (fun j ↦ Real.exp (-depthLogCharge L vK (K - j)) ^ (3 / 4 - 8 * ε))
                (fun j ↦ Real.exp (-depthLogCharge L vK (K - j)) ^ (1 / 4 - 7 * ε))
                (chamberFlowMass L m T K vK ε α κ)
                (chamberFlowStep ρ L m T K vK ε α κ bE mbar p0) i) +
            sliceBoxEnergy (Fin 3) L κb (L ^ m * chamberFlowSide L m T K i)
              (depthLogCharge L vK (K - i) ^ p0))) :=
  Prod.ext rfl (tunedFlowVacuum_zero _ _ _)

end Pair

/-- WEAKER than the print, said first: the existential frame of
`exists_chargeCeiling_chamberFlowLevel_printed_of_lt_stopLevel_of_rate` (for each rate `κ_d` of
the window and each `ε`, an existential threshold on the exponent `m` of the cube side `L^m`; for
each `p₀` an existential charge ceiling `ē` asked of the charge at the stop; the hypotheses of
prop:rgfl-scales at `v_K` and `m̄ > 0` are hypotheses; `L` odd with the print's parameter choice
`c_fl L^{-3/8+6/200} ≤ 1/16`, l.13377; `1 - ε < α`); the size line in the norm `‖·‖^x` (l.13574)
is not stated. The other two lines of the display are
`rpow_neg_five_eighths_le_quarter_of_thirteen_le` (with `e_{j+1} = √L e_j`) and
`abs_chamberFlowMass_sub_le_window_of_lt`. The maps are the carrier's `chamberFlowStep`; that
they are the one-connection outputs on the ball is
`exists_chargeCeiling_chamberFlowStep_eq_castSide_of_rate`.

**Label RV115-c (a): the size and Lipschitz lines of eq:rgfl-window-estimates for the step maps,
at every level below the stop, with no premise** (QED3.tex 31a47c5 l.13560–13573 for
`j < k_*(R)`, l.13555; `j = 0` with `E = Ẽ = 0`, l.13587–13588): for `(μ, E)`, `(μ', E')` in the
unit ball of a level `j < k_*`,
`‖Φ_j(μ, E)‖ ≤ w_{j+1}^E (‖E‖/(16 w_j^E) + 2 e_{j+1}^ε)` and
`‖Φ_j(μ, E) - Φ_j(μ', E')‖ ≤ w_{j+1}^E (d_E/16 + e_{j+1}^ε (d_m + d_E))`, `e_j = exp(-v̂_{K-j})`,
in the form of the premises `hΦ`, `hΦ'` of `chamberTunedFlowPair_spec`. Proof:
`chamberFlowStep_window_of_printed` at the one-connection estimates of the levels `k ≥ 1` and of
level zero, at the smaller of their two ceilings. -/
theorem exists_chargeCeiling_chamberFlowStep_window_of_rate
    {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (L : ℕ) [NeZero L] (hL : Odd L) {α : ℝ} (hα0 : 0 ≤ α)
    (hα1 : α < 1) {κb : Type*} [Fintype κb]
    (bE : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L)) (hbE : IsReflectionEigenbasis bE)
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
      (∀ j < stopLevel L m r T K vK, ∀ (μ : ℝ) (E : chamberFlowSpace L m T K vK ε α κd j),
        |μ| ≤ Real.exp (-depthLogCharge L vK (K - j)) ^ (3 / 4 - 8 * ε) →
        ‖E‖ ≤ Real.exp (-depthLogCharge L vK (K - j)) ^ (1 / 4 - 7 * ε) →
        ‖chamberFlowStep ρ L m T K vK ε α κd bE mbar p0 j μ E‖ ≤
          Real.exp (-depthLogCharge L vK (K - (j + 1))) ^ (1 / 4 - 7 * ε) *
            (‖E‖ / Real.exp (-depthLogCharge L vK (K - j)) ^ (1 / 4 - 7 * ε) / 16 +
              2 * Real.exp (-depthLogCharge L vK (K - (j + 1))) ^ ε)) ∧
      ∀ j < stopLevel L m r T K vK, ∀ (μ μ' : ℝ) (E E' : chamberFlowSpace L m T K vK ε α κd j),
        |μ| ≤ Real.exp (-depthLogCharge L vK (K - j)) ^ (3 / 4 - 8 * ε) →
        |μ'| ≤ Real.exp (-depthLogCharge L vK (K - j)) ^ (3 / 4 - 8 * ε) →
        ‖E‖ ≤ Real.exp (-depthLogCharge L vK (K - j)) ^ (1 / 4 - 7 * ε) →
        ‖E'‖ ≤ Real.exp (-depthLogCharge L vK (K - j)) ^ (1 / 4 - 7 * ε) →
        ‖chamberFlowStep ρ L m T K vK ε α κd bE mbar p0 j μ E -
            chamberFlowStep ρ L m T K vK ε α κd bE mbar p0 j μ' E'‖ ≤
          Real.exp (-depthLogCharge L vK (K - (j + 1))) ^ (1 / 4 - 7 * ε) *
            (‖E - E'‖ / Real.exp (-depthLogCharge L vK (K - j)) ^ (1 / 4 - 7 * ε) / 16 +
              Real.exp (-depthLogCharge L vK (K - (j + 1))) ^ ε *
                (|μ - μ'| / Real.exp (-depthLogCharge L vK (K - j)) ^ (3 / 4 - 8 * ε) +
                  ‖E - E'‖ / Real.exp (-depthLogCharge L vK (K - j)) ^ (1 / 4 - 7 * ε))) := by
  have hLL := four_pow_le_and_le_rpow_of_flowParameter hLfl
  have hL13 : 13 ≤ L := le_trans (by norm_num) hLL.1
  intro κd hκd1 hκd2 ε hε hεbar hα
  refine ((exists_chargeCeiling_chamberFlowLevel_printed_of_lt_stopLevel_of_rate hρ hρ1 L hL
      hLL.1 hLL.2 hα0 hα1 bE hbE hLfl κd hκd1 hκd2 ε hε hεbar hα).and
    (exists_chargeCeiling_chamberFlowLevelZero_printed_of_rate hρ hρ1 L hL hLL.1 hα0 hα1 bE hbE
      κd hκd1 hκd2 ε hε hεbar)).mono fun m hm p0 ↦ ?_
  refine (hm.1 p0).elim fun ē₀ h₀ ↦ (hm.2 p0).elim fun ē₁ h₁ ↦
    ⟨min ē₀ ē₁, lt_min h₀.1 h₁.1, fun r T K vK mbar hvK hr hscale h31 hT hK hmbar hstop ↦ ?_⟩
  have hvK0 : 0 < vK := by linarith
  have hprint := h₀.2 r T K vK mbar hvK hr hscale h31 hT hK hmbar (hstop.trans (min_le_left _ _))
  have hprint₀ := h₁.2 r T K vK mbar hvK hr hscale h31 hT hK hmbar
    (hstop.trans (min_le_right _ _))
  exact chamberFlowStep_window_of_printed ρ L m T K vK ε α κd bE mbar p0 r hprint hprint₀ hL13 hL
    hvK0 hscale h31 hT hK

/-- WEAKER than the print, said first: the frame of
`exists_chargeCeiling_chamberFlowStep_window_of_rate`. The member and its family are written as
in `chamberFlowStepSucc_eq_castSide_of_mem` and `chamberFlowStepZero_eq_castSide_of_mem` (the
text of the member is a copy, by script, of the first conjunct of the two one-connection
statements). READING kept from the labels RV115-b and RV133-u: the one-connection output
`chamberSingleStepActivity` (level zero: `𝓛δE_0^det(·; 𝒜, 0) + E_0^*(μ, 0)`), restricted to the
next gauge domain, stands for the print's `Φ_j(m, E)`.

**Label RV115-c (b): below the stop the step map on the unit ball is the one-connection output,
a member of the next space** (QED3.tex 31a47c5: `Φ_j`, l.13552–13556; "the actual maps",
l.13681; the membership `𝓔⁺ ∈ K_{k+1}`, l.12717, at level zero l.12730–12734, in one-connection
form by the restriction l.8673–8678): under the hypotheses of prop:rgfl-scales and below the
ceiling, (1) `1 ≤ k_* ≤ K` and every level `i < k_*` has non-degenerate level data; (2) at every
level `k = j + 1 < k_*`, for every `(μ, E)` with `|μ| ≤ w_k^m`, `‖E‖ ≤ w_k^E`, there is a member
`F` of the real space `K_{k+1}` at the step's output torus whose family is the restricted
one-connection output of `(μ, E)`, and `chamberFlowStep` at `(μ, E)` is `F` moved to level
`k + 1`; (3) at level zero, for every `|μ| ≤ w_0^m`, the same with the restricted level-zero
family of `μ` and a member of `K_1`. So no branch of the truncation of `chamberFlowStep` is
entered on the unit ball below the stop. Proof: the membership conjuncts of the two
one-connection statements, the identities on the ball and
`chamberFlowLevelData_of_lt_stopLevel`. -/
theorem exists_chargeCeiling_chamberFlowStep_eq_castSide_of_rate
    {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (L : ℕ) [NeZero L] (hL : Odd L) {α : ℝ} (hα0 : 0 ≤ α)
    (hα1 : α < 1) {κb : Type*} [Fintype κb]
    (bE : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L)) (hbE : IsReflectionEigenbasis bE)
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
      1 ≤ stopLevel L m r T K vK ∧ stopLevel L m r T K vK ≤ K ∧
      (∀ i < stopLevel L m r T K vK, 1 < L ∧ 0 < depthLogCharge L vK (K - i) ∧ i + 1 ≤ K ∧
        m + 2 ≤ T + (K - (i + 1))) ∧
      (∀ j, j + 1 < stopLevel L m r T K vK →
      ∀ h : 1 < L ∧ 0 < depthLogCharge L vK (K - (j + 1)) ∧ j + 1 + 1 ≤ K ∧
        m + 2 ≤ T + (K - (j + 1 + 1)),
    haveI hp : Fact (0 < depthLogCharge L vK (K - (j + 1)) ^ p0) := ⟨Real.rpow_pos_of_pos h.2.1 _⟩
    haveI he : 0 < Real.exp (-depthLogCharge L vK (K - (j + 1))) := Real.exp_pos _
    haveI hw : 0 < reconstructionRowConstant L (1 - (L : ℝ)⁻¹) *
        Real.exp (-depthLogCharge L vK (K - (j + 1))) ^ (-1 / 4 : ℝ) / 4 :=
      div_pos (mul_pos (reconstructionRowConstant_pos L (sub_pos.2 (inv_lt_one_of_one_lt₀
        (by exact_mod_cast h.1)))) (Real.rpow_pos_of_pos he _)) four_pos
    haveI hw₁ : 0 < Real.exp (-depthLogCharge L vK (K - (j + 1))) ^ (-1 / 4 : ℝ) / 4 :=
      div_pos (Real.rpow_pos_of_pos he _) four_pos
    haveI hw₂ : 0 < Real.exp (-depthLogCharge L vK (K - (j + 1))) ^ (-1 / 4 + ε) / 4 :=
      div_pos (Real.rpow_pos_of_pos he _) four_pos
    haveI hl : Fact (∀ g, 0 < legWeight (N := L ^ (j + 1) * (L * (L ^ m *
        chamberFlowSide L m T K (j + 1)))) (sc := L ^ (j + 1) * L ^ m) (s := Fin 2 ⊕ Fin 2)
        (B₁ := Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m T K (j + 1))))
        (reconstructionRowConstant L (1 - (L : ℝ)⁻¹) *
          Real.exp (-depthLogCharge L vK (K - (j + 1))) ^ (-1 / 4 : ℝ) / 4)
        (Real.exp (-depthLogCharge L vK (K - (j + 1))) ^ (-1 / 4 : ℝ) / 4)
        (Real.exp (-depthLogCharge L vK (K - (j + 1))) ^ (-1 / 4 + ε) / 4) g) :=
      ⟨legWeight_pos hw hw₁ hw₂⟩
    haveI hl' : Fact (∀ g, 0 < Sum.elim (fun _ ↦ (1 : ℝ)) (legWeight
        (N := L ^ (j + 1) * (L * (L ^ m * chamberFlowSide L m T K (j + 1))))
        (sc := L ^ (j + 1) * L ^ m) (s := Fin 2 ⊕ Fin 2)
        (B₁ := Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m T K (j + 1))))
        (reconstructionRowConstant L (1 - (L : ℝ)⁻¹) *
          Real.exp (-depthLogCharge L vK (K - (j + 1))) ^ (-1 / 4 : ℝ) / 4)
        (Real.exp (-depthLogCharge L vK (K - (j + 1))) ^ (-1 / 4 : ℝ) / 4)
        (Real.exp (-depthLogCharge L vK (K - (j + 1))) ^ (-1 / 4 + ε) / 4))
        (ofLex g : (((Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m T K (j + 1)))) ×
          (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2) ⊕ _)) :=
      ⟨fun g ↦ by
        rcases ofLex g with _ | b
        · exact one_pos
        · exact legWeight_pos hw hw₁ hw₂ b⟩
    haveI hd : DecidablePred fun S : Finset (ActivityLeg (L ^ (j + 1) * (L * (L ^ m *
        chamberFlowSide L m T K (j + 1)))) (L ^ (j + 1) * L ^ m) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2) ↦
        S.card = 2 ∧ ∀ g ∈ S, (ofLex g).1.isRight = false :=
      fun _ ↦ @instDecidableAnd _ _ inferInstance Finset.decidableDforallFinset
    haveI hf : Fact (∀ g : ActivityLeg (L * L ^ (j + 1) * (L ^ m * chamberFlowSide L m T K (j + 1)))
        (L * L ^ (j + 1) * L ^ m) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2,
        0 < (activityLegWeight (((L : ℝ) ^ (1 / 2 : ℝ) *
          Real.exp (-depthLogCharge L vK (K - (j + 1)))) ^ (-1 / 4 : ℝ))
          (((L : ℝ) ^ (1 / 2 : ℝ) * Real.exp (-depthLogCharge L vK (K - (j + 1)))) ^
            (-1 / 4 + ε)) (ofLex g).1).toNNReal) :=
      fact_activityLegWeight_pos (mul_pos (Real.rpow_pos_of_pos
        (Nat.cast_pos.2 (NeZero.pos L)) _) he)
    haveI hf' := chamberFlowSpace.fact_weight_pos L m T K vK ε (j + 1)
        ∀ (μ : ℝ) (E : chamberFlowSpace L m T K vK ε α κd (j + 1)),
          |μ| ≤ Real.exp (-depthLogCharge L vK (K - (j + 1))) ^ (3 / 4 - 8 * ε) →
          ‖E‖ ≤ Real.exp (-depthLogCharge L vK (K - (j + 1))) ^ (1 / 4 - 7 * ε) →
          ∃ F : chamberRealSingleActivitySpace (L * L ^ (j + 1))
            (L ^ m * chamberFlowSide L m T K (j + 1)) (L ^ m) (chamberFlowSide L m T K (j + 1))
            ((L : ℝ) ^ (1 / 2 : ℝ) * Real.exp (-depthLogCharge L vK (K - (j + 1)))) ε α κd
            ((L : ℝ) * ((L ^ m : ℕ) : ℝ)),
            F.1.1 = restrictFamily (gaugeDomain (ι := Fin 3) (L * L ^ (j + 1))
              (L ^ m * chamberFlowSide L m T K (j + 1)) (L ^ m) ((L : ℝ) * ((L ^ m : ℕ) : ℝ)) α
              (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) *
                Real.exp (-depthLogCharge L vK (K - (j + 1)))) ε 1)
              (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) *
                Real.exp (-depthLogCharge L vK (K - (j + 1)))) ε 2)
              (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) *
                Real.exp (-depthLogCharge L vK (K - (j + 1)))) ε 3))
              (chamberSingleStepActivity ρ L α bE (L ^ m) (j + 1) (chamberFlowSide L m T K (j + 1))
                (depthMass L mbar K) (Real.exp (-depthLogCharge L vK (K - (j + 1)))) ε
                (fun _ ↦ Real.pi / Real.exp (-depthLogCharge L vK (K - (j + 1))))
                (depthLogCharge L vK (K - (j + 1)) ^ p0) μ E.1.1) ∧
            chamberFlowStep ρ L m T K vK ε α κd bE mbar p0 (j + 1) μ E =
      chamberRealSingleActivitySpace.castSide (pow_succ' L (j + 1)).symm
        (by rw [chamberFlowSide_eq_mul_succ h.2.2.1 h.2.2.2]; ring)
        (chamberFlowSide_eq_mul_succ h.2.2.1 h.2.2.2)
        (by
          have hs : K - (j + 1) = K - (j + 1 + 1) + 1 := by omega
          rw [hs, ← exp_neg_depthLogCharge_succ_mul_sqrt (NeZero.pos L) (K - (j + 1 + 1)),
            Real.sqrt_eq_rpow, mul_comm])
        F) ∧
      (∀ h : 1 < L ∧ 0 < depthLogCharge L vK K ∧ 0 + 1 ≤ K ∧
        m + 2 ≤ T + (K - (0 + 1)),
    haveI hp : Fact (0 < depthLogCharge L vK K ^ p0) := ⟨Real.rpow_pos_of_pos h.2.1 _⟩
    haveI he : 0 < Real.exp (-depthLogCharge L vK K) := Real.exp_pos _
    haveI hw₁ : 0 < Real.exp (-depthLogCharge L vK K) ^ (-1 / 4 : ℝ) / 4 :=
      div_pos (Real.rpow_pos_of_pos he _) four_pos
    haveI hw₂ : 0 < Real.exp (-depthLogCharge L vK K) ^ (-1 / 4 + ε) / 4 :=
      div_pos (Real.rpow_pos_of_pos he _) four_pos
    haveI hl : Fact (∀ g : ActivityLeg (L ^ 0 * (L * (L ^ m * chamberFlowSide L m T K 0)))
        (L ^ 0 * L ^ m) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2,
        0 < activityLegWeight (Real.exp (-depthLogCharge L vK K) ^ (-1 / 4 : ℝ) / 4)
          (Real.exp (-depthLogCharge L vK K) ^ (-1 / 4 + ε) / 4) (ofLex g).1) :=
      ⟨fun _ ↦ activityLegWeight_pos hw₁ hw₂ _⟩
    haveI hl' : Fact (∀ g, 0 < Sum.elim (fun _ ↦ Real.sqrt 48)
        (fun g : ActivityLeg (L ^ 0 * (L * (L ^ m * chamberFlowSide L m T K 0)))
          (L ^ 0 * L ^ m) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 ↦
          activityLegWeight (Real.exp (-depthLogCharge L vK K) ^ (-1 / 4 : ℝ) / 4)
            (Real.exp (-depthLogCharge L vK K) ^ (-1 / 4 + ε) / 4) (ofLex g).1)
        (ofLex g : ((ChamberSite (L ^ 0 * (L * (L ^ m * chamberFlowSide L m T K 0))) ×
          (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2) ⊕ _)) :=
      ⟨fun g ↦ by
        rcases ofLex g with _ | b
        · exact Real.sqrt_pos.2 (by norm_num)
        · exact activityLegWeight_pos hw₁ hw₂ _⟩
    haveI hf : Fact (∀ g : ActivityLeg (L * L ^ 0 * (L ^ m * chamberFlowSide L m T K 0))
        (L * L ^ 0 * L ^ m) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2,
        0 < (activityLegWeight (((L : ℝ) ^ (1 / 2 : ℝ) *
          Real.exp (-depthLogCharge L vK K)) ^ (-1 / 4 : ℝ))
          (((L : ℝ) ^ (1 / 2 : ℝ) * Real.exp (-depthLogCharge L vK K)) ^
            (-1 / 4 + ε)) (ofLex g).1).toNNReal) :=
      fact_activityLegWeight_pos (mul_pos (Real.rpow_pos_of_pos
        (Nat.cast_pos.2 (NeZero.pos L)) _) he)
    haveI hf' := chamberFlowSpace.fact_weight_pos L m T K vK ε 0
        ∀ (μ : ℝ) (E : chamberFlowSpace L m T K vK ε α κd 0),
          |μ| ≤ Real.exp (-depthLogCharge L vK K) ^ (3 / 4 - 8 * ε) →
          ∃ F : chamberRealSingleActivitySpace (L * L ^ 0)
            (L ^ m * chamberFlowSide L m T K 0) (L ^ m) (chamberFlowSide L m T K 0)
            ((L : ℝ) ^ (1 / 2 : ℝ) * Real.exp (-depthLogCharge L vK K)) ε α κd
            ((L : ℝ) * ((L ^ m : ℕ) : ℝ)),
            F.1.1 = restrictFamily (gaugeDomain (ι := Fin 3) (L * L ^ 0)
              (L ^ m * chamberFlowSide L m T K 0) (L ^ m) ((L : ℝ) * ((L ^ m : ℕ) : ℝ)) α
              (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * Real.exp (-depthLogCharge L vK K)) ε 1)
              (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * Real.exp (-depthLogCharge L vK K)) ε 2)
              (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * Real.exp (-depthLogCharge L vK K)) ε 3))
              (fun Y A ↦ reblockFamily (connectedPolymers (L * chamberFlowSide L m T K 0))
                  (fun X ↦ X.image (torusCoarse L (chamberFlowSide L m T K 0)))
                  (chamberLegScaling (show L ^ 0 * (L * (L ^ m * chamberFlowSide L m T K 0)) =
                      L * L ^ 0 * (L ^ m * chamberFlowSide L m T K 0) by ring)
                    (show L ^ 0 * L ^ m ≤ L * L ^ 0 * L ^ m by
                      rw [mul_assoc]; exact Nat.le_mul_of_pos_left _ (NeZero.pos L)) (L : ℝ) α)
                  (connectionScale L (L ^ 0) (L ^ m * chamberFlowSide L m T K 0))
                  (fun X ζ ↦ algebraMap ℂ (ExteriorAlgebra ℂ (ActivityLeg (L ^ 0 * (L * (L ^ m *
                    chamberFlowSide L m T K 0))) (L ^ 0 * L ^ m) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 → ℂ))
                    (determinantShift (chamberDeterminantTerm ρ L (L ^ m)
                      (chamberFlowSide L m T K 0) 0 (depthMass L mbar K)
                      (Real.exp (-depthLogCharge L vK K))
                      (fun _ ↦ Real.pi / Real.exp (-depthLogCharge L vK K))) X ζ)) Y (A, 0) +
                levelZeroSingleScaledCorrection chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
                  (ZMod.torusCast (L ^ 0 * (L * (L ^ m * chamberFlowSide L m T K 0))))
                  (fun x ↦ torusCoarse L (L ^ m * chamberFlowSide L m T K 0)
                    (torusCoarse (L ^ 0) (L * (L ^ m * chamberFlowSide L m T K 0)) x)) L
                  (depthMass L mbar K) chamberGammaFive (L : ℝ)⁻¹
                  (nestedPhaseMap (ZMod.torusCast (L ^ 0 * (L * (L ^ m *
                    chamberFlowSide L m T K 0)))) L 1 ZMod.torusLift)
                  (Real.exp (-depthLogCharge L vK K)) α
                  (fun _ ↦ Real.pi / Real.exp (-depthLogCharge L vK K)) (μ : ℂ)
                  (connectedPolymers (L * chamberFlowSide L m T K 0)) bE
                  (depthLogCharge L vK K ^ p0)
                  (fun g : ActivityLeg (L ^ 0 * (L * (L ^ m * chamberFlowSide L m T K 0)))
                      (L ^ 0 * L ^ m) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 ↦
                    activityLegWeight (Real.exp (-depthLogCharge L vK K) ^ (-1 / 4 : ℝ) / 4)
                      (Real.exp (-depthLogCharge L vK K) ^ (-1 / 4 + ε) / 4) (ofLex g).1)
                  (connectedPolymers (L * chamberFlowSide L m T K 0))
                  (connectedPolymers (L * chamberFlowSide L m T K 0))
                  (connectedPolymers (L * chamberFlowSide L m T K 0)) Y A) ∧
            chamberFlowStep ρ L m T K vK ε α κd bE mbar p0 0 μ E =
      chamberRealSingleActivitySpace.castSide (by ring)
        (by rw [chamberFlowSide_eq_mul_succ h.2.2.1 h.2.2.2]; ring)
        (chamberFlowSide_eq_mul_succ h.2.2.1 h.2.2.2)
        (by
          have hs : K = K - (0 + 1) + 1 := by omega
          rw [show depthLogCharge L vK K = depthLogCharge L vK (K - (0 + 1) + 1) by rw [← hs],
            ← exp_neg_depthLogCharge_succ_mul_sqrt (NeZero.pos L) (K - (0 + 1)),
            Real.sqrt_eq_rpow, mul_comm])
        F) := by
  have hLL := four_pow_le_and_le_rpow_of_flowParameter hLfl
  have hL13 : 13 ≤ L := le_trans (by norm_num) hLL.1
  intro κd hκd1 hκd2 ε hε hεbar hα
  refine ((exists_chargeCeiling_chamberFlowLevel_printed_of_lt_stopLevel_of_rate hρ hρ1 L hL
      hLL.1 hLL.2 hα0 hα1 bE hbE hLfl κd hκd1 hκd2 ε hε hεbar hα).and
    (exists_chargeCeiling_chamberFlowLevelZero_printed_of_rate hρ hρ1 L hL hLL.1 hα0 hα1 bE hbE
      κd hκd1 hκd2 ε hε hεbar)).mono fun m hm p0 ↦ ?_
  refine (hm.1 p0).elim fun ē₀ h₀ ↦ (hm.2 p0).elim fun ē₁ h₁ ↦
    ⟨min ē₀ ē₁, lt_min h₀.1 h₁.1, fun r T K vK mbar hvK hr hscale h31 hT hK hmbar hstop ↦ ?_⟩
  have hvK0 : 0 < vK := by linarith
  have hprint := h₀.2 r T K vK mbar hvK hr hscale h31 hT hK hmbar (hstop.trans (min_le_left _ _))
  have hprint₀ := h₁.2 r T K vK mbar hvK hr hscale h31 hT hK hmbar
    (hstop.trans (min_le_right _ _))
  have hdata := chamberFlowSide_data_of_stopDepth_lt hL13 hL hvK0 hscale h31 hT hK
  refine ⟨hdata.1, hdata.2.1,
    fun i hi ↦ chamberFlowLevelData_of_lt_stopLevel hL13 hL hvK0 hscale h31 hT hK hi,
    fun j hj h μ E hμ hE ↦ ?_, fun h μ E hμ ↦ ?_⟩
  · exact ((hprint j hj h).1 μ E hμ hE).elim fun F hF ↦ ⟨F, hF,
      (chamberFlowStep_succ ρ L m T K vK ε α κd bE mbar p0 j μ E).trans
        (chamberFlowStepSucc_eq_castSide_of_mem ρ L m T K vK ε α κd bE mbar p0 j μ E h F hF hμ
          hE)⟩
  · exact ((hprint₀ h).1 μ hμ).elim fun F hF ↦ ⟨F, hF,
      (chamberFlowStep_zero ρ L m T K vK ε α κd bE mbar p0 μ E).trans
        (chamberFlowStepZero_eq_castSide_of_mem ρ L m T K vK ε α κd bE mbar p0 μ h F hF hμ)⟩

/-- WEAKER than the print, said first: the frame of
`exists_chargeCeiling_chamberFlowStep_window_of_rate` with, in addition, `c ≥ c_fl = 61 c_X K_pol`
and the charge condition `(c + 2) e_{k_*}^ε ≤ (1 - L^{-ε/2})/16` at the stop (the fourth line of
eq:rgfl-scale-smallness, l.13369–13370) as hypotheses. The maps of the recursion are written
`chamberFlowStep`; on the unit ball below the stop they are the one-connection outputs
(`exists_chargeCeiling_chamberFlowStep_eq_castSide_of_rate`), and every point `(m_j, E_j)`,
`j < k_*`, of a trajectory in `𝓑` is a point of that ball. The extractions are real parts.

**The tuned trajectory is the unique fixed point of eq:rgfl-fixed-point-map in the closed unit
subset `𝓑`, and the flow pair is its pair** (QED3.tex 31a47c5, proof of
thm:rgfl-terminal-zero-pair, l.13669–13701; eq:rgfl-backward-vacuum l.13661–13666 at `j = 0`):
with `t = k_*` and `m_j`, `E_j` the tuned masses and activities,
(i) `chamberTunedFlowPair = (m_0, -∑_{i<t} L^{-3i} (ε_v(E_i) + δε_i⁰))`;
(ii) `m_t = 0` and `E_0 = 0`;
(iii) `|m_j| ≤ w_j^m/8`, `‖E_j‖ ≤ 4 e_j^{1/4-6ε}` and `‖E_j‖ ≤ w_j^E` for `j ≤ t` (so the
trajectory lies in `𝓑`);
(iv) `m_j = L⁻¹ m_{j+1} - m(E_j)` and `E_{j+1} = Φ_j(m_j, E_j)` for `j < t`;
(v) every `(m', E')` with `|m'_j| ≤ w_j^m`, `‖E'_j‖ ≤ w_j^E` for `j ≤ t`, `m'_t = 0`,
`E'_0 = 0` and the two recursions of (iv) is `(m_j, E_j)` at every `j ≤ t`.
Proof: (i) `chamberTunedFlowPair_eq_tunedFlowMass_neg_sum`; (ii)–(iv) `tunedFlow_spec_rpow` with
the window lines of `chamberFlowStep_window_of_printed` and the extraction line
`abs_chamberFlowMass_sub_le_window_of_lt`; (v) `chamberTunedFlowPair_unique_of_printed`, its two
premises by the one-connection statements. -/
theorem exists_chargeCeiling_chamberTunedFlowPair_fixedPoint_unique_of_rate
    {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (L : ℕ) [NeZero L] (hL : Odd L) {α : ℝ} (hα0 : 0 ≤ α)
    (hα1 : α < 1) {κb : Type*} [Fintype κb]
    (bE : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L)) (hbE : IsReflectionEigenbasis bE)
    (hLfl : 61 * (sizeConst * count₀) * (L : ℝ) ^ (-(3 / 8 : ℝ) + 6 / 200) ≤ 1 / 16)
    [∀ a b : ℕ, LinearOrder (ActivityLeg a b (Fin 2 ⊕ Fin 2))]
    [∀ a b c : ℕ, LinearOrder (FirstLeg a b (Fin 2 ⊕ Fin 2) (Fin 3 → ZMod c))]
    [∀ c : ℕ, LinearOrder ((Fin 3 → ZMod c) × (Fin 2 ⊕ Fin 2))]
    [∀ c : ℕ, LinearOrder (ChamberSite c × (Fin 2 ⊕ Fin 2))] :
    ∀ κd : ℝ, 7 * decay₀ + 7 ≤ κd → κd ≤ L * (κd - 6 * decay₀ - 4) - 1 →
      ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 200 → 1 - ε < α →
      ∀ᶠ m in atTop, ∀ p0 : ℝ, ∃ ē : ℝ, 0 < ē ∧
      ∀ (r T K : ℕ) (vK mbar c : ℝ), 1 ≤ vK → 2 ≤ r →
      (∀ v ≥ vK, (1 + 3 * Real.log L / (2 * v)) ^ r < L) → (31 * L + 16 : ℝ) < vK ^ r →
      depthSizeIndex L m r T vK 0 ≤ 0 → stopDepth L m r T vK < K → 0 < mbar →
      Real.exp (-depthLogCharge L vK (K - stopLevel L m r T K vK)) ≤ ē →
      61 * (sizeConst * count₀) ≤ c →
      (c + 2) * Real.exp (-depthLogCharge L vK (K - stopLevel L m r T K vK)) ^ ε ≤
        (1 - (L : ℝ) ^ (-ε / 2)) / 16 →
    let t := stopLevel L m r T K vK
    let mj := tunedFlowMass t L (fun j ↦ Real.exp (-depthLogCharge L vK (K - j)) ^ (3 / 4 - 8 * ε))
      (fun j ↦ Real.exp (-depthLogCharge L vK (K - j)) ^ (1 / 4 - 7 * ε))
      (chamberFlowMass L m T K vK ε α κd) (chamberFlowStep ρ L m T K vK ε α κd bE mbar p0)
    let Ej := tunedFlowActivity t L
      (fun j ↦ Real.exp (-depthLogCharge L vK (K - j)) ^ (3 / 4 - 8 * ε))
      (fun j ↦ Real.exp (-depthLogCharge L vK (K - j)) ^ (1 / 4 - 7 * ε))
      (chamberFlowMass L m T K vK ε α κd) (chamberFlowStep ρ L m T K vK ε α κd bE mbar p0)
    chamberTunedFlowPair L m T K vK ε α κd ρ bE mbar p0 r =
        (mj 0, -∑ i ∈ Finset.range t, (((L : ℝ) ^ 3)⁻¹) ^ i *
          (chamberFlowVacuum L m T K vK ε α κd i (Ej i) +
            sliceBoxEnergy (Fin 3) L κb (L ^ m * chamberFlowSide L m T K i)
              (depthLogCharge L vK (K - i) ^ p0))) ∧
      mj t = 0 ∧ Ej 0 = 0 ∧
      (∀ j ≤ t, |mj j| ≤ 1 / 8 * Real.exp (-depthLogCharge L vK (K - j)) ^ (3 / 4 - 8 * ε) ∧
        ‖Ej j‖ ≤ 4 * Real.exp (-depthLogCharge L vK (K - j)) ^ (1 / 4 - 6 * ε) ∧
        ‖Ej j‖ ≤ Real.exp (-depthLogCharge L vK (K - j)) ^ (1 / 4 - 7 * ε)) ∧
      (∀ j < t, mj j = (L : ℝ)⁻¹ * mj (j + 1) - chamberFlowMass L m T K vK ε α κd j (Ej j) ∧
        Ej (j + 1) = chamberFlowStep ρ L m T K vK ε α κd bE mbar p0 j (mj j) (Ej j)) ∧
      ∀ (m' : ℕ → ℝ) (E' : ∀ j, chamberFlowSpace L m T K vK ε α κd j),
        (∀ j ≤ t, |m' j| ≤ Real.exp (-depthLogCharge L vK (K - j)) ^ (3 / 4 - 8 * ε)) →
        (∀ j ≤ t, ‖E' j‖ ≤ Real.exp (-depthLogCharge L vK (K - j)) ^ (1 / 4 - 7 * ε)) →
        m' t = 0 → E' 0 = 0 →
        (∀ j < t, m' j = (L : ℝ)⁻¹ * m' (j + 1) - chamberFlowMass L m T K vK ε α κd j (E' j) ∧
          E' (j + 1) = chamberFlowStep ρ L m T K vK ε α κd bE mbar p0 j (m' j) (E' j)) →
        ∀ j ≤ t, m' j = mj j ∧ E' j = Ej j := by
  have hLL := four_pow_le_and_le_rpow_of_flowParameter hLfl
  have hL13 : 13 ≤ L := le_trans (by norm_num) hLL.1
  have hL58 : (L : ℝ) ^ (-5 / 8 : ℝ) ≤ 1 / 4 := rpow_neg_five_eighths_le_quarter_of_thirteen_le hL13
  have hL1 : (1 : ℝ) < L := by exact_mod_cast (show 1 < L by omega)
  intro κd hκd1 hκd2 ε hε hεbar hα
  have hκd : decay₀ ≤ κd := by linarith [decay₀_nonneg, hκd1]
  refine ((exists_chargeCeiling_chamberFlowLevel_printed_of_lt_stopLevel_of_rate hρ hρ1 L hL
      hLL.1 hLL.2 hα0 hα1 bE hbE hLfl κd hκd1 hκd2 ε hε hεbar hα).and
    (exists_chargeCeiling_chamberFlowLevelZero_printed_of_rate hρ hρ1 L hL hLL.1 hα0 hα1 bE hbE
      κd hκd1 hκd2 ε hε hεbar)).mono fun m hm p0 ↦ ?_
  refine (hm.1 p0).elim fun ē₀ h₀ ↦ (hm.2 p0).elim fun ē₁ h₁ ↦
    ⟨min ē₀ ē₁, lt_min h₀.1 h₁.1, fun r T K vK mbar c hvK hr hscale h31 hT hK hmbar hstop hc
      hcharge ↦ ?_⟩
  have hvK0 : 0 < vK := by linarith
  have hprint := h₀.2 r T K vK mbar hvK hr hscale h31 hT hK hmbar (hstop.trans (min_le_left _ _))
  have hprint₀ := h₁.2 r T K vK mbar hvK hr hscale h31 hT hK hmbar
    (hstop.trans (min_le_right _ _))
  have hdata := chamberFlowSide_data_of_stopDepth_lt hL13 hL hvK0 hscale h31 hT hK
  have hW := chamberFlowStep_window_of_printed ρ L m T K vK ε α κd bE mbar p0 r hprint hprint₀
    hL13 hL hvK0 hscale h31 hT hK
  have hmE := abs_chamberFlowMass_sub_le_window_of_lt L m T K vK ε α κd hL
    (fun j _ hj ↦ (hdata.2.2.2 j hj.le).2) hκd hc
  have hc1 : 1 ≤ c := by linarith [one_le_sizeConst_mul_count₀]
  have hrun : ∀ j < stopLevel L m r T K vK, Real.exp (-depthLogCharge L vK (K - (j + 1))) =
      Real.sqrt L * Real.exp (-depthLogCharge L vK (K - j)) := fun j hj ↦ by
    have hs : K - j = K - (j + 1) + 1 := by omega
    rw [hs, ← exp_neg_depthLogCharge_succ_mul_sqrt (NeZero.pos L) (K - (j + 1)), mul_comm]
  have hmE0 : ∀ j < stopLevel L m r T K vK, chamberFlowMass L m T K vK ε α κd j 0 = 0 := by
    intro j _
    cases j with
    | zero => rfl
    | succ j =>
      exact (congrArg Complex.re (chamberMassExtraction_zero _ _)).trans Complex.zero_re
  have hspec := tunedFlow_spec_rpow (e := fun j ↦ Real.exp (-depthLogCharge L vK (K - j)))
    (chamberFlowMass L m T K vK ε α κd) (chamberFlowStep ρ L m T K vK ε α κd bE mbar p0)
    hL1 hL58 hc1 hε (fun j _ ↦ Real.exp_pos _) hrun hcharge hmE0 hmE hW.1 hW.2
  intro t mj Ej
  refine ⟨chamberTunedFlowPair_eq_tunedFlowMass_neg_sum L m T K vK ε α κd ρ bE mbar p0 r,
    hspec.1, hspec.2.1, fun j hj ↦ ?_, hspec.2.2.1,
    fun m' E' hm'b hE'b hm't hE'0 htraj ↦ ?_⟩
  · exact ⟨(hspec.2.2.2 j hj).1, (hspec.2.2.2 j hj).2.1,
      le_rpow_window_of_le_four_mul_rpow (e := Real.exp (-depthLogCharge L vK (K - j)))
        (Real.exp_pos _) hc1 (hspec.2.2.2 j hj).2.2 (hspec.2.2.2 j hj).2.1⟩
  · exact (chamberTunedFlowPair_unique_of_printed ρ L m T K vK ε α κd bE mbar p0 r hprint
      hprint₀ hcharge hL13 hL hvK0 hscale h31 hT hK hL58 hc hε hκd hm'b hE'b hm't hE'0 htraj).2

/-- WEAKER than the print, said first: the threshold on the block exponent `m` (`M = L^m`) and
the ceiling `ē` are existential: `ē` is the ceiling of
`exists_chargeCeiling_scaleSmallness_of_three_le` at `c = c_fl` under the least of the three
ceilings of the statements above; the print's is `ē₁ ≤ min(ē₀, 1/3)` with eq:rgfl-scale-smallness
(l.13360–13372), and the two are not identified. `L` is odd with `c_fl L^{-3/8+6/200} ≤ 1/16`
(l.13377; this forces `L ≥ 4^8`, the print has `L ≥ 13`); `0 < ρ ≤ 1`, `0 ≤ α < 1`,
`1 - ε < α`, a reflection eigenbasis, `κ_d` in the window. MORE than the frame of
`eventually_exists_chargeCeiling_chamberTunedPair_controlled`: no hypothesis on `p₀`, and neither
`m̄ ≤ 1` nor `e₁ ≤ 1/3` (that frame is the instance `e √h ≤ e₁ ≤ ē`). READINGS as in the label
RV115-c: level `0` is the zero space; the vacuum below `N_min` is the recorded choice `0` (not
read here); `Φ_j` is the carrier's one-connection output (labels RV115-b, RV133-u). The `‖·‖^x`
size clause is not restated.

**Label RV115-c, the identification: for `N ≥ N_min` the named pair `chamberTunedPair` is the
pair of the unique fixed point of eq:rgfl-fixed-point-map with the one-connection maps on the
closed unit subset `𝓑`** (QED3.tex 31a47c5 `P_N(e)`, l.13738–13747, with the construction
l.13669–13701, on the top side `R_top = h M r_K`, l.13383–13384): eventually in `m` there is
`ē > 0` such that for every `m̄ > 0`, every cutoff `N` with `N + log_L h ≥ 3` (`N ≥ N_min`,
l.13405) and every charge `e > 0` with `e √h ≤ ē`, at `v_K = -log(e √h)`, `T = m + i_0`,
`K = N + log_L h`, `t = k_*`:
(0) `K ≤ k_* + 1` (the top stop `k_top ∈ {K, K - 1}`, eq:rgfl-reference-stop l.13484–13490), so
with `K ≥ 3` at least the levels `0` and `1` are below the stop;
(b) the conjuncts of `exists_chargeCeiling_chamberFlowStep_eq_castSide_of_rate`: on the unit ball
below the stop the step maps are the one-connection outputs, members of the next space;
(a) the two window lines of `exists_chargeCeiling_chamberFlowStep_window_of_rate`;
(i)–(v) of `exists_chargeCeiling_chamberTunedFlowPair_fixedPoint_unique_of_rate` at `c = c_fl`,
with (i) read at the named pair: `P_N(e) = (m_0, -∑_{i<t} L^{-3i} (ε_v(E_i) + δε_i⁰))`.
By (b) the recursions of (iv) and (v) are those of the print's maps on `𝓑`; by (ii)–(v) the
tuned trajectory is the one fixed point of eq:rgfl-fixed-point-map in `𝓑`; by (i) the named pair
is its initial mass with the vacuum of eq:rgfl-backward-vacuum at `j = 0`. In particular the
first component of the pair is determined by the one-connection maps: it is the initial mass of
every trajectory in `𝓑` with `m'_t = 0`, `E'_0 = 0` and the two recursions. FRAME WITNESS:
`chamberTunedPair_controlled_frame_at_datum` (`L = 3^800`, `ε = 1/200`, `α = 399/400`,
`κ_d = 7 κ₀ + 7`, `r = 2`, `m̄ = 1`, `N = 3`, every `m` and every ceiling, with `k_* ≥ 1`); the
hypotheses of this statement follow from its conjuncts. Proof: the three statements at the data,
their hypotheses by `exists_chargeCeiling_scaleSmallness_of_three_le`, `chamberTunedPair`
unfolded at `K ≥ 3`, and `stopDepth_top` with `stopLevel_eq` for (0). -/
theorem eventually_exists_chargeCeiling_chamberTunedPair_fixedPoint
    {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (L : ℕ) [NeZero L] (hL : Odd L)
    (hLfl : 61 * (sizeConst * count₀) * (L : ℝ) ^ (-(3 / 8 : ℝ) + 6 / 200) ≤ 1 / 16)
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) {κb : Type*} [Fintype κb]
    (bE : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L)) (hbE : IsReflectionEigenbasis bE)
    [∀ a b : ℕ, LinearOrder (ActivityLeg a b (Fin 2 ⊕ Fin 2))]
    [∀ a b c : ℕ, LinearOrder (FirstLeg a b (Fin 2 ⊕ Fin 2) (Fin 3 → ZMod c))]
    [∀ c : ℕ, LinearOrder ((Fin 3 → ZMod c) × (Fin 2 ⊕ Fin 2))]
    [∀ c : ℕ, LinearOrder (ChamberSite c × (Fin 2 ⊕ Fin 2))]
    (κd : ℝ) (hκd1 : 7 * decay₀ + 7 ≤ κd) (hκd2 : κd ≤ L * (κd - 6 * decay₀ - 4) - 1)
    (ε : ℝ) (hε : 0 < ε) (hε1 : ε ≤ 1 / 200) (hεα : 1 - ε < α)
    (p0 : ℝ) (r : ℕ) (hr : 2 ≤ r) :
    ∀ᶠ m in atTop, ∃ ē : ℝ, 0 < ē ∧ ∀ mbar : ℝ, 0 < mbar →
      ∀ (N : ℕ) (e : ℝ), 0 < e → e * √(L ^ (Int.log L mbar⁻¹).toNat : ℕ) ≤ ē →
      3 ≤ N + (Int.log L mbar⁻¹).toNat → ∀ (vK : ℝ) (T K : ℕ),
      vK = -Real.log (e * √(L ^ (Int.log L mbar⁻¹).toNat : ℕ)) →
      T = m + depthSizeExp L r vK 0 → K = N + (Int.log L mbar⁻¹).toNat →
    let t := stopLevel L m r T K vK
    let mj := tunedFlowMass t L (fun j ↦ Real.exp (-depthLogCharge L vK (K - j)) ^ (3 / 4 - 8 * ε))
      (fun j ↦ Real.exp (-depthLogCharge L vK (K - j)) ^ (1 / 4 - 7 * ε))
      (chamberFlowMass L m T K vK ε α κd) (chamberFlowStep ρ L m T K vK ε α κd bE mbar p0)
    let Ej := tunedFlowActivity t L
      (fun j ↦ Real.exp (-depthLogCharge L vK (K - j)) ^ (3 / 4 - 8 * ε))
      (fun j ↦ Real.exp (-depthLogCharge L vK (K - j)) ^ (1 / 4 - 7 * ε))
      (chamberFlowMass L m T K vK ε α κd) (chamberFlowStep ρ L m T K vK ε α κd bE mbar p0)
    K ≤ stopLevel L m r T K vK + 1 ∧
    (1 ≤ stopLevel L m r T K vK ∧ stopLevel L m r T K vK ≤ K ∧
      (∀ i < stopLevel L m r T K vK, 1 < L ∧ 0 < depthLogCharge L vK (K - i) ∧ i + 1 ≤ K ∧
        m + 2 ≤ T + (K - (i + 1))) ∧
      (∀ j, j + 1 < stopLevel L m r T K vK →
      ∀ h : 1 < L ∧ 0 < depthLogCharge L vK (K - (j + 1)) ∧ j + 1 + 1 ≤ K ∧
        m + 2 ≤ T + (K - (j + 1 + 1)),
    haveI hp : Fact (0 < depthLogCharge L vK (K - (j + 1)) ^ p0) := ⟨Real.rpow_pos_of_pos h.2.1 _⟩
    haveI he : 0 < Real.exp (-depthLogCharge L vK (K - (j + 1))) := Real.exp_pos _
    haveI hw : 0 < reconstructionRowConstant L (1 - (L : ℝ)⁻¹) *
        Real.exp (-depthLogCharge L vK (K - (j + 1))) ^ (-1 / 4 : ℝ) / 4 :=
      div_pos (mul_pos (reconstructionRowConstant_pos L (sub_pos.2 (inv_lt_one_of_one_lt₀
        (by exact_mod_cast h.1)))) (Real.rpow_pos_of_pos he _)) four_pos
    haveI hw₁ : 0 < Real.exp (-depthLogCharge L vK (K - (j + 1))) ^ (-1 / 4 : ℝ) / 4 :=
      div_pos (Real.rpow_pos_of_pos he _) four_pos
    haveI hw₂ : 0 < Real.exp (-depthLogCharge L vK (K - (j + 1))) ^ (-1 / 4 + ε) / 4 :=
      div_pos (Real.rpow_pos_of_pos he _) four_pos
    haveI hl : Fact (∀ g, 0 < legWeight (N := L ^ (j + 1) * (L * (L ^ m *
        chamberFlowSide L m T K (j + 1)))) (sc := L ^ (j + 1) * L ^ m) (s := Fin 2 ⊕ Fin 2)
        (B₁ := Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m T K (j + 1))))
        (reconstructionRowConstant L (1 - (L : ℝ)⁻¹) *
          Real.exp (-depthLogCharge L vK (K - (j + 1))) ^ (-1 / 4 : ℝ) / 4)
        (Real.exp (-depthLogCharge L vK (K - (j + 1))) ^ (-1 / 4 : ℝ) / 4)
        (Real.exp (-depthLogCharge L vK (K - (j + 1))) ^ (-1 / 4 + ε) / 4) g) :=
      ⟨legWeight_pos hw hw₁ hw₂⟩
    haveI hl' : Fact (∀ g, 0 < Sum.elim (fun _ ↦ (1 : ℝ)) (legWeight
        (N := L ^ (j + 1) * (L * (L ^ m * chamberFlowSide L m T K (j + 1))))
        (sc := L ^ (j + 1) * L ^ m) (s := Fin 2 ⊕ Fin 2)
        (B₁ := Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m T K (j + 1))))
        (reconstructionRowConstant L (1 - (L : ℝ)⁻¹) *
          Real.exp (-depthLogCharge L vK (K - (j + 1))) ^ (-1 / 4 : ℝ) / 4)
        (Real.exp (-depthLogCharge L vK (K - (j + 1))) ^ (-1 / 4 : ℝ) / 4)
        (Real.exp (-depthLogCharge L vK (K - (j + 1))) ^ (-1 / 4 + ε) / 4))
        (ofLex g : (((Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m T K (j + 1)))) ×
          (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2) ⊕ _)) :=
      ⟨fun g ↦ by
        rcases ofLex g with _ | b
        · exact one_pos
        · exact legWeight_pos hw hw₁ hw₂ b⟩
    haveI hd : DecidablePred fun S : Finset (ActivityLeg (L ^ (j + 1) * (L * (L ^ m *
        chamberFlowSide L m T K (j + 1)))) (L ^ (j + 1) * L ^ m) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2) ↦
        S.card = 2 ∧ ∀ g ∈ S, (ofLex g).1.isRight = false :=
      fun _ ↦ @instDecidableAnd _ _ inferInstance Finset.decidableDforallFinset
    haveI hf : Fact (∀ g : ActivityLeg (L * L ^ (j + 1) * (L ^ m * chamberFlowSide L m T K (j + 1)))
        (L * L ^ (j + 1) * L ^ m) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2,
        0 < (activityLegWeight (((L : ℝ) ^ (1 / 2 : ℝ) *
          Real.exp (-depthLogCharge L vK (K - (j + 1)))) ^ (-1 / 4 : ℝ))
          (((L : ℝ) ^ (1 / 2 : ℝ) * Real.exp (-depthLogCharge L vK (K - (j + 1)))) ^
            (-1 / 4 + ε)) (ofLex g).1).toNNReal) :=
      fact_activityLegWeight_pos (mul_pos (Real.rpow_pos_of_pos
        (Nat.cast_pos.2 (NeZero.pos L)) _) he)
    haveI hf' := chamberFlowSpace.fact_weight_pos L m T K vK ε (j + 1)
        ∀ (μ : ℝ) (E : chamberFlowSpace L m T K vK ε α κd (j + 1)),
          |μ| ≤ Real.exp (-depthLogCharge L vK (K - (j + 1))) ^ (3 / 4 - 8 * ε) →
          ‖E‖ ≤ Real.exp (-depthLogCharge L vK (K - (j + 1))) ^ (1 / 4 - 7 * ε) →
          ∃ F : chamberRealSingleActivitySpace (L * L ^ (j + 1))
            (L ^ m * chamberFlowSide L m T K (j + 1)) (L ^ m) (chamberFlowSide L m T K (j + 1))
            ((L : ℝ) ^ (1 / 2 : ℝ) * Real.exp (-depthLogCharge L vK (K - (j + 1)))) ε α κd
            ((L : ℝ) * ((L ^ m : ℕ) : ℝ)),
            F.1.1 = restrictFamily (gaugeDomain (ι := Fin 3) (L * L ^ (j + 1))
              (L ^ m * chamberFlowSide L m T K (j + 1)) (L ^ m) ((L : ℝ) * ((L ^ m : ℕ) : ℝ)) α
              (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) *
                Real.exp (-depthLogCharge L vK (K - (j + 1)))) ε 1)
              (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) *
                Real.exp (-depthLogCharge L vK (K - (j + 1)))) ε 2)
              (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) *
                Real.exp (-depthLogCharge L vK (K - (j + 1)))) ε 3))
              (chamberSingleStepActivity ρ L α bE (L ^ m) (j + 1) (chamberFlowSide L m T K (j + 1))
                (depthMass L mbar K) (Real.exp (-depthLogCharge L vK (K - (j + 1)))) ε
                (fun _ ↦ Real.pi / Real.exp (-depthLogCharge L vK (K - (j + 1))))
                (depthLogCharge L vK (K - (j + 1)) ^ p0) μ E.1.1) ∧
            chamberFlowStep ρ L m T K vK ε α κd bE mbar p0 (j + 1) μ E =
      chamberRealSingleActivitySpace.castSide (pow_succ' L (j + 1)).symm
        (by rw [chamberFlowSide_eq_mul_succ h.2.2.1 h.2.2.2]; ring)
        (chamberFlowSide_eq_mul_succ h.2.2.1 h.2.2.2)
        (by
          have hs : K - (j + 1) = K - (j + 1 + 1) + 1 := by omega
          rw [hs, ← exp_neg_depthLogCharge_succ_mul_sqrt (NeZero.pos L) (K - (j + 1 + 1)),
            Real.sqrt_eq_rpow, mul_comm])
        F) ∧
      (∀ h : 1 < L ∧ 0 < depthLogCharge L vK K ∧ 0 + 1 ≤ K ∧
        m + 2 ≤ T + (K - (0 + 1)),
    haveI hp : Fact (0 < depthLogCharge L vK K ^ p0) := ⟨Real.rpow_pos_of_pos h.2.1 _⟩
    haveI he : 0 < Real.exp (-depthLogCharge L vK K) := Real.exp_pos _
    haveI hw₁ : 0 < Real.exp (-depthLogCharge L vK K) ^ (-1 / 4 : ℝ) / 4 :=
      div_pos (Real.rpow_pos_of_pos he _) four_pos
    haveI hw₂ : 0 < Real.exp (-depthLogCharge L vK K) ^ (-1 / 4 + ε) / 4 :=
      div_pos (Real.rpow_pos_of_pos he _) four_pos
    haveI hl : Fact (∀ g : ActivityLeg (L ^ 0 * (L * (L ^ m * chamberFlowSide L m T K 0)))
        (L ^ 0 * L ^ m) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2,
        0 < activityLegWeight (Real.exp (-depthLogCharge L vK K) ^ (-1 / 4 : ℝ) / 4)
          (Real.exp (-depthLogCharge L vK K) ^ (-1 / 4 + ε) / 4) (ofLex g).1) :=
      ⟨fun _ ↦ activityLegWeight_pos hw₁ hw₂ _⟩
    haveI hl' : Fact (∀ g, 0 < Sum.elim (fun _ ↦ Real.sqrt 48)
        (fun g : ActivityLeg (L ^ 0 * (L * (L ^ m * chamberFlowSide L m T K 0)))
          (L ^ 0 * L ^ m) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 ↦
          activityLegWeight (Real.exp (-depthLogCharge L vK K) ^ (-1 / 4 : ℝ) / 4)
            (Real.exp (-depthLogCharge L vK K) ^ (-1 / 4 + ε) / 4) (ofLex g).1)
        (ofLex g : ((ChamberSite (L ^ 0 * (L * (L ^ m * chamberFlowSide L m T K 0))) ×
          (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2) ⊕ _)) :=
      ⟨fun g ↦ by
        rcases ofLex g with _ | b
        · exact Real.sqrt_pos.2 (by norm_num)
        · exact activityLegWeight_pos hw₁ hw₂ _⟩
    haveI hf : Fact (∀ g : ActivityLeg (L * L ^ 0 * (L ^ m * chamberFlowSide L m T K 0))
        (L * L ^ 0 * L ^ m) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2,
        0 < (activityLegWeight (((L : ℝ) ^ (1 / 2 : ℝ) *
          Real.exp (-depthLogCharge L vK K)) ^ (-1 / 4 : ℝ))
          (((L : ℝ) ^ (1 / 2 : ℝ) * Real.exp (-depthLogCharge L vK K)) ^
            (-1 / 4 + ε)) (ofLex g).1).toNNReal) :=
      fact_activityLegWeight_pos (mul_pos (Real.rpow_pos_of_pos
        (Nat.cast_pos.2 (NeZero.pos L)) _) he)
    haveI hf' := chamberFlowSpace.fact_weight_pos L m T K vK ε 0
        ∀ (μ : ℝ) (E : chamberFlowSpace L m T K vK ε α κd 0),
          |μ| ≤ Real.exp (-depthLogCharge L vK K) ^ (3 / 4 - 8 * ε) →
          ∃ F : chamberRealSingleActivitySpace (L * L ^ 0)
            (L ^ m * chamberFlowSide L m T K 0) (L ^ m) (chamberFlowSide L m T K 0)
            ((L : ℝ) ^ (1 / 2 : ℝ) * Real.exp (-depthLogCharge L vK K)) ε α κd
            ((L : ℝ) * ((L ^ m : ℕ) : ℝ)),
            F.1.1 = restrictFamily (gaugeDomain (ι := Fin 3) (L * L ^ 0)
              (L ^ m * chamberFlowSide L m T K 0) (L ^ m) ((L : ℝ) * ((L ^ m : ℕ) : ℝ)) α
              (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * Real.exp (-depthLogCharge L vK K)) ε 1)
              (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * Real.exp (-depthLogCharge L vK K)) ε 2)
              (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * Real.exp (-depthLogCharge L vK K)) ε 3))
              (fun Y A ↦ reblockFamily (connectedPolymers (L * chamberFlowSide L m T K 0))
                  (fun X ↦ X.image (torusCoarse L (chamberFlowSide L m T K 0)))
                  (chamberLegScaling (show L ^ 0 * (L * (L ^ m * chamberFlowSide L m T K 0)) =
                      L * L ^ 0 * (L ^ m * chamberFlowSide L m T K 0) by ring)
                    (show L ^ 0 * L ^ m ≤ L * L ^ 0 * L ^ m by
                      rw [mul_assoc]; exact Nat.le_mul_of_pos_left _ (NeZero.pos L)) (L : ℝ) α)
                  (connectionScale L (L ^ 0) (L ^ m * chamberFlowSide L m T K 0))
                  (fun X ζ ↦ algebraMap ℂ (ExteriorAlgebra ℂ (ActivityLeg (L ^ 0 * (L * (L ^ m *
                    chamberFlowSide L m T K 0))) (L ^ 0 * L ^ m) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 → ℂ))
                    (determinantShift (chamberDeterminantTerm ρ L (L ^ m)
                      (chamberFlowSide L m T K 0) 0 (depthMass L mbar K)
                      (Real.exp (-depthLogCharge L vK K))
                      (fun _ ↦ Real.pi / Real.exp (-depthLogCharge L vK K))) X ζ)) Y (A, 0) +
                levelZeroSingleScaledCorrection chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
                  (ZMod.torusCast (L ^ 0 * (L * (L ^ m * chamberFlowSide L m T K 0))))
                  (fun x ↦ torusCoarse L (L ^ m * chamberFlowSide L m T K 0)
                    (torusCoarse (L ^ 0) (L * (L ^ m * chamberFlowSide L m T K 0)) x)) L
                  (depthMass L mbar K) chamberGammaFive (L : ℝ)⁻¹
                  (nestedPhaseMap (ZMod.torusCast (L ^ 0 * (L * (L ^ m *
                    chamberFlowSide L m T K 0)))) L 1 ZMod.torusLift)
                  (Real.exp (-depthLogCharge L vK K)) α
                  (fun _ ↦ Real.pi / Real.exp (-depthLogCharge L vK K)) (μ : ℂ)
                  (connectedPolymers (L * chamberFlowSide L m T K 0)) bE
                  (depthLogCharge L vK K ^ p0)
                  (fun g : ActivityLeg (L ^ 0 * (L * (L ^ m * chamberFlowSide L m T K 0)))
                      (L ^ 0 * L ^ m) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 ↦
                    activityLegWeight (Real.exp (-depthLogCharge L vK K) ^ (-1 / 4 : ℝ) / 4)
                      (Real.exp (-depthLogCharge L vK K) ^ (-1 / 4 + ε) / 4) (ofLex g).1)
                  (connectedPolymers (L * chamberFlowSide L m T K 0))
                  (connectedPolymers (L * chamberFlowSide L m T K 0))
                  (connectedPolymers (L * chamberFlowSide L m T K 0)) Y A) ∧
            chamberFlowStep ρ L m T K vK ε α κd bE mbar p0 0 μ E =
      chamberRealSingleActivitySpace.castSide (by ring)
        (by rw [chamberFlowSide_eq_mul_succ h.2.2.1 h.2.2.2]; ring)
        (chamberFlowSide_eq_mul_succ h.2.2.1 h.2.2.2)
        (by
          have hs : K = K - (0 + 1) + 1 := by omega
          rw [show depthLogCharge L vK K = depthLogCharge L vK (K - (0 + 1) + 1) by rw [← hs],
            ← exp_neg_depthLogCharge_succ_mul_sqrt (NeZero.pos L) (K - (0 + 1)),
            Real.sqrt_eq_rpow, mul_comm])
        F)) ∧
      ((∀ j < stopLevel L m r T K vK, ∀ (μ : ℝ) (E : chamberFlowSpace L m T K vK ε α κd j),
        |μ| ≤ Real.exp (-depthLogCharge L vK (K - j)) ^ (3 / 4 - 8 * ε) →
        ‖E‖ ≤ Real.exp (-depthLogCharge L vK (K - j)) ^ (1 / 4 - 7 * ε) →
        ‖chamberFlowStep ρ L m T K vK ε α κd bE mbar p0 j μ E‖ ≤
          Real.exp (-depthLogCharge L vK (K - (j + 1))) ^ (1 / 4 - 7 * ε) *
            (‖E‖ / Real.exp (-depthLogCharge L vK (K - j)) ^ (1 / 4 - 7 * ε) / 16 +
              2 * Real.exp (-depthLogCharge L vK (K - (j + 1))) ^ ε)) ∧
      ∀ j < stopLevel L m r T K vK, ∀ (μ μ' : ℝ) (E E' : chamberFlowSpace L m T K vK ε α κd j),
        |μ| ≤ Real.exp (-depthLogCharge L vK (K - j)) ^ (3 / 4 - 8 * ε) →
        |μ'| ≤ Real.exp (-depthLogCharge L vK (K - j)) ^ (3 / 4 - 8 * ε) →
        ‖E‖ ≤ Real.exp (-depthLogCharge L vK (K - j)) ^ (1 / 4 - 7 * ε) →
        ‖E'‖ ≤ Real.exp (-depthLogCharge L vK (K - j)) ^ (1 / 4 - 7 * ε) →
        ‖chamberFlowStep ρ L m T K vK ε α κd bE mbar p0 j μ E -
            chamberFlowStep ρ L m T K vK ε α κd bE mbar p0 j μ' E'‖ ≤
          Real.exp (-depthLogCharge L vK (K - (j + 1))) ^ (1 / 4 - 7 * ε) *
            (‖E - E'‖ / Real.exp (-depthLogCharge L vK (K - j)) ^ (1 / 4 - 7 * ε) / 16 +
              Real.exp (-depthLogCharge L vK (K - (j + 1))) ^ ε *
                (|μ - μ'| / Real.exp (-depthLogCharge L vK (K - j)) ^ (3 / 4 - 8 * ε) +
                  ‖E - E'‖ / Real.exp (-depthLogCharge L vK (K - j)) ^ (1 / 4 - 7 * ε)))) ∧
      chamberTunedPair ρ L m r ε α κd bE mbar p0 N e =
        (mj 0, -∑ i ∈ Finset.range t, (((L : ℝ) ^ 3)⁻¹) ^ i *
          (chamberFlowVacuum L m T K vK ε α κd i (Ej i) +
            sliceBoxEnergy (Fin 3) L κb (L ^ m * chamberFlowSide L m T K i)
              (depthLogCharge L vK (K - i) ^ p0))) ∧
      mj t = 0 ∧ Ej 0 = 0 ∧
      (∀ j ≤ t, |mj j| ≤ 1 / 8 * Real.exp (-depthLogCharge L vK (K - j)) ^ (3 / 4 - 8 * ε) ∧
        ‖Ej j‖ ≤ 4 * Real.exp (-depthLogCharge L vK (K - j)) ^ (1 / 4 - 6 * ε) ∧
        ‖Ej j‖ ≤ Real.exp (-depthLogCharge L vK (K - j)) ^ (1 / 4 - 7 * ε)) ∧
      (∀ j < t, mj j = (L : ℝ)⁻¹ * mj (j + 1) - chamberFlowMass L m T K vK ε α κd j (Ej j) ∧
        Ej (j + 1) = chamberFlowStep ρ L m T K vK ε α κd bE mbar p0 j (mj j) (Ej j)) ∧
      ∀ (m' : ℕ → ℝ) (E' : ∀ j, chamberFlowSpace L m T K vK ε α κd j),
        (∀ j ≤ t, |m' j| ≤ Real.exp (-depthLogCharge L vK (K - j)) ^ (3 / 4 - 8 * ε)) →
        (∀ j ≤ t, ‖E' j‖ ≤ Real.exp (-depthLogCharge L vK (K - j)) ^ (1 / 4 - 7 * ε)) →
        m' t = 0 → E' 0 = 0 →
        (∀ j < t, m' j = (L : ℝ)⁻¹ * m' (j + 1) - chamberFlowMass L m T K vK ε α κd j (E' j) ∧
          E' (j + 1) = chamberFlowStep ρ L m T K vK ε α κd bE mbar p0 j (m' j) (E' j)) →
        ∀ j ≤ t, m' j = mj j ∧ E' j = Ej j := by
  have hL1 : 1 < L :=
    lt_of_lt_of_le (by norm_num) (four_pow_le_and_le_rpow_of_flowParameter hLfl).1
  refine (((exists_chargeCeiling_chamberFlowStep_eq_castSide_of_rate hρ hρ1 L hL hα0 hα1 bE hbE
      hLfl κd hκd1 hκd2 ε hε hε1 hεα).and
    (exists_chargeCeiling_chamberFlowStep_window_of_rate hρ hρ1 L hL hα0 hα1 bE hbE hLfl κd
      hκd1 hκd2 ε hε hε1 hεα)).and
    (exists_chargeCeiling_chamberTunedFlowPair_fixedPoint_unique_of_rate hρ hρ1 L hL hα0 hα1 bE
      hbE hLfl κd hκd1 hκd2 ε hε hε1 hεα)).mono fun m hm ↦ ?_
  refine (hm.1.1 p0).elim fun ēb hb ↦ (hm.1.2 p0).elim fun ēa ha ↦
    (hm.2 p0).elim fun ēc hc ↦ ?_
  refine (exists_chargeCeiling_scaleSmallness_of_three_le hL1 hε hr
    (by linarith [one_le_sizeConst_mul_count₀] : (0 : ℝ) ≤ 61 * (sizeConst * count₀))
    (lt_min (lt_min hb.1 ha.1) hc.1)).elim fun ē hē ↦ ?_
  refine ⟨ē, hē.1, fun mbar hmbar N e he hceil hK vK T K hvK hT hKN ↦ ?_⟩
  have hsc := hē.2 m (Int.log L mbar⁻¹).toNat N e he hceil hK vK T K
    (fun j ↦ Real.exp (-depthLogCharge L vK (K - j))) hvK (Or.inl hT) hKN rfl
  have hvK1 : 1 ≤ vK := le_trans (by norm_num) hsc.2.1
  have hvK0 : 0 < vK := lt_of_lt_of_le one_pos hvK1
  have htop := stopDepth_top hL1 hvK0 hsc.2.2.1 hT
  have hkeq := (stopLevel_eq hL1 hvK0 hsc.2.2.1 hsc.2.2.2.2.1 hsc.2.2.2.2.2.1).1
  have hK1 : K ≤ stopLevel L m r T K vK + 1 := by omega
  have hcharge : (61 * (sizeConst * count₀) + 2) *
      Real.exp (-depthLogCharge L vK (K - stopLevel L m r T K vK)) ^ ε ≤
        (1 - (L : ℝ) ^ (-ε / 2)) / 16 := hsc.1
  have hstop : Real.exp (-depthLogCharge L vK (K - stopLevel L m r T K vK)) ≤
      min (min ēb ēa) ēc := hsc.2.2.2.2.2.2
  have hpair : chamberTunedPair ρ L m r ε α κd bE mbar p0 N e =
      chamberTunedFlowPair L m T K vK ε α κd ρ bE mbar p0 r := by
    rw [hT, hKN, hvK]
    unfold chamberTunedPair
    split_ifs
    rfl
  have hB := hb.2 r T K vK mbar hvK1 hr hsc.2.2.1 hsc.2.2.2.1 hsc.2.2.2.2.1 hsc.2.2.2.2.2.1
    hmbar (hstop.trans ((min_le_left _ _).trans (min_le_left _ _)))
  have hA := ha.2 r T K vK mbar hvK1 hr hsc.2.2.1 hsc.2.2.2.1 hsc.2.2.2.2.1 hsc.2.2.2.2.2.1
    hmbar (hstop.trans ((min_le_left _ _).trans (min_le_right _ _)))
  have hC := hc.2 r T K vK mbar (61 * (sizeConst * count₀)) hvK1 hr hsc.2.2.1 hsc.2.2.2.1
    hsc.2.2.2.2.1 hsc.2.2.2.2.2.1 hmbar (hstop.trans (min_le_right _ _)) le_rfl hcharge
  intro t mj Ej
  exact ⟨hK1, hB, hA, hpair.trans hC.1, hC.2⟩

/-- **The constants of the tuned construction are admissible** (`ε = orderedEpsilon = 1/200`,
`α = 399/400`, `κ_d = 7 κ₀ + 7`, `p₀ = 9`, `r = 2`, the constants of
`eventually_exists_chamberTunedPair_half_le`): for every odd `L` with the flow parameter condition
and every reflection eigenbasis, `eventually_exists_chargeCeiling_chamberTunedPair_fixedPoint`
applies (the window of `κ_d` holds for `L ≥ 8`); two of its consequences are displayed, `k_* ≥ 1`
and the first component of the named pair as the initial tuned mass. -/
example {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (L : ℕ) [NeZero L] (hL : Odd L)
    (hLfl : 61 * (sizeConst * count₀) * (L : ℝ) ^ (-(3 / 8 : ℝ) + 6 / 200) ≤ 1 / 16)
    {κb : Type*} [Fintype κb]
    (bE : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L)) (hbE : IsReflectionEigenbasis bE)
    [∀ a b : ℕ, LinearOrder (ActivityLeg a b (Fin 2 ⊕ Fin 2))]
    [∀ a b c : ℕ, LinearOrder (FirstLeg a b (Fin 2 ⊕ Fin 2) (Fin 3 → ZMod c))]
    [∀ c : ℕ, LinearOrder ((Fin 3 → ZMod c) × (Fin 2 ⊕ Fin 2))]
    [∀ c : ℕ, LinearOrder (ChamberSite c × (Fin 2 ⊕ Fin 2))] :
    ∀ᶠ m in atTop, ∃ ē : ℝ, 0 < ē ∧ ∀ mbar : ℝ, 0 < mbar →
      ∀ (N : ℕ) (e : ℝ), 0 < e → e * √(L ^ (Int.log L mbar⁻¹).toNat : ℕ) ≤ ē →
      3 ≤ N + (Int.log L mbar⁻¹).toNat → ∀ (vK : ℝ) (T K : ℕ),
      vK = -Real.log (e * √(L ^ (Int.log L mbar⁻¹).toNat : ℕ)) →
      T = m + depthSizeExp L 2 vK 0 → K = N + (Int.log L mbar⁻¹).toNat →
      1 ≤ stopLevel L m 2 T K vK ∧
      (chamberTunedPair ρ L m 2 orderedEpsilon (399 / 400) (7 * decay₀ + 7) bE mbar
          ((9 : ℕ) : ℝ) N e).1 =
        tunedFlowMass (stopLevel L m 2 T K vK) L
          (fun j ↦ Real.exp (-depthLogCharge L vK (K - j)) ^ (3 / 4 - 8 * orderedEpsilon))
          (fun j ↦ Real.exp (-depthLogCharge L vK (K - j)) ^ (1 / 4 - 7 * orderedEpsilon))
          (chamberFlowMass L m T K vK orderedEpsilon (399 / 400) (7 * decay₀ + 7))
          (chamberFlowStep ρ L m T K vK orderedEpsilon (399 / 400) (7 * decay₀ + 7) bE mbar
            ((9 : ℕ) : ℝ)) 0 := by
  have hε0 : (0 : ℝ) < orderedEpsilon := by norm_num [orderedEpsilon]
  have hε1 : orderedEpsilon ≤ 1 / 200 := by norm_num [orderedEpsilon]
  have hεα : 1 - orderedEpsilon < 399 / 400 := by norm_num [orderedEpsilon]
  have hα0 : (0 : ℝ) ≤ 399 / 400 := by norm_num
  have hα1 : (399 / 400 : ℝ) < 1 := by norm_num
  have hL8r : (8 : ℝ) ≤ L := by
    exact_mod_cast le_trans (by norm_num) (four_pow_le_and_le_rpow_of_flowParameter hLfl).1
  have hκd : (7 * decay₀ + 7 : ℝ) ≤ L * ((7 * decay₀ + 7) - 6 * decay₀ - 4) - 1 := by
    nlinarith only [mul_nonneg (sub_nonneg.2 hL8r)
      (by linarith only [Polymer.decay₀_nonneg] : (0 : ℝ) ≤ decay₀ + 3), Polymer.decay₀_nonneg]
  refine (eventually_exists_chargeCeiling_chamberTunedPair_fixedPoint hρ hρ1 L hL hLfl hα0 hα1 bE
    hbE (7 * decay₀ + 7) le_rfl hκd orderedEpsilon hε0 hε1 hεα ((9 : ℕ) : ℝ) 2 le_rfl).mono
    fun m hm ↦ ?_
  refine hm.elim fun ē hē ↦ ⟨ē, hē.1, fun mbar hmbar N e he hceil hK vK T K hvK hT hKN ↦ ?_⟩
  have h := hē.2 mbar hmbar N e he hceil hK vK T K hvK hT hKN
  exact ⟨h.2.1.1, congrArg Prod.fst h.2.2.2.1⟩

/-- NOT shown, said first: a value of the first component different from zero; the basis and the
order families are obtained by choice (`exists_isReflectionEigenbasis`, a well-order of every
type), the block exponent and the charge are those the identification chooses (its threshold and
its ceiling are existential), and the choice `m̄ = 1`, `N = 3` is not the print's.

**JOINT WITNESS of the identification at the constants of the tuned construction** (`ρ = 1`,
`ε = orderedEpsilon`, `α = 399/400`, `κ_d = 7 κ₀ + 7`, `p₀ = 9`, `r = 2`): there are `L = 3^800`
(odd, with the flow parameter condition, `flowParameter_le_at_three_pow_eight_hundred`), a
reflection eigenbasis, the four order families, a block exponent `m` and a charge `e > 0` such
that, at `m̄ = 1` (so `h = 1`), `N = 3`, `v_K = -log(e √h)`, `T = m + i_0`, `K = N + log_L h`,
ALL hypotheses of `eventually_exists_chargeCeiling_chamberTunedPair_fixedPoint` hold together
(`m` beyond its threshold, `e √h` below its ceiling, `K ≥ 3`), and two of its conclusions are
displayed: `k_* ≥ 2` (so the levels `0` and `1` are below the stop: the clauses over the levels
below the stop, at level zero and at a level `k ≥ 1`, are not vacuous) and the first component
of the named pair is the initial tuned mass.
REGIME-DEPENDENT hypotheses: the flow parameter condition (large `L`: witnessed at `3^800`), the
window of `κ_d` (from `L ≥ 8`, compiled here), the ceiling on `e √h` (the charge is taken at the
ceiling) and `K ≥ 3` (`N = 3`). -/
example : ∃ (L : ℕ) (_ : NeZero L)
    (bE : OrthonormalBasis (Fin (Module.finrank ℝ (blockAxialKernel (Fin 3) L))) ℝ
      (blockAxialKernel (Fin 3) L))
    (_ : ∀ a b : ℕ, LinearOrder (ActivityLeg a b (Fin 2 ⊕ Fin 2)))
    (_ : ∀ a b c : ℕ, LinearOrder (FirstLeg a b (Fin 2 ⊕ Fin 2) (Fin 3 → ZMod c)))
    (_ : ∀ c : ℕ, LinearOrder ((Fin 3 → ZMod c) × (Fin 2 ⊕ Fin 2)))
    (_ : ∀ c : ℕ, LinearOrder (ChamberSite c × (Fin 2 ⊕ Fin 2))),
    L = 3 ^ 800 ∧ Odd L ∧
    61 * (sizeConst * count₀) * (L : ℝ) ^ (-(3 / 8 : ℝ) + 6 / 200) ≤ 1 / 16 ∧
    IsReflectionEigenbasis bE ∧
    ∃ (m : ℕ) (e vK : ℝ) (T K : ℕ), 0 < e ∧
      vK = -Real.log (e * √(L ^ (Int.log L (1 : ℝ)⁻¹).toNat : ℕ)) ∧
      T = m + depthSizeExp L 2 vK 0 ∧ K = 3 + (Int.log L (1 : ℝ)⁻¹).toNat ∧
      2 ≤ stopLevel L m 2 T K vK ∧
      (chamberTunedPair 1 L m 2 orderedEpsilon (399 / 400) (7 * decay₀ + 7) bE 1
          ((9 : ℕ) : ℝ) 3 e).1 =
        tunedFlowMass (stopLevel L m 2 T K vK) L
          (fun j ↦ Real.exp (-depthLogCharge L vK (K - j)) ^ (3 / 4 - 8 * orderedEpsilon))
          (fun j ↦ Real.exp (-depthLogCharge L vK (K - j)) ^ (1 / 4 - 7 * orderedEpsilon))
          (chamberFlowMass L m T K vK orderedEpsilon (399 / 400) (7 * decay₀ + 7))
          (chamberFlowStep 1 L m T K vK orderedEpsilon (399 / 400) (7 * decay₀ + 7) bE 1
            ((9 : ℕ) : ℝ)) 0 := by
  obtain ⟨L, hL800⟩ : ∃ L : ℕ, L = 3 ^ 800 := ⟨_, rfl⟩
  have hLo : Odd L := by
    rw [hL800]
    exact Odd.pow (⟨1, rfl⟩ : Odd (3 : ℕ))
  have : NeZero L := ⟨hLo.pos.ne'⟩
  have hfl : 61 * (sizeConst * count₀) * (L : ℝ) ^ (-(3 / 8 : ℝ) + 6 / 200) ≤ 1 / 16 := by
    rw [hL800]
    exact flowParameter_le_at_three_pow_eight_hundred
  obtain ⟨bE, hbE⟩ := exists_isReflectionEigenbasis (ι := Fin 3) hLo
  let i1 : ∀ a b : ℕ, LinearOrder (ActivityLeg a b (Fin 2 ⊕ Fin 2)) :=
    fun _ _ ↦ IsWellOrder.linearOrder WellOrderingRel
  let i2 : ∀ a b c : ℕ, LinearOrder (FirstLeg a b (Fin 2 ⊕ Fin 2) (Fin 3 → ZMod c)) :=
    fun _ _ _ ↦ IsWellOrder.linearOrder WellOrderingRel
  let i3 : ∀ c : ℕ, LinearOrder ((Fin 3 → ZMod c) × (Fin 2 ⊕ Fin 2)) :=
    fun _ ↦ IsWellOrder.linearOrder WellOrderingRel
  let i4 : ∀ c : ℕ, LinearOrder (ChamberSite c × (Fin 2 ⊕ Fin 2)) :=
    fun _ ↦ IsWellOrder.linearOrder WellOrderingRel
  have hε0 : (0 : ℝ) < orderedEpsilon := by norm_num [orderedEpsilon]
  have hε1 : orderedEpsilon ≤ 1 / 200 := by norm_num [orderedEpsilon]
  have hεα : 1 - orderedEpsilon < 399 / 400 := by norm_num [orderedEpsilon]
  have hα0 : (0 : ℝ) ≤ 399 / 400 := by norm_num
  have hα1 : (399 / 400 : ℝ) < 1 := by norm_num
  have hL8r : (8 : ℝ) ≤ L := by
    exact_mod_cast le_trans (by norm_num) (four_pow_le_and_le_rpow_of_flowParameter hfl).1
  have hκd : (7 * decay₀ + 7 : ℝ) ≤ L * ((7 * decay₀ + 7) - 6 * decay₀ - 4) - 1 := by
    nlinarith only [mul_nonneg (sub_nonneg.2 hL8r)
      (by linarith only [Polymer.decay₀_nonneg] : (0 : ℝ) ≤ decay₀ + 3), Polymer.decay₀_nonneg]
  have hH : (Int.log L (1 : ℝ)⁻¹).toNat = 0 := by
    rw [inv_one, Int.log_one_right, Int.toNat_zero]
  refine (eventually_exists_chargeCeiling_chamberTunedPair_fixedPoint (ρ := 1) one_pos le_rfl L
    hLo hfl hα0 hα1 bE hbE (7 * decay₀ + 7) le_rfl hκd orderedEpsilon hε0 hε1 hεα
    ((9 : ℕ) : ℝ) 2 le_rfl).exists.elim fun m hm ↦ hm.elim fun ē hē ↦ ?_
  have hsq : ē * √(L ^ (Int.log L (1 : ℝ)⁻¹).toNat : ℕ) = ē := by
    rw [hH, pow_zero, Nat.cast_one, Real.sqrt_one, mul_one]
  have h := hē.2 1 one_pos 3 ē hē.1 hsq.le (Nat.le_add_right 3 _) _ _ _ rfl rfl rfl
  have h1 := h.1
  exact ⟨L, inferInstance, bE, i1, i2, i3, i4, hL800, hLo, hfl, hbE, m, ē, _, _, _, hē.1, rfl,
    rfl, rfl, by omega, congrArg Prod.fst h.2.2.2.1⟩

/-- info:
'AbelianGauge.tunedFlowVacuum_zero'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  AbelianGauge.tunedFlowVacuum_zero

/-- info:
'AbelianGauge.le_rpow_window_of_le_four_mul_rpow'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  AbelianGauge.le_rpow_window_of_le_four_mul_rpow

/-- info:
'AbelianGauge.chamberTunedFlowPair_eq_tunedFlowMass_neg_sum'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  AbelianGauge.chamberTunedFlowPair_eq_tunedFlowMass_neg_sum

/-- info:
'AbelianGauge.exists_chargeCeiling_chamberFlowStep_window_of_rate'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  AbelianGauge.exists_chargeCeiling_chamberFlowStep_window_of_rate

/-- info:
'AbelianGauge.exists_chargeCeiling_chamberFlowStep_eq_castSide_of_rate'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  AbelianGauge.exists_chargeCeiling_chamberFlowStep_eq_castSide_of_rate

/-- info:
'AbelianGauge.exists_chargeCeiling_chamberTunedFlowPair_fixedPoint_unique_of_rate'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  AbelianGauge.exists_chargeCeiling_chamberTunedFlowPair_fixedPoint_unique_of_rate

/-- info:
'AbelianGauge.eventually_exists_chargeCeiling_chamberTunedPair_fixedPoint'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  AbelianGauge.eventually_exists_chargeCeiling_chamberTunedPair_fixedPoint

end AbelianGauge
