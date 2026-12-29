/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberFlowPairProducedMasses
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberFlowPairTunedStop

/-!
# The produced trajectory from the tuned initial pair is the tuned trajectory

QED3.tex 31a47c5 thm:rgfl-terminal-zero-pair, proof l.13700–13705: "Choose its initial mass and
the initial vacuum given by (eq:rgfl-backward-vacuum) at j = 0. prop:rgfl-continuation identifies
this fixed-point sequence with the restriction of the full trajectory: inductively, the identified
mass admits the next full step, whose restriction is the prescribed activity." The produced masses
and vacua of the pair trajectory (`chamberFlowPairProduced`, `chamberFlowPairVacuum`;
eq:rgfl-coupling-recursion l.13527–13531) from the tuned initial pair are the tuned masses and
vacua of the fixed point (`tunedFlowMass`, `tunedFlowVacuum`), and the produced pair activities
are the pair trajectory along the tuned masses:

* `chamberFlowPairProduced_eq_of_forward`, `chamberFlowPairVacuum_eq_of_forward`: the induction,
  for a mass sequence and a one-connection family with the backward mass equation, the vacuum
  recursion and `E_{j+1} = 𝓔_{j+1}|_{𝒞=0}`;
* `exists_chargeCeiling_chamberFlowPairProduced_eq_tunedFlowMass_of_rate`: at the tuned data, at
  every decay rate of the window, with `m_{k_*} = 0` and `ε^v_{k_*} = 0` for the produced data.

No carrier statement is edited.

## References

* QED3.tex (31a47c5): §RGFL eq:rgfl-coupling-recursion (l.13527–13531), prop:rgfl-continuation
  (l.13602–13634), thm:rgfl-terminal-zero-pair (l.13647–13733), eq:rgfl-fixed-point-map
  (l.13682–13689).
-/

@[expose] public section

noncomputable section

open Finset ExteriorAlgebra LatticeGauge LatticeGauge.Abelian AffineSignedPerm EuclideanSpace
  Filter Topology

namespace AbelianGauge

open Extraction Polymer

section Forward

variable (ρ : ℝ) (L : ℕ) [NeZero L] (m T K : ℕ) (vK ε α κ : ℝ) {κb : Type*} [Fintype κb]
  (bE : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L)) (mbar p0 : ℝ)
  [∀ a b : ℕ, LinearOrder (ActivityLeg a b (Fin 2 ⊕ Fin 2))]
  [∀ a b c : ℕ, LinearOrder (FirstLeg a b (Fin 2 ⊕ Fin 2) (Fin 3 → ZMod c))]
  [∀ c : ℕ, LinearOrder ((Fin 3 → ZMod c) × (Fin 2 ⊕ Fin 2))]
  [∀ c : ℕ, LinearOrder (ChamberSite c × (Fin 2 ⊕ Fin 2))]

omit [∀ c : ℕ, LinearOrder ((Fin 3 → ZMod c) × (Fin 2 ⊕ Fin 2))]
  [∀ c : ℕ, LinearOrder (ChamberSite c × (Fin 2 ⊕ Fin 2))] in
/-- **The extracted mass and vacuum of a pair activity are those of its restriction** (QED3.tex
31a47c5 prop:rgfl-continuation l.13612, `E_j = 𝓔_j|_{𝒞=0}`; the extractions read the activity at
the zero connection, [RN1, §2.2]): at a level `i + 1 ≥ 1`, if the family of a one-connection
member `E` is the restriction to `𝒞 = 0` of the family of a pair member `𝓔`, the real parts of the
pair extractions of `𝓔` are the extractions `m(E)`, `ε_v(E)` of `E`. -/
theorem re_chamberFlowPairMassExtraction_succ_eq_chamberFlowMass (i : ℕ)
    (E : chamberFlowSpace L m T K vK ε α κ (i + 1))
    (𝓔 : chamberFlowPairSpace L m T K vK ε α κ (i + 1))
    (hE : E.1.1 = restrictZeroFamily _ _ 𝓔.1.1) :
    (chamberFlowPairMassExtraction L m T K vK ε α κ (i + 1) 𝓔).re =
        chamberFlowMass L m T K vK ε α κ (i + 1) E ∧
      (chamberFlowPairVacuumExtraction L m T K vK ε α κ (i + 1) 𝓔).re =
        chamberFlowVacuum L m T K vK ε α κ (i + 1) E := by
  change (chamberMassExtraction L (i + 1) (L ^ m) (chamberFlowSide L m T K (i + 1))
      (((L ^ (i + 1) : ℕ) : ℝ)⁻¹ ^ 3 / 48) 𝓔.1.1).re =
      (chamberMassExtraction L (i + 1) (L ^ m) (chamberFlowSide L m T K (i + 1))
        (((L ^ (i + 1) : ℕ) : ℝ)⁻¹ ^ 3 / 48) E.1.1).re ∧
    (chamberVacuumExtraction L (i + 1) (L ^ m) (chamberFlowSide L m T K (i + 1))
      (((L ^ (i + 1) : ℕ) : ℝ)⁻¹ ^ 3 / 48) 𝓔.1.1).re =
      (chamberVacuumExtraction L (i + 1) (L ^ m) (chamberFlowSide L m T K (i + 1))
        (((L ^ (i + 1) : ℕ) : ℝ)⁻¹ ^ 3 / 48) E.1.1).re
  rw [hE, chamberMassExtraction_restrictZeroFamily _ (by intro A hA; exact hA.1) 𝓔.1.1,
    chamberVacuumExtraction_restrictZeroFamily _ (by intro A hA; exact hA.1) 𝓔.1.1]
  exact ⟨rfl, rfl⟩

/-- **The produced pairs along a forward sequence with the restriction identity** (QED3.tex
31a47c5 thm:rgfl-terminal-zero-pair, proof l.13700–13705, "inductively, the identified mass admits
the next full step, whose restriction is the prescribed activity"; eq:rgfl-coupling-recursion
l.13527–13528; prop:rgfl-continuation l.13612): if a mass sequence `μ` and a one-connection family
`E` satisfy, below `t`, the backward mass equation `μ_j = L⁻¹ μ_{j+1} - m(E_j)`
(eq:rgfl-fixed-point-map l.13682–13689) and, at the levels `1 ≤ j + 1 ≤ t`,
`E_{j+1} = 𝓔_{j+1}(μ)|_{𝒞=0}` for the pair trajectory `𝓔(μ)` along `μ`, then the produced pairs
from `m_in = μ_0` are `(μ_j, 𝓔_j(μ))` for every `j ≤ t`. The step maps are the truncated ones of
the definitions (label RV130-f) and the extraction is its real part. -/
theorem chamberFlowPairProduced_eq_of_forward (t : ℕ) (μ : ℕ → ℝ)
    (E : ∀ j, chamberFlowSpace L m T K vK ε α κ j)
    (hm : ∀ j < t, μ j = (L : ℝ)⁻¹ * μ (j + 1) - chamberFlowMass L m T K vK ε α κ j (E j))
    (hE : ∀ j, j + 1 ≤ t → (E (j + 1)).1.1 = restrictZeroFamily _ _
      (chamberFlowPairActivity ρ L m T K vK ε α κ bE mbar p0 μ (j + 1)).1.1) :
    ∀ j ≤ t, chamberFlowPairProduced ρ L m T K vK ε α κ bE mbar p0 (μ 0) j =
      (μ j, chamberFlowPairActivity ρ L m T K vK ε α κ bE mbar p0 μ j) := by
  have hmass : ∀ j ≤ t, (chamberFlowPairMassExtraction L m T K vK ε α κ j
      (chamberFlowPairActivity ρ L m T K vK ε α κ bE mbar p0 μ j)).re =
      chamberFlowMass L m T K vK ε α κ j (E j) := by
    intro j hj
    cases j with
    | zero => exact Complex.zero_re
    | succ i => exact (re_chamberFlowPairMassExtraction_succ_eq_chamberFlowMass L m T K vK ε α κ i
        (E (i + 1)) _ (hE i hj)).1
  have hL0 : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne L)
  intro j hj
  induction j with
  | zero => rfl
  | succ j ih =>
    have hj' : j ≤ t := Nat.le_of_succ_le hj
    have h := ih hj'
    refine Prod.ext ?_ ?_
    · rw [chamberFlowPairProduced_fst_succ, h]
      dsimp only
      rw [hmass j hj', hm j hj, sub_add_cancel, ← mul_assoc, mul_inv_cancel₀ hL0, one_mul]
    · change chamberFlowPairStep ρ L m T K vK ε α κ bE mbar p0 j
          (chamberFlowPairProduced ρ L m T K vK ε α κ bE mbar p0 (μ 0) j).1
          (chamberFlowPairProduced ρ L m T K vK ε α κ bE mbar p0 (μ 0) j).2 =
        chamberFlowPairActivity ρ L m T K vK ε α κ bE mbar p0 μ (j + 1)
      rw [h, chamberFlowPairActivity_succ]

/-- **The produced vacua along a forward sequence with the restriction identity** (QED3.tex
31a47c5 thm:rgfl-terminal-zero-pair, proof l.13700–13708; eq:rgfl-coupling-recursion
l.13529–13531): under the hypotheses of `chamberFlowPairProduced_eq_of_forward` and the vacuum
recursion `v_{j+1} = L³(v_j + ε_v(E_j) + δε_j⁰)` below `t`, the produced vacua from
`(m_in, ε^v_in) = (μ_0, v_0)` are `v_j` for every `j ≤ t`. -/
theorem chamberFlowPairVacuum_eq_of_forward (t : ℕ) (μ : ℕ → ℝ)
    (E : ∀ j, chamberFlowSpace L m T K vK ε α κ j) (v : ℕ → ℝ)
    (hm : ∀ j < t, μ j = (L : ℝ)⁻¹ * μ (j + 1) - chamberFlowMass L m T K vK ε α κ j (E j))
    (hE : ∀ j, j + 1 ≤ t → (E (j + 1)).1.1 = restrictZeroFamily _ _
      (chamberFlowPairActivity ρ L m T K vK ε α κ bE mbar p0 μ (j + 1)).1.1)
    (hv : ∀ j < t, v (j + 1) = (L : ℝ) ^ 3 * (v j + (chamberFlowVacuum L m T K vK ε α κ j (E j) +
      sliceBoxEnergy (Fin 3) L κb (L ^ m * chamberFlowSide L m T K j)
        (depthLogCharge L vK (K - j) ^ p0)))) :
    ∀ j ≤ t, chamberFlowPairVacuum ρ L m T K vK ε α κ bE mbar p0 (μ 0) (v 0) j = v j := by
  have hvac : ∀ j ≤ t, (chamberFlowPairVacuumExtraction L m T K vK ε α κ j
      (chamberFlowPairActivity ρ L m T K vK ε α κ bE mbar p0 μ j)).re =
      chamberFlowVacuum L m T K vK ε α κ j (E j) := by
    intro j hj
    cases j with
    | zero => exact Complex.zero_re
    | succ i => exact (re_chamberFlowPairMassExtraction_succ_eq_chamberFlowMass L m T K vK ε α κ i
        (E (i + 1)) _ (hE i hj)).2
  have hP := chamberFlowPairProduced_eq_of_forward ρ L m T K vK ε α κ bE mbar p0 t μ E hm hE
  intro j hj
  induction j with
  | zero => rfl
  | succ j ih =>
    have hj' : j ≤ t := Nat.le_of_succ_le hj
    rw [chamberFlowPairVacuum_succ, ih hj', hP j hj']
    dsimp only
    rw [hvac j hj', hv j hj, add_assoc]

end Forward

section EveryRate

/-- WEAKER than the print, said first: the frame of
`exists_chargeCeiling_tunedFlowActivity_eq_restrictZero_of_rate` (for each rate `κ_d` and each `ε`
an existential threshold on the exponent `m` of the cube side `L^m`, for each `p₀` a charge
ceiling `ē` asked of `e_{k_*}`; the printed charge hypothesis at the stop and the hypotheses of
prop:rgfl-scales are hypotheses); the step maps of both trajectories are the truncated ones
(labels RV130-f, RV115-b) and the extractions are real parts. The rate is every rate of the window.

Label RV144-o. WHAT THIS STATEMENT IS: the identification sentence of the proof of
thm:rgfl-terminal-zero-pair (QED3.tex 31a47c5 l.13700–13705) and its consequence l.13706–13708, for
the carrier's produced recursion: the produced pairs and vacua from the tuned initial pair
`(m_0, v_0)` are the tuned ones up to the stop, so the produced mass and vacuum vanish at `k_*`
(l.13650–13651), and the produced vacua have the form eq:rgfl-backward-vacuum (l.13660–13666) with
the sources at the tuned activities. It is NOT the first sentence of the theorem (l.13648–13651) as
it stands: "controlled" (l.13547–13550: every `(m_j, 𝓔_j)` in `Ball_j^x(4)` and `|m_j| ≤ w_j^m` up
to the stop) is not in this statement, nor are the bounds eq:rgfl-tuned-bounds (l.13653–13659) for
the produced data. Both trajectories are built from the truncated step maps, and the equalities hold
whether or not a step is truncated. That no step below the stop is truncated at masses in the window
is (i)–(iii) of `exists_chargeCeiling_chamberFlowPairActivity_eq_castSide_of_rate`; the mass,
activity and vacuum bounds at the tuned data are the last conjunct of
`exists_chargeCeiling_chamberTunedFlowPair_spec_of_printed_zero_of_rate` (its level-zero premise by
`exists_chargeCeiling_chamberFlowLevelZero_printed_of_rate`); the bound of `‖𝓔_j‖^x` is
`exists_chargeCeiling_tunedFlowActivity_eq_restrictZero_of_rate`. Their composition with the first
conjunct here is not stated in this file. They are composed in
`exists_chargeCeiling_chamberFlowPairProduced_controlled_of_rate`. ORDER OF THE BINDERS: `ρ`, `L`,
`α`, the basis; the rate `κ_d`; `ε`; the threshold on `m` (eventually; it does not depend on `p₀`);
the cutoff exponent `p₀` (l.6237–6238, l.13354); the ceiling `ē`; then `r`, `T`, `K`, `v_K`, `m̄`,
`c`, `e`. The ceiling does not depend on `r`, `m̄` or `c`; the print fixes `r` and `p₀` before its
ceiling (l.13356–13363) and takes every `M = L^m ≥ L²` (l.13358–13359). HYPOTHESES ON `L`:
`4 ^ 8 ≤ L` and `2400 ≤ L ^ (1/8 - 3/400)` follow from the third,
`61 c_X K_pol L^{-3/8+6/200} ≤ 1/16` (the print's l.13377 at `c_fl = 61 c_X K_pol`, l.20876, with
`c_X = 54`, `K_pol = 72^{54}/36`): it gives `L^{69/200} ≥ 1464 · 72^{54}`, hence
`L^{47/400} > 72^{18}`. This implication is arithmetic and is not proved in this file.

**thm:rgfl-terminal-zero-pair, the identification of its proof at the produced data: the produced
trajectory from the tuned initial pair is the tuned trajectory** (QED3.tex 31a47c5 l.13647–13667,
proof l.13700–13708, with
prop:rgfl-continuation l.13602–13612): with `m_j`, `E_j` the tuned masses and activities and `v_j`
the tuned vacua of the fixed point at the stop `t = k_*`, the produced pairs from `m_in = m_0` are
`(m_j, 𝓔_j(m))` and the produced vacua from `(m_0, ε^v_in = v_0)` are `v_j`, for every `j ≤ k_*`;
so the produced trajectory has `m_{k_*} = 0` and `ε^v_{k_*} = 0`. Proof:
`chamberFlowPairProduced_eq_of_forward` and `chamberFlowPairVacuum_eq_of_forward` with the backward
mass equation and the vacuum recursion of
`exists_chargeCeiling_chamberTunedFlowPair_spec_of_printed_zero_of_rate` (its level-zero premise by
`exists_chargeCeiling_chamberFlowLevelZero_printed_of_rate`) and `E_{j+1} = 𝓔_{j+1}|_{𝒞=0}` from
`exists_chargeCeiling_tunedFlowActivity_eq_restrictZero_of_rate`; the smallest of the three
ceilings.

HYPOTHESES ON `L`: `4 ^ 8 ≤ L` and `2400 ≤ L ^ (1/8 - 3/400)` follow from the third,
`61 c_X K_pol L^{-3/8+6/200} ≤ 1/16` (the print's l.13377 at `c_fl = 61 c_X K_pol`, l.20876, with
`c_X = 54`, `K_pol = 72^{54}/36`): it gives `L^{69/200} ≥ 1464 · 72^{54}`, hence
`L^{47/400} > 72^{18}`. This implication is arithmetic and is not proved in this file. `1 - ε < α`
at the levels `≥ 1`, beside `1 - ε̄ < α < 1` with `ε̄ = 1/200` (l.20874, l.20879) and
`0 < ε ≤ 1/200` (l.13374): not decided against the print. -/
theorem exists_chargeCeiling_chamberFlowPairProduced_eq_tunedFlowMass_of_rate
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
    let v := tunedFlowVacuum t L (fun i ↦ chamberFlowVacuum L m T K vK ε α κd i (Ej i) +
      sliceBoxEnergy (Fin 3) L κb (L ^ m * chamberFlowSide L m T K i)
        (depthLogCharge L vK (K - i) ^ p0))
    (∀ j ≤ t, chamberFlowPairProduced ρ L m T K vK ε α κd bE mbar p0 (mj 0) j =
        (mj j, chamberFlowPairActivity ρ L m T K vK ε α κd bE mbar p0 mj j)) ∧
      (∀ j ≤ t, chamberFlowPairVacuum ρ L m T K vK ε α κd bE mbar p0 (mj 0) (v 0) j = v j) ∧
      (chamberFlowPairProduced ρ L m T K vK ε α κd bE mbar p0 (mj 0) t).1 = 0 ∧
      chamberFlowPairVacuum ρ L m T K vK ε α κd bE mbar p0 (mj 0) (v 0) t = 0 := by
  intro κd hκd1 hκd2 ε hε hεbar hα
  filter_upwards [exists_chargeCeiling_chamberFlowLevelZero_printed_of_rate hρ hρ1 L hL hL8 hα0 hα1
      bE hbE κd hκd1 hκd2 ε hε hεbar,
    exists_chargeCeiling_chamberTunedFlowPair_spec_of_printed_zero_of_rate hρ hρ1 L hL hL8 hL2400
      hα0 hα1 bE hbE hLfl κd hκd1 hκd2 ε hε hεbar hα,
    exists_chargeCeiling_tunedFlowActivity_eq_restrictZero_of_rate hρ hρ1 L hL hL8 hL2400 hα0 hα1
      bE hbE hLfl κd hκd1 hκd2 ε hε hεbar hα] with m HZ HT HR
  intro p0
  obtain ⟨ē₀, hē₀, H₀⟩ := HZ p0
  obtain ⟨ē₁, hē₁, H₁⟩ := HT p0
  obtain ⟨ē₂, hē₂, H₂⟩ := HR p0
  refine ⟨min (min ē₀ ē₁) ē₂, lt_min (lt_min hē₀ hē₁) hē₂,
    fun r T K vK mbar c e he hcharge hvK hr hscale h31 hT hK hc hp0 hmbar hstop ↦ ?_⟩
  have hR := H₂ r T K vK mbar c e he hcharge hvK hr hscale h31 hT hK hc hp0 hmbar
    (hstop.trans (min_le_right _ _))
  subst he
  have hvK1 : 1 ≤ vK := le_trans (by norm_num) hvK
  have hspec := H₁ r T K vK mbar c _
    (H₀ r T K vK mbar hvK1 hr hscale h31 hT hK hmbar
      (hstop.trans ((min_le_left _ _).trans (min_le_left _ _))))
    rfl hcharge hvK hr hscale h31 hT hK hc hp0 hmbar
    (hstop.trans ((min_le_left _ _).trans (min_le_right _ _)))
  dsimp only at hspec hR ⊢
  have hP := chamberFlowPairProduced_eq_of_forward ρ L m T K vK ε α κd bE mbar p0 _ _ _
    (fun j hj ↦ (hspec.2.2.2.2.1 j hj).1) hR.1
  have hV := chamberFlowPairVacuum_eq_of_forward ρ L m T K vK ε α κd bE mbar p0 _ _ _ _
    (fun j hj ↦ (hspec.2.2.2.2.1 j hj).1) hR.1 (fun j hj ↦ (hspec.2.2.2.2.1 j hj).2.2)
  refine ⟨hP, hV, ?_, ?_⟩
  · rw [hP _ le_rfl]
    exact hspec.2.1
  · rw [hV _ le_rfl]
    exact hspec.2.2.2.1

end EveryRate

end AbelianGauge
