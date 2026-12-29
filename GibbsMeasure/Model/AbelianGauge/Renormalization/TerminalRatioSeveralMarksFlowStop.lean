/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.TerminalRatioSeveralMarksPhotonSegment
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberFlowPairStopRemainder
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ProbeOneCellSeamConnectionDomain
public import GibbsMeasure.Model.AbelianGauge.Renormalization.LocalizationResummation
public import GibbsMeasure.Model.AbelianGauge.Renormalization.FamilyTrajectoryStopActivity

/-!
# prop:interacting-factor at several marks at the stop of the tuned flow

QED3.tex 31a47c5 prop:interacting-factor (l.18077–18107, proof l.18110–18130) at several marks,
at the stop level `k_*` of the tuned trajectory (l.13547–13550, thm:rgfl-terminal-zero-pair
l.13647–13664), with the activity input of lem:terminal-common-perturbation (l.14899–14902) taken
from the trajectory and the field rows at every mark along the segment of l.14879–14882.

* `AbelianGauge.exists_log_chamberTerminalDensity_twist_sum_mark_of_photon_segment_stopTorus`: the
  several-mark logarithm `𝒢(t; θ, A)` at the torus and the charge of a stop level, for any even
  activity with the activity bound (REDUCTION).
* `AbelianGauge.exists_log_chamberTerminalDensity_twist_sum_mark_of_photon_segment_flowStop`: the
  same at the stop of the tuned flow, the activity that of the trajectory (REDUCTION).
* `exists_log_chamberTerminalDensity_twist_sum_mark_of_photon_segment_mass_stopTorus`:
  the first item at any terminal mass with the mass bound of lem:terminal-common-perturbation
  (REDUCTION); the first item is its instance.
* `exists_log_chamberTerminalDensity_twist_sum_mark_of_photon_segment_projected_flowStop`:
  the same at a level of the trajectory run at the projected photon family, the activity and mass
  bounds discharged, the mass sequence in the window as a premise (REDUCTION).

## References

* QED3.tex 31a47c5: l.13547–13550, l.13647–13664, l.14826–14828, l.14878–14882, l.14899–14902,
  l.18077–18130.
-/

@[expose] public section

noncomputable section

open Finset Matrix ChamberDirac AffineSignedPerm LatticeGauge LatticeGauge.Abelian CubicalCell
open AbelianGauge.Extraction ExteriorAlgebra Filter Topology
open scoped NNReal Matrix.Norms.L2Operator

namespace AbelianGauge

open SimpleGraph EuclideanSpace Polymer CubicalCochain

/-- **prop:interacting-factor at several marks at the torus and the charge of a stop level, for
any even activity and any terminal mass with the activity and mass bounds: a REDUCTION** (QED3.tex
31a47c5 l.18094–18107 on `𝔻(r) × ℝ³ × S`; the activity and mass inputs of
lem:terminal-common-perturbation l.14899–14901, `‖𝓔‖ ≤ e_*^{1/4-7ε}` and `|m_*| ≤ e_*^{3/4-8ε}`,
as premises). Everything said in
`exists_log_chamberTerminalDensity_twist_sum_mark_of_photon_segment_stopTorus` but the mass: the
terminal mass `m_*` is a binder with the premise `‖m_*‖ ≤ q^{3/4-8ε}` in the place of the let-bound
mass `0`, so the statement holds at `m_* ≠ 0`, as at the reference stop of the print
(eq:rgfl-reference-terminal-input l.13807–13812, `|m_*| ≤ e_*^{3/4-8ε}/8`). WEAKER than the print,
said first: as that statement (the logarithm is chosen field by field, so no joint continuity in
`(t, θ, A)` is stated). PREMISES, named first: the activity bound, the leg weight and the mass bound
`‖m_*‖ ≤ q^{3/4-8ε}`; the others as in that statement. BINDER ORDER: as that statement, with
`∀ m_*` and its bound after the leg-weight premise. Proof:
`exists_log_chamberTerminalDensity_twist_sum_mark_of_photon_segment` at the mass `m_*`. The
mass-zero statement `exists_log_chamberTerminalDensity_twist_sum_mark_of_photon_segment_stopTorus`
is its instance. At the projected photon family the statement is
`exists_log_chamberTerminalDensity_twist_sum_mark_of_photon_segment_projected_flowStop`, proved,
as the tuned-flow statement
`exists_log_chamberTerminalDensity_twist_sum_mark_of_photon_segment_flowStop`, from
`exists_log_chamberTerminalDensity_twist_sum_mark_of_photon_segment` at the let-bound objects of
its level. No mass gap is claimed. -/
theorem exists_log_chamberTerminalDensity_twist_sum_mark_of_photon_segment_mass_stopTorus
    {ρ : ℝ}
    (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1)
    [∀ a b : ℕ, LinearOrder (ActivityLeg a b (Fin 2 ⊕ Fin 2))]
    [∀ c : ℕ, LinearOrder ((Fin 3 → ZMod c) × (Fin 2 ⊕ Fin 2))] :
    ∃ 𝒮H : ℝ, 1 ≤ 𝒮H ∧ ∃ M₀ : ℝ, ∃ cδ : ℝ, 0 < cδ ∧
    ∀ (L : ℕ) [NeZero L], Odd L → 1 < L → ∀ (m Tf K k₀ : ℕ) (vK : ℝ), 0 ≤ vK →
    let k : ℕ := k₀ + 1
    let N : ℕ := L * (L ^ m * chamberFlowSide L m Tf K k)
    let T : ℕ := L ^ k * N
    let hT : T = L ^ k * N := rfl
    let sc : ℕ := L ^ k * L ^ m
    let q : ℝ := Real.exp (-depthLogCharge L vK (K - k))
    let cube : ChamberSite T → Fin 3 → ZMod (L * chamberFlowSide L m Tf K k) :=
      fun x ↦ cubeIndex sc (L * chamberFlowSide L m Tf K k) x.1
    let Pol : Finset (Finset (Fin 3 → ZMod (L * chamberFlowSide L m Tf K k))) :=
      connectedPolymers (L * chamberFlowSide L m Tf K k)
    ∀ (𝓔 : Finset (Fin 3 → ZMod (L * chamberFlowSide L m Tf K k)) →
        (LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℂ) × (LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℂ) →
          ExteriorAlgebra ℂ (ActivityLeg T sc (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 → ℂ))
      (h𝓔 : ∀ X ζ, 𝓔 X ζ ∈ CliffordAlgebra.even (0 : QuadraticForm ℂ _)) (ε κ : ℝ)
      (h : ActivityLeg T sc (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 → ℝ)
      (dom : Set ((LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℂ) ×
        (LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℂ))),
    0 ≤ ε → Polymer.decay₀ ≤ κ →
    activityNorm h κ (Polymer.size (L * chamberFlowSide L m Tf K k)) dom 𝓔 ≤
      ENNReal.ofReal (q ^ (1 / 4 - 7 * ε)) →
    (∀ g, q ^ (-(1 / 4) + ε) ≤ h g) →
    ∀ mc : ℂ, ‖mc‖ ≤ q ^ (3 / 4 - 8 * ε) →
    ∀ (μk : ℝ) (_ : 0 < μk) (_ : μk ≤ 1)
    (αχ : Set.powersetCard (Fin 3) 1 → ℝ) (_ : αχ = fun _ ↦ Real.pi / q) (εv : ℂ)
    (𝔓 : Finset (Fin 3 → ZMod (L * chamberFlowSide L m Tf K k)) →
      (LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℂ) → ℂ)
    {σ : Type*} [Fintype σ] [DecidableEq σ] (c : σ → LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℂ)
    {r : ℝ} (_ : 0 < r) (S : Set (LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ))
    (_ : AnalyticOnNhd ℂ (fun t : σ → ℂ ↦ ∑ X ∈ Pol, 𝔓 X (fun l ↦ ∑ i, t i * c i l))
      (Metric.ball 0 r))
    (V : (Fin 3 → ℝ) → (LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ) → (σ → ℂ) →
      ExteriorAlgebra.WeightedEven
        (Pi.basisFun ℂ (((Fin 3 → ZMod N) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2)) 1)
    {M : ℝ} (_ : ∀ t ∈ Metric.ball (0 : σ → ℂ) r, ∀ l, ‖∑ i, t i * c i l‖ ≤ M)
    (_ : 12 * ((L : ℝ) ^ k * |q| * M) ≤ 1) (_ : 24 * ((L : ℝ) ^ k * |q| * M) ≤ μk)
    {𝒮₀ : ℝ}
    (_ : ∀ θ : Fin 3 → ℝ, (blockMajorantNorm (fun _ _ ↦ (1 : ℝ≥0))
        (fun a : ((Fin 3 → ZMod T) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2) ↦
          torusBlockIndex (L ^ k) N (siteCast hT a.1.1))
        (fun a : ((Fin 3 → ZMod T) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2) ↦
          torusBlockIndex (L ^ k) N (siteCast hT a.1.1))
        (blockedOperatorC (n := 2) (ZMod.torusCast T) chamberGamma
          ![6, 6 * √2, 6 * √2, 6] ρ (fun x ↦ torusBlockIndex (L ^ k) N (siteCast hT x))
          ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μk
          (linkPhaseC q (chamberSeamField T
            fun I ↦ (θ (Set.powersetCard.ofSingleton.symm I) + Real.pi) / q))
          (chamberSitePhase L k q (chamberSeamField T
            fun I ↦ (θ (Set.powersetCard.ofSingleton.symm I) + Real.pi) / q)))⁻¹ : ℝ) ≤ 𝒮₀)
    (_ : 146 * ((L : ℝ) ^ k * |q| * M) * 𝒮₀ ≤ 1 / 2)
    {C₀ cfl : ℝ}
    {𝒮 : ℝ} (_ : 1 ≤ 𝒮) (_ : 2 * 𝒮₀ ≤ 𝒮) {g₁ : ℝ}
    (_ : (blockPenaltyCoeff (L : ℝ) k)⁻¹ + 4 / μk ≤ g₁)
    {P : Finset (Fin 3 → ZMod N)} {εB : ℝ} (_ : 0 ≤ εB) (_ : 146 * εB * 𝒮 ≤ 1 / 2)
    (_ : 1 ≤ C₀) (_ : 226 * 𝒮 ^ 2 ≤ C₀ ^ 2)
    (_ : q ^ (1 / 4 - 9 * ε) ≤ 1 / 8)
    (_ : 0 ≤ cfl) (_ : 4 * C₀ * (N : ℝ) ^ 3 * g₁ ≤ q ^ (-(1 / 4) + ε))
    (_ : 4 * (2 * C₀ + Polymer.count₀ + 5 * cfl + 6) * (N : ℝ) ^ 3 ≤ q ^ (-ε))
    (_ : εB ≤ q ^ (1 - ε) / 2)
    {wt : ((Fin 3 → ZMod N) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2 → ℝ} [Fact (∀ g, 0 < wt g)]
    (_ : ∀ g, wt g = C₀⁻¹ * q ^ (-(1 / 4) + ε))
    (K' : ℕ) [NeZero K'] (_ : sc * K' = L ^ k * N) (_ : L ^ k ∣ sc)
    (_ : Odd (sc / L ^ k)) (_ : 3 * sc + L ^ k ≤ L ^ k * N) (_ : 4 * L ^ k < sc)
    (_ : M₀ * ((L ^ k : ℕ) : ℝ) ≤ sc) (_ : |q| * M * ((L ^ k : ℕ) : ℝ) ≤ cδ)
    (_ : ∀ θ : Fin 3 → ℝ, (blockMajorantNorm (fun _ _ ↦ (1 : ℝ≥0))
        (fun a : ((Fin 3 → ZMod T) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2) ↦
          torusBlockIndex (L ^ k) N (siteCast hT a.1.1))
        (fun a : ((Fin 3 → ZMod T) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2) ↦
          torusBlockIndex (L ^ k) N (siteCast hT a.1.1))
        (blockedOperatorC (n := 2) (ZMod.torusCast T) chamberGamma
          ![6, 6 * √2, 6 * √2, 6] ρ (fun x ↦ torusBlockIndex (L ^ k) N (siteCast hT x))
          ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μk
          (linkPhaseC q (chamberSeamField T
            (-fun I ↦ (θ (Set.powersetCard.ofSingleton.symm I) + Real.pi) / q)))
          (chamberSitePhase L k q (chamberSeamField T
            (-fun I ↦ (θ (Set.powersetCard.ofSingleton.symm I) + Real.pi) / q))))⁻¹ : ℝ) ≤
        𝒮₀)
    {θ₁ : ℝ} (_ : ∀ t ∈ Metric.ball (0 : σ → ℂ) r, ∀ l, |(∑ i, t i * c i l).im| ≤ θ₁)
    (_ : (L : ℝ) ^ k * |q| * θ₁ ≤ 1 / 4) (_ : |q| * (3 * sc * θ₁) ≤ 1)
    {Cr : ℝ} (_ : 𝒮H ≤ Cr) (_ : 2 * 𝒮 * Real.exp (3 * ((L : ℝ) ^ k * |q| * θ₁) / 2) ≤ Cr)
    (_ : 4 * Cr ≤ C₀)
    (_ : ∀ θ : Fin 3 → ℝ, ∀ A ∈ S,
      (∀ t, ExteriorAlgebra.WeightedEven.val _ 1 (V θ A t) = chamberStepInteraction ρ μk L k N
        sc hT cube q α αχ mc Pol 𝓔 (chamberPhotonField L k N hT
          (fun l ↦ A l + θ l.dir / (q * N))) (fun l ↦ ∑ i, t i * c i l)) ∧
      AnalyticOnNhd ℂ (V θ A) (Metric.ball 0 r) ∧
      (∀ x, bondChargeC (ZMod.torusCast T) (fun l ↦ Complex.I * q *
          (chamberPhotonField L k N hT (fun l ↦ A l + θ l.dir / (q * N)) -
            fun l' : LatticeLink (Fin 3 → ZMod T) (Fin 3) ↦ ((θ l'.dir / (q * T) : ℝ) : ℂ))
            (LatticeLink.equivCubicalCell.symm l)) x (Fin.last 3) ≠ 0 →
        torusBlockIndex (L ^ k) N (siteCast hT x.1) ∈ P ∧
          torusBlockIndex (L ^ k) N
            (siteCast hT (chamberNeighbor (ZMod.torusCast T) x (Fin.last 3)).1) ∈ P) ∧
      (∀ x, ‖bondChargeC (ZMod.torusCast T) (fun l ↦ Complex.I * q *
          (chamberPhotonField L k N hT (fun l ↦ A l + θ l.dir / (q * N)) -
            fun l' : LatticeLink (Fin 3 → ZMod T) (Fin 3) ↦ ((θ l'.dir / (q * T) : ℝ) : ℂ))
            (LatticeLink.equivCubicalCell.symm l)) x (Fin.last 3)‖ ≤
        ((L ^ k : ℕ) : ℝ)⁻¹ * εB) ∧
      (∀ x, ‖Complex.I * q * nestedPhaseMap (ZMod.torusCast T) L k ZMod.torusLift
          (fun b ↦ (chamberPhotonField L k N hT (fun l ↦ A l + θ l.dir / (q * N)) -
            fun l' : LatticeLink (Fin 3 → ZMod T) (Fin 3) ↦ ((θ l'.dir / (q * T) : ℝ) : ℂ))
            (LatticeLink.equivCubicalCell.symm b)) (x, 1)‖ ≤
        3 / 2 * εB * (if torusBlockIndex (L ^ k) N (siteCast hT x) ∈ P then 1 else 0)) ∧
      (∃ (g : (Fin 3 → ZMod K') → (Fin 3 → ZMod T) → ℝ) (δ : ℝ), 0 ≤ δ ∧
        δ * ((L ^ k : ℕ) : ℝ) ≤ cδ ∧ ∀ j x ν, x ∈ cubeSites sc K' (cubeNeighbours j) →
          |q * ((chamberPhotonField L k N hT (fun l ↦ A l + θ l.dir / (q * N)) ⟨x, ν⟩).re -
            θ ν / (q * T)) - (g j (x + Pi.single ν 1) - g j x)| ≤ δ) ∧
      ∀ t ∈ Metric.ball (0 : σ → ℂ) r,
        (chamberPhotonField L k N hT (fun l ↦ A l + θ l.dir / (q * N)),
          fun l ↦ ∑ i, t i * c i l) ∈ dom),
    ∃ G : (σ → ℂ) → (Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ) → ℂ,
      (∀ θ A, G 0 (θ, A) = 0) ∧ ∀ θ : Fin 3 → ℝ, ∀ A ∈ S,
        AnalyticOnNhd ℂ (fun t ↦ G t (θ, A)) (Metric.ball 0 r) ∧
        (∀ t : σ → ℂ, (∀ i, ‖t i‖ < r) →
          chamberTerminalDensity ρ μk L k N sc hT cube q α αχ εv mc Pol 𝔓 𝓔 h𝓔
              (fun l ↦ A l + θ l.dir / (q * N)) (fun l ↦ ∑ i, t i * c i l) =
            chamberTerminalDensity ρ μk L k N sc hT cube q α αχ εv mc Pol 𝔓 𝓔 h𝓔
              (fun l ↦ A l + θ l.dir / (q * N)) (fun l ↦ ∑ i, (0 : σ → ℂ) i * c i l) *
              Complex.exp (G t (θ, A))) ∧
        ∀ i : σ, ContinuousOn (fun u : ℂ ↦ G (Pi.single i u) (θ, A)) (Metric.ball 0 r) ∧
          ∀ u ∈ Metric.ball (0 : ℂ) r, Complex.exp (G (Pi.single i u) (θ, A)) =
            chamberTerminalDensity ρ μk L k N sc hT cube q α αχ εv mc Pol 𝔓 𝓔 h𝓔
                (fun l ↦ A l + θ l.dir / (q * N)) (fun l ↦ u * c i l) /
              chamberTerminalDensity ρ μk L k N sc hT cube q α αχ εv mc Pol 𝔓 𝓔 h𝓔
                (fun l ↦ A l + θ l.dir / (q * N)) (fun l ↦ 0 * c i l) := by
  obtain ⟨𝒮H, h𝒮H, M₀, cδ, hcδ, H⟩ :=
    exists_log_chamberTerminalDensity_twist_sum_mark_of_photon_segment hρ hρ1 hα0 hα1
  refine ⟨𝒮H, h𝒮H, M₀, cδ, hcδ, fun L _ hL hL1 m Tf K k₀ vK hv ↦ ?_⟩
  intro k N T hT sc q cube Pol
  have hq0 : 0 < q := Real.exp_pos _
  have hq1 : q ≤ 1 :=
    Real.exp_le_one_iff.2 (neg_nonpos.2 (hv.trans (le_depthLogCharge hL1.le _)))
  have hc0 : (0 : ℝ) ≤ Polymer.count₀ := by
    unfold Polymer.count₀
    positivity
  have hne : ∀ Z ∈ Pol, Z.Nonempty := fun Z hZ ↦ by
    obtain ⟨⟨x, hx⟩⟩ := (mem_connectedPolymers.1 hZ).nonempty
    exact ⟨x, Finset.mem_coe.1 hx⟩
  have hCb : (Fintype.card (Fin 3 → ZMod (L * chamberFlowSide L m Tf K k)) : ℝ) ≤
      (N : ℝ) ^ 3 := by
    rw [Fintype.card_fun, ZMod.card, Fintype.card_fin]
    have hle : L * chamberFlowSide L m Tf K k ≤ N :=
      Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ (pow_pos (NeZero.pos L) _))
    exact_mod_cast Nat.pow_le_pow_left hle 3
  intro 𝓔 h𝓔 ε κ h dom hε hκ hE hh mc hm μk hμ hμ1 αχ hαχ εv 𝔓 σ _ _ c r hr S h𝔓 V M hMc h𝔦 h𝔦μ 𝒮₀
    hS₀ hsm₀ C₀ cfl 𝒮 h𝒮 h2𝒮 g₁ hg₁ P εB hεB0 hsmall hC₀ hCK hs₃ hcfl hg hs₂ hεB wt _ hwt K' _ hNK
    hdvd hodd hN3 h4 hMsc h𝔦c hS' θ₁ hθim hθ₁ htr Cr hCH hCr hCr₀ hP
  exact H μk hμ hμ1 L hL hL1 k (Nat.le_add_left 1 k₀) N sc hT cube hq0.ne' αχ hαχ εv mc Pol 𝔓 𝓔
    h𝓔 c hr S h𝔓 V hMc h𝔦 h𝔦μ hS₀ hsm₀ hE hm h𝒮
    h2𝒮 hg₁ hεB0 hsmall hq0 hq1 hε hC₀ hCK hs₃ hcfl hg hs₂ hεB hh hne hc0
    (sum_connectedPolymers_exp_neg_mul_size_le _ hκ) hCb hwt K' hNK hdvd hodd hN3 h4 hMsc h𝔦c hS'
    hθim hθ₁ htr hCH hCr hCr₀ hP

/-- **prop:interacting-factor at several marks at the torus and the charge of a stop level, for
any even activity with the activity bound: a REDUCTION** (QED3.tex 31a47c5 l.18094–18107 on
`𝔻(r) × ℝ³ × S`; the activity input of lem:terminal-common-perturbation l.14899–14902 as a
premise). WEAKER than the print, said first: everything said first in
`exists_log_chamberTerminalDensity_twist_sum_mark_of_photon_segment` (the logarithm is chosen
field by field, so no joint continuity in `(t, θ, A)` is stated). PREMISES, named first: the
activity bound `‖𝓔‖_{h, κ, d, Dom} ≤ q^{1/4-7ε}` at the polymer size `d` of the cube torus and a
rate `κ ≥ κ₀`, the leg weight `h ≥ q^{-1/4+ε}`, `0 ≤ ε`, `v_K ≥ 0`, and those of
`exists_log_chamberTerminalDensity_twist_sum_mark_of_photon_segment` at the objects fixed below
except those listed as discharged (the reference mass `0 < μ_k ≤ 1`, the polymer weights `𝔓` with
their analyticity, the window `sc K' = L^k N`, and the field data on `S`, whose last conjunct
puts the photon field and the marks in `Dom`). FIXED by lets: `k = k₀ + 1`,
`N = L (L^m K'_k)` with `K'_k = L^{T_f + (K-k) - m - 1}`, `T = L^k N`, `sc = L^k L^m` with its
cube map, the charge `q = e^{-v̂_{K-k}}`, the mass `0` (l.13649–13650), and the connected polymers
of `(ℤ/L K'_k)³`. DISCHARGED: the mass bound; non-empty polymers; the cube count `card ≤ N³`; the
polymer sum at `c_κ = K_pol = count₀` (l.14826–14828, from `κ₀ ≤ κ`); `0 < q ≤ 1`, `q ≠ 0`,
`1 ≤ k`. BINDER ORDER (read off the statement): `∃ 𝒮_H, M₀, c_δ` (depending on `ρ` and `α`
only) before `L`; then `L`, `m`, `T_f`, `K`, `k₀`, `v_K`; the lets; the activity data; then the
premises in the order of `exists_log_chamberTerminalDensity_twist_sum_mark_of_photon_segment`.
Conclusion: verbatim that of `exists_log_chamberTerminalDensity_twist_sum_mark_of_photon_segment`
at these objects. -/
theorem exists_log_chamberTerminalDensity_twist_sum_mark_of_photon_segment_stopTorus {ρ : ℝ}
    (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1)
    [∀ a b : ℕ, LinearOrder (ActivityLeg a b (Fin 2 ⊕ Fin 2))]
    [∀ c : ℕ, LinearOrder ((Fin 3 → ZMod c) × (Fin 2 ⊕ Fin 2))] :
    ∃ 𝒮H : ℝ, 1 ≤ 𝒮H ∧ ∃ M₀ : ℝ, ∃ cδ : ℝ, 0 < cδ ∧
    ∀ (L : ℕ) [NeZero L], Odd L → 1 < L → ∀ (m Tf K k₀ : ℕ) (vK : ℝ), 0 ≤ vK →
    let k : ℕ := k₀ + 1
    let N : ℕ := L * (L ^ m * chamberFlowSide L m Tf K k)
    let T : ℕ := L ^ k * N
    let hT : T = L ^ k * N := rfl
    let sc : ℕ := L ^ k * L ^ m
    let q : ℝ := Real.exp (-depthLogCharge L vK (K - k))
    let cube : ChamberSite T → Fin 3 → ZMod (L * chamberFlowSide L m Tf K k) :=
      fun x ↦ cubeIndex sc (L * chamberFlowSide L m Tf K k) x.1
    let mc : ℂ := 0
    let Pol : Finset (Finset (Fin 3 → ZMod (L * chamberFlowSide L m Tf K k))) :=
      connectedPolymers (L * chamberFlowSide L m Tf K k)
    ∀ (𝓔 : Finset (Fin 3 → ZMod (L * chamberFlowSide L m Tf K k)) →
        (LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℂ) × (LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℂ) →
          ExteriorAlgebra ℂ (ActivityLeg T sc (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 → ℂ))
      (h𝓔 : ∀ X ζ, 𝓔 X ζ ∈ CliffordAlgebra.even (0 : QuadraticForm ℂ _)) (ε κ : ℝ)
      (h : ActivityLeg T sc (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 → ℝ)
      (dom : Set ((LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℂ) ×
        (LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℂ))),
    0 ≤ ε → Polymer.decay₀ ≤ κ →
    activityNorm h κ (Polymer.size (L * chamberFlowSide L m Tf K k)) dom 𝓔 ≤
      ENNReal.ofReal (q ^ (1 / 4 - 7 * ε)) →
    (∀ g, q ^ (-(1 / 4) + ε) ≤ h g) →
    ∀ (μk : ℝ) (_ : 0 < μk) (_ : μk ≤ 1)
    (αχ : Set.powersetCard (Fin 3) 1 → ℝ) (_ : αχ = fun _ ↦ Real.pi / q) (εv : ℂ)
    (𝔓 : Finset (Fin 3 → ZMod (L * chamberFlowSide L m Tf K k)) →
      (LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℂ) → ℂ)
    {σ : Type*} [Fintype σ] [DecidableEq σ] (c : σ → LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℂ)
    {r : ℝ} (_ : 0 < r) (S : Set (LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ))
    (_ : AnalyticOnNhd ℂ (fun t : σ → ℂ ↦ ∑ X ∈ Pol, 𝔓 X (fun l ↦ ∑ i, t i * c i l))
      (Metric.ball 0 r))
    (V : (Fin 3 → ℝ) → (LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ) → (σ → ℂ) →
      ExteriorAlgebra.WeightedEven
        (Pi.basisFun ℂ (((Fin 3 → ZMod N) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2)) 1)
    {M : ℝ} (_ : ∀ t ∈ Metric.ball (0 : σ → ℂ) r, ∀ l, ‖∑ i, t i * c i l‖ ≤ M)
    (_ : 12 * ((L : ℝ) ^ k * |q| * M) ≤ 1) (_ : 24 * ((L : ℝ) ^ k * |q| * M) ≤ μk)
    {𝒮₀ : ℝ}
    (_ : ∀ θ : Fin 3 → ℝ, (blockMajorantNorm (fun _ _ ↦ (1 : ℝ≥0))
        (fun a : ((Fin 3 → ZMod T) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2) ↦
          torusBlockIndex (L ^ k) N (siteCast hT a.1.1))
        (fun a : ((Fin 3 → ZMod T) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2) ↦
          torusBlockIndex (L ^ k) N (siteCast hT a.1.1))
        (blockedOperatorC (n := 2) (ZMod.torusCast T) chamberGamma
          ![6, 6 * √2, 6 * √2, 6] ρ (fun x ↦ torusBlockIndex (L ^ k) N (siteCast hT x))
          ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μk
          (linkPhaseC q (chamberSeamField T
            fun I ↦ (θ (Set.powersetCard.ofSingleton.symm I) + Real.pi) / q))
          (chamberSitePhase L k q (chamberSeamField T
            fun I ↦ (θ (Set.powersetCard.ofSingleton.symm I) + Real.pi) / q)))⁻¹ : ℝ) ≤ 𝒮₀)
    (_ : 146 * ((L : ℝ) ^ k * |q| * M) * 𝒮₀ ≤ 1 / 2)
    {C₀ cfl : ℝ}
    {𝒮 : ℝ} (_ : 1 ≤ 𝒮) (_ : 2 * 𝒮₀ ≤ 𝒮) {g₁ : ℝ}
    (_ : (blockPenaltyCoeff (L : ℝ) k)⁻¹ + 4 / μk ≤ g₁)
    {P : Finset (Fin 3 → ZMod N)} {εB : ℝ} (_ : 0 ≤ εB) (_ : 146 * εB * 𝒮 ≤ 1 / 2)
    (_ : 1 ≤ C₀) (_ : 226 * 𝒮 ^ 2 ≤ C₀ ^ 2)
    (_ : q ^ (1 / 4 - 9 * ε) ≤ 1 / 8)
    (_ : 0 ≤ cfl) (_ : 4 * C₀ * (N : ℝ) ^ 3 * g₁ ≤ q ^ (-(1 / 4) + ε))
    (_ : 4 * (2 * C₀ + Polymer.count₀ + 5 * cfl + 6) * (N : ℝ) ^ 3 ≤ q ^ (-ε))
    (_ : εB ≤ q ^ (1 - ε) / 2)
    {wt : ((Fin 3 → ZMod N) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2 → ℝ} [Fact (∀ g, 0 < wt g)]
    (_ : ∀ g, wt g = C₀⁻¹ * q ^ (-(1 / 4) + ε))
    (K' : ℕ) [NeZero K'] (_ : sc * K' = L ^ k * N) (_ : L ^ k ∣ sc)
    (_ : Odd (sc / L ^ k)) (_ : 3 * sc + L ^ k ≤ L ^ k * N) (_ : 4 * L ^ k < sc)
    (_ : M₀ * ((L ^ k : ℕ) : ℝ) ≤ sc) (_ : |q| * M * ((L ^ k : ℕ) : ℝ) ≤ cδ)
    (_ : ∀ θ : Fin 3 → ℝ, (blockMajorantNorm (fun _ _ ↦ (1 : ℝ≥0))
        (fun a : ((Fin 3 → ZMod T) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2) ↦
          torusBlockIndex (L ^ k) N (siteCast hT a.1.1))
        (fun a : ((Fin 3 → ZMod T) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2) ↦
          torusBlockIndex (L ^ k) N (siteCast hT a.1.1))
        (blockedOperatorC (n := 2) (ZMod.torusCast T) chamberGamma
          ![6, 6 * √2, 6 * √2, 6] ρ (fun x ↦ torusBlockIndex (L ^ k) N (siteCast hT x))
          ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μk
          (linkPhaseC q (chamberSeamField T
            (-fun I ↦ (θ (Set.powersetCard.ofSingleton.symm I) + Real.pi) / q)))
          (chamberSitePhase L k q (chamberSeamField T
            (-fun I ↦ (θ (Set.powersetCard.ofSingleton.symm I) + Real.pi) / q))))⁻¹ : ℝ) ≤
        𝒮₀)
    {θ₁ : ℝ} (_ : ∀ t ∈ Metric.ball (0 : σ → ℂ) r, ∀ l, |(∑ i, t i * c i l).im| ≤ θ₁)
    (_ : (L : ℝ) ^ k * |q| * θ₁ ≤ 1 / 4) (_ : |q| * (3 * sc * θ₁) ≤ 1)
    {Cr : ℝ} (_ : 𝒮H ≤ Cr) (_ : 2 * 𝒮 * Real.exp (3 * ((L : ℝ) ^ k * |q| * θ₁) / 2) ≤ Cr)
    (_ : 4 * Cr ≤ C₀)
    (_ : ∀ θ : Fin 3 → ℝ, ∀ A ∈ S,
      (∀ t, ExteriorAlgebra.WeightedEven.val _ 1 (V θ A t) = chamberStepInteraction ρ μk L k N
        sc hT cube q α αχ mc Pol 𝓔 (chamberPhotonField L k N hT
          (fun l ↦ A l + θ l.dir / (q * N))) (fun l ↦ ∑ i, t i * c i l)) ∧
      AnalyticOnNhd ℂ (V θ A) (Metric.ball 0 r) ∧
      (∀ x, bondChargeC (ZMod.torusCast T) (fun l ↦ Complex.I * q *
          (chamberPhotonField L k N hT (fun l ↦ A l + θ l.dir / (q * N)) -
            fun l' : LatticeLink (Fin 3 → ZMod T) (Fin 3) ↦ ((θ l'.dir / (q * T) : ℝ) : ℂ))
            (LatticeLink.equivCubicalCell.symm l)) x (Fin.last 3) ≠ 0 →
        torusBlockIndex (L ^ k) N (siteCast hT x.1) ∈ P ∧
          torusBlockIndex (L ^ k) N
            (siteCast hT (chamberNeighbor (ZMod.torusCast T) x (Fin.last 3)).1) ∈ P) ∧
      (∀ x, ‖bondChargeC (ZMod.torusCast T) (fun l ↦ Complex.I * q *
          (chamberPhotonField L k N hT (fun l ↦ A l + θ l.dir / (q * N)) -
            fun l' : LatticeLink (Fin 3 → ZMod T) (Fin 3) ↦ ((θ l'.dir / (q * T) : ℝ) : ℂ))
            (LatticeLink.equivCubicalCell.symm l)) x (Fin.last 3)‖ ≤
        ((L ^ k : ℕ) : ℝ)⁻¹ * εB) ∧
      (∀ x, ‖Complex.I * q * nestedPhaseMap (ZMod.torusCast T) L k ZMod.torusLift
          (fun b ↦ (chamberPhotonField L k N hT (fun l ↦ A l + θ l.dir / (q * N)) -
            fun l' : LatticeLink (Fin 3 → ZMod T) (Fin 3) ↦ ((θ l'.dir / (q * T) : ℝ) : ℂ))
            (LatticeLink.equivCubicalCell.symm b)) (x, 1)‖ ≤
        3 / 2 * εB * (if torusBlockIndex (L ^ k) N (siteCast hT x) ∈ P then 1 else 0)) ∧
      (∃ (g : (Fin 3 → ZMod K') → (Fin 3 → ZMod T) → ℝ) (δ : ℝ), 0 ≤ δ ∧
        δ * ((L ^ k : ℕ) : ℝ) ≤ cδ ∧ ∀ j x ν, x ∈ cubeSites sc K' (cubeNeighbours j) →
          |q * ((chamberPhotonField L k N hT (fun l ↦ A l + θ l.dir / (q * N)) ⟨x, ν⟩).re -
            θ ν / (q * T)) - (g j (x + Pi.single ν 1) - g j x)| ≤ δ) ∧
      ∀ t ∈ Metric.ball (0 : σ → ℂ) r,
        (chamberPhotonField L k N hT (fun l ↦ A l + θ l.dir / (q * N)),
          fun l ↦ ∑ i, t i * c i l) ∈ dom),
    ∃ G : (σ → ℂ) → (Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ) → ℂ,
      (∀ θ A, G 0 (θ, A) = 0) ∧ ∀ θ : Fin 3 → ℝ, ∀ A ∈ S,
        AnalyticOnNhd ℂ (fun t ↦ G t (θ, A)) (Metric.ball 0 r) ∧
        (∀ t : σ → ℂ, (∀ i, ‖t i‖ < r) →
          chamberTerminalDensity ρ μk L k N sc hT cube q α αχ εv mc Pol 𝔓 𝓔 h𝓔
              (fun l ↦ A l + θ l.dir / (q * N)) (fun l ↦ ∑ i, t i * c i l) =
            chamberTerminalDensity ρ μk L k N sc hT cube q α αχ εv mc Pol 𝔓 𝓔 h𝓔
              (fun l ↦ A l + θ l.dir / (q * N)) (fun l ↦ ∑ i, (0 : σ → ℂ) i * c i l) *
              Complex.exp (G t (θ, A))) ∧
        ∀ i : σ, ContinuousOn (fun u : ℂ ↦ G (Pi.single i u) (θ, A)) (Metric.ball 0 r) ∧
          ∀ u ∈ Metric.ball (0 : ℂ) r, Complex.exp (G (Pi.single i u) (θ, A)) =
            chamberTerminalDensity ρ μk L k N sc hT cube q α αχ εv mc Pol 𝔓 𝓔 h𝓔
                (fun l ↦ A l + θ l.dir / (q * N)) (fun l ↦ u * c i l) /
              chamberTerminalDensity ρ μk L k N sc hT cube q α αχ εv mc Pol 𝔓 𝓔 h𝓔
                (fun l ↦ A l + θ l.dir / (q * N)) (fun l ↦ 0 * c i l) := by
  obtain ⟨𝒮H, h𝒮H, M₀, cδ, hcδ, H⟩ :=
    exists_log_chamberTerminalDensity_twist_sum_mark_of_photon_segment_mass_stopTorus hρ hρ1
      hα0 hα1
  refine ⟨𝒮H, h𝒮H, M₀, cδ, hcδ, fun L _ hL hL1 m Tf K k₀ vK hv ↦ ?_⟩
  intro k N T hT sc q cube mc Pol 𝓔 h𝓔 ε κ h dom hε hκ hE hh
  have hq0 : 0 ≤ q := (Real.exp_pos _).le
  exact H L hL hL1 m Tf K k₀ vK hv 𝓔 h𝓔 ε κ h dom hε hκ hE hh mc
    (norm_zero.trans_le (Real.rpow_nonneg hq0 _))

/-- **prop:interacting-factor at several marks at the stop of the tuned flow, with the activity
input from the trajectory and the field rows at every mark along the segment: a REDUCTION**
(QED3.tex 31a47c5 l.18094–18107 on `𝔻(r) × ℝ³ × S` at the stop level `k_*` of the tuned
trajectory, l.13547–13550, l.13647–13664; the activity input of lem:terminal-common-perturbation
l.14899–14902). WEAKER than the print, said first: everything said first in
`exists_log_chamberTerminalDensity_twist_sum_mark_of_photon_segment_stopTorus` (the logarithm is
chosen field by field, so no joint continuity in `(t, θ, A)` is stated), and the frame of
`exists_chargeCeiling_flowStop_activityNorm_le_printedUnits` with its weaker-than-print items
(odd `L` with `4^8 ≤ L` and `2400 ≤ L^{1/8-3/400}`, `0 < ε ≤ 1/200`, `1 - ε < α`, an eventual
cube exponent `m`, one existential ceiling `ē`). PREMISES, named first: those of
`exists_log_chamberTerminalDensity_twist_sum_mark_of_photon_segment_stopTorus` that the frame does
not give: the reference mass `0 < μ_k ≤ 1`, the polymer weights `𝔓` with their analyticity in the
marks, the window `sc K' = L^k N`, and at every real twist and every `A ∈ S` the field data, whose
last conjunct puts the photon field and the marks in the connection domain `Dom_{k_*}` of the
activity (l.14878–14880). FIXED by lets: those of
`exists_log_chamberTerminalDensity_twist_sum_mark_of_photon_segment_stopTorus` at `k₀ + 1 = k_*`
(the charge `q = e_{k_*}`, the mass `m_{k_*} = 0` of l.13649–13650), the activity the extension by
zero of the pair activity of the tuned trajectory at the level `k_*`, and `Dom_{k_*}`.
DISCHARGED: the activity bound `‖𝓔‖ ≤ e_*^{1/4-7ε}` at the leg weight `(e_*^{-1/4},
e_*^{-1/4+ε})`, the rate `κ_d` and the polymer size, and the leg weight (the frame); the mass
bound; non-empty polymers; the cube count `card ≤ N³`; the polymer sum at `c_κ = K_pol = count₀`
(l.14826–14828, from `κ₀ ≤ κ_d`); `0 < e_* ≤ 1`, `q ≠ 0`, `0 ≤ ε`, `1 < L`, `1 ≤ k`. The order
families on the first legs and on the sites enter only the activity of the trajectory; they are
one explicit argument `o`, a pair and not an instance, so that the operators of the statement are
elaborated with the instances of
`exists_log_chamberTerminalDensity_twist_sum_mark_of_photon_segment_stopTorus`. BINDER ORDER (read
off the statement): `∃ 𝒮_H, M₀, c_δ` (depending on `ρ` and `α` only) before `L`; the frame; `k₀`;
the lets; then the premises in the order of
`exists_log_chamberTerminalDensity_twist_sum_mark_of_photon_segment_stopTorus`. Conclusion:
verbatim that of `exists_log_chamberTerminalDensity_twist_sum_mark_of_photon_segment` at these
objects. -/
theorem exists_log_chamberTerminalDensity_twist_sum_mark_of_photon_segment_flowStop {ρ : ℝ}
    (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1)
    [∀ a b : ℕ, LinearOrder (ActivityLeg a b (Fin 2 ⊕ Fin 2))]
    [∀ c : ℕ, LinearOrder ((Fin 3 → ZMod c) × (Fin 2 ⊕ Fin 2))]
    (o : (∀ a b c : ℕ, LinearOrder (FirstLeg a b (Fin 2 ⊕ Fin 2) (Fin 3 → ZMod c))) ×
      (∀ c : ℕ, LinearOrder (ChamberSite c × (Fin 2 ⊕ Fin 2)))) :
    ∃ 𝒮H : ℝ, 1 ≤ 𝒮H ∧ ∃ M₀ : ℝ, ∃ cδ : ℝ, 0 < cδ ∧
    ∀ (L : ℕ) [NeZero L], Odd L → 4 ^ 8 ≤ L → 2400 ≤ (L : ℝ) ^ ((1 : ℝ) / 8 - 3 / 400) →
    ∀ {κb : Type*} [Fintype κb] (bE : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L)),
    IsReflectionEigenbasis bE →
    61 * (sizeConst * count₀) * (L : ℝ) ^ (-(3 / 8 : ℝ) + 6 / 200) ≤ 1 / 16 →
    ∀ κd : ℝ, 7 * decay₀ + 7 ≤ κd → κd ≤ L * (κd - 6 * decay₀ - 4) - 1 →
    ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 200 → 1 - ε < α →
    ∀ᶠ m in atTop, ∀ p0 : ℝ, ∃ ē : ℝ, 0 < ē ∧
    ∀ (rf Tf K : ℕ) (vK mbar cf : ℝ),
    (cf + 2) * Real.exp (-depthLogCharge L vK (K - stopLevel L m rf Tf K vK)) ^ ε ≤
      (1 - (L : ℝ) ^ (-ε / 2)) / 16 →
    15 ≤ vK → 2 ≤ rf → (∀ v ≥ vK, (1 + 3 * Real.log L / (2 * v)) ^ rf < L) →
    (31 * L + 16 : ℝ) < vK ^ rf → depthSizeIndex L m rf Tf vK 0 ≤ 0 →
    stopDepth L m rf Tf vK < K → 61 * (sizeConst * count₀) ≤ cf → 1 ≤ p0 → 0 < mbar →
    Real.exp (-depthLogCharge L vK (K - stopLevel L m rf Tf K vK)) ≤ ē →
    ∀ k₀ : ℕ, k₀ + 1 = stopLevel L m rf Tf K vK →
    let k : ℕ := k₀ + 1
    let N : ℕ := L * (L ^ m * chamberFlowSide L m Tf K k)
    let T : ℕ := L ^ k * N
    let hT : T = L ^ k * N := rfl
    let sc : ℕ := L ^ k * L ^ m
    let q : ℝ := Real.exp (-depthLogCharge L vK (K - (k₀ + 1)))
    let cube : ChamberSite T → Fin 3 → ZMod (L * chamberFlowSide L m Tf K k) :=
      fun x ↦ cubeIndex sc (L * chamberFlowSide L m Tf K k) x.1
    let mc : ℂ := 0
    let Pol : Finset (Finset (Fin 3 → ZMod (L * chamberFlowSide L m Tf K k))) :=
      connectedPolymers (L * chamberFlowSide L m Tf K k)
    let 𝓔 : Finset (Fin 3 → ZMod (L * chamberFlowSide L m Tf K (k₀ + 1))) →
        (LatticeLink (Fin 3 → ZMod (L ^ (k₀ + 1) * (L * (L ^ m * chamberFlowSide L m Tf K
          (k₀ + 1))))) (Fin 3) → ℂ) ×
          (LatticeLink (Fin 3 → ZMod (L ^ (k₀ + 1) * (L * (L ^ m * chamberFlowSide L m Tf K
            (k₀ + 1))))) (Fin 3) → ℂ) →
          ExteriorAlgebra ℂ (ActivityLeg (L ^ (k₀ + 1) * (L * (L ^ m * chamberFlowSide L m Tf K
            (k₀ + 1)))) sc (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 → ℂ) :=
      letI := o.1; letI := o.2;
      extendFamily _ (chamberFlowPairActivity ρ L m Tf K vK ε α κd bE mbar p0
        (tunedFlowMass (stopLevel L m rf Tf K vK) L
          (fun i ↦ Real.exp (-depthLogCharge L vK (K - i)) ^ (3 / 4 - 8 * ε))
          (fun i ↦ Real.exp (-depthLogCharge L vK (K - i)) ^ (1 / 4 - 7 * ε))
          (chamberFlowMass L m Tf K vK ε α κd) (chamberFlowStep ρ L m Tf K vK ε α κd bE mbar p0))
        (k₀ + 1)).1.1
    let h𝓔 : ∀ X ζ, 𝓔 X ζ ∈ CliffordAlgebra.even (0 : QuadraticForm ℂ _) :=
      letI := o.1; letI := o.2;
      extendFamily_mem_even_of_mem_chamberActivitySpace
        (chamberRealActivitySpace.val_mem_chamberActivitySpace _)
    let dom : Set ((LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℂ) ×
        (LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℂ)) :=
      connectionDomain (ι := Fin 3) (L ^ (k₀ + 1))
        (L * (L ^ m * chamberFlowSide L m Tf K (k₀ + 1))) (L ^ m) ((L : ℝ) * ((L ^ m : ℕ) : ℝ)) α
        (connectionThreshold q ε 1) (connectionThreshold q ε 2) (connectionThreshold q ε 3)
        (q ^ (-1 + 2 * ε)) (q ^ (-1 + 3 * ε))
    ∀ (μk : ℝ) (_ : 0 < μk) (_ : μk ≤ 1)
    (αχ : Set.powersetCard (Fin 3) 1 → ℝ) (_ : αχ = fun _ ↦ Real.pi / q) (εv : ℂ)
    (𝔓 : Finset (Fin 3 → ZMod (L * chamberFlowSide L m Tf K k)) →
      (LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℂ) → ℂ)
    {σ : Type*} [Fintype σ] [DecidableEq σ] (c : σ → LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℂ)
    {r : ℝ} (_ : 0 < r) (S : Set (LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ))
    (_ : AnalyticOnNhd ℂ (fun t : σ → ℂ ↦ ∑ X ∈ Pol, 𝔓 X (fun l ↦ ∑ i, t i * c i l))
      (Metric.ball 0 r))
    (V : (Fin 3 → ℝ) → (LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ) → (σ → ℂ) →
      ExteriorAlgebra.WeightedEven
        (Pi.basisFun ℂ (((Fin 3 → ZMod N) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2)) 1)
    {M : ℝ} (_ : ∀ t ∈ Metric.ball (0 : σ → ℂ) r, ∀ l, ‖∑ i, t i * c i l‖ ≤ M)
    (_ : 12 * ((L : ℝ) ^ k * |q| * M) ≤ 1) (_ : 24 * ((L : ℝ) ^ k * |q| * M) ≤ μk)
    {𝒮₀ : ℝ}
    (_ : ∀ θ : Fin 3 → ℝ, (blockMajorantNorm (fun _ _ ↦ (1 : ℝ≥0))
        (fun a : ((Fin 3 → ZMod T) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2) ↦
          torusBlockIndex (L ^ k) N (siteCast hT a.1.1))
        (fun a : ((Fin 3 → ZMod T) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2) ↦
          torusBlockIndex (L ^ k) N (siteCast hT a.1.1))
        (blockedOperatorC (n := 2) (ZMod.torusCast T) chamberGamma
          ![6, 6 * √2, 6 * √2, 6] ρ (fun x ↦ torusBlockIndex (L ^ k) N (siteCast hT x))
          ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μk
          (linkPhaseC q (chamberSeamField T
            fun I ↦ (θ (Set.powersetCard.ofSingleton.symm I) + Real.pi) / q))
          (chamberSitePhase L k q (chamberSeamField T
            fun I ↦ (θ (Set.powersetCard.ofSingleton.symm I) + Real.pi) / q)))⁻¹ : ℝ) ≤ 𝒮₀)
    (_ : 146 * ((L : ℝ) ^ k * |q| * M) * 𝒮₀ ≤ 1 / 2)
    {C₀ cfl : ℝ}
    {𝒮 : ℝ} (_ : 1 ≤ 𝒮) (_ : 2 * 𝒮₀ ≤ 𝒮) {g₁ : ℝ}
    (_ : (blockPenaltyCoeff (L : ℝ) k)⁻¹ + 4 / μk ≤ g₁)
    {P : Finset (Fin 3 → ZMod N)} {εB : ℝ} (_ : 0 ≤ εB) (_ : 146 * εB * 𝒮 ≤ 1 / 2)
    (_ : 1 ≤ C₀) (_ : 226 * 𝒮 ^ 2 ≤ C₀ ^ 2)
    (_ : q ^ (1 / 4 - 9 * ε) ≤ 1 / 8)
    (_ : 0 ≤ cfl) (_ : 4 * C₀ * (N : ℝ) ^ 3 * g₁ ≤ q ^ (-(1 / 4) + ε))
    (_ : 4 * (2 * C₀ + Polymer.count₀ + 5 * cfl + 6) * (N : ℝ) ^ 3 ≤ q ^ (-ε))
    (_ : εB ≤ q ^ (1 - ε) / 2)
    {wt : ((Fin 3 → ZMod N) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2 → ℝ} [Fact (∀ g, 0 < wt g)]
    (_ : ∀ g, wt g = C₀⁻¹ * q ^ (-(1 / 4) + ε))
    (K' : ℕ) [NeZero K'] (_ : sc * K' = L ^ k * N) (_ : L ^ k ∣ sc)
    (_ : Odd (sc / L ^ k)) (_ : 3 * sc + L ^ k ≤ L ^ k * N) (_ : 4 * L ^ k < sc)
    (_ : M₀ * ((L ^ k : ℕ) : ℝ) ≤ sc) (_ : |q| * M * ((L ^ k : ℕ) : ℝ) ≤ cδ)
    (_ : ∀ θ : Fin 3 → ℝ, (blockMajorantNorm (fun _ _ ↦ (1 : ℝ≥0))
        (fun a : ((Fin 3 → ZMod T) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2) ↦
          torusBlockIndex (L ^ k) N (siteCast hT a.1.1))
        (fun a : ((Fin 3 → ZMod T) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2) ↦
          torusBlockIndex (L ^ k) N (siteCast hT a.1.1))
        (blockedOperatorC (n := 2) (ZMod.torusCast T) chamberGamma
          ![6, 6 * √2, 6 * √2, 6] ρ (fun x ↦ torusBlockIndex (L ^ k) N (siteCast hT x))
          ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μk
          (linkPhaseC q (chamberSeamField T
            (-fun I ↦ (θ (Set.powersetCard.ofSingleton.symm I) + Real.pi) / q)))
          (chamberSitePhase L k q (chamberSeamField T
            (-fun I ↦ (θ (Set.powersetCard.ofSingleton.symm I) + Real.pi) / q))))⁻¹ : ℝ) ≤
        𝒮₀)
    {θ₁ : ℝ} (_ : ∀ t ∈ Metric.ball (0 : σ → ℂ) r, ∀ l, |(∑ i, t i * c i l).im| ≤ θ₁)
    (_ : (L : ℝ) ^ k * |q| * θ₁ ≤ 1 / 4) (_ : |q| * (3 * sc * θ₁) ≤ 1)
    {Cr : ℝ} (_ : 𝒮H ≤ Cr) (_ : 2 * 𝒮 * Real.exp (3 * ((L : ℝ) ^ k * |q| * θ₁) / 2) ≤ Cr)
    (_ : 4 * Cr ≤ C₀)
    (_ : ∀ θ : Fin 3 → ℝ, ∀ A ∈ S,
      (∀ t, ExteriorAlgebra.WeightedEven.val _ 1 (V θ A t) = chamberStepInteraction ρ μk L k N
        sc hT cube q α αχ mc Pol 𝓔 (chamberPhotonField L k N hT
          (fun l ↦ A l + θ l.dir / (q * N))) (fun l ↦ ∑ i, t i * c i l)) ∧
      AnalyticOnNhd ℂ (V θ A) (Metric.ball 0 r) ∧
      (∀ x, bondChargeC (ZMod.torusCast T) (fun l ↦ Complex.I * q *
          (chamberPhotonField L k N hT (fun l ↦ A l + θ l.dir / (q * N)) -
            fun l' : LatticeLink (Fin 3 → ZMod T) (Fin 3) ↦ ((θ l'.dir / (q * T) : ℝ) : ℂ))
            (LatticeLink.equivCubicalCell.symm l)) x (Fin.last 3) ≠ 0 →
        torusBlockIndex (L ^ k) N (siteCast hT x.1) ∈ P ∧
          torusBlockIndex (L ^ k) N
            (siteCast hT (chamberNeighbor (ZMod.torusCast T) x (Fin.last 3)).1) ∈ P) ∧
      (∀ x, ‖bondChargeC (ZMod.torusCast T) (fun l ↦ Complex.I * q *
          (chamberPhotonField L k N hT (fun l ↦ A l + θ l.dir / (q * N)) -
            fun l' : LatticeLink (Fin 3 → ZMod T) (Fin 3) ↦ ((θ l'.dir / (q * T) : ℝ) : ℂ))
            (LatticeLink.equivCubicalCell.symm l)) x (Fin.last 3)‖ ≤
        ((L ^ k : ℕ) : ℝ)⁻¹ * εB) ∧
      (∀ x, ‖Complex.I * q * nestedPhaseMap (ZMod.torusCast T) L k ZMod.torusLift
          (fun b ↦ (chamberPhotonField L k N hT (fun l ↦ A l + θ l.dir / (q * N)) -
            fun l' : LatticeLink (Fin 3 → ZMod T) (Fin 3) ↦ ((θ l'.dir / (q * T) : ℝ) : ℂ))
            (LatticeLink.equivCubicalCell.symm b)) (x, 1)‖ ≤
        3 / 2 * εB * (if torusBlockIndex (L ^ k) N (siteCast hT x) ∈ P then 1 else 0)) ∧
      (∃ (g : (Fin 3 → ZMod K') → (Fin 3 → ZMod T) → ℝ) (δ : ℝ), 0 ≤ δ ∧
        δ * ((L ^ k : ℕ) : ℝ) ≤ cδ ∧ ∀ j x ν, x ∈ cubeSites sc K' (cubeNeighbours j) →
          |q * ((chamberPhotonField L k N hT (fun l ↦ A l + θ l.dir / (q * N)) ⟨x, ν⟩).re -
            θ ν / (q * T)) - (g j (x + Pi.single ν 1) - g j x)| ≤ δ) ∧
      ∀ t ∈ Metric.ball (0 : σ → ℂ) r,
        (chamberPhotonField L k N hT (fun l ↦ A l + θ l.dir / (q * N)),
          fun l ↦ ∑ i, t i * c i l) ∈ dom),
    ∃ G : (σ → ℂ) → (Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ) → ℂ,
      (∀ θ A, G 0 (θ, A) = 0) ∧ ∀ θ : Fin 3 → ℝ, ∀ A ∈ S,
        AnalyticOnNhd ℂ (fun t ↦ G t (θ, A)) (Metric.ball 0 r) ∧
        (∀ t : σ → ℂ, (∀ i, ‖t i‖ < r) →
          chamberTerminalDensity ρ μk L k N sc hT cube q α αχ εv mc Pol 𝔓 𝓔 h𝓔
              (fun l ↦ A l + θ l.dir / (q * N)) (fun l ↦ ∑ i, t i * c i l) =
            chamberTerminalDensity ρ μk L k N sc hT cube q α αχ εv mc Pol 𝔓 𝓔 h𝓔
              (fun l ↦ A l + θ l.dir / (q * N)) (fun l ↦ ∑ i, (0 : σ → ℂ) i * c i l) *
              Complex.exp (G t (θ, A))) ∧
        ∀ i : σ, ContinuousOn (fun u : ℂ ↦ G (Pi.single i u) (θ, A)) (Metric.ball 0 r) ∧
          ∀ u ∈ Metric.ball (0 : ℂ) r, Complex.exp (G (Pi.single i u) (θ, A)) =
            chamberTerminalDensity ρ μk L k N sc hT cube q α αχ εv mc Pol 𝔓 𝓔 h𝓔
                (fun l ↦ A l + θ l.dir / (q * N)) (fun l ↦ u * c i l) /
              chamberTerminalDensity ρ μk L k N sc hT cube q α αχ εv mc Pol 𝔓 𝓔 h𝓔
                (fun l ↦ A l + θ l.dir / (q * N)) (fun l ↦ 0 * c i l) := by
  obtain ⟨𝒮H, h𝒮H, M₀, cδ, hcδ, H⟩ :=
    exists_log_chamberTerminalDensity_twist_sum_mark_of_photon_segment hρ hρ1 hα0 hα1
  refine ⟨𝒮H, h𝒮H, M₀, cδ, hcδ, fun L _ hL hL8 hL2400 κb _ bE hbE hLfl κd hκd1 hκd2 ε hε hε200
    hεα ↦ ?_⟩
  have hL1 : 1 < L := lt_of_lt_of_le (by norm_num) hL8
  have hκ0 : Polymer.decay₀ ≤ κd := le_trans (by linarith [Polymer.decay₀_nonneg]) hκd1
  refine (letI := o.1; letI := o.2;
    exists_chargeCeiling_flowStop_activityNorm_le_printedUnits hρ hρ1 L hL hL8 hL2400 hα0 hα1 bE
      hbE hLfl κd hκd1 hκd2 ε hε hε200 hεα).mono fun m Hm p0 ↦ ?_
  obtain ⟨ē, hē, H₁⟩ := Hm p0
  refine ⟨ē, hē, fun rf Tf K vK mbar cf hcharge hvK hr2 hscale h31 hTd hK hcf hp0 hmbar hstop k₀
    hks ↦ ?_⟩
  have hv : (0 : ℝ) ≤ vK := le_trans (by norm_num) hvK
  intro k N T hT sc q cube mc Pol 𝓔 h𝓔 dom
  obtain ⟨-, hE, -, hh, -, -⟩ := H₁ rf Tf K vK mbar cf hcharge hvK hr2 hscale h31 hTd hK hcf
    hp0 hmbar hstop k₀ hks (e := q) rfl
  have hq0 : 0 < q := Real.exp_pos _
  have hq1 : q ≤ 1 :=
    Real.exp_le_one_iff.2 (neg_nonpos.2 (hv.trans (le_depthLogCharge hL1.le _)))
  have hc0 : (0 : ℝ) ≤ Polymer.count₀ := by
    unfold Polymer.count₀
    positivity
  have hne : ∀ Z ∈ Pol, Z.Nonempty := fun Z hZ ↦ by
    obtain ⟨⟨x, hx⟩⟩ := (mem_connectedPolymers.1 hZ).nonempty
    exact ⟨x, Finset.mem_coe.1 hx⟩
  have hCb : (Fintype.card (Fin 3 → ZMod (L * chamberFlowSide L m Tf K k)) : ℝ) ≤
      (N : ℝ) ^ 3 := by
    rw [Fintype.card_fun, ZMod.card, Fintype.card_fin]
    have hle : L * chamberFlowSide L m Tf K k ≤ N :=
      Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ (pow_pos (NeZero.pos L) _))
    exact_mod_cast Nat.pow_le_pow_left hle 3
  intro μk hμ hμ1 αχ hαχ εv 𝔓 σ _ _ c r hr S h𝔓 V M hMc h𝔦 h𝔦μ 𝒮₀ hS₀ hsm₀ C₀ cfl 𝒮 h𝒮 h2𝒮 g₁
    hg₁ P εB hεB0 hsmall hC₀ hCK hs₃ hcfl hg hs₂ hεB wt _ hwt K' _ hNK hdvd hodd hN3 h4 hMsc h𝔦c
    hS' θ₁ hθim hθ₁ htr Cr hCH hCr hCr₀ hP
  exact H μk hμ hμ1 L hL hL1 k (Nat.le_add_left 1 k₀) N sc hT cube hq0.ne' αχ hαχ εv mc Pol 𝔓 𝓔
    h𝓔 c hr S h𝔓 V hMc h𝔦 h𝔦μ hS₀ hsm₀ hE (norm_zero.trans_le (Real.rpow_nonneg hq0.le _)) h𝒮
    h2𝒮 hg₁ hεB0 hsmall hq0 hq1 hε.le hC₀ hCK hs₃ hcfl hg hs₂ hεB hh hne hc0
    (sum_connectedPolymers_exp_neg_mul_size_le (L * chamberFlowSide L m Tf K (k₀ + 1)) hκ0) hCb
    hwt K' hNK hdvd hodd hN3 h4 hMsc h𝔦c hS' hθim hθ₁ htr hCH hCr hCr₀ hP

/-- **prop:interacting-factor at several marks at a level of the reference trajectory run at the
projected photon family, the activity and mass inputs discharged: a REDUCTION** (QED3.tex 31a47c5
l.18094–18107 on `𝔻(r) × ℝ³ × S`, at a level `k₀ + 1 ≤ k_*` of the trajectory on the reference
torus run with the projection of the photon family of the top system, l.13497–13500,
thm:rgfl-common-pair l.13749–13793; the activity and mass inputs of
lem:terminal-common-perturbation l.14899–14901). WEAKER than the print, said first: everything
said first in
`exists_log_chamberTerminalDensity_twist_sum_mark_of_photon_segment_mass_stopTorus` (the
logarithm is chosen field by field), and the frame of
`exists_chargeCeiling_activityNorm_chamberFlowPairActivityOf_projected_le_of_rate` with its
weaker-than-print items (odd `L` with `4^8 ≤ L` and `2400 ≤ L^{1/8-3/400}`, `0 < ε ≤ 1/200`,
`1 - ε < α`, an eventual cube exponent `m`, one existential ceiling `ē`). PREMISES, named first:
`hμw`, the mass sequence `μ` in the window `|μ_i| ≤ e_i^{3/4-8ε}` at every level `i ≤ k_*` (the
scalar clause of eq:rgfl-common-bounds l.13756–13762; at the masses produced from the top tuned
pair at the projected family it is the mass clause of
`eventually_exists_chargeCeiling_projectedScalarBounds_of_agree`, a reduction on the agreement of
the two flows, composed at the join); and those of
`exists_log_chamberTerminalDensity_twist_sum_mark_of_photon_segment_mass_stopTorus` not
discharged here: the reference mass `0 < μ_k ≤ 1`, the polymer weights `𝔓` with their analyticity
in the marks, the window `sc K' = L^k N`, and at every real twist and every `A ∈ S` the field
data, whose last conjunct puts the photon field and the marks in `Dom_k`. FIXED by lets: those of
`exists_log_chamberTerminalDensity_twist_sum_mark_of_photon_segment_flowStop` at the level
`k₀ + 1`, the terminal mass `μ_{k₀+1}`, the activity the extension by zero of the pair activity
`chamberFlowPairActivityOf` at the projected photon family `chamberFlowProjectedFamily` and the
mass sequence `μ`. DISCHARGED: the activity bound `‖𝓔‖ ≤ e^{1/4-7ε}` at the leg weight
`(e^{-1/4}, e^{-1/4+ε})`, the rate `κ_d` and the polymer size, and the mass bound
`|μ_{k₀+1}| ≤ e^{3/4-8ε}`
(`exists_chargeCeiling_activityNorm_chamberFlowPairActivityOf_projected_le_of_rate`); the leg
weight; `κ₀ ≤ κ_d`; `0 ≤ v_K`; `1 < L`. The order families on the first legs and on the sites
enter only the activity; they are one explicit argument `o`, as in
`exists_log_chamberTerminalDensity_twist_sum_mark_of_photon_segment_flowStop`. BINDER ORDER (read
off the statement): `∃ 𝒮_H, M₀, c_δ` (depending on `ρ` and `α` only) before `L`; the frame; `μ`
with `hμw`; `k₀`; the lets; then the premises in the order of
`exists_log_chamberTerminalDensity_twist_sum_mark_of_photon_segment_flowStop`. Conclusion:
verbatim that of
`exists_log_chamberTerminalDensity_twist_sum_mark_of_photon_segment_mass_stopTorus` at these
objects. Proof: `exists_log_chamberTerminalDensity_twist_sum_mark_of_photon_segment` at
the let-bound objects, as the proof of
`exists_log_chamberTerminalDensity_twist_sum_mark_of_photon_segment_flowStop`. At the masses
`μ_n` produced from the top tuned pair at the projected family, with `μ_k`, `ε^v` and `𝔓` taken as
there, its terminal density is the density written `Ystop` in
`exists_forall_order_referenceRoot_le_of_topPair_flowStop_of_complement` (the same objects, read
off the two statements). No mass gap is claimed. -/
theorem exists_log_chamberTerminalDensity_twist_sum_mark_of_photon_segment_projected_flowStop
    {ρ : ℝ}
    (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1)
    [∀ a b : ℕ, LinearOrder (ActivityLeg a b (Fin 2 ⊕ Fin 2))]
    [∀ c : ℕ, LinearOrder ((Fin 3 → ZMod c) × (Fin 2 ⊕ Fin 2))]
    (o : (∀ a b c : ℕ, LinearOrder (FirstLeg a b (Fin 2 ⊕ Fin 2) (Fin 3 → ZMod c))) ×
      (∀ c : ℕ, LinearOrder (ChamberSite c × (Fin 2 ⊕ Fin 2)))) :
    ∃ 𝒮H : ℝ, 1 ≤ 𝒮H ∧ ∃ M₀ : ℝ, ∃ cδ : ℝ, 0 < cδ ∧
    ∀ (L : ℕ) [NeZero L] (hL : Odd L), 4 ^ 8 ≤ L →
    2400 ≤ (L : ℝ) ^ ((1 : ℝ) / 8 - 3 / 400) →
    ∀ {κb : Type*} [Fintype κb] (bE : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L)),
    IsReflectionEigenbasis bE →
    61 * (sizeConst * count₀) * (L : ℝ) ^ (-(3 / 8 : ℝ) + 6 / 200) ≤ 1 / 16 →
    ∀ κd : ℝ, 7 * decay₀ + 7 ≤ κd → κd ≤ L * (κd - 6 * decay₀ - 4) - 1 →
    ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 200 → 1 - ε < α →
    ∀ᶠ m in atTop, ∀ p0 : ℝ, ∃ ē : ℝ, 0 < ē ∧
    ∀ (rf Tf K : ℕ) (vK mbar : ℝ), 1 ≤ vK → 2 ≤ rf →
    (∀ v ≥ vK, (1 + 3 * Real.log L / (2 * v)) ^ rf < L) → (31 * L + 16 : ℝ) < vK ^ rf →
    depthSizeIndex L m rf Tf vK 0 ≤ 0 → stopDepth L m rf Tf vK < K → 0 < mbar →
    Real.exp (-depthLogCharge L vK (K - stopLevel L m rf Tf K vK)) ≤ ē →
    ∀ μ : ℕ → ℝ, (∀ i ≤ stopLevel L m rf Tf K vK,
      |μ i| ≤ Real.exp (-depthLogCharge L vK (K - i)) ^ (3 / 4 - 8 * ε)) →
    ∀ k₀ : ℕ, k₀ + 1 ≤ stopLevel L m rf Tf K vK →
    let k : ℕ := k₀ + 1
    let N : ℕ := L * (L ^ m * chamberFlowSide L m Tf K k)
    let T : ℕ := L ^ k * N
    let hT : T = L ^ k * N := rfl
    let sc : ℕ := L ^ k * L ^ m
    let q : ℝ := Real.exp (-depthLogCharge L vK (K - (k₀ + 1)))
    let cube : ChamberSite T → Fin 3 → ZMod (L * chamberFlowSide L m Tf K k) :=
      fun x ↦ cubeIndex sc (L * chamberFlowSide L m Tf K k) x.1
    let mc : ℂ := ((μ (k₀ + 1) : ℝ) : ℂ)
    let Pol : Finset (Finset (Fin 3 → ZMod (L * chamberFlowSide L m Tf K k))) :=
      connectedPolymers (L * chamberFlowSide L m Tf K k)
    let 𝓔 : Finset (Fin 3 → ZMod (L * chamberFlowSide L m Tf K (k₀ + 1))) →
        (LatticeLink (Fin 3 → ZMod (L ^ (k₀ + 1) * (L * (L ^ m * chamberFlowSide L m Tf K
          (k₀ + 1))))) (Fin 3) → ℂ) ×
          (LatticeLink (Fin 3 → ZMod (L ^ (k₀ + 1) * (L * (L ^ m * chamberFlowSide L m Tf K
            (k₀ + 1))))) (Fin 3) → ℂ) →
          ExteriorAlgebra ℂ (ActivityLeg (L ^ (k₀ + 1) * (L * (L ^ m * chamberFlowSide L m Tf K
            (k₀ + 1)))) sc (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 → ℂ) :=
      letI := o.1; letI := o.2;
      extendFamily _ (chamberFlowPairActivityOf ρ L m Tf K vK ε α κd mbar p0
        (chamberFlowProjectedFamily L hL m Tf K bE) μ (k₀ + 1)).1.1
    let h𝓔 : ∀ X ζ, 𝓔 X ζ ∈ CliffordAlgebra.even (0 : QuadraticForm ℂ _) :=
      letI := o.1; letI := o.2;
      extendFamily_mem_even_of_mem_chamberActivitySpace
        (chamberRealActivitySpace.val_mem_chamberActivitySpace _)
    let dom : Set ((LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℂ) ×
        (LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℂ)) :=
      connectionDomain (ι := Fin 3) (L ^ (k₀ + 1))
        (L * (L ^ m * chamberFlowSide L m Tf K (k₀ + 1))) (L ^ m) ((L : ℝ) * ((L ^ m : ℕ) : ℝ)) α
        (connectionThreshold q ε 1) (connectionThreshold q ε 2) (connectionThreshold q ε 3)
        (q ^ (-1 + 2 * ε)) (q ^ (-1 + 3 * ε))
    ∀ (μk : ℝ) (_ : 0 < μk) (_ : μk ≤ 1)
    (αχ : Set.powersetCard (Fin 3) 1 → ℝ) (_ : αχ = fun _ ↦ Real.pi / q) (εv : ℂ)
    (𝔓 : Finset (Fin 3 → ZMod (L * chamberFlowSide L m Tf K k)) →
      (LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℂ) → ℂ)
    {σ : Type*} [Fintype σ] [DecidableEq σ] (c : σ → LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℂ)
    {r : ℝ} (_ : 0 < r) (S : Set (LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ))
    (_ : AnalyticOnNhd ℂ (fun t : σ → ℂ ↦ ∑ X ∈ Pol, 𝔓 X (fun l ↦ ∑ i, t i * c i l))
      (Metric.ball 0 r))
    (V : (Fin 3 → ℝ) → (LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ) → (σ → ℂ) →
      ExteriorAlgebra.WeightedEven
        (Pi.basisFun ℂ (((Fin 3 → ZMod N) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2)) 1)
    {M : ℝ} (_ : ∀ t ∈ Metric.ball (0 : σ → ℂ) r, ∀ l, ‖∑ i, t i * c i l‖ ≤ M)
    (_ : 12 * ((L : ℝ) ^ k * |q| * M) ≤ 1) (_ : 24 * ((L : ℝ) ^ k * |q| * M) ≤ μk)
    {𝒮₀ : ℝ}
    (_ : ∀ θ : Fin 3 → ℝ, (blockMajorantNorm (fun _ _ ↦ (1 : ℝ≥0))
        (fun a : ((Fin 3 → ZMod T) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2) ↦
          torusBlockIndex (L ^ k) N (siteCast hT a.1.1))
        (fun a : ((Fin 3 → ZMod T) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2) ↦
          torusBlockIndex (L ^ k) N (siteCast hT a.1.1))
        (blockedOperatorC (n := 2) (ZMod.torusCast T) chamberGamma
          ![6, 6 * √2, 6 * √2, 6] ρ (fun x ↦ torusBlockIndex (L ^ k) N (siteCast hT x))
          ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μk
          (linkPhaseC q (chamberSeamField T
            fun I ↦ (θ (Set.powersetCard.ofSingleton.symm I) + Real.pi) / q))
          (chamberSitePhase L k q (chamberSeamField T
            fun I ↦ (θ (Set.powersetCard.ofSingleton.symm I) + Real.pi) / q)))⁻¹ : ℝ) ≤ 𝒮₀)
    (_ : 146 * ((L : ℝ) ^ k * |q| * M) * 𝒮₀ ≤ 1 / 2)
    {C₀ cfl : ℝ}
    {𝒮 : ℝ} (_ : 1 ≤ 𝒮) (_ : 2 * 𝒮₀ ≤ 𝒮) {g₁ : ℝ}
    (_ : (blockPenaltyCoeff (L : ℝ) k)⁻¹ + 4 / μk ≤ g₁)
    {P : Finset (Fin 3 → ZMod N)} {εB : ℝ} (_ : 0 ≤ εB) (_ : 146 * εB * 𝒮 ≤ 1 / 2)
    (_ : 1 ≤ C₀) (_ : 226 * 𝒮 ^ 2 ≤ C₀ ^ 2)
    (_ : q ^ (1 / 4 - 9 * ε) ≤ 1 / 8)
    (_ : 0 ≤ cfl) (_ : 4 * C₀ * (N : ℝ) ^ 3 * g₁ ≤ q ^ (-(1 / 4) + ε))
    (_ : 4 * (2 * C₀ + Polymer.count₀ + 5 * cfl + 6) * (N : ℝ) ^ 3 ≤ q ^ (-ε))
    (_ : εB ≤ q ^ (1 - ε) / 2)
    {wt : ((Fin 3 → ZMod N) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2 → ℝ} [Fact (∀ g, 0 < wt g)]
    (_ : ∀ g, wt g = C₀⁻¹ * q ^ (-(1 / 4) + ε))
    (K' : ℕ) [NeZero K'] (_ : sc * K' = L ^ k * N) (_ : L ^ k ∣ sc)
    (_ : Odd (sc / L ^ k)) (_ : 3 * sc + L ^ k ≤ L ^ k * N) (_ : 4 * L ^ k < sc)
    (_ : M₀ * ((L ^ k : ℕ) : ℝ) ≤ sc) (_ : |q| * M * ((L ^ k : ℕ) : ℝ) ≤ cδ)
    (_ : ∀ θ : Fin 3 → ℝ, (blockMajorantNorm (fun _ _ ↦ (1 : ℝ≥0))
        (fun a : ((Fin 3 → ZMod T) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2) ↦
          torusBlockIndex (L ^ k) N (siteCast hT a.1.1))
        (fun a : ((Fin 3 → ZMod T) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2) ↦
          torusBlockIndex (L ^ k) N (siteCast hT a.1.1))
        (blockedOperatorC (n := 2) (ZMod.torusCast T) chamberGamma
          ![6, 6 * √2, 6 * √2, 6] ρ (fun x ↦ torusBlockIndex (L ^ k) N (siteCast hT x))
          ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μk
          (linkPhaseC q (chamberSeamField T
            (-fun I ↦ (θ (Set.powersetCard.ofSingleton.symm I) + Real.pi) / q)))
          (chamberSitePhase L k q (chamberSeamField T
            (-fun I ↦ (θ (Set.powersetCard.ofSingleton.symm I) + Real.pi) / q))))⁻¹ : ℝ) ≤
        𝒮₀)
    {θ₁ : ℝ} (_ : ∀ t ∈ Metric.ball (0 : σ → ℂ) r, ∀ l, |(∑ i, t i * c i l).im| ≤ θ₁)
    (_ : (L : ℝ) ^ k * |q| * θ₁ ≤ 1 / 4) (_ : |q| * (3 * sc * θ₁) ≤ 1)
    {Cr : ℝ} (_ : 𝒮H ≤ Cr) (_ : 2 * 𝒮 * Real.exp (3 * ((L : ℝ) ^ k * |q| * θ₁) / 2) ≤ Cr)
    (_ : 4 * Cr ≤ C₀)
    (_ : ∀ θ : Fin 3 → ℝ, ∀ A ∈ S,
      (∀ t, ExteriorAlgebra.WeightedEven.val _ 1 (V θ A t) = chamberStepInteraction ρ μk L k N
        sc hT cube q α αχ mc Pol 𝓔 (chamberPhotonField L k N hT
          (fun l ↦ A l + θ l.dir / (q * N))) (fun l ↦ ∑ i, t i * c i l)) ∧
      AnalyticOnNhd ℂ (V θ A) (Metric.ball 0 r) ∧
      (∀ x, bondChargeC (ZMod.torusCast T) (fun l ↦ Complex.I * q *
          (chamberPhotonField L k N hT (fun l ↦ A l + θ l.dir / (q * N)) -
            fun l' : LatticeLink (Fin 3 → ZMod T) (Fin 3) ↦ ((θ l'.dir / (q * T) : ℝ) : ℂ))
            (LatticeLink.equivCubicalCell.symm l)) x (Fin.last 3) ≠ 0 →
        torusBlockIndex (L ^ k) N (siteCast hT x.1) ∈ P ∧
          torusBlockIndex (L ^ k) N
            (siteCast hT (chamberNeighbor (ZMod.torusCast T) x (Fin.last 3)).1) ∈ P) ∧
      (∀ x, ‖bondChargeC (ZMod.torusCast T) (fun l ↦ Complex.I * q *
          (chamberPhotonField L k N hT (fun l ↦ A l + θ l.dir / (q * N)) -
            fun l' : LatticeLink (Fin 3 → ZMod T) (Fin 3) ↦ ((θ l'.dir / (q * T) : ℝ) : ℂ))
            (LatticeLink.equivCubicalCell.symm l)) x (Fin.last 3)‖ ≤
        ((L ^ k : ℕ) : ℝ)⁻¹ * εB) ∧
      (∀ x, ‖Complex.I * q * nestedPhaseMap (ZMod.torusCast T) L k ZMod.torusLift
          (fun b ↦ (chamberPhotonField L k N hT (fun l ↦ A l + θ l.dir / (q * N)) -
            fun l' : LatticeLink (Fin 3 → ZMod T) (Fin 3) ↦ ((θ l'.dir / (q * T) : ℝ) : ℂ))
            (LatticeLink.equivCubicalCell.symm b)) (x, 1)‖ ≤
        3 / 2 * εB * (if torusBlockIndex (L ^ k) N (siteCast hT x) ∈ P then 1 else 0)) ∧
      (∃ (g : (Fin 3 → ZMod K') → (Fin 3 → ZMod T) → ℝ) (δ : ℝ), 0 ≤ δ ∧
        δ * ((L ^ k : ℕ) : ℝ) ≤ cδ ∧ ∀ j x ν, x ∈ cubeSites sc K' (cubeNeighbours j) →
          |q * ((chamberPhotonField L k N hT (fun l ↦ A l + θ l.dir / (q * N)) ⟨x, ν⟩).re -
            θ ν / (q * T)) - (g j (x + Pi.single ν 1) - g j x)| ≤ δ) ∧
      ∀ t ∈ Metric.ball (0 : σ → ℂ) r,
        (chamberPhotonField L k N hT (fun l ↦ A l + θ l.dir / (q * N)),
          fun l ↦ ∑ i, t i * c i l) ∈ dom),
    ∃ G : (σ → ℂ) → (Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ) → ℂ,
      (∀ θ A, G 0 (θ, A) = 0) ∧ ∀ θ : Fin 3 → ℝ, ∀ A ∈ S,
        AnalyticOnNhd ℂ (fun t ↦ G t (θ, A)) (Metric.ball 0 r) ∧
        (∀ t : σ → ℂ, (∀ i, ‖t i‖ < r) →
          chamberTerminalDensity ρ μk L k N sc hT cube q α αχ εv mc Pol 𝔓 𝓔 h𝓔
              (fun l ↦ A l + θ l.dir / (q * N)) (fun l ↦ ∑ i, t i * c i l) =
            chamberTerminalDensity ρ μk L k N sc hT cube q α αχ εv mc Pol 𝔓 𝓔 h𝓔
              (fun l ↦ A l + θ l.dir / (q * N)) (fun l ↦ ∑ i, (0 : σ → ℂ) i * c i l) *
              Complex.exp (G t (θ, A))) ∧
        ∀ i : σ, ContinuousOn (fun u : ℂ ↦ G (Pi.single i u) (θ, A)) (Metric.ball 0 r) ∧
          ∀ u ∈ Metric.ball (0 : ℂ) r, Complex.exp (G (Pi.single i u) (θ, A)) =
            chamberTerminalDensity ρ μk L k N sc hT cube q α αχ εv mc Pol 𝔓 𝓔 h𝓔
                (fun l ↦ A l + θ l.dir / (q * N)) (fun l ↦ u * c i l) /
              chamberTerminalDensity ρ μk L k N sc hT cube q α αχ εv mc Pol 𝔓 𝓔 h𝓔
                (fun l ↦ A l + θ l.dir / (q * N)) (fun l ↦ 0 * c i l) := by
  obtain ⟨𝒮H, h𝒮H, M₀, cδ, hcδ, H⟩ :=
    exists_log_chamberTerminalDensity_twist_sum_mark_of_photon_segment hρ hρ1 hα0 hα1
  refine ⟨𝒮H, h𝒮H, M₀, cδ, hcδ, fun L _ hL hL8 hL2400 κb _ bE hbE hLfl κd hκd1 hκd2 ε hε hε200
    hεα ↦ ?_⟩
  have hL1 : 1 < L := lt_of_lt_of_le (by norm_num) hL8
  have hκ0 : Polymer.decay₀ ≤ κd := le_trans (by linarith [Polymer.decay₀_nonneg]) hκd1
  refine (letI := o.1; letI := o.2;
    exists_chargeCeiling_activityNorm_chamberFlowPairActivityOf_projected_le_of_rate hρ hρ1 L hL
      hL8 hL2400 hα0 hα1 bE hbE hLfl κd hκd1 hκd2 ε hε hε200 hεα).mono fun m Hm p0 ↦ ?_
  obtain ⟨ē, hē, H₁⟩ := Hm p0
  refine ⟨ē, hē, fun rf Tf K vK mbar hvK hr2 hscale h31 hTd hK hmbar hstop μ hμw k₀ hks ↦ ?_⟩
  have hv : (0 : ℝ) ≤ vK := zero_le_one.trans hvK
  intro k N T hT sc q cube mc Pol 𝓔 h𝓔 dom
  have hEm := H₁ rf Tf K vK mbar hvK hr2 hscale h31 hTd hK hmbar hstop μ hμw k₀ hks
    (e := q) rfl
  have hE := hEm.1
  have hm := hEm.2
  have hq0 : 0 < q := Real.exp_pos _
  have hq1 : q ≤ 1 :=
    Real.exp_le_one_iff.2 (neg_nonpos.2 (hv.trans (le_depthLogCharge hL1.le _)))
  have hc0 : (0 : ℝ) ≤ Polymer.count₀ := by
    unfold Polymer.count₀
    positivity
  have hne : ∀ Z ∈ Pol, Z.Nonempty := fun Z hZ ↦ by
    obtain ⟨⟨x, hx⟩⟩ := (mem_connectedPolymers.1 hZ).nonempty
    exact ⟨x, Finset.mem_coe.1 hx⟩
  have hCb : (Fintype.card (Fin 3 → ZMod (L * chamberFlowSide L m Tf K k)) : ℝ) ≤
      (N : ℝ) ^ 3 := by
    rw [Fintype.card_fun, ZMod.card, Fintype.card_fin]
    have hle : L * chamberFlowSide L m Tf K k ≤ N :=
      Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ (pow_pos (NeZero.pos L) _))
    exact_mod_cast Nat.pow_le_pow_left hle 3
  have hcmp : q ^ (-1 / 4 + ε) ≤ q ^ (-1 / 4 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_ge hq0 hq1 (by linarith)
  have hw : ∀ x : ActivityLeg T sc (Fin 2 ⊕ Fin 2),
      q ^ (-1 / 4 + ε) ≤ activityLegWeight (q ^ (-1 / 4 : ℝ)) (q ^ (-1 / 4 + ε)) x := by
    intro x
    rcases x with x | x
    · exact hcmp
    · exact le_rfl
  have hwa : ∀ g : ActivityLeg T sc (Fin 2 ⊕ Fin 2) ×ₗ Fin 2,
      q ^ (-(1 / 4) + ε) ≤ activityLegWeight (q ^ (-1 / 4 : ℝ)) (q ^ (-1 / 4 + ε)) (ofLex g).1 :=
    fun g ↦ by
      rw [show (-(1 / 4) + ε : ℝ) = -1 / 4 + ε by ring]
      exact hw _
  intro μk hμ hμ1 αχ hαχ εv 𝔓 σ _ _ c r hr S h𝔓 V M hMc h𝔦 h𝔦μ 𝒮₀ hS₀ hsm₀ C₀ cfl 𝒮 h𝒮 h2𝒮 g₁
    hg₁ P εB hεB0 hsmall hC₀ hCK hs₃ hcfl hg hs₂ hεB wt _ hwt K' _ hNK hdvd hodd hN3 h4 hMsc h𝔦c
    hS' θ₁ hθim hθ₁ htr Cr hCH hCr hCr₀ hP
  exact H μk hμ hμ1 L hL hL1 k (Nat.le_add_left 1 k₀) N sc hT cube hq0.ne' αχ hαχ εv mc Pol 𝔓 𝓔
    h𝓔 c hr S h𝔓 V hMc h𝔦 h𝔦μ hS₀ hsm₀ hE hm h𝒮
    h2𝒮 hg₁ hεB0 hsmall hq0 hq1 hε.le hC₀ hCK hs₃ hcfl hg hs₂ hεB hwa hne hc0
    (sum_connectedPolymers_exp_neg_mul_size_le (L * chamberFlowSide L m Tf K (k₀ + 1)) hκ0) hCb
    hwt K' hNK hdvd hodd hN3 h4 hMsc h𝔦c hS' hθim hθ₁ htr hCH hCr hCr₀ hP

end AbelianGauge

/--
info:
'AbelianGauge.exists_log_chamberTerminalDensity_twist_sum_mark_of_photon_segment_mass_stopTorus'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  AbelianGauge.exists_log_chamberTerminalDensity_twist_sum_mark_of_photon_segment_mass_stopTorus

/--
info:
'AbelianGauge.exists_log_chamberTerminalDensity_twist_sum_mark_of_photon_segment_projected_flowStop'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  AbelianGauge.exists_log_chamberTerminalDensity_twist_sum_mark_of_photon_segment_projected_flowStop

/--
info: 'AbelianGauge.exists_log_chamberTerminalDensity_twist_sum_mark_of_photon_segment_stopTorus'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  AbelianGauge.exists_log_chamberTerminalDensity_twist_sum_mark_of_photon_segment_stopTorus

/--
info: 'AbelianGauge.exists_log_chamberTerminalDensity_twist_sum_mark_of_photon_segment_flowStop'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  AbelianGauge.exists_log_chamberTerminalDensity_twist_sum_mark_of_photon_segment_flowStop
