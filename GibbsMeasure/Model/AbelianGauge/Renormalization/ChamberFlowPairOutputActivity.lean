/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberFlowPairMember
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberFlowPairSideChange
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberFlowPairPhotonAdmission
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberPairStepRestriction

/-!
# The output activity of the step at the photon pair is the next activity of the trajectory

QED3.tex 31a47c5 thm:term-density, proof l.14185–14186: along the trajectory the coupling maps of
the integrated step "are the actual trajectory maps, and its vacuum includes the box
normalization". At the data of the pair trajectory the integrated
step outputs a density whose activity is the carrier's `stepActivity` of the incoming activity;
the next activity of the pair trajectory is the member of `K_{j+2}^x` whose family is the printed
three-term sum (eq:rgnl-full-step l.12651–12653) restricted to `R̃_{j+2} × 𝔛_{j+2}`. This file
identifies the two densities at the photon pair, the activity part of the premise `hW` of
`towerFineDensity_eq_of_integratedStep_of_sideTransport`:

* `prod_zero_mem_connectionDomain_of_mem_chamberPhotonDomain_of_eq`: the photon pair of a member
  of `Dom_k` lies in `R̃_k × 𝔛_k` at every presentation `n N = L^k N` of the fine torus;
* `restrictFamily_apply`: a restricted family at a point of its domain (definitional);
* `pairStepSum_eq_stepActivity`: the three-term sum is `stepActivity` at every connection pair;
* `exists_chargeCeiling_chamberTerminalDensity_stepActivity_eq_chamberFlowPairActivity_of_rate`:
  the activity part of `hW` along the pair trajectory, at every decay rate of the window.

No carrier statement is edited.

## References

* QED3.tex (31a47c5): §RGNL eq:rgnl-full-step (l.12651–12653), eq:rgnl-integrated-step
  (l.12709–12715); §RGFL eq:rgfl-slot-recursion (l.13536–13540); §TERM thm:term-density, proof
  l.14174–14186; the photon domain l.6221–6224.
-/

@[expose] public section

noncomputable section

open Finset ExteriorAlgebra LatticeGauge LatticeGauge.Abelian AffineSignedPerm EuclideanSpace
  Filter Topology

namespace AbelianGauge

open Extraction Polymer

/-- **`Dom_k × {0}` lies in the connection domain, at every presentation `n N = L^k N` of the
fine torus** (QED3.tex 31a47c5 l.6221–6224; l.14878–14880): the photon field of a member of
`Dom_k`, typed on the torus `(ℤ/n N)³` with `n N = L^k N`, together with the zero difference
field lies in `R̃_k × 𝔛_k` at the full thresholds `t_i(e)`. The case `n = L^k` is
`prod_zero_mem_connectionDomain_of_mem_chamberPhotonDomain`; the output torus of the integrated
step is presented with `n = L L^{k-1}`. -/
theorem prod_zero_mem_connectionDomain_of_mem_chamberPhotonDomain_of_eq (L : ℕ) [NeZero L]
    (k N M n : ℕ) [NeZero N] (hn : n * N = L ^ k * N) {e ε α τ₁ τ₂ : ℝ} (he : 0 < e)
    (hτ₁ : 0 < τ₁) (hτ₂ : 0 < τ₂) {A : LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ}
    (hA : A ∈ chamberPhotonDomain L k N n hn M e ε α) :
    (chamberPhotonField L k N hn A, 0) ∈
      connectionDomain (ι := Fin 3) n N M ((L : ℝ) * M) α (connectionThreshold e ε 1)
        (connectionThreshold e ε 2) (connectionThreshold e ε 3) τ₁ τ₂ := by
  have hA' : chamberPhotonField L k N hn A ∈ gaugeDomain (ι := Fin 3) n N M
      ((L : ℝ) * M) α (connectionThreshold e ε 1 / 4) (connectionThreshold e ε 2 / 4)
      (connectionThreshold e ε 3 / 4) := hA
  have h4 : ∀ i : ℕ, connectionThreshold e ε i / 4 < connectionThreshold e ε i := fun i ↦ by
    linarith [connectionThreshold_pos (ε := ε) he i]
  obtain ⟨a₁, ha₁, a₂, ha₂, a₃, ha₃, hreg⟩ := exists_isLocallyGaugeRegular_of_mem_gaugeDomain hA'
  exact mem_connectionDomain_of_lt hreg ⟨fun y μ ↦ by simp, fun y ν μ ↦ by simp⟩
    (ha₁.trans (h4 1)) (ha₂.trans (h4 2)) (ha₃.trans (h4 3)) hτ₁ hτ₂

/-- **A restricted family at a point of its domain is the family there** (definitional):
`restrictFamily dom E X ζ = E X ζ`. -/
theorem restrictFamily_apply {C T G : Type*} (dom : Set T)
    (E : Finset C → T → ExteriorAlgebra ℂ (G → ℂ)) (X : Finset C) (ζ : dom) :
    restrictFamily dom E X ζ = E X ζ :=
  rfl

/-- **The three-term sum of the step is the carrier's `stepActivity` at every pair** (QED3.tex
31a47c5 eq:rgnl-full-step l.12651–12653, `𝓔⁺ = 𝓛(R𝓔)^nat + 𝓛δE^det + E^*`): at the chamber
data, for every pair family `𝓔` on a domain, the contraction of `𝓔`, plus the reblocked
determinant shift of `E^d`, plus `chamberScaledCorrection` of `𝓔`, at every connection pair `ζ`,
equals the outgoing activity `stepActivity` of the integrated step (the remainder on the small
polymers, the pair-part selector, the chain images, `E^♯ = chamberActivityLogarithm`). An
identity of the carrier's maps (`stepActivity_eq_chamberContraction`, `reblockFamily_algebraMap`,
`chamberScaledCorrection_eq_reblockFamily`); at `ζ = (𝒜, 0)` the same sum is read by
`pairStepSum_apply_zero_eq_chamberSingleStepActivity`. -/
theorem pairStepSum_eq_stepActivity (ρ : ℝ) (L : ℕ) [NeZero L] (α : ℝ)
    {κb : Type*} [Fintype κb] (bE : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L)) (M : ℕ)
    [NeZero M] (k K' : ℕ) [NeZero K'] (m₀ q ε : ℝ) (αχ : Set.powersetCard (Fin 3) 1 → ℝ)
    (p₀ : ℝ) [Fact (0 < p₀)]
    [LinearOrder (FirstLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2)
      (Fin 3 → ZMod (L * (M * K'))))]
    [LinearOrder (ActivityLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2))]
    [LinearOrder (ActivityLeg (L * L ^ k * (M * K')) (L * L ^ k * M) (Fin 2 ⊕ Fin 2))]
    [LinearOrder ((Fin 3 → ZMod (L * (M * K'))) × (Fin 2 ⊕ Fin 2))]
    [Fact (∀ j, 0 < legWeight (N := L ^ k * (L * (M * K'))) (sc := L ^ k * M)
      (s := Fin 2 ⊕ Fin 2) (B₁ := Fin 3 → ZMod (L * (M * K')))
      (reconstructionRowConstant L (1 - (L : ℝ)⁻¹) * q ^ (-1 / 4 : ℝ) / 4)
      (q ^ (-1 / 4 : ℝ) / 4) (q ^ (-1 / 4 + ε) / 4) j)]
    [Fact (∀ g, 0 < Sum.elim (fun _ ↦ (1 : ℝ)) (legWeight (N := L ^ k * (L * (M * K')))
      (sc := L ^ k * M) (s := Fin 2 ⊕ Fin 2) (B₁ := Fin 3 → ZMod (L * (M * K')))
      (reconstructionRowConstant L (1 - (L : ℝ)⁻¹) * q ^ (-1 / 4 : ℝ) / 4)
      (q ^ (-1 / 4 : ℝ) / 4) (q ^ (-1 / 4 + ε) / 4))
      (ofLex g : (((Fin 3 → ZMod (L * (M * K'))) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2) ⊕ _))]
    [hd : DecidablePred fun S : Finset (ActivityLeg (L ^ k * (L * (M * K'))) (L ^ k * M)
      (Fin 2 ⊕ Fin 2) ×ₗ Fin 2) ↦ S.card = 2 ∧ ∀ g ∈ S, (ofLex g).1.isRight = false]
    (m : ℝ)
    {dom : Set ((LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ))}
    (𝓔 : Finset (Fin 3 → ZMod (L * K')) → dom →
      ExteriorAlgebra ℂ (ActivityLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2) ×ₗ
        Fin 2 → ℂ))
    (Y : Finset (Fin 3 → ZMod K'))
    (ζ : (LatticeLink (Fin 3 → ZMod (L * L ^ k * (M * K'))) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod (L * L ^ k * (M * K'))) (Fin 3) → ℂ)) :
    chamberContraction (rfl : M * K' = M * K') q α (((L ^ k : ℕ) : ℝ)⁻¹ ^ 3 / 48)
        (polymerLiftSign (L ^ k * M) (L * K')) (connectedPolymers (L * K'))
        (extendFamily dom 𝓔) Y ζ +
      reblockFamily (connectedPolymers (L * K')) (fun X ↦ X.image (torusCoarse L K'))
        (chamberLegScaling (show L ^ k * (L * (M * K')) = L * L ^ k * (M * K') by ring)
          (show L ^ k * M ≤ L * L ^ k * M by
            rw [mul_assoc]; exact Nat.le_mul_of_pos_left _ (NeZero.pos L)) (L : ℝ) α)
        (connectionScale L (L ^ k) (M * K'))
        (fun X ζ ↦ algebraMap ℂ (ExteriorAlgebra ℂ
            (ActivityLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 → ℂ))
          (determinantShift (chamberDeterminantTerm ρ L M K' k m₀ q αχ) X ζ)) Y ζ +
      chamberScaledCorrection ![6, 6 * √2, 6 * √2, 6] ρ L α bE M k K' m₀ q αχ
        (((L ^ k : ℕ) : ℝ)⁻¹ ^ 3 / 48) (connectedPolymers (L * K')) p₀ 1
        (legWeight (reconstructionRowConstant L (1 - (L : ℝ)⁻¹) * q ^ (-1 / 4 : ℝ) / 4)
          (q ^ (-1 / 4 : ℝ) / 4) (q ^ (-1 / 4 + ε) / 4))
        (nestedPhaseMap (ZMod.torusCast _) L k ZMod.torusLift)
        (coarseTransportMap (ZMod.torusCast _) L k (L * (M * K')))
        (connectedPolymers (L * K')) (connectedPolymers (L * K'))
        (connectedPolymers (L * K')) (m : ℂ) 𝓔 Y ζ =
      stepActivity (fun x : ChamberSite (L ^ k * (L * (M * K'))) ↦
          cubeIndex (L ^ k * M) (L * K') x.1)
        (fun a ↦ toLex (Sum.inl a, 0)) (fun a ↦ toLex (Sum.inl a, 1))
        (fun S : Finset (ActivityLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2) ×ₗ
          Fin 2) ↦ S.card = 2 ∧ ∀ g ∈ S, (ofLex g).1.isRight = false)
        (connectedPolymers (L * K')) (fun X ↦ X.image (torusCoarse L K'))
        (chamberLegScaling (show L ^ k * (L * (M * K')) = L * L ^ k * (M * K') by ring)
          (show L ^ k * M ≤ L * L ^ k * M by
            rw [mul_assoc]; exact Nat.le_mul_of_pos_left _ (NeZero.pos L)) (L : ℝ) α)
        (connectionScale L (L ^ k) (M * K')) (smallPolymers (L * K') L)
        (((L ^ k : ℕ) : ℝ)⁻¹ ^ 3 / 48) (polymerLiftSign (L ^ k * M) (L * K'))
        (fun X ζ ↦ chamberChainImg (show L ^ k * M * (L * K') = L ^ k * (L * (M * K')) by ring)
          (L ^ k) q α (polymerLiftSign (L ^ k * M) (L * K')) X ζ)
        (chamberDeterminantTerm ρ L M K' k m₀ q αχ)
        (fun X ζ ↦ chamberActivityLogarithm ![6, 6 * √2, 6 * √2, 6] ρ L α bE M k K' m₀ q αχ
          (((L ^ k : ℕ) : ℝ)⁻¹ ^ 3 / 48) (connectedPolymers (L * K')) p₀ 1
          (legWeight (reconstructionRowConstant L (1 - (L : ℝ)⁻¹) * q ^ (-1 / 4 : ℝ) / 4)
            (q ^ (-1 / 4 : ℝ) / 4) (q ^ (-1 / 4 + ε) / 4))
          (nestedPhaseMap (ZMod.torusCast _) L k ZMod.torusLift)
          (coarseTransportMap (ZMod.torusCast _) L k (L * (M * K')))
          (connectedPolymers (L * K')) (connectedPolymers (L * K')) (m : ℂ)
          𝓔 X ζ) (extendFamily dom 𝓔) Y ζ := by
  obtain rfl : hd = fun _ ↦ @instDecidableAnd _ _ inferInstance Finset.decidableDforallFinset :=
    Subsingleton.elim _ _
  rw [stepActivity_eq_chamberContraction, reblockFamily_algebraMap,
    chamberScaledCorrection_eq_reblockFamily]

/-- WEAKER than the print, said first: only the ACTIVITY part of "Its coupling maps are the actual
trajectory maps" (l.14185–14186) is stated. Label RV144-p. FREE DATA: the reference mass `μ_k`, the
output character `α_χ'`, the vacuum `ε^v` and the mass `m_s` (complex) are arbitrary and the same on
both sides; the external families are TWO families, `𝔓` on the output side of the step and `𝔓'` on
the native side of level `j + 2`, tied only by the hypothesis `∑_X 𝔓'(X, 0) = ∑_X 𝔓(X, 0)`; both
densities are read at the zero external connection only. The statement is the trajectory's
(l.14185–14186) when these slots are the outputs of the integrated step: the mass and the vacuum by
`ofReal_mul_add_chamberMassExtraction_eq_chamberFlowPairProduced` and
`ofReal_pow_mul_add_chamberVacuumExtraction_eq_chamberFlowPairVacuum`, the masses by
`exists_chargeCeiling_chamberFlowPairProduced_eq_tunedFlowMass_of_rate`; the equality of the
external sums at `𝒞 = 0` (l.13612–13613, l.14080–14081) is a hypothesis here. The pair trajectory is
built from the TRUNCATED step maps (label RV130-f); that no step below the stop is truncated is
(iii) of `exists_chargeCeiling_chamberFlowPairActivity_eq_castSide_of_rate`, which is what is used.
The step's data `m₀ = m̄_K` (`depthMass`) and `α_χ = π/e_{j+1}` are the trajectory's, by equations;
every mass sequence in the window is allowed (the produced masses included). No real part is taken
here. The frame is that of `exists_chargeCeiling_chamberFlowPairActivity_eq_castSide_of_rate` (an
existential threshold on `m`, a ceiling `ē` asked of `e_{k_*}`, the hypotheses of prop:rgfl-scales).

**hW's activity part: the output density of the step at the photon pair is the next density of
the pair trajectory** (QED3.tex 31a47c5 thm:term-density, proof l.14182–14186, along
eq:rgfl-slot-recursion l.13536–13540 and eq:rgnl-full-step l.12651–12653): for every level
`j + 1 < k_*` with its level data and every background `A' ∈ Dom_{j+2}` on the output torus of
the step (`n = L L^{j+1}`), the integrated density of level `j + 2` on the output side of the
step, with the activity `stepActivity` of the incoming `𝓔_{j+1}` (the output of
`exists_chargeCeiling_chamberTerminalDensity_succ_eq_setIntegral_chamberFlowPairActivity`),
equals the density of level `j + 2` on its native side with the activity `𝓔_{j+2}` of the pair
trajectory, at `linkTransport A'` and the zero external connection. Proof: (iii) of
`exists_chargeCeiling_chamberFlowPairActivity_eq_castSide_of_rate` gives `𝓔_{j+2} = castSide F`
with `F` the restriction of the printed sum to `R̃_{j+2} × 𝔛_{j+2}`; the photon pair `(H A', 0)`
lies there (`prod_zero_mem_connectionDomain_of_mem_chamberPhotonDomain_of_eq`), where the sum is
`stepActivity` (`pairStepSum_eq_stepActivity`); then `chamberTerminalDensity_congr_of_apply_eq`
and `chamberTerminalDensity_castSide`.

HYPOTHESES ON `L`: `4 ^ 8 ≤ L` and `2400 ≤ L ^ (1/8 - 3/400)` follow from the third,
`61 c_X K_pol L^{-3/8+6/200} ≤ 1/16` (the print's l.13377 at `c_fl = 61 c_X K_pol`, l.20876, with
`c_X = 54`, `K_pol = 72^{54}/36`): it gives `L^{69/200} ≥ 1464 · 72^{54}`, hence
`L^{47/400} > 72^{18}`. This implication is arithmetic and is not proved in this file. -/
theorem exists_chargeCeiling_chamberTerminalDensity_stepActivity_eq_chamberFlowPairActivity_of_rate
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
      ∀ μ : ℕ → ℝ, (∀ i < stopLevel L m r T K vK,
        |μ i| ≤ Real.exp (-depthLogCharge L vK (K - i)) ^ (3 / 4 - 8 * ε)) →
      ∀ j, j + 1 < stopLevel L m r T K vK →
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
    haveI hf : Fact (∀ g : ActivityLeg (L * L ^ (j + 1) * (L ^ m * chamberFlowSide L m T K (j + 1)))
        (L * L ^ (j + 1) * L ^ m) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2,
        0 < (activityLegWeight (((L : ℝ) ^ (1 / 2 : ℝ) *
          Real.exp (-depthLogCharge L vK (K - (j + 1)))) ^ (-1 / 4 : ℝ))
          (((L : ℝ) ^ (1 / 2 : ℝ) * Real.exp (-depthLogCharge L vK (K - (j + 1)))) ^
            (-1 / 4 + ε)) (ofLex g).1).toNNReal) :=
      fact_activityLegWeight_pos (mul_pos (Real.rpow_pos_of_pos
        (Nat.cast_pos.2 (NeZero.pos L)) _) he)
    haveI hf' := chamberFlowSpace.fact_weight_pos L m T K vK ε (j + 1)
      ∀ (m₀ : ℝ), m₀ = depthMass L mbar K →
      ∀ (αχ : Set.powersetCard (Fin 3) 1 → ℝ),
        αχ = (fun _ ↦ Real.pi / Real.exp (-depthLogCharge L vK (K - (j + 1)))) →
      ∀ (μk : ℝ) (αχ' : Set.powersetCard (Fin 3) 1 → ℝ) (εv ms : ℂ)
        (𝔓 : Finset (Fin 3 → ZMod (chamberFlowSide L m T K (j + 1))) →
          (LatticeLink (Fin 3 → ZMod (L * L ^ (j + 1) * (L ^ m * chamberFlowSide L m T K (j + 1))))
            (Fin 3) → ℂ) → ℂ)
        (𝔓' : Finset (Fin 3 → ZMod (L * chamberFlowSide L m T K (j + 1 + 1))) →
          (LatticeLink (Fin 3 → ZMod (L ^ (j + 1 + 1) *
            (L * (L ^ m * chamberFlowSide L m T K (j + 1 + 1))))) (Fin 3) → ℂ) → ℂ),
      ∑ X ∈ connectedPolymers (L * chamberFlowSide L m T K (j + 1 + 1)), 𝔓' X 0 =
        ∑ X ∈ connectedPolymers (chamberFlowSide L m T K (j + 1)), 𝔓 X 0 →
      ∀ A' ∈ chamberPhotonDomain L (j + 1 + 1) (L ^ m * chamberFlowSide L m T K (j + 1))
          (L * L ^ (j + 1)) (by ring) (L ^ m)
          ((L : ℝ) ^ (1 / 2 : ℝ) * Real.exp (-depthLogCharge L vK (K - (j + 1)))) ε α,
    haveI : DecidablePred fun S : Finset (ActivityLeg (L ^ (j + 1) * (L * ((L ^ m) *
        (chamberFlowSide L m T K (j + 1))))) (L ^ (j + 1) * (L ^ m))
        (Fin 2 ⊕ Fin 2) ×ₗ Fin 2) ↦ S.card = 2 ∧ ∀ g ∈ S, (ofLex g).1.isRight = false :=
      fun _ ↦ @instDecidableAnd _ _ inferInstance Finset.decidableDforallFinset
      ∀ h𝓔p : ∀ Y ζ,
        stepActivity (fun x : ChamberSite (L ^ (j + 1) * (L * ((L ^ m) *
            (chamberFlowSide L m T K (j + 1))))) ↦
            cubeIndex (L ^ (j + 1) * (L ^ m)) (L * (chamberFlowSide L m T K (j + 1))) x.1)
          (fun a ↦ toLex (Sum.inl a, 0)) (fun a ↦ toLex (Sum.inl a, 1))
          (fun S : Finset (ActivityLeg (L ^ (j + 1) * (L * ((L ^ m) *
              (chamberFlowSide L m T K (j + 1))))) (L ^ (j + 1) * (L ^ m)) (Fin 2 ⊕ Fin 2) ×ₗ
            Fin 2) ↦ S.card = 2 ∧ ∀ g ∈ S, (ofLex g).1.isRight = false)
          (connectedPolymers (L * (chamberFlowSide L m T K (j + 1)))) (fun X ↦ X.image (torusCoarse
              L (chamberFlowSide L m T K (j + 1))))
          (chamberLegScaling (show L ^ (j + 1) * (L * ((L ^ m) *
              (chamberFlowSide L m T K (j + 1)))) = L * L ^ (j + 1) * ((L ^ m) *
              (chamberFlowSide L m T K (j + 1))) by ring)
            (show L ^ (j + 1) * (L ^ m) ≤ L * L ^ (j + 1) * (L ^ m) by
              rw [mul_assoc]; exact Nat.le_mul_of_pos_left _ (NeZero.pos L)) (L : ℝ) α)
          (connectionScale L (L ^ (j + 1)) ((L ^ m) * (chamberFlowSide L m T K (j + 1))))
              (smallPolymers (L * (chamberFlowSide L m T K (j + 1))) L)
          (((L ^ (j + 1) : ℕ) : ℝ)⁻¹ ^ 3 / 48) (polymerLiftSign (L ^ (j + 1) * (L ^ m)) (L *
              (chamberFlowSide L m T K (j + 1))))
          (fun X ζ ↦ chamberChainImg (show L ^ (j + 1) * (L ^ m) * (L *
              (chamberFlowSide L m T K (j + 1))) = L ^ (j + 1) * (L * ((L ^ m) *
              (chamberFlowSide L m T K (j + 1)))) by ring)
            (L ^ (j + 1)) (Real.exp (-depthLogCharge L vK (K - (j + 1)))) α (polymerLiftSign
                (L ^ (j + 1) * (L ^ m)) (L * (chamberFlowSide L m T K (j + 1)))) X ζ)
          (chamberDeterminantTerm ρ L (L ^ m) (chamberFlowSide L m T K (j + 1)) (j + 1) m₀ (Real.exp
              (-depthLogCharge L vK (K - (j + 1)))) αχ)
          (fun X ζ ↦ chamberActivityLogarithm ![6, 6 * √2, 6 * √2, 6] ρ L α bE (L ^ m) (j + 1)
              (chamberFlowSide L m T K (j + 1)) m₀ (Real.exp (-depthLogCharge L vK (K - (j + 1))))
              αχ
            (((L ^ (j + 1) : ℕ) : ℝ)⁻¹ ^ 3 / 48) (connectedPolymers (L *
                (chamberFlowSide L m T K (j + 1)))) (depthLogCharge L vK (K - (j + 1)) ^ p0) 1
            (legWeight (reconstructionRowConstant L (1 - (L : ℝ)⁻¹) * (Real.exp (-depthLogCharge L
                vK (K - (j + 1)))) ^ (-1 / 4 : ℝ) / 4)
              ((Real.exp (-depthLogCharge L vK (K - (j + 1)))) ^ (-1 / 4 : ℝ) / 4) ((Real.exp
                  (-depthLogCharge L vK (K - (j + 1)))) ^ (-1 / 4 + ε) / 4))
            (nestedPhaseMap (ZMod.torusCast _) L (j + 1) ZMod.torusLift)
            (coarseTransportMap (ZMod.torusCast _) L (j + 1) (L * ((L ^ m) *
                (chamberFlowSide L m T K (j + 1)))))
            (connectedPolymers (L * (chamberFlowSide L m T K (j + 1)))) (connectedPolymers (L *
                (chamberFlowSide L m T K (j + 1)))) ((μ (j + 1)) : ℂ)
            (chamberFlowPairActivity ρ L m T K vK ε α κd bE mbar p0 μ (j + 1)).1.1 X ζ)
                (extendFamily _ (chamberFlowPairActivity ρ L m T K vK ε α κd bE mbar p0 μ
                (j + 1)).1.1) Y ζ ∈
          CliffordAlgebra.even (0 : QuadraticForm ℂ _),
      chamberTerminalDensity ρ μk L (j + 1 + 1) (L ^ m * chamberFlowSide L m T K (j + 1))
          (L * L ^ (j + 1) * L ^ m)
          (show L * L ^ (j + 1) * (L ^ m * chamberFlowSide L m T K (j + 1)) =
            L ^ (j + 1 + 1) * (L ^ m * chamberFlowSide L m T K (j + 1)) by ring)
          (fun x ↦ cubeIndex (L * L ^ (j + 1) * L ^ m) (chamberFlowSide L m T K (j + 1)) x.1)
          ((L : ℝ) ^ (1 / 2 : ℝ) * Real.exp (-depthLogCharge L vK (K - (j + 1)))) α αχ' εv ms
          (connectedPolymers (chamberFlowSide L m T K (j + 1))) 𝔓
          (stepActivity (fun x : ChamberSite (L ^ (j + 1) * (L * ((L ^ m) *
            (chamberFlowSide L m T K (j + 1))))) ↦
            cubeIndex (L ^ (j + 1) * (L ^ m)) (L * (chamberFlowSide L m T K (j + 1))) x.1)
          (fun a ↦ toLex (Sum.inl a, 0)) (fun a ↦ toLex (Sum.inl a, 1))
          (fun S : Finset (ActivityLeg (L ^ (j + 1) * (L * ((L ^ m) *
              (chamberFlowSide L m T K (j + 1))))) (L ^ (j + 1) * (L ^ m)) (Fin 2 ⊕ Fin 2) ×ₗ
            Fin 2) ↦ S.card = 2 ∧ ∀ g ∈ S, (ofLex g).1.isRight = false)
          (connectedPolymers (L * (chamberFlowSide L m T K (j + 1)))) (fun X ↦ X.image (torusCoarse
              L (chamberFlowSide L m T K (j + 1))))
          (chamberLegScaling (show L ^ (j + 1) * (L * ((L ^ m) *
              (chamberFlowSide L m T K (j + 1)))) = L * L ^ (j + 1) * ((L ^ m) *
              (chamberFlowSide L m T K (j + 1))) by ring)
            (show L ^ (j + 1) * (L ^ m) ≤ L * L ^ (j + 1) * (L ^ m) by
              rw [mul_assoc]; exact Nat.le_mul_of_pos_left _ (NeZero.pos L)) (L : ℝ) α)
          (connectionScale L (L ^ (j + 1)) ((L ^ m) * (chamberFlowSide L m T K (j + 1))))
              (smallPolymers (L * (chamberFlowSide L m T K (j + 1))) L)
          (((L ^ (j + 1) : ℕ) : ℝ)⁻¹ ^ 3 / 48) (polymerLiftSign (L ^ (j + 1) * (L ^ m)) (L *
              (chamberFlowSide L m T K (j + 1))))
          (fun X ζ ↦ chamberChainImg (show L ^ (j + 1) * (L ^ m) * (L *
              (chamberFlowSide L m T K (j + 1))) = L ^ (j + 1) * (L * ((L ^ m) *
              (chamberFlowSide L m T K (j + 1)))) by ring)
            (L ^ (j + 1)) (Real.exp (-depthLogCharge L vK (K - (j + 1)))) α (polymerLiftSign
                (L ^ (j + 1) * (L ^ m)) (L * (chamberFlowSide L m T K (j + 1)))) X ζ)
          (chamberDeterminantTerm ρ L (L ^ m) (chamberFlowSide L m T K (j + 1)) (j + 1) m₀ (Real.exp
              (-depthLogCharge L vK (K - (j + 1)))) αχ)
          (fun X ζ ↦ chamberActivityLogarithm ![6, 6 * √2, 6 * √2, 6] ρ L α bE (L ^ m) (j + 1)
              (chamberFlowSide L m T K (j + 1)) m₀ (Real.exp (-depthLogCharge L vK (K - (j + 1))))
              αχ
            (((L ^ (j + 1) : ℕ) : ℝ)⁻¹ ^ 3 / 48) (connectedPolymers (L *
                (chamberFlowSide L m T K (j + 1)))) (depthLogCharge L vK (K - (j + 1)) ^ p0) 1
            (legWeight (reconstructionRowConstant L (1 - (L : ℝ)⁻¹) * (Real.exp (-depthLogCharge L
                vK (K - (j + 1)))) ^ (-1 / 4 : ℝ) / 4)
              ((Real.exp (-depthLogCharge L vK (K - (j + 1)))) ^ (-1 / 4 : ℝ) / 4) ((Real.exp
                  (-depthLogCharge L vK (K - (j + 1)))) ^ (-1 / 4 + ε) / 4))
            (nestedPhaseMap (ZMod.torusCast _) L (j + 1) ZMod.torusLift)
            (coarseTransportMap (ZMod.torusCast _) L (j + 1) (L * ((L ^ m) *
                (chamberFlowSide L m T K (j + 1)))))
            (connectedPolymers (L * (chamberFlowSide L m T K (j + 1)))) (connectedPolymers (L *
                (chamberFlowSide L m T K (j + 1)))) ((μ (j + 1)) : ℂ)
            (chamberFlowPairActivity ρ L m T K vK ε α κd bE mbar p0 μ (j + 1)).1.1 X ζ)
                (extendFamily _ (chamberFlowPairActivity ρ L m T K vK ε α κd bE mbar p0 μ
                (j + 1)).1.1))
          h𝓔p A' 0 =
        chamberTerminalDensity ρ μk L (j + 1 + 1)
          (L * (L ^ m * chamberFlowSide L m T K (j + 1 + 1))) (L ^ (j + 1 + 1) * L ^ m) rfl
          (fun x ↦ cubeIndex (L ^ (j + 1 + 1) * L ^ m) (L * chamberFlowSide L m T K (j + 1 + 1))
            x.1)
          (Real.exp (-depthLogCharge L vK (K - (j + 1 + 1)))) α αχ' εv ms
          (connectedPolymers (L * chamberFlowSide L m T K (j + 1 + 1))) 𝔓'
          (extendFamily _
            (chamberFlowPairActivity ρ L m T K vK ε α κd bE mbar p0 μ (j + 1 + 1)).1.1)
          (extendFamily_mem_even_of_mem_chamberActivitySpace
            (chamberRealActivitySpace.val_mem_chamberActivitySpace _))
          (linkTransport (by rw [chamberFlowSide_eq_mul_succ h.2.2.1 h.2.2.2]; ring) A') 0 := by
  intro κd hκd1 hκd2 ε hε hεbar hα
  refine (exists_chargeCeiling_chamberFlowPairActivity_eq_castSide_of_rate hρ hρ1 L hL hL8
    hL2400 hα0 hα1 bE hbE hLfl κd hκd1 hκd2 ε hε hεbar hα).mono fun m hm p0 ↦ ?_
  obtain ⟨ē, hē, H⟩ := hm p0
  refine ⟨ē, hē, fun r T K vK mbar hvK hr hscale h31 hT hK hmbar hstop μ hμ j hj h ↦ ?_⟩
  obtain ⟨F, hF, hcast⟩ := (H r T K vK mbar hvK hr hscale h31 hT hK hmbar hstop μ hμ).2.2 j hj h
  intro m₀ hm₀ αχ hαχ μk αχ' εv ms 𝔓 𝔓' h𝔓 A' hA' h𝓔p
  subst hm₀ hαχ
  have hp : Fact (0 < depthLogCharge L vK (K - (j + 1)) ^ p0) := ⟨Real.rpow_pos_of_pos h.2.1 _⟩
  have he : 0 < Real.exp (-depthLogCharge L vK (K - (j + 1))) := Real.exp_pos _
  have hw : 0 < reconstructionRowConstant L (1 - (L : ℝ)⁻¹) *
        Real.exp (-depthLogCharge L vK (K - (j + 1))) ^ (-1 / 4 : ℝ) / 4 :=
      div_pos (mul_pos (reconstructionRowConstant_pos L (sub_pos.2 (inv_lt_one_of_one_lt₀
        (by exact_mod_cast h.1)))) (Real.rpow_pos_of_pos he _)) four_pos
  have hw₁ : 0 < Real.exp (-depthLogCharge L vK (K - (j + 1))) ^ (-1 / 4 : ℝ) / 4 :=
      div_pos (Real.rpow_pos_of_pos he _) four_pos
  have hw₂ : 0 < Real.exp (-depthLogCharge L vK (K - (j + 1))) ^ (-1 / 4 + ε) / 4 :=
      div_pos (Real.rpow_pos_of_pos he _) four_pos
  have hl : Fact (∀ g, 0 < legWeight (N := L ^ (j + 1) * (L * (L ^ m *
        chamberFlowSide L m T K (j + 1)))) (sc := L ^ (j + 1) * L ^ m) (s := Fin 2 ⊕ Fin 2)
        (B₁ := Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m T K (j + 1))))
        (reconstructionRowConstant L (1 - (L : ℝ)⁻¹) *
          Real.exp (-depthLogCharge L vK (K - (j + 1))) ^ (-1 / 4 : ℝ) / 4)
        (Real.exp (-depthLogCharge L vK (K - (j + 1))) ^ (-1 / 4 : ℝ) / 4)
        (Real.exp (-depthLogCharge L vK (K - (j + 1))) ^ (-1 / 4 + ε) / 4) g) :=
      ⟨legWeight_pos hw hw₁ hw₂⟩
  have hl' : Fact (∀ g, 0 < Sum.elim (fun _ ↦ (1 : ℝ)) (legWeight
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
  have hf : Fact (∀ g : ActivityLeg (L * L ^ (j + 1) * (L ^ m * chamberFlowSide L m T K (j + 1)))
        (L * L ^ (j + 1) * L ^ m) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2,
        0 < (activityLegWeight (((L : ℝ) ^ (1 / 2 : ℝ) *
          Real.exp (-depthLogCharge L vK (K - (j + 1)))) ^ (-1 / 4 : ℝ))
          (((L : ℝ) ^ (1 / 2 : ℝ) * Real.exp (-depthLogCharge L vK (K - (j + 1)))) ^
            (-1 / 4 + ε)) (ofLex g).1).toNNReal) :=
      fact_activityLegWeight_pos (mul_pos (Real.rpow_pos_of_pos
        (Nat.cast_pos.2 (NeZero.pos L)) _) he)
  have hf' := chamberFlowSpace.fact_weight_pos L m T K vK ε (j + 1)
  have hpos : (0 : ℝ) < (L : ℝ) ^ (1 / 2 : ℝ) * Real.exp (-depthLogCharge L vK (K - (j + 1))) :=
    mul_pos (Real.rpow_pos_of_pos (Nat.cast_pos.2 (NeZero.pos L)) _) (Real.exp_pos _)
  have hdom := prod_zero_mem_connectionDomain_of_mem_chamberPhotonDomain_of_eq L (j + 1 + 1)
    (L ^ m * chamberFlowSide L m T K (j + 1)) (L ^ m) (L * L ^ (j + 1)) (by ring) hpos
    (Real.rpow_pos_of_pos hpos (-1 + 2 * ε)) (Real.rpow_pos_of_pos hpos (-1 + 3 * ε)) hA'
  have hside := chamberTerminalDensity_castSide ρ μk L (j + 1 + 1) (pow_succ' L (j + 1)).symm
    (show L ^ m * chamberFlowSide L m T K (j + 1) =
        L * (L ^ m * chamberFlowSide L m T K (j + 1 + 1)) by
      rw [chamberFlowSide_eq_mul_succ h.2.2.1 h.2.2.2]; ring)
    (chamberFlowSide_eq_mul_succ h.2.2.1 h.2.2.2)
    (show (L : ℝ) ^ (1 / 2 : ℝ) * Real.exp (-depthLogCharge L vK (K - (j + 1))) =
        Real.exp (-depthLogCharge L vK (K - (j + 1 + 1))) by
      have hs : K - (j + 1) = K - (j + 1 + 1) + 1 := by omega
      rw [hs, ← exp_neg_depthLogCharge_succ_mul_sqrt (NeZero.pos L) (K - (j + 1 + 1)),
        Real.sqrt_eq_rpow, mul_comm])
    (show L * L ^ (j + 1) * (L ^ m * chamberFlowSide L m T K (j + 1)) =
        L ^ (j + 1 + 1) * (L ^ m * chamberFlowSide L m T K (j + 1)) by ring) rfl F αχ' εv ms 𝔓 𝔓'
    h𝔓 A'
  refine (chamberTerminalDensity_congr_of_apply_eq ρ μk L (j + 1 + 1)
    (L ^ m * chamberFlowSide L m T K (j + 1)) (L * L ^ (j + 1) * L ^ m)
    (show L * L ^ (j + 1) * (L ^ m * chamberFlowSide L m T K (j + 1)) =
      L ^ (j + 1 + 1) * (L ^ m * chamberFlowSide L m T K (j + 1)) by ring)
    (fun x ↦ cubeIndex (L * L ^ (j + 1) * L ^ m) (chamberFlowSide L m T K (j + 1)) x.1)
    ((L : ℝ) ^ (1 / 2 : ℝ) * Real.exp (-depthLogCharge L vK (K - (j + 1)))) α αχ' εv ms
    (connectedPolymers (chamberFlowSide L m T K (j + 1))) 𝔓 𝔓 _ (extendFamily _ F.1.1) h𝓔p
    (extendFamily_mem_even_of_mem_chamberActivitySpace
      (chamberRealActivitySpace.val_mem_chamberActivitySpace F)) A' 0 rfl fun X ↦ ?_).trans
    (hside.symm.trans ?_)
  · exact ((extendFamily_apply_of_mem F.1.1 hdom).trans
      ((congrFun (congrFun hF X) ⟨_, hdom⟩).trans ((restrictFamily_apply _ _ X ⟨_, hdom⟩).trans
        (pairStepSum_eq_stepActivity ρ L α bE (L ^ m) (j + 1) (chamberFlowSide L m T K (j + 1))
          (hd := fun _ ↦ @instDecidableAnd _ _ inferInstance Finset.decidableDforallFinset)
          (depthMass L mbar K) (Real.exp (-depthLogCharge L vK (K - (j + 1)))) ε
          (fun _ ↦ Real.pi / Real.exp (-depthLogCharge L vK (K - (j + 1))))
          (depthLogCharge L vK (K - (j + 1)) ^ p0) (μ (j + 1))
          (chamberFlowPairActivity ρ L m T K vK ε α κd bE mbar p0 μ (j + 1)).1.1 X _)))).symm
  · exact congrArg (fun x : chamberFlowPairSpace L m T K vK ε α κd (j + 1 + 1) ↦
      chamberTerminalDensity ρ μk L (j + 1 + 1)
        (L * (L ^ m * chamberFlowSide L m T K (j + 1 + 1))) (L ^ (j + 1 + 1) * L ^ m) rfl
        (fun y ↦ cubeIndex (L ^ (j + 1 + 1) * L ^ m) (L * chamberFlowSide L m T K (j + 1 + 1))
          y.1)
        (Real.exp (-depthLogCharge L vK (K - (j + 1 + 1)))) α αχ' εv ms
        (connectedPolymers (L * chamberFlowSide L m T K (j + 1 + 1))) 𝔓' (extendFamily _ x.1.1)
        (extendFamily_mem_even_of_mem_chamberActivitySpace
          (chamberRealActivitySpace.val_mem_chamberActivitySpace x))
        (linkTransport (by rw [chamberFlowSide_eq_mul_succ h.2.2.1 h.2.2.2]; ring) A') 0)
      hcast.symm

end AbelianGauge
