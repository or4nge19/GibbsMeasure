/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberFlowPairOutputActivity

/-!
# The level-zero step's output density is the level-one density of the pair trajectory

QED3.tex 31a47c5 thm:term-density, proof l.14185–14186 ("Its coupling maps are the actual
trajectory maps") at the first step `j = 0`, ACTIVITY PART ONLY: the integrated density of level
`1` on the output torus of the level-zero step, with the activity of that step
(`𝓛δE_0^det + E_0^*(μ_0, ·)`, l.12730–12734, at the level-zero data of the trajectory,
l.13587–13588), is the density of level `1` on its native side with the activity `𝓔_1` of the pair
trajectory, at every background of `Dom_1` and the zero external connection. The levels
`j + 2 ≤ k_*` are
`exists_chargeCeiling_chamberTerminalDensity_stepActivity_eq_chamberFlowPairActivity_of_rate`.

* `exists_chargeCeiling_chamberTerminalDensity_levelZeroStep_eq_chamberFlowPairActivity_of_rate`
  (in `AbelianGauge`).

## References

* QED3.tex 31a47c5: l.6221–6224, l.12730–12734, l.13587–13588, l.14173–14189.
-/

@[expose] public section

noncomputable section

open Finset ExteriorAlgebra LatticeGauge LatticeGauge.Abelian AffineSignedPerm EuclideanSpace
  Filter Topology

namespace AbelianGauge

open Extraction Polymer

/-- WEAKER than the print, said first: only the ACTIVITY part of "Its coupling maps are the actual
trajectory maps" (l.14185–14186) is stated, at the first step `j = 0`; "its vacuum includes the box
normalization" is not. FREE DATA: the reference mass `μ_k`, the output character `α_χ'`, the vacuum
`ε^v` and the mass `m_s` (complex) are arbitrary and the same on both sides; the external families
are TWO families, `𝔓` on the output side of the level-zero step and `𝔓'` on the native side of
level `1`, tied only by the hypothesis `∑_X 𝔓'(X, 0) = ∑_X 𝔓(X, 0)`; both densities are read at
the zero external connection only, at a background of `Dom_1`. The data of the level-zero step are
the trajectory's (the family of `chamberFlowPairStepZero`): the lattice mass `m̄_K` (`depthMass`),
the charge `e_0`, the character `π/e_0`, `Γ = γ₅`, the mass `μ_0`, the box radius `v̂_K^{p₀}`, the
leg weight `h_0/4`, all polymer sets the connected polymers; every mass sequence in the window is
allowed (the produced masses included). No real part is taken. The frame is that of
`exists_chargeCeiling_chamberFlowPairActivity_eq_castSide_of_rate` (an existential threshold on
`m`, a ceiling `ē` asked of `e_{k_*}`, the hypotheses of prop:rgfl-scales), with `0 < k_*` and the
non-degenerate level data of level `0`.

**The output density of the level-zero step at the photon pair is the level-one density of the
pair trajectory** (QED3.tex 31a47c5 thm:term-density, proof l.14185–14186 at `j = 0`, the step's
activity l.12730–12734, the level-zero data l.13587–13588): for every background `A' ∈ Dom_1` on
the output torus of the level-zero step (`n = L L^0`), the integrated density of level `1` on the
output side of the step, with the activity `𝓛δE_0^det + E_0^*(μ_0, ·)` of the step (the reblocked
determinant shift plus `levelZeroScaledCorrection`), equals the density of level `1` on its native
side with the activity `𝓔_1` of the pair trajectory, at `linkTransport A'` and the zero external
connection. Proof: (ii) of `exists_chargeCeiling_chamberFlowPairActivity_eq_castSide_of_rate`
gives `𝓔_1 = castSide F` with `F` the restriction of the step's activity to `R̃_1 × 𝔛_1`; the
photon pair `(H A', 0)` lies there
(`prod_zero_mem_connectionDomain_of_mem_chamberPhotonDomain_of_eq`); then
`chamberTerminalDensity_congr_of_apply_eq` and `chamberTerminalDensity_castSide`.

HYPOTHESES ON `L`: `4 ^ 8 ≤ L` and `2400 ≤ L ^ (1/8 - 3/400)` beside the print's condition
`c_fl L^{−3/8+6/200} ≤ 1/16` (l.13377); they follow from it by arithmetic
(`four_pow_le_and_le_rpow_of_flowParameter`). `1 - ε < α` at the levels `≥ 1`, beside
`1 - ε̄ < α < 1` (l.20874, l.20879): not decided against the print. -/
theorem exists_chargeCeiling_chamberTerminalDensity_levelZeroStep_eq_chamberFlowPairActivity_of_rate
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
      0 < stopLevel L m r T K vK →
      ∀ h : 1 < L ∧ 0 < depthLogCharge L vK K ∧ 0 + 1 ≤ K ∧ m + 2 ≤ T + (K - (0 + 1)),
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
      ∀ (μk : ℝ) (αχ' : Set.powersetCard (Fin 3) 1 → ℝ) (εv ms : ℂ)
        (𝔓 : Finset (Fin 3 → ZMod (chamberFlowSide L m T K 0)) →
          (LatticeLink (Fin 3 → ZMod (L * L ^ 0 * (L ^ m * chamberFlowSide L m T K 0)))
            (Fin 3) → ℂ) → ℂ)
        (𝔓' : Finset (Fin 3 → ZMod (L * chamberFlowSide L m T K (0 + 1))) →
          (LatticeLink (Fin 3 → ZMod (L ^ (0 + 1) *
            (L * (L ^ m * chamberFlowSide L m T K (0 + 1))))) (Fin 3) → ℂ) → ℂ),
      ∑ X ∈ connectedPolymers (L * chamberFlowSide L m T K (0 + 1)), 𝔓' X 0 =
        ∑ X ∈ connectedPolymers (chamberFlowSide L m T K 0), 𝔓 X 0 →
      ∀ A' ∈ chamberPhotonDomain L (0 + 1) (L ^ m * chamberFlowSide L m T K 0)
          (L * L ^ 0) (by ring) (L ^ m)
          ((L : ℝ) ^ (1 / 2 : ℝ) * Real.exp (-depthLogCharge L vK K)) ε α,
      ∀ h𝓔 : ∀ Y ζ,
            reblockFamily (connectedPolymers (L * chamberFlowSide L m T K 0))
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
                    (fun _ ↦ Real.pi / Real.exp (-depthLogCharge L vK K))) X ζ)) Y ζ +
              levelZeroScaledCorrection chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
                (ZMod.torusCast (L ^ 0 * (L * (L ^ m * chamberFlowSide L m T K 0))))
                (fun x ↦ torusCoarse L (L ^ m * chamberFlowSide L m T K 0)
                  (torusCoarse (L ^ 0) (L * (L ^ m * chamberFlowSide L m T K 0)) x)) L
                (depthMass L mbar K) chamberGammaFive (L : ℝ)⁻¹
                (nestedPhaseMap (ZMod.torusCast (L ^ 0 * (L * (L ^ m *
                  chamberFlowSide L m T K 0)))) L 1 ZMod.torusLift)
                (Real.exp (-depthLogCharge L vK K)) α
                (fun _ ↦ Real.pi / Real.exp (-depthLogCharge L vK K)) (μ 0 : ℂ)
                (connectedPolymers (L * chamberFlowSide L m T K 0)) bE
                (depthLogCharge L vK K ^ p0)
                (fun g : ActivityLeg (L ^ 0 * (L * (L ^ m * chamberFlowSide L m T K 0)))
                    (L ^ 0 * L ^ m) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 ↦
                  activityLegWeight (Real.exp (-depthLogCharge L vK K) ^ (-1 / 4 : ℝ) / 4)
                    (Real.exp (-depthLogCharge L vK K) ^ (-1 / 4 + ε) / 4) (ofLex g).1)
                (connectedPolymers (L * chamberFlowSide L m T K 0))
                (connectedPolymers (L * chamberFlowSide L m T K 0))
                (connectedPolymers (L * chamberFlowSide L m T K 0)) Y ζ ∈
          CliffordAlgebra.even (0 : QuadraticForm ℂ _),
      chamberTerminalDensity ρ μk L (0 + 1) (L ^ m * chamberFlowSide L m T K 0) (L * L ^ 0 * L ^ m)
          (show L * L ^ 0 * (L ^ m * chamberFlowSide L m T K 0) =
            L ^ (0 + 1) * (L ^ m * chamberFlowSide L m T K 0) by ring)
          (fun x ↦ cubeIndex (L * L ^ 0 * L ^ m) (chamberFlowSide L m T K 0) x.1)
          ((L : ℝ) ^ (1 / 2 : ℝ) * Real.exp (-depthLogCharge L vK K)) α αχ' εv ms
          (connectedPolymers (chamberFlowSide L m T K 0)) 𝔓
            (fun Y ζ ↦ reblockFamily (connectedPolymers (L * chamberFlowSide L m T K 0))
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
                    (fun _ ↦ Real.pi / Real.exp (-depthLogCharge L vK K))) X ζ)) Y ζ +
              levelZeroScaledCorrection chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
                (ZMod.torusCast (L ^ 0 * (L * (L ^ m * chamberFlowSide L m T K 0))))
                (fun x ↦ torusCoarse L (L ^ m * chamberFlowSide L m T K 0)
                  (torusCoarse (L ^ 0) (L * (L ^ m * chamberFlowSide L m T K 0)) x)) L
                (depthMass L mbar K) chamberGammaFive (L : ℝ)⁻¹
                (nestedPhaseMap (ZMod.torusCast (L ^ 0 * (L * (L ^ m *
                  chamberFlowSide L m T K 0)))) L 1 ZMod.torusLift)
                (Real.exp (-depthLogCharge L vK K)) α
                (fun _ ↦ Real.pi / Real.exp (-depthLogCharge L vK K)) (μ 0 : ℂ)
                (connectedPolymers (L * chamberFlowSide L m T K 0)) bE
                (depthLogCharge L vK K ^ p0)
                (fun g : ActivityLeg (L ^ 0 * (L * (L ^ m * chamberFlowSide L m T K 0)))
                    (L ^ 0 * L ^ m) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 ↦
                  activityLegWeight (Real.exp (-depthLogCharge L vK K) ^ (-1 / 4 : ℝ) / 4)
                    (Real.exp (-depthLogCharge L vK K) ^ (-1 / 4 + ε) / 4) (ofLex g).1)
                (connectedPolymers (L * chamberFlowSide L m T K 0))
                (connectedPolymers (L * chamberFlowSide L m T K 0))
                (connectedPolymers (L * chamberFlowSide L m T K 0)) Y ζ)
          h𝓔 A' 0 =
        chamberTerminalDensity ρ μk L (0 + 1)
          (L * (L ^ m * chamberFlowSide L m T K (0 + 1))) (L ^ (0 + 1) * L ^ m) rfl
          (fun x ↦ cubeIndex (L ^ (0 + 1) * L ^ m) (L * chamberFlowSide L m T K (0 + 1)) x.1)
          (Real.exp (-depthLogCharge L vK (K - (0 + 1)))) α αχ' εv ms
          (connectedPolymers (L * chamberFlowSide L m T K (0 + 1))) 𝔓'
          (extendFamily _
            (chamberFlowPairActivity ρ L m T K vK ε α κd bE mbar p0 μ (0 + 1)).1.1)
          (extendFamily_mem_even_of_mem_chamberActivitySpace
            (chamberRealActivitySpace.val_mem_chamberActivitySpace _))
          (linkTransport (by rw [chamberFlowSide_eq_mul_succ h.2.2.1 h.2.2.2]; ring) A') 0 := by
  intro κd hκd1 hκd2 ε hε hεbar hα
  refine (exists_chargeCeiling_chamberFlowPairActivity_eq_castSide_of_rate hρ hρ1 L hL hL8
    hL2400 hα0 hα1 bE hbE hLfl κd hκd1 hκd2 ε hε hεbar hα).mono fun m hm p0 ↦ ?_
  obtain ⟨ē, hē, H⟩ := hm p0
  refine ⟨ē, hē, fun r T K vK mbar hvK hr hscale h31 hT hK hmbar hstop μ hμ ht h ↦ ?_⟩
  obtain ⟨F, hF, hcast⟩ := (H r T K vK mbar hvK hr hscale h31 hT hK hmbar hstop μ hμ).2.1 ht h
  intro μk αχ' εv ms 𝔓 𝔓' h𝔓 A' hA' h𝓔
  have hp : Fact (0 < depthLogCharge L vK K ^ p0) := ⟨Real.rpow_pos_of_pos h.2.1 _⟩
  have he : 0 < Real.exp (-depthLogCharge L vK K) := Real.exp_pos _
  have hw₁ : 0 < Real.exp (-depthLogCharge L vK K) ^ (-1 / 4 : ℝ) / 4 :=
    div_pos (Real.rpow_pos_of_pos he _) four_pos
  have hw₂ : 0 < Real.exp (-depthLogCharge L vK K) ^ (-1 / 4 + ε) / 4 :=
    div_pos (Real.rpow_pos_of_pos he _) four_pos
  have hl : Fact (∀ g : ActivityLeg (L ^ 0 * (L * (L ^ m * chamberFlowSide L m T K 0)))
      (L ^ 0 * L ^ m) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2,
      0 < activityLegWeight (Real.exp (-depthLogCharge L vK K) ^ (-1 / 4 : ℝ) / 4)
        (Real.exp (-depthLogCharge L vK K) ^ (-1 / 4 + ε) / 4) (ofLex g).1) :=
    ⟨fun _ ↦ activityLegWeight_pos hw₁ hw₂ _⟩
  have hl' : Fact (∀ g, 0 < Sum.elim (fun _ ↦ Real.sqrt 48)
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
  have hf : Fact (∀ g : ActivityLeg (L * L ^ 0 * (L ^ m * chamberFlowSide L m T K 0))
      (L * L ^ 0 * L ^ m) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2,
      0 < (activityLegWeight (((L : ℝ) ^ (1 / 2 : ℝ) *
        Real.exp (-depthLogCharge L vK K)) ^ (-1 / 4 : ℝ))
        (((L : ℝ) ^ (1 / 2 : ℝ) * Real.exp (-depthLogCharge L vK K)) ^
          (-1 / 4 + ε)) (ofLex g).1).toNNReal) :=
    fact_activityLegWeight_pos (mul_pos (Real.rpow_pos_of_pos
      (Nat.cast_pos.2 (NeZero.pos L)) _) he)
  have hf' := chamberFlowSpace.fact_weight_pos L m T K vK ε 0
  have hpos : (0 : ℝ) < (L : ℝ) ^ (1 / 2 : ℝ) * Real.exp (-depthLogCharge L vK K) :=
    mul_pos (Real.rpow_pos_of_pos (Nat.cast_pos.2 (NeZero.pos L)) _) he
  have hdom := prod_zero_mem_connectionDomain_of_mem_chamberPhotonDomain_of_eq L (0 + 1)
    (L ^ m * chamberFlowSide L m T K 0) (L ^ m) (L * L ^ 0) (by ring) hpos
    (Real.rpow_pos_of_pos hpos (-1 + 2 * ε)) (Real.rpow_pos_of_pos hpos (-1 + 3 * ε)) hA'
  have hside := chamberTerminalDensity_castSide ρ μk L (0 + 1) (pow_succ' L 0).symm
    (show L ^ m * chamberFlowSide L m T K 0 =
        L * (L ^ m * chamberFlowSide L m T K (0 + 1)) by
      rw [chamberFlowSide_eq_mul_succ h.2.2.1 h.2.2.2]; ring)
    (chamberFlowSide_eq_mul_succ h.2.2.1 h.2.2.2)
    (show (L : ℝ) ^ (1 / 2 : ℝ) * Real.exp (-depthLogCharge L vK K) =
        Real.exp (-depthLogCharge L vK (K - (0 + 1))) by
      have hs : K = K - (0 + 1) + 1 := by omega
      rw [show depthLogCharge L vK K = depthLogCharge L vK (K - (0 + 1) + 1) by rw [← hs],
        ← exp_neg_depthLogCharge_succ_mul_sqrt (NeZero.pos L) (K - (0 + 1)),
        Real.sqrt_eq_rpow, mul_comm])
    (show L * L ^ 0 * (L ^ m * chamberFlowSide L m T K 0) =
        L ^ (0 + 1) * (L ^ m * chamberFlowSide L m T K 0) by ring) rfl F αχ' εv ms 𝔓 𝔓'
    h𝔓 A'
  refine (chamberTerminalDensity_congr_of_apply_eq ρ μk L (0 + 1)
    (L ^ m * chamberFlowSide L m T K 0) (L * L ^ 0 * L ^ m)
    (show L * L ^ 0 * (L ^ m * chamberFlowSide L m T K 0) =
      L ^ (0 + 1) * (L ^ m * chamberFlowSide L m T K 0) by ring)
    (fun x ↦ cubeIndex (L * L ^ 0 * L ^ m) (chamberFlowSide L m T K 0) x.1)
    ((L : ℝ) ^ (1 / 2 : ℝ) * Real.exp (-depthLogCharge L vK K)) α αχ' εv ms
    (connectedPolymers (chamberFlowSide L m T K 0)) 𝔓 𝔓 _ (extendFamily _ F.1.1) h𝓔
    (extendFamily_mem_even_of_mem_chamberActivitySpace
      (chamberRealActivitySpace.val_mem_chamberActivitySpace F)) A' 0 rfl fun X ↦ ?_).trans
    (hside.symm.trans ?_)
  · exact ((extendFamily_apply_of_mem F.1.1 hdom).trans
      ((congrFun (congrFun hF X) ⟨_, hdom⟩).trans
        (restrictFamily_apply _ _ X ⟨_, hdom⟩))).symm
  · exact congrArg (fun x : chamberFlowPairSpace L m T K vK ε α κd (0 + 1) ↦
      chamberTerminalDensity ρ μk L (0 + 1)
        (L * (L ^ m * chamberFlowSide L m T K (0 + 1))) (L ^ (0 + 1) * L ^ m) rfl
        (fun y ↦ cubeIndex (L ^ (0 + 1) * L ^ m) (L * chamberFlowSide L m T K (0 + 1)) y.1)
        (Real.exp (-depthLogCharge L vK (K - (0 + 1)))) α αχ' εv ms
        (connectedPolymers (L * chamberFlowSide L m T K (0 + 1))) 𝔓' (extendFamily _ x.1.1)
        (extendFamily_mem_even_of_mem_chamberActivitySpace
          (chamberRealActivitySpace.val_mem_chamberActivitySpace x))
        (linkTransport (by rw [chamberFlowSide_eq_mul_succ h.2.2.1 h.2.2.2]; ring) A') 0)
      hcast.symm

end AbelianGauge
