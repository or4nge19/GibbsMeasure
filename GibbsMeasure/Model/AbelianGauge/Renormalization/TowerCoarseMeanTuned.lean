/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.TowerCoarseMean
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberTunedInteractionField

/-!
# `𝖤^{A'} 𝒟 = D_{k⋆}(𝒜') - K_E` with the bound of `K_E`, on the tuned trajectory at `A + c_θ`

QED3_supplement.tex, Proposition 6.2, proof, Step 1 (ii) (l.5175–5178): "With
`δ𝒟 := 𝒟 - 𝖤^{A'} 𝒟` one has `𝖤^{A'} 𝒟 = D_{k⋆}(𝒜') - K_E`, where the moduli of the entries
of `K_E` have a sum not exceeding `ℓ_⋆³ δ_⋆`". `TowerCoarseMean` has the identity at every
real element of `Dom_{k⋆}` and every incoming mass whose produced masses are bounded below the
stop; `ChamberTunedInteractionField` has the bound at the stop of the tuned trajectory at the
field `A^g + c_θ`. This file joins the two in one statement at the same field, the same mass
and the same interaction.

* `AbelianGauge.exists_constants_forall_chamberTunedFlowPair_stop_setIntegral_det_mul_eq_wilson`:
  at every Wilson parameter `0 < ρ < 1`; the statement without the suffix is its instance at
  `ρ = 1/2`.

## References

* QED3_supplement.tex: Theorem 5.16, proof, Steps 8–9 (l.4582–4604); Proposition 6.2, proof,
  Step 1 (l.5139–5184).
-/

@[expose] public section

noncomputable section

open Finset Filter Topology MeasureTheory ProbabilityTheory ExteriorAlgebra LatticeGauge
  LatticeGauge.Abelian AffineSignedPerm EuclideanSpace
open scoped ComplexOrder

namespace AbelianGauge

open Extraction Polymer CubicalCell Parametrix ChamberDirac Localization SimpleGraph Matrix
  ExteriorAlgebra.WeightedEven

/-- WEAKER THAN THE PRINT, said first: the field is the gauge representative `A' = A^g + c_θ`,
`A^g = A - ∇λ₀`, of a mean-zero real `A` with `|curl A| ≤ P ≤ v_⋆^{19}` (the print: `A`
coclosed, l.5141); the frame is the carrier's terminal ceiling set (`r = 2`, `p = 19`,
`b_- = 1 - L⁻¹`, `C^F ≥ 𝒮`, `γ^F ≤ 24` free).

**`𝖤^{A'} 𝒟 = D_{k⋆}(𝒜') - K_E` and the sum of the moduli of the entries of `K_E` is at most
`ℓ_⋆³ δ_⋆`, at the stop of the tuned trajectory, at every Wilson parameter `0 < ρ < 1`**
(QED3_supplement.tex l.5175–5178, Step 1 (ii), its first sentence; l.4589–4592 and l.4601; the
supplement's `0 < ρ < 1`, l.4412): with the constants and the frame of
`exists_constants_forall_chamberTunedFlowPair_stop_field_interaction_le_wilson`, at the stop
level `j + 1 = k_⋆`, for every `θ`, every mean-zero real `A` with `|curl A| ≤ P ≤ v_⋆^{19}`, the
field `A' = A^g + c_θ` and the evaluated interaction `V` of the produced mass and activity of the
tuned initial pair at the photon field of `A'` (the charge `e_⋆`, the character `π / e_⋆`):
(1) for all indices `a`, `c`, `∫_{Box} det B · 𝒟_{ac} = (∫_{Box} det B) (D_{ac} - (K_E)_{ac})`,
where `B` and `𝒟` are the blocked and the coarse operator of the tower at the lattice mass
`m̄_K + m_0` of the tuned incoming mass `m_0` and the terminal field `(L^{k⋆})^{1/2} A'`,
`D = D_{k⋆}(H_{k⋆} A' + A_χ)` and `(K_E)_{ac}` the coefficient of `ψ̄_a ψ_c` of `V`; (2) the
moduli of these coefficients have a sum at most `C_0² · 4 K_pol e_⋆^{3/4-8ε} (ℓ_⋆/M)³ =
ℓ_⋆³ δ_⋆`. The integral `∫_{Box} det B` is a positive real there
(`exists_chargeCeiling_flowPairNative_stop_mixture_and_weights`), so (1) is the identity of the
means under the measure proportional to `det B mup`. `K_E` contains the mass term of the
interaction, which vanishes at the stop of the tuned trajectory (`m_{k⋆} = 0`). Proof: the
identity of `exists_chargeCeiling_flowPairNative_stop_setIntegral_det_mul_eq` at `A'` (in
`Dom_{k⋆}` by `exists_chargeCeiling_sub_gradient_mem_chamberPhotonDomain_of_flow`) and the
tuned incoming mass, whose produced masses are at most `e_i^{3/4-8ε}/8` below the stop
(`exists_chargeCeiling_chamberFlowPairProduced_controlled_of_rate`); the activity of the level
is the produced one (`chamberFlowPairActivity_chamberFlowPairProduced`). GENERALISATION of the
statement at `ρ = 1/2`, its instance below; `ρ < 1` is used by the identity of the means. -/
theorem exists_constants_forall_chamberTunedFlowPair_stop_setIntegral_det_mul_eq_wilson {ρ : ℝ}
    (hρ : 0 < ρ) (hρ1 : ρ < 1) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1)
    [∀ a b : ℕ, LinearOrder (ActivityLeg a b (Fin 2 ⊕ Fin 2))]
    [∀ a b c : ℕ, LinearOrder (FirstLeg a b (Fin 2 ⊕ Fin 2) (Fin 3 → ZMod c))]
    [∀ c : ℕ, LinearOrder ((Fin 3 → ZMod c) × (Fin 2 ⊕ Fin 2))]
    [∀ c : ℕ, LinearOrder (ChamberSite c × (Fin 2 ⊕ Fin 2))] :
    ∃ CP γP : ℝ, 0 ≤ CP ∧ 0 < γP ∧ ∃ 𝒮 : ℝ, 1 ≤ 𝒮 ∧
    ∀ (L : ℕ) [NeZero L], Odd L →
    ∀ {κb : Type} [Fintype κb] (bE : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L)),
    IsReflectionEigenbasis bE →
    61 * (sizeConst * count₀) * (L : ℝ) ^ (-(3 / 8 : ℝ) + 6 / 200) ≤ 1 / 16 →
    ∀ κd : ℝ, 7 * decay₀ + 7 ≤ κd → κd ≤ L * (κd - 6 * decay₀ - 4) - 1 →
    ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 200 → 1 - ε < α →
    ∀ p0 : ℝ, ∀ᶠ m in atTop,
    ∃ ē : ℝ, 0 < ē ∧
      ∀ {CF γF : ℝ}, 𝒮 ≤ CF → 0 < γF → γF ≤ 24 →
      ∀ (T K : ℕ) (vK mbar eBar0 CSigma gammaSigma e' : ℝ), 0 ≤ CSigma → 0 ≤ gammaSigma →
      e' ∈ terminalCeilingSet eBar0 ε L ((L : ℝ) ^ m) (terminalCalibConst CP γP CF γF)
        orderedKZero CSigma gammaSigma →
      Real.exp (-vK) ≤ e' → depthSizeIndex L m 2 T vK 0 ≤ 0 →
      stopDepth L m 2 T vK < K → 1 ≤ p0 → 0 < mbar →
      Real.exp (-depthLogCharge L vK (K - stopLevel L m 2 T K vK)) ≤ ē →
      ∀ j : ℕ, j + 1 = stopLevel L m 2 T K vK →
      ∀ P : ℝ, 0 ≤ P → P ≤ depthLogCharge L vK (K - (j + 1)) ^ 19 →
      ∀ θ : Fin 3 → ℝ, ∀ A ∈ terminalSmall (Fin 3)
          (L * (L ^ m * chamberFlowSide L m T K (j + 1))) P, dirMean A = 0 →
      ∀ A' : LatticeLink (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m T K (j + 1)))) (Fin 3) → ℝ,
        A' = (A - gradient (Pi.single · 1) (basePointPotential A 0) + fun l : LatticeLink (Fin 3 →
        ZMod (L * (L ^ m * chamberFlowSide L m T K (j + 1)))) (Fin 3) ↦ θ l.dir / ((Real.exp
        (-depthLogCharge L vK (K - (j + 1)))) * (((L * (L ^ m * chamberFlowSide L m T K (j + 1))) :
        ℕ) : ℝ))) →
      ∀ V : ExteriorAlgebra ℂ (((Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m T K (j + 1)))) ×
        (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2 → ℂ), V = (chamberStepInteraction ρ ((L : ℝ) ^ (j + 1) *
        depthMass L mbar K) L (j + 1) (L * (L ^ m * chamberFlowSide L m T K (j + 1))) (L ^ (j + 1) *
        L ^ m) rfl (fun x ↦ cubeIndex (L ^ (j + 1) * L ^ m) (L * chamberFlowSide L m T K (j + 1))
        x.1) (Real.exp (-depthLogCharge L vK (K - (j + 1)))) α (fun _ ↦ Real.pi / Real.exp
        (-depthLogCharge L vK (K - (j + 1)))) ((((chamberFlowPairProduced ρ L m T K vK ε α κd
        bE mbar p0 (chamberTunedFlowPair L m T K vK ε α κd ρ bE mbar p0 2).1 (j + 1)).1 : ℝ) :
        ℂ)) (connectedPolymers (L * chamberFlowSide L m T K (j + 1))) (extendFamily _
        (chamberFlowPairProduced ρ L m T K vK ε α κd bE mbar p0 (chamberTunedFlowPair L m T K
        vK ε α κd ρ bE mbar p0 2).1 (j + 1)).2.1.1) (chamberPhotonField L (j + 1) (L * (L ^ m
        * chamberFlowSide L m T K (j + 1))) rfl A') 0) →
      (∀ a c : (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m T K (j + 1)))) × (Fin 2 ⊕ Fin 2), ∫ z
        in towerBox (Fin 3) L (κ := κb) (j + 1) (L * (L ^ m * chamberFlowSide L m T K (j + 1))) (fun
        k : Fin (j + 1) ↦ depthLogCharge L vK (K - (j - (k : ℕ))) ^ p0), (towerBlockedOperator L
        chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ (j + 1) (L * (L ^ m * chamberFlowSide L m T K
        (j + 1))) (Real.exp (-depthLogCharge L vK K)) (fun _ ↦ Real.pi / Real.exp (-depthLogCharge L
        vK K)) ((depthMass L mbar K) + (chamberTunedFlowPair L m T K vK ε α κd ρ bE mbar p0
        2).1) (towerCurlScale L (Fin 3) (j + 1) • A') (fun i l ↦ towerFluctOfBasis (Fin 3) L bE (j +
        1) (L * (L ^ m * chamberFlowSide L m T K (j + 1))) z ⟨i, l⟩)).det * towerCoarseOperator L
        chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ (j + 1) (L * (L ^ m * chamberFlowSide L m T K
        (j + 1))) (Real.exp (-depthLogCharge L vK K)) (fun _ ↦ Real.pi / Real.exp (-depthLogCharge L
        vK K)) ((depthMass L mbar K) + (chamberTunedFlowPair L m T K vK ε α κd ρ bE mbar p0
        2).1) (towerCurlScale L (Fin 3) (j + 1) • A') (fun i l ↦ towerFluctOfBasis (Fin 3) L bE (j +
        1) (L * (L ^ m * chamberFlowSide L m T K (j + 1))) z ⟨i, l⟩) a c ∂(Measure.pi fun _ ↦
        gaussianReal 0 1) = (∫ z in towerBox (Fin 3) L (κ := κb) (j + 1) (L * (L ^ m *
        chamberFlowSide L m T K (j + 1))) (fun k : Fin (j + 1) ↦ depthLogCharge L vK (K - (j - (k :
        ℕ))) ^ p0), (towerBlockedOperator L chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ (j + 1) (L
        * (L ^ m * chamberFlowSide L m T K (j + 1))) (Real.exp (-depthLogCharge L vK K)) (fun _ ↦
        Real.pi / Real.exp (-depthLogCharge L vK K)) ((depthMass L mbar K) + (chamberTunedFlowPair L
        m T K vK ε α κd ρ bE mbar p0 2).1) (towerCurlScale L (Fin 3) (j + 1) • A') (fun i l ↦
        towerFluctOfBasis (Fin 3) L bE (j + 1) (L * (L ^ m * chamberFlowSide L m T K (j + 1))) z ⟨i,
        l⟩)).det ∂(Measure.pi fun _ ↦ gaussianReal 0 1)) * (coarseOperatorC (n := 2) (ZMod.torusCast
        (L ^ (j + 1) * (L * (L ^ m * chamberFlowSide L m T K (j + 1))))) chamberGamma ![6, 6 * √2, 6
        * √2, 6] ρ (fun x ↦ torusBlockIndex (L ^ (j + 1)) (L * (L ^ m * chamberFlowSide L m T
        K (j + 1))) (siteCast (rfl : L ^ (j + 1) * (L * (L ^ m * chamberFlowSide L m T K (j + 1))) =
        L ^ (j + 1) * (L * (L ^ m * chamberFlowSide L m T K (j + 1)))) x)) ((L ^ (j + 1) : ℕ) : ℝ)⁻¹
        (blockPenaltyCoeff L (j + 1)) ((L : ℝ) ^ (j + 1) * depthMass L mbar K) (linkPhaseC (Real.exp
        (-depthLogCharge L vK (K - (j + 1)))) (chamberPhotonField L (j + 1) (L * (L ^ m *
        chamberFlowSide L m T K (j + 1))) rfl A' + 0 + chamberSeamField (L ^ (j + 1) * (L * (L ^ m *
        chamberFlowSide L m T K (j + 1)))) (fun _ ↦ Real.pi / Real.exp (-depthLogCharge L vK (K - (j
        + 1)))))) (chamberSitePhase L (j + 1) (Real.exp (-depthLogCharge L vK (K - (j + 1))))
        (chamberPhotonField L (j + 1) (L * (L ^ m * chamberFlowSide L m T K (j + 1))) rfl A' + 0 +
        chamberSeamField (L ^ (j + 1) * (L * (L ^ m * chamberFlowSide L m T K (j + 1)))) (fun _ ↦
        Real.pi / Real.exp (-depthLogCharge L vK (K - (j + 1)))))) a c - pairCoeff (toLex (a, (1 :
        Fin 2))) (toLex (c, (0 : Fin 2))) V)) ∧
      ∑ a : ((Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m T K (j + 1)))) × (Fin 2 ⊕ Fin 2)), ∑ c
        : ((Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m T K (j + 1)))) × (Fin 2 ⊕ Fin 2)),
        ‖pairCoeff (toLex (a, (1 : Fin 2))) (toLex (c, (0 : Fin 2))) V‖ ≤ (terminalCalibConst CP γP
        CF γF) ^ 2 * (4 * count₀ * (Real.exp (-depthLogCharge L vK (K - (j + 1)))) ^ (3 / 4 - 8 * ε)
        * ((L * chamberFlowSide L m T K (j + 1) : ℕ) : ℝ) ^ 3) := by
  obtain ⟨CP, γP, hCP, hγP, 𝒮, h𝒮, HB⟩ :=
    exists_constants_forall_chamberTunedFlowPair_stop_field_interaction_le_wilson hρ hρ1.le
      hα0 hα1
  refine ⟨CP, γP, hCP, hγP, 𝒮, h𝒮, fun L _ hL κb _ bE hbE hLfl ↦ ?_⟩
  intro κd hκd1 hκd2 ε hε hεbar hα p0
  obtain ⟨hL8, -⟩ := four_pow_le_and_le_rpow_of_flowParameter hLfl
  have hL13 : 13 ≤ L := by omega
  have hL1 : 1 < L := by omega
  filter_upwards [HB L hL bE hbE hLfl κd hκd1 hκd2 ε hε hεbar hα p0,
    exists_chargeCeiling_flowPairNative_stop_setIntegral_det_mul_eq (ρ := ρ) hρ hρ1
      L hL hα0 hα1 bE hbE hLfl κd hκd1 hκd2 ε hε hεbar hα p0,
    exists_chargeCeiling_chamberFlowPairProduced_controlled_of_rate (ρ := ρ) hρ hρ1.le
      L hL hα0 hα1 bE hbE hLfl κd hκd1 hκd2 ε hε hεbar hα] with m h1 h2 h3
  refine h1.elim fun ē₁ H1 ↦ h2.elim fun ē₂ H2 ↦ (h3 p0).elim fun ē₃ H3 ↦
    (exists_chargeCeiling_sub_gradient_mem_chamberPhotonDomain_of_flow hα0 hα1 L hL hL13 bE m
      ((19 : ℕ) : ℝ) hε.le hεbar).elim fun ē₄ H4 ↦
    ⟨min (min ē₁ ē₂) (min ē₃ ē₄), lt_min (lt_min H1.1 H2.1) (lt_min H3.1 H4.1), ?_⟩
  intro CF γF hCF hγF hγF24 T K vK mbar eBar0 CSigma gammaSigma e' hCS hgS he' hvK hT hK hp0
    hmbar hstop j hj P hP0 hPle θ A hA hmean A' hA' V hV
  subst hA'
  have hck : count₀ = orderedKZero := by rw [Polymer.count₀_eq, orderedKZero]
  -- the scales of the stop
  obtain ⟨-, h8K, hlogK, hscale⟩ := scale_of_mem_terminalCeilingSet he' hvK
  obtain ⟨-, -, g31, -⟩ := he'.2.2 vK hlogK
  have hvK0 : 0 < vK := by linarith only [h8K]
  have hL0 : (0 : ℝ) ≤ L := Nat.cast_nonneg L
  have h15 : 15 ≤ vK := by linarith only [g31, hL0]
  have h31 : (31 * L + 16 : ℝ) < vK ^ 2 := by nlinarith only [g31, h8K, sq_nonneg (vK - 8)]
  obtain ⟨-, -, -, -, t1, -⟩ := he'.2.2 (depthLogCharge L vK (K - (j + 1)))
    (hlogK.trans (le_depthLogCharge hL1.le _))
  have hc : (orderedFluctuationConstant + 2) *
      Real.exp (-depthLogCharge L vK (K - (j + 1))) ^ ε ≤ (1 - (L : ℝ) ^ (-ε / 2)) / 16 := by
    rw [← Real.exp_mul]
    have ht : -depthLogCharge L vK (K - (j + 1)) * ε = -ε * depthLogCharge L vK (K - (j + 1)) :=
      by ring
    rw [ht]
    linarith only [t1]
  have hcX : 61 * (sizeConst * count₀) ≤ orderedFluctuationConstant := by
    rw [hck]
    unfold orderedFluctuationConstant orderedVolumeConstant sizeConst
    exact le_of_eq (by ring)
  -- the produced masses of the tuned pair below the stop
  obtain ⟨hpair, -, -, -, -, -, hbd, -⟩ := H3.2 2 T K vK mbar orderedFluctuationConstant _ rfl
    (by rw [← hj]; exact hc) h15 le_rfl hscale h31 hT hK hcX hp0 hmbar
    (hstop.trans ((min_le_right _ _).trans (min_le_left _ _)))
  beta_reduce at hbd
  have h18 : ∀ x y : ℝ, x ≤ 1 / 8 * y → 0 ≤ y → x ≤ y := fun x y h hy ↦ by linarith
  have hmass : ∀ i < stopLevel L m 2 T K vK,
      |(chamberFlowPairProduced ρ L m T K vK ε α κd bE mbar p0
        (chamberTunedFlowPair L m T K vK ε α κd ρ bE mbar p0 2).1 i).1| ≤
        Real.exp (-depthLogCharge L vK (K - i)) ^ (3 / 4 - 8 * ε) := fun i hi ↦ by
    rw [hpair]
    exact h18 _ _ (hbd i hi.le).1 (Real.rpow_nonneg (Real.exp_pos _).le _)
  -- the field `A^g + c_θ` lies in the domain
  have hdom := H4.2 2 T K vK hvK0 hscale h31 hT hK
    (hstop.trans ((min_le_right _ _).trans (min_le_right _ _))) j hj P hP0
    (by rw [Real.rpow_natCast]; exact hPle) (fun A ↦ basePointPotential A 0)
    (Real.exp (-depthLogCharge L vK (K - (j + 1)))) θ A hA
  refine ⟨fun a c ↦ ?_, (H1.2 hCF hγF hγF24 T K vK mbar eBar0 CSigma gammaSigma e' hCS hgS he'
    hvK hT hK hp0 hmbar (hstop.trans ((min_le_left _ _).trans (min_le_left _ _))) j hj P hP0
    hPle θ A hA hmean V hV).2.1⟩
  have hM := H2.2 2 T K vK mbar (by linarith only [h15]) le_rfl hscale h31 hT hK hmbar
    (hstop.trans ((min_le_left _ _).trans (min_le_right _ _))) _ hmass (fun _ _ _ ↦ 0)
    (fun _ _ ↦ rfl) j hj _ hdom a c
  rw [chamberFlowPairActivity_chamberFlowPairProduced] at hM
  subst hV
  exact hM

/-- **`𝖤^{A'} 𝒟 = D_{k⋆}(𝒜') - K_E` with the bound of `K_E` at the stop of the tuned trajectory,
at `ρ = 1/2`** (the value QED3.tex 31a47c5 l.949–950, l.21403 fixes for the continuum theorem;
the print has `0 < ρ < 1`, QED3_supplement.tex l.4412): the instance `ρ = 1/2` of
`exists_constants_forall_chamberTunedFlowPair_stop_setIntegral_det_mul_eq_wilson`, with its
weaker-than-print items. -/
theorem exists_constants_forall_chamberTunedFlowPair_stop_setIntegral_det_mul_eq {α : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α < 1)
    [∀ a b : ℕ, LinearOrder (ActivityLeg a b (Fin 2 ⊕ Fin 2))]
    [∀ a b c : ℕ, LinearOrder (FirstLeg a b (Fin 2 ⊕ Fin 2) (Fin 3 → ZMod c))]
    [∀ c : ℕ, LinearOrder ((Fin 3 → ZMod c) × (Fin 2 ⊕ Fin 2))]
    [∀ c : ℕ, LinearOrder (ChamberSite c × (Fin 2 ⊕ Fin 2))] :
    ∃ CP γP : ℝ, 0 ≤ CP ∧ 0 < γP ∧ ∃ 𝒮 : ℝ, 1 ≤ 𝒮 ∧
    ∀ (L : ℕ) [NeZero L], Odd L →
    ∀ {κb : Type} [Fintype κb] (bE : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L)),
    IsReflectionEigenbasis bE →
    61 * (sizeConst * count₀) * (L : ℝ) ^ (-(3 / 8 : ℝ) + 6 / 200) ≤ 1 / 16 →
    ∀ κd : ℝ, 7 * decay₀ + 7 ≤ κd → κd ≤ L * (κd - 6 * decay₀ - 4) - 1 →
    ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 200 → 1 - ε < α →
    ∀ p0 : ℝ, ∀ᶠ m in atTop,
    ∃ ē : ℝ, 0 < ē ∧
      ∀ {CF γF : ℝ}, 𝒮 ≤ CF → 0 < γF → γF ≤ 24 →
      ∀ (T K : ℕ) (vK mbar eBar0 CSigma gammaSigma e' : ℝ), 0 ≤ CSigma → 0 ≤ gammaSigma →
      e' ∈ terminalCeilingSet eBar0 ε L ((L : ℝ) ^ m) (terminalCalibConst CP γP CF γF)
        orderedKZero CSigma gammaSigma →
      Real.exp (-vK) ≤ e' → depthSizeIndex L m 2 T vK 0 ≤ 0 →
      stopDepth L m 2 T vK < K → 1 ≤ p0 → 0 < mbar →
      Real.exp (-depthLogCharge L vK (K - stopLevel L m 2 T K vK)) ≤ ē →
      ∀ j : ℕ, j + 1 = stopLevel L m 2 T K vK →
      ∀ P : ℝ, 0 ≤ P → P ≤ depthLogCharge L vK (K - (j + 1)) ^ 19 →
      ∀ θ : Fin 3 → ℝ, ∀ A ∈ terminalSmall (Fin 3)
          (L * (L ^ m * chamberFlowSide L m T K (j + 1))) P, dirMean A = 0 →
      ∀ A' : LatticeLink (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m T K (j + 1)))) (Fin 3) → ℝ,
        A' = (A - gradient (Pi.single · 1) (basePointPotential A 0) + fun l : LatticeLink (Fin 3 →
        ZMod (L * (L ^ m * chamberFlowSide L m T K (j + 1)))) (Fin 3) ↦ θ l.dir / ((Real.exp
        (-depthLogCharge L vK (K - (j + 1)))) * (((L * (L ^ m * chamberFlowSide L m T K (j + 1))) :
        ℕ) : ℝ))) →
      ∀ V : ExteriorAlgebra ℂ (((Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m T K (j + 1)))) ×
        (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2 → ℂ), V = (chamberStepInteraction (1 / 2) ((L : ℝ) ^ (j + 1) *
        depthMass L mbar K) L (j + 1) (L * (L ^ m * chamberFlowSide L m T K (j + 1))) (L ^ (j + 1) *
        L ^ m) rfl (fun x ↦ cubeIndex (L ^ (j + 1) * L ^ m) (L * chamberFlowSide L m T K (j + 1))
        x.1) (Real.exp (-depthLogCharge L vK (K - (j + 1)))) α (fun _ ↦ Real.pi / Real.exp
        (-depthLogCharge L vK (K - (j + 1)))) ((((chamberFlowPairProduced (1 / 2) L m T K vK ε α κd
        bE mbar p0 (chamberTunedFlowPair L m T K vK ε α κd (1 / 2) bE mbar p0 2).1 (j + 1)).1 : ℝ) :
        ℂ)) (connectedPolymers (L * chamberFlowSide L m T K (j + 1))) (extendFamily _
        (chamberFlowPairProduced (1 / 2) L m T K vK ε α κd bE mbar p0 (chamberTunedFlowPair L m T K
        vK ε α κd (1 / 2) bE mbar p0 2).1 (j + 1)).2.1.1) (chamberPhotonField L (j + 1) (L * (L ^ m
        * chamberFlowSide L m T K (j + 1))) rfl A') 0) →
      (∀ a c : (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m T K (j + 1)))) × (Fin 2 ⊕ Fin 2), ∫ z
        in towerBox (Fin 3) L (κ := κb) (j + 1) (L * (L ^ m * chamberFlowSide L m T K (j + 1))) (fun
        k : Fin (j + 1) ↦ depthLogCharge L vK (K - (j - (k : ℕ))) ^ p0), (towerBlockedOperator L
        chamberGamma ![6, 6 * √2, 6 * √2, 6] (1 / 2) (j + 1) (L * (L ^ m * chamberFlowSide L m T K
        (j + 1))) (Real.exp (-depthLogCharge L vK K)) (fun _ ↦ Real.pi / Real.exp (-depthLogCharge L
        vK K)) ((depthMass L mbar K) + (chamberTunedFlowPair L m T K vK ε α κd (1 / 2) bE mbar p0
        2).1) (towerCurlScale L (Fin 3) (j + 1) • A') (fun i l ↦ towerFluctOfBasis (Fin 3) L bE (j +
        1) (L * (L ^ m * chamberFlowSide L m T K (j + 1))) z ⟨i, l⟩)).det * towerCoarseOperator L
        chamberGamma ![6, 6 * √2, 6 * √2, 6] (1 / 2) (j + 1) (L * (L ^ m * chamberFlowSide L m T K
        (j + 1))) (Real.exp (-depthLogCharge L vK K)) (fun _ ↦ Real.pi / Real.exp (-depthLogCharge L
        vK K)) ((depthMass L mbar K) + (chamberTunedFlowPair L m T K vK ε α κd (1 / 2) bE mbar p0
        2).1) (towerCurlScale L (Fin 3) (j + 1) • A') (fun i l ↦ towerFluctOfBasis (Fin 3) L bE (j +
        1) (L * (L ^ m * chamberFlowSide L m T K (j + 1))) z ⟨i, l⟩) a c ∂(Measure.pi fun _ ↦
        gaussianReal 0 1) = (∫ z in towerBox (Fin 3) L (κ := κb) (j + 1) (L * (L ^ m *
        chamberFlowSide L m T K (j + 1))) (fun k : Fin (j + 1) ↦ depthLogCharge L vK (K - (j - (k :
        ℕ))) ^ p0), (towerBlockedOperator L chamberGamma ![6, 6 * √2, 6 * √2, 6] (1 / 2) (j + 1) (L
        * (L ^ m * chamberFlowSide L m T K (j + 1))) (Real.exp (-depthLogCharge L vK K)) (fun _ ↦
        Real.pi / Real.exp (-depthLogCharge L vK K)) ((depthMass L mbar K) + (chamberTunedFlowPair L
        m T K vK ε α κd (1 / 2) bE mbar p0 2).1) (towerCurlScale L (Fin 3) (j + 1) • A') (fun i l ↦
        towerFluctOfBasis (Fin 3) L bE (j + 1) (L * (L ^ m * chamberFlowSide L m T K (j + 1))) z ⟨i,
        l⟩)).det ∂(Measure.pi fun _ ↦ gaussianReal 0 1)) * (coarseOperatorC (n := 2) (ZMod.torusCast
        (L ^ (j + 1) * (L * (L ^ m * chamberFlowSide L m T K (j + 1))))) chamberGamma ![6, 6 * √2, 6
        * √2, 6] (1 / 2) (fun x ↦ torusBlockIndex (L ^ (j + 1)) (L * (L ^ m * chamberFlowSide L m T
        K (j + 1))) (siteCast (rfl : L ^ (j + 1) * (L * (L ^ m * chamberFlowSide L m T K (j + 1))) =
        L ^ (j + 1) * (L * (L ^ m * chamberFlowSide L m T K (j + 1)))) x)) ((L ^ (j + 1) : ℕ) : ℝ)⁻¹
        (blockPenaltyCoeff L (j + 1)) ((L : ℝ) ^ (j + 1) * depthMass L mbar K) (linkPhaseC (Real.exp
        (-depthLogCharge L vK (K - (j + 1)))) (chamberPhotonField L (j + 1) (L * (L ^ m *
        chamberFlowSide L m T K (j + 1))) rfl A' + 0 + chamberSeamField (L ^ (j + 1) * (L * (L ^ m *
        chamberFlowSide L m T K (j + 1)))) (fun _ ↦ Real.pi / Real.exp (-depthLogCharge L vK (K - (j
        + 1)))))) (chamberSitePhase L (j + 1) (Real.exp (-depthLogCharge L vK (K - (j + 1))))
        (chamberPhotonField L (j + 1) (L * (L ^ m * chamberFlowSide L m T K (j + 1))) rfl A' + 0 +
        chamberSeamField (L ^ (j + 1) * (L * (L ^ m * chamberFlowSide L m T K (j + 1)))) (fun _ ↦
        Real.pi / Real.exp (-depthLogCharge L vK (K - (j + 1)))))) a c - pairCoeff (toLex (a, (1 :
        Fin 2))) (toLex (c, (0 : Fin 2))) V)) ∧
      ∑ a : ((Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m T K (j + 1)))) × (Fin 2 ⊕ Fin 2)), ∑ c
        : ((Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m T K (j + 1)))) × (Fin 2 ⊕ Fin 2)),
        ‖pairCoeff (toLex (a, (1 : Fin 2))) (toLex (c, (0 : Fin 2))) V‖ ≤ (terminalCalibConst CP γP
        CF γF) ^ 2 * (4 * count₀ * (Real.exp (-depthLogCharge L vK (K - (j + 1)))) ^ (3 / 4 - 8 * ε)
        * ((L * chamberFlowSide L m T K (j + 1) : ℕ) : ℝ) ^ 3) :=
  exists_constants_forall_chamberTunedFlowPair_stop_setIntegral_det_mul_eq_wilson (ρ := 1 / 2)
    (by norm_num) (by norm_num) hα0 hα1

-- Witness at a Wilson parameter other than `1/2`: the general form at `ρ = 1/3`, `α = 0`. Its
-- premises after `ρ`, `α` are those of the statement at `ρ = 1/2`, free of `ρ`; the ones after the
-- charge ceiling hold at the datum of `exists_stopDatum_mem_terminalCeilingSet`.
example
    [∀ a b : ℕ, LinearOrder (ActivityLeg a b (Fin 2 ⊕ Fin 2))]
    [∀ a b c : ℕ, LinearOrder (FirstLeg a b (Fin 2 ⊕ Fin 2) (Fin 3 → ZMod c))]
    [∀ c : ℕ, LinearOrder ((Fin 3 → ZMod c) × (Fin 2 ⊕ Fin 2))]
    [∀ c : ℕ, LinearOrder (ChamberSite c × (Fin 2 ⊕ Fin 2))] :=
  exists_constants_forall_chamberTunedFlowPair_stop_setIntegral_det_mul_eq_wilson (ρ := 1 / 3)
    (by norm_num) (by norm_num) (α := 0) le_rfl one_pos

end AbelianGauge

/-! ### Axiom guards -/

/-- info:
'AbelianGauge.exists_constants_forall_chamberTunedFlowPair_stop_setIntegral_det_mul_eq'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.exists_constants_forall_chamberTunedFlowPair_stop_setIntegral_det_mul_eq

/-- info:
'AbelianGauge.exists_constants_forall_chamberTunedFlowPair_stop_setIntegral_det_mul_eq_wilson'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  AbelianGauge.exists_constants_forall_chamberTunedFlowPair_stop_setIntegral_det_mul_eq_wilson
