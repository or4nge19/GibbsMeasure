/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberFlowPairLevelZeroTower
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberFlowPairProducedMasses
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ProbeLevelZeroMatch
public import GibbsMeasure.Model.AbelianGauge.Renormalization.FlowLevelData
public import GibbsMeasure.Model.AbelianGauge.Renormalization.FlowBlockFactor

/-!
# The level-zero integrated step onto the native density of level one

QED3.tex 31a47c5 thm:term-density, proof l.14185–14189: "Its coupling maps are the actual
trajectory maps, and its vacuum includes the box normalization. The first such identity
integrates the full `192 n³` weighted chamber pairs into `4 ℓ_1³` coarse pairs." The level-zero
step along the trajectory
(`exists_chargeCeiling_chamberTerminalDensity_flowPairOne_eq_setIntegral_levelZero`) has the
step's output slots on its level-one side; this file identifies them with the NATIVE density of
level one along the produced masses and vacua, at the print's level-zero data `𝔓_0 = 0`
(l.13520) and a level-one family vanishing at the zero connection (l.13612–13613).

* `AbelianGauge.exists_chargeCeiling_chamberTerminalDensity_flowPairNative_one_eq_setIntegral`.

## References

* QED3.tex 31a47c5: l.12643–12644, l.12709–12737, l.13377, l.13421, l.13520–13531,
  l.13612–13613, l.14185–14189.
-/

@[expose] public section

open Finset Filter Topology MeasureTheory ProbabilityTheory ExteriorAlgebra LatticeGauge
  LatticeGauge.Abelian AffineSignedPerm EuclideanSpace

namespace AbelianGauge

open Extraction Polymer CubicalCell Parametrix ChamberDirac Localization SimpleGraph Matrix
  ExteriorAlgebra.WeightedEven

/-- WEAKER THAN THE PRINT, said first: the external family of level one is a PARAMETER (one member
of a family `𝔓_i` vanishing at the zero connection, l.13612–13613) and the level-zero family is
`0` (the print's `𝔓_0 = 0`, l.13520); both sides are read at the zero external connection. The
masses and vacua are the produced ones from `(m_in, ε_in^v)` (`chamberFlowPairProduced`,
`chamberFlowPairVacuum`), and the window `|m_i| ≤ e_i^{3/4-8ε}` below the stop is a PREMISE. The
side equations `S = L^m K'_0`, `S = L (L^m K'_1)` and `L S = L^0 (L (L^m K'_0))` are binders (they
hold along the frame). The frame is that of
`exists_chargeCeiling_chamberTerminalDensity_flowPairOne_eq_setIntegral_levelZero` (`p₀` fixed
before the threshold on `m`, a ceiling `ē` asked of `e_{k_*}`, the hypotheses of
prop:rgfl-scales). Compared with that statement, the left side here is the NATIVE density of
level one; the identity of the step's output slots with the trajectory's objects is proved here.

**The level-zero integrated step onto the native density of level one** (QED3.tex 31a47c5
thm:term-density, proof l.14185–14189, at `a = 0`): for every field `A ∈ Dom_1` on a torus `S`
presented as the side `L^m K'_0` of the level-zero step, the native density of level one (the
terminal density on `L (L^m K'_1)` at the reference mass `L m̄_K`, the charge `e_1`, the character
`π/e_1`, the produced vacuum `ε^v_1 = L³(ε_in^v + δε_0^0)` and mass `m_1 = L m_in`, the family
`𝔓_1` and the pair activity `𝓔_1`) at `A` equals the box integral, with radius `v̂_K^{p₀}`, of the
Berezin integral of the level-zero density at `(m̄_K, e_0, π/e_0, ε_in^v, m_in)`, the connected
polymers and the zero family, at `A_0^min(A) + Sq_0 ζ` and the zero connection. Proof:
`exists_chargeCeiling_chamberTerminalDensity_flowPairOne_eq_setIntegral_levelZero` at
`ε^v_0 = ε_in^v`, `𝔓_0 = 0`, `𝔓' = 𝔓_1` (its sum premise: both sums vanish, the external
determinant vanishing at `0`, l.12643–12644), then the slots: `L^1 m̄_K = L m̄_K`, the character
by `pi_div_exp_neg_depthLogCharge_eq_rpow_mul` (l.13421), the vacuum by
`chamberFlowPairVacuum_one`, the mass by `chamberFlowPairProduced_fst_one`. HYPOTHESES ON `L`:
odd, and the print's condition `c_fl L^{-3/8+6/200} ≤ 1/16` (l.13377) alone
(`four_pow_le_and_le_rpow_of_flowParameter`). -/
theorem exists_chargeCeiling_chamberTerminalDensity_flowPairNative_one_eq_setIntegral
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
      ∀ p0 : ℝ, ∀ᶠ m in atTop, ∃ ē : ℝ, 0 < ē ∧
      ∀ (r T K : ℕ) (vK mbar : ℝ), 1 ≤ vK → 2 ≤ r →
      (∀ v ≥ vK, (1 + 3 * Real.log L / (2 * v)) ^ r < L) → (31 * L + 16 : ℝ) < vK ^ r →
      depthSizeIndex L m r T vK 0 ≤ 0 → stopDepth L m r T vK < K → 0 < mbar →
      Real.exp (-depthLogCharge L vK (K - stopLevel L m r T K vK)) ≤ ē →
      ∀ mIn εIn : ℝ, (∀ i < stopLevel L m r T K vK,
        |(chamberFlowPairProduced ρ L m T K vK ε α κd bE mbar p0 mIn i).1| ≤
          Real.exp (-depthLogCharge L vK (K - i)) ^ (3 / 4 - 8 * ε)) →
      ∀ 𝔓 : ∀ i : ℕ, Finset (Fin 3 → ZMod (L * chamberFlowSide L m T K i)) →
          (LatticeLink (Fin 3 → ZMod (L ^ i * (L * (L ^ m * chamberFlowSide L m T K i))))
            (Fin 3) → ℂ) → ℂ,
      (∀ i X, 𝔓 i X 0 = 0) →
      ∀ (S : ℕ) [NeZero S] (_hS : S = L ^ m * chamberFlowSide L m T K 0)
        (hS' : S = L * (L ^ m * chamberFlowSide L m T K (0 + 1)))
        (hT' : L * S = L ^ 0 * (L * (L ^ m * chamberFlowSide L m T K 0)))
        (A : LatticeLink (Fin 3 → ZMod S) (Fin 3) → ℝ),
      A ∈ chamberPhotonDomain L (0 + 1) S (L ^ (0 + 1)) rfl (L ^ m)
          (Real.exp (-depthLogCharge L vK (K - (0 + 1)))) ε α →
      chamberTerminalDensity ρ ((L : ℝ) ^ (0 + 1) * depthMass L mbar K) L (0 + 1)
          (L * (L ^ m * chamberFlowSide L m T K (0 + 1))) (L ^ (0 + 1) * L ^ m) rfl
          (fun x ↦ cubeIndex (L ^ (0 + 1) * L ^ m) (L * chamberFlowSide L m T K (0 + 1)) x.1)
          (Real.exp (-depthLogCharge L vK (K - (0 + 1)))) α
          (fun _ ↦ Real.pi / Real.exp (-depthLogCharge L vK (K - (0 + 1))))
          (chamberFlowPairVacuum ρ L m T K vK ε α κd bE mbar p0 mIn εIn (0 + 1) : ℂ)
          ((chamberFlowPairProduced ρ L m T K vK ε α κd bE mbar p0 mIn (0 + 1)).1 : ℂ)
          (connectedPolymers (L * chamberFlowSide L m T K (0 + 1))) (𝔓 (0 + 1))
          (extendFamily _ (chamberFlowPairActivity ρ L m T K vK ε α κd bE mbar p0
            (fun n ↦ (chamberFlowPairProduced ρ L m T K vK ε α κd bE mbar p0 mIn n).1)
            (0 + 1)).1.1)
          (extendFamily_mem_even_of_mem_chamberActivitySpace
            (chamberRealActivitySpace.val_mem_chamberActivitySpace _))
          (linkTransport hS' A) 0 =
        ∫ z in Set.univ.pi fun _ ↦ Set.Icc (-(depthLogCharge L vK K ^ p0))
            (depthLogCharge L vK K ^ p0),
          berezin (Pi.basisFun ℂ ((ChamberSite (L ^ 0 * (L * (L ^ m * chamberFlowSide L m T K 0))) ×
              (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2))
            (WeightedEven.val _ 1 (chamberLevelZeroDensity ρ (depthMass L mbar K)
              (L ^ 0 * (L * (L ^ m * chamberFlowSide L m T K 0)))
              (Real.exp (-depthLogCharge L vK K))
              (fun _ ↦ Real.pi / Real.exp (-depthLogCharge L vK K)) (εIn : ℂ) (mIn : ℂ)
              (connectedPolymers (L * chamberFlowSide L m T K 0)) (fun _ _ ↦ 0)
              (linkTransport hT' (chamberBlockField L S 0 bE A z)) 0))
          ∂(Measure.pi fun _ : (Fin 3 → ZMod S) × κb ⊕ NoncentralFace (Fin 3) L S ↦
            ProbabilityTheory.gaussianReal 0 1) := by
  have hL8 : 4 ^ 8 ≤ L := (four_pow_le_and_le_rpow_of_flowParameter hLfl).1
  have hL2400 := (four_pow_le_and_le_rpow_of_flowParameter hLfl).2
  have hL1 : 1 < L := by omega
  intro κd hκd1 hκd2 ε hε hεbar hα p0
  filter_upwards
    [exists_chargeCeiling_chamberTerminalDensity_flowPairOne_eq_setIntegral_levelZero hρ hρ1 L hL
      hL8 hL2400 hα0 hα1 bE hbE hLfl κd hκd1 hκd2 ε hε hεbar hα p0] with m Hm
  obtain ⟨ē, hē, H⟩ := Hm
  refine ⟨ē, hē, fun r T K vK mbar hvK hr hscale h31 hT hK hmbar hstop mIn εIn hμ 𝔓 h𝔓 S _ hS
    hS' hT' A hA ↦ ?_⟩
  have hdat := chamberFlowSide_data_of_stopDepth_lt (le_trans (by norm_num) hL8) hL
    (zero_lt_one.trans_le hvK) hscale h31 hT hK
  have hk0 : 0 < stopLevel L m r T K vK := hdat.1
  have h0 := hdat.2.2.1 0 hk0
  have hlog : 0 < depthLogCharge L vK K :=
    (zero_lt_one.trans_le hvK).trans_le (le_depthLogCharge (L := L) NeZero.one_le _)
  have hsucc : (L : ℝ) ^ (1 / 2 : ℝ) * Real.exp (-depthLogCharge L vK K) =
      Real.exp (-depthLogCharge L vK (K - (0 + 1))) := by
    have h := exp_neg_depthLogCharge_succ_mul_sqrt (vK := vK) (NeZero.pos L) (K - (0 + 1))
    rw [show K - (0 + 1) + 1 = K by omega] at h
    rw [← h, Real.sqrt_eq_rpow, mul_comm]
  have hc : ∀ (n₁ n₂ : ℕ)
      (h₁ : n₁ * (L ^ m * chamberFlowSide L m T K 0) =
        L ^ (0 + 1) * (L ^ m * chamberFlowSide L m T K 0))
      (h₂ : n₂ * (L ^ m * chamberFlowSide L m T K 0) =
        L ^ (0 + 1) * (L ^ m * chamberFlowSide L m T K 0)) (e : ℝ), n₁ = n₂ →
      chamberPhotonDomain L (0 + 1) (L ^ m * chamberFlowSide L m T K 0) n₁ h₁ (L ^ m) e ε α =
        chamberPhotonDomain L (0 + 1) (L ^ m * chamberFlowSide L m T K 0) n₂ h₂ (L ^ m) e ε α := by
    intro n₁ n₂ h₁ h₂ e h
    subst h
    rfl
  have hA0 : linkTransport hS A ∈ chamberPhotonDomain L (0 + 1)
      (L ^ m * chamberFlowSide L m T K 0) (L ^ (0 + 1)) rfl (L ^ m)
      (Real.exp (-depthLogCharge L vK (K - (0 + 1)))) ε α := by
    subst hS
    rw [linkTransport_self]
    exact hA
  have hA' : linkTransport hS A ∈ chamberPhotonDomain L (0 + 1)
      (L ^ m * chamberFlowSide L m T K 0) (L * L ^ 0) (by ring) (L ^ m)
      ((L : ℝ) ^ (1 / 2 : ℝ) * Real.exp (-depthLogCharge L vK K)) ε α := by
    have hce := hc (L ^ (0 + 1)) (L * L ^ 0) rfl (by ring)
      (Real.exp (-depthLogCharge L vK (K - (0 + 1)))) (by ring)
    rw [hsucc, ← hce]
    exact hA0
  have HL := H r T K vK mbar hvK hr hscale h31 hT hK hmbar hstop
    (fun n ↦ (chamberFlowPairProduced ρ L m T K vK ε α κd bE mbar p0 mIn n).1) hμ hk0
    ⟨hL1, hlog, h0.1, h0.2⟩ (εIn : ℂ) (fun _ _ ↦ 0) (𝔓 (0 + 1))
    (by simp only [h𝔓, externalDeterminant, sub_self, add_zero, Finset.sum_const_zero])
    S hS hT' A hA'
  have hcongr : ∀ (μ₁ μ₂ : ℝ) (χ₁ χ₂ : Set.powersetCard (Fin 3) 1 → ℝ) (v₁ v₂ m₁ m₂ : ℂ)
      (X₁ X₂ : LatticeLink (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m T K (0 + 1))))
        (Fin 3) → ℝ),
      μ₁ = μ₂ → χ₁ = χ₂ → v₁ = v₂ → m₁ = m₂ → X₁ = X₂ →
      chamberTerminalDensity ρ μ₁ L (0 + 1)
          (L * (L ^ m * chamberFlowSide L m T K (0 + 1))) (L ^ (0 + 1) * L ^ m) rfl
          (fun x ↦ cubeIndex (L ^ (0 + 1) * L ^ m) (L * chamberFlowSide L m T K (0 + 1)) x.1)
          (Real.exp (-depthLogCharge L vK (K - (0 + 1)))) α χ₁ v₁ m₁
          (connectedPolymers (L * chamberFlowSide L m T K (0 + 1))) (𝔓 (0 + 1))
          (extendFamily _ (chamberFlowPairActivity ρ L m T K vK ε α κd bE mbar p0
            (fun n ↦ (chamberFlowPairProduced ρ L m T K vK ε α κd bE mbar p0 mIn n).1)
            (0 + 1)).1.1)
          (extendFamily_mem_even_of_mem_chamberActivitySpace
            (chamberRealActivitySpace.val_mem_chamberActivitySpace _)) X₁ 0 =
        chamberTerminalDensity ρ μ₂ L (0 + 1)
          (L * (L ^ m * chamberFlowSide L m T K (0 + 1))) (L ^ (0 + 1) * L ^ m) rfl
          (fun x ↦ cubeIndex (L ^ (0 + 1) * L ^ m) (L * chamberFlowSide L m T K (0 + 1)) x.1)
          (Real.exp (-depthLogCharge L vK (K - (0 + 1)))) α χ₂ v₂ m₂
          (connectedPolymers (L * chamberFlowSide L m T K (0 + 1))) (𝔓 (0 + 1))
          (extendFamily _ (chamberFlowPairActivity ρ L m T K vK ε α κd bE mbar p0
            (fun n ↦ (chamberFlowPairProduced ρ L m T K vK ε α κd bE mbar p0 mIn n).1)
            (0 + 1)).1.1)
          (extendFamily_mem_even_of_mem_chamberActivitySpace
            (chamberRealActivitySpace.val_mem_chamberActivitySpace _)) X₂ 0 := by
    intro μ₁ μ₂ χ₁ χ₂ v₁ v₂ m₁ m₂ X₁ X₂ h1 h2 h3 h4 h5
    subst h1 h2 h3 h4 h5
    rfl
  have e1 : (L : ℝ) ^ (0 + 1) * depthMass L mbar K = (L : ℝ) * depthMass L mbar K := by ring
  have e2 : (fun _ : Set.powersetCard (Fin 3) 1 ↦
      Real.pi / Real.exp (-depthLogCharge L vK (K - (0 + 1)))) =
      (L : ℝ) ^ (-(1 / 2) : ℝ) • fun _ ↦ Real.pi / Real.exp (-depthLogCharge L vK K) := by
    funext I
    have h := pi_div_exp_neg_depthLogCharge_eq_rpow_mul (NeZero.pos L) vK (K - (0 + 1))
    rw [show K - (0 + 1) + 1 = K by omega] at h
    simp only [Pi.smul_apply, smul_eq_mul]
    exact h
  have e3 : (chamberFlowPairVacuum ρ L m T K vK ε α κd bE mbar p0 mIn εIn (0 + 1) : ℂ) =
      (L : ℂ) ^ 3 * ((εIn : ℂ) + (sliceBoxEnergy (Fin 3) L κb (L ^ m * chamberFlowSide L m T K 0)
        (depthLogCharge L vK K ^ p0) : ℂ)) := by
    exact_mod_cast chamberFlowPairVacuum_one ρ L m T K vK ε α κd bE mbar p0 mIn εIn
  have e4 : ((chamberFlowPairProduced ρ L m T K vK ε α κd bE mbar p0 mIn (0 + 1)).1 : ℂ) =
      (L : ℂ) * (mIn : ℂ) := by
    exact_mod_cast chamberFlowPairProduced_fst_one ρ L m T K vK ε α κd bE mbar p0 mIn
  refine Eq.trans ?_ HL
  exact hcongr _ _ _ _ _ _ _ _ _ _ e1 e2 e3 e4 (linkTransport_linkTransport hS _ A).symm

end AbelianGauge
