/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberFlowPairOutputActivity
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberFlowPairTowerStep
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberFlowPairProducedMasses
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberExternalStepZero
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ProbeLevelZeroMatch
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberSingleStepFlowStop
public import GibbsMeasure.Model.AbelianGauge.Renormalization.FlowLevelData

/-!
# The integrated step between two native densities of the pair trajectory

QED3.tex 31a47c5 thm:term-density, proof l.14173–14186: "Let `y_j^x(A; a^{[j]})` be the
integrated density at level `j` along this trajectory. The exact integrated step gives
`y_{j+1}^x(A'; a^{[j+1]}) = ∫_{Box_j} dμ_I(ζ_j) y_j^x(A_j^min(A') + Sq_j ζ_j; a^{[j]})`. … Its
coupling maps are the actual trajectory maps, and its vacuum includes the box normalization."
This file states that identity between the NATIVE densities of two consecutive levels
`1 ≤ j + 1 < j + 2 ≤ k_*` of the pair trajectory along its produced masses and vacua, at the zero
external connection: the output density of the integrated step is identified with the native
density of the next level on the photon domain, slot by slot (reference mass, character, vacuum,
mass, external sums).

* `AbelianGauge.exists_chargeCeiling_chamberTerminalDensity_flowPairNative_succ_eq_setIntegral`.

## References

* QED3.tex 31a47c5: l.12709–12715, l.13377, l.13421, l.13527–13540, l.13612–13613,
  l.14173–14186.
-/

@[expose] public section

open Finset Filter Topology MeasureTheory ProbabilityTheory ExteriorAlgebra LatticeGauge
  LatticeGauge.Abelian AffineSignedPerm EuclideanSpace

namespace AbelianGauge

open Extraction Polymer CubicalCell Parametrix ChamberDirac Localization SimpleGraph Matrix
  ExteriorAlgebra.WeightedEven

/-- WEAKER THAN THE PRINT, said first: the external families `𝔓_i` are PARAMETERS, one per level,
constrained only by the print's clause `𝔓_i(X, 0) = 0` (l.13612–13613); the iterated external
scalar map of the print (l.13542–13543) is `Extraction.accumulatedDeterminant`, not used here.
Both densities are read at the zero external connection.
The masses are the produced masses `m_i` from an initial mass `m_in` and the vacua the produced
vacua from `ε_in^v` (`chamberFlowPairProduced`, `chamberFlowPairVacuum`); the window
`|m_i| ≤ e_i^{3/4-8ε}` below the stop is a PREMISE. The trajectory is that of
`chamberFlowPairActivity` (truncated step maps); the identification of its activity of level
`j + 2` with the output activity of the step on the photon domain is that of
`exists_chargeCeiling_chamberTerminalDensity_stepActivity_eq_chamberFlowPairActivity_of_rate`.
The side equations `S = L^m K'_{j+1}` and `S = L (L^m K'_{j+2})` are binders (both hold along the
frame: `chamberFlowSide_eq_mul_succ` with `chamberFlowSide_data_of_stopDepth_lt`). The frame is
that of the two composed statements: an existential threshold on `m`, then `p₀`, a ceiling `ē`
asked of `e_{k_*}`, the hypotheses of prop:rgfl-scales. The level-zero step is
`exists_chargeCeiling_chamberTerminalDensity_flowPairOne_eq_setIntegral_levelZero`.

**The exact integrated step between the native densities of two consecutive levels of the pair
trajectory** (QED3.tex 31a47c5 thm:term-density, proof l.14173–14186, "The exact integrated step
gives `y_{j+1}^x(A'; a^{[j+1]}) = ∫_{Box_j} dμ_I(ζ_j) y_j^x(A_j^min(A') + Sq_j ζ_j; a^{[j]})` …
Its coupling maps are the actual trajectory maps, and its vacuum includes the box normalization",
at `a = 0` and the levels `1 ≤ j + 1 < k_*`). The NATIVE density of level `i` is the terminal
density on `L (L^m K'_i)` at the reference mass `L^i m̄_K`, the charge `e_i`, the character
`π/e_i`, the produced vacuum `ε^v_i`, the produced mass `m_i`, the family `𝔓_i` and the pair
activity `𝓔_i` along the produced masses. For every field `B ∈ Dom_{j+2}` on a torus `S`
presented as the side of the step: the native density of level `j + 2` at `B` equals the box
integral, with radius `v̂_{K-(j+1)}^{p₀}`, of the native density of level `j + 1` at
`A^min_{j+1}(B) + Sq_{j+1} ζ`. Proof: the step
(`exists_chargeCeiling_chamberTerminalDensity_succ_eq_setIntegral_chamberFlowPairActivity`) at the
reference mass `L^{j+1} m̄_K ∈ (0, 1/L]` (`depthMass_le_one_div_pow_of_succ_le`) and the character
`π/e_{j+1}`; its output density is the native one of level `j + 2` on `Dom_{j+2}`, slot by slot:
the reference mass by `L · L^{j+1} = L^{j+2}`, the character by
`pi_div_exp_neg_depthLogCharge_eq_rpow_mul` (l.13421), the vacuum by
`ofReal_pow_mul_add_chamberVacuumExtraction_eq_chamberFlowPairVacuum`, the mass by
`ofReal_mul_add_chamberMassExtraction_eq_chamberFlowPairProduced` (l.13527–13531), the external
sums by `sum_eq_sum_chamberExternalStep_zero_of_forall`. HYPOTHESES ON `L`: odd, and the print's
condition `c_fl L^{-3/8+6/200} ≤ 1/16` (l.13377) alone
(`four_pow_le_and_le_rpow_of_flowParameter`). -/
theorem exists_chargeCeiling_chamberTerminalDensity_flowPairNative_succ_eq_setIntegral
    {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ < 1) (L : ℕ) [NeZero L] (hL : Odd L) {α : ℝ} (hα0 : 0 ≤ α)
    (hα1 : α < 1) {κb : Type} [Fintype κb]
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
      ∀ mIn εIn : ℝ, (∀ i < stopLevel L m r T K vK,
        |(chamberFlowPairProduced ρ L m T K vK ε α κd bE mbar p0 mIn i).1| ≤
          Real.exp (-depthLogCharge L vK (K - i)) ^ (3 / 4 - 8 * ε)) →
      ∀ 𝔓 : ∀ i : ℕ, Finset (Fin 3 → ZMod (L * chamberFlowSide L m T K i)) →
          (LatticeLink (Fin 3 → ZMod (L ^ i * (L * (L ^ m * chamberFlowSide L m T K i))))
            (Fin 3) → ℂ) → ℂ,
      (∀ i X, 𝔓 i X 0 = 0) →
      ∀ j, j + 2 ≤ stopLevel L m r T K vK →
      ∀ (S : ℕ) [NeZero S] (hS : S = L ^ m * chamberFlowSide L m T K (j + 1))
        (hS' : S = L * (L ^ m * chamberFlowSide L m T K (j + 1 + 1)))
        (B : LatticeLink (Fin 3 → ZMod S) (Fin 3) → ℝ),
      B ∈ chamberPhotonDomain L (j + 1 + 1) S (L ^ (j + 1 + 1)) rfl (L ^ m)
          (Real.exp (-depthLogCharge L vK (K - (j + 1 + 1)))) ε α →
      chamberTerminalDensity ρ ((L : ℝ) ^ (j + 1 + 1) * depthMass L mbar K) L (j + 1 + 1)
          (L * (L ^ m * chamberFlowSide L m T K (j + 1 + 1))) (L ^ (j + 1 + 1) * L ^ m) rfl
          (fun x ↦ cubeIndex (L ^ (j + 1 + 1) * L ^ m) (L * chamberFlowSide L m T K (j + 1 + 1))
            x.1)
          (Real.exp (-depthLogCharge L vK (K - (j + 1 + 1)))) α
          (fun _ ↦ Real.pi / Real.exp (-depthLogCharge L vK (K - (j + 1 + 1))))
          (chamberFlowPairVacuum ρ L m T K vK ε α κd bE mbar p0 mIn εIn (j + 1 + 1) : ℂ)
          ((chamberFlowPairProduced ρ L m T K vK ε α κd bE mbar p0 mIn (j + 1 + 1)).1 : ℂ)
          (connectedPolymers (L * chamberFlowSide L m T K (j + 1 + 1))) (𝔓 (j + 1 + 1))
          (extendFamily _ (chamberFlowPairActivity ρ L m T K vK ε α κd bE mbar p0
            (fun n ↦ (chamberFlowPairProduced ρ L m T K vK ε α κd bE mbar p0 mIn n).1)
            (j + 1 + 1)).1.1)
          (extendFamily_mem_even_of_mem_chamberActivitySpace
            (chamberRealActivitySpace.val_mem_chamberActivitySpace _))
          (linkTransport hS' B) 0 =
        ∫ ζ in Set.univ.pi fun _ ↦ Set.Icc (-(depthLogCharge L vK (K - (j + 1)) ^ p0))
            (depthLogCharge L vK (K - (j + 1)) ^ p0),
          chamberTerminalDensity ρ ((L : ℝ) ^ (j + 1) * depthMass L mbar K) L (j + 1)
            (L * (L ^ m * chamberFlowSide L m T K (j + 1))) (L ^ (j + 1) * L ^ m) rfl
            (fun x ↦ cubeIndex (L ^ (j + 1) * L ^ m) (L * chamberFlowSide L m T K (j + 1)) x.1)
            (Real.exp (-depthLogCharge L vK (K - (j + 1)))) α
            (fun _ ↦ Real.pi / Real.exp (-depthLogCharge L vK (K - (j + 1))))
            (chamberFlowPairVacuum ρ L m T K vK ε α κd bE mbar p0 mIn εIn (j + 1) : ℂ)
            ((chamberFlowPairProduced ρ L m T K vK ε α κd bE mbar p0 mIn (j + 1)).1 : ℂ)
            (connectedPolymers (L * chamberFlowSide L m T K (j + 1))) (𝔓 (j + 1))
            (extendFamily _ (chamberFlowPairActivity ρ L m T K vK ε α κd bE mbar p0
              (fun n ↦ (chamberFlowPairProduced ρ L m T K vK ε α κd bE mbar p0 mIn n).1)
              (j + 1)).1.1)
            (extendFamily_mem_even_of_mem_chamberActivitySpace
              (chamberRealActivitySpace.val_mem_chamberActivitySpace _))
            (chamberBlockField L (L ^ m * chamberFlowSide L m T K (j + 1)) (j + 1) bE
              (linkTransport hS B) ζ) 0
          ∂(Measure.pi fun _ ↦ gaussianReal 0 1) := by
  have hL8 : 4 ^ 8 ≤ L := (four_pow_le_and_le_rpow_of_flowParameter hLfl).1
  have hL2400 := (four_pow_le_and_le_rpow_of_flowParameter hLfl).2
  have hL1 : 1 < L := by omega
  have hL0 : (0 : ℝ) < L := Nat.cast_pos.2 (NeZero.pos L)
  have hχq : ∀ q : ℝ, q ≠ 0 → Complex.exp (Complex.I * q * ((Real.pi / q : ℝ) : ℂ)) = -1 := by
    intro q hq
    have hq' : (q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hq
    have h2 : Complex.I * q * ((Real.pi / q : ℝ) : ℂ) = Real.pi * Complex.I := by
      rw [Complex.ofReal_div]
      calc Complex.I * q * ((Real.pi : ℂ) / q) = Real.pi * Complex.I * (q / q) := by ring
        _ = Real.pi * Complex.I := by rw [div_self hq', mul_one]
    rw [h2]
    exact Complex.exp_pi_mul_I
  intro κd hκd1 hκd2 ε hε hεbar hα
  filter_upwards
    [exists_chargeCeiling_chamberTerminalDensity_succ_eq_setIntegral_chamberFlowPairActivity
      hρ hρ1 L hL hL8 hL2400 hα0 hα1 bE hbE hLfl κd hκd1 hκd2 ε hε hεbar hα,
    exists_chargeCeiling_chamberTerminalDensity_stepActivity_eq_chamberFlowPairActivity_of_rate
      hρ hρ1.le L hL hL8 hL2400 hα0 hα1 bE hbE hLfl κd hκd1 hκd2 ε hε hεbar hα] with m H1m H2m
  intro p0
  obtain ⟨ē₁, hē₁, H1⟩ := H1m p0
  obtain ⟨ē₂, hē₂, H2⟩ := H2m p0
  refine ⟨min ē₁ ē₂, lt_min hē₁ hē₂, fun r T K vK mbar hvK hr hscale h31 hT hK hmbar hstop
    mIn εIn hμ 𝔓 h𝔓 j hj S _ hS hS' B hB ↦ ?_⟩
  have hdat := chamberFlowSide_data_of_stopDepth_lt (le_trans (by norm_num) hL8) hL
    (zero_lt_one.trans_le hvK) hscale h31 hT hK
  have hj1 := hdat.2.2.1 (j + 1) (by omega)
  have hK13 := (hdat.2.2.2 (j + 1) (by omega)).2
  have hlog : 0 < depthLogCharge L vK (K - (j + 1)) :=
    (zero_lt_one.trans_le hvK).trans_le (le_depthLogCharge (L := L) NeZero.one_le _)
  have hsucc : (L : ℝ) ^ (1 / 2 : ℝ) * Real.exp (-depthLogCharge L vK (K - (j + 1))) =
      Real.exp (-depthLogCharge L vK (K - (j + 1 + 1))) := by
    have h := exp_neg_depthLogCharge_succ_mul_sqrt (vK := vK) (NeZero.pos L) (K - (j + 1 + 1))
    rw [show K - (j + 1 + 1) + 1 = K - (j + 1) by omega] at h
    rw [← h, Real.sqrt_eq_rpow, mul_comm]
  have hc : ∀ (n₁ n₂ : ℕ)
      (h₁ : n₁ * (L ^ m * chamberFlowSide L m T K (j + 1)) =
        L ^ (j + 1 + 1) * (L ^ m * chamberFlowSide L m T K (j + 1)))
      (h₂ : n₂ * (L ^ m * chamberFlowSide L m T K (j + 1)) =
        L ^ (j + 1 + 1) * (L ^ m * chamberFlowSide L m T K (j + 1))) (e : ℝ), n₁ = n₂ →
      chamberPhotonDomain L (j + 1 + 1) (L ^ m * chamberFlowSide L m T K (j + 1)) n₁ h₁ (L ^ m)
          e ε α =
        chamberPhotonDomain L (j + 1 + 1) (L ^ m * chamberFlowSide L m T K (j + 1)) n₂ h₂
          (L ^ m) e ε α := by
    intro n₁ n₂ h₁ h₂ e h
    subst h
    rfl
  have hB0 : linkTransport hS B ∈ chamberPhotonDomain L (j + 1 + 1)
      (L ^ m * chamberFlowSide L m T K (j + 1)) (L ^ (j + 1 + 1)) rfl (L ^ m)
      (Real.exp (-depthLogCharge L vK (K - (j + 1 + 1)))) ε α := by
    subst hS
    rw [linkTransport_self]
    exact hB
  have hB' : linkTransport hS B ∈ chamberPhotonDomain L (j + 1 + 1)
      (L ^ m * chamberFlowSide L m T K (j + 1)) (L * L ^ (j + 1)) (by ring) (L ^ m)
      ((L : ℝ) ^ (1 / 2 : ℝ) * Real.exp (-depthLogCharge L vK (K - (j + 1)))) ε α := by
    have hce := hc (L ^ (j + 1 + 1)) (L * L ^ (j + 1)) rfl (by ring)
      (Real.exp (-depthLogCharge L vK (K - (j + 1 + 1)))) (by ring)
    rw [hsucc, ← hce]
    exact hB0
  have hμk0 : 0 < (L : ℝ) ^ (j + 1) * depthMass L mbar K :=
    mul_pos (pow_pos hL0 _) (depthMass_pos hL1 hmbar K)
  have hμk1 : (L : ℝ) ^ (j + 1) * depthMass L mbar K ≤ 1 / L := by
    have h := depthMass_le_one_div_pow_of_succ_le hL1 hmbar (K := K) (j := j + 1) hj1.1
    rw [Nat.cast_pow] at h
    have h2 := (le_div_iff₀ (pow_pos hL0 (j + 1 + 1))).1 h
    rw [le_div_iff₀ hL0]
    calc (L : ℝ) ^ (j + 1) * depthMass L mbar K * L =
          depthMass L mbar K * (L : ℝ) ^ (j + 1 + 1) := by ring
      _ ≤ 1 := h2
  have hodd : Odd (L ^ (j + 1) * L ^ m) := hL.pow.mul hL.pow
  have hK' : 2 * (L + 2) ≤ L * chamberFlowSide L m T K (j + 1) :=
    le_trans (by omega) (Nat.mul_le_mul (le_refl L) hK13)
  obtain ⟨h𝓔p, hstep⟩ := H1 r T K vK mbar hvK hr hscale h31 hT hK hmbar
    (hstop.trans (min_le_left _ _))
    (fun n ↦ (chamberFlowPairProduced ρ L m T K vK ε α κd bE mbar p0 mIn n).1) hμ j hj
    ((L : ℝ) ^ (j + 1) * depthMass L mbar K) (depthMass L mbar K) rfl hμk0 hμk1
    (fun _ ↦ Real.pi / Real.exp (-depthLogCharge L vK (K - (j + 1))))
    (fun _ ↦ hχq _ (Real.exp_pos _).ne')
    (chamberFlowPairVacuum ρ L m T K vK ε α κd bE mbar p0 mIn εIn (j + 1)) (𝔓 (j + 1))
    (linkTransport hS B) hB'
  have hO := H2 r T K vK mbar hvK hr hscale h31 hT hK hmbar (hstop.trans (min_le_right _ _))
    (fun n ↦ (chamberFlowPairProduced ρ L m T K vK ε α κd bE mbar p0 mIn n).1) hμ j
    (by omega) ⟨hL1, hlog, hj1.1, hj1.2⟩ (depthMass L mbar K) rfl
    (fun _ ↦ Real.pi / Real.exp (-depthLogCharge L vK (K - (j + 1)))) rfl
    ((L : ℝ) * ((L : ℝ) ^ (j + 1) * depthMass L mbar K))
    ((L : ℝ) ^ (-(1 / 2) : ℝ) •
      fun _ ↦ Real.pi / Real.exp (-depthLogCharge L vK (K - (j + 1))))
    ((L : ℂ) ^ 3 *
      ((chamberFlowPairVacuum ρ L m T K vK ε α κd bE mbar p0 mIn εIn (j + 1) : ℂ) +
        chamberVacuumExtraction L (j + 1) (L ^ m) (chamberFlowSide L m T K (j + 1))
          (((L ^ (j + 1) : ℕ) : ℝ)⁻¹ ^ 3 / 48)
          (chamberFlowPairActivity ρ L m T K vK ε α κd bE mbar p0
            (fun n ↦ (chamberFlowPairProduced ρ L m T K vK ε α κd bE mbar p0 mIn n).1)
            (j + 1)).1.1 +
        (sliceBoxEnergy (Fin 3) L κb (L ^ m * chamberFlowSide L m T K (j + 1))
          (depthLogCharge L vK (K - (j + 1)) ^ p0) : ℂ)))
    ((L : ℂ) * (((chamberFlowPairProduced ρ L m T K vK ε α κd bE mbar p0 mIn (j + 1)).1 : ℂ) +
      chamberMassExtraction L (j + 1) (L ^ m) (chamberFlowSide L m T K (j + 1))
        (((L ^ (j + 1) : ℕ) : ℝ)⁻¹ ^ 3 / 48)
        (chamberFlowPairActivity ρ L m T K vK ε α κd bE mbar p0
          (fun n ↦ (chamberFlowPairProduced ρ L m T K vK ε α κd bE mbar p0 mIn n).1)
          (j + 1)).1.1))
    (chamberExternalStep ρ L (L ^ m) (chamberFlowSide L m T K (j + 1)) (j + 1)
      (depthMass L mbar K) (Real.exp (-depthLogCharge L vK (K - (j + 1))))
      (fun _ ↦ Real.pi / Real.exp (-depthLogCharge L vK (K - (j + 1))))
      (connectedPolymers (L * chamberFlowSide L m T K (j + 1))) (𝔓 (j + 1)))
    (𝔓 (j + 1 + 1))
    (sum_eq_sum_chamberExternalStep_zero_of_forall (j + 1) (depthMass L mbar K)
      (Real.exp (-depthLogCharge L vK (K - (j + 1))))
      (fun _ ↦ Real.pi / Real.exp (-depthLogCharge L vK (K - (j + 1)))) (h𝔓 (j + 1))
      (connectedPolymers (L * chamberFlowSide L m T K (j + 1 + 1))) (h𝔓 (j + 1 + 1)))
    (linkTransport hS B) hB' h𝓔p
  have e1 : (L : ℝ) * ((L : ℝ) ^ (j + 1) * depthMass L mbar K) =
      (L : ℝ) ^ (j + 1 + 1) * depthMass L mbar K := by ring
  have e2 : ((L : ℝ) ^ (-(1 / 2) : ℝ) • fun _ : Set.powersetCard (Fin 3) 1 ↦
      Real.pi / Real.exp (-depthLogCharge L vK (K - (j + 1)))) =
      fun _ ↦ Real.pi / Real.exp (-depthLogCharge L vK (K - (j + 1 + 1))) := by
    funext I
    have h := pi_div_exp_neg_depthLogCharge_eq_rpow_mul (NeZero.pos L) vK (K - (j + 1 + 1))
    rw [show K - (j + 1 + 1) + 1 = K - (j + 1) by omega] at h
    simp only [Pi.smul_apply, smul_eq_mul]
    exact h.symm
  have hs0 : (connectionScale L (L ^ (j + 1)) (L ^ m * chamberFlowSide L m T K (j + 1))
      ((0 : LatticeLink (Fin 3 → ZMod (L * L ^ (j + 1) * (L ^ m * chamberFlowSide L m T K
        (j + 1)))) (Fin 3) → ℂ), 0)).1 = 0 := by
    funext l
    simp only [connectionScale, Pi.zero_apply, mul_zero]
  have hcongr : ∀ (μ₁ μ₂ : ℝ) (χ₁ χ₂ : Set.powersetCard (Fin 3) 1 → ℝ) (v₁ v₂ m₁ m₂ : ℂ)
      (X₁ X₂ : LatticeLink (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m T K (j + 1 + 1))))
        (Fin 3) → ℝ),
      μ₁ = μ₂ → χ₁ = χ₂ → v₁ = v₂ → m₁ = m₂ → X₁ = X₂ →
      chamberTerminalDensity ρ μ₁ L (j + 1 + 1)
          (L * (L ^ m * chamberFlowSide L m T K (j + 1 + 1))) (L ^ (j + 1 + 1) * L ^ m) rfl
          (fun x ↦ cubeIndex (L ^ (j + 1 + 1) * L ^ m) (L * chamberFlowSide L m T K (j + 1 + 1))
            x.1)
          (Real.exp (-depthLogCharge L vK (K - (j + 1 + 1)))) α χ₁ v₁ m₁
          (connectedPolymers (L * chamberFlowSide L m T K (j + 1 + 1))) (𝔓 (j + 1 + 1))
          (extendFamily _ (chamberFlowPairActivity ρ L m T K vK ε α κd bE mbar p0
            (fun n ↦ (chamberFlowPairProduced ρ L m T K vK ε α κd bE mbar p0 mIn n).1)
            (j + 1 + 1)).1.1)
          (extendFamily_mem_even_of_mem_chamberActivitySpace
            (chamberRealActivitySpace.val_mem_chamberActivitySpace _)) X₁ 0 =
        chamberTerminalDensity ρ μ₂ L (j + 1 + 1)
          (L * (L ^ m * chamberFlowSide L m T K (j + 1 + 1))) (L ^ (j + 1 + 1) * L ^ m) rfl
          (fun x ↦ cubeIndex (L ^ (j + 1 + 1) * L ^ m) (L * chamberFlowSide L m T K (j + 1 + 1))
            x.1)
          (Real.exp (-depthLogCharge L vK (K - (j + 1 + 1)))) α χ₂ v₂ m₂
          (connectedPolymers (L * chamberFlowSide L m T K (j + 1 + 1))) (𝔓 (j + 1 + 1))
          (extendFamily _ (chamberFlowPairActivity ρ L m T K vK ε α κd bE mbar p0
            (fun n ↦ (chamberFlowPairProduced ρ L m T K vK ε α κd bE mbar p0 mIn n).1)
            (j + 1 + 1)).1.1)
          (extendFamily_mem_even_of_mem_chamberActivitySpace
            (chamberRealActivitySpace.val_mem_chamberActivitySpace _)) X₂ 0 := by
    intro μ₁ μ₂ χ₁ χ₂ v₁ v₂ m₁ m₂ X₁ X₂ h1 h2 h3 h4 h5
    subst h1 h2 h3 h4 h5
    rfl
  refine Eq.trans ?_ (hO.symm.trans (hstep.trans (setIntegral_congr_fun
    (MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc) fun ζ _ ↦ ?_)))
  · exact hcongr _ _ _ _ _ _ _ _ _ _ e1.symm e2.symm
      (ofReal_pow_mul_add_chamberVacuumExtraction_eq_chamberFlowPairVacuum ρ L m T K vK ε α κd bE
        mbar p0 mIn εIn j).symm
      (ofReal_mul_add_chamberMassExtraction_eq_chamberFlowPairProduced ρ L m T K vK ε α κd bE
        mbar p0 mIn j hodd hK').symm
      (linkTransport_linkTransport hS _ B).symm
  · rw [hs0]

end AbelianGauge
