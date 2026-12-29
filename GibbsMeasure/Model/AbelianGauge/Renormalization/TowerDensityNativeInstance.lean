/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberFlowPairDensityLevelZero

/-!
# The native density of the pair trajectory at the stop is the density of the photon tower

QED3_supplement.tex l.4968–4994 (Proposition 6.3, proof, Steps 1 and 2): `𝓕_k = 𝐓_{k-1} ⋯ 𝐓_0 𝓕_0`
on `Dom_k` (l.4981), and the number `𝗓_k` is read from `𝓕_k` (l.4985–4994). This file states the
first identity for the native densities of the carrier's pair trajectory at its stop `t = k_*`
WITHOUT a premise on the densities: the steps at the levels `1 ≤ i < t`
(`exists_chargeCeiling_chamberInputDensity_flowPairNative_succ_eq_stepTransform`) and at level zero
(`exists_chargeCeiling_chamberInputDensity_flowPairNative_one_eq_stepTransform`), read at the sides
of the tower, discharge the two premises of
`exists_chargeCeiling_towerDensity_eq_of_stepTransform_of_flow`.

* `AbelianGauge.towerSize_eq_mul_pow_mul_chamberFlowSide`: the torus `d` blockings above
  `N_t = L (L^m K'_t)` is the native side `L (L^m K'_{t-d})` of level `t - d`.
* `exists_chargeCeiling_chamberInputDensity_flowPairNative_succ_eq_stepTransform_of_eq`,
  `exists_chargeCeiling_chamberInputDensity_flowPairNative_one_eq_stepTransform_of_eq`:
  the two steps with their levels (and, at level zero, the radius and scalar `1`) given by
  equations, the form that applies on the sides of the tower.
* `exists_chargeCeiling_flowPairNative_succ_eq_stepTransform_of_eq_of_le`,
  `exists_chargeCeiling_flowPairNative_one_eq_stepTransform_of_eq_of_le`: the same with the window
  asked below a level `n ≤ k_*` only.
* `AbelianGauge.exists_chargeCeiling_flowPairNative_eq_towerDensity_of_window`: at every level
  `t + 1 ≤ k_*`, with the window asked below `t + 1` only (QED3_supplement.tex l.4977), the native
  density is the tower density and its reading is `towerReading`.
* `AbelianGauge.exists_chargeCeiling_flowPairNative_stop_eq_towerDensity`: at the stop, the native
  density of the pair trajectory at every `A ∈ Dom_t` is the density `towerDensity` of the tower at
  `(L^t)^{1/2} A`, and its reading at every vector is `towerReading`.

## References

* QED3_supplement.tex: Proposition 6.3, proof, Steps 1 and 2 (l.4968–4994).
* QED3.tex (31a47c5): eq:rgnl-exact-step (l.12702–12706), l.13420–13421, l.13612–13613,
  thm:term-density (proof l.14173–14189).
-/

@[expose] public section

noncomputable section

open Finset Filter Topology MeasureTheory ProbabilityTheory ExteriorAlgebra LatticeGauge
  LatticeGauge.Abelian AffineSignedPerm EuclideanSpace

namespace AbelianGauge

open Extraction Polymer CubicalCell Parametrix ChamberDirac Localization SimpleGraph Matrix
  ExteriorAlgebra.WeightedEven

/-- **The sides of the tower are the trajectory's sides** (QED3.tex 31a47c5 l.13420,
`ℓ_{j+1} = ℓ_j / L`): if every level `j < t` has `j + 1 ≤ K` and `m + 2 ≤ T + (K - (j + 1))` (the
stop data of `chamberFlowSide_data_of_stopDepth_lt`), then for `d ≤ t` the torus `d` blockings
above `N_t = L (L^m K'_t)` is the native side `L (L^m K'_{t-d})` of level `t - d`. -/
theorem towerSize_eq_mul_pow_mul_chamberFlowSide {L m T K t : ℕ}
    (h : ∀ j, j < t → j + 1 ≤ K ∧ m + 2 ≤ T + (K - (j + 1))) :
    ∀ d, d ≤ t → towerSize L (L * (L ^ m * chamberFlowSide L m T K t)) d =
      L * (L ^ m * chamberFlowSide L m T K (t - d))
  | 0, _ => rfl
  | d + 1, hd => by
    have h1 := h (t - (d + 1)) (by omega)
    rw [towerSize_succ, towerSize_eq_mul_pow_mul_chamberFlowSide h d (by omega),
      chamberFlowSide_eq_mul_succ h1.1 h1.2, show t - (d + 1) + 1 = t - d by omega]
    ring

/-- **The step between two native densities with the levels given by equations, with the window
asked below a level `n` only**: the statement of
`exists_chargeCeiling_chamberInputDensity_flowPairNative_succ_eq_stepTransform_of_eq` with the
window below a level `j + 2 ≤ n ≤ k_*` only (QED3_supplement.tex 4c4750b l.4977: `|m_j| ≤ w_j`
for `j < k`); same frame, binders and hypotheses. Proof: substitution in
`exists_chargeCeiling_chamberInputDensity_flowPairNative_succ_eq_stepTransform_of_le`. -/
theorem exists_chargeCeiling_flowPairNative_succ_eq_stepTransform_of_eq_of_le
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
      ∀ n, n ≤ stopLevel L m r T K vK → ∀ mIn εIn : ℝ, (∀ i < n,
        |(chamberFlowPairProduced ρ L m T K vK ε α κd bE mbar p0 mIn i).1| ≤
          Real.exp (-depthLogCharge L vK (K - i)) ^ (3 / 4 - 8 * ε)) →
      ∀ 𝔓 : ∀ i : ℕ, Finset (Fin 3 → ZMod (L * chamberFlowSide L m T K i)) →
          (LatticeLink (Fin 3 → ZMod (L ^ i * (L * (L ^ m * chamberFlowSide L m T K i))))
            (Fin 3) → ℂ) → ℂ,
      (∀ i X, 𝔓 i X 0 = 0) →
      ∀ (j k₁ p₂ p' : ℕ) (hk₁ : k₁ = j + 1) (hp₂ : p₂ = j) (_ : p' = j + 1),
      j + 2 ≤ n →
      ∀ (S : ℕ) [NeZero S] (hS : S = L ^ m * chamberFlowSide L m T K k₁)
        (hS' : S = L * (L ^ m * chamberFlowSide L m T K (p' + 1)))
        (B : LatticeLink (Fin 3 → ZMod S) (Fin 3) → ℝ),
      B ∈ chamberPhotonDomain L (p' + 1) S (L ^ (p' + 1)) rfl (L ^ m)
          (Real.exp (-depthLogCharge L vK (K - (p' + 1)))) ε α →
      chamberInputDensity ρ ((L : ℝ) ^ (p' + 1) * depthMass L mbar K) L (p' + 1) S
          (L ^ (p' + 1) * L ^ m) (by rw [hS'])
          (fun x ↦ cubeIndex (L ^ (p' + 1) * L ^ m) (L * chamberFlowSide L m T K (p' + 1)) x.1)
          (Real.exp (-depthLogCharge L vK (K - (p' + 1)))) α
          (fun _ ↦ Real.pi / Real.exp (-depthLogCharge L vK (K - (p' + 1))))
          (chamberFlowPairVacuum ρ L m T K vK ε α κd bE mbar p0 mIn εIn (p' + 1) : ℂ)
          ((chamberFlowPairProduced ρ L m T K vK ε α κd bE mbar p0 mIn (p' + 1)).1 : ℂ)
          (connectedPolymers (L * chamberFlowSide L m T K (p' + 1))) (𝔓 (p' + 1))
          (extendFamily _ (chamberFlowPairActivity ρ L m T K vK ε α κd bE mbar p0
            (fun n ↦ (chamberFlowPairProduced ρ L m T K vK ε α κd bE mbar p0 mIn n).1)
            (p' + 1)).1.1)
          (extendFamily_mem_even_of_mem_chamberActivitySpace
            (chamberRealActivitySpace.val_mem_chamberActivitySpace _)) B 0 =
        stepTransform (s := Fin 2 ⊕ Fin 2) 1 (depthLogCharge L vK (K - k₁) ^ p0)
          (torusBlockIndex L S)
          (chamberStepBlockPhase L k₁ S (Real.exp (-depthLogCharge L vK (K - k₁)))
            (fun _ ↦ Real.pi / Real.exp (-depthLogCharge L vK (K - k₁))) B 0) (1 / L) L
          (chamberStepOutgoingPhase L k₁ S (Real.exp (-depthLogCharge L vK (K - k₁))) B)
          (fun ζ ↦ chamberInputDensity ρ ((L : ℝ) ^ (p₂ + 1) * depthMass L mbar K) L (p₂ + 1)
            (L * S) (L ^ (p₂ + 1) * L ^ m) (by rw [hS, hk₁, hp₂])
            (fun x ↦ cubeIndex (L ^ (p₂ + 1) * L ^ m) (L * chamberFlowSide L m T K (p₂ + 1)) x.1)
            (Real.exp (-depthLogCharge L vK (K - (p₂ + 1)))) α
            (fun _ ↦ Real.pi / Real.exp (-depthLogCharge L vK (K - (p₂ + 1))))
            (chamberFlowPairVacuum ρ L m T K vK ε α κd bE mbar p0 mIn εIn (p₂ + 1) : ℂ)
            ((chamberFlowPairProduced ρ L m T K vK ε α κd bE mbar p0 mIn (p₂ + 1)).1 : ℂ)
            (connectedPolymers (L * chamberFlowSide L m T K (p₂ + 1))) (𝔓 (p₂ + 1))
            (extendFamily _ (chamberFlowPairActivity ρ L m T K vK ε α κd bE mbar p0
              (fun n ↦ (chamberFlowPairProduced ρ L m T K vK ε α κd bE mbar p0 mIn n).1)
              (p₂ + 1)).1.1)
            (extendFamily_mem_even_of_mem_chamberActivitySpace
              (chamberRealActivitySpace.val_mem_chamberActivitySpace _))
            (chamberBlockField L S k₁ bE B ζ) 0) := by
  intro κd hκd1 hκd2 ε hε hεbar hα
  filter_upwards
    [exists_chargeCeiling_chamberInputDensity_flowPairNative_succ_eq_stepTransform_of_le hρ hρ1 L
      hL hα0 hα1 bE hbE hLfl κd hκd1 hκd2 ε hε hεbar hα] with m H
  intro p0
  obtain ⟨ē, hē, H'⟩ := H p0
  refine ⟨ē, hē, fun r T K vK mbar hvK hr hscale h31 hT hK hmbar hstop n hn mIn εIn hμ 𝔓 h𝔓 j k₁
    p₂ p' hk₁ hp₂ hp' hj S _ hS hS' B hB ↦ ?_⟩
  subst hk₁ hp'
  subst p₂
  exact H' r T K vK mbar hvK hr hscale h31 hT hK hmbar hstop n hn mIn εIn hμ 𝔓 h𝔓 j hj S hS hS' B
    hB

/-- **The step between two native densities with the levels given by equations** (the form of
`exists_chargeCeiling_chamberInputDensity_flowPairNative_succ_eq_stepTransform` in which the level
of the block transformation is `k₁ = j + 1` and the levels of the two native densities are
`p₂ + 1` and `p' + 1` with `p₂ = j` and `p' = j + 1`, so that it applies at levels written as
`t + 1 - 1 - d`, `t - (d + 1) + 1` and `t - d + 1` on the sides of the tower; same frame,
binders and hypotheses). Proof: the window form
`exists_chargeCeiling_flowPairNative_succ_eq_stepTransform_of_eq_of_le` at `n = k_*`. -/
theorem exists_chargeCeiling_chamberInputDensity_flowPairNative_succ_eq_stepTransform_of_eq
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
      ∀ (j k₁ p₂ p' : ℕ) (hk₁ : k₁ = j + 1) (hp₂ : p₂ = j) (_ : p' = j + 1),
      j + 2 ≤ stopLevel L m r T K vK →
      ∀ (S : ℕ) [NeZero S] (hS : S = L ^ m * chamberFlowSide L m T K k₁)
        (hS' : S = L * (L ^ m * chamberFlowSide L m T K (p' + 1)))
        (B : LatticeLink (Fin 3 → ZMod S) (Fin 3) → ℝ),
      B ∈ chamberPhotonDomain L (p' + 1) S (L ^ (p' + 1)) rfl (L ^ m)
          (Real.exp (-depthLogCharge L vK (K - (p' + 1)))) ε α →
      chamberInputDensity ρ ((L : ℝ) ^ (p' + 1) * depthMass L mbar K) L (p' + 1) S
          (L ^ (p' + 1) * L ^ m) (by rw [hS'])
          (fun x ↦ cubeIndex (L ^ (p' + 1) * L ^ m) (L * chamberFlowSide L m T K (p' + 1)) x.1)
          (Real.exp (-depthLogCharge L vK (K - (p' + 1)))) α
          (fun _ ↦ Real.pi / Real.exp (-depthLogCharge L vK (K - (p' + 1))))
          (chamberFlowPairVacuum ρ L m T K vK ε α κd bE mbar p0 mIn εIn (p' + 1) : ℂ)
          ((chamberFlowPairProduced ρ L m T K vK ε α κd bE mbar p0 mIn (p' + 1)).1 : ℂ)
          (connectedPolymers (L * chamberFlowSide L m T K (p' + 1))) (𝔓 (p' + 1))
          (extendFamily _ (chamberFlowPairActivity ρ L m T K vK ε α κd bE mbar p0
            (fun n ↦ (chamberFlowPairProduced ρ L m T K vK ε α κd bE mbar p0 mIn n).1)
            (p' + 1)).1.1)
          (extendFamily_mem_even_of_mem_chamberActivitySpace
            (chamberRealActivitySpace.val_mem_chamberActivitySpace _)) B 0 =
        stepTransform (s := Fin 2 ⊕ Fin 2) 1 (depthLogCharge L vK (K - k₁) ^ p0)
          (torusBlockIndex L S)
          (chamberStepBlockPhase L k₁ S (Real.exp (-depthLogCharge L vK (K - k₁)))
            (fun _ ↦ Real.pi / Real.exp (-depthLogCharge L vK (K - k₁))) B 0) (1 / L) L
          (chamberStepOutgoingPhase L k₁ S (Real.exp (-depthLogCharge L vK (K - k₁))) B)
          (fun ζ ↦ chamberInputDensity ρ ((L : ℝ) ^ (p₂ + 1) * depthMass L mbar K) L (p₂ + 1)
            (L * S) (L ^ (p₂ + 1) * L ^ m) (by rw [hS, hk₁, hp₂])
            (fun x ↦ cubeIndex (L ^ (p₂ + 1) * L ^ m) (L * chamberFlowSide L m T K (p₂ + 1)) x.1)
            (Real.exp (-depthLogCharge L vK (K - (p₂ + 1)))) α
            (fun _ ↦ Real.pi / Real.exp (-depthLogCharge L vK (K - (p₂ + 1))))
            (chamberFlowPairVacuum ρ L m T K vK ε α κd bE mbar p0 mIn εIn (p₂ + 1) : ℂ)
            ((chamberFlowPairProduced ρ L m T K vK ε α κd bE mbar p0 mIn (p₂ + 1)).1 : ℂ)
            (connectedPolymers (L * chamberFlowSide L m T K (p₂ + 1))) (𝔓 (p₂ + 1))
            (extendFamily _ (chamberFlowPairActivity ρ L m T K vK ε α κd bE mbar p0
              (fun n ↦ (chamberFlowPairProduced ρ L m T K vK ε α κd bE mbar p0 mIn n).1)
              (p₂ + 1)).1.1)
            (extendFamily_mem_even_of_mem_chamberActivitySpace
              (chamberRealActivitySpace.val_mem_chamberActivitySpace _))
            (chamberBlockField L S k₁ bE B ζ) 0) := by
  intro κd hκd1 hκd2 ε hε hεbar hα
  filter_upwards [exists_chargeCeiling_flowPairNative_succ_eq_stepTransform_of_eq_of_le hρ hρ1 L hL
    hα0 hα1 bE hbE hLfl κd hκd1 hκd2 ε hε hεbar hα] with m H
  intro p0
  obtain ⟨ē, hē, H'⟩ := H p0
  exact ⟨ē, hē, fun r T K vK mbar hvK hr hscale h31 hT hK hmbar hstop mIn εIn hμ ↦
    H' r T K vK mbar hvK hr hscale h31 hT hK hmbar hstop _ le_rfl mIn εIn hμ⟩

/-- **The level-zero step onto the native density of level one with the level and the radius
given by equations, with the window asked below a level `n` only**: the statement of
`exists_chargeCeiling_chamberInputDensity_flowPairNative_one_eq_stepTransform_of_eq` with the
window below a level `0 < n ≤ k_*` only (QED3_supplement.tex 4c4750b l.4977); same frame, binders
and hypotheses. Proof: substitution and `one_smul` in
`exists_chargeCeiling_chamberInputDensity_flowPairNative_one_eq_stepTransform_of_le`. -/
theorem exists_chargeCeiling_flowPairNative_one_eq_stepTransform_of_eq_of_le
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
      ∀ n, n ≤ stopLevel L m r T K vK → 0 < n → ∀ mIn εIn : ℝ, (∀ i < n,
        |(chamberFlowPairProduced ρ L m T K vK ε α κd bE mbar p0 mIn i).1| ≤
          Real.exp (-depthLogCharge L vK (K - i)) ^ (3 / 4 - 8 * ε)) →
      ∀ 𝔓 : ∀ i : ℕ, Finset (Fin 3 → ZMod (L * chamberFlowSide L m T K i)) →
          (LatticeLink (Fin 3 → ZMod (L ^ i * (L * (L ^ m * chamberFlowSide L m T K i))))
            (Fin 3) → ℂ) → ℂ,
      (∀ i X, 𝔓 i X 0 = 0) →
      ∀ (p : ℕ), p = 0 → ∀ (rad : ℝ), rad = depthLogCharge L vK K ^ p0 →
      ∀ (S : ℕ) [NeZero S] (hS : S = L ^ m * chamberFlowSide L m T K 0)
        (hS' : S = L * (L ^ m * chamberFlowSide L m T K (p + 1)))
        (h₀ : L ^ 0 * (L * S) = L * S) (h₁ : L * S = L ^ 0 * (L * S))
        (A : LatticeLink (Fin 3 → ZMod S) (Fin 3) → ℝ),
      A ∈ chamberPhotonDomain L (p + 1) S (L ^ (p + 1)) rfl (L ^ m)
          (Real.exp (-depthLogCharge L vK (K - (p + 1)))) ε α →
      chamberInputDensity ρ ((L : ℝ) ^ (p + 1) * depthMass L mbar K) L (p + 1) S
          (L ^ (p + 1) * L ^ m) (by rw [hS'])
          (fun x ↦ cubeIndex (L ^ (p + 1) * L ^ m) (L * chamberFlowSide L m T K (p + 1)) x.1)
          (Real.exp (-depthLogCharge L vK (K - (p + 1)))) α
          (fun _ ↦ Real.pi / Real.exp (-depthLogCharge L vK (K - (p + 1))))
          (chamberFlowPairVacuum ρ L m T K vK ε α κd bE mbar p0 mIn εIn (p + 1) : ℂ)
          ((chamberFlowPairProduced ρ L m T K vK ε α κd bE mbar p0 mIn (p + 1)).1 : ℂ)
          (connectedPolymers (L * chamberFlowSide L m T K (p + 1))) (𝔓 (p + 1))
          (extendFamily _ (chamberFlowPairActivity ρ L m T K vK ε α κd bE mbar p0
            (fun n ↦ (chamberFlowPairProduced ρ L m T K vK ε α κd bE mbar p0 mIn n).1)
            (p + 1)).1.1)
          (extendFamily_mem_even_of_mem_chamberActivitySpace
            (chamberRealActivitySpace.val_mem_chamberActivitySpace _)) A 0 =
        (1 : ℂ) • stepTransform (s := Fin 2 ⊕ Fin 2) 1 rad
          (fun x : ChamberSite (L ^ 0 * (L * S)) ↦ torusBlockIndex L S (siteCast h₀ x.1))
          (fun x : ChamberSite (L ^ 0 * (L * S)) ↦ chamberStepBlockPhase L 0 S
            (Real.exp (-depthLogCharge L vK K))
            (fun _ ↦ Real.pi / Real.exp (-depthLogCharge L vK K)) A 0 (siteCast h₀ x.1))
          (1 / L) L (chamberStepOutgoingPhase L 0 S (Real.exp (-depthLogCharge L vK K)) A)
          (fun z ↦ chamberLevelZeroDensity ρ (depthMass L mbar K) (L ^ 0 * (L * S))
            (Real.exp (-depthLogCharge L vK K))
            (fun _ ↦ Real.pi / Real.exp (-depthLogCharge L vK K)) (εIn : ℂ) (mIn : ℂ)
            (connectedPolymers (L * chamberFlowSide L m T K 0)) (fun _ _ ↦ 0)
            (linkTransport h₁ (chamberBlockField L S 0 bE A z))
            (connectionScale L (L ^ 0) S (0, 0)).1) := by
  intro κd hκd1 hκd2 ε hε hεbar hα p0
  filter_upwards
    [exists_chargeCeiling_chamberInputDensity_flowPairNative_one_eq_stepTransform_of_le hρ hρ1 L
      hL hα0 hα1 bE hbE hLfl κd hκd1 hκd2 ε hε hεbar hα p0] with m H
  obtain ⟨ē, hē, H'⟩ := H
  refine ⟨ē, hē, fun r T K vK mbar hvK hr hscale h31 hT hK hmbar hstop n hn hn0 mIn εIn hμ 𝔓 h𝔓 p
    hp rad hrad S _ hS hS' h₀ h₁ A hA ↦ ?_⟩
  subst hp hrad
  exact (H' r T K vK mbar hvK hr hscale h31 hT hK hmbar hstop n hn hn0 mIn εIn hμ 𝔓 h𝔓 S hS hS' h₀
    h₁ A hA).trans (one_smul ℂ _).symm

/-- **The level-zero step onto the native density of level one with the level and the radius
given by equations** (the form of
`exists_chargeCeiling_chamberInputDensity_flowPairNative_one_eq_stepTransform` in which the level
of the native density is `p + 1` with `p = 0`, the radius is any `rad = v̂_K^{p₀}` and the block
transformation carries the scalar `1`, so that it applies at the level `t - (t + 1 - 1) + 1` on
the side `t + 1 - 1` of the tower; same frame, binders and hypotheses). Proof: the window form
`exists_chargeCeiling_flowPairNative_one_eq_stepTransform_of_eq_of_le` at `n = k_*`. -/
theorem exists_chargeCeiling_chamberInputDensity_flowPairNative_one_eq_stepTransform_of_eq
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
      ∀ (p : ℕ), p = 0 → ∀ (rad : ℝ), rad = depthLogCharge L vK K ^ p0 →
      ∀ (S : ℕ) [NeZero S] (hS : S = L ^ m * chamberFlowSide L m T K 0)
        (hS' : S = L * (L ^ m * chamberFlowSide L m T K (p + 1)))
        (h₀ : L ^ 0 * (L * S) = L * S) (h₁ : L * S = L ^ 0 * (L * S))
        (A : LatticeLink (Fin 3 → ZMod S) (Fin 3) → ℝ),
      A ∈ chamberPhotonDomain L (p + 1) S (L ^ (p + 1)) rfl (L ^ m)
          (Real.exp (-depthLogCharge L vK (K - (p + 1)))) ε α →
      chamberInputDensity ρ ((L : ℝ) ^ (p + 1) * depthMass L mbar K) L (p + 1) S
          (L ^ (p + 1) * L ^ m) (by rw [hS'])
          (fun x ↦ cubeIndex (L ^ (p + 1) * L ^ m) (L * chamberFlowSide L m T K (p + 1)) x.1)
          (Real.exp (-depthLogCharge L vK (K - (p + 1)))) α
          (fun _ ↦ Real.pi / Real.exp (-depthLogCharge L vK (K - (p + 1))))
          (chamberFlowPairVacuum ρ L m T K vK ε α κd bE mbar p0 mIn εIn (p + 1) : ℂ)
          ((chamberFlowPairProduced ρ L m T K vK ε α κd bE mbar p0 mIn (p + 1)).1 : ℂ)
          (connectedPolymers (L * chamberFlowSide L m T K (p + 1))) (𝔓 (p + 1))
          (extendFamily _ (chamberFlowPairActivity ρ L m T K vK ε α κd bE mbar p0
            (fun n ↦ (chamberFlowPairProduced ρ L m T K vK ε α κd bE mbar p0 mIn n).1)
            (p + 1)).1.1)
          (extendFamily_mem_even_of_mem_chamberActivitySpace
            (chamberRealActivitySpace.val_mem_chamberActivitySpace _)) A 0 =
        (1 : ℂ) • stepTransform (s := Fin 2 ⊕ Fin 2) 1 rad
          (fun x : ChamberSite (L ^ 0 * (L * S)) ↦ torusBlockIndex L S (siteCast h₀ x.1))
          (fun x : ChamberSite (L ^ 0 * (L * S)) ↦ chamberStepBlockPhase L 0 S
            (Real.exp (-depthLogCharge L vK K))
            (fun _ ↦ Real.pi / Real.exp (-depthLogCharge L vK K)) A 0 (siteCast h₀ x.1))
          (1 / L) L (chamberStepOutgoingPhase L 0 S (Real.exp (-depthLogCharge L vK K)) A)
          (fun z ↦ chamberLevelZeroDensity ρ (depthMass L mbar K) (L ^ 0 * (L * S))
            (Real.exp (-depthLogCharge L vK K))
            (fun _ ↦ Real.pi / Real.exp (-depthLogCharge L vK K)) (εIn : ℂ) (mIn : ℂ)
            (connectedPolymers (L * chamberFlowSide L m T K 0)) (fun _ _ ↦ 0)
            (linkTransport h₁ (chamberBlockField L S 0 bE A z))
            (connectionScale L (L ^ 0) S (0, 0)).1) := by
  intro κd hκd1 hκd2 ε hε hεbar hα p0
  filter_upwards [exists_chargeCeiling_flowPairNative_one_eq_stepTransform_of_eq_of_le hρ hρ1 L hL
    hα0 hα1 bE hbE hLfl κd hκd1 hκd2 ε hε hεbar hα p0] with m H
  obtain ⟨ē, hē, H'⟩ := H
  exact ⟨ē, hē, fun r T K vK mbar hvK hr hscale h31 hT hK hmbar hstop mIn εIn hμ ↦
    H' r T K vK mbar hvK hr hscale h31 hT hK hmbar hstop _ le_rfl
      (chamberFlowSide_data_of_stopDepth_lt (le_trans (by norm_num)
        (four_pow_le_and_le_rpow_of_flowParameter hLfl).1) hL (zero_lt_one.trans_le hvK) hscale
        h31 hT hK).1 mIn εIn hμ⟩

/-- GENERALISATION of `exists_chargeCeiling_flowPairNative_stop_eq_towerDensity` from the stop to
every level `t + 1 ≤ k_*` (QED3_supplement.tex 4c4750b l.4979–4981: `𝓕_k = 𝐓_{k-1} ⋯ 𝐓_0 𝓕_0` on
`Dom_k` at every level `1 ≤ k ≤ k_*(R)`): the text below with the level `t + 1` in place of the
stop and the window asked below `t + 1` only, as the print asks (QED3_supplement.tex l.4977:
`|m_j| ≤ w_j` for `j < k`); the charge ceiling stays at the stop.

WEAKER THAN THE PRINT, said first: the frame of the composed statements (for each rate `κ_d`,
each `ε` and each `p₀`, an existential threshold on the exponent `m`, then one charge ceiling `ē`
asked of `e_{k_*}`, before the data); the hypotheses of prop:rgfl-scales (l.13403–13431),
`v_K ≥ 1`, `r ≥ 2`, `m̄ > 0`; `ρ < 1` and `1 - ε < α` (not decided against the print); the external
families `𝔓_i` are PARAMETERS constrained only by `𝔓_i(X, 0) = 0` (QED3.tex l.13612–13613); the
masses are the produced masses from `m_in` and the window `|m_i| ≤ e_i^{3/4-8ε}` below `t + 1` is
a PREMISE: it is the print's hypothesis `|m_j| ≤ w_j` for `j < k` of Step 1 (QED3_supplement.tex
l.4977), not a premise on the densities. `Ω_k ∈ Dom_k` (l.4996) is not shown here.

**At the stop, the native density of the pair trajectory is the density of the photon tower**
(QED3_supplement.tex l.4968–4994: `𝓕_k = 𝐓_{k-1} ⋯ 𝐓_0 𝓕_0` on `Dom_k`, l.4981, and `𝗓_k` read
from `𝓕_k`, l.4985–4994, at the stop `k = k_* = t + 1`): for every `A ∈ Dom_{t+1}` on
`N = L (L^m K'_{t+1})`, the native density of level `t + 1` (the input density with the
reference mass `L^{t+1} m̄_K`, the charge `e_{t+1}`, the character `π / e_{t+1}`, the produced
vacuum `ε^v_{t+1}` and mass `m_{t+1}`, the family `𝔓_{t+1}` and the pair activity `𝓔_{t+1}`, at
the zero external connection) equals `towerDensity` at depth `t` on `N` at the level-zero data
`(m̄_K, e_0, π / e_0, ε^v_in, m_in)` with the trajectory's radii `v̂_{K-(t-k)}^{p₀}`, at
`(L^{t+1})^{1/2} A`, as elements of the even algebra; hence the reading of the native density at
every vector is `towerReading` there. NO PREMISE on the densities: the steps are the carrier's
exact steps with their outputs identified with the native densities at the density level
(`exists_chargeCeiling_chamberInputDensity_flowPairNative_succ_eq_stepTransform`,
`exists_chargeCeiling_chamberInputDensity_flowPairNative_one_eq_stepTransform`), read at the sides
of the tower (`towerSize_eq_mul_pow_mul_chamberFlowSide`); the domain preservation is
`exists_chargeCeiling_mem_chamberPhotonDomain_towerBlockField_of_flow` through
`exists_chargeCeiling_towerDensity_eq_of_stepTransform_of_flow`. No sign is assumed on the lattice
masses. HYPOTHESES ON `L`: odd, and the print's condition `c_fl L^{-3/8+6/200} ≤ 1/16` (l.13377)
alone. -/
theorem exists_chargeCeiling_flowPairNative_eq_towerDensity_of_window {ρ : ℝ} (hρ : 0 < ρ)
    (hρ1 : ρ < 1) (L : ℕ) [NeZero L] (hL : Odd L) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1)
    {κb : Type} [Fintype κb] (bE : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L))
    (hbE : IsReflectionEigenbasis bE)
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
      ∀ t, t + 1 ≤ stopLevel L m r T K vK → ∀ mIn εIn : ℝ, (∀ i < t + 1,
        |(chamberFlowPairProduced ρ L m T K vK ε α κd bE mbar p0 mIn i).1| ≤
          Real.exp (-depthLogCharge L vK (K - i)) ^ (3 / 4 - 8 * ε)) →
      ∀ 𝔓 : ∀ i : ℕ, Finset (Fin 3 → ZMod (L * chamberFlowSide L m T K i)) →
          (LatticeLink (Fin 3 → ZMod (L ^ i * (L * (L ^ m * chamberFlowSide L m T K i))))
            (Fin 3) → ℂ) → ℂ,
      (∀ i X, 𝔓 i X 0 = 0) →
      ∀ A ∈ chamberPhotonDomain L (t + 1) (L * (L ^ m * chamberFlowSide L m T K (t + 1)))
          (L ^ (t + 1)) rfl (L ^ m) (Real.exp (-depthLogCharge L vK (K - (t + 1)))) ε α,
        chamberInputDensity ρ ((L : ℝ) ^ (t + 1) * depthMass L mbar K) L (t + 1)
            (L * (L ^ m * chamberFlowSide L m T K (t + 1))) (L ^ (t + 1) * L ^ m) rfl
            (fun x ↦ cubeIndex (L ^ (t + 1) * L ^ m) (L * chamberFlowSide L m T K (t + 1)) x.1)
            (Real.exp (-depthLogCharge L vK (K - (t + 1)))) α
            (fun _ ↦ Real.pi / Real.exp (-depthLogCharge L vK (K - (t + 1))))
            (chamberFlowPairVacuum ρ L m T K vK ε α κd bE mbar p0 mIn εIn (t + 1) : ℂ)
            ((chamberFlowPairProduced ρ L m T K vK ε α κd bE mbar p0 mIn (t + 1)).1 : ℂ)
            (connectedPolymers (L * chamberFlowSide L m T K (t + 1))) (𝔓 (t + 1))
            (extendFamily _ (chamberFlowPairActivity ρ L m T K vK ε α κd bE mbar p0
              (fun n ↦ (chamberFlowPairProduced ρ L m T K vK ε α κd bE mbar p0 mIn n).1)
              (t + 1)).1.1)
            (extendFamily_mem_even_of_mem_chamberActivitySpace
              (chamberRealActivitySpace.val_mem_chamberActivitySpace _)) A 0 =
          towerDensity L bE ρ (Real.exp (-depthLogCharge L vK K))
            (fun _ ↦ Real.pi / Real.exp (-depthLogCharge L vK K)) (depthMass L mbar K) (εIn : ℂ)
            mIn t (L * (L ^ m * chamberFlowSide L m T K (t + 1)))
            (fun k : Fin (t + 1) ↦ depthLogCharge L vK (K - (t - (k : ℕ))) ^ p0)
            (towerCurlScale L (Fin 3) (t + 1) • A) ∧
        ∀ v : (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m T K (t + 1)))) × (Fin 2 ⊕ Fin 2) →
            ℂ,
          quadraticReading v (WeightedEven.val _ 1 (chamberInputDensity ρ
            ((L : ℝ) ^ (t + 1) * depthMass L mbar K) L (t + 1)
            (L * (L ^ m * chamberFlowSide L m T K (t + 1))) (L ^ (t + 1) * L ^ m) rfl
            (fun x ↦ cubeIndex (L ^ (t + 1) * L ^ m) (L * chamberFlowSide L m T K (t + 1)) x.1)
            (Real.exp (-depthLogCharge L vK (K - (t + 1)))) α
            (fun _ ↦ Real.pi / Real.exp (-depthLogCharge L vK (K - (t + 1))))
            (chamberFlowPairVacuum ρ L m T K vK ε α κd bE mbar p0 mIn εIn (t + 1) : ℂ)
            ((chamberFlowPairProduced ρ L m T K vK ε α κd bE mbar p0 mIn (t + 1)).1 : ℂ)
            (connectedPolymers (L * chamberFlowSide L m T K (t + 1))) (𝔓 (t + 1))
            (extendFamily _ (chamberFlowPairActivity ρ L m T K vK ε α κd bE mbar p0
              (fun n ↦ (chamberFlowPairProduced ρ L m T K vK ε α κd bE mbar p0 mIn n).1)
              (t + 1)).1.1)
            (extendFamily_mem_even_of_mem_chamberActivitySpace
              (chamberRealActivitySpace.val_mem_chamberActivitySpace _)) A 0)) =
            towerReading L bE ρ (Real.exp (-depthLogCharge L vK K))
              (fun _ ↦ Real.pi / Real.exp (-depthLogCharge L vK K)) (depthMass L mbar K)
              (εIn : ℂ) mIn t (L * (L ^ m * chamberFlowSide L m T K (t + 1)))
              (fun k : Fin (t + 1) ↦ depthLogCharge L vK (K - (t - (k : ℕ))) ^ p0)
              (towerCurlScale L (Fin 3) (t + 1) • A) v := by
  have hL8 : 4 ^ 8 ≤ L := (four_pow_le_and_le_rpow_of_flowParameter hLfl).1
  have hL13 : 13 ≤ L := le_trans (by norm_num) hL8
  have hL5 : 5 ≤ L := by omega
  have hL38 : (8 / 3 : ℝ) ≤ (L : ℝ) ^ (3 / 4 : ℝ) := by
    have hL5' : (5 : ℝ) ≤ L := by exact_mod_cast hL5
    have hL0 : (0 : ℝ) ≤ L := by positivity
    have key : ((L : ℝ) ^ (3 / 4 : ℝ)) ^ (4 : ℕ) = (L : ℝ) ^ (3 : ℕ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hL0]
      norm_num
    refine le_of_pow_le_pow_left₀ (by norm_num : (4 : ℕ) ≠ 0) (by positivity) ?_
    rw [key]
    have h125 := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 5) hL5' 3
    norm_num at h125 ⊢
    linarith
  intro κd hκd1 hκd2 ε hε hεbar hα p0
  obtain ⟨ē₀, hē₀, H0⟩ := exists_chargeCeiling_towerDensity_eq_of_stepTransform_of_flow_of_le L hL
    hL13 hL38 hε hεbar hα0 hα1 bE p0
  filter_upwards
    [exists_chargeCeiling_flowPairNative_succ_eq_stepTransform_of_eq_of_le hρ hρ1 L hL
      hα0 hα1 bE hbE hLfl κd hκd1 hκd2 ε hε hεbar hα,
    exists_chargeCeiling_flowPairNative_one_eq_stepTransform_of_eq_of_le hρ hρ1.le L
      hL hα0 hα1 bE hbE hLfl κd hκd1 hκd2 ε hε hεbar hα p0,
    eventually_ge_atTop 1] with m H5m H6m hm1
  obtain ⟨ē₅, hē₅, H5⟩ := H5m p0
  obtain ⟨ē₆, hē₆, H6⟩ := H6m
  refine ⟨min ē₀ (min ē₅ ē₆), lt_min hē₀ (lt_min hē₅ hē₆), fun r T K vK mbar hvK hr hscale h31
    hTs hKs hmbar hstop t ht mIn εIn hμ 𝔓 h𝔓 A hA ↦ ?_⟩
  have hvK0 : 0 < vK := zero_lt_one.trans_le hvK
  have hdat := chamberFlowSide_data_of_stopDepth_lt hL13 hL hvK0 hscale h31 hTs hKs
  have hlev : ∀ j, j < t + 1 → j + 1 ≤ K ∧ m + 2 ≤ T + (K - (j + 1)) :=
    fun j hj ↦ hdat.2.2.1 j (by omega)
  have hsz := towerSize_eq_mul_pow_mul_chamberFlowSide (L := L) hlev
  have hstop0 : Real.exp (-depthLogCharge L vK (K - (t + 1))) ≤ ē₀ :=
    (exp_neg_depthLogCharge_le_of_le_stopLevel (by omega) ht).trans
      (hstop.trans (min_le_left _ _))
  have H5' := H5 r T K vK mbar hvK hr hscale h31 hTs hKs hmbar
    (hstop.trans ((min_le_right _ _).trans (min_le_left _ _))) (t + 1) ht mIn εIn
    hμ 𝔓 h𝔓
  have H6' := H6 r T K vK mbar hvK hr hscale h31 hTs hKs hmbar
    (hstop.trans ((min_le_right _ _).trans (min_le_right _ _))) (t + 1) ht
    (Nat.succ_pos t) mIn εIn hμ 𝔓 h𝔓
  have hdomEq : ∀ (S : ℕ) [NeZero S] (k₁ k₂ : ℕ), k₁ = k₂ →
      chamberPhotonDomain L k₁ S (L ^ k₁) rfl (L ^ m)
          (Real.exp (-depthLogCharge L vK (K - k₁))) ε α =
        chamberPhotonDomain L k₂ S (L ^ k₂) rfl (L ^ m)
          (Real.exp (-depthLogCharge L vK (K - k₂))) ε α := by
    intro S _ k₁ k₂ h
    subst h
    rfl
  have hS'd : ∀ d, d ≤ t → towerSize L (L * (L ^ m * chamberFlowSide L m T K (t + 1))) d =
      L * (L ^ m * chamberFlowSide L m T K (t - d + 1)) := fun d hd ↦ by
    rw [hsz d (by omega), show t + 1 - d = t - d + 1 by omega]
  have hTd : ∀ d, d < t + 1 →
      L ^ (t - d + 1) * (L * (L ^ m * chamberFlowSide L m T K (t - d + 1))) =
        L ^ (t - d + 1) * towerSize L (L * (L ^ m * chamberFlowSide L m T K (t + 1))) d :=
    fun d hd ↦ by rw [hS'd d (by omega)]
  have hSk : ∀ d, d < t + 1 - 1 →
      towerSize L (L * (L ^ m * chamberFlowSide L m T K (t + 1))) d =
        L ^ m * chamberFlowSide L m T K (t + 1 - 1 - d) := by
    intro d hd
    have h1 := hlev (t + 1 - 1 - d) (by omega)
    rw [hsz d (by omega), chamberFlowSide_eq_mul_succ h1.1 h1.2,
      show t + 1 - 1 - d + 1 = t + 1 - d by omega]
    ring
  have hS0 : towerSize L (L * (L ^ m * chamberFlowSide L m T K (t + 1))) (t + 1 - 1) =
      L ^ m * chamberFlowSide L m T K 0 := by
    have h1 := hlev 0 (by omega)
    rw [hsz (t + 1 - 1) (by omega), chamberFlowSide_eq_mul_succ h1.1 h1.2,
      show t + 1 - (t + 1 - 1) = 0 + 1 by omega]
    ring
  have h₀ : L ^ 0 * (L * towerSize L (L * (L ^ m * chamberFlowSide L m T K (t + 1))) (t + 1 - 1)) =
      L * towerSize L (L * (L ^ m * chamberFlowSide L m T K (t + 1))) (t + 1 - 1) := by
    rw [pow_zero, one_mul]
  have hpb0 : depthLogCharge L vK (K - (t + 1 - 1 - (t + 1 - 1))) ^ p0 =
      depthLogCharge L vK K ^ p0 := by
    rw [Nat.sub_self, Nat.sub_zero]
  have hF := H0 m r T K vK hm1 hvK0 hscale h31 hTs hKs (t + 1) ht (by omega) hstop0
    (fun d ↦ chamberPhotonDomain L (t + 1 - d)
      (towerSize L (L * (L ^ m * chamberFlowSide L m T K (t + 1))) d) (L ^ (t + 1 - d)) rfl
      (L ^ m) (Real.exp (-depthLogCharge L vK (K - (t + 1 - d)))) ε α)
    (fun d ↦ depthLogCharge L vK (K - (t + 1 - 1 - d)) ^ p0) (fun _ ↦ rfl) (fun _ ↦ rfl)
    (fun d ↦ if h : d < t + 1 then fun A ↦ chamberInputDensity ρ
        ((L : ℝ) ^ (t - d + 1) * depthMass L mbar K) L (t - d + 1)
        (towerSize L (L * (L ^ m * chamberFlowSide L m T K (t + 1))) d)
        (L ^ (t - d + 1) * L ^ m) (hTd d h)
        (fun x ↦ cubeIndex (L ^ (t - d + 1) * L ^ m) (L * chamberFlowSide L m T K (t - d + 1))
          x.1)
        (Real.exp (-depthLogCharge L vK (K - (t - d + 1)))) α
        (fun _ ↦ Real.pi / Real.exp (-depthLogCharge L vK (K - (t - d + 1))))
        (chamberFlowPairVacuum ρ L m T K vK ε α κd bE mbar p0 mIn εIn (t - d + 1) : ℂ)
        ((chamberFlowPairProduced ρ L m T K vK ε α κd bE mbar p0 mIn (t - d + 1)).1 : ℂ)
        (connectedPolymers (L * chamberFlowSide L m T K (t - d + 1))) (𝔓 (t - d + 1))
        (extendFamily _ (chamberFlowPairActivity ρ L m T K vK ε α κd bE mbar p0
          (fun n ↦ (chamberFlowPairProduced ρ L m T K vK ε α κd bE mbar p0 mIn n).1)
          (t - d + 1)).1.1)
        (extendFamily_mem_even_of_mem_chamberActivitySpace
          (chamberRealActivitySpace.val_mem_chamberActivitySpace _)) A 0
      else fun _ ↦ 0)
    ρ (depthMass L mbar K) (εIn : ℂ) mIn 1 (connectedPolymers (L * chamberFlowSide L m T K 0))
    (fun _ _ ↦ 0) h₀ h₀.symm
    (fun d hd A' hA' ↦ by
      rw [dite_eq_left (show d < t + 1 by omega), dite_eq_left (show d + 1 < t + 1 by omega)]
      have hB : A' ∈ chamberPhotonDomain L (t - d + 1)
          (towerSize L (L * (L ^ m * chamberFlowSide L m T K (t + 1))) d) (L ^ (t - d + 1)) rfl
          (L ^ m) (Real.exp (-depthLogCharge L vK (K - (t - d + 1)))) ε α := by
        rw [← hdomEq (towerSize L (L * (L ^ m * chamberFlowSide L m T K (t + 1))) d)
          (t + 1 - d) (t - d + 1) (by omega)]
        exact hA'
      exact H5' (t - 1 - d) (t + 1 - 1 - d) (t - (d + 1)) (t - d) (by omega) (by omega)
        (by omega) (by omega) _ (hSk d hd) (hS'd d (by omega)) A' hB)
    (fun A' hA' ↦ by
      rw [dite_eq_left (show t + 1 - 1 < t + 1 by omega)]
      have hB : A' ∈ chamberPhotonDomain L (t - (t + 1 - 1) + 1)
          (towerSize L (L * (L ^ m * chamberFlowSide L m T K (t + 1))) (t + 1 - 1))
          (L ^ (t - (t + 1 - 1) + 1)) rfl (L ^ m)
          (Real.exp (-depthLogCharge L vK (K - (t - (t + 1 - 1) + 1)))) ε α := by
        rw [← hdomEq (towerSize L (L * (L ^ m * chamberFlowSide L m T K (t + 1))) (t + 1 - 1))
          (t + 1 - (t + 1 - 1)) (t - (t + 1 - 1) + 1) (by omega)]
        exact hA'
      exact H6' (t - (t + 1 - 1)) (by omega) _ hpb0 _ hS0 (hS'd (t + 1 - 1) (by omega)) h₀
        h₀.symm A' hB)
    A hA
  obtain ⟨hF1, hF2⟩ := hF
  rw [dite_eq_left (show 0 < t + 1 by omega)] at hF1 hF2
  simp only [Finset.sum_const_zero, Complex.exp_zero, mul_one, one_smul] at hF1
  exact ⟨hF1, hF2 one_ne_zero⟩

/-- GENERALISATION of `exists_chargeCeiling_flowPairNative_stop_eq_towerDensity` from the stop to
every level `t + 1 ≤ k_*`, with the window premise below the stop: the statement of
`exists_chargeCeiling_flowPairNative_eq_towerDensity_of_window` (the window below `t + 1` only,
QED3_supplement.tex 4c4750b l.4977) under the window below the stop; same frame, binders and
hypotheses, the charge ceiling at the stop. -/
theorem exists_chargeCeiling_flowPairNative_eq_towerDensity_of_le {ρ : ℝ} (hρ : 0 < ρ)
    (hρ1 : ρ < 1) (L : ℕ) [NeZero L] (hL : Odd L) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1)
    {κb : Type} [Fintype κb] (bE : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L))
    (hbE : IsReflectionEigenbasis bE)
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
      ∀ t, t + 1 ≤ stopLevel L m r T K vK →
      ∀ A ∈ chamberPhotonDomain L (t + 1) (L * (L ^ m * chamberFlowSide L m T K (t + 1)))
          (L ^ (t + 1)) rfl (L ^ m) (Real.exp (-depthLogCharge L vK (K - (t + 1)))) ε α,
        chamberInputDensity ρ ((L : ℝ) ^ (t + 1) * depthMass L mbar K) L (t + 1)
            (L * (L ^ m * chamberFlowSide L m T K (t + 1))) (L ^ (t + 1) * L ^ m) rfl
            (fun x ↦ cubeIndex (L ^ (t + 1) * L ^ m) (L * chamberFlowSide L m T K (t + 1)) x.1)
            (Real.exp (-depthLogCharge L vK (K - (t + 1)))) α
            (fun _ ↦ Real.pi / Real.exp (-depthLogCharge L vK (K - (t + 1))))
            (chamberFlowPairVacuum ρ L m T K vK ε α κd bE mbar p0 mIn εIn (t + 1) : ℂ)
            ((chamberFlowPairProduced ρ L m T K vK ε α κd bE mbar p0 mIn (t + 1)).1 : ℂ)
            (connectedPolymers (L * chamberFlowSide L m T K (t + 1))) (𝔓 (t + 1))
            (extendFamily _ (chamberFlowPairActivity ρ L m T K vK ε α κd bE mbar p0
              (fun n ↦ (chamberFlowPairProduced ρ L m T K vK ε α κd bE mbar p0 mIn n).1)
              (t + 1)).1.1)
            (extendFamily_mem_even_of_mem_chamberActivitySpace
              (chamberRealActivitySpace.val_mem_chamberActivitySpace _)) A 0 =
          towerDensity L bE ρ (Real.exp (-depthLogCharge L vK K))
            (fun _ ↦ Real.pi / Real.exp (-depthLogCharge L vK K)) (depthMass L mbar K) (εIn : ℂ)
            mIn t (L * (L ^ m * chamberFlowSide L m T K (t + 1)))
            (fun k : Fin (t + 1) ↦ depthLogCharge L vK (K - (t - (k : ℕ))) ^ p0)
            (towerCurlScale L (Fin 3) (t + 1) • A) ∧
        ∀ v : (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m T K (t + 1)))) × (Fin 2 ⊕ Fin 2) →
            ℂ,
          quadraticReading v (WeightedEven.val _ 1 (chamberInputDensity ρ
            ((L : ℝ) ^ (t + 1) * depthMass L mbar K) L (t + 1)
            (L * (L ^ m * chamberFlowSide L m T K (t + 1))) (L ^ (t + 1) * L ^ m) rfl
            (fun x ↦ cubeIndex (L ^ (t + 1) * L ^ m) (L * chamberFlowSide L m T K (t + 1)) x.1)
            (Real.exp (-depthLogCharge L vK (K - (t + 1)))) α
            (fun _ ↦ Real.pi / Real.exp (-depthLogCharge L vK (K - (t + 1))))
            (chamberFlowPairVacuum ρ L m T K vK ε α κd bE mbar p0 mIn εIn (t + 1) : ℂ)
            ((chamberFlowPairProduced ρ L m T K vK ε α κd bE mbar p0 mIn (t + 1)).1 : ℂ)
            (connectedPolymers (L * chamberFlowSide L m T K (t + 1))) (𝔓 (t + 1))
            (extendFamily _ (chamberFlowPairActivity ρ L m T K vK ε α κd bE mbar p0
              (fun n ↦ (chamberFlowPairProduced ρ L m T K vK ε α κd bE mbar p0 mIn n).1)
              (t + 1)).1.1)
            (extendFamily_mem_even_of_mem_chamberActivitySpace
              (chamberRealActivitySpace.val_mem_chamberActivitySpace _)) A 0)) =
            towerReading L bE ρ (Real.exp (-depthLogCharge L vK K))
              (fun _ ↦ Real.pi / Real.exp (-depthLogCharge L vK K)) (depthMass L mbar K)
              (εIn : ℂ) mIn t (L * (L ^ m * chamberFlowSide L m T K (t + 1)))
              (fun k : Fin (t + 1) ↦ depthLogCharge L vK (K - (t - (k : ℕ))) ^ p0)
              (towerCurlScale L (Fin 3) (t + 1) • A) v := by
  intro κd hκd1 hκd2 ε hε hεbar hα p0
  filter_upwards [exists_chargeCeiling_flowPairNative_eq_towerDensity_of_window hρ hρ1 L hL hα0 hα1
    bE hbE hLfl κd hκd1 hκd2 ε hε hεbar hα p0] with m hm
  obtain ⟨ē, hē, H⟩ := hm
  exact ⟨ē, hē, fun r T K vK mbar hvK hr hscale h31 hTs hKs hmbar hstop mIn εIn hμ 𝔓 h𝔓 t ht ↦
    H r T K vK mbar hvK hr hscale h31 hTs hKs hmbar hstop t ht mIn εIn
      (fun i hi ↦ hμ i (by omega)) 𝔓 h𝔓⟩

/-- WEAKER THAN THE PRINT, said first: the frame of the composed statements (for each rate `κ_d`,
each `ε` and each `p₀`, an existential threshold on the exponent `m`, then one charge ceiling `ē`
asked of `e_{k_*}`, before the data); the hypotheses of prop:rgfl-scales (l.13403–13431),
`v_K ≥ 1`, `r ≥ 2`, `m̄ > 0`; `ρ < 1` and `1 - ε < α` (not decided against the print); the external
families `𝔓_i` are PARAMETERS constrained only by `𝔓_i(X, 0) = 0` (QED3.tex l.13612–13613); the
masses are the produced masses from `m_in` and the window `|m_i| ≤ e_i^{3/4-8ε}` below the stop is
a PREMISE: it is the print's hypothesis `|m_j| ≤ w_j` for `j < k` of Step 1 (QED3_supplement.tex
l.4977), not a premise on the densities. `Ω_k ∈ Dom_k` (l.4996) is not shown here.

**At the stop, the native density of the pair trajectory is the density of the photon tower**
(QED3_supplement.tex l.4968–4994: `𝓕_k = 𝐓_{k-1} ⋯ 𝐓_0 𝓕_0` on `Dom_k`, l.4981, and `𝗓_k` read
from `𝓕_k`, l.4985–4994, at the stop `k = k_* = t + 1`): for every `A ∈ Dom_{t+1}` on
`N = L (L^m K'_{t+1})`, the native density of level `t + 1` (the input density with the
reference mass `L^{t+1} m̄_K`, the charge `e_{t+1}`, the character `π / e_{t+1}`, the produced
vacuum `ε^v_{t+1}` and mass `m_{t+1}`, the family `𝔓_{t+1}` and the pair activity `𝓔_{t+1}`, at
the zero external connection) equals `towerDensity` at depth `t` on `N` at the level-zero data
`(m̄_K, e_0, π / e_0, ε^v_in, m_in)` with the trajectory's radii `v̂_{K-(t-k)}^{p₀}`, at
`(L^{t+1})^{1/2} A`, as elements of the even algebra; hence the reading of the native density at
every vector is `towerReading` there. NO PREMISE on the densities: the steps are the carrier's
exact steps with their outputs identified with the native densities at the density level
(`exists_chargeCeiling_chamberInputDensity_flowPairNative_succ_eq_stepTransform`,
`exists_chargeCeiling_chamberInputDensity_flowPairNative_one_eq_stepTransform`), read at the sides
of the tower (`towerSize_eq_mul_pow_mul_chamberFlowSide`); the domain preservation is
`exists_chargeCeiling_mem_chamberPhotonDomain_towerBlockField_of_flow` through
`exists_chargeCeiling_towerDensity_eq_of_stepTransform_of_flow`. No sign is assumed on the lattice
masses. HYPOTHESES ON `L`: odd, and the print's condition `c_fl L^{-3/8+6/200} ≤ 1/16` (l.13377)
alone. -/
theorem exists_chargeCeiling_flowPairNative_stop_eq_towerDensity {ρ : ℝ} (hρ : 0 < ρ)
    (hρ1 : ρ < 1) (L : ℕ) [NeZero L] (hL : Odd L) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1)
    {κb : Type} [Fintype κb] (bE : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L))
    (hbE : IsReflectionEigenbasis bE)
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
      ∀ t, t + 1 = stopLevel L m r T K vK →
      ∀ A ∈ chamberPhotonDomain L (t + 1) (L * (L ^ m * chamberFlowSide L m T K (t + 1)))
          (L ^ (t + 1)) rfl (L ^ m) (Real.exp (-depthLogCharge L vK (K - (t + 1)))) ε α,
        chamberInputDensity ρ ((L : ℝ) ^ (t + 1) * depthMass L mbar K) L (t + 1)
            (L * (L ^ m * chamberFlowSide L m T K (t + 1))) (L ^ (t + 1) * L ^ m) rfl
            (fun x ↦ cubeIndex (L ^ (t + 1) * L ^ m) (L * chamberFlowSide L m T K (t + 1)) x.1)
            (Real.exp (-depthLogCharge L vK (K - (t + 1)))) α
            (fun _ ↦ Real.pi / Real.exp (-depthLogCharge L vK (K - (t + 1))))
            (chamberFlowPairVacuum ρ L m T K vK ε α κd bE mbar p0 mIn εIn (t + 1) : ℂ)
            ((chamberFlowPairProduced ρ L m T K vK ε α κd bE mbar p0 mIn (t + 1)).1 : ℂ)
            (connectedPolymers (L * chamberFlowSide L m T K (t + 1))) (𝔓 (t + 1))
            (extendFamily _ (chamberFlowPairActivity ρ L m T K vK ε α κd bE mbar p0
              (fun n ↦ (chamberFlowPairProduced ρ L m T K vK ε α κd bE mbar p0 mIn n).1)
              (t + 1)).1.1)
            (extendFamily_mem_even_of_mem_chamberActivitySpace
              (chamberRealActivitySpace.val_mem_chamberActivitySpace _)) A 0 =
          towerDensity L bE ρ (Real.exp (-depthLogCharge L vK K))
            (fun _ ↦ Real.pi / Real.exp (-depthLogCharge L vK K)) (depthMass L mbar K) (εIn : ℂ)
            mIn t (L * (L ^ m * chamberFlowSide L m T K (t + 1)))
            (fun k : Fin (t + 1) ↦ depthLogCharge L vK (K - (t - (k : ℕ))) ^ p0)
            (towerCurlScale L (Fin 3) (t + 1) • A) ∧
        ∀ v : (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m T K (t + 1)))) × (Fin 2 ⊕ Fin 2) →
            ℂ,
          quadraticReading v (WeightedEven.val _ 1 (chamberInputDensity ρ
            ((L : ℝ) ^ (t + 1) * depthMass L mbar K) L (t + 1)
            (L * (L ^ m * chamberFlowSide L m T K (t + 1))) (L ^ (t + 1) * L ^ m) rfl
            (fun x ↦ cubeIndex (L ^ (t + 1) * L ^ m) (L * chamberFlowSide L m T K (t + 1)) x.1)
            (Real.exp (-depthLogCharge L vK (K - (t + 1)))) α
            (fun _ ↦ Real.pi / Real.exp (-depthLogCharge L vK (K - (t + 1))))
            (chamberFlowPairVacuum ρ L m T K vK ε α κd bE mbar p0 mIn εIn (t + 1) : ℂ)
            ((chamberFlowPairProduced ρ L m T K vK ε α κd bE mbar p0 mIn (t + 1)).1 : ℂ)
            (connectedPolymers (L * chamberFlowSide L m T K (t + 1))) (𝔓 (t + 1))
            (extendFamily _ (chamberFlowPairActivity ρ L m T K vK ε α κd bE mbar p0
              (fun n ↦ (chamberFlowPairProduced ρ L m T K vK ε α κd bE mbar p0 mIn n).1)
              (t + 1)).1.1)
            (extendFamily_mem_even_of_mem_chamberActivitySpace
              (chamberRealActivitySpace.val_mem_chamberActivitySpace _)) A 0)) =
            towerReading L bE ρ (Real.exp (-depthLogCharge L vK K))
              (fun _ ↦ Real.pi / Real.exp (-depthLogCharge L vK K)) (depthMass L mbar K)
              (εIn : ℂ) mIn t (L * (L ^ m * chamberFlowSide L m T K (t + 1)))
              (fun k : Fin (t + 1) ↦ depthLogCharge L vK (K - (t - (k : ℕ))) ^ p0)
              (towerCurlScale L (Fin 3) (t + 1) • A) v := by
  intro κd hκd1 hκd2 ε hε hεbar hα p0
  filter_upwards [exists_chargeCeiling_flowPairNative_eq_towerDensity_of_le hρ hρ1 L hL hα0 hα1 bE
    hbE hLfl κd hκd1 hκd2 ε hε hεbar hα p0] with m hm
  obtain ⟨ē, hē, H⟩ := hm
  exact ⟨ē, hē, fun r T K vK mbar hvK hr hscale h31 hTs hKs hmbar hstop mIn εIn hμ 𝔓 h𝔓 t ht ↦
    H r T K vK mbar hvK hr hscale h31 hTs hKs hmbar hstop mIn εIn hμ 𝔓 h𝔓 t ht.le⟩

end AbelianGauge

/-! ### Axiom guards -/

/-- info:
'AbelianGauge.towerSize_eq_mul_pow_mul_chamberFlowSide'
depends on axioms: [propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.towerSize_eq_mul_pow_mul_chamberFlowSide

/-- info:
'AbelianGauge.exists_chargeCeiling_chamberInputDensity_flowPairNative_succ_eq_stepTransform_of_eq'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  AbelianGauge.exists_chargeCeiling_chamberInputDensity_flowPairNative_succ_eq_stepTransform_of_eq

/-- info:
'AbelianGauge.exists_chargeCeiling_chamberInputDensity_flowPairNative_one_eq_stepTransform_of_eq'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  AbelianGauge.exists_chargeCeiling_chamberInputDensity_flowPairNative_one_eq_stepTransform_of_eq

/-- info:
'AbelianGauge.exists_chargeCeiling_flowPairNative_stop_eq_towerDensity'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.exists_chargeCeiling_flowPairNative_stop_eq_towerDensity

/-- info:
'AbelianGauge.exists_chargeCeiling_flowPairNative_eq_towerDensity_of_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.exists_chargeCeiling_flowPairNative_eq_towerDensity_of_le

/-- info:
'AbelianGauge.exists_chargeCeiling_flowPairNative_succ_eq_stepTransform_of_eq_of_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.exists_chargeCeiling_flowPairNative_succ_eq_stepTransform_of_eq_of_le

/-- info:
'AbelianGauge.exists_chargeCeiling_flowPairNative_one_eq_stepTransform_of_eq_of_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.exists_chargeCeiling_flowPairNative_one_eq_stepTransform_of_eq_of_le

/-- info:
'AbelianGauge.exists_chargeCeiling_flowPairNative_eq_towerDensity_of_window'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.exists_chargeCeiling_flowPairNative_eq_towerDensity_of_window
