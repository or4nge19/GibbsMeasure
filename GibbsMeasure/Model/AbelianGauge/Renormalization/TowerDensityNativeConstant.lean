/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.TowerDensityNativeInstance
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberPhotonDomainFlat
public import GibbsMeasure.Model.AbelianGauge.Renormalization.TowerCoarseOperatorZero

/-!
# The trajectory density and reading at the constant antiperiodic field

QED3_supplement.tex l.4985–4996 defines the constant field by `e_k Ω_μ ℓ_k = π` and
reads the normalized constant mode there. Zero curvature admits this field to `Dom_k`;
the native density and its reading are therefore the existing tower density and reading.
The hypotheses are those of the native stop identity, including only its preceding mass
window; neither domain membership nor a sign of the total lattice mass is a premise. The same
holds at every level `k ≤ k_*` with the window below `k` only
(`exists_chargeCeiling_flowPairNative_pi_eq_towerDensity_of_window`).
-/

@[expose] public section

noncomputable section

open Finset Filter Topology MeasureTheory ProbabilityTheory ExteriorAlgebra LatticeGauge
  LatticeGauge.Abelian AffineSignedPerm EuclideanSpace

namespace AbelianGauge

open Extraction Polymer CubicalCell Parametrix ChamberDirac Localization SimpleGraph Matrix
  ExteriorAlgebra.WeightedEven

/-- **The constant field at every level up to the stop** (QED3_supplement.tex 4c4750b
l.4985–4996, at every level `1 ≤ k = t + 1 ≤ k_*(R)` with the window `|m_j| ≤ w_j` asked for
`j < k` only, l.4977): the source's constant field `e_k Ω_μ ℓ_k = π` belongs to `Dom_k`, and the
native density of level `k` and its reading at the normalized constant mode are the tower's
density and reading at depth `t` at the trajectory data. The charge ceiling stays at the stop.
Proof: zero curvature (`mem_chamberPhotonDomain_of_curl_eq_zero_of_flow` at the level `t + 1`)
and `exists_chargeCeiling_flowPairNative_eq_towerDensity_of_window`. -/
theorem exists_chargeCeiling_flowPairNative_pi_eq_towerDensity_of_window {ρ : ℝ} (hρ : 0 < ρ)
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
      let A : LatticeLink (Fin 3 → ZMod
          (L * (L ^ m * chamberFlowSide L m T K (t + 1)))) (Fin 3) → ℝ :=
        fun _ ↦ Real.pi / (Real.exp (-depthLogCharge L vK (K - (t + 1))) *
          (L * (L ^ m * chamberFlowSide L m T K (t + 1)) : ℕ));
        A ∈ chamberPhotonDomain L (t + 1) (L * (L ^ m * chamberFlowSide L m T K (t + 1)))
          (L ^ (t + 1)) rfl (L ^ m) (Real.exp (-depthLogCharge L vK (K - (t + 1)))) ε α ∧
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
        ∀ u : (Fin 2 ⊕ Fin 2) → ℂ,
          quadraticReading
            (((L * (L ^ m * chamberFlowSide L m T K (t + 1))) : ℝ) ^ (-(3 / 2 : ℝ)) •
              towerConstantMode
              (L * (L ^ m * chamberFlowSide L m T K (t + 1))) (fun _ ↦ Real.pi) u)
            (WeightedEven.val _ 1 (chamberInputDensity ρ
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
              (towerCurlScale L (Fin 3) (t + 1) • A)
              (((L * (L ^ m * chamberFlowSide L m T K (t + 1))) : ℝ) ^ (-(3 / 2 : ℝ)) •
              towerConstantMode
                (L * (L ^ m * chamberFlowSide L m T K (t + 1))) (fun _ ↦ Real.pi) u) := by
  intro κd hκd1 hκd2 ε hε hεbar hα p0
  filter_upwards
    [exists_chargeCeiling_flowPairNative_eq_towerDensity_of_window hρ hρ1 L hL hα0 hα1 bE hbE
      hLfl κd hκd1 hκd2 ε hε hεbar hα p0] with m H
  obtain ⟨ē, hē, H⟩ := H
  refine ⟨ē, hē, fun r T K vK mbar hvK hr hscale h31 hTs hKs hmbar hstop t ht mIn εIn hμ 𝔓
    h𝔓 ↦ ?_⟩
  dsimp only
  have hL13 : 13 ≤ L := le_trans (by norm_num)
    (four_pow_le_and_le_rpow_of_flowParameter hLfl).1
  have hA := mem_chamberPhotonDomain_of_curl_eq_zero_of_flow hα0 hα1 L hL hL13 bE
    m r T K (zero_lt_one.trans_le hvK) hscale h31 hTs hKs (t + 1) ht ε
    (fun _ ↦ Real.pi / (Real.exp (-depthLogCharge L vK (K - (t + 1))) *
      (L * (L ^ m * chamberFlowSide L m T K (t + 1)) : ℕ)))
    (curl_dirConst _ fun _ ↦ _)
  obtain ⟨hD, hR⟩ := H r T K vK mbar hvK hr hscale h31 hTs hKs hmbar hstop t ht mIn εIn hμ 𝔓 h𝔓
    _ hA
  exact ⟨hA, hD, fun u ↦ hR _⟩

/-- The source's constant field belongs to `Dom_t`, and the native density and its reading
at the normalized constant mode are the tower's density and reading at the trajectory data.
The stop is written `t + 1` and the tower depth is `t`, hence there are `t + 1` steps. Proof: the
level form `exists_chargeCeiling_flowPairNative_pi_eq_towerDensity_of_window` at `t + 1 = k_*`. -/
theorem exists_chargeCeiling_flowPairNative_pi_eq_towerDensity {ρ : ℝ} (hρ : 0 < ρ)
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
      let A : LatticeLink (Fin 3 → ZMod
          (L * (L ^ m * chamberFlowSide L m T K (t + 1)))) (Fin 3) → ℝ :=
        fun _ ↦ Real.pi / (Real.exp (-depthLogCharge L vK (K - (t + 1))) *
          (L * (L ^ m * chamberFlowSide L m T K (t + 1)) : ℕ));
        A ∈ chamberPhotonDomain L (t + 1) (L * (L ^ m * chamberFlowSide L m T K (t + 1)))
          (L ^ (t + 1)) rfl (L ^ m) (Real.exp (-depthLogCharge L vK (K - (t + 1)))) ε α ∧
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
        ∀ u : (Fin 2 ⊕ Fin 2) → ℂ,
          quadraticReading
            (((L * (L ^ m * chamberFlowSide L m T K (t + 1))) : ℝ) ^ (-(3 / 2 : ℝ)) •
              towerConstantMode
              (L * (L ^ m * chamberFlowSide L m T K (t + 1))) (fun _ ↦ Real.pi) u)
            (WeightedEven.val _ 1 (chamberInputDensity ρ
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
              (towerCurlScale L (Fin 3) (t + 1) • A)
              (((L * (L ^ m * chamberFlowSide L m T K (t + 1))) : ℝ) ^ (-(3 / 2 : ℝ)) •
              towerConstantMode
                (L * (L ^ m * chamberFlowSide L m T K (t + 1))) (fun _ ↦ Real.pi) u) := by
  intro κd hκd1 hκd2 ε hε hεbar hα p0
  filter_upwards
    [exists_chargeCeiling_flowPairNative_pi_eq_towerDensity_of_window hρ hρ1 L hL hα0 hα1 bE hbE
      hLfl κd hκd1 hκd2 ε hε hεbar hα p0] with m H
  obtain ⟨ē, hē, H⟩ := H
  exact ⟨ē, hē, fun r T K vK mbar hvK hr hscale h31 hTs hKs hmbar hstop mIn εIn hμ 𝔓 h𝔓 t ht ↦
    H r T K vK mbar hvK hr hscale h31 hTs hKs hmbar hstop t ht.le mIn εIn
      (fun i hi ↦ hμ i (by omega)) 𝔓 h𝔓⟩

end AbelianGauge

/-! ### Axiom guards -/

/-- info:
'AbelianGauge.exists_chargeCeiling_flowPairNative_pi_eq_towerDensity_of_window'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.exists_chargeCeiling_flowPairNative_pi_eq_towerDensity_of_window

/-- info:
'AbelianGauge.exists_chargeCeiling_flowPairNative_pi_eq_towerDensity'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.exists_chargeCeiling_flowPairNative_pi_eq_towerDensity
