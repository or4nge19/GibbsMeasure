/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberFlowPairLevelZeroExternal
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberFlowPairNativeTower
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberLevelOperators

/-!
# The top native density at an external connection as the iterated box density

QED3.tex 31a47c5 thm:term-density, eq:term-iterated-density (l.14140–14148), proof l.14172–14196,
at the external connection of l.14051–14055: the native steps of the pair trajectory at a family
of connections with `(a^{[j+1]})_L = a^{[j]}` (l.14181–14183), iterated by the tower reduction
`exists_chargeCeiling_eq_mul_towerFineDensity_of_levelStep_of_flowSides`.

* `AbelianGauge.exists_chargeCeiling_flowPairNativeOf_stop_eq_mul_tower_of_external`.
* `AbelianGauge.exists_chargeCeiling_flowPairNative_stop_eq_mul_tower_of_external`.

## References

* QED3.tex 31a47c5: l.948–949, l.13377, l.13520, l.13542–13543, l.14051–14055, l.14086–14089,
  l.14140–14148, l.14172–14196.
-/

@[expose] public section

open Finset Filter Topology MeasureTheory ProbabilityTheory ExteriorAlgebra LatticeGauge
  LatticeGauge.Abelian AffineSignedPerm EuclideanSpace

namespace AbelianGauge

open Extraction Polymer CubicalCell Parametrix ChamberDirac Localization SimpleGraph Matrix
  ExteriorAlgebra.WeightedEven

/-- The family twin of `exists_chargeCeiling_flowPairNative_stop_eq_mul_tower_of_external`, said
first: its statement with a sequence `Z` of photon fluctuation families (one per level) in the place
of the torus's own `weakenedBasisFluctuation`, bound after the hypotheses on the scales with the
PREMISE that its member at each level `i < k_*` is a weakened photon fluctuation family at the radii
of the step (polydisc `M^{1/54}`, box `v̂_{K-i}^{p₀}`, charge `e_i`) when the level data are
non-degenerate; the trajectory objects at `Z` (`chamberFlowPairActivityOf`,
`chamberFlowPairProducedOf`, `chamberFlowPairVacuumOf`, `chamberActivityLogarithmOf` at `Z (j +
1)`). The print's lines are those of that statement (QED3.tex 31a47c5; the family:
eq:rgnl-weakened-photon l.11271–11276). Statement and proof are those of the statement that follows
under that substitution, with the family pieces in the place of the native ones (the family twins of
the native steps of levels `≥ 1` and of level zero); the statement that follows is its instance at
the torus's own sequence (`chamberFlowPairActivityOf_weakenedBasisFluctuation`), the premise by
`exists_chargeCeiling_forall_isWeakenedFluctuationFamily_weakenedBasisFluctuation`. NARROWER THAN
THE PRINT: the photon fluctuation family only. -/
theorem exists_chargeCeiling_flowPairNativeOf_stop_eq_mul_tower_of_external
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
      ∀ p0 : ℝ, ∀ᶠ m in atTop, ∃ ē : ℝ, 0 < ē ∧
      ∀ (r T K : ℕ) (vK mbar : ℝ), 1 ≤ vK → 2 ≤ r →
      (∀ v ≥ vK, (1 + 3 * Real.log L / (2 * v)) ^ r < L) → (31 * L + 16 : ℝ) < vK ^ r →
      depthSizeIndex L m r T vK 0 ≤ 0 → stopDepth L m r T vK < K → 0 < mbar →
      Real.exp (-depthLogCharge L vK (K - stopLevel L m r T K vK)) ≤ ē →
      ∀ (Z : ∀ j : ℕ,
          ((Fin 3 → ZMod (L ^ m * chamberFlowSide L m T K j)) × κb ⊕
              NoncentralFace (Fin 3) L (L ^ m * chamberFlowSide L m T K j) → ℝ) →
            ((Fin 3 → ZMod (L * chamberFlowSide L m T K j)) ⊕
              (Fin 3 → ZMod (chamberFlowSide L m T K j)) → ℂ) →
            LatticeLink (Fin 3 → ZMod (L ^ j * (L * (L ^ m * chamberFlowSide L m T K j))))
              (Fin 3) → ℂ),
      (∀ i < stopLevel L m r T K vK, 1 < L ∧ 0 < depthLogCharge L vK (K - i) ∧ i + 1 ≤ K ∧
          m + 2 ≤ T + (K - (i + 1)) →
        IsWeakenedFluctuationFamily L i (L ^ m) (chamberFlowSide L m T K i) bE
          (((L ^ m : ℕ) : ℝ) ^ (1 / 54 : ℝ)) (depthLogCharge L vK (K - i) ^ p0)
          (Real.exp (-depthLogCharge L vK (K - i))) ε α (Z i)) →
      ∀ mIn εIn : ℝ, (∀ i < stopLevel L m r T K vK,
        |(chamberFlowPairProducedOf ρ L m T K vK ε α κd mbar p0 Z mIn i).1| ≤
          Real.exp (-depthLogCharge L vK (K - i)) ^ (3 / 4 - 8 * ε)) →
      ∀ 𝔓 : ∀ i : ℕ, Finset (Fin 3 → ZMod (L * chamberFlowSide L m T K i)) →
          (LatticeLink (Fin 3 → ZMod (L ^ i * (L * (L ^ m * chamberFlowSide L m T K i))))
            (Fin 3) → ℂ) → ℂ,
      (∀ X C, 𝔓 0 X C = 0) →
      ∀ j : ℕ, j + 1 = stopLevel L m r T K vK →
      ∀ (a : ∀ i : ℕ, LatticeLink (Fin 3 → ZMod (L ^ i *
          (L * (L ^ m * chamberFlowSide L m T K i)))) (Fin 3) → ℂ)
        (aF : LatticeLink (Fin 3 → ZMod
          (towerSize L (L * (L ^ m * chamberFlowSide L m T K (j + 1))) (j + 1))) (Fin 3) → ℂ),
      (∀ i, i < j + 1 → ∀ (h : L * L ^ i * (L ^ m * chamberFlowSide L m T K i) =
          L ^ (i + 1) * (L * (L ^ m * chamberFlowSide L m T K (i + 1))))
        (C' : LatticeLink (Fin 3 → ZMod (L * L ^ i *
          (L ^ m * chamberFlowSide L m T K i))) (Fin 3) → ℂ),
        (∀ l, a (i + 1) (LatticeLink.congr (siteCast (ι := Fin 3) h) (Equiv.refl (Fin 3)) l) =
          C' l) →
        C' ∈ differenceDomain (ι := Fin 3) (L * L ^ i)
            (((L : ℝ) ^ (1 / 2 : ℝ) * Real.exp (-depthLogCharge L vK (K - i))) ^ (-1 + 2 * ε))
            (((L : ℝ) ^ (1 / 2 : ℝ) * Real.exp (-depthLogCharge L vK (K - i))) ^ (-1 + 3 * ε)) ∧
          a i = (connectionScale L (L ^ i) (L ^ m * chamberFlowSide L m T K i) (C', 0)).1 ∧
          ∑ X ∈ connectedPolymers (L * chamberFlowSide L m T K (i + 1)),
              𝔓 (i + 1) X (a (i + 1)) =
            ∑ X ∈ connectedPolymers (chamberFlowSide L m T K i),
              chamberExternalStep ρ L (L ^ m) (chamberFlowSide L m T K i) i (depthMass L mbar K)
                (Real.exp (-depthLogCharge L vK (K - i)))
                (fun _ ↦ Real.pi / Real.exp (-depthLogCharge L vK (K - i)))
                (connectedPolymers (L * chamberFlowSide L m T K i)) (𝔓 i) X C') →
      (∀ h : towerSize L (L * (L ^ m * chamberFlowSide L m T K (j + 1))) (j + 1) =
          L ^ 0 * (L * (L ^ m * chamberFlowSide L m T K 0)),
        aF = fun l ↦ a 0 (LatticeLink.congr (siteCast (ι := Fin 3) h) (Equiv.refl (Fin 3)) l)) →
      ∀ A ∈ chamberPhotonDomain L (j + 1) (L * (L ^ m * chamberFlowSide L m T K (j + 1)))
          (L ^ (j + 1)) rfl (L ^ m) (Real.exp (-depthLogCharge L vK (K - (j + 1)))) ε α,
      chamberTerminalDensity ρ ((L : ℝ) ^ (j + 1) * depthMass L mbar K) L (j + 1)
          (L * (L ^ m * chamberFlowSide L m T K (j + 1))) (L ^ (j + 1) * L ^ m) rfl
          (fun x ↦ cubeIndex (L ^ (j + 1) * L ^ m) (L * chamberFlowSide L m T K (j + 1)) x.1)
          (Real.exp (-depthLogCharge L vK (K - (j + 1)))) α
          (fun _ ↦ Real.pi / Real.exp (-depthLogCharge L vK (K - (j + 1))))
          (chamberFlowPairVacuumOf ρ L m T K vK ε α κd mbar p0 Z mIn εIn (j + 1) : ℂ)
          ((chamberFlowPairProducedOf ρ L m T K vK ε α κd mbar p0 Z mIn (j + 1)).1 : ℂ)
          (connectedPolymers (L * chamberFlowSide L m T K (j + 1))) (𝔓 (j + 1))
          (extendFamily _ (chamberFlowPairActivityOf ρ L m T K vK ε α κd mbar p0 Z
            (fun n ↦ (chamberFlowPairProducedOf ρ L m T K vK ε α κd mbar p0 Z mIn n).1)
            (j + 1)).1.1)
          (extendFamily_mem_even_of_mem_chamberActivitySpace
            (chamberRealActivitySpace.val_mem_chamberActivitySpace _)) A (a (j + 1)) =
        (chamberDiracC (n := 2) (ZMod.torusCast
            (towerSize L (L * (L ^ m * chamberFlowSide L m T K (j + 1))) (j + 1))) chamberGamma
            ![6, 6 * √2, 6 * √2, 6] ρ (ρ / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin (2 + 2) → ℝ) i +
              depthMass L mbar K) 1).det /
          (chamberDiracC (n := 2) (ZMod.torusCast
            (towerSize L (L * (L ^ m * chamberFlowSide L m T K (j + 1))) (j + 1))) chamberGamma
            ![6, 6 * √2, 6 * √2, 6] ρ (ρ / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin (2 + 2) → ℝ) i +
              depthMass L mbar K)
            (linkPhaseC (Real.exp (-depthLogCharge L vK K))
              (chamberSeamField
                (towerSize L (L * (L ^ m * chamberFlowSide L m T K (j + 1))) (j + 1))
                (fun _ ↦ Real.pi / Real.exp (-depthLogCharge L vK K))))).det *
        towerFineDensity L chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ bE (j + 1)
          (L * (L ^ m * chamberFlowSide L m T K (j + 1)))
          (fun i ↦ depthLogCharge L vK (K - (j + 1 - 1 - i)) ^ p0) εIn
          (Real.exp (-depthLogCharge L vK K))
          (ρ / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin (2 + 2) → ℝ) i + depthMass L mbar K) mIn
          (aF + chamberSeamField
            (towerSize L (L * (L ^ m * chamberFlowSide L m T K (j + 1))) (j + 1))
            (fun _ ↦ Real.pi / Real.exp (-depthLogCharge L vK K)))
          (((L : ℝ) ^ (j + 1)) ^ (1 / 2 : ℝ) • A) := by
  have hL8 : 4 ^ 8 ≤ L := (four_pow_le_and_le_rpow_of_flowParameter hLfl).1
  have hL1 : 1 < L := by omega
  have hL13 : 13 ≤ L := by omega
  have hL38 : (8 / 3 : ℝ) ≤ (L : ℝ) ^ (3 / 4 : ℝ) := by
    have hL5' : (5 : ℝ) ≤ L := by exact_mod_cast (show 5 ≤ L by omega)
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
  obtain ⟨ē₃, hē₃, H3⟩ := exists_chargeCeiling_eq_mul_towerFineDensity_of_levelStep_of_flowSides
    chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ L hL hL13 hL38 hε hεbar hα0 hα1 bE p0
  have E1 := (exists_chargeCeiling_flowPairNativeOf_succ_eq_setIntegral_of_external hρ
    hρ1 L hL hα0 hα1 bE hbE hLfl κd hκd1 hκd2 ε hε hεbar hα).mono fun _ h ↦ h p0
  have E2 := exists_chargeCeiling_flowPairNativeOf_one_eq_setIntegral_of_external hρ
    hρ1.le L hL hα0 hα1 bE hbE hLfl κd hκd1 hκd2 ε hε hεbar hα p0
  refine ((E1.and E2).and (eventually_ge_atTop 1)).mono fun m hm ↦ ?_
  obtain ⟨⟨⟨ē₁, hē₁, H1⟩, ⟨ē₂, hē₂, H2⟩⟩, hm1⟩ := hm
  refine ⟨min ē₁ (min ē₂ ē₃), lt_min hē₁ (lt_min hē₂ hē₃), fun r T K vK mbar hvK hr hscale h31
    hT hK hmbar hstop Z hZ mIn εIn hμ 𝔓 h𝔓 j hj a aF ha haF A hA ↦ ?_⟩
  have hstop₃ : Real.exp (-depthLogCharge L vK (K - (j + 1))) ≤ ē₃ := by
    rw [hj]
    exact hstop.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hdat := chamberFlowSide_data_of_stopDepth_lt hL13 hL (zero_lt_one.trans_le hvK) hscale h31
    hT hK
  have hout : ∀ i, i < j + 1 → L * L ^ i * (L ^ m * chamberFlowSide L m T K i) =
      L ^ (i + 1) * (L * (L ^ m * chamberFlowSide L m T K (i + 1))) := by
    intro i hi
    have h := hdat.2.2.1 i (by omega)
    rw [chamberFlowSide_eq_mul_succ h.1 h.2]
    ring
  have hNt : towerSize L (L * (L ^ m * chamberFlowSide L m T K (j + 1))) (j + 1) =
      L ^ 0 * (L * (L ^ m * chamberFlowSide L m T K 0)) := by
    have htw := towerSize_eq_pow_mul_chamberFlowSide_of_lt hL hL13 (zero_lt_one.trans_le hvK)
      hscale h31 hT hK (j + 1) hj j (by omega)
    rw [show j + 1 - 1 - j = 0 by omega] at htw
    change L * towerSize L (L * (L ^ m * chamberFlowSide L m T K (j + 1))) j = _
    rw [htw]
    ring
  obtain ⟨aE, haE⟩ : ∃ aE : ∀ N : ℕ, LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℂ, ∀ N,
      aE N = if h : N = L ^ 0 * (L * (L ^ m * chamberFlowSide L m T K 0)) then
        fun l ↦ a 0 (LatticeLink.congr (siteCast (ι := Fin 3) h) (Equiv.refl (Fin 3)) l)
      else 0 :=
    ⟨_, fun _ ↦ rfl⟩
  have haE0 : aE (L ^ 0 * (L * (L ^ m * chamberFlowSide L m T K 0))) = a 0 := by
    rw [haE, dite_eq_left rfl]
    exact funext fun l ↦ congrArg (a 0) (linkCongr_siteCast_rfl l)
  have haEt : aE (towerSize L (L * (L ^ m * chamberFlowSide L m T K (j + 1))) (j + 1)) = aF := by
    rw [haE, dite_eq_left hNt]
    exact (haF hNt).symm
  have hnorm := inv_mul_berezin_chamberLevelZeroDensity_eq_fineWeight_of_external_zero ρ
    (depthMass L mbar K) hρ.le (depthMass_pos hL1 hmbar K)
    (towerSize L (L * (L ^ m * chamberFlowSide L m T K (j + 1))) (j + 1))
    (Real.exp (-depthLogCharge L vK K)) (fun _ ↦ Real.pi / Real.exp (-depthLogCharge L vK K))
    εIn mIn (connectedPolymers (L * chamberFlowSide L m T K 0))
    (aE (towerSize L (L * (L ^ m * chamberFlowSide L m T K (j + 1))) (j + 1)))
  have hmain := H3 m r T K vK hm1 (zero_lt_one.trans_le hvK) hscale h31 hT hK j hj hstop₃
    (fun i B ↦ chamberTerminalDensity ρ ((L : ℝ) ^ (i + 1) * depthMass L mbar K) L (i + 1)
      (L * (L ^ m * chamberFlowSide L m T K (i + 1))) (L ^ (i + 1) * L ^ m) rfl
      (fun x ↦ cubeIndex (L ^ (i + 1) * L ^ m) (L * chamberFlowSide L m T K (i + 1)) x.1)
      (Real.exp (-depthLogCharge L vK (K - (i + 1)))) α
      (fun _ ↦ Real.pi / Real.exp (-depthLogCharge L vK (K - (i + 1))))
      (chamberFlowPairVacuumOf ρ L m T K vK ε α κd mbar p0 Z mIn εIn (i + 1) : ℂ)
      ((chamberFlowPairProducedOf ρ L m T K vK ε α κd mbar p0 Z mIn (i + 1)).1 : ℂ)
      (connectedPolymers (L * chamberFlowSide L m T K (i + 1))) (𝔓 (i + 1))
      (extendFamily _ (chamberFlowPairActivityOf ρ L m T K vK ε α κd mbar p0 Z
        (fun n ↦ (chamberFlowPairProducedOf ρ L m T K vK ε α κd mbar p0 Z mIn n).1)
        (i + 1)).1.1)
      (extendFamily_mem_even_of_mem_chamberActivitySpace
        (chamberRealActivitySpace.val_mem_chamberActivitySpace _)) B (a (i + 1)))
    (fun N _ Y ↦ berezin (Pi.basisFun ℂ ((ChamberSite N × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2))
      (WeightedEven.val _ 1 (chamberLevelZeroDensity ρ (depthMass L mbar K) N
        (Real.exp (-depthLogCharge L vK K))
        (fun _ ↦ Real.pi / Real.exp (-depthLogCharge L vK K)) (εIn : ℂ) (mIn : ℂ)
        (connectedPolymers (L * chamberFlowSide L m T K 0)) (fun _ _ ↦ 0) Y (aE N))))
    _ εIn (Real.exp (-depthLogCharge L vK K))
    (ρ / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin (2 + 2) → ℝ) i + depthMass L mbar K) mIn
    (aF + chamberSeamField (towerSize L (L * (L ^ m * chamberFlowSide L m T K (j + 1))) (j + 1))
      (fun _ ↦ Real.pi / Real.exp (-depthLogCharge L vK K)))
    hnorm.1
    (fun i hi S _ hS hS' B hB ↦ by
      obtain ⟨hC', hC₁, h𝔓C⟩ := ha (i + 1) (by omega) (hout (i + 1) (by omega))
        (fun l ↦ a (i + 1 + 1) (LatticeLink.congr (siteCast (hout (i + 1) (by omega)))
          (Equiv.refl (Fin 3)) l)) fun _ ↦ rfl
      exact H1 r T K vK mbar hvK hr hscale h31 hT hK hmbar (hstop.trans (min_le_left _ _))
        Z hZ mIn εIn hμ 𝔓 i (by omega) S hS hS' B hB (a (i + 1 + 1))
        (fun l ↦ a (i + 1 + 1) (LatticeLink.congr (siteCast (hout (i + 1) (by omega)))
          (Equiv.refl (Fin 3)) l)) (fun _ ↦ rfl) hC' (a (i + 1)) hC₁ h𝔓C)
    (fun S _ hS hS' hT' B hB ↦ by
      obtain ⟨hC', hC₀, h𝔓C⟩ := ha 0 (Nat.succ_pos j) (hout 0 (Nat.succ_pos j))
        (fun l ↦ a (0 + 1) (LatticeLink.congr (siteCast (hout 0 (Nat.succ_pos j)))
          (Equiv.refl (Fin 3)) l)) fun _ ↦ rfl
      rw [← haE0] at hC₀
      exact H2 r T K vK mbar hvK hr hscale h31 hT hK hmbar
        (hstop.trans ((min_le_right _ _).trans (min_le_left _ _))) Z hZ mIn εIn hμ 𝔓 h𝔓 S hS hS' hT'
        B hB (a (0 + 1))
        (fun l ↦ a (0 + 1) (LatticeLink.congr (siteCast (hout 0 (Nat.succ_pos j)))
          (Equiv.refl (Fin 3)) l)) (fun _ ↦ rfl) hC' _ hC₀ h𝔓C)
    (fun B ↦ (hnorm.2 B).trans (by rw [haEt]))
    A hA
  exact hmain

/-- REDUCTION on the external-sum identity at every level (named first: for every `i < k_*`,
`∑_{X ∈ 𝒫_{i+1}} 𝔓_{i+1}(X, a_{i+1})` equals the sum over the polymers of `K'_i` of
`chamberExternalStep 𝔓_i` at `𝒞'_i`, the transport of `a_{i+1}` to the output torus of the step
`i`; the print's `𝔓_i` follow eq:rgnl-external-scalar-map (l.13542–13543) from `𝔓_0 = 0`
(l.13520), i.e. they are `Extraction.accumulatedDeterminant` at the level family of the flow, for
which the identity is `sum_accumulatedDeterminant_flow_succ_eq_sum_chamberExternalStep`; this
statement is not applied at that family here). WEAKER THAN THE PRINT, said next: the masses and
vacua are the produced ones from `(m_in, ε_in^v)`, with the window `|m_i| ≤ e_i^{3/4-8ε}` below
the stop a PREMISE; the trajectory is that of `chamberFlowPairActivity` (truncated step maps); the
fine weight is the carrier's `fineWeight`, normalised at the periodic free operator, so the
identity carries the constant `c = det 𝒟_M[1] / det 𝒟_M[e^{i e_0 A_χ}]` (the print's `w_N`
divides by the antiperiodic free determinant, l.948–949, l.14086–14089); the continuity clause is
not stated; the frame: `p₀` fixed before the threshold on `m`, a ceiling `ē` asked of `e_{k_*}`,
the hypotheses of prop:rgfl-scales, the stop level written `j + 1 = k_*`; `ē` is chosen before the
family `𝔓_i` and the external connections. THE EXTERNAL CONNECTION: the print's is one fine field
`a` with `a^{[j]}(b) = L^{j/2} a(L^j b)` and `a^{[j]} ∈ 𝔛_j` for `j ≤ k` (l.14051–14055), used
through `(a^{[j+1]})_L = a^{[j]}` (l.14181–14183); here it is every family `a_i` of connections on
the native tori of the levels `i ≤ k_*` with, for `i < k_*`, the transport `𝒞'_i` of `a_{i+1}` in
`𝔛_{i+1}` (at the charge `L^{1/2} e_i`) and `a_i = (𝒞'_i)_L` as hypotheses, and the fine field
`a_F` the reading of `a_0` on the top torus of the tower (for the equation of the two sides); the
relation of `a_F` with the print's sampling `a^{[j]}(b) = L^{j/2} a(L^j b)` is not stated.
GENERALISATION of `exists_chargeCeiling_chamberTerminalDensity_flowPairNative_stop_eq_mul_tower`:
`𝒞_* = a_{k_*}` in place of the zero external connection.

**The top native density at an external connection is `c` times the iterated box density of the
fine weight at the external field** (QED3.tex 31a47c5 thm:term-density, eq:term-iterated-density
l.14140–14148 at `𝒞_* = a_{k_*}`, proof l.14172–14196): at the stop `j + 1 = k_*`, for every
`A ∈ Dom_{k_*}` on `L (L^m K'_{k_*})`, the native density of level `k_*` (reference mass
`L^{k_*} m̄_K`, charge `e_{k_*}`, character `π/e_{k_*}`, the produced vacuum and mass of level
`k_*`, the family `𝔓_{k_*}` and the pair activity `𝓔_{k_*}`) at `(A, a_{k_*})` equals `c` times
the carrier's tower fine density with the radii `v̂_{K-(k_*-1-i)}^{p₀}`, the vacuum `ε_in^v`, the
charge `e_0`, the mass `M_f = ρ/2 Σ_i w_i + m̄_K`, the mass `m_in` and the external field
`a_F + A_χ`, at `(L^{k_*})^{1/2} A`. Proof:
`exists_chargeCeiling_eq_mul_towerFineDensity_of_levelStep_of_flowSides` with `F i` the native
density of level `i + 1` at `a_{i+1}` (steps:
`exists_chargeCeiling_flowPairNative_succ_eq_setIntegral_of_external`), `G` the Berezin integral
of the level-zero density at `a_0` read on every torus equal to the level-zero side (step:
`exists_chargeCeiling_flowPairNative_one_eq_setIntegral_of_external`), and the normaliser
`inv_mul_berezin_chamberLevelZeroDensity_eq_fineWeight_of_external_zero` at `a_F`. HYPOTHESES ON
`L`: odd, and the print's condition `c_fl L^{-3/8+6/200} ≤ 1/16` (l.13377) alone
(`four_pow_le_and_le_rpow_of_flowParameter`).
Lean proof: the instance of the family twin above at the torus's own sequence of photon
families, its premise by
`exists_chargeCeiling_forall_isWeakenedFluctuationFamily_weakenedBasisFluctuation`. -/
theorem exists_chargeCeiling_flowPairNative_stop_eq_mul_tower_of_external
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
      (∀ X C, 𝔓 0 X C = 0) →
      ∀ j : ℕ, j + 1 = stopLevel L m r T K vK →
      ∀ (a : ∀ i : ℕ, LatticeLink (Fin 3 → ZMod (L ^ i *
          (L * (L ^ m * chamberFlowSide L m T K i)))) (Fin 3) → ℂ)
        (aF : LatticeLink (Fin 3 → ZMod
          (towerSize L (L * (L ^ m * chamberFlowSide L m T K (j + 1))) (j + 1))) (Fin 3) → ℂ),
      (∀ i, i < j + 1 → ∀ (h : L * L ^ i * (L ^ m * chamberFlowSide L m T K i) =
          L ^ (i + 1) * (L * (L ^ m * chamberFlowSide L m T K (i + 1))))
        (C' : LatticeLink (Fin 3 → ZMod (L * L ^ i *
          (L ^ m * chamberFlowSide L m T K i))) (Fin 3) → ℂ),
        (∀ l, a (i + 1) (LatticeLink.congr (siteCast (ι := Fin 3) h) (Equiv.refl (Fin 3)) l) =
          C' l) →
        C' ∈ differenceDomain (ι := Fin 3) (L * L ^ i)
            (((L : ℝ) ^ (1 / 2 : ℝ) * Real.exp (-depthLogCharge L vK (K - i))) ^ (-1 + 2 * ε))
            (((L : ℝ) ^ (1 / 2 : ℝ) * Real.exp (-depthLogCharge L vK (K - i))) ^ (-1 + 3 * ε)) ∧
          a i = (connectionScale L (L ^ i) (L ^ m * chamberFlowSide L m T K i) (C', 0)).1 ∧
          ∑ X ∈ connectedPolymers (L * chamberFlowSide L m T K (i + 1)),
              𝔓 (i + 1) X (a (i + 1)) =
            ∑ X ∈ connectedPolymers (chamberFlowSide L m T K i),
              chamberExternalStep ρ L (L ^ m) (chamberFlowSide L m T K i) i (depthMass L mbar K)
                (Real.exp (-depthLogCharge L vK (K - i)))
                (fun _ ↦ Real.pi / Real.exp (-depthLogCharge L vK (K - i)))
                (connectedPolymers (L * chamberFlowSide L m T K i)) (𝔓 i) X C') →
      (∀ h : towerSize L (L * (L ^ m * chamberFlowSide L m T K (j + 1))) (j + 1) =
          L ^ 0 * (L * (L ^ m * chamberFlowSide L m T K 0)),
        aF = fun l ↦ a 0 (LatticeLink.congr (siteCast (ι := Fin 3) h) (Equiv.refl (Fin 3)) l)) →
      ∀ A ∈ chamberPhotonDomain L (j + 1) (L * (L ^ m * chamberFlowSide L m T K (j + 1)))
          (L ^ (j + 1)) rfl (L ^ m) (Real.exp (-depthLogCharge L vK (K - (j + 1)))) ε α,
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
            (chamberRealActivitySpace.val_mem_chamberActivitySpace _)) A (a (j + 1)) =
        (chamberDiracC (n := 2) (ZMod.torusCast
            (towerSize L (L * (L ^ m * chamberFlowSide L m T K (j + 1))) (j + 1))) chamberGamma
            ![6, 6 * √2, 6 * √2, 6] ρ (ρ / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin (2 + 2) → ℝ) i +
              depthMass L mbar K) 1).det /
          (chamberDiracC (n := 2) (ZMod.torusCast
            (towerSize L (L * (L ^ m * chamberFlowSide L m T K (j + 1))) (j + 1))) chamberGamma
            ![6, 6 * √2, 6 * √2, 6] ρ (ρ / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin (2 + 2) → ℝ) i +
              depthMass L mbar K)
            (linkPhaseC (Real.exp (-depthLogCharge L vK K))
              (chamberSeamField
                (towerSize L (L * (L ^ m * chamberFlowSide L m T K (j + 1))) (j + 1))
                (fun _ ↦ Real.pi / Real.exp (-depthLogCharge L vK K))))).det *
        towerFineDensity L chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ bE (j + 1)
          (L * (L ^ m * chamberFlowSide L m T K (j + 1)))
          (fun i ↦ depthLogCharge L vK (K - (j + 1 - 1 - i)) ^ p0) εIn
          (Real.exp (-depthLogCharge L vK K))
          (ρ / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin (2 + 2) → ℝ) i + depthMass L mbar K) mIn
          (aF + chamberSeamField
            (towerSize L (L * (L ^ m * chamberFlowSide L m T K (j + 1))) (j + 1))
            (fun _ ↦ Real.pi / Real.exp (-depthLogCharge L vK K)))
          (((L : ℝ) ^ (j + 1)) ^ (1 / 2 : ℝ) • A) := by
  have hL8 : 4 ^ 8 ≤ L := (four_pow_le_and_le_rpow_of_flowParameter hLfl).1
  have hL1 : 1 < L := lt_of_lt_of_le (by norm_num) hL8
  intro κd hκd1 hκd2 ε hε hεbar hα p0
  filter_upwards
    [exists_chargeCeiling_flowPairNativeOf_stop_eq_mul_tower_of_external
      hρ hρ1 L hL hα0 hα1 bE hbE hLfl κd hκd1 hκd2 ε hε hεbar hα p0,
    exists_chargeCeiling_forall_isWeakenedFluctuationFamily_weakenedBasisFluctuation hL
      (le_trans (by norm_num) hL8) hα0 hα1 bE hε] with m HF HZ
  refine HF.elim fun ē₁ H1 ↦ (HZ p0).elim fun ē₂ H2 ↦ ⟨min ē₁ ē₂, lt_min H1.1 H2.1,
    fun r T K vK mbar hvK hr hscale h31 hT hK hmbar hstop mIn εIn hμ 𝔓 h𝔓 j hj ↦ ?_⟩
  have key := H1.2 r T K vK mbar hvK hr hscale h31 hT hK hmbar (hstop.trans (min_le_left _ _))
    (fun i ↦ weakenedBasisFluctuation (L ^ i) L (L ^ m) (L * chamberFlowSide L m T K i) (L ^ m)
      (chamberFlowSide L m T K i) i bE)
    (fun i hi hdat ↦ H2.2 T K vK i ((exp_neg_depthLogCharge_le_of_le_stopLevel hL1.le hi.le).trans
      (hstop.trans (min_le_right _ _))) hdat.2.1.le)
    mIn εIn (fun i hi ↦ by rw [chamberFlowPairProducedOf_weakenedBasisFluctuation]; exact hμ i hi)
    𝔓 h𝔓 j hj
  simp only [chamberFlowPairProducedOf_weakenedBasisFluctuation,
    chamberFlowPairVacuumOf_weakenedBasisFluctuation,
    chamberFlowPairActivityOf_weakenedBasisFluctuation] at key
  exact key

/-- info:
'AbelianGauge.exists_chargeCeiling_flowPairNativeOf_stop_eq_mul_tower_of_external'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.exists_chargeCeiling_flowPairNativeOf_stop_eq_mul_tower_of_external

/-- info:
'AbelianGauge.exists_chargeCeiling_flowPairNative_stop_eq_mul_tower_of_external'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.exists_chargeCeiling_flowPairNative_stop_eq_mul_tower_of_external


end AbelianGauge
