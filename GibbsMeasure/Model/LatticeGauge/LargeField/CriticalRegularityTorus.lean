/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.LocalCubeTowerCritical
public import GibbsMeasure.Model.LatticeGauge.LargeField.CriticalRegularityStencil
public import GibbsMeasure.Model.LatticeGauge.LargeField.TowerFlatVariationalHRemainder
public import GibbsMeasure.Model.LatticeGauge.LargeField.TowerFlatVariationalHHermitian
public import GibbsMeasure.Model.LatticeGauge.LargeField.AverageLift
public import GibbsMeasure.Model.LatticeGauge.LargeField.MinimalOrbit

/-!
# Critical regularity on the full torus from the local chart equations

The harmonic lift uses a source coefficient fixed before choosing the collar. Only
the quadratic remainder and the smallness threshold depend on the enlarged local cap.
-/

@[expose] public section

open Finset Matrix

namespace LatticeGauge.LargeField

open Multiscale
open scoped Matrix.Norms.L2Operator

variable {ι n : Type*} [Fintype ι] [LinearOrder ι] [Nonempty ι] [Fintype n] [DecidableEq n]
  {L : ℕ} [NeZero L]

local notation "Mat" => Matrix n n ℂ

attribute [local instance] Multiscale.instDecidableEqLevelBondRows

variable {N₀ : ℕ} {ϱ₀ D F a : ℝ}
  (hchart : ∀ {N K : ℕ} [NeZero N] {ϱ ε : ℝ}
      {Ξ : ℕ → Finset (ι → ZMod (towerSize L N K))},
      N₀ ≤ N → ϱ₀ ≤ ϱ → 1 ≤ K → IsDomainSequence L N K 1 ϱ Ξ → Ξ 0 = univ →
      0 < ε → ε ≤ a → ∀ E : LevelField ι n L N K,
      IsCriticalConfiguration (fun (W : LevelField ι n L N K) l ↦ (W l : Matrix n n ℂ))
        (domainWilsonAction (Set.univ : Set (ι → ZMod (towerSize L N K)))) (mixedData Ξ)
        ((domainRegularSet (Pi.single · 1)
          (plaquetteDivergence (A := Matrix n n ℂ) (Pi.single · 1) 1) L
          (fun _ ↦ ε) (fun _ ↦ ε) Ξ K Set.univ).preimage toUnitaryLevelField)
        (mixedData Ξ E) E →
      (∀ i b, ‖(mixedData Ξ E i b : Matrix n n ℂ) - 1‖ ≤ ε) →
      ∃ (o : List ι) (Z : ScaledSup (layerCurlScaling (Matrix n n ℂ) L K N Ξ))
        (f : LatticeLink (ι → ZMod (towerSize L N K)) ι → Matrix n n ℂ)
        (v : (ι → ZMod (towerSize L N K)) → unitary (Matrix n n ℂ))
        (Y₀ : LatticeLink (ι → ZMod (towerSize L N K)) ι → selfAdjoint (Matrix n n ℂ)),
      let Y := ScaledSup.toFun Z
      let S := BondOn (univ : Finset (ι → ZMod (towerSize L N K))) Unit
      let e' := fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K))
      let U' := (1 : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary (Matrix n n ℂ))
      let Q := (levelLineSumMatrix univ o L K Ξ
        (1 : LatticeLink (ι → ZMod (towerSize L N K)) ι →
          unitary (EuclideanSpace ℂ Unit →L[ℂ] EuclideanSpace ℂ Unit))).submatrix id
            (Subtype.val : S → _)
      (∀ φ : Matrix n n ℂ →ₗ[ℂ] ℂ, flatLandauCodiff Unit o L K Ξ *ᵥ
        (fun b : S ↦ φ (Y ⟨b.1.1.1, b.1.1.2⟩)) = 0) ∧
      (∀ δ, Q *ᵥ δ = 0 → ∑ b : S, star (δ b) •
        (curlAdjointCurl e' U' 1 Y ⟨b.1.1.1, b.1.1.2⟩ + f ⟨b.1.1.1, b.1.1.2⟩) = 0) ∧
      (∀ l, ‖f l‖ ≤ F * ε ^ 2 * (layerScale L K Ξ l.site ^ 3)⁻¹) ∧
      let w := fderiv ℂ (fun Z : ScaledSup (layerCurlScaling (Matrix n n ℂ) L K N Ξ) ↦
        structureNewCoordC contourFamily U' (retainedBonds L N K Ξ) (ScaledSup.toFun Z)) 0 Z
      o.Nodup ∧ (∀ μ, μ ∈ o) ∧ ‖Z‖ ≤ D * ε ∧
      w = correctedDatum contourFamily 1 Ξ
        (fun i b ↦ Matrix.specialUnitaryGroup.toUnitary (mixedData Ξ E i b)) ∧
      (fun l ↦ (Y₀ l : Matrix n n ℂ)) =
        ScaledSup.toFun (Z - towerFlatVariationalH (Matrix n n ℂ) L K N Ξ o
          (towerFlatLinearizingMap (Matrix n n ℂ) L K N Ξ o Z)) ∧
      gaugeTransform LatticeLink.site (LatticeLink.target e') v (toUnitaryLevelField E) =
        twistField 1 Y₀)

include hchart

/-- Given the local chart equations, choose uniform constants and split the actual
gauge representative at every observation into a harmonic field and a quadratic error. -/
theorem exists_decomposed_localFlatRepresentatives_of_isCriticalConfiguration
    (hL : 2 ≤ L) (ha : 0 < a) :
    ∃ B a₅ C ϱ₁ : ℝ, ∃ N₁ : ℕ, 1 ≤ B ∧ 4 * Fintype.card ι ≤ B ∧ 0 < a₅ ∧ 0 ≤ C ∧
      16 * (C * a₅) ≤ 1 ∧ 20 * Fintype.card ι * a₅ ≤ 1 ∧ 5 * a₅ ≤ 1 ∧ 8 * (L : ℝ) ≤ ϱ₁ ∧
    ∀ {N K M k : ℕ} [NeZero N] {ϱ ε₀ ε₁ : ℝ}
      {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))},
      N₁ ≤ N → ϱ₁ ≤ ϱ → IsDomainSequence L N K M ϱ Ω → Ω 0 = univ →
      1 ≤ K → k ≤ K → 0 < ε₀ → 0 ≤ ε₁ → ε₁ ≤ ε₀ → ε₀ ≤ a₅ →
      let Δ := truncatedDomains Ω k
      ∀ (Φ : MixedField ι n L N K Δ) (U : LevelField ι n L N K),
      MixedCurvatureSmall Δ ε₁ Φ →
      IsCriticalConfiguration (fun (W : LevelField ι n L N K) l ↦ (W l : Matrix n n ℂ))
        (domainWilsonAction (Ω 0 : Set (ι → ZMod (towerSize L N K)))) (mixedData Δ)
        ((domainRegularSet (Pi.single · 1)
          (plaquetteDivergence (A := Matrix n n ℂ) (Pi.single · 1) 1) L
          (fun _ ↦ ε₀) (fun _ ↦ ε₀) Ω k
          (Ω 0 : Set (ι → ZMod (towerSize L N K)))).preimage toUnitaryLevelField) Φ U →
      ∀ x : ι → ZMod (towerSize L N K),
      ∃ (u : (ι → ZMod (towerSize L N K)) → unitary Mat)
        (YH YR : (LatticeLink (ι → ZMod (towerSize L N K)) ι) → selfAdjoint Mat),
      (∀ l : LatticeLink (ι → ZMod (towerSize L N K)) ι, torusDist x l.site ≤ 2 →
        gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u
            (toUnitaryLevelField U) l =
          twistField 1 (YH + YR) l) ∧
      ∀ l : LatticeLink (ι → ZMod (towerSize L N K)) ι, torusDist x l.site ≤ 2 →
        ∀ σ : ℝ, (layerScale L K Δ l.site)⁻¹ ≤ L * σ →
        let H := fun l ↦ (YH l : Mat)
        let R := fun l ↦ (YR l : Mat)
        let W := (1 : (LatticeLink (ι → ZMod (towerSize L N K)) ι) → unitary Mat)
        let t := max (B * ε₁) (ε₀ / 2) / 4
        ‖H l‖ ≤ t * σ ∧ ‖R l‖ ≤ C * ε₀ ^ 2 * σ ∧
        (∀ ν, ‖covariantGrad (Pi.single · 1) 1 W H ν l‖ ≤ t * σ ^ 2 ∧
          ‖covariantGrad (Pi.single · 1) 1 W R ν l‖ ≤ C * ε₀ ^ 2 * σ ^ 2) ∧
        ‖curlAdjointCurl (Pi.single · 1) W 1 H l‖ ≤ t * σ ^ 3 ∧
        ‖curlAdjointCurl (Pi.single · 1) W 1 R l‖ ≤ C * ε₀ ^ 2 * σ ^ 3 := by
  obtain ⟨_, -, B, hB, hB4, hlocal⟩ :=
    exists_localTorusUnitExtension_of_isCriticalConfiguration (ι := ι) n L hL
  obtain ⟨a₁, ha₁, C, hC, ϱR, hrem⟩ :=
    exists_norm_sub_towerFlatVariationalH_le_of_source_stencil ι Mat L hL D F
  obtain ⟨r, hr₀, M₀, hM, η, hη, ϱ₂, hreal⟩ :=
    isLayeredChart_structureNewCoordC (ι := ι) Mat L hL
  let aR := min a₁ (min (r / 8) (1 / (4 * (24 * M₀ / r ^ 2) * η + 1)))
  have haR : 0 < aR := by unfold aR; positivity
  let s := max ϱ₀ (max ϱR ϱ₂)
  obtain ⟨N', ϱ', g, hg, δ, hδ, hl⟩ := hlocal 0 s
  let Cq := C * g ^ 2
  have hCq : 0 ≤ Cq := by unfold Cq; positivity
  obtain ⟨a₅, h₅, hs⟩ := exists_pos_mul_lt
    (by positivity : 0 < min 1 (min δ (min a aR)))
    (max (16 * Cq) (max (20 * (Fintype.card ι : ℝ)) (max 5 (max 1 (max g (D * g))))))
  simp only [max_mul_of_nonneg _ _ h₅.le, max_lt_iff] at hs
  obtain ⟨hq, hd, h5, hd', ha', hR⟩ := hs
  rw [mul_assoc] at hq hR
  rw [one_mul] at hd'
  refine ⟨B, a₅, Cq, max (8 * L : ℝ) ϱ', max N₀ (max N'
    (2 * (coarsePlaquetteRadius ι L + 1))), hB, hB4, h₅, hCq,
    hq.le.trans (min_le_left _ _), hd.le.trans (min_le_left _ _),
    h5.le.trans (min_le_left _ _), le_max_left _ _, ?_⟩
  intro N K M k _ ϱ ε₀ ε₁ Ω hN hϱ hΩ h0 hK hk hε₀ h₁ hle hε Δ Φ U hΦ hU x
  obtain ⟨hN₀, hN', hNr⟩ := (show N₀ ≤ N ∧ N' ≤ N ∧
      2 * (coarsePlaquetteRadius ι L + 1) ≤ N from by simpa only [max_le_iff] using hN)
  obtain ⟨Ξ, u, E, hΞ, hΞ₀, hscale, he, hcrit, hm, -, hh⟩ :=
    hl hN' (max_le_iff.mp hϱ).2 hΩ h0 hK hk hε₀ h₁ hle
      (hε.trans (hd'.le.trans (min_le_of_right_le (min_le_left _ _)))) Φ U hΦ hU x
  have hgε := mul_le_mul_of_nonneg_left hε hg.le
  obtain ⟨o, Z, f, v, Y₀, hr, hc, hf, ho, ho', hZ, hw', hy, ht⟩ :=
    hchart hN₀ (le_max_left ϱ₀ (max ϱR ϱ₂)) hK hΞ hΞ₀ (mul_pos hg hε₀)
      (hgε.trans (ha'.le.trans (min_le_of_right_le (min_le_of_right_le
        (min_le_left _ _))))) E hcrit hm
  let w := correctedDatum contourFamily 1 Ξ
    (fun i b ↦ Matrix.specialUnitaryGroup.toUnitary (mixedData Ξ E i b))
  have hD := nonneg_of_mul_nonneg_left ((norm_nonneg Z).trans hZ) (mul_pos hg hε₀)
  have hsZ : ‖Z‖ < aR := (hZ.trans (mul_le_mul_of_nonneg_left hgε hD)).trans_lt
    (hR.trans_le (min_le_of_right_le (min_le_of_right_le (min_le_right _ _))))
  have hsize := hNr.trans (Nat.le_mul_of_pos_left N (NeZero.pos L))
  have hR' := hrem (le_max_of_le_right (le_max_left ϱR ϱ₂)) hΞ hΞ₀
    hsize o ho ho' Z f (g * ε₀) hZ (lt_min_iff.mp hsZ).1 hr hc hf
  obtain ⟨hQ, hQr⟩ := hreal s (le_max_of_le_right (le_max_right ϱR ϱ₂))
    N K 1 Ξ hΞ hsize o ho ho'
  have hsa := hQr.isSelfAdjoint_fderiv_of_isSelfAdjoint_sub hQ (lt_min_iff.mp hsZ).2
    (show IsSelfAdjoint (ScaledSup.toFun (Z - towerFlatVariationalH Mat L K N Ξ o
      (towerFlatLinearizingMap Mat L K N Ξ o Z))) from by
      rw [← hy]
      exact funext fun l ↦ (Y₀ l).property)
  rw [hw'] at hsa
  have hstar (i b) : star (w i b) = w i b := congrFun (congrFun hsa.star_eq i) b
  let YH := fun l ↦ (⟨_, star_towerFlatVariationalH_apply_of_star_eq hΞ o w hstar l⟩ :
    selfAdjoint Mat)
  let YR := Y₀ - YH
  refine ⟨v * (Matrix.specialUnitaryGroup.toUnitary ∘ u), YH, YR, ?_, ?_⟩
  · intro l h
    have hy' : YH + YR = Y₀ := by unfold YR; abel
    rw [gaugeTransform_mul, hy', ← ht, ← toUnitaryLevelField_gaugeTransform,
      gaugeTransform_apply _ _ v, gaugeTransform_apply _ _ v]
    have heq : toUnitaryLevelField E l = toUnitaryLevelField
        (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u U) l :=
      congrArg Matrix.specialUnitaryGroup.toUnitary (he l h)
    rw [heq]
  intro l h σ hs
  have hσ : (layerScale L K Ξ l.site)⁻¹ ≤ L * σ := by
    unfold layerScale at hs ⊢
    rwa [hscale _ h]
  have hH' := hh o ho ho' l h σ hs
  have hR'' := hR' l σ hσ
  simp only [hw', ← hy, mul_pow g ε₀, ← mul_assoc C] at hR''
  exact ⟨hH'.1, hR''.1, fun ν ↦ ⟨hH'.2.1 ν, hR''.2.1 ν⟩, hH'.2.2, hR''.2.2⟩

/-- One step and its iteration on the whole torus, assuming the local chart equations.
The zero-depth tower needs only its finest datum. -/
theorem exists_torus_domainRegularSet_max_and_tight
    (hL : 2 ≤ L) (ha : 0 < a) :
    ∃ B a₅ ϱ₁ : ℝ, ∃ N₁ : ℕ, 1 ≤ B ∧ 4 * Fintype.card ι ≤ B ∧ 0 < a₅ ∧
    ∀ {N K M k : ℕ} [NeZero N] {ϱ ε₀ ε₁ : ℝ}
      {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))},
      N₁ ≤ N → ϱ₁ ≤ ϱ → IsDomainSequence L N K M ϱ Ω → Ω 0 = univ →
      k ≤ K → 0 < ε₁ → ε₀ ≤ a₅ →
      let Δ := truncatedDomains Ω k
      ∀ (Φ : MixedField ι n L N K Δ) (U : LevelField ι n L N K),
      MixedCurvatureSmall Δ ε₁ Φ →
      IsCriticalConfiguration (fun (W : LevelField ι n L N K) l ↦ (W l : Matrix n n ℂ))
        (domainWilsonAction (Ω 0 : Set (ι → ZMod (towerSize L N K)))) (mixedData Δ)
        ((domainRegularSet (Pi.single · 1)
          (plaquetteDivergence (A := Matrix n n ℂ) (Pi.single · 1) 1) L
          (fun _ ↦ ε₀) (fun _ ↦ ε₀) Δ k
          (Ω 0 : Set (ι → ZMod (towerSize L N K)))).preimage toUnitaryLevelField) Φ U →
      U ∈ (domainRegularSet (Pi.single · 1)
        (plaquetteDivergence (A := Matrix n n ℂ) (Pi.single · 1) 1) L
        (fun _ ↦ max (B * ε₁) (ε₀ / 2)) (fun _ ↦ max (B * ε₁) (ε₀ / 2)) Δ k
        (Ω 0 : Set (ι → ZMod (towerSize L N K)))).preimage toUnitaryLevelField ∧
      U ∈ (domainRegularSet (Pi.single · 1)
        (plaquetteDivergence (A := Matrix n n ℂ) (Pi.single · 1) 1) L
        (fun _ ↦ B * ε₁) (fun _ ↦ B * ε₁) Δ k
        (Ω 0 : Set (ι → ZMod (towerSize L N K)))).preimage toUnitaryLevelField := by
  obtain ⟨B, a₅, C, ϱ₁, N₁, hB, hB4, h₅, hC, hq, hd, h5, h8, h⟩ :=
    exists_decomposed_localFlatRepresentatives_of_isCriticalConfiguration hchart hL ha
  refine ⟨B, a₅, ϱ₁, N₁, hB, hB4, h₅, ?_⟩
  intro N K M k _ ϱ ε₀ ε₁ Ω hN hϱ hΩ h0 hk h₁ hε Δ Φ U hΦ hU
  simp only [Δ, domainRegularSet_truncatedDomains_self] at hU ⊢
  have hb : 0 < B * ε₁ := mul_pos (lt_of_lt_of_le zero_lt_one hB) h₁
  rcases Nat.eq_zero_or_pos K with hK | hK
  · have hk₀ := Nat.eq_zero_of_le_zero (hk.trans_eq hK)
    subst k
    obtain ⟨V, hV, he⟩ := exists_mem_preimage_domainRegularSet_zero (Ω := Ω)
      (S := plaquetteDivergence (A := Matrix n n ℂ) (Pi.single · 1) 1)
      (fun W l δ hδ hW ↦ (norm_plaquetteDivergence_le_of_meets _ hδ W l hW).trans (by
        have := mul_nonneg (Nat.cast_nonneg (α := ℝ) (Fintype.card ι)) hδ
        linarith)) (Ω 0 : Set (ι → ZMod (towerSize L N K))) h₁ hB hB4 Φ hΦ
    have hl (x) : layer K Δ x = 0 := Nat.eq_zero_of_le_zero ((layer_le _ _ _).trans_eq hK)
    have hΔ : Δ 0 = univ := (truncatedDomains_of_le (Nat.zero_le _)).trans h0
    have heq : U = V := funext fun l ↦
      apply_eq_of_mixedData_eq_of_layer_eq_zero (hU.2.1.trans he.symm)
        (show l.site ∈ Δ 0 by rw [hΔ]; exact mem_univ _) (hl _) (hl _)
    rw [heq]
    exact ⟨Set.preimage_mono (domainRegularSet_mono (fun _ ↦ le_max_left _ _)
      (fun _ ↦ le_max_left _ _) _) hV, hV⟩
  have hstep : ∀ ε₀ ≤ a₅, ∀ U : LevelField ι n L N K,
      IsCriticalConfiguration (fun (W : LevelField ι n L N K) l ↦ (W l : Matrix n n ℂ))
        (domainWilsonAction (Ω 0 : Set (ι → ZMod (towerSize L N K)))) (mixedData Δ)
        ((domainRegularSet (Pi.single · 1)
          (plaquetteDivergence (A := Matrix n n ℂ) (Pi.single · 1) 1) L
          (fun _ ↦ ε₀) (fun _ ↦ ε₀) Ω k
          (Ω 0 : Set (ι → ZMod (towerSize L N K)))).preimage toUnitaryLevelField) Φ U →
      U ∈ (domainRegularSet (Pi.single · 1)
        (plaquetteDivergence (A := Matrix n n ℂ) (Pi.single · 1) 1) L
        (fun _ ↦ max (B * ε₁) (ε₀ / 2)) (fun _ ↦ max (B * ε₁) (ε₀ / 2)) Ω k
        (Ω 0 : Set (ι → ZMod (towerSize L N K)))).preimage toUnitaryLevelField := by
    intro t ht V hV
    have hr := hV.1
    rw [Set.mem_preimage, ← domainRegularSet_truncatedDomains_self (k := k),
      ← domainRegularSet_truncatedDomains hk] at hr ⊢
    exact mem_domainRegularSet_max_of_stencil (isDomainSequence_truncatedDomains hΩ k)
      (h8.trans hϱ) hb ht hC hq hd h5 hr
      (fun hlt ↦ h hN hϱ hΩ h0 hK hk (hb.trans hlt) h₁.le
        ((le_mul_of_one_le_left h₁.le hB).trans hlt.le) ht Φ V hΦ hV)
  exact ⟨hstep ε₀ hε U hU, mem_domainRegularSet_of_isCriticalConfiguration_of_halving
    (Ωr := Ω) (m := k) hb hstep hε hU⟩

end LatticeGauge.LargeField
