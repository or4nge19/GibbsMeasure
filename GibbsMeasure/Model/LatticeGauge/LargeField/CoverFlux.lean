/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.CoverScalar
public import GibbsMeasure.Model.LatticeGauge.LargeField.CoverPlaquettePath
public import GibbsMeasure.Model.LatticeGauge.LargeField.CriticalOrbit

/-!
# Central flux and the two descent tests

Under explicit bounds on the scalar link and its logarithm, two data on
the same full torus violate the respective descent tests. The
curved datum has an outer competitor but no tight realisation. The identity
datum has a positive-action critical point in addition to the flat minimum.
-/

@[expose] public section

open Finset Matrix Matrix.specialUnitaryGroup NormedSpace Filter Topology
open scoped Matrix.Norms.L2Operator Real

namespace LatticeGauge.LargeField

variable {ι n : Type*} [Fintype ι] [LinearOrder ι] [Fintype n] [DecidableEq n] [Nonempty n]
  {L N K : ℕ} [NeZero L] [NeZero N]
local notation "SU" => specialUnitaryGroup n ℂ
local notation "𝔸" => Matrix n n ℂ
local notation "X" => ι → ZMod (towerSize L N K)
local notation "Ωₜ" => truncatedDomains (fun _ ↦ (univ : Finset (X))) K
local notation "𝓡" => (fun a : ℝ ↦ Set.preimage
  (toUnitaryLevelField (ι := ι) (n := n) (L := L) (N := N) (m := K))
  (domainRegularSet (Pi.single · 1) (plaquetteDivergence (A := 𝔸) (Pi.single · 1) 1)
    L (fun _ ↦ a) (fun _ ↦ a) (fun _ ↦ univ) K Set.univ))
local notation "S" => domainWilsonAction (ι := ι) (n := n) (L := L) (N := N) (m := K) Set.univ
local notation "J" => (fun (W : LevelField ι n L N K) l ↦ (W l : 𝔸))
local notation "C" => (4 * (π * (((Fintype.card ι + 1) * L : ℕ) : ℝ) ^ 2) + (L : ℝ) ^ 2)

/-- A single coarse link with nonzero logarithmic trace prevents tight realisation.
The block lift still supplies an exact competitor in the outer class. -/
theorem exists_mixedCurvatureSmall_not_exists_of_trace_seriesLog
    (hN : 2 ≤ N) {μ ν : ι} (hμν : μ < ν) {g : SU} (ht : (seriesLog ℂ (g : 𝔸)).trace ≠ 0)
    {a b δ ε : ℝ} (hd : ‖(g : 𝔸) - 1‖ ≤ δ) (he : 4 * δ < ε)
    (hp : 4 * δ < a * levelSpacing L K ^ 2)
    (hl : (Fintype.card ι : ℝ) * (2 * (4 * δ)) < a * levelSpacing L K ^ 3)
    (hb : 0 ≤ b) (hn : b * levelSpacing L K ^ 2 < 2 / Fintype.card n)
    (hs : C ^ K * (b * levelSpacing L K ^ 2) < 1) :
    ∃ Φ : MixedField ι n L N K Ωₜ, MixedCurvatureSmall Ωₜ ε Φ ∧
      (∃ W ∈ 𝓡 a, mixedData Ωₜ W = Φ) ∧ ¬ ∃ U ∈ 𝓡 b, mixedData Ωₜ U = Φ := by
  let V : LevelField ι n L N 0 := fun l ↦ if l = ⟨0, μ⟩ then g else 1
  let Φ := levelMixedField (K := K) L N 0 V
  have h0 := Nat.zero_le K
  have hQ : 2 ≤ towerSize L N 0 := hN
  refine ⟨Φ, (mixedCurvatureSmall_levelMixedField_iff h0 ε V).2 ?_,
    ⟨_, gaugeBlockLift_ite_mem_domainRegularSet h0 ⟨0, μ⟩ g hd hp hl, ?_⟩, ?_⟩
  · intro p
    have hu := norm_plaquetteHolonomy_ite_sub_one_le (B := 𝔸) toUnitary
      (Pi.single · 1)
      (⟨0, μ⟩ : LatticeLink (ι → ZMod (towerSize L N 0)) ι) g p
    exact (hu.trans (mul_le_mul_of_nonneg_left hd (by norm_num))).trans_lt he
  · refine (mixedData_truncatedDomains_univ h0 (gaugeBlockLift L N K 0 V)).trans ?_
    exact congrArg (levelMixedField (K := K) L N 0) (finestAverage_gaugeBlockLift_self h0 hQ V)
  · rintro ⟨U, hu, heq⟩
    have hdV : finestAverage L N 0 U = V :=
      levelMixedField_injective h0 ((mixedData_truncatedDomains_univ h0 U).symm.trans heq)
    have hU (p) : ‖((plaquetteHolonomy (Pi.single · 1) U p : SU) : 𝔸) - 1‖ ≤
        b * levelSpacing L K ^ 2 := by
      have hw := hu.1 p (LatticePlaquette.meets_univ _ _)
      rw [plaquetteLayer_univ, plaquetteHolonomy_toUnitaryLevelField, coe_toUnitary] at hw
      exact hw.le
    have h := trace_seriesLog_plaquetteHolonomy_finestAverage_eq_zero
      (mul_nonneg hb (sq_nonneg _)) hn hU h0 hs ⟨0, μ, ν, hμν⟩
    rw [hdV] at h
    have hq : plaquetteHolonomy (Pi.single · 1) V ⟨0, μ, ν, hμν⟩ = g :=
      plaquetteHolonomy_ite_eq _ hμν (pi_single_ne_zero hQ ν) 0 g
    rw [hq] at h
    exact ht h

/-- At the same positive cut and rank both tests fail, for different data.
In the first case no lower action exists even on the closure. In the second
case even unrestricted differentiable link curves have zero first variation. -/
theorem exists_not_descent_of_scalar (hL : 2 ≤ L) (hN : 2 ≤ N) (hK : 1 ≤ K)
    {μ ν : ι} (hμν : μ < ν) {a b ε δ : ℝ} (hb : 0 < b)
    (he : 4 * δ < ε) (hp : 4 * δ < a * levelSpacing L K ^ 2)
    (hl : (Fintype.card ι : ℝ) * (2 * (4 * δ)) < a * levelSpacing L K ^ 3)
    (hn : b * levelSpacing L K ^ 2 < 2 / Fintype.card n)
    (hs : C ^ K * (b * levelSpacing L K ^ 2) < 1)
    {g : SU} {z : ℂ} (hz : (g : 𝔸) = z • 1) (hd : ‖(g : 𝔸) - 1‖ ≤ δ)
    (ht : (seriesLog ℂ (g : 𝔸)).trace ≠ 0) :
    (∃ Φ : MixedField ι n L N K Ωₜ, MixedCurvatureSmall Ωₜ ε Φ ∧
      (∃ W ∈ 𝓡 a, mixedData Ωₜ W = Φ) ∧ (¬ ∃ U ∈ 𝓡 b, mixedData Ωₜ U = Φ) ∧
      ∃ U ∈ closure {W ∈ 𝓡 a | mixedData Ωₜ W = Φ},
        IsMinOn S (closure {W ∈ 𝓡 a | mixedData Ωₜ W = Φ}) U) ∧
    (MixedCurvatureSmall Ωₜ ε (mixedData Ωₜ (1 : LevelField ι n L N K)) ∧
      (1 : LevelField ι n L N K) ∈ 𝓡 b ∧
      ∃ U ∈ 𝓡 a, mixedData Ωₜ U = mixedData Ωₜ 1 ∧ S 1 < S U ∧
        (¬ ∃ u : (X) → SU, U = gaugeTransform LatticeLink.site
          (LatticeLink.target (Pi.single · 1)) u 1) ∧
        IsCriticalConfiguration J S (mixedData Ωₜ) (𝓡 a) (mixedData Ωₜ 1) U ∧
        ∀ γ : ℝ → LevelField ι n L N K, γ 0 = U →
          DifferentiableAt ℝ (fun t ↦ J (γ t)) 0 → HasDerivAt (fun t ↦ S (γ t)) 0 0) := by
  obtain ⟨Φ, hΦ, ⟨W, hw, hw'⟩, hno⟩ :=
    exists_mixedCurvatureSmall_not_exists_of_trace_seriesLog hN hμν ht hd he hp hl hb.le hn hs
  have hne : {W ∈ 𝓡 a | mixedData Ωₜ W = Φ}.Nonempty := ⟨W, hw, hw'⟩
  have hmin := isClosed_closure.isCompact.exists_isMinOn hne.closure
    (continuous_domainWilsonAction Set.univ).continuousOn
  have hg : g ≠ 1 := by
    rintro rfl
    simp [seriesLog_one] at ht
  obtain ⟨U, hu, hc, hcrit⟩ := exists_isCriticalConfiguration_mixedData_one_of_scalar
    (N := N) hL hK hμν hz hg hd hp hl
  have hf : ∀ p, plaquetteHolonomy (Pi.single · 1) (1 : LevelField ι n L N K) p = 1 :=
    fun p ↦ by simp [plaquetteHolonomy, squareHolonomy]
  have h1 := (isMinimalConfiguration_of_plaquetteHolonomy_eq_one
    (Ω := Ωₜ) hf rfl K hb).1.1
  rw [domainRegularSet_truncatedDomains_self] at h1
  have hlt : S 1 < S U := by
    rw [domainWilsonAction_univ, levelWilsonAction_eq_zero_of_forall hf]
    exact hu
  refine ⟨⟨Φ, hΦ, ⟨W, hw, hw'⟩, hno, hmin⟩, ?_, h1, U, hc.1, hc.2.1, hlt, ?_, hc, ?_⟩
  · have hε := lt_of_le_of_lt (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4)
      ((norm_nonneg _).trans hd)) he
    exact mixedCurvatureSmall_mixedData_one Ωₜ hε
  · rintro ⟨u, rfl⟩
    exact hlt.ne (domainWilsonAction_gaugeTransform _ u _).symm
  · intro γ hγ hγ'
    exact hcrit.2.2 γ hγ (Eventually.of_forall fun _ ↦ ⟨trivial, rfl⟩) hγ'

end LatticeGauge.LargeField
