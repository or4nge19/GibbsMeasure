/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.CoverCriticalOrbit
public import GibbsMeasure.Model.LatticeGauge.LargeField.CoverLiftProfile

/-!
# Critical orbit uniqueness on a finite cover

At fixed cover period and depth the constants work for all divisors, domain
sequences, cuts and data. A global minimum lies in the strict class and
every critical configuration in the small window is in its rooted orbit.
-/

@[expose] public section

open Filter Topology Finset
open scoped Matrix.Norms.L2Operator

namespace LatticeGauge.LargeField

variable {ι n : Type*} [Fintype ι] [LinearOrder ι] [Fintype n] [DecidableEq n] [Nonempty n]
  {L : ℕ} [NeZero L]

section Fixed

variable {N : ℕ} [NeZero N] (K : ℕ)
local notation "X" => ι → ZMod (towerSize L N K)
local notation "𝔸" => Matrix n n ℂ
local notation "J" => (fun (W : LevelField ι n L N K) l ↦ (W l : 𝔸))
local notation "T" => gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1))

/-- The window forces a total action bound, without any estimate on the divergence.
The action loss here is the number of plaquettes. -/
theorem levelWilsonAction_le_of_mem_domainRegularSet {S : (LatticeLink (X) ι → unitary 𝔸) →
    LatticeLink (X) ι → 𝔸} {Ω : ℕ → Finset (X)} {k : ℕ} {e : ℝ} {εl : ℕ → ℝ}
    {U : LevelField ι n L N K} (h : toUnitaryLevelField U ∈ domainRegularSet (Pi.single · 1)
      S L (fun _ ↦ e) εl Ω k Set.univ) :
    levelWilsonAction U ≤ Fintype.card (LatticePlaquette (X) ι) * (e ^ 2 / 2) := by
  rw [← nsmul_eq_mul, ← Finset.card_univ, ← Finset.sum_const]
  refine Finset.sum_le_sum fun p _ ↦ (normalizedWilsonEnergy_le_norm_sub_one_sq _).trans ?_
  have hp := LatticePlaquette.meets_univ (Pi.single · 1) p
  have he := pos_of_mem_domainRegularSet_const NeZero.one_le h hp
  have hle := (h.1 p hp).le.trans
    ((antitone_const_mul_levelSpacing_pow NeZero.one_le he.le 2) (Nat.zero_le _))
  simp only [levelSpacing, pow_zero, inv_one, one_pow, mul_one] at hle
  exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hle 2) (by norm_num)

/-- Below a common threshold at fixed geometry, each critical field minimises
over the whole fibre. A competitor tying the action is gauge equivalent even if
it was never assumed regular. -/
theorem exists_isMinimalConfiguration_of_critical_fixed (hL : 2 ≤ L) :
    ∃ a > 0, ∀ {M : ℕ} {ϱ : ℝ} {Ω : ℕ → Finset (X)},
      IsDomainSequence L N K M ϱ Ω → Ω 0 = univ →
      ((Fintype.card ι : ℝ) + 1) * L ≤ ϱ → 2 * (Fintype.card ι : ℝ) * L ≤ ϱ →
      ∀ k : ℕ, ∀ e ≤ a, ∀ Φ : MixedField ι n L N K Ω,
      let R := (domainRegularSet (Pi.single · 1)
        (plaquetteDivergence (A := 𝔸) (Pi.single · 1) 1) L (fun _ ↦ e) (fun _ ↦ e)
        Ω k Set.univ).preimage toUnitaryLevelField
      ∀ U : LevelField ι n L N K,
      IsCriticalConfiguration J (domainWilsonAction Set.univ) (mixedData Ω) R Φ U →
      IsMinimalConfiguration (domainWilsonAction Set.univ) (mixedData Ω) Set.univ Φ U ∧
      ∀ V, mixedData Ω V = Φ → levelWilsonAction V ≤ levelWilsonAction U →
      ∃ u : (X) → Matrix.specialUnitaryGroup n ℂ,
        (∀ i ≤ K, ∀ z ∈ levelSites L N K Ω i, u (towerLift L N K i z) = 1) ∧ V = T u U := by
  let D := {Ω : ℕ → Finset (X) | (∀ j > K, Ω j = ∅) ∧ Ω 0 = univ ∧
    ∃ M ϱ, IsDomainSequence L N K M ϱ Ω ∧ ((Fintype.card ι : ℝ) + 1) * L ≤ ϱ ∧
      2 * (Fintype.card ι : ℝ) * L ≤ ϱ}
  have hD : D.Finite := by
    refine Set.Finite.of_injOn (f := fun Ω (i : Fin (K + 1)) ↦ Ω i)
      (Set.mapsTo_univ _ _) ?_ (Set.finite_univ)
    intro Ω hΩ Ω' hΩ' he
    funext j
    by_cases hj : j ≤ K
    · exact congrFun he ⟨j, by omega⟩
    · exact (hΩ.1 j (by omega)).trans (hΩ'.1 j (by omega)).symm
  have hb : ∀ᶠ b in 𝓝[>] (0 : ℝ), ∀ Ω ∈ D, ∀ Φ : MixedField ι n L N K Ω,
      ∀ U : LevelField ι n L N K, levelWilsonAction U < b →
      IsCriticalConfiguration J (domainWilsonAction Set.univ) (mixedData Ω) Set.univ Φ U →
      IsMinimalConfiguration (domainWilsonAction Set.univ) (mixedData Ω) Set.univ Φ U ∧
      ∀ V, mixedData Ω V = Φ → levelWilsonAction V ≤ levelWilsonAction U →
      ∃ u : (X) → Matrix.specialUnitaryGroup n ℂ,
        (∀ i ≤ K, ∀ z ∈ levelSites L N K Ω i, u (towerLift L N K i z) = 1) ∧ V = T u U := by
    refine (eventually_all_finite hD).mpr ?_
    rintro Ω ⟨-, hr, M, ϱ, hΩ, hϱ, hs⟩
    obtain ⟨b, hb, H⟩ := exists_isMinimalConfiguration_of_critical_of_levelWilsonAction
      (n := n) hL hΩ hr hϱ hs
    filter_upwards [eventually_lt_nhds hb |>.filter_mono nhdsWithin_le_nhds] with c hc
    exact fun Φ U hu ↦ H Φ U (hu.trans hc)
  have hpos : ∀ᶠ x in 𝓝[>] (0 : ℝ), 0 < x := self_mem_nhdsWithin
  obtain ⟨b, hb, H⟩ := (hpos.and hb).exists
  let m := (Fintype.card (LatticePlaquette (X) ι) : ℝ)
  have hc : ContinuousAt (fun e : ℝ ↦ m * (e ^ 2 / 2)) 0 := by fun_prop
  have hp : (0 : ℝ) < b := hb
  have ht : Tendsto (fun e : ℝ ↦ m * (e ^ 2 / 2)) (𝓝 0) (𝓝 0) := by simpa using hc.tendsto
  obtain ⟨a, ha, ha'⟩ := (hpos.and
    ((ht.eventually (gt_mem_nhds hp)).filter_mono nhdsWithin_le_nhds) :
      ∀ᶠ a in 𝓝[>] (0 : ℝ), 0 < a ∧ m * (a ^ 2 / 2) < b).exists
  refine ⟨a, ha, ?_⟩
  intro M ϱ Ω hΩ hr hϱ hs k e he Φ R U hu
  let S := plaquetteDivergence (A := 𝔸) (fun μ : ι ↦ (Pi.single μ 1 : X)) 1
  have hu' : toUnitaryLevelField U ∈ domainRegularSet (Pi.single · 1) S L (fun _ ↦ e)
      (fun _ ↦ e) Ω k Set.univ := hu.1
  have H' (W : LevelField ι n L N K) (hw : toUnitaryLevelField W ∈
      domainRegularSet (Pi.single · 1) S L (fun _ ↦ e) (fun _ ↦ e) Ω k Set.univ) :
      levelWilsonAction W < b :=
    (levelWilsonAction_le_of_mem_domainRegularSet K
      (domainRegularSet_mono (ε' := fun _ ↦ a) (εl' := fun _ ↦ a)
        (fun _ ↦ he) (fun _ ↦ he) Set.univ hw)).trans_lt ha'
  have hD' : truncatedDomains Ω K ∈ D := by
    refine ⟨fun j hj ↦ ?_, (truncatedDomains_of_le (Nat.zero_le K)).trans hr,
      M, ϱ, isDomainSequence_truncatedDomains hΩ K, hϱ, hs⟩
    simp [truncatedDomains, not_le.mpr hj]
  have hB : retainedBonds L N K (truncatedDomains Ω K) = retainedBonds L N K Ω :=
    retainedBonds_congr fun _ hj ↦ truncatedDomains_of_le hj
  have hS (i) : levelSites L N K (truncatedDomains Ω K) i = levelSites L N K Ω i := by
    simp only [levelSites, truncatedDomains_of_le (Nat.zero_le K), layer_truncatedDomains_self]
  have hcrit := H _ hD'
  unfold MixedField mixedData at hcrit
  rw [hB] at hcrit
  simp only [hS] at hcrit
  exact hcrit Φ U (H' U hu')
    ((isCriticalConfiguration_iff_of_mem_domainRegularSet (U := U) (S := S)
      (continuous_plaquetteDivergence (Pi.single · 1) 1) hu').mp hu)

/-- A single positive window works for all admissible domain sequences of the fixed
torus, even when the class is read at a different layer count from the cut.
This implication requires no bound on the data. -/
theorem exists_gaugeTransform_eq_of_critical_fixed (hL : 2 ≤ L) :
    ∃ a > 0, ∀ {M : ℕ} {ϱ : ℝ} {Ω : ℕ → Finset (X)},
      IsDomainSequence L N K M ϱ Ω → Ω 0 = univ →
      ((Fintype.card ι : ℝ) + 1) * L ≤ ϱ → 2 * (Fintype.card ι : ℝ) * L ≤ ϱ →
      ∀ k : ℕ, ∀ e ≤ a, ∀ Φ : MixedField ι n L N K Ω,
      let R := (domainRegularSet (Pi.single · 1)
        (plaquetteDivergence (A := 𝔸) (Pi.single · 1) 1) L (fun _ ↦ e) (fun _ ↦ e)
        Ω k Set.univ).preimage toUnitaryLevelField
      ∀ U V : LevelField ι n L N K,
      IsCriticalConfiguration J (domainWilsonAction Set.univ) (mixedData Ω) R Φ U →
      IsCriticalConfiguration J (domainWilsonAction Set.univ) (mixedData Ω) R Φ V →
      ∃ u : (X) → Matrix.specialUnitaryGroup n ℂ,
        (∀ i ≤ K, ∀ z ∈ levelSites L N K Ω i, u (towerLift L N K i z) = 1) ∧ V = T u U := by
  obtain ⟨a, ha, H⟩ :=
    exists_isMinimalConfiguration_of_critical_fixed (ι := ι) (n := n) (N := N) K hL
  refine ⟨a, ha, ?_⟩
  intro M ϱ Ω hΩ hr hϱ hs k e he Φ R U V hu hv
  have H' := H hΩ hr hϱ hs k e he Φ
  have hle := (H' V hv).1.2.2 U trivial hu.2.1
  rw [domainWilsonAction_univ, domainWilsonAction_univ] at hle
  exact (H' U hu).2 V hv.2.1 hle

end Fixed

open Abelian in
/-- Fixed-cover form of the minimum and critical-orbit assertions. All divisors
of the cover period share the constants. The global minimum works in every
larger window, with uniqueness up to the upper threshold. -/
theorem exists_minimal_critical_unique_pullbackMixedField_fixed (hL : 2 ≤ L)
    (P K : ℕ) [NeZero P] :
    ∃ a₀ a₁ B : ℝ, 0 < a₀ ∧ 0 < a₁ ∧ 0 < B ∧ B * a₁ = a₀ ∧
      ∀ {N : ℕ} [NeZero N] {M : ℕ} {ϱ : ℝ} {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))}
        (hNP : N ∣ P) (hΩ : IsDomainSequence L N K M ϱ Ω), Ω 0 = univ →
      (L : ℝ) * (Fintype.card ι + 4) ≤ ϱ → 2 * (Fintype.card ι : ℝ) * L ≤ ϱ →
      ∀ k ≤ K, ∀ ε : ℝ, 0 < ε → ε ≤ a₁ →
      ∀ Φ : MixedField ι n L N K (truncatedDomains Ω k),
      MixedCurvatureSmall (truncatedDomains Ω k) ε Φ →
      let Ω' := fun j ↦ univ.filter
        (torusReduce ι (towerSize_dvd_towerSize (L := L) hNP K) · ∈ truncatedDomains Ω k j)
      let Ψ := pullbackMixedField hNP (isDomainSequence_truncatedDomains hΩ k) Φ
      ∃ U : LevelField ι n L P K,
        IsMinimalConfiguration (domainWilsonAction Set.univ) (mixedData Ω') Set.univ Ψ U ∧
        ∀ j ≤ k, ∀ e ≥ B * ε,
        let R := (domainRegularSet (Pi.single · 1)
          (plaquetteDivergence (A := Matrix n n ℂ) (Pi.single · 1) 1) L (fun _ ↦ e) (fun _ ↦ e)
          Ω' j Set.univ).preimage toUnitaryLevelField
        IsMinimalConfiguration (domainWilsonAction Set.univ) (mixedData Ω') R Ψ U ∧
        IsCriticalConfiguration (fun (W : LevelField ι n L P K) l ↦ (W l : Matrix n n ℂ))
          (domainWilsonAction Set.univ) (mixedData Ω') R Ψ U ∧
        (e ≤ a₀ → ∀ V, IsCriticalConfiguration
          (fun (W : LevelField ι n L P K) l ↦ (W l : Matrix n n ℂ))
          (domainWilsonAction Set.univ) (mixedData Ω') R Ψ V →
          ∃ u : (ι → ZMod (towerSize L P K)) → Matrix.specialUnitaryGroup n ℂ,
            (∀ i ≤ K, ∀ z ∈ levelSites L P K Ω' i, u (towerLift L P K i z) = 1) ∧
            V = gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u U) := by
  obtain ⟨a, ha, H⟩ := exists_minimal_critical_pullbackMixedField (ι := ι) (n := n) hL
  obtain ⟨B, hB, H⟩ := H (P := P) K
  obtain ⟨b, hb, G⟩ :=
    exists_gaugeTransform_eq_of_critical_fixed (ι := ι) (n := n) (N := P) K hL
  have hc := lt_min ha hb
  refine ⟨min a b, min a b / B, B, hc, div_pos hc hB, hB, mul_div_cancel₀ _ hB.ne', ?_⟩
  intro N _ M ϱ Ω hNP hΩ hr hϱ hs k hk ε hε he Φ hΦ Ω' Ψ
  have hεa : B * ε ≤ a := (mul_comm B ε).trans_le
    (((le_div_iff₀ hB).mp he).trans (min_le_left _ _))
  obtain ⟨U, hU, hw⟩ := H hNP hΩ hr hϱ hs k hk ε hε hεa Φ hΦ
  have hΩ' : IsDomainSequence L P K 1 ϱ Ω' :=
    (isDomainSequence_truncatedDomains hΩ k).filter_torusReduce hNP
  have hr' : Ω' 0 = univ := by simp [Ω', truncatedDomains, hr]
  have hsep : ((Fintype.card ι : ℝ) + 1) * L ≤ ϱ := by
    rw [mul_comm] at hϱ
    exact (mul_le_mul_of_nonneg_right (by linarith : (Fintype.card ι : ℝ) + 1 ≤
      Fintype.card ι + 4) (by positivity)).trans hϱ
  obtain ⟨S, hS, hSU⟩ := exists_differentiable_domainWilsonAction
    (ι := ι) (n := n) (L := L) (N := P) (m := K) Set.univ
  refine ⟨U, hU, ?_⟩
  intro j hj e hbe R
  have hm : IsMinimalConfiguration (domainWilsonAction Set.univ) (mixedData Ω') R Ψ U :=
    ⟨domainRegularSet_subset_of_le (by omega : 1 ≤ L)
      ((mul_pos hB hε).le.trans hbe) hj (fun _ ↦ Subset.rfl) Set.Subset.rfl (hw e hbe).1.1,
      hU.2.1, fun V _ hV ↦ hU.2.2 V trivial hV⟩
  have hcrit := hm.isCriticalConfiguration hSU hS.differentiableAt
  exact ⟨hm, hcrit, fun he V hV ↦
    G hΩ' hr' hsep hs j e (he.trans (min_le_right _ _)) Ψ U V hcrit hV⟩

end LatticeGauge.LargeField
