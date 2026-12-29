/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.CoverLiftChart
public import GibbsMeasure.Model.LatticeGauge.LargeField.CoverMinimum
public import GibbsMeasure.Model.LatticeGauge.LargeField.DomainCube
public import GibbsMeasure.Model.LatticeGauge.LargeField.MinimalOrbitBackground

/-!
# Criticality on a cover when the data read beyond the regularity cut

The mixed data can read all levels through depth `K` even when the regularity class
counts layers only through `k`. If at most `d` further levels occur, reducing the allowed
threshold by `L⁻²ᵈ` recovers the plaquette profile on which the data are submersive.
For minima constructed in the full profile this loss disappears on every finite cover.
-/

@[expose] public section

namespace LatticeGauge

open Finset Abelian Multiscale
open scoped Matrix.Norms.L2Operator

/-- A cap on the layers lost by stopping the count at `k` passes to plaquettes.
This uses only nesting, without the block and separation conditions on domains. -/
theorem plaquetteLayer_le_plaquetteLayer_add {X ι : Type*} [Add X] [DecidableEq X] [LT ι]
    {Ω : ℕ → Finset X} {K k d : ℕ} (e : ι → X)
    (hΩ : ∀ j, 1 ≤ j → j < K → Ω (j + 1) ⊆ Ω j) (hd : ∀ x, layer K Ω x ≤ k + d)
    (p : LatticePlaquette X ι) :
    plaquetteLayer e K Ω p ≤ plaquetteLayer e k Ω p + d := by
  have h (x : X) : layer K Ω x ≤ layer k Ω x + d := by
    rcases le_or_gt (layer K Ω x) k with hx | hx
    · by_cases h0 : layer K Ω x = 0
      · omega
      exact (Nat.le_findGreatest (P := fun i ↦ x ∈ Ω i) hx
        (mem_of_le_layer hΩ (by omega : 1 ≤ layer K Ω x) le_rfl)).trans (Nat.le_add_right _ _)
    · by_cases h0 : k = 0
      · simpa only [h0, Nat.zero_add, layer, Nat.findGreatest_zero] using hd x
      have hk : layer k Ω x = k := Nat.findGreatest_eq (mem_of_le_layer hΩ (by omega) hx.le)
      rw [hk]
      exact hd x
  unfold plaquetteLayer
  simp only [← max_add_add_right]
  exact max_le_max (max_le_max (h _) (h _)) (max_le_max (h _) (h _))

namespace LargeField

/-- Criticality lifts without truncating the data. Take `d = K - k` on any sequence, or use
the actual maximum excess layer. The constant `a` precedes all periods and depths. -/
theorem exists_isCriticalConfiguration_comp_torusReduce_of_le
    {ι n : Type*} [Fintype ι] [LinearOrder ι] [Fintype n] [DecidableEq n]
    {L : ℕ} [NeZero L] (hL : 2 ≤ L) :
    ∃ a > 0, ∀ {N P : ℕ} [NeZero N] [NeZero P] {K M : ℕ} {ϱ : ℝ}
      {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))} (hNP : N ∣ P)
      (hΩ : IsDomainSequence L N K M ϱ Ω), 2 * (Fintype.card ι : ℝ) * L ≤ ϱ →
      ∀ k d : ℕ, (∀ x, layer K Ω x ≤ k + d) →
      ∀ (Φ : MixedField ι n L N K Ω) (e : ℝ), e ≤ a * levelSpacing L d ^ 2 →
      ∀ U : LevelField ι n L N K,
      IsCriticalConfiguration (fun (W : LevelField ι n L N K) l ↦ (W l : Matrix n n ℂ))
        (domainWilsonAction (Set.univ : Set (ι → ZMod (towerSize L N K)))) (mixedData Ω)
        ((domainRegularSet (Pi.single · 1)
          (plaquetteDivergence (A := Matrix n n ℂ) (Pi.single · 1) 1) L (fun _ ↦ e) (fun _ ↦ e)
          Ω k Set.univ).preimage toUnitaryLevelField) Φ U →
      let Ω' := fun j ↦ univ.filter
        (torusReduce ι (towerSize_dvd_towerSize (L := L) hNP K) · ∈ Ω j)
      IsCriticalConfiguration (fun (W : LevelField ι n L P K) l ↦ (W l : Matrix n n ℂ))
        (domainWilsonAction (Set.univ : Set (ι → ZMod (towerSize L P K)))) (mixedData Ω')
        ((domainRegularSet (Pi.single · 1)
          (plaquetteDivergence (A := Matrix n n ℂ) (Pi.single · 1) 1) L (fun _ ↦ e) (fun _ ↦ e)
          Ω' k Set.univ).preimage toUnitaryLevelField)
        (pullbackMixedField hNP hΩ Φ)
        (fun l ↦ U ⟨torusReduce ι (towerSize_dvd_towerSize hNP K) l.site, l.dir⟩) := by
  obtain ⟨a, ha, H⟩ :=
    exists_hasStrictFDerivAt_mixedData_expTracelessPart_mul_surjective (ι := ι) (n := n) hL
  refine ⟨a, ha, ?_⟩
  intro N P _ _ K M ϱ Ω hNP hΩ hϱ k d hd Φ e he U hU Ω'
  refine isCriticalConfiguration_comp_torusReduce hNP hΩ k Φ e hU ?_
  let V : LevelField ι n L P K := fun l ↦
    U ⟨torusReduce ι (towerSize_dvd_towerSize hNP K) l.site, l.dir⟩
  have hV := (mem_preimage_domainRegularSet_comp_torusReduce_iff hNP Ω k e U).2 hU.1
  have ht := hΩ.filter_torusReduce hNP
  have hd' (x) : layer K Ω' x ≤ k + d := by
    unfold Ω'
    rw [layer_filter_torusReduce]
    exact hd _
  have hdata : (fun i b ↦ mixedData Ω' V i b) = pullbackMixedField hNP hΩ Φ :=
    (mixedData_comp_torusReduce_eq_pullbackMixedField hNP hΩ U).trans
      (congrArg (pullbackMixedField hNP hΩ) hU.2.1)
  rw [← hdata]
  refine H P K 1 ϱ Ω' ht hϱ V a ha.le le_rfl fun p ↦ ?_
  have h := hV.1 p (LatticePlaquette.meets_univ _ _)
  rw [plaquetteHolonomy_toUnitaryLevelField, Matrix.specialUnitaryGroup.coe_toUnitary] at h
  have hj := plaquetteLayer_le_plaquetteLayer_add (Pi.single · 1)
    (fun j _ hj ↦ ht.antitone j hj) hd' p
  refine h.le.trans ((mul_le_mul_of_nonneg_right he (sq_nonneg _)).trans ?_)
  rw [mul_assoc, ← mul_pow, mul_comm (levelSpacing L d)]
  simp only [levelSpacing, ← mul_inv, ← pow_add]
  exact antitone_const_mul_levelSpacing_pow (by omega : 1 ≤ L) ha.le 2 hj

/-- For a fixed base period and depth, one global minimiser gives a critical field on
every finite cover. Neither bound depends on the covering degree. Regularity can be
counted at any earlier cut without changing the mixed data or the allowed threshold. -/
theorem exists_minimal_critical_comp_torusReduce
    {ι n : Type*} [Fintype ι] [LinearOrder ι] [Fintype n] [DecidableEq n] [Nonempty n]
    {L : ℕ} [NeZero L] (hL : 2 ≤ L) :
    ∃ a > 0, ∀ {N : ℕ} [NeZero N] (K : ℕ), ∃ B > 0,
      ∀ {M : ℕ} {ϱ : ℝ} {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))}
      (hΩ : IsDomainSequence L N K M ϱ Ω), Ω 0 = univ →
      (L : ℝ) * (Fintype.card ι + 4) ≤ ϱ → 2 * (Fintype.card ι : ℝ) * L ≤ ϱ →
      ∀ k ≤ K, ∀ ε : ℝ, 0 < ε → B * ε ≤ a →
      ∀ Φ : MixedField ι n L N K (truncatedDomains Ω k),
      MixedCurvatureSmall (truncatedDomains Ω k) ε Φ →
      ∃ U : LevelField ι n L N K,
        IsMinimalConfiguration (domainWilsonAction Set.univ) (mixedData (truncatedDomains Ω k))
          Set.univ Φ U ∧
        ∀ {P : ℕ} [NeZero P] (hNP : N ∣ P),
          let Ω' := fun i ↦ univ.filter
            (torusReduce ι (towerSize_dvd_towerSize (L := L) hNP K) · ∈ truncatedDomains Ω k i)
          let Ψ := pullbackMixedField hNP (isDomainSequence_truncatedDomains hΩ k) Φ
          let V : LevelField ι n L P K := fun l ↦
            U ⟨torusReduce ι (towerSize_dvd_towerSize hNP K) l.site, l.dir⟩
          IsCriticalConfiguration (fun (W : LevelField ι n L P K) l ↦ (W l : Matrix n n ℂ))
            (domainWilsonAction Set.univ) (mixedData Ω') Set.univ Ψ V ∧
          ∀ j ≤ k, ∀ e ≥ B * ε,
            IsCriticalConfiguration (fun (W : LevelField ι n L P K) l ↦ (W l : Matrix n n ℂ))
              (domainWilsonAction Set.univ) (mixedData Ω')
              ((domainRegularSet (Pi.single · 1)
                (plaquetteDivergence (A := Matrix n n ℂ) (Pi.single · 1) 1) L
                (fun _ ↦ e) (fun _ ↦ e) Ω' j Set.univ).preimage toUnitaryLevelField) Ψ V := by
  obtain ⟨a, ha, H⟩ := exists_minimal_critical_of_mixedCurvatureSmall_fixed (ι := ι) (n := n) hL
  obtain ⟨c, hc, G⟩ := exists_isCriticalConfiguration_comp_torusReduce_truncatedDomains
    (ι := ι) (n := n) hL
  refine ⟨min a c, lt_min ha hc, ?_⟩
  intro N _ K
  obtain ⟨B, hB, H⟩ := H (N := N) K
  refine ⟨B, hB, ?_⟩
  intro M ϱ Ω hΩ hroot hϱ hsep k hk ε hε he Φ hΦ
  obtain ⟨U, hU, hw⟩ := H hΩ hroot hϱ hsep k hk ε hε (le_min_iff.mp he).1 Φ hΦ
  refine ⟨U, hU, ?_⟩
  intro P _ hNP Ω' Ψ V
  have hv := G hNP hΩ hsep k hk Φ (B * ε) (le_min_iff.mp he).2 U (hw _ le_rfl).2
  let S := plaquetteDivergence (A := Matrix n n ℂ)
    (fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod (towerSize L P K))) 1
  have hm : toUnitaryLevelField V ∈ domainRegularSet (Pi.single · 1) S L
      (fun _ ↦ B * ε) (fun _ ↦ B * ε) Ω' k Set.univ := hv.1
  have hall : IsCriticalConfiguration (fun (W : LevelField ι n L P K) l ↦ (W l : Matrix n n ℂ))
      (domainWilsonAction Set.univ) (mixedData Ω') Set.univ Ψ V :=
    (isCriticalConfiguration_iff_of_mem_domainRegularSet (U := V) (S := S)
      (continuous_plaquetteDivergence (Pi.single · 1) 1) hm).mp hv
  refine ⟨hall, ?_⟩
  intro j hj e hbe
  refine hall.mono (Set.subset_univ _) ?_
  have hm' : toUnitaryLevelField V ∈ domainRegularSet (Pi.single · 1) S L
      (fun _ ↦ B * ε) (fun _ ↦ B * ε) Ω' j Set.univ :=
    domainRegularSet_subset_of_le (by omega : 1 ≤ L) (mul_pos hB hε).le hj
      (fun _ ↦ Subset.rfl) Set.Subset.rfl hm
  exact domainRegularSet_mono (ε' := fun _ ↦ e) (εl' := fun _ ↦ e)
    (fun _ ↦ hbe) (fun _ ↦ hbe) Set.univ hm'

end LargeField

end LatticeGauge
