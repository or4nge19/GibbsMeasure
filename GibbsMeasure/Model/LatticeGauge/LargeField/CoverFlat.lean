/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.AxialEstimateDomain
public import GibbsMeasure.Model.LatticeGauge.LargeField.RelativeAxialGaugeUniqueness
public import GibbsMeasure.Model.LatticeGauge.LargeField.CoverMinimum
public import GibbsMeasure.Model.LatticeGauge.LargeField.MixedCone

/-!
# Flat mixed fibres on finite tori

Flatness descends through all block averages. In relative axial gauge the discrepancy
estimate therefore has zero right hand side whenever the mixed data agree. This identifies
the orbit with the gauge fixed at the actual retained sites, even for flat fields with
nontrivial periods.
-/

@[expose] public section

open Filter Topology Finset
open scoped Matrix.Norms.L2Operator

namespace LatticeGauge.LargeField

variable {ι n : Type*} [Fintype ι] [LinearOrder ι] [Fintype n] [DecidableEq n]
  {L N K M : ℕ} [NeZero L] [NeZero N] {ϱ : ℝ} {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))}

/-- All scales of a flat field are flat, including on tori of period one. -/
theorem plaquetteHolonomy_finestAverage_eq_one {U : LevelField ι n L N K}
    (hU : ∀ p, plaquetteHolonomy (Pi.single · 1) U p = 1) {i : ℕ} (hi : i ≤ K) :
    ∀ p, plaquetteHolonomy (Pi.single · 1) (finestAverage L N i U) p = 1 := by
  induction hi using Nat.decreasingInduction with
  | self => rw [finestAverage_self]; exact hU
  | of_succ j hj ih =>
    rw [finestAverage_succ hj U]
    exact plaquetteHolonomy_torusSpecialUnitaryBlockAverageMap_eq_one
      (L := L) (M := towerSize L N j) ih

/-- Flatness supplies the local plaquette hypothesis at every pair of consecutive levels. -/
theorem isPlaquetteBoundOver_finestAverage_of_flat {U : LevelField ι n L N K}
    (hU : ∀ p, plaquetteHolonomy (Pi.single · 1) U p = 1) {j : ℕ} (hj : j < K)
    {S : Set (ι → ZMod (towerSize L N j))} {δ : ℝ} (hδ : 0 ≤ δ) :
    IsPlaquetteBoundOver L (towerSize L N j) S δ
      (toUnitaryLevelField (finestAverage L N (j + 1) U)) := by
  have h (p : LatticePlaquette (ι → ZMod (towerSize L N (j + 1))) ι) :
      ‖((plaquetteHolonomy (Pi.single · 1) (toUnitaryLevelField (finestAverage L N (j + 1) U)) p :
        unitary (Matrix n n ℂ)) : Matrix n n ℂ) - 1‖ ≤ δ := by
    rw [plaquetteHolonomy_toUnitaryLevelField, plaquetteHolonomy_finestAverage_eq_one hU hj]
    simpa using hδ
  exact isPlaquetteBoundOver_of_forall h

/-- On every link meeting the root domain, flat fields with equal data are related by a
single gauge transformation fixing every lifted retained site. -/
theorem exists_gaugeTransform_eq_of_mixedData_eq_of_flat (hΩ : IsDomainSequence L N K M ϱ Ω)
    (hϱ : ((Fintype.card ι : ℝ) + 1) * L ≤ ϱ) {U V : LevelField ι n L N K}
    (hU : ∀ p, plaquetteHolonomy (Pi.single · 1) U p = 1)
    (hV : ∀ p, plaquetteHolonomy (Pi.single · 1) V p = 1) (hdata : mixedData Ω U = mixedData Ω V) :
    ∃ u : (ι → ZMod (towerSize L N K)) → Matrix.specialUnitaryGroup n ℂ,
      (∀ i ≤ K, ∀ z ∈ levelSites L N K Ω i, u (towerLift L N K i z) = 1) ∧
      ∀ l : LatticeLink (ι → ZMod (towerSize L N K)) ι, l.Meets (Pi.single · 1) (Ω 0 : Set _) →
        V l = gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u U l := by
  obtain ⟨c, hc, H⟩ := exists_isDomainRelativeAxial_of_isPlaquetteBoundOver
    (ι := ι) (L := L) n (1 / 4) (by norm_num)
  obtain ⟨u, hu, heq, hax⟩ := H N K M ϱ Ω hΩ V U
    (fun m hm ↦ isPlaquetteBoundOver_finestAverage_of_flat hV hm hc.le)
    (fun m hm ↦ isPlaquetteBoundOver_finestAverage_of_flat hU hm hc.le)
  let W := gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u U
  have hw : ∀ p, plaquetteHolonomy (Pi.single · 1) W p = 1 := fun p ↦ by
    unfold W
    rw [plaquetteHolonomy_gaugeTransform, hU, mul_one, mul_inv_cancel]
  have hdata' : (fun i b ↦ mixedData Ω W i b) = mixedData Ω V := heq.trans hdata
  refine ⟨u, hu, fun l hl ↦ ?_⟩
  have hs : domainCoarseSites Ω K = Ω 0 := by
    simp [domainCoarseSites, show towerIndex (ι := ι) L N K K = id from funext towerIndex_self]
  have hl' : l.site ∈ domainCoarseSites Ω K ∨ l.target (Pi.single · 1) ∈ domainCoarseSites Ω K := by
    rw [hs]
    exact hl
  obtain ⟨s, -, -, h⟩ := exists_norm_finestAverage_sub_le_of_isDomainRelativeAxial
    (U := W) (U₀ := V) hΩ hϱ le_rfl (le_refl (0 : ℝ)) (le_refl (0 : ℝ)) (by norm_num) hax
    (fun i b ↦ by
      have eq := congrFun (congrFun hdata' i) b
      simp only [eq, sub_self, norm_zero, le_refl])
    (fun j hj _ _ _ _ _ _ ↦
      ⟨isPlaquetteBoundOver_finestAverage_of_flat hV hj (by simp),
        isPlaquetteBoundOver_finestAverage_of_flat hw hj (by simp)⟩) K le_rfl l hl'
  simp only [finestAverage_self_apply, mul_zero, zero_mul, add_zero, norm_le_zero_iff,
    sub_eq_zero] at h
  exact Subtype.ext h.symm

open Abelian in
/-- A flat realisation on a cover forces the original mixed data to have trivial plaquette
holonomies. This direction only needs separation for the read cones. -/
theorem mixedHolonomy_eq_one_of_flat_pullbackMixedField {P : ℕ} [NeZero P] (hNP : N ∣ P)
    (hΩ : IsDomainSequence L N K M ϱ Ω) (hroot : Ω 0 = univ)
    (hsep : 2 * (Fintype.card ι : ℝ) * L ≤ ϱ) {Φ : MixedField ι n L N K Ω}
    {U : LevelField ι n L P K} (hU : ∀ p, plaquetteHolonomy (Pi.single · 1) U p = 1)
    (hdata : (fun i b ↦ mixedData (fun j ↦ univ.filter
      (torusReduce ι (towerSize_dvd_towerSize hNP K) · ∈ Ω j)) U i b) =
        pullbackMixedField hNP hΩ Φ) :
    ∀ i p, IsMixedPlaquette Ω i p → mixedHolonomy Ω Φ i p = 1 := by
  intro i p hp
  have hs (ε : ℝ) (hε : 0 < ε) : MixedCurvatureSmall Ω ε Φ := by
    rw [← mixedCurvatureSmall_pullbackMixedField_iff hNP hΩ, ← hdata]
    refine (mixedCurvatureSmall_mixedData_iff_of_isDomainSequence (hΩ.filter_torusReduce hNP)
      (by simp [hroot]) hsep (U := U)).2 fun j q _ ↦ ?_
    rw [plaquetteHolonomy_finestAverage_eq_one hU j.is_le]
    simpa using hε
  refine Subtype.ext (sub_eq_zero.mp (norm_eq_zero.mp ?_))
  exact le_antisymm (le_of_forall_pos_lt_add fun ε hε ↦ by
    simpa using hs ε hε i p hp) (norm_nonneg _)

variable [Nonempty n]

/-- A flat field realising the data minimises in every positive regularity window and
is critical there. Neither the data nor the class need be truncated. -/
theorem isMinimalConfiguration_of_plaquetteHolonomy_eq_one {U : LevelField ι n L N K}
    (hU : ∀ p, plaquetteHolonomy (Pi.single · 1) U p = 1) {Φ : MixedField ι n L N K Ω}
    (hΦ : mixedData Ω U = Φ) (k : ℕ) {e : ℝ} (he : 0 < e) :
    let R := (domainRegularSet (Pi.single · 1)
      (plaquetteDivergence (A := Matrix n n ℂ) (Pi.single · 1) 1) L (fun _ ↦ e) (fun _ ↦ e)
      Ω k Set.univ).preimage toUnitaryLevelField
    IsMinimalConfiguration (domainWilsonAction Set.univ) (mixedData Ω) R Φ U ∧
    IsCriticalConfiguration (fun (W : LevelField ι n L N K) l ↦ (W l : Matrix n n ℂ))
      (domainWilsonAction Set.univ) (mixedData Ω) R Φ U := by
  intro R
  have h0 := levelWilsonAction_eq_zero_of_forall hU
  have hm : IsMinimalConfiguration (domainWilsonAction Set.univ) (mixedData Ω) R Φ U := by
    refine ⟨mem_domainRegularSet_of_levelWilsonAction (U := U) (Ω := Ω) (k := k)
      (ε := fun _ ↦ e) (εl := fun _ ↦ e) (le_refl (0 : ℝ)) ?_ ?_ ?_, hΦ, ?_⟩
    · exact fun j _ ↦ mul_pos he (pow_pos (levelSpacing_pos (NeZero.pos L) j) 2)
    · intro j _
      rw [mul_zero, mul_zero]
      exact mul_pos he (pow_pos (levelSpacing_pos (NeZero.pos L) j) 3)
    · simp [h0]
    · intro V _ _
      rw [domainWilsonAction_univ, h0]
      exact domainWilsonAction_nonneg _ V
  obtain ⟨S, hS, hSU⟩ := exists_differentiable_domainWilsonAction (ι := ι) (n := n)
    (L := L) (N := N) (m := K) Set.univ
  exact ⟨hm, hm.isCriticalConfiguration hSU hS.differentiableAt⟩

open Abelian

variable {P : ℕ} [NeZero P]

/-- Flat mixed data admit a flat realisation on every cover. Prepare competitors with
curvature tending to zero and compare with a single global minimiser. The period and depth
loss in the existence estimate disappears from the conclusion. -/
theorem exists_flat_pullbackMixedField (hL : 2 ≤ L) (hNP : N ∣ P)
    (hΩ : IsDomainSequence L N K M ϱ Ω) (hroot : Ω 0 = univ)
    (hϱ : (L : ℝ) * (Fintype.card ι + 4) ≤ ϱ) (hsep : 2 * (Fintype.card ι : ℝ) * L ≤ ϱ)
    {k : ℕ} (hk : k ≤ K) {Φ : MixedField ι n L N K (truncatedDomains Ω k)}
    (hΦ : ∀ i p, IsMixedPlaquette (truncatedDomains Ω k) i p →
      mixedHolonomy (truncatedDomains Ω k) Φ i p = 1) :
    let Ω' := fun j ↦ univ.filter
      (torusReduce ι (towerSize_dvd_towerSize (L := L) hNP K) · ∈ truncatedDomains Ω k j)
    let Ψ := pullbackMixedField hNP (isDomainSequence_truncatedDomains hΩ k) Φ
    ∃ U : LevelField ι n L P K, mixedData Ω' U = Ψ ∧
      ∀ p, plaquetteHolonomy (Pi.single · 1) U p = 1 := by
  intro Ω' Ψ
  have hs (ε : ℝ) (hε : 0 < ε) : MixedCurvatureSmall (truncatedDomains Ω k) ε Φ := by
    intro i p hp
    rw [hΦ i p hp]
    simpa using hε
  obtain ⟨a, ha, H⟩ := exists_minimal_critical_pullbackMixedField (ι := ι) (n := n) hL
  obtain ⟨B, hB, H⟩ := H (P := P) K
  obtain ⟨U, hU, -⟩ := H hNP hΩ hroot hϱ hsep k hk (a / B) (div_pos ha hB)
    (by field_simp; exact le_rfl) Φ (hs _ (div_pos ha hB))
  refine ⟨U, hU.2.1, plaquetteHolonomy_eq_one_of_levelWilsonAction_le_zero ?_⟩
  let m := (Fintype.card (LatticePlaquette (ι → ZMod (towerSize L P K)) ι) : ℝ)
  let C := 1 + 4 * (1 + Real.pi) * ((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) ^ 2
  have ht : Tendsto (fun ε : ℝ ↦ m * ((C * ε) ^ 2 / 2)) (𝓝[>] 0) (𝓝 0) := by
    have hc : Continuous (fun ε : ℝ ↦ m * ((C * ε) ^ 2 / 2)) := by fun_prop
    simpa using (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
  refine ge_of_tendsto ht ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  have hΨ : MixedCurvatureSmall Ω' ε Ψ := (mixedCurvatureSmall_pullbackMixedField_iff
    hNP (isDomainSequence_truncatedDomains hΩ k) ε Φ).2 (hs ε hε)
  have hprep := exists_levelWilsonAction_le_of_mixedCurvatureSmall (n := n) (ε := ε)
    (hΩ.filter_torusReduce hNP) (by simp [hroot]) hϱ hk
  rw [truncatedDomains_filter_torusReduce hNP] at hprep
  obtain ⟨V, hV, hS⟩ := hprep Ψ hΨ
  have h := hU.2.2 V trivial hV
  rw [domainWilsonAction_univ, domainWilsonAction_univ] at h
  exact h.trans hS

/-- For flat mixed data a single flat minimiser works in every positive window, and
every minimiser, even in a different window, lies on its rooted gauge orbit. -/
theorem exists_minimal_critical_pullbackMixedField_flat (hL : 2 ≤ L) (hNP : N ∣ P)
    (hΩ : IsDomainSequence L N K M ϱ Ω) (hroot : Ω 0 = univ)
    (hϱ : (L : ℝ) * (Fintype.card ι + 4) ≤ ϱ) (hsep : 2 * (Fintype.card ι : ℝ) * L ≤ ϱ)
    {k : ℕ} (hk : k ≤ K) {Φ : MixedField ι n L N K (truncatedDomains Ω k)}
    (hΦ : ∀ i p, IsMixedPlaquette (truncatedDomains Ω k) i p →
      mixedHolonomy (truncatedDomains Ω k) Φ i p = 1) :
    let Ω' := fun j ↦ univ.filter
      (torusReduce ι (towerSize_dvd_towerSize (L := L) hNP K) · ∈ truncatedDomains Ω k j)
    let Ψ := pullbackMixedField hNP (isDomainSequence_truncatedDomains hΩ k) Φ
    ∃ U : LevelField ι n L P K, (∀ p, plaquetteHolonomy (Pi.single · 1) U p = 1) ∧
      ∀ j : ℕ, ∀ e > 0, let R := (domainRegularSet (Pi.single · 1)
        (plaquetteDivergence (A := Matrix n n ℂ) (Pi.single · 1) 1) L (fun _ ↦ e) (fun _ ↦ e)
        Ω' j Set.univ).preimage toUnitaryLevelField
      IsMinimalConfiguration (domainWilsonAction Set.univ) (mixedData Ω') R Ψ U ∧
      IsCriticalConfiguration (fun (W : LevelField ι n L P K) l ↦ (W l : Matrix n n ℂ))
        (domainWilsonAction Set.univ) (mixedData Ω') R Ψ U ∧
      ∀ V, IsMinimalConfiguration (domainWilsonAction Set.univ) (mixedData Ω') R Ψ V →
        ∃ u : (ι → ZMod (towerSize L P K)) → Matrix.specialUnitaryGroup n ℂ,
          (∀ i ≤ K, ∀ z ∈ levelSites L P K Ω' i, u (towerLift L P K i z) = 1) ∧
          V = gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u U := by
  intro Ω' Ψ
  obtain ⟨U, hU, hu⟩ := exists_flat_pullbackMixedField hL hNP hΩ hroot hϱ hsep hk hΦ
  refine ⟨U, hu, ?_⟩
  intro j e he R
  obtain ⟨hm, hc⟩ := isMinimalConfiguration_of_plaquetteHolonomy_eq_one hu hU j he
  refine ⟨hm, hc, fun V hV ↦ ?_⟩
  have hv := hV.2.2 U hm.1 hU
  rw [domainWilsonAction_univ, domainWilsonAction_univ, levelWilsonAction_eq_zero_of_forall hu]
    at hv
  have hs : ((Fintype.card ι : ℝ) + 1) * L ≤ ϱ := by
    refine le_trans ?_ hϱ
    rw [mul_comm]
    gcongr
    norm_num
  obtain ⟨u, hfix, heq⟩ := exists_gaugeTransform_eq_of_mixedData_eq_of_flat
    ((isDomainSequence_truncatedDomains hΩ k).filter_torusReduce hNP) hs hu
    (plaquetteHolonomy_eq_one_of_levelWilsonAction_le_zero hv) (hU.trans hV.2.1.symm)
  refine ⟨u, hfix, funext fun l ↦ heq l ?_⟩
  simp [truncatedDomains, hroot, LatticeLink.Meets]

/-- With at most one direction there are no plaquettes. Every mixed datum is realised
on the cover, and even the entire fibre is one rooted orbit. This gives critical orbit
uniqueness for all thresholds and all cuts, including when later layers are present. -/
theorem exists_minimal_critical_unique_pullbackMixedField_of_subsingleton [Subsingleton ι]
    (hNP : N ∣ P) (hΩ : IsDomainSequence L N K M ϱ Ω) (hroot : Ω 0 = univ)
    (hϱ : (L : ℝ) * (Fintype.card ι + 4) ≤ ϱ)
    {k : ℕ} (hk : k ≤ K) (Φ : MixedField ι n L N K (truncatedDomains Ω k)) :
    let Ω' := fun j ↦ univ.filter
      (torusReduce ι (towerSize_dvd_towerSize (L := L) hNP K) · ∈ truncatedDomains Ω k j)
    let Ψ := pullbackMixedField hNP (isDomainSequence_truncatedDomains hΩ k) Φ
    ∃ U : LevelField ι n L P K,
      (∀ j : ℕ, ∀ e > 0, let R := (domainRegularSet (Pi.single · 1)
        (plaquetteDivergence (A := Matrix n n ℂ) (Pi.single · 1) 1) L (fun _ ↦ e) (fun _ ↦ e)
        Ω' j Set.univ).preimage toUnitaryLevelField
        IsMinimalConfiguration (domainWilsonAction Set.univ) (mixedData Ω') R Ψ U ∧
        IsCriticalConfiguration (fun (W : LevelField ι n L P K) l ↦ (W l : Matrix n n ℂ))
          (domainWilsonAction Set.univ) (mixedData Ω') R Ψ U) ∧
      ∀ V, mixedData Ω' V = Ψ →
        ∃ u : (ι → ZMod (towerSize L P K)) → Matrix.specialUnitaryGroup n ℂ,
          (∀ i ≤ K, ∀ z ∈ levelSites L P K Ω' i, u (towerLift L P K i z) = 1) ∧
          V = gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u U := by
  intro Ω' Ψ
  have hempty {q : ℕ} (p : LatticePlaquette (ι → ZMod q) ι) : False :=
    p.dir1_lt_dir2.ne (Subsingleton.elim _ _)
  obtain ⟨W, hW, -⟩ := exists_levelWilsonAction_le_of_mixedCurvatureSmall
    (ε := 1) hΩ hroot hϱ hk Φ fun _ p _ ↦ (hempty p).elim
  let U : LevelField ι n L P K := fun l ↦
    W ⟨torusReduce ι (towerSize_dvd_towerSize hNP K) l.site, l.dir⟩
  have hu : (fun i b ↦ mixedData Ω' U i b) = Ψ :=
    (mixedData_comp_torusReduce_eq_pullbackMixedField hNP
      (isDomainSequence_truncatedDomains hΩ k) W).trans
      (congrArg (pullbackMixedField hNP (isDomainSequence_truncatedDomains hΩ k)) hW)
  have hflat (V : LevelField ι n L P K) : ∀ p, plaquetteHolonomy (Pi.single · 1) V p = 1 :=
    fun p ↦ (hempty p).elim
  refine ⟨U, fun j _ he ↦ isMinimalConfiguration_of_plaquetteHolonomy_eq_one
    (hflat U) hu j he, fun V hV ↦ ?_⟩
  have hs : ((Fintype.card ι : ℝ) + 1) * L ≤ ϱ := by
    refine le_trans ?_ hϱ
    rw [mul_comm]
    gcongr
    norm_num
  obtain ⟨u, hfix, heq⟩ := exists_gaugeTransform_eq_of_mixedData_eq_of_flat
    ((isDomainSequence_truncatedDomains hΩ k).filter_torusReduce hNP) hs
    (hflat U) (hflat V) (hu.trans hV.symm)
  refine ⟨u, hfix, funext fun l ↦ heq l ?_⟩
  simp [truncatedDomains, hroot, LatticeLink.Meets]

end LatticeGauge.LargeField
