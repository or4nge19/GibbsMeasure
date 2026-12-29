/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.CriticalOrbit
public import GibbsMeasure.Model.LatticeGauge.LargeField.MixedDataLocality

/-!
# The averages of two fields of one orbit, in the axial gauge of the step

D2 at a general domain sequence (`Ω₀ ≠ T`). The region problem of the step creating level `m`
reads no link far from `Ω₀`, so its minimisers are free there, and the source-strength object is the
restriction of `domainStepCritical Ω m` to the links the window reads (the links of level `m + 1`
whose block lies in `Ω_{K-m}`, `domainCoarseSites`). Here two fields of the finest level are gauge
transforms of each other on the links meeting `Ω₀`, by a transformation equal to `1` at the finest
lifts of the sites of every `Λ_j` (CMP 102b (4)): the relation of two critical configurations in
`exists_gaugeTransform_eq_of_isCriticalConfiguration` (`…LargeField.VariationalTheorem`).

* `exists_finestAverage_eq_gaugeTransform_of_meets`: their averages on level `m + 1` are gauge
  transforms of each other on every link with an end point in `Ω_{K-m-1}`, by a transformation equal
  to `1` at the centres of the blocks of `Ω_{K-m}` (`finestAverage_apply_congr_of_meets`,
  `finestAverage_gaugeTransform`).
* `gaugeTransform_domainContourGauge_eq_of_meets`: the axial gauge of the step
  (`domainContourGauge`, CMP 109 (2.3)) makes the two averages EQUAL on every link of level `m + 1`
  whose site lies in a block of `Ω_{K-m}`: the contour variables of a block read only its links
  (`contourGauge_eq_mul_inv_of_eqOn_block`), and a link leaving the domain ends at a site of
  `Λ_{K-m-1}` (separation `ϱ ≥ d + 1`, `mem_levelSites_target_of_mem_domainCoarseSites`), where the
  transformation is `1`.

That `domainStepCritical` is, on those links, the axial gauge of the average of any minimiser, and
is Borel there on the data with (7): `…LargeField.CriticalWindow`.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

namespace LatticeGauge.LargeField

variable {ι n : Type*} [Fintype ι] [LinearOrder ι] [Fintype n] [DecidableEq n] {L N : ℕ}
  [NeZero L] [NeZero N]

attribute [local instance 100] LieRing.ofAssociativeRing

omit [Fintype ι] [LinearOrder ι] [NeZero L] [NeZero N] in
/-- **The finest lift of a block centre of level `m + 1` is the finest lift of its block.** -/
theorem towerLift_succ_torusBlockCenter {K m : ℕ} (hm : m < K) (z : ι → ZMod (towerSize L N m)) :
    towerLift L N K (m + 1) (torusBlockCenter L (towerSize L N m) z) = towerLift L N K m z := by
  have h1 : levelEmbed L N (m + 1) ⟨m, by omega⟩ z = torusBlockCenter L (towerSize L N m) z :=
    levelEmbed_eq_levelCenter (L := L) (N := N) m 1 z
  refine (towerLift_eq_levelEmbed hm _).trans ?_
  rw [towerLift_eq_levelEmbed hm.le z,
    levelEmbed_comp K ⟨m, by omega⟩ ⟨m + 1, by omega⟩ (by simp) z]
  exact congrArg (levelEmbed L N K ⟨m + 1, by omega⟩) h1.symm

/-- **The sites of the blocks of the domain of the step are the sites of `Λ_{K-m}`** of the domains
truncated after the step. -/
theorem mem_levelSites_truncatedDomains_of_mem_domainCoarseSites {K m M : ℕ} {ϱ : ℝ}
    {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))} (hΩ : IsDomainSequence L N K M ϱ Ω)
    (hm : m ≤ K) {z : ι → ZMod (towerSize L N m)} (hz : z ∈ domainCoarseSites Ω m) :
    z ∈ levelSites L N K (truncatedDomains Ω (K - m)) m := by
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hz
  have hΩ' := isDomainSequence_truncatedDomains hΩ (K - m)
  refine (mem_levelSites_towerIndex_iff hΩ' hm x).2 ⟨?_, ?_⟩
  · rw [truncatedDomains_of_le (Nat.zero_le _)]
    exact hΩ.antitone_le (Nat.zero_le _) (Nat.sub_le K m) hx
  · unfold Multiscale.layer
    rw [Nat.findGreatest_eq_iff]
    refine ⟨Nat.sub_le K m, fun _ ↦ ?_, fun j hj _ ↦ ?_⟩
    · rw [truncatedDomains_of_le le_rfl]
      exact hx
    · simp only [truncatedDomains, ite_eq_right (by omega : ¬ j ≤ K - m)]
      exact Finset.notMem_empty x

omit [Fintype ι] [LinearOrder ι] in
/-- **The finest lift of a site of level `i` lies over it.** -/
theorem towerIndex_towerLift {K i : ℕ} (hi : i ≤ K) (z : ι → ZMod (towerSize L N i)) :
    towerIndex L N K i (towerLift L N K i z) = z := by
  rw [towerLift_eq_levelEmbed hi]
  exact towerIndex_levelEmbed K ⟨i, Nat.lt_succ_of_le hi⟩ z

/-- **The sites of level `m + 1` in the blocks of the domain of the step are sites of
`Λ_{K-m-1}`** of the domains truncated after `K - m - 1` steps (a domain is a union of blocks,
`IsDomainSequence.mem_of_towerIndex_eq`). -/
theorem mem_levelSites_succ_of_mem_domainCoarseSites {K m M : ℕ} {ϱ : ℝ}
    {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))} (hΩ : IsDomainSequence L N K M ϱ Ω)
    (hmK : m < K) {x : ι → ZMod (towerSize L N (m + 1))}
    (hx : torusBlockIndex L (towerSize L N m) x ∈ domainCoarseSites Ω m) :
    x ∈ levelSites L N K (truncatedDomains Ω (K - (m + 1))) (m + 1) := by
  obtain ⟨y', hy', hy'x⟩ := Finset.mem_image.1 hx
  have hidx : towerIndex L N K m y' = towerIndex L N K m (towerLift L N K (m + 1) x) := by
    rw [hy'x, ← torusBlockIndex_towerIndex_succ hmK, towerIndex_towerLift hmK]
  have hy : towerLift L N K (m + 1) x ∈ Ω (K - (m + 1)) :=
    hΩ.antitone_le (by omega) (by omega)
      (hΩ.mem_of_towerIndex_eq hmK.le le_rfl (Nat.sub_le K m) hidx hy')
  have hΩ' := isDomainSequence_truncatedDomains hΩ (K - (m + 1))
  have key : towerIndex L N K (m + 1) (towerLift L N K (m + 1) x) ∈
      levelSites L N K (truncatedDomains Ω (K - (m + 1))) (m + 1) := by
    refine (mem_levelSites_towerIndex_iff hΩ' hmK _).2 ⟨?_, ?_⟩
    · rw [truncatedDomains_of_le (Nat.zero_le _)]
      exact hΩ.antitone_le (Nat.zero_le _) (Nat.sub_le K (m + 1)) hy
    · unfold Multiscale.layer
      rw [Nat.findGreatest_eq_iff]
      refine ⟨Nat.sub_le K (m + 1), fun _ ↦ ?_, fun j hj _ ↦ ?_⟩
      · rw [truncatedDomains_of_le le_rfl]
        exact hy
      · simp only [truncatedDomains, ite_eq_right (by omega : ¬ j ≤ K - (m + 1))]
        exact Finset.notMem_empty _
  rwa [towerIndex_towerLift hmK] at key

/-- **A site of level `m + 1` next to a block of the domain of the step, in a block outside it, is a
site of `Λ_{K-m-1}`** of the domains truncated after `K - m` steps: it lies in `Ω_{K-m-1}` by the
separation of the domains (CMP 99 (1985) (1.4), `ϱ ≥ d + 1`,
`IsDomainSequence.mem_of_torusDist_towerIndex_le`) and outside `Ω_{K-m}`. -/
theorem mem_levelSites_target_of_mem_domainCoarseSites {K m M : ℕ} {ϱ : ℝ}
    {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))} (hΩ : IsDomainSequence L N K M ϱ Ω)
    (hϱd : (Fintype.card ι : ℝ) + 1 ≤ ϱ) (hmK : m < K)
    (b : LatticeLink (ι → ZMod (towerSize L N (m + 1))) ι)
    (hb : torusBlockIndex L (towerSize L N m) b.site ∈ domainCoarseSites Ω m)
    (ht : torusBlockIndex L (towerSize L N m) (b.site + Pi.single b.dir 1) ∉
      domainCoarseSites Ω m) :
    b.site + Pi.single b.dir 1 ∈ levelSites L N K (truncatedDomains Ω (K - m)) (m + 1) := by
  obtain ⟨y', hy', hy'x⟩ := Finset.mem_image.1 hb
  have hidx : towerIndex L N K m y' = towerIndex L N K m (towerLift L N K (m + 1) b.site) := by
    rw [hy'x, ← torusBlockIndex_towerIndex_succ hmK, towerIndex_towerLift hmK]
  have hys : towerLift L N K (m + 1) b.site ∈ Ω (K - (m + 1) + 1) := by
    rw [show K - (m + 1) + 1 = K - m by omega]
    exact hΩ.mem_of_towerIndex_eq hmK.le le_rfl (Nat.sub_le K m) hidx hy'
  have hR : torusDist
      (towerIndex L N K (m + 1) (towerLift L N K (m + 1) (b.site + Pi.single b.dir 1)))
      (towerIndex L N K (m + 1) (towerLift L N K (m + 1) b.site)) ≤ 1 := by
    rw [towerIndex_towerLift hmK, towerIndex_towerLift hmK, torusDist_comm]
    exact torusDist_add_single_le _ _
  have hyt : towerLift L N K (m + 1) (b.site + Pi.single b.dir 1) ∈ Ω (K - (m + 1)) := by
    refine hΩ.mem_of_torusDist_towerIndex_le hmK (by omega) hys hR ?_
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have hyt' : towerLift L N K (m + 1) (b.site + Pi.single b.dir 1) ∉ Ω (K - m) := by
    intro h
    refine ht (Finset.mem_image.2 ⟨_, h, ?_⟩)
    rw [← torusBlockIndex_towerIndex_succ hmK, towerIndex_towerLift hmK]
    rfl
  have hΩ' := isDomainSequence_truncatedDomains hΩ (K - m)
  have key : towerIndex L N K (m + 1) (towerLift L N K (m + 1) (b.site + Pi.single b.dir 1)) ∈
      levelSites L N K (truncatedDomains Ω (K - m)) (m + 1) := by
    refine (mem_levelSites_towerIndex_iff hΩ' hmK _).2 ⟨?_, ?_⟩
    · rw [truncatedDomains_of_le (Nat.zero_le _)]
      exact hΩ.antitone_le (Nat.zero_le _) (Nat.sub_le K (m + 1)) hyt
    · unfold Multiscale.layer
      rw [Nat.findGreatest_eq_iff]
      refine ⟨Nat.sub_le K (m + 1), fun _ ↦ ?_, fun j hj _ ↦ ?_⟩
      · rw [truncatedDomains_of_le (by omega : K - (m + 1) ≤ K - m)]
        exact hyt
      · by_cases hjm : j ≤ K - m
        · obtain rfl : j = K - m := by omega
          rw [truncatedDomains_of_le le_rfl]
          exact hyt'
        · simp only [truncatedDomains, ite_eq_right hjm]
          exact Finset.notMem_empty _
  rwa [towerIndex_towerLift hmK] at key

omit [NeZero L] [NeZero N] in
/-- **The averaged contour variable reads only the links of its contours** (`pathHolonomy_congr`
on every contour of `contourFamily q` from `y`; the axial fallback is one of them). -/
theorem specialUnitaryContourLieMean_congr {M : ℕ}
    {U V : LatticeLink (ι → ZMod (L * M)) ι → Matrix.specialUnitaryGroup n ℂ}
    {y : ι → ZMod (L * M)} {q : ι → ℤ}
    (h : ∀ Γ ∈ contourFamily q, ∀ l ∈ pathLinks (Pi.single · 1) y Γ, U l = V l) :
    specialUnitaryContourLieMean U y q = specialUnitaryContourLieMean V y q := by
  have hfam : (fun Γ : contourFamily q ↦ ((pathHolonomy (Pi.single · 1) (toUnitaryField U) y Γ :
      unitary (Matrix n n ℂ)) : Matrix n n ℂ)) =
      fun Γ : contourFamily q ↦ ((pathHolonomy (Pi.single · 1) (toUnitaryField V) y Γ :
        unitary (Matrix n n ℂ)) : Matrix n n ℂ) :=
    funext fun Γ ↦ congrArg (fun W : unitary (Matrix n n ℂ) ↦ (W : Matrix n n ℂ))
      (pathHolonomy_congr fun l hl ↦
        congrArg Matrix.specialUnitaryGroup.toUnitary (h Γ Γ.2 l hl))
  by_cases hD : (fun Γ : contourFamily q ↦ ((pathHolonomy (Pi.single · 1) (toUnitaryField U) y Γ :
      unitary (Matrix n n ℂ)) : Matrix n n ℂ)) ∈
        NormedSpace.lieExpMeanDomain (LieAlgebra.SpecialLinear.sl n ℂ).toSubmodule
  · have hD' := hD
    rw [hfam] at hD'
    refine Subtype.ext ?_
    rw [coe_specialUnitaryContourLieMean_of_mem hD, coe_specialUnitaryContourLieMean_of_mem hD']
    unfold contourLieMean
    exact congrArg _ hfam
  · have hD' := hD
    rw [hfam] at hD'
    rw [specialUnitaryContourLieMean_of_not_mem hD, specialUnitaryContourLieMean_of_not_mem hD']
    exact pathHolonomy_congr fun l hl ↦ h _ (axialWord_mem_contourFamily q) l hl

omit [NeZero N] in
/-- **The contour gauge of a block reads only the links of the block, covariantly** (CMP 109
(2.3) with the covariance (0.6) of the averaged contour variables,
`specialUnitaryContourLieMean_gaugeTransform`): if `V₂ = v • V₁` on the links with both end points
in the block `z` and `v = 1` at the centre of `z`, then `contourGauge V₂ x = contourGauge V₁ x *
(v x)⁻¹` at every site `x` of the block (the contours of `contourFamily` from the centre stay in
the block, `torusBlockIndex_of_mem_pathLinks_axialWord`). -/
theorem contourGauge_eq_mul_inv_of_eqOn_block {M : ℕ} [NeZero M]
    {V₁ V₂ : LatticeLink (ι → ZMod (L * M)) ι → Matrix.specialUnitaryGroup n ℂ}
    {v : (ι → ZMod (L * M)) → Matrix.specialUnitaryGroup n ℂ} {z : ι → ZMod M}
    (hv : v (torusBlockCenter L M z) = 1)
    (hV : ∀ l : LatticeLink (ι → ZMod (L * M)) ι, torusBlockIndex L M l.site = z →
      torusBlockIndex L M (l.site + Pi.single l.dir 1) = z →
      V₂ l = gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) v V₁ l)
    {x : ι → ZMod (L * M)} (hx : torusBlockIndex L M x = z) :
    contourGauge L M V₂ x = contourGauge L M V₁ x * (v x)⁻¹ := by
  by_cases hc : x ∈ Set.range (torusBlockCenter L M)
  · obtain ⟨z', rfl⟩ := hc
    rw [torusBlockIndex_torusBlockCenter] at hx
    subst hx
    rw [contourGauge_torusBlockCenter, contourGauge_torusBlockCenter, hv, inv_one, mul_one]
  · have hxe := torusBlockCenter_torusBlockIndex_add_torusBlockOffset (L := L) (N := M) x
    rw [hx] at hxe
    rw [contourGauge_of_not_mem _ hc, contourGauge_of_not_mem _ hc, hx]
    have hcongr : specialUnitaryContourLieMean V₂ (torusBlockCenter L M z)
        (torusBlockOffset L M x) = specialUnitaryContourLieMean (gaugeTransform LatticeLink.site
          (LatticeLink.target (Pi.single · 1)) v V₁) (torusBlockCenter L M z)
          (torusBlockOffset L M x) := by
      refine specialUnitaryContourLieMean_congr fun Γ hΓ l hl ↦ ?_
      obtain ⟨o, ho, -, rfl⟩ := mem_contourFamily.1 hΓ
      have h := torusBlockIndex_of_mem_pathLinks_axialWord ho z
        (fun ν ↦ torusBlockOffset_mem_box x ν) hl
      exact hV l h.1 h.2
    rw [hcongr, specialUnitaryContourLieMean_gaugeTransform, hv, one_mul, sum_zsmul_single_one,
      hxe]

omit [Fintype ι] [LinearOrder ι] [Fintype n] [DecidableEq n] [NeZero L] [NeZero N] in
/-- **A gauge transform read on a link is unchanged** when the field is moved by `v` on the link
and the gauge by `v⁻¹` at both end points. -/
theorem gaugeTransform_apply_eq_of_eq_mul_inv {S Lk G : Type*} [Group G] {src tgt : Lk → S}
    {g₁ g₂ v : S → G} {V₁ V₂ : Lk → G} {b : Lk}
    (hs : g₂ (src b) = g₁ (src b) * (v (src b))⁻¹) (ht : g₂ (tgt b) = g₁ (tgt b) * (v (tgt b))⁻¹)
    (hV : V₂ b = gaugeTransform src tgt v V₁ b) :
    gaugeTransform src tgt g₂ V₂ b = gaugeTransform src tgt g₁ V₁ b := by
  simp only [gaugeTransform_apply] at hV ⊢
  rw [hs, ht, hV]
  group

/-- **The averages of two fields of one orbit are gauge transforms of each other near the domain**
(D2 at a general domain sequence): on a domain sequence with separation `ϱ ≥ L`, let `U₂` be the
transform of `U₁` by `u` on the links meeting `Ω₀`, with `u = 1` at the finest lifts of the sites of
every `Λ_j` of the domains truncated after `K - m` steps (CMP 102b (4)). Then the averages on level
`m + 1` agree, up to a gauge transformation `v` equal to `1` at the centres of the blocks of
`Ω_{K-m}` and at the sites of level `m + 1` of `Λ_{K-m-1}`, on every link of level `m + 1` with an
end point in `Λ_{K-m-1}` of the domains truncated after `K - m - 1` steps (all of `Ω_{K-m-1}` at
level `m + 1`). -/
theorem exists_finestAverage_eq_gaugeTransform_of_meets {K m M : ℕ} {ϱ : ℝ}
    (hmK : m < K) {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))}
    (hΩ : IsDomainSequence L N K M ϱ Ω) (hϱ : (L : ℝ) ≤ ϱ) {U₁ U₂ : LevelField ι n L N K}
    {u : (ι → ZMod (towerSize L N K)) → Matrix.specialUnitaryGroup n ℂ}
    (hu : ∀ i ≤ K, ∀ z ∈ levelSites L N K (truncatedDomains Ω (K - m)) i,
      u (towerLift L N K i z) = 1)
    (hl : ∀ l : LatticeLink (ι → ZMod (towerSize L N K)) ι,
      l.Meets (Pi.single · 1) (Ω 0 : Set (ι → ZMod (towerSize L N K))) →
        U₂ l = gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u U₁ l) :
    ∃ v : (ι → ZMod (towerSize L N (m + 1))) → Matrix.specialUnitaryGroup n ℂ,
      (∀ z ∈ domainCoarseSites Ω m, v (torusBlockCenter L (towerSize L N m) z) = 1) ∧
      (∀ t ∈ levelSites L N K (truncatedDomains Ω (K - m)) (m + 1), v t = 1) ∧
      ∀ b : LatticeLink (ι → ZMod (towerSize L N (m + 1))) ι,
        b.site ∈ levelSites L N K (truncatedDomains Ω (K - (m + 1))) (m + 1) ∨
          b.target (Pi.single · 1) ∈ levelSites L N K (truncatedDomains Ω (K - (m + 1))) (m + 1) →
        finestAverage L N (m + 1) U₂ b = gaugeTransform LatticeLink.site
          (LatticeLink.target (Pi.single · 1)) v (finestAverage L N (m + 1) U₁) b := by
  refine ⟨u ∘ towerLift L N K (m + 1), fun z hz ↦ ?_, fun t ht ↦ hu (m + 1) hmK t ht,
    fun b hb ↦ ?_⟩
  · exact (congrArg u (towerLift_succ_torusBlockCenter hmK z)).trans
      (hu m hmK.le z (mem_levelSites_truncatedDomains_of_mem_domainCoarseSites hΩ hmK.le hz))
  · have hΩ' := isDomainSequence_truncatedDomains hΩ (K - (m + 1))
    have hloc := finestAverage_apply_congr_of_meets hΩ' hϱ (i := m + 1) (by omega) hb
      (U := U₂) (U' := gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u U₁)
      fun l hl' ↦ hl l (by rwa [truncatedDomains_of_le (Nat.zero_le _)] at hl')
    rw [hloc]
    exact congrFun (finestAverage_gaugeTransform (by omega : m + 1 ≤ K) u U₁) b

/-- **The axial gauge of the step makes the averages of two fields of one orbit EQUAL on the links
read by the window** (D2 at a general domain sequence): with the hypotheses of
`exists_finestAverage_eq_gaugeTransform_of_meets` and the separation `ϱ ≥ d + 1` of the domains (a
condition of this argument, not of the source), the averages on level `m + 1`, put into the contour
gauge of the step on the blocks of `Ω_{K-m}` (`domainContourGauge`, CMP 109 (2.3)), agree on every
link of level `m + 1` whose site lies in a block of `Ω_{K-m}` (`domainCoarseSites`; the links read
by `domainStepWindow`). -/
theorem gaugeTransform_domainContourGauge_eq_of_meets {K m M : ℕ} {ϱ : ℝ}
    (hmK : m < K) {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))}
    (hΩ : IsDomainSequence L N K M ϱ Ω) (hϱ : (L : ℝ) ≤ ϱ)
    (hϱd : (Fintype.card ι : ℝ) + 1 ≤ ϱ) {U₁ U₂ : LevelField ι n L N K}
    {u : (ι → ZMod (towerSize L N K)) → Matrix.specialUnitaryGroup n ℂ}
    (hu : ∀ i ≤ K, ∀ z ∈ levelSites L N K (truncatedDomains Ω (K - m)) i,
      u (towerLift L N K i z) = 1)
    (hl : ∀ l : LatticeLink (ι → ZMod (towerSize L N K)) ι,
      l.Meets (Pi.single · 1) (Ω 0 : Set (ι → ZMod (towerSize L N K))) →
        U₂ l = gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u U₁ l)
    (b : LatticeLink (ι → ZMod (towerSize L N (m + 1))) ι)
    (hb : torusBlockIndex L (towerSize L N m) b.site ∈ domainCoarseSites Ω m) :
    gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1))
        (domainContourGauge L N Ω m fun b' ↦ finestAverage L N (m + 1) U₂ b')
        (fun b' ↦ finestAverage L N (m + 1) U₂ b') b =
      gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1))
        (domainContourGauge L N Ω m fun b' ↦ finestAverage L N (m + 1) U₁ b')
        (fun b' ↦ finestAverage L N (m + 1) U₁ b') b := by
  obtain ⟨v, hvc, hvt, hV⟩ := exists_finestAverage_eq_gaugeTransform_of_meets hmK hΩ hϱ hu hl
  have hg (x : ι → ZMod (towerSize L N (m + 1)))
      (hx : torusBlockIndex L (towerSize L N m) x ∈ domainCoarseSites Ω m) :
      domainContourGauge L N Ω m (fun b' ↦ finestAverage L N (m + 1) U₂ b') x =
        domainContourGauge L N Ω m (fun b' ↦ finestAverage L N (m + 1) U₁ b') x * (v x)⁻¹ := by
    unfold domainContourGauge
    rw [ite_eq_left hx, ite_eq_left hx]
    exact contourGauge_eq_mul_inv_of_eqOn_block (hvc _ hx) (fun l hl₁ _ ↦ hV l (Or.inl
      (mem_levelSites_succ_of_mem_domainCoarseSites hΩ hmK (hl₁ ▸ hx)))) rfl
  have hgt : domainContourGauge L N Ω m (fun b' ↦ finestAverage L N (m + 1) U₂ b')
      (LatticeLink.target (Pi.single · 1) b) = domainContourGauge L N Ω m
        (fun b' ↦ finestAverage L N (m + 1) U₁ b') (LatticeLink.target (Pi.single · 1) b) *
        (v (LatticeLink.target (Pi.single · 1) b))⁻¹ := by
    by_cases ht : torusBlockIndex L (towerSize L N m)
        (LatticeLink.target (X := ι → ZMod (towerSize L N (m + 1))) (Pi.single · 1) b) ∈
          domainCoarseSites Ω m
    · exact hg _ ht
    · have h1 : v (LatticeLink.target (Pi.single · 1) b) = 1 :=
        hvt _ (mem_levelSites_target_of_mem_domainCoarseSites hΩ hϱd hmK b hb ht)
      rw [h1, inv_one, mul_one]
      unfold domainContourGauge
      rw [ite_eq_right ht, ite_eq_right ht]
  exact gaugeTransform_apply_eq_of_eq_mul_inv (hg b.site hb) hgt
    (hV b (Or.inl (mem_levelSites_succ_of_mem_domainCoarseSites hΩ hmK hb)))

end LatticeGauge.LargeField
