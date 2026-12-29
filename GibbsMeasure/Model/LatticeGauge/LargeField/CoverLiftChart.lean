/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.CoverDescent
public import GibbsMeasure.Model.LatticeGauge.LargeField.CriticalCoverChart
public import GibbsMeasure.Model.LatticeGauge.LargeField.MixedDataSubmersion
public import GibbsMeasure.Model.LatticeGauge.LargeField.NestedMinimum

/-!
# The criticality lift along a cover of the tower, in exponential charts

The instance of `isCriticalConfiguration_comp_of_specialUnitary_cover` at a cover
`(ℤ/L^K P)^ι → (ℤ/L^K N)^ι` of the tower, `N ∣ P`: the links pull back by `torusReduce`, the
deck group is the kernel of the reduction acting by translation, the data are the mixed data of a
domain sequence and of its pull-back (`LargeField.pullbackMixedField`), the action is the Wilson
action on the torus and the class is that of Bałaban's `D⋆ ∂U` at the threshold `e`.

* `LargeField.isCriticalConfiguration_comp_torusReduce`: the pull-back of a critical
  configuration is critical, given that the mixed data of the cover have a strict derivative at
  the pull-back in the exponential chart, onto in the logarithmic chart of the data;
* `LargeField.exists_minimal_critical_unique_of_torusReduce_of_hasStrictFDerivAt`: the descent
  `LargeField.exists_minimal_critical_unique_of_torusReduce` with its premise `hlift` discharged
  from that strict derivative.
* `LargeField.exists_isCriticalConfiguration_comp_torusReduce_truncatedDomains` proves the lift
  on truncated domains at small thresholds uniformly in the torus, cover and depth.
-/

@[expose] public section

open Filter Topology Finset Matrix.specialUnitaryGroup
open scoped Matrix.Norms.L2Operator

namespace LatticeGauge

open Abelian

namespace LargeField

/-- **The criticality lift along a cover of the tower** (the instance of
`isCriticalConfiguration_comp_of_specialUnitary_cover` at the objects of
`exists_minimal_critical_unique_of_torusReduce`): for a domain sequence `Ω` and `N ∣ P`, the
pull-back by the reduction of a critical configuration `U` of the action on the torus, in the class
of Bałaban's `D⋆ ∂U` at the threshold `e`, with the mixed data `Φ`, is critical on the torus over
`P` with the pulled-back data, provided the mixed data of the pulled-back domains in the
exponential chart `x ↦ (exp (i x l) U(π l))_l` have a strict derivative `D₀` at `0` whose
logarithmic part `x ↦ (-i Φ'⋆ D₀ x)₀` is onto. The deck group is the kernel of the reduction
(`exists_eq_intCast_pow_mul_mul_of_torusReduce_eq_zero`, `finestAverage_comp_add_intCast`), links
and retained bonds lift (`Multiscale.exists_torusReduce_eq`,
`mem_retainedBonds_filter_torusReduce_iff`), the data are natural (`mixedData_comp_torusReduce`)
and the class is open (`isOpen_domainRegularSet`). -/
theorem isCriticalConfiguration_comp_torusReduce {ι n : Type*} [Fintype ι] [LinearOrder ι]
    [Fintype n] [DecidableEq n] {L N K M P : ℕ} [NeZero L] [NeZero N] [NeZero P] {ϱ : ℝ}
    {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))} (hNP : N ∣ P)
    (hΩ : IsDomainSequence L N K M ϱ Ω) (k : ℕ) (Φ : MixedField ι n L N K Ω) (e : ℝ)
    {U : LevelField ι n L N K}
    (hU : IsCriticalConfiguration (fun (W : LevelField ι n L N K) l ↦ (W l : Matrix n n ℂ))
      (domainWilsonAction (Set.univ : Set (ι → ZMod (towerSize L N K)))) (mixedData Ω)
      ((domainRegularSet (Pi.single · 1)
        (plaquetteDivergence (A := Matrix n n ℂ) (Pi.single · 1) 1) L (fun _ ↦ e) (fun _ ↦ e)
        Ω k Set.univ).preimage toUnitaryLevelField) Φ U)
    (hsurj : ∃ D₀ : (LatticeLink (ι → ZMod (towerSize L P K)) ι →
        Matrix.tracelessSelfAdjoint n) →L[ℝ] ((i : Fin (K + 1)) →
          ↥(retainedBonds L P K
            (fun j ↦ univ.filter (torusReduce ι (towerSize_dvd_towerSize hNP K) · ∈ Ω j)) i) →
          Matrix n n ℂ),
      HasStrictFDerivAt (fun (x : LatticeLink (ι → ZMod (towerSize L P K)) ι →
          Matrix.tracelessSelfAdjoint n) i b ↦
        (mixedData (fun j ↦ univ.filter (torusReduce ι (towerSize_dvd_towerSize hNP K) · ∈ Ω j))
          (fun l ↦ expTracelessPart (Matrix.tracelessToSelfAdjoint n (x l)) *
            U ⟨torusReduce ι (towerSize_dvd_towerSize hNP K) l.site, l.dir⟩) i b :
          Matrix n n ℂ)) D₀ 0 ∧
      Function.Surjective fun (x : LatticeLink (ι → ZMod (towerSize L P K)) ι →
          Matrix.tracelessSelfAdjoint n) (i : Fin (K + 1)) b ↦
        Matrix.tracelessPart n (selfAdjointPartL ℝ (Matrix n n ℂ) ((-Complex.I) •
          (star (pullbackMixedField hNP hΩ Φ i b : Matrix n n ℂ) * D₀ x i b)))) :
    IsCriticalConfiguration (fun (W : LevelField ι n L P K) l ↦ (W l : Matrix n n ℂ))
      (domainWilsonAction (Set.univ : Set (ι → ZMod (towerSize L P K))))
      (mixedData (fun j ↦ univ.filter (torusReduce ι (towerSize_dvd_towerSize hNP K) · ∈ Ω j)))
      ((domainRegularSet (Pi.single · 1)
        (plaquetteDivergence (A := Matrix n n ℂ) (Pi.single · 1) 1) L (fun _ ↦ e) (fun _ ↦ e)
        (fun j ↦ univ.filter (torusReduce ι (towerSize_dvd_towerSize hNP K) · ∈ Ω j)) k
        Set.univ).preimage toUnitaryLevelField)
      (pullbackMixedField hNP hΩ Φ)
      (fun l ↦ U ⟨torusReduce ι (towerSize_dvd_towerSize hNP K) l.site, l.dir⟩) := by
  classical
  obtain ⟨F, hFd, hFS⟩ := exists_differentiable_domainWilsonAction (ι := ι) (n := n) (L := L)
    (N := P) (m := K) (Set.univ : Set (ι → ZMod (towerSize L P K)))
  choose lift hlift using fun (i : ℕ) (y : ι → ZMod (towerSize L N i)) ↦
    Multiscale.exists_torusReduce_eq (ι := ι) (towerSize_dvd_towerSize (L := L) hNP i) y
  choose Y hY using fun (d : (torusReduce ι (towerSize_dvd_towerSize (L := L) hNP K)).ker) ↦
    exists_eq_intCast_pow_mul_mul_of_torusReduce_eq_zero hNP K (AddMonoidHom.mem_ker.1 d.2)
  have hRo : IsOpen ((domainRegularSet (Pi.single · 1)
      (plaquetteDivergence (A := Matrix n n ℂ) (Pi.single · 1) 1) L (fun _ ↦ e) (fun _ ↦ e)
      Ω k Set.univ).preimage (toUnitaryLevelField (ι := ι) (n := n) (L := L) (N := N) (m := K))) :=
    (isOpen_domainRegularSet (X := ι → ZMod (towerSize L N K)) (A := Matrix n n ℂ)
      (Pi.single · 1) (continuous_plaquetteDivergence (Pi.single · 1) 1) L _ _ _ k _).preimage
      (continuous_pi fun l ↦
        Matrix.specialUnitaryGroup.isEmbedding_toUnitary.continuous.comp (continuous_apply l))
  refine isCriticalConfiguration_comp_of_specialUnitary_cover
    (M' := mixedData (fun j ↦ univ.filter (torusReduce ι (towerSize_dvd_towerSize hNP K) · ∈ Ω j)))
    (V' := pullbackMixedField hNP hΩ Φ)
    (p := fun l ↦ ⟨torusReduce ι (towerSize_dvd_towerSize hNP K) l.site, l.dir⟩)
    (sΛ := fun l ↦ ⟨lift K l.site, l.dir⟩) (fun ⟨x, μ⟩ ↦ by simp only [hlift])
    (τ := fun (d : (torusReduce ι (towerSize_dvd_towerSize (L := L) hNP K)).ker) l ↦
      ⟨l.site + (d : ι → ZMod (towerSize L P K)), l.dir⟩)
    (fun g h l ↦ by simp only [AddSubgroup.coe_add, add_assoc])
    (fun h l ↦ by simp only [map_add, AddMonoidHom.mem_ker.1 h.2, add_zero]) ?_
    (q := fun i b ↦ ⟨⟨torusReduce ι (towerSize_dvd_towerSize hNP i) b.1.site, b.1.dir⟩,
      (mem_retainedBonds_filter_torusReduce_iff hNP hΩ b.1).1 b.2⟩)
    (sβ := fun i b ↦ ⟨⟨lift i b.1.site, b.1.dir⟩,
      (mem_retainedBonds_filter_torusReduce_iff hNP hΩ _).2 (by simp only [hlift]; exact b.2)⟩)
    ?_
    (σ := fun d i b ↦ ⟨⟨b.1.site + fun σ ↦
      (((L : ℤ) ^ (i : ℕ) * (N * Y d σ) : ℤ) : ZMod (towerSize L P i)), b.1.dir⟩,
      (mem_retainedBonds_filter_torusReduce_add_iff hNP hΩ (Y d) b.1).2 b.2⟩)
    (fun d i b ↦ Subtype.ext (by
      simp only [map_add, torusReduce_intCast_pow_mul_mul hNP i (Y d), add_zero]))
    (fun _ _ ↦ rfl) ?_ (fun W ↦ domainWilsonAction_univ_comp_torusReduce hNP W)
    (fun d W ↦ domainWilsonAction_univ_comp_add W _)
    (fun W ↦ funext fun i ↦ funext fun b ↦ mixedData_comp_torusReduce hNP hΩ W i b) ?_
    (fun W hW ↦ (mem_preimage_domainRegularSet_comp_torusReduce_iff hNP Ω k e W).2 hW) hU
    (hRo.mem_nhds hU.1) hFS (hFd _) hsurj
  · rintro ⟨x₁, μ₁⟩ ⟨x₂, μ₂⟩ h
    simp only [LatticeLink.mk.injEq] at h
    obtain ⟨hx, rfl⟩ := h
    exact ⟨⟨x₂ - x₁, AddMonoidHom.mem_ker.2 (by rw [map_sub, hx, sub_self])⟩, by simp⟩
  · rintro i ⟨⟨x, μ⟩, hb⟩
    exact Subtype.ext (by simp only [hlift])
  · exact Nat.cast_ne_zero.2 (card_pos.2 ⟨0, by simp⟩).ne'
  · intro d W
    funext i b
    have h1 := congrFun (finestAverage_comp_add_intCast (fun σ ↦ (N : ℤ) * Y d σ) W i.is_le) b.1
    have e : (fun l : LatticeLink (ι → ZMod (towerSize L P K)) ι ↦
        W ⟨l.site + (d : ι → ZMod (towerSize L P K)), l.dir⟩) = fun l ↦
          W ⟨l.site + fun σ ↦ (((L : ℤ) ^ K * ((N : ℤ) * Y d σ) : ℤ) : ZMod (towerSize L P K)),
            l.dir⟩ := by
      rw [hY d]
    exact (congrArg (fun X ↦ mixedData
      (fun j ↦ univ.filter (torusReduce ι (towerSize_dvd_towerSize hNP K) · ∈ Ω j)) X i b)
        e).trans h1

open scoped Matrix.Norms.L2Operator in
/-- **Descent of the variational conclusion of CMP 102 (1985) 277, Theorem 1, along a cover of the
torus, with the criticality lift discharged** (`exists_minimal_critical_unique_of_torusReduce` with
its premise `hlift` given by `isCriticalConfiguration_comp_torusReduce`): the same conclusion from
the conclusion on the cover (`hcov`) and, for every threshold of the window and every critical
configuration `U'` of the base, a strict derivative of the mixed data of the cover at the pull-back
of `U'` in the exponential chart whose logarithmic part is onto (`hsurj`, the submersion property
of the data map). This is a REDUCTION on `hcov` and `hsurj`. -/
theorem exists_minimal_critical_unique_of_torusReduce_of_hasStrictFDerivAt {ι n : Type*}
    [Fintype ι] [LinearOrder ι] [Fintype n] [DecidableEq n] {L N K M P : ℕ} [NeZero L] [NeZero N]
    [NeZero P]
    {ϱ : ℝ} {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))} (hNP : N ∣ P)
    (hΩ : IsDomainSequence L N K M ϱ Ω) (hroot : Ω 0 = univ) (hϱ : 2 * Fintype.card ι * L ≤ ϱ)
    (k : ℕ) (Φ : MixedField ι n L N K Ω) {Win : ℝ → Prop} {e₁ e₀ : ℝ} (he₀ : Win e₀)
    (hcov : ∃ W : LevelField ι n L P K,
      IsMinimalConfiguration (domainWilsonAction (Set.univ : Set (ι → ZMod (towerSize L P K))))
        (mixedData (fun j ↦ univ.filter (torusReduce ι (towerSize_dvd_towerSize hNP K) · ∈ Ω j)))
        ((domainRegularSet (Pi.single · 1)
          (plaquetteDivergence (A := Matrix n n ℂ) (Pi.single · 1) 1) L (fun _ ↦ e₁) (fun _ ↦ e₁)
          (fun j ↦ univ.filter (torusReduce ι (towerSize_dvd_towerSize hNP K) · ∈ Ω j)) k
          Set.univ).preimage toUnitaryLevelField)
        (pullbackMixedField hNP hΩ Φ) W ∧
      ∀ e, Win e →
        IsCriticalConfiguration (fun (W' : LevelField ι n L P K) l ↦ (W' l : Matrix n n ℂ))
          (domainWilsonAction (Set.univ : Set (ι → ZMod (towerSize L P K))))
          (mixedData (fun j ↦ univ.filter (torusReduce ι (towerSize_dvd_towerSize hNP K) · ∈ Ω j)))
          ((domainRegularSet (Pi.single · 1)
            (plaquetteDivergence (A := Matrix n n ℂ) (Pi.single · 1) 1) L (fun _ ↦ e) (fun _ ↦ e)
            (fun j ↦ univ.filter (torusReduce ι (towerSize_dvd_towerSize hNP K) · ∈ Ω j)) k
            Set.univ).preimage toUnitaryLevelField)
          (pullbackMixedField hNP hΩ Φ) W ∧
        ∀ W' : LevelField ι n L P K,
          IsCriticalConfiguration (fun (W'' : LevelField ι n L P K) l ↦ (W'' l : Matrix n n ℂ))
            (domainWilsonAction (Set.univ : Set (ι → ZMod (towerSize L P K))))
            (mixedData
              (fun j ↦ univ.filter (torusReduce ι (towerSize_dvd_towerSize hNP K) · ∈ Ω j)))
            ((domainRegularSet (Pi.single · 1)
              (plaquetteDivergence (A := Matrix n n ℂ) (Pi.single · 1) 1) L (fun _ ↦ e)
              (fun _ ↦ e)
              (fun j ↦ univ.filter (torusReduce ι (towerSize_dvd_towerSize hNP K) · ∈ Ω j)) k
              Set.univ).preimage toUnitaryLevelField)
            (pullbackMixedField hNP hΩ Φ) W' →
          ∃ u : (ι → ZMod (towerSize L P K)) → Matrix.specialUnitaryGroup n ℂ,
            (∀ i ≤ K, ∀ z ∈ levelSites L P K
              (fun j ↦ univ.filter (torusReduce ι (towerSize_dvd_towerSize hNP K) · ∈ Ω j)) i,
              u (towerLift L P K i z) = 1) ∧
            W' = gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u W)
    (hsurj : ∀ e, Win e → ∀ U' : LevelField ι n L N K,
      IsCriticalConfiguration (fun (W : LevelField ι n L N K) l ↦ (W l : Matrix n n ℂ))
        (domainWilsonAction (Set.univ : Set (ι → ZMod (towerSize L N K)))) (mixedData Ω)
        ((domainRegularSet (Pi.single · 1)
          (plaquetteDivergence (A := Matrix n n ℂ) (Pi.single · 1) 1) L (fun _ ↦ e) (fun _ ↦ e)
          Ω k Set.univ).preimage toUnitaryLevelField) Φ U' →
      ∃ D₀ : (LatticeLink (ι → ZMod (towerSize L P K)) ι →
          Matrix.tracelessSelfAdjoint n) →L[ℝ] ((i : Fin (K + 1)) →
            ↥(retainedBonds L P K
              (fun j ↦ univ.filter (torusReduce ι (towerSize_dvd_towerSize hNP K) · ∈ Ω j)) i) →
            Matrix n n ℂ),
        HasStrictFDerivAt (fun (x : LatticeLink (ι → ZMod (towerSize L P K)) ι →
            Matrix.tracelessSelfAdjoint n) i b ↦
          (mixedData (fun j ↦ univ.filter (torusReduce ι (towerSize_dvd_towerSize hNP K) · ∈ Ω j))
            (fun l ↦ expTracelessPart (Matrix.tracelessToSelfAdjoint n (x l)) *
              U' ⟨torusReduce ι (towerSize_dvd_towerSize hNP K) l.site, l.dir⟩) i b :
            Matrix n n ℂ)) D₀ 0 ∧
        Function.Surjective fun (x : LatticeLink (ι → ZMod (towerSize L P K)) ι →
            Matrix.tracelessSelfAdjoint n) (i : Fin (K + 1)) b ↦
          Matrix.tracelessPart n (selfAdjointPartL ℝ (Matrix n n ℂ) ((-Complex.I) •
            (star (pullbackMixedField hNP hΩ Φ i b : Matrix n n ℂ) * D₀ x i b)))) :
    ∃ U : LevelField ι n L N K,
      IsMinimalConfiguration (domainWilsonAction (Set.univ : Set (ι → ZMod (towerSize L N K))))
        (mixedData Ω)
        ((domainRegularSet (Pi.single · 1)
          (plaquetteDivergence (A := Matrix n n ℂ) (Pi.single · 1) 1) L (fun _ ↦ e₁) (fun _ ↦ e₁)
          Ω k Set.univ).preimage toUnitaryLevelField) Φ U ∧
      ∀ e, Win e →
        IsCriticalConfiguration (fun (W : LevelField ι n L N K) l ↦ (W l : Matrix n n ℂ))
          (domainWilsonAction (Set.univ : Set (ι → ZMod (towerSize L N K)))) (mixedData Ω)
          ((domainRegularSet (Pi.single · 1)
            (plaquetteDivergence (A := Matrix n n ℂ) (Pi.single · 1) 1) L (fun _ ↦ e) (fun _ ↦ e)
            Ω k Set.univ).preimage toUnitaryLevelField) Φ U ∧
        ∀ U' : LevelField ι n L N K,
          IsCriticalConfiguration (fun (W : LevelField ι n L N K) l ↦ (W l : Matrix n n ℂ))
            (domainWilsonAction (Set.univ : Set (ι → ZMod (towerSize L N K)))) (mixedData Ω)
            ((domainRegularSet (Pi.single · 1)
              (plaquetteDivergence (A := Matrix n n ℂ) (Pi.single · 1) 1) L (fun _ ↦ e)
              (fun _ ↦ e) Ω k Set.univ).preimage toUnitaryLevelField) Φ U' →
          ∃ u : (ι → ZMod (towerSize L N K)) → Matrix.specialUnitaryGroup n ℂ,
            (∀ i ≤ K, ∀ z ∈ levelSites L N K Ω i, u (towerLift L N K i z) = 1) ∧
            U' = gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u U :=
  exists_minimal_critical_unique_of_torusReduce hNP hΩ hroot hϱ k Φ he₀ hcov fun e he U' hU' ↦
    isCriticalConfiguration_comp_torusReduce hNP hΩ k Φ e hU' (hsurj e he U' hU')

/-- On truncated domains, criticality lifts to every finite torus cover at every threshold
below one uniform bound. The class reads the same layers at counts `k` and `K`, so its
plaquette inequalities imply the profile needed by the submersion theorem on the cover. -/
theorem exists_isCriticalConfiguration_comp_torusReduce_truncatedDomains
    {ι n : Type*} [Fintype ι] [LinearOrder ι] [Fintype n] [DecidableEq n]
    {L : ℕ} [NeZero L] (hL : 2 ≤ L) :
    ∃ e₀ > 0, ∀ {N P : ℕ} [NeZero N] [NeZero P] {K M : ℕ} {ϱ : ℝ}
      {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))} (hNP : N ∣ P)
      (hΩ : IsDomainSequence L N K M ϱ Ω), 2 * (Fintype.card ι : ℝ) * L ≤ ϱ →
      ∀ k ≤ K, ∀ (Φ : MixedField ι n L N K (truncatedDomains Ω k)) (e : ℝ), e ≤ e₀ →
      ∀ U : LevelField ι n L N K,
      IsCriticalConfiguration (fun (W : LevelField ι n L N K) l ↦ (W l : Matrix n n ℂ))
        (domainWilsonAction (Set.univ : Set (ι → ZMod (towerSize L N K))))
        (mixedData (truncatedDomains Ω k))
        ((domainRegularSet (Pi.single · 1)
          (plaquetteDivergence (A := Matrix n n ℂ) (Pi.single · 1) 1) L (fun _ ↦ e) (fun _ ↦ e)
          (truncatedDomains Ω k) k Set.univ).preimage toUnitaryLevelField) Φ U →
      let Ω' := fun j ↦ univ.filter
        (torusReduce ι (towerSize_dvd_towerSize (L := L) hNP K) · ∈ truncatedDomains Ω k j)
      IsCriticalConfiguration (fun (W : LevelField ι n L P K) l ↦ (W l : Matrix n n ℂ))
        (domainWilsonAction (Set.univ : Set (ι → ZMod (towerSize L P K)))) (mixedData Ω')
        ((domainRegularSet (Pi.single · 1)
          (plaquetteDivergence (A := Matrix n n ℂ) (Pi.single · 1) 1) L (fun _ ↦ e) (fun _ ↦ e)
          Ω' k Set.univ).preimage toUnitaryLevelField)
        (pullbackMixedField hNP (isDomainSequence_truncatedDomains hΩ k) Φ)
        (fun l ↦ U ⟨torusReduce ι (towerSize_dvd_towerSize hNP K) l.site, l.dir⟩) := by
  obtain ⟨e₀, he₀, H⟩ :=
    exists_hasStrictFDerivAt_mixedData_expTracelessPart_mul_surjective (ι := ι) (n := n) hL
  refine ⟨e₀, he₀, ?_⟩
  intro N P _ _ K M ϱ Ω hNP hΩ hϱ k hk Φ e he U hU Ω'
  have ht := isDomainSequence_truncatedDomains hΩ k
  refine isCriticalConfiguration_comp_torusReduce hNP ht k Φ e hU ?_
  let V : LevelField ι n L P K := fun l ↦
    U ⟨torusReduce ι (towerSize_dvd_towerSize hNP K) l.site, l.dir⟩
  have hbase := hU.1
  rw [← domainRegularSet_truncatedDomains hk] at hbase
  have hV := (mem_preimage_domainRegularSet_comp_torusReduce_iff hNP
    (truncatedDomains Ω k) K e U).2 hbase
  have hprofile (p : LatticePlaquette (ι → ZMod (towerSize L P K)) ι) :
      ‖((plaquetteHolonomy (Pi.single · 1) V p : Matrix.specialUnitaryGroup n ℂ) :
        Matrix n n ℂ) - 1‖ ≤
          max e 0 * levelSpacing L (plaquetteLayer (Pi.single · 1) K Ω' p) ^ 2 := by
    have h := hV.1 p (LatticePlaquette.meets_univ _ _)
    rw [plaquetteHolonomy_toUnitaryLevelField, Matrix.specialUnitaryGroup.coe_toUnitary] at h
    exact h.le.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _))
  have hdata : (fun i b ↦ mixedData Ω' V i b) = pullbackMixedField hNP ht Φ :=
    (mixedData_comp_torusReduce_eq_pullbackMixedField hNP ht U).trans
      (congrArg (pullbackMixedField hNP ht) hU.2.1)
  rw [← hdata]
  exact H P K 1 ϱ Ω' (ht.filter_torusReduce hNP) hϱ V (max e 0) (le_max_right _ _)
    (max_le he he₀.le) hprofile

end LargeField

end LatticeGauge

/-! ### Axiom guards -/

/-- info:
'LatticeGauge.LargeField.isCriticalConfiguration_comp_torusReduce'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.LargeField.isCriticalConfiguration_comp_torusReduce

/-- info:
'LatticeGauge.LargeField.exists_minimal_critical_unique_of_torusReduce_of_hasStrictFDerivAt'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
open LatticeGauge.LargeField in
#print axioms exists_minimal_critical_unique_of_torusReduce_of_hasStrictFDerivAt

/-- info:
'LatticeGauge.LargeField.exists_isCriticalConfiguration_comp_torusReduce_truncatedDomains'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
open LatticeGauge.LargeField in
#print axioms exists_isCriticalConfiguration_comp_torusReduce_truncatedDomains
