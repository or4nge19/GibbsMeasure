/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.CoverCriticalWindow
public import GibbsMeasure.Model.LatticeGauge.LargeField.CoverTangent

/-!
# Descent at fixed geometry

The base period and depth determine one pair of constants for every cover.
For a deck-invariant rooted orbit, descent to the base compares the full action
with the lifted minimum. Criticality descends by testing on lifted curves.
-/

@[expose] public section

open Filter Topology Finset
open scoped Matrix.Norms.L2Operator

namespace LatticeGauge.LargeField

variable {ι n : Type*} [Fintype ι] [LinearOrder ι] [Fintype n] [DecidableEq n] [Nonempty n]
  {L N K : ℕ} [NeZero L] [NeZero N]
local notation "X" => ι → ZMod (towerSize L N K)
local notation "J" => (fun (W : LevelField ι n L N K) l ↦ (W l : Matrix n n ℂ))
local notation "𝓡" => (fun (Ω : ℕ → Finset (X)) (k : ℕ) (e : ℝ) ↦
  Set.preimage (toUnitaryLevelField (ι := ι) (n := n) (L := L) (N := N) (m := K))
    (domainRegularSet (Pi.single · 1) (plaquetteDivergence (A := Matrix n n ℂ)
      (Pi.single · 1) 1) L (fun _ ↦ e) (fun _ ↦ e) Ω k Set.univ))
local notation "𝒜" => (domainWilsonAction (L := L) (N := N) (m := K)
  (ι := ι) (n := n) Set.univ)
local notation "T" => gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1))

open Abelian Matrix.specialUnitaryGroup

omit [Nonempty n] in
/-- A deck-invariant rooted orbit on the exact fibre has a representative from
the base fibre. Stationarity descends with it, without a smallness hypothesis. -/
theorem exists_mixedData_eq_of_gaugeTransform_comp_add
    {M P : ℕ} [NeZero P] {ϱ : ℝ} {Ω : ℕ → Finset (X)} (hNP : N ∣ P)
    (hΩ : IsDomainSequence L N K M ϱ Ω) (hroot : Ω 0 = univ)
    (hs : 2 * (Fintype.card ι : ℝ) * L ≤ ϱ)
    (Φ : MixedField ι n L N K Ω) (U : LevelField ι n L P K) :
    let π := torusReduce ι (towerSize_dvd_towerSize (L := L) hNP K)
    let Ω' := fun j ↦ univ.filter (π · ∈ Ω j)
    let Ψ := pullbackMixedField hNP hΩ Φ
    let F := fun (W : LevelField ι n L P K) i b ↦ mixedData Ω' W i b
    let S := domainWilsonAction (L := L) (N := P) (m := K) (ι := ι) (n := n) Set.univ
    let O := fun V W : LevelField ι n L P K ↦
      ∃ u : (ι → ZMod (towerSize L P K)) → Matrix.specialUnitaryGroup n ℂ,
        (∀ i ≤ K, ∀ z ∈ levelSites L P K Ω' i, u (towerLift L P K i z) = 1) ∧ V = T u W
    F U = Ψ → (∀ d, π d = 0 → O (fun l ↦ U ⟨l.site + d, l.dir⟩) U) →
    ∃ A : LevelField ι n L N K, mixedData Ω A = Φ ∧ O U (fun l ↦ A ⟨π l.site, l.dir⟩) ∧
      S U = (#(univ.filter (π · = 0)) : ℝ) * 𝒜 A ∧
      (IsCriticalConfiguration (fun (W : LevelField ι n L P K) l ↦ (W l : Matrix n n ℂ))
        S F Set.univ Ψ U → IsCriticalConfiguration J 𝒜 (mixedData Ω) Set.univ Φ A) := by
  intro π Ω' Ψ F S O hu hd
  let lift := fun (A : LevelField ι n L N K) (l : LatticeLink (ι → ZMod (towerSize L P K)) ι) ↦
    A ⟨π l.site, l.dir⟩
  let m := (#(univ.filter (π · = 0)) : ℝ)
  have hm : 0 < m := Nat.cast_pos.2 (card_pos.2 ⟨0, by simp [π]⟩)
  have hΩ' : IsDomainSequence L P K 1 ϱ Ω' := hΩ.filter_torusReduce hNP
  have hroot' : Ω' 0 = univ := by simp [Ω', hroot]
  have hF (A) : F (lift A) = Ψ ↔ mixedData Ω A = Φ :=
    (Eq.congr_left (mixedData_comp_torusReduce_eq_pullbackMixedField hNP hΩ A)).trans
      (pullbackMixedField_injective hNP hΩ).eq_iff
  let Z := {x | ∃ i ≤ K, ∃ z ∈ levelSites L P K Ω' i, towerLift L P K i z = x}
  have hZ : Z.Nonempty := by
    obtain ⟨i, hi, hz⟩ := exists_towerIndex_mem_levelSites hΩ' (x := 0) (by simp [hroot'])
    exact ⟨_, i, hi, _, hz, rfl⟩
  have hsZ : ∀ d, π d = 0 → ∀ x ∈ Z, x + d ∈ Z := by
    rintro d hd x ⟨i, hi, z, hz, rfl⟩
    obtain ⟨z', hz', he⟩ := exists_mem_levelSites_towerLift_eq_add hNP hΩ hi hz hd
    exact ⟨i, hi, z', hz', he⟩
  have hrep : ∃ A, O U (lift A) := by
    obtain ⟨A, u, hu, he⟩ := exists_gaugeTransform_comp_torusReduce_of_add
      (towerSize_dvd_towerSize (L := L) hNP K) (W := U) hZ hsZ fun d hd' ↦ by
        obtain ⟨g, hg, he⟩ := hd d hd'
        refine ⟨g, ?_, he⟩
        rintro x ⟨i, hi, z, hz, rfl⟩
        exact hg i hi z hz
    refine ⟨A, u⁻¹, fun i hi z hz ↦ ?_, ?_⟩
    · rw [Pi.inv_apply, hu _ ⟨i, hi, z, hz, rfl⟩, inv_one]
    change U = T u⁻¹ (fun l ↦ A ⟨torusReduce ι (towerSize_dvd_towerSize hNP K) l.site, l.dir⟩)
    rw [← he, gaugeTransform_inv_gaugeTransform]
  have hdata (u : (ι → ZMod (towerSize L P K)) → Matrix.specialUnitaryGroup n ℂ)
      (hu : ∀ i ≤ K, ∀ z ∈ levelSites L P K Ω' i, u (towerLift L P K i z) = 1)
      (A) : F (T u (lift A)) = Ψ ↔ mixedData Ω A = Φ :=
    (Eq.congr_left (mixedData_gaugeTransform_eq_of_towerLift_eq_one hΩ' hroot' hs u _ hu)).trans
      (hF A)
  have hact (u) (A) : S (T u (lift A)) = m * 𝒜 A := by
    unfold S
    rw [domainWilsonAction_gaugeTransform]
    exact domainWilsonAction_univ_comp_torusReduce hNP A
  obtain ⟨A, u, hfix, he⟩ := hrep
  subst U
  have hA := (hdata u hfix A).1 hu
  refine ⟨A, hA, ⟨u, hfix, rfl⟩, hact u A, fun hU ↦ ?_⟩
  exact IsCriticalConfiguration.of_comp (j := J) (S := 𝒜) (U := A) (V := Φ)
    (M := mixedData Ω) (F := fun A ↦ T u (lift A)) hU trivial hA hm.ne' (hact u)
    (fun A' _ hx ↦ ⟨trivial, (hdata u hfix A').2 hx⟩)
    (fun γ hγ ↦ differentiableAt_coe_gaugeTransform LatticeLink.site
      (LatticeLink.target (Pi.single · 1)) u
      (differentiableAt_coe_specialUnitary_comp
        (fun l : LatticeLink (ι → ZMod (towerSize L P K)) ι ↦
          (⟨π l.site, l.dir⟩ : LatticeLink (X) ι)) hγ))

/-- The two tests on every finite cover of a fixed base, for fields whose rooted
orbits are invariant under deck translations. Outside the tight class the second
test needs no competitor at all. Inside it, the competitor need not be regular,
provided its rooted orbit is also invariant. The first variation is normalised
to `-1` both in the kernel of the retained derivative and on an exact curve. -/
theorem exists_descent_of_mixedCurvatureSmall_cover (hL : 2 ≤ L) :
    ∃ a B : ℝ, 0 < a ∧ 1 ≤ B ∧ 4 * (Fintype.card ι : ℝ) ≤ B ∧
      ∀ {M : ℕ} {ϱ : ℝ} {Ω : ℕ → Finset (X)} (hΩ : IsDomainSequence L N K M ϱ Ω),
      Ω 0 = univ → (L : ℝ) * (Fintype.card ι + 4) ≤ ϱ → 2 * (Fintype.card ι : ℝ) * L ≤ ϱ →
      ∀ k ≤ K, ∀ e : ℝ, 0 < e → B * e ≤ a →
      ∀ Φ : MixedField ι n L N K (truncatedDomains Ω k),
      MixedCurvatureSmall (truncatedDomains Ω k) e Φ →
      ∀ {P : ℕ} [NeZero P] (hNP : N ∣ P),
      let π := torusReduce ι (towerSize_dvd_towerSize (L := L) hNP K)
      let Ω' := fun j ↦ univ.filter (π · ∈ truncatedDomains Ω k j)
      let Ψ := pullbackMixedField hNP (isDomainSequence_truncatedDomains hΩ k) Φ
      let F := fun (W : LevelField ι n L P K) i b ↦ mixedData Ω' W i b
      let S := domainWilsonAction (L := L) (N := P) (m := K) (ι := ι) (n := n) Set.univ
      let R := fun x ↦ (domainRegularSet (Pi.single · 1)
        (plaquetteDivergence (A := Matrix n n ℂ) (Pi.single · 1) 1) L (fun _ ↦ x) (fun _ ↦ x)
        (fun j ↦ univ.filter (π · ∈ Ω j)) k Set.univ).preimage
          (toUnitaryLevelField (ι := ι) (n := n) (L := L) (N := P) (m := K))
      let O := fun U V : LevelField ι n L P K ↦
        ∃ u : (ι → ZMod (towerSize L P K)) → Matrix.specialUnitaryGroup n ℂ,
          (∀ i ≤ K, ∀ z ∈ levelSites L P K Ω' i, u (towerLift L P K i z) = 1) ∧ U = T u V
      let D := fun U : LevelField ι n L P K ↦
        ∀ d, π d = 0 → O (fun l ↦ U ⟨l.site + d, l.dir⟩) U
      (∀ U ∈ closure {W ∈ R a | F W = Ψ}, F U = Ψ ∧
        (D U → U ∈ R (B * e) ∨ ∃ W ∈ R (B * e), F W = Ψ ∧ D W ∧ S W < S U)) ∧
      ∀ U ∈ R a, F U = Ψ → D U →
        (U ∉ R (B * e) ∨ ∃ V, F V = Ψ ∧ D V ∧ S V ≤ S U ∧ ¬ O U V) →
        let ψ := fun (x : LatticeLink (ι → ZMod (towerSize L P K)) ι →
          Matrix.tracelessSelfAdjoint n) l ↦
            expTracelessPart (Matrix.tracelessToSelfAdjoint n (x l)) * U l
        (∃ v, fderiv ℝ (fun x i b ↦ (F (ψ x) i b : Matrix n n ℂ)) 0 v = 0 ∧
          fderiv ℝ (S ∘ ψ) 0 v = -1) ∧
        ∃ γ : ℝ → LevelField ι n L P K, γ 0 = U ∧
          (∀ᶠ t in 𝓝 0, γ t ∈ R a ∧ F (γ t) = Ψ) ∧
          DifferentiableAt ℝ (fun t l ↦ (γ t l : Matrix n n ℂ)) 0 ∧
          HasDerivAt (fun t ↦ S (γ t)) (-1) 0 := by
  obtain ⟨b, hb, H⟩ :=
    exists_isMinimalConfiguration_of_critical_fixed (ι := ι) (n := n) (N := N) K hL
  obtain ⟨c, hc, G⟩ := exists_mixedData_eq_of_mem_closure (ι := ι) (n := n) hL
  obtain ⟨r, hr, Hm⟩ :=
    exists_minimal_critical_of_mixedCurvatureSmall_fixed (ι := ι) (n := n) hL
  obtain ⟨B₀, -, Hm⟩ := Hm (N := N) K
  obtain ⟨q, hq, Hq⟩ :=
    exists_mem_ker_fderiv_of_not_isCriticalConfiguration (ι := ι) (n := n) hL
  let a := min b (min c (min r q))
  let B := max B₀ (max 1 (4 * (Fintype.card ι : ℝ)))
  have hb' : a ≤ b := min_le_left _ _
  have hc' : a ≤ c := (min_le_right _ _).trans (min_le_left _ _)
  have hrq : a ≤ min r q := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨hr', hq'⟩ := le_min_iff.mp hrq
  refine ⟨a, B, lt_min hb (lt_min hc (lt_min hr hq)), (le_max_left _ _).trans (le_max_right _ _),
    (le_max_right _ _).trans (le_max_right _ _), ?_⟩
  intro M ϱ Ω hΩ hroot hϱ hs k hk e he he' Φ hΦ P _ hNP π Ω' Ψ F S R O D
  have ht := isDomainSequence_truncatedDomains hΩ k
  have ht0 := (truncatedDomains_of_le (Ω := Ω) (Nat.zero_le k)).trans hroot
  have hsep : ((Fintype.card ι : ℝ) + 1) * L ≤ ϱ := by
    rw [mul_comm] at hϱ
    exact (mul_le_mul_of_nonneg_right (by linarith : (Fintype.card ι : ℝ) + 1 ≤
      Fintype.card ι + 4) (by positivity)).trans hϱ
  have hcrit := H ht ht0 hsep hs k a hb' Φ
  have hbe : B₀ * e ≤ B * e := mul_le_mul_of_nonneg_right (le_max_left _ _) he.le
  obtain ⟨W, hw, hw'⟩ := Hm hΩ hroot hϱ hs k hk e he (hbe.trans (he'.trans hr')) Φ hΦ
  let lift := fun (A : LevelField ι n L N K) (l : LatticeLink (ι → ZMod (towerSize L P K)) ι) ↦
    A ⟨π l.site, l.dir⟩
  let m := (#(univ.filter (π · = 0)) : ℝ)
  have hm : 0 < m := Nat.cast_pos.2 (card_pos.2 ⟨0, by simp [π]⟩)
  have hlift : S (lift W) = m * 𝒜 W := domainWilsonAction_univ_comp_torusReduce hNP W
  have hF : F (lift W) = Ψ :=
    (mixedData_comp_torusReduce_eq_pullbackMixedField hNP ht W).trans
      (congrArg (pullbackMixedField hNP ht) hw.2.1)
  have hW : lift W ∈ R (B * e) := by
    have hw₀ := (hw' _ hbe).1.1
    rw [domainRegularSet_truncatedDomains_self] at hw₀
    exact (mem_preimage_domainRegularSet_comp_torusReduce_iff hNP Ω k _ W).2 hw₀
  have hrep := exists_mixedData_eq_of_gaugeTransform_comp_add hNP ht ht0 hs Φ
  have hR (u) (x) (V) : T u V ∈ R x ↔ V ∈ R x :=
    gaugeTransform_mem_preimage_domainRegularSet_iff
      (norm_plaquetteDivergence_gaugeTransform (Pi.single · 1) 1) u V
  have hmin {U} (hu : F U = Ψ) (hd : D U) :
      O U (lift W) ∨ S (lift W) < S U := by
    obtain ⟨A, hA, ⟨u, hfix, hEq⟩, hact, -⟩ := hrep U hu hd
    change S U = m * 𝒜 A at hact
    rw [hact, hlift]
    rcases lt_or_ge (𝒜 W) (𝒜 A) with hlt | hle
    · exact Or.inr (mul_lt_mul_of_pos_left hlt hm)
    rw [domainWilsonAction_univ, domainWilsonAction_univ] at hle
    obtain ⟨g, hg, hg'⟩ := (hcrit W (hw' a (hbe.trans he')).2).2 A hA hle
    refine Or.inl ⟨u * (fun x ↦ g (π x)), ?_, ?_⟩
    · intro i hi z hz
      rw [Pi.mul_apply, hfix i hi z hz, one_mul]
      unfold π
      rw [torusReduce_towerLift hNP hi]
      exact hg i hi _ ((mem_levelSites_filter_torusReduce_iff hNP ht hi z).1 hz)
    · rw [hEq, gaugeTransform_mul, hg']
      exact congrArg (T u) (gaugeTransform_comp_torusReduce
        (towerSize_dvd_towerSize hNP K) g W).symm
  have hcl := G (hΩ.filter_torusReduce hNP) hs hk
    (plaquetteDivergence (A := Matrix n n ℂ) (Pi.single · 1) 1) (fun _ ↦ a) (fun _ ↦ a)
    (fun _ ↦ hc')
  rw [truncatedDomains_filter_torusReduce hNP] at hcl
  constructor
  · intro U hu
    have hU : F U = Ψ := hcl Ψ U hu
    refine ⟨hU, fun hd ↦ ?_⟩
    rcases hmin hU hd with ⟨u, -, rfl⟩ | hlt
    · exact Or.inl ((hR u _ _).2 hW)
    refine Or.inr ⟨_, hW, hF, ?_, hlt⟩
    intro d hd'
    exact ⟨1, fun _ _ _ _ ↦ rfl, by simp only [lift, map_add, hd', add_zero, gaugeTransform_one]⟩
  intro U hu hu' hd hbad ψ
  let J' := fun (V : LevelField ι n L P K) l ↦ (V l : Matrix n n ℂ)
  have hn : ¬ IsCriticalConfiguration J' S F Set.univ Ψ U := by
    intro hU
    obtain ⟨A, -, ⟨u, -, hEq⟩, hact, hca⟩ := hrep U hu' hd
    have haR := (mem_preimage_domainRegularSet_comp_torusReduce_iff hNP Ω k a A).1
      ((hR u a (lift A)).1 (hEq ▸ hu))
    have hcrit' := hcrit
    rw [domainRegularSet_truncatedDomains_self] at hcrit'
    have hle : S U ≤ S (lift W) := by
      change S U = m * 𝒜 A at hact
      rw [hact, hlift]
      have hA := (hca hU).mono (Set.subset_univ _) haR
      exact mul_le_mul_of_nonneg_left ((hcrit' A hA).1.2.2 W trivial hw.2.1) hm.le
    obtain ⟨v, hv, heq⟩ := (hmin hu' hd).resolve_right (not_lt.mpr hle)
    rcases hbad with hbad | ⟨V, hV, hdV, hVU, hne⟩
    · exact hbad (heq.symm ▸ (hR v _ _).2 hW)
    obtain ⟨w, hw, hew⟩ := (hmin hV hdV).resolve_right (not_lt.mpr (hVU.trans hle))
    refine hne ⟨v * w⁻¹, fun i hi z hz ↦ ?_, ?_⟩
    · rw [Pi.mul_apply, Pi.inv_apply, hv i hi z hz, hw i hi z hz, inv_one, mul_one]
    rw [hew, gaugeTransform_mul, gaugeTransform_inv_gaugeTransform, heq]
  have hv := Hq (hΩ.filter_torusReduce hNP) hs hk (fun _ ↦ a) (fun _ ↦ a) (fun _ ↦ hq')
  rw [truncatedDomains_filter_torusReduce hNP] at hv
  obtain ⟨v, γ, h0, hγ, hj, hder⟩ :=
    hv U hu (show ¬ IsCriticalConfiguration J' S F Set.univ (F U) U by rwa [hu']) (-1)
  exact ⟨v, γ, h0, hγ.mono (fun _ h ↦ ⟨h.1, h.2.trans hu'⟩), hj, hder⟩

/-- The outer radius and the inner loss can be chosen before the domains,
cut and datum. A configuration on the boundary of the exact fibre cannot
tie the minimum outside the inner window. -/
theorem exists_descent_of_mixedCurvatureSmall_fixed (hL : 2 ≤ L) :
    ∃ a B : ℝ, 0 < a ∧ 1 ≤ B ∧ 4 * (Fintype.card ι : ℝ) ≤ B ∧
      ∀ {M : ℕ} {ϱ : ℝ} {Ω : ℕ → Finset (X)}, IsDomainSequence L N K M ϱ Ω → Ω 0 = univ →
      (L : ℝ) * (Fintype.card ι + 4) ≤ ϱ → 2 * (Fintype.card ι : ℝ) * L ≤ ϱ →
      ∀ k ≤ K, ∀ e : ℝ, 0 < e → B * e ≤ a →
      ∀ Φ : MixedField ι n L N K (truncatedDomains Ω k),
      MixedCurvatureSmall (truncatedDomains Ω k) e Φ →
      let F := fun (W : LevelField ι n L N K) i b ↦ mixedData (truncatedDomains Ω k) W i b
      (∀ U ∈ closure {W ∈ 𝓡 Ω k a | F W = Φ}, (U ∈ 𝓡 Ω k (B * e) ∧ F U = Φ) ∨
        ∃ W ∈ 𝓡 Ω k a, F W = Φ ∧ 𝒜 W < 𝒜 U) ∧
      ∀ U ∈ 𝓡 Ω k a, F U = Φ → ∀ V ∈ 𝓡 Ω k (B * e), F V = Φ → 𝒜 V ≤ 𝒜 U →
        (¬ ∃ u : (X) → Matrix.specialUnitaryGroup n ℂ,
          (∀ i ≤ K, ∀ z ∈ levelSites L N K (truncatedDomains Ω k) i,
            u (towerLift L N K i z) = 1) ∧ U = T u V) →
        ∃ γ : ℝ → LevelField ι n L N K, γ 0 = U ∧
          (∀ᶠ t in 𝓝 0, γ t ∈ 𝓡 Ω k a ∧ F (γ t) = Φ) ∧
          DifferentiableAt ℝ (fun t ↦ J (γ t)) 0 ∧
          ∃ d ≠ (0 : ℝ), HasDerivAt (fun t ↦ 𝒜 (γ t)) d 0 := by
  obtain ⟨a, B, ha, hB, hd, H⟩ := exists_descent_of_mixedCurvatureSmall_cover
    (ι := ι) (n := n) (N := N) (K := K) hL
  refine ⟨a, B, ha, hB, hd, ?_⟩
  intro M ϱ Ω hΩ hroot hϱ hs k hk e he he' Φ hΦ F
  have test := H hΩ hroot hϱ hs k hk e he he' Φ hΦ (dvd_refl N)
  have ht := isDomainSequence_truncatedDomains hΩ k
  obtain ⟨W, hw, -⟩ := exists_levelWilsonAction_le_of_mixedCurvatureSmall hΩ hroot hϱ hk Φ hΦ
  have hψ := mixedData_comp_torusReduce_eq_pullbackMixedField (dvd_refl N) ht W
  rw [hw] at hψ
  have hπ (x : X) : torusReduce ι (towerSize_dvd_towerSize (L := L) (dvd_refl N) K) x = x := by
    funext μ
    apply ZMod.val_injective _
    rw [val_torusReduce, Nat.mod_eq_of_lt (ZMod.val_lt _)]
  have hid (s : Finset (X)) : univ.filter (· ∈ s) = s := by ext; simp
  have hΩf : (fun j ↦ univ.filter (torusReduce ι
      (towerSize_dvd_towerSize (L := L) (dvd_refl N) K) · ∈ truncatedDomains Ω k j)) =
      truncatedDomains Ω k := by
    funext j
    simp only [hπ, hid]
  dsimp only at test
  rw [← hψ, hΩf] at test
  simp only [hπ, hid] at test
  rw [hw] at test
  have hD (U : LevelField ι n L N K) : ∀ d : X, d = 0 →
      ∃ u : (X) → Matrix.specialUnitaryGroup n ℂ,
        (∀ i ≤ K, ∀ z ∈ levelSites L N K (truncatedDomains Ω k) i,
          u (towerLift L N K i z) = 1) ∧
          (fun l : LatticeLink (X) ι ↦ U ⟨l.site + d, l.dir⟩) = T u U := by
    rintro _ rfl
    exact ⟨1, fun _ _ _ _ ↦ rfl, by simp [gaugeTransform_one]⟩
  constructor
  · intro U hu
    obtain ⟨hU, h⟩ := test.1 U hu
    rcases h (hD U) with ht | ⟨V, hv, hv', -, hlt⟩
    · exact Or.inl ⟨ht, hU⟩
    exact Or.inr ⟨V, domainRegularSet_mono (fun _ ↦ he') (fun _ ↦ he') _ hv, hv', hlt⟩
  intro U hu hu' V _ hv hle hn
  obtain ⟨-, γ, h0, hγ, hj, hder⟩ :=
    test.2 U hu hu' (hD U) (Or.inr ⟨V, hv, hD V, hle, hn⟩)
  exact ⟨γ, h0, hγ, hj, -1, by norm_num, hder⟩

end LatticeGauge.LargeField
