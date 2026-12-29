/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.AxialEstimateDomainRegime
public import GibbsMeasure.Model.LatticeGauge.LargeField.RelativeAxialGaugeUniqueness
public import GibbsMeasure.Model.LatticeGauge.LargeField.SeamDomain
public import GibbsMeasure.Model.LatticeGauge.SmallFieldStepRegularClass

/-!
# The relative axial representative at the start of the depth induction

A plaquette of a level average can straddle several blocks of the next level. Pulling
all four corners back to the same domain gives the plaquette hypothesis of the relative
axial gauge. Its strict comparison at the finest level controls every link when the
root is the full torus.
-/

@[expose] public section

open Finset
open scoped Matrix.Norms.L2Operator

namespace LatticeGauge.LargeField

variable {ι n : Type*} [Fintype ι] [LinearOrder ι] [Fintype n] [DecidableEq n]
  {L : ℕ} [NeZero L]

local notation "A" => Matrix n n ℂ

/-- Uniform plaquette control over the entire union of domain blocks at each step. -/
theorem exists_isPlaquetteBoundOver_domainCoarseSites_of_mem_domainRegularSet (hL : 2 ≤ L) :
    ∃ ε > 0, ∀ {N K M : ℕ} [NeZero N] {ϱ : ℝ} {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))},
      3 ≤ N → IsDomainSequence L N K M ϱ Ω →
      ∀ {S : (LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) →
          LatticeLink (ι → ZMod (towerSize L N K)) ι → A} {εl : ℕ → ℝ} {α : ℝ},
      0 ≤ α → α ≤ ε → ∀ {U : LevelField ι n L N K},
      toUnitaryLevelField U ∈ domainRegularSet (Pi.single · 1) S L (fun _ ↦ α) εl Ω K Set.univ →
      ∀ m < K, IsPlaquetteBoundOver L (towerSize L N m) ↑(domainCoarseSites Ω m) (2 * α)
        (toUnitaryLevelField (finestAverage L N (m + 1) U)) := by
  obtain ⟨C, ω, hC, hω, H⟩ :=
    exists_norm_plaquetteHolonomy_finestAverage_torusSpecialUnitaryBlockAverageMap_sub_one_le
      (ι := ι) (n := n) hL
  obtain ⟨ε, hε, hsmall⟩ := exists_pos_forall_le_regime_constants C ω 0 hC hω le_rfl
  refine ⟨ε, hε, ?_⟩
  intro N K M _ ϱ Ω hN hΩ S εl α hα hαε U hU m hm p hp
  obtain ⟨hc, hw, -⟩ := hsmall α hα hαε
  have he := coe_plaquetteHolonomy_toUnitaryField (L := L) (N := towerSize L N m)
    (finestAverage L N (m + 1) U) p
  refine (congrArg (fun a : A ↦ ‖a - 1‖) he).trans_le
    ((H N K (m + 1) hm (hN.trans (le_towerSize _)) U α hα hc hw p ?_).trans ?_)
  · intro q hq
    have hu := norm_plaquetteHolonomy_sub_one_le_of_toUnitaryLevelField_mem hΩ hα
      (Set.subset_univ _) hU (Nat.sub_le K (m + 1)) (q := q) fun x hx ↦ by
        obtain ⟨y, hy, heq⟩ := mem_image.1
          (hp _ ((corners_eq p).subset (hq x hx)))
        rw [torusBlockIndex_towerIndex_succ hm] at heq
        exact hΩ.antitone_le (by omega) (Nat.sub_le K m)
          (hΩ.mem_of_towerIndex_eq hm.le le_rfl (Nat.sub_le K m) heq hy)
    rwa [inv_pow, ← pow_mul, ← div_eq_mul_inv] at hu
  · nlinarith only [hα, hc, hC]

/-- At a torus root, small regularity and close mixed data give a relative axial
representative strictly close on every fine link. The gauge fixes all retained lifts. -/
theorem exists_isDomainRelativeAxial_and_norm_sub_lt (hL : 2 ≤ L) :
    ∃ ε > 0, ∀ {N K M : ℕ} [NeZero N] {ϱ : ℝ} {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))},
      3 ≤ N → IsDomainSequence L N K M ϱ Ω → Ω 0 = univ →
      ((Fintype.card ι : ℝ) + 1) * L ≤ ϱ →
      ∀ (S : (LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) →
          LatticeLink (ι → ZMod (towerSize L N K)) ι → A),
      (∀ u V l, ‖S (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1))
        u V) l‖ = ‖S V l‖) →
      ∀ {εl : ℕ → ℝ} {α a : ℝ}, 0 ≤ α → 0 ≤ a → 0 < α + a → α + a ≤ ε →
      ∀ U V : LevelField ι n L N K,
      toUnitaryLevelField U ∈ domainRegularSet (Pi.single · 1) S L (fun _ ↦ α) εl Ω K Set.univ →
      toUnitaryLevelField V ∈ domainRegularSet (Pi.single · 1) S L (fun _ ↦ α) εl Ω K Set.univ →
      (∀ (i : Fin (K + 1)) (b : ↥(retainedBonds L N K Ω i)),
        ‖(mixedData Ω V i b : A) - mixedData Ω U i b‖ ≤ a) →
      ∃ u : (ι → ZMod (towerSize L N K)) → Matrix.specialUnitaryGroup n ℂ,
        let W := gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u V
        (∀ i ≤ K, ∀ z ∈ levelSites L N K Ω i, u (towerLift L N K i z) = 1) ∧
        mixedData Ω W = mixedData Ω V ∧ IsDomainRelativeAxial (1 / 4) Ω U W ∧
        (∀ l, ‖(W l : A) - U l‖ <
          (2 + ((L + Fintype.card ι * L : ℕ) : ℝ) + 512 * (Fintype.card ι + 1 : ℝ) ^ 3 *
            (L : ℝ) ^ 3 / (1 - ((L : ℝ) ^ 2)⁻¹)) * (α + a)) ∧
        ∀ j, ∀ (i : Fin (K + 1)) (b : ↥(retainedBonds L N K (truncatedDomains Ω j) i)),
          ‖(mixedData (truncatedDomains Ω j) W i b : A) - mixedData (truncatedDomains Ω j) U i b‖ <
          (2 + ((L + Fintype.card ι * L : ℕ) : ℝ) + 512 * (Fintype.card ι + 1 : ℝ) ^ 3 *
            (L : ℝ) ^ 3 / (1 - ((L : ℝ) ^ 2)⁻¹)) * (α + a) := by
  obtain ⟨ε, hε, H⟩ := exists_isPlaquetteBoundOver_domainCoarseSites_of_mem_domainRegularSet
    (ι := ι) (n := n) hL
  obtain ⟨c, hc, G⟩ := exists_isDomainRelativeAxial_of_isPlaquetteBoundOver n (ι := ι)
    (L := L) (1 / 4) (by norm_num)
  obtain ⟨η, hη, B⟩ := exists_threshold_norm_finestAverage_sub_lt (ι := ι) (n := n) hL
  refine ⟨min (min ε (c / 2)) η, lt_min (lt_min hε (half_pos hc)) hη, ?_⟩
  intro N K M _ ϱ Ω hN hΩ h0 hϱ S hS εl α a hα ha hpos hsmall U V hU hV hdata
  rw [le_min_iff, le_min_iff] at hsmall
  obtain ⟨⟨he, hsmallc⟩, heta⟩ := hsmall
  have hp (W : LevelField ι n L N K)
      (hw : toUnitaryLevelField W ∈ domainRegularSet (Pi.single · 1) S L (fun _ ↦ α) εl Ω K
        Set.univ) (m : ℕ) (hm : m < K) :
      IsPlaquetteBoundOver L (towerSize L N m) ↑(domainCoarseSites Ω m) c
        (toUnitaryLevelField (finestAverage L N (m + 1) W)) :=
    fun p h ↦ (H hN hΩ hα (by linarith) hw m hm p h).trans (by linarith)
  obtain ⟨u, hu, hd, hx⟩ := G N K M ϱ Ω hΩ U V (hp U hU) (hp V hV)
  have hb := B N K M ϱ Ω hN hΩ hϱ S εl Set.univ (Set.subset_univ _) _ α a le_rfl hα ha
    hpos heta U _ hx (fun i b ↦ by
      have e := congrFun (congrFun hd i) b
      rw [e]
      exact hdata i b) hU
    ((toUnitaryLevelField_gaugeTransform_mem_domainRegularSet_iff hS u V).2 hV)
  refine ⟨u, hu, hd, hx, fun l ↦ ?_, fun j i b ↦ ?_⟩
  · have hl : l.site ∈ domainCoarseSites Ω K := by
      refine mem_image.2 ⟨l.site, ?_, towerIndex_self _⟩
      rw [Nat.sub_self, h0]
      exact mem_univ _
    have hf := hb K le_rfl l (Or.inl hl)
    simpa only [finestAverage_self_apply] using hf
  · have sub : levelSites L N K (truncatedDomains Ω j) i ⊆ domainCoarseSites Ω i := by
      intro z hz
      obtain ⟨x, hx, rfl⟩ := mem_image.1
        (mem_image_of_mem_levelSites (isDomainSequence_truncatedDomains hΩ j) hz)
      apply mem_image_of_mem
      unfold truncatedDomains at hx
      split at hx
      · exact hx
      · exact (notMem_empty _ hx).elim
    exact hb i (Nat.le_of_lt_succ i.2) b.1 (((mem_retainedBonds.mp b.2).1).imp
      (fun h ↦ sub h) (fun h ↦ sub h))

end LatticeGauge.LargeField
