/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.RelativeAxialGauge

/-!
# The axial gauge of a step as a lifted level gauge

The axial gauge of the step on its domain, `domainContourGauge`, is `1` at the block centres
(`domainContourGauge_torusBlockCenter`) and off the blocks of the domain
(`domainContourGauge_eq_one_of_torusBlockIndex_notMem`). Its lifted-gauge facts in
`LargeField.DomainCritical` are therefore instances of the lemmas of
`LargeField.RelativeAxialGauge` for any such gauge; the examples below check this.
-/

@[expose] public section

namespace LatticeGauge.LargeField

variable {ι n : Type*} [Fintype ι] [LinearOrder ι] [Fintype n] [DecidableEq n] {L N K : ℕ}
  [NeZero L] [NeZero N]

/-- **The axial gauge of the step is `1` off the blocks of its domain.** -/
theorem domainContourGauge_eq_one_of_torusBlockIndex_notMem
    (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))) (m : ℕ) (V : LevelField ι n L N (m + 1))
    {x : ι → ZMod (towerSize L N (m + 1))}
    (hx : torusBlockIndex L (towerSize L N m) x ∉ domainCoarseSites Ω m) :
    domainContourGauge L N Ω m V x = 1 := by
  unfold domainContourGauge
  exact ite_eq_right hx

-- `domainContourGauge_towerIndex_levelEmbed_of_le` (`DomainCritical`) is an instance of
-- `gauge_towerIndex_levelEmbed_eq_one_of_le`.
example {m : ℕ} (hm : m < K) (Ω : ℕ → Finset (ι → ZMod (towerSize L N K)))
    (V : LevelField ι n L N (m + 1)) {i : Fin (K + 1)} (hi : (i : ℕ) ≤ m)
    (c : ι → ZMod (towerSize L N i)) :
    domainContourGauge L N Ω m V (towerIndex L N K (m + 1) (levelEmbed L N K i c)) = 1 :=
  gauge_towerIndex_levelEmbed_eq_one_of_le hm (domainContourGauge_torusBlockCenter Ω m V) hi c

-- `domainContourGauge_towerIndex_levelEmbed_eq_one` (`DomainCritical`) is an instance of
-- `gauge_towerIndex_levelEmbed_eq_one_of_notMem_levelInnerSites`.
example {M : ℕ} {ϱ : ℝ} {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))}
    (hΩ : IsDomainSequence L N K M ϱ Ω) {m : ℕ} (hm : m < K) (V : LevelField ι n L N (m + 1))
    {i : Fin (K + 1)} {b : LatticeLink (ι → ZMod (towerSize L N i)) ι}
    (hb : b ∈ retainedBonds L N K Ω i) {c : ι → ZMod (towerSize L N i)}
    (hc : c = b.site ∨ c = b.target (Pi.single · 1)) :
    domainContourGauge L N Ω m V (towerIndex L N K (m + 1) (levelEmbed L N K i c)) = 1 := by
  obtain ⟨-, h₂, h₃⟩ := mem_retainedBonds.1 hb
  refine gauge_towerIndex_levelEmbed_eq_one_of_notMem_levelInnerSites hΩ hm
    (domainContourGauge_torusBlockCenter Ω m V)
    (fun _ hx ↦ domainContourGauge_eq_one_of_torusBlockIndex_notMem Ω m V hx) ?_
  rcases hc with rfl | rfl
  exacts [h₂, h₃]

-- `finestAverage_domainContourGauge_of_le_of_covariant` (`DomainCritical`) is an instance of
-- `finestAverage_gaugeTransform_comp_towerIndex_of_le_of_covariant`.
example {A : (j : ℕ) → LevelField ι n L N (j + 1) → LevelField ι n L N j}
    (hA : ∀ (j : ℕ) (u : (ι → ZMod (towerSize L N (j + 1))) → Matrix.specialUnitaryGroup n ℂ)
      (U : LevelField ι n L N (j + 1)),
      A j (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u U) =
        gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1))
          (u ∘ torusBlockCenter L (towerSize L N j)) (A j U))
    {m i : ℕ} (hm : m < K) (hi : i ≤ m)
    (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))) (V : LevelField ι n L N (m + 1))
    (U : LevelField ι n L N K) :
    (fun b ↦ finestAverage L N i (gaugeTransform LatticeLink.site
        (LatticeLink.target (Pi.single · 1))
        (domainContourGauge L N Ω m V ∘ towerIndex L N K (m + 1)) U) b A) =
      fun b ↦ finestAverage L N i U b A :=
  finestAverage_gaugeTransform_comp_towerIndex_of_le_of_covariant hA hm hi
    (domainContourGauge_torusBlockCenter Ω m V) U

-- `finestAverage_gaugeTransform_domainContourGauge_of_covariant` (`DomainCritical`) is an instance
-- of `finestAverage_gaugeTransform_comp_towerIndex_of_covariant`.
example {A : (j : ℕ) → LevelField ι n L N (j + 1) → LevelField ι n L N j}
    (hA : ∀ (j : ℕ) (u : (ι → ZMod (towerSize L N (j + 1))) → Matrix.specialUnitaryGroup n ℂ)
      (U : LevelField ι n L N (j + 1)),
      A j (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u U) =
        gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1))
          (u ∘ torusBlockCenter L (towerSize L N j)) (A j U))
    {m : ℕ} (hm : m < K) (Ω : ℕ → Finset (ι → ZMod (towerSize L N K)))
    (V : LevelField ι n L N (m + 1)) (U : LevelField ι n L N K) :
    (fun b ↦ finestAverage L N (m + 1) (gaugeTransform LatticeLink.site
        (LatticeLink.target (Pi.single · 1))
        (domainContourGauge L N Ω m V ∘ towerIndex L N K (m + 1)) U) b A) =
      gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1))
        (domainContourGauge L N Ω m V) (fun b ↦ finestAverage L N (m + 1) U b A) :=
  finestAverage_gaugeTransform_comp_towerIndex_of_covariant hA (m := m + 1) hm
    (domainContourGauge L N Ω m V) U

end LatticeGauge.LargeField

/-- info:
'LatticeGauge.LargeField.domainContourGauge_eq_one_of_torusBlockIndex_notMem' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.LargeField.domainContourGauge_eq_one_of_torusBlockIndex_notMem
