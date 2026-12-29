/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.MinimalOrbit

/-!
# The data of the variational problem on the whole torus

T. Bałaban, CMP 102 (1985), 277, (7) on p. 278, at `Ω_j = T` for every `j`: a domain sequence, whose
data are the coarse fields of one level.

* `isDomainSequence_univ`: the whole torus is a domain sequence.
* `mixedCurvatureSmall_levelMixedField_iff`, `isOpen_setOf_mixedCurvatureSmall_levelMixedField`: at
  `Ω_j = T` the bound (7) is the plaquette bound of the coarse field of level `m`, an open set.

The orbit clause of the reductions of `…LargeField.LevelDomain` on these fields is
`orbit_unique_univ` (`…LargeField.CriticalWindow`).
-/

@[expose] public section

open Filter Topology
open scoped Matrix.Norms.L2Operator

namespace LatticeGauge.LargeField

variable {ι n : Type*} [Fintype ι] [LinearOrder ι] [Fintype n] [DecidableEq n] {L N : ℕ}
  [NeZero L] [NeZero N]

/-! ### The whole torus as a domain sequence -/

/-- **The whole torus is a domain sequence**, for every cube side and separation. -/
theorem isDomainSequence_univ (K M : ℕ) (ϱ : ℝ) :
    IsDomainSequence L N K M ϱ fun _ ↦ (Finset.univ : Finset (ι → ZMod (towerSize L N K))) where
  antitone _ _ := subset_rfl
  cubes _ _ _ y _ _ := Finset.mem_univ y
  separated _ _ x hx := absurd (Finset.mem_univ x) hx

omit [Fintype ι] [LinearOrder ι] [NeZero L] [NeZero N] in
/-- **The finest lift of a site of level `m`** to the level `m + 1 + k` is the iterated block
centre of its block centre at level `m + 1`. -/
theorem towerLift_eq_levelCenter_torusBlockCenter (m k : ℕ) (z : ι → ZMod (towerSize L N m)) :
    towerLift L N (m + 1 + k) m z =
      levelCenter L N (m + 1) k (torusBlockCenter L (towerSize L N m) z) := by
  rw [towerLift_eq_levelEmbed (by omega),
    levelEmbed_comp (m + 1 + k) ⟨m, by omega⟩ ⟨m + 1, by omega⟩ (by simp)]
  have h1 : levelEmbed L N (m + 1) ⟨m, by omega⟩ z = torusBlockCenter L (towerSize L N m) z :=
    levelEmbed_eq_levelCenter (L := L) (N := N) m 1 z
  exact (congrArg (levelEmbed L N (m + 1 + k) ⟨m + 1, by omega⟩) h1).trans
    (levelEmbed_eq_levelCenter (m + 1) k _)

/-- **Every site of level `m` is a site of `Λ_{K-m}`** of the whole torus after `K - m` steps. -/
theorem mem_levelSites_truncatedDomains_univ {K m : ℕ} (hm : m ≤ K)
    (z : ι → ZMod (towerSize L N m)) :
    z ∈ levelSites L N K (truncatedDomains (fun _ ↦ Finset.univ) (K - m)) m :=
  Finset.mem_image.2 ⟨levelEmbed L N K ⟨m, by omega⟩ z, Finset.mem_filter.2
    ⟨by simp [truncatedDomains], layer_truncatedDomains_univ (by omega) _⟩,
    towerIndex_levelEmbed K ⟨m, by omega⟩ z⟩

/-! ### The curvature bound (7) on the whole torus -/

/-- **The plaquettes of `Λ_j` on the whole torus after `K - m` steps are those of level `m`.** -/
theorem isMixedPlaquette_truncatedDomains_univ_iff {K m : ℕ} (hm : m ≤ K) (i : Fin (K + 1))
    (p : LatticePlaquette (ι → ZMod (towerSize L N i)) ι) :
    IsMixedPlaquette (truncatedDomains (fun _ ↦ Finset.univ) (K - m)) i p ↔ (i : ℕ) = m := by
  have himg (j : ℕ) : (truncatedDomains
      (fun _ ↦ (Finset.univ : Finset (ι → ZMod (towerSize L N K)))) (K - m) j).image
        (towerIndex L N K i) = if j ≤ K - m then Finset.univ else ∅ := by
    unfold truncatedDomains
    split_ifs
    · exact Finset.eq_univ_of_forall fun z ↦
        Finset.mem_image.2 ⟨levelEmbed L N K i z, Finset.mem_univ _, towerIndex_levelEmbed K i z⟩
    · exact Finset.image_empty _
  have hi := i.2
  unfold IsMixedPlaquette
  simp only [himg]
  by_cases him : (i : ℕ) = m
  · rw [ite_eq_left (show K - (i : ℕ) ≤ K - m by omega),
      ite_eq_right (show ¬ K - (i : ℕ) + 1 ≤ K - m by omega)]
    simp [him]
  · rcases Nat.lt_or_gt_of_ne him with hlt | hgt
    · rw [ite_eq_right (show ¬ K - (i : ℕ) ≤ K - m by omega)]
      simp [him]
    · rw [ite_eq_left (show K - (i : ℕ) + 1 ≤ K - m by omega)]
      simp only [Finset.mem_univ, not_true_eq_false, false_and, or_false, him, iff_false,
        not_and]
      intro _
      omega

/-- **The bound (7) on the whole torus is the plaquette bound of the coarse field**: the mixed data
of a field `W` of level `m` after `K - m` steps have (7) at `ε₁` iff every plaquette of `W` is
within `ε₁` of `1`. -/
theorem mixedCurvatureSmall_levelMixedField_iff {K m : ℕ} (hm : m ≤ K) (ε₁ : ℝ)
    (W : LevelField ι n L N m) :
    MixedCurvatureSmall (truncatedDomains (fun _ ↦ Finset.univ) (K - m)) ε₁
        (levelMixedField L N m W) ↔
      ∀ p, ‖((plaquetteHolonomy (Pi.single · 1) W p : Matrix.specialUnitaryGroup n ℂ) :
        Matrix n n ℂ) - 1‖ < ε₁ := by
  have hlink : mixedLink (truncatedDomains (fun _ ↦ Finset.univ) (K - m))
      (levelMixedField L N m W) ⟨m, by omega⟩ = W := by
    funext b
    unfold mixedLink
    rw [dite_eq_left (mem_retainedBonds_truncatedDomains_univ hm b)]
    simp [levelMixedField]
  constructor
  · intro h p
    have h' := h ⟨m, by omega⟩ p
      ((isMixedPlaquette_truncatedDomains_univ_iff hm ⟨m, by omega⟩ p).2 rfl)
    rwa [mixedHolonomy, hlink] at h'
  · rintro h ⟨i, hi⟩ p hp
    obtain rfl : i = m := (isMixedPlaquette_truncatedDomains_univ_iff hm ⟨i, hi⟩ p).1 hp
    rw [mixedHolonomy, hlink]
    exact h p

/-- **The coarse fields with (7) on the whole torus form an open set.** -/
theorem isOpen_setOf_mixedCurvatureSmall_levelMixedField {K m : ℕ} (hm : m ≤ K) (ε₁ : ℝ) :
    IsOpen {W : LevelField ι n L N m | MixedCurvatureSmall
      (truncatedDomains (fun _ ↦ (Finset.univ : Finset (ι → ZMod (towerSize L N K)))) (K - m)) ε₁
        (levelMixedField L N m W)} := by
  have e : {W : LevelField ι n L N m | MixedCurvatureSmall
      (truncatedDomains (fun _ ↦ (Finset.univ : Finset (ι → ZMod (towerSize L N K)))) (K - m)) ε₁
        (levelMixedField L N m W)} = ⋂ p, {W | ‖((plaquetteHolonomy (Pi.single · 1) W p :
          Matrix.specialUnitaryGroup n ℂ) : Matrix n n ℂ) - 1‖ < ε₁} := by
    ext W
    simp only [Set.mem_ofPred_eq, Set.mem_iInter]
    exact mixedCurvatureSmall_levelMixedField_iff hm ε₁ W
  rw [e]
  simp only [plaquetteHolonomy, squareHolonomy_eq_pathHolonomy]
  exact isOpen_iInter_of_finite fun p ↦ isOpen_lt
    ((continuous_subtype_val.comp (continuous_pathHolonomy _ _)).sub continuous_const).norm
    continuous_const

end LatticeGauge.LargeField
