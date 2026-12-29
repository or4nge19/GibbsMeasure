/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.RegularClassPlaquette
public import GibbsMeasure.Model.LatticeGauge.LargeField.AxialEstimateDomain
public import GibbsMeasure.Model.LatticeGauge.LargeField.BlockAverageClassIteration
public import GibbsMeasure.Model.LatticeGauge.LargeField.NestedMinimum

/-!
# The axial-gauge estimate on the regularity class

T. Bałaban, CMP 99 (1985), 75, (1.65) at every level, for two fields of the regularity class at a
constant plaquette threshold `α` (`domainRegularSet`): the class bounds the fine plaquettes meeting
`Ω_J` by `α L^{-2J}`, and CMP 98 (1985), 17, Proposition 2 turns this into the plaquette stencil of
`norm_finestAverage_sub_le_of_isDomainRelativeAxial`.

* `exists_isPlaquetteBoundOver_finestAverage_of_layer`: the stencil.
* `exists_norm_finestAverage_sub_le_of_mem_domainRegularSet`: the estimate on the class.
-/

@[expose] public section

open Finset
open scoped Matrix.Norms.L2Operator

namespace LatticeGauge.LargeField

variable {ι n : Type*} [Fintype ι] [LinearOrder ι] [Fintype n] [DecidableEq n]

/-- **The fine plaquettes of `Ω_J` are within `α L^{-2J}` of `1`** for a field of the
regularity class at the constant plaquette threshold `α`, on a region containing `Ω_0`. -/
theorem norm_plaquetteHolonomy_sub_one_le_of_toUnitaryLevelField_mem
    {L N K M : ℕ} [NeZero L] [NeZero N] {ϱ : ℝ}
    {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))} (hΩ : IsDomainSequence L N K M ϱ Ω)
    {S : (LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary (Matrix n n ℂ)) →
      LatticeLink (ι → ZMod (towerSize L N K)) ι → Matrix n n ℂ} {α : ℝ} (hα : 0 ≤ α)
    {εl : ℕ → ℝ} {Y : Set (ι → ZMod (towerSize L N K))}
    (hY : (Ω 0 : Set (ι → ZMod (towerSize L N K))) ⊆ Y) {U : LevelField ι n L N K}
    (hU : toUnitaryLevelField U ∈ domainRegularSet (Pi.single · 1) S L (fun _ ↦ α) εl Ω K Y)
    {J : ℕ} (hJ : J ≤ K) {q : LatticePlaquette (ι → ZMod (towerSize L N K)) ι}
    (hq : ∀ x ∈ q.corners (Pi.single · 1), x ∈ Ω J) :
    ‖((plaquetteHolonomy (Pi.single · 1) U q : Matrix.specialUnitaryGroup n ℂ) :
      Matrix n n ℂ) - 1‖ ≤ α * ((L : ℝ) ^ 2)⁻¹ ^ J := by
  have h := norm_plaquetteHolonomy_sub_one_le_of_mem_domainRegularSet_const NeZero.one_le hα hU
    hJ (LatticePlaquette.meets_of_corners_subset fun x hx ↦
      hY (hΩ.antitone_le (Nat.zero_le J) hJ (hq x hx)))
    (LatticePlaquette.meets_of_corners_subset fun x hx ↦ hq x hx)
  rwa [plaquetteHolonomy_toUnitaryLevelField] at h

/-- **The plaquettes of the averages over the blocks of a domain** (CMP 98 (1985), 17,
Proposition 2, at the double-contour average): if the fine plaquettes with all corners in `Ω_J`
are within `α L^{-2J}` for every `J ≤ K`, those of the averages of level `j + 1` over two
neighbouring blocks of level `j` lying in `Ω_J` are within `2 α L^{-2(J - (K - j - 1))}`. -/
theorem exists_isPlaquetteBoundOver_finestAverage_of_layer {L : ℕ} [NeZero L] (hL : 2 ≤ L) :
    ∃ C₀ ϖ₀ : ℝ, 0 ≤ C₀ ∧ 0 < ϖ₀ ∧ ∀ (N : ℕ) [NeZero N] (K : ℕ)
      (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))), 3 ≤ N → ∀ (U : LevelField ι n L N K) (α : ℝ),
      0 ≤ α → C₀ * α ≤ 1 / 3 → 2 * α ≤ ϖ₀ →
      (∀ J ≤ K, ∀ q : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
        (∀ x ∈ q.corners (Pi.single · 1), x ∈ Ω J) →
        ‖((plaquetteHolonomy (Pi.single · 1) U q : Matrix.specialUnitaryGroup n ℂ) :
          Matrix n n ℂ) - 1‖ ≤ α * ((L : ℝ) ^ 2)⁻¹ ^ J) →
      ∀ j < K, ∀ (z : ι → ZMod (towerSize L N j)) (μ : ι) (J : ℕ), K - (j + 1) ≤ J → J ≤ K →
      (∀ x : ι → ZMod (towerSize L N K), towerIndex L N K j x = z ∨
        towerIndex L N K j x = z + Pi.single μ 1 → x ∈ Ω J) →
      IsPlaquetteBoundOver L (towerSize L N j) {z, z + Pi.single μ 1}
        (2 * α * ((L : ℝ) ^ 2)⁻¹ ^ (J - (K - (j + 1))))
        (toUnitaryField (finestAverage L N (j + 1) U)) := by
  obtain ⟨C₀, ϖ₀, hC₀, hϖ₀, h⟩ :=
    exists_norm_plaquetteHolonomy_finestAverage_torusSpecialUnitaryBlockAverageMap_sub_one_le
      (ι := ι) (n := n) hL
  refine ⟨C₀, ϖ₀, hC₀, hϖ₀, fun N _ K Ω hN3 U α hα hCα hϖ hU j hj z μ J hJ hJK hz p₀ hp₀ ↦ ?_⟩
  have hx0 : (0 : ℝ) ≤ ((L : ℝ) ^ 2)⁻¹ := by positivity
  have hx1 : ((L : ℝ) ^ 2)⁻¹ ≤ 1 :=
    inv_le_one_of_one_le₀ (one_le_pow₀ (by exact_mod_cast NeZero.one_le))
  have hα' : 0 ≤ α * ((L : ℝ) ^ 2)⁻¹ ^ (J - (K - (j + 1))) := mul_nonneg hα (pow_nonneg hx0 _)
  have hle : α * ((L : ℝ) ^ 2)⁻¹ ^ (J - (K - (j + 1))) ≤ α :=
    mul_le_of_le_one_right hα (pow_le_one₀ hx0 hx1)
  have hC0' : C₀ * (α * ((L : ℝ) ^ 2)⁻¹ ^ (J - (K - (j + 1)))) ≤ 1 / 3 :=
    (mul_le_mul_of_nonneg_left hle hC₀).trans hCα
  have hJ' : J = J - (K - (j + 1)) + (K - (j + 1)) := (Nat.sub_add_cancel hJ).symm
  have hm : ((L : ℝ) ^ 2)⁻¹ ^ (K - (j + 1)) = ((L : ℝ) ^ (2 * (K - (j + 1))))⁻¹ := by
    rw [inv_pow, pow_mul]
  have hpow : α * ((L : ℝ) ^ 2)⁻¹ ^ J = α * ((L : ℝ) ^ 2)⁻¹ ^ (J - (K - (j + 1))) /
      (L : ℝ) ^ (2 * (K - (j + 1))) := by
    calc α * ((L : ℝ) ^ 2)⁻¹ ^ J = α * ((L : ℝ) ^ 2)⁻¹ ^ (J - (K - (j + 1))) *
          ((L : ℝ) ^ 2)⁻¹ ^ (K - (j + 1)) := by
          rw [mul_assoc, ← pow_add, ← hJ']
      _ = _ := by rw [hm, div_eq_mul_inv]
  have key := h N K (j + 1) (by omega) (hN3.trans (le_towerSize (j + 1))) U
    (α * ((L : ℝ) ^ 2)⁻¹ ^ (J - (K - (j + 1)))) hα' hC0' (by linarith) p₀ fun q hq ↦ by
      refine (hU J hJK q fun x hx ↦ hz x ?_).trans_eq hpow
      have hc := (congrArg (· ∈ ({z, z + Pi.single μ 1} : Set (ι → ZMod (towerSize L N j))))
        (torusBlockIndex_towerIndex_succ (show j + 1 ≤ K by omega) x)).mp
        (hp₀ _ ((corners_eq p₀).subset (hq x hx)))
      rcases hc with hc | hc
      · exact Or.inl hc
      · exact Or.inr hc
  have e := coe_plaquetteHolonomy_toUnitaryField (L := L) (N := towerSize L N j)
    (finestAverage L N (j + 1) U) p₀
  refine (congrArg (fun A : Matrix n n ℂ ↦ ‖A - 1‖) e).trans_le (key.trans ?_)
  nlinarith only [hα', hC0', hC₀]

/-- **The axial-gauge estimate at every level, on the regularity class** (T. Bałaban, CMP 99
(1985), 75, Lemma 1 and (1.65), with the stencil of CMP 98 (1985), 17, Proposition 2; the regime
conditions `N ≥ 3` and `ϱ ≥ (d + 1) L` are those of this form): for two fields of the class at
the constant plaquette threshold `α` on the relative averaged axial slice, with mixed data within
`a₁`, `C₀ α ≤ 1/3`, `2α ≤ ϖ₀` and `n (2 (d + 1) L)² 2α < 2`, the averages on every link meeting
the chain domain are within `(1 + L + d L) a₁ + 256 (d + 1)³ L³ 2α / (1 - L⁻²)`; `C₀` and `ϖ₀`
are fixed before `N` and `K`. -/
theorem exists_norm_finestAverage_sub_le_of_mem_domainRegularSet {L : ℕ} [NeZero L]
    (hL : 2 ≤ L) :
    ∃ C₀ ϖ₀ : ℝ, 0 ≤ C₀ ∧ 0 < ϖ₀ ∧ ∀ (N : ℕ) [NeZero N] (K M : ℕ) (ϱ : ℝ)
      (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))), 3 ≤ N →
      IsDomainSequence L N K M ϱ Ω → ((Fintype.card ι : ℝ) + 1) * L ≤ ϱ →
      ∀ (S : (LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary (Matrix n n ℂ)) →
          LatticeLink (ι → ZMod (towerSize L N K)) ι → Matrix n n ℂ) (εl : ℕ → ℝ)
        (Y : Set (ι → ZMod (towerSize L N K))),
        (Ω 0 : Set (ι → ZMod (towerSize L N K))) ⊆ Y →
      ∀ r α a₁ : ℝ, r ≤ 1 / 4 → 0 ≤ α → 0 ≤ a₁ → C₀ * α ≤ 1 / 3 → 2 * α ≤ ϖ₀ →
        (Fintype.card n : ℝ) * (((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) ^ 2 * (2 * α)) < 2 →
      ∀ U₀ U : LevelField ι n L N K, IsDomainRelativeAxial r Ω U₀ U →
        (∀ (i : Fin (K + 1)) (b : ↥(retainedBonds L N K Ω i)),
          ‖(mixedData Ω U i b : Matrix n n ℂ) - mixedData Ω U₀ i b‖ ≤ a₁) →
        toUnitaryLevelField U₀ ∈ domainRegularSet (Pi.single · 1) S L (fun _ ↦ α) εl Ω K Y →
        toUnitaryLevelField U ∈ domainRegularSet (Pi.single · 1) S L (fun _ ↦ α) εl Ω K Y →
      ∀ i ≤ K, ∀ c : LatticeLink (ι → ZMod (towerSize L N i)) ι,
        (c.site ∈ domainCoarseSites Ω i ∨ c.target (Pi.single · 1) ∈ domainCoarseSites Ω i) →
        ‖(finestAverage L N i U c : Matrix n n ℂ) - finestAverage L N i U₀ c‖ ≤
          (1 + ((L + Fintype.card ι * L : ℕ) : ℝ)) * a₁ + 256 * (Fintype.card ι + 1 : ℝ) ^ 3 *
            (L : ℝ) ^ 3 * (2 * α / (1 - ((L : ℝ) ^ 2)⁻¹)) := by
  obtain ⟨C₀, ϖ₀, hC₀, hϖ₀, h⟩ :=
    exists_isPlaquetteBoundOver_finestAverage_of_layer (ι := ι) (n := n) hL
  refine ⟨C₀, ϖ₀, hC₀, hϖ₀, fun N _ K M ϱ Ω hN3 hΩ hϱ S εl Y hY r α a₁ hr hα ha₁ hCα hϖ hn
    U₀ U hax hdata hU₀ hU i hi c hc ↦ ?_⟩
  have hp₀ := h N K Ω hN3 U₀ α hα hCα hϖ fun J hJ q hq ↦
    norm_plaquetteHolonomy_sub_one_le_of_toUnitaryLevelField_mem hΩ hα hY hU₀
      hJ hq
  have hp₁ := h N K Ω hN3 U α hα hCα hϖ fun J hJ q hq ↦
    norm_plaquetteHolonomy_sub_one_le_of_toUnitaryLevelField_mem hΩ hα hY hU
      hJ hq
  exact norm_finestAverage_sub_le_of_isDomainRelativeAxial hL hΩ hϱ hr (mul_nonneg zero_le_two hα)
    ha₁ hn hax hdata (fun j hj z μ J hJ hJK hz ↦
      ⟨hp₀ j hj z μ J hJ hJK hz, hp₁ j hj z μ J hJ hJK hz⟩) hi c hc

end LatticeGauge.LargeField

/-- info:
'LatticeGauge.LargeField.norm_plaquetteHolonomy_sub_one_le_of_mem_domainRegularSet_const'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.LargeField.norm_plaquetteHolonomy_sub_one_le_of_mem_domainRegularSet_const

/-- info:
'LatticeGauge.LargeField.norm_plaquetteHolonomy_sub_one_le_of_toUnitaryLevelField_mem'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.LargeField.norm_plaquetteHolonomy_sub_one_le_of_toUnitaryLevelField_mem

/-- info:
'LatticeGauge.LargeField.exists_isPlaquetteBoundOver_finestAverage_of_layer'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.LargeField.exists_isPlaquetteBoundOver_finestAverage_of_layer

/-- info:
'LatticeGauge.LargeField.exists_norm_finestAverage_sub_le_of_mem_domainRegularSet'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.LargeField.exists_norm_finestAverage_sub_le_of_mem_domainRegularSet
