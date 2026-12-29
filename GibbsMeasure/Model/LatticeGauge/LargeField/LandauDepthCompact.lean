/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.LandauDepthQuadratic
public import GibbsMeasure.Model.LatticeGauge.LargeField.LayeredChartCovariant

/-!
# Compact retained fibres on closed weighted balls

The continued constraint is continuous on a larger ball. The uniform branch
identification makes each physical fibre closed on the smaller ball. This
works for every scaled norm dominating the value weights.
-/

@[expose] public section

open Finset Metric ScaledSup

namespace LatticeGauge.LargeField

open Multiscale

variable {ι : Type*} [Fintype ι] [LinearOrder ι] (A : Type*) [CStarAlgebra A]
  [FiniteDimensional ℂ A] [Nontrivial A] {L : ℕ} [NeZero L]

/-- Every closed slice of every retained fibre is compact in a common
weighted ball, uniformly in the derivative part of the scaling. -/
theorem exists_isCompact_landauSlice (hL : 2 ≤ L) :
    ∃ ν : ℕ, ∃ ϱ₀ : ℝ, ∃ ε > 0, ∃ τ > 0,
    ∀ {N K M : ℕ} [NeZero N] {ϱ : ℝ} {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))},
    ν ≤ N → ϱ₀ ≤ ϱ → IsDomainSequence L N K M ϱ Ω →
    let X := ι → ZMod (towerSize L N K)
    let Y := FineField ι A L N K
    ∀ W : LatticeLink X ι → unitary A,
    (∀ p : LatticePlaquette X ι,
      ‖((plaquetteHolonomy (Pi.single · 1) W p : unitary A) : A) - 1‖ ≤
        ε / layerScale L K Ω p.site ^ 2) →
    ∀ {κ : Type*} [Fintype κ] (S : ScaledSupData ℂ (LatticeLink X ι) κ A),
    (∀ l, layerScale L K Ω l.site ≤ S.weight l) →
    let jet := fun y : Y ↦ ‖ofFun S (fun l ↦ (y l : A))‖
    let data := fun (y : Y) (i : Fin (K + 1)) (l : ↥(retainedBonds L N K Ω i)) ↦
      towerNewCoord contourFamily W i y l.1
    ∀ s : ℝ, 0 ≤ s → s ≤ τ → ∀ C : Set Y, IsClosed C → ∀ D,
      IsCompact {y ∈ C | jet y ≤ s ∧ data y = D} := by
  obtain ⟨ν₁, ϱ₁, a, ha, t, ht, _, _, coord⟩ :=
    exists_towerNewCoordC_eq_coe_and_norm_sub_le_of_retained (ι := ι) A hL
  obtain ⟨b, hb, r, hr, _, _, ν₂, analytic⟩ :=
    exists_analyticOnNhd_structureNewCoordC_retainedBonds_of_layer (ι := ι) (A := A) hL
  let ε := min a b
  have hε := lt_min ha hb
  refine ⟨max ν₁ ν₂, max ϱ₁ (2 * (Fintype.card ι + 1) * L), ε, hε, min t (r / 2),
    lt_min ht (by positivity), ?_⟩
  intro N K M _ ϱ Ω hN hϱ hg X Y W hW κ _ S hS jet data s hs hst C hC D
  obtain ⟨han, -, -⟩ := analytic N K M (le_of_max_le_right hN) ϱ Ω hg
    (le_of_max_le_right hϱ) W ε hε.le (min_le_right _ _) hW κ S hS
  have : FiniteDimensional ℝ A := FiniteDimensional.trans ℝ ℂ A
  have : FiniteDimensional ℝ (selfAdjoint A) :=
    FiniteDimensional.finiteDimensional_submodule (selfAdjoint.submodule ℝ A)
  have : ProperSpace Y := FiniteDimensional.proper ℝ Y
  let Z := fun y : Y ↦ ofFun S (fun l ↦ (y l : A))
  have hc : Continuous Z := (equiv S).symm.continuous.comp
    (continuous_pi fun l ↦ continuous_subtype_val.comp (continuous_apply l))
  let T := {y : Y | jet y ≤ s}
  have hT : IsClosed T := isClosed_le hc.norm continuous_const
  have hcompact : IsCompact T := by
    refine (isCompact_closedBall (0 : Y) s).of_isClosed_subset hT ?_
    intro y hy
    rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg hs]
    intro l
    have hl : 1 ≤ S.weight l :=
      (one_le_pow₀ (Nat.one_le_cast.mpr (NeZero.pos L))).trans (hS l)
    exact (le_mul_of_one_le_left (norm_nonneg _) hl).trans
      ((weight_mul_norm_le (Z y) l).trans hy)
  let Φ := fun z : ScaledSup S ↦
    structureNewCoordC contourFamily W (retainedBonds L N K Ω) (toFun z)
  have hΦ : ContinuousOn (Φ ∘ Z) T := by
    refine han.continuousOn.comp hc.continuousOn ?_
    intro y hy
    rw [mem_ball_zero_iff]
    exact (show jet y ≤ s from hy).trans_lt
      ((le_of_le_min_right hst).trans_lt (half_lt_self hr))
  let D' := fun i l ↦ (D i l : A)
  have hclosed := hΦ.preimage_isClosed_of_isClosed hT (isClosed_singleton (x := D'))
  have he (y : Y) (hy : y ∈ T) (i : Fin (K + 1)) (l : ↥(retainedBonds L N K Ω i)) :
      Φ (Z y) i l = (data y i l : A) :=
    (coord (le_of_max_le_left hN) (le_of_max_le_left hϱ) hg W y s hs
      (le_of_le_min_left hst) (fun p ↦ (hW p).trans
        (div_le_div_of_nonneg_right (min_le_left _ _) (sq_nonneg _)))
      (fun j ↦ (mul_le_mul_of_nonneg_right (hS j) (norm_nonneg _)).trans
        ((weight_mul_norm_le (Z y) j).trans hy)) i l).2.1
  have hset : {y ∈ C | jet y ≤ s ∧ data y = D} = C ∩ (T ∩ (Φ ∘ Z) ⁻¹' {D'}) := by
    ext y
    refine and_congr_right fun _ ↦ and_congr_right fun hy ↦ ?_
    change data y = D ↔ Φ (Z y) = D'
    constructor
    · intro hd
      funext i l
      rw [he y hy, hd]
    · intro hd
      funext i l
      exact Subtype.ext ((he y hy i l).symm.trans (congrFun (congrFun hd i) l))
  rw [hset]
  exact hcompact.of_isClosed_subset (hC.inter hclosed) fun _ h ↦ h.2.1

end LatticeGauge.LargeField
