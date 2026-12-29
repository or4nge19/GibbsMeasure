/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.StepPullback
public import GibbsMeasure.Model.LatticeGauge.GaugeTransform
import Mathlib.Tactic.Group

/-!
# Gauge transformations of pulled-back fields

* `stepPullback_gaugeTransform`: pulling back commutes with gauge transformations, the gauge
  being pulled back along the map of sites;
* `norm_stepPullback_rectFold_sub_one_le`: if the links of a unitary field internal to a
  rectangle are within `b` of `1`, every link of its fold onto the rectangle is.
-/

@[expose] public section

namespace LatticeGauge

section Gauge

variable {X Y ι G : Type*} [Group G] [AddCommGroup X] [AddCommGroup Y]

/-- **Pulling back commutes with gauge transformations**: for a map of lattices with signed steps,
the pull-back of `U^u` is the pull-back of `U` transformed by `u ∘ Φ`. -/
theorem stepPullback_gaugeTransform {e : ι → X} {e' : ι → Y} {Φ : X → Y}
    {σ : ι → X → SignType} (hΦ : ∀ x ν, Φ (x + e ν) = Φ x + (σ ν x : ℤ) • e' ν) (u : Y → G)
    (U : LatticeLink Y ι → G) :
    stepPullback e' Φ σ (gaugeTransform LatticeLink.site (LatticeLink.target e') u U) =
      gaugeTransform LatticeLink.site (LatticeLink.target e) (u ∘ Φ) (stepPullback e' Φ σ U) := by
  funext l
  obtain ⟨x, ν⟩ := l
  have h := hΦ x ν
  change stepPullback e' Φ σ _ ⟨x, ν⟩ =
    u (Φ x) * stepPullback e' Φ σ U ⟨x, ν⟩ * (u (Φ (x + e ν)))⁻¹
  cases hs : σ ν x with
  | zero =>
    rw [hs] at h
    simp only [SignType.zero_eq_zero, SignType.coe_zero, zero_smul, add_zero] at h
    rw [stepPullback_of_eq_zero _ hs, stepPullback_of_eq_zero _ hs, h]
    group
  | neg =>
    rw [hs] at h
    simp only [SignType.neg_eq_neg_one, SignType.coe_neg_one, neg_smul, one_smul,
      ← sub_eq_add_neg] at h
    rw [stepPullback_of_eq_neg_one _ hs, stepPullback_of_eq_neg_one _ hs, h]
    simp only [gaugeTransform_apply, LatticeLink.target, sub_add_cancel]
    group
  | pos =>
    rw [hs] at h
    simp only [SignType.pos_eq_one, SignType.coe_one, one_smul] at h
    rw [stepPullback_of_eq_one _ hs, stepPullback_of_eq_one _ hs, h]
    simp only [gaugeTransform_apply, LatticeLink.target]

end Gauge

section Fold

variable {ι : Type*} [DecidableEq ι] {n : ℕ}

/-- **The links of a fold are links of the rectangle**: if every link of `U`
internal to the rectangle `a + ∏_ν [0, q ν]` (its site `a + j`, `j ≤ q`, `j ν < q ν` in its
direction `ν`) is within `b ≥ 0` of `1` through `φ`, every link of the fold of `U` onto the
rectangle is. -/
theorem norm_stepPullback_rectFold_sub_one_le {G A : Type*} [Group G] [NormedRing A]
    [StarRing A] [CStarRing A]
    (φ : G →* unitary A) {a : ι → ZMod n} {q : ι → ℕ}
    (U : LatticeLink (ι → ZMod n) ι → G) {b : ℝ} (hb : 0 ≤ b)
    (hU : ∀ (j : ι → ℕ), (∀ κ, j κ ≤ q κ) → ∀ ν, j ν < q ν →
      ‖((φ (U ⟨a + fun κ ↦ (j κ : ZMod n), ν⟩) : unitary A) : A) - 1‖ ≤ b)
    (l : LatticeLink (ι → ZMod n) ι) :
    ‖((φ (stepPullback (Pi.single · 1) (rectFold a q) (rectFoldSign a q) U l) : unitary A) :
      A) - 1‖ ≤ b := by
  obtain ⟨x, ν⟩ := l
  obtain ⟨j, hj⟩ : ∃ j : ι → ℕ, j = fun κ ↦ min (x κ - a κ).val (2 * q κ - (x κ - a κ).val) :=
    ⟨_, rfl⟩
  have hjv : ∀ κ, j κ = min (x κ - a κ).val (2 * q κ - (x κ - a κ).val) := fun κ ↦ by
    rw [hj]
  have hjq : ∀ κ, j κ ≤ q κ := fun κ ↦ by
    rw [hjv]
    rcases le_total (x κ - a κ).val (q κ) with h | h
    · exact (min_le_left _ _).trans h
    · exact (min_le_right _ _).trans (by omega)
  have hfold : rectFold a q x = a + fun κ ↦ (j κ : ZMod n) := by
    rw [hj]
    rfl
  by_cases h1 : (x ν - a ν).val < q ν
  · have hs : rectFoldSign a q ν x = 1 := rectFoldSign_eq_one_iff.2 h1
    rw [stepPullback_of_eq_one _ hs, hfold]
    refine hU j hjq ν ?_
    rw [hjv]
    exact (min_le_left _ _).trans_lt h1
  by_cases h2 : (x ν - a ν).val < 2 * q ν
  · have hs : rectFoldSign a q ν x = -1 :=
      rectFoldSign_eq_neg_one_iff.2 ⟨not_lt.1 h1, h2⟩
    rw [stepPullback_of_eq_neg_one _ hs, map_inv, CStarRing.norm_coe_unitary_inv_sub_one]
    have hj1 : 1 ≤ j ν := by
      rw [hjv]
      exact le_min (by omega) (by omega)
    have e : rectFold a q x - Pi.single ν 1 =
        a + fun κ ↦ ((Function.update j ν (j ν - 1) κ : ℕ) : ZMod n) := by
      rw [hfold]
      funext κ
      by_cases hκ : κ = ν
      · subst hκ
        simp only [Pi.sub_apply, Pi.add_apply, Pi.single_eq_same, Function.update_self]
        rw [Nat.cast_sub hj1, Nat.cast_one]
        ring
      · simp only [Pi.sub_apply, Pi.add_apply, Pi.single_eq_of_ne hκ, sub_zero,
          Function.update_of_ne hκ]
    rw [e]
    refine hU _ (fun κ ↦ ?_) ν ?_
    · by_cases hκ : κ = ν
      · subst hκ
        rw [Function.update_self]
        exact (Nat.sub_le _ _).trans (hjq κ)
      · rw [Function.update_of_ne hκ]
        exact hjq κ
    · rw [Function.update_self]
      have := hjq ν
      omega
  · have hs : rectFoldSign a q ν x = 0 := by
      simp only [rectFoldSign, h1, h2, ↓reduceIte]
    rw [stepPullback_of_eq_zero _ hs, map_one, OneMemClass.coe_one, sub_self, norm_zero]
    exact hb

end Fold

end LatticeGauge

/-- info:
'LatticeGauge.stepPullback_gaugeTransform' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.stepPullback_gaugeTransform

/-- info:
'LatticeGauge.norm_stepPullback_rectFold_sub_one_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.norm_stepPullback_rectFold_sub_one_le
