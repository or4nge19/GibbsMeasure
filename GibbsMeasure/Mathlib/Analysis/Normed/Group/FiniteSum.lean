/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Pi
public import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# Summing bounds for sources on fibres

An additive map applied to a source is the sum of its restrictions to the
fibres of any finite partition. Bounds in the supremum norm of each source
fibre therefore add without charging the cardinality inside a fibre.
-/

@[expose] public section

open Finset

namespace AddMonoidHom

variable {I Y E F : Type*}
  [NormedAddCommGroup E] [NormedAddCommGroup F]

/-- Bounds on sources in individual fibres add over their supporting labels.
The map need only be additive, and the label type need not be finite. -/
theorem norm_apply_le_sum_of_fiber (T : (I → E) →+ F) (q : I → Y) (s : Finset Y)
    {C M : Y → ℝ} (hM : ∀ y ∈ s, 0 ≤ M y)
    (hT : ∀ y ∈ s, ∀ g : I → E,
      (∀ i, g i ≠ 0 → q i = y) → (∀ i, ‖g i‖ ≤ M y) → ‖T g‖ ≤ C y * M y)
    (f : I → E) (hs : ∀ i, f i ≠ 0 → q i ∈ s) (hf : ∀ i, ‖f i‖ ≤ M (q i)) :
    ‖T f‖ ≤ ∑ y ∈ s, C y * M y := by
  classical
  let g : Y → I → E := fun y i ↦ if q i = y then f i else 0
  have hdec : f = ∑ y ∈ s, g y := by
    funext i
    simp only [g]
    by_cases hi : f i = 0
    · simp [hi]
    · simp [hs i hi]
  rw [hdec, map_sum]
  refine (norm_sum_le _ _).trans (sum_le_sum fun y hy ↦ ?_)
  refine hT y hy (g y) (fun i hi ↦ ?_) (fun i ↦ ?_)
  · by_contra h
    exact hi (by simp [g, h])
  · by_cases hi : q i = y
    · simpa only [g, hi, ite_true] using (hf i).trans_eq (congrArg M hi)
    · simpa only [g, hi, ite_false, norm_zero] using hM y hy

end AddMonoidHom

namespace Finset

/-- An exponential bound on each fibre gives a weighted absolute sum. The
weight may consume a specified amount of the exponential decay. -/
theorem sum_weight_mul_exp_le_of_sum_fiber_le {I Y : Type*} [Fintype I] [DecidableEq Y]
    (s : Finset Y) (q : I → Y) (hq : ∀ i, q i ∈ s) (f : I → ℝ) (D W : Y → ℝ)
    {C A σ w t : ℝ} (hC : 0 ≤ C) (hW : ∀ y ∈ s, 0 ≤ W y)
    (hW' : ∀ y ∈ s, W y ≤ A * Real.exp (t * D y))
    (hf : ∀ y ∈ s, ∑ i ∈ univ.filter (fun i ↦ q i = y), f i ≤
      C * Real.exp (-(σ * D y))) :
    ∑ i, W (q i) * Real.exp (w * D (q i)) * f i ≤
      C * A * ∑ y ∈ s, Real.exp (-((σ - w - t) * D y)) := by
  rw [← sum_fiberwise_of_maps_to (fun i _ ↦ hq i)]
  calc
    _ = ∑ y ∈ s, W y * Real.exp (w * D y) *
        ∑ i ∈ univ.filter (fun i ↦ q i = y), f i := by
      refine sum_congr rfl fun y _ ↦ ?_
      rw [mul_sum]
      exact sum_congr rfl fun i hi ↦ by rw [(mem_filter.1 hi).2]
    _ ≤ ∑ y ∈ s, W y * Real.exp (w * D y) *
        (C * Real.exp (-(σ * D y))) :=
      sum_le_sum fun y hy ↦ mul_le_mul_of_nonneg_left (hf y hy)
        (mul_nonneg (hW y hy) (Real.exp_pos _).le)
    _ ≤ ∑ y ∈ s, (A * Real.exp (t * D y)) * Real.exp (w * D y) *
        (C * Real.exp (-(σ * D y))) :=
      sum_le_sum fun y hy ↦ mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (hW' y hy) (Real.exp_pos _).le)
        (mul_nonneg hC (Real.exp_pos _).le)
    _ = _ := by
      rw [mul_sum]
      refine sum_congr rfl fun y _ ↦ ?_
      calc
        _ = C * A * (Real.exp (t * D y) * Real.exp (w * D y) *
            Real.exp (-(σ * D y))) := by ring
        _ = _ := by
          rw [← Real.exp_add, ← Real.exp_add]
          congr 2
          ring

/-- Summing two exponential decays retains the slower rate, with the
summability constant at the difference of the two rates. -/
theorem sum_exp_neg_mul_exp_neg_le_sub {X : Type*} (s : Finset X) {D : X → X → ℝ}
    (htri : ∀ x y z, D x z ≤ D x y + D y z) {r t K : ℝ} (ht : 0 ≤ t)
    (x c : X) (hK : ∑ y ∈ s, Real.exp (-((r - t) * D x y)) ≤ K) :
    ∑ y ∈ s, Real.exp (-(r * D x y)) * Real.exp (-(t * D y c)) ≤
      K * Real.exp (-(t * D x c)) := by
  have hstep (y : X) :
      Real.exp (-(r * D x y)) * Real.exp (-(t * D y c)) ≤
        Real.exp (-((r - t) * D x y)) * Real.exp (-(t * D x c)) := by
    rw [← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
    nlinarith only [mul_le_mul_of_nonneg_left (htri x y c) ht]
  calc
    _ ≤ ∑ y ∈ s, Real.exp (-((r - t) * D x y)) * Real.exp (-(t * D x c)) :=
      sum_le_sum fun y _ ↦ hstep y
    _ = (∑ y ∈ s, Real.exp (-((r - t) * D x y))) * Real.exp (-(t * D x c)) :=
      (sum_mul _ _ _).symm
    _ ≤ _ := mul_le_mul_of_nonneg_right hK (Real.exp_pos _).le

end Finset
