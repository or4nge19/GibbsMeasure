/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.Matrix.CommonRate

/-!
# The coordinate matrix of a bounded linear map

* `Module.Basis.exists_norm_of_repr_apply_le`: a basis constant bounds the coordinate matrices.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

/-- For a basis `b` there is `C ≥ 0` such that every linear `T` with `‖T X‖ ≤ M ‖X‖` has
coordinate matrix of `L²` operator norm at most `C M`. -/
theorem Module.Basis.exists_norm_of_repr_apply_le {κ V : Type*} [Fintype κ] [DecidableEq κ]
    [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V] (b : Module.Basis κ ℂ V) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (T : V →ₗ[ℂ] V) (M : ℝ), 0 ≤ M → (∀ X, ‖T X‖ ≤ M * ‖X‖) →
      ‖(Matrix.of fun i h : κ ↦ b.repr (T (b h)) i)‖ ≤ C * M := by
  refine ⟨Fintype.card κ * ∑ i, ∑ h, ‖LinearMap.toContinuousLinearMap (b.coord i)‖ * ‖b h‖,
    by positivity, fun T M hM hT ↦ ?_⟩
  have hc : 0 ≤ (∑ i, ∑ h, ‖LinearMap.toContinuousLinearMap (b.coord i)‖ * ‖b h‖) * M := by
    positivity
  have hent : ∀ i h, ‖(Matrix.of fun i h : κ ↦ b.repr (T (b h)) i) i h‖ ≤
      (∑ i, ∑ h, ‖LinearMap.toContinuousLinearMap (b.coord i)‖ * ‖b h‖) * M := by
    intro i h
    rw [Matrix.of_apply, ← Module.Basis.coord_apply]
    have h1 := (LinearMap.toContinuousLinearMap (b.coord i)).le_opNorm (T (b h))
    have h2 : ‖LinearMap.toContinuousLinearMap (b.coord i)‖ * ‖b h‖ ≤
        ∑ i, ∑ h, ‖LinearMap.toContinuousLinearMap (b.coord i)‖ * ‖b h‖ :=
      (Finset.single_le_sum (f := fun h ↦ ‖LinearMap.toContinuousLinearMap (b.coord i)‖ * ‖b h‖)
        (fun _ _ ↦ by positivity) (Finset.mem_univ h)).trans
      (Finset.single_le_sum (f := fun i ↦ ∑ h,
        ‖LinearMap.toContinuousLinearMap (b.coord i)‖ * ‖b h‖)
        (fun _ _ ↦ by positivity) (Finset.mem_univ i))
    calc ‖b.coord i (T (b h))‖ = ‖LinearMap.toContinuousLinearMap (b.coord i) (T (b h))‖ := rfl
      _ ≤ ‖LinearMap.toContinuousLinearMap (b.coord i)‖ * (M * ‖b h‖) :=
          h1.trans (mul_le_mul_of_nonneg_left (hT _) (norm_nonneg _))
      _ = (‖LinearMap.toContinuousLinearMap (b.coord i)‖ * ‖b h‖) * M := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right h2 hM
  refine (Matrix.l2_opNorm_le_card_mul hc hent).trans (le_of_eq ?_)
  ring

/-- info:
'Module.Basis.exists_norm_of_repr_apply_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Module.Basis.exists_norm_of_repr_apply_le
