/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.Abelian.ContourLocality
public import GibbsMeasure.Model.LatticeGauge.Abelian.NestedContourSymmetry
public import GibbsMeasure.Mathlib.Data.ZMod.TorusLift

/-!
# Comparing nested contour sums through different quotient maps

Nested contour sums through two quotient maps agree when the pulled-back fields agree on the
block read by the sum. The quotient groups may differ. On a torus whose side is a multiple of
the block side, a canonical representative and any lift give the same nested contour functional.
-/

@[expose] public section

open Finset

namespace LatticeGauge.Abelian

variable {ι X Y : Type*} [Fintype ι] [DecidableEq ι] [AddCommGroup X] [AddCommGroup Y]

/-- Nested contour sums on different quotient groups agree when their pulled-back real fields
agree on the block containing the common lift. -/
theorem nestedContourSumₗ_eq_of_eq_on_block (p : (ι → ℤ) →+ X) (p' : (ι → ℤ) →+ Y)
    {L : ℕ} (hL : Odd L) (k : ℕ) (x : ι → ℤ)
    (A : LatticeLink X ι → ℝ) (A' : LatticeLink Y ι → ℝ)
    (hA : ∀ z μ, blockIndex (L ^ k) z = blockIndex (L ^ k) x →
      A ⟨p z, μ⟩ = A' ⟨p' z, μ⟩) :
    nestedContourSumₗ p L k x A = nestedContourSumₗ p' L k x A' := by
  have hp : nestedContourSumₗ p L k x A =
      nestedContourSumₗ (AddMonoidHom.id (ι → ℤ)) L k x
        (fun l ↦ A ⟨p l.site, l.dir⟩) := by
    rw [nestedContourSumₗ_apply_eq, nestedContourSumₗ_apply_eq]
    rfl
  have hp' : nestedContourSumₗ p' L k x A' =
      nestedContourSumₗ (AddMonoidHom.id (ι → ℤ)) L k x
        (fun l ↦ A' ⟨p' l.site, l.dir⟩) := by
    rw [nestedContourSumₗ_apply_eq, nestedContourSumₗ_apply_eq]
    rfl
  rw [hp, hp', ← sub_eq_zero]
  apply abs_eq_zero.mp
  apply le_antisymm ?_ (abs_nonneg _)
  have hzero := abs_nestedContourSumₗ_le_of_block (AddMonoidHom.id (ι → ℤ)) hL k x
    (A := fun l ↦ A ⟨p l.site, l.dir⟩ - A' ⟨p' l.site, l.dir⟩)
    (ε := 0) le_rfl (fun z μ hz ↦ by
      change |A ⟨p z, μ⟩ - A' ⟨p' z, μ⟩| ≤ 0
      simp only [hA z μ hz, sub_self, abs_zero, le_refl])
  change |nestedContourSumₗ (AddMonoidHom.id (ι → ℤ)) L k x
    ((fun l ↦ A ⟨p l.site, l.dir⟩) - (fun l ↦ A' ⟨p' l.site, l.dir⟩))| ≤ _ at hzero
  simpa only [map_sub, mul_zero] using hzero

/-- The complex-linear extensions have the same locality across different quotient groups. -/
theorem complexExtend_nestedContourSumₗ_eq_of_eq_on_block
    (p : (ι → ℤ) →+ X) (p' : (ι → ℤ) →+ Y) {L : ℕ} (hL : Odd L) (k : ℕ) (x : ι → ℤ)
    (A : LatticeLink X ι → ℂ) (A' : LatticeLink Y ι → ℂ)
    (hA : ∀ z μ, blockIndex (L ^ k) z = blockIndex (L ^ k) x →
      A ⟨p z, μ⟩ = A' ⟨p' z, μ⟩) :
    (nestedContourSumₗ p L k x).complexExtend A =
      (nestedContourSumₗ p' L k x).complexExtend A' := by
  apply Complex.ext
  · rw [LinearMap.re_complexExtend, LinearMap.re_complexExtend]
    exact nestedContourSumₗ_eq_of_eq_on_block p p' hL k x _ _
      (fun z μ hz ↦ congrArg Complex.re (hA z μ hz))
  · rw [LinearMap.im_complexExtend, LinearMap.im_complexExtend]
    exact nestedContourSumₗ_eq_of_eq_on_block p p' hL k x _ _
      (fun z μ hz ↦ congrArg Complex.im (hA z μ hz))

/-- A canonical torus representative and every other lift define the same nested contour
functional when the torus side is a multiple of the block side. -/
theorem nestedContourSumₗ_torusLift_torusCast {N L : ℕ} [NeZero N] (hL : 0 < L) (k : ℕ)
    (hN : L ^ k ∣ N) (x : ι → ℤ) :
    nestedContourSumₗ (ZMod.torusCast N) L k (ZMod.torusLift (ZMod.torusCast N x)) =
      nestedContourSumₗ (ZMod.torusCast N) L k x := by
  obtain ⟨d, hd⟩ := hN
  have hx := ZMod.eq_torusLift_torusCast_add_smul N x
  have hNd : (N : ℤ) • (fun i ↦ x i / N) =
      ((L ^ k : ℕ) : ℤ) • ((d : ℤ) • fun i ↦ x i / N) := by
    rw [← mul_smul, hd, Nat.cast_mul]
  conv_rhs => rw [hx, hNd]
  apply (nestedContourSumₗ_add_pow_smul _ hL _ _ ?_).symm
  rw [← hNd, ZMod.torusCast_smul_self]

end LatticeGauge.Abelian
