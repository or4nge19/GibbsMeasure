/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.LandauDepthInduction
public import GibbsMeasure.Mathlib.Analysis.CStarAlgebra.UnitaryTelescoping

/-!
# The a priori estimate on the finest retained set

On a torus consisting of retained fine sites the normalisation fixes the gauge.
The inverse estimate then follows from the quadratic error in the exponential.
-/

@[expose] public section

open Finset Complex

namespace LatticeGauge.LargeField

variable {ι A : Type*} [Fintype ι] [LinearOrder ι] [CStarAlgebra A]
  {L N K : ℕ} [NeZero L] [NeZero N]

/-- At the finest level the normalisation fixes the gauge at every site of the root. -/
theorem eq_one_of_normaliser_truncatedDomains_zero
    (F : (ι → ℤ) → Finset (List (ι × Bool)))
    (W V : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A)
    {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))}
    (v : (ι → ZMod (towerSize L N K)) → unitary A)
    (hv : ∀ i ≤ K, ∀ z ∈ levelSites L N K (truncatedDomains Ω 0) i,
      v (towerLift L N K i z) * towerNewNormalizer F W V i z = 1)
    {z : ι → ZMod (towerSize L N K)} (hz : z ∈ Ω 0) : v z = 1 := by
  have ht : towerLift L N K K z = z := by
    simpa only [towerIndex_self] using towerIndex_towerLift (L := L) (N := N) (K := K) le_rfl z
  have hm : z ∈ levelSites L N K (truncatedDomains Ω 0) K := by
    refine mem_image.mpr ⟨z, mem_filter.mpr ⟨hz, ?_⟩, towerIndex_self _⟩
    rw [layer_truncatedDomains (Nat.zero_le K), Nat.sub_self]
    exact Nat.eq_zero_of_le_zero (Multiscale.layer_le _ _ _)
  have := hv K le_rfl z hm
  rwa [ht, towerNewNormalizer_of_le F W V le_rfl, Pi.one_apply, mul_one] at this

/-- On singleton cells the full covariant jet of a small logarithm is bounded by
four times the link distance, independently of the background. -/
theorem norm_ofFun_covariantGradScaling_le_of_truncatedDomains_zero
    (Ω : ℕ → Finset (ι → ZMod (towerSize L N K)))
    (W : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A)
    (Y : FineField ι A L N K) {β : ℝ} (hβ : 0 ≤ β) (hy : ∀ l, ‖(Y l : A)‖ ≤ 1)
    (h : ∀ l, ‖((twistField W Y l : unitary A) : A) - W l‖ ≤ β) :
    let w := fun l ↦ (L : ℝ) ^ linkLayer (Pi.single · 1) K (truncatedDomains Ω 0) l
    ‖ScaledSup.ofFun (covariantGradScaling (Pi.single · 1) W w
      (fun _ ↦ pow_pos (Nat.cast_pos.2 (NeZero.pos L)) _)
      (fun r ↦ w r.1 ^ 2) (fun _ ↦ sq_nonneg _)) (fun l ↦ (Y l : A))‖ ≤ 4 * β := by
  intro w
  have hb (l) : ‖(Y l : A)‖ ≤ 2 * β := by
    have hu : ‖(selfAdjoint.expUnitary (Y l) : A) - 1‖ ≤ β := by
      rw [← CStarRing.norm_mul_coe_unitary _ (W l), sub_mul, one_mul]
      exact h l
    have he := Unitary.norm_coe_expUnitary_sub_one_sub_le (Y l)
    have ht := norm_sub_le ((selfAdjoint.expUnitary (Y l) : A) - 1)
      ((selfAdjoint.expUnitary (Y l) : A) - 1 - I • (Y l : A))
    rw [sub_sub_cancel, norm_smul, norm_I, one_mul] at ht
    change _ ≤ ‖(Y l : A)‖ ^ 2 / 2 at he
    nlinarith only [ht, hu, he, hy l, norm_nonneg (Y l : A)]
  have he : linkLayer (Pi.single · 1) K (truncatedDomains Ω 0) =
      linkLayer (Pi.single · 1) 0 (truncatedDomains Ω 0) := by
    funext l
    unfold linkLayer
    rw [layer_truncatedDomains (Nat.zero_le K) Ω, layer_truncatedDomains (Nat.zero_le K) Ω]
  have hh := norm_ofFun_covariantGradScaling_truncatedDomains_zero_le Ω W
    (fun l ↦ (Y l : A)) (by positivity : 0 ≤ 2 * β) hb
  rw [show 4 * β = 2 * (2 * β) by ring]
  exact (congrArg (fun m : LatticeLink (ι → ZMod (towerSize L N K)) ι → ℕ ↦
    ‖ScaledSup.ofFun (covariantGradScaling (Pi.single · 1) W (fun l ↦ (L : ℝ) ^ m l)
      (fun _ ↦ pow_pos (Nat.cast_pos.2 (NeZero.pos L)) _)
      (fun r ↦ ((L : ℝ) ^ m r.1) ^ 2) (fun _ ↦ sq_nonneg _)) (fun l ↦ (Y l : A))‖)
    he).trans_le hh

end LatticeGauge.LargeField
