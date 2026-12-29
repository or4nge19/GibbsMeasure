/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.LinearAlgebra.Matrix.Symmetric

/-!
# The entries of a symmetric matrix from a weighted bound of its form

* `Matrix.IsSymm.norm_apply_le_of_norm_star_dotProduct_mulVec_le`: over `ℝ` or `ℂ`, if a
  symmetric matrix `A` has `‖v* A v‖ ≤ ∑ₖ wₖ ‖vₖ‖²` for every vector `v`, then
  `‖A i j‖ ≤ (wᵢ + wⱼ) / 2` for all `i`, `j`: polarisation at `eᵢ ± eⱼ`,
  `(eᵢ + eⱼ)* A (eᵢ + eⱼ) - (eᵢ - eⱼ)* A (eᵢ - eⱼ) = 4 A i j`, and the parallelogram law for
  the weights.
-/

@[expose] public section

open Finset

namespace Matrix

variable {m 𝕜 : Type*} [Fintype m] [RCLike 𝕜]

/-- **The entries of a symmetric matrix from a weighted bound of its form** (polarisation at
`eᵢ ± eⱼ`): if `‖v* A v‖ ≤ ∑ₖ wₖ ‖vₖ‖²` for every vector `v`, then `‖A i j‖ ≤ (wᵢ + wⱼ) / 2`.
The diagonal `i = j` is the case `v = 2 eᵢ`. -/
theorem IsSymm.norm_apply_le_of_norm_star_dotProduct_mulVec_le {A : Matrix m m 𝕜}
    (hA : A.IsSymm) {w : m → ℝ}
    (h : ∀ v : m → 𝕜, ‖star v ⬝ᵥ (A *ᵥ v)‖ ≤ ∑ k, w k * ‖v k‖ ^ 2) (i j : m) :
    ‖A i j‖ ≤ (w i + w j) / 2 := by
  classical
  have hs (a : m) : star (Pi.single a (1 : 𝕜) : m → 𝕜) = (Pi.single a (1 : 𝕜) : m → 𝕜) := by
    rw [← Pi.single_star (f := fun _ ↦ 𝕜), star_one]
  have he (a c : m) : (Pi.single a (1 : 𝕜) : m → 𝕜) ⬝ᵥ (A *ᵥ (Pi.single c (1 : 𝕜) : m → 𝕜)) =
      A a c := by
    rw [single_one_dotProduct, mulVec_single_one]
    rfl
  have hpol : star ((Pi.single i (1 : 𝕜) : m → 𝕜) + Pi.single j 1) ⬝ᵥ
        (A *ᵥ ((Pi.single i (1 : 𝕜) : m → 𝕜) + Pi.single j 1)) -
      star ((Pi.single i (1 : 𝕜) : m → 𝕜) - Pi.single j 1) ⬝ᵥ
        (A *ᵥ ((Pi.single i (1 : 𝕜) : m → 𝕜) - Pi.single j 1)) = 4 * A i j := by
    rw [star_add, star_sub, hs, hs, mulVec_add, mulVec_sub, add_dotProduct, dotProduct_add,
      dotProduct_add, sub_dotProduct, dotProduct_sub, dotProduct_sub, he, he, he, he,
      hA.apply i j]
    ring
  have hpar (k : m) :
      w k * ‖(Pi.single i (1 : 𝕜) + Pi.single j 1 : m → 𝕜) k‖ ^ 2 +
        w k * ‖(Pi.single i (1 : 𝕜) - Pi.single j 1 : m → 𝕜) k‖ ^ 2 =
      2 * (w k * ‖(Pi.single i (1 : 𝕜) : m → 𝕜) k‖ ^ 2) +
        2 * (w k * ‖(Pi.single j (1 : 𝕜) : m → 𝕜) k‖ ^ 2) := by
    have hp := parallelogram_law_with_norm 𝕜 ((Pi.single i (1 : 𝕜) : m → 𝕜) k)
      ((Pi.single j (1 : 𝕜) : m → 𝕜) k)
    rw [Pi.add_apply, Pi.sub_apply]
    linear_combination w k * hp
  have hsingle (a : m) : ∑ k, w k * ‖(Pi.single a (1 : 𝕜) : m → 𝕜) k‖ ^ 2 = w a := by
    rw [Fintype.sum_eq_single a fun k hk ↦ by rw [Pi.single_eq_of_ne hk, norm_zero]; ring,
      Pi.single_eq_same, norm_one, one_pow, mul_one]
  have h4 : ‖(4 : 𝕜) * A i j‖ ≤ 2 * w i + 2 * w j := by
    rw [← hpol]
    refine (norm_sub_le _ _).trans ((add_le_add (h _) (h _)).trans (le_of_eq ?_))
    rw [← Finset.sum_add_distrib, Finset.sum_congr rfl fun k _ ↦ hpar k, Finset.sum_add_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum, hsingle, hsingle]
  rw [norm_mul, RCLike.norm_ofNat] at h4
  linarith

end Matrix

/-- info:
'Matrix.IsSymm.norm_apply_le_of_norm_star_dotProduct_mulVec_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Matrix.IsSymm.norm_apply_le_of_norm_star_dotProduct_mulVec_le
