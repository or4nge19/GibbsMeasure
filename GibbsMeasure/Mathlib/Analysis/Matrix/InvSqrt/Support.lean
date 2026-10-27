/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.Matrix.InvSqrt.Compression

/-!
# The support projection and the pseudo-inverse square root

For a real symmetric matrix `A`, the **support projection** `P_A = 1_{t ≠ 0}(A)`
(`Matrix.supportProjection`) is the orthogonal projection onto the range of `A`, and for
positive semidefinite `A` the **pseudo-inverse square root** `A^{+1/2} = f(A)`,
`f(t) = t^{-1/2}` for `t ≠ 0` and `f(0) = 0` (`Matrix.pseudoInvSqrt`), is a square root of the
covariance of the Gaussian with density `exp (-⟨v, A v⟩ / 2)` on the range of `A`:

* `pseudoInvSqrt_mul_mul_self`: `A^{+1/2} A A^{+1/2} = P_A`;
* `transpose_supportProjection`, `supportProjection_mul_self`: `P_A` is symmetric and idempotent;
* `mul_supportProjection`: `A P_A = A`, so `A (1 - P_A) = 0`;
  `pseudoInvSqrt_mul_supportProjection`: `A^{+1/2} P_A = A^{+1/2}`;
* `supportProjection_eq_pseudoInvSqrt_mul`: `P_A = A^{+1/2} (A A^{+1/2})`, so the range of
  `A^{+1/2}` contains that of `P_A`.

Both are continuous functional calculus of `A` with functions that are continuous on its finite
spectrum (`Set.Finite.continuousOn`).
-/

@[expose] public section

noncomputable section

open Finset

namespace Matrix

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- **The support projection** `1_{t ≠ 0}(A)`: the orthogonal projection onto the range of a real
symmetric matrix. -/
def supportProjection (A : Matrix n n ℝ) : Matrix n n ℝ :=
  cfc (fun t : ℝ ↦ if t = 0 then 0 else 1) A

/-- **The pseudo-inverse square root** `A^{+1/2}`: `t^{-1/2}` on the nonzero spectrum and `0` on the
kernel. -/
def pseudoInvSqrt (A : Matrix n n ℝ) : Matrix n n ℝ :=
  cfc (fun t : ℝ ↦ if t = 0 then 0 else (√t)⁻¹) A

theorem continuousOn_spectrum (A : Matrix n n ℝ) (f : ℝ → ℝ) : ContinuousOn f (spectrum ℝ A) :=
  (Set.toFinite _).continuousOn f

theorem transpose_supportProjection (A : Matrix n n ℝ) :
    (supportProjection A)ᵀ = supportProjection A := by
  have h : IsSelfAdjoint (supportProjection A) := IsSelfAdjoint.cfc
  rwa [IsSelfAdjoint, star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] at h

theorem transpose_pseudoInvSqrt (A : Matrix n n ℝ) : (pseudoInvSqrt A)ᵀ = pseudoInvSqrt A := by
  have h : IsSelfAdjoint (pseudoInvSqrt A) := IsSelfAdjoint.cfc
  rwa [IsSelfAdjoint, star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] at h

/-- The support projection is idempotent. -/
theorem supportProjection_mul_self (A : Matrix n n ℝ) :
    supportProjection A * supportProjection A = supportProjection A := by
  rw [supportProjection, ← cfc_mul _ _ A (continuousOn_spectrum A _) (continuousOn_spectrum A _)]
  refine cfc_congr fun t _ ↦ ?_
  split_ifs <;> simp

/-- **`A P_A = A`**: `A` vanishes on the kernel of its support projection. -/
theorem mul_supportProjection {A : Matrix n n ℝ} (hA : IsSelfAdjoint A) :
    A * supportProjection A = A := by
  conv_lhs => lhs; rw [← cfc_id' ℝ A hA]
  rw [supportProjection, ← cfc_mul _ _ A (continuousOn_spectrum A _)
    (continuousOn_spectrum A _)]
  conv_rhs => rw [← cfc_id' ℝ A hA]
  refine cfc_congr fun t _ ↦ ?_
  split_ifs with h <;> simp [h]

/-- **`A^{+1/2} A A^{+1/2} = P_A`** for positive semidefinite `A`. -/
theorem pseudoInvSqrt_mul_mul_self {A : Matrix n n ℝ} (hA : A.PosSemidef) :
    pseudoInvSqrt A * A * pseudoInvSqrt A = supportProjection A := by
  have hsa : IsSelfAdjoint A := hA.1
  have hspec : ∀ t ∈ spectrum ℝ A, 0 ≤ t := by
    rw [hA.1.spectrum_real_eq_range_eigenvalues]
    rintro _ ⟨i, rfl⟩
    exact hA.eigenvalues_nonneg i
  conv_lhs => lhs; rhs; rw [← cfc_id' ℝ A hsa]
  rw [pseudoInvSqrt, ← cfc_mul _ _ A (continuousOn_spectrum A _) (continuousOn_spectrum A _),
    ← cfc_mul _ _ A (continuousOn_spectrum A _) (continuousOn_spectrum A _), supportProjection]
  refine cfc_congr fun t ht ↦ ?_
  have h := hspec t ht
  split_ifs with h0
  · simp
  · have hs : (√t) ≠ 0 := (Real.sqrt_pos.2 (lt_of_le_of_ne h (Ne.symm h0))).ne'
    field_simp
    rw [Real.sq_sqrt h]

/-- `A^{+1/2} P_A = A^{+1/2}`: the pseudo-inverse square root vanishes off the range of `A`. -/
theorem pseudoInvSqrt_mul_supportProjection (A : Matrix n n ℝ) :
    pseudoInvSqrt A * supportProjection A = pseudoInvSqrt A := by
  rw [pseudoInvSqrt, supportProjection, ← cfc_mul _ _ A (continuousOn_spectrum A _)
    (continuousOn_spectrum A _)]
  refine cfc_congr fun t _ ↦ ?_
  split_ifs <;> simp

/-- `P_A = A^{+1/2} (A A^{+1/2})`: the range of `A^{+1/2}` contains that of `P_A`. -/
theorem supportProjection_eq_pseudoInvSqrt_mul {A : Matrix n n ℝ} (hA : A.PosSemidef) :
    supportProjection A = pseudoInvSqrt A * (A * pseudoInvSqrt A) := by
  rw [← Matrix.mul_assoc, pseudoInvSqrt_mul_mul_self hA]

end Matrix
