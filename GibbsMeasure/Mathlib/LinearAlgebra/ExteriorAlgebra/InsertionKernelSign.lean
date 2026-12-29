/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.LinearAlgebra.ExteriorAlgebra.InsertionKernel

/-!
# Changes of orientation in inserted kernels

Changing orientations of the labelled real links acts on both kernel arguments
and on the temporal gradient. The Gaussian divisor is invariant under this action.
-/

@[expose] public section

open ProbabilityTheory Module

namespace ExteriorAlgebra

variable {𝕜 M I S P P' : Type*} [RCLike 𝕜] [AddCommGroup M] [Module 𝕜 M]
  [LinearOrder I] [Fintype I] [Module ℚ (ExteriorAlgebra 𝕜 M)] [Fintype S]
  [AddCommGroup P] [AddCommGroup P']

/-- Reorienting links commutes with insertion when the gradient and phase are transported. -/
theorem insKernel_sign (b : Basis (I ⊕ₗ I) 𝕜 M) (f : M →ₛₗ[starRingEnd 𝕜] M)
    (η : S → ℤˣ) (ω : I → ℝ) (φ : P → I → 𝕜) (φ' : P' → I → 𝕜)
    (d : P →+ (S → ℝ)) (d' : P' →+ (S → ℝ))
    (k : (S → ℝ) → (S → ℝ) → Matrix (Finset I) (Finset I) 𝕜)
    (A B : S → ℝ) (a : P) (a' : P') (hd : d a = η • d' a') (hφ : φ a = φ' a') :
    insKernel b f ω φ d k (η • A) (η • B) a =
      insKernel b f ω φ' d' (fun A B ↦ k (η • A) (η • B)) A B a' := by
  have hadd : η • B + d a = η • (B + d' a') := by rw [hd, smul_add]
  have hgauss : (∏ s, gaussianPDFReal 0 1 ((η • A) s - (η • B) s - d a s)) =
      ∏ s, gaussianPDFReal 0 1 (A s - B s - d' a' s) := by
    apply Finset.prod_congr rfl
    intro s _
    rw [hd]
    change gaussianPDFReal 0 1 (η s • A s - η s • B s - η s • d' a' s) = _
    rcases Int.units_eq_one_or (η s) with hs | hs
    · simp [hs]
    · simp only [hs, Units.smul_def, Units.val_neg, Units.val_one, neg_smul, one_smul]
      rw [show -A s - -B s - -d' a' s = -(A s - B s - d' a' s) by ring]
      exact gaussianPDFReal_zero_one_neg _
  simp only [insKernel, hadd, hgauss, hφ]

end ExteriorAlgebra
