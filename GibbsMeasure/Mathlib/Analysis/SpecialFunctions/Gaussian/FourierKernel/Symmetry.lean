/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.SpecialFunctions.Gaussian.FourierKernel

/-!
# Reflection of Gaussian Fourier kernels

Simultaneous reflection of the spatial and complex linear parameters preserves the
native matrix Gaussian kernel. In particular every centred kernel is even.
-/

@[expose] public section

open Matrix Complex

namespace Matrix

/-- Reflecting both parameters preserves the Gaussian Fourier kernel. -/
theorem gaussianKernel_neg_neg {ι : Type*} [Fintype ι] [DecidableEq ι]
    (B : Matrix ι ι ℝ) (L : ι → ℂ) (x : ι → ℝ) :
    gaussianKernel B (-L) (-x) = gaussianKernel B L x := by
  have hJ : -L + I • (ofReal ∘ (-x)) = -(L + I • (ofReal ∘ x)) := by
    ext i
    simp [add_comm]
  simp only [gaussianKernel, hJ, Matrix.mulVec_neg, neg_dotProduct, dotProduct_neg, neg_neg]

end Matrix
