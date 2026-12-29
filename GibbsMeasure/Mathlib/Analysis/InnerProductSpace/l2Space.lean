/-
Copyright (c) 2026 Tjeerd Jan Heeringa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tjeerd Jan Heeringa
-/
module

public import Mathlib.Analysis.InnerProductSpace.l2Space

/-!
# Parseval's identity for a Hilbert basis

For a Hilbert basis `b` of an inner product space, the squared norm of `x` is the sum of the
squared norms of its coefficients `⟪b i, x⟫`: `HilbertBasis.hasSum_norm_inner_sq`,
`HilbertBasis.tsum_norm_inner_sq`, and the same in `ℝ≥0` (`HilbertBasis.tsum_nnNorm_inner_sq`) and
in `ℝ≥0∞` (`HilbertBasis.tsum_eNorm_inner_sq`).

## Provenance

Mathlib master (Mathlib PR #45852, Tjeerd Jan Heeringa, commit `83e85adc6e`, 2026-11-18) for
`Mathlib/Analysis/InnerProductSpace/l2Space.lean`, after the pin `d13f23b7`: the eight declarations
of the PR at their names, statements and proofs; delete this file at a pin that has them. Pin
adaptation (the name is absent at the pin: a failed build and a declaration grep): Mathlib master's
`eNorm_eq_nnNorm` is the pin's `enorm_eq_nnnorm`.
-/

@[expose] public section

open scoped NNReal ENNReal

variable {ι 𝕜 : Type*} [RCLike 𝕜] {E : Type*}
variable [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]

local notation "⟪" x ", " y "⟫" => inner 𝕜 x y

namespace HilbertBasis

/-- **Parseval's identity**: the squared norm of `x` is the sum of the squared norms
of its coefficients `⟪b i, x⟫` with respect to a Hilbert basis `b`. -/
protected theorem hasSum_norm_inner_sq (b : HilbertBasis ι 𝕜 E) (x : E) :
    HasSum (fun i => ‖⟪b i, x⟫‖ ^ 2) (‖x‖ ^ 2) := by
  simpa [b.repr_apply_apply] using lp.hasSum_norm (by simp) (b.repr x)

protected theorem summable_norm_inner_sq (b : HilbertBasis ι 𝕜 E) (x : E) :
    Summable fun i => ‖⟪b i, x⟫‖ ^ 2 :=
  (b.hasSum_norm_inner_sq x).summable

/-- **Parseval's identity**: the squared norm of `x` is the sum of the squared norms
of its coefficients `⟪b i, x⟫` with respect to a Hilbert basis `b`. -/
protected theorem tsum_norm_inner_sq (b : HilbertBasis ι 𝕜 E) (x : E) :
    ∑' i, ‖⟪b i, x⟫‖ ^ 2 = ‖x‖ ^ 2 :=
  (b.hasSum_norm_inner_sq x).tsum_eq

/-- **Parseval's identity**: the squared nnNorm of `x` is the sum of the squared
nnNorms of its coefficients `⟪b i, x⟫` with respect to a Hilbert basis `b`. -/
protected theorem hasSum_nnNorm_inner_sq (b : HilbertBasis ι 𝕜 E) (x : E) :
    HasSum (fun i => ‖⟪b i, x⟫‖₊ ^ 2) (‖x‖₊ ^ 2) := by
  simpa [← NNReal.hasSum_coe] using b.hasSum_norm_inner_sq x

protected theorem summable_nnNorm_inner_sq (b : HilbertBasis ι 𝕜 E) (x : E) :
    Summable fun i => ‖⟪b i, x⟫‖₊ ^ 2 :=
  (b.hasSum_nnNorm_inner_sq x).summable

/-- **Parseval's identity**: the squared nnNorm of `x` is the sum of the squared
nnNorms of its coefficients `⟪b i, x⟫` with respect to a Hilbert basis `b`. -/
protected theorem tsum_nnNorm_inner_sq (b : HilbertBasis ι 𝕜 E) (x : E) :
    ∑' i, ‖⟪b i, x⟫‖₊ ^ 2 = ‖x‖₊ ^ 2 :=
  (b.hasSum_nnNorm_inner_sq x).tsum_eq

/-- **Parseval's identity**: the squared eNorm of `x` is the sum of the squared
eNorms of its coefficients `⟪b i, x⟫` with respect to a Hilbert basis `b`. -/
protected theorem hasSum_eNorm_inner_sq (b : HilbertBasis ι 𝕜 E) (x : E) :
    HasSum (fun i => ‖⟪b i, x⟫‖ₑ ^ 2) (‖x‖ₑ ^ 2) := by
  simp_rw [eNorm_eq_nnNorm, ← ENNReal.coe_pow]
  exact ENNReal.hasSum_coe.mpr (b.hasSum_nnNorm_inner_sq x)

/-- **Parseval's identity**: the squared eNorm of `x` is the sum of the squared
eNorms of its coefficients `⟪b i, x⟫` with respect to a Hilbert basis `b`. -/
protected theorem tsum_eNorm_inner_sq (b : HilbertBasis ι 𝕜 E) (x : E) :
    ∑' i, ‖⟪b i, x⟫‖ₑ ^ 2 = ‖x‖ₑ ^ 2 :=
  (b.hasSum_eNorm_inner_sq x).tsum_eq

end HilbertBasis
