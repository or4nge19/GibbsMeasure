/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Analysis.Calculus.LogDeriv
public import GibbsMeasure.Mathlib.Analysis.Calculus.Deriv.Periodic

/-!
# Analyticity and periodicity of logarithmic derivatives

The logarithmic derivative is analytic wherever the original analytic function is nonzero,
and inherits its periods. These facts avoid choosing a branch of the logarithm.
-/

@[expose] public section

variable {𝕜 𝕜' : Type*} [NontriviallyNormedField 𝕜] [NontriviallyNormedField 𝕜']
  [NormedAlgebra 𝕜 𝕜'] {f : 𝕜 → 𝕜'}

/-- The logarithmic derivative of a periodic function has the same period. -/
protected theorem Function.Periodic.logDeriv {c : 𝕜} (hf : Function.Periodic f c) :
    Function.Periodic (logDeriv f) c := by
  intro x
  simp only [logDeriv_apply, hf x, hf.deriv x]

/-- An analytic function has an analytic logarithmic derivative away from its zeros. -/
protected theorem AnalyticAt.logDeriv [CompleteSpace 𝕜'] {x : 𝕜}
    (hf : AnalyticAt 𝕜 f x) (h0 : f x ≠ 0) : AnalyticAt 𝕜 (logDeriv f) x :=
  hf.deriv.div hf h0

/-- The logarithmic derivative is analytic on a neighborhood of every point of a zero-free set. -/
protected theorem AnalyticOnNhd.logDeriv [CompleteSpace 𝕜'] {s : Set 𝕜}
    (hf : AnalyticOnNhd 𝕜 f s) (h0 : ∀ x ∈ s, f x ≠ 0) :
    AnalyticOnNhd 𝕜 (logDeriv f) s :=
  fun x hx ↦ (hf x hx).logDeriv (h0 x hx)
