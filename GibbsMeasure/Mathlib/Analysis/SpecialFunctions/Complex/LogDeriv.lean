/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
public import Mathlib.Analysis.Complex.RealDeriv

/-!
# The derivative of the logarithm of a complex norm

Along a differentiable real curve, `log ‖f‖` has derivative `Re (f' / f)` wherever `f` is nonzero.
Either `f` or `-f` lies in the slit plane, so the local complex logarithm proves the formula
without a global choice of branch.
-/

@[expose] public section

/-- The real logarithm of the norm of a nonzero complex curve has derivative `Re (f' / f)`. -/
theorem HasDerivAt.log_norm {f : ℝ → ℂ} {f' : ℂ} {x : ℝ}
    (hf : HasDerivAt f f' x) (h0 : f x ≠ 0) :
    HasDerivAt (fun t ↦ Real.log ‖f t‖) (f' / f x).re x := by
  have hslit {g : ℝ → ℂ} {g' : ℂ} (hg : HasDerivAt g g' x)
      (hx : g x ∈ Complex.slitPlane) :
      HasDerivAt (fun t ↦ Real.log ‖g t‖) (g' / g x).re x := by
    simpa only [Function.comp_def, Complex.reCLM_apply, Complex.log_re] using
      Complex.reCLM.hasFDerivAt.comp_hasDerivAt x (hg.clog_real hx)
  rcases Complex.mem_slitPlane_or_neg_mem_slitPlane h0 with h | h
  · exact hslit hf h
  · simpa only [Pi.neg_apply, norm_neg, neg_div_neg_eq] using hslit hf.neg h
