/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Analysis.CStarAlgebra.Spectrum
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.SpecialFunctions.Exponential

/-!
# A self-adjoint element is controlled by `e^{iH} - 1`

YM3/YM3_main.tex @5d883a6, proof of Lemma I-10-97 (L6203–6207): "For `H ∈ 𝔤` with `|H| ≤ π`, the
spectral formula and `sin u ≥ u - u³/6` give `|H| ≤ |e^{iH} - 1| + |H|³/24`."

* `IsSelfAdjoint.norm_le_norm_exp_I_smul_sub_one_add`: for every self-adjoint `H` of a C⋆-algebra,
  `‖H‖ ≤ ‖e^{iH} - 1‖ + ‖H‖³/24`. A point `λ` of the spectrum of `H` with `|λ| = ‖H‖` (the spectral
  radius of a self-adjoint element is its norm) is real, `e^{iλ} - 1` lies in the spectrum of
  `e^{iH} - 1` (spectral mapping of `exp`), so `‖e^{iH} - 1‖ ≥ |e^{iλ} - 1| = 2|sin(λ/2)|`, and
  `2 sin(u/2) ≥ u - u³/24` for `u ≥ 0` (`Real.sin_ge_sub_cube`). The source's `|H| ≤ π` is not
  used.
-/

@[expose] public section

open NormedSpace

/-- **The spectral bound of I-10-97** (YM3 L6203–6207): for self-adjoint `H` in a C⋆-algebra,
`‖H‖ ≤ ‖e^{iH} - 1‖ + ‖H‖³/24`. -/
theorem IsSelfAdjoint.norm_le_norm_exp_I_smul_sub_one_add {A : Type*} [CStarAlgebra A] {H : A}
    (hH : IsSelfAdjoint H) : ‖H‖ ≤ ‖NormedSpace.exp (Complex.I • H) - 1‖ + ‖H‖ ^ 3 / 24 := by
  rcases subsingleton_or_nontrivial A with hA | hA
  · rw [Subsingleton.elim H 0]
    simp
  obtain ⟨k, hk, hkn⟩ := spectrum.exists_nnNorm_eq_spectralRadius_of_nonempty
    (spectrum.nonempty H)
  rw [hH.spectralRadius_eq_nnNorm, ENNReal.coe_inj] at hkn
  have hk1 : ‖k‖ = ‖H‖ := congrArg NNReal.toReal hkn
  set x : ℝ := k.re with hx_def
  have hkx : k = (x : ℂ) := hH.mem_spectrum_eq_re hk
  have hIk : Complex.I • k ∈ spectrum ℂ (Complex.I • H) := by
    have h := (spectrum.smul_mem_smul_iff (r := Units.mk0 Complex.I Complex.I_ne_zero) (a := H)
      (s := k)).2 hk
    simpa [Units.smul_def] using h
  have hexp := spectrum.exp_mem_exp (Complex.I • H) hIk
  have hsub : NormedSpace.exp (Complex.I • k) - 1 ∈
      spectrum ℂ (NormedSpace.exp (Complex.I • H) - 1) := by
    have h := spectrum.sub_singleton_eq (R := ℂ) (NormedSpace.exp (Complex.I • H)) 1
    rw [map_one] at h
    rw [← h]
    exact Set.sub_mem_sub hexp (Set.mem_singleton 1)
  have hle := spectrum.norm_le_norm_of_mem hsub
  have hval : ‖NormedSpace.exp (Complex.I • k) - 1‖ = |2 * Real.sin (x / 2)| := by
    rw [hkx, smul_eq_mul, ← Complex.exp_eq_exp_ℂ, Complex.norm_exp_I_mul_ofReal_sub_one,
      Real.norm_eq_abs]
  have habs : |x| = ‖H‖ := by
    rw [← hk1, hkx, Complex.norm_real, Real.norm_eq_abs]
  -- `2 |sin (x/2)| ≥ 2 sin (|x|/2) ≥ |x| - |x|³/24`
  have hsin : Real.sin (|x| / 2) ≤ |Real.sin (x / 2)| := by
    rcases le_or_gt 0 x with h0 | h0
    · rw [abs_of_nonneg h0]
      exact le_abs_self _
    · rw [abs_of_neg h0, neg_div, Real.sin_neg]
      exact neg_le_abs _
  have hcube := Real.sin_ge_sub_cube (x := |x| / 2) (by positivity)
  rw [hval, abs_mul, abs_two] at hle
  rw [← habs]
  nlinarith
