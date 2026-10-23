/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
public import Mathlib.Analysis.Fourier.FourierTransformDeriv

/-!
# Postcomposition, complexification and the Fourier transform of Schwartz maps

For a continuous linear map `L` of the values of a Schwartz map:

* `SchwartzMap.lineDerivOp_postcompCLM`: `∂_{m} (f.postcompCLM L) = (∂_{m} f).postcompCLM L`;
* `SchwartzMap.fourier_postcompCLM_apply`, `SchwartzMap.fourier_postcompCLM_eq`: for `L`
  complex-linear, `𝓕 (f.postcompCLM L) w = L (𝓕 f w)`, i.e.
  `𝓕 (f.postcompCLM L) = (𝓕 f).postcompCLM L`.

The complexification `SchwartzMap.ofRealCLM : 𝓢(E, ℝ) →L[ℝ] 𝓢(E, ℂ)` is the postcomposition with
`Complex.ofRealCLM`, `ofRealCLM f x = (f x : ℂ)` (`SchwartzMap.ofRealCLM_apply`); it commutes
with line derivatives (`SchwartzMap.lineDerivOp_ofRealCLM`).

For a measure of temperate growth, `x ↦ (1 + ‖x‖) ^ k * ‖f x‖` is integrable
(`SchwartzMap.integrable_one_add_norm_pow_mul`), from `SchwartzMap.integrable_pow_mul` and
`(1 + t) ^ k ≤ 2 ^ (k - 1) * (1 + t ^ k)` (`add_pow_le`).

**Explicit decay of the Fourier transform**: `(1 + ‖w‖)ᴺ ‖𝓕 f w‖ ≤ 2ᴺ (1 + 2ᴺ) ∑_{j ≤ N} ∫ ‖Dʲ f‖`
(`SchwartzMap.one_add_norm_pow_mul_norm_fourier_le`), from Mathlib's
`Real.pow_mul_norm_iteratedFDeriv_fourier_le` at orders `0` and `N`.

## Searches

Mathlib `d13f23b7` has `SchwartzMap.postcompCLM` (with `postcompCLM_apply`,
`postcompCLM_postcompCLM`), the Fourier transform of an evaluation
(`SchwartzMap.fourier_evalCLM_eq`) and of a line derivative (`SchwartzMap.fourier_lineDerivOp_eq`),
the line derivative of a precomposition (`SchwartzMap.lineDerivOp_compCLMOfContinuousLinearEquiv`)
and the weight `‖x‖ ^ k` (`SchwartzMap.integrable_pow_mul`), but no derivative or Fourier
transform of a postcomposition, no complexification of real Schwartz maps and no weight
`(1 + ‖x‖) ^ k`. Searched Mathlib and the carrier for `postcompCLM`, `ofReal` in
`Mathlib/Analysis/Distribution`, `lineDerivOp_postcomp`, `fourier_postcompCLM_`,
`integrable_one_add_norm_pow`. The carrier's `MeasureTheory.Lp.fourier_postcompCLM`
(`GibbsMeasure.Mathlib.Analysis.Fourier.LpSpace`) is the case `L : F →L[ℂ] F` of
`SchwartzMap.fourier_postcompCLM_apply`.
-/

@[expose] public section

open MeasureTheory FourierTransform LineDeriv

namespace SchwartzMap

section Postcomp

variable {𝕜 E F G : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace 𝕜 F]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedSpace 𝕜 G]

/-- The line derivative commutes with the postcomposition by a continuous linear map. -/
theorem lineDerivOp_postcompCLM (L : F →L[𝕜] G) (m : E) (f : 𝓢(E, F)) :
    ∂_{m} (f.postcompCLM L) = (∂_{m} f).postcompCLM L := by
  ext x
  have h := ((L.restrictScalars ℝ).hasFDerivAt.comp x (f.hasFDerivAt x)).fderiv
  simp only [lineDerivOp_apply_eq_fderiv, postcompCLM_apply]
  change fderiv ℝ (⇑(L.restrictScalars ℝ) ∘ ⇑f) x m = _
  rw [h]
  rfl

end Postcomp

section Fourier

variable {V E G : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup G] [NormedSpace ℂ G] [CompleteSpace G]

/-- The Fourier transform commutes with the postcomposition by a continuous complex-linear map,
pointwise: `𝓕 (f.postcompCLM L) w = L (𝓕 f w)`. -/
theorem fourier_postcompCLM_apply (L : E →L[ℂ] G) (f : 𝓢(V, E)) (w : V) :
    𝓕 (f.postcompCLM L) w = L (𝓕 f w) := by
  rw [fourier_coe, fourier_coe, Real.fourier_eq, Real.fourier_eq,
    ← L.integral_comp_comm ((Real.fourierIntegral_convergent_iff w).2 f.integrable)]
  refine integral_congr_ae (ae_of_all _ fun v ↦ ?_)
  simp only [postcompCLM_apply, Circle.smul_def, map_smul]

/-- The Fourier transform commutes with the postcomposition by a continuous complex-linear
map. -/
theorem fourier_postcompCLM_eq (L : E →L[ℂ] G) (f : 𝓢(V, E)) :
    𝓕 (f.postcompCLM L) = (𝓕 f).postcompCLM L := by
  ext w
  exact fourier_postcompCLM_apply L f w

end Fourier

section OfReal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The complexification `x ↦ (f x : ℂ)` of a real Schwartz map, as a continuous real-linear
map. -/
noncomputable def ofRealCLM : 𝓢(E, ℝ) →L[ℝ] 𝓢(E, ℂ) :=
  postcompCLM Complex.ofRealCLM

@[simp]
theorem ofRealCLM_apply (f : 𝓢(E, ℝ)) (x : E) : ofRealCLM f x = (f x : ℂ) :=
  rfl

/-- The complexification commutes with line derivatives. -/
theorem lineDerivOp_ofRealCLM (m : E) (f : 𝓢(E, ℝ)) :
    ∂_{m} (ofRealCLM f) = ofRealCLM (∂_{m} f) :=
  lineDerivOp_postcompCLM _ m f

end OfReal

section Integrable

variable {D V : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D] [MeasurableSpace D]
  [BorelSpace D] [SecondCountableTopology D] [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- `x ↦ (1 + ‖x‖) ^ k * ‖f x‖` is integrable for a Schwartz map `f` and a measure of temperate
growth. -/
theorem integrable_one_add_norm_pow_mul (μ : Measure D) [μ.HasTemperateGrowth] (f : 𝓢(D, V))
    (k : ℕ) : Integrable (fun x ↦ (1 + ‖x‖) ^ k * ‖f x‖) μ := by
  refine (((f.integrable_pow_mul μ 0).add (f.integrable_pow_mul μ k)).const_mul
    (2 ^ (k - 1))).mono' (by fun_prop) (Filter.Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_of_nonneg (by positivity)]
  simp only [Pi.add_apply, pow_zero, one_mul]
  calc (1 + ‖x‖) ^ k * ‖f x‖ ≤ 2 ^ (k - 1) * (1 ^ k + ‖x‖ ^ k) * ‖f x‖ := by
        gcongr
        exact add_pow_le zero_le_one (norm_nonneg x) k
    _ = _ := by ring

end Integrable

section FourierDecay

variable {V E : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- **Explicit decay of the Fourier transform**: `(1 + ‖w‖)ᴺ ‖𝓕 f w‖` is bounded by
`2ᴺ (1 + 2ᴺ) ∑_{j ≤ N} ∫ ‖Dʲ f‖`. -/
theorem one_add_norm_pow_mul_norm_fourier_le (f : 𝓢(V, E)) (N : ℕ) (w : V) :
    (1 + ‖w‖) ^ N * ‖𝓕 (f : V → E) w‖ ≤
      2 ^ N * (1 + 2 ^ N) * ∑ j ∈ Finset.range (N + 1), ∫ v, ‖iteratedFDeriv ℝ j f v‖ := by
  set S : ℕ → ℝ := fun n ↦ ∑ j ∈ Finset.range (n + 1), ∫ v, ‖iteratedFDeriv ℝ j f v‖
  have hpow : ∀ n, ‖w‖ ^ n * ‖𝓕 (f : V → E) w‖ ≤ 2 ^ n * S n := by
    intro n
    have h := Real.pow_mul_norm_iteratedFDeriv_fourier_le (K := ⊤) (N := ⊤) (f.smooth ⊤)
      (fun k n _ _ ↦ f.integrable_pow_mul_iteratedFDeriv volume k n) (k := 0) (n := n) le_top
      le_top w
    rw [Finset.sum_product, Finset.range_one, Finset.sum_singleton] at h
    simpa [S, norm_iteratedFDeriv_zero] using h
  have hS : S 0 ≤ S N :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.2 (by omega))
      fun j _ _ ↦ integral_nonneg fun v ↦ norm_nonneg _
  have hSN : 0 ≤ S N := Finset.sum_nonneg fun j _ ↦ integral_nonneg fun v ↦ norm_nonneg _
  have h1 : (1 + ‖w‖) ^ N ≤ 2 ^ N * (1 + ‖w‖ ^ N) := by
    rcases le_total ‖w‖ 1 with h | h
    · calc (1 + ‖w‖) ^ N ≤ 2 ^ N := pow_le_pow_left₀ (by positivity) (by linarith) N
        _ ≤ 2 ^ N * (1 + ‖w‖ ^ N) :=
          le_mul_of_one_le_right (by positivity) (by linarith [pow_nonneg (norm_nonneg w) N])
    · calc (1 + ‖w‖) ^ N ≤ (2 * ‖w‖) ^ N := pow_le_pow_left₀ (by positivity) (by linarith) N
        _ = 2 ^ N * ‖w‖ ^ N := mul_pow 2 ‖w‖ N
        _ ≤ 2 ^ N * (1 + ‖w‖ ^ N) := by gcongr; linarith
  have h0 := hpow 0
  have hN := hpow N
  simp only [pow_zero, one_mul] at h0
  calc (1 + ‖w‖) ^ N * ‖𝓕 (f : V → E) w‖ ≤ 2 ^ N * (1 + ‖w‖ ^ N) * ‖𝓕 (f : V → E) w‖ := by
        gcongr
    _ = 2 ^ N * (‖𝓕 (f : V → E) w‖ + ‖w‖ ^ N * ‖𝓕 (f : V → E) w‖) := by ring
    _ ≤ 2 ^ N * (S N + 2 ^ N * S N) := by gcongr; linarith
    _ = _ := by ring

end FourierDecay

end SchwartzMap
