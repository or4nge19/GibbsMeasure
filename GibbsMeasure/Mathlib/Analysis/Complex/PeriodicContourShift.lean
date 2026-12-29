/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.Complex.ContourShift

/-!
# Imaginary contour shifts over a box for functions periodic across its faces

Let `F` on `ι → ℂ` (`ι` finite) be holomorphic at every point `w` with `Re w_τ ∈ [a, b]` and
`Im w_τ` between `0` and `s_τ`, and let its values on opposite faces of that region agree:
`F (w + (b - a) e_σ) = F w` when `Re w_σ = a`. Then the integral over the real box `[a, b]^ι` does
not change when every coordinate is moved to `Im = s_τ`
(`Complex.integral_pi_Icc_add_mul_I_eq_of_seam`):

  `∫_{[a, b]^ι} F (θ + i s) dθ = ∫_{[a, b]^ι} F θ dθ`.

Only the region swept by the contour enters: `F` need not be periodic or holomorphic elsewhere.
This is the contour shift for a symbol given on one period whose zero alias is written apart, so
that it is periodic only across the seam of the box (QED3, proof of
`prop:covering-reconstruction-locality`: "periodicity cancels the opposite vertical faces").

* `Complex.intervalIntegral_add_mul_I_eq_of_seam`: one variable, on the rectangle
  `[a, b] × [0, c]` (`integral_boundary_rect_eq_zero_of_differentiableOn`).
* `MeasureTheory.integral_pi_Icc_eq_integral_insertCoord`: Fubini on the box, splitting off one
  coordinate through `Complex.insertCoord`.
* `Complex.integral_pi_Icc_add_single_mul_I_eq_of_seam`: one coordinate of the box.

Searched (pin `d13f23b7`): Mathlib's rectangle theorems
(`Mathlib/Analysis/Complex/CauchyIntegral.lean`) are one-variable; the carrier's
`Complex.integral_add_I_smul_eq` (`ContourShift`) shifts over all of `ℝ^ι` for entire functions,
and `MeasureTheory.norm_integral_pi_Ioc_le_of_polystrip` (`PolystripDecay`) needs periodicity and
holomorphy on the whole polystrip.
-/

@[expose] public section

open MeasureTheory Set Function intervalIntegral
open scoped Interval

namespace Complex

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- **Contour shift across a seam** (one variable): if `f` is holomorphic on the rectangle
`[a, b] × [0, c]` and takes equal values on its vertical sides, then
`∫_a^b f (x + i c) dx = ∫_a^b f x dx`. -/
theorem intervalIntegral_add_mul_I_eq_of_seam {f : ℂ → E} {a b c : ℝ}
    (hd : DifferentiableOn ℂ f ([[a, b]] ×ℂ [[0, c]]))
    (hseam : ∀ y ∈ [[(0 : ℝ), c]], f (b + y * I) = f (a + y * I)) :
    ∫ x : ℝ in a..b, f (x + c * I) = ∫ x : ℝ in a..b, f x := by
  have H := integral_boundary_rect_eq_zero_of_differentiableOn f a (b + c * I) (by simpa using hd)
  simp only [ofReal_re, ofReal_im, add_re, mul_re, I_re, I_im, mul_zero, mul_one, sub_self,
    add_zero, add_im, mul_im, zero_add] at H
  have hv : (∫ y : ℝ in (0 : ℝ)..c, f (b + y * I)) = ∫ y : ℝ in (0 : ℝ)..c, f (a + y * I) :=
    integral_congr fun y hy ↦ hseam y hy
  rw [hv, add_sub_cancel_right, sub_eq_zero] at H
  simpa using H.symm

end Complex

namespace MeasureTheory

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [Fintype ι] in
/-- The preimage of the box `[a, b]^ι` under `insertCoord j`. -/
theorem insertCoord_preimage_pi_Icc (j : ι) (a b : ℝ) :
    Complex.insertCoord j ⁻¹' (univ.pi fun _ ↦ Icc a b) =
      Icc a b ×ˢ (univ.pi fun _ : {i // ¬i = j} ↦ Icc a b) := by
  ext p
  simp only [mem_preimage, mem_univ_pi, mem_prod, Complex.insertCoord_apply]
  refine ⟨fun h ↦ ⟨by simpa using h j, fun i ↦ by simpa [i.2] using h i⟩, fun h i ↦ ?_⟩
  by_cases hi : i = j
  · simpa [hi] using h.1
  · simpa [hi] using h.2 ⟨i, hi⟩

/-- **Fubini on the box `[a, b]^ι`, splitting off the coordinate `j`.** -/
theorem integral_pi_Icc_eq_integral_insertCoord (j : ι) {a b : ℝ} (hab : a ≤ b)
    {f : (ι → ℝ) → E} (hf : IntegrableOn f (univ.pi fun _ ↦ Icc a b)) :
    ∫ θ in univ.pi (fun _ ↦ Icc a b), f θ =
      ∫ ξ in univ.pi (fun _ : {i // ¬i = j} ↦ Icc a b),
        ∫ x : ℝ in a..b, f (Complex.insertCoord j (x, ξ)) := by
  have he := Complex.measurePreserving_insertCoord (ι := ι) j
  set e := Complex.insertCoord (ι := ι) j
  have hres := he.restrict_preimage_emb e.measurableEmbedding (univ.pi fun _ ↦ Icc a b)
  rw [insertCoord_preimage_pi_Icc j a b, ← Measure.prod_restrict] at hres
  have hint : Integrable (fun p ↦ f (e p))
      ((volume.restrict (Icc a b)).prod
        (volume.restrict (univ.pi fun _ : {i // ¬i = j} ↦ Icc a b))) :=
    (hres.integrable_comp_emb e.measurableEmbedding).2 hf
  rw [← hres.integral_comp e.measurableEmbedding, integral_prod_symm _ hint]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ξ ↦ ?_)
  simp only
  rw [intervalIntegral.integral_of_le hab, integral_Icc_eq_integral_Ioc]

end MeasureTheory

namespace Complex

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Contour shift across a seam in one coordinate of the box**: let `t j = 0`. If `F` is
holomorphic at every `w` with `Re w_τ ∈ [a, b]`, `Im w_j` between `0` and `c` and `Im w_τ = t_τ`
for `τ ≠ j`, and `F (w + (b - a) e_j) = F w` at such `w` with `Re w_j = a`, then moving the
`j`-th coordinate of the contour `[a, b]^ι + i t` to `Im = c` does not change the integral. -/
theorem integral_pi_Icc_add_single_mul_I_eq_of_seam {F : (ι → ℂ) → E} (j : ι) {a b : ℝ}
    (hab : a ≤ b) {t : ι → ℝ} (htj : t j = 0) (c : ℝ)
    (hd : ∀ w : ι → ℂ, (∀ τ, (w τ).re ∈ Icc a b) → (w j).im ∈ [[(0 : ℝ), c]] →
      (∀ τ, τ ≠ j → (w τ).im = t τ) → DifferentiableAt ℂ F w)
    (hseam : ∀ w : ι → ℂ, (∀ τ, (w τ).re ∈ Icc a b) → (w j).im ∈ [[(0 : ℝ), c]] →
      (∀ τ, τ ≠ j → (w τ).im = t τ) → (w j).re = a → F (update w j (w j + (b - a))) = F w) :
    ∫ θ in univ.pi (fun _ ↦ Icc a b), F (fun τ ↦ (θ τ : ℂ) + (update t j c τ : ℂ) * I) =
      ∫ θ in univ.pi (fun _ ↦ Icc a b), F (fun τ ↦ (θ τ : ℂ) + (t τ : ℂ) * I) := by
  have hint : ∀ t' : ι → ℝ, (∀ τ, τ ≠ j → t' τ = t τ) → t' j ∈ [[(0 : ℝ), c]] →
      IntegrableOn (fun θ : ι → ℝ ↦ F (fun τ ↦ (θ τ : ℂ) + (t' τ : ℂ) * I))
        (univ.pi fun _ ↦ Icc a b) := by
    intro t' ht' ht'j
    refine ContinuousOn.integrableOn_compact (isCompact_univ_pi fun _ ↦ isCompact_Icc)
      fun θ hθ ↦ ?_
    have hF := hd (fun τ ↦ (θ τ : ℂ) + (t' τ : ℂ) * I)
      (fun τ ↦ by simpa using mem_univ_pi.1 hθ τ) (by simpa using ht'j)
      (fun τ hτ ↦ by simpa using ht' τ hτ)
    exact (hF.continuousAt.comp (f := fun θ : ι → ℝ ↦ fun τ ↦ (θ τ : ℂ) + (t' τ : ℂ) * I)
      (continuous_pi fun τ ↦ (continuous_ofReal.comp (continuous_apply τ)).add
        continuous_const).continuousAt).continuousWithinAt
  rw [MeasureTheory.integral_pi_Icc_eq_integral_insertCoord j hab
      (hint _ (fun τ hτ ↦ update_of_ne hτ c t) (by simp [right_mem_uIcc])),
    MeasureTheory.integral_pi_Icc_eq_integral_insertCoord j hab
      (hint t (fun _ _ ↦ rfl) (by simp [htj]))]
  refine setIntegral_congr_fun (MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc) fun ξ hξ ↦ ?_
  set f : ℂ → E := fun z ↦ F (fun τ ↦ if h : τ = j then z else (ξ ⟨τ, h⟩ : ℂ) + (t τ : ℂ) * I)
    with hf
  have hins : Differentiable ℂ fun z : ℂ ↦
      (fun τ ↦ if h : τ = j then z else (ξ ⟨τ, h⟩ : ℂ) + (t τ : ℂ) * I : ι → ℂ) := by
    refine differentiable_pi.2 fun τ ↦ ?_
    by_cases h : τ = j
    · simp only [h, dite_true]
      exact differentiable_id
    · simp only [h, dite_false]
      exact differentiable_const _
  have hpt : ∀ z : ℂ, z.re ∈ Icc a b →
      (∀ τ, ((fun τ ↦ if h : τ = j then z else (ξ ⟨τ, h⟩ : ℂ) + (t τ : ℂ) * I : ι → ℂ) τ).re ∈
        Icc a b) ∧
      ∀ τ, τ ≠ j → ((fun τ ↦ if h : τ = j then z else (ξ ⟨τ, h⟩ : ℂ) + (t τ : ℂ) * I : ι → ℂ)
        τ).im = t τ := fun z hz ↦ by
    refine ⟨fun τ ↦ ?_, fun τ hτ ↦ by simp [hτ]⟩
    rcases eq_or_ne τ j with rfl | hτ
    · simpa using hz
    · simpa [hτ] using mem_univ_pi.1 hξ ⟨τ, hτ⟩
  have hd' : DifferentiableOn ℂ f ([[a, b]] ×ℂ [[0, c]]) := fun z hz ↦ by
    have hzr : z.re ∈ Icc a b := by simpa [uIcc_of_le hab] using hz.1
    exact ((hd _ (hpt z hzr).1 (by simpa using hz.2) (hpt z hzr).2).comp z
      hins.differentiableAt).differentiableWithinAt
  have hseam' : ∀ y ∈ [[(0 : ℝ), c]], f (b + y * I) = f (a + y * I) := fun y hy ↦ by
    have hz : ((a : ℂ) + y * I).re ∈ Icc a b := by simpa using left_mem_Icc.2 hab
    have h := hseam _ (hpt _ hz).1 (by simpa using hy) (hpt _ hz).2 (by simp)
    simp only [hf]
    rw [← h]
    congr 1
    funext τ
    rcases eq_or_ne τ j with rfl | hτ
    · simp only [dite_true, update_self]
      ring
    · simp [hτ]
  have hL : ∀ x : ℝ, F (fun τ ↦ ((insertCoord j (x, ξ) τ : ℝ) : ℂ) + (update t j c τ : ℂ) * I) =
      f (x + c * I) := fun x ↦ by
    simp only [hf]
    congr 1
    funext τ
    rw [insertCoord_apply]
    rcases eq_or_ne τ j with rfl | hτ
    · simp
    · simp [hτ]
  have hR : ∀ x : ℝ, F (fun τ ↦ ((insertCoord j (x, ξ) τ : ℝ) : ℂ) + (t τ : ℂ) * I) = f x :=
    fun x ↦ by
      simp only [hf]
      congr 1
      funext τ
      rw [insertCoord_apply]
      rcases eq_or_ne τ j with rfl | hτ
      · simp [htj]
      · simp [hτ]
  simp only [hL, hR]
  exact intervalIntegral_add_mul_I_eq_of_seam hd' hseam'

/-- **Contour shift over a box across its seams**: if `F` is holomorphic at every `w` with
`Re w_τ ∈ [a, b]` and `Im w_τ` between `0` and `s_τ`, and `F (w + (b - a) e_σ) = F w` at such `w`
with `Re w_σ = a`, then `∫_{[a, b]^ι} F (θ + i s) dθ = ∫_{[a, b]^ι} F θ dθ`. The coordinates are
moved one at a time (`integral_pi_Icc_add_single_mul_I_eq_of_seam`). -/
theorem integral_pi_Icc_add_mul_I_eq_of_seam {F : (ι → ℂ) → E} {a b : ℝ} (hab : a ≤ b)
    (s : ι → ℝ)
    (hd : ∀ w : ι → ℂ, (∀ τ, (w τ).re ∈ Icc a b) → (∀ τ, (w τ).im ∈ [[(0 : ℝ), s τ]]) →
      DifferentiableAt ℂ F w)
    (hseam : ∀ w : ι → ℂ, (∀ τ, (w τ).re ∈ Icc a b) → (∀ τ, (w τ).im ∈ [[(0 : ℝ), s τ]]) →
      ∀ σ, (w σ).re = a → F (update w σ (w σ + (b - a))) = F w) :
    ∫ θ in univ.pi (fun _ ↦ Icc a b), F (fun τ ↦ (θ τ : ℂ) + (s τ : ℂ) * I) =
      ∫ θ in univ.pi (fun _ ↦ Icc a b), F (fun τ ↦ (θ τ : ℂ)) := by
  set δs : Finset ι → ι → ℝ := fun S τ ↦ if τ ∈ S then s τ else 0 with hδs
  have hδ : ∀ S τ, δs S τ ∈ [[(0 : ℝ), s τ]] := fun S τ ↦ by
    simp only [hδs]
    split_ifs
    · exact right_mem_uIcc
    · exact left_mem_uIcc
  have key : ∀ S : Finset ι,
      ∫ θ in univ.pi (fun _ ↦ Icc a b), F (fun τ ↦ (θ τ : ℂ) + (δs S τ : ℂ) * I) =
        ∫ θ in univ.pi (fun _ ↦ Icc a b), F (fun τ ↦ (θ τ : ℂ)) := by
    intro S
    induction S using Finset.induction_on with
    | empty => simp [hδs]
    | insert j S hj ih =>
      rw [← ih]
      have hupd : δs (insert j S) = update (δs S) j (s j) := by
        funext τ
        rcases eq_or_ne τ j with rfl | hτ
        · simp [hδs]
        · simp [hδs, hτ]
      rw [hupd]
      have hreg : ∀ w : ι → ℂ, (w j).im ∈ [[(0 : ℝ), s j]] →
          (∀ τ, τ ≠ j → (w τ).im = δs S τ) → ∀ τ, (w τ).im ∈ [[(0 : ℝ), s τ]] :=
        fun w hwj hw τ ↦ by
          rcases eq_or_ne τ j with rfl | hτ
          · exact hwj
          · rw [hw τ hτ]
            exact hδ S τ
      exact integral_pi_Icc_add_single_mul_I_eq_of_seam j hab (by simp [hδs, hj]) (s j)
        (fun w hre hwj hw ↦ hd w hre (hreg w hwj hw))
        (fun w hre hwj hw ↦ hseam w hre (hreg w hwj hw) j)
  simpa only [hδs, Finset.mem_univ, ite_true] using key Finset.univ

/-- **The bound on a shifted contour bounds the integral**: under the hypotheses of
`integral_pi_Icc_add_mul_I_eq_of_seam`, if `‖F (θ + i s)‖ ≤ M` on the real box, then
`‖∫_{[a, b]^ι} F θ dθ‖ ≤ M (b - a)^d`, `d = #ι`. -/
theorem norm_integral_pi_Icc_le_of_seam {F : (ι → ℂ) → E} {a b : ℝ} (hab : a ≤ b) (s : ι → ℝ)
    {M : ℝ}
    (hd : ∀ w : ι → ℂ, (∀ τ, (w τ).re ∈ Icc a b) → (∀ τ, (w τ).im ∈ [[(0 : ℝ), s τ]]) →
      DifferentiableAt ℂ F w)
    (hseam : ∀ w : ι → ℂ, (∀ τ, (w τ).re ∈ Icc a b) → (∀ τ, (w τ).im ∈ [[(0 : ℝ), s τ]]) →
      ∀ σ, (w σ).re = a → F (update w σ (w σ + (b - a))) = F w)
    (hM : ∀ θ : ι → ℝ, (∀ τ, θ τ ∈ Icc a b) →
      ‖F (fun τ ↦ (θ τ : ℂ) + (s τ : ℂ) * I)‖ ≤ M) :
    ‖∫ θ in univ.pi (fun _ ↦ Icc a b), F (fun τ ↦ (θ τ : ℂ))‖ ≤
      M * (b - a) ^ Fintype.card ι := by
  have hvol : volume (univ.pi fun _ : ι ↦ Icc a b) =
      ENNReal.ofReal ((b - a) ^ Fintype.card ι) := by
    rw [volume_pi_pi]
    simp only [Real.volume_Icc, Finset.prod_const, Finset.card_univ]
    rw [ENNReal.ofReal_pow (sub_nonneg.2 hab)]
  rw [← integral_pi_Icc_add_mul_I_eq_of_seam hab s hd hseam]
  refine (norm_setIntegral_le_of_norm_le_const (by rw [hvol]; exact ENNReal.ofReal_lt_top)
    fun θ hθ ↦ hM θ fun τ ↦ mem_univ_pi.1 hθ τ).trans_eq ?_
  rw [measureReal_def, hvol, ENNReal.toReal_ofReal (pow_nonneg (sub_nonneg.2 hab) _)]

end Complex
