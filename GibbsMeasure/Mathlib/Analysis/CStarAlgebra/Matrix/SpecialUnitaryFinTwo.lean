/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.CStarAlgebra.Spectrum
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import GibbsMeasure.Mathlib.Topology.Algebra.Star.SpecialUnitary

/-!
# Spectra of unitaries and the eigenvalue `-1` of `SU(2)`

* `spectrum.subset_slitPlane_iff_of_unitary`: a unitary of a C⋆-algebra has spectrum in the slit
  plane `ℂ ∖ (-∞, 0]` iff `-1` is not in its spectrum (the spectrum lies on the unit circle).
* `Matrix.specialUnitaryGroup.neg_one_mem_spectrum_iff_fin_two`: `-1` is an eigenvalue of
  `g ∈ SU(2)` only for `g = -1` (`det (g + 1) = 2 + tr g`), hence
  `Matrix.specialUnitaryGroup.spectrum_subset_slitPlane_iff_fin_two`: the spectrum of `g` lies in
  the slit plane iff `g ≠ -1`.
* `Matrix.specialUnitaryGroup.nhdsNE_one_neBot_fin_two`: `SU(2)` has no isolated points (the
  rotations `!![cos t, -sin t; sin t, cos t]` tend to `1`), so its Haar measures have no atoms
  (`MeasureTheory.Measure.IsHaarMeasure.nullSingletonClass`).

Staged for `Mathlib.Analysis.CStarAlgebra.Spectrum` (the first) and
`Mathlib.LinearAlgebra.UnitaryGroup` (the `SU(2)` facts).
-/

@[expose] public section

open Complex Set Filter Topology
open scoped Matrix.Norms.L2Operator

/-! ### Spectra of unitaries and of `SU(2)` -/

/-- **A unitary has spectrum in the slit plane iff `-1` is not an eigenvalue**: its spectrum lies
on the unit circle, which meets `(-∞, 0]` only at `-1`. -/
theorem spectrum.subset_slitPlane_iff_of_unitary {A : Type*} [CStarAlgebra A] {u : A}
    (hu : u ∈ unitary A) : spectrum ℂ u ⊆ slitPlane ↔ (-1 : ℂ) ∉ spectrum ℂ u := by
  refine ⟨fun h h₁ ↦ ?_, fun h z hz ↦ ?_⟩
  · exact (by norm_num [mem_slitPlane_iff] : (-1 : ℂ) ∉ slitPlane) (h h₁)
  · have hz₁ := spectrum.norm_eq_one_of_unitary hu hz
    rw [mem_slitPlane_iff]
    by_contra hc
    push Not at hc
    have hsq := Complex.sq_norm z
    rw [hz₁, Complex.normSq_apply, hc.2] at hsq
    have hre : z.re = -1 := by nlinarith
    exact h (by rwa [show z = -1 from Complex.ext (by simp [hre]) (by simp [hc.2])] at hz)

namespace Matrix.specialUnitaryGroup

/-- **The eigenvalue `-1` of a special unitary `2 × 2` matrix**: `-1` is an eigenvalue of
`g ∈ SU(2)` only for `g = -1`. Indeed `det (g + 1) = 2 + tr g` vanishes only if both diagonal
entries, of modulus at most `1`, are `-1`, and then the rows of norm `1` force the off-diagonal
entries to vanish. -/
theorem neg_one_mem_spectrum_iff_fin_two (g : specialUnitaryGroup (Fin 2) ℂ) :
    (-1 : ℂ) ∈ spectrum ℂ (g : Matrix (Fin 2) (Fin 2) ℂ) ↔
      (g : Matrix (Fin 2) (Fin 2) ℂ) = -1 := by
  obtain ⟨g, hg⟩ := g
  obtain ⟨hu, hdet⟩ := mem_specialUnitaryGroup_iff.1 hg
  change -1 ∈ spectrum ℂ g ↔ g = -1
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rw [spectrum.mem_iff, isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not, det_fin_two]
      at h
    rw [det_fin_two] at hdet
    simp only [map_neg, map_one, Matrix.sub_apply, Matrix.neg_apply, one_apply_eq, one_apply_ne,
      ne_eq, zero_ne_one, not_false_eq_true, one_ne_zero, neg_zero] at h
    have htr : g 0 0 + g 1 1 = -2 := by linear_combination h - hdet
    have key (z w : ℂ) (hz : ‖z‖ ≤ 1) (hw : ‖w‖ ≤ 1) (hzw : z + w = -2) : z = -1 := by
      have hre := congrArg Complex.re hzw
      have him := congrArg Complex.im hzw
      simp only [add_re, neg_re, re_ofNat, add_im, neg_im, im_ofNat, neg_zero] at hre him
      have hz2 := Complex.sq_norm z
      have hw2 := Complex.sq_norm w
      rw [Complex.normSq_apply] at hz2 hw2
      have hz' : ‖z‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg z]
      have hw' : ‖w‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg w]
      have h₁ : z.re = -1 := by nlinarith
      have h₂ : z.im = 0 := by nlinarith
      exact Complex.ext (by simp [h₁]) (by simp [h₂])
    have h00 : g 0 0 = -1 := key _ _ (entry_norm_bound_of_unitary hu 0 0)
      (entry_norm_bound_of_unitary hu 1 1) htr
    have h11 : g 1 1 = -1 := key _ _ (entry_norm_bound_of_unitary hu 1 1)
      (entry_norm_bound_of_unitary hu 0 0) (by rw [add_comm, htr])
    have hrow (i j : Fin 2) (hij : i ≠ j) (hii : g i i = -1) : g i j = 0 := by
      have h1 := congrFun (congrFun (mem_unitaryGroup_iff.1 hu) i) i
      simp only [Matrix.mul_apply, Fin.sum_univ_two, star_apply, RCLike.star_def, one_apply_eq]
        at h1
      have h2 : g i j * (starRingEnd ℂ) (g i j) = 0 := by
        fin_cases i <;> fin_cases j <;> simp_all
      rw [Complex.mul_conj', sq_eq_zero_iff, ofReal_eq_zero, norm_eq_zero] at h2
      exact h2
    have h01 := hrow 0 1 (by decide) h00
    have h10 := hrow 1 0 (by decide) h11
    ext i j
    fin_cases i <;> fin_cases j <;> simp [h00, h01, h10, h11]
  · rw [h, spectrum.mem_iff, map_neg, map_one, sub_self]
    exact not_isUnit_zero

/-- A special unitary `2 × 2` matrix has spectrum in the slit plane `ℂ ∖ (-∞, 0]` iff it is
not `-1`. -/
theorem spectrum_subset_slitPlane_iff_fin_two (g : specialUnitaryGroup (Fin 2) ℂ) :
    spectrum ℂ (g : Matrix (Fin 2) (Fin 2) ℂ) ⊆ slitPlane ↔
      (g : Matrix (Fin 2) (Fin 2) ℂ) ≠ -1 := by
  exact (spectrum.subset_slitPlane_iff_of_unitary (mem_specialUnitaryGroup_iff.1 g.2).1).trans
    (not_congr (neg_one_mem_spectrum_iff_fin_two g))

/-- **`SU(2)` has no isolated points**: the rotations `!![cos t, -sin t; sin t, cos t]` of `SU(2)`
tend to `1` as `t → 0⁺` and differ from `1` for `0 < t < π`. Hence a Haar measure on `SU(2)` has
no atoms (`MeasureTheory.Measure.IsHaarMeasure.nullSingletonClass`). -/
instance nhdsNE_one_neBot_fin_two : (𝓝[≠] (1 : specialUnitaryGroup (Fin 2) ℂ)).NeBot := by
  have hcs (t : ℝ) : (Real.cos t : ℂ) ^ 2 + (Real.sin t : ℂ) ^ 2 = 1 := by
    exact_mod_cast Real.cos_sq_add_sin_sq t
  have hmem (t : ℝ) : !![(Real.cos t : ℂ), -(Real.sin t : ℂ); (Real.sin t : ℂ), (Real.cos t : ℂ)] ∈
      specialUnitaryGroup (Fin 2) ℂ := by
    rw [mem_specialUnitaryGroup_iff, mem_unitaryGroup_iff, det_fin_two]
    refine ⟨?_, ?_⟩
    · ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two, -Complex.ofReal_cos, -Complex.ofReal_sin] <;>
        first | linear_combination hcs t | ring
    · simp only [of_apply, cons_val', cons_val_zero, cons_val_one, cons_val_fin_one,
        empty_val']
      linear_combination hcs t
  let f : ℝ → specialUnitaryGroup (Fin 2) ℂ := fun t ↦ ⟨_, hmem t⟩
  have hf : Continuous f := by
    refine Continuous.subtype_mk (continuous_matrix fun i j ↦ ?_) _
    fin_cases i <;> fin_cases j <;> simp <;> fun_prop
  have hf₀ : f 0 = 1 := Subtype.ext (by ext i j; fin_cases i <;> fin_cases j <;> simp [f])
  have hne (t : ℝ) (ht : t ∈ Ioo 0 Real.pi) : f t ≠ 1 := fun h ↦ by
    have h₁₀ := congrFun (congrFun (congrArg Subtype.val h) 1) 0
    simp [f, -Complex.ofReal_sin] at h₁₀
    linarith [Real.sin_pos_of_pos_of_lt_pi ht.1 ht.2]
  have hlim : Tendsto f (𝓝[>] 0) (𝓝 1) := by
    rw [← hf₀]
    exact (hf.tendsto 0).mono_left nhdsWithin_le_nhds
  exact (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within f hlim
    (eventually_of_mem (Ioo_mem_nhdsGT Real.pi_pos) hne)).neBot

end Matrix.specialUnitaryGroup
