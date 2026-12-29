/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.LinearAlgebra.Matrix.WeightedImage

/-!
# Transposes of intertwining matrices

Let `O₂ P_b = P_a O₁` for matrices `P_a`, `P_b` (pullbacks) with `P_aᵀ P_a = c • 1`, `c ≠ 0`
(the pullback multiplies the pairing by `c`, which makes the pairing on its range
nondegenerate), and let `O₂ᵀ` map the range of `P_a` into the range of `P_b`, in the form
`P_b P_bᵀ (O₂ᵀ P_a) = c • O₂ᵀ P_a`. Then the transposes intertwine: `O₂ᵀ P_a = P_b O₁ᵀ`. The
range condition holds when `O₂` intertwines the periodizations `P_a P_aᵀ` and `P_b P_bᵀ`. For a
weighted image along `π` (`Matrix.IsWeightedImage`) the pullback is the matrix
`(t, j) ↦ [π t = j] w(t)`, its pairing is `c • 1` when every fibre carries `∑ w² = c`, and its
periodization is `(t, t') ↦ [π t = π t'] w(t) w(t')`.

* `Matrix.transpose_mul_eq_mul_transpose_of_mul_eq`: the range form;
* `Matrix.transpose_mul_eq_mul_transpose_of_mul_eq_of_commute`: the commuting form;
* `Matrix.isWeightedImage_iff_mul_eq`: a weighted image is an intertwining of the weighted
  pullback matrix;
* `Matrix.IsWeightedImage.transpose_of_commute`: the transpose of a weighted image.
-/

@[expose] public section

open Finset

namespace Matrix

section Rect

variable {ι₁ ι₂ κ₁ κ₂ K : Type*} [Fintype ι₁] [Fintype ι₂] [Fintype κ₁] [Fintype κ₂]
  [DecidableEq ι₁] [Field K]

/-- **Transposes of intertwining matrices intertwine**: if `O₂ P_b = P_a O₁`, `P_aᵀ P_a = c • 1`
with `c ≠ 0`, and `O₂ᵀ` maps the range of `P_a` into the range of `P_b`
(`P_b P_bᵀ (O₂ᵀ P_a) = c • (O₂ᵀ P_a)`), then `O₂ᵀ P_a = P_b O₁ᵀ`. -/
theorem transpose_mul_eq_mul_transpose_of_mul_eq {Pa : Matrix ι₂ ι₁ K} {Pb : Matrix κ₂ κ₁ K}
    {O₁ : Matrix ι₁ κ₁ K} {O₂ : Matrix ι₂ κ₂ K} {c : K} (hc : c ≠ 0) (h : O₂ * Pb = Pa * O₁)
    (hPa : Paᵀ * Pa = c • 1) (hran : Pb * Pbᵀ * (O₂ᵀ * Pa) = c • (O₂ᵀ * Pa)) :
    O₂ᵀ * Pa = Pb * O₁ᵀ := by
  have key : c • (O₂ᵀ * Pa) = c • (Pb * O₁ᵀ) := by
    calc c • (O₂ᵀ * Pa) = Pb * Pbᵀ * (O₂ᵀ * Pa) := hran.symm
      _ = Pb * (O₂ * Pb)ᵀ * Pa := by rw [transpose_mul]; simp only [Matrix.mul_assoc]
      _ = Pb * O₁ᵀ * (Paᵀ * Pa) := by rw [h, transpose_mul]; simp only [Matrix.mul_assoc]
      _ = c • (Pb * O₁ᵀ) := by rw [hPa, Matrix.mul_smul, Matrix.mul_one]
  calc O₂ᵀ * Pa = c⁻¹ • c • (O₂ᵀ * Pa) := by rw [smul_smul, inv_mul_cancel₀ hc, one_smul]
    _ = c⁻¹ • c • (Pb * O₁ᵀ) := by rw [key]
    _ = Pb * O₁ᵀ := by rw [smul_smul, inv_mul_cancel₀ hc, one_smul]

/-- **Transposes of intertwining matrices intertwine, commuting form**: if `O₂ P_b = P_a O₁`,
`P_aᵀ P_a = c • 1` with `c ≠ 0`, and `O₂` intertwines the periodizations,
`P_a P_aᵀ O₂ = O₂ P_b P_bᵀ`, then `O₂ᵀ P_a = P_b O₁ᵀ`. -/
theorem transpose_mul_eq_mul_transpose_of_mul_eq_of_commute {Pa : Matrix ι₂ ι₁ K}
    {Pb : Matrix κ₂ κ₁ K} {O₁ : Matrix ι₁ κ₁ K} {O₂ : Matrix ι₂ κ₂ K} {c : K} (hc : c ≠ 0)
    (h : O₂ * Pb = Pa * O₁) (hPa : Paᵀ * Pa = c • 1)
    (hcomm : Pa * Paᵀ * O₂ = O₂ * (Pb * Pbᵀ)) :
    O₂ᵀ * Pa = Pb * O₁ᵀ := by
  refine transpose_mul_eq_mul_transpose_of_mul_eq hc h hPa ?_
  have ht : O₂ᵀ * (Pa * Paᵀ) = Pb * Pbᵀ * O₂ᵀ := by
    simpa only [transpose_mul, transpose_transpose] using congrArg transpose hcomm
  rw [← Matrix.mul_assoc, ← ht, Matrix.mul_assoc, Matrix.mul_assoc, hPa, Matrix.mul_smul,
    Matrix.mul_one, Matrix.mul_smul]

end Rect

section Square

variable {ι ι' K : Type*} [Fintype ι] [Fintype ι'] [DecidableEq ι] [Field K]

/-- **A weighted image is an intertwining of the weighted pullback matrix**: `A` is the
`w`-weighted image of `A₁` along `π` iff `A P = P A₁` for `P(t, j) = [π t = j] w(t)`. -/
theorem isWeightedImage_iff_mul_eq {π : ι' → ι} {w : ι' → K} {A : Matrix ι' ι' K}
    {A₁ : Matrix ι ι K} :
    IsWeightedImage π w A A₁ ↔
      A * of (fun t j ↦ if π t = j then w t else 0) =
        of (fun t j ↦ if π t = j then w t else 0) * A₁ := by
  have hl : ∀ s j, (A * of (fun t j ↦ if π t = j then w t else 0)) s j =
      ∑ t with π t = j, A s t * w t := fun s j ↦ by
    rw [Matrix.mul_apply, Finset.sum_filter]
    exact Finset.sum_congr rfl fun t _ ↦ by rw [of_apply, mul_ite, mul_zero]
  have hr : ∀ s j, (of (fun t j ↦ if π t = j then w t else 0) * A₁) s j =
      w s * A₁ (π s) j := fun s j ↦ by
    rw [Matrix.mul_apply, Finset.sum_eq_single (π s)
      (fun b _ hb ↦ by rw [of_apply, ite_eq_right (Ne.symm hb), zero_mul])
      (fun h ↦ absurd (Finset.mem_univ _) h), of_apply, ite_eq_left rfl]
  exact ⟨fun h ↦ ext fun s j ↦ by rw [hl, hr, h s j], fun h s j ↦ by rw [← hl, ← hr, h]⟩

omit [Fintype ι] in
/-- **The transpose of a weighted image is a weighted image**: let `A` be the `w`-weighted image
of `A₁` along `π`, let every fibre carry `∑_{π t = j} w(t)² = c ≠ 0`, and let `A` commute with
the periodization `Q(t, t') = [π t = π t'] w(t) w(t')`. Then `Aᵀ` is the `w`-weighted image of
`A₁ᵀ`. -/
theorem IsWeightedImage.transpose_of_commute [Finite ι] {π : ι' → ι} {w : ι' → K}
    {A : Matrix ι' ι' K} {A₁ : Matrix ι ι K} (h : IsWeightedImage π w A A₁) {c : K} (hc : c ≠ 0)
    (hfib : ∀ j, ∑ t with π t = j, w t * w t = c)
    (hcomm : A * of (fun t t' ↦ if π t = π t' then w t * w t' else 0) =
      of (fun t t' ↦ if π t = π t' then w t * w t' else 0) * A) :
    IsWeightedImage π w Aᵀ A₁ᵀ := by
  have : Fintype ι := Fintype.ofFinite ι
  set P : Matrix ι' ι K := of fun t j ↦ if π t = j then w t else 0 with hPdef
  have hP : A * P = P * A₁ := isWeightedImage_iff_mul_eq.1 h
  have hPP : Pᵀ * P = c • (1 : Matrix ι ι K) := by
    ext j j'
    rw [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite, mul_one,
        mul_zero]
    have hterm : ∀ t, Pᵀ j t * P t j' =
        if π t = j then (if j = j' then w t * w t else 0) else 0 := fun t ↦ by
      simp only [hPdef, transpose_apply, of_apply]
      split_ifs <;> simp_all
    rw [Finset.sum_congr rfl fun t _ ↦ hterm t, ← Finset.sum_filter]
    split_ifs with hj
    · exact hfib j
    · simp
  have hQ : P * Pᵀ = of (fun t t' ↦ if π t = π t' then w t * w t' else 0) := by
    ext t t'
    rw [Matrix.mul_apply, Finset.sum_eq_single (π t)
      (fun b _ hb ↦ by simp only [hPdef, transpose_apply, of_apply, ite_eq_right (Ne.symm hb),
        zero_mul])
      (fun h ↦ absurd (Finset.mem_univ _) h)]
    simp only [hPdef, transpose_apply, of_apply]
    by_cases htt : π t = π t'
    · simp [htt]
    · simp [htt, Ne.symm htt]
  refine isWeightedImage_iff_mul_eq.2 ?_
  exact transpose_mul_eq_mul_transpose_of_mul_eq_of_commute hc hP hPP (by rw [hQ, hcomm])

end Square

end Matrix
