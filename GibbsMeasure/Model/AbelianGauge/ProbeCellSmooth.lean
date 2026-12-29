/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.ReferenceCellResponse
public import GibbsMeasure.Model.AbelianGauge.ProbeVariance

/-!
# Smoothness and derivative bounds of the cell copies of a two-form

The cell copies of a two-form (`wallForm`, and `referenceCellForm` for the placed probe; QED3.tex
31a47c5 l.17144–17153 with `U_{r'} β(x) = (∧² r') β(r'^{-1} x)` of l.17179) are smooth when the
form is, and a bound `B` of the first and of the second partial derivatives of every component
passes to every copy with the same `B` (l.17238–17240: "Translations and coordinate reflections
preserve these norms"; the sign `s_α s_γ` of `∧² r'` and the sign `s_i` of a reflected direction
have modulus one).

* `partialDeriv_comp_sub`, `exists_reflectPoint_eq_add`,
  `partialDeriv_const_mul_comp_reflectPoint`: the partial derivatives of a translate and of a
  signed reflection.
* `contDiff_abs_partialDeriv_le_translateForm`, `…_reflectForm`, `…_wallLayer`, `…_wallForm`,
  `…_referenceCellForm`: smoothness and the two derivative bounds pass to every copy.

## Searches

`git grep -n -E '(theorem|lemma|def|abbrev|instance|structure|class) +[^ ]*<fragment>'` on the
carrier (pattern tested on the qualified `IsWeightedImage.isUnit`): `contDiff_reflectForm`,
`contDiff_wallForm`, `partialDeriv_reflectForm`, `partialDeriv_translateForm`,
`contDiff_reflectPoint`, `partialDeriv_comp_sub`, `abs_reflSign`: 0 hits; the translate is
`contDiff_hasCompactSupport_translateForm` (ProbeQuarticResponse, with compact support).
-/

@[expose] public section

open scoped ContDiff

namespace AbelianGauge

/-- The sign of a coordinate reflection has modulus one. -/
theorem abs_reflSign (μ α : Fin 3) : |reflSign μ α| = 1 := by
  unfold reflSign
  split_ifs <;> norm_num

/-- **The partial derivatives of a translate**: `∂_i (y ↦ F(y - v)) = (∂_i F)(· - v)`. -/
theorem partialDeriv_comp_sub (i : Fin 3) (F : ProbeSpace → ℝ) (v y : ProbeSpace) :
    partialDeriv i (fun y ↦ F (y - v)) y = partialDeriv i F (y - v) := by
  simp only [partialDeriv]
  rw [fderiv_comp_sub v]

/-- **The reflection `y_μ ↦ h - y_μ` is affine**: it is `R y + h e_μ` for a continuous linear
map `R` with `R e_i = s_i e_i` (`s_i = reflSign μ i`). -/
theorem exists_reflectPoint_eq_add (μ : Fin 3) (h : ℝ) :
    ∃ R : ProbeSpace →L[ℝ] ProbeSpace, (∀ w, reflectPoint μ h w = R w + h • unitVec μ) ∧
      ∀ i, R (unitVec i) = reflSign μ i • unitVec i := by
  obtain ⟨R, hR⟩ : ∃ R : ProbeSpace →L[ℝ] ProbeSpace, ∀ w j, R w j = reflSign μ j * w j :=
    ⟨ContinuousLinearMap.pi fun j ↦ reflSign μ j • ContinuousLinearMap.proj j, fun w j ↦ by
      simp⟩
  refine ⟨R, fun w ↦ funext fun j ↦ ?_, fun i ↦ funext fun j ↦ ?_⟩
  · rw [Pi.add_apply, hR, Pi.smul_apply, smul_eq_mul]
    by_cases hj : j = μ
    · subst hj
      simp [reflectPoint, reflSign, unitVec]
      ring
    · simp [reflectPoint, reflSign, hj, unitVec]
  · rw [hR, Pi.smul_apply, smul_eq_mul]
    by_cases hj : j = i
    · rw [hj]
    · simp [unitVec, Pi.single_eq_of_ne hj]

theorem contDiff_reflectPoint (μ : Fin 3) (h : ℝ) : ContDiff ℝ ∞ (reflectPoint μ h) := by
  obtain ⟨R, hR, -⟩ := exists_reflectPoint_eq_add μ h
  rw [show reflectPoint μ h = fun w ↦ R w + h • unitVec μ from funext hR]
  exact R.contDiff.add contDiff_const

/-- **The partial derivatives of a signed reflection**: for a differentiable `F`,
`∂_i (y ↦ c F(R_μ y)) = c s_i (∂_i F)(R_μ ·)`, `R_μ` the reflection `y_μ ↦ h - y_μ`. -/
theorem partialDeriv_const_mul_comp_reflectPoint {F : ProbeSpace → ℝ} (hF : Differentiable ℝ F)
    (c : ℝ) (μ : Fin 3) (h : ℝ) (i : Fin 3) :
    partialDeriv i (fun y ↦ c * F (reflectPoint μ h y)) =
      fun y ↦ c * reflSign μ i * partialDeriv i F (reflectPoint μ h y) := by
  obtain ⟨R, hR, hRe⟩ := exists_reflectPoint_eq_add μ h
  funext y
  have hd : HasFDerivAt (reflectPoint μ h) R y := by
    rw [show reflectPoint μ h = fun w ↦ R w + h • unitVec μ from funext hR]
    exact R.hasFDerivAt.add_const _
  have hc : HasFDerivAt (fun y ↦ c * F (reflectPoint μ h y))
      (c • (fderiv ℝ F (reflectPoint μ h y)).comp R) y :=
    ((hF (reflectPoint μ h y)).hasFDerivAt.comp y hd).const_mul c
  simp only [partialDeriv]
  rw [hc.fderiv, smul_apply, ContinuousLinearMap.comp_apply, hRe, map_smul,
    smul_eq_mul, smul_eq_mul]
  ring

/-- **Smoothness and the two derivative bounds pass to a translate.** -/
theorem contDiff_abs_partialDeriv_le_translateForm {β : Fin 3 → Fin 3 → ProbeSpace → ℝ} {B : ℝ}
    (hβ : ∀ μ ν, ContDiff ℝ ∞ (β μ ν)) (h₁ : ∀ i μ ν y, |partialDeriv i (β μ ν) y| ≤ B)
    (h₂ : ∀ i i' μ ν y, |partialDeriv i (partialDeriv i' (β μ ν)) y| ≤ B) (v : ProbeSpace) :
    (∀ μ ν, ContDiff ℝ ∞ (translateForm v β μ ν)) ∧
      (∀ i μ ν y, |partialDeriv i (translateForm v β μ ν) y| ≤ B) ∧
      ∀ i i' μ ν y, |partialDeriv i (partialDeriv i' (translateForm v β μ ν)) y| ≤ B := by
  have e₁ : ∀ i μ ν, partialDeriv i (translateForm v β μ ν) =
      fun y ↦ partialDeriv i (β μ ν) (y - v) := fun i μ ν ↦ funext fun y ↦
    partialDeriv_comp_sub i (β μ ν) v y
  refine ⟨fun μ ν ↦ (hβ μ ν).comp (contDiff_id.sub contDiff_const), fun i μ ν y ↦ ?_,
    fun i i' μ ν y ↦ ?_⟩
  · rw [e₁]
    exact h₁ i μ ν (y - v)
  · rw [e₁, partialDeriv_comp_sub i (partialDeriv i' (β μ ν)) v y]
    exact h₂ i i' μ ν (y - v)

/-- **Smoothness and the two derivative bounds pass to a reflected copy** `U β` (the signs of
`∧² r'` and of the reflected direction have modulus one). -/
theorem contDiff_abs_partialDeriv_le_reflectForm {β : Fin 3 → Fin 3 → ProbeSpace → ℝ} {B : ℝ}
    (hβ : ∀ μ ν, ContDiff ℝ ∞ (β μ ν)) (h₁ : ∀ i μ ν y, |partialDeriv i (β μ ν) y| ≤ B)
    (h₂ : ∀ i i' μ ν y, |partialDeriv i (partialDeriv i' (β μ ν)) y| ≤ B) (μ₀ : Fin 3) (h : ℝ) :
    (∀ μ ν, ContDiff ℝ ∞ (reflectForm μ₀ h β μ ν)) ∧
      (∀ i μ ν y, |partialDeriv i (reflectForm μ₀ h β μ ν) y| ≤ B) ∧
      ∀ i i' μ ν y, |partialDeriv i (partialDeriv i' (reflectForm μ₀ h β μ ν)) y| ≤ B := by
  have hd : ∀ μ ν, Differentiable ℝ (β μ ν) := fun μ ν ↦ (hβ μ ν).differentiable (by simp)
  have hd' : ∀ i' μ ν, Differentiable ℝ (partialDeriv i' (β μ ν)) := fun i' μ ν ↦
    (contDiff_partialDeriv (hβ μ ν) i').differentiable (by simp)
  have e₁ : ∀ i μ ν, partialDeriv i (reflectForm μ₀ h β μ ν) = fun y ↦
      reflSign μ₀ μ * reflSign μ₀ ν * reflSign μ₀ i *
        partialDeriv i (β μ ν) (reflectPoint μ₀ h y) := fun i μ ν ↦ by
    rw [reflectForm_eq]
    exact partialDeriv_const_mul_comp_reflectPoint (hd μ ν) _ μ₀ h i
  refine ⟨fun μ ν ↦ ?_, fun i μ ν y ↦ ?_, fun i i' μ ν y ↦ ?_⟩
  · rw [reflectForm_eq]
    exact contDiff_const.mul ((hβ μ ν).comp (contDiff_reflectPoint μ₀ h))
  · simp only [e₁, abs_mul, abs_reflSign, one_mul]
    exact h₁ i μ ν _
  · simp only [e₁, partialDeriv_const_mul_comp_reflectPoint (hd' i' μ ν), abs_mul, abs_reflSign,
      one_mul]
    exact h₂ i i' μ ν _

/-- **Smoothness and the two derivative bounds pass to one wall map** (translation for even
`c_μ`, reflection for odd `c_μ`, l.17149–17153). -/
theorem contDiff_abs_partialDeriv_le_wallLayer {β : Fin 3 → Fin 3 → ProbeSpace → ℝ} {B : ℝ}
    (hβ : ∀ μ ν, ContDiff ℝ ∞ (β μ ν)) (h₁ : ∀ i μ ν y, |partialDeriv i (β μ ν) y| ≤ B)
    (h₂ : ∀ i i' μ ν y, |partialDeriv i (partialDeriv i' (β μ ν)) y| ≤ B) (n : ℕ) (η : ℝ)
    (c : Fin 3 → ℕ) (μ₀ : Fin 3) :
    (∀ μ ν, ContDiff ℝ ∞ (wallLayer n η c μ₀ β μ ν)) ∧
      (∀ i μ ν y, |partialDeriv i (wallLayer n η c μ₀ β μ ν) y| ≤ B) ∧
      ∀ i i' μ ν y, |partialDeriv i (partialDeriv i' (wallLayer n η c μ₀ β μ ν)) y| ≤ B := by
  unfold wallLayer
  split_ifs
  · exact contDiff_abs_partialDeriv_le_translateForm hβ h₁ h₂ _
  · exact contDiff_abs_partialDeriv_le_reflectForm hβ h₁ h₂ μ₀ _

/-- **Smoothness and the two derivative bounds pass to every cell copy** `(W_c)_* β`. -/
theorem contDiff_abs_partialDeriv_le_wallForm {β : Fin 3 → Fin 3 → ProbeSpace → ℝ} {B : ℝ}
    (hβ : ∀ μ ν, ContDiff ℝ ∞ (β μ ν)) (h₁ : ∀ i μ ν y, |partialDeriv i (β μ ν) y| ≤ B)
    (h₂ : ∀ i i' μ ν y, |partialDeriv i (partialDeriv i' (β μ ν)) y| ≤ B) (n : ℕ) (η : ℝ)
    (c : Fin 3 → ℕ) :
    (∀ μ ν, ContDiff ℝ ∞ (wallForm n η c β μ ν)) ∧
      (∀ i μ ν y, |partialDeriv i (wallForm n η c β μ ν) y| ≤ B) ∧
      ∀ i i' μ ν y, |partialDeriv i (partialDeriv i' (wallForm n η c β μ ν)) y| ≤ B := by
  obtain ⟨a₀, a₁, a₂⟩ := contDiff_abs_partialDeriv_le_wallLayer hβ h₁ h₂ n η c 0
  obtain ⟨b₀, b₁, b₂⟩ := contDiff_abs_partialDeriv_le_wallLayer a₀ a₁ a₂ n η c 1
  exact contDiff_abs_partialDeriv_le_wallLayer b₀ b₁ b₂ n η c 2

/-- **Smoothness and the two derivative bounds pass to the copy of the placed probe in every
reference cell** (`referenceCellForm p η v β c`, cells of side `p η / 2`, QED3.tex 31a47c5
l.17144–17153). -/
theorem contDiff_abs_partialDeriv_le_referenceCellForm {β : Fin 3 → Fin 3 → ProbeSpace → ℝ}
    {B : ℝ} (hβ : ∀ μ ν, ContDiff ℝ ∞ (β μ ν)) (h₁ : ∀ i μ ν y, |partialDeriv i (β μ ν) y| ≤ B)
    (h₂ : ∀ i i' μ ν y, |partialDeriv i (partialDeriv i' (β μ ν)) y| ≤ B) (p : ℕ) (η : ℝ)
    (v : ProbeSpace) (c : Fin 3 → ℕ) :
    (∀ μ ν, ContDiff ℝ ∞ (referenceCellForm p η v β c μ ν)) ∧
      (∀ i μ ν y, |partialDeriv i (referenceCellForm p η v β c μ ν) y| ≤ B) ∧
      ∀ i i' μ ν y,
        |partialDeriv i (partialDeriv i' (referenceCellForm p η v β c μ ν)) y| ≤ B := by
  obtain ⟨a₀, a₁, a₂⟩ := contDiff_abs_partialDeriv_le_translateForm hβ h₁ h₂ v
  exact contDiff_abs_partialDeriv_le_wallForm a₀ a₁ a₂ p (η / 2) c

/-- **The copy of the placed probe in the cell `c` is supported about the cell centre**: if `β`
vanishes off `‖y - z‖ ≤ r`, its copy vanishes off `‖y - W_c (z + v)‖ ≤ r`. -/
theorem referenceCellForm_support {β : Fin 3 → Fin 3 → ProbeSpace → ℝ} {z : ProbeSpace} {r : ℝ}
    (hβ : ∀ μ ν y, β μ ν y ≠ 0 → ‖y - z‖ ≤ r) (p : ℕ) (η : ℝ) (v : ProbeSpace)
    (c : Fin 3 → ℕ) :
    ∀ μ ν y, referenceCellForm p η v β c μ ν y ≠ 0 →
      ‖y - wallCentre p (η / 2) c (z + v)‖ ≤ r :=
  wallForm_support (translateForm_support hβ v) p (η / 2) c

end AbelianGauge
