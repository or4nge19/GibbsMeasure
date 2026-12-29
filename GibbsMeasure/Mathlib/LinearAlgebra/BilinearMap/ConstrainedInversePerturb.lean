/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.LinearAlgebra.BilinearMap.ConstrainedInverse
public import Mathlib.Analysis.Normed.Field.Basic

/-!
# Inverting a perturbed bilinear form on a submodule

For inverses `𝔊₀`, `𝔊` of `β₀`, `β₀ - ξ` on `K` against a pairing `p`, `p δ (Ξ x) = ξ δ x`:
the Neumann equation `𝔊 w = 𝔊₀ (w + Ξ (𝔊 w))` (`Submodule.apply_eq_apply_add_apply_of_sub`) and
`‖𝔊 w‖ ≤ 2 C ‖w‖` for `‖𝔊₀‖ ≤ C`, `‖Ξ‖ ≤ e`, `C e ≤ 1/2` (`Submodule.norm_apply_le_of_sub`); the
pairing form of `Submodule.constrainedGreen_add_apply_add`.
-/

@[expose] public section

/-- **A fixed point of `x ↦ 𝔊₀ (w + Ξ x)` is bounded by the data**: if `x = 𝔊₀ (w + Ξ x)`,
`‖𝔊₀ v‖ ≤ C ‖v‖`, `‖Ξ y‖ ≤ e ‖y‖` and `C e ≤ 1/2`, then `‖x‖ ≤ 2 C ‖w‖`. -/
theorem norm_le_two_mul_of_eq_apply_add {M N : Type*} [SeminormedAddCommGroup M]
    [SeminormedAddCommGroup N] {𝔊₀ : N →+ M} {Ξ : M →+ N} {x : M} {w : N}
    (hx : x = 𝔊₀ (w + Ξ x)) {C e : ℝ} (hC : 0 ≤ C) (h𝔊₀ : ∀ v, ‖𝔊₀ v‖ ≤ C * ‖v‖)
    (hΞ : ∀ y, ‖Ξ y‖ ≤ e * ‖y‖) (hCe : C * e ≤ 1 / 2) : ‖x‖ ≤ 2 * C * ‖w‖ := by
  have h1 : ‖x‖ ≤ C * ‖w‖ + C * e * ‖x‖ := by
    calc ‖x‖ = ‖𝔊₀ (w + Ξ x)‖ := congrArg norm hx
      _ ≤ C * ‖w + Ξ x‖ := h𝔊₀ _
      _ ≤ C * (‖w‖ + e * ‖x‖) :=
          mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add le_rfl (hΞ x))) hC
      _ = C * ‖w‖ + C * e * ‖x‖ := by ring
  have h2 : C * e * ‖x‖ ≤ 1 / 2 * ‖x‖ := mul_le_mul_of_nonneg_right hCe (norm_nonneg x)
  linarith

namespace Submodule

variable {R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  {K : Submodule R M} {β₀ ξ : M →ₗ[R] M →ₗ[R] R} {p : M →ₗ[R] N →ₗ[R] R} {𝔊₀ 𝔊 : N →ₗ[R] M}
  {Ξ : M →ₗ[R] N}

/-- **The Neumann equation of the inverse of a perturbed form**: for `β₀` nondegenerate on `K`,
`𝔊₀` inverting `β₀` and `𝔊` inverting `β₀ - ξ` on `K` against `p`, and `p δ (Ξ x) = ξ δ x`,
`𝔊 w = 𝔊₀ (w + Ξ (𝔊 w))`. -/
theorem apply_eq_apply_add_apply_of_sub (hβ₀ : ∀ A ∈ K, (∀ δ ∈ K, β₀ δ A = 0) → A = 0)
    (h𝔊₀K : ∀ w, 𝔊₀ w ∈ K) (h𝔊₀ : ∀ δ ∈ K, ∀ w, β₀ δ (𝔊₀ w) = p δ w) (h𝔊K : ∀ w, 𝔊 w ∈ K)
    (h𝔊 : ∀ δ ∈ K, ∀ w, (β₀ - ξ) δ (𝔊 w) = p δ w) (hΞ : ∀ δ x, p δ (Ξ x) = ξ δ x) (w : N) :
    𝔊 w = 𝔊₀ (w + Ξ (𝔊 w)) := by
  refine sub_eq_zero.1 (hβ₀ _ (K.sub_mem (h𝔊K w) (h𝔊₀K _)) fun δ hδ ↦ ?_)
  have h1 := h𝔊 δ hδ w
  rw [LinearMap.sub_apply, LinearMap.sub_apply] at h1
  rw [map_sub, h𝔊₀ δ hδ, map_add, hΞ]
  linear_combination h1

/-- **The inverse of a perturbed form in norms**: as `Submodule.apply_eq_apply_add_apply_of_sub`,
with `‖𝔊₀ v‖ ≤ C ‖v‖`, `‖Ξ y‖ ≤ e ‖y‖` and `C e ≤ 1/2`: `‖𝔊 w‖ ≤ 2 C ‖w‖`. -/
theorem norm_apply_le_of_sub {M' N' : Type*} [SeminormedAddCommGroup M'] [Module R M']
    [SeminormedAddCommGroup N'] [Module R N'] {K' : Submodule R M'}
    {β₀' ξ' : M' →ₗ[R] M' →ₗ[R] R} {p' : M' →ₗ[R] N' →ₗ[R] R} {𝔊₀' 𝔊' : N' →ₗ[R] M'}
    {Ξ' : M' →ₗ[R] N'} (hβ₀ : ∀ A ∈ K', (∀ δ ∈ K', β₀' δ A = 0) → A = 0)
    (h𝔊₀K : ∀ w, 𝔊₀' w ∈ K') (h𝔊₀ : ∀ δ ∈ K', ∀ w, β₀' δ (𝔊₀' w) = p' δ w)
    (h𝔊K : ∀ w, 𝔊' w ∈ K') (h𝔊 : ∀ δ ∈ K', ∀ w, (β₀' - ξ') δ (𝔊' w) = p' δ w)
    (hΞ : ∀ δ x, p' δ (Ξ' x) = ξ' δ x) {C e : ℝ} (hC : 0 ≤ C) (hn₀ : ∀ v, ‖𝔊₀' v‖ ≤ C * ‖v‖)
    (hnΞ : ∀ y, ‖Ξ' y‖ ≤ e * ‖y‖) (hCe : C * e ≤ 1 / 2) (w : N') :
    ‖𝔊' w‖ ≤ 2 * C * ‖w‖ :=
  norm_le_two_mul_of_eq_apply_add (𝔊₀ := 𝔊₀'.toAddMonoidHom) (Ξ := Ξ'.toAddMonoidHom)
    (apply_eq_apply_add_apply_of_sub hβ₀ h𝔊₀K h𝔊₀ h𝔊K h𝔊 hΞ w) hC hn₀ hnΞ hCe

/-- **Witness** on `ℝ`: `β₀ = 2 δ x`, `ξ = δ x / 2`, `p = δ w`, `𝔊₀ w = w / 2`, `𝔊 w = 2 w / 3`.
Exercises: (iii) NON-DEGENERACY: `ξ ≠ 0` and `𝔊 ≠ 𝔊₀`. -/
theorem exists_apply_eq_apply_add_apply_witness :
    ∃ (β₀ ξ p : ℝ →ₗ[ℝ] ℝ →ₗ[ℝ] ℝ) (𝔊₀ 𝔊 Ξ : ℝ →ₗ[ℝ] ℝ),
      (∀ A ∈ (⊤ : Submodule ℝ ℝ), (∀ δ ∈ (⊤ : Submodule ℝ ℝ), β₀ δ A = 0) → A = 0) ∧
      (∀ δ ∈ (⊤ : Submodule ℝ ℝ), ∀ w, β₀ δ (𝔊₀ w) = p δ w) ∧
      (∀ δ ∈ (⊤ : Submodule ℝ ℝ), ∀ w, (β₀ - ξ) δ (𝔊 w) = p δ w) ∧
      (∀ δ x, p δ (Ξ x) = ξ δ x) ∧ (∀ v, ‖𝔊₀ v‖ ≤ 1 / 2 * ‖v‖) ∧
      (∀ y, ‖Ξ y‖ ≤ 1 / 2 * ‖y‖) ∧ ξ ≠ 0 ∧ 𝔊 ≠ 𝔊₀ := by
  refine ⟨(2 : ℝ) • LinearMap.mul ℝ ℝ, (1 / 2 : ℝ) • LinearMap.mul ℝ ℝ, LinearMap.mul ℝ ℝ,
    (1 / 2 : ℝ) • LinearMap.id, (2 / 3 : ℝ) • LinearMap.id, (1 / 2 : ℝ) • LinearMap.id,
    fun A _ h ↦ ?_, fun δ _ w ↦ ?_, fun δ _ w ↦ ?_, fun δ x ↦ ?_, fun v ↦ ?_, fun y ↦ ?_, ?_, ?_⟩
  · have h1 := h 1 Submodule.mem_top
    simp only [LinearMap.smul_apply, LinearMap.mul_apply', one_mul, smul_eq_mul] at h1
    linarith
  · simp only [LinearMap.smul_apply, LinearMap.mul_apply', LinearMap.id_apply, smul_eq_mul]
    ring
  · simp only [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.mul_apply',
      LinearMap.id_apply, smul_eq_mul]
    ring
  · simp only [LinearMap.smul_apply, LinearMap.mul_apply', LinearMap.id_apply, smul_eq_mul]
    ring
  · rw [LinearMap.smul_apply, LinearMap.id_apply, smul_eq_mul, norm_mul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (le_of_eq (abs_of_pos (by norm_num))) (norm_nonneg _)
  · rw [LinearMap.smul_apply, LinearMap.id_apply, smul_eq_mul, norm_mul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (le_of_eq (abs_of_pos (by norm_num))) (norm_nonneg _)
  · intro h
    have h1 := congrArg (fun F : ℝ →ₗ[ℝ] ℝ →ₗ[ℝ] ℝ ↦ F 1 1) h
    simp only [LinearMap.smul_apply, LinearMap.mul_apply', one_mul, smul_eq_mul,
      LinearMap.zero_apply] at h1
    norm_num at h1
  · intro h
    have h1 := LinearMap.congr_fun h 1
    simp only [LinearMap.smul_apply, LinearMap.id_apply, smul_eq_mul] at h1
    norm_num at h1

end Submodule

/-- info: 'norm_le_two_mul_of_eq_apply_add'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms norm_le_two_mul_of_eq_apply_add

/-- info: 'Submodule.apply_eq_apply_add_apply_of_sub'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Submodule.apply_eq_apply_add_apply_of_sub

/-- info: 'Submodule.norm_apply_le_of_sub'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Submodule.norm_apply_le_of_sub

/-- info: 'Submodule.exists_apply_eq_apply_add_apply_witness'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Submodule.exists_apply_eq_apply_add_apply_witness
