/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Analysis.Complex.Basic

/-!
# Lifts and Green operators of a form nondegenerate on a kernel

For `β` nondegenerate on `ker G` and `𝔊` into `ker G` with `β (δ, 𝔊 w) = p (δ, w)` there:
`sub_eq_apply_sub_of_nondegenerate` (`A - h = 𝔊 (J - g)`) and the bounds
`norm_le_add_mul_of_nondegenerate`, `norm_le_two_mul_add_of_nondegenerate`.
-/

@[expose] public section

section Algebra

variable {E F Y R : Type*} [AddCommGroup E] [AddCommGroup F] [AddCommGroup Y] [AddCommGroup R]

/-- **The Green representation for a form nondegenerate on a kernel**: if `G A = G h`,
`β (δ, A) = p (δ, J)` and `β (δ, h) = p (δ, g)` for `G δ = 0`, then `A - h = 𝔊 (J - g)`. -/
theorem sub_eq_apply_sub_of_nondegenerate {G : E →+ F} {β : E → E → R} {p : E → Y → R}
    {𝔊 : Y → E} (hβ : ∀ δ x y, β δ (x - y) = β δ x - β δ y)
    (hp : ∀ δ w w', p δ (w - w') = p δ w - p δ w')
    (hnd : ∀ x, G x = 0 → (∀ δ, G δ = 0 → β δ x = 0) → x = 0) (h𝔊K : ∀ w, G (𝔊 w) = 0)
    (h𝔊 : ∀ δ, G δ = 0 → ∀ w, β δ (𝔊 w) = p δ w) {A h : E} {J g : Y} (hGA : G A = G h)
    (hA : ∀ δ, G δ = 0 → β δ A = p δ J) (hh : ∀ δ, G δ = 0 → β δ h = p δ g) :
    A - h = 𝔊 (J - g) := by
  refine sub_eq_zero.1 (hnd _ ?_ fun δ hδ ↦ ?_)
  · rw [map_sub, map_sub, hGA, h𝔊K, sub_self, sub_zero]
  · rw [hβ, hβ, hA δ hδ, hh δ hδ, h𝔊 δ hδ, hp, sub_self]

end Algebra

section Norm

variable {E F Y R : Type*} [SeminormedAddCommGroup E] [AddCommGroup F] [SeminormedAddCommGroup Y]
  [AddCommGroup R]

/-- **The bound from a form nondegenerate on a kernel**: under the hypotheses of
`sub_eq_apply_sub_of_nondegenerate`, if `‖𝔊 w‖ ≤ C ‖w‖`, then `‖A‖ ≤ ‖h‖ + C ‖J - g‖`. -/
theorem norm_le_add_mul_of_nondegenerate {G : E →+ F} {β : E → E → R} {p : E → Y → R}
    {𝔊 : Y → E} (hβ : ∀ δ x y, β δ (x - y) = β δ x - β δ y)
    (hp : ∀ δ w w', p δ (w - w') = p δ w - p δ w')
    (hnd : ∀ x, G x = 0 → (∀ δ, G δ = 0 → β δ x = 0) → x = 0) (h𝔊K : ∀ w, G (𝔊 w) = 0)
    (h𝔊 : ∀ δ, G δ = 0 → ∀ w, β δ (𝔊 w) = p δ w) {C : ℝ} (h𝔊n : ∀ w, ‖𝔊 w‖ ≤ C * ‖w‖)
    {A h : E} {J g : Y} (hGA : G A = G h) (hA : ∀ δ, G δ = 0 → β δ A = p δ J)
    (hh : ∀ δ, G δ = 0 → β δ h = p δ g) :
    ‖A‖ ≤ ‖h‖ + C * ‖J - g‖ := by
  have e := sub_eq_apply_sub_of_nondegenerate hβ hp hnd h𝔊K h𝔊 hGA hA hh
  calc ‖A‖ = ‖(A - h) + h‖ := by rw [sub_add_cancel]
    _ ≤ ‖A - h‖ + ‖h‖ := norm_add_le _ _
    _ ≤ C * ‖J - g‖ + ‖h‖ := by
        rw [e]
        exact add_le_add (h𝔊n _) le_rfl
    _ = ‖h‖ + C * ‖J - g‖ := add_comm _ _

/-- **The absorbed bound from a form nondegenerate on a kernel**: if moreover `0 ≤ C`,
`‖J - g‖ ≤ y₀ + c ‖A‖` and `C c ≤ 1 / 2`, then `‖A‖ ≤ 2 (‖h‖ + C y₀)`. -/
theorem norm_le_two_mul_add_of_nondegenerate {G : E →+ F} {β : E → E → R} {p : E → Y → R}
    {𝔊 : Y → E} (hβ : ∀ δ x y, β δ (x - y) = β δ x - β δ y)
    (hp : ∀ δ w w', p δ (w - w') = p δ w - p δ w')
    (hnd : ∀ x, G x = 0 → (∀ δ, G δ = 0 → β δ x = 0) → x = 0) (h𝔊K : ∀ w, G (𝔊 w) = 0)
    (h𝔊 : ∀ δ, G δ = 0 → ∀ w, β δ (𝔊 w) = p δ w) {C : ℝ} (hC : 0 ≤ C)
    (h𝔊n : ∀ w, ‖𝔊 w‖ ≤ C * ‖w‖) {A h : E} {J g : Y} (hGA : G A = G h)
    (hA : ∀ δ, G δ = 0 → β δ A = p δ J) (hh : ∀ δ, G δ = 0 → β δ h = p δ g) {y₀ c : ℝ}
    (hJ : ‖J - g‖ ≤ y₀ + c * ‖A‖) (hc : C * c ≤ 1 / 2) :
    ‖A‖ ≤ 2 * (‖h‖ + C * y₀) := by
  have h1 := norm_le_add_mul_of_nondegenerate hβ hp hnd h𝔊K h𝔊 h𝔊n hGA hA hh
  have h2 : C * ‖J - g‖ ≤ C * (y₀ + c * ‖A‖) := mul_le_mul_of_nonneg_left hJ hC
  have h3 : C * c * ‖A‖ ≤ 1 / 2 * ‖A‖ := mul_le_mul_of_nonneg_right hc (norm_nonneg _)
  nlinarith [h1, h2, h3]

end Norm

/-- **Witness** of `sub_eq_apply_sub_of_nondegenerate` at `ℂ`, `G = re`, `β (δ, x) = im δ im x`,
`p (δ, w) = im δ w`, `𝔊 w = w i`, `A = 1 + 2 i`, `h = 1 + i`, `J = 2`, `g = 1`.
Exercises: (i) jointly; (iii) `A - h = 𝔊 (J - g) = i ≠ 0` in the same theorem. -/
theorem sub_eq_apply_sub_of_nondegenerate_witness :
    (∀ δ x y : ℂ, δ.im * (x - y).im = δ.im * x.im - δ.im * y.im) ∧
    (∀ (δ : ℂ) (w w' : ℝ), δ.im * (w - w') = δ.im * w - δ.im * w') ∧
    (∀ x : ℂ, Complex.reAddGroupHom x = 0 →
      (∀ δ : ℂ, Complex.reAddGroupHom δ = 0 → δ.im * x.im = 0) → x = 0) ∧
    (∀ w : ℝ, Complex.reAddGroupHom ((w : ℂ) * Complex.I) = 0) ∧
    (∀ δ : ℂ, Complex.reAddGroupHom δ = 0 → ∀ w : ℝ,
      δ.im * ((w : ℂ) * Complex.I).im = δ.im * w) ∧
    Complex.reAddGroupHom (1 + 2 * Complex.I) = Complex.reAddGroupHom (1 + Complex.I) ∧
    (∀ δ : ℂ, Complex.reAddGroupHom δ = 0 → δ.im * (1 + 2 * Complex.I).im = δ.im * 2) ∧
    (∀ δ : ℂ, Complex.reAddGroupHom δ = 0 → δ.im * (1 + Complex.I).im = δ.im * 1) ∧
    (1 + 2 * Complex.I) - (1 + Complex.I) = (((2 : ℝ) - 1 : ℝ) : ℂ) * Complex.I ∧
    (1 + 2 * Complex.I) - (1 + Complex.I) ≠ 0 := by
  have hI : (1 + 2 * Complex.I) - (1 + Complex.I) = Complex.I := by ring
  refine ⟨fun δ x y ↦ by rw [Complex.sub_im]; ring, fun δ w w' ↦ by ring, fun x hx hβ ↦ ?_,
    fun w ↦ by simp [Complex.coe_reAddGroupHom], fun δ _ w ↦ by simp,
    by simp [Complex.coe_reAddGroupHom], fun δ _ ↦ by simp, fun δ _ ↦ by simp,
    by rw [hI]; push_cast; ring, by rw [hI]; exact Complex.I_ne_zero⟩
  have h1 := hβ Complex.I (by simp [Complex.coe_reAddGroupHom])
  rw [Complex.I_im, one_mul] at h1
  have h0 : x.re = 0 := by simpa [Complex.coe_reAddGroupHom] using hx
  exact Complex.ext (by rw [h0, Complex.zero_re]) (by rw [h1, Complex.zero_im])

/-- info:
'sub_eq_apply_sub_of_nondegenerate'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms sub_eq_apply_sub_of_nondegenerate

/-- info:
'norm_le_add_mul_of_nondegenerate'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms norm_le_add_mul_of_nondegenerate

/-- info:
'norm_le_two_mul_add_of_nondegenerate'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms norm_le_two_mul_add_of_nondegenerate

/-- info:
'sub_eq_apply_sub_of_nondegenerate_witness'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms sub_eq_apply_sub_of_nondegenerate_witness
