/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.Fourier.AddCircleMulti.Aliasing
public import GibbsMeasure.Mathlib.Analysis.Fourier.FiniteAbelian.Torus

/-!
# Kernels on the discrete torus with symbols holomorphic in a strip decay exponentially

A translation-invariant kernel on the discrete torus `(ℤ/N)^ι` whose symbol is the restriction to
the momenta `p/N` of a function `G` on the torus `(ℝ/ℤ)^ι` is
`K(x) = N^{-|ι|} ∑_p e_p(x) G(p/N)` (`ZMod.torusChar`). If `‖Ĝ(m)‖ ≤ M e^{-a‖m‖}`, then
`|K(x)| ≤ M e^a (∑_{l ∈ ℤ^ι} e^{-a‖l‖}) e^{-a |x|}`, where `|x|` is the sup distance of `x` to `0`
on the torus, `‖(x_μ.valMinAbs)_μ‖` (`ZMod.norm_inv_pow_mul_sum_torusChar_mul_le`). The constants
do not depend on `N`. When `G` extends holomorphically in each variable to the strip
`|Im z| ≤ κ`, with bound `M`, this holds with `a = 2πκ`
(`ZMod.norm_inv_pow_mul_sum_torusChar_mul_le_of_strip`): the contour shift on the continuum torus
(`UnitAddTorus.norm_mFourierCoeff_le_of_strip_sup`), then the sum over the lifts
(`UnitAddTorus.sum_mFourier_mul_eq_card_mul_tsum`).

The bridge is `UnitAddTorus.mFourier_toUnitAddTorus`: on the `N`-torsion the monomial `e_m` is the
character `ZMod.torusChar N (m mod N)`.
-/

@[expose] public section

open Complex Real Finset UnitAddTorus

variable {ι : Type*} [Fintype ι] {N : ℕ} [NeZero N]

/-- On the `N`-torsion of the torus the monomial `e_m` is the character of `(ℤ/N)^ι` with
momentum `m mod N`. -/
theorem UnitAddTorus.mFourier_toUnitAddTorus (m : ι → ℤ) (k : ι → ZMod N) :
    mFourier m (ZMod.toUnitAddTorus k) = ZMod.torusChar N (fun μ ↦ (m μ : ZMod N)) k := by
  simp only [mFourier, ContinuousMap.coe_mk, ZMod.toUnitAddTorus_apply, ZMod.torusChar,
    mFourier_toAddCircle]
  rfl

namespace ZMod

theorem two_mul_abs_valMinAbs_le (x : ZMod N) : 2 * |x.valMinAbs| ≤ N := by
  have h := x.valMinAbs_mem_Ioc
  rw [Set.mem_Ioc] at h
  rcases abs_cases x.valMinAbs with ⟨h1, _⟩ | ⟨h1, _⟩ <;> rw [h1] <;> omega

/-- **Exponential decay of a kernel on the discrete torus, uniformly in `N`**: if the symbol is
sampled from `G` with `‖Ĝ(m)‖ ≤ M e^{-a‖m‖}`, then
`|N^{-|ι|} ∑_p e_p(x) G(p/N)| ≤ M e^a (∑_l e^{-a‖l‖}) e^{-a |x|}`, with `|x|` the sup distance to
`0` on the torus. -/
theorem norm_inv_pow_mul_sum_torusChar_mul_le [DecidableEq ι] (G : C(UnitAddTorus ι, ℂ))
    {a M : ℝ} (ha : 0 < a) (hG : ∀ m, ‖mFourierCoeff G m‖ ≤ M * rexp (-(a * ‖m‖)))
    (x : ι → ZMod N) :
    ‖((N : ℂ) ^ Fintype.card ι)⁻¹ * ∑ p : ι → ZMod N, torusChar N p x * G (toUnitAddTorus p)‖ ≤
      M * (rexp a * ∑' l : ι → ℤ, rexp (-(a * ‖l‖))) *
        rexp (-(a * ‖fun μ ↦ (x μ).valMinAbs‖)) := by
  set y : ι → ℤ := fun μ ↦ (x μ).valMinAbs
  have hy : ∀ p, torusChar N p x = mFourier (-(-y)) (toUnitAddTorus p) := fun p ↦ by
    rw [neg_neg, UnitAddTorus.mFourier_toUnitAddTorus, torusChar_comm]
    simp only [y, coe_valMinAbs]
  have hcard : (Fintype.card (ι → ZMod N) : ℂ) = (N : ℂ) ^ Fintype.card ι := by
    simp [ZMod.card]
  simp only [hy, ← hcard]
  have h := UnitAddTorus.norm_inv_card_mul_sum_mFourier_mul_le G ha hG (N := N) (x := -y)
    fun μ ↦ by simpa [y] using two_mul_abs_valMinAbs_le (x μ)
  rwa [norm_neg] at h

/-- **Kernels on the discrete torus with symbols holomorphic in a strip**: if `G` extends, in each
variable separately, to a `1`-periodic function holomorphic on `|Im z| ≤ κ` with bound `M`, then
`|N^{-d} ∑_p e_p(x) G(p/N)| ≤ M e^{2πκ} (∑_l e^{-2πκ‖l‖}) e^{-2πκ |x|}`, uniformly in `N`. -/
theorem norm_inv_pow_mul_sum_torusChar_mul_le_of_strip {n : ℕ}
    (G : C(UnitAddTorus (Fin (n + 1)), ℂ)) {κ M : ℝ} (hκ : 0 < κ)
    {F : Fin (n + 1) → (Fin n → ℝ) → ℂ → ℂ}
    (hF : ∀ μ (y : Fin n → ℝ) (t : ℝ),
      G (Fin.insertNth μ (t : UnitAddCircle) fun j ↦ (y j : UnitAddCircle)) = F μ y t)
    (hper : ∀ μ y z, F μ y (z + 1) = F μ y z)
    (hd : ∀ μ y, DifferentiableOn ℂ (F μ y) {z | |z.im| ≤ κ})
    (hM : ∀ μ y z, |z.im| ≤ κ → ‖F μ y z‖ ≤ M) (x : Fin (n + 1) → ZMod N) :
    ‖((N : ℂ) ^ (n + 1))⁻¹ * ∑ p : Fin (n + 1) → ZMod N, torusChar N p x * G (toUnitAddTorus p)‖ ≤
      M * (rexp (2 * π * κ) * ∑' l : Fin (n + 1) → ℤ, rexp (-(2 * π * κ * ‖l‖))) *
        rexp (-(2 * π * κ * ‖fun μ ↦ (x μ).valMinAbs‖)) := by
  have h := norm_inv_pow_mul_sum_torusChar_mul_le G (by positivity : 0 < 2 * π * κ)
    (M := M) (fun m ↦ ?_) x
  · simpa using h
  have := UnitAddTorus.norm_mFourierCoeff_le_of_strip_sup G.continuous hκ.le hF hper hd hM m
  rwa [norm_intCast_pi] at this

end ZMod
