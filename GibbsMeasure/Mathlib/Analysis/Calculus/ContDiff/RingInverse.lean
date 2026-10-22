/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.FDeriv.Mul

/-!
# Iterated derivatives of the inverse in a normed algebra

In a complete normed algebra `R` over `𝕜`, the inverse `x ↦ x⁻¹` (`Ring.inverse`) is smooth on
the open set of units, with `D(x⁻¹) h = -x⁻¹ h x⁻¹`. This file owns the bounds of its iterated
derivatives and of those of `x ↦ F(x)⁻¹`:

* `norm_iteratedFDeriv_ringInverse_le`: `‖Dⁿ(x ↦ x⁻¹)(a)‖ ≤ n! ‖a⁻¹‖ⁿ⁺¹` at a unit `a`. By
  induction: `D(x⁻¹) = (-L_{x⁻¹}) ∘ R_{x⁻¹}` is a product, in the normed algebra `R →L[𝕜] R`, of
  the left and right multiplications (`‖L‖, ‖R‖ ≤ 1`), so the Leibniz bound
  (`norm_iteratedFDerivWithin_mul_le`) gives `∑ₖ (n choose k) k! (n - k)! = (n + 1)!`.
* `norm_iteratedFDerivWithin_ringInverse_comp_le`, `norm_iteratedFDeriv_ringInverse_comp_le`: if
  `F` is `Cⁿ` on an open set of `E` on which its values are units, and `‖Dⁱ F(x)‖ ≤ Kⁱ` for
  `1 ≤ i ≤ n`, then `‖Dⁿ(F⁻¹)(x)‖ ≤ n! · n! max(1, ‖F(x)⁻¹‖)ⁿ⁺¹ · Kⁿ` (Faà di Bruno,
  `norm_iteratedFDerivWithin_comp_le`); `ContDiffOn.ringInverse`: `F⁻¹` is `Cⁿ` there.

Searched (pin `d13f23b7`): `Mathlib/Analysis/Calculus/ContDiff/Operations.lean`
(`contDiffAt_ringInverse`), `Mathlib/Analysis/Calculus/FDeriv/Mul.lean` (`fderiv_inverse`),
`Mathlib/Analysis/Calculus/ContDiff/Bounds.lean` (Leibniz and Faà di Bruno bounds): no bound on the
iterated derivatives of the inverse.
-/

@[expose] public section

open Set Nat ContinuousLinearMap

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {R : Type*} [NormedRing R] [NormedAlgebra 𝕜 R]
  [CompleteSpace R]

/-- **The iterated derivatives of the inverse**: at a unit `a` of a complete normed algebra,
`‖Dⁿ(x ↦ x⁻¹)(a)‖ ≤ n! ‖a⁻¹‖ⁿ⁺¹`. -/
theorem norm_iteratedFDeriv_ringInverse_le (a : Rˣ) (n : ℕ) :
    ‖iteratedFDeriv 𝕜 n (Ring.inverse : R → R) a‖ ≤ n ! * ‖(↑a⁻¹ : R)‖ ^ (n + 1) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  rcases n with _ | n
  · simp [norm_iteratedFDeriv_zero]
  set U : Set R := {x | IsUnit x}
  have hU : IsOpen U := Units.isOpen
  set L : R →L[𝕜] R →L[𝕜] R := -mul 𝕜 R
  set L' : R →L[𝕜] R →L[𝕜] R := (mul 𝕜 R).flip
  have hL : ‖L‖ ≤ 1 := by simp only [L, opNorm_neg]; exact opNorm_mul_le 𝕜 R
  have hL' : ‖L'‖ ≤ 1 := by simp only [L', opNorm_flip]; exact opNorm_mul_le 𝕜 R
  have hfd : EqOn (fderiv 𝕜 (Ring.inverse : R → R))
      (fun x ↦ L (Ring.inverse x) * L' (Ring.inverse x)) U := by
    rintro x ⟨u, rfl⟩
    ext h
    simp [L, L', fderiv_inverse, mul_assoc]
  have hinv : ContDiffOn 𝕜 ⊤ (Ring.inverse : R → R) U := by
    rintro x ⟨u, rfl⟩
    exact (contDiffAt_ringInverse 𝕜 u).contDiffWithinAt
  have hterm : ∀ i ≤ n, ‖iteratedFDerivWithin 𝕜 i (Ring.inverse : R → R) U a‖ ≤
      i ! * ‖(↑a⁻¹ : R)‖ ^ (i + 1) := fun i hi ↦ by
    rw [iteratedFDerivWithin_of_isOpen i hU a.isUnit]
    exact ih i (by omega)
  have hcomp : ∀ (M : R →L[𝕜] R →L[𝕜] R), ‖M‖ ≤ 1 → ∀ i ≤ n,
      ‖iteratedFDerivWithin 𝕜 i (fun x ↦ M (Ring.inverse x)) U a‖ ≤
        i ! * ‖(↑a⁻¹ : R)‖ ^ (i + 1) := fun M hM i hi ↦ by
    refine (M.norm_iteratedFDerivWithin_comp_left (hinv a a.isUnit) hU.uniqueDiffOn a.isUnit
      (by exact_mod_cast le_top)).trans ?_
    exact (mul_le_of_le_one_left (norm_nonneg _) hM).trans (hterm i hi)
  rw [← norm_iteratedFDeriv_fderiv, ← iteratedFDerivWithin_of_isOpen n hU a.isUnit,
    iteratedFDerivWithin_congr hfd a.isUnit]
  refine (norm_iteratedFDerivWithin_mul_le (L.contDiff.comp_contDiffOn hinv)
    (L'.contDiff.comp_contDiffOn hinv) hU.uniqueDiffOn a.isUnit
    (by exact_mod_cast le_top)).trans ?_
  calc ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) *
        ‖iteratedFDerivWithin 𝕜 i (fun x ↦ L (Ring.inverse x)) U a‖ *
        ‖iteratedFDerivWithin 𝕜 (n - i) (fun x ↦ L' (Ring.inverse x)) U a‖
      ≤ ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * (i ! * ‖(↑a⁻¹ : R)‖ ^ (i + 1)) *
          ((n - i) ! * ‖(↑a⁻¹ : R)‖ ^ (n - i + 1)) := by
        refine Finset.sum_le_sum fun i hi ↦ ?_
        have hi' := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
        gcongr
        · exact hcomp L hL i hi'
        · exact hcomp L' hL' (n - i) (Nat.sub_le n i)
    _ = ∑ _i ∈ Finset.range (n + 1), (n ! : ℝ) * ‖(↑a⁻¹ : R)‖ ^ (n + 2) := by
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        have hi' := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
        have h1 : (n.choose i : ℝ) * i ! * (n - i) ! = n ! := by
          exact_mod_cast Nat.choose_mul_factorial_mul_factorial hi'
        have h2 : i + 1 + (n - i + 1) = n + 2 := by omega
        rw [← h1, ← h2, pow_add]
        ring
    _ = (n + 1) ! * ‖(↑a⁻¹ : R)‖ ^ (n + 1 + 1) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.factorial_succ]
        push_cast
        ring

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]

/-- **The iterated derivatives of `F⁻¹`, within an open set**: if `F` is `Cⁿ` on the open set `s`,
its values on `s` are units, and `‖Dⁱ F(x)‖ ≤ Kⁱ` for `1 ≤ i ≤ n`, then
`‖Dⁿ(F⁻¹)(x)‖ ≤ n! · n! max(1, ‖F(x)⁻¹‖)ⁿ⁺¹ · Kⁿ`. -/
theorem norm_iteratedFDerivWithin_ringInverse_comp_le {F : E → R} {s : Set E} {n : ℕ}
    (hs : IsOpen s) (hF : ContDiffOn 𝕜 n F s) (hFs : ∀ x ∈ s, IsUnit (F x)) {x : E}
    (hx : x ∈ s) {K : ℝ} (hK : ∀ i, 1 ≤ i → i ≤ n → ‖iteratedFDeriv 𝕜 i F x‖ ≤ K ^ i) :
    ‖iteratedFDerivWithin 𝕜 n (fun y ↦ Ring.inverse (F y)) s x‖ ≤
      n ! * (n ! * max 1 ‖Ring.inverse (F x)‖ ^ (n + 1)) * K ^ n := by
  set U : Set R := {x | IsUnit x}
  have hU : IsOpen U := Units.isOpen
  have hinv : ContDiffOn 𝕜 n (Ring.inverse : R → R) U := by
    rintro y ⟨u, rfl⟩
    exact (contDiffAt_ringInverse 𝕜 u).contDiffWithinAt
  obtain ⟨u, hu⟩ := hFs x hx
  refine norm_iteratedFDerivWithin_comp_le (g := Ring.inverse) hinv hF le_rfl hU.uniqueDiffOn
    hs.uniqueDiffOn (fun y hy ↦ hFs y hy) hx (fun i hi ↦ ?_) (fun i hi1 hin ↦ ?_)
  · rw [iteratedFDerivWithin_of_isOpen i hU (hFs x hx)]
    have h0 := norm_iteratedFDeriv_ringInverse_le (𝕜 := 𝕜) u i
    rw [hu] at h0
    refine h0.trans ?_
    have hm : ‖(↑u⁻¹ : R)‖ ≤ max 1 ‖Ring.inverse (F x)‖ := by
      rw [← hu, Ring.inverse_unit]
      exact le_max_right _ _
    calc (i ! : ℝ) * ‖(↑u⁻¹ : R)‖ ^ (i + 1)
        ≤ n ! * max 1 ‖Ring.inverse (F x)‖ ^ (i + 1) := by
          gcongr
      _ ≤ n ! * max 1 ‖Ring.inverse (F x)‖ ^ (n + 1) := by
          gcongr
          exact le_max_left _ _
  · rw [iteratedFDerivWithin_of_isOpen i hs hx]
    exact hK i hi1 hin

/-- **The iterated derivatives of `F⁻¹`** at a point of an open set on which `F` is `Cⁿ` with unit
values: `‖Dⁿ(F⁻¹)(x)‖ ≤ n! · n! max(1, ‖F(x)⁻¹‖)ⁿ⁺¹ · Kⁿ` if `‖Dⁱ F(x)‖ ≤ Kⁱ` for
`1 ≤ i ≤ n`. -/
theorem norm_iteratedFDeriv_ringInverse_comp_le {F : E → R} {s : Set E} {n : ℕ}
    (hs : IsOpen s) (hF : ContDiffOn 𝕜 n F s) (hFs : ∀ x ∈ s, IsUnit (F x)) {x : E}
    (hx : x ∈ s) {K : ℝ} (hK : ∀ i, 1 ≤ i → i ≤ n → ‖iteratedFDeriv 𝕜 i F x‖ ≤ K ^ i) :
    ‖iteratedFDeriv 𝕜 n (fun y ↦ Ring.inverse (F y)) x‖ ≤
      n ! * (n ! * max 1 ‖Ring.inverse (F x)‖ ^ (n + 1)) * K ^ n := by
  rw [← iteratedFDerivWithin_of_isOpen n hs hx]
  exact norm_iteratedFDerivWithin_ringInverse_comp_le hs hF hFs hx hK

/-- `x ↦ F(x)⁻¹` is `Cⁿ` on an open set on which `F` is `Cⁿ` with unit values. -/
theorem ContDiffOn.ringInverse {F : E → R} {s : Set E} {n : WithTop ℕ∞}
    (hF : ContDiffOn 𝕜 n F s) (hFs : ∀ x ∈ s, IsUnit (F x)) :
    ContDiffOn 𝕜 n (fun y ↦ Ring.inverse (F y)) s := fun x hx ↦ by
  obtain ⟨u, hu⟩ := hFs x hx
  exact (hu ▸ contDiffAt_ringInverse 𝕜 u).comp_contDiffWithinAt x (hF x hx)
