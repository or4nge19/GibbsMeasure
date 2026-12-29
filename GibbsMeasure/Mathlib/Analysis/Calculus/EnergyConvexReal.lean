/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.Calculus.EnergyConvex
public import Mathlib.Analysis.Calculus.FDeriv.RestrictScalars
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# The minimum of a complex functional on the real points of a subspace

`EnergyConvex` on the real points `σ x = x` of a complex subspace `𝒞` with a conjugation `σ`, for
the real part of a holomorphic functional `G` with `G'(x) δ = P (δ, x + 𝔊 (w x))` on `𝒞`. The
functional, `𝔊` and `w` need not commute with the conjugation; the form `P` does.

* `exists_real_add_mul_apply_sub_le_of_fderiv_eq`.
-/

@[expose] public section

open Metric
open scoped ComplexConjugate

/-- **The minimum on the real points of a constrained ball**: let `σ` be a conjugation which does
not increase the norm, `𝒞` a complex subspace stable under `σ`, `P` a symmetric complex form, real
for `σ` and positive definite on the real points of `𝒞`, and `𝔊` an operator into `𝒞` with
`‖𝔊‖ ≤ C`. Let `G` have on the ball of radius `r` of `𝒞` the derivative
`G'(x) δ = P (δ, x + 𝔊 (w x))`, with `C ‖w'‖ ≤ 1/4` and `2 C ‖w 0‖ < r`. Then there is a real point
`x₀` of `𝒞`, `‖x₀‖ ≤ 2 C ‖w 0‖`, with `re G x₀ + ¼ re P (x - x₀, x - x₀) ≤ re G x` at every real
point `x` of the ball; `re G'(x₀)` vanishes on the real directions of `𝒞`, and `x₀` is the only
real point of the ball where it does. -/
theorem exists_real_add_mul_apply_sub_le_of_fderiv_eq {E Z : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [FiniteDimensional ℂ E] [NormedAddCommGroup Z] [NormedSpace ℂ Z]
    {σ : E →L[ℝ] E} (hσσ : ∀ x, σ (σ x) = x) (hσn : ∀ x, ‖σ x‖ ≤ ‖x‖) {𝒞 : Submodule ℂ E}
    (h𝒞 : ∀ x ∈ 𝒞, σ x ∈ 𝒞) {P : E →L[ℂ] E →L[ℂ] ℂ} (hP : ∀ x y, P x y = P y x)
    (hPσ : ∀ x y, P (σ x) (σ y) = conj (P x y))
    (hpos : ∀ x ∈ 𝒞, σ x = x → x ≠ 0 → 0 < (P x x).re) {𝔊 : Z →L[ℂ] E} (h𝔊 : ∀ z, 𝔊 z ∈ 𝒞)
    {C : ℝ} (hC : ‖𝔊‖ ≤ C) {G : E → ℂ} {w : E → Z} {r : ℝ}
    (hG : ∀ x ∈ ball (0 : E) r, DifferentiableAt ℂ G x)
    (hGd : ∀ x ∈ 𝒞, x ∈ ball (0 : E) r → ∀ δ ∈ 𝒞, fderiv ℂ G x δ = P δ (x + 𝔊 (w x)))
    (hw : ∀ x ∈ ball (0 : E) r, DifferentiableAt ℂ w x)
    (hq : ∀ x ∈ ball (0 : E) r, C * ‖fderiv ℂ w x‖ ≤ 1 / 4) (hr : 2 * (C * ‖w 0‖) < r) :
    ∃ x₀ ∈ 𝒞, σ x₀ = x₀ ∧ ‖x₀‖ ≤ 2 * (C * ‖w 0‖) ∧
      (∀ δ ∈ 𝒞, σ δ = δ → (fderiv ℂ G x₀ δ).re = 0) ∧
      (∀ x ∈ 𝒞, σ x = x → x ∈ ball (0 : E) r →
        (G x₀).re + 1 / 4 * (P (x - x₀) (x - x₀)).re ≤ (G x).re) ∧
      ∀ x ∈ 𝒞, σ x = x → x ∈ ball (0 : E) r →
        (∀ δ ∈ 𝒞, σ δ = δ → (fderiv ℂ G x δ).re = 0) → x = x₀ := by
  have : FiniteDimensional ℝ E := FiniteDimensional.complexToReal E
  -- the real points of `𝒞`
  let M : Submodule ℝ E :=
    { carrier := {x | x ∈ 𝒞 ∧ σ x = x}
      add_mem' := fun hx hy ↦ ⟨𝒞.add_mem hx.1 hy.1, by rw [map_add, hx.2, hy.2]⟩
      zero_mem' := ⟨𝒞.zero_mem, map_zero σ⟩
      smul_mem' := fun a x hx ↦ ⟨by
        rw [← Complex.coe_smul]
        exact 𝒞.smul_mem _ hx.1, by rw [map_smul, hx.2]⟩ }
  have hM (x : M) : (x : E) ∈ 𝒞 ∧ σ (x : E) = x := x.2
  let B : LinearMap.BilinForm ℝ M := LinearMap.mk₂ ℝ (fun x y ↦ (P (x : E) y).re)
    (fun x x' y ↦ by simp) (fun a x y ↦ by
      rw [Submodule.coe_smul, ← Complex.coe_smul]
      simp) (fun x y y' ↦ by simp) (fun a x y ↦ by
      rw [Submodule.coe_smul, ← Complex.coe_smul]
      simp)
  have hB (x y : M) : B x y = (P (x : E) y).re := rfl
  have hBs (x y : M) : B x y = B y x := by rw [hB, hB, hP]
  have hBpos (x : M) (hx : x ≠ 0) : 0 < B x x :=
    hpos x (hM x).1 (hM x).2 fun h ↦ hx (Subtype.ext h)
  -- the real part of the points of `𝒞`
  let ρ : E →L[ℝ] E := (1 / 2 : ℝ) • (ContinuousLinearMap.id ℝ E + σ)
  have hρ (x : E) : ρ x = (1 / 2 : ℝ) • (x + σ x) := rfl
  have hρn (x : E) : ‖ρ x‖ ≤ ‖x‖ := by
    rw [hρ, norm_smul, Real.norm_of_nonneg (by norm_num)]
    have h1 := (norm_add_le x (σ x)).trans (add_le_add le_rfl (hσn x))
    linarith
  have hρM (x : E) (hx : x ∈ 𝒞) : ρ x ∈ M := by
    refine ⟨?_, ?_⟩
    · rw [hρ, ← Complex.coe_smul]
      exact 𝒞.smul_mem _ (𝒞.add_mem hx (h𝒞 x hx))
    · rw [hρ, map_smul, map_add, hσσ, add_comm (σ x)]
  have hBρ (δ : M) (x : E) : (P (δ : E) (ρ x)).re = (P (δ : E) x).re := by
    have h1 : P (δ : E) (σ x) = conj (P (δ : E) x) := by
      conv_lhs => rw [← (hM δ).2]
      exact hPσ _ _
    rw [hρ, ← Complex.coe_smul, map_smul, map_add, h1, smul_eq_mul, Complex.re_ofReal_mul,
      Complex.add_re, Complex.conj_re]
    ring
  let R : Z →L[ℝ] M := (ρ.comp (𝔊.restrictScalars ℝ)).codRestrict M fun z ↦ hρM _ (h𝔊 z)
  have hR (z : Z) : ((R z : M) : E) = ρ (𝔊 z) := rfl
  have hC0 : 0 ≤ C := (norm_nonneg _).trans hC
  have hRn (z : Z) : ‖R z‖ ≤ C * ‖z‖ := by
    rw [← Submodule.norm_coe, hR]
    exact (hρn _).trans (𝔊.le_of_opNorm_le hC z)
  let n : M → M := fun x ↦ R (w x)
  let f : M → ℝ := fun x ↦ (G x).re
  have hb (x : M) : x ∈ ball (0 : M) r ↔ (x : E) ∈ ball (0 : E) r := by
    rw [mem_ball_zero_iff, mem_ball_zero_iff, ← Submodule.norm_coe]
  have hf (x : M) (hx : x ∈ ball (0 : M) r) : HasFDerivAt f
      (Complex.reCLM.comp (((fderiv ℂ G x).restrictScalars ℝ).comp M.subtypeL)) x :=
    Complex.reCLM.hasFDerivAt.comp x
      (((hG x ((hb x).1 hx)).hasFDerivAt.restrictScalars ℝ).comp x M.subtypeL.hasFDerivAt)
  have hfd (x : M) (hx : x ∈ ball (0 : M) r) (δ : M) : fderiv ℝ f x δ = B δ (x + n x) := by
    rw [(hf x hx).fderiv]
    change (fderiv ℂ G x δ).re = (P (δ : E) ((x : E) + ρ (𝔊 (w x)))).re
    rw [hGd x (hM x).1 ((hb x).1 hx) δ (hM δ).1, map_add, map_add, Complex.add_re, Complex.add_re,
      hBρ]
  have hn (x : M) (hx : x ∈ ball (0 : M) r) : HasFDerivAt n
      (R.comp (((fderiv ℂ w x).restrictScalars ℝ).comp M.subtypeL)) x :=
    R.hasFDerivAt.comp x
      (((hw x ((hb x).1 hx)).hasFDerivAt.restrictScalars ℝ).comp x M.subtypeL.hasFDerivAt)
  have hnq (x : M) (hx : x ∈ ball (0 : M) r) : ‖fderiv ℝ n x‖ ≤ 1 / 4 := by
    rw [(hn x hx).fderiv]
    refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun y ↦ ?_
    calc ‖R (fderiv ℂ w x (y : E))‖ ≤ C * ‖fderiv ℂ w x (y : E)‖ := hRn _
      _ ≤ C * (‖fderiv ℂ w x‖ * ‖(y : E)‖) :=
          mul_le_mul_of_nonneg_left ((fderiv ℂ w x).le_opNorm _) hC0
      _ = C * ‖fderiv ℂ w x‖ * ‖y‖ := by rw [mul_assoc, ← Submodule.norm_coe]
      _ ≤ 1 / 4 * ‖y‖ := mul_le_mul_of_nonneg_right (hq x ((hb x).1 hx)) (norm_nonneg _)
  have hn0 : ‖n 0‖ ≤ C * ‖w 0‖ := hRn _
  obtain ⟨x₀, hx₀n, hx₀, hmin⟩ := LinearMap.BilinForm.exists_add_mul_apply_sub_le_of_fderiv_eq
    hBs hBpos (fun x hx ↦ (hf x hx).differentiableAt) hfd (fun x hx ↦ (hn x hx).differentiableAt)
    hnq (lt_of_le_of_lt (by linarith) hr)
  have hx₀r : x₀ ∈ ball (0 : M) r := mem_ball_zero_iff.2 (hx₀n.trans_lt (by linarith))
  refine ⟨x₀, (hM x₀).1, (hM x₀).2, ?_, fun δ hδ hδσ ↦ ?_,
    fun x hx hxσ hxr ↦ hmin ⟨x, hx, hxσ⟩ ((hb _).2 hxr), fun x hx hxσ hxr hcr ↦ ?_⟩
  · rw [Submodule.norm_coe]
    linarith
  · have h1 := hfd x₀ hx₀r ⟨δ, hδ, hδσ⟩
    rw [hx₀, map_zero, (hf x₀ hx₀r).fderiv] at h1
    exact h1
  · -- a second critical point is a minimum too
    obtain ⟨y, hy⟩ : ∃ y : M, y = ⟨x, hx, hxσ⟩ := ⟨_, rfl⟩
    have hyx : (y : E) = x := by rw [hy]
    have hyr : y ∈ ball (0 : M) r := (hb y).2 (by rw [hyx]; exact hxr)
    have hy0 : y + n y = 0 := by
      by_contra h
      have h1 : fderiv ℝ f y (y + n y) = 0 := by
        rw [(hf y hyr).fderiv]
        change (fderiv ℂ G (y : E) ((y + n y : M) : E)).re = 0
        rw [hyx]
        exact hcr _ (hM _).1 (hM _).2
      rw [hfd y hyr] at h1
      exact (hBpos _ h).ne' h1
    have h1 := LinearMap.BilinForm.add_mul_apply_sub_le_of_fderiv_eq hBs hBpos
      (fun x hx ↦ (hf x hx).differentiableAt) hfd (fun x hx ↦ (hn x hx).differentiableAt) hnq hyr
      hy0 hx₀r
    have h2 := hmin y hyr
    rw [← hyx]
    by_contra h
    have h3 := hBpos (y - x₀) (sub_ne_zero.2 fun he ↦ h (congrArg Subtype.val he))
    have h4 := hBpos (x₀ - y) (sub_ne_zero.2 fun he ↦ h (congrArg Subtype.val he.symm))
    linarith
