/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.MeasureTheory.Function.L2Kernel.ContinuousUnique
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.Prod

/-!
# Adjoints of operators with continuous kernels

If a bounded operator `T` on `L²(μ; F)` and its adjoint `T†` act by jointly continuous bounded
operator-valued kernels `k` and `k'`, then `k'(x, y) = k(y, x)†` at every pair of points
(`MeasureTheory.eq_adjoint_kernel_of_continuous`). The test vectors are `y ↦ g(y) v` with `g`
continuous and compactly supported (`MeasureTheory.inner_eq_integral_kernel_of_ae_eq`), so no
integrability of the kernels against general `L²` vectors is used, and Fubini is applied only to a
compactly supported continuous integrand. Two slices by Mathlib's
`ae_eq_of_integral_contDiff_smul_eq` and `Continuous.ae_eq_iff_eq` give the identity everywhere.
-/

@[expose] public section

open Filter ComplexConjugate
open scoped InnerProductSpace

namespace MeasureTheory

variable {V F : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] {μ : Measure V} [IsLocallyFiniteMeasure μ]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

omit [CompleteSpace F] in
/-- A jointly continuous bounded kernel integrates every continuous compactly supported test
vector `y ↦ g(y) v`. -/
theorem integrable_kernel_apply_smul {k : V → V → F →L[ℂ] F}
    (hk : Continuous (Function.uncurry k)) {C : ℝ} (hb : ∀ x y, ‖k x y‖ ≤ C) {g : V → ℝ}
    (hg : Continuous g) (hgs : HasCompactSupport g) (v : F) (x : V) :
    Integrable (fun y ↦ k x y ((g y : ℂ) • v)) μ := by
  have hcg : Continuous fun y ↦ (g y : ℂ) • v := by fun_prop
  have hsupp : HasCompactSupport fun y ↦ (g y : ℂ) • v :=
    hgs.comp_left (g := fun r : ℝ ↦ (r : ℂ) • v) (by simp)
  refine Integrable.mono' ((hcg.integrable_of_hasCompactSupport hsupp).norm.const_mul C)
    (((hk.comp (continuous_const.prodMk continuous_id)).clm_apply hcg).aestronglyMeasurable)
    (ae_of_all _ fun y ↦ ?_)
  exact ((k x y).le_opNorm _).trans (mul_le_mul_of_nonneg_right (hb x y) (norm_nonneg _))

/-- **The matrix coefficient of a kernel operator between two test vectors**: if `T` acts by the
continuous bounded kernel `k`, `φ = h w` and `ψ = g v` almost everywhere, with `g, h` real,
continuous and compactly supported, then `⟪φ, T ψ⟫ = ∫ h(x) ∫ g(y) ⟪w, k(x, y) v⟫ dy dx`. -/
theorem inner_eq_integral_kernel_of_ae_eq {k : V → V → F →L[ℂ] F}
    (hk : Continuous (Function.uncurry k)) {C : ℝ} (hb : ∀ x y, ‖k x y‖ ≤ C)
    {T : Lp F 2 μ →L[ℂ] Lp F 2 μ}
    (hT : ∀ ψ : Lp F 2 μ, (T ψ : V → F) =ᵐ[μ] fun x ↦ ∫ y, k x y (ψ y) ∂μ)
    {g h : V → ℝ} (hg : Continuous g) (hgs : HasCompactSupport g) {v w : F}
    {φ ψ : Lp F 2 μ} (hφ : (φ : V → F) =ᵐ[μ] fun x ↦ (h x : ℂ) • w)
    (hψ : (ψ : V → F) =ᵐ[μ] fun y ↦ (g y : ℂ) • v) :
    ⟪φ, T ψ⟫_ℂ = ∫ x, (h x : ℂ) * ∫ y, (g y : ℂ) * ⟪w, k x y v⟫_ℂ ∂μ ∂μ := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hφ, hT ψ] with x hx1 hx2
  rw [hx1, hx2]
  have e : ∫ y, k x y (ψ y) ∂μ = ∫ y, k x y ((g y : ℂ) • v) ∂μ :=
    integral_congr_ae (hψ.mono fun y hy ↦ congrArg (k x y) hy)
  rw [e, inner_smul_left, Complex.conj_ofReal,
    ← integral_inner (integrable_kernel_apply_smul hk hb hg hgs v x)]
  congr 1
  refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
  simp only [map_smul, inner_smul_right]

/-- Integrating a bounded continuous scalar kernel against a continuous compactly supported
function gives a continuous function of the free variable. -/
theorem continuous_integral_mul_of_continuous {a : V → V → ℂ}
    (ha : Continuous (Function.uncurry a)) {M : ℝ} (hM : ∀ x y, ‖a x y‖ ≤ M) {g : V → ℝ}
    (hg : Continuous g) (hgs : HasCompactSupport g) :
    Continuous fun x ↦ ∫ y, (g y : ℂ) * a x y ∂μ := by
  have hcg : Continuous fun y ↦ (g y : ℂ) := by fun_prop
  have hsupp : HasCompactSupport fun y ↦ (g y : ℂ) :=
    hgs.comp_left (g := fun r : ℝ ↦ (r : ℂ)) (by simp)
  refine continuous_of_dominated (bound := fun y ↦ M * ‖(g y : ℂ)‖)
    (fun x ↦ (hcg.mul (ha.comp (continuous_const.prodMk continuous_id))).aestronglyMeasurable)
    (fun x ↦ ae_of_all _ fun y ↦ ?_)
    ((hcg.integrable_of_hasCompactSupport hsupp).norm.const_mul M)
    (ae_of_all _ fun y ↦ ?_)
  · rw [norm_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right (hM x y) (norm_nonneg _)
  · exact continuous_const.mul (ha.comp (continuous_id.prodMk continuous_const))

/-- **Fubini for a compactly supported continuous test product**: the two iterated integrals of
`g(y) h(x) a(y, x)` agree for a continuous `a` and continuous compactly supported `g, h`. -/
theorem integral_mul_integral_mul_swap {a : V → V → ℂ} (ha : Continuous (Function.uncurry a))
    {g h : V → ℝ} (hg : Continuous g) (hgs : HasCompactSupport g) (hh : Continuous h)
    (hhs : HasCompactSupport h) :
    ∫ y, (g y : ℂ) * ∫ x, (h x : ℂ) * a y x ∂μ ∂μ =
      ∫ x, (h x : ℂ) * ∫ y, (g y : ℂ) * a y x ∂μ ∂μ := by
  have hf : Integrable (Function.uncurry fun y x ↦ (g y : ℂ) * ((h x : ℂ) * a y x))
      (μ.prod μ) := by
    have hc : Continuous (Function.uncurry fun y x ↦ (g y : ℂ) * ((h x : ℂ) * a y x)) := by
      have h1 : Continuous fun p : V × V ↦ (g p.1 : ℂ) := by fun_prop
      have h2 : Continuous fun p : V × V ↦ (h p.2 : ℂ) := by fun_prop
      exact h1.mul (h2.mul ha)
    refine hc.integrable_of_hasCompactSupport (HasCompactSupport.intro (hgs.prod hhs) ?_)
    rintro ⟨y, x⟩ hp
    simp only [Set.mem_prod, not_and_or] at hp
    rcases hp with hp | hp
    · simp [image_eq_zero_of_notMem_tsupport hp]
    · simp [image_eq_zero_of_notMem_tsupport hp]
  calc ∫ y, (g y : ℂ) * ∫ x, (h x : ℂ) * a y x ∂μ ∂μ
      = ∫ y, ∫ x, (g y : ℂ) * ((h x : ℂ) * a y x) ∂μ ∂μ := by
        simp only [integral_const_mul]
    _ = ∫ x, ∫ y, (g y : ℂ) * ((h x : ℂ) * a y x) ∂μ ∂μ := integral_integral_swap hf
    _ = _ := by
        refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
        dsimp only
        rw [← integral_const_mul]
        refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
        dsimp only
        ring

variable [μ.IsOpenPosMeasure]

/-- **The kernel of the adjoint**: if a bounded operator `T` on `L²(μ; F)` acts by a jointly
continuous bounded kernel `k` and its adjoint acts by a jointly continuous bounded kernel `k'`,
then `k'(x, y) = k(y, x)†` at every pair of points. -/
theorem eq_adjoint_kernel_of_continuous {k k' : V → V → F →L[ℂ] F}
    (h₁ : Continuous (Function.uncurry k)) (h₂ : Continuous (Function.uncurry k'))
    {C₁ C₂ : ℝ} (hb₁ : ∀ x y, ‖k x y‖ ≤ C₁) (hb₂ : ∀ x y, ‖k' x y‖ ≤ C₂)
    {T : Lp F 2 μ →L[ℂ] Lp F 2 μ}
    (hT : ∀ ψ : Lp F 2 μ, (T ψ : V → F) =ᵐ[μ] fun x ↦ ∫ y, k x y (ψ y) ∂μ)
    (hT' : ∀ ψ : Lp F 2 μ,
      (ContinuousLinearMap.adjoint T ψ : V → F) =ᵐ[μ] fun x ↦ ∫ y, k' x y (ψ y) ∂μ)
    (x y : V) : k' x y = ContinuousLinearMap.adjoint (k y x) := by
  have hm (g : V → ℝ) (hg : Continuous g) (hgs : HasCompactSupport g) (v : F) :
      MemLp (fun y ↦ (g y : ℂ) • v) 2 μ :=
    (by fun_prop : Continuous fun y ↦ (g y : ℂ) • v).memLp_of_hasCompactSupport
      (hgs.comp_left (g := fun r : ℝ ↦ (r : ℂ) • v) (by simp))
  have hca (v w : F) : Continuous (Function.uncurry fun x y ↦ ⟪w, k x y v⟫_ℂ) :=
    continuous_const.inner (h₁.clm_apply continuous_const)
  have hca' (v w : F) : Continuous (Function.uncurry fun x y ↦ ⟪k' y x w, v⟫_ℂ) :=
    ((h₂.comp continuous_swap).clm_apply continuous_const).inner continuous_const
  have hMa (v w : F) (x y : V) : ‖⟪w, k x y v⟫_ℂ‖ ≤ ‖w‖ * (C₁ * ‖v‖) :=
    (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left
      (((k x y).le_opNorm v).trans (mul_le_mul_of_nonneg_right (hb₁ x y) (norm_nonneg _)))
      (norm_nonneg _))
  have hMa' (v w : F) (x y : V) : ‖⟪k' y x w, v⟫_ℂ‖ ≤ C₂ * ‖w‖ * ‖v‖ :=
    (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right
      (((k' y x).le_opNorm w).trans (mul_le_mul_of_nonneg_right (hb₂ y x) (norm_nonneg _)))
      (norm_nonneg _))
  have key (g h : V → ℝ) (hg : Continuous g) (hgs : HasCompactSupport g) (hh : Continuous h)
      (hhs : HasCompactSupport h) (v w : F) :
      ∫ x, (h x : ℂ) * ∫ y, (g y : ℂ) * ⟪w, k x y v⟫_ℂ ∂μ ∂μ =
        ∫ x, (h x : ℂ) * ∫ y, (g y : ℂ) * ⟪k' y x w, v⟫_ℂ ∂μ ∂μ := by
    have e₁ := inner_eq_integral_kernel_of_ae_eq h₁ hb₁ hT hg hgs (hm h hh hhs w).coeFn_toLp
      (hm g hg hgs v).coeFn_toLp
    have e₂ := inner_eq_integral_kernel_of_ae_eq h₂ hb₂ hT' hh hhs (hm g hg hgs v).coeFn_toLp
      (hm h hh hhs w).coeFn_toLp
    rw [← ContinuousLinearMap.adjoint_inner_left, ← inner_conj_symm, e₂] at e₁
    rw [← e₁, ← integral_conj]
    have e₃ : ∫ y, conj ((g y : ℂ) * ∫ x, (h x : ℂ) * ⟪v, k' y x w⟫_ℂ ∂μ) ∂μ =
        ∫ y, (g y : ℂ) * ∫ x, (h x : ℂ) * ⟪k' y x w, v⟫_ℂ ∂μ ∂μ := by
      refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
      dsimp only
      rw [map_mul, Complex.conj_ofReal, ← integral_conj]
      congr 1
      refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
      dsimp only
      rw [map_mul, Complex.conj_ofReal, inner_conj_symm]
    rw [e₃]
    exact integral_mul_integral_mul_swap (a := fun y x ↦ ⟪k' y x w, v⟫_ℂ)
      (((h₂.clm_apply continuous_const).inner continuous_const)) hg hgs hh hhs
  have slice (g : V → ℝ) (hg : Continuous g) (hgs : HasCompactSupport g) (v w : F) :
      (fun x ↦ ∫ y, (g y : ℂ) * ⟪w, k x y v⟫_ℂ ∂μ) =
        fun x ↦ ∫ y, (g y : ℂ) * ⟪k' y x w, v⟫_ℂ ∂μ := by
    have c₁ := continuous_integral_mul_of_continuous (μ := μ) (hca v w) (hMa v w) hg hgs
    have c₂ := continuous_integral_mul_of_continuous (μ := μ) (hca' v w) (hMa' v w) hg hgs
    refine (Continuous.ae_eq_iff_eq μ c₁ c₂).1 ?_
    refine ae_eq_of_integral_contDiff_smul_eq c₁.locallyIntegrable c₂.locallyIntegrable
      fun h hh hhs ↦ ?_
    simp only [Complex.real_smul]
    exact key g h hg hgs hh.continuous hhs v w
  have hpt (v w : F) : ⟪w, k y x v⟫_ℂ = ⟪k' x y w, v⟫_ℂ := by
    have c₁ : Continuous fun z ↦ ⟪w, k y z v⟫_ℂ :=
      (hca v w).comp (continuous_const.prodMk continuous_id)
    have c₂ : Continuous fun z ↦ ⟪k' z y w, v⟫_ℂ :=
      (hca' v w).comp (continuous_const.prodMk continuous_id)
    have hae := ae_eq_of_integral_contDiff_smul_eq (μ := μ) c₁.locallyIntegrable
      c₂.locallyIntegrable fun g hg hgs ↦ by
        simp only [Complex.real_smul]
        exact congrFun (slice g hg.continuous hgs v w) y
    exact congrFun ((Continuous.ae_eq_iff_eq μ c₁ c₂).1 hae) x
  refine (ContinuousLinearMap.eq_adjoint_iff _ _).2 fun w v ↦ ?_
  exact (hpt v w).symm

end MeasureTheory
