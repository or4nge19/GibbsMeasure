/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.Normed.Algebra.ExpBarycenter.LieMean
public import Mathlib.Analysis.CStarAlgebra.Basic
public import GibbsMeasure.Mathlib.Analysis.Normed.Algebra.ExpBarycenter.LieMeanMatrix
public import GibbsMeasure.Mathlib.Topology.Algebra.Star.SpecialUnitary

/-!
# Two-sided covariance of the exponential mean in a Lie algebra

CMP 109 (0.6): the mean (0.10) is covariant under multiplying the family on both sides. With
`NormedSpace.lieExpMean_mul_right` (right factor, any unit):
* `NormedSpace.mem_lieExpMeanDomain_mul_right`: the domain is invariant under right
  multiplication by a unit;
* `NormedSpace.IsLieExpBarycenter.unitary_mul`, `NormedSpace.lieExpMean_unitary_mul`: **left
  covariance under a unitary `g`** of a C⋆-algebra, for a Lie algebra `𝔤` invariant under
  conjugation by `g` and `g⋆`: `U j = exp (X j) V` gives `g U j = exp (g X j g⋆) (g V)`, with
  `‖g X g⋆‖ = ‖X‖` (`CStarRing.norm_coe_unitary_mul`), and the uniqueness transfers back through
  `g⋆`. The domain is invariant and the mean of `g U` is `g` times the mean of `U`.

For `𝔤 = sl(n, ℂ)` and families of `SU(n)`, ON THE WHOLE DOMAIN (no smallness, no analyticity):
* `Matrix.lieExpMean_sl_mem_specialUnitaryGroup`: **(0.9)**, the mean is in `SU(n)`: with `V` the
  barycenter within `r` of `U j = exp (X j) V`, `(V⋆)⁻¹` is a barycenter within `r` with
  exponents `-(X j)⋆` (`U j = (U j⋆)⁻¹`), so it is `V`; `det V = 1` from `tr X j = 0`;
* `Matrix.lieExpMean_sl_mul_mul`: **(0.6) for `u, v ∈ SU(n)`**: the domain is invariant and the
  mean of `u U v` is `u M(U) v`.
CMP 109's analyticity of the mean ((0.10) as an analytic operation) and (0.8) are proved near the
diagonal only (`Matrix.eventually_analyticAt_expBarycenter_and_lieExpMean_sl_eq`,
`Matrix.exists_lieExpMean_sl_exp`); Divergences DEF-AVERAGE-BRANCH.

Searched: the carrier (`ExpBarycenter/LieMean`: right factor only), Mathlib at the pin
(`NormedSpace.exp_units_conj`, `CStarRing.norm_coe_unitary_mul`).
-/

@[expose] public section

namespace NormedSpace

variable {A ι R : Type*} [Fintype ι] [Semiring R]

variable [CStarAlgebra A] [Module R A] {𝔤 : Submodule R A} {r : ℝ} {U : ι → A} {V : A}

/-- **The domain of the mean is invariant under right multiplication by a unit** (CMP 109 (0.6),
right factor; the mean is `lieExpMean_mul_right`). -/
theorem mem_lieExpMeanDomain_mul_right (g : Aˣ) (hU : U ∈ lieExpMeanDomain 𝔤) :
    (fun j ↦ U j * g) ∈ lieExpMeanDomain 𝔤 := by
  obtain ⟨r, h, hu⟩ := isLieExpBarycenter_lieExpMean hU
  refine mem_lieExpMeanDomain_of_unique (r := r) (V := lieExpMean 𝔤 U * g) ?_ fun W hW ↦ ?_
  · obtain ⟨X, hg, hX, hUV, hs⟩ := h
    exact ⟨X, hg, hX, fun j ↦ by simp only [hUV j, mul_assoc], hs⟩
  · obtain ⟨X, hg, hX, hUW, hs⟩ := hW
    have h' : IsLieExpBarycenter 𝔤 r U (W * ↑g⁻¹) :=
      ⟨X, hg, hX, fun j ↦ by rw [← mul_assoc, ← hUW j, mul_assoc, Units.mul_inv, mul_one], hs⟩
    rw [← hu _ h', mul_assoc, Units.inv_mul, mul_one]

/-- **Left multiplication by a unitary maps barycenters in `𝔤` to barycenters in `𝔤`** when `𝔤`
is invariant under conjugation by `g`: `U j = exp (X j) V` gives `g U j = exp (g X j g⋆) (g V)`,
`‖g X j g⋆‖ = ‖X j‖`. -/
theorem IsLieExpBarycenter.unitary_mul {g : unitary A}
    (hg : ∀ X ∈ 𝔤, (g : A) * X * star (g : A) ∈ 𝔤) (h : IsLieExpBarycenter 𝔤 r U V) :
    IsLieExpBarycenter 𝔤 r (fun j ↦ (g : A) * U j) ((g : A) * V) := by
  let +nondep : NormedAlgebra ℚ A := .restrictScalars ℚ ℂ A
  obtain ⟨X, hX𝔤, hX, hU, hs⟩ := h
  refine ⟨fun j ↦ (g : A) * X j * star (g : A), fun j ↦ hg _ (hX𝔤 j), fun j ↦ ?_, fun j ↦ ?_,
    ?_⟩
  · rw [CStarRing.norm_mul_mem_unitary _ (Unitary.star_mem g.2), CStarRing.norm_coe_unitary_mul]
    exact hX j
  · have he := exp_units_conj (Unitary.toUnits g) (X j)
    change exp ((g : A) * X j * star (g : A)) = (g : A) * exp (X j) * star (g : A) at he
    dsimp only
    rw [hU j, he]
    simp only [mul_assoc]
    rw [← mul_assoc (star (g : A)) (g : A), Unitary.star_mul_self_of_mem g.2, one_mul]
  · rw [← Finset.sum_mul, ← Finset.mul_sum, hs, mul_zero, zero_mul]

/-- **Left covariance of the mean under a unitary** (CMP 109 (0.6), left factor), for `𝔤`
invariant under conjugation by `g` and `g⋆`: the domain is invariant and the mean of `g U` is
`g` times the mean of `U`. -/
theorem lieExpMean_unitary_mul {g : unitary A}
    (hg : ∀ X ∈ 𝔤, (g : A) * X * star (g : A) ∈ 𝔤)
    (hg' : ∀ X ∈ 𝔤, star (g : A) * X * (g : A) ∈ 𝔤) (hU : U ∈ lieExpMeanDomain 𝔤) :
    (fun j ↦ (g : A) * U j) ∈ lieExpMeanDomain 𝔤 ∧
      lieExpMean 𝔤 (fun j ↦ (g : A) * U j) = (g : A) * lieExpMean 𝔤 U := by
  obtain ⟨r, h, hu⟩ := isLieExpBarycenter_lieExpMean hU
  have h' := h.unitary_mul hg
  have hgs : ∀ X ∈ 𝔤, ((star g : unitary A) : A) * X * star ((star g : unitary A) : A) ∈ 𝔤 :=
    fun X hX ↦ by simpa only [Unitary.coe_star, star_star] using hg' X hX
  have hu' : ∀ W, IsLieExpBarycenter 𝔤 r (fun j ↦ (g : A) * U j) W →
      W = (g : A) * lieExpMean 𝔤 U := by
    intro W hW
    have hW' := hW.unitary_mul hgs
    have e : (fun j ↦ ((star g : unitary A) : A) * ((g : A) * U j)) = U := by
      funext j
      rw [Unitary.coe_star, ← mul_assoc, Unitary.star_mul_self_of_mem g.2, one_mul]
    rw [e] at hW'
    rw [← hu _ hW', Unitary.coe_star, ← mul_assoc, Unitary.mul_star_self_of_mem g.2, one_mul]
  exact ⟨mem_lieExpMeanDomain_of_unique h' hu', lieExpMean_eq_of_unique h' hu'⟩

end NormedSpace

open scoped Matrix.Norms.L2Operator

attribute [local instance 100] LieRing.ofAssociativeRing

namespace Matrix

open NormedSpace

variable {n ι : Type*} [Fintype n] [DecidableEq n] [Fintype ι]

/-- **`sl(n, ℂ)` is invariant under unitary conjugation** (the trace is). -/
theorem unitary_conj_mem_sl (g : unitary (Matrix n n ℂ)) {Y : Matrix n n ℂ}
    (hY : Y ∈ (LieAlgebra.SpecialLinear.sl n ℂ).toSubmodule) :
    (g : Matrix n n ℂ) * Y * star (g : Matrix n n ℂ) ∈
      (LieAlgebra.SpecialLinear.sl n ℂ).toSubmodule := by
  have hY' : Y.trace = 0 := LinearMap.mem_ker.1 hY
  refine LinearMap.mem_ker.2 ?_
  change ((g : Matrix n n ℂ) * Y * star (g : Matrix n n ℂ)).trace = 0
  rw [trace_mul_cycle, Unitary.star_mul_self_of_mem g.2, Matrix.one_mul]
  exact hY'

/-- **The mean in `sl(n, ℂ)` of a family of `SU(n)` is in `SU(n)` on the whole domain** (CMP 109
(0.9) for `G = SU(n)`, no smallness): with `V` the barycenter within `r`, `U j = exp (X j) V`,
the matrix `(V⋆)⁻¹` is a barycenter within `r` with exponents `-(X j)⋆` (as `U j = (U j⋆)⁻¹`), so
it is `V` by uniqueness, and `det V = 1` since `tr X j = 0`. -/
theorem lieExpMean_sl_mem_specialUnitaryGroup {U : ι → Matrix n n ℂ}
    (hU : U ∈ lieExpMeanDomain (LieAlgebra.SpecialLinear.sl n ℂ).toSubmodule)
    (hSU : ∀ j, U j ∈ specialUnitaryGroup n ℂ) :
    lieExpMean (LieAlgebra.SpecialLinear.sl n ℂ).toSubmodule U ∈ specialUnitaryGroup n ℂ := by
  obtain ⟨r, h, hu⟩ := isLieExpBarycenter_lieExpMean hU
  set V := lieExpMean (LieAlgebra.SpecialLinear.sl n ℂ).toSubmodule U
  rcases isEmpty_or_nonempty ι with hι | ⟨⟨j₀⟩⟩
  · have hb (W : Matrix n n ℂ) :
        IsLieExpBarycenter (LieAlgebra.SpecialLinear.sl n ℂ).toSubmodule r U W :=
      ⟨fun _ ↦ 0, fun j ↦ hι.elim j, fun j ↦ hι.elim j, fun j ↦ hι.elim j, by simp⟩
    have h0 : (0 : Matrix n n ℂ) = 1 := (hu 0 (hb 0)).trans (hu 1 (hb 1)).symm
    have : Subsingleton (Matrix n n ℂ) := subsingleton_of_zero_eq_one h0
    rw [Subsingleton.elim V 1]
    exact one_mem _
  obtain ⟨X, hX𝔤, hX, hUV, hs⟩ := h
  have htr (j : ι) : (X j).trace = 0 := LinearMap.mem_ker.1 (hX𝔤 j)
  have hdetV : V.det = 1 := by
    have h1 := congrArg det (hUV j₀)
    rw [det_mul, det_exp, ← Complex.exp_eq_exp_ℂ, htr j₀, Complex.exp_zero, one_mul,
      ((mem_specialUnitaryGroup_iff).1 (hSU j₀)).2] at h1
    exact h1.symm
  have hbar : IsLieExpBarycenter (LieAlgebra.SpecialLinear.sl n ℂ).toSubmodule r U
      (star V)⁻¹ := by
    refine ⟨fun j ↦ -star (X j), fun j ↦ ?_, fun j ↦ ?_, fun j ↦ ?_, ?_⟩
    · refine LinearMap.mem_ker.2 ?_
      change (-star (X j)).trace = 0
      rw [trace_neg, star_eq_conjTranspose, trace_conjTranspose, htr j, star_zero, neg_zero]
    · rw [norm_neg, norm_star]
      exact hX j
    · have hunit : U j * star (U j) = 1 :=
        mem_unitaryGroup_iff.1 ((mem_specialUnitaryGroup_iff.1 (hSU j)).1)
      have e1 : (star (U j))⁻¹ = U j := inv_eq_left_inv hunit
      rw [← e1, hUV j, star_mul, star_exp, Matrix.mul_inv_rev, ← Matrix.exp_neg]
    · rw [Finset.sum_neg_distrib, ← star_sum, hs, star_zero, neg_zero]
  have hVV : (star V)⁻¹ = V := hu _ hbar
  have hdetS : IsUnit (star V).det := by
    rw [star_eq_conjTranspose, det_conjTranspose, hdetV, star_one]
    exact isUnit_one
  have hVs : V * star V = 1 := by
    have h2 := nonsing_inv_mul (star V) hdetS
    rwa [hVV] at h2
  exact mem_specialUnitaryGroup_iff.2 ⟨mem_unitaryGroup_iff.2 hVs, hdetV⟩

/-- **Two-sided `SU(n)` covariance of the mean in `sl(n, ℂ)` on the whole domain** (CMP 109 (0.6)
for `u, v ∈ SU(n)`, no smallness): the domain is invariant and the mean of `u U v` is `u M(U) v`
(`NormedSpace.lieExpMean_unitary_mul`, `NormedSpace.lieExpMean_mul_right`). -/
theorem lieExpMean_sl_mul_mul {U : ι → Matrix n n ℂ}
    (hU : U ∈ lieExpMeanDomain (LieAlgebra.SpecialLinear.sl n ℂ).toSubmodule)
    (u v : specialUnitaryGroup n ℂ) :
    (fun j ↦ (u : Matrix n n ℂ) * U j * v) ∈
        lieExpMeanDomain (LieAlgebra.SpecialLinear.sl n ℂ).toSubmodule ∧
      lieExpMean (LieAlgebra.SpecialLinear.sl n ℂ).toSubmodule
          (fun j ↦ (u : Matrix n n ℂ) * U j * v) =
        u * lieExpMean (LieAlgebra.SpecialLinear.sl n ℂ).toSubmodule U * v := by
  set g : unitary (Matrix n n ℂ) := specialUnitaryGroup.toUnitary u
  set w : (Matrix n n ℂ)ˣ := Unitary.toUnits (specialUnitaryGroup.toUnitary v)
  have hg' : ∀ Y ∈ (LieAlgebra.SpecialLinear.sl n ℂ).toSubmodule,
      star (g : Matrix n n ℂ) * Y * (g : Matrix n n ℂ) ∈
        (LieAlgebra.SpecialLinear.sl n ℂ).toSubmodule := fun Y hY ↦ by
    simpa only [Unitary.coe_star, star_star] using unitary_conj_mem_sl (star g) hY
  obtain ⟨hL, hLm⟩ := lieExpMean_unitary_mul (fun Y hY ↦ unitary_conj_mem_sl g hY) hg' hU
  exact ⟨mem_lieExpMeanDomain_mul_right w hL,
    (lieExpMean_mul_right w hL).trans (congrArg (· * (w : Matrix n n ℂ)) hLm)⟩

end Matrix
