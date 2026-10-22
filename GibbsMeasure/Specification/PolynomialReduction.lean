/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Specification.ApproximateReflection
public import GibbsMeasure.Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-!
# The reduction of a polynomial to two layers, for every lattice isometry

[LP1, thm:diag-polynomial-reduction] (Proposition 8.2) reduces a gauge invariant polynomial `P` to
a two-layer polynomial `Y_P` through finitely many steps, each an exact identity (the thin-layer
recursions, eq:diag-thin-layer-identity) or an exact identity up to the shifted bosonic factor
(the outer planes, eq:diag-outer-identity), whose error in the tilted law is
`(e^{Ct} - 1) ∑ₐ sup |μ(φ_β P_a)|` (eq:diag-outer-error), bounded by the a priori estimate
(eq:diag-polynomial-apriori). The transported identities give the same bounds after any lattice
isometry `g`, with no invariance of the torus or the tilt under `g`. This file owns the assembly of
these steps, on general linear functionals:

* `RandomField.exp_mul_sub_one_le`: `e^{Ct} - 1 ≤ (e^C - 1) t` on `0 ≤ t ≤ 1`;
* `RandomField.norm_sub_le_mul_of_reductionChain` ([LP1, thm:diag-polynomial-reduction], the
  assembly): if every step of a finite chain `P = P₀, …, P_N = Y` has, after every `g`, the error
  `(e^{C t} - 1) A` for `0 ≤ t ≤ 1` and large volumes, then for every `g` there are `C'` and a
  volume threshold with `|μ_i^t(P^g) - μ_i^t(Y^g)| ≤ C' t`;
* `RandomField.eventually_eventually_reflectionDefect_le_of_reduction` (the use in [LP1, §9]):
  an `O(t)` reduction of `P` and of `Θ P` transfers the approximate reflection identity of the
  ordered limit from `Y_P` to `P`.

* `RandomField.exists_reductionStep_of_eq`, `RandomField.exists_reductionStep_of_le`: the two
  kinds of steps (exact, and outer error with an a priori bound) satisfy the step bound.

The exact thin-layer identities on the chamber functional are
`AbelianGauge.exists_chamberFunctional_layer_eq_of_chamberNeighbor`. The outer-plane identities
need the contour identity [LP1, eq:diag-contour-identity], and the a priori bound the coordinate
bound and amplification; neither is constructed here.

## References

* [LP1] *Reflection positivity for chamber QED on the infinite lattice* (`LPM1.tex` of the paper
  host), §8.2–§8.3 and §9.
-/

@[expose] public section

open Filter Topology Set

open scoped ComplexConjugate

namespace RandomField

/-- **`e^{Ct} - 1 ≤ (e^C - 1) t` for `0 ≤ t ≤ 1`**, by convexity of the exponential. -/
theorem exp_mul_sub_one_le {C t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    Real.exp (C * t) - 1 ≤ (Real.exp C - 1) * t := by
  have h := convexOn_exp.2 (mem_univ (0 : ℝ)) (mem_univ C) (show (0 : ℝ) ≤ 1 - t by linarith) ht0
    (show (1 - t) + t = 1 by ring)
  simp only [smul_eq_mul, mul_zero, zero_add, Real.exp_zero, mul_one] at h
  rw [mul_comm C t]
  linarith

section Chain

variable {V G : Type*} [AddCommGroup V] [Module ℂ V]

/-- **[LP1, thm:diag-polynomial-reduction], the assembly, for every lattice isometry**: let a
finite chain `P₀, …, P_N` (`P₀ = P`, `P_N = Y_P`) be given whose steps have, for every `g`
(acting by `act g`), errors `‖ℓ_i^t(P_m^g) - ℓ_i^t(P_{m+1}^g)‖ ≤ (e^{C t} - 1) A` for `0 ≤ t ≤ 1`
and large `i` (`C = 0` for the exact thin-layer steps). Then for every `g` there are `C'` and a
volume threshold with `‖ℓ_i^t(P^g) - ℓ_i^t(Y_P^g)‖ ≤ C' t`. -/
theorem norm_sub_le_mul_of_reductionChain (act : G → V →ₗ[ℂ] V) (ℓ : ℕ → ℝ → V →ₗ[ℂ] ℂ)
    {N : ℕ} (P : Fin (N + 1) → V)
    (hstep : ∀ g, ∀ m : Fin N, ∃ C A : ℝ, 0 ≤ A ∧ ∃ i₀ : ℕ, ∀ i ≥ i₀, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖ℓ i t (act g (P m.castSucc)) - ℓ i t (act g (P m.succ))‖ ≤ (Real.exp (C * t) - 1) * A)
    (g : G) : ∃ C' : ℝ, ∃ i₀ : ℕ, ∀ i ≥ i₀, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖ℓ i t (act g (P 0)) - ℓ i t (act g (P (Fin.last N)))‖ ≤ C' * t := by
  choose C A hA i₀ hi using hstep g
  refine ⟨∑ m, (Real.exp (C m) - 1) * A m, Finset.univ.sup i₀, fun i hi' t ht ↦ ?_⟩
  have hstep' : ∀ m : Fin N, ‖ℓ i t (act g (P m.castSucc)) - ℓ i t (act g (P m.succ))‖ ≤
      (Real.exp (C m) - 1) * A m * t := fun m ↦ by
    refine (hi m i ((Finset.le_sup (Finset.mem_univ m)).trans hi') t ht).trans ?_
    rw [mul_right_comm]
    exact mul_le_mul_of_nonneg_right (exp_mul_sub_one_le ht.1 ht.2) (hA m)
  have htel : ℓ i t (act g (P 0)) - ℓ i t (act g (P (Fin.last N))) =
      ∑ m : Fin N, (ℓ i t (act g (P m.castSucc)) - ℓ i t (act g (P m.succ))) := by
    rw [Fin.sum_univ_castSucc_sub_succ (fun m ↦ ℓ i t (act g (P m)))]
  rw [htel, Finset.sum_mul]
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun m _ ↦ hstep' m)

/-- **Exact steps satisfy the step bound** with `A = 0`: the thin-layer recursions
([LP1, eq:diag-thin-layer-identity]) leave the tilted functionals unchanged. -/
theorem exists_reductionStep_of_eq {ℓ : ℕ → ℝ → V →ₗ[ℂ] ℂ} {u v : V}
    (h : ∃ i₀ : ℕ, ∀ i ≥ i₀, ∀ t ∈ Icc (0 : ℝ) 1, ℓ i t u = ℓ i t v) :
    ∃ C A : ℝ, 0 ≤ A ∧ ∃ i₀ : ℕ, ∀ i ≥ i₀, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖ℓ i t u - ℓ i t v‖ ≤ (Real.exp (C * t) - 1) * A := by
  obtain ⟨i₀, h⟩ := h
  exact ⟨0, 0, le_rfl, i₀, fun i hi t ht ↦ by rw [h i hi t ht, sub_self, norm_zero, mul_zero]⟩

/-- **Outer-plane steps satisfy the step bound**: an error `(e^{Ct} - 1) ∑ₐ Bₐ(i, t)` with
`0 ≤ C` ([LP1, eq:diag-outer-error], `Bₐ = sup_β |μ_i^t(φ_β P_a)|`) and `Bₐ(i, t) ≤ Kₐ` for large
`i` and `0 ≤ t ≤ 1` (the a priori bound [LP1, eq:diag-polynomial-apriori]) gives the step bound
with `A = max (∑ₐ Kₐ) 0`. -/
theorem exists_reductionStep_of_le {ℓ : ℕ → ℝ → V →ₗ[ℂ] ℂ} {u v : V} {ι : Type*}
    (s : Finset ι) {C : ℝ} (hC : 0 ≤ C) (B : ι → ℕ → ℝ → ℝ) (K : ι → ℝ)
    (h : ∃ i₀ : ℕ, ∀ i ≥ i₀, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖ℓ i t u - ℓ i t v‖ ≤ (Real.exp (C * t) - 1) * ∑ a ∈ s, B a i t)
    (hB : ∃ i₀ : ℕ, ∀ i ≥ i₀, ∀ t ∈ Icc (0 : ℝ) 1, ∀ a ∈ s, B a i t ≤ K a) :
    ∃ C A : ℝ, 0 ≤ A ∧ ∃ i₀ : ℕ, ∀ i ≥ i₀, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖ℓ i t u - ℓ i t v‖ ≤ (Real.exp (C * t) - 1) * A := by
  obtain ⟨i₁, h⟩ := h
  obtain ⟨i₂, hB⟩ := hB
  refine ⟨C, max (∑ a ∈ s, K a) 0, le_max_right _ _, max i₁ i₂, fun i hi t ht ↦ ?_⟩
  have he : 0 ≤ Real.exp (C * t) - 1 :=
    sub_nonneg.2 (Real.one_le_exp (mul_nonneg hC ht.1))
  refine (h i (le_of_max_le_left hi) t ht).trans (mul_le_mul_of_nonneg_left ?_ he)
  exact (Finset.sum_le_sum fun a ha ↦ hB i (le_of_max_le_right hi) t ht a ha).trans
    (le_max_left _ _)

end Chain

section Reflection

variable {V : Type*} [AddCommGroup V] [Module ℂ V] {Θ : V →ₗ⋆[ℂ] V}

/-- **An `O(t)` reduction transfers the approximate reflection identity** ([LP1, §9], the use of
thm:diag-polynomial-reduction): if `P` and `Θ P` are within `C t_k` of `Y` and `Θ Y` in the
tilted laws of strength `t_k → 0`, eventually in the volume, and the reflection defect of `Y`
vanishes in the ordered limit, so does the defect of `P`. -/
theorem eventually_eventually_reflectionDefect_le_of_reduction {ℓ : ℕ → ℕ → V →ₗ[ℂ] ℂ}
    {t : ℕ → ℝ} (ht : Tendsto t atTop (𝓝 0)) {v w : V} {C : ℝ}
    (hred : ∀ k, ∀ᶠ i in atTop,
      ‖ℓ i k v - ℓ i k w‖ + ‖ℓ i k (Θ v) - ℓ i k (Θ w)‖ ≤ C * t k)
    (hw : ∀ δ > 0, ∀ᶠ k in atTop, ∀ᶠ i in atTop, reflectionDefect Θ (ℓ i k) w ≤ δ) :
    ∀ δ > 0, ∀ᶠ k in atTop, ∀ᶠ i in atTop, reflectionDefect Θ (ℓ i k) v ≤ δ := by
  intro δ hδ
  have hCt : Tendsto (fun k ↦ C * t k) atTop (𝓝 0) := by simpa using ht.const_mul C
  filter_upwards [hw (δ / 2) (by positivity),
    hCt.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < δ / 2))] with k hk hCk
  filter_upwards [hk, hred k] with i hi hri
  have := reflectionDefect_le_add (Θ := Θ) (ℓ i k) hri
  linarith

end Reflection

end RandomField
