/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Analysis.Analytic.IsolatedZeros
public import Mathlib.Analysis.Calculus.Deriv.Star
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Complex.CauchyIntegral

/-!
# Entire functions on the real axis

* `Complex.eq_of_forall_ofReal_eq`: two entire functions that agree on `ℝ` are equal (the
  identity principle, the real points accumulating at `0`).
* `Complex.eq_of_forall_re_apply_eq`: the corresponding identity principle on `ℂ^ι` for a
  finite index type.
* `iteratedDeriv_conj_conj`: `(conj ∘ f ∘ conj)⁽ᵏ⁾ = conj ∘ f⁽ᵏ⁾ ∘ conj`.
* `Complex.conj_iteratedDeriv_ofReal`: an entire function real on `ℝ` has real iterated
  derivatives at real points (`f = conj ∘ f ∘ conj` by the identity principle).

## Searches

Mathlib `d13f23b7`: `AnalyticOnNhd.eq_of_frequently_eq`, `Differentiable.analyticAt`,
`deriv_conj_conj` and `DifferentiableAt.conj_conj` are consumed; there is no iterated version of
`deriv_conj_conj` and no identity principle phrased on the real axis.
-/

@[expose] public section

open Filter Topology ComplexConjugate

namespace Complex

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

/-- **The identity principle on the real axis**: entire functions agreeing on `ℝ` are equal. -/
theorem eq_of_forall_ofReal_eq {f g : ℂ → E} (hf : Differentiable ℂ f) (hg : Differentiable ℂ g)
    (h : ∀ x : ℝ, f x = g x) : f = g := by
  refine AnalyticOnNhd.eq_of_frequently_eq (z₀ := 0) (fun z _ ↦ hf.analyticAt z)
    (fun z _ ↦ hg.analyticAt z) ?_
  have ht : Tendsto ((↑) : ℝ → ℂ) (𝓝[≠] 0) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · simpa using (continuous_ofReal.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with x hx
      simpa using hx
  exact ht.frequently (Frequently.of_forall fun x ↦ h x)

/-- **The identity principle on a finite-dimensional totally real subspace**: two entire
functions on `ℂ^ι` that agree whenever every coordinate is real agree everywhere.

The proof complexifies one coordinate at a time.  At each step the one-variable identity
principle applies to the slice obtained by updating that coordinate. -/
theorem eq_of_forall_re_apply_eq {ι : Type*} [Finite ι]
    {f g : (ι → ℂ) → E} (hf : Differentiable ℂ f) (hg : Differentiable ℂ g)
    (h : ∀ z : ι → ℂ, (∀ i, (z i).im = 0) → f z = g z) : f = g := by
  classical
  letI := Fintype.ofFinite ι
  suffices hS : ∀ S : Finset ι, ∀ z : ι → ℂ,
      (∀ i ∉ S, (z i).im = 0) → f z = g z by
    funext z
    exact hS Finset.univ z (by simp)
  intro S
  induction S using Finset.induction with
  | empty =>
      intro z hz
      exact h z (by simpa using hz)
  | @insert i S hi ih =>
      intro z hz
      let u : ℂ → (ι → ℂ) := fun t ↦ Function.update z i t
      have hu : Differentiable ℂ u := by
        refine differentiable_pi.2 fun j ↦ ?_
        by_cases hji : j = i
        · subst j
          simpa [u] using differentiable_id
        · simpa [u, hji] using differentiable_const (c := z j)
      have hfu : Differentiable ℂ (f ∘ u) :=
        hf.comp hu
      have hgu : Differentiable ℂ (g ∘ u) :=
        hg.comp hu
      have hreal (t : ℝ) : (f ∘ u) t = (g ∘ u) t := by
        apply ih
        intro j hj
        by_cases hji : j = i
        · subst j
          simp [u]
        · simpa [u, hji] using hz j (by simp [hj, hji])
      have heq : f ∘ u = g ∘ u := eq_of_forall_ofReal_eq hfu hgu hreal
      have := congrFun heq (z i)
      simpa [u] using this

end Complex

/-- **Iterated derivatives under conjugation**: `(conj ∘ f ∘ conj)⁽ᵏ⁾ = conj ∘ f⁽ᵏ⁾ ∘ conj`. -/
theorem iteratedDeriv_conj_conj (f : ℂ → ℂ) (k : ℕ) :
    iteratedDeriv k (conj ∘ f ∘ conj) = conj ∘ iteratedDeriv k f ∘ conj := by
  induction k with
  | zero => simp only [iteratedDeriv_zero]
  | succ k ih => rw [iteratedDeriv_succ, iteratedDeriv_succ, ih, deriv_conj_conj]

namespace Complex

/-- **Real Taylor coefficients**: an entire function real on `ℝ` has real iterated derivatives at
real points. -/
theorem conj_iteratedDeriv_ofReal {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (h : ∀ x : ℝ, conj (f x) = f x) (k : ℕ) (x : ℝ) :
    conj (iteratedDeriv k f x) = iteratedDeriv k f x := by
  have hg : Differentiable ℂ (conj ∘ f ∘ conj) := fun z ↦ by
    have := (hf (conj z)).conj_conj
    rwa [conj_conj] at this
  have hfg : conj ∘ f ∘ conj = f :=
    eq_of_forall_ofReal_eq hg hf fun x ↦ by simp only [Function.comp_apply, conj_ofReal, h]
  have := congrFun (iteratedDeriv_conj_conj f k) x
  rw [hfg] at this
  simp only [Function.comp_apply, conj_ofReal] at this
  exact this.symm

end Complex
