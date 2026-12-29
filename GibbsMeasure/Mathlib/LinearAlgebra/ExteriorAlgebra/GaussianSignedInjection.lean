/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.LinearAlgebra.ExteriorAlgebra.GaussianInjection

/-!
# Gaussian pairings under a signed injection of the modes

The normalized Gaussian moment `diagonalGaussianMoment ν` of a product of two generators is the
weighted antisymmetric pairing of their coordinates (`diagonalGaussianMoment_ι_mul_ι`). A
weighted injection of the modes, `e_{(t, b)} ↦ c_{(t, b)} e_{(g t, b)}` with `g` injective, the
weights carried (`ν' (g t) = ν t`) and `c_{(t, 0)} c_{(t, 1)} = 1`, therefore preserves every
ordered pairing (`diagonalGaussianMoment_extendByZero_comp_mulLeft_pair`): the two factors of a
mode multiply to one. This is the hypothesis on the modes of
`gaussianPartialIntegral_map_prodMap_of_pair_eq`. The factors may depend on the bar: a sign of
the mode (`c_t² = 1`), the opposite phases of the two generators of a mode, and the case without
factors, `diagonalGaussianMoment_extendByZero_pair`, are instances.

Searched (pin `d13f23b7`, Mathlib master of 2026-11-11 and the open pull requests): Mathlib has
`Function.ExtendByZero.linearMap` and no Berezin or Grassmann Gaussian integral.
-/

@[expose] public section

open Finset Module Matrix

namespace ExteriorAlgebra

variable {κ κ' : Type*} [Fintype κ] [LinearOrder κ] [Fintype κ'] [LinearOrder κ']

/-- **The ordered pair expectation of the normalized Gaussian**: for two generators `u`, `v`,
`⟨u v⟩_ν = ∑_t ν_t⁻¹ (u_{(t, 0)} v_{(t, 1)} - u_{(t, 1)} v_{(t, 0)})`
(`prod_inv_mul_gaussianMoment_diagonal_pair`). -/
theorem diagonalGaussianMoment_ι_mul_ι (ν : κ → ℂˣ) (u v : κ ×ₗ Fin 2 → ℂ) :
    diagonalGaussianMoment ν (ι ℂ u * ι ℂ v) =
      ∑ t, (((ν t)⁻¹ : ℂˣ) : ℂ) *
        (u (toLex (t, 0)) * v (toLex (t, 1)) - u (toLex (t, 1)) * v (toLex (t, 0))) := by
  simpa only [diagonalGaussianMoment_apply, gaussianMoment, List.map_cons, List.map_nil,
    List.prod_cons, List.prod_nil, mul_one] using
      prod_inv_mul_gaussianMoment_diagonal_pair ν u v

/-- **A weighted mode injection preserving the weights preserves every ordered Gaussian
pairing**: for `g` injective with `ν' (g t) = ν t` and factors `c` of the generators with
`c_{(t, 0)} c_{(t, 1)} = 1` at every mode `t`, the map `e_{(t, b)} ↦ c_{(t, b)} e_{(g t, b)}` of
the generators carries the pairing of `ν` to that of `ν'`
(`diagonalGaussianMoment_extendByZero_pair` after the multiplication by the factors, which
changes no pairing because the pairing is bilinear in the two generators of a mode). -/
theorem diagonalGaussianMoment_extendByZero_comp_mulLeft_pair {g : κ → κ'}
    (hg : Function.Injective g) (ν : κ → ℂˣ) (ν' : κ' → ℂˣ) (hν : ∀ t, ν' (g t) = ν t)
    {c : κ ×ₗ Fin 2 → ℂ} (hc : ∀ t, c (toLex (t, 0)) * c (toLex (t, 1)) = 1)
    (u v : κ ×ₗ Fin 2 → ℂ) :
    diagonalGaussianMoment ν'
        (ι ℂ ((Function.ExtendByZero.linearMap ℂ ℂ (lexMap g) ∘ₗ LinearMap.mulLeft ℂ c) u) *
          ι ℂ ((Function.ExtendByZero.linearMap ℂ ℂ (lexMap g) ∘ₗ LinearMap.mulLeft ℂ c) v)) =
      diagonalGaussianMoment ν (ι ℂ u * ι ℂ v) := by
  rw [LinearMap.comp_apply, LinearMap.comp_apply,
    diagonalGaussianMoment_extendByZero_pair hg ν ν' hν, diagonalGaussianMoment_ι_mul_ι,
    diagonalGaussianMoment_ι_mul_ι]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  simp only [LinearMap.mulLeft_apply, Pi.mul_apply]
  linear_combination (((ν t)⁻¹ : ℂˣ) : ℂ) *
    (u (toLex (t, 0)) * v (toLex (t, 1)) - u (toLex (t, 1)) * v (toLex (t, 0))) * hc t

end ExteriorAlgebra
