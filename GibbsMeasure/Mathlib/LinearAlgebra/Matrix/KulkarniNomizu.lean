/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Ring

/-!
# The Kulkarni–Nomizu product of the identity with a matrix on `ℝ⁴`

`Matrix.deltaKulkarniNomizu H μ ν ρ σ`
`= δ_{νσ} H_{μρ} - δ_{νρ} H_{μσ} - δ_{μσ} H_{νρ} + δ_{μρ} H_{νσ}`, and
`Matrix.sum_sq_deltaKulkarniNomizu`: summed over the planes `μ < ν`, `ρ < σ`, its squares are
`2 ∑ H² + (tr H)²`, for every `H` (no symmetry assumed).
-/

@[expose] public section

open Finset

namespace Matrix

/-- **The Kulkarni–Nomizu product of `δ` and `H`**:
`δ_{νσ} H_{μρ} - δ_{νρ} H_{μσ} - δ_{μσ} H_{νρ} + δ_{μρ} H_{νσ}`. -/
def deltaKulkarniNomizu (H : Fin 4 → Fin 4 → ℝ) (μ ν ρ σ : Fin 4) : ℝ :=
  (if ν = σ then H μ ρ else 0) - (if ν = ρ then H μ σ else 0) -
    (if μ = σ then H ν ρ else 0) + (if μ = ρ then H ν σ else 0)

/-- **The squared norm of `δ ⊙ H` over the planes**: for any `H` on `ℝ⁴`,
`∑_{μ<ν, ρ<σ} (δ ⊙ H)² = 2 ∑_{μ,ρ} H_{μρ}² + (∑_μ H_{μμ})²`. -/
theorem sum_sq_deltaKulkarniNomizu (H : Fin 4 → Fin 4 → ℝ) :
    ∑ p ∈ univ.filter (fun p : Fin 4 × Fin 4 ↦ p.1 < p.2),
      ∑ q ∈ univ.filter (fun q : Fin 4 × Fin 4 ↦ q.1 < q.2),
        deltaKulkarniNomizu H p.1 p.2 q.1 q.2 ^ 2 =
      2 * ∑ μ, ∑ ρ, H μ ρ ^ 2 + (∑ μ, H μ μ) ^ 2 := by
  simp only [Finset.sum_filter, Fintype.sum_prod_type, Fin.sum_univ_four, deltaKulkarniNomizu]
  simp
  ring

end Matrix
