/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.Ring

/-!
# The Kulkarni–Nomizu product of the identity with a matrix

`Matrix.deltaKulkarniNomizu H μ ν ρ σ`
`= δ_{νσ} H_{μρ} - δ_{νρ} H_{μσ} - δ_{μσ} H_{νρ} + δ_{μρ} H_{νσ}` for a square matrix `H` over
any additive group, the Kulkarni–Nomizu product `δ ⊙ H`. As a linear map of `H` it is
`SignedPerm.kulkarniNomizu`, the generator of every `Hom_W(𝖵_r, Sym² Λ²)`.

`Matrix.sum_sq_deltaKulkarniNomizu`: on `ℝ⁴`, summed over the planes `μ < ν`, `ρ < σ`, its squares
are `2 ∑ H² + (tr H)²`, for every `H` (no symmetry assumed).
-/

@[expose] public section

open Finset

namespace Matrix

variable {ι R : Type*} [DecidableEq ι]

/-- **The Kulkarni–Nomizu product of `δ` and `H`**:
`δ_{νσ} H_{μρ} - δ_{νρ} H_{μσ} - δ_{μσ} H_{νρ} + δ_{μρ} H_{νσ}`. -/
def deltaKulkarniNomizu [AddGroup R] (H : Matrix ι ι R) (μ ν ρ σ : ι) : R :=
  (if ν = σ then H μ ρ else 0) - (if ν = ρ then H μ σ else 0) -
    (if μ = σ then H ν ρ else 0) + (if μ = ρ then H ν σ else 0)

theorem deltaKulkarniNomizu_apply_eq_mul [Ring R] (H : Matrix ι ι R) (μ ν ρ σ : ι) :
    deltaKulkarniNomizu H μ ν ρ σ = H μ ρ * (if ν = σ then 1 else 0) -
      H μ σ * (if ν = ρ then 1 else 0) - H ν ρ * (if μ = σ then 1 else 0) +
        H ν σ * (if μ = ρ then 1 else 0) := by
  simp only [deltaKulkarniNomizu, mul_ite, mul_one, mul_zero]

theorem deltaKulkarniNomizu_add [AddCommGroup R] (H K : Matrix ι ι R) :
    deltaKulkarniNomizu (H + K) = deltaKulkarniNomizu H + deltaKulkarniNomizu K := by
  funext μ ν ρ σ
  simp only [deltaKulkarniNomizu, Matrix.add_apply, Pi.add_apply]
  split_ifs <;> abel

theorem deltaKulkarniNomizu_smul {S : Type*} [Monoid S] [AddGroup R] [DistribMulAction S R]
    (c : S) (H : Matrix ι ι R) :
    deltaKulkarniNomizu (c • H) = c • deltaKulkarniNomizu H := by
  funext μ ν ρ σ
  simp only [deltaKulkarniNomizu, Matrix.smul_apply, Pi.smul_apply]
  split_ifs <;> simp [smul_sub, smul_add]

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
