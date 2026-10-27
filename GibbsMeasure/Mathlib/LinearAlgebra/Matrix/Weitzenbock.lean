/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.Matrix.Coercive

/-!
# The Weitzenböck identity for a family of operators

For a family of square matrices `∇ : ι → Matrix m m 𝕜` (the covariant differences of a lattice in
the directions `ι`, say) and a family of vectors `A : ι → m → 𝕜` (the components of a `1`-form),
the curl `(d A)_{μν} = ∇_μ A_ν - ∇_ν A_μ` and the divergence `∇⋆ A = ∑_μ ∇_μᴴ A_μ` satisfy

  `½ ∑_{μ,ν} ‖∇_μ A_ν - ∇_ν A_μ‖² + ‖∑_μ ∇_μᴴ A_μ‖²
      = ∑_{μ,ν} ‖∇_ν A_μ‖² + Re ∑_{μ,ν} ⟨A_ν, [∇_ν, ∇_μᴴ] A_μ⟩`

(`Matrix.weitzenbock`): the Maxwell form plus the gauge-fixing form is the componentwise Dirichlet
form up to the commutators `[∇_ν, ∇_μᴴ]`. In operator form (`Matrix.weitzenbock_mulVec`),

  `∑_μ ∇_μᴴ (∇_μ A_ν - ∇_ν A_μ) + ∇_ν ∑_μ ∇_μᴴ A_μ
      = (∑_μ ∇_μᴴ ∇_μ) A_ν + ∑_μ [∇_ν, ∇_μᴴ] A_μ`:

`½ dᴴ d + d dᴴ` acts on each component as the Laplacian `∑_μ ∇_μᴴ ∇_μ`, up to the commutators.

For the covariant differences `∇_ν = S_ν - 1` of a lattice gauge field (`S_ν` the transported
shifts) the commutators are `[S_ν, S_μᴴ]`, which vanish for a flat field and are the plaquette
defects `U(∂p) - 1` in general: the lattice form of the Weitzenböck formula
`d⋆d + d d⋆ = ∇⋆∇ + F` on `1`-forms.

Intended home: `Mathlib/LinearAlgebra/Matrix/`.

## Searches

Mathlib `d13f23b7`: no Weitzenböck or Bochner identity for matrices or for families of operators
(searched `Weitzenbock`, `Bochner`, `curl`, `commutator` in `Mathlib/LinearAlgebra/Matrix` and
`Mathlib/Analysis/InnerProductSpace`).
-/

@[expose] public section

open Finset RCLike

namespace Matrix

variable {m ι 𝕜 : Type*} [Fintype m] [Fintype ι] [RCLike 𝕜]

/-- `Re ⟨a - b, a - b⟩ = Re ⟨a, a⟩ + Re ⟨b, b⟩ - 2 Re ⟨a, b⟩`. -/
theorem re_star_sub_dotProduct_sub (a b : m → 𝕜) :
    re (star (a - b) ⬝ᵥ (a - b)) =
      re (star a ⬝ᵥ a) + re (star b ⬝ᵥ b) - 2 * re (star a ⬝ᵥ b) := by
  have hba : re (star b ⬝ᵥ a) = re (star a ⬝ᵥ b) := by
    have : star b ⬝ᵥ a = starRingEnd 𝕜 (star a ⬝ᵥ b) := by
      simp [dotProduct, map_sum, mul_comm]
    rw [this, RCLike.conj_re]
  rw [star_sub, sub_dotProduct, dotProduct_sub, dotProduct_sub, map_sub, map_sub, map_sub, hba]
  ring

/-- **The Weitzenböck identity for a family of operators**: for `∇ : ι → Matrix m m 𝕜` and
`A : ι → m → 𝕜`,
`½ ∑_{μ,ν} ‖∇_μ A_ν - ∇_ν A_μ‖² + ‖∑_μ ∇_μᴴ A_μ‖²
  = ∑_{μ,ν} ‖∇_ν A_μ‖² + Re ∑_{μ,ν} ⟨A_ν, (∇_ν ∇_μᴴ - ∇_μᴴ ∇_ν) A_μ⟩`. -/
theorem weitzenbock (N : ι → Matrix m m 𝕜) (A : ι → m → 𝕜) :
    (∑ μ, ∑ ν, re (star (N μ *ᵥ A ν - N ν *ᵥ A μ) ⬝ᵥ (N μ *ᵥ A ν - N ν *ᵥ A μ))) / 2 +
      re (star (∑ μ, (N μ)ᴴ *ᵥ A μ) ⬝ᵥ (∑ μ, (N μ)ᴴ *ᵥ A μ)) =
    ∑ μ, ∑ ν, re (star (N ν *ᵥ A μ) ⬝ᵥ (N ν *ᵥ A μ)) +
      re (∑ μ, ∑ ν, star (A ν) ⬝ᵥ ((N ν * (N μ)ᴴ - (N μ)ᴴ * N ν) *ᵥ A μ)) := by
  -- the curl
  have h1 : ∑ μ, ∑ ν, re (star (N μ *ᵥ A ν - N ν *ᵥ A μ) ⬝ᵥ (N μ *ᵥ A ν - N ν *ᵥ A μ)) =
      2 * ∑ μ, ∑ ν, re (star (N ν *ᵥ A μ) ⬝ᵥ (N ν *ᵥ A μ)) -
        2 * ∑ μ, ∑ ν, re (star (A ν) ⬝ᵥ (((N μ)ᴴ * N ν) *ᵥ A μ)) := by
    simp only [re_star_sub_dotProduct_sub, sum_sub_distrib, sum_add_distrib, ← mul_sum]
    have hswap : ∑ μ, ∑ ν, re (star (N μ *ᵥ A ν) ⬝ᵥ (N μ *ᵥ A ν)) =
        ∑ μ, ∑ ν, re (star (N ν *ᵥ A μ) ⬝ᵥ (N ν *ᵥ A μ)) := sum_comm
    have hcross : ∀ μ ν, star (N μ *ᵥ A ν) ⬝ᵥ (N ν *ᵥ A μ) =
        star (A ν) ⬝ᵥ (((N μ)ᴴ * N ν) *ᵥ A μ) := fun μ ν ↦ by
      rw [← mulVec_mulVec, star_dotProduct_conjTranspose_mulVec]
    simp only [hcross, hswap]
    ring
  -- the divergence
  have h2 : star (∑ μ, (N μ)ᴴ *ᵥ A μ) ⬝ᵥ (∑ μ, (N μ)ᴴ *ᵥ A μ) =
      ∑ μ, ∑ ν, star (A ν) ⬝ᵥ ((N ν * (N μ)ᴴ) *ᵥ A μ) := by
    rw [star_sum, sum_dotProduct]
    simp only [dotProduct_sum]
    rw [sum_comm]
    refine sum_congr rfl fun μ _ ↦ sum_congr rfl fun ν _ ↦ ?_
    rw [← star_dotProduct_conjTranspose_mulVec, conjTranspose_conjTranspose, mulVec_mulVec]
  rw [h1, h2]
  simp only [sub_mulVec, dotProduct_sub, sum_sub_distrib, map_sub, map_sum]
  ring

/-- **The Weitzenböck identity in operator form**: for `∇ : ι → Matrix m m 𝕜` and
`A : ι → m → 𝕜`, `∑_μ ∇_μᴴ (∇_μ A_ν - ∇_ν A_μ) + ∇_ν ∑_μ ∇_μᴴ A_μ
  = (∑_μ ∇_μᴴ ∇_μ) A_ν + ∑_μ (∇_ν ∇_μᴴ - ∇_μᴴ ∇_ν) A_μ`. -/
theorem weitzenbock_mulVec (N : ι → Matrix m m 𝕜) (A : ι → m → 𝕜) (ν : ι) :
    ∑ μ, (N μ)ᴴ *ᵥ (N μ *ᵥ A ν - N ν *ᵥ A μ) + N ν *ᵥ ∑ μ, (N μ)ᴴ *ᵥ A μ =
      (∑ μ, (N μ)ᴴ * N μ) *ᵥ A ν + ∑ μ, (N ν * (N μ)ᴴ - (N μ)ᴴ * N ν) *ᵥ A μ := by
  simp only [mulVec_sub, mulVec_sum, sum_mulVec, sub_mulVec, mulVec_mulVec, sum_sub_distrib]
  abel

end Matrix
