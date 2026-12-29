/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.Matrix.Coercive

/-!
# Second differences and the square of a Laplacian

For a finite family `D_ν` of square matrices over `𝕜` (`RCLike`) and its Laplacian
`Δ = ∑_ν D_νᴴ D_ν`, the second differences of a vector are controlled by `Δ` and the commutators
`[Δ, D_ν]` (a discrete Bochner identity):

* `Matrix.sum_star_mulVec_dotProduct_mulVec_eq`: `∑_ν ⟨D_ν v, D_ν w⟩ = ⟨v, Δ w⟩`;
* `Matrix.sum_sum_norm_mulVec_mulVec_sq_eq`:
  `∑_{μ ν} ‖D_μ D_ν u‖² = ‖Δ u‖² + Re ∑_ν ⟨D_ν u, (Δ D_ν - D_ν Δ) u⟩`;
* `Matrix.sum_sum_star_mulVec_mulVec_dotProduct_mulVec_eq`: the weighted identity
  `∑_{μ ν} ⟨D_μ D_ν u, W D_μ D_ν u⟩ = ⟨Δ u, W Δ u⟩ + ∑_ν ⟨D_ν u, [W, D_ν] Δ u⟩ +
  ∑_ν ⟨D_ν u, W [Δ, D_ν] u⟩ + ∑_{ν μ} ⟨D_ν u, [D_μᴴ, W] D_μ D_ν u⟩` for any matrix `W`; the weight
  meets `u` only through commutators with one difference, so a Lipschitz weight `W = e^{2a}` costs
  first differences of `a` times `D u` and no second difference of `a`.

For commuting differences (`D_ν` the lattice differences, `D_νᴴ` commuting with `D_μ`) the
commutator term vanishes and `∑_{μ ν} ‖∂_μ ∂_ν u‖² = ‖Δ u‖²`; for covariant differences in a
background the commutators are curvature terms. This is the algebraic step of the `L²` bound of the
second derivatives of a Green function from its Laplacian (T. Bałaban, CMP 99 (1985), 389, (3.46),
entries 4 and 6, p. 398).
-/

@[expose] public section

open Finset RCLike

namespace Matrix

variable {n I 𝕜 : Type*} [Fintype n] [Fintype I] [RCLike 𝕜]

/-- **The form of a sum of `D_νᴴ D_ν`**: `∑_ν ⟨D_ν v, D_ν w⟩ = ⟨v, (∑_ν D_νᴴ D_ν) w⟩`. -/
theorem sum_star_mulVec_dotProduct_mulVec_eq (D : I → Matrix n n 𝕜) (v w : n → 𝕜) :
    ∑ ν, star (D ν *ᵥ v) ⬝ᵥ (D ν *ᵥ w) = star v ⬝ᵥ ((∑ ν, (D ν)ᴴ * D ν) *ᵥ w) := by
  rw [sum_mulVec, dotProduct_sum]
  refine sum_congr rfl fun ν _ ↦ ?_
  rw [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec]

/-- **The discrete Bochner identity**: for a finite family `D_ν` of square matrices and
`Δ = ∑_ν D_νᴴ D_ν`, `∑_{μ ν} ‖D_μ D_ν u‖² = ‖Δ u‖² + Re ∑_ν ⟨D_ν u, (Δ D_ν - D_ν Δ) u⟩`. Proof:
`∑_μ ‖D_μ w‖² = Re ⟨w, Δ w⟩` at `w = D_ν u`, `Δ D_ν u = D_ν Δ u + [Δ, D_ν] u`, and
`∑_ν ⟨D_ν u, D_ν Δ u⟩ = ⟨u, Δ² u⟩ = ‖Δ u‖²` (`Δ` is Hermitian). -/
theorem sum_sum_norm_mulVec_mulVec_sq_eq (D : I → Matrix n n 𝕜) (u : n → 𝕜) :
    ∑ μ, ∑ ν, ∑ a, ‖(D μ *ᵥ (D ν *ᵥ u)) a‖ ^ 2 =
      ∑ a, ‖((∑ μ, (D μ)ᴴ * D μ) *ᵥ u) a‖ ^ 2 +
        re (∑ ν, star (D ν *ᵥ u) ⬝ᵥ
          (((∑ μ, (D μ)ᴴ * D μ) * D ν - D ν * ∑ μ, (D μ)ᴴ * D μ) *ᵥ u)) := by
  classical
  set Δ := ∑ μ, (D μ)ᴴ * D μ with hΔ
  have hH : Δᴴ = Δ := by
    rw [hΔ, conjTranspose_sum]
    refine sum_congr rfl fun μ _ ↦ ?_
    rw [conjTranspose_mul, conjTranspose_conjTranspose]
  have hsplit (ν : I) : Δ *ᵥ (D ν *ᵥ u) =
      D ν *ᵥ (Δ *ᵥ u) + (Δ * D ν - D ν * Δ) *ᵥ u := by
    rw [sub_mulVec, ← mulVec_mulVec, ← mulVec_mulVec]
    abel
  have hΔΔ : star u ⬝ᵥ (Δ *ᵥ (Δ *ᵥ u)) = star (Δ *ᵥ u) ⬝ᵥ (Δ *ᵥ u) := by
    rw [star_mulVec, hH, ← dotProduct_mulVec]
  calc ∑ μ, ∑ ν, ∑ a, ‖(D μ *ᵥ (D ν *ᵥ u)) a‖ ^ 2
      = ∑ ν, re (∑ μ, star (D μ *ᵥ (D ν *ᵥ u)) ⬝ᵥ (D μ *ᵥ (D ν *ᵥ u))) := by
        rw [sum_comm]
        refine sum_congr rfl fun ν _ ↦ ?_
        rw [map_sum]
        exact sum_congr rfl fun μ _ ↦ (re_star_dotProduct_self _).symm
    _ = ∑ ν, re (star (D ν *ᵥ u) ⬝ᵥ (D ν *ᵥ (Δ *ᵥ u))) +
          re (∑ ν, star (D ν *ᵥ u) ⬝ᵥ ((Δ * D ν - D ν * Δ) *ᵥ u)) := by
        rw [map_sum, ← sum_add_distrib]
        refine sum_congr rfl fun ν _ ↦ ?_
        rw [sum_star_mulVec_dotProduct_mulVec_eq, ← hΔ, hsplit, dotProduct_add, map_add]
    _ = ∑ a, ‖(Δ *ᵥ u) a‖ ^ 2 +
          re (∑ ν, star (D ν *ᵥ u) ⬝ᵥ ((Δ * D ν - D ν * Δ) *ᵥ u)) := by
        rw [← map_sum, sum_star_mulVec_dotProduct_mulVec_eq, ← hΔ, hΔΔ, re_star_dotProduct_self]

/-- **The weighted discrete Bochner identity**: for a finite family `D_ν` of square matrices,
`Δ = ∑_ν D_νᴴ D_ν` and any matrix `W`,
`∑_{μ ν} ⟨D_μ D_ν u, W D_μ D_ν u⟩ = ⟨Δ u, W Δ u⟩ + ∑_ν ⟨D_ν u, (W D_ν - D_ν W) Δ u⟩ +
∑_ν ⟨D_ν u, W (Δ D_ν - D_ν Δ) u⟩ + ∑_{ν μ} ⟨D_ν u, (D_μᴴ W - W D_μᴴ) D_μ D_ν u⟩`. The weight
enters only through the commutators `[W, D_ν]`, `[D_μᴴ, W]`, never next to an undifferentiated
`u`: for a weight `W = e^{2a}` that is merely Lipschitz the error terms carry first differences of
the weight times `D u`, and no second difference of the weight. At `W = 1` this is
`Matrix.sum_sum_norm_mulVec_mulVec_sq_eq`. Proof: `∑_μ D_μᴴ W D_μ = W Δ + ∑_μ [D_μᴴ, W] D_μ` at
`D_ν u`, `W Δ D_ν = D_ν W Δ + [W, D_ν] Δ + W [Δ, D_ν]`, and `∑_ν ⟨D_ν u, D_ν z⟩ = ⟨Δ u, z⟩`. -/
theorem sum_sum_star_mulVec_mulVec_dotProduct_mulVec_eq (D : I → Matrix n n 𝕜)
    (W : Matrix n n 𝕜) (u : n → 𝕜) :
    ∑ μ, ∑ ν, star (D μ *ᵥ (D ν *ᵥ u)) ⬝ᵥ (W *ᵥ (D μ *ᵥ (D ν *ᵥ u))) =
      star ((∑ μ, (D μ)ᴴ * D μ) *ᵥ u) ⬝ᵥ (W *ᵥ ((∑ μ, (D μ)ᴴ * D μ) *ᵥ u)) +
        ∑ ν, star (D ν *ᵥ u) ⬝ᵥ ((W * D ν - D ν * W) *ᵥ ((∑ μ, (D μ)ᴴ * D μ) *ᵥ u)) +
        ∑ ν, star (D ν *ᵥ u) ⬝ᵥ (W *ᵥ (((∑ μ, (D μ)ᴴ * D μ) * D ν -
          D ν * ∑ μ, (D μ)ᴴ * D μ) *ᵥ u)) +
        ∑ ν, ∑ μ, star (D ν *ᵥ u) ⬝ᵥ (((D μ)ᴴ * W - W * (D μ)ᴴ) *ᵥ (D μ *ᵥ (D ν *ᵥ u))) := by
  classical
  set Δ := ∑ μ, (D μ)ᴴ * D μ with hΔ
  have hH : Δᴴ = Δ := by
    rw [hΔ, conjTranspose_sum]
    refine sum_congr rfl fun μ _ ↦ ?_
    rw [conjTranspose_mul, conjTranspose_conjTranspose]
  have hA (x : n → 𝕜) : ∑ μ, star (D μ *ᵥ x) ⬝ᵥ (W *ᵥ (D μ *ᵥ x)) =
      star x ⬝ᵥ (W *ᵥ (Δ *ᵥ x)) +
        ∑ μ, star x ⬝ᵥ (((D μ)ᴴ * W - W * (D μ)ᴴ) *ᵥ (D μ *ᵥ x)) := by
    rw [hΔ, sum_mulVec, mulVec_sum, dotProduct_sum, ← sum_add_distrib]
    refine sum_congr rfl fun μ _ ↦ ?_
    rw [star_mulVec, ← dotProduct_mulVec, ← dotProduct_add]
    congr 1
    simp only [sub_mulVec, ← mulVec_mulVec]
    abel
  have hB (ν : I) : star (D ν *ᵥ u) ⬝ᵥ (W *ᵥ (Δ *ᵥ (D ν *ᵥ u))) =
      star (D ν *ᵥ u) ⬝ᵥ (D ν *ᵥ (W *ᵥ (Δ *ᵥ u))) +
        star (D ν *ᵥ u) ⬝ᵥ ((W * D ν - D ν * W) *ᵥ (Δ *ᵥ u)) +
        star (D ν *ᵥ u) ⬝ᵥ (W *ᵥ ((Δ * D ν - D ν * Δ) *ᵥ u)) := by
    rw [← dotProduct_add, ← dotProduct_add]
    congr 1
    simp only [sub_mulVec, ← mulVec_mulVec, mulVec_sub]
    abel
  have hC : ∑ ν, star (D ν *ᵥ u) ⬝ᵥ (D ν *ᵥ (W *ᵥ (Δ *ᵥ u))) =
      star (Δ *ᵥ u) ⬝ᵥ (W *ᵥ (Δ *ᵥ u)) := by
    rw [sum_star_mulVec_dotProduct_mulVec_eq, ← hΔ, dotProduct_mulVec, star_mulVec, hH]
  calc ∑ μ, ∑ ν, star (D μ *ᵥ (D ν *ᵥ u)) ⬝ᵥ (W *ᵥ (D μ *ᵥ (D ν *ᵥ u)))
      = ∑ ν, (star (D ν *ᵥ u) ⬝ᵥ (W *ᵥ (Δ *ᵥ (D ν *ᵥ u))) +
          ∑ μ, star (D ν *ᵥ u) ⬝ᵥ (((D μ)ᴴ * W - W * (D μ)ᴴ) *ᵥ (D μ *ᵥ (D ν *ᵥ u)))) := by
        rw [sum_comm]
        exact sum_congr rfl fun ν _ ↦ hA _
    _ = ∑ ν, star (D ν *ᵥ u) ⬝ᵥ (D ν *ᵥ (W *ᵥ (Δ *ᵥ u))) +
          ∑ ν, star (D ν *ᵥ u) ⬝ᵥ ((W * D ν - D ν * W) *ᵥ (Δ *ᵥ u)) +
          ∑ ν, star (D ν *ᵥ u) ⬝ᵥ (W *ᵥ ((Δ * D ν - D ν * Δ) *ᵥ u)) +
          ∑ ν, ∑ μ, star (D ν *ᵥ u) ⬝ᵥ (((D μ)ᴴ * W - W * (D μ)ᴴ) *ᵥ
            (D μ *ᵥ (D ν *ᵥ u))) := by
        simp only [hB, sum_add_distrib]
    _ = _ := by rw [hC]

end Matrix

/-- info:
'Matrix.sum_star_mulVec_dotProduct_mulVec_eq'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Matrix.sum_star_mulVec_dotProduct_mulVec_eq

/-- info:
'Matrix.sum_sum_norm_mulVec_mulVec_sq_eq'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Matrix.sum_sum_norm_mulVec_mulVec_sq_eq

/-- info:
'Matrix.sum_sum_star_mulVec_mulVec_dotProduct_mulVec_eq'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Matrix.sum_sum_star_mulVec_mulVec_dotProduct_mulVec_eq
