/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.Abelian.LandauCoercive

/-!
# The Landau form is coercive on the constraint kernel at `U = 1`

On the fluctuations with vanishing block average, `Q x = 0`, the averaging term of the Landau
form drops out (`Matrix.dotProduct_landauFormOf_mulVec_of_mulVec_eq_zero`), so the gauge-fixed
quadratic form `∂*∂ + ∂ R ∂*` of the flat field is coercive there with the constant of
T. Bałaban, CMP 95 (1984), 17, (1.90):

* `exists_pos_mul_le_landauFormOf_of_mulVec_eq_zero`: for the `k`-step straight-line average and
  block mean of side `L` on `(ℤ/L^k N)^ι`, there is `γ > 0`, depending on `d`, `L` and `k` but not
  on `N`, with `γ ‖x‖² ≤ ⟨x, (∂*∂ + ∂ R ∂*) x⟩` whenever `Q_k x = 0`
  (from `landauCoercivityConst_mul_le_landauFormOf_iter`, `γ = c_Landau L^{-2k}`).

This is the form of the coercivity (6.11) of the fluctuation precision in RS10 §6.3 at the flat
background `W = 1`, with `∂*∂` the curl form and `∂ R ∂*` the Landau gauge fixing; that the
physical `Δ_{j,1}` is this form is not proved here. The backgrounds `W ≠ 1` need the physical
operator `Δ_{j,W}` and the transported estimate (6.12), and are not in this file; the step
`(6.12) ⇒ (6.11)` is `mul_norm_sq_le_of_abs_comp_sub_le`.
-/

@[expose] public section

open Matrix

namespace Matrix

variable {σ β ζ π κ : Type*} [Fintype σ] [Fintype β] [Fintype ζ] [Fintype π] [Fintype κ]

omit [Fintype ζ] in
/-- **On the constraint kernel the averaging term of the Landau form vanishes**:
`⟨x, 𝒜_a x⟩ = ⟨x, 𝒜_0 x⟩` if `Q x = 0`. -/
theorem dotProduct_landauFormOf_mulVec_of_mulVec_eq_zero (D : Matrix π β ℝ) (G : Matrix β σ ℝ)
    (Q : Matrix κ β ℝ) (Q' : Matrix ζ σ ℝ) (a : ℝ) {x : β → ℝ} (hx : Q *ᵥ x = 0) :
    x ⬝ᵥ (landauFormOf D G Q Q' a *ᵥ x) = x ⬝ᵥ (landauFormOf D G Q Q' 0 *ᵥ x) := by
  simp only [landauFormOf, add_mulVec, dotProduct_add, smul_mulVec, dotProduct_smul, zero_smul,
    add_zero]
  rw [LatticeGauge.Abelian.dotProduct_transpose_mul_mulVec Q x, hx, dotProduct_zero, smul_zero,
    add_zero]

/-- The vector Laplacian form `∂*∂ + ∂∂*` is non-negative. -/
theorem dotProduct_laplacianFormOf_zero_mulVec_nonneg (D : Matrix π β ℝ) (G : Matrix β σ ℝ)
    (Q : Matrix κ β ℝ) (x : β → ℝ) : 0 ≤ x ⬝ᵥ (laplacianFormOf D G Q 0 *ᵥ x) := by
  have h1 := LatticeGauge.Abelian.dotProduct_transpose_mul_mulVec D x
  have h2 := LatticeGauge.Abelian.dotProduct_transpose_mul_mulVec Gᵀ x
  rw [transpose_transpose] at h2
  simp only [laplacianFormOf, zero_smul, add_zero, add_mulVec, dotProduct_add, h1, h2]
  exact add_nonneg (dotProduct_self_star_nonneg _) (dotProduct_self_star_nonneg _)

end Matrix

namespace LatticeGauge.Abelian

variable {ι : Type*} [Fintype ι] [LinearOrder ι]

/-- **The Landau form is coercive on the constraint kernel** (T. Bałaban, CMP 95 (1984), 17,
(1.90); the form of RS10 (6.11) at `W = 1`, with `∂*∂` the curl form): for the `k`-step
straight-line average `Q_k` and block mean of side `L` on `(ℤ/L^k N)^ι`, there is `γ > 0`
independent of `N` with `γ ‖x‖² ≤ ⟨x, (∂*∂ + ∂ R ∂*) x⟩` whenever `Q_k x = 0`. -/
theorem exists_pos_mul_le_landauFormOf_of_mulVec_eq_zero (L k : ℕ) [NeZero L] :
    ∃ γ : ℝ, 0 < γ ∧ ∀ (N : ℕ) [NeZero N]
      (x : LatticeLink (ι → ZMod (torusSize L N k)) ι → ℝ),
      LinearMap.toMatrix' (iterLineAverage (ι := ι) L N k) *ᵥ x = 0 →
      γ * (x ⬝ᵥ x) ≤
        x ⬝ᵥ (landauFormOf (curlMatrix ι (torusSize L N k))
          (LinearMap.toMatrix' (gradient (X := ι → ZMod (torusSize L N k)) (ι := ι)
            (Pi.single · 1)))
          (LinearMap.toMatrix' (iterLineAverage (ι := ι) L N k))
          (LinearMap.toMatrix' (iterSiteAverage (ι := ι) L N k)) 0 *ᵥ x) := by
  have hc := landauCoercivityConst_pos (ι := ι) (a := 1)
  have hℓ : (0 : ℝ) < (((L ^ k : ℕ) : ℝ)) ^ 2 := by
    have : (0 : ℝ) < ((L ^ k : ℕ) : ℝ) := by exact_mod_cast pow_pos (NeZero.pos L) k
    positivity
  refine ⟨landauCoercivityConst ι 1 * ((((L ^ k : ℕ) : ℝ)) ^ 2)⁻¹,
    mul_pos hc (inv_pos.2 hℓ), fun N _ x hx ↦ ?_⟩
  have h := landauCoercivityConst_mul_le_landauFormOf_iter (N := N) k one_pos x
  rw [dotProduct_landauFormOf_mulVec_of_mulVec_eq_zero _ _ _ _ _ hx] at h
  have hlap := dotProduct_laplacianFormOf_zero_mulVec_nonneg (curlMatrix ι (torusSize L N k))
    (LinearMap.toMatrix' (gradient (X := ι → ZMod (torusSize L N k)) (ι := ι) (Pi.single · 1)))
    (LinearMap.toMatrix' (iterLineAverage (ι := ι) L N k)) x
  have hxx : 0 ≤ x ⬝ᵥ x := dotProduct_self_star_nonneg x
  nlinarith [mul_nonneg hc.le hlap]

end LatticeGauge.Abelian
