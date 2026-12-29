/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.SliceInsertionKernel

/-!
# One regularized kernel family for local Weyl operators

A finite family of local Weyl elements has one simultaneous Gaussian presentation.
Its regularized kernels are measurable, even and gauge covariant, with a common
strict Gaussian decay rate. The choice precedes any restriction to a time slab.
-/

@[expose] public section

noncomputable section

open Matrix MeasureTheory CubicalCell CubicalCochain Complex BoundedContinuousFunction
  ExteriorAlgebra AffineSignedPerm

namespace AbelianGauge

/-- Choose the original Gaussian presentations once for the entire local Weyl family.
The same kernels can then be restricted to any active subfamily, including an empty one. -/
theorem exists_regularizedKernels_localWeylFamily
    {α spin : Type*} [Finite α] [Fintype spin]
    {J S : α → Type*} [∀ a, Fintype (J a)] [∀ a, Fintype (S a)] [∀ a, DecidableEq (S a)]
    [∀ a, LinearOrder (J a × Fin 2 × spin)] {n : ℕ} {q : ℝ} (hq : q ≠ 0)
    (yJ : ∀ a, J a → Fin n → ℤ) (L : ∀ a, S a → (Fin n → ℤ) × Fin n)
    (t : α → ℝ) (ht : ∀ a, 0 < t a)
    (x : ∀ a, Lp (EuclideanSpace ℂ (Finset (J a × Fin 2 × spin))) 2
        (volume : Measure (EuclideanSpace ℝ (S a))) →L[ℂ]
      Lp (EuclideanSpace ℂ (Finset (J a × Fin 2 × spin))) 2
        (volume : Measure (EuclideanSpace ℝ (S a))))
    (hx : ∀ a, x a ∈ localWeylAlgebra 0 q
      (fun v : J a × Fin 2 × spin ↦ vertexEquiv (yJ a v.1)) modeCharge
      (fun σ ↦ linkEquiv (L a σ))) :
    ∃ kr : ∀ a, (S a → ℝ) → (S a → ℝ) →
        Matrix (Finset (J a × Fin 2 × spin)) (Finset (J a × Fin 2 × spin)) ℂ,
    (∃ (count : α → ℕ) (δ : ∀ a, Fin (count a) → EuclideanSpace ℝ (S a))
      (Q : ∀ a, Fin (count a) → Matrix (S a) (S a) ℝ)
      (lam : ∀ a, Fin (count a) → S a → ℂ) (c : ∀ a, Fin (count a) → ℂ)
      (M : ∀ a, Fin (count a) →
        Matrix (Finset (J a × Fin 2 × spin)) (Finset (J a × Fin 2 × spin)) ℂ)
      (u : ∀ a, Fin (count a) → EuclideanSpace ℝ (S a) →ᵇ
        (EuclideanSpace ℂ (Finset (J a × Fin 2 × spin)) →L[ℂ]
          EuclideanSpace ℂ (Finset (J a × Fin 2 × spin)))),
      (∀ a z, (Q a z).PosSemidef) ∧
      (∀ a z, HasIntegerCharge 0 q (fun σ ↦ linkEquiv (L a σ)) (δ a z)) ∧
      (∀ a z, Matrix.toEuclideanCLM (𝕜 := ℂ) (M a z) ∈ gaugeGrading
        (fockGauge q (fun v : J a × Fin 2 × spin ↦ vertexEquiv (yJ a v.1)) modeCharge)
        (linkCoboundary 0 fun σ ↦ linkEquiv (L a σ)).toAddMonoidHom (δ a z)) ∧
      (∀ a z ξ, u a z ξ = (c a z * EuclideanSpace.scaledGaussian (Q a z) (lam a z) ξ) •
        Matrix.toEuclideanCLM (𝕜 := ℂ) (M a z)) ∧
      (∀ a, x a = ∑ z, Lp.weyl _ (δ a z) * Lp.fourierMultiplierStarAlgHom _ (u a z)) ∧
      ∀ a (v w : S a → ℝ), kr a v w = ∑ z,
      (Matrix.toEuclideanCLM (𝕜 := ℂ)).symm (Lp.regularizedKernel (t a) (Q a z)
        (lam a z) (c a z) (δ a z) (Matrix.toEuclideanCLM (𝕜 := ℂ) (M a z))
        (WithLp.toLp 2 v) (WithLp.toLp 2 w))) ∧
    ∃ (C : α → ℝ) (ε : ℝ), 0 < ε ∧
      (∀ a A' A i j, ‖kr a A' A i j‖ ≤
        C a * Real.exp (-(ε * ∑ σ, (A' σ - A σ) ^ 2))) ∧
      (∀ a i j, Measurable (Function.uncurry fun A' A ↦ kr a A' A i j)) ∧
      (∀ a A' A i j, kr a A' A i j ≠ 0 → Even (j.card + i.card)) ∧
      (∀ a A' A z, kr a (A' + linkGradient (L a) z) (A + linkGradient (L a) z) *
        fockWeight (modePhase q (siteEval (yJ a)) z) =
          fockWeight (modePhase q (siteEval (yJ a)) z) * kr a A' A) := by
  classical
  let : Fintype α := Fintype.ofFinite α
  let (a : α) : DecidableEq (J a × Fin 2 × spin) :=
    (inferInstance : LinearOrder (J a × Fin 2 × spin)).toDecidableEq
  choose count δ Q lam c M u hQ hδ hM hu heqx using fun a ↦
    exists_sum_weyl_mul_gaussian_hasIntegerCharge (hx a)
  let kr := fun a (v w : S a → ℝ) ↦ ∑ z,
    (Matrix.toEuclideanCLM (𝕜 := ℂ)).symm (Lp.regularizedKernel (t a) (Q a z)
      (lam a z) (c a z) (δ a z) (Matrix.toEuclideanCLM (𝕜 := ℂ) (M a z))
      (WithLp.toLp 2 v) (WithLp.toLp 2 w))
  refine ⟨kr, ⟨count, δ, Q, lam, c, M, u, hQ, hδ, hM, hu, heqx,
    fun _ _ _ ↦ rfl⟩, ?_⟩
  choose C ε hε hb using fun a ↦ Lp.exists_norm_sum_regularizedKernel_entry_le
    (ht a) (hQ a) (lam a) (c a) (δ a) (M a)
  let ε₀ := Finset.univ.inf' Finset.univ_nonempty
    (fun a : Option α ↦ a.elim 1 ε)
  have hε₀ : 0 < ε₀ := by
    rw [Finset.lt_inf'_iff]
    intro a _
    cases a with
    | none => exact zero_lt_one
    | some a => exact hε a
  have hkb (a : α) (v w : S a → ℝ) (i j) :
      ‖kr a v w i j‖ ≤ max (C a) 0 * Real.exp (-(ε₀ * ∑ σ, (v σ - w σ) ^ 2)) := by
    have hbound := hb a (WithLp.toLp 2 v) (WithLp.toLp 2 w) i j
    simp only [kr, Matrix.sum_apply]
    refine hbound.trans ?_
    refine mul_le_mul (le_max_left _ _) (Real.exp_le_exp.mpr ?_)
      (Real.exp_pos _).le (le_max_right _ _)
    exact neg_le_neg (mul_le_mul_of_nonneg_right
      (Finset.inf'_le (fun a : Option α ↦ a.elim 1 ε) (Finset.mem_univ (some a)))
      (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
  have hparity (a) (v w) (i j) (h : kr a v w i j ≠ 0) : Even (j.card + i.card) := by
    rw [Nat.add_comm]
    dsimp only [kr] at h
    exact sum_regularizedKernel_even (J := J a) (S := S a) (spin := spin) (n := n)
      (κ := Fin (count a)) (yJ := yJ a) (L := L a) (δ := δ a)
      (Υ := fun z ↦ Matrix.toEuclideanCLM (𝕜 := ℂ) (M a z)) hq (hM a) (t a) (Q a) (lam a) (c a)
      (WithLp.toLp 2 v) (WithLp.toLp 2 w) i j h
  have hkm (a : α) (i j) :
      Measurable (Function.uncurry fun v w ↦ kr a v w i j) := by
    have he := (Matrix.toEuclideanCLM (𝕜 := ℂ)
      (n := Finset (J a × Fin 2 × spin))).symm.toAlgEquiv.toLinearMap
        |>.continuous_of_finiteDimensional
    have hxy : Continuous fun p : (S a → ℝ) × (S a → ℝ) ↦
        (WithLp.toLp 2 p.1, WithLp.toLp 2 p.2) := by fun_prop
    simp only [kr, Matrix.sum_apply]
    exact Finset.measurable_sum _ fun z _ ↦
      ((continuous_apply j).comp ((continuous_apply i).comp
        (he.comp ((Lp.continuous_regularizedKernel (t a) (Q a z) (lam a z) (c a z) (δ a z)
          (Matrix.toEuclideanCLM (𝕜 := ℂ) (M a z))).comp hxy)))).measurable
  have hcov (a) (v w) (z) :
      kr a (v + linkGradient (L a) z) (w + linkGradient (L a) z) *
        fockWeight (modePhase q (siteEval (yJ a)) z) =
      fockWeight (modePhase q (siteEval (yJ a)) z) * kr a v w := by
    simp only [kr, Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ ↦
      regularizedKernel_linkGradient_mul_fockWeight_modePhase (hM a k)
        (t a) (Q a k) (lam a k) (c a k) (WithLp.toLp 2 v) (WithLp.toLp 2 w) z
  exact ⟨fun a ↦ max (C a) 0, ε₀, hε₀, hkb, hkm, hparity, hcov⟩

end AbelianGauge
