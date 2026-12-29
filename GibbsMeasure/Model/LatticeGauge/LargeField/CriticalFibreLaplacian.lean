/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.CriticalFibreMinimizer

/-!
# The covariant Laplacian of the critical fibre: joint witnesses

Re-exports `CriticalFibreSplitting` ((133)–(135) of T. Bałaban, CMP 102 (1985), 277, p. 298),
`CriticalFibreCoarseSum` and `CriticalFibreMinimizer` (the print's `H₀ B` and (136)), and gives
their joint witnesses at one curved background: the complex `2 × 2` matrices with `b`, `τ`
orthonormal for the real part of a positive trace, depth `K = k = 1`, every domain the whole torus
(the separation condition is vacuous), the background of
`towerLevelLineSum_rows_of_plaquette_witness`, whose plaquette in the plane `(μ₀, ν₀)` is not `1`
at any site.

## Main results

* `covariantLaplacian_hessian_landau_curved_witness`,
  `covariantLaplacian_add_constrainedMinimizer_curved_witness`,
  `normalized_constrainedMinimizer_of_sup_curved_witness`,
  `normalized_constrainedMinimizer_value_grad_of_sup_curved_witness`.
-/

@[expose] public section

open Finset Matrix

namespace LatticeGauge.Multiscale

/-! ### A joint witness at a curved background -/

section Witness

open scoped ComplexOrder Real Matrix.Norms.L2Operator MatrixOrder

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {κ : Type*} [Fintype κ] [DecidableEq κ]
  (b : Module.Basis κ ℝ (selfAdjoint (Matrix (Fin 2) (Fin 2) ℂ)))
  (τ : Matrix (Fin 2) (Fin 2) ℂ →ₚ[ℂ] ℂ) (htr : ∀ x y, τ (x * y) = τ (y * x))
  (hb : ∀ c c', Complex.reCLM.comp (ContinuousLinearMap.restrictScalars ℝ
    (PositiveContinuousLinearMap.ofClass τ : Matrix (Fin 2) (Fin 2) ℂ →L[ℂ] ℂ))
      ((b c : Matrix (Fin 2) (Fin 2) ℂ) * b c') = if c = c' then 1 else 0)

/-- The real part of the trace. -/
local notation "τᵣ" => Complex.reCLM.comp (ContinuousLinearMap.restrictScalars ℝ
  (PositiveContinuousLinearMap.ofClass τ : Matrix (Fin 2) (Fin 2) ℂ →L[ℂ] ℂ))

/-- The adjoint representation in the coordinates of `b`, at the real part of the trace. -/
local notation "𝒜" =>
  selfAdjoint.adjointColour b τᵣ (fun x y ↦ congrArg Complex.re (htr x y)) hb

/-- The hypotheses of `exists_norm_covariantLaplacian_le_of_hessian_landau_mulVec_eq` hold together
at the curved background (the theorem at `N = ν_* + 1`, `ϱ = ϱ_*`, `ε = ε_*`) for every field `v`,
with `B` the sum over the torus of the ratios of the three norms to their weights, and its
conclusion holds there.
Exercises: (i) premise satisfiability, jointly; `ε ≤ ε_*`, `λ ≤ λ₀` and `ν_* ≤ N` are met by
these choices and the separation is vacuous at depth `1`; (iii) the curvature and the plaquette
constant are stated in the same example. Not (ii): `B` is read off the field on the finite torus.
NOT shown: `Δ_U v ≠ 0` for some `v`, or a bound of `B` uniform in the volume. -/
theorem covariantLaplacian_hessian_landau_curved_witness {L : ℕ} [NeZero L] (hL : 2 ≤ L)
    {μ₀ ν₀ : ι} (hμν : μ₀ < ν₀) {a : ℝ} (ha : 0 < a) :
    ∃ C lam₀ : ℝ, 0 ≤ C ∧ 0 < lam₀ ∧ ∃ (N : ℕ)
      (Ω : ℕ → Finset (ι → ZMod (towerSize L (N + 1) 1)))
      (W : LatticeLink (ι → ZMod (towerSize L (N + 1) 1)) ι →
        unitary (Matrix (Fin 2) (Fin 2) ℂ)) (ε : ℝ), 0 < ε ∧
      (∀ x, plaquetteHolonomy (Pi.single · 1) W ⟨x, μ₀, ν₀, hμν⟩ ≠ 1) ∧
      IsMultiscaleGeometry L 1 Ω ∧
      (∀ p : LatticePlaquette (ι → ZMod (towerSize L (N + 1) 1)) ι,
        ‖((plaquetteHolonomy (Pi.single · 1) W p : unitary (Matrix (Fin 2) (Fin 2) ℂ)) :
          Matrix (Fin 2) (Fin 2) ℂ) - 1‖ ≤ ε / layerScale L 1 Ω p.site ^ 2) ∧
      ∀ lam : ℝ, 0 ≤ lam → lam ≤ lam₀ → ∀ (c₀ : ι → ZMod (towerSize L (N + 1) 1))
        (v F : ((ι → ZMod (towerSize L (N + 1) 1)) × ι) × κ → ℂ),
      (torusHessianMatrix b τᵣ W +
        (torusDiffMatrix (fun l ↦ 𝒜 (W l))).submatrix id
            (Subtype.val : {z : (ι → ZMod (towerSize L (N + 1) 1)) × κ //
              z.1 ∈ (univ : Finset (ι → ZMod (towerSize L (N + 1) 1)))} →
              (ι → ZMod (towerSize L (N + 1) 1)) × κ) *
          multiscaleLandauProjection univ L 1 Ω (fun l ↦ 𝒜 (W l))
            (cellKernelMatrix L 1 Ω
              (fun c z ↦ gaugeAverageKernel L (N + 1) 1 contourFamily 1 Ω W c z 𝒜)) a *
          ((torusDiffMatrix (fun l ↦ 𝒜 (W l))).submatrix id
            (Subtype.val : {z : (ι → ZMod (towerSize L (N + 1) 1)) × κ //
              z.1 ∈ (univ : Finset (ι → ZMod (towerSize L (N + 1) 1)))} →
              (ι → ZMod (towerSize L (N + 1) 1)) × κ))ᴴ) *ᵥ v = F →
      ∃ B : ℝ, 0 ≤ B ∧
      (∀ y : (ι → ZMod (towerSize L (N + 1) 1)) × ι, ‖euclideanField F y‖ ≤
        B * layerScale L 1 Ω y.1 ^ (-3 : ℤ) *
          Real.exp (-(lam * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod (towerSize L (N + 1) 1)))) (L : ℝ) 1 Ω y.1 c₀))) ∧
      (∀ y : (ι → ZMod (towerSize L (N + 1) 1)) × ι, ‖euclideanField v y‖ ≤
        B * layerScale L 1 Ω y.1 ^ (-1 : ℤ) *
          Real.exp (-(lam * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod (towerSize L (N + 1) 1)))) (L : ℝ) 1 Ω y.1 c₀))) ∧
      (∀ (y : ι → ZMod (towerSize L (N + 1) 1)) (ν μ : ι),
        ‖euclideanField (torusDiffMatrix (fun l ↦ 𝒜 (W l)) *ᵥ fun s ↦ v ((s.1, ν), s.2))
          (y, μ)‖ ≤ B * layerScale L 1 Ω y ^ (-2 : ℤ) *
            Real.exp (-(lam * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
              (Pi.single μ 1 : ι → ZMod (towerSize L (N + 1) 1)))) (L : ℝ) 1 Ω y c₀))) ∧
      ∀ (x : ι → ZMod (towerSize L (N + 1) 1)) (ν : ι),
        ‖euclideanField (((torusDiffMatrix (fun l ↦ 𝒜 (W l)))ᴴ *
            torusDiffMatrix (fun l ↦ 𝒜 (W l))) *ᵥ fun r ↦ v ((r.1, ν), r.2)) x‖ ≤
          C * B * layerScale L 1 Ω x ^ (-3 : ℤ) *
            Real.exp (-(lam * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
              (Pi.single μ 1 : ι → ZMod (towerSize L (N + 1) 1)))) (L : ℝ) 1 Ω x c₀)) := by
  have : Nonempty ι := ⟨μ₀⟩
  obtain ⟨C, lam₀, εs, ϱs, νs, hC, hlam₀, hεs, H⟩ :=
    exists_norm_covariantLaplacian_le_of_hessian_landau_mulVec_eq b τ htr hb
      (ι := ι) (κ := κ) hL ha
  obtain ⟨Ω, W, -, hgeom, hsep, -, -, hW, -, -, hcurv, -, -⟩ :=
    towerLevelLineSum_rows_of_plaquette_witness (κ := κ) (L := L) hμν νs hεs one_pos
  refine ⟨C, lam₀, hC, hlam₀, νs, Ω, W, εs, hεs, hcurv, hgeom, hW,
    fun lam hlam hlamle c₀ v F hEq ↦ ?_⟩
  have hw : ∀ (p : ℤ) (t : (ι → ZMod (towerSize L (νs + 1) 1)) × ι × ι),
      0 < layerScale L 1 Ω t.1 ^ p * Real.exp (-(lam * layerDist (SimpleGraph.addCayley
        (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod (towerSize L (νs + 1) 1))))
          (L : ℝ) 1 Ω t.1 c₀)) :=
    fun p t ↦ mul_pos (zpow_pos (layerScale_pos (NeZero.pos L) t.1) p) (Real.exp_pos _)
  have key : ∀ f w : (ι → ZMod (towerSize L (νs + 1) 1)) × ι × ι → ℝ, (∀ t, 0 ≤ f t) →
      (∀ t, 0 < w t) → ∃ B : ℝ, 0 ≤ B ∧ ∀ t, f t ≤ B * w t :=
    fun f w hf hw' ↦ ⟨∑ t, f t / w t, sum_nonneg fun t _ ↦ div_nonneg (hf t) (hw' t).le,
      fun t ↦ (div_le_iff₀ (hw' t)).1 (single_le_sum (f := fun t ↦ f t / w t)
        (fun t _ ↦ div_nonneg (hf t) (hw' t).le) (mem_univ t))⟩
  obtain ⟨B₁, hB₁, h₁⟩ := key (fun t ↦ ‖euclideanField F (t.1, t.2.1)‖) _
    (fun _ ↦ norm_nonneg _) (hw (-3))
  obtain ⟨B₂, hB₂, h₂⟩ := key (fun t ↦ ‖euclideanField v (t.1, t.2.1)‖) _
    (fun _ ↦ norm_nonneg _) (hw (-1))
  obtain ⟨B₃, hB₃, h₃⟩ := key (fun t ↦ ‖euclideanField (torusDiffMatrix (fun l ↦ 𝒜 (W l)) *ᵥ
    fun s ↦ v ((s.1, t.2.1), s.2)) (t.1, t.2.2)‖) _ (fun _ ↦ norm_nonneg _) (hw (-2))
  have hB : 0 ≤ B₁ + B₂ + B₃ := add_nonneg (add_nonneg hB₁ hB₂) hB₃
  have hle₁ : B₁ ≤ B₁ + B₂ + B₃ :=
    (le_add_of_nonneg_right hB₂).trans (le_add_of_nonneg_right hB₃)
  have hle₂ : B₂ ≤ B₁ + B₂ + B₃ :=
    (le_add_of_nonneg_left hB₁).trans (le_add_of_nonneg_right hB₃)
  have hle₃ : B₃ ≤ B₁ + B₂ + B₃ := le_add_of_nonneg_left (add_nonneg hB₁ hB₂)
  have p₁ := fun y : (ι → ZMod (towerSize L (νs + 1) 1)) × ι ↦
    ((h₁ (y.1, y.2, y.2)).trans (mul_le_mul_of_nonneg_right hle₁
      (hw (-3) (y.1, y.2, y.2)).le)).trans_eq (mul_assoc _ _ _).symm
  have p₂ := fun y : (ι → ZMod (towerSize L (νs + 1) 1)) × ι ↦
    ((h₂ (y.1, y.2, y.2)).trans (mul_le_mul_of_nonneg_right hle₂
      (hw (-1) (y.1, y.2, y.2)).le)).trans_eq (mul_assoc _ _ _).symm
  have p₃ := fun (y : ι → ZMod (towerSize L (νs + 1) 1)) (ν μ : ι) ↦
    ((h₃ (y, ν, μ)).trans (mul_le_mul_of_nonneg_right hle₃
      (hw (-2) (y, ν, μ)).le)).trans_eq (mul_assoc _ _ _).symm
  exact ⟨B₁ + B₂ + B₃, hB, p₁, p₂, p₃, fun x ν ↦ H (νs + 1) 1 1 Ω hgeom le_rfl (Nat.le_succ _)
    ϱs le_rfl (hsep ϱs) W εs hεs.le le_rfl hW lam hlam hlamle c₀ v F hEq _ hB p₁ p₂ p₃ x ν⟩

attribute [local instance] instDecidableEqLevelBondRows

/-- The hypotheses of `exists_norm_covariantLaplacian_add_constrainedMinimizer_le` hold together at
the curved background (the theorem at `N = ν_* + 1`, `ϱ = ϱ_*`, `ε = ε_*`) for every field `v`
and every coarse field `B`, with `B_v` the sum of the ratios of the three norms to their weights
and `β = ∑_u ‖B(u)‖`, and its conclusion holds there.
Exercises: (i) premise satisfiability, jointly; `ε ≤ ε_*`, `λ ≤ λ₀` and `ν_* ≤ N` are met by
these choices and the separation is vacuous at depth `1`; (iii) the curvature and the plaquette
constant are stated in the same example. Not (ii): `B_v` and `β` are read off the fields on the
finite torus. NOT shown: a nonzero left side, or bounds uniform in the volume. -/
theorem covariantLaplacian_add_constrainedMinimizer_curved_witness [Nonempty κ] {L : ℕ}
    [NeZero L] (hL : 3 ≤ L) {μ₀ ν₀ : ι} (hμν : μ₀ < ν₀) {a : ℝ} (ha : 0 < a) :
    ∃ C₁ C₂ lam₀ : ℝ, 0 ≤ C₁ ∧ 0 ≤ C₂ ∧ 0 < lam₀ ∧ ∃ (N : ℕ)
      (Ω : ℕ → Finset (ι → ZMod (towerSize L (N + 1) 1)))
      (W : LatticeLink (ι → ZMod (towerSize L (N + 1) 1)) ι →
        unitary (Matrix (Fin 2) (Fin 2) ℂ)) (ε : ℝ), 0 < ε ∧
      (∀ x, plaquetteHolonomy (Pi.single · 1) W ⟨x, μ₀, ν₀, hμν⟩ ≠ 1) ∧
      IsMultiscaleGeometry L 1 Ω ∧
      (∀ p : LatticePlaquette (ι → ZMod (towerSize L (N + 1) 1)) ι,
        ‖((plaquetteHolonomy (Pi.single · 1) W p : unitary (Matrix (Fin 2) (Fin 2) ℂ)) :
          Matrix (Fin 2) (Fin 2) ℂ) - 1‖ ≤ ε / layerScale L 1 Ω p.site ^ 2) ∧
      (
      let Qb : Matrix (LevelBond (univ : Finset (ι → ZMod (towerSize L (N + 1) 1))) L 1 Ω × κ)
        (((ι → ZMod (towerSize L (N + 1) 1)) × ι) × κ) ℂ :=
        Matrix.of (fun r p ↦ ((((L : ℝ) ^ (Fintype.card ι * (r.1.1.1.1 : ℕ)) *
        LinearMap.toMatrix (levelBasis b 1) (levelBasis b (1 - r.1.1.1.1))
          (towerBlockSumAverage contourFamily W (1 - r.1.1.1.1))
            (⟨towerIndex L (N + 1) 1 (1 - r.1.1.1.1) r.1.1.1.2, r.1.1.2⟩, r.2)
              (⟨p.1.1, p.1.2⟩, p.2) :
              ℝ) : ℂ)))
      let Qp : Matrix (LevelBond (univ : Finset (ι → ZMod (towerSize L (N + 1) 1))) L 1 Ω × κ)
        (((ι → ZMod (towerSize L (N + 1) 1)) × ι) × κ) ℂ :=
        Matrix.of (fun r p ↦ ((LinearMap.toMatrix (levelBasis b 1)
        (levelBasis b (1 - r.1.1.1.1))
          (towerBlockSumAverageNormalized contourFamily W (1 - r.1.1.1.1))
            (⟨towerIndex L (N + 1) 1 (1 - r.1.1.1.1) r.1.1.1.2, r.1.1.2⟩, r.2)
              (⟨p.1.1, p.1.2⟩, p.2) :
              ℝ) : ℂ))
      ∀ lam : ℝ, 0 ≤ lam → lam ≤ lam₀ →
      ∀ (c₀ : ι → ZMod (towerSize L (N + 1) 1))
        (v F : ((ι → ZMod (towerSize L (N + 1) 1)) × ι) × κ → ℂ),
      (torusHessianMatrix b τᵣ W +
        (torusDiffMatrix (fun l ↦ 𝒜 (W l))).submatrix id
            (Subtype.val : {z : (ι → ZMod (towerSize L (N + 1) 1)) × κ //
              z.1 ∈ (univ : Finset (ι → ZMod (towerSize L (N + 1) 1)))} →
              (ι → ZMod (towerSize L (N + 1) 1)) × κ) *
          multiscaleLandauProjection univ L 1 Ω (fun l ↦ 𝒜 (W l))
            (cellKernelMatrix L 1 Ω
              (fun c z ↦ gaugeAverageKernel L (N + 1) 1 contourFamily 1 Ω W c z 𝒜)) a *
          ((torusDiffMatrix (fun l ↦ 𝒜 (W l))).submatrix id
            (Subtype.val : {z : (ι → ZMod (towerSize L (N + 1) 1)) × κ //
              z.1 ∈ (univ : Finset (ι → ZMod (towerSize L (N + 1) 1)))} →
              (ι → ZMod (towerSize L (N + 1) 1)) × κ))ᴴ) *ᵥ v = F →
      ∀ B : LevelBond (univ : Finset (ι → ZMod (towerSize L (N + 1) 1))) L 1 Ω × κ → ℂ,
      ∃ Bv β : ℝ, 0 ≤ Bv ∧
      (∀ y : (ι → ZMod (towerSize L (N + 1) 1)) × ι, ‖euclideanField F y‖ ≤
        Bv * layerScale L 1 Ω y.1 ^ (-3 : ℤ) *
          Real.exp (-(lam * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod (towerSize L (N + 1) 1)))) (L : ℝ) 1 Ω y.1 c₀))) ∧
      (∀ y : (ι → ZMod (towerSize L (N + 1) 1)) × ι, ‖euclideanField v y‖ ≤
        Bv * layerScale L 1 Ω y.1 ^ (-1 : ℤ) *
          Real.exp (-(lam * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod (towerSize L (N + 1) 1)))) (L : ℝ) 1 Ω y.1 c₀))) ∧
      (∀ (y : ι → ZMod (towerSize L (N + 1) 1)) (ν μ : ι),
        ‖euclideanField (torusDiffMatrix (fun l ↦ 𝒜 (W l)) *ᵥ fun s ↦ v ((s.1, ν), s.2))
          (y, μ)‖ ≤ Bv * layerScale L 1 Ω y ^ (-2 : ℤ) *
            Real.exp (-(lam * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
              (Pi.single μ 1 : ι → ZMod (towerSize L (N + 1) 1)))) (L : ℝ) 1 Ω y c₀))) ∧
      0 ≤ β ∧ (∀ u, √(∑ i, ‖B (u, i)‖ ^ 2) ≤ β) ∧
      ∀ (x : ι → ZMod (towerSize L (N + 1) 1)) (ν : ι),
        ‖euclideanField (((torusDiffMatrix (fun l ↦ 𝒜 (W l)))ᴴ *
            torusDiffMatrix (fun l ↦ 𝒜 (W l))) *ᵥ fun s ↦ (v +
              fun b' : ((ι → ZMod (towerSize L (N + 1) 1)) × ι) × κ ↦ ((constrainedMinimizer
          (multiscaleOneFormOperator univ L 1 Ω (fun l ↦ 𝒜 (W l))
            (cellKernelMatrix L 1 Ω
              (fun c z ↦ gaugeAverageKernel L (N + 1) 1 contourFamily 1 Ω W c z 𝒜)) Qb a +
            (hessianCurlDefect b τ htr hb W).submatrix Subtype.val Subtype.val)⁻¹
          (Qp.submatrix id
            (Subtype.val : BondOn (univ : Finset (ι → ZMod (towerSize L (N + 1) 1))) κ → _)) *
          diagonal (fun r : LevelBond (univ : Finset (ι → ZMod (towerSize L (N + 1) 1))) L 1 Ω × κ ↦
            ((((L : ℝ) ^ (r.1.1.1.1 : ℕ))⁻¹ : ℝ) : ℂ))) *ᵥ B)
          ⟨b', Or.inl (mem_univ _)⟩) ((s.1, ν), s.2)) x‖ ≤
          C₁ * Bv * layerScale L 1 Ω x ^ (-3 : ℤ) *
            Real.exp (-(lam * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
              (Pi.single μ 1 : ι → ZMod (towerSize L (N + 1) 1)))) (L : ℝ) 1 Ω x c₀)) +
          C₂ * (layerScale L 1 Ω x ^ 3)⁻¹ * β) := by
  have : Nonempty ι := ⟨μ₀⟩
  obtain ⟨C₁, C₂, lam₀, εs, ϱs, νs, hC₁, hC₂, hlam₀, hεs, H⟩ :=
    exists_norm_covariantLaplacian_add_constrainedMinimizer_le b τ htr hb
      (ι := ι) (κ := κ) hL ha
  obtain ⟨Ω, W, -, hgeom, hsep, -, -, hW, -, -, hcurv, -, -⟩ :=
    towerLevelLineSum_rows_of_plaquette_witness (κ := κ) (L := L) hμν νs hεs one_pos
  refine ⟨C₁, C₂, lam₀, hC₁, hC₂, hlam₀, νs, Ω, W, εs, hεs, hcurv, hgeom, hW, ?_⟩
  intro Qb Qp lam hlam hlamle c₀ v F hEq B
  have hw : ∀ (p : ℤ) (t : (ι → ZMod (towerSize L (νs + 1) 1)) × ι × ι),
      0 < layerScale L 1 Ω t.1 ^ p * Real.exp (-(lam * layerDist (SimpleGraph.addCayley
        (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod (towerSize L (νs + 1) 1))))
          (L : ℝ) 1 Ω t.1 c₀)) :=
    fun p t ↦ mul_pos (zpow_pos (layerScale_pos (NeZero.pos L) t.1) p) (Real.exp_pos _)
  have key : ∀ f w : (ι → ZMod (towerSize L (νs + 1) 1)) × ι × ι → ℝ, (∀ t, 0 ≤ f t) →
      (∀ t, 0 < w t) → ∃ B : ℝ, 0 ≤ B ∧ ∀ t, f t ≤ B * w t :=
    fun f w hf hw' ↦ ⟨∑ t, f t / w t, sum_nonneg fun t _ ↦ div_nonneg (hf t) (hw' t).le,
      fun t ↦ (div_le_iff₀ (hw' t)).1 (single_le_sum (f := fun t ↦ f t / w t)
        (fun t _ ↦ div_nonneg (hf t) (hw' t).le) (mem_univ t))⟩
  obtain ⟨B₁, hB₁, h₁⟩ := key (fun t ↦ ‖euclideanField F (t.1, t.2.1)‖) _
    (fun _ ↦ norm_nonneg _) (hw (-3))
  obtain ⟨B₂, hB₂, h₂⟩ := key (fun t ↦ ‖euclideanField v (t.1, t.2.1)‖) _
    (fun _ ↦ norm_nonneg _) (hw (-1))
  obtain ⟨B₃, hB₃, h₃⟩ := key (fun t ↦ ‖euclideanField (torusDiffMatrix (fun l ↦ 𝒜 (W l)) *ᵥ
    fun s ↦ v ((s.1, t.2.1), s.2)) (t.1, t.2.2)‖) _ (fun _ ↦ norm_nonneg _) (hw (-2))
  have hB : 0 ≤ B₁ + B₂ + B₃ := add_nonneg (add_nonneg hB₁ hB₂) hB₃
  have hle₁ : B₁ ≤ B₁ + B₂ + B₃ :=
    (le_add_of_nonneg_right hB₂).trans (le_add_of_nonneg_right hB₃)
  have hle₂ : B₂ ≤ B₁ + B₂ + B₃ :=
    (le_add_of_nonneg_left hB₁).trans (le_add_of_nonneg_right hB₃)
  have hle₃ : B₃ ≤ B₁ + B₂ + B₃ := le_add_of_nonneg_left (add_nonneg hB₁ hB₂)
  have p₁ := fun y : (ι → ZMod (towerSize L (νs + 1) 1)) × ι ↦
    ((h₁ (y.1, y.2, y.2)).trans (mul_le_mul_of_nonneg_right hle₁
      (hw (-3) (y.1, y.2, y.2)).le)).trans_eq (mul_assoc _ _ _).symm
  have p₂ := fun y : (ι → ZMod (towerSize L (νs + 1) 1)) × ι ↦
    ((h₂ (y.1, y.2, y.2)).trans (mul_le_mul_of_nonneg_right hle₂
      (hw (-1) (y.1, y.2, y.2)).le)).trans_eq (mul_assoc _ _ _).symm
  have p₃ := fun (y : ι → ZMod (towerSize L (νs + 1) 1)) (ν μ : ι) ↦
    ((h₃ (y, ν, μ)).trans (mul_le_mul_of_nonneg_right hle₃
      (hw (-2) (y, ν, μ)).le)).trans_eq (mul_assoc _ _ _).symm
  have hβ0 : 0 ≤ ∑ u, √(∑ i, ‖B (u, i)‖ ^ 2) := sum_nonneg fun u _ ↦ Real.sqrt_nonneg _
  have hβ : ∀ u, √(∑ i, ‖B (u, i)‖ ^ 2) ≤ ∑ u, √(∑ i, ‖B (u, i)‖ ^ 2) := fun u ↦
    single_le_sum (f := fun u ↦ √(∑ i, ‖B (u, i)‖ ^ 2)) (fun u _ ↦ Real.sqrt_nonneg _)
      (mem_univ u)
  exact ⟨B₁ + B₂ + B₃, _, hB, p₁, p₂, p₃, hβ0, hβ, fun x ν ↦ H (νs + 1) 1 1 Ω hgeom le_rfl
    (Nat.le_succ _) ϱs le_rfl (hsep ϱs) W εs hεs.le le_rfl hW Qb rfl Qp rfl lam hlam hlamle c₀ v
    F hEq _ hB p₁ p₂ p₃ B _ hβ0 hβ x ν⟩

/-- The hypotheses of `exists_norm_laplacian_constrainedMinimizer_normalized_le_of_sup`,
`exists_norm_one_sub_landau_constrainedMinimizer_normalized_le_of_sup` and
`exists_norm_hessianCurlDefect_constrainedMinimizer_normalized_le_of_sup` hold together at the
curved background (at the smallest of their `ε_*`, on a geometry with a coarse bond), and the
bounds of `Δ_U`, `D P D*` and `Δ'` on `H₀ B` hold there for every coarse field `B`.
Exercises: (i) premise satisfiability, jointly; the regime hypotheses are compiled implications
inside the theorems; (iii) the curvature, the plaquette constant and a coarse bond are stated in
the same example, the coarse field arbitrary. Not (ii). NOT shown: a nonzero left-hand side at
this background, or a lower bound of any side. -/
theorem normalized_constrainedMinimizer_of_sup_curved_witness [Nonempty κ]
    {L : ℕ} [NeZero L] (hL : 3 ≤ L) {μ₀ ν₀ : ι} (hμν : μ₀ < ν₀) {a : ℝ} (ha : 0 < a) :
    ∃ CL CP CE : ℝ, 0 ≤ CL ∧ 0 ≤ CP ∧ 0 ≤ CE ∧
      ∃ (N : ℕ) (Ω : ℕ → Finset (ι → ZMod (towerSize L (N + 1) 1)))
      (W : LatticeLink (ι → ZMod (towerSize L (N + 1) 1)) ι →
        unitary (Matrix (Fin 2) (Fin 2) ℂ)) (ε : ℝ), 0 < ε ∧
      (∀ x, plaquetteHolonomy (Pi.single · 1) W ⟨x, μ₀, ν₀, hμν⟩ ≠ 1) ∧
      Nonempty (LevelBond (univ : Finset (ι → ZMod (towerSize L (N + 1) 1))) L 1 Ω) ∧
      (∀ p : LatticePlaquette (ι → ZMod (towerSize L (N + 1) 1)) ι,
        ‖((plaquetteHolonomy (Pi.single · 1) W p : unitary (Matrix (Fin 2) (Fin 2) ℂ)) :
          Matrix (Fin 2) (Fin 2) ℂ) - 1‖ ≤ ε / layerScale L 1 Ω p.site ^ 2) ∧
      (let Qb : Matrix (LevelBond (univ : Finset (ι → ZMod (towerSize L (N + 1) 1))) L 1 Ω × κ)
          (((ι → ZMod (towerSize L (N + 1) 1)) × ι) × κ) ℂ :=
        Matrix.of fun r p ↦ ((((L : ℝ) ^ (Fintype.card ι * (r.1.1.1.1 : ℕ)) *
          LinearMap.toMatrix (levelBasis b 1) (levelBasis b (1 - r.1.1.1.1))
            (towerBlockSumAverage contourFamily W (1 - r.1.1.1.1))
              (⟨towerIndex L (N + 1) 1 (1 - r.1.1.1.1) r.1.1.1.2, r.1.1.2⟩, r.2)
                (⟨p.1.1, p.1.2⟩, p.2) : ℝ) : ℂ))
      let Qp : Matrix (LevelBond (univ : Finset (ι → ZMod (towerSize L (N + 1) 1))) L 1 Ω × κ)
          (((ι → ZMod (towerSize L (N + 1) 1)) × ι) × κ) ℂ :=
        Matrix.of fun r p ↦ ((LinearMap.toMatrix (levelBasis b 1) (levelBasis b (1 - r.1.1.1.1))
            (towerBlockSumAverageNormalized contourFamily W (1 - r.1.1.1.1))
              (⟨towerIndex L (N + 1) 1 (1 - r.1.1.1.1) r.1.1.1.2, r.1.1.2⟩, r.2)
                (⟨p.1.1, p.1.2⟩, p.2) : ℝ) : ℂ)
      ∀ (B : LevelBond (univ : Finset (ι → ZMod (towerSize L (N + 1) 1))) L 1 Ω × κ → ℂ) (β : ℝ),
        0 ≤ β → (∀ u, √(∑ i, ‖B (u, i)‖ ^ 2) ≤ β) →
        ∀ (x : ι → ZMod (towerSize L (N + 1) 1)) (μ : ι),
        ‖euclideanField ((of fun z z' : ((ι → ZMod (towerSize L (N + 1) 1)) × ι) × κ ↦
            if z.1.2 = z'.1.2 then ((torusDiffMatrix (fun l ↦ 𝒜 (W l)))ᴴ *
              torusDiffMatrix (fun l ↦ 𝒜 (W l))) (z.1.1, z.2) (z'.1.1, z'.2) else 0) *ᵥ
          fun b' ↦ ((constrainedMinimizer
            (multiscaleOneFormOperator univ L 1 Ω (fun l ↦ 𝒜 (W l))
              (cellKernelMatrix L 1 Ω
                (fun c z ↦ gaugeAverageKernel L (N + 1) 1 contourFamily 1 Ω W c z 𝒜)) Qb a +
              (hessianCurlDefect b τ htr hb W).submatrix Subtype.val Subtype.val)⁻¹
            (Qp.submatrix id
              (Subtype.val : BondOn (univ : Finset (ι → ZMod (towerSize L (N + 1) 1))) κ → _)) *
            diagonal (fun r : LevelBond (univ : Finset (ι → ZMod (towerSize L (N + 1) 1))) L 1 Ω ×
              κ ↦ ((((L : ℝ) ^ (r.1.1.1.1 : ℕ))⁻¹ : ℝ) : ℂ))) *ᵥ B)
            ⟨b', Or.inl (mem_univ _)⟩) (x, μ)‖ ≤
          CL * (layerScale L 1 Ω x ^ 3)⁻¹ * β ∧
        ‖euclideanField ((((torusDiffMatrix (fun l ↦ 𝒜 (W l))).submatrix id
              (Subtype.val : {z : (ι → ZMod (towerSize L (N + 1) 1)) × κ // z.1 ∈ univ} → _)) *
            (1 - multiscaleLandauProjection univ L 1 Ω (fun l ↦ 𝒜 (W l))
              (cellKernelMatrix L 1 Ω
                (fun c z ↦ gaugeAverageKernel L (N + 1) 1 contourFamily 1 Ω W c z 𝒜)) a) *
            ((torusDiffMatrix (fun l ↦ 𝒜 (W l))).submatrix id
              (Subtype.val : {z : (ι → ZMod (towerSize L (N + 1) 1)) × κ // z.1 ∈ univ} → _))ᴴ)
            *ᵥ fun b' ↦ ((constrainedMinimizer
            (multiscaleOneFormOperator univ L 1 Ω (fun l ↦ 𝒜 (W l))
              (cellKernelMatrix L 1 Ω
                (fun c z ↦ gaugeAverageKernel L (N + 1) 1 contourFamily 1 Ω W c z 𝒜)) Qb a +
              (hessianCurlDefect b τ htr hb W).submatrix Subtype.val Subtype.val)⁻¹
            (Qp.submatrix id
              (Subtype.val : BondOn (univ : Finset (ι → ZMod (towerSize L (N + 1) 1))) κ → _)) *
            diagonal (fun r : LevelBond (univ : Finset (ι → ZMod (towerSize L (N + 1) 1))) L 1 Ω ×
              κ ↦ ((((L : ℝ) ^ (r.1.1.1.1 : ℕ))⁻¹ : ℝ) : ℂ))) *ᵥ B)
            ⟨b', Or.inl (mem_univ _)⟩) (x, μ)‖ ≤
          CP * (layerScale L 1 Ω x ^ 3)⁻¹ * β ∧
        ‖euclideanField (hessianCurlDefect b τ htr hb W *ᵥ
          fun b' ↦ ((constrainedMinimizer
            (multiscaleOneFormOperator univ L 1 Ω (fun l ↦ 𝒜 (W l))
              (cellKernelMatrix L 1 Ω
                (fun c z ↦ gaugeAverageKernel L (N + 1) 1 contourFamily 1 Ω W c z 𝒜)) Qb a +
              (hessianCurlDefect b τ htr hb W).submatrix Subtype.val Subtype.val)⁻¹
            (Qp.submatrix id
              (Subtype.val : BondOn (univ : Finset (ι → ZMod (towerSize L (N + 1) 1))) κ → _)) *
            diagonal (fun r : LevelBond (univ : Finset (ι → ZMod (towerSize L (N + 1) 1))) L 1 Ω ×
              κ ↦ ((((L : ℝ) ^ (r.1.1.1.1 : ℕ))⁻¹ : ℝ) : ℂ))) *ᵥ B)
            ⟨b', Or.inl (mem_univ _)⟩) (x, μ)‖ ≤
          CE * ε * (layerScale L 1 Ω x ^ 3)⁻¹ * β) := by
  have : Nonempty ι := ⟨μ₀⟩
  obtain ⟨CL, hCL, εL, ϱL, νL, hεL, HL⟩ :=
    exists_norm_laplacian_constrainedMinimizer_normalized_le_of_sup b τ htr hb
      (ι := ι) (κ := κ) hL ha
  obtain ⟨CP, hCP, εP, ϱP, νP, hεP, HP⟩ :=
    exists_norm_one_sub_landau_constrainedMinimizer_normalized_le_of_sup b τ htr hb
      (ι := ι) (κ := κ) hL ha
  obtain ⟨CE, hCE, εE, ϱE, νE, hεE, HE⟩ :=
    exists_norm_hessianCurlDefect_constrainedMinimizer_normalized_le_of_sup b τ htr hb
      (ι := ι) (κ := κ) hL ha
  have hε : 0 < min εL (min εP εE) := lt_min hεL (lt_min hεP hεE)
  obtain ⟨Ω, W, -, hgeom, hsep, -, -, hW, -, -, hcurv, hne, -⟩ :=
    towerLevelLineSum_rows_of_plaquette_witness (κ := κ) (L := L) hμν (max νL (max νP νE)) hε
      one_pos
  refine ⟨CL, CP, CE, hCL, hCP, hCE, max νL (max νP νE), Ω, W, min εL (min εP εE), hε, hcurv,
    hne, hW, ?_⟩
  intro Qb Qp B β hβ0 hβ x μ
  have hN : max νL (max νP νE) ≤ max νL (max νP νE) + 1 := Nat.le_succ _
  exact ⟨HL (max νL (max νP νE) + 1) 1 1 Ω hgeom le_rfl ((le_max_left _ _).trans hN)
      (max ϱL (max ϱP ϱE)) (le_max_left _ _) (hsep _) W (min εL (min εP εE)) hε.le
      (min_le_left _ _) hW Qb rfl Qp rfl B β hβ0 hβ x μ,
    HP (max νL (max νP νE) + 1) 1 1 Ω hgeom le_rfl
      (((le_max_left _ _).trans (le_max_right _ _)).trans hN)
      (max ϱL (max ϱP ϱE)) ((le_max_left _ _).trans (le_max_right _ _)) (hsep _) W
      (min εL (min εP εE)) hε.le ((min_le_right _ _).trans (min_le_left _ _)) hW Qb rfl Qp rfl
      B β hβ0 hβ x μ,
    HE (max νL (max νP νE) + 1) 1 1 Ω hgeom le_rfl
      (((le_max_right _ _).trans (le_max_right _ _)).trans hN)
      (max ϱL (max ϱP ϱE)) ((le_max_right _ _).trans (le_max_right _ _)) (hsep _) W
      (min εL (min εP εE)) hε.le ((min_le_right _ _).trans (min_le_right _ _)) hW Qb rfl Qp rfl
      B β hβ0 hβ x μ⟩

/-- The hypotheses of `exists_norm_constrainedMinimizer_normalized_le_of_sup` and
`exists_norm_grad_constrainedMinimizer_normalized_le_of_sup` hold together at the curved
background (at the smaller of their `ε_*`, on a geometry with a coarse bond), and
`|H₀ B|_{(-1)} ≤ K |B|`, `|∇ H₀ B|_{(-2)} ≤ K |B|` hold there for every coarse field `B` (the
`H₀ B` part of the hypotheses on `A₀` of
`exists_norm_covariantLaplacian_add_constrainedMinimizer_le`).
Exercises: (i) premise satisfiability, jointly; the regime hypotheses are compiled implications
inside the theorems; (iii) the curvature, the plaquette constant and a coarse bond are stated in
the same example, the coarse field arbitrary. Not (ii). NOT shown: a nonzero left-hand side at
this background, or a lower bound of either side. -/
theorem normalized_constrainedMinimizer_value_grad_of_sup_curved_witness [Nonempty κ]
    {L : ℕ} [NeZero L] (hL : 3 ≤ L) {μ₀ ν₀ : ι} (hμν : μ₀ < ν₀) {a : ℝ} (ha : 0 < a) :
    ∃ CV CG : ℝ, 0 ≤ CV ∧ 0 ≤ CG ∧
      ∃ (N : ℕ) (Ω : ℕ → Finset (ι → ZMod (towerSize L (N + 1) 1)))
      (W : LatticeLink (ι → ZMod (towerSize L (N + 1) 1)) ι →
        unitary (Matrix (Fin 2) (Fin 2) ℂ)) (ε : ℝ), 0 < ε ∧
      (∀ x, plaquetteHolonomy (Pi.single · 1) W ⟨x, μ₀, ν₀, hμν⟩ ≠ 1) ∧
      Nonempty (LevelBond (univ : Finset (ι → ZMod (towerSize L (N + 1) 1))) L 1 Ω) ∧
      (∀ p : LatticePlaquette (ι → ZMod (towerSize L (N + 1) 1)) ι,
        ‖((plaquetteHolonomy (Pi.single · 1) W p : unitary (Matrix (Fin 2) (Fin 2) ℂ)) :
          Matrix (Fin 2) (Fin 2) ℂ) - 1‖ ≤ ε / layerScale L 1 Ω p.site ^ 2) ∧
      (let Qb : Matrix (LevelBond (univ : Finset (ι → ZMod (towerSize L (N + 1) 1))) L 1 Ω × κ)
          (((ι → ZMod (towerSize L (N + 1) 1)) × ι) × κ) ℂ :=
        Matrix.of fun r p ↦ ((((L : ℝ) ^ (Fintype.card ι * (r.1.1.1.1 : ℕ)) *
          LinearMap.toMatrix (levelBasis b 1) (levelBasis b (1 - r.1.1.1.1))
            (towerBlockSumAverage contourFamily W (1 - r.1.1.1.1))
              (⟨towerIndex L (N + 1) 1 (1 - r.1.1.1.1) r.1.1.1.2, r.1.1.2⟩, r.2)
                (⟨p.1.1, p.1.2⟩, p.2) : ℝ) : ℂ))
      let Qp : Matrix (LevelBond (univ : Finset (ι → ZMod (towerSize L (N + 1) 1))) L 1 Ω × κ)
          (((ι → ZMod (towerSize L (N + 1) 1)) × ι) × κ) ℂ :=
        Matrix.of fun r p ↦ ((LinearMap.toMatrix (levelBasis b 1) (levelBasis b (1 - r.1.1.1.1))
            (towerBlockSumAverageNormalized contourFamily W (1 - r.1.1.1.1))
              (⟨towerIndex L (N + 1) 1 (1 - r.1.1.1.1) r.1.1.1.2, r.1.1.2⟩, r.2)
                (⟨p.1.1, p.1.2⟩, p.2) : ℝ) : ℂ)
      ∀ (B : LevelBond (univ : Finset (ι → ZMod (towerSize L (N + 1) 1))) L 1 Ω × κ → ℂ) (β : ℝ),
        0 ≤ β → (∀ u, √(∑ i, ‖B (u, i)‖ ^ 2) ≤ β) →
        ∀ (x : ι → ZMod (towerSize L (N + 1) 1)) (ν μ : ι),
        ‖euclideanField (fun b' ↦ ((constrainedMinimizer
          (multiscaleOneFormOperator univ L 1 Ω (fun l ↦ 𝒜 (W l))
            (cellKernelMatrix L 1 Ω
              (fun c z ↦ gaugeAverageKernel L (N + 1) 1 contourFamily 1 Ω W c z 𝒜)) Qb a +
            (hessianCurlDefect b τ htr hb W).submatrix Subtype.val Subtype.val)⁻¹
          (Qp.submatrix id
            (Subtype.val : BondOn (univ : Finset (ι → ZMod (towerSize L (N + 1) 1))) κ → _)) *
          diagonal (fun r : LevelBond (univ : Finset (ι → ZMod (towerSize L (N + 1) 1))) L 1 Ω × κ ↦
            ((((L : ℝ) ^ (r.1.1.1.1 : ℕ))⁻¹ : ℝ) : ℂ))) *ᵥ B)
            ⟨b', Or.inl (mem_univ _)⟩) (x, ν)‖ ≤ CV * (layerScale L 1 Ω x)⁻¹ * β ∧
        ‖euclideanField (torusDiffMatrix (fun l ↦ 𝒜 (W l)) *ᵥ fun s ↦ ((constrainedMinimizer
          (multiscaleOneFormOperator univ L 1 Ω (fun l ↦ 𝒜 (W l))
            (cellKernelMatrix L 1 Ω
              (fun c z ↦ gaugeAverageKernel L (N + 1) 1 contourFamily 1 Ω W c z 𝒜)) Qb a +
            (hessianCurlDefect b τ htr hb W).submatrix Subtype.val Subtype.val)⁻¹
          (Qp.submatrix id
            (Subtype.val : BondOn (univ : Finset (ι → ZMod (towerSize L (N + 1) 1))) κ → _)) *
          diagonal (fun r : LevelBond (univ : Finset (ι → ZMod (towerSize L (N + 1) 1))) L 1 Ω × κ ↦
            ((((L : ℝ) ^ (r.1.1.1.1 : ℕ))⁻¹ : ℝ) : ℂ))) *ᵥ B)
            ⟨((s.1, ν), s.2), Or.inl (mem_univ _)⟩) (x, μ)‖ ≤
          CG * (layerScale L 1 Ω x ^ 2)⁻¹ * β) := by
  have : Nonempty ι := ⟨μ₀⟩
  obtain ⟨CV, hCV, εV, ϱV, νV, hεV, HV⟩ :=
    exists_norm_constrainedMinimizer_normalized_le_of_sup b τ htr hb (ι := ι) (κ := κ) hL ha
  obtain ⟨CG, hCG, εG, ϱG, νG, hεG, HG⟩ :=
    exists_norm_grad_constrainedMinimizer_normalized_le_of_sup b τ htr hb (ι := ι) (κ := κ) hL ha
  have hε : 0 < min εV εG := lt_min hεV hεG
  obtain ⟨Ω, W, -, hgeom, hsep, -, -, hW, -, -, hcurv, hne, -⟩ :=
    towerLevelLineSum_rows_of_plaquette_witness (κ := κ) (L := L) hμν (max νV νG) hε one_pos
  refine ⟨CV, CG, hCV, hCG, max νV νG, Ω, W, min εV εG, hε, hcurv, hne, hW, ?_⟩
  intro Qb Qp B β hβ0 hβ x ν μ
  have hN : max νV νG ≤ max νV νG + 1 := Nat.le_succ _
  exact ⟨HV (max νV νG + 1) 1 1 Ω hgeom le_rfl ((le_max_left _ _).trans hN) (max ϱV ϱG)
      (le_max_left _ _) (hsep _) W (min εV εG) hε.le (min_le_left _ _) hW Qb rfl Qp rfl B β hβ0
      hβ x ν,
    HG (max νV νG + 1) 1 1 Ω hgeom le_rfl ((le_max_right _ _).trans hN) (max ϱV ϱG)
      (le_max_right _ _) (hsep _) W (min εV εG) hε.le (min_le_right _ _) hW Qb rfl Qp rfl B β hβ0
      hβ x ν μ⟩

end Witness

end LatticeGauge.Multiscale

/-- info:
'LatticeGauge.Multiscale.covariantLaplacian_hessian_landau_curved_witness'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.covariantLaplacian_hessian_landau_curved_witness

/-- info:
'LatticeGauge.Multiscale.covariantLaplacian_add_constrainedMinimizer_curved_witness'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.covariantLaplacian_add_constrainedMinimizer_curved_witness

/-- info:
'LatticeGauge.Multiscale.normalized_constrainedMinimizer_of_sup_curved_witness' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.normalized_constrainedMinimizer_of_sup_curved_witness

/-- info:
'LatticeGauge.Multiscale.normalized_constrainedMinimizer_value_grad_of_sup_curved_witness'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.normalized_constrainedMinimizer_value_grad_of_sup_curved_witness
